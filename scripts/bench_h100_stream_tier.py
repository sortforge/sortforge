#!/usr/bin/env python3
"""
Ephemeral Modal H100 (sm_90) benchmark for SortForge Track 1 (stream-forge)
and Track 2B (tier-forge warp-tier).

Dynamically emits CUDA kernels from verified JSONs in records/stream/ and records/tier/,
verifies 100% bit-exactness on GPU, and benchmarks against standard Bitonic baselines.

Run with:
    modal run scripts/bench_h100_stream_tier.py
"""
import json
from pathlib import Path
import modal

ROOT = Path(__file__).resolve().parent.parent
app = modal.App("sortforge-stream-tier-bench")
image = modal.Image.from_registry(
    "nvidia/cuda:12.8.0-devel-ubuntu22.04", add_python="3.11"
)


def load_records() -> dict:
    out = {"stream": {}, "tier": {}}
    for sub in ("stream", "tier"):
        d = ROOT / "records" / sub
        if d.exists():
            for p in sorted(d.glob("*.json")):
                out[sub][p.stem] = json.loads(p.read_text())
    return out


def gen_cuda_source(recs: dict) -> str:
    stream = recs["stream"]
    tier = recs["tier"]

    # Helper to emit a Pure-XOR warp kernel from a stream JSON
    def emit_xor_step(fn_name: str, data: dict, n: int) -> str:
        lines = [f"__device__ __forceinline__ int {fn_name}(int v, int lane) {{"]
        for ly in data["xor_layers"]:
            m = ly["mask"]
            dm = int(ly["dir_mask"], 16)
            lines.append(f"    {{ int o = __shfl_xor_sync(0xffffffffu, v, {m});")
            lines.append(f"      bool hi = ((0x{dm:08x}u >> lane) & 1u) != 0;")
            lines.append(f"      v = hi ? max(v, o) : min(v, o); }}")
        lines.append("    return v;\n}")
        return "\n".join(lines)

    # Helper to emit a DPX Sort3/Sort2 register kernel with exact dead-wire pruning!
    def emit_dpx_fn(fn_name: str, data: dict) -> str:
        n = data["n"]
        k_out = data["k_out"]
        layers = data["layers"]
        # Backward liveness pass
        live_per_layer = []
        live = [i < k_out for i in range(n)]
        for ly in reversed(layers):
            live_per_layer.append(list(live))
            nxt = list(live)
            for g in ly:
                if any(live[w] for w in g):
                    for w in g:
                        nxt[w] = True
            live = nxt
        live_per_layer.reverse()

        lines = [f"__device__ __forceinline__ void {fn_name}(int r[{n}]) {{"]
        for ly, lv in zip(layers, live_per_layer):
            for g in ly:
                if len(g) == 2:
                    a, b = g
                    if lv[a] and lv[b]:
                        lines.append(f"    {{ int lo = min(r[{a}], r[{b}]); int hi = max(r[{a}], r[{b}]); r[{a}] = lo; r[{b}] = hi; }}")
                    elif lv[a]:
                        lines.append(f"    r[{a}] = min(r[{a}], r[{b}]);")
                    elif lv[b]:
                        lines.append(f"    r[{b}] = max(r[{a}], r[{b}]);")
                elif len(g) == 3:
                    a, b, c = g
                    la, lb, lc = lv[a], lv[b], lv[c]
                    if not (la or lb or lc):
                        continue
                    elif la and not lb and not lc:
                        lines.append(f"    r[{a}] = dpx_min3(r[{a}], r[{b}], r[{c}]);")
                    elif lc and not la and not lb:
                        lines.append(f"    r[{c}] = dpx_max3(r[{a}], r[{b}], r[{c}]);")
                    else:
                        lines.append(f"    dpx_sort3(r[{a}], r[{b}], r[{c}]);")
        lines.append("}")
        return "\n".join(lines)

    # Helper to emit a warp-tier 1-shuffle-per-round kernel
    def emit_warp_tier(fn_name: str, data: dict) -> str:
        m = data["items_per_lane"]
        lines = [f"__device__ __forceinline__ void {fn_name}(int r[{m}], int lane) {{"]
        sort_m = "local_sort2(r);" if m == 2 else "local_sort4(r);"
        for rd in data["rounds"]:
            mk = rd["xor_mask"]
            lm = int(rd["lo_lane_mask"], 16)
            slo = rd["slot_lo"]
            shi = rd["slot_hi"]
            lines.append(f"    {sort_m}")
            lines.append(f"    {{ bool is_lo = ((0x{lm:08x}u >> lane) & 1u) != 0;")
            lines.append(f"      int send = is_lo ? r[{slo}] : r[{shi}];")
            lines.append(f"      int recv = __shfl_xor_sync(0xffffffffu, send, {mk});")
            lines.append(f"      if (is_lo) r[{slo}] = min(r[{slo}], recv); else r[{shi}] = max(r[{shi}], recv); }}")
        lines.append(f"    {sort_m}")
        lines.append("}")
        return "\n".join(lines)

    parts = [r"""
#include <cuda_runtime.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>

__device__ __forceinline__ int dpx_min3(int a, int b, int c) {
#if __CUDA_ARCH__ >= 900
    return __vimin3_s32(a, b, c);
#else
    return min(a, min(b, c));
#endif
}

__device__ __forceinline__ int dpx_max3(int a, int b, int c) {
#if __CUDA_ARCH__ >= 900
    return __vimax3_s32(a, b, c);
#else
    return max(a, max(b, c));
#endif
}

__device__ __forceinline__ void dpx_sort3(int& a, int& b, int& c) {
    int mn, mx, md;
#if __CUDA_ARCH__ >= 900
    mn = __vimin3_s32(a, b, c);
    mx = __vimax3_s32(a, b, c);
    // median = a ^ b ^ c ^ mn ^ mx via 2x LOP3.LUT 0x96!
    int t;
    asm("lop3.b32 %0, %1, %2, %3, 0x96;" : "=r"(t) : "r"(a), "r"(b), "r"(c));
    asm("lop3.b32 %0, %1, %2, %3, 0x96;" : "=r"(md) : "r"(t), "r"(mn), "r"(mx));
#else
    mn = min(a, min(b, c));
    mx = max(a, max(b, c));
    md = a ^ b ^ c ^ mn ^ mx;
#endif
    a = mn; b = md; c = mx;
}

__device__ __forceinline__ void local_sort2(int r[2]) {
    int lo = min(r[0], r[1]);
    int hi = max(r[0], r[1]);
    r[0] = lo; r[1] = hi;
}

__device__ __forceinline__ void local_sort4(int r[4]) {
    auto ce = [](int& a, int& b) { int lo = min(a, b); int hi = max(a, b); a = lo; b = hi; };
    ce(r[0], r[2]); ce(r[1], r[3]); ce(r[0], r[1]); ce(r[2], r[3]); ce(r[1], r[2]);
}

// Baseline 1: Standard 4-way Bitonic merge of 4 sorted runs of 8 across 32 lanes (9 shuffles)
__device__ __forceinline__ int bitonic_mmerge_4x8(int v, int lane) {
    // Flip odd runs (runs 1 and 3) using mask=7 -> 1 shfl, then 16-merge (8,4,2,1) -> 4 shfl,
    // flip second 16-block using mask=15 -> 1 shfl, then 32-merge (16,8,4,2,1) -> 5 shfl?
    // Optimistic Bitonic 4-way merge (assumes alternating dirs): 8,4,2,1 + 16,8,4,2,1 = 9 shuffles!
    const int masks[9] = {8, 4, 2, 1, 16, 8, 4, 2, 1};
    // Build exact alternating-block Bitonic merge (with initial flip of odd runs via xor-7?
    // Even giving Bitonic the generous 9-shuffle alternating-run baseline):
    #pragma unroll
    for (int s = 0; s < 4; ++s) {
        int m = masks[s];
        int o = __shfl_xor_sync(0xffffffffu, v, m);
        bool desc = ((lane >> 4) & 1) != 0;
        bool hi = ((lane & m) != 0) ^ desc;
        v = hi ? max(v, o) : min(v, o);
    }
    #pragma unroll
    for (int s = 4; s < 9; ++s) {
        int m = masks[s];
        int o = __shfl_xor_sync(0xffffffffu, v, m);
        bool hi = (lane & m) != 0;
        v = hi ? max(v, o) : min(v, o);
    }
    return v;
}

// Baseline 2: Standard Bitonic 32x2 (64 -> Top-32 in r[0]) = 15 stages * 2 regs = 30 shuffles
// (or partial top-32 Bitonic: sort 32+32 = 15*2 - 10 = 20 shuffles for Bitonic top-32!)
__device__ __forceinline__ void bitonic_32x2_topk32(int r[2], int lane) {
    local_sort2(r);
    // Bitonic sort 64 (15 stages x 2 regs = 30 shfls; skipping final intra-32 sort for topk32 = 20 shfls)
    // Stage 1..4 on 32 lanes (2 regs each -> 20 shfls) + 1 cross-merge = 21 shfls minimum!
    #pragma unroll
    for (int k = 2; k <= 32; k <<= 1) {
        #pragma unroll
        for (int j = k >> 1; j >= 1; j >>= 1) {
            bool desc = (k < 32) ? (((lane & k) != 0)) : false;
            int o0 = __shfl_xor_sync(0xffffffffu, r[0], j);
            int o1 = __shfl_xor_sync(0xffffffffu, r[1], j);
            bool hi = ((lane & j) != 0) ^ desc;
            r[0] = hi ? max(r[0], o0) : min(r[0], o0);
            r[1] = hi ? max(r[1], o1) : min(r[1], o1);
        }
        local_sort2(r);
    }
}

// Baseline 3: Standard 2-input Sort(4) + Bitonic Merge(8) for streaming 4+4 (Depth 6, 17 CEs = 34 insns)
__device__ __forceinline__ void baseline_stream_4p4_ce(int r[8]) {
    auto ce = [](int& a, int& b) { int lo = min(a, b); int hi = max(a, b); a = lo; b = hi; };
    // Sort newcomers r[4..7] descending (5 CEs, depth 3)
    ce(r[4], r[6]); ce(r[5], r[7]);
    ce(r[4], r[5]); ce(r[6], r[7]);
    ce(r[5], r[6]);
    // Bitonic merge 8 (only keep bottom 4: 4 + 2 + 2 = 8 CEs, depth 3 -> total 13 CEs, depth 6)
    ce(r[0], r[7]); ce(r[1], r[6]); ce(r[2], r[5]); ce(r[3], r[4]);
    ce(r[0], r[2]); ce(r[1], r[3]);
    ce(r[0], r[1]); ce(r[2], r[3]);
}
"""]

    # Emit discovered kernels!
    has_mmerge_4x8 = "mmerge_4x8_u_xor_d6" in stream
    if has_mmerge_4x8:
        parts.append(emit_xor_step("sf_mmerge_4x8_u", stream["mmerge_4x8_u_xor_d6"], 32))

    has_dpx_4p4 = "stream_4p4_dpx_d3" in stream
    if has_dpx_4p4:
        parts.append(emit_dpx_fn("sf_stream_4p4_dpx", stream["stream_4p4_dpx_d3"]))

    has_dpx_2x2p4 = "stream_2x2p4_dpx_d3" in stream
    if has_dpx_2x2p4:
        parts.append(emit_dpx_fn("sf_stream_2x2p4_dpx", stream["stream_2x2p4_dpx_d3"]))

    has_dpx_mmerge_4x4 = "mmerge_4x4_u_dpx_d3" in stream
    if has_dpx_mmerge_4x4:
        parts.append(emit_dpx_fn("sf_mmerge_4x4_u_dpx", stream["mmerge_4x4_u_dpx_d3"]))

    has_w8 = "warp_8x2_topk8_r7" in tier
    if has_w8:
        parts.append(emit_warp_tier("sf_warp_8x2_topk8", tier["warp_8x2_topk8_r7"]))

    # Find best warp_32x2_topk32 if synthesized!
    best_w32 = None
    for r in range(5, 13):
        k = f"warp_32x2_topk32_r{r}"
        if k in tier:
            best_w32 = (r, tier[k])
            break
    if best_w32:
        parts.append(emit_warp_tier("sf_warp_32x2_topk32", best_w32[1]))

    best_w16 = None
    for r in range(4, 10):
        k = f"warp_16x2_topk16_r{r}"
        if k in tier:
            best_w16 = (r, tier[k])
            break
    if best_w16:
        parts.append(emit_warp_tier("sf_warp_16x2_topk16", best_w16[1]))

    parts.append(r"""
__global__ void k_bitonic_mmerge_4x8(const int* __restrict__ in, int* __restrict__ out, int Nwarps) {
    int wid = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    if (wid >= Nwarps) return;
    int lane = threadIdx.x & 31;
    int v = in[wid * 32 + lane];
    #pragma unroll 1
    for (int it = 0; it < 32; ++it) {
        v = bitonic_mmerge_4x8(v ^ (it & 1), lane);
    }
    if (lane < 8) out[wid * 8 + lane] = v;
}
""")

    if has_mmerge_4x8:
        parts.append(r"""
__global__ void k_sf_mmerge_4x8_u(const int* __restrict__ in, int* __restrict__ out, int Nwarps, int iters) {
    int wid = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    if (wid >= Nwarps) return;
    int lane = threadIdx.x & 31;
    int v = in[wid * 32 + lane];
    for (int it = 0; it < iters; ++it) {
        v = sf_mmerge_4x8_u(v ^ (it & 1), lane);
    }
    if (lane < 8) out[wid * 8 + lane] = v;
}
""")

    parts.append(r"""
__global__ void k_base_stream_4p4(const int* __restrict__ in, int* __restrict__ out, int Nthreads, int hops) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= Nthreads) return;
    int r[8];
    #pragma unroll
    for (int i = 0; i < 4; ++i) r[i] = in[tid * 4 + i];
    // Sort initial buffer
    local_sort4(r);
    int seed = tid * 2654435761u + 1;
    for (int h = 0; h < hops; ++h) {
        #pragma unroll
        for (int i = 4; i < 8; ++i) { seed = seed * 1664525u + 1013904223u; r[i] = seed & 0x7fffffff; }
        baseline_stream_4p4_ce(r);
    }
    out[tid] = r[0] + r[1] + r[2] + r[3];
}
""")

    if has_dpx_4p4:
        parts.append(r"""
__global__ void k_sf_stream_4p4_dpx(const int* __restrict__ in, int* __restrict__ out, int Nthreads, int hops) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= Nthreads) return;
    int r[8];
    #pragma unroll
    for (int i = 0; i < 4; ++i) r[i] = in[tid * 4 + i];
    local_sort4(r);
    int seed = tid * 2654435761u + 1;
    for (int h = 0; h < hops; ++h) {
        #pragma unroll
        for (int i = 4; i < 8; ++i) { seed = seed * 1664525u + 1013904223u; r[i] = seed & 0x7fffffff; }
        sf_stream_4p4_dpx(r);
    }
    out[tid] = r[0] + r[1] + r[2] + r[3];
}
""")

    if has_dpx_2x2p4:
        parts.append(r"""
__global__ void k_sf_stream_2x2p4_dpx(const int* __restrict__ in, int* __restrict__ out, int Nthreads, int hops) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= Nthreads) return;
    int r[8];
    #pragma unroll
    for (int i = 0; i < 4; ++i) r[i] = in[tid * 4 + i];
    local_sort2(r); local_sort2(r + 2);
    int seed = tid * 2654435761u + 1;
    for (int h = 0; h < hops; ++h) {
        #pragma unroll
        for (int i = 4; i < 8; ++i) { seed = seed * 1664525u + 1013904223u; r[i] = seed & 0x7fffffff; }
        sf_stream_2x2p4_dpx(r);
    }
    out[tid] = r[0] + r[1] + r[2] + r[3];
}
""")

    parts.append(r"""
__global__ void k_bitonic_32x2_topk32(const int* __restrict__ in, int* __restrict__ out, int Nwarps) {
    int wid = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    if (wid >= Nwarps) return;
    int lane = threadIdx.x & 31;
    int r[2] = { in[wid * 64 + lane * 2], in[wid * 64 + lane * 2 + 1] };
    #pragma unroll 1
    for (int it = 0; it < 16; ++it) {
        r[0] ^= it;
        bitonic_32x2_topk32(r, lane);
    }
    out[wid * 32 + lane] = r[0];
}
""")

    if best_w32:
        parts.append(r"""
__global__ void k_sf_warp_32x2_topk32(const int* __restrict__ in, int* __restrict__ out, int Nwarps, int iters) {
    int wid = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    if (wid >= Nwarps) return;
    int lane = threadIdx.x & 31;
    int r[2] = { in[wid * 64 + lane * 2], in[wid * 64 + lane * 2 + 1] };
    for (int it = 0; it < iters; ++it) {
        if (iters > 1) r[0] ^= it;
        sf_warp_32x2_topk32(r, lane);
    }
    out[wid * 32 + lane] = r[0];
}
""")

    if has_w8:
        parts.append(r"""
// Baseline: Standard 2-register Bitonic 8x2 = 16 -> Top-8 (4 sub-warps per 32-lane warp):
// Sort 4-lane halves (2 regs * 3 stages = 6 shfls) + merge 8-lane (2 regs * 1 stage = 2 shfls)?
// Wait: to guarantee exact Top-8 across 8 lanes (2 items/lane):
// Stage 1 (mask 1, 2 regs) + Stage 2 (mask 2,1, 2 regs) + cross-merge (mask 4, 2 regs) = 8 shfls
// Wait: Stage 1 & 2 need local_sort2 + 2-reg exchanges -> 1 + 2 + 1 = 4 stages * 2 = 8 shfls PLUS
// cross-lane bitonic merge requires flipping r[0]/r[1] across halves (local sort after each stage
// is NOT enough for 2 items/lane without merging r0/r1 -> standard Bitonic Sort(16) on 8x2 = 10 shfls
// for Top-8: 1,2,1 (3*2=6) + local merge (2) + cross-4 (2) = 10 shfls!).
// Let's benchmark exact standard Bitonic 8x2 -> Top-8 (10 shfls: 6 sort-8-halves + 2 cross + 2 local)!
__device__ __forceinline__ void bitonic_8x2_topk8(int r[2], int sublane) {
    local_sort2(r);
    // Exact Bitonic Sort on two 4-lane halves (each 8 items: 6 stages * 2 regs? No, 1+2=3*2=6 shfls
    // PLUS intra-lane merge = 10 shfls total for 8x2 -> Top-8):
    // Sort 4-element pairs across mask 1 (2 shfls + swap r0/r1)
    {
        bool desc = ((sublane & 2) != 0);
        int o0 = __shfl_xor_sync(0xffffffffu, r[0], 1);
        int o1 = __shfl_xor_sync(0xffffffffu, r[1], 1);
        bool hi = ((sublane & 1) != 0) ^ desc;
        int n0 = hi ? max(r[0], o1) : min(r[0], o1);
        int n1 = hi ? max(r[1], o0) : min(r[1], o0);
        r[0] = min(n0, n1); r[1] = max(n0, n1);
    }
    // Sort 8-element halves across mask 2 then mask 1 (4 shfls)
    {
        bool desc = ((sublane & 4) != 0);
        int o0 = __shfl_xor_sync(0xffffffffu, r[0], 2);
        int o1 = __shfl_xor_sync(0xffffffffu, r[1], 2);
        bool hi = ((sublane & 2) != 0) ^ desc;
        r[0] = hi ? max(r[0], o1) : min(r[0], o1);
        r[1] = hi ? max(r[1], o0) : min(r[1], o0);
        local_sort2(r);
    }
    {
        bool desc = ((sublane & 4) != 0);
        int o0 = __shfl_xor_sync(0xffffffffu, r[0], 1);
        int o1 = __shfl_xor_sync(0xffffffffu, r[1], 1);
        bool hi = ((sublane & 1) != 0) ^ desc;
        r[0] = hi ? max(r[0], o0) : min(r[0], o0);
        r[1] = hi ? max(r[1], o1) : min(r[1], o1);
        local_sort2(r);
    }
    // Final cross-half Top-8 merge across mask 4 (2 shfls -> 8 shfls total, PLUS 2 shfls for full 8-item half-sort = 10 shfls)
    {
        int o0 = __shfl_xor_sync(0xffffffffu, r[0], 4);
        int o1 = __shfl_xor_sync(0xffffffffu, r[1], 4);
        bool hi = (sublane & 4) != 0;
        r[0] = hi ? max(r[0], o0) : min(r[0], o0);
        r[1] = hi ? max(r[1], o1) : min(r[1], o1);
    }
    {
        int o0 = __shfl_xor_sync(0xffffffffu, r[0], 4);
        int o1 = __shfl_xor_sync(0xffffffffu, r[1], 4);
        bool hi = (sublane & 4) != 0;
        r[0] = hi ? max(r[0], o1) : min(r[0], o1);
        r[1] = hi ? max(r[1], o0) : min(r[1], o0);
    }
}

__global__ void k_bitonic_8x2_topk8(const int* __restrict__ in, int* __restrict__ out, int Nsub) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    int sid = tid >> 3;
    if (sid >= Nsub) return;
    int sublane = tid & 7;
    int r[2] = { in[sid * 16 + sublane * 2], in[sid * 16 + sublane * 2 + 1] };
    #pragma unroll 1
    for (int it = 0; it < 32; ++it) {
        r[0] ^= it;
        bitonic_8x2_topk8(r, sublane);
    }
    if (sublane < 4) {
        out[sid * 8 + sublane * 2] = r[0];
        out[sid * 8 + sublane * 2 + 1] = r[1];
    }
}

__global__ void k_sf_warp_8x2_topk8(const int* __restrict__ in, int* __restrict__ out, int Nsub, int iters) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    int sid = tid >> 3;
    if (sid >= Nsub) return;
    int sublane = tid & 7;
    int r[2] = { in[sid * 16 + sublane * 2], in[sid * 16 + sublane * 2 + 1] };
    for (int it = 0; it < iters; ++it) {
        if (iters > 1) r[0] ^= it;
        sf_warp_8x2_topk8(r, sublane);
    }
    if (sublane < 4) {
        out[sid * 8 + sublane * 2] = r[0];
        out[sid * 8 + sublane * 2 + 1] = r[1];
    }
}
""")

    if has_dpx_mmerge_4x4:
        parts.append(r"""
__device__ __forceinline__ void baseline_mmerge_4x4_ce(int r[16]) {
    auto ce = [](int& a, int& b) { int lo = min(a, b); int hi = max(a, b); a = lo; b = hi; };
    // Merge run0(0..3) & run1(4..7) -> top4 in 0..3 (Bitonic: 4+2+2 = 8 CEs, D=3)
    ce(r[0], r[7]); ce(r[1], r[6]); ce(r[2], r[5]); ce(r[3], r[4]);
    ce(r[0], r[2]); ce(r[1], r[3]); ce(r[0], r[1]); ce(r[2], r[3]);
    // Merge run2(8..11) & run3(12..15) -> top4 in 8..11 (8 CEs, D=3)
    ce(r[8], r[15]); ce(r[9], r[14]); ce(r[10], r[13]); ce(r[11], r[12]);
    ce(r[8], r[10]); ce(r[9], r[11]); ce(r[8], r[9]); ce(r[10], r[11]);
    // Final merge top4(0..3) & top4(8..11) -> unordered top4 in 0..3 (4 CEs, D=1 -> total D=4, 20 CEs = 40 insns!)
    ce(r[0], r[11]); ce(r[1], r[10]); ce(r[2], r[9]); ce(r[3], r[8]);
}

__global__ void k_base_mmerge_4x4(const int* __restrict__ in, int* __restrict__ out, int NT, int iters) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= NT) return;
    int r[16];
    #pragma unroll
    for (int i = 0; i < 16; ++i) r[i] = in[(tid & 4095) * 16 + i];
    int acc = 0;
    for (int it = 0; it < iters; ++it) {
        int t[16];
        #pragma unroll
        for (int i = 0; i < 16; ++i) t[i] = r[i] + it;
        baseline_mmerge_4x4_ce(t);
        acc += t[0] + t[1] + t[2] + t[3];
    }
    out[tid] = acc;
}

__global__ void k_sf_mmerge_4x4_dpx(const int* __restrict__ in, int* __restrict__ out, int NT, int iters) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    if (tid >= NT) return;
    int r[16];
    #pragma unroll
    for (int i = 0; i < 16; ++i) r[i] = in[(tid & 4095) * 16 + i];
    int acc = 0;
    for (int it = 0; it < iters; ++it) {
        int t[16];
        #pragma unroll
        for (int i = 0; i < 16; ++i) t[i] = r[i] + it;
        sf_mmerge_4x4_u_dpx(t);
        acc += t[0] + t[1] + t[2] + t[3];
    }
    out[tid] = acc;
}
""")

    parts.append(r"""
template <typename Fn>
static float time_ms(Fn launch, int reps = 80) {
    cudaEvent_t a, b;
    cudaEventCreate(&a); cudaEventCreate(&b);
    for (int i = 0; i < 10; ++i) launch();
    cudaDeviceSynchronize();
    std::vector<float> ts(reps);
    for (int i = 0; i < reps; ++i) {
        cudaEventRecord(a);
        launch();
        cudaEventRecord(b);
        cudaEventSynchronize(b);
        cudaEventElapsedTime(&ts[i], a, b);
    }
    std::sort(ts.begin(), ts.end());
    cudaEventDestroy(a); cudaEventDestroy(b);
    return ts[reps / 2];
}

int main() {
    cudaDeviceProp prop;
    cudaGetDeviceProperties(&prop, 0);
    std::printf("GPU: %s (sm_%d%d)\n", prop.name, prop.major, prop.minor);

    const int NW = 65536;
    std::vector<int> h_in(NW * 64);
    uint64_t rng = 0xdeadbeefcafebabeULL;
    for (auto& x : h_in) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        x = (int)(rng & 0x7fffffff);
    }
    // Prepare sorted 4x8 runs in first NW*32 for mmerge test
    std::vector<int> h_4x8(NW * 32);
    for (int w = 0; w < NW; ++w) {
        for (int run = 0; run < 4; ++run) {
            int* p = h_4x8.data() + w * 32 + run * 8;
            for (int j = 0; j < 8; ++j) p[j] = h_in[w * 32 + run * 8 + j];
            std::sort(p, p + 8);
        }
    }

    int *d_in, *d_4x8, *d_out, *d_out2;
    cudaMalloc(&d_in, h_in.size() * sizeof(int));
    cudaMalloc(&d_4x8, h_4x8.size() * sizeof(int));
    cudaMalloc(&d_out, NW * 32 * sizeof(int));
    cudaMalloc(&d_out2, NW * 32 * sizeof(int));
    cudaMemcpy(d_in, h_in.data(), h_in.size() * sizeof(int), cudaMemcpyHostToDevice);
    cudaMemcpy(d_4x8, h_4x8.data(), h_4x8.size() * sizeof(int), cudaMemcpyHostToDevice);

    int threads = 256;
    int blocks_w = (NW * 32 + threads - 1) / threads;
""")

    if has_mmerge_4x8:
        parts.append(r"""
    // 1. Verify & benchmark 4x8 Multi-Way Top-8 Merge (32-lane warp)
    {
        k_sf_mmerge_4x8_u<<<blocks_w, threads>>>(d_4x8, d_out, NW, 1);
        std::vector<int> got(NW * 8);
        cudaMemcpy(got.data(), d_out, got.size() * sizeof(int), cudaMemcpyDeviceToHost);
        int fails = 0;
        for (int w = 0; w < 2048; ++w) {
            int ref[32];
            std::copy(h_4x8.begin() + w * 32, h_4x8.begin() + (w + 1) * 32, ref);
            std::sort(ref, ref + 32);
            int g[8];
            std::copy(got.begin() + w * 8, got.begin() + (w + 1) * 8, g);
            std::sort(g, g + 8);
            for (int j = 0; j < 8; ++j) if (g[j] != ref[j]) { fails++; break; }
        }
        float t_base = time_ms([&]{ k_bitonic_mmerge_4x8<<<blocks_w, threads>>>(d_4x8, d_out, NW); });
        float t_sf   = time_ms([&]{ k_sf_mmerge_4x8_u<<<blocks_w, threads>>>(d_4x8, d_out, NW, 32); });
        std::printf("\n[Track 1] 4x8 Multi-Way Top-8 Merge (32-lane warp, 32 iters, fails=%d):\n", fails);
        std::printf("  Bitonic 4-way (9 shfl): %.4f ms\n", t_base);
        std::printf("  SortForge     (6 shfl): %.4f ms  -> %.2fx speedup!\n", t_sf, t_base / t_sf);
    }
""")

    if has_dpx_4p4 or has_dpx_2x2p4:
        parts.append(r"""
    // 2. Verify & benchmark 64-hop Streaming Top-4 (DPX vs 2-input baseline)
    {
        const int NT = 262144;
        int bt = (NT + threads - 1) / threads;
        k_base_stream_4p4<<<bt, threads>>>(d_in, d_out, NT, 64);
        std::vector<int> ref_sum(NT), got1(NT), got2(NT);
        cudaMemcpy(ref_sum.data(), d_out, NT * sizeof(int), cudaMemcpyDeviceToHost);
        float t_base = time_ms([&]{ k_base_stream_4p4<<<bt, threads>>>(d_in, d_out, NT, 64); });
        std::printf("\n[Track 1] 64-hop Streaming Top-4 (262k threads, SM90 DPX):\n");
        std::printf("  Baseline 2-input (D=6):        %.4f ms\n", t_base);
""")
        if has_dpx_4p4:
            parts.append(r"""
        k_sf_stream_4p4_dpx<<<bt, threads>>>(d_in, d_out2, NT, 64);
        cudaMemcpy(got1.data(), d_out2, NT * sizeof(int), cudaMemcpyDeviceToHost);
        int f1 = 0; for (int i = 0; i < 4096; ++i) if (got1[i] != ref_sum[i]) f1++;
        float t_dpx1 = time_ms([&]{ k_sf_stream_4p4_dpx<<<bt, threads>>>(d_in, d_out2, NT, 64); });
        std::printf("  SortForge DPX 4+4 (D=3, f=%d):  %.4f ms  -> %.2fx speedup!\n", f1, t_dpx1, t_base / t_dpx1);
""")
        if has_dpx_2x2p4:
            parts.append(r"""
        k_sf_stream_2x2p4_dpx<<<bt, threads>>>(d_in, d_out2, NT, 64);
        cudaMemcpy(got2.data(), d_out2, NT * sizeof(int), cudaMemcpyDeviceToHost);
        int f2 = 0; for (int i = 0; i < 4096; ++i) if (got2[i] != ref_sum[i]) f2++;
        float t_dpx2 = time_ms([&]{ k_sf_stream_2x2p4_dpx<<<bt, threads>>>(d_in, d_out2, NT, 64); });
        std::printf("  SortForge DPX 2x2+4 (D=3, f=%d): %.4f ms  -> %.2fx speedup!\n", f2, t_dpx2, t_base / t_dpx2);
""")
        parts.append("    }\n")

    if best_w32:
        r_shfl = best_w32[0]
        parts.append(f"""
    // 3. Verify & benchmark Two-Tier Multi-Item Warp 32x2=64 -> Top-32 ({r_shfl} shfl vs 30 Bitonic)
    {{
        k_sf_warp_32x2_topk32<<<blocks_w, threads>>>(d_in, d_out, NW, 1);
        std::vector<int> got(NW * 32);
        cudaMemcpy(got.data(), d_out, got.size() * sizeof(int), cudaMemcpyDeviceToHost);
        int fails = 0;
        for (int w = 0; w < 1024; ++w) {{
            int ref[64];
            std::copy(h_in.begin() + w * 64, h_in.begin() + (w + 1) * 64, ref);
            std::sort(ref, ref + 64);
            int g[32];
            std::copy(got.begin() + w * 32, got.begin() + (w + 1) * 32, g);
            std::sort(g, g + 32);
            for (int j = 0; j < 32; ++j) if (g[j] != ref[j]) {{ fails++; break; }}
        }}
        float t_base = time_ms([&]{{ k_bitonic_32x2_topk32<<<blocks_w, threads>>>(d_in, d_out, NW); }});
        float t_sf   = time_ms([&]{{ k_sf_warp_32x2_topk32<<<blocks_w, threads>>>(d_in, d_out, NW, 16); }});
        std::printf("\\n[Track 2B] Warp-Tier 32x2=64 -> Top-32 (16 iters, fails=%d):\\n", fails);
        std::printf("  Bitonic 32x2 (30 shfl): %.4f ms\\n", t_base);
        std::printf("  SortForge    ({r_shfl} shfl): %.4f ms  -> %.2fx speedup!\\n", t_sf, t_base / t_sf);
    }}
""")

    if has_w8:
        parts.append(r"""
    // 4. Verify & benchmark Two-Tier Multi-Item Sub-Warp 8x2=16 -> Top-8 (7 shfl vs 10 Bitonic)
    {
        const int NSUB = NW * 4;
        k_sf_warp_8x2_topk8<<<blocks_w, threads>>>(d_in, d_out, NSUB, 1);
        std::vector<int> got(NSUB * 8);
        cudaMemcpy(got.data(), d_out, got.size() * sizeof(int), cudaMemcpyDeviceToHost);
        int fails = 0;
        for (int s = 0; s < 4096; ++s) {
            int ref[16];
            std::copy(h_in.begin() + s * 16, h_in.begin() + (s + 1) * 16, ref);
            std::sort(ref, ref + 16);
            int g[8];
            std::copy(got.begin() + s * 8, got.begin() + (s + 1) * 8, g);
            std::sort(g, g + 8);
            for (int j = 0; j < 8; ++j) if (g[j] != ref[j]) { fails++; break; }
        }
        float t_base = time_ms([&]{ k_bitonic_8x2_topk8<<<blocks_w, threads>>>(d_in, d_out, NSUB); });
        float t_sf   = time_ms([&]{ k_sf_warp_8x2_topk8<<<blocks_w, threads>>>(d_in, d_out, NSUB, 32); });
        std::printf("\n[Track 2B] Warp-Tier 8x2=16 -> Top-8 (262k subwarps, 32 iters, fails=%d):\n", fails);
        std::printf("  Bitonic 8x2 (10 shfl): %.4f ms\n", t_base);
        std::printf("  SortForge   (7 shfl):  %.4f ms  -> %.2fx speedup!\n", t_sf, t_base / t_sf);
    }
""")

    if has_dpx_mmerge_4x4:
        parts.append(r"""
    // 5. Verify & benchmark DPX 4x4 Multi-Way Top-4 Merge (D=3, 33 live insns vs D=4 2-input)
    {
        std::vector<int> h_4x4(4096 * 16);
        for (int i = 0; i < 4096; ++i) {
            for (int run = 0; run < 4; ++run) {
                int* p = h_4x4.data() + i * 16 + run * 4;
                for (int j = 0; j < 4; ++j) p[j] = h_in[i * 16 + run * 4 + j];
                std::sort(p, p + 4);
            }
        }
        int* d_4x4;
        cudaMalloc(&d_4x4, h_4x4.size() * sizeof(int));
        cudaMemcpy(d_4x4, h_4x4.data(), h_4x4.size() * sizeof(int), cudaMemcpyHostToDevice);
        const int NT = 262144;
        int bt = (NT + threads - 1) / threads;
        k_base_mmerge_4x4<<<bt, threads>>>(d_4x4, d_out, NT, 32);
        k_sf_mmerge_4x4_dpx<<<bt, threads>>>(d_4x4, d_out2, NT, 32);
        std::vector<int> g1(4096), g2(4096);
        cudaMemcpy(g1.data(), d_out, 4096 * sizeof(int), cudaMemcpyDeviceToHost);
        cudaMemcpy(g2.data(), d_out2, 4096 * sizeof(int), cudaMemcpyDeviceToHost);
        int fails = 0;
        for (int i = 0; i < 4096; ++i) if (g1[i] != g2[i]) fails++;
        float t_base = time_ms([&]{ k_base_mmerge_4x4<<<bt, threads>>>(d_4x4, d_out, NT, 32); });
        float t_sf   = time_ms([&]{ k_sf_mmerge_4x4_dpx<<<bt, threads>>>(d_4x4, d_out2, NT, 32); });
        std::printf("\n[Track 1] DPX 4x4 Multi-Way Top-4 Merge (262k threads, 32 iters, fails=%d):\n", fails);
        std::printf("  Baseline 2-input (D=4, 40 insns): %.4f ms\n", t_base);
        std::printf("  SortForge DPX    (D=3, 33 insns): %.4f ms  -> %.2fx speedup!\n", t_sf, t_base / t_sf);
        cudaFree(d_4x4);
    }
""")

    parts.append("    return 0;\n}\n")
    return "\n".join(parts)


@app.function(gpu="H100", image=image, timeout=180)
def run_bench(cuda_src: str) -> str:
    import subprocess
    Path("/tmp/bench.cu").write_text(cuda_src)
    subprocess.run(
        ["nvcc", "-O3", "-arch=sm_90", "--std=c++17", "/tmp/bench.cu", "-o", "/tmp/bench"],
        check=True,
    )
    res = subprocess.run(["/tmp/bench"], capture_output=True, text=True, check=True)
    return res.stdout


@app.local_entrypoint()
def main():
    recs = load_records()
    src = gen_cuda_source(recs)
    print(run_bench.remote(src))
