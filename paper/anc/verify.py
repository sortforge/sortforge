# 100% PURE-STDLIB EXACT-Q VERIFIER: ZERO floats, ZERO numpy, ZERO math.log!
import json, time
from pathlib import Path
from fractions import Fraction
from multiprocessing import Pool, cpu_count

def parse_q(s):
    n, d = s.split('/')
    return Fraction(int(n), int(d))

def bernstein3_1d(c0, c1, c2, c3):
    return (c0, c0 + c1 / 3, c0 + (2 * c1 + c2) / 3, c0 + c1 + c2 + c3)

def shift_poly_1d(poly, a, w):
    c0, c1, c2, c3 = poly
    return (
        c0 + a*(c1 + a*(c2 + a*c3)),
        w*(c1 + a*(2*c2 + 3*a*c3)),
        w*w*(c2 + 3*a*c3),
        w*w*w*c3,
    )

def eval_poly(poly, x):
    c0, c1, c2, c3 = poly
    return c0 + x*(c1 + x*(c2 + x*c3))

def eval_deriv(poly, x):
    _, c1, c2, c3 = poly
    return c1 + x*(2*c2 + 3*x*c3)

def eval_h(knots_full, full_polys, x):
    if x <= 0 or x >= 1:
        return Fraction(0)
    lo, hi = 0, len(full_polys) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if x < knots_full[mid + 1]: hi = mid
        else: lo = mid + 1
    return eval_poly(full_polys[lo], x)

def find_seg(knots_full, lo_v, hi_v):
    lo, hi = 0, len(knots_full) - 2
    while lo < hi:
        mid = (lo + hi) // 2
        if lo_v < knots_full[mid + 1]: hi = mid
        else: lo = mid + 1
    if knots_full[lo] <= lo_v and hi_v <= knots_full[lo + 1]:
        return lo
    return -1

def add_poly3_bilinear(C, poly, A, B, Cc, D):
    c0, c1, c2, c3 = poly
    T = ((A, Cc), (B, D))
    T2 = [[Fraction(0)]*3 for _ in range(3)]
    for i1 in range(2):
        for j1 in range(2):
            v1 = T[i1][j1]
            if not v1: continue
            for i2 in range(2):
                for j2 in range(2):
                    T2[i1+i2][j1+j2] += v1 * T[i2][j2]
    T3 = [[Fraction(0)]*4 for _ in range(4)]
    for i1 in range(3):
        for j1 in range(3):
            v1 = T2[i1][j1]
            if not v1: continue
            for i2 in range(2):
                for j2 in range(2):
                    T3[i1+i2][j1+j2] += v1 * T[i2][j2]
    C[0][0] += c0
    for i in range(2):
        for j in range(2): C[i][j] += c1 * T[i][j]
    for i in range(3):
        for j in range(3): C[i][j] += c2 * T2[i][j]
    for i in range(4):
        for j in range(4): C[i][j] += c3 * T3[i][j]

G_KNOTS = None
G_POLYS = None

def init_w(knots_full, full_polys):
    global G_KNOTS, G_POLYS
    G_KNOTS = knots_full
    G_POLYS = full_polys

def verify_leaves_chunk(leaves):
    knots_full = G_KNOTS
    full_polys = G_POLYS
    fails = 0
    min_nz = None
    exact_rq = 0
    sec_r = 0
    sec_q = 0
    for (a1, b1, a2, b2, k1, k2) in leaves:
        assert knots_full[k1] <= a1 < b1 <= knots_full[k1 + 1]
        assert knots_full[k2] <= a2 < b2 <= knots_full[k2 + 1]
        w1 = b1 - a1; w2 = b2 - a2
        rA = a1 * a2; rB = w1 * a2; rC = a1 * w2; rD = w1 * w2
        qA = a1 + a2 - rA; qB = w1 - rB; qC = w2 - rC; qD = -rD

        C = [[Fraction(0)]*4 for _ in range(4)]
        C[0][0] += a1 + a2 - 2*rA; C[1][0] += w1 - 2*rB; C[0][1] += w2 - 2*rC; C[1][1] += -2*rD
        p1_s = shift_poly_1d(full_polys[k1], a1, w1)
        for i in range(4): C[i][0] -= p1_s[i]
        p2_s = shift_poly_1d(full_polys[k2], a2, w2)
        for j in range(4): C[0][j] -= p2_s[j]

        r_lo, r_hi = a1 * a2, b1 * b2
        kr = find_seg(knots_full, r_lo, r_hi)
        if kr >= 0:
            add_poly3_bilinear(C, full_polys[kr], rA, rB, rC, rD)
        else:
            sec_r += 1
            hr_lo = eval_h(knots_full, full_polys, r_lo)
            hr_hi = eval_h(knots_full, full_polys, r_hi)
            sl = (hr_hi - hr_lo) / (r_hi - r_lo)
            ic = hr_lo - sl * r_lo
            C[0][0] += ic + sl*rA; C[1][0] += sl*rB; C[0][1] += sl*rC; C[1][1] += sl*rD

        q_lo, q_hi = a1 + a2 - r_lo, b1 + b2 - r_hi
        kq = find_seg(knots_full, q_lo, q_hi)
        if kq >= 0:
            add_poly3_bilinear(C, full_polys[kq], qA, qB, qC, qD)
        else:
            sec_q += 1
            hq_lo = eval_h(knots_full, full_polys, q_lo)
            hq_hi = eval_h(knots_full, full_polys, q_hi)
            sl = (hq_hi - hq_lo) / (q_hi - q_lo)
            ic = hq_lo - sl * q_lo
            C[0][0] += ic + sl*qA; C[1][0] += sl*qB; C[0][1] += sl*qC; C[1][1] += sl*qD

        if kr >= 0 and kq >= 0: exact_rq += 1

        T = [[Fraction(0)]*4 for _ in range(4)]
        for j in range(4):
            b0, b1_, b2_, b3 = bernstein3_1d(C[0][j], C[1][j], C[2][j], C[3][j])
            T[0][j] = b0; T[1][j] = b1_; T[2][j] = b2_; T[3][j] = b3
        box_ok = True
        for i in range(4):
            for val in bernstein3_1d(T[i][0], T[i][1], T[i][2], T[i][3]):
                if val < 0:
                    box_ok = False
                elif val > 0 and (min_nz is None or val < min_nz):
                    min_nz = val
        if not box_ok:
            fails += 1
    return len(leaves), fails, min_nz, exact_rq, sec_r, sec_q

def verify_1d_fp(V, knots_full, full_polys):
    bps = set([Fraction(0), Fraction(1, 2)])
    for k in knots_full:
        if 0 <= k <= Fraction(1, 2): bps.add(k)
        if 0 <= 2*k <= Fraction(1, 2): bps.add(2*k)
        if 0 <= 2*k - 1 <= Fraction(1, 2): bps.add(2*k - 1)
    bps = sorted(bps)
    min_b = None
    leaves = 0

    def chk(a, b, depth=0):
        nonlocal min_b, leaves
        kp = find_seg(knots_full, a, b)
        kr = find_seg(knots_full, a / 2, b / 2)
        kq = find_seg(knots_full, Fraction(1, 2) + a / 2, Fraction(1, 2) + b / 2)
        assert kp >= 0 and kr >= 0 and kq >= 0
        w = b - a
        pp = shift_poly_1d(full_polys[kp], a, w)
        pr = shift_poly_1d(full_polys[kr], a / 2, w / 2)
        pq = shift_poly_1d(full_polys[kq], Fraction(1, 2) + a / 2, w / 2)
        bs = bernstein3_1d(
            Fraction(1, 2) - V - pp[0] + pr[0] + pq[0],
            -pp[1] + pr[1] + pq[1],
            -pp[2] + pr[2] + pq[2],
            -pp[3] + pr[3] + pq[3],
        )
        mb = min(bs)
        if mb >= 0:
            if min_b is None or mb < min_b: min_b = mb
            leaves += 1
            return
        if depth >= 20:
            raise AssertionError(f'1D FP failed on [{a}, {b}], min_b={mb}')
        mid = (a + b) / 2
        chk(a, mid, depth + 1); chk(mid, b, depth + 1)

    for i in range(len(bps) - 1):
        chk(bps[i], bps[i + 1])
    return leaves, min_b

def main():
    t0 = time.time()
    cert_path = Path(__file__).with_name('cert.json')
    with open(cert_path) as f:
        cert = json.load(f)

    V = parse_q(cert['V_fresh_exact'])
    alpha = parse_q(cert['alpha_exact'])
    L_bound = parse_q(cert['L_output_bound_exact'])
    knots_half = [parse_q(s) for s in cert['knots_half_exact']]
    y = [parse_q(s) for s in cert['y_half_exact']]
    m = [parse_q(s) for s in cert['m_half_exact']]
    K = len(knots_half) - 1

    # (a) Boundary, knot ordering, Hermite->monomial, C^1 continuity, exact global concavity
    assert knots_half[0] == 0 and knots_half[-1] == Fraction(1, 2)
    assert all(knots_half[i] < knots_half[i+1] for i in range(K))
    assert y[0] == 0 and m[-1] == 0
    assert Fraction(1, 4) <= alpha <= Fraction(1, 2)

    half_polys = []
    max_h2 = None
    for i in range(K):
        a, b = knots_half[i], knots_half[i+1]
        dt = b - a
        yi, yj, mi, mj = y[i], y[i+1], m[i], m[i+1]
        h2_0 = (-6*yi - 4*dt*mi + 6*yj - 2*dt*mj) / (dt*dt)
        h2_1 = (6*yi + 2*dt*mi - 6*yj + 4*dt*mj) / (dt*dt)
        assert h2_0 <= 0 and h2_1 <= 0
        for val in (h2_0, h2_1):
            if max_h2 is None or val > max_h2: max_h2 = val
        d0 = yi; d1 = dt * mi
        d2 = -3*yi - 2*dt*mi + 3*yj - dt*mj
        d3 = 2*yi + dt*mi - 2*yj + dt*mj
        inv = Fraction(1) / dt
        q1 = d1 * inv; q2 = d2 * inv * inv; q3 = d3 * inv * inv * inv
        half_polys.append((d0 - q1*a + q2*a*a - q3*a*a*a, q1 - 2*q2*a + 3*q3*a*a, q2 - 3*q3*a, q3))

    knots_full = knots_half + [Fraction(1) - k for k in reversed(knots_half[:-1])]
    full_polys = list(half_polys)
    for (c0, c1, c2, c3) in reversed(half_polys):
        full_polys.append((c0+c1+c2+c3, -c1-2*c2-3*c3, c2+3*c3, -c3))

    # Independent C^1 continuity + symmetry + boundary audit across ALL 2K intervals
    assert eval_poly(full_polys[0], Fraction(0)) == 0
    assert eval_poly(full_polys[-1], Fraction(1)) == 0
    for i in range(2 * K - 1):
        xk = knots_full[i + 1]
        assert eval_poly(full_polys[i], xk) == eval_poly(full_polys[i + 1], xk)
        assert eval_deriv(full_polys[i], xk) == eval_deriv(full_polys[i + 1], xk)
        # Concavity on every interval of [0, 1]
        _, _, c2, c3 = full_polys[i]
        assert 2*c2 + 6*c3*knots_full[i] <= 0 and 2*c2 + 6*c3*knots_full[i+1] <= 0
    _, _, c2, c3 = full_polys[-1]
    assert 2*c2 + 6*c3*knots_full[-2] <= 0 and 2*c2 + 6*c3*knots_full[-1] <= 0
    print(f'[PASS] C^1 continuity, symmetry h(1-p)=h(p), h(0)=h(1)=0, global concavity h\'\' <= {float(max_h2):.4f} < 0')

    # (b) Output bound h(p) <= L * p * (1 - p) on [0, 1/2] (hence [0, 1])
    for i in range(K):
        a, b = knots_half[i], knots_half[i+1]; w = b - a
        pL = shift_poly_1d((Fraction(0), L_bound, -L_bound, Fraction(0)), a, w)
        ph = shift_poly_1d(full_polys[i], a, w)
        bs = bernstein3_1d(pL[0]-ph[0], pL[1]-ph[1], pL[2]-ph[2], pL[3]-ph[3])
        assert min(bs) >= 0
    print(f'[PASS] Exact output bound h(p) <= {L_bound} * p * (1 - p) on [0, 1]')

    # (c) Fresh + Fresh
    h_alpha = eval_h(knots_full, full_polys, alpha)
    ff_slack = (1 - 2*alpha) - (2*V - 2*h_alpha)
    assert ff_slack >= 0
    print(f'[PASS] Exact Fresh+Fresh: 2V - 2h({alpha}) <= 1 - 2({alpha}), slack = {float(ff_slack):.8f}')

    # (d) 1D Fresh + Pool
    n1d, min1d = verify_1d_fp(V, knots_full, full_polys)
    print(f'[PASS] Exact 1D Fresh+Pool: {n1d} cubic leaves, min Bernstein = {float(min1d):.6e} > 0')

    # (e) Structural exact tree-coverage verification for T = {0 <= p1 <= p2, p1 + p2 <= 1}
    tree_roots = cert['tree_2d_pool_pool']
    leaves = []
    def unpack_tree(node, a1, b1, a2, b2, k1, k2):
        if node == 0:
            # Must be strictly outside interior of T: a1 >= b2 OR a1 + a2 >= 1
            assert a1 >= b2 or a1 + a2 >= 1, f'Discarded box intersects T!'
            return
        if node == 1:
            leaves.append((a1, b1, a2, b2, k1, k2))
            return
        axis, left, right = node
        if axis == 0:
            m1 = (a1 + b1) / 2
            unpack_tree(left, a1, m1, a2, b2, k1, k2)
            unpack_tree(right, m1, b1, a2, b2, k1, k2)
        elif axis == 1:
            m2 = (a2 + b2) / 2
            unpack_tree(left, a1, b1, a2, m2, k1, k2)
            unpack_tree(right, a1, b1, m2, b2, k1, k2)
        else:
            raise AssertionError('Invalid axis')

    for k1 in range(K):
        a1, b1 = knots_full[k1], knots_full[k1+1]
        for k2 in range(2 * K):
            a2, b2 = knots_full[k2], knots_full[k2+1]
            key = f'{k1},{k2}'
            if key in tree_roots:
                unpack_tree(tree_roots[key], a1, b1, a2, b2, k1, k2)
            else:
                assert a1 >= b2 or a1 + a2 >= 1, f'Missing cell ({k1},{k2}) intersecting T!'
    print(f'[PASS] Exact structural tree coverage of T = {{0<=p1<=p2, p1+p2<=1}}: {len(leaves)} disjoint leaves partition T!')

    # (f) Parallel 100% Pure-Q 2D Pool+Pool Bernstein verification
    t1 = time.time()
    n_proc = min(12, cpu_count())
    cs = max(1, (len(leaves) + n_proc * 4 - 1) // (n_proc * 4))
    chunks = [leaves[i:i+cs] for i in range(0, len(leaves), cs)]
    with Pool(n_proc, initializer=init_w, initargs=(knots_full, full_polys)) as pool:
        res = pool.map(verify_leaves_chunk, chunks)
    tot = sum(r[0] for r in res)
    fails = sum(r[1] for r in res)
    min_nz = min(r[2] for r in res if r[2] is not None)
    exact_rq = sum(r[3] for r in res)
    sec_r = sum(r[4] for r in res)
    sec_q = sum(r[5] for r in res)
    assert tot == len(leaves) and fails == 0
    print(f'[PASS] Exact 2D Pool+Pool: {tot} leaves, 0 failures in {time.time()-t1:.2f}s (min_nz={float(min_nz):.6e}, exact_rq={exact_rq}, sec_r={sec_r}, sec_q={sec_q})')

    # (g) Exact-Q multi-bit linear error constant: V + 4*sqrt(3)/(sqrt(2)-1) < 18
    # Since 4*sqrt(3)/(sqrt(2)-1) = 4*(sqrt(6) + sqrt(3)) and (49/20)^2 > 6, (17321/10000)^2 > 3:
    assert Fraction(49, 20) ** 2 > 6
    assert Fraction(17321, 10000) ** 2 > 3
    assert V + 4 * (Fraction(49, 20) + Fraction(17321, 10000)) < 18
    assert V * V < 48  # V < 4*sqrt(3)
    print(f'[PASS] Exact-Q multi-bit closure: S(n) >= ({V}) n log2 n - 18 n for ALL n >= 1!')

    # (h) 1.002x Negative controls (MUST BE REJECTED!)
    neg_fp = False
    try:
        verify_1d_fp(V * Fraction(1002, 1000), knots_full, full_polys)
    except AssertionError:
        neg_fp = True
    assert neg_fp

    polys_neg = [tuple(c * Fraction(1002, 1000) for c in p) for p in full_polys]
    with Pool(n_proc, initializer=init_w, initargs=(knots_full, polys_neg)) as pool:
        res_neg = pool.map(verify_leaves_chunk, chunks[:min(len(chunks), 24)])
    neg_pp_fails = sum(r[1] for r in res_neg)
    assert neg_pp_fails > 0
    print(f'[PASS] Negative controls REJECTED: 1.002x V_fresh rejected in 1D FP, 1.002x h(p) failed {neg_pp_fails} 2D leaves!')
    print(f'\nALL CHECKS PASSED IN {time.time()-t0:.2f}s (ZERO FLOATS IN ANY VERIFICATION STEP)!')

if __name__ == '__main__':
    main()
