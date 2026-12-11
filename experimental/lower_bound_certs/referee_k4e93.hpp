#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>

namespace refk4e {

static constexpr int NB93 = 93;

static inline double xlog2x(double x) {
    if (x <= 1e-300) return 0.0;
    return -x * std::log2(x);
}

static inline double h2(double x) {
    return xlog2x(x) + xlog2x(1.0 - x);
}

static inline void eval_basis_93(double f0, double f1, double f2, double* out) {
    f0 = std::min(1.0, std::max(0.0, f0));
    f1 = std::min(1.0, std::max(f0, f1));
    f2 = std::min(1.0, std::max(f1, f2));
    const double w0 = f0;
    const double w1 = std::max(0.0, f1 - f0);
    const double w2 = std::max(0.0, f2 - f1);
    const double w3 = std::max(0.0, 1.0 - f2);
    const double H4 = xlog2x(w0) + xlog2x(w1) + xlog2x(w2) + xlog2x(w3);
    const double h0 = h2(f0), h1 = h2(f1), h2v = h2(f2);
    const double Hout = h0 + h2v;
    const double Hmid = h1;
    const double H12 = h2(w1 + w2);
    const double hw1 = h2(w1), hw2 = h2(w2);
    const double Hw12 = hw1 + hw2;
    const double d1o = w0*w1 + w2*w3;
    const double d1m = w1*w2;
    const double d2 = w0*w2 + w1*w3;
    const double d3 = w0*w3;
    const double sm = w1 + w2;
    const double sm2 = sm*sm;
    const double u0 = f0*(1.0-f0), u1 = f1*(1.0-f1), u2 = f2*(1.0-f2);

    int idx = 0;
    out[idx++] = H4;
    out[idx++] = Hout;
    out[idx++] = Hmid;
    out[idx++] = H12;
    out[idx++] = Hw12;
    out[idx++] = H4 * sm;
    out[idx++] = H4 * sm2;
    out[idx++] = H4 * d3;
    out[idx++] = H4 * d1o;
    out[idx++] = H4 * d1m;
    out[idx++] = H4 * d2;
    out[idx++] = Hout * sm;
    out[idx++] = Hout * sm2;
    out[idx++] = Hout * d3;
    out[idx++] = Hout * d1m;
    out[idx++] = Hmid * sm;
    out[idx++] = Hmid * sm2;
    out[idx++] = Hmid * d3;
    out[idx++] = Hmid * d1o;
    out[idx++] = H12 * sm;
    out[idx++] = H12 * d3;
    out[idx++] = H12 * d1o;
    out[idx++] = H12 * d1m;
    out[idx++] = Hw12 * sm;
    out[idx++] = Hw12 * d3;
    out[idx++] = h0*u0 + h2v*u2;
    out[idx++] = h1*u1;
    out[idx++] = h0*u2 + h2v*u0;
    out[idx++] = h0*w1 + h2v*w2;
    out[idx++] = h0*w2 + h2v*w1;
    out[idx++] = hw1*w0 + hw2*w3;
    out[idx++] = hw1*w2 + hw2*w1;
    out[idx++] = h0*h2v;
    out[idx++] = h1*(h0 + h2v);
    out[idx++] = hw1*hw2;

    double p0[8], p1[8], p2[8], p3[8];
    p0[0]=1.0; p1[0]=1.0; p2[0]=1.0; p3[0]=1.0;
    for (int k = 1; k <= 7; ++k) {
        p0[k] = p0[k-1]*w0; p1[k] = p1[k-1]*w1;
        p2[k] = p2[k-1]*w2; p3[k] = p3[k-1]*w3;
    }
    for (int a = 0; a <= 7; ++a) {
        for (int b = 0; b <= 7 - a; ++b) {
            for (int c = 0; c <= 7 - a - b; ++c) {
                int d = 7 - a - b - c;
                if (a == 7 || b == 7 || c == 7 || d == 7) continue;
                bool keep = false;
                if (a < d) keep = true;
                else if (a == d && b < c) keep = true;
                if (keep) {
                    out[idx++] = p0[a]*p1[b]*p2[c]*p3[d] + p0[d]*p1[c]*p2[b]*p3[a];
                }
            }
        }
    }
}

static inline double eval_H93(double f0, double f1, double f2, const double* w) {
    double b[NB93];
    eval_basis_93(f0, f1, f2, b);
    double s = 0.0;
    for (int i = 0; i < NB93; ++i) s += b[i] * w[i];
    return s;
}

static inline double ub_pair(double f, double a_fwd, double a_rev) {
    f = std::min(1.0, std::max(0.0, f));
    double b1 = (f <= 0.0) ? 0.0 : ((f >= 1.0) ? 1.0 : std::pow(f, a_fwd));
    double b2 = (f <= 0.0) ? 0.0 : ((f >= 1.0) ? 1.0 : 1.0 - std::pow(1.0 - f, a_rev));
    return std::min(b1, b2);
}

static inline double lb_pair_inv(double f_lo, double a_fwd, double a_rev) {
    f_lo = std::min(1.0, std::max(0.0, f_lo));
    if (f_lo <= 0.0) return 0.0;
    if (f_lo >= 1.0) return 1.0;
    double b1 = std::pow(f_lo, 1.0 / a_fwd);
    double b2 = 1.0 - std::pow(1.0 - f_lo, 1.0 / a_rev);
    return std::max(b1, b2);
}

static inline bool in_lens_k4(double f0, double f1, double f2, const double exps[6], double tol = 1e-12) {
    if (f0 < -tol || f1 < f0 - tol || f2 < f1 - tol || f2 > 1.0 + tol) return false;
    if (f1 > ub_pair(f2, exps[2], exps[3]) + tol) return false;
    if (f0 > ub_pair(f1, exps[0], exps[1]) + tol) return false;
    if (f0 > ub_pair(f2, exps[4], exps[5]) + tol) return false;
    return true;
}

static inline bool fkg_4x4(double p0, double p1, double p2,
                           double q0, double q1, double q2,
                           double g0, double g1, double g2,
                           double& cost_out, double eps = 1e-11) {
    if (g0 < p0 * q0 - eps || g1 < p1 * q1 - eps || g2 < p2 * q2 - eps) return false;
    if (g0 > std::min(p0, q0) + eps || g1 > std::min(p1, q1) + eps || g2 > std::min(p2, q2) + eps) return false;
    if (g0 < -eps || g0 > g1 + eps || g1 > g2 + eps || g2 > 1.0 + eps) return false;
    if (1.0 - p2 - q2 + g2 < -eps) return false;

    const double L01 = std::max({p0 * q1, g0, g1 - (p1 - p0)});
    const double L12 = std::max({p1 * q2, g1, g2 - (p2 - p1)});
    const double L10 = std::max({q0 * p1, g0, g1 - (q1 - q0)});
    const double L21 = std::max({q1 * p2, g1, g2 - (q2 - q1)});

    if (L01 > p0 + eps || L12 > p1 + eps || L10 > q0 + eps || L21 > q1 + eps) return false;

    const double SU = std::max(L01 + L12, g1 + p0 * q2);
    const double SL = std::max(L10 + L21, g1 + q0 * p2);

    if (SU > p0 + p1 + eps || SL > q0 + q1 + eps) return false;
    if (SU + SL > g0 + 2.0 * g1 + g2 + eps) return false;

    const double u1_min = std::max(L01, SU - p1);
    const double u1_max = std::min(p0, SU - L12);
    const double v1_min = std::max(L10, SL - q1);
    const double v1_max = std::min(q0, SL - L21);

    if (u1_min > u1_max + eps || v1_min > v1_max + eps) return false;
    if (u1_min + v1_min > g0 + g1 + eps) return false;
    if (u1_max + v1_max < SU + SL - g1 - g2 - eps) return false;

    cost_out = p2 + q2 - 2.0 * (g0 + g1 + g2) + SU + SL;
    if (cost_out < 0.0 && cost_out > -1e-11) cost_out = 0.0;
    return true;
}

static inline bool make_G_td(const double p[3], const double q[3], const double exps[6],
                             double t0, double t1, double t2, double g[3]) {
    double lo2 = p[2] * q[2], hi2 = std::min(p[2], q[2]);
    if (lo2 > hi2 + 1e-13) return false;
    g[2] = lo2 + t2 * std::max(0.0, hi2 - lo2);

    double fmin2 = p[2] + q[2] - g[2];
    double lo1 = std::max(p[1] * q[1], p[1] + q[1] - ub_pair(fmin2, exps[2], exps[3]));
    double hi1 = std::min({p[1], q[1], ub_pair(g[2], exps[2], exps[3])});
    if (lo1 > hi1 + 1e-13) return false;
    g[1] = lo1 + t1 * std::max(0.0, hi1 - lo1);

    double fmin1 = p[1] + q[1] - g[1];
    double ub_min0 = std::min(ub_pair(fmin1, exps[0], exps[1]), ub_pair(fmin2, exps[4], exps[5]));
    double ub_max0 = std::min(ub_pair(g[1], exps[0], exps[1]), ub_pair(g[2], exps[4], exps[5]));
    double lo0 = std::max(p[0] * q[0], p[0] + q[0] - ub_min0);
    double hi0 = std::min({p[0], q[0], ub_max0});
    if (lo0 > hi0 + 1e-13) return false;
    g[0] = lo0 + t0 * std::max(0.0, hi0 - lo0);
    return true;
}

static inline bool make_G_bu(const double p[3], const double q[3], const double exps[6],
                             double t0, double t1, double t2, double g[3]) {
    double lo0 = p[0] * q[0], hi0 = std::min(p[0], q[0]);
    if (lo0 > hi0 + 1e-13) return false;
    g[0] = lo0 + t0 * std::max(0.0, hi0 - lo0);

    double fmin0 = p[0] + q[0] - g[0];
    double lo1 = std::max(p[1] * q[1], lb_pair_inv(g[0], exps[0], exps[1]));
    double hi1 = std::min({p[1], q[1], p[1] + q[1] - lb_pair_inv(fmin0, exps[0], exps[1])});
    if (lo1 > hi1 + 1e-13) return false;
    g[1] = lo1 + t1 * std::max(0.0, hi1 - lo1);

    double fmin1 = p[1] + q[1] - g[1];
    double lb_max2 = std::max(lb_pair_inv(g[1], exps[2], exps[3]), lb_pair_inv(g[0], exps[4], exps[5]));
    double lb_min2 = std::max(lb_pair_inv(fmin1, exps[2], exps[3]), lb_pair_inv(fmin0, exps[4], exps[5]));
    double lo2 = std::max(p[2] * q[2], lb_max2);
    double hi2 = std::min({p[2], q[2], p[2] + q[2] - lb_min2});
    if (lo2 > hi2 + 1e-13) return false;
    g[2] = lo2 + t2 * std::max(0.0, hi2 - lo2);
    return true;
}

} // namespace refk4e
