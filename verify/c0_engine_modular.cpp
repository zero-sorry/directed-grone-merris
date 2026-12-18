// Engine III (SUPPLEMENT_PART_II.md, Section 11.3): exact sign certificate for the coefficients of
//
//      c_0^{(k)}(a, b) = det( s(a) I_N - L~(a - b)^{[k]} ),   N = C(n-1, k),
//
// restricted to one arc support at a time, for any 3 <= n <= 7 and 1 <= k <= n-2.  It is used for the
// single-engine exploratory scan at n = 7 (all source-free supports with 7 or 8 arcs at k = 2, and with 7 arcs
// at k = 3) and is validated against the n = 5 certificate of Theorem 3.
//
// Engine III shares no code with Engines I and II and uses a different algorithm:
//   1. Quotient on C^n / span(1) by eliminating vertex r (option --elim, default n-1).  For each arc e,
//      Pi_e = L~(E_e)^{[k]} is built from the definition of the additive compound and checked to be an
//      idempotent of rank rho = C(n-2, k-1).
//   2. For a support U = {e_1, ..., e_q} the polynomial G(w) = det(I + sum_e w_e Pi_e) has degree <= rho
//      in each w_e and total degree <= N, so its monomials lie in the lower set
//      Lambda = { gamma in {0..rho}^q : |gamma| <= N }.  G is evaluated modulo two primes p1, p2 ~ 2^62 at
//      every integer point gamma of Lambda by Gaussian elimination of the N x N matrix (no eigenvalue or
//      Newton-identity shortcut), then interpolated on Lambda: q-fold forward differences give the Newton
//      coefficients, and signed Stirling numbers of the first kind convert them to monomial coefficients
//      m_gamma = [w^gamma] G.  Both steps act along one axis at a time and preserve the lower set.
//   3. Since det(sigma I - X) = sum_j (-1)^j sigma^{N-j} e_j(X) and e_j(X) is the degree-j part of
//      det(I + X), with sigma = sum_e a_e and w_e = a_e - b_e:
//        [a^alpha b^beta] c_0 = sum_gamma (-1)^{|gamma|} m_gamma (N-|gamma|)!
//                                  * prod_e C(gamma_e, beta_e) (-1)^{beta_e} / (alpha_e + beta_e - gamma_e)!
//      This is separable in e for each composition t_e = alpha_e + beta_e and is applied axis by axis.
//   4. Every coefficient is recovered exactly from its two residues by the Chinese remainder theorem.
//      This is valid because |coefficient| <= per(sum_e (|Q_e| + |Pi_e|)) <= prod of its row sums
//      (expand the determinant).  For every support that product is computed exactly in 128-bit
//      integers (saturating) and compared exactly with floor(p1 p2 / 4); the largest bound is printed
//      in the SUMMARY line as an integer (max_crt_bound, with crt_limit) and, for display only, as log2.
//
// Rank box: c_0 has degree <= rank Pi_e = rho in b_e and <= rank Q_e = C(n-2,k) in a_e.  Exponents with
// beta_e > rho are never generated: the lower set Lambda is truncated at gamma_e <= rho (exact, because
// G has degree <= rho in w_e) and the transform of step 3 needs beta_e <= gamma_e.  Exponents with
// alpha_e > C(n-2,k) ARE generated, and their coefficients are checked to vanish.
//
// Built-in checks (any failure exits nonzero):
//   * Montgomery arithmetic self-test; Pi_e idempotent with trace rho; m_0 = 1.
//   * Every generated coefficient with deg a_e > C(n-2,k) for some e is 0.
//   * Bidegree sums: for every support and both primes, the sum of the full-support coefficients in
//     each bidegree equals an inclusion-exclusion over the 2^q sub-supports T of direct determinants
//     det(x|T| I - (x-1) sum_{e in T} Pi_e), x = 0..N.  This check is independent of the multivariate
//     interpolation on Lambda: it uses only these determinants and its own univariate differences and
//     Stirling conversion in x.
//   * Orbit sizes of the support classes add up to the number of labelled supports enumerated.
//   * Range guards: n, k, --elim and --arcs are validated; the dense array size is checked before any
//     multiplication that could overflow; Stirling numbers are reduced modulo p as they are generated;
//     the orbit-weighted summary counters are checked for 64/128-bit overflow.
//
// Modes:
//   --mode full                 every support with 1..N arcs (all monomials; used at n = 5 to reproduce
//                               the Theorem 3 counts)
//   --mode sourcefree --arcs q  every support with q arcs in which every vertex has in-degree >= 1
//   --mode random --arcs q --samples R --seed S
//                               R random labelled source-free supports with q arcs (sampling only)
//   --mode support --support "u>v,u>v,..."   one given support
// Output: one CLASS line per support class, then a SUMMARY line.  Exit code 0 means: every check
// passed and no negative coefficient was found; 20 = a negative coefficient; 2..10 = a failed check.
//
// Build: g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread c0_engine_modular.cpp -o c0_engine_modular
// CPU only; standard library only.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;
using i128 = __int128;

[[noreturn]] static void fail(int code, const char* msg) {
    std::fprintf(stderr, "FAILED: %s\n", msg);
    std::fflush(stdout);
    std::exit(code);
}

static std::string i128_str(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    u128 x = neg ? (u128)(-(v + 1)) + 1 : (u128)v;
    std::string s;
    while (x) { s.push_back(char('0' + (int)(x % 10))); x /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static std::string u128_str(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x) { s.push_back(char('0' + (int)(x % 10))); x /= 10; }
    std::reverse(s.begin(), s.end());
    return s;
}

static u64 binom_u64(int n, int k) {
    if (k < 0 || k > n) return 0;
    u64 r = 1;
    for (int i = 1; i <= k; ++i) r = r * (u64)(n - k + i) / (u64)i;
    return r;
}

// ------------------------------------------------------------------ Montgomery arithmetic mod p < 2^62
struct Mont {
    u64 p = 0, pinv = 0, r2 = 0;  // pinv = -p^{-1} mod 2^64, r2 = 2^128 mod p
    explicit Mont(u64 p_) : p(p_) {
        u64 inv = p;
        for (int i = 0; i < 6; ++i) inv *= 2 - p * inv;
        pinv = (u64)0 - inv;
        u64 r = (u64)(((u128)1 << 64) % p);
        r2 = (u64)((u128)r * r % p);
    }
    inline u64 redc(u128 t) const {
        u64 m = (u64)t * pinv;
        u64 res = (u64)((t + (u128)m * p) >> 64);
        return res >= p ? res - p : res;
    }
    inline u64 mul(u64 a, u64 b) const { return redc((u128)a * b); }
    inline u64 add(u64 a, u64 b) const { u64 s = a + b; return s >= p ? s - p : s; }
    inline u64 sub(u64 a, u64 b) const { return a >= b ? a - b : a + p - b; }
    inline u64 neg(u64 a) const { return a ? p - a : 0; }
    u64 to(i64 x) const {
        i64 r = x % (i64)p;
        if (r < 0) r += (i64)p;
        return mul((u64)r, r2);
    }
    u64 from(u64 a) const { return redc(a); }
    u64 pow(u64 a, u64 e) const {
        u64 r = to(1);
        while (e) { if (e & 1) r = mul(r, a); a = mul(a, a); e >>= 1; }
        return r;
    }
    u64 inv(u64 a) const { return pow(a, p - 2); }
};

static const u64 P1 = 4611686018427387847ULL;  // 2^62 - 57, prime
static const u64 P2 = 4611686018427387817ULL;  // 2^62 - 87, prime

// ------------------------------------------------------------------ problem data
static int NV, K, ELIM, M, NDIM, RHO, RHOQ, NARCS;
static std::vector<std::pair<int, int>> ARC;      // arc id -> (u, v)
static std::vector<std::vector<int>> ARC_ID;      // (u, v) -> arc id
static std::vector<std::vector<int8_t>> PI;       // arc id -> N x N matrix of Pi_e (row major)
static std::vector<int> PI_ROWSUM_ABS;            // arc id * NDIM + row -> sum_c |Q_e| + |Pi_e|

static void build_idempotents() {
    std::vector<int> keep;
    for (int i = 0; i < NV; ++i) if (i != ELIM) keep.push_back(i);
    std::vector<std::vector<int>> subs;
    std::vector<int> cur;
    // k-subsets of {0..M-1} in lexicographic order
    std::function<void(int)> rec = [&](int start) {
        if ((int)cur.size() == K) { subs.push_back(cur); return; }
        for (int i = start; i < M; ++i) { cur.push_back(i); rec(i + 1); cur.pop_back(); }
    };
    rec(0);
    if ((int)subs.size() != NDIM) fail(3, "subset count");
    PI.assign(NARCS, std::vector<int8_t>((size_t)NDIM * NDIM, 0));
    PI_ROWSUM_ABS.assign((size_t)NARCS * NDIM, 0);
    for (int e = 0; e < NARCS; ++e) {
        int u = ARC[e].first, v = ARC[e].second;
        // L(E_e) = e_u (e_u - e_v)^T ; quotient matrix Lt_{ij} = L_{ij} - L_{r j}, i, j != r.
        std::vector<std::vector<int>> L(NV, std::vector<int>(NV, 0));
        L[u][u] += 1;
        L[u][v] -= 1;
        std::vector<std::vector<int>> Lt(M, std::vector<int>(M, 0));
        for (int i = 0; i < M; ++i)
            for (int j = 0; j < M; ++j) Lt[i][j] = L[keep[i]][keep[j]] - L[ELIM][keep[j]];
        // additive compound from the definition
        std::vector<int> C((size_t)NDIM * NDIM, 0);
        for (int I = 0; I < NDIM; ++I) {
            for (int J = 0; J < NDIM; ++J) {
                const auto& SI = subs[I];
                const auto& SJ = subs[J];
                if (I == J) {
                    int d = 0;
                    for (int i : SI) d += Lt[i][i];
                    C[(size_t)I * NDIM + J] = d;
                    continue;
                }
                std::vector<int> onlyI, onlyJ;
                for (int x : SI) if (!std::binary_search(SJ.begin(), SJ.end(), x)) onlyI.push_back(x);
                for (int x : SJ) if (!std::binary_search(SI.begin(), SI.end(), x)) onlyJ.push_back(x);
                if (onlyI.size() != 1) continue;
                int i = onlyI[0], j = onlyJ[0];
                int pi = (int)(std::find(SI.begin(), SI.end(), i) - SI.begin());
                int pj = (int)(std::find(SJ.begin(), SJ.end(), j) - SJ.begin());
                C[(size_t)I * NDIM + J] = ((pi + pj) % 2 ? -1 : 1) * Lt[i][j];
            }
        }
        // checks: idempotent, trace rho, small entries
        int tr = 0;
        for (int I = 0; I < NDIM; ++I) tr += C[(size_t)I * NDIM + I];
        if (tr != RHO) fail(3, "trace of Pi_e");
        for (int I = 0; I < NDIM; ++I)
            for (int J = 0; J < NDIM; ++J) {
                long s = 0;
                for (int T = 0; T < NDIM; ++T) s += (long)C[(size_t)I * NDIM + T] * C[(size_t)T * NDIM + J];
                if (s != C[(size_t)I * NDIM + J]) fail(3, "Pi_e is not idempotent");
                if (std::abs(C[(size_t)I * NDIM + J]) > 100) fail(3, "entry size");
            }
        for (int I = 0; I < NDIM; ++I) {
            int rs = 0;
            for (int J = 0; J < NDIM; ++J) {
                int pv = C[(size_t)I * NDIM + J];
                int qv = (I == J ? 1 : 0) - pv;
                PI[e][(size_t)I * NDIM + J] = (int8_t)pv;
                rs += std::abs(pv) + std::abs(qv);
            }
            PI_ROWSUM_ABS[(size_t)e * NDIM + I] = rs;
        }
    }
}

// determinant of an N x N matrix given in Montgomery form (destroys it)
static u64 det_mod(const Mont& R, std::vector<u64>& A, int n) {
    u64 det = R.to(1);
    for (int c = 0; c < n; ++c) {
        int piv = -1;
        for (int r = c; r < n; ++r) if (A[(size_t)r * n + c]) { piv = r; break; }
        if (piv < 0) return 0;
        if (piv != c) {
            for (int j = c; j < n; ++j) std::swap(A[(size_t)piv * n + j], A[(size_t)c * n + j]);
            det = R.neg(det);
        }
        u64 pv = A[(size_t)c * n + c];
        det = R.mul(det, pv);
        u64 inv = R.inv(pv);
        for (int r = c + 1; r < n; ++r) {
            u64 f = A[(size_t)r * n + c];
            if (!f) continue;
            f = R.mul(f, inv);
            for (int j = c + 1; j < n; ++j)
                A[(size_t)r * n + j] = R.sub(A[(size_t)r * n + j], R.mul(f, A[(size_t)c * n + j]));
        }
    }
    return det;
}

// ------------------------------------------------------------------ per-support computation
struct Stats {
    u64 monomials_all = 0;      // full-support monomials of degree N (in and out of the rank box)
    u64 monomials_box = 0;      // inside the rank box
    u64 nonzero = 0, zero_box = 0, negative = 0;
    i128 maxc = 0, minpos = 0;  // minpos = 0 means none
    std::vector<i128> bideg_sum;  // by |alpha|
    double log2bound = 0;         // log2 of the CRT coefficient bound (max over merged supports; display only)
    u128 maxbound = 0;            // exact CRT coefficient bound (max over merged supports)
    void merge(const Stats& o) {
        monomials_all += o.monomials_all; monomials_box += o.monomials_box;
        nonzero += o.nonzero; zero_box += o.zero_box; negative += o.negative;
        if (o.maxc > maxc) maxc = o.maxc;
        if (o.minpos && (!minpos || o.minpos < minpos)) minpos = o.minpos;
        if (bideg_sum.size() < o.bideg_sum.size()) bideg_sum.resize(o.bideg_sum.size(), 0);
        for (size_t i = 0; i < o.bideg_sum.size(); ++i) bideg_sum[i] += o.bideg_sum[i];
        if (o.log2bound > log2bound) log2bound = o.log2bound;
        if (o.maxbound > maxbound) maxbound = o.maxbound;
    }
};

static int THREADS = 1;

template <class F>
static void parallel_for(size_t n, F f) {
    std::atomic<size_t> next{0};
    const size_t chunk = std::max<size_t>(1, std::min<size_t>(1024, n / (THREADS * 8) + 1));
    std::vector<std::thread> pool;
    int nt = (int)std::min<size_t>((size_t)THREADS, (n + 255) / 256);  // small jobs stay single-threaded
    if (nt <= 1) { for (size_t i = 0; i < n; ++i) f(i, 0); return; }
    for (int t = 0; t < nt; ++t)
        pool.emplace_back([&, t] {
            for (;;) {
                size_t s = next.fetch_add(chunk);
                if (s >= n) break;
                size_t e = std::min(n, s + chunk);
                for (size_t i = s; i < e; ++i) f(i, t);
            }
        });
    for (auto& th : pool) th.join();
}

static Stats process_support(const std::vector<int>& U, const Mont* RS) {
    const int q = (int)U.size();
    const int N = NDIM;
    if (q < 1 || q > 30) fail(5, "support size out of range");
    const int base = RHO + 1;
    // -------- coefficient bound for the CRT: prod_r (row sum r of sum_{e in U} (|Q_e| + |Pi_e|)), computed
    // exactly in 128-bit integers with saturation and compared exactly with floor(p1 p2 / 4).
    const u128 crt_limit = ((u128)P1 * P2) / 4;
    u128 bound = 1;
    bool too_large = false;
    double log2bound = 0;  // display only
    for (int r = 0; r < N; ++r) {
        u64 s = 0;
        for (int e : U) s += (u64)PI_ROWSUM_ABS[(size_t)e * N + r];
        if (s == 0) fail(4, "zero row in the CRT bound");
        log2bound += std::log2((double)s);
        if (!too_large) {
            if (bound > crt_limit / s) too_large = true;  // bound * s would exceed crt_limit
            else bound *= s;
        }
    }
    if (too_large || bound >= crt_limit) fail(4, "coefficient bound too large for the CRT modulus");
    // -------- lower set Lambda inside the dense box {0..rho}^q
    std::vector<u64> stride(q + 1, 1);
    for (int e = 0; e < q; ++e) {
        if (stride[e] > (u64)400000000ULL / (u64)base) fail(5, "dense array too large");
        stride[e + 1] = stride[e] * base;
    }
    const u64 dense = stride[q];
    if (dense > (u64)400000000ULL) fail(5, "dense array too large");
    std::vector<u32> lam_idx;
    std::vector<uint8_t> lam_sum;
    {
        std::vector<int> g(q, 0);
        int sum = 0;
        for (u64 idx = 0; idx < dense; ++idx) {
            if (sum <= N) { lam_idx.push_back((u32)idx); lam_sum.push_back((uint8_t)sum); }
            for (int e = 0; e < q; ++e) {  // odometer
                if (++g[e] < base) { ++sum; break; }
                sum -= g[e] - 1; g[e] = 0;
            }
        }
    }
    const size_t L = lam_idx.size();
    // -------- factorials, Stirling numbers, transform kernels per prime
    std::vector<std::vector<u64>> G(2, std::vector<u64>(dense, 0));
    Stats total;
    total.bideg_sum.assign(N + 1, 0);
    std::vector<std::vector<u64>> fact(2), invfact(2);
    for (int pi = 0; pi < 2; ++pi) {
        const Mont& R = RS[pi];
        fact[pi].assign(N + 1, 0); invfact[pi].assign(N + 1, 0);
        fact[pi][0] = R.to(1);
        for (int i = 1; i <= N; ++i) fact[pi][i] = R.mul(fact[pi][i - 1], R.to(i));
        for (int i = 0; i <= N; ++i) invfact[pi][i] = R.inv(fact[pi][i]);
    }
    // -------- evaluate G on Lambda
    for (int pi = 0; pi < 2; ++pi) {
        const Mont& R = RS[pi];
        std::vector<u64>& Gp = G[pi];
        std::vector<std::vector<u64>> work(THREADS, std::vector<u64>((size_t)N * N));
        std::vector<std::vector<i64>> iw(THREADS, std::vector<i64>((size_t)N * N));
        parallel_for(L, [&](size_t li, int t) {
            u64 idx = lam_idx[li];
            auto& X = iw[t];
            std::fill(X.begin(), X.end(), 0);
            for (int r = 0; r < N; ++r) X[(size_t)r * N + r] = 1;
            u64 rem = idx;
            for (int e = 0; e < q; ++e) {
                int ge = (int)(rem % base); rem /= base;
                if (!ge) continue;
                const auto& P = PI[U[e]];
                for (size_t z = 0; z < (size_t)N * N; ++z) X[z] += (i64)ge * P[z];
            }
            auto& A = work[t];
            for (size_t z = 0; z < (size_t)N * N; ++z) A[z] = R.to(X[z]);
            Gp[idx] = det_mod(R, A, N);
        });
    }
    // -------- interpolate on Lambda, one axis at a time
    for (int pi = 0; pi < 2; ++pi) {
        const Mont& R = RS[pi];
        // S1[j][i] = s(j, i) / j!  (signed Stirling numbers of the first kind, generated modulo p)
        std::vector<std::vector<u64>> s(RHO + 1, std::vector<u64>(RHO + 1, 0));
        s[0][0] = R.to(1);
        for (int j = 1; j <= RHO; ++j)
            for (int i = 1; i <= j; ++i) s[j][i] = R.sub(s[j - 1][i - 1], R.mul(R.to(j - 1), s[j - 1][i]));
        std::vector<std::vector<u64>> S1(RHO + 1, std::vector<u64>(RHO + 1, 0));
        for (int j = 0; j <= RHO; ++j)
            for (int i = 0; i <= j; ++i) S1[j][i] = R.mul(s[j][i], invfact[pi][j]);
        std::vector<u64>& Gp = G[pi];
        // Phase A: forward differences along every axis (Newton coefficients Delta^gamma G(0));
        // Phase B: binomial basis C(w, j) -> powers w^i along every axis.  Doing all of phase A
        // before phase B keeps every intermediate array supported on the lower set Lambda.
        for (int phase = 0; phase < 2; ++phase)
            for (int e = 0; e < q; ++e) {
                std::vector<size_t> bases;
                for (size_t li = 0; li < L; ++li)
                    if ((lam_idx[li] / stride[e]) % base == 0) bases.push_back(li);
                parallel_for(bases.size(), [&](size_t bi, int) {
                    size_t li = bases[bi];
                    u64 b = lam_idx[li];
                    int len = std::min(RHO, N - (int)lam_sum[li]);
                    u64 v[64], w[64];
                    for (int j = 0; j <= len; ++j) v[j] = Gp[b + j * stride[e]];
                    if (phase == 0) {
                        for (int i = 1; i <= len; ++i)
                            for (int j = len; j >= i; --j) v[j] = R.sub(v[j], v[j - 1]);
                        for (int j = 0; j <= len; ++j) w[j] = v[j];
                    } else {
                        for (int i = 0; i <= len; ++i) {
                            u64 acc = 0;
                            for (int j = i; j <= len; ++j) acc = R.add(acc, R.mul(v[j], S1[j][i]));
                            w[i] = acc;
                        }
                    }
                    for (int j = 0; j <= len; ++j) Gp[b + j * stride[e]] = w[j];
                });
            }
        if (R.from(Gp[0]) != 1) fail(6, "m_0 != 1");
        // g_gamma = (-1)^{|gamma|} m_gamma (N - |gamma|)!
        for (size_t li = 0; li < L; ++li) {
            u64 idx = lam_idx[li];
            int sg = lam_sum[li];
            u64 val = R.mul(Gp[idx], fact[pi][N - sg]);
            Gp[idx] = (sg & 1) ? R.neg(val) : val;
        }
    }
    // -------- compositions t of N into q positive parts
    std::vector<std::vector<int>> comps;
    {
        std::vector<int> t(q, 1);
        std::function<void(int, int)> rec = [&](int e, int left) {
            if (e == q - 1) { t[e] = 1 + left; comps.push_back(t); return; }
            for (int x = 0; x <= left; ++x) { t[e] = 1 + x; rec(e + 1, left - x); }
        };
        if (q <= N) rec(0, N - q);
    }
    // kernels Kt[pi][t][beta][gamma] = C(gamma, beta) (-1)^beta / (t - gamma)!
    std::vector<std::vector<std::vector<u64>>> Kt(2);
    for (int pi = 0; pi < 2; ++pi) {
        const Mont& R = RS[pi];
        Kt[pi].assign(N + 1, std::vector<u64>((RHO + 1) * (RHO + 1), 0));
        for (int t = 1; t <= N; ++t) {
            int len = std::min(t, RHO);
            for (int be = 0; be <= len; ++be)
                for (int ga = be; ga <= len; ++ga) {
                    u64 c = R.mul(R.to((i64)binom_u64(ga, be)), invfact[pi][t - ga]);
                    Kt[pi][t][be * (RHO + 1) + ga] = (be & 1) ? R.neg(c) : c;
                }
        }
    }
    const Mont& R1 = RS[0];
    const Mont& R2 = RS[1];
    const u128 MOD = (u128)P1 * P2;
    const u64 inv_p1_mod_p2 = (u64)[&] {  // plain residue
        u64 a = P1 % P2, e = P2 - 2, r = 1;
        while (e) { if (e & 1) r = (u64)((u128)r * a % P2); a = (u64)((u128)a * a % P2); e >>= 1; }
        return r;
    }();
    std::vector<Stats> part(THREADS);
    for (auto& st : part) st.bideg_sum.assign(N + 1, 0);
    std::atomic<int> box_violation{0};
    std::vector<std::vector<u64>> buf1(THREADS), buf2(THREADS);
    parallel_for(comps.size(), [&](size_t ci, int th) {
        const auto& t = comps[ci];
        Stats& st = part[th];
        int len[32];
        u64 bstride[33];
        bstride[0] = 1;
        for (int e = 0; e < q; ++e) { len[e] = std::min(t[e], RHO) + 1; bstride[e + 1] = bstride[e] * len[e]; }
        const u64 B = bstride[q];
        u64 all = 1;
        for (int e = 0; e < q; ++e) all *= (u64)(t[e] + 1);
        st.monomials_all += all;
        auto& b1 = buf1[th];
        auto& b2 = buf2[th];
        if (b1.size() < B) { b1.resize(B); b2.resize(B); }
        {  // load g on the box
            int g[32] = {0};
            u64 didx = 0;
            for (u64 i = 0; i < B; ++i) {
                b1[i] = G[0][didx];
                b2[i] = G[1][didx];
                for (int e = 0; e < q; ++e) {
                    if (++g[e] < len[e]) { didx += stride[e]; break; }
                    didx -= (u64)(g[e] - 1) * stride[e]; g[e] = 0;
                }
            }
        }
        for (int e = 0; e < q; ++e) {  // separable upper-triangular transform along axis e
            const int le = len[e];
            const u64* K1 = Kt[0][t[e]].data();
            const u64* K2 = Kt[1][t[e]].data();
            const u64 se = bstride[e];
            const u64 outer = B / (se * le);
            for (u64 o = 0; o < outer; ++o)
                for (u64 in = 0; in < se; ++in) {
                    u64 base0 = o * se * le + in;
                    for (int be = 0; be < le; ++be) {
                        u64 a1 = 0, a2 = 0;
                        for (int ga = be; ga < le; ++ga) {
                            u64 pos = base0 + (u64)ga * se;
                            a1 = R1.add(a1, R1.mul(K1[be * (RHO + 1) + ga], b1[pos]));
                            a2 = R2.add(a2, R2.mul(K2[be * (RHO + 1) + ga], b2[pos]));
                        }
                        b1[base0 + (u64)be * se] = a1;
                        b2[base0 + (u64)be * se] = a2;
                    }
                }
        }
        int beta[32] = {0};
        int bsum = 0;
        for (u64 i = 0; i < B; ++i) {
            u64 x1 = R1.from(b1[i]), x2 = R2.from(b2[i]);
            u64 d = x2 >= x1 % P2 ? x2 - x1 % P2 : x2 + P2 - x1 % P2;
            u64 h = (u64)((u128)d * inv_p1_mod_p2 % P2);
            u128 x = (u128)x1 + (u128)P1 * h;
            i128 val = x > MOD / 2 ? (i128)x - (i128)MOD : (i128)x;
            bool inbox = true;
            for (int e = 0; e < q; ++e) if (t[e] - beta[e] > RHOQ) { inbox = false; break; }
            if (!inbox) {
                if (val != 0) box_violation.fetch_add(1);
            } else {
                st.monomials_box += 1;
                if (val == 0) st.zero_box += 1;
                else {
                    st.nonzero += 1;
                    if (val < 0) st.negative += 1;
                    if (val > st.maxc) st.maxc = val;
                    if (val > 0 && (!st.minpos || val < st.minpos)) st.minpos = val;
                }
                st.bideg_sum[N - bsum] += val;
            }
            for (int e = 0; e < q; ++e) {
                if (++beta[e] < len[e]) { ++bsum; break; }
                bsum -= beta[e] - 1; beta[e] = 0;
            }
        }
    });
    if (box_violation.load()) fail(7, "nonzero coefficient outside the rank box");
    for (auto& st : part) total.merge(st);
    total.log2bound = log2bound;
    total.maxbound = bound;
    // -------- inclusion-exclusion bidegree check, both primes
    for (int pi = 0; pi < 2; ++pi) {
        const Mont& R = RS[pi];
        // signed Stirling numbers of the first kind s(j, i), j <= N, generated modulo p (Montgomery form)
        std::vector<std::vector<u64>> sm(N + 1, std::vector<u64>(N + 1, 0));
        sm[0][0] = R.to(1);
        for (int j = 1; j <= N; ++j)
            for (int i = 1; i <= j; ++i) sm[j][i] = R.sub(sm[j - 1][i - 1], R.mul(R.to(j - 1), sm[j - 1][i]));
        std::vector<u64> F(N + 1, 0);
        std::vector<std::vector<u64>> vals((size_t)1 << q, std::vector<u64>(N + 1, 0));
        std::vector<std::vector<u64>> work(THREADS, std::vector<u64>((size_t)N * N));
        std::vector<std::vector<i64>> iw(THREADS, std::vector<i64>((size_t)N * N));
        parallel_for(((size_t)1 << q) * (N + 1), [&](size_t job, int th) {
            size_t T = job / (N + 1);
            int x = (int)(job % (N + 1));
            auto& X = iw[th];
            std::fill(X.begin(), X.end(), 0);
            int cnt = __builtin_popcountll(T);
            for (int r = 0; r < N; ++r) X[(size_t)r * N + r] = (i64)x * cnt;
            for (int e = 0; e < q; ++e)
                if (T >> e & 1) {
                    const auto& P = PI[U[e]];
                    for (size_t z = 0; z < (size_t)N * N; ++z) X[z] -= (i64)(x - 1) * P[z];
                }
            auto& A = work[th];
            for (size_t z = 0; z < (size_t)N * N; ++z) A[z] = R.to(X[z]);
            vals[T][x] = det_mod(R, A, N);
        });
        for (size_t T = 0; T < ((size_t)1 << q); ++T) {
            // Newton forward differences at x = 0..N, then convert binomial basis C(x, j) to powers x^i
            std::vector<u64> v = vals[T];
            for (int i = 1; i <= N; ++i)
                for (int j = N; j >= i; --j) v[j] = R.sub(v[j], v[j - 1]);
            int sign = ((q - __builtin_popcountll(T)) & 1) ? -1 : 1;
            for (int i = 0; i <= N; ++i) {
                u64 acc = 0;
                for (int j = i; j <= N; ++j)
                    acc = R.add(acc, R.mul(R.mul(v[j], sm[j][i]), invfact[pi][j]));
                F[i] = sign > 0 ? R.add(F[i], acc) : R.sub(F[i], acc);
            }
        }
        for (int p = 0; p <= N; ++p) {
            i128 ex = total.bideg_sum[p] % (i128)R.p;
            if (ex < 0) ex += R.p;
            if ((u64)ex != R.from(F[p])) fail(8, "bidegree inclusion-exclusion check");
        }
    }
    return total;
}

// ------------------------------------------------------------------ support enumeration and orbits
static std::vector<std::vector<int>> PERM_ARC;  // permutation index -> arc map

static void build_perms() {
    std::vector<int> p(NV);
    for (int i = 0; i < NV; ++i) p[i] = i;
    do {
        std::vector<int> m(NARCS);
        for (int e = 0; e < NARCS; ++e) m[e] = ARC_ID[p[ARC[e].first]][p[ARC[e].second]];
        PERM_ARC.push_back(m);
    } while (std::next_permutation(p.begin(), p.end()));
}

static u64 apply_perm(const std::vector<int>& m, u64 mask) {
    u64 out = 0;
    while (mask) { int e = __builtin_ctzll(mask); mask &= mask - 1; out |= (u64)1 << m[e]; }
    return out;
}

static bool source_free(u64 mask) {
    u32 heads = 0;
    while (mask) { int e = __builtin_ctzll(mask); mask &= mask - 1; heads |= 1u << ARC[e].second; }
    return heads == (1u << NV) - 1;
}

struct ClassRep { u64 mask; u64 orbit; u64 canon; };

static std::vector<ClassRep> classes_from(const std::vector<u64>& labelled) {
    std::unordered_set<u64> seen;
    seen.reserve(labelled.size() * 2 + 16);
    std::vector<ClassRep> out;
    for (u64 m : labelled) {
        if (seen.count(m)) continue;
        std::unordered_set<u64> orb;
        u64 canon = ~(u64)0;
        for (const auto& pm : PERM_ARC) {
            u64 im = apply_perm(pm, m);
            orb.insert(im);
            canon = std::min(canon, im);
        }
        for (u64 x : orb) seen.insert(x);
        out.push_back({m, (u64)orb.size(), canon});
    }
    u64 tot = 0;
    for (auto& c : out) tot += c.orbit;
    if (tot != labelled.size()) fail(9, "orbit sizes do not add up to the number of labelled supports");
    return out;
}

static std::vector<u64> masks_with_q(int q, bool require_source_free) {
    std::vector<u64> out;
    if (q < 1 || q > NARCS) return out;
    u64 m = ((u64)1 << q) - 1;
    const u64 limit = (u64)1 << NARCS;
    while (m < limit) {
        if (!require_source_free || source_free(m)) out.push_back(m);
        u64 c = m & (~m + 1), r = m + c;  // Gosper's hack
        m = (((r ^ m) >> 2) / c) | r;
    }
    return out;
}

static std::string arcs_str(u64 mask) {
    std::string s;
    while (mask) {
        int e = __builtin_ctzll(mask); mask &= mask - 1;
        if (!s.empty()) s += ' ';
        s += std::to_string(ARC[e].first) + ">" + std::to_string(ARC[e].second);
    }
    return s;
}

int main(int argc, char** argv) {
    std::string mode = "sourcefree", support_spec;
    int arcs = -1, samples = 0;
    u64 seed = 1;
    NV = 0; K = 0; ELIM = -1;
    THREADS = (int)std::max(1u, std::thread::hardware_concurrency());
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next = [&]() -> std::string { if (i + 1 >= argc) fail(2, "missing argument value"); return argv[++i]; };
        if (a == "--n") NV = std::stoi(next());
        else if (a == "--k") K = std::stoi(next());
        else if (a == "--elim") ELIM = std::stoi(next());
        else if (a == "--mode") mode = next();
        else if (a == "--arcs") arcs = std::stoi(next());
        else if (a == "--samples") samples = std::stoi(next());
        else if (a == "--seed") seed = std::stoull(next());
        else if (a == "--support") support_spec = next();
        else if (a == "--threads") THREADS = std::max(1, std::stoi(next()));
        else fail(2, ("unknown option " + a).c_str());
    }
    if (NV < 3 || NV > 7 || K < 1 || K > NV - 2) fail(2, "need 3 <= n <= 7 and 1 <= k <= n-2");
    if (ELIM == -1) ELIM = NV - 1;
    if (ELIM < 0 || ELIM >= NV) fail(2, "need 0 <= --elim <= n-1");
    M = NV - 1;
    NDIM = (int)binom_u64(M, K);
    RHO = (int)binom_u64(NV - 2, K - 1);
    RHOQ = (int)binom_u64(NV - 2, K);
    NARCS = NV * (NV - 1);
    if (NDIM > 63) fail(2, "N too large");
    if ((mode == "sourcefree" || mode == "random") && arcs > NARCS) fail(2, "--arcs exceeds n(n-1)");
    ARC_ID.assign(NV, std::vector<int>(NV, -1));
    for (int u = 0; u < NV; ++u)
        for (int v = 0; v < NV; ++v)
            if (u != v) { ARC_ID[u][v] = (int)ARC.size(); ARC.push_back({u, v}); }
    // Montgomery self-test against plain 128-bit arithmetic
    Mont RS[2] = {Mont(P1), Mont(P2)};
    {
        std::mt19937_64 g(12345);
        for (int pi = 0; pi < 2; ++pi) {
            const Mont& R = RS[pi];
            for (int it = 0; it < 20000; ++it) {
                u64 a = g() % R.p, b = g() % R.p;
                u64 ma = R.to((i64)a), mb = R.to((i64)b);
                if (R.from(R.mul(ma, mb)) != (u64)((u128)a * b % R.p)) fail(3, "Montgomery self-test (mul)");
                if (R.from(R.add(ma, mb)) != (u64)(((u128)a + b) % R.p)) fail(3, "Montgomery self-test (add)");
                if (R.from(R.sub(ma, mb)) != (u64)(((u128)a + R.p - b) % R.p)) fail(3, "Montgomery self-test (sub)");
                if (a && R.from(R.mul(ma, R.inv(ma))) != 1) fail(3, "Montgomery self-test (inv)");
            }
        }
    }
    build_idempotents();
    build_perms();
    auto t0 = std::chrono::steady_clock::now();
    std::printf("Engine III: n=%d k=%d N=%d rank(Pi_e)=%d rank(Q_e)=%d eliminated vertex=%d mode=%s threads=%d\n",
                NV, K, NDIM, RHO, RHOQ, ELIM, mode.c_str(), THREADS);
    std::vector<ClassRep> reps;
    u64 labelled = 0;
    if (mode == "full") {
        for (int q = 1; q <= NDIM && q <= NARCS; ++q) {
            auto ms = masks_with_q(q, false);
            labelled += ms.size();
            auto cs = classes_from(ms);
            std::printf("arcs=%d labelled=%zu classes=%zu\n", q, ms.size(), cs.size());
            reps.insert(reps.end(), cs.begin(), cs.end());
        }
    } else if (mode == "sourcefree") {
        if (arcs < NV) fail(2, "--arcs must be at least n for source-free supports");
        auto ms = masks_with_q(arcs, true);
        labelled = ms.size();
        reps = classes_from(ms);
        std::printf("arcs=%d labelled source-free supports=%zu classes=%zu\n", arcs, ms.size(), reps.size());
    } else if (mode == "random") {
        if (arcs < NV || samples <= 0) fail(2, "--mode random needs --arcs >= n and --samples > 0");
        std::mt19937_64 g(seed);
        while ((int)reps.size() < samples) {
            u64 m = 0;
            int c = 0;
            while (c < arcs) { int e = (int)(g() % NARCS); if (!(m >> e & 1)) { m |= (u64)1 << e; ++c; } }
            if (!source_free(m)) continue;
            reps.push_back({m, 1, 0});
        }
        labelled = reps.size();
        std::printf("random labelled source-free supports: arcs=%d samples=%d seed=%llu\n", arcs, samples, (unsigned long long)seed);
    } else if (mode == "support") {
        u64 m = 0;
        size_t pos = 0;
        while (pos < support_spec.size()) {
            size_t comma = support_spec.find(',', pos);
            std::string tok = support_spec.substr(pos, comma == std::string::npos ? std::string::npos : comma - pos);
            size_t gt = tok.find('>');
            if (gt == std::string::npos) fail(2, "support format u>v,u>v,...");
            int u = std::stoi(tok.substr(0, gt)), v = std::stoi(tok.substr(gt + 1));
            if (u < 0 || v < 0 || u >= NV || v >= NV || u == v) fail(2, "bad arc");
            m |= (u64)1 << ARC_ID[u][v];
            if (comma == std::string::npos) break;
            pos = comma + 1;
        }
        reps.push_back({m, 1, 0});
        labelled = 1;
    } else fail(2, "unknown mode");

    Stats unweighted, weighted;
    unweighted.bideg_sum.assign(NDIM + 1, 0);
    weighted.bideg_sum.assign(NDIM + 1, 0);
    u64 weighted_monomials_all = 0, weighted_nonzero = 0, weighted_zero_all = 0, weighted_negative = 0;
    for (size_t ci = 0; ci < reps.size(); ++ci) {
        std::vector<int> U;
        for (u64 m = reps[ci].mask; m; m &= m - 1) U.push_back(__builtin_ctzll(m));
        auto tc = std::chrono::steady_clock::now();
        Stats st = process_support(U, RS);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - tc).count();
        std::printf("CLASS %zu/%zu q=%zu orbit=%llu canon=%llu arcs=[%s] monomials_box=%llu nonzero=%llu zero=%llu negative=%llu min=%s max=%s (%.2fs)\n",
                    ci + 1, reps.size(), U.size(), (unsigned long long)reps[ci].orbit, (unsigned long long)reps[ci].canon,
                    arcs_str(reps[ci].mask).c_str(), (unsigned long long)st.monomials_box, (unsigned long long)st.nonzero,
                    (unsigned long long)st.zero_box, (unsigned long long)st.negative, i128_str(st.minpos).c_str(),
                    i128_str(st.maxc).c_str(), sec);
        std::fflush(stdout);
        unweighted.merge(st);
        u64 w = reps[ci].orbit;
        auto addmul = [](u64& acc, u64 a, u64 b) {
            u64 prod;
            if (__builtin_mul_overflow(a, b, &prod) || __builtin_add_overflow(acc, prod, &acc))
                fail(10, "64-bit overflow in an orbit-weighted counter");
        };
        addmul(weighted_monomials_all, w, st.monomials_all);
        addmul(weighted_nonzero, w, st.nonzero);
        addmul(weighted_zero_all, w, st.monomials_all - st.nonzero);
        addmul(weighted_negative, w, st.negative);
        for (int p = 0; p <= NDIM; ++p) {
            i128 prod;
            if (__builtin_mul_overflow((i128)w, st.bideg_sum[p], &prod) ||
                __builtin_add_overflow(weighted.bideg_sum[p], prod, &weighted.bideg_sum[p]))
                fail(10, "128-bit overflow in an orbit-weighted bidegree sum");
        }
    }
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::string bid;
    for (int p = 0; p <= NDIM; ++p) bid += (p ? "," : "") + i128_str(weighted.bideg_sum[p]);
    std::printf("SUMMARY n=%d k=%d mode=%s arcs=%d classes=%zu labelled=%llu "
                "rep_monomials_box=%llu rep_nonzero=%llu rep_zero=%llu rep_negative=%llu min=%s max=%s "
                "weighted_monomials_all=%llu weighted_nonzero=%llu weighted_zero_all=%llu weighted_negative=%llu "
                "weighted_bidegree_sums=%s max_crt_bound=%s crt_limit=%s max_log2_bound=%.1f seconds=%.1f\n",
                NV, K, mode.c_str(), arcs, reps.size(), (unsigned long long)labelled,
                (unsigned long long)unweighted.monomials_box, (unsigned long long)unweighted.nonzero,
                (unsigned long long)unweighted.zero_box, (unsigned long long)unweighted.negative,
                i128_str(unweighted.minpos).c_str(), i128_str(unweighted.maxc).c_str(),
                (unsigned long long)weighted_monomials_all, (unsigned long long)weighted_nonzero,
                (unsigned long long)weighted_zero_all, (unsigned long long)weighted_negative, bid.c_str(),
                u128_str(unweighted.maxbound).c_str(), u128_str(((u128)P1 * P2) / 4).c_str(),
                unweighted.log2bound, secs);
    if (unweighted.negative) return 20;
    return 0;
}
