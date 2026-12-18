// Engine I (SUPPLEMENT_PART_II.md, Section 9.3): exhaustive exact sign check of every monomial coefficient of
//
//      c_0(W^+, W^-) := det( s I - Lq(W)^{[2]} ),   s = sum W^+,  W = W^+ - W^-,
//
// in all 2 n (n-1) independent variables, for n = 5 (40 variables, degree 6) and n = 6
// (60 variables, degree 10).  Engine I shares no source code with Engine II (c0_engine_newton.cpp).
//
// METHOD:
//   c_0(a, b) = R(sigma, w) evaluated at sigma = sum_e a_e, w_e = a_e - b_e, where
//   R(sigma, w) = det( sigma I - sum_e w_e Pi_e ),  Pi_e := (Lq(E_e))^{[2]}  (integer matrices,
//   quotient taken by eliminating vertex 0).
//   A monomial a^alpha b^beta of degree D = C(n-1,2) has "underlying support"
//   U = supp(alpha + beta), a set of <= D arcs of K_n.  Its coefficient only involves R restricted
//   to U, and is invariant under relabelling vertices.  Hence:
//     for every isomorphism class of digraphs U on n labelled vertices with <= D arcs
//       (orderly generation, canonical = lexicographically least arc set under S_n)
//       compute R_U exactly (dense DP determinant over column subsets), and
//       for every (alpha, beta) with alpha_e + beta_e >= 1 on U and |alpha| + |beta| = D:
//          coef = (-1)^{|beta|} sum_{alpha' <= alpha} multinomial(alpha')
//                   prod_e C(alpha_e - alpha'_e + beta_e, beta_e) * rho(sigma^{|alpha'|} w^{alpha-alpha'+beta})
//   Every monomial of c_0 is visited exactly once up to the S_n orbit of its underlying support.
//
// CHECKSUMS (exact): sum of orbit sizes of q-arc classes == C(n(n-1), q);
//   sum of all bidegree-(p,q) coefficients == C(D,p) * (s1 - h)^p * h^q  with s1 = n(n-1), h = 2n,
//   because at a = x*1, b = y*1 every nontrivial eigenvalue is n(x-y), so c_0 = ((s1-2n)x + 2n y)^D.
//
// ARITHMETIC: 64-bit integers.  For n <= 6 every intermediate quantity is bounded a priori by a
//   product of row l1-norms (25^10 < 2^47 for the DP, < 6.5e16 < 2^63 for coefficient extraction), and
//   the orbit-weighted bidegree sums are bounded by the sum over all labelled monomials of |coefficient|,
//   which is at most per(sum_e |Q_e| + |Pi_e|) <= 54^10 < 2^58 (row sums 54 in the vertex-0 basis);
//   check_exact_identities.py, part [7], recomputes all three bounds exactly.  There is no runtime
//   overflow trap; correctness of the 64-bit arithmetic rests on these a priori bounds.
//
// Build:  g++ -O3 -std=c++17 -Wall -Wextra -Werror -fopenmp c0_engine_subset_dp.cpp -o c0_engine_subset_dp
// Usage:  c0_engine_subset_dp <n in {5,6}> [threads in 1..1024]
// The last output line is machine-readable:
//   SUMMARY n=<n> nonzero=<..> zero=<..> negative=<..> min=<..> max=<..> checksums=<PASS|FAIL>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <numeric>
#include <chrono>
#include <omp.h>
typedef long long i64; typedef unsigned long long u64;

static int n, m, NA, D;
static int arcU[32], arcV[32], arcid[8][8];
static int Pi[32][10][10];            // Pi_e, D x D
static i64 BIN[80][13];
static std::vector<std::vector<int>> mulw[12];   // mulw[u][e][idx]
static std::vector<int> SZ[12];                  // SZ[u][k] = C(k+u,u)

static double now() { using namespace std::chrono; return duration<double>(steady_clock::now().time_since_epoch()).count(); }

static void build_tables() {
    for (int i = 0; i < 80; i++) { BIN[i][0] = 1; for (int j = 1; j <= i && j <= 12; j++) BIN[i][j] = BIN[i - 1][j - 1] + BIN[i - 1][j]; }
    for (int u = 1; u <= D; u++) {
        SZ[u].resize(D + 1); for (int k = 0; k <= D; k++) SZ[u][k] = (int)BIN[k + u][u];
        mulw[u].assign(u, std::vector<int>(SZ[u][D - 1], -1));
        std::vector<int> g(u, 0);
        // enumerate all gamma with |gamma| <= D-1
        while (true) {
            int tot = 0; i64 r = 0; int S = 0;
            for (int i = 0; i < u; i++) { S += g[i]; r += BIN[S + i][i + 1]; } tot = S;
            if (tot <= D - 1) {
                for (int e = 0; e < u; e++) { i64 r2 = 0; int S2 = 0; for (int i = 0; i < u; i++) { S2 += g[i] + (i == e); r2 += BIN[S2 + i][i + 1]; } mulw[u][e][r] = (int)r2; }
            }
            int i = 0; while (i < u) { g[i]++; int t2 = 0; for (int x = 0; x < u; x++) t2 += g[x]; if (t2 <= D - 1) break; g[i] = 0; i++; }
            if (i == u) break;
        }
    }
}

struct Acc {
    u64 nonzero = 0, zero = 0, neg = 0, patterns = 0; i64 mn = (1LL << 62), mx = -(1LL << 62);
    i64 bisum[16]; u64 binz[16]; i64 bimin[16];
    std::vector<std::vector<i64>> negex;
    Acc() { for (int i = 0; i < 16; i++) { bisum[i] = 0; binz[i] = 0; bimin[i] = (1LL << 62); } }
};

struct Worker {
    int u; int arcs[12];
    std::vector<i64> R;                       // rho, size C(D+u,u)
    std::vector<std::vector<i64>> lev[2];
    int d[12], al[12], be[12];
    i64 orbit; Acc *acc; u64 Umask;
    std::vector<std::pair<std::vector<int>, i64>> *collect = nullptr;   // cross-check hook (unused by the certificate run)

    void computeR() {
        std::vector<int> pos(1 << D, -1);
        std::vector<std::vector<unsigned>> bylev(D + 1);
        for (unsigned s = 0; s < (1u << D); s++) { int k = __builtin_popcount(s); pos[s] = (int)bylev[k].size(); bylev[k].push_back(s); }
        // W lists
        static thread_local std::vector<std::pair<int, int>> wl[10][10];
        for (int r = 0; r < D; r++) for (int c = 0; c < D; c++) { wl[r][c].clear(); for (int i = 0; i < u; i++) { int v = -Pi[arcs[i]][r][c]; if (v) wl[r][c].push_back({i, v}); } }
        int cur = 0;
        lev[cur].assign(1, std::vector<i64>(SZ[u][0], 0)); lev[cur][0][0] = 1;
        for (int k = 1; k <= D; k++) {
            int nx = cur ^ 1; int szp = SZ[u][k - 1], szk = SZ[u][k];
            lev[nx].assign(bylev[k].size(), std::vector<i64>());
            for (size_t mi = 0; mi < bylev[k].size(); mi++) {
                unsigned s = bylev[k][mi]; std::vector<i64> &dst = lev[nx][mi]; dst.assign(szk, 0);
                int r = k - 1, p = 0;
                for (int j = 0; j < D; j++) if (s >> j & 1) {
                    i64 sg = ((r + p) & 1) ? -1 : 1; p++;
                    bool diag = (r == j); auto &wlist = wl[r][j];
                    if (!diag && wlist.empty()) continue;
                    const std::vector<i64> &src = lev[cur][pos[s ^ (1u << j)]];
                    if (diag) for (int idx = 0; idx < szp; idx++) dst[idx] += sg * src[idx];
                    for (auto &t : wlist) { const int *mw = mulw[u][t.first].data(); i64 c = sg * t.second; for (int idx = 0; idx < szp; idx++) if (src[idx]) dst[mw[idx]] += c * src[idx]; }
                }
            }
            cur = nx;
        }
        R = lev[cur][0];
    }
    // inner sum over alpha' <= alpha
    i64 inner(int e, int S, i64 rank, i64 weight, int j) {
        if (e == u) return weight * R[rank];
        i64 tot = 0;
        for (int ap = 0; ap <= al[e]; ap++) {
            int g = d[e] - ap; int S2 = S + g;
            i64 w2 = weight * BIN[j + ap][ap] * BIN[g][be[e]];
            tot += inner(e + 1, S2, rank + BIN[S2 + e][e + 1], w2, j + ap);
        }
        return tot;
    }
    void record() {
        int nb = 0; for (int e = 0; e < u; e++) nb += be[e];
        i64 v = inner(0, 0, 0, 1, 0); if (nb & 1) v = -v;
        if (collect) { std::vector<int> pat; for (int e = 0; e < u; e++) { pat.push_back(arcs[e]); pat.push_back(al[e]); pat.push_back(be[e]); } collect->push_back({pat, v}); }
        int p = D - nb; Acc &A = *acc; A.patterns++;
        if (v == 0) { A.zero += orbit; return; }
        A.nonzero += orbit; A.binz[p] += orbit; A.bisum[p] += v * orbit;
        if (v < A.mn) A.mn = v;
        if (v > A.mx) A.mx = v;
        if (v < A.bimin[p]) A.bimin[p] = v;
        if (v < 0) { A.neg += orbit; if (A.negex.size() < 50) { std::vector<i64> ex; ex.push_back((i64)Umask); ex.push_back(v); for (int e = 0; e < u; e++) { ex.push_back(arcs[e]); ex.push_back(al[e]); ex.push_back(be[e]); } A.negex.push_back(ex); } }
    }
    void splits(int e) {
        if (e == u) { record(); return; }
        for (int b = 0; b <= d[e]; b++) { be[e] = b; al[e] = d[e] - b; splits(e + 1); }
    }
    void comps(int e, int rem) {       // d_e >= 1, sum = D
        if (e == u - 1) { d[e] = rem; splits(0); return; }
        for (int x = 1; x <= rem - (u - 1 - e); x++) { d[e] = x; comps(e + 1, rem - x); }
    }
    void run(u64 mask, i64 orb, Acc *a) {
        Umask = mask; orbit = orb; acc = a; u = 0;
        for (int e = 0; e < NA; e++) if (mask >> e & 1) arcs[u++] = e;
        computeR(); comps(0, D);
    }
};

// builds arc tables, the idempotents Pi_e and the ranking tables; returns false on a failed sanity check
static bool setup(int nn) {
    n = nn; m = n - 1; D = m * (m - 1) / 2; NA = 0;
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) if (a != b) { arcid[a][b] = NA; arcU[NA] = a; arcV[NA] = b; NA++; }
    // Pi_e = second additive compound of the quotient (vertex 0 eliminated) of L(E_uv) = e_u (e_u - e_v)^T
    std::vector<std::pair<int, int>> pr; for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) pr.push_back({i, j});
    for (int e = 0; e < NA; e++) {
        int Lf[8][8]; memset(Lf, 0, sizeof Lf); Lf[arcU[e]][arcU[e]] = 1; Lf[arcU[e]][arcV[e]] = -1;
        int Q[8][8]; for (int i = 1; i < n; i++) for (int j = 1; j < n; j++) Q[i - 1][j - 1] = Lf[i][j] - Lf[0][j];
        for (int a = 0; a < D; a++) for (int b = 0; b < D; b++) {
            int i = pr[a].first, j = pr[a].second, k = pr[b].first, l = pr[b].second, c = 0;
            if (i == k) c += Q[j][l];
            if (j == l) c += Q[i][k];
            if (i == l) c -= Q[j][k];
            if (j == k) c -= Q[i][l];
            Pi[e][a][b] = c;
        }
        // sanity: Pi_e is idempotent of rank n-2 (trace n-2)
        int tr = 0; bool idem = true;
        for (int a = 0; a < D; a++) { tr += Pi[e][a][a]; for (int b = 0; b < D; b++) { int q = 0; for (int c = 0; c < D; c++) q += Pi[e][a][c] * Pi[e][c][b]; if (q != Pi[e][a][b]) idem = false; } }
        if (!idem || tr != n - 2) { printf("FATAL: Pi_e not an idempotent of trace n-2 (e=%d, tr=%d)\n", e, tr); return false; }
    }
    build_tables();
    return true;
}

int main(int argc, char **argv) {
    int nn = argc > 1 ? atoi(argv[1]) : 5; int threads = argc > 2 ? atoi(argv[2]) : 8;
    // static tables (arcU[32], Pi[32][10][10], arcid[8][8], BIN[80][13]) are sized for n <= 6
    if (nn != 5 && nn != 6) { fprintf(stderr, "usage: %s <n in {5,6}> [threads in 1..1024]\n", argv[0]); return 2; }
    if (threads < 1 || threads > 1024) { fprintf(stderr, "threads must lie in [1, 1024]\n"); return 2; }
    omp_set_num_threads(threads);
    double t0 = now();
    if (!setup(nn)) return 2;
    printf("=== exhaustive c_0 monomial sign certificate: n=%d, %d variables, degree %d, threads=%d ===\n", n, 2 * NA, D, threads);
    printf("  [PASS] all %d matrices Pi_e = Lq(E_e)^[2] are integer idempotents of trace n-2 = %d\n", NA, n - 2);
    // vertex permutations -> arc permutations
    std::vector<std::vector<int>> perms; { std::vector<int> p(n); std::iota(p.begin(), p.end(), 0); do { std::vector<int> img(NA); for (int e = 0; e < NA; e++) img[e] = arcid[p[arcU[e]]][p[arcV[e]]]; perms.push_back(img); } while (std::next_permutation(p.begin(), p.end())); }
    int NP = (int)perms.size();
    // returns 0 if not canonical, else |Aut|
    auto canon_aut = [&](u64 S) -> int {
        int aut = 0;
        for (int pi = 0; pi < NP; pi++) { const int *img = perms[pi].data(); u64 T = 0, x = S; while (x) { int e = __builtin_ctzll(x); x &= x - 1; T |= 1ULL << img[e]; }
            if (T == S) { aut++; continue; } u64 df = T ^ S; u64 low = df & (~df + 1); if (T & low) return 0; }
        return aut;
    };
    std::vector<std::vector<u64>> canon(D + 1); std::vector<std::vector<int>> auts(D + 1);
    canon[0].push_back(0); auts[0].push_back(NP);
    for (int q = 1; q <= D; q++) {
        size_t np = canon[q - 1].size();
        std::vector<std::vector<u64>> loc(threads); std::vector<std::vector<int>> loca(threads);
        #pragma omp parallel for schedule(dynamic, 64)
        for (size_t i = 0; i < np; i++) {
            u64 S = canon[q - 1][i]; int tid = omp_get_thread_num();
            int hi = S ? 63 - __builtin_clzll(S) : -1;
            for (int e = hi + 1; e < NA; e++) { u64 T = S | (1ULL << e); int a = canon_aut(T); if (a) { loc[tid].push_back(T); loca[tid].push_back(a); } }
        }
        std::vector<std::pair<u64, int>> all; for (int t = 0; t < threads; t++) for (size_t i = 0; i < loc[t].size(); i++) all.push_back({loc[t][i], loca[t][i]});
        std::sort(all.begin(), all.end());
        i64 tot = 0; for (auto &x : all) { canon[q].push_back(x.first); auts[q].push_back(x.second); tot += NP / x.second; }
        bool ok = (tot == BIN[NA][q]);
        printf("  q=%2d arcs: %8zu isomorphism classes, sum of orbit sizes = %lld  %s C(%d,%d)\n", q, canon[q].size(), tot, ok ? "==" : "!=", NA, q); fflush(stdout);
        if (!ok) { printf("FATAL: orbit count mismatch\n"); return 2; }
    }
    printf("  orbit enumeration done at %.1fs\n", now() - t0);
    std::vector<Acc> accs(threads);
    for (int q = 1; q <= D; q++) {
        double t1 = now();
        size_t N = canon[q].size();
        #pragma omp parallel
        {
            Worker W; int tid = omp_get_thread_num();
            #pragma omp for schedule(dynamic, 4)
            for (size_t i = 0; i < N; i++) W.run(canon[q][i], NP / auts[q][i], &accs[tid]);
        }
        u64 nz = 0, ng = 0, zr = 0, pt = 0; i64 mn = (1LL << 62), mx = -(1LL << 62);
        for (auto &a : accs) { nz += a.nonzero; ng += a.neg; zr += a.zero; pt += a.patterns; mn = std::min(mn, a.mn); mx = std::max(mx, a.mx); }
        printf("  support size %2d done in %7.1fs | cumulative: patterns evaluated=%llu nonzero monomials=%llu zero=%llu NEG=%llu min=%lld max=%lld\n", q, now() - t1, pt, nz, zr, ng, mn, mx); fflush(stdout);
    }
    Acc T; for (auto &a : accs) { T.nonzero += a.nonzero; T.zero += a.zero; T.neg += a.neg; T.patterns += a.patterns; T.mn = std::min(T.mn, a.mn); T.mx = std::max(T.mx, a.mx);
        for (int p = 0; p <= D; p++) { T.bisum[p] += a.bisum[p]; T.binz[p] += a.binz[p]; T.bimin[p] = std::min(T.bimin[p], a.bimin[p]); }
        for (auto &ex : a.negex) if (T.negex.size() < 50) T.negex.push_back(ex); }
    printf("--- RESULT n=%d ---\n", n);
    printf("  monomials of degree %d in %d variables (all): %lld ; nonzero in c_0: %llu ; zero: %llu\n", D, 2 * NA, BIN[2 * NA + D - 1][D], T.nonzero, T.zero);
    printf("  NEGATIVE coefficients: %llu ; coefficient range over nonzero monomials: [%lld, %lld]\n", T.neg, T.mn, T.mx);
    bool ok = (T.nonzero + T.zero == (u64)BIN[2 * NA + D - 1][D]);
    printf("  [%s] nonzero + zero == C(%d,%d) (every monomial visited exactly once)\n", ok ? "PASS" : "FAIL", 2 * NA + D - 1, D);
    i64 total = 0;
    for (int p = 0; p <= D; p++) {
        i64 expect = BIN[D][p]; for (int i = 0; i < p; i++) expect *= (NA - 2 * n); for (int i = 0; i < D - p; i++) expect *= 2 * n;
        bool o = (expect == T.bisum[p]); ok = ok && o; total += T.bisum[p];
        printf("    bidegree (%2d,%2d): nonzero=%14llu min=%lld sum=%lld  [%s] expected C(%d,%d)*%d^%d*%d^%d = %lld\n", p, D - p, T.binz[p], T.binz[p] ? T.bimin[p] : 0, T.bisum[p], o ? "PASS" : "FAIL", D, p, NA - 2 * n, p, 2 * n, D - p, expect);
    }
    printf("  total sum of coefficients = %lld (expected %d^%d)\n", total, NA, D);
    for (auto &ex : T.negex) { printf("  NEGATIVE EXAMPLE: Umask=%llx coef=%lld :", (u64)ex[0], ex[1]); for (size_t i = 2; i + 2 < ex.size() + 0; i += 3) printf(" (%d->%d a^%lld b^%lld)", arcU[ex[i]], arcV[ex[i]], ex[i + 1], ex[i + 2]); printf("\n"); }
    bool pass = ok && T.neg == 0;
    printf("=== n=%d: %s  (elapsed %.1fs) ===\n", n, pass ? "ALL COEFFICIENTS NONNEGATIVE, ALL CHECKSUMS PASS" : (T.neg ? "NEGATIVE COEFFICIENT(S) FOUND" : "CHECKSUM FAILURE"), now() - t0);
    printf("SUMMARY n=%d nonzero=%llu zero=%llu negative=%llu min=%lld max=%lld checksums=%s\n", n, T.nonzero, T.zero, T.neg, T.mn, T.mx, ok ? "PASS" : "FAIL");
    return pass ? 0 : 1;
}
