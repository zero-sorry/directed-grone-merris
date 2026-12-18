// Engine II (SUPPLEMENT_PART_II.md, Section 9.3): exhaustive exact sign certificate for
//
//      c_0(a, b) = det(s(a) I_N - L~(a - b)^{[2]}),   N = C(n-1, 2),   n in {5, 6},
//
// in the 2n(n-1) independent nonnegative arc variables a_e (positive part) and b_e (negative part).
// Engine II shares no source code with Engine I (c0_engine_subset_dp.cpp); the two engines use
// different quotient bases, different algebraic formulations and different determinant algorithms.
//
// Build:  g++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread c0_engine_newton.cpp -o c0_engine_newton
// Usage:  c0_engine_newton --n {5|6} [--threads T] [--json-out path] [--slice u:v,u:v,...]
//         --slice prints every full-support coefficient [a^alpha b^beta] c_0 on the listed arcs
//         (used by cross_check_slices.py for a direct, orbit-free comparison).
// Exit codes: 0 = all coefficients nonnegative and all checksums exact; 20 = a negative coefficient
//         was found; 10/11 = monomial-count or bidegree checksum mismatch; 2..6 = an internal exactness
//         guard fired (2: 128-bit overflow or magnitude guard, 3: orbit count, 4: Newton division,
//         5/6: polarization divisibility or annihilation); 1 = usage error or unsupported n;
//         7 = an internal exception (for example a malformed --slice argument).
//
// Method:
//   1. Quotient on C^n / span(1) by eliminating vertex (n - 1).
//   2. Direct idempotent cone M(a, b) = sum_e [a_e Q_e + b_e Pi_e] where Pi_e = L~(E_e)^{[2]}, Q_e = I_N - Pi_e.
//   3. Exact b-centered identity M(a, b) = (sum b_e) I_N + sum (a_e - b_e) Q_e.
//   4. Characteristic polynomial of integer matrices A(v) = sum v_r Q_r via matrix powers A^2..A^{N/2},
//      trace inner products p_1..p_N, and Newton-LeVerrier identities in exact __int128 arithmetic.
//   5. Exact q-dimensional forward-difference polarization over the order ideal Gamma_q to extract
//      [z^gamma] e_{|gamma|}(sum z_r Q_r), with exact annihilation (|gamma| > k) and factorial divisibility checks.
//   6. Exact separable upper-triangular Pascal transform per composition d to recover [a^alpha b^beta] c_0(a, b).
//   7. Level-by-level canonical digraph enumeration with (outdeg, indeg)-bucket canonicalization and
//      full S_n stabilizer orbit verification summing to C(n(n-1), q).
//
// Arithmetic (complete a priori bounds, recomputed exactly by check_exact_identities.py, part [7]):
//   * the matrices A(v) have |v| <= N, row l1-norm <= 30 at n = 6, so every entry and partial sum of
//     A^2..A^5 is at most 30^5 < 2^25 in 64-bit integers;
//   * every __int128 intermediate is at most 2^40 * 30^10 * 10! < 2^115 < 2^127: trace products
//     |p_j| <= 10 * 30^10, Newton products <= 10 * C(10,5) * 30^10, q-fold forward differences
//     <= 2^10 * C(10,5) * 30^10, multinomial weights <= 10!, separable Pascal transforms <= a further
//     factor 2^20, and orbit-weighted bidegree sums <= the product of the row sums 54 of
//     sum_e (|Q_e| + |Pi_e|).
// Runtime guards in addition to these bounds: every Newton product e_{k-j} p_j is tested for 128-bit
// overflow BEFORE it is used (__builtin_mul_overflow), and every Newton coefficient e_k and every
// polarized coefficient C(gamma) is compared with 2^115.  The Pascal transforms and the bidegree sums
// rely on the a priori bound alone.
// CPU only; no external libraries.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using i64 = int64_t;
using u64 = uint64_t;
using u32 = uint32_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static std::string to_string_i128(i128 v) {
    if (v == 0) return "0";
    bool neg = v < 0;
    u128 x = neg ? (u128)(-(v + 1)) + 1 : (u128)v;
    std::string s;
    while (x > 0) {
        s.push_back(char('0' + (int)(x % 10)));
        x /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

static i128 binom_i128(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    i128 res = 1;
    for (int i = 1; i <= k; ++i) {
        res = res * (n - k + i) / i;
    }
    return res;
}

static i64 fact_i64(int k) {
    i64 r = 1;
    for (int i = 2; i <= k; ++i) r *= i;
    return r;
}

// Guard threshold well below 2^127 - 1 (~1.7e38)
static constexpr i128 SAFE_I128_LIMIT = (i128(1) << 115);

static inline void check_i128(i128 v, const char* where) {
    if (v > SAFE_I128_LIMIT || v < -SAFE_I128_LIMIT) {
        std::cerr << "FATAL: __int128 safety threshold exceeded in " << where << "\n";
        std::exit(2);
    }
}

template <int N_VERT>
struct Verifier {
    static constexpr int M_QUOT = N_VERT - 1;
    static constexpr int N_DIM = (M_QUOT * (M_QUOT - 1)) / 2;  // 6 for n=5, 10 for n=6
    static constexpr int N_ARCS = N_VERT * (N_VERT - 1);       // 20 for n=5, 30 for n=6
    static constexpr int HALF_N = N_DIM / 2;                   // 3 for n=5, 5 for n=6

    using Mat = std::array<std::array<i64, N_DIM>, N_DIM>;

    int arc_id[N_VERT][N_VERT];
    int arc_u[N_ARCS];
    int arc_v[N_ARCS];

    Mat Pi[N_ARCS];
    Mat Q[N_ARCS];

    // Sparse representation of Q[e] for fast matrix accumulation
    struct NonZero { int r, c; i64 val; };
    std::vector<NonZero> Q_nz[N_ARCS];

    // All n! permutations of arcs
    std::vector<std::array<int, N_ARCS>> all_arc_perms;
    int n_fact = 1;

    // Pascal table up to N_DIM
    i64 C_tab[N_DIM + 1][N_DIM + 1];
    i64 F_tab[N_DIM + 1];

    // Order ideal Gamma_q metadata for each q = 1..N_DIM
    struct CompMeta {
        std::vector<int> d;
        int box_size = 1;
        std::vector<int> strides;
        std::vector<int> gamma_idx;   // box_idx -> index in Gamma_q
        std::vector<i64> weight;      // (-1)^{|gamma|} * (N - |gamma|)! / prod (d_r - gamma_r)!
        std::vector<int> alpha_sum;   // |alpha| (= bidegree p)
    };

    struct LevelMeta {
        int q = 0;
        std::vector<std::vector<int>> vecs;  // all v in Gamma_q
        std::vector<int> deg;                // |v|
        std::vector<i64> fact;               // prod v_r!
        std::vector<int> parent_idx;         // index of v - e_{parent_coord}, or -1 for v=0
        std::vector<int> parent_coord;       // coordinate incremented from parent
        // For each coord r = 0..q-1, lines of indices where v_r = 0, 1, ..., m (m >= 1)
        std::vector<std::vector<std::vector<int>>> fd_lines;
        // All compositions d of N_DIM into q parts >= 1
        std::vector<CompMeta> comps;
        // Pre-grouped indices by degree k = 0..N_DIM
        std::array<std::vector<int>, N_DIM + 1> idx_by_deg;
    };

    std::array<LevelMeta, N_DIM + 1> level_meta;

    Verifier() {
        for (int i = 0; i <= N_DIM; ++i) {
            F_tab[i] = fact_i64(i);
            for (int j = 0; j <= N_DIM; ++j) {
                C_tab[i][j] = (i64)binom_i128(i, j);
            }
        }
        init_arcs_and_matrices();
        init_permutations();
        for (int q = 1; q <= N_DIM; ++q) {
            init_level_meta(q);
        }
    }

    static Mat mat_mul(const Mat& A, const Mat& B) {
        Mat C{};
        for (int i = 0; i < N_DIM; ++i) {
            for (int k = 0; k < N_DIM; ++k) {
                i64 aik = A[i][k];
                if (aik == 0) continue;
                for (int j = 0; j < N_DIM; ++j) {
                    C[i][j] += aik * B[k][j];
                }
            }
        }
        return C;
    }

    static i128 trace_prod(const Mat& A, const Mat& B) {
        i128 s = 0;
        for (int i = 0; i < N_DIM; ++i) {
            for (int j = 0; j < N_DIM; ++j) {
                s += (i128)A[i][j] * (i128)B[j][i];
            }
        }
        return s;
    }

    static i128 trace_mat(const Mat& A) {
        i128 s = 0;
        for (int i = 0; i < N_DIM; ++i) s += (i128)A[i][i];
        return s;
    }

    void init_arcs_and_matrices() {
        int idx = 0;
        for (int u = 0; u < N_VERT; ++u) {
            for (int v = 0; v < N_VERT; ++v) {
                if (u == v) {
                    arc_id[u][v] = -1;
                } else {
                    arc_id[u][v] = idx;
                    arc_u[idx] = u;
                    arc_v[idx] = v;
                    idx++;
                }
            }
        }
        if (idx != N_ARCS) throw std::runtime_error("Arc count mismatch");

        // Pair indexing for Lambda^2(C^{n-1})
        int pair_id[M_QUOT][M_QUOT];
        std::array<std::pair<int, int>, N_DIM> pairs{};
        for (int i = 0; i < M_QUOT; ++i) {
            for (int j = 0; j < M_QUOT; ++j) pair_id[i][j] = -1;
        }
        int pidx_cnt = 0;
        for (int i = 0; i < M_QUOT; ++i) {
            for (int j = i + 1; j < M_QUOT; ++j) {
                pair_id[i][j] = pidx_cnt;
                pairs[pidx_cnt++] = {i, j};
            }
        }
        if (pidx_cnt != N_DIM) throw std::runtime_error("Pair count mismatch");

        Mat sum_Pi{}, sum_Q{};
        for (int e = 0; e < N_ARCS; ++e) {
            int u = arc_u[e], v = arc_v[e];
            // Build full L(E_e): L[u][u] = +1, L[u][v] = -1
            int Lfull[N_VERT][N_VERT];
            std::memset(Lfull, 0, sizeof(Lfull));
            Lfull[u][u] = 1;
            Lfull[u][v] = -1;

            // Quotient eliminating vertex (N_VERT - 1): Ltilde[i][j] = L[i][j] - L[n-1][j]
            int Lt[M_QUOT][M_QUOT];
            for (int i = 0; i < M_QUOT; ++i) {
                for (int j = 0; j < M_QUOT; ++j) {
                    Lt[i][j] = Lfull[i][j] - Lfull[N_VERT - 1][j];
                }
            }
            // Self-check Lt^2 == Lt and tr(Lt) == 1
            int trLt = 0;
            for (int i = 0; i < M_QUOT; ++i) trLt += Lt[i][i];
            if (trLt != 1) throw std::runtime_error("tr(Lt) != 1");
            for (int i = 0; i < M_QUOT; ++i) {
                for (int j = 0; j < M_QUOT; ++j) {
                    int s = 0;
                    for (int k = 0; k < M_QUOT; ++k) s += Lt[i][k] * Lt[k][j];
                    if (s != Lt[i][j]) throw std::runtime_error("Lt not idempotent");
                }
            }

            // Build Pi[e] = Lt^{[2]} from exterior algebra action on e_{c1} ^ e_{c2}
            Mat P{};
            for (int col = 0; col < N_DIM; ++col) {
                int c1 = pairs[col].first;
                int c2 = pairs[col].second;
                if (c1 < 0 || c1 >= M_QUOT || c2 < 0 || c2 >= M_QUOT) throw std::runtime_error("Bad pair");
                for (int r = 0; r < M_QUOT; ++r) {
                    int val1 = Lt[r][c1];
                    if (val1 != 0 && r != c2) {
                        if (r < c2) P[pair_id[r][c2]][col] += val1;
                        else        P[pair_id[c2][r]][col] -= val1;
                    }
                    int val2 = Lt[r][c2];
                    if (val2 != 0 && r != c1) {
                        if (c1 < r) P[pair_id[c1][r]][col] += val2;
                        else        P[pair_id[r][c1]][col] -= val2;
                    }
                }
            }
            Pi[e] = P;

            // Build Q[e] = I - Pi[e]
            Mat Qe{};
            for (int i = 0; i < N_DIM; ++i) {
                for (int j = 0; j < N_DIM; ++j) {
                    Qe[i][j] = (i == j ? 1 : 0) - P[i][j];
                    sum_Pi[i][j] += P[i][j];
                    sum_Q[i][j] += Qe[i][j];
                    if (Qe[i][j] != 0) Q_nz[e].push_back({i, j, Qe[i][j]});
                }
            }
            Q[e] = Qe;

            // Self-check idempotency and trace of Pi[e] and Q[e]
            Mat P2 = mat_mul(P, P);
            Mat Q2 = mat_mul(Qe, Qe);
            if (P2 != P) throw std::runtime_error("Pi[e] not idempotent");
            if (Q2 != Qe) throw std::runtime_error("Q[e] not idempotent");
            if (trace_mat(P) != M_QUOT - 1) throw std::runtime_error("tr(Pi[e]) mismatch");
            if (trace_mat(Qe) != N_DIM - (M_QUOT - 1)) throw std::runtime_error("tr(Q[e]) mismatch");
        }

        // Self-check sum Pi[e] == 2n I, sum Q[e] == n(n-3) I
        for (int i = 0; i < N_DIM; ++i) {
            for (int j = 0; j < N_DIM; ++j) {
                i64 exp_P = (i == j ? 2 * N_VERT : 0);
                i64 exp_Q = (i == j ? N_VERT * (N_VERT - 3) : 0);
                if (sum_Pi[i][j] != exp_P) throw std::runtime_error("sum Pi != 2n I");
                if (sum_Q[i][j] != exp_Q) throw std::runtime_error("sum Q != n(n-3) I");
            }
        }
    }

    void init_permutations() {
        std::array<int, N_VERT> p;
        std::iota(p.begin(), p.end(), 0);
        n_fact = 0;
        do {
            std::array<int, N_ARCS> ap;
            for (int e = 0; e < N_ARCS; ++e) {
                ap[e] = arc_id[p[arc_u[e]]][p[arc_v[e]]];
            }
            all_arc_perms.push_back(ap);
            n_fact++;
        } while (std::next_permutation(p.begin(), p.end()));
    }

    u32 apply_arc_perm(const std::array<int, N_ARCS>& ap, u32 mask) const {
        u32 out = 0;
        u32 m = mask;
        while (m) {
            int e = __builtin_ctz(m);
            m &= (m - 1);
            out |= (1u << ap[e]);
        }
        return out;
    }

    // Canonical form via (outdeg, indeg)-bucket refinement + maximum bitmask under bucket-preserving S_n
    u32 canonicalize(u32 mask) const {
        int outd[N_VERT] = {0}, ind[N_VERT] = {0};
        u32 m = mask;
        while (m) {
            int e = __builtin_ctz(m);
            m &= (m - 1);
            outd[arc_u[e]]++;
            ind[arc_v[e]]++;
        }
        std::array<std::pair<int, int>, N_VERT> keyed;
        for (int v = 0; v < N_VERT; ++v) {
            keyed[v] = { (outd[v] << 4) | ind[v], v };
        }
        std::sort(keyed.begin(), keyed.end());

        // Partition into equal-signature buckets
        std::array<std::pair<int, int>, N_VERT> buckets{};
        int n_buckets = 0;
        int i = 0;
        while (i < N_VERT) {
            int j = i + 1;
            while (j < N_VERT && keyed[j].first == keyed[i].first) j++;
            buckets[n_buckets++] = {i, j};
            i = j;
        }

        // Enumerate Cartesian product of permutations inside buckets
        // keyed is sorted by (sig, v), so each bucket slice [l, r) is already ascending in v
        std::array<int, N_VERT> order;
        for (int k = 0; k < N_VERT; ++k) order[k] = keyed[k].second;

        u32 best = 0;
        auto dfs = [&](auto&& self, int b) -> void {
            if (b >= n_buckets || b >= N_VERT) {
                int invp[N_VERT];
                for (int pos = 0; pos < N_VERT; ++pos) invp[order[pos]] = pos;
                u32 pm = 0;
                u32 mm = mask;
                while (mm) {
                    int e = __builtin_ctz(mm);
                    mm &= (mm - 1);
                    pm |= (1u << arc_id[invp[arc_u[e]]][invp[arc_v[e]]]);
                }
                if (pm > best) best = pm;
                return;
            }
            int l = buckets[b].first, r = buckets[b].second;
            do {
                self(self, b + 1);
            } while (std::next_permutation(order.begin() + l, order.begin() + r));
        };
        dfs(dfs, 0);
        return best;
    }

    int stabilizer_size_bruteforce(u32 mask) const {
        int aut = 0;
        for (const auto& ap : all_arc_perms) {
            if (apply_arc_perm(ap, mask) == mask) aut++;
        }
        return aut;
    }

    struct OrbitRep {
        u32 mask;
        int orbit_size;
    };

    std::array<std::vector<OrbitRep>, N_DIM + 1> enumerate_all_orbits() const {
        std::array<std::vector<OrbitRep>, N_DIM + 1> levels;
        levels[0].push_back({0u, 1});

        for (int q = 1; q <= N_DIM; ++q) {
            std::unordered_set<u32> seen;
            seen.reserve(levels[q - 1].size() * 4 + 16);
            for (const auto& rep : levels[q - 1]) {
                u32 base = rep.mask;
                for (int e = 0; e < N_ARCS; ++e) {
                    if (base & (1u << e)) continue;
                    u32 cand = base | (1u << e);
                    u32 can = canonicalize(cand);
                    seen.insert(can);
                }
            }
            std::vector<u32> reps(seen.begin(), seen.end());
            std::sort(reps.begin(), reps.end());
            i128 orbit_sum = 0;
            levels[q].reserve(reps.size());
            for (u32 mask : reps) {
                int aut = stabilizer_size_bruteforce(mask);
                if (n_fact % aut != 0) throw std::runtime_error("Aut does not divide n!");
                int orb = n_fact / aut;
                orbit_sum += orb;
                levels[q].push_back({mask, orb});
            }
            i128 expected = binom_i128(N_ARCS, q);
            if (orbit_sum != expected) {
                std::cerr << "FATAL: Orbit sum mismatch at q=" << q
                          << " got " << to_string_i128(orbit_sum)
                          << " expected " << to_string_i128(expected) << "\n";
                std::exit(3);
            }
        }
        return levels;
    }

    void init_level_meta(int q) {
        auto& lm = level_meta[q];
        lm.q = q;

        // Generate all v in Gamma_q = {v in Z>=0^q : sum max(v_r, 1) <= N_DIM}
        // Order by increasing |v| (BFS / degree-ordered) so every v != 0 has an earlier parent v - e_r
        std::vector<int> cur(q, 0);
        std::vector<std::vector<int>> raw_vecs;
        auto gen_gamma = [&](auto&& self, int pos, int budget_left) -> void {
            if (pos == q) {
                raw_vecs.push_back(cur);
                return;
            }
            // remaining coords need at least 1 each -> remaining_min = q - 1 - pos
            int max_v = budget_left - (q - 1 - pos);
            // v_pos = 0 costs 1 from budget; v_pos = 1 costs 1; v_pos >= 2 costs v_pos
            cur[pos] = 0;
            self(self, pos + 1, budget_left - 1);
            for (int val = 1; val <= max_v; ++val) {
                cur[pos] = val;
                self(self, pos + 1, budget_left - val);
            }
        };
        gen_gamma(gen_gamma, 0, N_DIM);

        // Sort by total degree |v|, then lexicographically
        std::sort(raw_vecs.begin(), raw_vecs.end(), [](const std::vector<int>& a, const std::vector<int>& b) {
            int sa = std::accumulate(a.begin(), a.end(), 0);
            int sb = std::accumulate(b.begin(), b.end(), 0);
            if (sa != sb) return sa < sb;
            return a < b;
        });

        lm.vecs = std::move(raw_vecs);
        int M = (int)lm.vecs.size();
        lm.deg.resize(M);
        lm.fact.resize(M);
        lm.parent_idx.resize(M, -1);
        lm.parent_coord.resize(M, -1);

        std::map<std::vector<int>, int> vec_to_idx;
        for (int i = 0; i < M; ++i) {
            vec_to_idx[lm.vecs[i]] = i;
            int s = 0;
            i64 f = 1;
            for (int r = 0; r < q; ++r) {
                s += lm.vecs[i][r];
                f *= F_tab[lm.vecs[i][r]];
            }
            lm.deg[i] = s;
            lm.fact[i] = f;
            lm.idx_by_deg[s].push_back(i);
            if (s > 0) {
                // Find first nonzero coord to step from parent
                for (int r = 0; r < q; ++r) {
                    if (lm.vecs[i][r] > 0) {
                        std::vector<int> pv = lm.vecs[i];
                        pv[r]--;
                        int pidx = vec_to_idx.at(pv);
                        lm.parent_idx[i] = pidx;
                        lm.parent_coord[i] = r;
                        break;
                    }
                }
            }
        }

        // Precompute 1D forward-difference lines for each coordinate r = 0..q-1
        lm.fd_lines.resize(q);
        for (int r = 0; r < q; ++r) {
            std::map<std::vector<int>, std::vector<std::pair<int, int>>> groups;
            for (int i = 0; i < M; ++i) {
                std::vector<int> key;
                key.reserve(q - 1);
                for (int j = 0; j < q; ++j) if (j != r) key.push_back(lm.vecs[i][j]);
                groups[key].push_back({lm.vecs[i][r], i});
            }
            for (auto& kv : groups) {
                auto& pts = kv.second;
                std::sort(pts.begin(), pts.end());
                if (pts.size() <= 1) continue;
                std::vector<int> line;
                line.reserve(pts.size());
                for (int k = 0; k < (int)pts.size(); ++k) {
                    if (pts[k].first != k) throw std::runtime_error("Gap in Gamma_q line");
                    line.push_back(pts[k].second);
                }
                lm.fd_lines[r].push_back(std::move(line));
            }
        }

        // Precompute all compositions d = (d_0, ..., d_{q-1}) with d_r >= 1, sum d_r = N_DIM
        std::vector<int> dcur(q, 1);
        auto gen_comp = [&](auto&& self, int pos, int rem) -> void {
            if (pos == q - 1) {
                dcur[pos] = rem;
                CompMeta cm;
                cm.d = dcur;
                cm.strides.resize(q);
                int stride = 1;
                for (int r = q - 1; r >= 0; --r) {
                    cm.strides[r] = stride;
                    stride *= (dcur[r] + 1);
                }
                cm.box_size = stride;
                cm.gamma_idx.resize(cm.box_size);
                cm.weight.resize(cm.box_size);
                cm.alpha_sum.resize(cm.box_size);

                std::vector<int> g(q, 0);
                for (int b = 0; b < cm.box_size; ++b) {
                    int tmp = b;
                    int gsum = 0;
                    i64 denom = 1;
                    for (int r = q - 1; r >= 0; --r) {
                        int gr = tmp % (dcur[r] + 1);
                        tmp /= (dcur[r] + 1);
                        g[r] = gr;
                        gsum += gr;
                        denom *= F_tab[dcur[r] - gr];
                    }
                    cm.gamma_idx[b] = vec_to_idx.at(g);
                    i64 num = F_tab[N_DIM - gsum];
                    if (num % denom != 0) throw std::runtime_error("Multinomial not exact");
                    i64 mult = num / denom;
                    cm.weight[b] = (gsum & 1) ? -mult : mult;
                    cm.alpha_sum[b] = gsum;
                }
                lm.comps.push_back(std::move(cm));
                return;
            }
            int max_here = rem - (q - 1 - pos);
            for (int v = 1; v <= max_here; ++v) {
                dcur[pos] = v;
                self(self, pos + 1, rem - v);
            }
        };
        gen_comp(gen_comp, 0, N_DIM);
    }

    // Exact characteristic polynomial det(tau I_N + A) = sum_{k=0}^N e_k tau^{N-k}
    // via matrix powers A^2..A^{N/2}, trace inner products p_1..p_N, and Newton-LeVerrier in __int128.
    static void charpoly_newton(const Mat& A, std::array<i128, N_DIM + 1>& e_out) {
        std::array<i128, N_DIM + 1> p{};
        p[1] = trace_mat(A);

        if constexpr (N_DIM == 6) {
            Mat A2 = mat_mul(A, A);
            Mat A3 = mat_mul(A2, A);
            p[2] = trace_mat(A2);
            p[3] = trace_mat(A3);
            p[4] = trace_prod(A2, A2);
            p[5] = trace_prod(A2, A3);
            p[6] = trace_prod(A3, A3);
        } else if constexpr (N_DIM == 10) {
            Mat A2 = mat_mul(A, A);
            Mat A3 = mat_mul(A2, A);
            Mat A4 = mat_mul(A2, A2);
            Mat A5 = mat_mul(A4, A);
            p[2] = trace_mat(A2);
            p[3] = trace_mat(A3);
            p[4] = trace_mat(A4);
            p[5] = trace_mat(A5);
            p[6] = trace_prod(A3, A3);
            p[7] = trace_prod(A3, A4);
            p[8] = trace_prod(A4, A4);
            p[9] = trace_prod(A4, A5);
            p[10] = trace_prod(A5, A5);
        }

        e_out[0] = 1;
        for (int k = 1; k <= N_DIM; ++k) {
            i128 acc = 0;
            for (int j = 1; j <= k; ++j) {
                i128 term;
                if (__builtin_mul_overflow(e_out[k - j], p[j], &term)) {
                    std::cerr << "FATAL: __int128 overflow in newton_term\n";
                    std::exit(2);
                }
                check_i128(term, "newton_term");
                if (j & 1) acc += term;
                else       acc -= term;
            }
            if (acc % k != 0) {
                std::cerr << "FATAL: Newton identity non-exact division at k=" << k << "\n";
                std::exit(4);
            }
            e_out[k] = acc / k;
            check_i128(e_out[k], "newton_ek");
        }
    }

    struct Stats {
        u64 rep_evals = 0;
        i128 nonzero_monomials = 0;
        i128 zero_monomials = 0;
        i128 neg_monomials = 0;
        i128 min_pos_coeff = std::numeric_limits<i64>::max();
        i128 max_coeff = std::numeric_limits<i64>::min();
        i128 min_all_coeff = std::numeric_limits<i64>::max();
        std::array<i128, N_DIM + 1> bideg_sums{};
        std::array<i128, N_DIM + 1> bideg_nonzero{};
        std::array<i128, N_DIM + 1> bideg_min_pos{};

        Stats() {
            for (int p = 0; p <= N_DIM; ++p) {
                bideg_sums[p] = 0;
                bideg_nonzero[p] = 0;
                bideg_min_pos[p] = std::numeric_limits<i64>::max();
            }
        }

        void merge(const Stats& o) {
            rep_evals += o.rep_evals;
            nonzero_monomials += o.nonzero_monomials;
            zero_monomials += o.zero_monomials;
            neg_monomials += o.neg_monomials;
            if (o.min_pos_coeff < min_pos_coeff) min_pos_coeff = o.min_pos_coeff;
            if (o.max_coeff > max_coeff) max_coeff = o.max_coeff;
            if (o.min_all_coeff < min_all_coeff) min_all_coeff = o.min_all_coeff;
            for (int p = 0; p <= N_DIM; ++p) {
                bideg_sums[p] += o.bideg_sums[p];
                bideg_nonzero[p] += o.bideg_nonzero[p];
                if (o.bideg_min_pos[p] < bideg_min_pos[p]) bideg_min_pos[p] = o.bideg_min_pos[p];
            }
        }
    };

    // Thread-local scratch buffers to avoid allocations inside the inner loop
    struct Scratch {
        std::vector<Mat> mats;
        std::vector<std::array<i128, N_DIM + 1>> e_tab;
        std::vector<i128> buf;
        std::vector<i128> C_gamma;
        std::vector<i128> box;
    };

    // Process one digraph support mask (with q arcs) and accumulate weighted by orbit_size.
    // If out_slice_coeffs != nullptr, also record all (alpha, beta) -> coeff for cross-checking!
    void process_digraph(
        int q,
        u32 mask,
        int orbit_size,
        Scratch& sc,
        Stats& st,
        std::map<std::pair<std::vector<int>, std::vector<int>>, i128>* out_slice_coeffs = nullptr
    ) const {
        const auto& lm = level_meta[q];
        const int M = (int)lm.vecs.size();

        int arcs[N_DIM];
        int cnt = 0;
        u32 mm = mask;
        while (mm) {
            int e = __builtin_ctz(mm);
            mm &= (mm - 1);
            arcs[cnt++] = e;
        }
        if (cnt != q) throw std::runtime_error("Arc count != q");

        if ((int)sc.mats.size() < M) sc.mats.resize(M);
        if ((int)sc.e_tab.size() < M) sc.e_tab.resize(M);
        if ((int)sc.buf.size() < M) sc.buf.resize(M);
        if ((int)sc.C_gamma.size() < M) sc.C_gamma.resize(M);

        // 1. Build A(v) incrementally in Gamma_q and compute exact charpoly e_0..e_N
        // v = 0 is index 0
        std::memset(&sc.mats[0], 0, sizeof(Mat));
        sc.e_tab[0][0] = 1;
        for (int k = 1; k <= N_DIM; ++k) sc.e_tab[0][k] = 0;

        for (int idx = 1; idx < M; ++idx) {
            int pidx = lm.parent_idx[idx];
            int coord = lm.parent_coord[idx];
            sc.mats[idx] = sc.mats[pidx];
            for (const auto& nz : Q_nz[arcs[coord]]) {
                sc.mats[idx][nz.r][nz.c] += nz.val;
            }
            charpoly_newton(sc.mats[idx], sc.e_tab[idx]);
        }

        // 2. For each degree k = 0..N_DIM, apply q-D forward difference to e_k(v)
        sc.C_gamma[0] = 1;  // k = 0
        for (int k = 1; k <= N_DIM; ++k) {
            for (int idx = 0; idx < M; ++idx) {
                sc.buf[idx] = sc.e_tab[idx][k];
            }
            for (int r = 0; r < q; ++r) {
                for (const auto& line : lm.fd_lines[r]) {
                    int L = (int)line.size();
                    if (L == 2) {
                        sc.buf[line[1]] -= sc.buf[line[0]];
                    } else {
                        for (int step = 1; step < L; ++step) {
                            for (int j = L - 1; j >= step; --j) {
                                sc.buf[line[j]] -= sc.buf[line[j - 1]];
                            }
                        }
                    }
                }
            }
            // Extract exact C(gamma) for |gamma| == k
            for (int idx : lm.idx_by_deg[k]) {
                i64 f = lm.fact[idx];
                if (sc.buf[idx] % f != 0) {
                    std::cerr << "FATAL: Forward difference not divisible by gamma! at q=" << q
                              << " k=" << k << "\n";
                    std::exit(5);
                }
                sc.C_gamma[idx] = sc.buf[idx] / f;
                check_i128(sc.C_gamma[idx], "C_gamma");
            }
            // Exact algebraic self-check: higher-order differences (|gamma| > k) MUST annihilate degree-k e_k!
            for (int deg_hi = k + 1; deg_hi <= N_DIM; ++deg_hi) {
                for (int idx : lm.idx_by_deg[deg_hi]) {
                    if (sc.buf[idx] != 0) {
                        std::cerr << "FATAL: Nonzero higher-order difference at q=" << q
                                  << " k=" << k << " |gamma|=" << deg_hi << "\n";
                        std::exit(6);
                    }
                }
            }
        }

        // 3. For each composition d of N_DIM into q parts >= 1, run separable upper-triangular Pascal transform
        for (const auto& cm : lm.comps) {
            int B = cm.box_size;
            if ((int)sc.box.size() < B) sc.box.resize(B);

            for (int b = 0; b < B; ++b) {
                sc.box[b] = sc.C_gamma[cm.gamma_idx[b]] * (i128)cm.weight[b];
            }

            // Separable 1D Pascal transform along each coordinate r = 0..q-1
            for (int r = 0; r < q; ++r) {
                int dr = cm.d[r];
                int stride = cm.strides[r];
                int block = stride * (dr + 1);
                if (dr == 1) {
                    for (int base = 0; base < B; base += block) {
                        for (int off = 0; off < stride; ++off) {
                            sc.box[base + off] += sc.box[base + stride + off];
                        }
                    }
                } else {
                    for (int base = 0; base < B; base += block) {
                        for (int off = 0; off < stride; ++off) {
                            for (int j = 0; j < dr; ++j) {
                                i128 sum = sc.box[base + j * stride + off];
                                for (int g = j + 1; g <= dr; ++g) {
                                    sum += (i128)C_tab[g][j] * sc.box[base + g * stride + off];
                                }
                                sc.box[base + j * stride + off] = sum;
                            }
                        }
                    }
                }
            }

            // Read off [a^alpha b^{d-alpha}] c_0 = (-1)^{|alpha|} * box[b]
            for (int b = 0; b < B; ++b) {
                int p = cm.alpha_sum[b];
                i128 coeff = (p & 1) ? -sc.box[b] : sc.box[b];
                st.rep_evals++;
                if (coeff < st.min_all_coeff) st.min_all_coeff = coeff;
                if (coeff > st.max_coeff) st.max_coeff = coeff;

                if (coeff < 0) {
                    st.neg_monomials += orbit_size;
                } else if (coeff == 0) {
                    st.zero_monomials += orbit_size;
                } else {
                    st.nonzero_monomials += orbit_size;
                    if (coeff < st.min_pos_coeff) st.min_pos_coeff = coeff;
                    st.bideg_nonzero[p] += orbit_size;
                    if (coeff < st.bideg_min_pos[p]) st.bideg_min_pos[p] = coeff;
                }
                st.bideg_sums[p] += coeff * (i128)orbit_size;

                if (out_slice_coeffs != nullptr) {
                    std::vector<int> alpha(q), beta(q);
                    int tmp = b;
                    for (int r = q - 1; r >= 0; --r) {
                        int ar = tmp % (cm.d[r] + 1);
                        tmp /= (cm.d[r] + 1);
                        alpha[r] = ar;
                        beta[r] = cm.d[r] - ar;
                    }
                    (*out_slice_coeffs)[{alpha, beta}] = coeff;
                }
            }
        }
    }

    int run_full(int num_threads, const std::string& json_out_path) const {
        auto t0 = std::chrono::steady_clock::now();
        auto levels = enumerate_all_orbits();
        auto t_orb = std::chrono::steady_clock::now();
        double orb_sec = std::chrono::duration<double>(t_orb - t0).count();

        std::cout << "=== Engine II: exhaustive c_0 sign certificate (n=" << N_VERT
                  << ", m=" << M_QUOT << ", N=" << N_DIM
                  << ", arcs=" << N_ARCS << ", threads=" << num_threads << ") ===\n";
        std::cout << "Quotient: eliminate vertex " << (N_VERT - 1)
                  << " | Formulation: direct idempotent cone Q_e = I - Pi_e + Newton-LeVerrier + q-D finite-diff + Pascal\n";
        std::cout << "Orbit enumeration verified in " << std::fixed << std::setprecision(3)
                  << orb_sec << " s:\n";

        struct Task { int q; u32 mask; int orbit_size; };
        std::vector<Task> tasks;
        u64 total_classes = 0;
        for (int q = 1; q <= N_DIM; ++q) {
            total_classes += levels[q].size();
            i128 osum = 0;
            for (const auto& rep : levels[q]) {
                osum += rep.orbit_size;
                tasks.push_back({q, rep.mask, rep.orbit_size});
            }
            std::cout << "  q=" << std::setw(2) << q
                      << ": classes=" << std::setw(6) << levels[q].size()
                      << ", sum(orbit)=" << to_string_i128(osum)
                      << " == C(" << N_ARCS << "," << q << ")"
                      << ", |Gamma_q|=" << level_meta[q].vecs.size()
                      << ", comps=" << level_meta[q].comps.size() << "\n";
        }
        std::cout << "Total isomorphism classes (q=1.." << N_DIM << "): " << total_classes << "\n" << std::flush;

        // Sort tasks by descending q (or keep mixed) and use dynamic atomic chunking for load balance
        std::atomic<size_t> next_task{0};
        std::vector<Stats> thread_stats(num_threads);
        std::vector<std::thread> workers;
        workers.reserve(num_threads);

        for (int tid = 0; tid < num_threads; ++tid) {
            workers.emplace_back([&, tid]() {
                Scratch sc;
                Stats local;
                while (true) {
                    size_t start = next_task.fetch_add(16, std::memory_order_relaxed);
                    if (start >= tasks.size()) break;
                    size_t end = std::min(start + 16, tasks.size());
                    for (size_t i = start; i < end; ++i) {
                        process_digraph(tasks[i].q, tasks[i].mask, tasks[i].orbit_size, sc, local);
                    }
                }
                thread_stats[tid] = local;
            });
        }
        for (auto& th : workers) th.join();

        Stats total;
        for (int tid = 0; tid < num_threads; ++tid) total.merge(thread_stats[tid]);

        auto t_end = std::chrono::steady_clock::now();
        double total_sec = std::chrono::duration<double>(t_end - t0).count();
        double eval_sec = std::chrono::duration<double>(t_end - t_orb).count();

        // Expected total monomials = C(2*N_ARCS + N_DIM - 1, N_DIM)
        i128 expected_monomials = binom_i128(2 * N_ARCS + N_DIM - 1, N_DIM);
        i128 visited_monomials = total.nonzero_monomials + total.zero_monomials + total.neg_monomials;
        if (visited_monomials != expected_monomials) {
            std::cerr << "FATAL: Monomial count mismatch: visited=" << to_string_i128(visited_monomials)
                      << " expected=" << to_string_i128(expected_monomials) << "\n";
            return 10;
        }

        // Verify all N_DIM + 1 bidegree sums: C(N_DIM, p) * (n(n-3))^p * (2n)^{N_DIM - p}
        i128 grand_sum = 0;
        bool bideg_ok = true;
        i128 a_scale = N_VERT * (N_VERT - 3);
        i128 b_scale = 2 * N_VERT;

        std::cout << "\n--- EXACT CERTIFICATE RESULTS (n=" << N_VERT << ") ---\n";
        std::cout << "Total wall time:     " << std::fixed << std::setprecision(3) << total_sec
                  << " s (orbits: " << orb_sec << " s, eval: " << eval_sec << " s)\n";
        std::cout << "Rep evaluations:     " << total.rep_evals << "\n";
        std::cout << "Total monomials:     " << to_string_i128(visited_monomials)
                  << " == C(" << (2 * N_ARCS + N_DIM - 1) << "," << N_DIM << ")\n";
        std::cout << "Nonzero monomials:   " << to_string_i128(total.nonzero_monomials) << "\n";
        std::cout << "Zero monomials:      " << to_string_i128(total.zero_monomials) << "\n";
        std::cout << "Negative monomials:  " << to_string_i128(total.neg_monomials) << "\n";
        std::cout << "Coeff range (pos):   [" << to_string_i128(total.min_pos_coeff)
                  << ", " << to_string_i128(total.max_coeff) << "]\n";
        std::cout << "Min coeff (all):     " << to_string_i128(total.min_all_coeff) << "\n";

        std::cout << "\nBidegree Checksums (p = deg_a, N-p = deg_b):\n";
        for (int p = 0; p <= N_DIM; ++p) {
            i128 exp_sum = binom_i128(N_DIM, p);
            for (int i = 0; i < p; ++i) exp_sum *= a_scale;
            for (int i = 0; i < N_DIM - p; ++i) exp_sum *= b_scale;
            bool ok = (total.bideg_sums[p] == exp_sum);
            if (!ok) bideg_ok = false;
            grand_sum += total.bideg_sums[p];
            std::cout << "  (" << std::setw(2) << p << "," << std::setw(2) << (N_DIM - p) << "): "
                      << "nonzero=" << std::setw(13) << to_string_i128(total.bideg_nonzero[p])
                      << " min_pos=" << std::setw(3) << to_string_i128(total.bideg_min_pos[p])
                      << " sum=" << to_string_i128(total.bideg_sums[p])
                      << (ok ? " [EXACT]" : " [MISMATCH!]") << "\n";
        }
        i128 exp_grand = 1;
        for (int i = 0; i < N_DIM; ++i) exp_grand *= N_ARCS;
        std::cout << "Grand sum:           " << to_string_i128(grand_sum)
                  << " (expected " << N_ARCS << "^" << N_DIM << " = " << to_string_i128(exp_grand) << ")"
                  << (grand_sum == exp_grand ? " [EXACT]" : " [MISMATCH!]") << "\n";

        if (!bideg_ok || grand_sum != exp_grand) {
            std::cerr << "FATAL: Bidegree checksum mismatch!\n";
            return 11;
        }

        if (!json_out_path.empty()) {
            std::ofstream ofs(json_out_path);
            ofs << "{\n";
            ofs << "  \"n\": " << N_VERT << ",\n";
            ofs << "  \"quotient_eliminated_vertex\": " << (N_VERT - 1) << ",\n";
            ofs << "  \"compound_dim\": " << N_DIM << ",\n";
            ofs << "  \"arc_count\": " << N_ARCS << ",\n";
            ofs << "  \"num_variables\": " << (2 * N_ARCS) << ",\n";
            ofs << "  \"threads\": " << num_threads << ",\n";
            ofs << "  \"algorithm\": \"idempotent_cone_Q_e_Newton_LeVerrier_qD_forward_diff_Pascal_int128\",\n";
            ofs << "  \"orbit_enum_seconds\": " << std::fixed << std::setprecision(4) << orb_sec << ",\n";
            ofs << "  \"eval_seconds\": " << std::fixed << std::setprecision(4) << eval_sec << ",\n";
            ofs << "  \"total_seconds\": " << std::fixed << std::setprecision(4) << total_sec << ",\n";
            ofs << "  \"isomorphism_classes_by_q\": [";
            for (int q = 1; q <= N_DIM; ++q) {
                if (q > 1) ofs << ", ";
                ofs << levels[q].size();
            }
            ofs << "],\n";
            ofs << "  \"total_isomorphism_classes\": " << total_classes << ",\n";
            ofs << "  \"rep_evaluations\": " << total.rep_evals << ",\n";
            ofs << "  \"total_monomials\": " << to_string_i128(visited_monomials) << ",\n";
            ofs << "  \"nonzero_monomials\": " << to_string_i128(total.nonzero_monomials) << ",\n";
            ofs << "  \"zero_monomials\": " << to_string_i128(total.zero_monomials) << ",\n";
            ofs << "  \"negative_monomials\": " << to_string_i128(total.neg_monomials) << ",\n";
            ofs << "  \"min_positive_coeff\": " << to_string_i128(total.min_pos_coeff) << ",\n";
            ofs << "  \"max_coeff\": " << to_string_i128(total.max_coeff) << ",\n";
            ofs << "  \"grand_sum\": " << to_string_i128(grand_sum) << ",\n";
            ofs << "  \"bidegree_table\": [\n";
            for (int p = 0; p <= N_DIM; ++p) {
                ofs << "    {\"deg_a\": " << p << ", \"deg_b\": " << (N_DIM - p)
                    << ", \"nonzero\": " << to_string_i128(total.bideg_nonzero[p])
                    << ", \"min_pos\": " << to_string_i128(total.bideg_min_pos[p])
                    << ", \"sum\": " << to_string_i128(total.bideg_sums[p]) << "}"
                    << (p < N_DIM ? "," : "") << "\n";
            }
            ofs << "  ]\n";
            ofs << "}\n";
            ofs.close();
        }

        return (total.neg_monomials == 0) ? 0 : 20;
    }

    // Dump exact coefficients for a specific subset of arcs (for direct Python Bareiss cross-check)
    int run_slice_dump(const std::vector<std::pair<int, int>>& arc_list) const {
        u32 mask = 0;
        for (auto [u, v] : arc_list) {
            if (u < 0 || u >= N_VERT || v < 0 || v >= N_VERT || u == v) {
                throw std::runtime_error("Invalid arc in slice");
            }
            mask |= (1u << arc_id[u][v]);
        }
        int q = __builtin_popcount(mask);
        if (q < 1 || q > N_DIM) throw std::runtime_error("Slice arc count out of range [1, N_DIM]");
        Scratch sc;
        Stats st;
        std::map<std::pair<std::vector<int>, std::vector<int>>, i128> coeffs;
        process_digraph(q, mask, 1, sc, st, &coeffs);
        // Print sorted arcs in mask
        std::cout << "ARCS";
        for (int e = 0; e < N_ARCS; ++e) {
            if (mask & (1u << e)) std::cout << " " << arc_u[e] << ":" << arc_v[e];
        }
        std::cout << "\n";
        for (const auto& kv : coeffs) {
            const auto& a = kv.first.first;
            const auto& b = kv.first.second;
            for (int i = 0; i < q; ++i) std::cout << (i ? "," : "") << a[i];
            std::cout << " ";
            for (int i = 0; i < q; ++i) std::cout << (i ? "," : "") << b[i];
            std::cout << " " << to_string_i128(kv.second) << "\n";
        }
        return 0;
    }
};

static std::vector<std::pair<int, int>> parse_arcs(const std::string& spec) {
    std::vector<std::pair<int, int>> out;
    std::stringstream ss(spec);
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        auto pos = tok.find(':');
        if (pos == std::string::npos) throw std::runtime_error("Bad arc spec (use u:v,u:v)");
        int u = std::stoi(tok.substr(0, pos));
        int v = std::stoi(tok.substr(pos + 1));
        out.push_back({u, v});
    }
    return out;
}

int main(int argc, char** argv) {
    int n = 6;
    int threads = 10;
    std::string json_out;
    std::string slice_spec;
    const char* usage = " --n {5|6} [--threads T (1..1024)] [--json-out path] [--slice u:v,...]\n";

    try {
        for (int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
            else if (arg == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
            else if (arg == "--json-out" && i + 1 < argc) json_out = argv[++i];
            else if (arg == "--slice" && i + 1 < argc) slice_spec = argv[++i];
            else {
                std::cerr << "Usage: " << argv[0] << usage;
                return 1;
            }
        }
    } catch (const std::exception&) {
        std::cerr << "Invalid numeric argument. Usage: " << argv[0] << usage;
        return 1;
    }
    if (threads < 1 || threads > 1024) {
        std::cerr << "--threads must lie in [1, 1024]\n";
        return 1;
    }

    try {
        if (n == 5) {
            Verifier<5> v;
            if (!slice_spec.empty()) return v.run_slice_dump(parse_arcs(slice_spec));
            return v.run_full(threads, json_out);
        } else if (n == 6) {
            Verifier<6> v;
            if (!slice_spec.empty()) return v.run_slice_dump(parse_arcs(slice_spec));
            return v.run_full(threads, json_out);
        }
    } catch (const std::exception& ex) {
        std::cerr << "FATAL: " << ex.what() << "\n";
        return 7;
    }
    std::cerr << "Unsupported n=" << n << " (expected 5 or 6)\n";
    return 1;
}
