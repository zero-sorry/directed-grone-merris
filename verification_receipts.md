# Verification Run Summary (Version 2.3)

This file records the reproducible Lean 4 formalization gate, multi-kernel environment replay, and exact computational verification runs for Version 2.3 (2026-12-18). Repository-wide file checksums are provided separately in `SHA256SUMS`.

**Environment.** Linux, CPU only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`), `g++ (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0`, Python 3.12.3 (standard library only), `nice -n 19`, limited to 4 worker threads (`LEAN_NUM_THREADS=4`, `OMP_NUM_THREADS=4`, `THREADS=4`).

---

## 1. Lean 4 Formalization Gate and 3-Kernel Replay (`lean/`)

- **Toolchain:** Stable `leanprover/lean4:v4.37.0` ([`lean/lean-toolchain`](lean/lean-toolchain)) and Mathlib tag `v4.37.0` at revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` ([`lean/lake-manifest.json`](lean/lake-manifest.json)).
- **Gate command:**
  ```bash
  cd lean
  lake exe cache get
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 LEAN_NUM_THREADS=4 nice -n 19 bash scripts/gate.sh
  ```
- **Run window (UTC):** `2026-12-18T08:48:37Z` to `2026-12-18T08:48:59Z` (22 s, exit code `0`, final line `GATE: PASS`).

| Stage | Check | Result |
|---|---|---|
| `[1/4]` | `scripts/style_check.py` | 10 files, 1,900 code lines; longest declaration `bahmani_signed_conjecture_4_5_from_hull_frame` (100 code lines); `style audit: 0 violations` |
| `[2/4]` | `lake build --wfail` | `Build completed successfully (3741 jobs)` (`0` warnings) |
| `[3/4]` | `scripts/AxiomAudit.lean` | `DirectedGroneMerris axiom audit: 10 modules, 277 declarations checked, 0 violations` (139 source `theorem` declarations and 49 definitions/structures, expanding to 277 kernel declarations of which 196 are theorem objects including generated projections and auxiliaries; dependencies strictly within `propext`, `Classical.choice`, `Quot.sound`) |
| `[4/4]` | `lake env leanchecker` | All 10 modules replayed in a fresh kernel process (`0` errors) |

- **3-kernel environment replay receipt (`integral --multi-kernel`):**
  - **Receipt ID:** `int_629be130938d9fac`
  - **Lean input tree SHA-256:** `08707da1550d318eef8d1676e4991cd9744f8a7549f65438106235b3c156edaf`
  - **Receipt SHA-256:** `966c1a4f2bb12f7b623984aba5157630f4e246ee4ca9a77a0d7f92e8ad51f9d3`
  - **Completed (UTC):** `2026-12-18T08:50:43Z` (82.4 s total, verdict `PASS`, freshness `FRESH`)
  - **Multi-kernel export and replay:** `lake env leanexport` exported the full compiled environment (`1,471.7 MiB` NDJSON, 46.2 s), and both `con-leche --verified` (6.6 s) and `con-ron --verified` (11.2 s) independently accepted all **294,220** declarations (`con-leche` == `con-ron` declaration count).

---

## 2. Default Computational Verification Suite (`verify/run_all.sh`)

- **Command:**
  ```bash
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 THREADS=4 nice -n 19 bash verify/run_all.sh
  ```
- **Run window (UTC):** `2026-12-18T08:50:59Z` to `2026-12-18T08:52:09Z` (70 s, exit code `0`).
- **Build and folder hygiene:** All C++17 binaries and intermediate logs are compiled and written inside an ephemeral `mktemp -d` directory removed on exit. The runner verified `No file under the paper folder was created or modified.` (`0` `__pycache__` directories) and exited with `ALL VERIFICATION CHECKS PASSED (total 70 s)`.
- **Step timings and summary (steps `[1]`–`[10]`, `[12]`, `[13]`):**
  - `[1]` (`0.1 s`): Self-tests of `hull_frame_exact.py` and `sturm_exact.py` pass.
  - `[2]` (`5.8 s`): `verify_hull_frame.py` — `[H1]` 492 configurations (259 degenerate), F1–F7 hold; `[H2]` 984 signed rational pairs $(W, E)$; `[H3]` 553 nested pairs and 553 split certificates (including $k = 1$, $\Theta^- = 0$); `[H4]` all 56 nonempty threshold graphs on $3 \le n \le 6$ (242 equality instances across selected top-$k$ eigenspace bases) and 49 acyclic subspaces; `[H5]` 10 designed real Jordan forms (64 values of $k$, 20 split, 4 Sturm certificates); `[H6]` Example 5.3 exact; `[H7]` cube dissection and boundary remarks; `[H8]` 3 negative controls (`838` configurations total, $\Theta \in [0,1]$).
  - `[3]` (`18.4 s`): `verify_dgm_brouwer.py` (independent of the hull frame) — `[B1]` 4,176 matrices, `0` violations; `[B2]` 80 bordered matrices, `0` violations; `[B3]` 84 compound positivity evaluations; `[D1]` 4,096 + 326 matrices via spectral-abscissa polynomials, `0` violations; `[D2]` 108 matrices on $6$–$8$ vertices via neighbouring-order Sturm certificates (`0` failures for Theorems D and B, 40 split cutoffs tightened by bisection); `[D3]` 1,188 graphs, `0` violations; `[D4]` 500 signed symmetric matrices, `0` violations; `[D5]` 1,290 split patterns, `0` violations; `[D6]` 14 budget facts and exact witnesses (including the $157/40$ four-vertex cubic witness).
  - `[4]` (`0.9 s`): `verify_terminal_cluster.py` — `[T1]` 60 supports across all $k$; `[T2]` irreducible single-sink cubic and tied-weight linear eigenvalues; `[T3]` Burnside source-free sink-split table at $n = 7$ ($q = 7\dots 20$); `[T4]` 32 exact evaluations at $n = 7, 8$.
  - `[5]` (`0.2 s`): `check_exact_identities.py` — `8/8` exact identity, witness, and 64/128-bit arithmetic bound groups pass.
  - `[6]`–`[8]` (`3.1 s`, `0.0 s`, `34.2 s`): Compile and run Engine II (`c0_engine_newton.cpp`, `-Wall -Wextra -Werror`) — at $n = 5$: 616 classes, `7,171,140` nonzero, `973,920` zero, **`0` negative**, range `[1, 36]`, 7 bidegree sums exact; at $n = 6$: 78,695 classes, `332,499,425,805` nonzero, `7,533,023,523` zero, **`0` negative**, range `[1, 33349]`, 11 bidegree sums exact.
  - `[9]` (`1.3 s`): `cross_check_slices.py` — 12 exact rational $6 \times 6$ instances and 11 direct orbit-free polynomial slices (`77,669` full-support coefficients, `57,725` nonzero, `0` mismatches, `0` negative).
  - `[10]` (`1.0 s`): Compile and run Engine I (`c0_engine_subset_dp.cpp`, `-Wall -Wextra -Werror`) at $n = 5$ — identical nonzero/zero/negative counts, range, and all 7 bidegree `(count, min, sum)` entries to Engine II.
  - `[12]` (`0.7 s`): `verify_all_n_and_obstructions.py` — `[A]`–`[I]` pass (including the exact $(3,1)$ zero-restriction census `12/30/24/6`, `192/495` unstable four-variable zero-restrictions, persistence of instability at $a_{12} = 1$, Engine III prime moduli and CRT bounds, Cauchy–Binet sign counts, and the five principal-minor witnesses of Proposition 12.3).
  - `[13]` (`3.5 s`): Compile and run Engine III (`c0_engine_modular.cpp`, `-Wall -Wextra -Werror`) at $n = 5$ (`--mode full`) — independently reproduces all 616 classes, `7,171,140` nonzero, `973,920` zero, **`0` negative**, range `[1, 36]`, and all 7 bidegree sums.

---

## 3. Extended Verification Modes (`FULL=1 N7=1`)

Running `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 FULL=1 N7=1 bash verify/run_all.sh` (`2,948 s` wall clock, peak RSS `1.45 GB`, exit code `0`) on the same C++17 and Python verifier logic executes all 14 steps, adding:

- **Step `[11]` (`FULL=1`, `301.8 s`):** Engine I (`c0_engine_subset_dp.cpp`) exhaustive recomputation of $c_0^{(2)}$ at $n = 6$, matching Engine II's `332,499,425,805` nonzero, `7,533,023,523` zero, **`0` negative**, range `[1, 33349]`, and all 11 per-bidegree `(count, min, sum)` triples.
- **Step `[12]` (`FULL=1`, `7.0 s`):** Adds the $(5, 2)$ directed-path Cauchy–Binet sign count (`4,688` positive, `640` negative) of Proposition 12.2, alongside enlarged Part I families in steps `[2]`–`[4]`.
- **Step `[14]` (`N7=1`, `2,514.5 s`):** Single-engine exploratory scan by Engine III (`c0_engine_modular.cpp`, modular CRT + internal bidegree inclusion–exclusion determinant check; recorded in `SUPPLEMENT_PART_II.md` Section 11.3 as supporting computational evidence rather than a proved theorem) across all `100` seven-arc and `1,270` eight-arc source-free classes at $n = 7$, where Theorem 8 already proves `95/100` seven-arc and `1,145/1,270` eight-arc classes analytically via Corollary 11.5 and Proposition 11.4 and Engine III scans the remaining `5` seven-arc and `125` eight-arc residual classes (`2,044,689,580` rank-box monomials) as well as all `100` and `1,270` representatives directly:

| $(k, \text{arcs})$ | classes (residual not covered by Theorem 8) | rank-box monomials (all representatives) | nonzero | zero | negative | largest | exact CRT bound ($< \lfloor p_1p_2/4\rfloor$) |
|---|---|---|---|---|---|---|---|
| $(2, 7)$ | 100 (5) | 524,104,000 | 445,096,547 | 79,007,453 | **0** | 37,013,760 | 19,319,222,776,800,375 ($\approx 2^{54.1}$) |
| $(3, 7)$ | 100 (5) | 16,125,247,600 | 15,278,027,650 | 847,219,950 | **0** | 107,601,177,600 | 12,214,189,743,862,532,765,625 ($\approx 2^{73.4}$) |
| $(2, 8)$ | 1,270 (125) | 12,316,175,520 | 11,186,524,660 | 1,129,650,860 | **0** | 57,062,880 | 125,345,635,799,924,736 ($\approx 2^{56.8}$) |

  Step `[14]` also runs reproducible non-exhaustive seeded samples at $(n, k) = (7, 2)$: `200` random labelled source-free 9-arc supports (seed `1`, `2,616,633,600` rank-box monomials, `0` negative) and `50` 10-arc supports (seed `2`, `647,865,600` rank-box monomials, `0` negative).

**Note on mode-dependent counts.** Both the default run and `--full` use fixed seeds, but `--full` enlarges earlier families that share a seeded PRNG stream with later draws, so `[H4]` checks `49` acyclic subspaces in default mode versus `35` under `FULL=1`, and `[D2]` tightens `40` split cutoffs in default mode versus `37` under `FULL=1`. Every assertion passes in both modes.
