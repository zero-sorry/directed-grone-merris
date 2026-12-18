# A Convex-Hull Dual Frame for Laplacian Eigenvalue Sums

**One-line Grone–Merris–Bai, three-line Brouwer's Laplacian inequality, and weighted, signed, directed extensions for all orders**

**Author:** David Robinson · ORCID [0009-0007-5405-8960](https://orcid.org/0009-0007-5405-8960)  
**Correspondence:** `zerosorry@proton.me` · **Website:** [zerosorry.org](https://zerosorry.org)  
**Version:** 2.3 · **Date:** 2026-12-18 · **Repository:** [github.com/zero-sorry/directed-grone-merris](https://github.com/zero-sorry/directed-grone-merris)

---

## Mathematical summary

A single elementary construction from classical convex geometry (the **convex-hull dual frame**, Theorem A) yields:

- a **one-line proof** of the Grone–Merris–Bai theorem;
- a **three-line proof** of Brouwer's Laplacian inequality without split graphs or orthogonal-projection routing;
- **weighted, signed, and directed extensions** of both inequalities for every order $n$ and every $1 \le k \le n - 1$ (Theorems B and D); and
- the universal real-matrix bound $\sum_{j=1}^m|\operatorname{Re}\lambda_j(M)| \le \sum_{i\ne j}|M_{ij}| + \sum_i\bigl|\sum_j M_{ij}\bigr|$ for every real square matrix $M$ (Corollary B′(4)).

**The construction.** Let $W$ be a real zero-diagonal $n \times n$ matrix with Laplacian $L(W) = \operatorname{diag}(W\mathbf 1) - W$, and let $E$ be any real $k$-dimensional invariant subspace of the quotient operator $\tilde L(W)$ on $\mathbb R^n/\operatorname{span}(\mathbf 1)$. Choosing a basis of $E$ embeds the $n$ vertices as points $p_0, \dots, p_{n-1} \in \mathbb R^k$. Using the divergence theorem on a vertex-only boundary triangulation of their convex hull $K$, the normalized outward normals $\beta_u = (k\operatorname{Vol}K)^{-1}\sum_{\Delta\ni u}|\Delta|\,n_\Delta$ define a matrix $\Theta_{uv} = \langle\beta_u, p_u - p_v\rangle \in [0,1]^{n\times n}$ (a ratio of pyramid volumes inside $K$) with:

1. $\operatorname{tr}(\tilde L(W)|_E) = \sum_{u\ne v}W_{uv}\Theta_{uv}$ (Lemma 1(a), reflecting $\frac{d}{dt}\log\operatorname{Vol}K = \operatorname{tr}M$ under the flow $\dot\Phi = L(W)\Phi$);
2. zero diagonal and all column sums $\sum_u\Theta_{uv} = k$ (Lemma 1(b));
3. characteristic polynomial $x^{n-k-1}(x - k)(x + 1)^k$, identical to $K_{k+1} \sqcup (n - k - 1)K_1$, hence $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \binom{k+1}{2}$ (Lemma 1(c)).

Thus $\Theta$ behaves as a **fractional $(k+1)$-clique**: column sums $k$ explain the $k$ in Grone–Merris, and the pair sum $\binom{k+1}{2}$ is the edge count of $K_{k+1}$, explaining the constant in Brouwer's bound. Combined with real invariant flags (Lemma 2), this yields:

$$S_k(W) \;\le\; \sum_v T_k\bigl((W_{uv})_{u\ne v}\bigr) \qquad\text{(Theorem B, directed Grone–Merris)},$$
$$S_k(W) \;\le\; \sum_{u<v}\max(W_{uv}, W_{vu}, 0) + T_{\binom{k+1}{2}}\bigl((\min(W^+_{uv}, W^+_{vu}))_{u<v}\bigr) \qquad\text{(Theorem D, directed Brouwer)},$$

where $S_k(W)$ is the sum of the $k$ largest real parts of the nontrivial eigenvalues of $L(W)$ and $T_k$ sums the $k$ largest entries. For symmetric $W$, Theorems B and D directly recover the Grone–Merris–Bai theorem, Brouwer's Laplacian inequality, and Bahmani's weighted and signed Brouwer bounds without Bai's split-graph theorem or the routing lemmas of Kothari and Tudose.

---

## Documents and repository layout

| Path | Contents |
|---|---|
| [`SPECIALIST_NOTE.md`](SPECIALIST_NOTE.md) · [`SPECIALIST_NOTE.pdf`](SPECIALIST_NOTE.pdf) · [`SPECIALIST_NOTE.tex`](SPECIALIST_NOTE.tex) | **Start here (4-page PDF).** Self-contained pure-mathematics note (Markdown, compiled PDF, and AMS-article LaTeX source): Lemma 1(a)–(c), Theorem A, the 1-line proof of Grone–Merris–Bai, the 3-line proof of Brouwer's inequality, and concise statements of Theorems B and D. |
| [`PAPER.md`](PAPER.md) · [`paper.pdf`](paper.pdf) · [`paper.tex`](paper.tex) | **Main manuscript (Version 2.3, Part I standalone).** Complete proofs of Theorems 1 and A–D, Lemmas 1–2, Corollaries B′ and D′, sharp witnesses and examples, prior work, open problems, and verification appendix (Markdown, compiled PDF, and AMS-article LaTeX source). |
| [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md) | **Companion supplement (Part II, Sections 7–12).** Exact coefficientwise positivity certificates for $c_0^{(2)}$ at $n = 5, 6$ (two independent C++17 programs, $332{,}499{,}425{,}805$ nonzero coefficients at $n = 6$), source and terminal-cluster recursions and seven-vertex structural reductions (Theorems 6–8, Proposition 11.4, Corollary 11.5), supporting single-engine exploratory scans at $n = 7$ (Engine III), and structural proof barriers (Theorem 5, Propositions 12.1–12.3). |
| [`lean/`](lean/README.md) | **Lean 4 formalization** (`v4.37.0`, `0 sorry`, standard axioms only): algebraic and combinatorial core (Lemma 1(a)–(d), inequality steps of Theorems B–D from certificates, Brouwer's 3-line argument, Bahmani's Conjecture 4.5, Example 5.3) and special cases of Theorem A ($k = 1$, configurations whose convex hull is a simplex, convex polygons). |
| [`verify/`](verify/README.md) | **Exact verification suite** (`verify/run_all.sh`): Python standard-library exact rational checks for Part I (including independent Sturm checks of Theorems B and D without the hull frame) and C++17 exact engines for Part II. |
| [`verification_receipts.md`](verification_receipts.md) | Measured runs of `verify/run_all.sh` and `lean/scripts/gate.sh`, multi-kernel Lean replay receipt, and per-step verification summaries. |
| [`CHANGELOG.md`](CHANGELOG.md) | Release history across Versions 2.0, 2.1, 2.2, and 2.3. |

---

## Verification and formalization

### Verification scope

| Layer | What it covers |
|---|---|
| **Lean 4** ([`lean/`](lean/README.md), `0 sorry`, stable `v4.37.0`) | The algebraic and combinatorial layer of Part I: Lemma 1(a)–(d), every inequality step of Theorems B and D and split-case Theorem C from a certificate $\Theta$ and the trace representation, Brouwer's three-line argument (Corollary D′(1)), both proofs of Bahmani's Conjecture 4.5 (Corollary D′(3)), conjugate-degree Grone–Merris–Bai (Corollary B′(3)), the entrywise bounds behind Corollaries B′(1) and B′(4), Example 5.3 end to end, and Theorem A for $k = 1$, configurations whose convex hull is a single $k$-simplex spanned by $k + 1$ vertices (every $k$, not general simplicial polytopes), and convex polygons ($k = 2$ given a hull cycle). |
| **Exact computation** ([`verify/run_all.sh`](verify/run_all.sh)) | Finite exact rational checks of Part I ([H1]–[H8], [B1]–[B3], [D1]–[D6], including independent Sturm certificates on $108$ matrices in [D2]) and [T1]–[T4], plus the exhaustive exact coefficient certificates of `SUPPLEMENT_PART_II.md` (Theorems 3 and 4 cross-verified via Engines I–II, with Engine III reproduction at $n = 5$, and supporting single-engine exploratory scans of the $n = 7$ seven- and eight-arc source-free layers in Section 11.3). These programs are not formally verified. |
| **Written proof** | Theorem A for general polytopes ($k \ge 3$ facet triangulations, $k = 2$ without a given hull cycle, and the divergence-theorem identities (4.4)); the spectral bridge (Lemma 2 and the link from invariant subspaces to eigenvalue sums, taken as explicit hypotheses in Lean); Theorem 1, Corollary 3.2, remaining corollaries and remarks; and the written reductions of `SUPPLEMENT_PART_II.md` (including Theorem 8, Proposition 11.4, and Corollary 11.5). |

### One-command exact verification (`verify/`)

Requirements: `bash`, a C++17 compiler with OpenMP (tested with g++ 13.3), and Python 3.8+ (standard library only, CPU only). Compilation and temporary files stay inside a `mktemp -d` directory removed on exit; the script checks that no file under this repository changes.

```bash
bash verify/run_all.sh               # default suite (steps 1-10, 12, 13): ~50 s on 24 threads (~72 s on 4 threads)
FULL=1 bash verify/run_all.sh        # adds Engine I at n = 6 (step 11), Prop. 12.2 (5,2) count, larger Part I families
N7=1 bash verify/run_all.sh          # adds Section 11.3 exploratory scan at n = 7 and seeded samples (step 14, Engine III)
FULL=1 N7=1 bash verify/run_all.sh   # complete suite
```

Optional environment variables: `THREADS` (default: online cores), `CXX` (default `g++`), `PYTHON` (default `python3`). See [`verify/README.md`](verify/README.md) for per-script descriptions and [`verification_receipts.md`](verification_receipts.md) for measured runs, counts, and mode-dependent random-stream notes.

### Lean 4 gate (`lean/`)

Requirements: [`elan`](https://github.com/leanprover/elan) (installs pinned stable toolchain `leanprover/lean4:v4.37.0`), network access for the Mathlib `v4.37.0` cache, and ~8 GB disk space.

```bash
cd lean
lake exe cache get        # Mathlib v4.37.0 build cache
bash scripts/gate.sh      # style audit, lake build --wfail, axiom audit, leanchecker replay -> GATE: PASS
```

The exported environment ($294{,}220$ declarations including Lean and Mathlib imports) is additionally replayed by `con-leche --verified` and `con-ron --verified` (see [`verification_receipts.md`](verification_receipts.md)). Detailed declaration mappings and explicit hypotheses appear in [`lean/README.md`](lean/README.md).

---

## Citation

> David Robinson (ORCID [0009-0007-5405-8960](https://orcid.org/0009-0007-5405-8960)), *A Convex-Hull Dual Frame for Laplacian Eigenvalue Sums: Short Proofs of Grone–Merris–Bai, Brouwer's Inequality, and Directed Extensions*, Version 2.3, 2026-12-18. [github.com/zero-sorry/directed-grone-merris](https://github.com/zero-sorry/directed-grone-merris).

```bibtex
@misc{robinson2026directedgronemerris,
  author       = {Robinson, David},
  title        = {A Convex-Hull Dual Frame for {Laplacian} Eigenvalue Sums: Short Proofs of {Grone--Merris--Bai}, {Brouwer}'s Inequality, and Directed Extensions},
  year         = {2026},
  note         = {Version 2.3, 2026-12-18; manuscript, specialist note, Part II supplement, Lean 4 formalization, and verification suite},
  howpublished = {\url{https://github.com/zero-sorry/directed-grone-merris}}
}
```
