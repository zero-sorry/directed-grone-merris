# Changelog

## Version 2.3 (2026-12-18)

- Re-scoped Theorem 8 in `SUPPLEMENT_PART_II.md` strictly to the analytically proved seven-vertex reductions (all supports with a source or a Proposition 11.4 terminal cluster, settling $95/100$ seven-arc and $1{,}145/1{,}270$ eight-arc source-free classes via Theorem 6(b), Proposition 11.4, Corollary 11.5, and the cross-verified $n \le 6$ certificates), and moved the three Engine III rows covering the remaining $5$ seven-arc and $125$ eight-arc residual classes ($2{,}044{,}689{,}580$ rank-box monomials) into a separate subsection clearly marked as supporting single-engine computational evidence rather than a proved theorem.
- Restored the explicit off-diagonal restriction ($u \ne v$, excluding the diagonal zero $W_{vv} = 0$) when selecting the $k$-th largest column threshold $\tau_v$ in Remark 5.2(iii) of `PAPER.md`, and stated explicitly in Corollary D′(3) that $\mu_1 \ge \dots \ge \mu_{n-1}$ are the nontrivial eigenvalues of $L(W)$ on $\mathbf 1^\perp$.
- Replaced shorthand references to "`[0,1]`-valued dual frames" in `lean/README.md`, the `lean/DirectedGroneMerris/DualFrame.lean` docstrings, and Section 1.3, Remark 4.1, and Remark 6.1 of `PAPER.md` with the exact distinction between the dual frame $B$ and its $[0,1]$-valued associated matrix $\Theta$ ($\Theta_{uv} = \sum_i B_{ui}(\Phi_{ui} - \Phi_{vi})$).
- Updated post-split `SUPPLEMENT_PART_II.md` pointers in `verify/` and recorded fresh Version 2.3 verification receipts in `verification_receipts.md`.
- Updated the `[Rob26]` citation title in `PAPER.md` to Version 1.1, added the AI-assistance acknowledgment sentence to `SPECIALIST_NOTE.md` matching Section A.4 of `PAPER.md`, and added standalone AMS-article LaTeX sources and compiled PDFs (`paper.tex`, `paper.pdf`, `SPECIALIST_NOTE.tex`, and `SPECIALIST_NOTE.pdf`).

## Version 2.2 (2026-12-18)

- Replaced the phrase "simplicial hulls" across `PAPER.md`, `README.md`, `lean/README.md`, and the Lean module docstrings with "configurations whose convex hull is a simplex" (`k + 1` vertices spanning a single `k`-simplex, distinct from general simplicial polytopes).
- Clarified in `SUPPLEMENT_PART_II.md` that Theorem 8 at $n = 7$ combines written reductions ($95/100$ seven-arc and $1{,}145/1{,}270$ eight-arc source-free classes via Proposition 11.4 and Corollary 11.5) with single-engine exhaustive computation by Engine III on the remaining $5$ seven-arc and $125$ eight-arc residual classes ($2{,}044{,}689{,}580$ rank-box monomials), and distinguished pre-contraction candidate counts from the remaining open set.
- Corrected the univariate line-test equivalence and persistence-of-instability remark around Proposition 12.1 in `SUPPLEMENT_PART_II.md`, narrowed the threshold-graph check description in Remark 5.1 of `PAPER.md` to selected top-$k$ eigenspace bases on $3 \le n \le 6$ ($56$ nonempty threshold graphs, $242$ equality cases), attributed strongly connected nonreal equality cases specifically to Proposition 9.2, changed "negative" to "nonpositive" in the $0 > a$ case of Theorem D, and added the explicit $4$-vertex witness matrix of cost $157/40$ inline in Remark 6.2.
- Clarified in `SPECIALIST_NOTE.md` that the $[0,1]$-valued object is the associated matrix $\Theta$ rather than the dual frame $B$, added the admissible conjugate-pair ordering and split-case specification ($S_0 = 0$, $\Theta^- = 0$ at $k = 1$) to Section 4, synchronized post-split section references across `lean/` and `verify/`, and condensed `verification_receipts.md` into a standalone verification run log.

## Version 2.1 (2026-12-18)

- Restructured `PAPER.md` into a standalone Part I manuscript leading with Theorem A (the convex-hull dual frame), the one-line proof of Grone–Merris–Bai, the three-line proof of Brouwer's Laplacian inequality, log-volume-growth intuition, and Theorems B–D.
- Separated Part II (Sections 7–12: additive-compound reductions, exhaustive $n = 5, 6$ coefficient certificates, partial $n = 7$ computation, source and terminal-cluster recursions, and structural obstructions) into the companion supplement `SUPPLEMENT_PART_II.md`.
- Added the self-contained 2–3 page pure-mathematics summary `SPECIALIST_NOTE.md` and moved verification-scope tables to Appendix A of `PAPER.md` and `README.md`.

## Version 2.0 (2026-12-17)

- Proved the directed Grone–Merris inequality and the directed Brouwer inequality for all orders $n \ge 2$ and all $1 \le k \le n - 1$ via dual frames (Lemma 1), the convex-hull frame (Theorem A), real invariant flags (Lemma 2), and split-case fractional-clique certificates (Theorems B, C, and D).
- Added the terminal-cluster recursion (Proposition 11.4 and Corollary 11.5), the standalone Lean 4 formalization (`lean/`, `leanprover/lean4:v4.37.0`, `0 sorry`) covering the algebraic/combinatorial layer and special cases of Theorem A, and the exact rational and Sturm verification scripts in `verify/`.
