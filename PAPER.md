# A Convex-Hull Dual Frame for Laplacian Eigenvalue Sums: Short Proofs of Grone–Merris–Bai, Brouwer's Inequality, and Directed Extensions

**David Robinson**  
ORCID: [0009-0007-5405-8960](https://orcid.org/0009-0007-5405-8960) · Correspondence: `zerosorry@proton.me` · Website: [zerosorry.org](https://zerosorry.org)  
Companion repository: [github.com/zero-sorry/directed-grone-merris](https://github.com/zero-sorry/directed-grone-merris)  
Version 2.3 · 18 December 2026  
**MSC 2020:** 05C50, 15A18, 15A42, 52B11  
**Keywords:** graph Laplacian, Grone–Merris inequality, Brouwer's Laplacian conjecture, directed graphs, sums of eigenvalues, convex polytopes, divergence theorem

---

## Abstract

We introduce an elementary convex-geometry construction that yields a one-line proof of the Grone–Merris–Bai theorem, a three-line proof of Brouwer's Laplacian inequality without split graphs, and weighted, signed, and directed extensions of both for every order $n$ and every $1 \le k \le n - 1$. Given a real zero-diagonal $n \times n$ matrix $W$ with Laplacian $L(W) = \operatorname{diag}(W\mathbf 1) - W$ and a real $k$-dimensional invariant subspace $E$ of the quotient operator $\tilde L(W)$ on $\mathbb R^n/\operatorname{span}(\mathbf 1)$, a basis of $E$ embeds the vertices as $n$ points in $\mathbb R^k$. Applying the divergence theorem to a triangulated boundary of their convex hull produces a dual-frame matrix $\Theta \in [0,1]^{n\times n}$ with zero diagonal, column sums $k$, and $\operatorname{tr}(\tilde L(W)|_E) = \sum_{u\ne v}W_{uv}\Theta_{uv}$ (Theorem A). Every such $\Theta$ is cospectral with $K_{k+1} \sqcup (n-k-1)K_1$, hence satisfies $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \binom{k+1}{2}$ (Lemma 1) and acts as a fractional $(k+1)$-clique. With real invariant flags, this gives the directed Grone–Merris inequality $S_k(W) \le \sum_v T_k((W_{uv})_{u\ne v})$ (Theorem B), a directed Brouwer inequality (Theorem D), Bahmani's signed weighted Brouwer bounds, and $\sum_j|\operatorname{Re}\lambda_j(M)| \le \sum_{i\ne j}|M_{ij}| + \sum_i|\sum_j M_{ij}|$ for every real square matrix $M$.

---

## 1. Introduction

### 1.1 Headline results and background

A single elementary lemma from classical convex geometry (Theorem A below) yields a one-line proof of the Grone–Merris–Bai theorem, a three-line proof of Brouwer's Laplacian inequality without split graphs, and weighted, signed, and directed extensions of both for every order $n$ and every $1 \le k \le n - 1$ (Theorems B–D).

For a simple undirected graph $G$ on $n$ vertices with $e$ edges, degree sequence $d$, and Laplacian eigenvalues $\mu_1 \ge \dots \ge \mu_n = 0$, Grone and Merris [GM94] conjectured that the spectrum is majorized by the conjugate degree sequence $d^*_j := \#\{v : d_v \ge j\}$, namely $\sum_{j\le k}\mu_j \le \sum_{j\le k}d^*_j$ for every $k$. Bai [Bai11] proved the conjecture, Merris [Mer94, Thms. 2–3] characterized equality for all $k$ by threshold graphs, and the equality cases at a fixed $k$ were described in [CCYZ26b]. Bahmani [Bah18, Thm. 3.4] showed via uniform weight shifting [Bah18, Lem. 3.1] and convexity [Bah18, Thm. 2.6] that Bai's theorem extends to every real symmetric zero-diagonal weight matrix, replacing $\sum_{j\le k}d^*_j$ by the sum over vertices of the $k$ largest incident weights.

Brouwer conjectured (see [BH12]) that $\sum_{j\le k}\mu_j \le e + \binom{k+1}{2}$ for every simple graph and every $k$. The case $k = 2$ was proved by Haemers, Mohammadian, and Tayfeh-Rezaie [HMT10], and the general case by Kothari and Tudose [KT26, Thm. 3.1]. Their proof derives a nuclear-norm bound on split graphs from the Grone–Merris–Bai theorem [KT26, Lem. 3.2] and combines it with an orthogonal-projection identity and routing inequality [KT26, Lemmas 5.1–5.3, 5.5 and 5.6]. They also prove the converse implication via a split-graph trace bound [KT26, Lem. 3.3, §4], establishing the equivalence of Brouwer's inequality and the Grone–Merris–Bai theorem. Equality cases of Brouwer's inequality were characterized in [CCYZ26a, CC26]. Bahmani stated weighted and signed forms [Bah18, Conj. 4.1, Conj. 4.5] and proved [Bah18, Rem. 4.6] that Conjecture 4.5 is equivalent to Brouwer's conjecture; together with [KT26], both weighted forms hold.

For a directed graph the out-degree Laplacian $L(A) = \operatorname{diag}(A\mathbf 1) - A$ (with $A_{uv} \ge 0$ the weight of arc $u \to v$) is nonsymmetric and has complex eigenvalues lying in the closed right half-plane (Gershgorin), with $L(A)\mathbf 1 = 0$ and $\operatorname{tr}L(A) = \sum_{u\ne v}A_{uv}$. Ordering the eigenvalues by nonincreasing real part and writing $S_k^{\mathrm{in}}(v; A)$ for the sum of the $k$ largest weights of arcs entering $v$, the **directed Grone–Merris inequality** is
$$\sum_{j=1}^{k}\operatorname{Re}\lambda_j(L(A)) \;\le\; \sum_{v} S_k^{\mathrm{in}}(v;A), \qquad 1 \le k \le n-1. \tag{1}$$
For $0/1$ weights, $\sum_v S_k^{\mathrm{in}}(v; A) = \sum_{j\le k}(d^{\mathrm{in}})^*_j$, so (1) asserts majorization of $(\operatorname{Re}\lambda_1, \dots, \operatorname{Re}\lambda_n)$ by the conjugate in-degree sequence $(d^{\mathrm{in}})^*$. Symmetric variational arguments (Ky Fan's inequality and Bahmani's theorem) cover balanced digraphs whose vertices have equal incoming and outgoing weight multisets (Remark 3.4), including unweighted Eulerian digraphs and circulants, but fail on non-balanced digraphs even after arbitrary positive diagonal scaling (see Theorem 5 of the companion supplement [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md)).

### 1.2 Main results

Throughout, $W$ denotes a real zero-diagonal $n \times n$ matrix, $W = W^+ - W^-$ its canonical split, $s(W) = \sum_{u\ne v}W^+_{uv}$, and $t(W) = \sum_{u\ne v}W^-_{uv}$. The induced operator $\tilde L(W)$ on $\mathbb R^n/\operatorname{span}(\mathbf 1)$ has the $n - 1$ nontrivial eigenvalues $\tilde\lambda_1, \dots, \tilde\lambda_{n-1}$ of $L(W)$, ordered by nonincreasing real part; $S_k(W) := \sum_{j\le k}\operatorname{Re}\tilde\lambda_j$, $T_k$ is the sum of the $k$ largest entries of a list, $\Sigma_k(W) := \sum_v T_k((W_{uv})_{u\ne v})$, and $P(W) := \sum_{\operatorname{Re}\tilde\lambda_j > 0}\operatorname{Re}\tilde\lambda_j$.

- **Theorem 1 and Corollary 3.2 (signed reformulation).** Inequality (1) for all $A \ge 0$ and all $k$ is equivalent to the $k$-free signed inequality $P(W) \le s(W)$ ($(\star)$) for all real zero-diagonal $W$, and to $\sum_{j=1}^n|\operatorname{Re}\lambda_j(M)| \le \sum_{i\ne j}|M_{ij}|$ (3.3) for all real $M$ with $M\mathbf 1 = 0$.
- **Lemma 1 (dual frames).** If $\Phi \in \mathbb R^{n\times k}$ represents a real $k$-dimensional $\tilde L(W)$-invariant subspace $E$, then every *dual frame* $B$ of $\Phi$ ($B^\top\mathbf 1 = 0$, $B^\top\Phi = I_k$) defines a matrix $\Theta_{uv} = \langle\beta_u, p_u - p_v\rangle$ with zero diagonal, column sums $k$, and characteristic polynomial $x^{n-k-1}(x-k)(x+1)^k$ such that $\operatorname{tr}(\tilde L(W)|_E) = \sum_{u\ne v}W_{uv}\Theta_{uv}$ and $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \binom{k+1}{2}$. Nested subspaces satisfy a cross-trace flag identity.
- **Theorem A (convex-hull frame).** The area-weighted outward normals of a vertex-only boundary triangulation of the convex hull $K = \operatorname{conv}\{p_0, \dots, p_{n-1}\}$ form a dual frame whose matrix $\Theta$ lies in $[0,1]^{n\times n}$: each entry $\Theta_{uv}$ is the fraction of $\operatorname{Vol}K$ filled by pyramids with apex $p_v$ over the boundary simplices incident to $p_u$.
- **Lemma 2 and Theorem B (directed Grone–Merris, all $n$ and $k$).** Real invariant flags (Lemma 2) combined with Theorem A prove $S_k(W) \le \Sigma_k(W)$ for every real $W$, every $n \ge 2$, and every $1 \le k \le n - 1$, settling (1) in full. **Corollary B′** gives $(\star)$ and (3.3), pointwise positivity of the compound polynomials $c_0^{(k)}$, a one-line derivation of the Grone–Merris–Bai theorem [Bai11] and Bahmani's weighted symmetric form [Bah18, Thm. 3.4], the universal real-matrix bound $\sum_j|\operatorname{Re}\lambda_j(M)| \le \sum_{i\ne j}|M_{ij}| + \sum_i|\sum_j M_{ij}|$, stochastic-matrix bounds, and conjugate in-degree majorization for unweighted digraphs.
- **Theorems C and D (fractional-clique certificate and directed Brouwer).** For every real $W$ and every $1 \le k \le n - 1$, $S_k(W) = \sum_{u\ne v}W_{uv}\Theta_{uv}$ for a matrix $\Theta \in [0,1]^{n\times n}$ with zero diagonal, column sums $k$, and pair sum $\sum_{u<v}\Theta_{uv}\Theta_{vu}$ equal to $\binom{k+1}{2}$ (closed $k$) or $\binom{k+1}{2} - \tfrac14$ (split $k$) (Theorem C). This yields the directed Brouwer inequality
  $$S_k(W) \;\le\; \sum_{u<v}\max(W_{uv}, W_{vu}, 0) + T_{\binom{k+1}{2}}\bigl((\min(W^+_{uv}, W^+_{vu}))_{u<v}\bigr)$$
  (Theorem D). **Corollary D′** derives Brouwer's inequality in three lines without split graphs or routing inequalities, gives direct proofs of Bahmani's Conjectures 4.1 and 4.5, states an unweighted directed version showing that only $2$-cycles pay the $\binom{k+1}{2}$ term, and identifies [KT26, Lem. 3.2] with (3.3) after a column shift.

To our knowledge, Theorem A and Theorems B–D for nonsymmetric $W$ are new. The undirected special cases in Corollaries B′(3) and D′(1)–(3) are known theorems ([Bai11], [Bah18], [KT26]), and the case $k = 1$ of Theorem B follows from [MH19, Thms. 2.1 and 2.8] and [GQ15]; what the convex-hull frame adds for the symmetric cases is a unified, direct derivation of both Grone–Merris–Bai and Brouwer from Theorem A alone, using neither Bai's split-graph theorem nor [KT26, Lemmas 3.2, 5.3 and 5.5].

### 1.3 Geometric intuition: log-volume growth and fractional cliques

Why does a convex hull control sums of Laplacian eigenvalues, and why does the constant $\binom{k+1}{2}$ appear in Brouwer's inequality?

Let $E \subset \mathbb R^n/\operatorname{span}(\mathbf 1)$ be a real $k$-dimensional $\tilde L(W)$-invariant subspace, represented by a matrix $\Phi \in \mathbb R^{n\times k}$ satisfying $L(W)\Phi = \Phi M + \mathbf 1\gamma$ with $\operatorname{tr}M = \operatorname{tr}(\tilde L(W)|_E)$. Viewing row $u$ of $\Phi$ as a point $p_u \in \mathbb R^k$, the linear flow $\dot\Phi = L(W)\Phi$ evolves the configuration by $\Phi(t) = \Phi e^{tM} + \mathbf 1 c(t)$: at each time $t$ the points move by an affine map of determinant $e^{t\operatorname{tr}M}$. Consequently, the enclosed volume of their convex hull $K = \operatorname{conv}\{p_0, \dots, p_{n-1}\}$ grows at exact logarithmic rate
$$\frac{d}{dt}\log\operatorname{Vol}K = \operatorname{tr}M.$$
On the other hand, for a triangulated polytope boundary whose combinatorics is locally stable, the gradient of the enclosed volume with respect to a vertex position $p_u$ is $\frac{1}{k}\sum_{\Delta\ni u}|\Delta|\,n_\Delta$, where $|\Delta|$ is the $(k-1)$-volume and $n_\Delta$ the outward unit normal of a boundary simplex $\Delta$ (for $k = 3$ this is the classical surface volume gradient [Cra25, §5.3]). Dividing by $\operatorname{Vol}K$ gives $\beta_u := \nabla_{p_u}\log\operatorname{Vol}K$. Since $\dot p_u = (L(W)\Phi)_u = \sum_{v\ne u}W_{uv}(p_u - p_v)$, the chain rule reads
$$\operatorname{tr}M = \sum_u \langle \beta_u, \dot p_u\rangle = \sum_{u\ne v}W_{uv}\Theta_{uv}, \qquad \Theta_{uv} := \langle\beta_u, p_u - p_v\rangle.$$
Remarkably, this identity holds *purely algebraically* for every configuration, even with repeated points or degenerate facets where the single-vertex derivative fails (Remark 4.5): the divergence theorem shows directly that $\sum_u\beta_u = 0$ and $\sum_u\beta_u p_u^\top = I_k$ (Theorem A). Moreover, each $\Theta_{uv}$ equals the sum of the volumes of pyramids with apex $p_v$ over the boundary simplices incident to $p_u$, divided by $\operatorname{Vol}K$. Because the pyramids from $p_v$ over *all* boundary simplices dissect $K$, every entry $\Theta_{uv}$ automatically lies in $[0,1]$.

The second surprise is spectral (Lemma 1(c)): **every** dual-frame matrix $\Theta$ has characteristic polynomial $x^{n-k-1}(x-k)(x+1)^k$, identical to the adjacency matrix of the complete graph $K_{k+1}$ plus $n - k - 1$ isolated vertices. Thus the hull frame $\Theta$ is literally a **fractional $(k+1)$-clique**:
- entries in $[0,1]$ with zero diagonal;
- column sums $\sum_u \Theta_{uv} = k$, the degree of $K_{k+1}$ (explaining the $k$ in Grone–Merris: maximizing $\sum_u W_{uv}\Theta_{uv}$ column by column immediately gives $\sum_v T_k((W_{uv})_{u\ne v})$, a one-line proof of Grone–Merris–Bai);
- pair sum $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \tfrac12\operatorname{tr}\Theta^2 = \binom{k+1}{2}$, the edge count of $K_{k+1}$ (explaining the constant $\binom{k+1}{2}$ in Brouwer's bound: applying $x + y \le 1 + xy$ on $[0,1]^2$ to each edge yields Brouwer's inequality in three lines).

For a symmetric matrix $W$ and an orthonormal eigenbasis $\Phi$, taking $B = \Phi$ recovers the orthonormal pair identity of Kothari and Tudose [KT26, Lemma 5.2, eq. (5.1)], but its associated matrix $\Theta$ can have entries outside $[0,1]$. Replacing $B = \Phi$ by the convex-hull dual frame enforces $\Theta \in [0,1]^{n\times n}$ at once, works for nonsymmetric operators, and eliminates both split graphs and routing arguments.

**Organization.** Section 2 fixes notation. Section 3 records the signed and zero-row-sum reformulations (Theorem 1, Corollary 3.2). Section 4 proves Lemma 1 and Theorem A. Section 5 proves Lemma 2, Theorem B, and Corollary B′ and works an equality example (Example 5.3). Section 6 proves Theorems C and D and Corollary D′. Section 7 discusses prior work and open problems. Appendix A details the Lean 4 formalization, the exact rational verification suite, the companion supplement [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md) (which preserves the exact coefficientwise positivity certificates for $n \le 6$ and proof barriers), and acknowledgments.

---

## 2. Notation and preliminaries

**Laplacians.** Vertices are labelled $0, \dots, n-1$. For a real zero-diagonal $W$, $L(W) := \operatorname{diag}(W\mathbf 1) - W$, so $L(W)\mathbf 1 = 0$, $L$ is linear in $W$, and $\operatorname{tr}L(W) = \sum_{u \ne v}W_{uv}$. We write $W = W^+ - W^-$ with $W^\pm := \max(\pm W, 0)$ entrywise (the *canonical split*), $s(W) := \sum W^+_{uv}$, and $t(W) := \sum W^-_{uv}$, so $\operatorname{tr}L(W) = s(W) - t(W)$. For $A \ge 0$, every eigenvalue of $L(A)$ has nonnegative real part by Gershgorin's theorem, since row $u$ has diagonal entry $\sum_v A_{uv}$ and off-diagonal absolute row sum $\sum_v A_{uv}$; an eigenvalue with real part $0$ is $0$.

**The quotient operator.** Since $L(W)\mathbf 1 = 0$, $L(W)$ maps $\operatorname{span}(\mathbf 1)$ into itself and induces a linear map $\tilde L(W)$ on $V := \mathbb C^n/\operatorname{span}(\mathbf 1)$, and on its real form $V_{\mathbb R} := \mathbb R^n/\operatorname{span}(\mathbf 1)$. In the basis $\{[e_i] : i \ne r\}$ of $V$ (any fixed $r$) its matrix is $\tilde L(W)_{ij} = L(W)_{ij} - L(W)_{rj}$ for $i, j \ne r$. The characteristic polynomial of $L(W)$ is $z\cdot\det(zI - \tilde L(W))$, so the eigenvalues of $\tilde L(W)$, listed with algebraic multiplicity, are the eigenvalues of $L(W)$ with one copy of the eigenvalue $0$ (belonging to $\mathbf 1$) removed; we call them the *nontrivial* eigenvalues.

**Admissible orders and partial sums.** We list the nontrivial eigenvalues as $\tilde\lambda_1, \dots, \tilde\lambda_{n-1}$ in an *admissible order*: by nonincreasing real part, such that the nonreal eigenvalues, listed with multiplicity, are grouped into conjugate pairs $\lambda, \bar\lambda$ and each nonreal conjugate pair occupies two consecutive positions. This is possible because a nonreal eigenvalue and its conjugate have the same multiplicity and the same real part; within a group of equal real parts the order is otherwise arbitrary. For $0 \le k \le n-1$ put
$$S_k(W) := \sum_{j\le k}\operatorname{Re}\tilde\lambda_j \qquad (S_0 := 0),$$
which depends only on the multiset of real parts, not on the admissible order. We call $k$ *closed* if the multiset $\{\tilde\lambda_1, \dots, \tilde\lambda_k\}$ is closed under conjugation, and *split* otherwise. If $k$ is split, then $\tilde\lambda_k, \tilde\lambda_{k+1}$ is a nonreal conjugate pair, $1 \le k \le n-2$, both $k-1$ and $k+1$ are closed, and $S_k = \tfrac12(S_{k-1} + S_{k+1})$ (Lemma 2). Whether $k$ is closed can depend on the admissible order when a real eigenvalue and a conjugate pair have the same real part; $S_k$ does not. For $A \ge 0$ all $\operatorname{Re}\tilde\lambda_j \ge 0$, so for $1 \le k \le n-1$ the $k$ largest real parts among all $n$ eigenvalues of $L(A)$ are $\operatorname{Re}\tilde\lambda_1(A), \dots, \operatorname{Re}\tilde\lambda_k(A)$, and the left side of (1) is $S_k(A)$.

**Column shifts.** For $\tau \in \mathbb R^n$ let $C(\tau)$ be the zero-diagonal matrix with $C(\tau)_{uv} = \tau_v$ for $u \ne v$. Then $L(C(\tau)) = (\sum_v\tau_v)I - \mathbf 1\tau^\top$, and since $\mathbf 1\tau^\top x \in \operatorname{span}(\mathbf 1)$ for every $x$,
$$\tilde L(C(\tau)) = \Bigl(\sum_v \tau_v\Bigr) I_{n-1}. \tag{2.1}$$
This is Brauer's theorem [Bra52] on rank-one perturbations along an eigenvector, specialized to $\mathbf 1$. Consequently $\tilde L(W + C(\tau)) = \tilde L(W) + (\sum_v\tau_v)I$: shifting all weights entering a vertex by a common amount shifts every nontrivial eigenvalue by the same real number.

**Top-$k$ sums.** For real numbers $x_1, \dots, x_m$ and $1 \le k \le m$, let $T_k(x)$ be the sum of the $k$ largest and $B_k(x)$ the sum of the $k$ smallest; $T_0 = B_0 := 0$. For every real $c$,
$$T_k(x) \le kc + \sum_i (x_i - c)_+, \tag{2.2}$$
with equality when $c$ is the $k$-th largest value: indeed $T_k(x) = \sum_{\text{top }k}\bigl(c + (x_i - c)\bigr) \le kc + \sum_{\text{top }k}(x_i-c)_+ \le kc + \sum_i (x_i - c)_+$, and for $c = x_{(k)}$ both inequalities are equalities. If $\theta \in [0,1]^m$ and $\sum_i\theta_i = k$, then
$$B_k(x) \;\le\; \sum_i\theta_ix_i \;\le\; T_k(x); \tag{2.3}$$
if moreover $x \ge 0$, the upper bound holds whenever $\theta \in [0,1]^m$ and $\sum_i\theta_i \le k$. Indeed, with $c = x_{(k)}$, $\sum_i\theta_ix_i = c\sum_i\theta_i + \sum_i\theta_i(x_i - c) \le ck + \sum_i(x_i - c)_+ = T_k(x)$, where $c\sum_i\theta_i \le ck$ uses $c \ge 0$ in the second case; the lower bound is the upper bound for $-x$. Since $T_j(x) - T_{j-1}(x)$ is the $j$-th largest entry, $j \mapsto T_j(x)$ is concave on $\{0, \dots, m\}$. We write $S_k^{\mathrm{in}}(v;A) := T_k\bigl((A_{uv})_{u \ne v}\bigr)$ and
$$\Sigma_k(W) := \sum_v T_k\bigl((W_{uv})_{u\ne v}\bigr), \qquad 0 \le k \le n-1,$$
a concave function of $k$ with $\Sigma_0 = 0$; for $A \ge 0$, $\Sigma_k(A)$ is the right side of (1).

**Additive compounds.** For an $m \times m$ matrix $M$ and $1 \le k \le m$, the $k$-th additive compound $M^{[k]}$ is the $\binom{m}{k} \times \binom{m}{k}$ matrix of the derivation $x_1 \wedge \dots \wedge x_k \mapsto \sum_i x_1 \wedge \dots \wedge Mx_i \wedge \dots \wedge x_k$ on $\Lambda^k\mathbb C^m$, whose eigenvalues (with algebraic multiplicity) are the sums $\lambda_{i_1} + \dots + \lambda_{i_k}$ over all $k$-subsets of indices [WKM22, BDM23]. Additive compounds appear below only in Corollary B′(2) and in the independent computational checks of Appendix A.

---

## 3. The signed reformulation

For a real zero-diagonal $W$ let
$$P(W) := \sum_{\operatorname{Re}\tilde\lambda_j > 0}\operatorname{Re}\tilde\lambda_j$$
be the sum of the positive real parts of the nontrivial eigenvalues of $L(W)$, counted with algebraic multiplicity ($P(W) := 0$ if there are none). The *$k$-free signed inequality* is
$$P(W) \;=\; \sum_{\operatorname{Re}\tilde\lambda_j > 0}\operatorname{Re}\tilde\lambda_j \;\le\; s(W). \tag{$\star$}$$
This section shows that (1) for all weighted digraphs is equivalent to the signed inequalities (3.1), $(\star)$, and (3.3) for all real $W$. Theorem B proves all of them (Corollary B′(1)), and Remark 5.2 uses the column shift below to show that Theorem B for all real $W$ is itself equivalent to $(\star)$.

**Theorem 1.** Fix $n \ge 2$.

(a) *(Fixed $k$.)* For $k \in \{1, \dots, n-1\}$ the following are equivalent: (i) (1) holds for all zero-diagonal $A \in [0,1]^{n\times n}$; (ii) (1) holds for all zero-diagonal $A \ge 0$; (iii) for every real zero-diagonal $W$,
$$\sum_{j=1}^k\operatorname{Re}\tilde\lambda_j(L(W)) \le s(W). \tag{3.1}$$

(b) *($k$-free form.)* Inequality (1) holds for all $A \ge 0$ and all $k \in \{1,\dots,n-1\}$ if and only if $(\star)$ holds for every real zero-diagonal $W$.

(c) *(Integral representation.)* For every real zero-diagonal $W$,
$$P(W) = \frac{s(W)}{2} + \frac{1}{2\pi}\int_{-\infty}^{\infty}\ln\Bigl|\det\Bigl(I - L(W^+)\bigl(i\omega I + L(W^-)\bigr)^{-1}\Bigr)\Bigr|\,d\omega, \tag{3.2}$$
where the integrand is defined for $\omega \ne 0$, has at most finitely many integrable logarithmic singularities, and is $O(\omega^{-2})$ as $|\omega| \to \infty$.

*Proof.* (a) (i)$\Leftrightarrow$(ii): both sides of (1) are positively homogeneous of degree one in $A$.

(iii)$\Rightarrow$(ii). Let $A \ge 0$ and let $\tau_v \ge 0$ be the $k$-th largest entry among $(A_{uv})_{u\ne v}$ (there are $n-1 \ge k$ of them). Put $W := A - C(\tau)$. By the equality case of (2.2), $S_k^{\mathrm{in}}(v;A) = k\tau_v + \sum_{u\ne v}(W_{uv})_+$. By (2.1), $\tilde L(A) = (\sum_v\tau_v)I + \tilde L(W)$, so the nontrivial eigenvalues of $L(A)$ are those of $\tilde L(W)$ shifted by the real number $\sum_v \tau_v$, in the same order. Using the remark on $A \ge 0$ in Section 2 and (3.1),
$$\sum_{j\le k}\operatorname{Re}\lambda_j(L(A)) = k\sum_v\tau_v + \sum_{j\le k}\operatorname{Re}\tilde\lambda_j(L(W)) \le k\sum_v\tau_v + s(W) = \sum_v S_k^{\mathrm{in}}(v;A).$$

(ii)$\Rightarrow$(iii). Given $W$, put $\tau_v := \max\bigl(0, \max_{u\ne v}(-W_{uv})\bigr)$ and $A := C(\tau) + W \ge 0$. By (2.2) with $c = \tau_v$, $S_k^{\mathrm{in}}(v;A) \le k\tau_v + \sum_{u \ne v}(W_{uv})_+$. Applying (1) to $A$ and the same shift as above gives $k\sum_v\tau_v + \sum_{j\le k}\operatorname{Re}\tilde\lambda_j(L(W)) \le k\sum_v\tau_v + s(W)$.

(b) If (3.1) holds for every $k$, let $p := \#\{j : \operatorname{Re}\tilde\lambda_j > 0\}$. If $p = 0$, $(\star)$ reads $0 \le s(W)$; otherwise $(\star)$ is (3.1) with $k = p$. Conversely, for every $k$ the sum of the $k$ largest real parts is at most the sum of the positive ones, so $(\star)$ implies (3.1) for all $k$, and (a) applies.

(c) Let $\tilde\mu_1, \dots, \tilde\mu_{n-1}$ be the nontrivial eigenvalues of $L(W^-)$. Since $L(W^-)$ is a Laplacian with nonnegative weights, Gershgorin's theorem gives $\operatorname{Re}\tilde\mu_j \ge 0$ with $\tilde\mu_j \in i\mathbb R$ only if $\tilde\mu_j = 0$; hence $zI + L(W^-)$ is invertible for $z = i\omega$, $\omega \ne 0$. Because $L(W) = L(W^+) - L(W^-)$,
$$G(z) := \det\bigl(I - L(W^+)(zI + L(W^-))^{-1}\bigr) = \frac{\det(zI - L(W))}{\det(zI + L(W^-))} = \frac{\prod_{j=1}^{n-1}(z - \tilde\lambda_j)}{\prod_{j=1}^{n-1}(z + \tilde\mu_j)},$$
the common factor $z$ (from the eigenvector $\mathbf 1$) cancelling. For $z = i\omega$ the factors $|\omega|^{n-1}$ cancel, so $\ln|G(i\omega)| = \sum_j\ln|1 - \tilde\lambda_j/(i\omega)| - \sum_j\ln|1 + \tilde\mu_j/(i\omega)|$. For $a = \alpha + i\beta \in \mathbb C$ one has $\ln|1 - a/(i\omega)| = \tfrac12\ln\bigl((\alpha^2 + (\omega-\beta)^2)/\omega^2\bigr)$, and the elementary integral $\int_{-\infty}^{\infty}\ln(1 + \alpha^2/x^2)\,dx = 2\pi|\alpha|$ together with the vanishing of the shift term in the symmetric limit gives
$$\lim_{R\to\infty}\frac{1}{2\pi}\int_{-R}^{R}\ln\bigl|1 - a/(i\omega)\bigr|\,d\omega = \frac{|\operatorname{Re}a|}{2}.$$
Each single term behaves like $-\operatorname{Im}(a)/\omega$ at infinity; since both spectra are closed under conjugation, these $1/\omega$ terms cancel in the sum and $\ln|G(i\omega)| = O(\omega^{-2})$, so the full integral converges absolutely and equals the sum of the limits. The only singularities are logarithmic, at $\omega = 0$ and at imaginary-axis eigenvalues of $L(W)$. Therefore
$$\frac1{2\pi}\int_{-\infty}^{\infty}\ln|G(i\omega)|\,d\omega = \frac12\Bigl(\sum_j|\operatorname{Re}\tilde\lambda_j| - \sum_j\operatorname{Re}\tilde\mu_j\Bigr) = \frac12\Bigl(\sum_j|\operatorname{Re}\tilde\lambda_j| - t(W)\Bigr).$$
Finally $\sum_j|\operatorname{Re}\tilde\lambda_j| = 2P(W) - \sum_j\operatorname{Re}\tilde\lambda_j = 2P(W) - (s(W) - t(W))$, which gives (3.2). $\blacksquare$

*Remark 3.1 (on part (c)).* Formula (3.2) is a Poisson–Jensen identity of Bode sensitivity type [Bod45, FL85, SBG97]; it expresses $(\star)$ as the statement that the integral in (3.2) is at most $s(W)/2$ and is not used elsewhere.

**Corollary 3.2 (zero-row-sum form).** For fixed $n$, (1) holds for all $A \ge 0$ and all $k$ if and only if every real $n \times n$ matrix $M$ with $M\mathbf 1 = 0$ satisfies
$$\sum_{j=1}^{n}\bigl|\operatorname{Re}\lambda_j(M)\bigr| \;\le\; \sum_{i\ne j}|M_{ij}|. \tag{3.3}$$

*Proof.* Every such $M$ equals $L(W)$ for the zero-diagonal matrix $W$ with $W_{ij} = -M_{ij}$ ($i \ne j$), and then $\sum_{i\ne j}|M_{ij}| = s(W) + t(W)$. The eigenvalues of $M$ are $0$ and the $\tilde\lambda_j$, so as in the proof of (c), $\sum_j|\operatorname{Re}\lambda_j(M)| = 2P(W) - s(W) + t(W)$. Hence (3.3) is equivalent to $P(W) \le s(W)$, which is $(\star)$, and Theorem 1(b) applies. $\blacksquare$

For comparison, the nuclear-norm bound $\sum_j|\operatorname{Re}\lambda_j(M)| \le \|M\|_* \le \sum_{i,j}|M_{ij}|$ gives (3.3) only with an extra factor of $2$, since $\sum_i|M_{ii}| \le \sum_{i\ne j}|M_{ij}|$ when $M\mathbf 1 = 0$. For $W \ge 0$ the inequality $(\star)$ is the trivial identity $P(W) = \operatorname{tr}L(W) = s(W)$; its content lies entirely in the interaction of positive and negative weights.

*Remark 3.3 (zero row sums are needed).* $(\star)$ compares $L(W^+) - L(W^-)$ with $\operatorname{tr}L(W^+)$, where $L(W^\pm)$ are singular M-matrices sharing the null vector $\mathbf 1$. For differences of nonsingular M-matrices the analogous bound fails arbitrarily badly: for $m > 0$ and $0 < \varepsilon < 1$, $M_1 = I - E_{20}$ and $M_2 = \varepsilon I - m(E_{01} + E_{12})$ (with $0$-based matrix units $E_{ij}$) are nonsingular M-matrices with $\operatorname{tr}M_1 = 3$, while $M_1 - M_2 = (1-\varepsilon)I + C$ with $\det(zI - C) = z^3 + m^2$. Two eigenvalues of $M_1 - M_2$ have real part $(1-\varepsilon) + m^{2/3}/2$, so the sum of the positive real parts exceeds $m^{2/3}$, which is unbounded in $m$.

*Remark 3.4 (balanced digraphs; known methods).* Call $A \ge 0$ *balanced* if $A\mathbf 1 = A^\top\mathbf 1$. Setting $H := \tfrac12(A + A^\top)$ gives $\tfrac12(L(A) + L(A)^\top) = \operatorname{diag}(H\mathbf 1) - H = L(H)$. Writing $S_k^{\mathrm{out}}(v; A) := T_k((A_{vu})_{u\ne v})$, Ky Fan's inequality [Fan51] (see [Bha97, Ch. III]), Bahmani's weighted symmetric theorem [Bah18, Thm. 3.4] applied to $H$, and subadditivity of $T_k$ give
$$\sum_{j\le k}\operatorname{Re}\lambda_j(L(A)) \le \sum_{j\le k}\lambda_j(L(H)) \le \sum_v T_k\bigl((H_{uv})_{u\ne v}\bigr) \le \tfrac12\sum_v\bigl(S_k^{\mathrm{in}}(v;A) + S_k^{\mathrm{out}}(v;A)\bigr).$$
Hence (1) follows from known results whenever $A$ is balanced and each vertex has the same multiset of incoming and outgoing weights, covering unweighted Eulerian digraphs and weighted circulants (compare Bauer's Ky Fan comparison for normalized Laplacians [Bau12, §8, Lemma 8.2 and Thm. 8.1]). For non-balanced digraphs the symmetric part of $L(A)$ is not a Laplacian; Theorem B below removes all balance hypotheses.

---

## 4. Dual frames and the convex-hull frame

### 4.1 Configurations and dual frames

Let $W$ be real and zero-diagonal, let $1 \le k \le n-1$, and let $E$ be a real $k$-dimensional subspace of $V_{\mathbb R} = \mathbb R^n/\operatorname{span}(\mathbf 1)$ that is invariant under $\tilde L(W)$. Choose $\varphi_1, \dots, \varphi_k \in \mathbb R^n$ whose classes form a basis of $E$, and let $\Phi \in \mathbb R^{n\times k}$ have columns $\varphi_1, \dots, \varphi_k$. Then $\operatorname{rank}[\Phi\ \mathbf 1] = k+1$, and invariance of $E$ means that there are $M \in \mathbb R^{k\times k}$ and $\gamma \in \mathbb R^{1\times k}$ with
$$L(W)\Phi = \Phi M + \mathbf 1\gamma, \qquad \operatorname{tr}M = \operatorname{tr}\bigl(\tilde L(W)|_E\bigr). \tag{4.1}$$
All vectors are column vectors, and $\langle x, y\rangle = x^\top y$. We write $p_u \in \mathbb R^k$ for the transpose of row $u$ of $\Phi$ and regard $p_0, \dots, p_{n-1}$ as a configuration of $n$ points; the rank condition says that they affinely span $\mathbb R^k$. Transposing row $u$ of (4.1) gives
$$\sum_{v \ne u}W_{uv}(p_u - p_v) = M^\top p_u + \gamma^\top \qquad\text{for every vertex } u.$$

A *dual frame* of $\Phi$ is a matrix $B \in \mathbb R^{n\times k}$, with rows $\beta_u^\top$, such that
$$B^\top\mathbf 1 = \sum_u\beta_u = 0, \qquad B^\top\Phi = \sum_u\beta_u p_u^\top = I_k. \tag{4.2}$$
Its matrix is $\Theta_{uv} := \langle\beta_u, p_u - p_v\rangle$.

**Lemma 1 (dual frames).** Let $B$ be a dual frame of $\Phi$ and $\Theta$ its matrix.

(a) If (4.1) holds, then $\operatorname{tr}M = \sum_{u\ne v}W_{uv}\Theta_{uv}$.

(b) $\Theta_{vv} = 0$ and $\sum_u\Theta_{uv} = k$ for every $v$.

(c) $\det(xI - \Theta) = x^{n-k-1}(x-k)(x+1)^k$. Hence $\Theta$ is cospectral with the adjacency matrix of $K_{k+1} \sqcup (n-k-1)K_1$ (the complete graph on $k+1$ vertices together with $n-k-1$ isolated vertices), and
$$\sum_{u<v}\Theta_{uv}\Theta_{vu} = \tfrac12\operatorname{tr}\Theta^2 = \binom{k+1}{2}.$$

(d) *(Flag identity.)* Let $\Phi' \in \mathbb R^{n\times k'}$ with $1 \le k' \le k$ satisfy $\operatorname{rank}[\Phi'\ \mathbf 1] = k'+1$, with columns in $\operatorname{span}(\text{columns of }\Phi) + \operatorname{span}(\mathbf 1)$, and let $\Theta'$ be the matrix of a dual frame $B'$ of $\Phi'$. Then $\sum_{u\ne v}\Theta'_{uv}\Theta_{vu} = k'(k+1)$.

*Proof.* (a) By the transposed rows of (4.1),
$$\sum_{u\ne v}W_{uv}\Theta_{uv} = \sum_u\Bigl\langle\beta_u, \sum_{v\ne u}W_{uv}(p_u - p_v)\Bigr\rangle = \sum_u\langle\beta_u, M^\top p_u + \gamma^\top\rangle = \operatorname{tr}\Bigl(M^\top\sum_u p_u\beta_u^\top\Bigr) + \Bigl\langle\sum_u\beta_u, \gamma^\top\Bigr\rangle = \operatorname{tr}M,$$
because $\sum_up_u\beta_u^\top = (B^\top\Phi)^\top = I_k$ and $\sum_u\beta_u = 0$.

(b) $\Theta_{vv} = 0$ by definition, and $\sum_u\Theta_{uv} = \sum_u\langle\beta_u, p_u\rangle - \langle\sum_u\beta_u, p_v\rangle = \operatorname{tr}(B^\top\Phi) - 0 = k$.

(c) Put $Q := B\Phi^\top \in \mathbb R^{n\times n}$, so $Q_{uv} = \langle\beta_u, p_v\rangle$, and $d := (Q_{uu})_u$. Then $\Theta = d\mathbf 1^\top - Q$. Since $\Phi^\top B = I_k$ we have $Q^2 = B(\Phi^\top B)\Phi^\top = Q$ and $\operatorname{tr}Q = \operatorname{tr}(\Phi^\top B) = k$; moreover $\mathbf 1^\top Q = (B^\top\mathbf 1)^\top\Phi^\top = 0$ and $\mathbf 1^\top d = \sum_u\langle\beta_u, p_u\rangle = k$. As $Q$ is idempotent of rank $k$, $\det(xI + Q) = x^{n-k}(x+1)^k$, and for $x \notin \{0, -1\}$ one has $(xI + Q)^{-1} = x^{-1}\bigl(I - (x+1)^{-1}Q\bigr)$. By the matrix determinant lemma,
$$\det(xI - \Theta) = \det(xI + Q - d\mathbf 1^\top) = \det(xI + Q)\bigl(1 - \mathbf 1^\top(xI + Q)^{-1}d\bigr) = x^{n-k}(x+1)^k\Bigl(1 - \frac kx\Bigr)$$
for $x \notin \{0, -1\}$, using $\mathbf 1^\top Q = 0$ and $\mathbf 1^\top d = k$. Both sides are polynomials, so the identity holds for all $x$. The adjacency matrix $J - I$ of $K_{k+1}$ has eigenvalues $k$ (once) and $-1$ ($k$ times), which gives the cospectrality. Finally $\operatorname{tr}\Theta^2 = k^2 + k$, and since $\Theta$ has zero diagonal, $\operatorname{tr}\Theta^2 = \sum_{u\ne v}\Theta_{uv}\Theta_{vu} = 2\sum_{u<v}\Theta_{uv}\Theta_{vu}$.

(d) Write $Q' := B'\Phi'^\top$ and $d' := (Q'_{uu})_u$, so $\Theta' = d'\mathbf 1^\top - Q'$, $\mathbf 1^\top Q' = 0$ and $\mathbf 1^\top d' = k'$ as in (c). Then
$$\operatorname{tr}(\Theta'\Theta) = (\mathbf 1^\top d')(\mathbf 1^\top d) - \mathbf 1^\top Qd' - \mathbf 1^\top Q'd + \operatorname{tr}(Q'Q) = k'k + \operatorname{tr}(Q'Q).$$
By hypothesis $\Phi' = \Phi R + \mathbf 1c$ for some $R \in \mathbb R^{k\times k'}$ and $c \in \mathbb R^{1\times k'}$. Hence $\Phi'^\top B = R^\top\Phi^\top B + c^\top\mathbf 1^\top B = R^\top$, and $R^\top\Phi^\top B' = (\Phi' - \mathbf 1c)^\top B' = \Phi'^\top B' - c^\top(\mathbf 1^\top B') = I_{k'}$. Therefore $\operatorname{tr}(Q'Q) = \operatorname{tr}(B'\Phi'^\top B\Phi^\top) = \operatorname{tr}(\Phi^\top B'R^\top) = \operatorname{tr}(R^\top\Phi^\top B') = k'$. Since both matrices have zero diagonal, $\operatorname{tr}(\Theta'\Theta) = \sum_{u\ne v}\Theta'_{uv}\Theta_{vu}$. $\blacksquare$

*Remark 4.1 (orthonormal frames).* If $W$ is symmetric and the columns of $\Phi$ are orthonormal eigenvectors orthogonal to $\mathbf 1$, then $B = \Phi$ is a dual frame, $\Theta_{uv} = P_{uu} - P_{uv}$ with $P = \Phi\Phi^\top$, part (a) is the Rayleigh trace formula, and $\Theta_{uv} + \Theta_{vu} = |p_u - p_v|^2$. For this frame the pair identity in (c) reads $\tfrac14\sum_{u\ne v}\bigl[(P_{uu} + P_{vv} - 2P_{uv})^2 - (P_{uu} - P_{vv})^2\bigr] = k(k+1)$, because $(a + b)^2 - (a - b)^2 = 4ab$ with $a = \Theta_{uv}$, $b = \Theta_{vu}$; this is the projection identity [KT26, Lemma 5.2, eq. (5.1)] of Kothari and Tudose. Lemma 1(c) extends this pair-sum identity to oblique dual frames and adds the full characteristic polynomial. The associated matrix $\Theta$ of the orthonormal frame can have entries outside $[0,1]$; everything below comes from a dual frame $B$ whose associated matrix $\Theta$ has entries in $[0,1]$.

### 4.2 The convex-hull frame

Let $K := \operatorname{conv}\{p_0, \dots, p_{n-1}\}$; by the rank condition, $K$ is a $k$-dimensional convex polytope and $\operatorname{Vol}K > 0$ (Lebesgue measure on $\mathbb R^k$). A *vertex-only boundary dissection* of $K$ consists of the following data.

- For each extreme point $x$ of $K$ one fixed index $u(x)$ with $p_{u(x)} = x$, its *representative*. If several $p_u$ coincide with $x$, the others are not representatives.
- For $k \ge 2$: for each facet $F$ of $K$, a triangulation of $F$ into $(k-1)$-simplices whose vertices are extreme points of $K$ lying in $F$. Such a triangulation exists for every polytope without introducing new vertices, for instance by a pulling triangulation: choose a vertex $x$ of $F$ and cone from $x$ over triangulations of the $(k - 2)$-faces of $F$ not containing $x$, inductively in the dimension (see De Loera, Rambau, and Santos [DLRS10]). The simplices of all facets have pairwise disjoint relative interiors and cover $\partial K$. Each simplex $\Delta$ is labelled by the set $\iota(\Delta)$ of the $k$ representatives of its vertices.
- For $k = 1$: $K = [m_-, m_+]$, and the boundary simplices are the two endpoints, labelled by their representatives.

For each boundary simplex $\Delta$ let $n_\Delta$ be the outward unit normal of the facet containing it and $|\Delta|$ its $(k-1)$-dimensional volume (for $k = 1$: $n_\Delta = \pm1$ and $|\Delta| := 1$). Define
$$\beta_u := \frac{1}{k\operatorname{Vol}K}\sum_{\Delta:\ u \in \iota(\Delta)}|\Delta|\,n_\Delta, \qquad \Theta_{uv} := \langle\beta_u, p_u - p_v\rangle. \tag{4.3}$$
The sum is empty, and $\beta_u = 0$, if $u$ is not a representative. We call $\Theta$ the *convex-hull frame* (or hull frame) of the configuration and the dissection.

**Theorem A (convex-hull frame).** For every configuration with $\operatorname{rank}[\Phi\ \mathbf 1] = k+1$ and every vertex-only boundary dissection, $B = (\beta_u^\top)_u$ is a dual frame of $\Phi$, and $0 \le \Theta_{uv} \le 1$ for all $u, v$. More precisely,
$$\Theta_{uv} = \frac{1}{\operatorname{Vol}K}\sum_{\Delta:\ u\in\iota(\Delta)}\operatorname{Vol}\bigl(\operatorname{conv}(\Delta\cup\{p_v\})\bigr),$$
the fraction of $K$ filled by the pyramids with apex $p_v$ over the boundary simplices labelled by $u$. Consequently Lemma 1 applies: $\Theta \in [0,1]^{n\times n}$ has zero diagonal, all column sums $k$, characteristic polynomial $x^{n-k-1}(x-k)(x+1)^k$, and $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \binom{k+1}{2}$.

*Proof.* Write $n = n(z)$ for the outward unit normal at $z \in \partial K$ (a column vector). The divergence theorem for $C^1$ vector fields on a convex polytope [Kla03, Thm. 2.1], applied to the constant fields $z \mapsto e_i$ and to the fields $z \mapsto z_je_i$, gives
$$\int_{\partial K} n\,dS = 0, \qquad \int_{\partial K} n\,z^\top\,dS = (\operatorname{Vol}K)\,I_k, \tag{4.4}$$
where the $(i,j)$ entry of the outer product $n\,z^\top$ is $n_iz_j$; the integrated matrix $(\operatorname{Vol}K)\,I_k$ is symmetric, so transposing gives $\int_{\partial K} z\,n^\top\,dS = (\operatorname{Vol}K)\,I_k$ as well. The first identity is Minkowski's relation $\sum_F|F|\,n_F = 0$ [Kla03, Prop. 1.1]. For $k = 1$ both identities are immediate: $1 - 1 = 0$ and $m_+ - m_- = \operatorname{Vol}K$. On a boundary simplex $\Delta$ the integral of the affine function $z$ is $|\Delta|$ times the centroid of its vertices, $\int_\Delta z\,dS = \frac{|\Delta|}{k}\sum_{u\in\iota(\Delta)}p_u$. Since every boundary simplex carries exactly $k$ distinct labels and the simplices dissect $\partial K$,
$$\sum_u\beta_u = \frac{1}{k\operatorname{Vol}K}\sum_\Delta k\,|\Delta|\,n_\Delta = \frac{1}{\operatorname{Vol}K}\int_{\partial K}n\,dS = 0,$$
$$\sum_u\beta_up_u^\top = \frac{1}{k\operatorname{Vol}K}\sum_\Delta|\Delta|\,n_\Delta\Bigl(\sum_{u\in\iota(\Delta)}p_u\Bigr)^{\!\top} = \frac{1}{\operatorname{Vol}K}\sum_\Delta n_\Delta\int_\Delta z^\top\,dS = \frac{1}{\operatorname{Vol}K}\int_{\partial K}n\,z^\top\,dS = I_k.$$
So $B$ is a dual frame.

Let $u \in \iota(\Delta)$. Then $p_u$ lies on the supporting hyperplane $H_\Delta = \{z : \langle n_\Delta, z\rangle = h_\Delta\}$ of the facet containing $\Delta$, and $\langle n_\Delta, z\rangle \le h_\Delta$ on $K$. Hence $\langle n_\Delta, p_u - p_v\rangle = h_\Delta - \langle n_\Delta, p_v\rangle = \operatorname{dist}(p_v, H_\Delta) \ge 0$, and $\frac{|\Delta|}{k}\operatorname{dist}(p_v, H_\Delta) = \operatorname{Vol}\operatorname{conv}(\Delta\cup\{p_v\})$ (for $k = 1$, the length of the segment from the endpoint to $p_v$). This gives the displayed formula and $\Theta_{uv} \ge 0$. Summing the same nonnegative terms over *all* boundary simplices and using $\langle n, z\rangle = h_\Delta$ on $\Delta$,
$$\frac{1}{k\operatorname{Vol}K}\sum_\Delta|\Delta|\bigl(h_\Delta - \langle n_\Delta, p_v\rangle\bigr) = \frac{1}{k\operatorname{Vol}K}\Bigl(\int_{\partial K}\langle n, z\rangle\,dS - \Bigl\langle\int_{\partial K}n\,dS,\ p_v\Bigr\rangle\Bigr) = \frac{k\operatorname{Vol}K - 0}{k\operatorname{Vol}K} = 1,$$
by the trace of the second identity in (4.4) and the first identity. (Geometrically: the pyramids with apex $p_v$ over all boundary simplices dissect $K$.) The quantity $\Theta_{uv}$ is the sub-sum over the simplices labelled by $u$, each counted once because labels are distinct, so $\Theta_{uv} \le 1$. $\blacksquare$

*Remark 4.2 (what $\Theta$ depends on).* Given $E$, the matrix $\Phi$ is determined up to $\Phi \mapsto \Phi R + \mathbf 1c$ with $R$ invertible (a change of basis of $E$ and of representatives). This moves the configuration by the invertible affine map $z \mapsto R^\top z + c^\top$; if the boundary dissection is transported along, every pyramid volume and $\operatorname{Vol}K$ are multiplied by $|\det R|$, so $\Theta$ is unchanged. Thus $\Theta$ is determined by $E$ *together with* the boundary dissection and the choice of representatives of repeated points, and it is **not** determined by $E$ alone. Example ([H7]): for the vertices of the unit cube in $\mathbb R^3$ ($k = 3$, $n = 8$), splitting every square face along the diagonal through its vertex whose two free coordinates are $0$ gives a hull frame with largest entry $1$, while splitting every face along the other diagonal gives largest entry $5/6$; some entry differs by $1/2$. Likewise, with vertices indexed by $4x + 2y + z$, re-running the pulling dissection from the coordinate-lexicographically least vertex of each face (rather than transporting the dissection) gives $\Theta_{0,7} = 1$ for the cube and $\Theta_{0,7} = 2/3$ after reflecting the first coordinate $x \mapsto 1 - x$ with vertex indices held fixed. All results below hold for every choice.

*Remark 4.3 (support and spectrum).* Only representatives of extreme points of $K$ have nonzero rows; interior points, non-extreme boundary points and repeated copies have zero rows, although their columns are in general nonzero. If $K$ is a simplex, the submatrix of $\Theta$ on the $k+1$ representatives is $J - I$, the adjacency matrix of $K_{k+1}$. In general Lemma 1(c) says that $\Theta$ is a *fractional $(k+1)$-clique*: entries in $[0,1]$, column sums $k$ (the degree in $K_{k+1}$), pair sum $\binom{k+1}{2}$ (its number of edges), and the spectrum of $K_{k+1} \sqcup (n-k-1)K_1$. The proof of Theorem A uses only that the boundary simplices tile $\partial K$, lie on facets, and carry $k$ distinct labels of configuration points located at their vertices; so it applies verbatim to dissections that also use non-extreme boundary points as vertices, or that split a repeated extreme point between several labels. We do not use these variants, and for them the statements of this remark can fail ([H7]): subdividing the edge $[(0,0), (2,0)]$ of the triangle $\operatorname{conv}\{(0,0), (2,0), (0,2)\}$ at the configuration point $p_3 = (1,0)$ gives $\beta_3 = (0, -\tfrac12) \ne 0$, and labelling a corner of a triangle by one copy on one incident edge and by a second, coincident copy on the other edge destroys the pattern $J - I$.

*Remark 4.4 ($k = 1$).* For $k = 1$, $K = [m_-, m_+]$ with representatives $u_\pm$, and the only nonzero rows of $\Theta$ are $\Theta_{u_+v} = (m_+ - p_v)/(m_+ - m_-)$ and $\Theta_{u_-v} = (p_v - m_-)/(m_+ - m_-)$. This is the two-row matrix of the classical oscillation (Dobrushin) argument; compare the ergodicity-coefficient bounds of [GQ15] and [MH19].

*Remark 4.5 (scope of the volume-gradient reading).* As outlined in Section 1.3, $\beta_u = \nabla_{p_u}\log\operatorname{Vol}K$ [Cra25, §5.3] whenever moving $p_u$ alone preserves the combinatorics of the boundary dissection (for example, $K$ simplicial, $p_u$ a vertex, and no other configuration point on the facets through $p_u$). At repeated points this single-vertex derivative fails: for $k = 1$ and $p = (0, 1, 1)$ with $p_1$ chosen as the representative of the maximum, moving $p_2$ outward lengthens $K$ at rate $1$ although row $2$ of $\Theta$ is zero ([H7]). The proofs in this paper rely solely on the algebraic identities of Lemma 1 and Theorem A, which hold unconditionally.

---

## 5. Real invariant flags and the directed Grone–Merris inequality

### 5.1 Real invariant flags

**Lemma 2 (real invariant flags).** Let $T$ be a linear operator on a real vector space of dimension $m \ge 1$, and list its eigenvalues $\lambda_1, \dots, \lambda_m$, with algebraic multiplicity, in an admissible order (Section 2). Let $0 = j_0 < j_1 < \dots < j_r = m$ be the closed indices, that is, the $j$ for which $\{\lambda_1, \dots, \lambda_j\}$ is closed under conjugation. Then there are $T$-invariant real subspaces
$$\{0\} = E_{j_0} \subset E_{j_1} \subset \dots \subset E_{j_r}$$
with $\dim E_j = j$, such that the eigenvalues of $T|_{E_j}$, with algebraic multiplicity, are $\lambda_1, \dots, \lambda_j$. Consecutive closed indices differ by $1$ or $2$, and an index $j$ is split exactly when $j - 1$ and $j + 1$ are closed and $\lambda_j, \lambda_{j+1}$ is a nonreal conjugate pair.

*Proof.* Suppose $E_j$ has been constructed for a closed index $j < m$. The characteristic polynomial of $T$ is the product of those of $T|_{E_j}$ and of the induced operator $\bar T$ on the quotient by $E_j$, so the eigenvalues of $\bar T$ are $\lambda_{j+1}, \dots, \lambda_m$. If $\lambda_{j+1}$ is real, $\bar T$ has a real eigenvector $[x]$; then $Tx - \lambda_{j+1}x \in E_j$, the subspace $E_{j+1} := E_j + \operatorname{span}\{x\}$ is invariant, and $j + 1$ is closed. If $\lambda_{j+1} = a + ib$ with $b \ne 0$, then $\lambda_{j+2} = a - ib$ by admissibility. The complexification of $\bar T$ has an eigenvector $[x] + i[y]$ for $\lambda_{j+1}$, so $\bar T[x] = a[x] - b[y]$ and $\bar T[y] = b[x] + a[y]$. The classes $[x], [y]$ are linearly independent over $\mathbb R$, because a real vector cannot be an eigenvector for a nonreal eigenvalue, and they span a $\bar T$-invariant plane on which $\bar T$ has eigenvalues $a \pm ib$. Then $E_{j+2} := E_j + \operatorname{span}\{x, y\}$ is invariant, $j + 2$ is closed, and $j + 1$ is not. Induction on $j$ gives the flag, and the construction shows the last statement. $\blacksquare$

Nontrivial Jordan blocks and ties between real parts need no special treatment: multiplicities enter only through the characteristic polynomial of the quotient operator. Independently chosen invariant subspaces of dimensions $k - 1$ and $k + 1$ need not be nested; the nesting $E_{k-1} \subset E_{k+1}$ provided by Lemma 2 is what the split case of Theorem C uses. We apply Lemma 2 to $T = \tilde L(W)$ on $V_{\mathbb R}$, with $m = n - 1$.

### 5.2 Theorem B

**Theorem B (directed Grone–Merris inequality).** Let $n \ge 2$, let $W$ be a real zero-diagonal $n \times n$ matrix, and let $1 \le k \le n-1$.

(a) For every real $k$-dimensional $\tilde L(W)$-invariant subspace $E$ of $V_{\mathbb R}$,
$$\sum_v B_k\bigl((W_{uv})_{u\ne v}\bigr) \;\le\; \operatorname{tr}\bigl(\tilde L(W)|_E\bigr) \;\le\; \Sigma_k(W).$$

(b) $S_k(W) \le \Sigma_k(W)$.

In particular, inequality (1) holds for every weighted digraph, every $n$, and every $k$.

*Proof.* (a) Represent $E$ by $\Phi$, $M$, $\gamma$ as in (4.1) and let $\Theta$ be a hull frame (Theorem A). By Lemma 1(a), $\operatorname{tr}(\tilde L(W)|_E) = \sum_v\sum_{u\ne v}W_{uv}\Theta_{uv}$. For each $v$ the vector $(\Theta_{uv})_{u\ne v}$ lies in $[0,1]^{n-1}$ and has sum $k$ (Lemma 1(b)), so (2.3), applied column by column, gives both bounds.

(b) Fix an admissible order and take the flag of Lemma 2 for $T = \tilde L(W)$. If $k$ is closed, $S_k(W) = \sum_{j\le k}\tilde\lambda_j = \operatorname{tr}(\tilde L(W)|_{E_k}) \le \Sigma_k(W)$ by (a). If $k$ is split, then $1 \le k \le n-2$, $k \pm 1$ are closed and $S_k = \tfrac12(S_{k-1} + S_{k+1})$. Using (a) for $E_{k+1}$, and for $E_{k-1}$ if $k \ge 2$ (for $k = 1$, $S_0 = \Sigma_0 = 0$), we get $S_k(W) \le \tfrac12\bigl(\Sigma_{k-1}(W) + \Sigma_{k+1}(W)\bigr) \le \Sigma_k(W)$, the last step by concavity of $j \mapsto \Sigma_j(W)$ (Section 2; here $k + 1 \le n - 1$ is at most the length of each column list). For $A \ge 0$ the left side of (1) is $S_k(A)$ and the right side is $\Sigma_k(A)$ (Section 2). $\blacksquare$

*Remark 5.1 (certificate and equality).* The proof gives an explicit certificate: if $k$ is closed, $S_k(W) = \sum_{u\ne v}W_{uv}\Theta_{uv}$ for the hull frame $\Theta$ of $E_k$, and if $k$ is split, the same holds for $\tfrac12(\Theta^- + \Theta^+)$ (Theorem C). For a closed $k$, equality $S_k(W) = \Sigma_k(W)$ holds if and only if, for every $v$, column $v$ of that certificate attains the maximum in (2.3), $\sum_uW_{uv}\Theta_{uv} = T_k\bigl((W_{uv})_{u\ne v}\bigr)$. For threshold graphs, where equality holds for all $k$ [Mer94], this condition is checked for selected top-$k$ eigenspace bases across all $56$ nonempty threshold graphs on $3 \le n \le 6$ vertices ($242$ equality cases; [H4]). Two directed examples: the digraph of Example 5.3 at $k = 2$, and the reciprocal complete digraph on $4$ vertices with an arc of weight $q > 0$ from each of its vertices to a fifth vertex, whose spectrum is $\{0, q, 4+q, 4+q, 4+q\}$, at $k = 3$ ([D6]).

### 5.3 Corollaries

**Corollary B′.** Let $W$ be a real zero-diagonal $n \times n$ matrix.

1. *($(\star)$ and (3.3) for all $n$.)* Let $p$ be the number of nontrivial eigenvalues of $L(W)$ with positive real part, counted with multiplicity. Then $P(W) = \sum_{\operatorname{Re}\tilde\lambda_j > 0}\operatorname{Re}\tilde\lambda_j \le \Sigma_p(W) \le s(W)$, where for $p = 0$ the left side is $0$. Hence $(\star)$ and (3.1) hold for every $k$, and every real $M$ with $M\mathbf 1 = 0$ satisfies (3.3): $\sum_j|\operatorname{Re}\lambda_j(M)| \le \sum_{i\ne j}|M_{ij}|$.
2. *(Compounds; pointwise positivity.)* For $1 \le k \le n-2$, every real eigenvalue of $\tilde L(W)^{[k]}$ is at most $S_k(W) \le \Sigma_k(W) \le s(W)$. Consequently, for all real zero-diagonal $a, b \ge 0$ (whose supports may overlap) and every $\delta > 0$,
   $$c^{(k)}_\delta(a,b) := \det\bigl((s(a) + \delta)I - \tilde L(a - b)^{[k]}\bigr) > 0, \qquad\text{and}\qquad c_0^{(k)}(a,b) \ge 0,$$
   for every $n$ and $k$. The stronger question of whether $c_0^{(k)}$ has nonnegative polynomial coefficients is settled for $n \le 6$ and remains open for $n \ge 7$ (see [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md)).
3. *(Grone–Merris–Bai in one line, and Bahmani's weighted symmetric form.)* If $W$ is symmetric, the eigenvalues $\mu_1 \ge \dots \ge \mu_{n-1}$ of $L(W)$ on $\mathbf 1^\perp$ satisfy $\sum_{j\le k}\mu_j \le \Sigma_k(W)$ for $1 \le k \le n-1$, with equality at $k = n-1$. For a simple graph $G$, given Theorem A, the Grone–Merris–Bai theorem [Bai11] takes one line:
   $$\sum_{j\le k}\mu_j = \sum_v\sum_{u\sim v}\Theta_{uv} \le \sum_v \min(d_v, k) = \sum_{j\le k}d^*_j.$$
   For real symmetric $W$ this is [Bah18, Thm. 3.4].
4. *(General real matrices.)* For every real $m \times m$ matrix $M$,
   $$\sum_{j=1}^m|\operatorname{Re}\lambda_j(M)| \;\le\; \sum_{i\ne j}|M_{ij}| + \sum_i\Bigl|\sum_jM_{ij}\Bigr|.$$
   Neither this bound nor the entrywise bound $\sum_{j=1}^m|\operatorname{Re}\lambda_j(M)| \le \|M\|_* \le \sum_{i,j}|M_{ij}|$ implies the other: on the $2 \times 2$ all-ones matrix Corollary B′(4) gives $6$ versus $4$, whereas Corollary B′(4) is strictly sharper whenever row sums are smaller in magnitude than the diagonal entries (saving up to a factor of $2$ when $M\mathbf 1 = 0$).
5. *(Stochastic matrices.)* Let $P$ be a row-stochastic $n\times n$ matrix and $1 \le k \le n-1$, and list the eigenvalues of $P$ with one occurrence of the Perron eigenvalue $1$ removed. The sum of the $k$ smallest real parts in this list is at least $k - \sum_vT_k\bigl((P_{uv})_{u\ne v}\bigr)$, and the sum of the $k$ largest is at most $k - \sum_vB_k\bigl((P_{uv})_{u\ne v}\bigr)$. For $k = 1$ these are bounds of Dobrushin–Doeblin type on real parts.
6. *(Majorization for unweighted digraphs.)* For a $0/1$ digraph with Laplacian eigenvalues $\lambda_1, \dots, \lambda_n$ ordered by nonincreasing real part, $(\operatorname{Re}\lambda_1, \dots, \operatorname{Re}\lambda_n)$ is majorized by the conjugate in-degree sequence $\bigl((d^{\mathrm{in}})^*_1, \dots, (d^{\mathrm{in}})^*_n\bigr)$, where $(d^{\mathrm{in}})^*_n = 0$.

*Proof.* (1) In any admissible order the eigenvalues with positive real part are $\tilde\lambda_1, \dots, \tilde\lambda_p$, a conjugation-closed multiset, so $S_p$ is the left side and Theorem B(b) applies; and $T_p(x) \le \sum_i(x_i)_+$ by (2.2) with $c = 0$. For $k \le p$, $S_k \le S_p$, and for $k > p$, $S_k \le S_p$ as well, which gives (3.1). For (3.3) write $M = L(W)$ with $W_{ij} = -M_{ij}$ ($i \ne j$). The eigenvalues of $M$ are $0$ and the $\tilde\lambda_j(W)$, and those of $L(-W) = -M$ are $0$ and the $-\tilde\lambda_j(W)$. With $P(W)$ the left side of $(\star)$, $\sum_j|\operatorname{Re}\lambda_j(M)| = P(W) + P(-W) \le s(W) + s(-W) = s(W) + t(W) = \sum_{i\ne j}|M_{ij}|$.

(2) A real eigenvalue $\nu$ of $\tilde L(W)^{[k]}$ is a sum $\sum_{i\in I}\tilde\lambda_i$ over a $k$-subset $I$, so $\nu = \operatorname{Re}\nu \le S_k(W)$; and $\Sigma_k(W) \le s(W)$ by (2.2) with $c = 0$. With $W = a - b$, $s(a - b) \le s(a)$ because $(a_e - b_e)_+ \le a_e$. The factors $s(a) + \delta - \sigma_I$ of $c^{(k)}_\delta$ with real $\sigma_I$ are therefore at least $\delta > 0$, and the nonreal $\sigma_I$ come in conjugate pairs, whose factors have a positive product. Letting $\delta \to 0$ gives $c_0^{(k)} \ge 0$.

(3) For symmetric $W$ all eigenvalues are real and every $k$ is closed; apply Theorem B(b). At $k = n - 1$ both sides equal the trace. For a simple graph, $T_k$ of column $v$ is $\min(d_v, k)$, and $\sum_v\min(d_v, k) = \sum_{j\le k}d^*_j$ by counting pairs $(v, j)$ with $d_v \ge j$, $j \le k$.

(4) The bordered matrix $\widehat M := \begin{pmatrix}M & -M\mathbf 1\\ 0 & 0\end{pmatrix}$ has zero row sums, is block upper triangular, and has the eigenvalues of $M$ together with $0$. Its off-diagonal entries are those of $M$ and the entries $-\sum_jM_{ij}$ of the last column, while the diagonal entries $M_{ii}$ stay on the diagonal. Apply (1).

(5) Put $W_{uv} := P_{uv}$ for $u \ne v$. Then $L(W) = \operatorname{diag}(\sum_{v\ne u}P_{uv}) - (P - \operatorname{diag}P_{uu}) = I - P$, because $\sum_{v\ne u}P_{uv} = 1 - P_{uu}$. The trivial eigenvalue $0$ of $L(W)$ corresponds to the Perron eigenvalue $1$, so the listed eigenvalues are $1 - \tilde\lambda_j(W)$. The sum of the $k$ smallest real parts in the list is $k - S_k(W) \ge k - \Sigma_k(W)$. The sum of the $k$ largest is $k$ minus the sum of the $k$ smallest $\operatorname{Re}\tilde\lambda_j(W)$, which equals $k + S_k(-W) \le k + \Sigma_k(-W) = k - \sum_vB_k\bigl((P_{uv})_{u\ne v}\bigr)$.

(6) By Gershgorin all $\operatorname{Re}\lambda_j \ge 0$, so for $k \le n - 1$ the partial sums are $S_k(A) \le \sum_v\min(d^{\mathrm{in}}_v, k) = \sum_{j\le k}(d^{\mathrm{in}})^*_j$, and for $k = n$ both sides equal the number of arcs. $\blacksquare$

*Remark 5.2 (known special cases and equivalence with $(\star)$).* (i) *$k = 1$.* Marsli and Hall bound the nontrivial eigenvalues of real matrices with constant row sums by an ergodicity coefficient [MH19, Thms. 2.1 and 2.8]. Applied to $cI + L(W)$ for large $c$ this gives $\operatorname{Re}\tilde\lambda_1(W) \le \sum_v\max_{u\ne v}W_{uv}$ for every real $W$, which is Theorem B(b) at $k = 1$; applied to $-W$ it gives $k = n-2$. Gaubert and Qu's formula for Dobrushin's coefficient [GQ15] gives the same cases (Section 7). (ii) *Symmetric $W$* and *balanced digraphs:* Corollary B′(3) and Remark 3.4. (iii) *Equivalence with $(\star)$ and (3.3).* Given $W$ and $1 \le k \le n - 1$, let $\tau_v$ be the $k$-th largest off-diagonal entry of column $v$, that is, the $k$-th largest value among $(W_{uv})_{u \ne v}$ (excluding the diagonal zero $W_{vv} = 0$). By (2.1) and the equality case of (2.2) applied to $(W_{uv})_{u \ne v}$, $S_k(W) = k\sum_v\tau_v + S_k(W - C(\tau)) \le k\sum_v\tau_v + s(W - C(\tau)) = \Sigma_k(W)$ as soon as $(\star)$ holds for $W - C(\tau)$, since $S_k \le P$. So Theorem B for all $W$ is *equivalent* to $(\star)$ for all $W$, and to (3.3) for all real matrices with zero row sums (Theorem 1 and Corollary 3.2).

### 5.4 An example

**Example 5.3.** Let $A$ consist of the directed triangle $0 \to 1 \to 2 \to 0$ and the arcs $0 \to 3$, $1 \to 3$, $2 \to 3$, all of weight $1$. The nontrivial eigenvalues of $L(A)$ are $\tfrac{5 \pm i\sqrt3}{2}$ and $1$, so $k = 2$ is closed, and the top pair belongs to the invariant plane $E = \{x : x_0 + x_1 + x_2 = 0,\ x_3 = 0\}$ (modulo $\mathbf 1$). With $\varphi_1 = (1, -\tfrac12, -\tfrac12, 0)$ and $\varphi_2 = (0, 1, -1, 0)$ the configuration is $p_0 = (1, 0)$, $p_1 = (-\tfrac12, 1)$, $p_2 = (-\tfrac12, -1)$, $p_3 = (0, 0)$: a triangle with $p_3$ at its centroid, and (4.1) holds with $\gamma = 0$, $\operatorname{tr}M = 5$ and $\det M = 7$. The hull frame is
$$\Theta = \begin{pmatrix} 0 & 1 & 1 & \tfrac23\\ 1 & 0 & 1 & \tfrac23\\ 1 & 1 & 0 & \tfrac23\\ 0 & 0 & 0 & 0\end{pmatrix}.$$
Each arc of the triangle gets weight $1$, each arc into the sink gets $\tfrac23$ (one minus the barycentric coordinate of the centroid), and the interior point $p_3$ has a zero row. Then $\sum_{u\ne v}A_{uv}\Theta_{uv} = 3 + 3\cdot\tfrac23 = 5 = S_2(A)$, while $\Sigma_2(A) = 1 + 1 + 1 + 2 = 5$: inequality (1) holds with equality at $k = 2$, attained by a nonreal pair. Column $3$ has three in-arcs and spends its budget $k = 2$ on them. The pair sum is $3 = \binom32$ ([H6]). (See also Section 8 of [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md) for the compound-polynomial view of this digraph.)

---

## 6. The fractional-clique certificate and a directed Brouwer inequality

**Theorem C (fractional-clique certificate).** Let $W$ be real and zero-diagonal, let $1 \le k \le n-1$, and fix an admissible order of the nontrivial eigenvalues of $L(W)$. There is $\Theta \in [0,1]^{n\times n}$ with zero diagonal such that

(i) $S_k(W) = \sum_{u\ne v}W_{uv}\Theta_{uv}$;

(ii) $\sum_u\Theta_{uv} = k$ for every $v$;

(iii) $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \binom{k+1}{2}$ if $k$ is closed, and $\binom{k+1}{2} - \tfrac14$ if $k$ is split.

With the flag $(E_j)$ of Lemma 2, one may take for $\Theta$ the hull frame of $E_k$ if $k$ is closed, and $\tfrac12(\Theta^- + \Theta^+)$ if $k$ is split, where $\Theta^+$ is a hull frame of $E_{k+1}$, $\Theta^-$ is a hull frame of $E_{k-1}$ for $k \ge 2$, and $\Theta^- := 0$ for $k = 1$. The alternative in (iii) can depend on the admissible order when a real eigenvalue and a conjugate pair have equal real parts; $S_k(W)$ does not.

*Proof.* If $k$ is closed, apply Theorem A and Lemma 1(a)–(c) to $E_k$, using $\operatorname{tr}(\tilde L(W)|_{E_k}) = S_k(W)$. If $k$ is split, then $1 \le k \le n - 2$, $k \pm 1$ are closed, $E_{k-1} \subset E_{k+1}$, and $S_k = \tfrac12(S_{k-1} + S_{k+1})$. With $\Theta^\pm$ as stated, $\Theta = \tfrac12(\Theta^- + \Theta^+)$ has entries in $[0,1]$ and zero diagonal, $\sum_{u\ne v}W_{uv}\Theta_{uv} = \tfrac12(S_{k-1} + S_{k+1}) = S_k$ (for $k = 1$, $S_0 = 0$), and its column sums are $\tfrac12\bigl((k-1) + (k+1)\bigr) = k$. By Lemma 1(c), $\operatorname{tr}(\Theta^+)^2 = (k+1)(k+2)$ and $\operatorname{tr}(\Theta^-)^2 = (k-1)k$ (also for $k = 1$). Representatives of a basis of $E_{k-1}$ lie in $\operatorname{span}(\text{columns of }\Phi^+) + \operatorname{span}(\mathbf 1)$ because $E_{k-1} \subset E_{k+1}$, so Lemma 1(d) gives $\operatorname{tr}(\Theta^-\Theta^+) = (k-1)(k+2)$ for $k \ge 2$; for $k = 1$ both sides are $0$. Hence
$$\operatorname{tr}\Theta^2 = \tfrac14\bigl[(k-1)k + (k+1)(k+2) + 2(k-1)(k+2)\bigr] = k(k+1) - \tfrac12,$$
and $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \tfrac12\operatorname{tr}\Theta^2 = \binom{k+1}{2} - \tfrac14$. For $k = 1$ this is $\tfrac34$. $\blacksquare$

**Theorem D (directed Brouwer inequality).** Let $W$ be real and zero-diagonal and $1 \le k \le n-1$. Put $q := \binom{k+1}{2}$, which is at most $\binom n2$, and $m_{uv} := \min(W^+_{uv}, W^+_{vu}) \ge 0$ for $u < v$. Then
$$S_k(W) \;\le\; \sum_{u<v}\max(W_{uv}, W_{vu}, 0) + T_q\bigl((m_{uv})_{u<v}\bigr). \tag{6.1}$$

*Proof.* For reals $a, b$ and $x, y \in [0,1]$,
$$ax + by \;\le\; \max(a, b, 0) + \min(a^+, b^+)\,xy. \tag{6.2}$$
Both sides are symmetric under $(a, x) \leftrightarrow (b, y)$, so assume $a \ge b$. If $b \ge 0$: $a + bxy - ax - by = (1 - x)(a - by) \ge 0$, since $a \ge b \ge by$. If $a \ge 0 > b$: $ax + by \le ax \le a$. If $0 > a$: the left side is nonpositive and the right side is $0$. Take $\Theta$ from Theorem C and apply (6.2) to every pair $u < v$ with $x = \Theta_{uv}$, $y = \Theta_{vu}$:
$$S_k(W) = \sum_{u<v}\bigl(W_{uv}\Theta_{uv} + W_{vu}\Theta_{vu}\bigr) \le \sum_{u<v}\max(W_{uv}, W_{vu}, 0) + \sum_{u<v}m_{uv}c_{uv}, \qquad c_{uv} := \Theta_{uv}\Theta_{vu}.$$
The numbers $c_{uv}$ lie in $[0,1]$ and sum to at most $q$ by Theorem C(iii). Since $m \ge 0$, (2.3) gives $\sum_{u<v}m_{uv}c_{uv} \le T_q(m)$. $\blacksquare$

**Corollary D′.**

1. *(Brouwer's inequality in three lines.)* For a simple graph $G$ with $e$ edges and Laplacian eigenvalues $\mu_1 \ge \dots \ge \mu_n$, $\sum_{i\le k}\mu_i \le e + \min\bigl(e, \binom{k+1}{2}\bigr)$ for $1 \le k \le n - 1$, and $\sum_{i \le n}\mu_i = 2e \le e + \binom{n+1}{2}$. Given Theorem A and Lemma 1(c), the proof is three lines: the Laplacian is symmetric, so every $k$ is closed, and with $\Theta$ a hull frame of an invariant subspace carrying $\mu_1, \dots, \mu_k$,
   $$\sum_{i\le k}\mu_i = \sum_{uv\in E(G)}(\Theta_{uv} + \Theta_{vu}) \le \sum_{uv\in E(G)}(1 + \Theta_{uv}\Theta_{vu}) \le e + \binom{k+1}{2},$$
   using $x + y \le 1 + xy$ on $[0,1]^2$ and the pair identity. This derivation uses neither Bai's split-graph theorem nor [KT26, Lemmas 3.2, 5.3 and 5.5].
2. *(Bahmani's Conjecture 4.1.)* For a symmetric $A \ge 0$ with edge weights $w = (A_{uv})_{u<v}$ and $e(A) := \sum_{u<v}A_{uv}$: $\sum_{i\le k}\mu_i \le e(A) + T_q(w)$. For weights in $[0,1]$ this gives $e(A) \ge kh - \binom{k+1}{2}$ whenever $\mu_k \ge h$, the linear lower bound used for the bounded-weight threshold problem of [Rob26] (which also follows from [KT26] with [Bah18, Rem. 4.6]).
3. *(Bahmani's signed Conjecture 4.5.)* For every real symmetric zero-diagonal $W$ with edge-weight list $w = (W_{uv})_{u<v}$, nontrivial eigenvalues $\mu_1 \ge \dots \ge \mu_{n-1}$ of $L(W)$ on $\mathbf 1^\perp$, and $1 \le k \le n-1$,
   $$\sum_{i\le k}\mu_i \;\le\; T_q(w) + T_{nk-q}(w), \qquad q = \binom{k+1}{2},$$
   where $q \le nk - q \le \binom n2$ for $1 \le k \le n-1$.
4. *(Unweighted digraphs.)* For a $0/1$ digraph, $S_k \le \#\{\text{unordered pairs joined by at least one arc}\} + \min\bigl(\#\{2\text{-cycles}\}, \binom{k+1}{2}\bigr)$. For an oriented graph (no $2$-cycles) this is the trace bound, attained by an out-star at $k = 1$; for a symmetric digraph it is Brouwer's inequality. Only reciprocated arcs pay the term $\binom{k+1}{2}$.
5. *(The column shift behind [KT26, Lemma 3.2].)* Let $H$ be a split graph with clique $K$ ($|K| = r$), independent set $S$ ($|S| = s$) and $E(K,S)$ edges between them, and put $W' := A_H - C(\mathbf 1_K)$. Then $\tilde L(W') = \tilde L(A_H) - rI$ by (2.1), $s(W') = E(K,S)$ and $t(W') = rs - E(K,S)$. Hence (3.3) for the nonsymmetric zero-row-sum matrix $L(W') = L_H - rI + \mathbf 1\mathbf 1_K^\top$ (Corollary B′(1)) reads
   $$\|L_H - rC\|_* = \sum_{i=1}^{n-1}|\mu_i - r| \;\le\; s(W') + t(W') = rs, \qquad C := I - \tfrac1nJ,$$
   which is [KT26, Lemma 3.2]; there it is derived from the Grone–Merris–Bai theorem. The symmetric matrix $L_H - rC$ also has zero row sums, but (3.3) is not invariant under this centering; it must be applied after the column shift.

*Proof.* (1) For $W = A$ symmetric and $0/1$, $\max(A_{uv}, A_{vu}, 0) = A_{uv}$ and $m_{uv} = A_{uv}$, so (6.1) gives $e + T_q(m) = e + \min(e, q)$; the displayed chain is the proof of (6.1) in this case, with $\min(a^+, b^+)xy \le xy$. For $k = n$, $e \le \binom n2 \le \binom{n+1}{2}$. (2) As in (1), with $m_{uv} = A_{uv}$. For weights in $[0,1]$, $T_q(w) \le q$, and $\mu_k \ge h$ gives $\sum_{i\le k}\mu_i \ge kh$. (3) *First proof.* $W$ is symmetric, so every $k$ is closed; let $\Theta$ be a hull frame of an invariant subspace carrying $\mu_1, \dots, \mu_k$. For $u < v$ put $c_{uv} := \Theta_{uv}\Theta_{vu}$ and $d_{uv} := \Theta_{uv} + \Theta_{vu} - c_{uv} = 1 - (1 - \Theta_{uv})(1 - \Theta_{vu})$. Both lie in $[0,1]$, $\sum_{u<v}c_{uv} = q$ by Lemma 1(c), and $\sum_{u<v}d_{uv} = nk - q$ by Lemma 1(b). Hence $\sum_{i\le k}\mu_i = \sum_{u<v}w_{uv}(c_{uv} + d_{uv}) \le T_q(w) + T_{nk-q}(w)$ by (2.3), which applies to signed $w$ because the sums are exact. *Second proof.* Let $t$ be the $(nk - q)$-th largest entry of $w$ and apply Theorem D to $W - t(J - I) = W + C(-t\mathbf 1)$, whose nontrivial eigenvalues are $\mu_i - nt$ by (2.1): $\sum_{i\le k}\mu_i \le knt + \sum_{u<v}(w_{uv} - t)_+ + T_q\bigl(((w_{uv} - t)_+)_{u<v}\bigr)$. By (2.2), $\sum_{u<v}(w_{uv} - t)_+ = T_{nk-q}(w) - (nk - q)t$, and since $q \le nk - q$ the $q$ largest entries of $w$ are at least $t$, so $T_q((w - t)_+) = T_q(w) - qt$. The right side is therefore $T_q(w) + T_{nk-q}(w)$. The inequalities $q \le nk - q \le \binom n2$ follow from $k + 1 \le n$ and from the fact that $k \mapsto nk - \binom{k+1}{2}$ increases on $1 \le k \le n-1$ to $\binom n2$. (4) For $0/1$ weights, $\max(A_{uv}, A_{vu}, 0) = 1$ exactly on adjacent pairs and $m_{uv} = 1$ exactly on $2$-cycles. (5) $W'_{uv} = A_{uv} - [v \in K]$ for $u \ne v$, so the positive entries are the $E(K,S)$ arcs from $K$ to adjacent vertices of $S$, and the negative entries ($-1$) are the $rs - E(K,S)$ arcs from $S$ to non-adjacent vertices of $K$. The matrix $L(W') = L_H - L(C(\mathbf 1_K)) = L_H - rI + \mathbf 1\mathbf 1_K^\top$ has the eigenvalues $0$ and $\mu_i - r$, and so has the symmetric matrix $L_H - rC$, whose nuclear norm is therefore $\sum_i|\mu_i - r| = \sum_j|\operatorname{Re}\lambda_j(L(W'))|$. $\blacksquare$

Bahmani proved [Bah18, Rem. 4.6], via [Bah18, Lem. 3.1 and Thm. 2.6(ii)], that Conjecture 4.5 is equivalent to Brouwer's conjecture (and implies Conjecture 4.1 since $T_{nk-q}(w) \le e(A)$ for $w \ge 0$), so together with [KT26] both were already known; the proofs above obtain them directly from Theorem A without invoking [Bai11] or [KT26].

*Remark 6.1 (comparison with orthogonal projections; a joint bound).* Since $(x + y - 1)_+ \le xy$ on $[0,1]^2$, the hull frame satisfies $\sum_{u\ne v}(\Theta_{uv} + \Theta_{vu} - 1)_+ \le k(k+1)$ by Lemma 1(c). For the orthonormal frame of Remark 4.1, $\Theta_{uv} + \Theta_{vu} = P_{uu} + P_{vv} - 2P_{uv}$, and the same bound is [KT26, Lemma 5.6], which Kothari and Tudose prove using [KT26, Lemma 5.3] and their routing inequality [KT26, Lemma 5.5] (see also [KT26, Remark 5.4]) because the associated matrix $\Theta$ of the orthonormal frame does not have entries in $[0,1]$. The proofs of Theorems B and D also give
$$S_k(W) \le \max\Bigl\{\sum_{u\ne v}W_{uv}\Theta_{uv} : \Theta \in [0,1]^{n\times n},\ \Theta_{vv} = 0,\ \textstyle\sum_u\Theta_{uv} = k,\ \sum_{u<v}\Theta_{uv}\Theta_{vu} \le \binom{k+1}{2}\Bigr\},$$
a bound at most both $\Sigma_k(W)$ and the right side of (6.1).

*Remark 6.2 (what Theorem D must charge; the directed budget).* Theorem D charges each pair its larger weight $\max(W_{uv}, W_{vu}, 0)$. The average does not suffice. For weights $A \in [0,1]^{n\times n}$ let $c(A) := \sum_{u<v}\tfrac12(A_{uv} + A_{vu})$ be the *average cost*. For the out-star with arcs $0 \to 1$, $0 \to 2$, $0 \to 3$, $S_1 = 3 > c(A) + \binom22 = \tfrac52$. For the reciprocal complete digraph on four vertices with an arc of weight $q \in (0,1]$ from each of its vertices to a fifth vertex, $S_3 = 3(4 + q) > c(A) + \binom42 = 12 + 2q$. More precisely, fix $k \ge 1$ and $h > 0$ and order all $n$ eigenvalues of $L(A)$ by nonincreasing real part. Every $A$ with $\operatorname{Re}\lambda_k(L(A)) \ge h$ has $c(A) = \tfrac12\operatorname{tr}L(A) \ge \tfrac12kh$, because all real parts are nonnegative. This *trace value* $kh/2$ is attained: $k$ sources each sending total weight $h$ to $r \ge h$ common sinks (each arc of weight $h/r$) give the spectrum $\{h^{(k)}, 0^{(r)}\}$ and $c = kh/2$, and every pair has asymmetry $\tfrac12|A_{uv} - A_{vu}| \le h/(2r)$, which is arbitrarily small. So no positive bound on asymmetry restores a Brouwer-type correction for the average cost. At a fixed number $n$ of vertices the trace value is attained if and only if $n \ge n_{\min}(k,h)$, where
$$n_{\min}(k,h) = k + 1 \ \ (0 < h \le k+1), \qquad n_{\min}(k,h) = k + \lceil h\rceil \ \ (h > k+1).$$
For example, $k = 2$, $h = 3$ is attained by the reciprocal triangle with unit weights at $n = 3$, and for $k = 3$, $h = 4.695$ the trace value $3h/2 = 7.0425$ is attained exactly when $n \ge 8$.

*Proof.* Sufficiency: for $h \le k+1$, the reciprocal complete digraph $K_{k+1}$ with all weights $h/(k+1) \le 1$ has spectrum $\{h^{(k)}, 0\}$ and cost $kh/2$; for $h > k+1$, use the sources-and-sinks digraph with $r = \lceil h\rceil$; add isolated vertices if $n$ is larger. Necessity: $n \ge k + 1$ because $0$ is always an eigenvalue. Let $c(A) = kh/2$. Then $\operatorname{Re}\lambda_1 = \dots = \operatorname{Re}\lambda_k = h$ and all other eigenvalues have real part $0$, hence are $0$ (Section 2). Order the strongly connected components of the support topologically; $L(A)$ is block triangular with diagonal blocks $L_C := \operatorname{diag}(\text{out-degrees}) - A_{CC}$. If an arc leaves $C$, then $L_C$ is irreducibly diagonally dominant with strict dominance in some row, so $0$ is not an eigenvalue of $L_C$ and all its eigenvalues have real part $h$. Suppose moreover $|C| \ge 2$, and write $L_C = aI - R$ with $a$ the largest out-degree and $R \ge 0$ irreducible. Every eigenvalue of $R$ then has real part $a - h$, which must be the Perron root $\rho(R)$; an eigenvalue $\mu$ with $|\mu| \le \rho(R) = \operatorname{Re}\mu$ equals $\rho(R)$, so $\rho(R)$ would have multiplicity $|C| \ge 2$, contradicting its simplicity for an irreducible matrix. Hence $|C| = 1$. If no arc leaves $C$ and $|C| = m \ge 2$, then $L_C$ has the simple eigenvalue $0$ and $m - 1$ eigenvalues of real part $h$, so $(m-1)h = \operatorname{tr}L_C \le m(m-1)$ and $m - 1 \le k$, whence $h \le m \le k+1$. Thus for $h > k+1$ every component is a single vertex: the support is acyclic, its non-sinks have out-degree exactly $h$, and there are exactly $k$ of them. A non-sink all of whose out-neighbours are sinks exists, and its out-degree $h$ is at most the number $n - k$ of sinks. $\square$

For $n < n_{\min}(k,h)$ the minimum of $c$ over the compact feasible set therefore exceeds $kh/2$ when that set is nonempty (it is empty, for instance, when $h > 2(n-1)$ by Gershgorin's theorem). For instance, at $(k, h, n) = (2, \tfrac{18}{5}, 4)$ it lies in $(\tfrac{18}{5}, \tfrac{157}{40}]$, where the upper endpoint $c(A) = \tfrac{157}{40}$ is attained by
$$A = \begin{pmatrix} 0 & 1 & 1 & \tfrac{27}{50} \\ 1 & 0 & \tfrac{49}{50} & \tfrac{17}{25} \\ 1 & \tfrac{47}{50} & 0 & \tfrac{71}{100} \\ 0 & 0 & 0 & 0 \end{pmatrix},$$
for which $\det(xI - L(A)) = x\,f(x)$ with $f(x) = x^3 - \tfrac{157}{20}x^2 + \tfrac{22019}{1250}x - \tfrac{2083653}{250000}$: since $f$ has discriminant $-\tfrac{1818627}{312500000} < 0$, $f(0) < 0$, and $f(\tfrac{13}{20}) = \tfrac{18317}{250000} > 0$, its unique real root lies in $(0, \tfrac{13}{20})$ and its nonreal conjugate pair has real part greater than $\tfrac12(\tfrac{157}{20} - \tfrac{13}{20}) = \tfrac{18}{5}$ ([D6]).

---

## 7. Prior work and open problems

### 7.1 Relation to prior work

**Undirected Grone–Merris–Bai and Brouwer inequalities.** Grone and Merris [GM94] conjectured Laplacian majorization by $d^*$, proved by Bai [Bai11], with equality cases studied in [Mer94, CCYZ26b] and weighted signed extensions in Bahmani [Bah18]. Brouwer's conjecture [BH12] was proved for $k = 2$ by Haemers, Mohammadian, and Tayfeh-Rezaie [HMT10] and for all $k$ by Kothari and Tudose [KT26, Thm. 3.1], who also proved its equivalence with the Grone–Merris–Bai theorem [KT26, §4]; equality cases were characterized in [CCYZ26a, CC26]. Kothari and Tudose's Lemma 3.3 bounds $\operatorname{tr}(Q(L_H - |K|I))$ by $E(K, S)$ for split graphs and orthogonal projections $Q$ with $Q\mathbf 1 = 0$, which in our notation is (3.1) for the signed weighting $W = A_H - C(\mathbf 1_K)$ whose quotient operator $\tilde L(A_H) - |K|I$ is self-adjoint; Corollary D′(5) similarly identifies [KT26, Lem. 3.2] with (3.3).

**Convex geometry.** The identities (4.4) are the divergence theorem for convex polytopes and Minkowski's relation [Kla03, Prop. 1.1, Thm. 2.1]. Vertex-only pulling triangulations of polytope facets are standard (De Loera, Rambau, and Santos [DLRS10]). In dimension $3$, $\frac13\sum_{\Delta\ni u}|\Delta|\,n_\Delta$ is the volume gradient of a triangulated surface [Cra25, §5.3].

**Ergodicity coefficients, $k$-contraction, and digraph Laplacians.** For $k = 1$ (and $k = n - 2$ via $-W$), Theorem B follows from the ergodicity-coefficient bounds of Marsli and Hall [MH19, Thms. 2.1 and 2.8] and Gaubert and Qu [GQ15, Thm. 5.1, eq. (16)]; column-shift invariance (2.1) is Brauer's theorem [Bra52]. The theory of $k$-contraction [WKM22, DOBOBM24, BDM23] bounds sums of $k$ eigenvalues through additive compounds and matrix measures in fixed norms rather than configuration-dependent dual frames. For balanced digraphs, Ky Fan's inequality [Fan51] with Bahmani's theorem gives Remark 3.4 (compare Bauer [Bau12, §8] for normalized Laplacians). Digraph Laplacian localization is treated in [AC05, ACMM26]; Yang, Liu, and Wang [YLW23] bound sums of the $k$ largest *absolute values* of digraph Laplacian eigenvalues. For signed Laplacians, [BD14, ASMN17] locate or count unstable eigenvalues, and [WH18] studies Brouwer-type bounds for the signed Laplacian with absolute degrees, a different matrix from $L(W)$. Because Theorem B is equivalent to $(\star)$ and (3.3) (Remark 5.2(iii)), any earlier proof of (3.3) for real zero-row-sum matrices would also imply Theorem B.

### 7.2 Open problems

1. **Equality cases for directed graphs.** Characterize the weighted digraphs attaining equality in (1) and in Theorem D. For simple graphs the equality cases of Grone–Merris–Bai [Mer94, CCYZ26b] and Brouwer's inequality [CCYZ26a, CC26] are known. For digraphs, Remark 5.1 gives a necessary and sufficient condition in terms of the certificate of a closed $k$ (illustrated on digraphs with a sink in Remark 5.1 and Example 5.3), and Proposition 9.2 of [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md) constructs strongly connected weighted equality cases with nonreal leading eigenvalues.
2. **The joint bound and sharpness of Theorem D.** Determine when the joint bound of Remark 6.1 is strictly smaller than both $\Sigma_k(W)$ and the right side of (6.1), and characterize sharpness in (6.1).
3. **The directed budget at small order.** For $n < n_{\min}(k, h)$, determine the minimum average cost $c(A)$ over $A \in [0,1]^{n\times n}$ with $\operatorname{Re}\lambda_k(L(A)) \ge h$ (Remark 6.2).
4. **Coefficientwise positivity of $c_0^{(k)}$.** Corollary B′(2) establishes pointwise nonnegativity of $c_0^{(k)}(a, b)$ on the nonnegative orthant for all $n$. Whether every polynomial coefficient of $c_0^{(k)}$ is nonnegative for $n \ge 7$ remains open; exact certificates for $n \le 6$, seven-vertex structural reductions (Theorem 8) and supporting single-engine exploratory scans at $n = 7$, and structural obstructions are collected in [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md).

---

## Appendix A. Computational and formal verification

### A.1 Lean 4 formalization scope

The standalone Lean 4 package in [`lean/`](lean/README.md) (pinned to stable toolchain `leanprover/lean4:v4.37.0` and Mathlib `v4.37.0`, $10$ files, $139$ theorems, `0 sorry`, depending only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`) formalizes the **algebraic and combinatorial layer** of this paper together with **special cases of Theorem A**. General Theorem A (facet triangulations for arbitrary polytopes in dimension $k \ge 3$, planar hull ordering without a supplied cycle, and the divergence-theorem identities (4.4)) and the **spectral bridge** (Lemma 2 and the passage from invariant subspaces to eigenvalue sums) are proved on paper only; the Lean theorems take the trace representation or invariant-subspace equation as explicit hypotheses.

The gate `bash lean/scripts/gate.sh` checks source hygiene, warning-free compilation (`lake build --wfail`), an axiom audit of all $277$ library declarations, and fresh-kernel replay via `leanchecker`. An export of the compiled environment ($294{,}220$ declarations including Lean and Mathlib imports) is also accepted by `con-leche --verified` (the Lean FRO's kernel in Lean) and `con-ron --verified` (its Rust port), both shipped with the `v4.37.0` toolchain. Full declaration mappings and faithfulness notes appear in [`lean/README.md`](lean/README.md), and measured runs appear in [`verification_receipts.md`](verification_receipts.md).

### A.2 Exact rational checks and verification summary

The companion suite [`verify/run_all.sh`](verify/run_all.sh) (Python standard library only for Part I; C++17 for the Part II supplement) checks the identities and conclusions of Sections 3–6 on finite families of exact rational instances ([H1]–[H8], [B1]–[B3], [D1]–[D6]; see [`verify/README.md`](verify/README.md)). In particular, step 3 ([B1]–[D6]) verifies Theorems B and D independently of the hull frame via compound characteristic polynomials and exact Sturm root counts with bisection. These finite computations test the written proofs and do not replace them.

| Claim | Verification level | Details |
|---|---|---|
| Lemma 1(a)–(d) | Written proof + **Lean 4** + exact checks | Formalized for every dual frame in `lean/` (including characteristic polynomial and flag identity); exact checks [H1]–[H3], [H5]. |
| Theorem A (convex-hull frame) | Written proof (general) + **Lean 4** (special cases) + exact checks | Formalized in `lean/` for $k = 1$, configurations whose convex hull is a single $k$-simplex spanned by $k + 1$ vertices (every $k$; not general simplicial polytopes), and convex polygons ($k = 2$ given a hull cycle) via determinant identities; general polytopes and (4.4) are proved on paper; exact checks [H1], [H4], [H7]. |
| Lemma 2 (real invariant flags) | Written proof + exact checks | Paper-only (taken as hypothesis in `lean/`); tested on defective real and complex Jordan forms with ties in [H5]. |
| Theorems B, C, D and Corollaries B′(1), (3), (4), D′(1), (3) | Written proof + **Lean 4** (from certificate) + independent exact checks | Every inequality step from a certificate $\Theta$ and trace representation (plus split-case Theorem C, 3-line Brouwer, both proofs of Bahmani Conj. 4.5, and Example 5.3 end to end) is formalized in `lean/`; the spectral bridge is proved on paper; independent Sturm checks [B1]–[D6]. |
| Theorem 1, Corollary 3.2, Remarks 3.1–6.2, remaining corollaries | Written proof + exact spot checks / witnesses | Paper proofs; exact rational witnesses and checks in [H7]–[H8], [D5]–[D6], and step 5 of `verify/run_all.sh`. |

### A.3 Companion supplement (Part II)

The companion supplement [`SUPPLEMENT_PART_II.md`](SUPPLEMENT_PART_II.md) contains Sections 7–12 and S.1–S.3, covering the coefficientwise nonnegativity question for the compound polynomials $c_0^{(k)}(a, b)$: the conjugation-closure reduction (Theorem 2, Proposition 7.4), exhaustive exact certificates for $n = 5$ and $n = 6$ (Theorems 3 and 4, cross-verified by two independent C++17 programs covering $332{,}499{,}425{,}805$ nonzero coefficients at $n = 6$), source and terminal-cluster recursions and seven-vertex structural reductions (Theorems 6–8, Proposition 11.4, Corollary 11.5, together with supporting single-engine exploratory scans of the remaining $5 + 125$ seven- and eight-arc residual classes at $n = 7$ via Engine III), and exact obstructions against Hermitian-part rescaling, real stability, Cauchy–Binet sign coherence, and vertex-eliminated diagonal dominance (Theorem 5, Propositions 12.1–12.3), checked by steps 4–14 of [`verify/run_all.sh`](verify/run_all.sh) (step 5 also checks (2.1) and Theorem 1(a)).

### A.4 Acknowledgments

Large language models were used under the author's direction as research, formalization, and drafting assistants during the development of the convex-hull argument, the Lean 4 package, and the verification scripts. All proofs in this paper are self-contained written arguments, and all Lean 4 and exact computational checks can be reproduced independently without AI tools.

---

## References

- **[AC05]** R. Agaev, P. Chebotarev, On the spectra of nonsymmetric Laplacian matrices, *Linear Algebra Appl.* **399** (2005), 157–168. doi:10.1016/j.laa.2004.09.003.
- **[ACMM26]** S. Akbari, M. Cavers, F. Maghsoudi, B. Miraftab, On the spectra of digraph Laplacians, arXiv:2606.10312v2 (2026).
- **[ASMN17]** S. Ahmadizadeh, I. Shames, S. Martin, D. Nešić, On eigenvalues of Laplacian matrix for a class of directed signed graphs, *Linear Algebra Appl.* **523** (2017), 281–306, doi:10.1016/j.laa.2017.02.029; Corrigendum, *Linear Algebra Appl.* **530** (2017), 541–557, doi:10.1016/j.laa.2017.06.023.
- **[Bah18]** A. Bahmani, Convex functions on graphs: sum of the eigenvalues, arXiv:1809.03996v2 (2018). (Lemma 3.1, Theorems 2.6 and 3.4, Conjectures 4.1 and 4.5, Remark 4.6 cited.)
- **[Bai11]** H. Bai, The Grone–Merris conjecture, *Trans. Amer. Math. Soc.* **363**(8) (2011), 4463–4474. doi:10.1090/S0002-9947-2011-05393-6. arXiv:0911.2172.
- **[Bau12]** F. Bauer, Normalized graph Laplacians for directed graphs, *Linear Algebra Appl.* **436**(11) (2012), 4193–4222. doi:10.1016/j.laa.2012.01.020. arXiv:1107.4847v2 (numbering of §8 as cited).
- **[BD14]** J. C. Bronski, L. DeVille, Spectral theory for dynamics on graphs containing attractive and repulsive interactions, *SIAM J. Appl. Math.* **74**(1) (2014), 83–105. doi:10.1137/130913973.
- **[BDM23]** E. Bar-Shalom, O. Dalin, M. Margaliot, Compound matrices in systems and control theory: a tutorial, *Math. Control Signals Systems* **35**(3) (2023), 467–521. doi:10.1007/s00498-023-00351-8. arXiv:2204.00676.
- **[BH12]** A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, New York, 2012.
- **[Bha97]** R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997.
- **[Bod45]** H. W. Bode, *Network Analysis and Feedback Amplifier Design*, Van Nostrand, 1945.
- **[Bra52]** A. Brauer, Limits for the characteristic roots of a matrix. IV: Applications to stochastic matrices, *Duke Math. J.* **19** (1952), 75–91.
- **[CC26]** Y. Cui, X. Chen, Characterizing the equality case in Brouwer's inequality for Laplacian eigenvalues, arXiv:2607.17293v1 (2026).
- **[CCYZ26a]** D. Cai, Z. Chen, J. Yang, X.-D. Zhang, The equality cases for the Laplacian conjecture of Brouwer, arXiv:2607.03388v2 (2026).
- **[CCYZ26b]** D. Cai, Z. Chen, J. Yang, X.-D. Zhang, The equality cases for the Grone–Merris–Bai theorem, arXiv:2607.23583v1 (2026).
- **[Cra25]** K. Crane, *Discrete Differential Geometry: An Applied Introduction*, course notes, Carnegie Mellon University, last updated 29 January 2025, https://www.cs.cmu.edu/~kmcrane/Projects/DDG/paper.pdf (§5.3, "Volume Gradient", pp. 90–92).
- **[DLRS10]** J. A. De Loera, J. Rambau, F. Santos, *Triangulations: Structures for Algorithms and Applications*, Algorithms and Computation in Mathematics 25, Springer, Berlin, 2010. doi:10.1007/978-3-642-12971-1.
- **[DOBOBM24]** O. Dalin, R. Ofir, E. Bar-Shalom, A. Ovseevich, F. Bullo, M. Margaliot, Verifying $k$-contraction without computing $k$-compounds, *IEEE Trans. Automat. Control* **69**(3) (2024), 1492–1506. doi:10.1109/TAC.2023.3326058. arXiv:2209.01046v1.
- **[Fan51]** K. Fan, Maximum properties and inequalities for the eigenvalues of completely continuous operators, *Proc. Natl. Acad. Sci. USA* **37**(11) (1951), 760–766. doi:10.1073/pnas.37.11.760.
- **[FL85]** J. S. Freudenberg, D. P. Looze, Right half plane poles and zeros and design tradeoffs in feedback systems, *IEEE Trans. Automat. Control* **30**(6) (1985), 555–565.
- **[GM94]** R. Grone, R. Merris, The Laplacian spectrum of a graph II, *SIAM J. Discrete Math.* **7**(2) (1994), 221–229. doi:10.1137/S0895480191222653.
- **[GQ15]** S. Gaubert, Z. Qu, Dobrushin's ergodicity coefficient for Markov operators on cones, *Integral Equations Operator Theory* **81**(1) (2015), 127–150. doi:10.1007/s00020-014-2193-2. arXiv:1307.4649v3.
- **[HMT10]** W. H. Haemers, A. Mohammadian, B. Tayfeh-Rezaie, On the sum of Laplacian eigenvalues of graphs, *Linear Algebra Appl.* **432**(9) (2010), 2214–2221. doi:10.1016/j.laa.2009.03.038.
- **[Kla03]** D. A. Klain, On the Minkowski condition and divergence, unpublished note (PDF dated 2003), https://faculty.uml.edu/dklain/mpdiv.pdf (Proposition 1.1 and Theorem 2.1 cited).
- **[KT26]** P. K. Kothari, S. Tudose, On Brouwer's Laplacian conjecture, arXiv:2606.12197v1 (2026). (Theorem 3.1, Lemmas 3.2, 3.3, 5.1–5.3, 5.5 and 5.6, Remark 5.4, eq. (5.1) and Section 4 cited.)
- **[Mer94]** R. Merris, Degree maximal graphs are Laplacian integral, *Linear Algebra Appl.* **199** (1994), 381–389. doi:10.1016/0024-3795(94)90361-1.
- **[MH19]** R. Marsli, F. J. Hall, Some properties of ergodicity coefficients with applications in spectral graph theory, *Linear Multilinear Algebra* **70**(10) (2022), 1886–1906. doi:10.1080/03081087.2020.1777251. arXiv:1911.06139v1 (theorem numbers as cited).
- **[Rob26]** D. Robinson, An Inverse Problem for Brouwer's Laplacian Inequality: Minimum Mass under Unit Edge Caps, Version 1.1 (2026), https://github.com/zero-sorry/fractional-brouwer.
- **[SBG97]** M. M. Seron, J. H. Braslavsky, G. C. Goodwin, *Fundamental Limitations in Filtering and Control*, Springer, 1997.
- **[WH18]** D. Wang, Y. Hou, On the sum of Laplacian eigenvalues of a signed graph, *Linear Algebra Appl.* **555** (2018), 39–52. doi:10.1016/j.laa.2018.06.005.
- **[WKM22]** C. Wu, I. Kanevskiy, M. Margaliot, $k$-contraction: theory and applications, *Automatica* **136** (2022), 110048.
- **[YLW23]** X. Yang, X. Liu, L. Wang, On the sum of the $k$ largest absolute values of Laplacian eigenvalues of digraphs, *Electron. J. Linear Algebra* **39** (2023), 409–422. doi:10.13001/ela.2023.7503.
