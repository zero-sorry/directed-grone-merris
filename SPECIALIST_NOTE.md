# A Convex-Hull Dual Frame: One-Line Grone–Merris–Bai, Three-Line Brouwer, and Directed Extensions

**David Robinson** · ORCID: [0009-0007-5405-8960](https://orcid.org/0009-0007-5405-8960) · `zerosorry@proton.me` · 18 December 2026

---

For any real zero-diagonal $n \times n$ matrix $W$ with Laplacian $L(W) = \operatorname{diag}(W\mathbf 1) - W$ and any real $k$-dimensional invariant subspace $E$ of $\tilde L(W)$ on $\mathbb R^n/\operatorname{span}(\mathbf 1)$, the outward normals of a triangulated boundary of the convex hull of the corresponding point configuration in $\mathbb R^k$ produce a dual frame $B$ whose associated matrix $\Theta \in [0,1]^{n\times n}$ has zero diagonal, column sums $k$, and the spectrum of $K_{k+1} \sqcup (n-k-1)K_1$ (Lemma 1 and Theorem A). From this construction, the Grone–Merris–Bai theorem follows in one line and Brouwer's Laplacian inequality follows in three lines, without split graphs or the routing inequality of Kothari and Tudose, and both extend to weighted, signed, and directed graphs for all $n$ and $1 \le k \le n - 1$ (Theorems B and D).

---

## 1. Dual frames and the fractional-clique identity

Label vertices $0, \dots, n - 1$. All vectors are column vectors, and $\langle x, y\rangle = x^\top y$. Since $L(W)\mathbf 1 = 0$, the matrix $L(W)$ induces a linear operator $\tilde L(W)$ on $V_{\mathbb R} := \mathbb R^n/\operatorname{span}(\mathbf 1)$ whose eigenvalues are the $n - 1$ nontrivial eigenvalues $\tilde\lambda_1, \dots, \tilde\lambda_{n-1}$ of $L(W)$.

Let $1 \le k \le n - 1$, and let $E \subset V_{\mathbb R}$ be a real $k$-dimensional $\tilde L(W)$-invariant subspace. Choose representatives $\varphi_1, \dots, \varphi_k \in \mathbb R^n$ whose classes form a basis of $E$, and form $\Phi := [\varphi_1 \ \cdots \ \varphi_k] \in \mathbb R^{n\times k}$. Then $\operatorname{rank}[\Phi\ \mathbf 1] = k + 1$, and invariance of $E$ is equivalent to the existence of $M \in \mathbb R^{k\times k}$ and $\gamma \in \mathbb R^{1\times k}$ satisfying
$$L(W)\Phi = \Phi M + \mathbf 1\gamma, \qquad \operatorname{tr}M = \operatorname{tr}\bigl(\tilde L(W)|_E\bigr). \tag{1}$$
Write $p_u \in \mathbb R^k$ for the transpose of row $u$ of $\Phi$; the rank condition says that $p_0, \dots, p_{n-1}$ affinely span $\mathbb R^k$, and transposing row $u$ of (1) gives $\sum_{v \ne u}W_{uv}(p_u - p_v) = M^\top p_u + \gamma^\top$.

A *dual frame* of $\Phi$ is a matrix $B \in \mathbb R^{n\times k}$, with rows $\beta_u^\top$, such that
$$B^\top\mathbf 1 = \sum_u\beta_u = 0, \qquad B^\top\Phi = \sum_u\beta_u p_u^\top = I_k. \tag{2}$$
Its associated $n \times n$ matrix is $\Theta_{uv} := \langle \beta_u, p_u - p_v\rangle$ (distinct from $B \in \mathbb R^{n\times k}$ itself, whose signed rows sum to $0$).

**Lemma 1.** Let $B$ be a dual frame of $\Phi$ and $\Theta$ its matrix.
- **(a)** If (1) holds, then $\operatorname{tr}M = \sum_{u\ne v}W_{uv}\Theta_{uv}$.
- **(b)** $\Theta_{vv} = 0$ and $\sum_u\Theta_{uv} = k$ for every $v$.
- **(c)** $\det(xI - \Theta) = x^{n-k-1}(x - k)(x + 1)^k$, so $\Theta$ is cospectral with the adjacency matrix of $K_{k+1} \sqcup (n - k - 1)K_1$, and
$$\sum_{u<v}\Theta_{uv}\Theta_{vu} = \tfrac12\operatorname{tr}\Theta^2 = \binom{k+1}{2}.$$

*Proof.* **(a)** Using the transposed rows of (1) and the dual-frame identities (2),
$$\sum_{u\ne v}W_{uv}\Theta_{uv} = \sum_u\Bigl\langle\beta_u, \sum_{v\ne u}W_{uv}(p_u - p_v)\Bigr\rangle = \sum_u\langle\beta_u, M^\top p_u + \gamma^\top\rangle = \operatorname{tr}\Bigl(M^\top\sum_u p_u\beta_u^\top\Bigr) + \Bigl\langle\sum_u\beta_u, \gamma^\top\Bigr\rangle = \operatorname{tr}M.$$
**(b)** $\Theta_{vv} = 0$ is immediate, and $\sum_u\Theta_{uv} = \sum_u\langle\beta_u, p_u\rangle - \langle\sum_u\beta_u, p_v\rangle = \operatorname{tr}(B^\top\Phi) = k$.
**(c)** Set $Q := B\Phi^\top$ (so $Q_{uv} = \langle\beta_u, p_v\rangle$) and $d := (Q_{uu})_u$, giving $\Theta = d\mathbf 1^\top - Q$. By (2), $Q^2 = B(\Phi^\top B)\Phi^\top = Q$ is idempotent of rank $\operatorname{tr}Q = k$, $\mathbf 1^\top Q = 0$, and $\mathbf 1^\top d = k$. Hence $\det(xI + Q) = x^{n-k}(x + 1)^k$, and for $x \notin \{0, -1\}$, $(xI + Q)^{-1} = x^{-1}\bigl(I - (x+1)^{-1}Q\bigr)$. By the matrix determinant lemma,
$$\det(xI - \Theta) = \det(xI + Q - d\mathbf 1^\top) = \det(xI + Q)\bigl(1 - \mathbf 1^\top(xI + Q)^{-1}d\bigr) = x^{n-k}(x + 1)^k\Bigl(1 - \frac{k}{x}\Bigr)$$
off $\{0, -1\}$, hence identically as polynomials. The eigenvalues of $\Theta$ are therefore $k$ (once), $-1$ ($k$ times), and $0$ ($n - k - 1$ times), matching $K_{k+1} \sqcup (n - k - 1)K_1$. Thus $\operatorname{tr}\Theta^2 = k^2 + k$, and since $\Theta_{uu} = 0$, $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \tfrac12\operatorname{tr}\Theta^2 = \binom{k+1}{2}$. $\blacksquare$

*(For symmetric $W$ and orthonormal $\Phi \perp \mathbf 1$, taking $B = \Phi$ (entries in $[-1,1]$) gives $\Theta_{uv} = P_{uu} - P_{uv}$ ($P = \Phi\Phi^\top$) and recovers [KT26, Lemma 5.2, eq. (5.1)], but this associated matrix $\Theta$ can leave $[0,1]$. Theorem A constructs a dual frame $B$ whose associated matrix $\Theta$ lies in $[0,1]^{n\times n}$.)*

---

## 2. The convex-hull dual frame

Let $K := \operatorname{conv}\{p_0, \dots, p_{n-1}\}$; since $\operatorname{rank}[\Phi\ \mathbf 1] = k + 1$, $K$ is a $k$-dimensional polytope with $\operatorname{Vol}K > 0$. Fix a *vertex-only boundary dissection* of $K$:
- for each extreme point $x$ of $K$, pick one fixed representative index $u(x)$ with $p_{u(x)} = x$;
- for $k \ge 2$, triangulate each facet $F$ of $K$ into $(k - 1)$-simplices using only extreme points of $K$ in $F$ (for example via a pulling triangulation [DLRS10]), and label each boundary simplex $\Delta$ by the $k$-element set $\iota(\Delta)$ of representatives of its vertices;
- for $k = 1$, $K = [m_-, m_+]$, and the two boundary simplices are the endpoints, labelled by their representatives.

Let $n_\Delta$ be the outward unit normal of the facet containing $\Delta$ and $|\Delta|$ its $(k-1)$-volume (for $k = 1$, $n_\Delta = \pm 1$ and $|\Delta| := 1$). Define
$$\beta_u := \frac{1}{k\operatorname{Vol}K}\sum_{\Delta:\ u\in\iota(\Delta)}|\Delta|\,n_\Delta, \qquad \Theta_{uv} := \langle\beta_u, p_u - p_v\rangle, \tag{3}$$
with $\beta_u := 0$ otherwise; we call the associated matrix $\Theta$ the *convex-hull frame*.

**Theorem A (convex-hull frame).** For every configuration with $\operatorname{rank}[\Phi\ \mathbf 1] = k + 1$ and every vertex-only boundary dissection of $K$, $B = (\beta_u^\top)_u$ is a dual frame of $\Phi$ whose associated matrix $\Theta$ lies in $[0,1]^{n\times n}$. Explicitly,
$$\Theta_{uv} = \frac{1}{\operatorname{Vol}K}\sum_{\Delta:\ u\in\iota(\Delta)}\operatorname{Vol}\bigl(\operatorname{conv}(\Delta\cup\{p_v\})\bigr),$$
the fraction of $K$ filled by pyramids with apex $p_v$ over the boundary simplices labelled by $u$. In particular, Lemma 1 applies: $\Theta \in [0,1]^{n\times n}$ has zero diagonal, column sums $k$, and $\sum_{u<v}\Theta_{uv}\Theta_{vu} = \binom{k+1}{2}$.

*Proof.* Let $n = n(z)$ be the outward unit normal on $\partial K$. Applying the divergence theorem on $K$ [Kla03, Prop. 1.1, Thm. 2.1] to the fields $z \mapsto e_i$ and $z \mapsto z_j e_i$ yields
$$\int_{\partial K} n\,dS = 0, \qquad \int_{\partial K} n\,z^\top\,dS = (\operatorname{Vol}K)\,I_k. \tag{4}$$
(For $k = 1$, these read $1 - 1 = 0$ and $m_+ - m_- = \operatorname{Vol}K$.) On each boundary simplex $\Delta$, $\int_\Delta z\,dS = \frac{|\Delta|}{k}\sum_{u\in\iota(\Delta)}p_u$. Because every $\Delta$ carries $k$ distinct labels and the simplices dissect $\partial K$,
$$\sum_u\beta_u = \frac{1}{k\operatorname{Vol}K}\sum_\Delta k\,|\Delta|\,n_\Delta = \frac{1}{\operatorname{Vol}K}\int_{\partial K}n\,dS = 0,$$
$$\sum_u\beta_u p_u^\top = \frac{1}{k\operatorname{Vol}K}\sum_\Delta |\Delta|\,n_\Delta\Bigl(\sum_{u\in\iota(\Delta)}p_u\Bigr)^{\!\top} = \frac{1}{\operatorname{Vol}K}\sum_\Delta n_\Delta\int_\Delta z^\top\,dS = \frac{1}{\operatorname{Vol}K}\int_{\partial K}n\,z^\top\,dS = I_k.$$
Hence $B$ is a dual frame.

Now fix $u \in \iota(\Delta)$, and let $H_\Delta = \{z : \langle n_\Delta, z\rangle = h_\Delta\}$ be the supporting hyperplane of the facet containing $\Delta$. Since $p_u \in H_\Delta$ and $\langle n_\Delta, p_v\rangle \le h_\Delta$, we have $\langle n_\Delta, p_u - p_v\rangle = h_\Delta - \langle n_\Delta, p_v\rangle = \operatorname{dist}(p_v, H_\Delta) \ge 0$, so $\frac{|\Delta|}{k}\langle n_\Delta, p_u - p_v\rangle = \operatorname{Vol}\operatorname{conv}(\Delta\cup\{p_v\})$. Summing over $\Delta$ with $u \in \iota(\Delta)$ gives the pyramid formula and $\Theta_{uv} \ge 0$. Summing the same nonnegative terms over *all* boundary simplices and using $\langle n, z\rangle = h_\Delta$ on $\Delta$ gives
$$\frac{1}{k\operatorname{Vol}K}\sum_\Delta |\Delta|\bigl(h_\Delta - \langle n_\Delta, p_v\rangle\bigr) = \frac{1}{k\operatorname{Vol}K}\Bigl(\int_{\partial K}\langle n, z\rangle\,dS - \Bigl\langle\int_{\partial K}n\,dS,\ p_v\Bigr\rangle\Bigr) = \frac{k\operatorname{Vol}K - 0}{k\operatorname{Vol}K} = 1,$$
by the trace of the second identity in (4) and the first. Since each $\Delta$ has distinct labels, $\Theta_{uv}$ is a sub-sum of these nonnegative terms, so $\Theta_{uv} \le 1$. $\blacksquare$

Geometrically, $\Theta$ is a *fractional $(k+1)$-clique* (entries in $[0,1]$, column sums $k$, pair sum $\binom{k+1}{2}$). Under the linear flow $\dot\Phi = L(W)\Phi$, the hull moves by affine maps of determinant $e^{t\operatorname{tr}M}$ so $\frac{d}{dt}\log\operatorname{Vol}K = \operatorname{tr}M$, and $\beta_u = \nabla_{p_u}\log\operatorname{Vol}K$ whenever boundary combinatorics is locally stable, reading Lemma 1(a) as the chain rule for log-volume growth.

---

## 3. One-line Grone–Merris–Bai and three-line Brouwer

Let $G = (V, E)$ be a simple undirected graph on $n$ vertices with $e = |E|$ edges, degree sequence $d$, conjugate degree sequence $d^*_j := \#\{v : d_v \ge j\}$, and Laplacian eigenvalues $\mu_1 \ge \dots \ge \mu_n = 0$. Fix $1 \le k \le n - 1$, let $E_k \subset \mathbf 1^\perp$ be a real $k$-dimensional invariant subspace carrying $\mu_1, \dots, \mu_k$, and let $\Theta \in [0,1]^{n\times n}$ be a convex-hull frame of $E_k$ (Theorem A).

**Corollary 1 (Grone–Merris–Bai [Bai11], in one line).** *For every simple graph $G$ and every $1 \le k \le n - 1$, $\sum_{i=1}^k \mu_i \le \sum_{j=1}^k d^*_j$.*

*Proof.* By Lemma 1(a)–(b) and Theorem A, each column $(\Theta_{uv})_{u\ne v}$ lies in $[0,1]^{n-1}$ and sums to $k$, so
$$\sum_{i=1}^k\mu_i = \sum_v\sum_{u\sim v}\Theta_{uv} \;\le\; \sum_v\min(d_v, k) \;=\; \sum_{j=1}^k d^*_j. \qquad \blacksquare$$

**Corollary 2 (Brouwer's Laplacian inequality [KT26], in three lines).** *For every simple graph $G$ and every $1 \le k \le n$, $\sum_{i=1}^k \mu_i \le e + \binom{k+1}{2}$ (and for $k \le n - 1$, $\sum_{i=1}^k\mu_i \le e + \min\bigl(e, \binom{k+1}{2}\bigr)$).*

*Proof.* For $k = n$ the bound is $2e \le e + \binom{n+1}{2}$, since $e \le \binom n2$. For $1 \le k \le n - 1$, applying $x + y \le 1 + xy$ on $[0,1]^2$ to each edge $uv \in E$ and using Lemma 1(a),(c) and Theorem A gives
$$\sum_{i=1}^k\mu_i = \sum_{uv\in E}(\Theta_{uv} + \Theta_{vu}) \;\le\; \sum_{uv\in E}(1 + \Theta_{uv}\Theta_{vu}) \;\le\; e + \binom{k+1}{2},$$
with the sharper $e + \min\bigl(e, \binom{k+1}{2}\bigr)$ immediate from $\Theta_{uv}\Theta_{vu} \le 1$ on every edge. $\blacksquare$

Neither proof uses split graphs, Bai's theorem, or the orthogonal-projection routing lemma of [KT26].

---

## 4. Directed and signed generalizations

For real zero-diagonal $W \in \mathbb R^{n\times n}$, put $W^\pm := \max(\pm W, 0)$ entrywise, and list the $n - 1$ nontrivial eigenvalues $\tilde\lambda_1, \dots, \tilde\lambda_{n-1}$ of $L(W)$ (with multiplicity) by nonincreasing real part, grouping nonreal eigenvalues into adjacent conjugate pairs $\lambda, \bar\lambda$. Set $S_k(W) := \sum_{j=1}^k\operatorname{Re}\tilde\lambda_j$ ($S_0 := 0$, independent of tie-breaking), and let $T_k(x)$ sum the $k$ largest entries of $x$ ($T_0 := 0$). Call $k$ *closed* if $\{\tilde\lambda_1, \dots, \tilde\lambda_k\}$ is conjugation-closed, and *split* otherwise; when $k$ is split ($1 \le k \le n - 2$), $\tilde\lambda_k, \tilde\lambda_{k+1}$ form a conjugate pair, $k \pm 1$ are closed, $S_k(W) = \tfrac12(S_{k-1}(W) + S_{k+1}(W))$, and an inductive quotient flag yields nested real $\tilde L(W)$-invariant subspaces $E_{k-1} \subset E_{k+1}$ ($E_0 := \{0\}$).

**Theorem B (directed Grone–Merris inequality).** *For every $n \ge 2$, every real zero-diagonal $W \in \mathbb R^{n\times n}$, and every $1 \le k \le n - 1$,*
$$S_k(W) \;\le\; \sum_{v=0}^{n-1} T_k\bigl((W_{uv})_{u\ne v}\bigr).$$

For closed $k$, Theorem A on $E_k$ gives $\Theta \in [0,1]^{n\times n}$ with $\sum_v\sum_{u\ne v}W_{uv}\Theta_{uv} \le \sum_v T_k((W_{uv})_{u\ne v})$; for split $k$, $S_k = \tfrac12(S_{k-1} + S_{k+1})$ ($S_0 = T_0 = 0$ at $k = 1$) and concavity of $j \mapsto T_j$ concludes. For $0/1$ digraphs, $(\operatorname{Re}\lambda_1, \dots, \operatorname{Re}\lambda_n)$ is majorized by $(d^{\mathrm{in}})^*$; bordering an $m \times m$ real matrix $M$ to zero row sums gives $\sum_{j=1}^m|\operatorname{Re}\lambda_j(M)| \le \sum_{i\ne j}|M_{ij}| + \sum_i|\sum_j M_{ij}|$.

**Theorem D (directed Brouwer inequality).** *For every $n \ge 2$, every real zero-diagonal $W \in \mathbb R^{n\times n}$, and every $1 \le k \le n - 1$, with $q := \binom{k+1}{2}$ and $m_{uv} := \min(W^+_{uv}, W^+_{vu})$ for $u < v$,*
$$S_k(W) \;\le\; \sum_{u<v}\max(W_{uv}, W_{vu}, 0) + T_q\bigl((m_{uv})_{u<v}\bigr).$$

This applies $ax + by \le \max(a, b, 0) + \min(a^+, b^+)xy$ on $[0,1]^2$ to the hull-frame matrix $\Theta$ of $E_k$ when $k$ is closed, or to $\Theta = \tfrac12(\Theta^- + \Theta^+)$ when $k$ is split, with $\Theta^+$ on $E_{k+1}$, $\Theta^-$ on $E_{k-1}$ for $k \ge 2$, and $\Theta^- := 0$ at $k = 1$ (pair sum $\binom{k+1}{2} - \tfrac14$, i.e., $\tfrac34$ at $k = 1$, via $\operatorname{tr}(\Theta^-\Theta^+) = (k-1)(k+2)$). For $0/1$ digraphs only $2$-cycles pay $\binom{k+1}{2}$; for symmetric $W$ this yields Bahmani's weighted and signed Brouwer bounds [Bah18, Conj. 4.1, 4.5].

---

Complete proofs (real invariant flags, split-case certificates, sharpness, and examples) appear in [`PAPER.md`](PAPER.md), with exact rational checks (`verify/`) and a Lean 4 formalization of the algebraic/combinatorial layer and special cases of Theorem A (`lean/`) at [github.com/zero-sorry/directed-grone-merris](https://github.com/zero-sorry/directed-grone-merris).

Large language models were used under the author's direction as research, formalization, and drafting assistants; all proofs in this note and in PAPER.md are self-contained written arguments, and all Lean 4 and exact computational checks can be reproduced independently without AI tools.

### References

- **[Bah18]** A. Bahmani, Convex functions on graphs: sum of the eigenvalues, arXiv:1809.03996v2 (2018).
- **[Bai11]** H. Bai, The Grone–Merris conjecture, *Trans. Amer. Math. Soc.* **363**(8) (2011), 4463–4474.
- **[DLRS10]** J. A. De Loera, J. Rambau, F. Santos, *Triangulations: Structures for Algorithms and Applications*, Springer, 2010.
- **[Kla03]** D. A. Klain, On the Minkowski condition and divergence, unpublished note (2003), https://faculty.uml.edu/dklain/mpdiv.pdf.
- **[KT26]** P. K. Kothari, S. Tudose, On Brouwer's Laplacian conjecture, arXiv:2606.12197v1 (2026).
