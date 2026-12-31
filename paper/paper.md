# Multi-Seam Weyl-Chart Minimax Complexity, Symplectic Bruhat Stratification, and Tied-Library Nonlocal Gauge Collapse

**Won Chul Yang** — Independent Researcher, Republic of Korea (`wcy0969@gmail.com`)  
*Public edition v1.0.3 (2027) — Companion Release 17 of the Dual-Rail Carrier Program*  
Concept DOI [10.5281/zenodo.25030085](https://doi.org/10.5281/zenodo.25030085)  
*Companion PDF:* [`paper.pdf`](paper.pdf)

---

## Abstract

Flat Weyl operator charts permit exact, non-backpropagative execution and terminal identification of deep phase-polynomial words, while single Hadamard seams introduce destructive interference and local stabilizer ambiguities. This paper resolves the three multi-seam structural and minimax problems left open in Companion Release 16 [[11](#ref-yang16)]. First, for unrestricted signed real Clifford operators on a known balanced affine support of codimension $k$ on $q$ wires ($m = q - k$), predetermined and adaptive scalar-query complexities exhibit an exact trichotomy across $k = q$, $k = q - 1$, and $0 \le k \le q - 2$. A constructive block decomposition proving $\mathrm{GL}_m(\mathbb{F}_2) + \mathrm{GL}_m(\mathbb{F}_2) = \mathrm{Mat}_m(\mathbb{F}_2)$ for all $m \ge 2$ establishes a sharp one-query adaptive advantage $D_{2,2q-k} = Q_{\mathrm{adapt}}^* + 1$ whenever $m \ge 2$, whereas $\mathrm{GL}_1(\mathbb{F}_2) = \{I_1\}$ eliminates the gap at $k = q - 1$. Second, for fixed two-seam skeletons $U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$, exact Bruhat double-coset strata in $\mathrm{O}^+(2q,\mathbb{F}_2)$, a joint Bruhat-rank and Weyl support-codimension distribution, and non-surjective symplectic image counts follow in closed form. Matching adaptive and predetermined query bounds hold for all seam subsets $(S_1,S_2)$ and phase degrees $t \ge 1$ when $U_2$ is unknown under a known left stabilizer anchor, alongside an all-degree coincident-single-wire optimum and an amplitude-compression contrast ($6 < 7 < 10$ for $S_2 \in \{\{0\},\{1\}\}$ versus $(7,12)$ and $(7,16)$ at $q = 2, t = 2$) when $(U_1,U_2)$ are joint unknowns. Third, for untied $s$-seam factorizations, closed-form nonlocal equivalence indices modulo local Pauli and monomial stabilizers include non-power-of-two Coxeter counts ($3, 15, 162$) and an exact all-degree single-wire rank formula. Under tied library repetition without an external anchor, parity kernels, stabilizer shift equations, sharp seam-overlap collapse thresholds, and multi-seam word peeling classify gauge collapse versus controlled-NOT survival.

**Keywords:** Weyl chart, Reed–Muller codes, Bruhat decomposition, query complexity, Hadamard seams, Clifford group, linear sumset, formal verification.  
**MSC 2020:** 81P68 (Primary), 94B05, 68Q12, 15A03, 68V20 (Secondary).

---

<a id="sec-intro"></a>

## 1. Introduction

Epistemic structural holography encodes operators on $q$ binary wires inside flat Walsh charts with unit condition number and monotone dual-rail defect transport [[10](#ref-yang15), [11](#ref-yang16)]. Within this framework, Companion Release 16 [[11](#ref-yang16)] established chart-native execution of degree-$t$ phase-polynomial unitaries $U_{a,P}$, optimal $m_{\mathrm{lib}}(q + D_{t,q})$ deep boundary identification under full parity-matrix rank, and the single-Hadamard interference dichotomy. That analysis left open three structural problems concerning multi-seam architectures and unconstrained Clifford supports.

The first open question asks whether predetermined scalar-query schedules on a known balanced affine support of codimension $k < q$ match the adaptive minimax bound $D_{2,2q-k} - 1$ for unrestricted signed real Clifford operators or pay a strictly larger probe count (at $k = q$ the bound is $D_{2,q}$). Classical binary matrix theory governs the cross-term coupling between column addresses and frequency slices. Resolving this question requires characterizing $\mathrm{GL}_m(\mathbb{F}_2)$ perturbations of quadratic phase forms under arbitrary linear support changes.

The second open question extends anchored two-block identification to fixed multi-seam skeletons $W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$ with arbitrary overlapping seam subsets $S_1$ and $S_2$. Chronological expansion creates four disjoint wire roles that partition the wire register into an intersection, two symmetric differences, and a passive complement. These four blocks determine the joint distribution of Bruhat double cosets inside the orthogonal symplectic group $\mathrm{O}^+(2q,\mathbb{F}_2)$ [[19](#ref-kimpark97), [22](#ref-nrs01), [15](#ref-ag04), [17](#ref-dd03)] and Weyl support codimensions, the minimax query complexity of recovering an interior gate $U_2$ under a known left stabilizer anchor, and exact right-anchored $(U_1,U_2)$ query optima in key regimes.

The third open question unifies deep tied-library word peeling with multi-seam Hadamard gauges. In untied multi-seam words, alternating controlled-$Z$ operators pass across single-wire Hadamard seams as controlled-NOT linear transformations [[11](#ref-yang16)], generating nonlocal equivalence classes outside the product of local single-seam stabilizer orbits. When an unknown gate library recurs across both sides of Hadamard seams without any known external anchor, algebraic coupling between adjacent seams either eliminates every local and nonlocal stabilizer degree of freedom or leaves structured survival subspaces characterized across canonical tied menus.

The analysis separates into three pillars over arbitrary wire counts $q \ge 1$ and Boolean orders $t \ge 1$, anchored in Boolean Reed–Muller interpolation [[21](#ref-ms77), [16](#ref-carlet21)]. First, Section [3](#sec-known-support) fixes a known balanced affine support and solves exact identification of scaled real Clifford operators modulo trivial equivalence (full recovery, including global sign) from scalar Weyl-chart queries. Second, Section [4](#sec-twoseam) fixes a two-seam skeleton and analyzes symplectic Bruhat strata, outer-anchored interior recovery, and right-anchored quotients modulo the left seam stabilizer. Third, Section [5](#sec-tied) fixes multi-seam word factorizations and determines untied nonlocal equivalence indices modulo local stabilizers alongside tied-library gauge collapse modulo equality of observed word operators. Our oracle returns one signed flat-Weyl coordinate per query and distinguishes global signs, whereas quantum Clifford-learning algorithms [[20](#ref-low09)] query an unknown unitary and its adjoint to recover the operator up to global phase, and distributed holographic memory models [[23](#ref-plate95), [18](#ref-kanerva09)] rely on approximate inner-product recovery.

---

<a id="sec-prelims"></a>

## 2. Preliminaries and flat Weyl coordinates

Let $V = \mathbb{F}_2^q$ and $N = 2^q$ for $q \ge 1$. Write $0_q$ for the zero vector, $e_r$ for the standard basis vector at wire $0 \le r < q$ (wires are zero-indexed throughout, whereas matrix row and column indices in canonical block decompositions use $1, \dots, m$), and $\oplus$ for addition in $V$ or $\mathbb{F}_2$. Define the inner product $\langle u, x\rangle_2 = \bigoplus_{r=0}^{q-1} u_r x_r$, the character $\chi_u(x) = (-1)^{\langle u,x\rangle_2}$, and the Hamming weight modulo two $|c|_2 = \langle c,c\rangle_2 \in \mathbb{F}_2$. Matrix entries are indexed by output row followed by input column. For $T \in \mathbb{R}^{N \times N}$, its unscaled flat Weyl chart [[11](#ref-yang16)] is

<a id="eq-weyl-def"></a>

$$
K_T(u,x) = \sum_{y \in V} \chi_u(y \oplus x)\, T_{y,x}, \qquad T_{y,x} = \frac{1}{N} \sum_{u \in V} \chi_u(y \oplus x)\, K_T(u,x), \tag{2.1}
$$

and the address chirp $\chi_u(x) K_{X_a Z_b}(u,x)$ connects this chart to the $r = 1$ multi-evidence carrier frame [[10](#ref-yang15), [7](#ref-yang10)] grounded in dual-rail negation geometry [[1](#ref-yang2)–[6](#ref-yang9), [8](#ref-yang11), [9](#ref-yang14)].

For $t \ge 0$ and $n \ge 0$, let $\mathrm{RM}(t,n)$ be the space of Boolean polynomials on $n$ variables of algebraic normal form (ANF) degree at most $t$, whose dimension is $D_{t,n} = \sum_{\ell=0}^{\min(t,n)} \binom{n}{\ell}$ with $D_{0,n} = 1$ and $D_{t,0} = 1$. For $t \ge 1$, define the signed phase-translation group

<a id="eq-gt-def"></a>

$$
G_t = \{ U_{a,P} : a \in V,\ P \in \mathrm{RM}(t,q) \}, \qquad (U_{a,P})_{z,x} = \mathbf{1}_{z = x \oplus a} (-1)^{P(x)}, \tag{2.2}
$$

so $G_1 = \{ \pm X_a Z_b : a, b \in V \}$ is the real signed Pauli group of order $2^{2q+1}$ and $G_2$ is the phase-translation subgroup of real Cliffords of order $2^{q + D_{2,q}}$. For any wire subset $S \subseteq \{0,\dots,q-1\}$ with complement $Z = \{0,\dots,q-1\} \setminus S$ and cardinality $\mu = |S|$, write $\widetilde H_S = \prod_{r \in S} (Z_{e_r} + X_{e_r}) = 2^{\mu/2} H_S$ for the unscaled partial Hadamard layer, where $H_S$ is unitary and symmetric ($H_S^2 = I_N$) and $H_\emptyset = I_N$.

Three structural facts from Companion Release 16 [[11](#ref-yang16)] support the subsequent analysis. First, right multiplication by $U_{a,P} \in G_t$ acts on Weyl coordinates by

<a id="eq-right-action"></a>

$$
K_{T U_{a,P}}(u,x) = (-1)^{P(x) \oplus \langle u, a\rangle_2} K_T(u, x \oplus a). \tag{2.3}
$$

Second, every Boolean function $P \in \mathrm{RM}(t,q)$ expands uniquely in algebraic normal form as $P(x) = \bigoplus_{|s| \le t} [x^s]P \cdot x^s$ with Möbius coefficients $[x^s]P = \bigoplus_{y \preceq s} P(y)$ (where $y \preceq s$ denotes coordinatewise support inclusion), so $P$ is uniquely determined across all $2^q$ inputs by its restriction to $\{x \in V : |x| \le t\}$. For a product word $w = (j_1,\dots,j_L)$ with gate-occurrence parities $\pi_j(w) \in \mathbb{F}_2$, the top homogeneous degree-$t$ layer satisfies $[x^s]P_w = \bigoplus_j \pi_j(w) [x^s]P_j$ for all $|s| = t$ (lower-degree layers acquire shift-induced cross terms, as in $(X_a Z_b)^2 = (-1)^{\langle a,b\rangle_2} I_N$). Third, the single-seam two-boundary stabilizer $\mathcal{H}_{\widetilde H_S} = G_t \cap H_S G_t H_S$ has exact cardinality $2^{q + \mu + D_{t,q-\mu}}$ and consists of all operators

<a id="eq-seam-stab"></a>

$$
V = X_{(c_S, 0_Z)} Z_{(b_S, 0_Z)} U_{(0_S, c_Z), R_Z} = U_{(c_S, c_Z), \langle b_S, y_S\rangle_2 \oplus R_Z(y_Z)}, \tag{2.4}
$$

with $b_S, c_S \in \mathbb{F}_2^\mu$, $c_Z \in \mathbb{F}_2^{q-\mu}$, and $R_Z \in \mathrm{RM}(t, q-\mu)$.

Recall the symplectic representation $\Phi : \mathrm{Cl}_q(\mathbb{R}) \to \mathrm{O}^+(2q,\mathbb{F}_2) \le \mathrm{Sp}_{2q}(\mathbb{F}_2)$ [[22](#ref-nrs01), [17](#ref-dd03), [11](#ref-yang16)], extended to scaled real Cliffords ($W^\top W = 2^h I_N$) by $\Phi(W) := \Phi(2^{-h/2} W)$, defined via $C X_a Z_b C^{-1} = \pm X_{\alpha_C a \oplus \beta_C b} Z_{\gamma_C a \oplus \delta_C b}$ and written in $q \times q$ blocks as $\Phi(C) = \begin{pmatrix} \alpha_C & \beta_C \\ \gamma_C & \delta_C \end{pmatrix}$ acting on $\binom{a}{b}$ and preserving the split quadratic form $Q_{\mathrm{std}}(a,b) = \langle a,b\rangle_2$, which follows directly from $(X_a Z_b)^2 = (-1)^{\langle a,b\rangle_2} I_N$. Write $\mathrm{SO}^+(2q,\mathbb{F}_2) \trianglelefteq \mathrm{O}^+(2q,\mathbb{F}_2)$ for the index-two Dickson-invariant kernel. Let $\mathrm{Alt}_q(\mathbb{F}_2)$ be the $\binom{q}{2}$-dimensional space of symmetric $q \times q$ matrices over $\mathbb{F}_2$ with zero diagonal. The image of $G_2$ is the unipotent subgroup $N_- = \Phi(G_2) = \left\{ \begin{pmatrix} I_q & 0 \\ M & I_q \end{pmatrix} : M \in \mathrm{Alt}_q(\mathbb{F}_2) \right\}$ inside the stabilizer subgroup $P_Z \le \mathrm{SO}^+(2q,\mathbb{F}_2) < \mathrm{O}^+(2q,\mathbb{F}_2)$ (with equality $P_Z = \mathrm{SO}^+(2,\mathbb{F}_2)$ at $q = 1$) given by

<a id="eq-parabolic"></a>

$$
P_Z = \left\{ \begin{pmatrix} L & 0 \\ M L & L^{-\top} \end{pmatrix} : L \in \mathrm{GL}_q(\mathbb{F}_2),\ M \in \mathrm{Alt}_q(\mathbb{F}_2) \right\} \tag{2.5}
$$

stabilizing $\{0_q\} \times V$, while $\Phi(H_S) = \begin{pmatrix} \bar D_S & D_S \\ D_S & \bar D_S \end{pmatrix}$ for $D_S = \mathrm{diag}(\mathbf{1}_{r \in S})$ and $\bar D_S = I_q \oplus D_S$.

---

<a id="sec-known-support"></a>

## 3. Known-support real-Clifford minimax trichotomy

Fix $q \ge 1$, codimension $0 \le k \le q$, and free-support rank $m = q - k$. Let $\mathcal{S} = \{(u,x) \in V \times V : M u \oplus N x = b\}$ be a balanced affine support of codimension $k$, meaning $M, N \in \mathbb{F}_2^{k \times q}$, $b \in \mathbb{F}_2^k$, and $\mathrm{rank}(M) = \mathrm{rank}(N) = k$. For fixed $h \ge 0$, let $\mathcal{C}_{\mathrm{real}}(q, h, \mathcal{S})$ denote the class of all scaled orthogonal real matrices $W \in \mathbb{R}^{N \times N}$ satisfying $W^\top W = 2^h I_N$ whose Weyl chart takes the quadratic form

<a id="eq-known-supp-form"></a>

$$
K_W(u,x) = 2^{(h+k)/2} (-1)^{S(u,x)} \mathbf{1}_{(u,x) \in \mathcal{S}}, \qquad S \in \mathrm{RM}(2, 2q). \tag{3.1}
$$

<a id="sec-canon-supp"></a>

### 3.1. Canonical support reduction and orthogonality

<a id="lem-canon-supp"></a>

**Lemma 3.1 (Canonical support coordinates and orthogonality criterion).** *Choose invertible coordinate matrices $A_L, A_R \in \mathrm{GL}_q(\mathbb{F}_2)$ satisfying $M A_L^{-1} = [I_k \mid 0]$ and $N A_R^{-1} = [I_k \mid 0]$, together with $u_0 \in V$ satisfying $M u_0 = b$. Put $\tilde u = (\tilde u_1, \tilde u_2) = A_L(u \oplus u_0)$ and $\tilde x = (\tilde x_1, \tilde x_2) = A_R x$, with $\tilde u_1, \tilde x_1 \in \mathbb{F}_2^k$ and $\tilde u_2, \tilde x_2 \in \mathbb{F}_2^m$. Write $L = A_L^{-\top} A_R^{-1} = \begin{pmatrix} L_{11} & L_{12} \\ L_{21} & L_{22} \end{pmatrix}$ in $(k,m)$ blocks.*

(i) *One has $\mathcal{S} = \{(u,x) : \tilde u_1 = \tilde x_1\}$, and restriction to $\mathcal{S}$ maps $\mathrm{RM}(2,2q)$ surjectively onto $\mathrm{RM}(2, 2q-k)$ in coordinates $(\tilde x_1, \tilde x_2, \tilde u_2) \in \mathbb{F}_2^{k+2m}$ via*

<a id="eq-canon-s"></a>

$$
\left. S(u,x) \right|_{\mathcal{S}} = f(\tilde x_1, \tilde x_2) \oplus g(\tilde u_2) \oplus \tilde x_1^\top A \tilde u_2 \oplus \tilde x_2^\top C_S \tilde u_2, \tag{3.2}
$$

*where $f \in \mathrm{RM}(2,q)$, $g \in \mathrm{RM}(2,m)$ with $g(0_m) = 0$, $A \in \mathbb{F}_2^{k \times m}$, and $C_S \in \mathbb{F}_2^{m \times m}$ are independent parameters.*

(ii) *Setting $C := C_S \oplus L_{22}^\top \in \mathbb{F}_2^{m \times m}$, a chart [(3.1)](#eq-known-supp-form) defines a real matrix $W$ satisfying $W^\top W = 2^h I_N$ if and only if $C \in \mathrm{GL}_m(\mathbb{F}_2)$ (vacuously satisfied when $m = 0$).*

*Proof.* For (i), substituting $u = A_L^{-1} \tilde u \oplus u_0$ and $x = A_R^{-1} \tilde x$ gives $M u \oplus N x = M A_L^{-1} \tilde u \oplus M u_0 \oplus N A_R^{-1} \tilde x = \tilde u_1 \oplus b \oplus \tilde x_1$, so $M u \oplus N x = b$ holds if and only if $\tilde u_1 = \tilde x_1$. Since $(\tilde u_1, \tilde x_1, \tilde x_2, \tilde u_2) \mapsto (A_L^{-1} \tilde u \oplus u_0, A_R^{-1} \tilde x)$ is an invertible affine transformation on $\mathbb{F}_2^{2q}$, the space $\mathrm{RM}(2, 2q)$ in $(u,x)$ equals $\mathrm{RM}(2, 2q)$ in $(\tilde u_1, \tilde x_1, \tilde x_2, \tilde u_2)$. On $\tilde u_1 = \tilde x_1$, every degree-at-most-two polynomial restricts uniquely to [(3.2)](#eq-canon-s), and conversely any tuple $(f, g, A, C_S)$ extends to $\mathbb{F}_2^{2q}$ without dependence on $\tilde u_1$. The parameter count agrees with $D_{2,q} + (D_{2,m} - 1) + km + m^2 = D_{2, q+m} = D_{2, 2q-k}$ because $q = k + m$.

For (ii), Fourier inversion [(2.1)](#eq-weyl-def) and character orthogonality express the Gram matrix entries as

$$
(W^\top W)_{x,x'} = \frac{1}{N^2} \sum_{u,u' \in V} K_W(u,x) K_W(u',x') \sum_{y \in V} \chi_{u \oplus u'}(y) \chi_u(x) \chi_{u'}(x') = \frac{1}{N} \sum_{u \in V} \chi_u(x \oplus x') K_W(u,x) K_W(u,x').
$$

At $x = x'$, precisely $2^m$ vectors $u$ satisfy $\tilde u_1 = \tilde x_1$, each contributing $2^{h+k}$, so $(W^\top W)_{x,x} = 2^{-q} 2^m 2^{h+k} = 2^h$. If $\tilde x_1 \ne \tilde x'_1$, no $u$ satisfies both support equations, giving $(W^\top W)_{x,x'} = 0$. If $\tilde x_1 = \tilde x'_1$ and $\tilde x_2 \ne \tilde x'_2$, set $\delta = \tilde x_2 \oplus \tilde x'_2 \in \mathbb{F}_2^m \setminus \{0_m\}$. For $u = A_L^{-1}(\tilde x_1, \tilde u_2) \oplus u_0$ and $x \oplus x' = A_R^{-1}(0_k, \delta)$,

$$
\langle u, x \oplus x'\rangle_2 = \bigl(A_L^{-1}(\tilde x_1, \tilde u_2) \oplus u_0\bigr)^\top A_R^{-1}(0_k, \delta) = c_0(\tilde x_1, \delta) \oplus \tilde u_2^\top L_{22} \delta,
$$

with $c_0(\tilde x_1, \delta)$ independent of $\tilde u_2$. Meanwhile, $S(u,x) \oplus S(u,x') = f(\tilde x_1, \tilde x_2) \oplus f(\tilde x_1, \tilde x'_2) \oplus \delta^\top C_S \tilde u_2$. Since $\tilde u_2^\top L_{22} \delta = \delta^\top L_{22}^\top \tilde u_2$, we obtain

$$
(W^\top W)_{x,x'} = \pm 2^h \cdot 2^{-m} \sum_{\tilde u_2 \in \mathbb{F}_2^m} (-1)^{\delta^\top (C_S \oplus L_{22}^\top) \tilde u_2}.
$$

By character orthogonality, this sum vanishes for every nonzero $\delta \in \mathbb{F}_2^m$ if and only if $(C_S \oplus L_{22}^\top)^\top \delta \ne 0_m$ for all $\delta \ne 0_m$, which is equivalent to $C = C_S \oplus L_{22}^\top \in \mathrm{GL}_m(\mathbb{F}_2)$. Conversely, Fourier inversion recovers $W$ uniquely from any such chart. $\blacksquare$

*Remark (Real Clifford characterization of $\mathcal{C}_{\mathrm{real}}(q, h, \mathcal{S})$).* The chart family [(3.1)](#eq-known-supp-form) coincides with scaled real Clifford operators on $\mathcal{S}$. Setting $T = 2^{-h/2} H^{\otimes q} W$, its entries on $\mathcal{S}$ are $T_{u,x} = 2^{-m/2}(-1)^{S(u,x) \oplus \langle u,x\rangle_2}$. Since $\tilde u_1 = \tilde x_1$ on $\mathcal{S}$, expanding $\langle u,x\rangle_2 = u_0^\top A_R^{-1} \tilde x \oplus \tilde u^\top L \tilde x$ absorbs $\tilde x_1^\top (A \oplus L_{21}^\top) \tilde u_2 = \tilde u_1^\top (A \oplus L_{21}^\top) \tilde u_2$ into a quadratic output phase in $\tilde u$, leaving an input phase in $\tilde x$, an output phase in $\tilde u$, and the bilinear Walsh term $\tilde x_2^\top C \tilde u_2$. Thus $T$ factors into invertible affine permutations, quadratic diagonal phases, and a partial Hadamard transform on the last $m$ wires preceded by $\tilde x_2 \mapsto C^\top \tilde x_2$. Each factor normalizes the real Pauli group $G_1$, so $2^{-h/2} W \in \mathrm{Cl}_q(\mathbb{R})$. Conversely, if $2^{-h/2} W \in \mathrm{Cl}_q(\mathbb{R})$, then $T = 2^{-h/2} H^{\otimes q} W$ has a balanced affine support $\mathcal{S}$ (Theorem [4.3](#thm-bruhat)(iii)). Conjugating $Z_b$ by $T$ shifts rows across each output slice at fixed input, while conjugating $X_d$ yields a signed Pauli translating the output as the input shifts by $d$. Because the $Z$-conjugates generate the full vertical slice $\mathrm{im}(\delta_W)$ at fixed input while the $X$-conjugates project surjectively onto all input translations $d \in V$, these operations span every direction of $\mathcal{S}$ while shifting the sign exponent by an affine function of $(u,x)$, fixing the uniform entry modulus $2^{-m/2}$ by unitarity and ensuring every first difference of the sign exponent on $\mathcal{S}$ is affine. Its ANF degree on $\mathcal{S}$ is at most two, and adding the quadratic chirp $\langle u,x\rangle_2$ places $W$ inside $\mathcal{C}_{\mathrm{real}}(q, h, \mathcal{S})$.

<a id="sec-sumset-trichotomy"></a>

### 3.2. Constructive invertible sumset and minimax trichotomy

Existence of an invertible two-summand decomposition over any division ring (excluding $m = 1$ over $\mathbb{F}_2$) is a classical result of Wolfson [[24](#ref-wolfson53)] and Zelinsky [[25](#ref-zelinsky54)]. Lemma [3.2](#lem-gl-sumset) supplies an explicit constructive $\mathbb{F}_2$ Gaussian block decomposition, mechanized in core Lean 4 (Section [7.1](#sec-kernel)), that drives the predetermined difference-set lower bound of Theorem [3.3](#thm-trichotomy).

<a id="lem-gl-sumset"></a>

**Lemma 3.2 (Constructive invertible matrix sumset).** *For every integer $m \ge 2$ and every matrix $M \in \mathrm{Mat}_m(\mathbb{F}_2)$, there exist invertible matrices $C_1, C_2 \in \mathrm{GL}_m(\mathbb{F}_2)$ satisfying $M = C_1 \oplus C_2$.*

*Proof.* Let $r = \mathrm{rank}(M) \in \{0, 1, \dots, m\}$. Constructive Gaussian elimination over $\mathbb{F}_2$ produces $L, R \in \mathrm{GL}_m(\mathbb{F}_2)$ such that $L M R = \Delta_{m,r} := \mathrm{diag}(I_r, 0_{m-r})$. If $A_1, A_2 \in \mathrm{GL}_m(\mathbb{F}_2)$ satisfy $A_1 \oplus A_2 = \Delta_{m,r}$, then $C_1 = L^{-1} A_1 R^{-1}$ and $C_2 = L^{-1} A_2 R^{-1}$ lie in $\mathrm{GL}_m(\mathbb{F}_2)$ and satisfy $C_1 \oplus C_2 = M$.

To decompose $\Delta_{m,r}$ for all $m \ge 2$ and $0 \le r \le m$, define four atomic invertible matrix pairs over $\mathbb{F}_2$:

$$
\begin{aligned}
Z_1 &= (1),\quad Z_2 = (1), & Z_1 \oplus Z_2 &= (0), \\
D_1 &= \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix},\quad D_2 = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}, & D_1 \oplus D_2 &= \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \\
B_1 &= \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix},\quad B_2 = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}, & B_1 \oplus B_2 &= I_2, \\
T_1 &= \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix},\quad T_2 = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 1 & 1 & 1 \end{pmatrix}, & T_1 \oplus T_2 &= I_3.
\end{aligned}
$$

Each matrix in $\{Z_i, D_i, B_i, T_i\}$ is invertible over $\mathbb{F}_2$ (adding row 1 to row 3 of $T_2$ yields an upper-triangular unit diagonal). For $r = 0$, form block-diagonal matrices from $m$ copies of $(Z_1, Z_2)$. For $r = 1$ (forcing $m \ge 2$), use one copy of $(D_1, D_2)$ and $m - 2$ copies of $(Z_1, Z_2)$. For even $r = 2s \ge 2$, use $s$ copies of $(B_1, B_2)$ and $m - r$ copies of $(Z_1, Z_2)$. For odd $r = 2s + 3 \ge 3$, use $s$ copies of $(B_1, B_2)$, one copy of $(T_1, T_2)$, and $m - r$ copies of $(Z_1, Z_2)$. In all cases $A_1, A_2 \in \mathrm{GL}_m(\mathbb{F}_2)$ and $A_1 \oplus A_2 = \Delta_{m,r}$. $\blacksquare$

<a id="thm-trichotomy"></a>

**Theorem 3.3 (Complete minimax trichotomy for known-support real Cliffords).** *Fix $q \ge 1$, $0 \le k \le q$, $m = q - k$, $h \ge 0$, and a balanced affine support $\mathcal{S}$ of codimension $k$. Over $\mathcal{C}_{\mathrm{real}}(q, h, \mathcal{S})$, the minimax adaptive and predetermined scalar-query complexities satisfy:*

(i) *If $k = q$ ($m = 0$), then $Q_{\mathrm{nonadapt}}^*(q, q) = Q_{\mathrm{adapt}}^*(q, q) = D_{2,q}$.*  
(ii) *If $k = q - 1$ ($m = 1$), then $Q_{\mathrm{nonadapt}}^*(q, q-1) = Q_{\mathrm{adapt}}^*(q, q-1) = D_{2,q+1} - 1$.*  
(iii) *If $0 \le k \le q - 2$ (requiring $q \ge 2$ and $m \ge 2$), then*

<a id="eq-trichotomy-gap"></a>

$$
Q_{\mathrm{nonadapt}}^*(q, k) = D_{2, 2q-k} = Q_{\mathrm{adapt}}^*(q, k) + 1. \tag{3.3}
$$

*Proof.* Queries outside $\mathcal{S}$ return $0$ identically across $\mathcal{C}_{\mathrm{real}}(q, h, \mathcal{S})$, whereas each query $(u,x) \in \mathcal{S}$ returns $2^{(h+k)/2}(-1)^{S(u,x)}$. Passing to canonical coordinates $z = (\tilde x_1, \tilde x_2, \tilde u_2) \in \mathbb{F}_2^{q+m}$ via Lemma [3.1](#lem-canon-supp) and subtracting the known offset $\tilde x_2^\top L_{22}^\top \tilde u_2$, each query $(u,x) \in \mathcal{S}$ evaluates the linear bit $\langle \mathrm{ev}_2(z), \theta\rangle_2$, where $\theta = (f, g, A, C) \in \mathbb{F}_2^{D_{2,2q-k}-m^2} \times \mathrm{GL}_m(\mathbb{F}_2)$ and $\mathrm{ev}_2(z) \in \mathbb{F}_2^{D_{2,2q-k}}$ is the vector of monomial evaluations $z^S$ for $|S| \le 2$.

For (i), $k = q$ gives $m = 0$, so $C$ is empty and $\theta = f \in \mathbb{F}_2^{D_{2,q}}$ is arbitrary. Querying the $D_{2,q}$ points $\tilde x_1 \in \mathbb{F}_2^q$ with $|\tilde x_1| \le 2$ recovers $f$ by Boolean Möbius inversion [[11](#ref-yang16)], while binary decision-tree counting gives $2^Q \ge |\mathcal{C}_{\mathrm{real}}| = 2^{D_{2,q}}$, hence $Q \ge D_{2,q}$.

For (ii), $m = 1$ implies $\mathrm{GL}_1(\mathbb{F}_2) = \{I_1\}$, so Lemma [3.1](#lem-canon-supp)(ii) fixes $C = (1)$ identically. The remaining parameter vector $\theta_0 = (f, g, A) \in \mathbb{F}_2^{D_{2,q+1}-1}$ ranges freely over all $2^{D_{2,q+1}-1}$ possibilities, forcing $Q_{\mathrm{adapt}}^* \ge D_{2,q+1} - 1$. Conversely, fixing the $D_{2,q+1} - 1 = D_{2,q} + q$ predetermined points $(\tilde x_1, \tilde x_2, 0)$ with $|(\tilde x_1, \tilde x_2)| \le 2$ ($D_{2,q}$ probes, recovering $f$), $(0_{q-1}, 0, 1)$ (recovering $g(1)$), and $(e_i, 0, 1)$ for $0 \le i < q - 1$ ($q - 1$ probes, recovering $A$) reconstructs $\theta_0$.

For (iii), assume $m \ge 2$ and write $D = D_{2,2q-k}$. By Lemma [3.1](#lem-canon-supp), the parameter space has cardinality $|\mathcal{C}_{\mathrm{real}}(q,h,\mathcal{S})| = 2^{D - m^2}|\mathrm{GL}_m(\mathbb{F}_2)| = 2^D \prod_{j=1}^m (1 - 2^{-j})$. Because $\prod_{j=2}^m (1 - 2^{-j}) \ge 1 - \sum_{j=2}^m 2^{-j} > 1/2$, we obtain $|\mathcal{C}_{\mathrm{real}}(q,h,\mathcal{S})| > 2^D \cdot \frac{1}{2} \cdot \frac{1}{2} = 2^{D-2}$. Each query on $\mathcal{S}$ returns one of two signs $\pm 2^{(h+k)/2}$, so any adaptive binary decision tree requires depth $Q_{\mathrm{adapt}}^*(q, k) \ge D - 1$, recovering the bound of [[11](#ref-yang16)] directly. For the general adaptive upper bound over arbitrary $\mathcal{S}$, query $f$ on $(\tilde x_1, \tilde x_2, 0_m)$ with $|(\tilde x_1, \tilde x_2)| \le 2$, $g$ on $(0_k, 0_m, \tilde u_2)$ with $1 \le |\tilde u_2| \le 2$, $A$ on weight-two mixed points $(e_i, 0_m, e_c)$ ($1 \le i \le k$, $1 \le c \le m$), and rows $1, \dots, m - 1$ of $C = C_S \oplus L_{22}^\top$ on $(0_k, e_r, e_c)$ ($1 \le r < m$, $1 \le c \le m$, subtracting the recovered values of $f, g$ and the known $(L_{22}^\top)_{r,c}$), spending $D_{2,q} + (D_{2,m}-1) + km + m(m-1) = D_{2,2q-k} - m$ predetermined probes. Since the first $m - 1$ rows of $C \in \mathrm{GL}_m(\mathbb{F}_2)$ are linearly independent, they determine a unique nonzero vector $\nu \in \mathbb{F}_2^m$ orthogonal to rows $1, \dots, m - 1$. Choose any index $j^*$ with $\nu_{j^*} = 1$. Invertibility of $C$ holds if and only if $\bigoplus_{j=1}^m C_{m,j} \nu_j = 1$, so querying $C_{m,j}$ for the $m - 1$ columns $j \ne j^*$ determines $C_{m,j^*} = 1 \oplus \bigoplus_{j \ne j^*} C_{m,j} \nu_j$ and recovers $C_S$ in $D_{2,2q-k} - 1$ adaptive probes.

For predetermined schedules, unique identification requires separating every nonzero parameter difference $\theta \oplus \theta'$. Querying all $D_{2,2q-k}$ points $z \in \mathbb{F}_2^{q+m}$ of weight at most $2$ recovers the entire polynomial in $\mathrm{RM}(2, 2q-k)$, giving $Q_{\mathrm{nonadapt}}^*(q, k) \le D_{2,2q-k}$. Conversely, let $\mathcal{Q} \subset \mathcal{S}$ be any predetermined set of $Q < D_{2,2q-k}$ queries, and let $H \in \mathbb{F}_2^{Q \times D_{2,2q-k}}$ be the matrix with rows $\mathrm{ev}_2(z)$ for $z \in \mathcal{Q}$. Because $Q < D_{2,2q-k}$, there exists a nonzero vector $\Delta\theta = (\Delta f, \Delta g, \Delta A, \Delta C) \in \ker(H)$. If $\Delta C = 0$, put $\theta = (0, 0, 0, I_m)$ and $\theta' = (\Delta f, \Delta g, \Delta A, I_m)$. If $\Delta C \ne 0$, Lemma [3.2](#lem-gl-sumset) produces $C_1, C_2 \in \mathrm{GL}_m(\mathbb{F}_2)$ with $C_1 \oplus C_2 = \Delta C$, and setting $\theta = (0, 0, 0, C_1)$ and $\theta' = (\Delta f, \Delta g, \Delta A, C_2)$ yields two valid distinct parameters satisfying $\theta \oplus \theta' = \Delta\theta \in \ker(H)$. In both cases $H\theta = H\theta'$, so all charts for $\theta$ and $\theta'$ coincide identically on $\mathcal{Q}$. $\blacksquare$

---

<a id="sec-twoseam"></a>

## 4. Fixed two-seam skeletons, Bruhat strata, and interior complexity

Consider a two-seam skeleton on $q \ge 1$ wires of the form

<a id="eq-twoseam-skel"></a>

$$
W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3, \qquad U_1, U_2, U_3 \in G_t \quad (t \ge 1), \tag{4.1}
$$

with known seam wire subsets $S_1, S_2 \subseteq \{0, \dots, q-1\}$. Partition $\{0, \dots, q-1\}$ chronologically into four disjoint subsets:

<a id="eq-wire-part"></a>

$$
I = S_1 \cap S_2\ (\nu = |I|), \quad A = S_1 \setminus S_2\ (\alpha = |A|), \quad B = S_2 \setminus S_1\ (\beta = |B|), \quad Z = (S_1 \cup S_2)^c\ (\zeta = |Z|). \tag{4.2}
$$

Write $\mu_1 = |S_1| = \nu + \alpha$, $\mu_2 = |S_2| = \nu + \beta$, $\mu_\cup = |S_1 \cup S_2| = \nu + \alpha + \beta = q - \zeta$, and $h = \mu_1 + \mu_2 = 2\nu + \alpha + \beta$.

<a id="sec-prop-chart"></a>

### 4.1. Exact two-seam chart expansion

<a id="prop-twoseam-chart"></a>

**Proposition 4.1 (Two-seam Weyl chart expansion).** *Assume first that $U_3 = I_N$. For arbitrary known $U_3 = U_{a_3, P_3} \in G_t$, the right-action identity [(2.3)](#eq-right-action) evaluates $K_W(u,x) = (-1)^{P_3(x) \oplus \langle u, a_3\rangle_2} K_{W_0}(u, x \oplus a_3)$, where $W_0 = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2}$.*

(i) *For arbitrary $U_1 = U_{a_1, P_1}$ and $U_2 = U_{a_2, P_2}$, in coordinates $(I, A, B, Z)$,*

<a id="eq-prop-gen"></a>

$$
K_W(u,x) = (-1)^{\chi_0(u,x)} \sum_{y_I, z_I \in \mathbb{F}_2^\nu} \sum_{y_B \in \mathbb{F}_2^\beta} \sum_{z_A \in \mathbb{F}_2^\alpha} (-1)^{\mathcal{E}_{\mathrm{phase}}(u, x; y_I, z_I, y_B, z_A)}, \tag{4.3}
$$

*where $\chi_0(u,x) = \langle u, a_1\rangle_2 \oplus \langle u_B, a_{2,B}\rangle_2 \oplus \langle u_Z, a_{2,Z}\rangle_2 \oplus \langle u_I, x_I\rangle_2 \oplus \langle u_A, x_A\rangle_2 \oplus \langle u_B, x_B\rangle_2$ and*

$$
\begin{aligned}
\mathcal{E}_{\mathrm{phase}} &= P_2(y_I, x_A, y_B, x_Z) \oplus P_1(z_I, z_A, y_B \oplus a_{2,B}, x_Z \oplus a_{2,Z}) \\
&\quad \oplus \langle y_I, x_I \oplus z_I\rangle_2 \oplus \langle z_I, u_I \oplus a_{2,I}\rangle_2 \oplus \langle y_B, x_B \oplus u_B\rangle_2 \oplus \langle z_A, x_A \oplus a_{2,A} \oplus u_A\rangle_2.
\end{aligned}
$$

(ii) *When $U_1 = I_N$, summing over $z_A$ and $z_I$ reduces [(4.3)](#eq-prop-gen) for any Boolean map $P_2 : V \to \mathbb{F}_2$ to*

<a id="eq-prop-u1id"></a>

$$
K_{\widetilde H_{S_1} U_2 \widetilde H_{S_2}}(u,x) = 2^{\nu + \alpha} \mathbf{1}_{u_A \oplus x_A = a_{2,A}} (-1)^{\langle a_{2,I}, x_I\rangle_2 \oplus \langle a_{2,B}, u_B\rangle_2 \oplus \langle a_{2,Z}, u_Z\rangle_2 \oplus \langle u_A, x_A\rangle_2 \oplus \langle u_B, x_B\rangle_2} \sum_{y_B \in \mathbb{F}_2^\beta} (-1)^{P_2(u_I \oplus a_{2,I}, x_A, y_B, x_Z) \oplus \langle u_B \oplus x_B, y_B\rangle_2}. \tag{4.4}
$$

*Proof.* For (i), $\widetilde H_{S_2}$ maps $|x\rangle = |x_I, x_A, x_B, x_Z\rangle$ to $\sum_{y_I, y_B} (-1)^{\langle x_I, y_I\rangle_2 \oplus \langle x_B, y_B\rangle_2} |y_I, x_A, y_B, x_Z\rangle$. Applying $U_2$ adds phase $P_2(y_I, x_A, y_B, x_Z)$ and shifts to $|y_I \oplus a_{2,I}, x_A \oplus a_{2,A}, y_B \oplus a_{2,B}, x_Z \oplus a_{2,Z}\rangle$. Next, $\widetilde H_{S_1}$ sums over $(z_I, z_A)$ with phase $\langle z_I, y_I \oplus a_{2,I}\rangle_2 \oplus \langle z_A, x_A \oplus a_{2,A}\rangle_2$, and $U_1$ adds $P_1(z_I, z_A, y_B \oplus a_{2,B}, x_Z \oplus a_{2,Z})$ and shifts the output wire vector by $a_1$ to $w = (z_I \oplus a_{1,I}, z_A \oplus a_{1,A}, y_B \oplus a_{1,B} \oplus a_{2,B}, x_Z \oplus a_{1,Z} \oplus a_{2,Z})$. Inserting $W_{w,x}$ into [(2.1)](#eq-weyl-def) yields $(-1)^{\chi_0 \oplus \mathcal{E}_{\mathrm{phase}}}$.

For (ii), setting $a_1 = 0_q$ and $P_1 = 0$ leaves $z_A$ strictly linear in $\langle z_A, x_A \oplus a_{2,A} \oplus u_A\rangle_2$ and $z_I$ strictly linear in $\langle z_I, y_I \oplus u_I \oplus a_{2,I}\rangle_2$. Character orthogonality produces $2^\alpha \mathbf{1}_{u_A \oplus x_A = a_{2,A}}$ and $2^\nu \mathbf{1}_{y_I = u_I \oplus a_{2,I}}$, canceling $\langle u_I, x_I\rangle_2$ between $\langle y_I, x_I\rangle_2$ and $\chi_0(u,x)$. $\blacksquare$

<a id="rem-pauli-left"></a>

**Remark 4.2 (Pauli left action and non-affine coupling).** Left multiplication by a Pauli gate $(-1)^{\ell_0} X_{a_1} Z_{b_1} \in G_1$ obeys

$$
K_{(-1)^{\ell_0} X_{a_1} Z_{b_1} T}(u,x) = (-1)^{\ell_0 \oplus \langle u, a_1\rangle_2 \oplus \langle b_1, x\rangle_2} K_T(u \oplus b_1, x),
$$

because $((-1)^{\ell_0} X_{a_1} Z_{b_1} T)_{w,x} = (-1)^{\ell_0 \oplus \langle b_1, w \oplus a_1\rangle_2} T_{w \oplus a_1, x}$, whereas reversing the factors via $Z_{b_1} X_{a_1} = (-1)^{\langle a_1, b_1\rangle_2} X_{a_1} Z_{b_1}$ replaces $\langle u, a_1\rangle_2$ by $\langle u \oplus b_1, a_1\rangle_2$. Consequently any known $U_1 \in G_1$ reduces to $I_N$ via output relabeling. Conversely, a known quadratic gate $U_1 \in G_2 \setminus G_1$ can couple dynamically with $M_2$ so that even the chart modulus $|K_W|$ depends on $U_2$ (whereas for $S_1 = S_2 = \{r\}$, Theorem [4.5](#thm-right-anchored)(iii) keeps $|K_W| \equiv 2$ for every $U_1, U_2 \in G_2$). At $q = 2$ with $S_1 = S_2 = \{0,1\}$, $U_1 = \mathrm{CZ}_{0,1}$, and $U_3 = I_4$, taking $U_2 = I_4$ gives $|K_W(u,x)| = 4$ everywhere because $\widetilde H_{\{0,1\}}^2 = 4 I_4$, whereas taking $U_2 = \mathrm{CZ}_{0,1}$ gives $|K_W(u,x)| \in \{0, 8\}$.

<a id="sec-bruhat"></a>

### 4.2. Symplectic Bruhat cells and Weyl support codimension at $t = 2$

<a id="thm-bruhat"></a>

**Theorem 4.3 (Symplectic Bruhat strata, codimensions, and full-seam image).** *Let $W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$ with $U_1, U_2, U_3 \in G_2$ having quadratic polarization matrices $M_1, M_2, M_3 \in \mathrm{Alt}_q(\mathbb{F}_2)$.*

(i) *The double cosets $P_Z \backslash \mathrm{O}^+(2q, \mathbb{F}_2) / P_Z$ [[19](#ref-kimpark97)] are in bijection with $r \in \{0, 1, \dots, q\}$ via $g = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix} \mapsto \mathrm{rank}(\beta)$, represented by $H_{\{0,\dots,r-1\}}$ with exact sizes*

<a id="eq-bruhat-size"></a>

$$
\bigl| P_Z H_{\{0,\dots,r-1\}} P_Z \bigr| = \begin{bmatrix} q \\ r \end{bmatrix}_2 \cdot |\mathrm{GL}_q(\mathbb{F}_2)| \cdot 2^{\binom{q}{2} + \binom{r}{2}}, \qquad \sum_{r=0}^q \bigl| P_Z H_{\{0,\dots,r-1\}} P_Z \bigr| = |\mathrm{O}^+(2q,\mathbb{F}_2)|. \tag{4.5}
$$

(ii) *In blocks $(I, A, B, Z)$, $\Phi(\widetilde H_{S_1} U_2 \widetilde H_{S_2}) = \begin{pmatrix} A_0 & B_0 \\ C_0 & E_0 \end{pmatrix}$ has $\beta_W = B_0$ independent of $(M_1, M_3)$, where $B_0$ vanishes on $Z$-rows and $Z$-columns and on $(I, A, B)$ equals*

<a id="eq-b0-block"></a>

$$
B_0\big|_{IAB} = \begin{pmatrix} M^{(2)}_{II} & 0 & M^{(2)}_{IB} \\ M^{(2)}_{AI} & I_A & M^{(2)}_{AB} \\ 0 & 0 & I_B \end{pmatrix}. \tag{4.6}
$$

*Thus $\mathrm{rank}(\beta_W) = \alpha + \beta + \mathrm{rank}(M^{(2)}_{II})$, and the realizable Bruhat cells $P_Z \Phi(W) P_Z$ over $(U_1, U_2, U_3) \in G_2^3$ (or over $U_2 \in G_2$ alone) are precisely those with $r \in [\alpha + \beta, \nu + \alpha + \beta] \cap (\alpha + \beta + 2\mathbb{Z})$.*

(iii) *For any scaled real Clifford operator $W$ ($W^\top W = 2^h I_N$), the Weyl support codimension satisfies $k = q - \mathrm{rank}(\delta_W)$. For $W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$, $\delta_W = M_1 B_0 \oplus E_0$ restricts to $(0, I_Z)^\top$ on $Z$-columns and factors on $(I, A, B)$ via the invertible block matrix $R = \begin{pmatrix} I_I & 0 & 0 \\ M^{(2)}_{AI} & I_A & M^{(2)}_{AB} \\ 0 & 0 & I_B \end{pmatrix}$ as*

<a id="eq-delta-block"></a>

$$
\tilde\delta_W R = \begin{pmatrix} I_I \oplus M^{(1)}_{II} M^{(2)}_{II} & M^{(1)}_{IA} & M^{(1)}_{II} M^{(2)}_{IB} \oplus M^{(1)}_{IB} \\ M^{(1)}_{AI} M^{(2)}_{II} & M^{(1)}_{AA} & M^{(1)}_{AI} M^{(2)}_{IB} \oplus M^{(1)}_{AB} \\ M^{(1)}_{BI} M^{(2)}_{II} \oplus M^{(2)}_{BI} & M^{(1)}_{BA} & M^{(1)}_{BI} M^{(2)}_{IB} \oplus M^{(1)}_{BB} \oplus M^{(2)}_{BB} \end{pmatrix}, \qquad k = \mu_\cup - \mathrm{rank}(\tilde\delta_W R). \tag{4.7}
$$

*As $(U_1, U_2, U_3)$ varies over $G_2^3$ (or $(U_1, U_2) \in G_2^2$), $k$ realizes precisely $[0, \mu_\cup] \cap (\alpha + \beta + 2\mathbb{Z})$, reducing to $k = \alpha + \beta - \mathrm{rank}(M^{(2)}_{BB}) \in [\alpha, \alpha + \beta] \cap (\alpha + \beta + 2\mathbb{Z})$ when $M_1 = 0$. For every fixed middle polarization $M_2 \in \mathrm{Alt}_q(\mathbb{F}_2)$ with Bruhat rank $r = \mathrm{rank}(B_0)$, the attainable support codimensions as $M_1$ varies over $\mathrm{Alt}_q(\mathbb{F}_2)$ are precisely $k \in \{r, r-2, \dots, r \bmod 2\}$, and the exact number of left polarizations $M_1$ realizing codimension $k$ is $2^{\binom{q}{2} - \binom{r}{2}} A_r(r - k)$, where $A_r(d)$ counts $r \times r$ alternating matrices over $\mathbb{F}_2$ of even rank $d$.*

(iv) *When $S_1 = S_2 = \{0, \dots, q-1\}$, the exact symplectic image size over $G_2^3$ is*

<a id="eq-full-symp-img"></a>

$$
\bigl| N_- H^{\otimes q} N_- H^{\otimes q} N_- \bigr| = \sum_{M_2 \in \mathrm{Alt}_q(\mathbb{F}_2)} 2^{2\binom{q}{2} - \binom{q - \mathrm{rank}(M_2)}{2}} \tag{4.8}
$$

*(yielding $456 < 40{,}320 = |\mathrm{O}^+(6, \mathbb{F}_2)|$ at $q = 3$).*

*Proof.* For (i), left and right multiplication by elements of $P_Z$ acts on $\beta$ via $\beta \mapsto L \beta R^{-\top}$, preserving $\mathrm{rank}(\beta)$. Fix $S = \{0, \dots, r-1\}$ ($0 \le r \le q$). A matrix $p = \begin{pmatrix} L & 0 \\ M L & L^{-\top} \end{pmatrix} \in P_Z$ belongs to $P_Z \cap H_S P_Z H_S$ if and only if the top-right block of $H_S p H_S$ vanishes, namely $(\bar D_S L \oplus D_S M L) D_S \oplus D_S L^{-\top} \bar D_S = 0$. In $(S, Z)$ blocks this forces $L_{ZS} = 0$, $(L^{-\top})_{SZ} = 0$ (automatic because $L^{-1}$ is block upper triangular whenever $L_{ZS} = 0$, so $L^{-\top}$ is block lower triangular), and $M_{SS} L_{SS} = 0$, giving $M_{SS} = 0$ since $L_{SS} \in \mathrm{GL}_r(\mathbb{F}_2)$. Hence $|P_Z \cap H_S P_Z H_S| = |\mathrm{GL}_r(\mathbb{F}_2)| |\mathrm{GL}_{q-r}(\mathbb{F}_2)| 2^{r(q-r)} 2^{\binom{q}{2} - \binom{r}{2}}$. Dividing $|P_Z|^2 = |\mathrm{GL}_q(\mathbb{F}_2)|^2 2^{2\binom{q}{2}}$ by this stabilizer gives [(4.5)](#eq-bruhat-size). Via the $q$-binomial identity $\sum_{r=0}^q \begin{bmatrix} q \\ r \end{bmatrix}_2 2^{\binom{r}{2}} = \prod_{j=0}^{q-1}(1 + 2^j)$ and $|\mathrm{GL}_q(\mathbb{F}_2)| = 2^{\binom{q}{2}} \prod_{j=1}^q (2^j - 1)$, summing [(4.5)](#eq-bruhat-size) produces $2^{2\binom{q}{2}}(1+1)(2^q-1) \prod_{j=1}^{q-1} (2^j - 1)(2^j + 1) = 2 \cdot 2^{q(q-1)} (2^q - 1) \prod_{k=1}^{q-1} (4^k - 1) = |\mathrm{O}^+(2q, \mathbb{F}_2)|$. Every double coset is therefore exhausted by the representatives $H_{\{0,\dots,r-1\}}$.

For (ii), direct block multiplication of $\Phi(H_{S_1}) \Phi(U_2) \Phi(H_{S_2})$ gives $B_0 = \bar D_1 D_2 \oplus D_1 M_2 D_2 \oplus D_1 \bar D_2$ and $E_0 = D_1 D_2 \oplus \bar D_1 M_2 D_2 \oplus \bar D_1 \bar D_2$. Left-multiplying by $\Phi(U_1)$ and right-multiplying by $\Phi(U_3)$ preserves $\beta_W = B_0$ and sets $\delta_W = M_1 B_0 \oplus E_0$. Row and column operations in [(4.6)](#eq-b0-block) clear $M^{(2)}_{IB}$, $M^{(2)}_{AB}$, and $M^{(2)}_{AI}$ using $I_A$ and $I_B$, leaving $\mathrm{rank}(B_0) = \alpha + \beta + \mathrm{rank}(M^{(2)}_{II})$. Because $M^{(2)}_{II} \in \mathrm{Alt}_\nu(\mathbb{F}_2)$ realizes every even rank in $[0, \nu]$, (ii) follows.

For (iii), setting $T = H^{\otimes q} W$ gives $T_{u,x} = 2^{-q/2}(-1)^{\langle u,x\rangle_2} K_W(u,x)$, so $k$ equals the computational-basis support codimension of $T$. For any real Clifford $T$, $\Phi(T) = \begin{pmatrix} \gamma_W & \delta_W \\ \alpha_W & \beta_W \end{pmatrix}$ has inverse $\begin{pmatrix} \beta_W^\top & \delta_W^\top \\ \alpha_W^\top & \gamma_W^\top \end{pmatrix}$, whence $T^{-1} Z_w T = \pm X_{\delta_W^\top w} Z_{\gamma_W^\top w}$. Each $w \in \ker(\delta_W^\top)$ gives $Z_w T = \pm T Z_{\gamma_W^\top w}$, constraining $(-1)^{\langle w, u\rangle_2} = \pm(-1)^{\langle \gamma_W^\top w, x\rangle_2}$ on all nonzero entries of $T$ and cutting out a balanced affine support of codimension $k = \dim\ker(\delta_W^\top) = q - \mathrm{rank}(\delta_W)$. Every entry of this affine slice is nonzero and both projections are balanced, because invertibility guarantees a nonzero entry in every column of $T$, while $T Z_b T^{-1} = \pm X_{\delta_W b} Z_{\beta_W b}$ transports that entry across the full coset of $\mathrm{im}(\delta_W) = (\ker \delta_W^\top)^\perp$. Furthermore, invertibility of $\Phi(T)^{-1}$ makes $w \mapsto \gamma_W^\top w$ injective on $\ker(\delta_W^\top)$, so the two support matrices share rank $k$. On $Z$-columns, $B_0$ vanishes and $E_0$ restricts to $(0, I_Z)^\top$, so $\delta_W = M_1 B_0 \oplus E_0$ agrees with $(0, I_Z)^\top$ on $Z$-columns, contributing $+\zeta$ to $\mathrm{rank}(\delta_W)$ and leaving $k = \mu_\cup - \mathrm{rank}(\tilde\delta_W)$. Right-multiplying $(M_1 B_0 \oplus E_0)|_{IAB}$ by $R$ yields [(4.7)](#eq-delta-block). To establish the joint Bruhat-rank and codimension distribution for fixed $M_2$, put $B = B_0$, $E = E_0$, $R_0 = \mathrm{im}(B)$, and $r = \dim R_0$. Because $\Phi(\widetilde H_{S_1} U_2 \widetilde H_{S_2}) \in \mathrm{O}^+(2q, \mathbb{F}_2)$ preserves both $Q_{\mathrm{std}}$ and the symplectic pairing on $\{0_q\} \times V$, the product $B^\top E$ lies in $\mathrm{Alt}_q(\mathbb{F}_2)$, and injectivity of $\binom{B}{E}$ on $\ker(B)$ gives $E(\ker B) = R_0^\perp$. Hence $\omega(Bv, Bw) := (Bv)^\top E w$ is a well-defined alternating form on $R_0$. For any $M_1 \in \mathrm{Alt}_q(\mathbb{F}_2)$, $\delta_W = E \oplus M_1 B$ maps $\ker(B)$ isomorphically onto $R_0^\perp$ while inducing the alternating pairing $\omega \oplus M_1|_{R_0}$ on $R_0 \times R_0$, whence $\mathrm{rank}(\delta_W) = (q - r) + \mathrm{rank}(\omega \oplus M_1|_{R_0})$ and $k = r - \mathrm{rank}(\omega \oplus M_1|_{R_0})$. Because alternating ranks on $R_0$ are precisely all even integers $d \in [0, r]$, every fixed $M_2$ attains $k \in \{r, r-2, \dots, r \bmod 2\}$ (recovering parity $k \equiv r \equiv \alpha + \beta \pmod 2$ intrinsically). Surjectivity of restriction $\mathrm{Alt}_q(\mathbb{F}_2) \to \mathrm{Alt}(R_0)$ with kernel dimension $\binom{q}{2} - \binom{r}{2}$ yields the exact left-polarization count $2^{\binom{q}{2} - \binom{r}{2}} A_r(r - k)$. Varying $r$ across $[\alpha + \beta, \mu_\cup] \cap (\alpha + \beta + 2\mathbb{Z})$ from (ii) yields the full marginal range $[0, \mu_\cup] \cap (\alpha + \beta + 2\mathbb{Z})$. Setting $M_1 = 0$ in [(4.7)](#eq-delta-block) leaves diagonal blocks $(I_I, 0_A, M^{(2)}_{BB})$ with $k = \alpha + \beta - \mathrm{rank}(M^{(2)}_{BB})$.

For (iv), at $S_1 = S_2 = \{0, \dots, q-1\}$ we have $\Phi(W) = \begin{pmatrix} I \oplus M_2 M_3 & M_2 \\ M_1 \oplus M_3 \oplus M_1 M_2 M_3 & I \oplus M_1 M_2 \end{pmatrix}$. Thus $M_2 = \beta_W$ is uniquely read off. For fixed $M_2$ of rank $2s$, both $M_1 \mapsto M_1 M_2$ and $M_3 \mapsto M_2 M_3$ on $\mathrm{Alt}_q(\mathbb{F}_2)$ have kernel $\{ \Delta \in \mathrm{Alt}_q(\mathbb{F}_2) : \Delta M_2 = 0 \} \cong \mathrm{Alt}_{q-2s}(\mathbb{F}_2)$ of size $2^{\binom{q-2s}{2}}$ [[11](#ref-yang16)]. Any shift $(M_1 \oplus \Delta_1, M_3 \oplus \Delta_3)$ with $\Delta_1, \Delta_3$ in this kernel preserves $(\alpha_W, \beta_W, \delta_W)$ while shifting $\gamma_W$ by $\Delta_1 \oplus \Delta_3$. Summing $2^{2\binom{q}{2} - \binom{q-2s}{2}}$ over $M_2 \in \mathrm{Alt}_q(\mathbb{F}_2)$ gives [(4.8)](#eq-full-symp-img), evaluating at $q = 3$ to $1 \cdot 8 + 7 \cdot 64 = 456$, while [(4.5)](#eq-bruhat-size) gives $|\mathrm{O}^+(6, \mathbb{F}_2)| = 2 \cdot 2^6 \cdot 7 \cdot 3 \cdot 15 = 40{,}320$. $\blacksquare$

<a id="sec-interior-queries"></a>

### 4.3. Sharp interior and right-anchored query complexities

<a id="thm-interior"></a>

**Theorem 4.4 (Minimax query complexity for outer-anchored $U_2 \in G_t$).** *Fix $q \ge 1$, $t \ge 1$, any seam subsets $S_1, S_2 \subseteq \{0, \dots, q-1\}$, a known left stabilizer anchor $U_1 \in \mathcal{H}_{\widetilde H_{S_1}}$ (in particular any known Pauli $U_1 \in G_1$), and a known right gate $U_3 \in G_t$. Across all unknown interior gates $U_2 \in G_t$ in $W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$, the minimax adaptive and predetermined scalar-query complexities are*

<a id="eq-interior-adapt"></a>

$$
Q_{\mathrm{adapt}}^*(q; S_1, S_2; t) = (q - \alpha) + D_{t, q - \beta} + (2^\beta - 1) D_{t-1, q - \beta} + (2^\alpha - 1) 2^\beta, \tag{4.9}
$$

<a id="eq-interior-nonadapt"></a>

$$
Q_{\mathrm{nonadapt}}^*(q; S_1, S_2; t) = 2^{\alpha + \beta} \bigl( (q - \alpha) + D_{t, q - \beta} \bigr). \tag{4.10}
$$

*Proof.* Because $U_1 \in \mathcal{H}_{\widetilde H_{S_1}} = G_t \cap H_{S_1} G_t H_{S_1}$, conjugating $U_1$ across $\widetilde H_{S_1}$ replaces $U_2$ by the known left translate $(H_{S_1} U_1 H_{S_1}) U_2 \in G_t$, which is a bijection on $G_t$ (and for $U_1 \in G_1$ directly reduces by Remark [4.2](#rem-pauli-left)). Combining this reduction with [(2.3)](#eq-right-action) sets $U_1 = U_3 = I_N$ without loss of generality, so Proposition [4.1](#prop-twoseam-chart)(ii) applies. Put $z = (u_I, x_A, x_Z) \in \mathbb{F}_2^{q - \beta}$ and decompose $P_2(y_I, y_A, y_B, y_Z) = R(y_I, y_A, y_Z) \oplus \widetilde P(y_I, y_A, y_B, y_Z)$, where $R(y_I, y_A, y_Z) = P_2(y_I, y_A, 0_B, y_Z) \in \mathrm{RM}(t, q-\beta)$ and $\widetilde P(y_I, y_A, 0_B, y_Z) = 0$. Every monomial of $\widetilde P$ carries at least one $B$-variable, so $(y_I, y_A, y_Z) \mapsto \widetilde P(y_I, y_A, y_B, y_Z)$ belongs to $\mathrm{RM}(t-1, q-\beta)$ for each fixed $y_B \in \mathbb{F}_2^\beta$. Translating $y_I$ by $a_{2,I}$ preserves $\mathrm{RM}(d, q-\beta)$ [[11](#ref-yang16)], so $z \mapsto R(u_I \oplus a_{2,I}, x_A, x_Z) \in \mathrm{RM}(t, q-\beta)$ and $z \mapsto \widetilde P(u_I \oplus a_{2,I}, x_A, y_B, x_Z) \in \mathrm{RM}(t-1, q-\beta)$.

*Predetermined upper bound.* Partition the query space into the $2^{\alpha + \beta}$ fibers $\mathcal{Q}_{\gamma_A, \gamma_B} = \{(u,x) : u_A \oplus x_A = \gamma_A,\ u_B \oplus x_B = \gamma_B\}$. In each fiber $(\gamma_A, \gamma_B)$, issue $D_{t, q-\beta} + (q - \alpha)$ distinct probes in four groups. Group 1 takes the $D_{t, q-\beta}$ slice probes $u = (u_I, x_A \oplus \gamma_A, \gamma_B, 0_Z)$, $x = (0_I, x_A, 0_B, x_Z)$ with $|(u_I, x_A, x_Z)| \le t$. Group 2 takes $\nu$ probes $u = (0_I, \gamma_A, \gamma_B, 0_Z)$, $x = (e_i, 0_A, 0_B, 0_Z)$ for $i \in I$. Group 3 takes $\zeta$ probes $u = (0_I, \gamma_A, \gamma_B, e_j)$, $x = 0_q$ for $j \in Z$. Group 4 takes $\beta$ probes $u = (0_I, \gamma_A, \gamma_B \oplus e_r, 0_Z)$, $x = (0_I, 0_A, e_r, 0_Z)$ for $r \in B$ (still satisfying $u_B \oplus x_B = \gamma_B$). By Parseval on slice $z = 0_{q-\beta}$, a unique $\gamma_A^* = a_{2,A}$ and at least one $\gamma_B^*$ yield a nonzero answer at $z = 0_{q-\beta}$. Comparing the $q - \alpha$ shift probes in fiber $(\gamma_A^*, \gamma_B^*)$ determines $a_{2,I}, a_{2,Z}, a_{2,B}$ (each probe of type 4 flips $(-1)^{a_{2,r} \oplus \gamma^*_{B,r} \oplus 1}$ without modifying $P_2$ or $\langle u_B \oplus x_B, y_B\rangle_2$). Unchirping and applying the $\beta$-bit Walsh inverse on type-1 slices recovers $P_2(u_I \oplus a_{2,I}, x_A, y_B, x_Z)$ on $|z| \le t$, hence on all $z$ by Möbius inversion and on all $y$ after shifting by $a_{2,I}$.

*Predetermined lower bound.* Fix any query set $\mathcal{Q}$. For each $(\gamma_A, \gamma_B)$, restrict to the subfamily $\mathcal{F}_{\gamma_A, \gamma_B}$ with $a_{2,A} = \gamma_A$ fixed, $(a_{2,I}, a_{2,B}, a_{2,Z}) \in \mathbb{F}_2^{q - \alpha}$ free, and $P_2(y) = R(y_I, y_A, y_Z) \oplus \langle \gamma_B, y_B\rangle_2$ with $R \in \mathrm{RM}(t, q-\beta)$ free. Operators in $\mathcal{F}_{\gamma_A, \gamma_B}$ vanish outside $\mathcal{Q}_{\gamma_A, \gamma_B}$, take values in $\{\pm 2^{\nu + \alpha + \beta}\}$ inside $\mathcal{Q}_{\gamma_A, \gamma_B}$, and are all distinct because $\widetilde H_{S_1}$ and $\widetilde H_{S_2}$ are invertible. Counting binary signatures forces $|\mathcal{Q} \cap \mathcal{Q}_{\gamma_A, \gamma_B}| \ge (q - \alpha) + D_{t, q-\beta}$ for all $2^{\alpha + \beta}$ disjoint fibers.

*Adaptive upper bound.* Scan $\gamma_A \in \mathbb{F}_2^\alpha$ in order, probing the $2^\beta$ vectors $((0_I, \gamma_A, \gamma_B, 0_Z), 0_q)$ for each candidate until a full block contains a nonzero entry (retaining all $2^\beta$ values of that block for Walsh inversion on $z = 0_{q-\beta}$, spending at most $(2^\alpha - 1)2^\beta + 2^\beta$ queries). Using the discovered $a_{2,A}$ and a nonzero $\gamma_B^*$, issue the $q - \alpha$ shift probes (types 2–4) to recover $a_{2,I}, a_{2,Z}, a_{2,B}$. For the remaining $D_{t-1, q-\beta} - 1$ slices with $1 \le |z| \le t - 1$, query all $2^\beta$ probes in $\gamma_B$ to recover $R$ and $\widetilde P$ on $|z| \le t - 1$, hence recovering $\widetilde P$ globally. On each of the $D_{t, q-\beta} - D_{t-1, q-\beta}$ slices with $|z| = t$, $\widetilde P(u_I \oplus a_{2,I}, x_A, \cdot, x_Z)$ is already known, so Parseval gives an explicit $\gamma_B^*(z)$ whose $\beta$-bit Walsh sum is nonzero, extracting $R$ on $|z| = t$ in one probe per slice and completing [(4.9)](#eq-interior-adapt).

*Adaptive lower bound.* Zero answers eliminate support selectors while forced nonzero signs constrain an independent affine parameter space. Restrict to $P_2(y) = R(y_I, y_A, y_Z) \oplus \langle \Gamma(y_I, y_A, y_Z), y_B\rangle_2$ with $\Gamma \in (\mathrm{RM}(t-1, q-\beta))^\beta$ and $R \in \mathrm{RM}(t, q-\beta)$, re-indexed via the bijection $\hat R(u_I, x_A, x_Z) = R(u_I \oplus a_{2,I}, x_A, x_Z)$ and $\hat\Gamma(u_I, x_A, x_Z) = \Gamma(u_I \oplus a_{2,I}, x_A, x_Z)$. Set $\theta = (a_{2,I}, a_{2,B}, a_{2,Z}, \hat R) \in \mathbb{F}_2^{M_\theta}$ ($M_\theta = q - \alpha + D_{t, q-\beta}$). Any adaptive ternary tree maintains candidate subsets $\mathcal{C}_{\gamma_A} \subseteq (\mathrm{RM}(t-1, q-\beta))^\beta$ for $\gamma_A \in \mathbb{F}_2^\alpha$ (at least one nonempty) and a nonempty affine subspace $A_\theta \subseteq \mathbb{F}_2^{M_\theta}$. On query $(u,x)$ with $w_A = u_A \oplus x_A$, $w_B = u_B \oplus x_B$, and $z = (u_I, x_A, x_Z)$: if any nonempty $\mathcal{C}_{\gamma_A}$ contains $\hat\Gamma$ with $(\gamma_A, \hat\Gamma(z)) \ne (w_A, w_B)$, the adversary answers $0$ and removes $\{\hat\Gamma \in \mathcal{C}_{w_A} : \hat\Gamma(z) = w_B\}$ while keeping $A_\theta$ unchanged ($Q_0$ steps). Otherwise every surviving $(\gamma_A, \hat\Gamma)$ satisfies $\gamma_A = w_A$ and $\hat\Gamma(z) = w_B$, so the adversary answers a consistent sign $\pm 2^{\nu + \alpha + \beta}$ cutting $\dim A_\theta$ by at most $1$ ($Q_1$ steps). Leaf uniqueness forces $Q_1 \ge M_\theta$, at least $2^\beta$ zero-steps at each of the $2^\alpha - 1$ eliminated $\gamma_A \ne \gamma_A^*$ (since constant vectors $c \in \mathbb{F}_2^\beta \subseteq (\mathrm{RM}(t-1, q-\beta))^\beta$ are removed one by one), and $(2^\beta - 1) D_{t-1, q-\beta}$ zero-steps at $\gamma_A^*$ by the following double-counting argument (cf. [[11](#ref-yang16)]). Let $\hat\Gamma^*$ denote the unique survivor in $\mathcal{C}_{\gamma_A^*}$. For each nonzero $c \in \mathbb{F}_2^\beta$, consider the competitors $\hat\Gamma^* \oplus fc$ with $0 \ne f \in \mathrm{RM}(t-1, q-\beta)$. Forced sign steps agree across all surviving members of $\mathcal{C}_{\gamma_A^*}$ and eliminate none of these competitors. A zero-step at $(w_A, w_B, z)$ removes $\hat\Gamma^* \oplus fc$ if and only if $w_A = \gamma_A^*$, $w_B = \hat\Gamma^*(z) \oplus c$, and $f(z) = 1$. Eliminating every nonzero $f \in \mathrm{RM}(t-1, q-\beta)$ therefore forces the evaluation map on the query set for $c$ to be injective on $\mathrm{RM}(t-1, q-\beta)$, requiring at least $D_{t-1, q-\beta}$ queries per $c \ne 0_\beta$. Since $w_B = \hat\Gamma^*(z) \oplus c$ makes these $2^\beta - 1$ query sets pairwise disjoint, at least $(2^\beta - 1) D_{t-1, q-\beta}$ zero-steps occur at $\gamma_A^*$. $\blacksquare$

<a id="thm-right-anchored"></a>

**Theorem 4.5 (Right-anchored quotient, exact regimes, and amplitude compression).** *Fix $q \ge 1$, $t \ge 1$, seam sets $S_1, S_2$, and known $U_3 \in G_t$ in [(4.1)](#eq-twoseam-skel).*

(i) *As $(U_1, U_2)$ ranges over $G_t^2$, $W$ is identifiable modulo the left single-seam stabilizer $\mathcal{H}_{\widetilde H_{S_1}}$, yielding $2^{(q-\mu_1) + 2 D_{t,q} - D_{t, q-\mu_1}}$ distinct operators.*  
(ii) *When $t = 1$, $H_{S_1} G_1 H_{S_1} = G_1$ absorbs $U_1$ into $U'_2 \in G_1$, matching the minimax counts of Theorem [4.4](#thm-interior) at $t = 1$, namely $2^{\alpha + \beta} + 2q - \alpha - \beta$ adaptive and $2^{\alpha + \beta}(2q - \alpha - \beta + 1)$ predetermined.*  
(iii) *For every static degree $t \ge 1$ and coincident single-wire seams $S_1 = S_2 = \{r\}$ ($\nu = 1, \alpha = \beta = 0, n = q - 1$), every operator $W$ has full support ($K_W(u,x) \in \{\pm 2\}$) and exact minimax query complexity*

<a id="eq-singlewire-t2"></a>

$$
Q_{\mathrm{adapt}}^*(q; \{r\}, \{r\}; t) = Q_{\mathrm{nonadapt}}^*(q; \{r\}, \{r\}; t) = D_{t,n} + 2 D_{t-1,n} + n, \tag{4.11}
$$

*specializing to $2q + 1$ at $t = 1$ and $D_{2,q} + 2q - 1$ at $t = 2$.*

(iv) *Adaptive ternary compression strictly below $\log_2 N_{\mathrm{ops}}$ occurs for specific quadratic seam geometries while failing for others with $\mu_1 \ge 2$ and multi-valued $|K_W|$. Specifically, at $q = 2$, $t = 2$, and $S_1 = \{0,1\}$, every second seam $S_2 \subseteq \{0,1\}$ yields $N_{\mathrm{ops}} = 128$ distinct operators ($\log_2 N_{\mathrm{ops}} = 7$), with exact minimax complexities $(Q_{\mathrm{adapt}}^*, Q_{\mathrm{nonadapt}}^*) = (6, 10)$ over $\{-4, 0, 4\}$ for $S_2 \in \{\{0\}, \{1\}\}$, contrasted with $(7, 12)$ over $\{-8, -4, 0, 4, 8\}$ for $S_2 = \{0,1\}$ and $(7, 16)$ over $\{-4, -2, 0, 2, 4\}$ for $S_2 = \emptyset$.*

*Proof.* For (i), invertibility of $\widetilde H_{S_2} U_3$ reduces equality $W(U_1, U_2, U_3) = W(U'_1, U'_2, U_3)$ to $U_1 \widetilde H_{S_1} U_2 = U'_1 \widetilde H_{S_1} U'_2$, holding if and only if $(U'_1, U'_2)$ lies in the free orbit of $\mathcal{H}_{\widetilde H_{S_1}}$ of size $2^{q + \mu_1 + D_{t, q-\mu_1}}$ [[11](#ref-yang16)]. Subtracting its binary logarithm from $2(q + D_{t,q})$ gives the exponent $(q - \mu_1) + 2D_{t,q} - D_{t, q-\mu_1}$. Each quotient class has a unique canonical representative $(U_1^*, U_2^*)$ with $U_1^* = U_1 G$, $U_2^* = (H_{S_1} G^{-1} H_{S_1}) U_2$ for the unique $G = U_{a_1, \langle b_S, y_S\rangle_2 \oplus R_Z} \in \mathcal{H}_{\widetilde H_{S_1}}$ enforcing $a_1^* = 0_q$, $P_1^*(0_{S_1}, y_{Z_1}) = 0$, and $\frac{\partial P_1^*}{\partial y_i}(0_q) = 0$ for all $i \in S_1$.

Part (ii) follows because $G_1 = \mathcal{H}_{\widetilde H_{S_1}}$ at $t = 1$, transporting $U_1$ across $\widetilde H_{S_1}$ to $(H_{S_1} U_1 H_{S_1}) U_2 \in G_1$.

For (iii), assume $U_3 = I_N$, write $n = q - 1$, and put $Z = \{0, \dots, q-1\} \setminus \{r\}$. By (i) and Pascal's identity $D_{t,q} = D_{t,n} + D_{t-1,n}$, the binary logarithm of the operator count is $\log_2 N_{\mathrm{ops}} = n + 2(D_{t,n} + D_{t-1,n}) - D_{t,n} = D_{t,n} + 2 D_{t-1,n} + n$. The canonical representative $(U_1^*, U_2^*)$ has $U_1^* = U_{0_q, y_r c(y_Z)}$ with $c \in \mathrm{RM}(t-1, n)$ and $c(0_n) = 0$, paired with $U_2^* = U_{a_2, P_2}$ where $P_2(y_r, y_Z) = R(y_Z) \oplus y_r d(y_Z)$ for $R \in \mathrm{RM}(t, n)$ and $d \in \mathrm{RM}(t-1, n)$. Substituting $P_1^*(z_r, z_Z) = z_r c(z_Z)$ into Proposition [4.1](#prop-twoseam-chart)(i) shows that $z_r$ appears strictly linearly in $z_r(y_r \oplus u_r \oplus a_{2,r} \oplus c(x_Z \oplus a_{2,Z}))$, yielding $K_W(u,x) = 2(-1)^{S(u,x)}$ everywhere. Setting $b(z) := a_{2,r} \oplus c(z \oplus a_{2,Z}) \in \mathrm{RM}(t-1, n)$ expresses the sign exponent as

$$
S(u,x) = \langle u_Z, a_{2,Z}\rangle_2 \oplus x_r b(x_Z) \oplus R(x_Z) \oplus \bigl(u_r \oplus b(x_Z)\bigr) d(x_Z).
$$

Because $K_W \in \{\pm 2\}$ everywhere, binary decision-tree counting gives $Q_{\mathrm{adapt}}^* \ge \log_2 N_{\mathrm{ops}} = D_{t,n} + 2 D_{t-1,n} + n$. Conversely, four disjoint stages totaling $D_{t,n} + D_{t-1,n} + D_{t-1,n} + n$ predetermined probes recover $(c, a_2, d, R)$ uniquely for every $t \ge 1$. Stage 1 issues $D_{t,n}$ probes at $(u_r = 0, u_Z = 0_n, x_r = 0, |x_Z| \le t)$, reading $R(x_Z) \oplus b(x_Z) d(x_Z)$ on $|x_Z| \le t$. Stage 2 issues $D_{t-1,n}$ probes at $(0, 0_n, 1, |x_Z| \le t-1)$, whose XOR with Stage 1 yields $b(x_Z)$ on $|x_Z| \le t-1$ and determines $b \in \mathrm{RM}(t-1, n)$ globally by Boolean Möbius inversion. Stage 3 issues $D_{t-1,n}$ probes at $(1, 0_n, 0, |x_Z| \le t-1)$, whose XOR with Stage 1 yields $d(x_Z)$ on $|x_Z| \le t-1$ and determines $d \in \mathrm{RM}(t-1, n)$ globally. Stage 4 issues $n$ probes at $(0, e_j, 0, 0_n)$ for $j \in Z$, whose XOR with $(0, 0_n, 0, 0_n)$ recovers $a_{2,Z}$. Since $c(0_n) = 0$, one reads off $a_{2,r} = b(a_{2,Z})$ and $c(z) = b(z \oplus a_{2,Z}) \oplus a_{2,r}$. Finally, subtracting the known product $b(x_Z) d(x_Z)$ from Stage 1 on $|x_Z| \le t$ recovers $R \in \mathrm{RM}(t, n)$ globally by Möbius inversion (no degree restriction on $bd$ is required). At $t = 1$ this gives $D_{1,n} + 2 D_{0,n} + n = 2q + 1$, and at $t = 2$ it gives $D_{2,n} + 2 D_{1,n} + n = D_{2,q} + 2q - 1$.

For (iv), removing $U_3$ via [(2.3)](#eq-right-action) leaves the two canonical left choices $U_1^* \in \{I_4, \mathrm{CZ}_{0,1}\}$ paired with all $64$ gates $U_2 \in G_2$, producing $128$ distinct charts $K \in \mathbb{Z}^{16}$ for each $S_2 \subseteq \{0,1\}$. On any candidate set $C$, exact adaptive depth satisfies the minimax recurrence

$$
d(C) = 0 \quad (|C| \le 1), \qquad d(C) = 1 + \min_p \max_{v : C_{p,v} \ne \emptyset} d(C_{p,v}) \quad (|C| \ge 2),
$$

where $p \in \{0, \dots, 15\}$ ranges over coordinates splitting $C$ and $C_{p,v} = \{K \in C : K(p) = v\}$, while predetermined complexity is the minimum cardinality of a coordinate subset whose projection is injective on all $128$ charts. Short binary-valued subfamilies certify all six lower bounds directly. At $S_2 = \emptyset$, four disjoint $4$-coordinate supports carrying $16$ sign patterns each in $\{\pm 4\}$ force $Q_{\mathrm{nonadapt}}^* \ge 16$ and $Q_{\mathrm{adapt}}^* \ge 3 + 4 = 7$. At $S_2 \in \{\{0\}, \{1\}\}$, two disjoint $8$-coordinate supports carrying $32$ sign patterns each in $\{\pm 4\}$ force $Q_{\mathrm{nonadapt}}^* \ge 10$ and $Q_{\mathrm{adapt}}^* \ge 1 + 5 = 6$. At $S_2 = \{0,1\}$, a $96$-operator full-support binary subfamily in $\{\pm 4\}$ forces $Q_{\mathrm{adapt}}^* \ge \lceil \log_2 96 \rceil = 7$ while four disjoint $4$-coordinate supports carrying $8$ sign patterns each in $\{\pm 8\}$ force $Q_{\mathrm{nonadapt}}^* \ge 12$. Matching upper bounds are certified explicitly. Indexing coordinates by $i = 4u + x$ (little-endian wires $0, 1$), the four-branch adaptive schedule at $S_2 = \{0\}$ starts at $K_0$ and separates all $128$ charts at exact depth $6$ (wire exchange $0 \leftrightarrow 1$ gives $S_2 = \{1\}$):

| Observed prefix | Remaining probes (total depth 6) |
|---|---|
| $K_0 \ne 0$ | $1, 4, 9, 10, 15$ |
| $K_0 = 0,\ K_2 = 0$ | $1, 3, 5, 8$ |
| $K_0 = 0,\ K_2 \ne 0,\ K_3 = 0$ | $1, 5, 8$ |
| $K_0 = 0,\ K_2 \ne 0,\ K_3 \ne 0$ | $6, 8, 12$ |

Exact exhaustive verification across all four second seams $S_2 \subseteq \{0,1\}$ and all $2^{16}$ predetermined masks is recorded in Fact [7.1](#fact-replays). $\blacksquare$

<a id="tab-twoseam"></a>

**Table 1:** Summary of fixed two-seam parameter and query regimes for $W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$.

| Regime | Unknowns | Bruhat / Support | Exact Result |
|---|---|---|---|
| General $t \ge 1$, known $U_1 \in \mathcal{H}_{\widetilde H_{S_1}}, U_3 \in G_t$ | $U_2 \in G_t$ | $(I,A,B,Z)$ split | $Q_{\mathrm{ad}}^*$ in [(4.9)](#eq-interior-adapt), $Q_{\mathrm{na}}^*$ in [(4.10)](#eq-interior-nonadapt) |
| Quadratic $t = 2$, $(U_1,U_2,U_3)$ | $M_1,M_2,M_3 \in \mathrm{Alt}_q$ | $r = \alpha + \beta + \mathrm{rank}(M^{(2)}_{II})$, $k \in \{r, r-2, \dots, r \bmod 2\}$ | Count $2^{\binom{q}{2}-\binom{r}{2}} A_r(r-k)$; full-seam image $456 < 40{,}320$ ($q = 3$) |
| Right-anchored $t = 1$ | $(U_1,U_2) \in G_1^2 / \mathcal{H}_{\widetilde H_{S_1}}$ | Absorbed into $U'_2 \in G_1$ | $2^{\alpha+\beta} + 2q - \alpha - \beta$ / $2^{\alpha+\beta}(2q - \alpha - \beta + 1)$ |
| Right-anchored $t \ge 1$, $S_1 = S_2 = \{r\}$ | $(U_1,U_2) \in G_t^2 / \mathcal{H}_{\widetilde H^{(r)}}$ | Full support $k = 0$, $\{\pm 2\}$ | $Q_{\mathrm{ad}}^* = Q_{\mathrm{na}}^* = D_{t,q-1} + 2 D_{t-1,q-1} + q - 1$ |
| Right-anchored $t = 2$, $S_1 = \{0,1\}$ | $(U_1,U_2) \in G_2^2 / \mathcal{H}_{\widetilde H_{S_1}}$ | Multi-valued $\|K_W\|$ ($q = 2$) | $S_2 \in \{\{0\},\{1\}\} \mapsto (6,10)$, $\{0,1\} \mapsto (7,12)$, $\emptyset \mapsto (7,16)$ |

---

<a id="sec-tied"></a>

## 5. Nonlocal multi-seam equivalence and tied-library collapse

In this section, $m_{\mathrm{lib}} = |\mathcal{L}|$ denotes the cardinality of an ordered gate library $\mathcal{L} = (U_1, \dots, U_{m_{\mathrm{lib}}}) \in G_t^{m_{\mathrm{lib}}}$, reserving $m = q - k$ for the free-support rank in Section [3](#sec-known-support) (Companion Release 16 [[11](#ref-yang16)] uses $m$ for library cardinality when codimension $k$ is absent).

<a id="sec-untied"></a>

### 5.1. Untied $s$-seam nonlocal equivalence indices

For $s \ge 1$ seam subsets $S_1, \dots, S_s \subseteq \{0, \dots, q-1\}$ ($\mu_j = |S_j|$) and $U = (U_0, \dots, U_s) \in G_t^{s+1}$, consider the $s$-seam word

<a id="eq-s-seam-word"></a>

$$
W(U_0, \dots, U_s) = U_0 \widetilde H_{S_1} U_1 \widetilde H_{S_2} \cdots \widetilde H_{S_s} U_s, \qquad \mathcal{E}(U) = \bigl\{ U' \in G_t^{s+1} : W(U') = W(U) \bigr\}. \tag{5.1}
$$

The local single-seam stabilizer product $\mathcal{O}_{\mathrm{loc}} = \prod_{j=1}^s \mathcal{H}_{\widetilde H_{S_j}}$ acts on $G_t^{s+1}$ by

$$
(V_1, \dots, V_s) \cdot (U_0, \dots, U_s) = \bigl( U_0 (H_{S_1} V_1^{-1} H_{S_1}),\ V_1 U_1 (H_{S_2} V_2^{-1} H_{S_2}),\ \dots,\ V_s U_s \bigr).
$$

Because $V_s = U'_s U_s^{-1}$ and recursively $V_j = U'_j (H_{S_{j+1}} V_{j+1} H_{S_{j+1}}) U_j^{-1}$, this action is free on every $U \in G_t^{s+1}$, so every local orbit has size $\prod_{j=1}^s |\mathcal{H}_{\widetilde H_{S_j}}| = 2^{sq + \sum_{j=1}^s (\mu_j + D_{t, q-\mu_j})}$. Define the nonlocal equivalence index $\mathcal{I}_{\mathrm{nonloc}}(U) = |\mathcal{E}(U)| / \prod_{j=1}^s |\mathcal{H}_{\widetilde H_{S_j}}|$.

<a id="thm-nonlocal-index"></a>

**Theorem 5.1 (General $s$-seam nonlocal equivalence index formulas).** *Fix $s \ge 2$. Parts (i)–(iv) take quadratic degree $t = 2$, and part (v) holds for all $t \ge 1$.*

(i) *Across all $(q, s, S_1, \dots, S_s, U)$ with $U \in G_2^{s+1}$, the Pauli factor $G_1^s$ contributes $2^{(2q+1)s}$ equally to $|\mathcal{E}(U)|$ and $|\mathcal{O}_{\mathrm{loc}}(U)|$, giving*

<a id="eq-nonloc-pauli"></a>

$$
\mathcal{I}_{\mathrm{nonloc}}(U) = \frac{\bigl| \{ (M'_0, \dots, M'_s) \in \mathrm{Alt}_q(\mathbb{F}_2)^{s+1} : \Phi(W(M')) = \Phi(W(M)) \} \bigr|}{2^{\sum_{j=1}^s \binom{q-\mu_j}{2}}}, \tag{5.2}
$$

*depending solely on the interior polarizations $(M_1, \dots, M_{s-1}) \in \mathrm{Alt}_q(\mathbb{F}_2)^{s-1}$.*

(ii) *For $s = 2$ with seams $(S_1, S_2)$ ($\nu = |S_1 \cap S_2|$, $\zeta = q - |S_1 \cup S_2|$) and any $U = (U_0, U_1, U_2) \in G_2^3$ having interior intersection rank $\rho_I(U_1) = \mathrm{rank}(M^{(1)}_{S_1 \cap S_2})$,*

<a id="eq-s2-nonloc"></a>

$$
\mathcal{I}_{\mathrm{nonloc}}(U_0, U_1, U_2) = 2^{\nu\zeta + \binom{\nu - \rho_I(U_1)}{2}}, \qquad |\mathcal{E}(U)| = 2^{2(2q+1) + \binom{q-\mu_1}{2} + \binom{q-\mu_2}{2} + \nu\zeta + \binom{\nu - \rho_I(U_1)}{2}}. \tag{5.3}
$$

(iii) *For single-wire seams $S_1 = \dots = S_s = \{r\}$ ($\mu_j = 1$), every $q \ge 1$, $s \ge 2$, and every interior tuple $U \in G_2^{s+1}$ satisfies*

<a id="eq-singlewire-s-seam"></a>

$$
\mathcal{I}_{\mathrm{nonloc}}(U) = 2^{(s-1)(q-1)}, \qquad |\mathcal{E}(U)| = 2^{(s-1)(q-1) + s\bigl(2q + 1 + \binom{q-1}{2}\bigr)}. \tag{5.4}
$$

(iv) *For $s = 3$ and full-layer seams $S_1 = S_2 = S_3 = \{0, \dots, q-1\}$ around $U = (I_N, I_N, I_N, I_N)$,*

<a id="eq-s3-full-index"></a>

$$
\mathcal{I}_{\mathrm{nonloc}}(I_N, I_N, I_N, I_N) = \sum_{M_1 \in \mathrm{Alt}_q(\mathbb{F}_2)} 2^{\binom{q - \mathrm{rank}(M_1)}{2}}, \tag{5.5}
$$

*which equals $3$ at $q = 2$, $15$ at $q = 3$, and $162$ at $q = 4$.*

(v) *For $s = 2$, $S_1 = S_2 = \{r\}$, and degree $t \ge 1$ around $U_1 = U_{a_1, P_1} \in G_t$ with $n = q - 1$, $Z = \{0, \dots, q-1\} \setminus \{r\}$, and $P_1(y_r, y_Z) = R_1(y_Z) \oplus y_r D_1(y_Z)$ ($D_1 \in \mathrm{RM}(t-1, n)$), a perturbation $U'_0 = U_{0_q, x_r F(x_Z)}$ ($F \in \mathrm{RM}(t-1, n)$) pairs with $U'_2 = U_{0_q, x_r F(x_Z \oplus a_{1,Z})}$ inside $\mathcal{E}(I_N, U_1, I_N)$ if and only if $F(\cdot \oplus a_{1,Z}) D_1 \in \mathrm{RM}(t, n)$ in the Boolean function ring. Defining the $\mathbb{F}_2$-linear multiplication map $L_{D_1} : \mathrm{RM}(t-1, n) \to \mathrm{Fun}(\mathbb{F}_2^n, \mathbb{F}_2)/\mathrm{RM}(t, n)$ by $L_{D_1}(F) = [F D_1]$, the exact nonlocal index is*

<a id="eq-s2-all-degree-index"></a>

$$
\mathcal{I}_{\mathrm{nonloc}}(I_N, U_1, I_N) = 2^{D_{t-1, n} - 1 - \mathrm{rank}(L_{D_1})}. \tag{5.6}
$$

*In particular, $\mathcal{I}_{\mathrm{nonloc}}(I_N, U_1, I_N) = 2^{D_{t-1, n} - 1}$ when $D_1 = 0$, while every $t \ge 2$ satisfies the universal lower bound $\mathcal{I}_{\mathrm{nonloc}}(I_N, U_1, I_N) \ge 2^{q - 1}$ (at $t = 1$, $D_{0,n} = 1$ yields $\mathcal{I}_{\mathrm{nonloc}} = 1$). Consequently, $\deg(F(\cdot \oplus a_{1,Z}) D_1) > t$ excludes that perturbation without collapsing $\mathcal{I}_{\mathrm{nonloc}}(I_N, U_1, I_N)$ to $1$ when $q \ge 2$ and $t \ge 2$.*

*Proof.* For (i), we first note $\ker(\Phi) = G_1$ on all of $\mathrm{Cl}_q(\mathbb{R})$: any $C \in \ker(\Phi)$ satisfies $C X_a Z_b C^{-1} = (-1)^{\lambda(a,b)} X_a Z_b$ for a linear character $\lambda(a,b) = \langle a, b_0\rangle_2 \oplus \langle b, a_0\rangle_2$, so $(X_{a_0} Z_{b_0})^{-1} C$ commutes with every $X_a Z_b$ and is therefore a real orthogonal scalar $\pm I_N$, giving $C \in G_1$. Since $G_1$ is normal in $\mathrm{Cl}_q(\mathbb{R})$, every tuple $(M'_0, \dots, M'_s)$ satisfying $\Phi(W(M')) = \Phi(W(M))$ together with any choice of lifts $U'_1, \dots, U'_s \in G_2$ for $M'_1, \dots, M'_s$ (in $(2^{2q+1})^s$ ways) fixes a unique Pauli element $P \in G_1$ such that $P \widetilde U_0 \widetilde H_{S_1} U'_1 \cdots \widetilde H_{S_s} U'_s = W(U)$ for a chosen lift $\widetilde U_0$ of $M'_0$. Setting $U'_0 = P \widetilde U_0$ accounts for all solutions inside $G_2^{s+1}$, and dividing by $\prod_{j=1}^s |\mathcal{H}_{\widetilde H_{S_j}}| = 2^{(2q+1)s + \sum_j \binom{q-\mu_j}{2}}$ yields [(5.2)](#eq-nonloc-pauli). Left- and right-multiplying by $\Phi(U_0)^{-1}$ and $\Phi(U_s)^{-1}$ induces the bijection $(M'_0, M'_1, \dots, M'_{s-1}, M'_s) \mapsto (M'_0 \oplus M_0, M'_1, \dots, M'_{s-1}, M'_s \oplus M_s)$, showing that [(5.2)](#eq-nonloc-pauli) depends solely on $(M_1, \dots, M_{s-1})$.

For (ii), admissible outer perturbations are precisely those admitting a unique compensating interior gate $U'_1 \in G_2$. Write $U'_0 = U_0 A^{-1}$ and $U'_2 = B^{-1} U_2$ with $A, B \in G_2$ carrying polarizations $M_a, M_b \in \mathrm{Alt}_q(\mathbb{F}_2)$, and set $Z_j = \{0, \dots, q-1\} \setminus S_j$ for $j \in \{1, 2\}$. Existence of $M'_1 \in \mathrm{Alt}_q(\mathbb{F}_2)$ satisfying $\Phi(W(M')) = \Phi(W(M))$ holds if and only if $\Phi(H_{S_1} A H_{S_1}) \Phi(U_1) \Phi(H_{S_2} B H_{S_2}) \in N_-$ (in which case $M'_1$ is uniquely determined as its bottom-left block). Writing $\Phi(H_{S_1} A H_{S_1}) = \begin{pmatrix} A_1 & B_1 \\ C_1 & E_1 \end{pmatrix}$ and $\Phi(H_{S_2} B H_{S_2}) = \begin{pmatrix} A_2 & B_2 \\ C_2 & E_2 \end{pmatrix}$ gives $B_1 = D_{S_1} M_a D_{S_1}$, $B_2 = D_{S_2} M_b D_{S_2}$, $A_1 = I_q \oplus D_{S_1} M_a \bar D_{S_1}$, $A_2 = I_q \oplus D_{S_2} M_b \bar D_{S_2}$, $C_2 = \bar D_{S_2} M_b \bar D_{S_2}$, and $E_2 = I_q \oplus \bar D_{S_2} M_b D_{S_2}$. Equating the top block row of the triple product to $(I_q, 0)$ gives $\beta = (A_1 \oplus B_1 M_1) B_2 \oplus B_1 E_2 = 0$ and $\alpha = (A_1 \oplus B_1 M_1) A_2 \oplus B_1 C_2 = I_q$. Specifically, $\beta_{B,*} = 0$ forces $M^{(b)}_{BB} = M^{(b)}_{BI} = 0$ and $\beta_{*,A} = 0$ forces $M^{(a)}_{AA} = M^{(a)}_{IA} = 0$. Thus $B_1$ and $B_2$ vanish outside $I \times I$, forcing $B_1 C_2 = 0$ because $I \cap (A \cup Z) = \emptyset$. Expanding $\alpha = (A_1 \oplus B_1 M_1) A_2 = I_q$ and $\beta_{II} = 0$ produces four jointly equivalent constraints. First, $M^{(a)}_{AB} = M^{(a)}_{AZ} = 0$ and $M^{(b)}_{BA} = M^{(b)}_{BZ} = 0$. Second, $M^{(a)}_{II} = M^{(b)}_{II} = K \in \mathrm{Alt}_\nu(\mathbb{F}_2)$ with $K M^{(1)}_{II} = 0$, forming a subspace isomorphic to $\mathrm{Alt}_{\nu - \rho_I(U_1)}(\mathbb{F}_2)$. Third, $M^{(a)}_{IB} = K M^{(1)}_{IB}$, $M^{(b)}_{IA} = K M^{(1)}_{IA}$, and $M^{(b)}_{IZ} = M^{(a)}_{IZ} \oplus K M^{(1)}_{IZ}$ with $M^{(a)}_{IZ} \in \mathbb{F}_2^{\nu \times \zeta}$ free. Fourth, $M^{(a)}_{Z_1 Z_1} \in \mathrm{Alt}_{q - \mu_1}(\mathbb{F}_2)$ and $M^{(b)}_{Z_2 Z_2} \in \mathrm{Alt}_{q - \mu_2}(\mathbb{F}_2)$ remain completely free. Counting independent parameters gives [(5.3)](#eq-s2-nonloc).

For (iii), write $M'_j = \begin{pmatrix} 0 & v_j^\top \\ v_j & A_j \end{pmatrix}$ in $(\{r\}, Z)$ blocks ($v_j \in \mathbb{F}_2^{q-1}$, $A_j \in \mathrm{Alt}_{q-1}(\mathbb{F}_2)$) and compose the factors of $W(M')$ from right to left. Each gate $\Phi(U_{M'_j})$ fixes $a$, adds $v_j^\top a_Z$ to $b_r$, and adds $a_r v_j \oplus A_j a_Z$ to $b_Z$, while each intervening $\Phi(H^{(r)})$ swaps $a_r \leftrightarrow b_r$. On $(a_r, 0_Z, b_r, 0_Z)^\top$, $U_{M'_j}$ acts after $s - j$ Hadamard swaps, adding $\bigl(\bigoplus_{s - j \text{ even}} v_j\bigr) a_r \oplus \bigl(\bigoplus_{s - j \text{ odd}} v_j\bigr) b_r$ to $b_Z$. Matching $\Phi(W(M))$ requires both parity sums to match their target values, leaving $(s - 1)(q - 1)$ free bits in $(v_0, \dots, v_s)$. On $(0, a_Z, 0_r, 0_Z)^\top$, the final wire-$r$ outputs $(a_r^{\mathrm{out}}, b_r^{\mathrm{out}})$ depend solely on those fixed parity sums, while the final $b_Z$-output has the form $\bigl(\bigoplus_{j=0}^s A_j \oplus Q_{\mathrm{comm}}(v_0, \dots, v_s)\bigr) a_Z$. Because $\Phi(W(M'))$ and $\Phi(W(M))$ both lie in $\mathrm{O}^+(2q, \mathbb{F}_2)$, preserving the bilinear symplectic pairing forces $Q_{\mathrm{comm}}(v) \oplus Q_{\mathrm{comm}}(v^{\mathrm{ref}})$ to be symmetric, while agreement on $(a_r^{\mathrm{out}}, b_r^{\mathrm{out}})$ cancels $a_r^{\mathrm{out}} b_r^{\mathrm{out}}$ inside $Q_{\mathrm{std}}$, forcing the diagonal of $\bigl(\bigoplus_j (A_j \oplus A^{\mathrm{ref}}_j)\bigr) \oplus Q_{\mathrm{comm}}(v) \oplus Q_{\mathrm{comm}}(v^{\mathrm{ref}})$ to vanish identically. Hence each choice of $(A_1, \dots, A_s) \in \mathrm{Alt}_{q-1}(\mathbb{F}_2)^s$ uniquely determines $A_0 \in \mathrm{Alt}_{q-1}(\mathbb{F}_2)$, proving [(5.4)](#eq-singlewire-s-seam).

For (iv), set $U_+(X) = \begin{pmatrix} I & X \\ 0 & I \end{pmatrix}$ and $L_-(Y) = \begin{pmatrix} I & 0 \\ Y & I \end{pmatrix}$. Condition $\Phi(W(M')) = \Phi(H^{\otimes q})$ is equivalent to $U_+(M'_0) L_-(M'_1) U_+(M'_2) = L_-(M'_3)$, which expands as $\begin{pmatrix} I \oplus M'_0 M'_1 & M'_0 \oplus M'_2 \oplus M'_0 M'_1 M'_2 \\ M'_1 & I \oplus M'_1 M'_2 \end{pmatrix} = \begin{pmatrix} I & 0 \\ M'_3 & I \end{pmatrix}$. This forces $M'_3 = M'_1$, $M'_0 M'_1 = 0$, $M'_1 M'_2 = 0$, and $M'_0 = M'_2 \in \ker(\cdot M'_1) \cong \mathrm{Alt}_{q - \mathrm{rank}(M'_1)}(\mathbb{F}_2)$, whose sum yields [(5.5)](#eq-s3-full-index).

For (v), conjugating $U_{0_q, x_r F(x_Z)}$ by $H^{(r)}$ yields the controlled permutation $|x_r, x_Z\rangle \mapsto |x_r \oplus F(x_Z), x_Z\rangle$. Requiring $U'_1 = (H^{(r)} U_{0_q, x_r F} H^{(r)}) U_1 (H^{(r)} U_{0_q, x_r F'} H^{(r)}) \in G_t$ forces constant wire-$r$ shift $F(x_Z \oplus a_{1,Z}) \oplus F'(x_Z) = \mathrm{const}$ (solved modulo constant by $F' = \tau_{a_{1,Z}} F \in \mathrm{RM}(t-1, n)$) and phase $R_1(x_Z) \oplus F(x_Z \oplus a_{1,Z}) D_1(x_Z) \oplus x_r D_1(x_Z) \in \mathrm{RM}(t, q)$, which holds if and only if $F(\cdot \oplus a_{1,Z}) D_1 \in \mathrm{RM}(t, n)$. Each outer gate coset modulo $\mathcal{H}_{\widetilde H^{(r)}}$ has a representative $U_{0_q, x_r F(x_Z)}$ unique up to adding a constant to $F$, since [(2.4)](#eq-seam-stab) removes the shift, the $x_r$-independent phase, and any constant multiple of $x_r$. Because translation $F \mapsto F(\cdot \oplus a_{1,Z})$ is a linear automorphism of $\mathrm{RM}(t-1, n)$ fixing the constant subspace $\mathbb{F}_2 \cdot 1 \subseteq \ker(L_{D_1})$ (as $1 \cdot D_1 = D_1 \in \mathrm{RM}(t-1, n) \subseteq \mathrm{RM}(t, n)$), the surviving subspace $\{F \in \mathrm{RM}(t-1, n) : F(\cdot \oplus a_{1,Z}) D_1 \in \mathrm{RM}(t, n)\}$ has dimension $D_{t-1, n} - \mathrm{rank}(L_{D_1})$. Quotienting by constants while the two local stabilizers act freely on the outer gates (which fix $U'_1$ uniquely by cancellation) gives [(5.6)](#eq-s2-all-degree-index). When $t \ge 2$, every affine function $F \in \mathrm{RM}(1, n)$ satisfies $\deg(F D_1) \le 1 + (t - 1) = t$, so $\mathrm{RM}(1, n) \subseteq \ker(L_{D_1})$ and $D_{t-1, n} - 1 - \mathrm{rank}(L_{D_1}) \ge \dim \mathrm{RM}(1, n) - 1 = n = q - 1$, proving $\mathcal{I}_{\mathrm{nonloc}}(I_N, U_1, I_N) \ge 2^{q - 1}$ (for instance, at $q = 5, t = 3, r = 0$ and $U_1 = \mathrm{CCZ}_{0,1,2}$, one has $\mathrm{rank}(L_{D_1}) = 1$ and $512$ nonlocal classes). Retaining the shift $a_{1,Z}$ in the degree test for a specified $F$ remains essential, as shown at $q = 6$, $r = 0$, $t = 4$, $a_{1,Z} = e_1$, $F = x_1 x_2 x_3$, and $D_1 = x_1 x_4 x_5$, where $\deg(F D_1) = 5 > 4$ while $F(\cdot \oplus e_1) D_1 \equiv 0$ and the perturbation survives. $\blacksquare$

<a id="sec-tied-collapse"></a>

### 5.2. Tied-library gauge collapse vs. survival

Let $\mathcal{L} = (U_1, \dots, U_{m_{\mathrm{lib}}}) \in G_t^{m_{\mathrm{lib}}}$ ($t \ge 1$) be an unknown ordered library and $\mathcal{M} = \{w_1, \dots, w_K\}$ a menu of mixed words $W_p(\mathcal{L}) = w_{p,0}(\mathcal{L}) \widetilde H_{S_{p,1}} w_{p,1}(\mathcal{L}) \cdots \widetilde H_{S_{p, s_p}} w_{p, s_p}(\mathcal{L})$. Define the total parity incidence matrix $B_{\mathrm{tot}} \in \mathbb{F}_2^{K \times m_{\mathrm{lib}}}$ by $(B_{\mathrm{tot}})_{p,j} = \pi_j(w_p) \bmod 2$ (total parity across all blocks of $w_p$) and the tied gauge fiber $\mathcal{E}(\mathcal{L}, \mathcal{M}) = \{ \mathcal{L}' \in G_t^{m_{\mathrm{lib}}} : W_p(\mathcal{L}') = W_p(\mathcal{L})\ \forall p \}$.

<a id="thm-parity-obstruction"></a>

**Theorem 5.2 (Universal multi-seam parity obstruction).** *If $0 \ne c \in \ker(B_{\mathrm{tot}}) \subseteq \mathbb{F}_2^{m_{\mathrm{lib}}}$, then $\mathcal{L}' = ((-1)^{c_1} U_1, \dots, (-1)^{c_{m_{\mathrm{lib}}}} U_{m_{\mathrm{lib}}}) \ne \mathcal{L}$ satisfies $W_p(\mathcal{L}') = W_p(\mathcal{L})$ for all $p = 1, \dots, K$. Hence $\mathrm{rank}(B_{\mathrm{tot}}) = m_{\mathrm{lib}}$ is necessary for complete gauge collapse at every $\mathcal{L} \in G_t^{m_{\mathrm{lib}}}$.*

*Proof.* Replacing each $U_j$ by $(-1)^{c_j} U_j$ multiplies $W_p(\mathcal{L})$ by $(-1)^{\sum_{j=1}^{m_{\mathrm{lib}}} c_j \pi_j(w_p)} = (-1)^{(B_{\mathrm{tot}} c)_p} = 1$, while $c \ne 0$ ensures $\mathcal{L}' \ne \mathcal{L}$ because every $U_j$ is nonzero. $\blacksquare$

<a id="thm-tied-fibers"></a>

**Theorem 5.3 (Exact algebraic equations for 1-gate and 2-gate tied gauge fibers).** *Fix $q \ge 1$, $t \ge 1$, and $S \subseteq \{0, \dots, q-1\}$ ($\mu = |S| \ge 1$).*

(i) *(Single-gate tied pair $\{U \widetilde H_S U\}$, $U = U_{a,P} \in G_t$):* One has $U' \widetilde H_S U' = U \widetilde H_S U$ ($U' \in G_t$) if and only if $U' = V U$ with $V = U_{(c_S, c_Z), \langle c_S, y_S\rangle_2 \oplus R_Z(y_Z)} \in \mathcal{H}_{\widetilde H_S}$ satisfying

<a id="eq-tied-pair-eq"></a>

$$
P(x_S, x_Z) \oplus P(x_S \oplus c_S, x_Z \oplus c_Z) = R_Z(x_Z \oplus a_Z) \oplus R_Z(x_Z \oplus c_Z) \oplus \langle c_S, a_S\rangle_2 \tag{5.7}
$$

for all $(x_S, x_Z) \in V$. Global sign $V = -I_N$ ($R_Z \equiv 1, c = 0$) always survives. At $t = 2$ and $S = \{0, \dots, q-1\}$, $\mathcal{E}(U, \{U \widetilde H^{\otimes q} U\}) = \{\pm U\}$ if and only if $\{c \in \ker(M_P) : Q_{M_P}(c) \oplus \langle \ell_P \oplus a, c\rangle_2 = 0\} = \{0\}$ (automatic when $\mathrm{rank}(M_P) = q$), where $P(x) = p_0 \oplus \langle \ell_P, x\rangle_2 \oplus Q_{M_P}(x)$.

(ii) *(Two-gate commutant survival $\{U_1 \widetilde H_S U_2,\ U_1 U_2\}$):* For all $(U_1, U_2) \in G_t^2$, the exact gauge fiber is the free orbit of the Hadamard centralizer $C_{G_t}(H_S) = \{ V \in \mathcal{H}_{\widetilde H_S} : H_S V H_S = V \}$, consisting of [(2.4)](#eq-seam-stab) with $b_S = c_S$ and $|c_S|_2 = 0$, of cardinality $|C_{G_t}(H_S)| = 2^{q - 1 + D_{t, q-\mu}}$.

(iii) *(Shift-fixed-point survival vs. collapse $\{U_1 \widetilde H_S U_2,\ U_1 \widetilde H_S U_1 U_2\}$):* $(U'_1, U'_2)$ lies in the fiber if and only if $U'_2 = V U_2$ and $U'_1 = U_1 (H_S V^{-1} H_S)$ where $V = U_{0_q, R_Z} X_{(c_S, 0_Z)} \in \mathcal{H}_{\widetilde H_S}$ ($b_S = 0_S, c_Z = 0_Z$) satisfies

<a id="eq-shift-fixed-rz"></a>

$$
R_Z(x_Z \oplus a_{1,Z}) = P_1(x) \oplus P_1(x \oplus (c_S, 0_Z)) \oplus \langle c_S, x_S\rangle_2 \oplus |c_S|_2 \qquad (\forall x = (x_S, x_Z) \in V). \tag{5.8}
$$

Surviving $c_S \in \mathbb{F}_2^S$ form a linear subspace of even-weight vectors ($|c_S|_2 = 0$ for all $t \ge 1$), each uniquely determining $R_Z \in \mathrm{RM}(t, q-\mu)$, with $c_S = 0_S \iff V = I_N$ and $c_S = 0_S \Rightarrow R_Z \equiv 0$. Whenever $\mu = 1$ (for all $t \ge 1$) or $t = 1$ (for all $\mu \ge 1$), necessarily $c_S = 0_S$ and $|\mathcal{E}| = 1$. At $t = 2$, [(5.8)](#eq-shift-fixed-rz) holds if and only if $M_{SS}^{(1)} c_S = c_S$ (forcing $|c_S|_2 = c_S^\top M_{SS}^{(1)} c_S = 0$), fixing $R_Z(x_Z) = P_1(c_S, 0_Z) \oplus P_1(0_q) \oplus \langle M_{ZS}^{(1)} c_S, x_Z \oplus a_{1,Z}\rangle_2 \in \mathrm{RM}(1, q-\mu)$. In particular, nontrivial survival with $R_Z \not\equiv 0$ occurs at $\mu \ge 2$ ($q = 2, S = \{0,1\}, U_1 = \mathrm{CZ}_{0,1}, V = -X_0 X_1$ has $R_Z \equiv 1$, while $q = 3, S = \{0,1\}, U_1 = Z_0 \mathrm{CZ}_{0,1} \mathrm{CZ}_{0,2}, V = X_0 X_1 Z_2$ has $R_Z(x_2) = x_2$).

(iv) *(Outer-tied two-seam failure $\{U_1 \widetilde H^{(r)} U_2 \widetilde H^{(r)} U_1\}$):* At $t = 2$ and any $q \ge 2$, every pair $(U_1, U_2) \in G_2^2$ has exact fiber size $|G_2| = 2^{q + D_{2,q}}$ because $\frac{1}{2} \widetilde H^{(r)} \mathrm{CZ}_{r,s} \widetilde H^{(r)} = \mathrm{CNOT}_{s \to r} \in \mathrm{GL}_q(\mathbb{F}_2)$ normalizes $G_2$.

*Proof.* For (i), $U' \widetilde H_S U' = U \widetilde H_S U$ holds if and only if $U' = V U = U(H_S V^{-1} H_S)$ for $V \in \mathcal{H}_{\widetilde H_S}$ parameterized by [(2.4)](#eq-seam-stab). Since $H_S V^{-1} H_S = U_{(0_S, c_Z), R_Z}^{-1} X_{(b_S, 0_Z)} Z_{(c_S, 0_Z)} = U_{(b_S, c_Z), \langle c_S, y_S\rangle_2 \oplus R_Z(y_Z \oplus c_Z)}$ has shift $(b_S, c_Z)$ while $U^{-1} V U$ has shift $(c_S, c_Z)$, equality forces $b_S = c_S$. Equating the phase of $U^{-1} V U$, namely $P(x) \oplus P(x \oplus c) \oplus \langle c_S, x_S \oplus a_S\rangle_2 \oplus R_Z(x_Z \oplus a_Z)$, to $\langle c_S, x_S\rangle_2 \oplus R_Z(x_Z \oplus c_Z)$ cancels $\langle c_S, x_S\rangle_2$ and leaves [(5.7)](#eq-tied-pair-eq). At $S = \{0, \dots, q-1\}$ ($Z = \emptyset$), $R_Z$ is constant and cancels in $R_Z \oplus R_Z$, so at $t = 2$ the condition reads $\langle \ell_P \oplus a, c\rangle_2 \oplus Q_{M_P}(c) \oplus c^\top M_P x = 0$ for all $x$, equivalently $M_P c = 0$ and $Q_{M_P}(c) \oplus \langle \ell_P \oplus a, c\rangle_2 = 0$.

For (ii), $U'_1 \widetilde H_S U'_2 = U_1 \widetilde H_S U_2$ holds if and only if $U'_2 = V U_2$ and $U'_1 = U_1 (H_S V^{-1} H_S)$ with $V \in \mathcal{H}_{\widetilde H_S}$. Adding $U'_1 U'_2 = U_1 U_2$ forces $H_S V^{-1} H_S V = I_N$, i.e. $H_S V H_S = V$. Writing [(2.4)](#eq-seam-stab) gives $H_S V H_S = (-1)^{\langle b_S, c_S\rangle_2} X_{(b_S, 0_Z)} Z_{(c_S, 0_Z)} U_{(0_S, c_Z), R_Z}$, matching $V$ if and only if $b_S = c_S$ and $|c_S|_2 = 0$. Multiplying choices gives $2^{\mu - 1} 2^{q - \mu} 2^{D_{t, q-\mu}}$.

For (iii), surviving shifts form a linear subspace of even-weight vectors even when the induced phase map $c_S \mapsto R_Z$ is nonlinear. Substituting $U'_2 = V U_2$ and $U'_1 = U_1 (H_S V^{-1} H_S)$ into $U'_1 \widetilde H_S U'_1 U'_2 = U_1 \widetilde H_S U_1 U_2$ and canceling $U_1$ on left and $U_2$ on right yields $(H_S V^{-1} H_S) \widetilde H_S U_1 (H_S V^{-1} H_S) V = \widetilde H_S U_1$. Because $(H_S V^{-1} H_S) \widetilde H_S = \widetilde H_S V^{-1}$, canceling $\widetilde H_S$ leaves $U_1^{-1} V U_1 = (H_S V^{-1} H_S) V$. Equating shifts $(c_S, c_Z) = (b_S \oplus c_S, 0_Z)$ forces $b_S = 0_S$ and $c_Z = 0_Z$. Hence $V = U_{0_q, R_Z} X_{(c_S, 0_Z)}$ and $H_S V^{-1} H_S = U_{0_q, R_Z} Z_{(c_S, 0_Z)}$ (since $U_{0_q, R_Z}^{-1} = U_{0_q, R_Z}$ commutes with $H_S$), giving

$$
(H_S V^{-1} H_S) V |x\rangle = (-1)^{\langle c_S, x_S \oplus c_S\rangle_2} |x_S \oplus c_S, x_Z\rangle = (-1)^{\langle c_S, x_S\rangle_2 \oplus |c_S|_2} |x_S \oplus c_S, x_Z\rangle,
$$

as $R_Z(x_Z)$ cancels itself. Meanwhile $U_1^{-1} V U_1 |x\rangle = (-1)^{P_1(x) \oplus P_1(x \oplus (c_S, 0_Z)) \oplus R_Z(x_Z \oplus a_{1,Z})} |x \oplus (c_S, 0_Z)\rangle$. Equating phases gives [(5.8)](#eq-shift-fixed-rz). Evaluating [(5.8)](#eq-shift-fixed-rz) at $x$ and at $x \oplus (c_S, 0_Z)$ leaves the left-hand side $R_Z(x_Z \oplus a_{1,Z})$ unchanged while XORing the right-hand sides cancels $P_1(x) \oplus P_1(x \oplus (c_S, 0_Z))$ and $|c_S|_2$, yielding $0 = \langle c_S, c_S\rangle_2 = |c_S|_2$ at every degree $t \ge 1$. Setting $x_S = 0_S$ fixes $R_Z(x_Z) = P_1(0_S, x_Z \oplus a_{1,Z}) \oplus P_1(c_S, x_Z \oplus a_{1,Z}) \oplus |c_S|_2 \in \mathrm{RM}(t, q-\mu)$ uniquely from $c_S$. Setting $c_S = 0_S$ yields $R_Z \equiv 0$ and $V = I_N$, and conversely $V = I_N$ forces $c_S = 0_S$. The converse $R_Z \equiv 0 \Rightarrow c_S = 0_S$ fails in general. At $q = t = 2$, $S = \{0,1\}$, $a_1 = 0_2$, $P_1(x) = x_0 x_1 \oplus x_0$, and $c_S = (1,1)$, one has $P_1(x) \oplus P_1(x \oplus c_S) = x_0 \oplus x_1$ and $|c_S|_2 = 0$, so [(5.8)](#eq-shift-fixed-rz) holds with $R_Z \equiv 0$ while $V = X_0 X_1 \ne I_4$. Moreover, if $c_1, c_2 \in \mathbb{F}_2^S$ satisfy [(5.8)](#eq-shift-fixed-rz) with $R_1, R_2$, adding the $c_1$-equation at $x$ to the $c_2$-equation at $x \oplus (c_1, 0_Z)$ yields the $(c_1 \oplus c_2)$-equation with $R_{12} = R_1 \oplus R_2 \oplus \langle c_1, c_2\rangle_2$ (using $|c_1 \oplus c_2|_2 = |c_1|_2 \oplus |c_2|_2$), proving additive closure of the surviving shift subspace in $\mathbb{F}_2^S$. Because the cross term $\langle c_1, c_2\rangle_2$ can be nonzero (for instance, on three active wires with $P_1 = x_0 x_1 \oplus x_1 x_2 \oplus x_2 x_0$, both $(1,1,0)$ and $(0,1,1)$ satisfy $M_{SS}^{(1)} c_S = c_S$ with inner product $1$), the induced map $c_S \mapsto R_Z$ is generally affine-quadratic in $c_S$. When $\mu = 1$ ($S = \{r\}$) and $c_S = e_r$, expanding $P_1(x_r, x_Z) = A(x_Z) \oplus x_r B(x_Z)$ turns the right-hand side of [(5.8)](#eq-shift-fixed-rz) into $B(x_Z) \oplus x_r \oplus 1$, whose nontrivial $x_r$-dependence contradicts the left-hand side for all $t \ge 1$. When $t = 1$, $P_1(x) \oplus P_1(x \oplus (c_S, 0_Z))$ is constant in $x_S$, forcing $c_S = 0_S$. At $t = 2$, $P_1(x) \oplus P_1(x \oplus (c_S, 0_Z)) = P_1(c_S, 0_Z) \oplus P_1(0_q) \oplus x_S^\top M_{SS}^{(1)} c_S \oplus \langle M_{ZS}^{(1)} c_S, x_Z\rangle_2$, forcing $M_{SS}^{(1)} c_S = c_S$ and hence $|c_S|_2 = c_S^\top M_{SS}^{(1)} c_S = 0$ by alternatingness.

For (iv), $H^{(r)}(\mathcal{H}_{\widetilde H^{(r)}} \cap G_2) H^{(r)} \subseteq G_2$ and $H^{(r)} \mathrm{CZ}_{r,s} H^{(r)} = \mathrm{CNOT}_{s \to r} \in \mathrm{GL}_q(\mathbb{F}_2) \le N_{\mathrm{Cl}_q(\mathbb{R})}(G_2)$. Since $\mathcal{H}_{\widetilde H^{(r)}} \cap G_2$ and $\{\mathrm{CZ}_{r,s} : s \ne r\}$ generate $G_2$, every operator in $H^{(r)} G_2 H^{(r)}$ lies in $\langle G_2, \mathrm{GL}_q(\mathbb{F}_2)\rangle \le N_{\mathrm{Cl}_q(\mathbb{R})}(G_2)$. For any $U'_1 \in G_2$, $U'_1 \widetilde H^{(r)} U'_2 \widetilde H^{(r)} U'_1 = U_1 \widetilde H^{(r)} U_2 \widetilde H^{(r)} U_1$ has the unique solution $U'_2 = C_L U_2 C_R$, where $C_L = H^{(r)} (U'_1)^{-1} U_1 H^{(r)}$ and $C_R = H^{(r)} U_1 (U'_1)^{-1} H^{(r)}$. Factor $U'_2 = (C_L U_2 C_L^{-1})(C_L C_R)$. Since $C_L \in N_{\mathrm{Cl}_q(\mathbb{R})}(G_2)$, we have $C_L U_2 C_L^{-1} \in G_2$. Moreover, every $U = U_{a,P} \in G_2$ satisfies $U^2 = U_{0_q, P(\cdot) \oplus P(\cdot \oplus a)} \in G_1$, and since $G_1 \trianglelefteq G_2$ and $G_1 \subseteq \mathcal{H}_{\widetilde H^{(r)}}$, we obtain $(U'_1)^{-1} U_1^2 (U'_1)^{-1} = ((U'_1)^{-1} U_1^2 U'_1)(U'_1)^{-2} \in G_1$, whence $C_L C_R = H^{(r)} (U'_1)^{-1} U_1^2 (U'_1)^{-1} H^{(r)} \in G_1 \subset G_2$. Thus $U'_2 \in G_2$ is uniquely determined by $U'_1 \in G_2$, giving fiber size $|G_2|$. $\blacksquare$

<a id="thm-tied-collapse"></a>

**Theorem 5.4 (Complete multi-gate tied-library collapse and seam peeling).** *Let $\mathcal{L} = (U_1, \dots, U_{m_{\mathrm{lib}}}) \in G_t^{m_{\mathrm{lib}}}$ ($q \ge 1, t \ge 1$) be an unknown library without external anchors.*

(i) *For all $q \ge 1, t \ge 1$, and $S \subseteq \{0, \dots, q-1\}$, each of the three two-word tied menus*
- $\mathcal{M}_1 = \{ U \widetilde H_S U,\ U \widetilde H_S U \widetilde H_S U \}$ ($m_{\mathrm{lib}} = 1$),
- $\mathcal{M}_2 = \{ U_1 \widetilde H_S U_2,\ U_1 \widetilde H_S U_2 \widetilde H_S U_1 \}$ ($m_{\mathrm{lib}} = 2$),
- $\mathcal{M}_3 = \{ U_1 U_2,\ U_1 \widetilde H_S U_1 U_2 \}$ ($m_{\mathrm{lib}} = 2$)

*has trivial gauge fiber $|\mathcal{E}| = 1$ across every library instance (hence adding $U_1 \widetilde H_S U_2$ to $\mathcal{M}_3$ is redundant). Furthermore, for arbitrary seam pairs $S_1, S_2 \subseteq \{0, \dots, q-1\}$, the three-word menu $\mathcal{M}_4 = \{ U_1 \widetilde H_{S_1} U_2,\ U_1 \widetilde H_{S_2} U_2,\ U_1 \widetilde H_{S_1} U_1 U_2 \}$ ($m_{\mathrm{lib}} = 2$) achieves universal collapse ($|\mathcal{E}(\mathcal{L}, \mathcal{M}_4)| = 1$ for every $\mathcal{L} \in G_t^2$) if and only if $t = 1$ or $|S_1 \cap S_2| \le 1$.*

(ii) *Let $\mathcal{M} = \mathcal{M}_{\mathrm{pin}} \cup \{w_1, \dots, w_K\}$ consist of a collapse sub-menu $\mathcal{M}_{\mathrm{pin}}$ from (i) pinning a pure library word $v_0$ (whose parity row or pinned pure-word block has rank $r_0 \ge 0$) together with mixed words $w_p = u_p \widetilde H_S v_0$ ($1 \le p \le K$) whose pure left subwords $u_1, \dots, u_K$ have parity incidence matrix $B \in \mathbb{F}_2^{K \times m_{\mathrm{lib}}}$. Whenever the parity matrix augmented by the pinned pure-word rows has full rank $m_{\mathrm{lib}}$ (in particular whenever $\mathrm{rank}(B) = m_{\mathrm{lib}}$), one has $\mathcal{E}(\mathcal{L}, \mathcal{M}) = \{\mathcal{L}\}$ for every $\mathcal{L} \in G_t^{m_{\mathrm{lib}}}$. Selecting $m_{\mathrm{lib}} - r_0$ independent mixed rows (beyond the $r_0$ pinned pure rows), anchored single-seam probing [[11](#ref-yang16)] recovers each selected $U_{u_p}$ across $\widetilde H_S$ in $Q_{\mathrm{adapt}}^*(q; \emptyset, S; t) = q + D_{t, q-\mu} + (2^\mu - 1) D_{t-1, q-\mu}$ adaptive or $2^\mu(q + D_{t, q-\mu})$ predetermined scalar queries (Theorem [4.4](#thm-interior) at $S_1 = \emptyset, S_2 = S$, excluding acquisition of $U_{v_0}$), and top-down Reed–Muller shift peeling [[11](#ref-yang16)] reconstructs $(a_j, P_j)_{j=1}^{m_{\mathrm{lib}}}$ uniquely.*

*Proof.* For (i), in $\mathcal{M}_1 = \{W_1 = U \widetilde H_S U,\ W_2 = U \widetilde H_S U \widetilde H_S U\}$, invertibility of $W_1 \widetilde H_S$ recovers $U = (W_1 \widetilde H_S)^{-1} W_2$ uniquely. In $\mathcal{M}_2 = \{W_1 = U_1 \widetilde H_S U_2,\ W_2 = U_1 \widetilde H_S U_2 \widetilde H_S U_1\}$, $U_1 = (W_1 \widetilde H_S)^{-1} W_2$ and $U_2 = (U_1 \widetilde H_S)^{-1} W_1$ are unique. In $\mathcal{M}_3 = \{W_1 = U_1 U_2,\ W_2 = U_1 \widetilde H_S U_1 U_2\}$, direct right cancellation gives $W_2 W_1^{-1} = U_1 \widetilde H_S$, whence $U_1 = W_2 W_1^{-1} \widetilde H_S^{-1}$ and $U_2 = U_1^{-1} W_1$ are unique for every $S \subseteq \{0, \dots, q-1\}$.

For $\mathcal{M}_4 = \{W_1, W_2, W_3\}$, if $S_1 = \emptyset$ then $\widetilde H_{S_1} = I_N$ gives $U_1 = W_3 W_1^{-1}$ and $U_2 = U_1^{-1} W_1$ (and $|S_1 \cap S_2| = 0 \le 1$). Assume $S_1 \ne \emptyset$. If $t = 1$, Theorem [5.3](#thm-tied-fibers)(iii) applied to $\{W_1, W_3\}$ immediately forces $V = I_N$. For $t \ge 2$, Theorem [5.3](#thm-tied-fibers)(iii) on $\{W_1, W_3\}$ sets $V = U_{0_q, R_{Z_1}} X_{(c_{S_1}, 0_{Z_1})}$ ($b_{S_1} = 0_{S_1}, c_{Z_1} = 0_{Z_1}$) with even weight $|c_{S_1}|_2 = 0$, while agreement on $\{W_1, W_2\}$ forces $H_{S_1} V^{-1} H_{S_1} = H_{S_2} V^{-1} H_{S_2}$, equivalently $H_{S_1 \triangle S_2} V H_{S_1 \triangle S_2} = V$. Writing $A = S_1 \setminus S_2$, $B = S_2 \setminus S_1$, and $I = S_1 \cap S_2$, commutation with $H_{A \cup B}$ equates the $X$-shift and $Z$-phase of $V$ on $A$. Because $b_{S_1} = 0_{S_1}$, this forces $c_A = 0_A$ (and renders $R_{Z_1}$ independent of $B$), confining the support of $c_{S_1}$ to $I$. Since $|c_{S_1}|_2 = 0$, having $|I| \le 1$ forces $c_{S_1} = 0_{S_1}$ and hence $R_{Z_1} \equiv 0, V = I_N$. Conversely, if $t \ge 2$ and $|S_1 \cap S_2| \ge 2$, select distinct wires $i, j \in S_1 \cap S_2$ and set $U_1 = \mathrm{CZ}_{i,j} \in G_t$, $U_2 = I_N$, and $V = -X_i X_j \in \mathcal{H}_{\widetilde H_{S_1}}$. Then $c_{S_1} = e_i \oplus e_j$ satisfies [(5.8)](#eq-shift-fixed-rz) with $R_{Z_1} \equiv 1$, and $V$ commutes with $H_{S_1 \triangle S_2}$ because $\{i,j\} \cap (S_1 \triangle S_2) = \emptyset$, yielding the distinct partner $(U_1 (H_{S_1} V^{-1} H_{S_1}), V U_2) \in \mathcal{E}(\mathcal{L}, \mathcal{M}_4)$.

For (ii), $\mathcal{M}_{\mathrm{pin}} \subseteq \mathcal{M}$ reconstructs $U_{v_0} \in G_t$ (and any other pinned pure words contributing $r_0$ independent parity rows) without external gates. Choosing $m_{\mathrm{lib}} - r_0$ mixed words $w_p = u_p \widetilde H_S v_0$ whose rows complete those $r_0$ rows to an invertible square submatrix $B_* \in \mathrm{GL}_{m_{\mathrm{lib}}}(\mathbb{F}_2)$ (taking $m_{\mathrm{lib}}$ rows of $B$ when $r_0 = 0$), right-action unpeeling of $U_{v_0}$ and anchored single-seam minimax recovery [[11](#ref-yang16)] (matching Theorem [4.4](#thm-interior) at $S_1 = \emptyset, S_2 = S$) extract $(A_{u_p}, Q_{u_p})$ for each selected mixed row. Top-down Reed–Muller shift peeling [[11](#ref-yang16)] then solves $a = B_*^{-1} A_*$ and peels layers $d = t, \dots, 0$ via $B_*^{-1}$ to determine every $(a_j, P_j)$. $\blacksquare$

---

<a id="sec-scope"></a>

## 6. Scope boundaries and open problems

The complexity and gauge theorems in Sections [3](#sec-known-support)–[5](#sec-tied) adopt deterministic worst-case identification with observable global sign under exact scalar oracle access to flat Weyl chart entries. In Section [3](#sec-known-support), chart magnitudes on $\mathcal{S}$ equal the known positive scalar $2^{(h+k)/2}$ (which can be irrational, as in $q = k = 1, h = 0$ with $W = H$ giving $K_H(u,x) = \sqrt{2}(-1)^{ux}\mathbf{1}_{u=x}$) and divide out before reading the sign bit. Throughout Sections [4](#sec-twoseam) and [5](#sec-tied), circuit words multiply unscaled partial Hadamard layers $\widetilde H_S$ and signed phase translations from static-degree libraries $\mathcal{L} \in G_t^{m_{\mathrm{lib}}}$, so every chart entry is an exact signed integer under scaled-orthogonal evolution ($W^\top W = 2^h I_N$).

Three research directions remain open beyond the static-degree fixed-seam regime resolved here. First, characterizing sample complexity and Weyl chart compilation when gates permute wires non-affinely and compose hierarchically into circuits whose phase degree grows with depth ($2^L$-style Toffoli trees [[11](#ref-yang16)]) falls outside static $G_t$ libraries. Second, bridging exact integer Weyl probes to noisy finite-shot physical measurements via balanced dual-rail estimators requires separate sample-variance bounds. Third, lifting static multi-seam gauge classification from binary qubits to odd-prime Heisenberg–Weyl atlases and multi-evidence holographic registers [[10](#ref-yang15), [9](#ref-yang14)] remains a distinct structural program.

Subsequent releases in the Dual-Rail Carrier Program extend several of these directions beyond the static-degree fixed-seam setting. Companion Release 23 [[12](#ref-yang23)] develops cubic Weyl-chart compilation, quadratic-width invariants, and dual-rail collision-defect bounds. Companion Release 29 [[13](#ref-yang29)] classifies cubic $T$-count isotropy floors via binary self-dual codes and establishes measurement-free internal Hadamard seam rigidity. Companion Release 31 [[14](#ref-yang31)] generalizes multi-layer nonlocal gauge fibers to continuous dark-superposition and reconvergent-DAG architectures.

---

<a id="sec-formal"></a>

## 7. Formal mechanization and reproducibility

<a id="sec-kernel"></a>

### 7.1. Pure-core Lean 4 kernel development

Selected algebraic components of this release are mechanized in pure core Lean 4 pinned to `leanprover/lean4:v4.35.0` inside [`lean/multiseam/`](../lean/multiseam/), with zero external packages, zero `mathlib`, zero `sorry`, zero `native_decide`, and zero `Classical.choice`. Across the four library modules `MultiSeam.SumsetGL` (21), `MultiSeam.F2Gaussian` (34), `MultiSeam.Collapse` (67), and `MultiSeam.Extras` (6), the axiom audit [`axcheck.lean`](../lean/multiseam/axcheck.lean) recorded in [`axcheck.log`](../lean/multiseam/axcheck.log) verifies all **128** exported theorems strictly within `{propext, Quot.sound}`: **29** axiom-free declarations, **11** depending on `[propext]` only, **14** depending on `[Quot.sound]` only, and **74** depending on `[propext, Quot.sound]`. For public edition `v1.0.3`, a clean rebuild under `leanprover/lean4:v4.35.0` added `m2_unique_all_q` and `m3_two_word_unique_all_q` to `MultiSeam.Collapse` and verified all **128** declarations in `axcheck.log` byte-identically.

Table 2 lists the exact correspondence between manuscript statements and kernel-verified declarations, distinguishing complete mechanized theorems from algebraic ingredients, supporting identities, finite witnesses, a separate all-wire sign-ambiguous menu formalized in `MultiSeam.Collapse`, and clauses proved in the text and checked in Python.

<a id="tab-lean-crosswalk"></a>

**Table 2:** Theorem-to-Lean crosswalk (128 audited declarations). Module names carry the prefix `MultiSeam.`. Axiom codes: `0` = axiom-free, `P` = `[propext]`, `Q` = `[Quot.sound]`, `PQ` = `[propext, Quot.sound]`.

| Paper Result | Coverage | Module | Verified Kernel Declarations | Ax. |
|---|---|---|---|---|
| Lem. [3.2](#lem-gl-sumset), normal form | Complete | `SumsetGL` | `diagRankMat_in_GL_sumset_all_m`, `conj_GL_sumset_all_m` | PQ |
| Thm. [3.3](#thm-trichotomy)(ii), $m=1$ | Ingredient | `SumsetGL` | `gl1_singleton_no_sumset` | PQ |
| Lem. [3.2](#lem-gl-sumset), full closure | Complete | `F2Gaussian` | `gaussian_rank_factorization`, `all_mat_in_GL_sumset` | PQ |
| Elementary $\mathbb{F}_2$ ops | Supporting | `F2Gaussian` | `swapMat_invertible`, `elimColMat_invertible`, `elimRowMat_invertible` | PQ |
| Thm. [5.1](#thm-nonlocal-index)(i), untied | Supporting | `Collapse` | `untied_pauli_seam_intertwine_all_q`, `untied_seam_gauge_action_all_q` | PQ |
| Thm. [5.1](#thm-nonlocal-index)(iv), $s=3, q=2$ | Witness | `Collapse` | `s3_full_seam_non_power2_witness_q2` (2 equalities, non-Pauli CZ) | PQ |
| Thm. [5.4](#thm-tied-collapse)(i), $\mathcal{M}_1$–$\mathcal{M}_3$ | Complete | `Collapse` | `tied_pair_triple_unique_all_q`, `m2_unique_all_q`, `m3_two_word_unique_all_q`, `right_anchored_one_seam_peel_all_q` | PQ |
| Pure + all singleton seams | Separate menu | `Collapse` | `commutant_single_wire_all_q`, `pure_plus_all_wires_collapse_all_q` (menu $\{U_1 U_2\} \cup \{U_1 \widetilde H_{\{r\}} U_2\}$, up to simultaneous sign) | PQ |
| Thm. [5.3](#thm-tied-fibers)(iv), outer-tied | Construction | `Collapse` | `cz_hadamard_wire_all_q`, `hadamard_wire_cz_all_q`, `outer_tied_two_seam_gauge_all_q` (distinct CZ/CNOT partner) | PQ |
| Thm. [5.2](#thm-parity-obstruction), parity | Complete | `Extras` | `execSeamWord_flipSign_all_q_m`, `parity_kernel_obstruction_all_m` | PQ |
| Thm. [5.3](#thm-tied-fibers)(iii), $\mu=1$ or $t=1$ | Complete (under [(5.8)](#eq-shift-fixed-rz)) | `Extras` | `mu_one_shift_fixed_collapse_all_q_t`, `t_one_shift_fixed_collapse_all_q` | PQ |
| Prop. [4.1](#prop-twoseam-chart), right act. | Supporting | `Extras` | `weylChart_phaseGate_right_all_q`, `two_seam_right_action_all_q` | PQ |
| Text-proved clauses | Text + replay | — | Lem. [3.1](#lem-canon-supp), Thm. [3.3](#thm-trichotomy) minimax bounds, Thm. [4.3](#thm-bruhat) Bruhat/joint $(r,k)$, Thms. [4.4](#thm-interior)–[4.5](#thm-right-anchored) query optima, Thm. [5.1](#thm-nonlocal-index)(ii)–(v) index counts, Thm. [5.3](#thm-tied-fibers)(i)–(ii) fibers, Thm. [5.4](#thm-tied-collapse)(i) $\mathcal{M}_4$ threshold and (ii) peeling. | n/a |

<a id="sec-replay"></a>

### 7.2. Exact arithmetic replays

<a id="fact-replays"></a>

**Fact 7.1 (Finite exact replay certificates).** Every finite exhaustive enumeration, Bruhat and joint $(r,k)$ cardinality check, four-geometry minimax dynamic program, and deterministic seeded multi-seam reconstruction summarized in Table 3 is certified over exact integers and $\mathbb{F}_2$ without randomized approximation.

Three standalone standard-library Python scripts under [`verification/`](../verification/) (`replay_known_support_sumset.py`, `replay_twoseam_bruhat.py`, and `replay_nonlocal_tied_collapse.py`, sharing exact helpers in `multiseam_common.py`) reproduce Table 3 against the frozen LF-encoded logs `KNOWN_SUPPORT_SUMSET_RESULTS.out`, `TWOSEAM_BRUHAT_RESULTS.out`, and `NONLOCAL_TIED_COLLAPSE_RESULTS.out` after LF newline normalization, with zero `.pyc` emission.

<a id="tab-replays"></a>

**Table 3:** Exact stdlib-only Python verification replays, separating exhaustive enumerations from deterministic seeded reconstructions.

| Replay Suite | Verified Scope (Exhaustive vs. Seeded) | Exact Outcome |
|---|---|---|
| [`replay_known_support_sumset.py`](../verification/replay_known_support_sumset.py) | Exhaustive $\mathrm{GL}_m + \mathrm{GL}_m = \mathrm{Mat}_m$ ($m=2,3$) + seeded $m=4..12$ all ranks; exhaustive non-canonical $q=3$ $\mathrm{rank}(L_{22})=1$ ($L_{22}=\begin{pmatrix}0&1\\0&0\end{pmatrix}$); exhaustive $q=2$ fixed schedules | 528 exhaustive + 81 seeded decompositions exact; $6/16$ orthogonal; all $8{,}008$ 10-sets fail, $11$-set passes, $k=1 \mapsto 6$ |
| [`replay_twoseam_bruhat.py`](../verification/replay_twoseam_bruhat.py) | Exhaustive Prop. [4.1](#prop-twoseam-chart) and Rem. [4.2](#rem-pauli-left) ($128 \times 2 \times 64$); exhaustive Thm. [4.3](#thm-bruhat) ($q=2..4$ Bruhat, $548$ joint $(r,k)$ cases $q=1..3$, $q=3$ image); seeded full-table Thm. [4.4](#thm-interior) ($6 \times 4$ instances, $q=3..7$); seeded all-$t$ Thm. [4.5](#thm-right-anchored)(iii) ($35+100$ instances); exhaustive all-4-$S_2$ $q=2$ DP | $3{,}200$ chart entries and $128 \times 2 \times 64$ Pauli signs exact; $548$ joint $(r,k)$ counts exact, $456 < 40{,}320$; full $2^q$ truth-table pred+adapt recovery exact; all-$t$ single-wire exact; all-4-$S_2$ DP $(7,16)/(6,10)/(6,10)/(7,12)$, masks $1/480/480/248$, depth-6 tree $128/128$ |
| [`replay_nonlocal_tied_collapse.py`](../verification/replay_nonlocal_tied_collapse.py) | Exhaustive Thm. [5.1](#thm-nonlocal-index) ($s=3$ indices, $q=3$ $S=\{0\}$ quad quotient, all-degree $s=2$ index over $22$ $q=4,5$ trials + $q=5, t=3$ CCZ + $q=6, t=4$ witness); exhaustive Thm. [5.3](#thm-tied-fibers) ($q=2,3$ fibers, 2-word $\mathcal{M}_3$, $q=3$ $\mathcal{M}_4$ threshold); seeded Thm. [5.4](#thm-tied-collapse)(ii) square + augmented-rank peeling | Full-seam $s=3$: $\{2:3, 3:15, 4:162\}$; quad-quotient fiber $128$ ($16$ nonlocal); $q=5, t=3$ CCZ $1{,}024/2{,}048 \mapsto 512$ classes; $4{,}096$ $q=2$ pairs ($8/4$, $1/\{1,2\}$, $1$, 2-word $\mathcal{M}_3=1$, $64$); $q=3$ $\mathcal{M}_4$ ($64/64$ at $t=1$, $54/64$ at $t=2,3$); $m_{\mathrm{lib}}=4, q=4, t=3$ square and $K=5 \mapsto 3$ mixed-row peeling exact |

---

## Authorship, Availability, and Provenance

Won Chul Yang developed the dual-rail carrier program, $T_0$ pointed-zero framework, negation geometry, socle-differential carry, twisted-tower class, and Weyl–Clifford atlas foundations cited across Companion Releases 2–16 [[1](#ref-yang2)–[11](#ref-yang16)]. The known-support sumset trichotomy, two-seam Bruhat and minimax characterization, nonlocal multi-seam index formulas, tied-library collapse theorems, core Lean 4 library, exact Python replays, and manuscript were developed collaboratively with AI assistance for proof engineering, verification, and editing, with the author taking responsibility for the manuscript. Public edition `v1.0.3` (2027) extends edition `v1.0.2` with the exact joint Bruhat-rank and support-codimension law in Theorem [4.3](#thm-bruhat)(iii), all-degree single-wire right-anchored complexity in Theorem [4.5](#thm-right-anchored)(iii), self-contained lower-bound and depth-6 certificates across all four second seams in Theorem [4.5](#thm-right-anchored)(iv), the exact all-degree single-wire index formula in Theorem [5.1](#thm-nonlocal-index)(v), the universal even-weight lemma in Theorem [5.3](#thm-tied-fibers)(iii), the two-word menu $\mathcal{M}_3$, sharp $\mathcal{M}_4$ intersection threshold, and augmented-rank peeling in Theorem [5.4](#thm-tied-collapse), clarified scalar versus integer oracle scope in Section [6](#sec-scope), expanded citations [[19](#ref-kimpark97), [22](#ref-nrs01), [24](#ref-wolfson53), [25](#ref-zelinsky54)], repaired full-table interior and four-seam Python replays, and an expanded `leanprover/lean4:v4.35.0` audit (`axcheck.log`, `128/128` declarations). The work has not undergone independent human peer review. Correspondence may be sent to [`wcy0969@gmail.com`](mailto:wcy0969@gmail.com).

Manuscript and artifacts, Concept DOI [10.5281/zenodo.25030085](https://doi.org/10.5281/zenodo.25030085).  
Repository: [github.com/ycmath/weyl-chart-multiseam-gauges](https://github.com/ycmath/weyl-chart-multiseam-gauges)  
Series hub: [github.com/ycmath/dual-rail-carrier-program](https://github.com/ycmath/dual-rail-carrier-program)

---

## References

1. <a id="ref-yang2"></a>W. C. Yang, *The Cohomological Price of NOT*, Dual-Rail Carrier Program, Companion Release 2, Zenodo (2026). Concept DOI [10.5281/zenodo.21774597](https://doi.org/10.5281/zenodo.21774597). [github.com/ycmath/cohomological-price-of-not](https://github.com/ycmath/cohomological-price-of-not).
2. <a id="ref-yang3"></a>W. C. Yang, *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry*, Dual-Rail Carrier Program, Companion Release 3, Zenodo (2026). Concept DOI [10.5281/zenodo.21800031](https://doi.org/10.5281/zenodo.21800031). [github.com/ycmath/finite-energy-epistemic-logic](https://github.com/ycmath/finite-energy-epistemic-logic).
3. <a id="ref-yang4"></a>W. C. Yang, *The Price of NOT on D4*, Dual-Rail Carrier Program, Companion Release 4, Zenodo (2026). Concept DOI [10.5281/zenodo.21800033](https://doi.org/10.5281/zenodo.21800033). [github.com/ycmath/price-of-not-on-d4](https://github.com/ycmath/price-of-not-on-d4).
4. <a id="ref-yang6"></a>W. C. Yang, *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*, Dual-Rail Carrier Program, Companion Release 6, Zenodo (2026). Concept DOI [10.5281/zenodo.21866741](https://doi.org/10.5281/zenodo.21866741). [github.com/ycmath/dual-rail-crown](https://github.com/ycmath/dual-rail-crown).
5. <a id="ref-yang8"></a>W. C. Yang, *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*, Dual-Rail Carrier Program, Companion Release 8, Zenodo (2026). Concept DOI [10.5281/zenodo.21868927](https://doi.org/10.5281/zenodo.21868927). [github.com/ycmath/demorgan-degree-three-no-go](https://github.com/ycmath/demorgan-degree-three-no-go).
6. <a id="ref-yang9"></a>W. C. Yang, *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*, Dual-Rail Carrier Program, Companion Release 9, Zenodo (2026). Concept DOI [10.5281/zenodo.21869439](https://doi.org/10.5281/zenodo.21869439). [github.com/ycmath/carry-bidegree-decoupling](https://github.com/ycmath/carry-bidegree-decoupling).
7. <a id="ref-yang10"></a>W. C. Yang, *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*, Dual-Rail Carrier Program, Companion Release 10, Zenodo (2026). Concept DOI [10.5281/zenodo.21869871](https://doi.org/10.5281/zenodo.21869871). [github.com/ycmath/carry-qec-distinct-siblings](https://github.com/ycmath/carry-qec-distinct-siblings).
8. <a id="ref-yang11"></a>W. C. Yang, *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*, Dual-Rail Carrier Program, Companion Release 11, Zenodo (2026). Concept DOI [10.5281/zenodo.21870654](https://doi.org/10.5281/zenodo.21870654). [github.com/ycmath/carrier-r-flip](https://github.com/ycmath/carrier-r-flip).
9. <a id="ref-yang14"></a>W. C. Yang, *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*, Dual-Rail Carrier Program, Companion Release 14, Zenodo (2026). Concept DOI [10.5281/zenodo.22069704](https://doi.org/10.5281/zenodo.22069704). [github.com/ycmath/onehot-assembly-dichotomy](https://github.com/ycmath/onehot-assembly-dichotomy).
10. <a id="ref-yang15"></a>W. C. Yang, *From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, $\mathbb{F}_4$ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography*, Dual-Rail Carrier Program, Companion Release 15, Zenodo (2026). Concept DOI [10.5281/zenodo.24722511](https://doi.org/10.5281/zenodo.24722511). [github.com/ycmath/dual-rail-weyl-clifford-atlas](https://github.com/ycmath/dual-rail-weyl-clifford-atlas).
11. <a id="ref-yang16"></a>W. C. Yang, *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart*, Dual-Rail Carrier Program, Companion Release 16, Zenodo (2026). Concept DOI [10.5281/zenodo.24722581](https://doi.org/10.5281/zenodo.24722581). [github.com/ycmath/weyl-chart-boundary-identification](https://github.com/ycmath/weyl-chart-boundary-identification).
12. <a id="ref-yang23"></a>W. C. Yang, *Cubic Weyl-Chart Compilation and Collision Defect in Dual-Rail Operator Holography*, Dual-Rail Carrier Program, Companion Release 23, Zenodo (2026). Concept DOI [10.5281/zenodo.25265366](https://doi.org/10.5281/zenodo.25265366). [github.com/ycmath/cubic-weyl-dual-rail-defect](https://github.com/ycmath/cubic-weyl-dual-rail-defect).
13. <a id="ref-yang29"></a>W. C. Yang, *Self-Dual Code Classification of Cubic T-Count Floors and Measurement-Free Hadamard Seam Rigidity*, Dual-Rail Carrier Program, Companion Release 29, Zenodo (2026). Concept DOI [10.5281/zenodo.25457840](https://doi.org/10.5281/zenodo.25457840). [github.com/ycmath/seam-isotropy-self-dual-cubic](https://github.com/ycmath/seam-isotropy-self-dual-cubic).
14. <a id="ref-yang31"></a>W. C. Yang, *Deterministic Algebraic Superposition, Multi-Layer Nonlocal Gauge Fibers, Active Reconvergent DAG Extraction, and Rational Locality-Conditioning Separation*, Dual-Rail Carrier Program, Companion Release 31, Zenodo (2026). Concept DOI [10.5281/zenodo.25457844](https://doi.org/10.5281/zenodo.25457844). [github.com/ycmath/superposition-edroh-dag-transport](https://github.com/ycmath/superposition-edroh-dag-transport).
15. <a id="ref-ag04"></a>S. Aaronson and D. Gottesman, *Improved simulation of stabilizer circuits*, Phys. Rev. A **70** (2004), 052328. DOI [10.1103/PhysRevA.70.052328](https://doi.org/10.1103/PhysRevA.70.052328).
16. <a id="ref-carlet21"></a>C. Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press (2021), Sec. 4.1 and Sec. 5.2. DOI [10.1017/9781108606806](https://doi.org/10.1017/9781108606806).
17. <a id="ref-dd03"></a>J. Dehaene and B. De Moor, *The Clifford group, stabilizer states, and linear and quadratic operations over $\mathrm{GF}(2)$*, Phys. Rev. A **68** (2003), 042318. DOI [10.1103/PhysRevA.68.042318](https://doi.org/10.1103/PhysRevA.68.042318).
18. <a id="ref-kanerva09"></a>P. Kanerva, *Hyperdimensional computing: An introduction to computing in distributed representation with high-dimensional random vectors*, Cogn. Comput. **1** (2009), no. 2, 139–159. DOI [10.1007/s12559-009-9009-8](https://doi.org/10.1007/s12559-009-9009-8).
19. <a id="ref-kimpark97"></a>D. S. Kim and Y.-H. Park, *Gauss sums for orthogonal groups over a finite field of characteristic two*, Acta Arith. **82** (1997), no. 4, 331–357. DOI [10.4064/aa-82-4-331-357](https://doi.org/10.4064/aa-82-4-331-357).
20. <a id="ref-low09"></a>R. A. Low, *Learning and testing algorithms for the Clifford group*, Phys. Rev. A **80** (2009), 052314. DOI [10.1103/PhysRevA.80.052314](https://doi.org/10.1103/PhysRevA.80.052314).
21. <a id="ref-ms77"></a>F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland Mathematical Library **16**, North-Holland (1977), Ch. 13, 370–405. Chapter DOI [10.1016/S0924-6509(08)70538-5](https://doi.org/10.1016/S0924-6509(08)70538-5).
22. <a id="ref-nrs01"></a>G. Nebe, E. M. Rains, and N. J. A. Sloane, *The invariants of the Clifford groups*, Des. Codes Cryptogr. **24** (2001), no. 1, 99–122. DOI [10.1023/A:1011233615437](https://doi.org/10.1023/A:1011233615437).
23. <a id="ref-plate95"></a>T. A. Plate, *Holographic reduced representations*, IEEE Trans. Neural Netw. **6** (1995), no. 3, 623–641. DOI [10.1109/72.377968](https://doi.org/10.1109/72.377968).
24. <a id="ref-wolfson53"></a>K. G. Wolfson, *An ideal-theoretic characterization of the ring of all linear transformations*, Amer. J. Math. **75** (1953), no. 2, 358–386. DOI [10.2307/2372458](https://doi.org/10.2307/2372458).
25. <a id="ref-zelinsky54"></a>D. Zelinsky, *Every linear transformation is a sum of nonsingular ones*, Proc. Amer. Math. Soc. **5** (1954), no. 4, 627–630. DOI [10.1090/S0002-9939-1954-0062728-7](https://doi.org/10.1090/S0002-9939-1954-0062728-7).
