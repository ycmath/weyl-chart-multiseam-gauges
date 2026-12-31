# Multi-Seam Weyl-Chart Minimax Complexity, Symplectic Bruhat Stratification, and Tied-Library Nonlocal Gauge Collapse

**Won Chul Yang** — public edition v1.0.3 (2027) *(AI-collaborative release)*

DOI: [10.5281/zenodo.25030085](https://doi.org/10.5281/zenodo.25030085)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards). Companion #17, sequel to [#15 (`dual-rail-weyl-clifford-atlas`, DOI: `10.5281/zenodo.24722511`)](https://doi.org/10.5281/zenodo.24722511) and [#16 (`weyl-chart-boundary-identification`, DOI: `10.5281/zenodo.24722581`)](https://doi.org/10.5281/zenodo.24722581).  
**Lean Toolchain:** `leanprover/lean4:v4.35.0` (core Lean 4 only — **no mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`**)

---

## Overview

Companion #16 (`weyl-chart-boundary-identification`) established native Weyl-chart execution of degree-$t$ phase-polynomial words, optimal $m(q + D_{t,q})$ deep boundary identification, quadratic path observability, and the single-Hadamard mixing dichotomy, leaving open three structural problems on known-support Clifford schedules, general multi-seam skeletons, and nonlocal/tied Hadamard gauges. This repository resolves all three problems across arbitrary wire counts $q \ge 1$ and Boolean degrees $t \ge 1$:

1. **Known-Support Minimax Trichotomy & Constructive $\mathrm{GL}_m$ Sumset (`MultiSeam.SumsetGL`, `MultiSeam.F2Gaussian`):**  
   For unrestricted signed real Cliffords on any balanced affine support $\mathcal{S} = \{(u,x) : Mu \oplus Nx = b\}$ of codimension $0 \le k \le q$ ($m = q - k$), canonical coordinate reduction maps orthogonality $W^\top W = 2^h I_N$ to $C = C_S \oplus L_{22}^\top \in \mathrm{GL}_m(\mathbb{F}_2)$. Building on the Wolfson (1953) and Zelinsky (1954) existence theorem, constructive $\mathbb{F}_2$ Gaussian factorization and four atomic invertible block pairs $(Z_i, D_i, B_i, T_i)$ give a core-only Lean 4 proof of $\mathrm{GL}_m(\mathbb{F}_2) + \mathrm{GL}_m(\mathbb{F}_2) = \mathrm{Mat}_m(\mathbb{F}_2)$ for every $m \ge 2$, yielding the exact adaptive-vs-predetermined minimax trichotomy:
   - $k = q$ ($m = 0$): $Q_{\mathrm{nonadapt}}^* = Q_{\mathrm{adapt}}^* = D_{2,q}$;
   - $k = q - 1$ ($m = 1$): $Q_{\mathrm{nonadapt}}^* = Q_{\mathrm{adapt}}^* = D_{2,q+1} - 1$ (forced by $\mathrm{GL}_1(\mathbb{F}_2) = \{I_1\}$);
   - $0 \le k \le q - 2$ ($m \ge 2$): $Q_{\mathrm{nonadapt}}^* = D_{2,2q-k} = Q_{\mathrm{adapt}}^* + 1$ (strict one-query adaptive advantage).

2. **Two-Seam Bruhat Stratification & Interior/Right-Anchored Query Optima (`MultiSeam.Extras`, Python Replays):**  
   For fixed two-seam skeletons $W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$ partitioned chronologically into $(I, A, B, Z) = (S_1 \cap S_2,\ S_1 \setminus S_2,\ S_2 \setminus S_1,\ (S_1 \cup S_2)^c)$:
   - Exact chart expansions for arbitrary $U_1, U_2, U_3 \in G_t$ and Pauli left-action reduction;
   - Complete stabilizer double-coset Bruhat stratification $P_Z \backslash \mathrm{O}^+(2q, \mathbb{F}_2) / P_Z$ ($\mathrm{rank}(\beta_W) = \alpha + \beta + \mathrm{rank}(M^{(2)}_{II})$), exact joint Bruhat-rank and Weyl support-codimension law ($k \in \{r, r-2, \dots, r \bmod 2\}$ with exact left-polarization count $2^{\binom{q}{2}-\binom{r}{2}} A_r(r-k)$ for every fixed $M_2$), and closed-form full-seam symplectic image size ($456 < 40{,}320$ at $q = 3$);
   - Exact minimax adaptive and predetermined scalar-query bounds for outer-anchored $U_2 \in G_t$ (with known left stabilizer anchor $U_1 \in \mathcal{H}_{\widetilde H_{S_1}}$ and known $U_3 \in G_t$) across all $(q, S_1, S_2, t)$, plus right-anchored $(U_1, U_2)$ quotients, all-degree ($t \ge 1$) full-support single-wire recovery $Q_{\mathrm{adapt}}^* = Q_{\mathrm{nonadapt}}^* = D_{t,q-1} + 2D_{t-1,q-1} + q - 1$, and adaptive ternary compression at $q = 2, t = 2, S_1 = \{0,1\}$ with self-contained lower-bound subfamilies and depth-6 adaptive tree: $(Q_{\mathrm{adapt}}^*, Q_{\mathrm{nonadapt}}^*) = (6, 10)$ for $S_2 \in \{\{0\}, \{1\}\}$ (below $\log_2 128 = 7$), contrasted with $(7, 12)$ for $S_2 = \{0,1\}$ and $(7, 16)$ for $S_2 = \emptyset$.

3. **Untied Nonlocal Multi-Seam Indices & Tied-Library Anchorless Collapse (`MultiSeam.Collapse`, `MultiSeam.Extras`):**  
   - **Untied $s$-seam nonlocal equivalence indices:** Closed-form index formulas $\mathcal{I}_{\mathrm{nonloc}}(U) = |\mathcal{E}(U)| / \prod_{j=1}^s |\mathcal{H}_{\widetilde H_{S_j}}|$ at $t = 2$ for arbitrary $s = 2$ overlaps ($2^{\nu\zeta + \binom{\nu - \rho_I(U_1)}{2}}$), arbitrary $s$-step single-wire chains ($2^{(s-1)(q-1)}$), full-seam $s = 3$ identity-reference Coxeter counts $\{2: 3,\ 3: 15,\ 4: 162\}$, and exact all-degree ($t \ge 1$) single-wire index $\mathcal{I}_{\mathrm{nonloc}}(I_N, U_1, I_N) = 2^{D_{t-1,q-1} - 1 - \mathrm{rank}(L_{D_1})}$ (universal lower bound $\ge 2^{q-1}$ for $t \ge 2$, shifted exclusion $\deg(F(\cdot \oplus a_{1,Z}) D_1) > t$).
   - **Tied-library collapse vs. survival:** Universal parity-kernel sign obstruction $\ker(B_{\mathrm{tot}}) \ne 0$; exact fiber equations for single-gate tied pairs, commutant survival $C_{G_t}(H_S)$, shift-fixed-point survival vs. collapse (universal even-weight law $|c_S|_2 = 0$ for all $t \ge 1$; $\mu = 1$ or $t = 1$ forces collapse; $\mu \ge 2, t \ge 2$ admits nontrivial $R_Z$), and outer-tied $U_1 \widetilde H^{(r)} U_2 \widetilde H^{(r)} U_1$ controlled-NOT survival of size $|G_2|$; complete anchorless gauge collapse ($|\mathcal{E}| = 1$) across two-word menus $\mathcal{M}_1, \mathcal{M}_2, \mathcal{M}_3 = \{U_1 U_2, U_1 \widetilde H_S U_1 U_2\}$, sharp universal-collapse iff threshold ($t = 1$ or $|S_1 \cap S_2| \le 1$) for $\mathcal{M}_4$, and arbitrary-$m_{\mathrm{lib}}$ augmented-rank ($m_{\mathrm{lib}} - r_0$ mixed rows) multi-seam peeling via $\widetilde H_S$.

---

## Repository Layout

```text
weyl-chart-multiseam-gauges/
├── CITATION.cff
├── LICENSE
├── LICENSE-text
├── README.md
├── lean/
│   └── multiseam/
│       ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│       ├── lakefile.toml                   # Core Lean 4 only (zero external deps)
│       ├── MultiSeam.lean
│       ├── axcheck.lean                    # #print axioms audit over all 128 theorems
│       ├── axcheck.log                     # Frozen axiom audit log (0 Classical.choice)
│       └── MultiSeam/
│           ├── SumsetGL.lean               # GL_m normal form, diagonal atom sumsets, m=1 no-go
│           ├── F2Gaussian.lean             # Constructive F_2 Gaussian factorization & GL_m+GL_m=Mat_m
│           ├── MultiSeamCollapse.lean      # Untied s-seam indices, M1/M2/2-word M3 collapse, CNOT survival
│           └── MultiSeamExtras.lean        # Parity obstruction, shift-fixed collapse, right action
├── verification/
│   ├── multiseam_common.py                 # Shared exact integer / F_2 Weyl-chart & Clifford helpers
│   ├── replay_known_support_sumset.py      # GL_m+GL_m=Mat_m (m<=12), rank(L_22)=1, q=2 fixed schedules
│   ├── KNOWN_SUPPORT_SUMSET_RESULTS.out
│   ├── replay_twoseam_bruhat.py            # Chart/Pauli 128x2x64, joint (r,k), full-table 6x4, all-t 1-wire, all-4-S2 DP
│   ├── TWOSEAM_BRUHAT_RESULTS.out
│   ├── replay_nonlocal_tied_collapse.py    # s=3 indices, all-t s=2 formula, M3/M4 threshold, square + K=5->3 peeling
│   └── NONLOCAL_TIED_COLLAPSE_RESULTS.out
└── paper/
    ├── paper.md
    ├── paper.tex
    └── paper.pdf
```

---

## Lean 4 Kernel Summary (`v4.35.0`, Core-Only)

All **128 public theorems** across the four Lean modules (`SumsetGL` 21, `F2Gaussian` 34, `Collapse` 67, `Extras` 6) compile with **zero warnings, zero `sorry`, zero `native_decide`, and zero `Classical.choice`** (re-verified for `v1.0.3` from a clean `leanprover/lean4:v4.35.0` build with `axcheck.log` matching `128/128` byte-identically):

| Axiom Profile | Count | Representative Theorems |
|---|---:|---|
| **Strictly axiom-free** (`does not depend on any axioms`) | **29** | `MultiSeam.SumsetGL.xorFin_swap`, `MultiSeam.F2Gaussian.findPivot_some`, `MultiSeam.F2Gaussian.transMat_invol`, `MultiSeam.Collapse.pm1_xor`, `MultiSeam.Collapse.bdot_xor_left`, `MultiSeam.Collapse.transBV_invol` |
| **`[propext]` only** | **11** | `MultiSeam.F2Gaussian.idMat_eq_beqFin`, `MultiSeam.F2Gaussian.xorFin_split_zero`, `MultiSeam.F2Gaussian.swapIdx_invol`, `MultiSeam.Collapse.sumBV_mul_left`, `MultiSeam.Collapse.sumBV_mul_right`, `MultiSeam.Collapse.pow2_ne_zero` |
| **`[Quot.sound]` only** | **14** | `MultiSeam.SumsetGL.matMul_assoc`, `MultiSeam.F2Gaussian.transMat_mul`, `MultiSeam.F2Gaussian.eq_diag1Block_of_cleared`, `MultiSeam.Collapse.bxor_assoc`, `MultiSeam.Collapse.hadamardSet_symm` |
| **`[propext, Quot.sound]`** | **74** | `MultiSeam.SumsetGL.diagRankMat_in_GL_sumset_all_m`, `MultiSeam.F2Gaussian.gaussian_rank_factorization`, `MultiSeam.F2Gaussian.all_mat_in_GL_sumset`, `MultiSeam.Collapse.untied_seam_gauge_action_all_q`, `MultiSeam.Collapse.s3_full_seam_non_power2_witness_q2`, `MultiSeam.Collapse.tied_pair_triple_unique_all_q`, `MultiSeam.Collapse.m2_unique_all_q`, `MultiSeam.Collapse.m3_two_word_unique_all_q`, `MultiSeam.Collapse.outer_tied_two_seam_gauge_all_q`, `MultiSeam.Extras.parity_kernel_obstruction_all_m`, `MultiSeam.Extras.mu_one_shift_fixed_collapse_all_q_t`, `MultiSeam.Extras.two_seam_right_action_all_q` |
| **`Classical.choice` / `sorryAx` / `Lean.ofReduceBool`** | **0** | None |

---

## Reproduction Commands

```bash
# 1. Verify the core-only Lean 4.35.0 kernel and axiom profile
cd lean/multiseam
elan run leanprover/lean4:v4.35.0 lake build
elan run leanprover/lean4:v4.35.0 lake env lean axcheck.lean

# 2. Run the stdlib-only exact Python verification suite (zero .pyc emission; compare against LF-encoded .out logs after LF normalization)
cd ../../verification
python -B -X utf8 replay_known_support_sumset.py
python -B -X utf8 replay_twoseam_bruhat.py
python -B -X utf8 replay_nonlocal_tied_collapse.py

# 3. Compile the manuscript PDF in a temporary directory (3 passes)
mkdir -p /tmp/build_17 && cp ../paper/paper.tex /tmp/build_17/
cd /tmp/build_17
SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error paper.tex
SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error paper.tex
SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

---

## Subsequent Extensions & Companion Releases

Open directions from Section 6 of this release are developed further in subsequent Companion Releases:
- **#23** *Cubic Weyl-Chart Compilation and Collision Defect in Dual-Rail Operator Holography*:
  https://github.com/ycmath/cubic-weyl-dual-rail-defect (DOI: [10.5281/zenodo.25265366](https://doi.org/10.5281/zenodo.25265366)) — cubic Weyl-chart compilation, quadratic-width invariants, and dual-rail collision-defect bounds.
- **#29** *Self-Dual Code Classification of Cubic T-Count Floors and Measurement-Free Hadamard Seam Rigidity*:
  https://github.com/ycmath/seam-isotropy-self-dual-cubic (DOI: [10.5281/zenodo.25457840](https://doi.org/10.5281/zenodo.25457840)) — measurement-free internal Hadamard $T$-count floors and binary self-dual code classification.
- **#31** *Deterministic Algebraic Superposition, Multi-Layer Nonlocal Gauge Fibers, Active Reconvergent DAG Extraction, and Rational Locality-Conditioning Separation*:
  https://github.com/ycmath/superposition-edroh-dag-transport (DOI: [10.5281/zenodo.25457844](https://doi.org/10.5281/zenodo.25457844)) — continuous multi-layer dark-superposition gauge fibers and reconvergent-DAG extraction.

Earlier Companion Releases in the series:

- *Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart*:
  https://github.com/ycmath/weyl-chart-boundary-identification (DOI: 10.5281/zenodo.24722581) — direct parent release (#16).
- *From the Twisted Carry Defect to the Weyl–Clifford Operator Atlas: Central-Extension Realization, 𝔽₄ Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography*:
  https://github.com/ycmath/dual-rail-weyl-clifford-atlas (DOI: 10.5281/zenodo.24722511) — parent release (#15).
- *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*:
  https://github.com/ycmath/onehot-assembly-dichotomy (DOI: 10.5281/zenodo.22069704) (#14).
- *The Carrier R-Flip: One Degree-One, 2-Primary Obstruction with Three Faces*:
  https://github.com/ycmath/carrier-r-flip (DOI: 10.5281/zenodo.21870654) (#11).
- *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*:
  https://github.com/ycmath/carry-qec-distinct-siblings (DOI: 10.5281/zenodo.21869871) (#10).
- *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*:
  https://github.com/ycmath/carry-bidegree-decoupling (DOI: 10.5281/zenodo.21869439) (#9).
- *No Genuine Degree-Three De Morgan Cohomology of the Dual-Rail Carrier, in Either Characteristic*:
  https://github.com/ycmath/demorgan-degree-three-no-go (DOI: 10.5281/zenodo.21868927) (#8).
- *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*:
  https://github.com/ycmath/dual-rail-crown (DOI: 10.5281/zenodo.21866741) (#6).
- *The Price of NOT on D4* (Paper II):
  https://github.com/ycmath/price-of-not-on-d4 (DOI: 10.5281/zenodo.21800033) (#4).
- *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry* (Paper I):
  https://github.com/ycmath/finite-energy-epistemic-logic (DOI: 10.5281/zenodo.21800031) (#3).
- *The Cohomological Price of NOT*:
  https://github.com/ycmath/cohomological-price-of-not (DOI: 10.5281/zenodo.21774597) (#2).

---

## Authorship & Provenance

Won Chul Yang (`wcy0969@gmail.com`), independent researcher (AI-collaborative release). The dual-rail carrier foundations, $T_0$ pointed-zero framework, negation geometry, socle-differential carry, twisted-tower class, and Weyl–Clifford atlas are the author's published program; the known-support sumset trichotomy, two-seam Bruhat and minimax characterization, nonlocal multi-seam index formulas, tied-library collapse theorems, core-only Lean 4 library `MultiSeam`, exact Python replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) serving as the acceptance gate. Edition `v1.0.3` (2027-01-01) builds on `v1.0.2` by adding the exact joint Bruhat-rank / support-codimension law (Theorem 4.3(iii)), all-degree ($t \ge 1$) coincident-single-wire right-anchored complexity (Theorem 4.5(iii)), self-contained lower-bound subfamilies and an explicit depth-6 adaptive tree across all four $S_2 \subseteq \{0,1\}$ (Theorem 4.5(iv)), the exact all-degree single-wire nonlocal index formula (Theorem 5.1(v)), the universal even-weight shift lemma (Theorem 5.3(iii)), two-word menu $\mathcal{M}_3$, sharp $\mathcal{M}_4$ universal-collapse iff threshold, and augmented-rank peeling (Theorem 5.4), clarified scalar vs. integer oracle scope (Section 6), Wolfson (1953) / Kim–Park (1997) / Nebe–Rains–Sloane (2001) citations, full-table predetermined+adaptive interior and all-4-$S_2$ Python replays, and an expanded `leanprover/lean4:v4.35.0` audit (`128/128` declarations, `0 Classical.choice`, with accurate Table 2 crosswalk). Corrections are invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
