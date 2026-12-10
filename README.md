# Multi-Seam Weyl-Chart Minimax Complexity, Symplectic Bruhat Stratification, and Tied-Library Nonlocal Gauge Collapse

**Won Chul Yang** — public edition v1.0 (2026) *(AI-collaborative release)*

DOI: [10.5281/zenodo.25030085](https://doi.org/10.5281/zenodo.25030085)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards). Companion #17, sequel to [#15 (`dual-rail-weyl-clifford-atlas`, DOI: `10.5281/zenodo.24722511`)](https://doi.org/10.5281/zenodo.24722511) and [#16 (`weyl-chart-boundary-identification`, DOI: `10.5281/zenodo.24722581`)](https://doi.org/10.5281/zenodo.24722581).  
**Lean Toolchain:** `leanprover/lean4:v4.35.0` (core Lean 4 only — **no mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`**)

---

## Overview

Companion #16 (`weyl-chart-boundary-identification`) established native Weyl-chart execution of degree-$t$ phase-polynomial words, optimal $m(q + D_{t,q})$ deep boundary identification, quadratic path observability, and the single-Hadamard mixing dichotomy, leaving open three structural problems on known-support Clifford schedules, general multi-seam skeletons, and nonlocal/tied Hadamard gauges. This repository resolves all three problems across arbitrary wire counts $q \ge 1$ and Boolean degrees $t \ge 1$:

1. **Known-Support Minimax Trichotomy & Constructive $\mathrm{GL}_m$ Sumset (`MultiSeam.SumsetGL`, `MultiSeam.F2Gaussian`):**  
   For unrestricted signed real Cliffords on any balanced affine support $\mathcal{S} = \{(u,x) : Mu \oplus Nx = b\}$ of codimension $0 \le k \le q$ ($m = q - k$), canonical coordinate reduction maps orthogonality $W^\top W = 2^h I_N$ to $C = C_S \oplus L_{22}^\top \in \mathrm{GL}_m(\mathbb{F}_2)$. Constructive Gaussian factorization and four atomic invertible block pairs $(Z_i, D_i, B_i, T_i)$ prove $\mathrm{GL}_m(\mathbb{F}_2) + \mathrm{GL}_m(\mathbb{F}_2) = \mathrm{Mat}_m(\mathbb{F}_2)$ for every $m \ge 2$, yielding the exact adaptive-vs-predetermined minimax trichotomy:
   - $k = q$ ($m = 0$): $Q_{\mathrm{nonadapt}}^* = Q_{\mathrm{adapt}}^* = D_{2,q}$;
   - $k = q - 1$ ($m = 1$): $Q_{\mathrm{nonadapt}}^* = Q_{\mathrm{adapt}}^* = D_{2,q+1} - 1$ (forced by $\mathrm{GL}_1(\mathbb{F}_2) = \{I_1\}$);
   - $0 \le k \le q - 2$ ($m \ge 2$): $Q_{\mathrm{nonadapt}}^* = D_{2,2q-k} = Q_{\mathrm{adapt}}^* + 1$ (strict one-query adaptive advantage).

2. **Two-Seam Bruhat Stratification & Interior/Right-Anchored Query Optima (`MultiSeam.Extras`, Python Replays):**  
   For fixed two-seam skeletons $W = U_1 \widetilde H_{S_1} U_2 \widetilde H_{S_2} U_3$ partitioned chronologically into $(I, A, B, Z) = (S_1 \cap S_2,\ S_1 \setminus S_2,\ S_2 \setminus S_1,\ (S_1 \cup S_2)^c)$:
   - Exact chart expansions for arbitrary $U_1, U_2, U_3 \in G_t$ and Pauli left-action reduction;
   - Complete parabolic double-coset Bruhat stratification $P_Z \backslash \mathrm{O}^+(2q, \mathbb{F}_2) / P_Z$ ($\mathrm{rank}(\beta_W) = \alpha + \beta + \mathrm{rank}(M^{(2)}_{II})$), realizable Weyl support codimensions $k \in [0, \mu_\cup] \cap (\alpha + \beta + 2\mathbb{Z})$, and closed-form full-seam symplectic image size ($456 < 720$ at $q = 3$);
   - Exact minimax adaptive and predetermined scalar-query bounds for outer-anchored $U_2 \in G_t$ across all $(q, S_1, S_2, t)$, plus right-anchored $(U_1, U_2)$ quotients, full-support $D_{2,q} + 2q - 1$ single-wire recovery at $t = 2$, and adaptive ternary compression ($Q_{\mathrm{adapt}}^* = 6 < 7 < 10 = Q_{\mathrm{nonadapt}}^*$ at $q = 2, t = 2$).

3. **Untied Nonlocal Multi-Seam Indices & Tied-Library Anchorless Collapse (`MultiSeam.Collapse`, `MultiSeam.Extras`):**  
   - **Untied $s$-seam nonlocal equivalence indices:** Closed-form index formulas $\mathcal{I}_{\mathrm{nonloc}}(U) = |\mathcal{E}(U)| / \prod_{j=1}^s |\mathcal{H}_{\widetilde H_{S_j}}|$ at $t = 2$ for arbitrary $s = 2$ overlaps ($2^{\nu\zeta + \binom{\nu - \rho_I(U_1)}{2}}$), arbitrary $s$-step single-wire chains ($2^{(s-1)(q-1)}$), full-seam $s = 3$ Coxeter-type counts $\{2: 3,\ 3: 15,\ 4: 162\}$, and high-degree $t \ge 2$ collapse when $\deg(F D_1) > t$.
   - **Tied-library collapse vs. survival:** Universal parity-kernel sign obstruction $\ker(B_{\mathrm{tot}}) \ne 0$; exact fiber equations for single-gate tied pairs, commutant survival $C_{G_t}(H_S)$, shift-fixed-point survival vs. collapse ($\mu = 1$ or $t = 1$ forces collapse; $\mu \ge 2, t \ge 2$ admits nontrivial $R_Z$), and outer-tied $U_1 \widetilde H^{(r)} U_2 \widetilde H^{(r)} U_1$ controlled-NOT survival of size $|G_2|$; complete anchorless gauge collapse ($|\mathcal{E}| = 1$) across four canonical tied menus and arbitrary-$m_{\mathrm{lib}}$ multi-seam peeling via $\widetilde H_S$.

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
│       ├── axcheck.lean                    # #print axioms audit over all 126 theorems
│       ├── axcheck.log                     # Frozen axiom audit log (0 Classical.choice)
│       └── MultiSeam/
│           ├── SumsetGL.lean               # GL_m normal form, diagonal atom sumsets, m=1 no-go
│           ├── F2Gaussian.lean             # Constructive F_2 Gaussian factorization & GL_m+GL_m=Mat_m
│           ├── MultiSeamCollapse.lean      # Untied s-seam indices, tied collapse, CNOT survival
│           └── MultiSeamExtras.lean        # Parity obstruction, shift-fixed collapse, right action
├── verification/
│   ├── multiseam_common.py                 # Shared exact integer / F_2 Weyl-chart & Clifford helpers
│   ├── replay_known_support_sumset.py      # GL_m+GL_m=Mat_m (m<=12), L_22!=0/0, exhaustive q=2
│   ├── KNOWN_SUPPORT_SUMSET_RESULTS.out
│   ├── replay_twoseam_bruhat.py            # Chart expansions, Bruhat counts, q<=7 interior & DP
│   ├── TWOSEAM_BRUHAT_RESULTS.out
│   ├── replay_nonlocal_tied_collapse.py    # s=3 indices, q=2,3 fibers, m_lib=4 anchorless peeling
│   └── NONLOCAL_TIED_COLLAPSE_RESULTS.out
└── paper/
    ├── paper.md
    ├── paper.tex
    └── paper.pdf
```

---

## Lean 4 Kernel Summary (`v4.35.0`, Core-Only)

All **126 public theorems** across the four Lean modules compile with **zero warnings, zero `sorry`, zero `native_decide`, and zero `Classical.choice`**:

| Axiom Profile | Count | Representative Theorems |
|---|---:|---|
| **Strictly axiom-free** (`does not depend on any axioms`) | **29** | `MultiSeam.SumsetGL.xorFin_swap`, `MultiSeam.F2Gaussian.findPivot_some`, `MultiSeam.F2Gaussian.transMat_invol`, `MultiSeam.Collapse.pm1_xor`, `MultiSeam.Collapse.bdot_xor_left`, `MultiSeam.Collapse.transBV_invol` |
| **`[propext]` only** | **11** | `MultiSeam.F2Gaussian.idMat_eq_beqFin`, `MultiSeam.F2Gaussian.xorFin_split_zero`, `MultiSeam.F2Gaussian.swapIdx_invol`, `MultiSeam.Collapse.sumBV_mul_left`, `MultiSeam.Collapse.sumBV_mul_right`, `MultiSeam.Collapse.pow2_ne_zero` |
| **`[Quot.sound]` only** | **14** | `MultiSeam.SumsetGL.matMul_assoc`, `MultiSeam.F2Gaussian.transMat_mul`, `MultiSeam.F2Gaussian.eq_diag1Block_of_cleared`, `MultiSeam.Collapse.bxor_assoc`, `MultiSeam.Collapse.hadamardSet_symm` |
| **`[propext, Quot.sound]`** | **72** | `MultiSeam.SumsetGL.diagRankMat_in_GL_sumset_all_m`, `MultiSeam.F2Gaussian.gaussian_rank_factorization`, `MultiSeam.F2Gaussian.all_mat_in_GL_sumset`, `MultiSeam.Collapse.untied_seam_gauge_action_all_q`, `MultiSeam.Collapse.s3_full_seam_non_power2_witness_q2`, `MultiSeam.Collapse.tied_pair_triple_unique_all_q`, `MultiSeam.Collapse.outer_tied_two_seam_gauge_all_q`, `MultiSeam.Extras.parity_kernel_obstruction_all_m`, `MultiSeam.Extras.mu_one_shift_fixed_collapse_all_q_t`, `MultiSeam.Extras.two_seam_right_action_all_q` |
| **`Classical.choice` / `sorryAx` / `Lean.ofReduceBool`** | **0** | None |

---

## Reproduction Commands

```bash
# 1. Verify the core-only Lean 4.35.0 kernel and axiom profile
cd lean/multiseam
elan run leanprover/lean4:v4.35.0 lake build
elan run leanprover/lean4:v4.35.0 lake env lean axcheck.lean

# 2. Run the stdlib-only exact Python verification suite (zero .pyc emission)
cd ../../verification
python -B -X utf8 replay_known_support_sumset.py
python -B -X utf8 replay_twoseam_bruhat.py
python -B -X utf8 replay_nonlocal_tied_collapse.py

# 3. Compile the manuscript PDF in a temporary directory (3 passes)
mkdir -p /tmp/build_17 && cp ../paper/paper.tex /tmp/build_17/
cd /tmp/build_17
SOURCE_DATE_EPOCH=1767225600 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error paper.tex
SOURCE_DATE_EPOCH=1767225600 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error paper.tex
SOURCE_DATE_EPOCH=1767225600 FORCE_SOURCE_DATE=1 pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

---

## Companion Releases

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

Won Chul Yang (`wcy0969@gmail.com`), independent researcher (AI-collaborative release). The dual-rail carrier foundations, $T_0$ pointed-zero framework, negation geometry, socle-differential carry, twisted-tower class, and Weyl–Clifford atlas are the author's published program; the known-support sumset trichotomy, two-seam Bruhat and minimax characterization, nonlocal multi-seam index formulas, tied-library collapse theorems, core-only Lean 4 library `MultiSeam`, exact Python replay suite, and manuscript were developed collaboratively with AI assistance, with the Lean 4 kernel (`v4.35.0`, `[propext, Quot.sound]`) serving as the acceptance gate. Corrections are invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
