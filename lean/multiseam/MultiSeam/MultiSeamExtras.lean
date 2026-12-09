/-
  MultiSeam.MultiSeamExtras — Additional Pure Core Theorems for Companion #17:
  1. Universal multi-seam parity-kernel obstruction (Theorem 3.2, all q, m, K)
  2. Unconditional single-wire (mu = 1) shift-fixed collapse for ALL t >= 1 (Theorem 3.3(iii))
  3. Unconditional affine (t = 1) shift-fixed collapse for ALL S (Theorem 3.3(iii))
  4. Two-seam Weyl-chart right-action reduction over Int (Proposition 2.1)

  Core Lean 4 (v4.35.0) only: 0 mathlib, 0 sorry, 0 native_decide, 0 Classical.choice.
-/
import MultiSeam.MultiSeamCollapse

namespace MultiSeam.Extras

open MultiSeam.Collapse

/-! ### 1. Universal Multi-Seam Parity Obstruction (Theorem 3.2, all q, m, K) -/

inductive SeamWord (q m : Nat) : Type
  | gate : Fin m → SeamWord q m
  | seam : BV q → SeamWord q m
  | comp : SeamWord q m → SeamWord q m → SeamWord q m

def execSeamWord {q m : Nat} (L : Fin m → MatBV q) : SeamWord q m → MatBV q
  | .gate j     => L j
  | .seam S     => hadamardSet S
  | .comp w1 w2 => matMulBV (execSeamWord L w1) (execSeamWord L w2)

def wordParity {q m : Nat} : SeamWord q m → Fin m → Bool
  | .gate i,     j => Nat.beq i.1 j.1
  | .seam _,     _ => false
  | .comp w1 w2, j => xor (wordParity w1 j) (wordParity w2 j)

def flipSignLib {q m : Nat} (c : Fin m → Bool)
    (a : Fin m → BV q) (P : Fin m → BV q → Bool) : Fin m → MatBV q :=
  fun j => phaseGate (a j) (fun x => xor (c j) (P j x))

private theorem phaseGate_flip_sign {q : Nat} (σ : Bool) (a : BV q) (P : BV q → Bool) :
    phaseGate a (fun x => xor σ (P x)) = smulMatBV (pm1 σ) (phaseGate a P) := by
  funext y x
  dsimp [phaseGate, smulMatBV]
  cases beqBV y (bxor x a)
  · dsimp [cond]; exact (Int.mul_zero (pm1 σ)).symm
  · dsimp [cond]; exact pm1_xor σ (P x)

private theorem xorFin_and_natBeq : (m : Nat) → (c : Fin m → Bool) → (i : Fin m) →
    xorFin m (fun j => c j && Nat.beq i.1 j.1) = c i
  | 0,     _, i => Fin.elim0 i
  | m + 1, c, i => by
      dsimp [xorFin]
      by_cases hil : i.1 < m
      · have hneq : Nat.beq i.1 m = false := by
          cases hb : Nat.beq i.1 m
          · rfl
          · have he := Nat.eq_of_beq_eq_true hb; omega
        have ih := xorFin_and_natBeq m (fun j => c ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨i.1, hil⟩
        dsimp only at ih
        rw [hneq, Bool.and_false, Bool.xor_false]
        exact ih
      · have him : i.1 = m := by omega
        have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
        have hzero : ∀ j : Fin m, (c ⟨j.1, Nat.lt_succ_of_lt j.2⟩ && Nat.beq i.1 j.1) = false := by
          intro j
          have hneq : Nat.beq i.1 j.1 = false := by
            cases hb : Nat.beq i.1 j.1
            · rfl
            · have he := Nat.eq_of_beq_eq_true hb; omega
          rw [hneq, Bool.and_false]
        have hlast : Nat.beq i.1 m = true := by rw [him]; exact Nat.beq_refl m
        rw [xorFin_congr m hzero, xorFin_false m, Bool.false_xor, hlast, Bool.and_true, hieq]

private theorem xorFin_and_xor {m : Nat} (c p1 p2 : Fin m → Bool) :
    xorFin m (fun j => c j && xor (p1 j) (p2 j)) =
    xor (xorFin m (fun j => c j && p1 j)) (xorFin m (fun j => c j && p2 j)) := by
  have h : (fun j => c j && xor (p1 j) (p2 j)) =
           (fun j => xor (c j && p1 j) (c j && p2 j)) := by
    funext j; exact Bool.and_xor_distrib_left (c j) (p1 j) (p2 j)
  rw [h, xorFin_xor]

theorem execSeamWord_flipSign_all_q_m {q m : Nat} (c : Fin m → Bool)
    (a : Fin m → BV q) (P : Fin m → BV q → Bool) (w : SeamWord q m) :
    execSeamWord (flipSignLib c a P) w =
      smulMatBV (pm1 (xorFin m (fun j => c j && wordParity w j)))
                (execSeamWord (fun j => phaseGate (a j) (P j)) w) := by
  induction w with
  | gate i =>
      dsimp [execSeamWord, flipSignLib, wordParity]
      rw [xorFin_and_natBeq m c i, phaseGate_flip_sign]
  | seam S =>
      dsimp [execSeamWord, wordParity]
      have hz : ∀ j : Fin m, (c j && false) = false := fun j => Bool.and_false (c j)
      rw [xorFin_congr m hz, xorFin_false m]
      funext y x; dsimp [smulMatBV, pm1, cond]; exact (Int.one_mul _).symm
  | comp w1 w2 ih1 ih2 =>
      dsimp [execSeamWord, wordParity]
      rw [ih1, ih2, matMulBV_smul_left, matMulBV_smul_right, xorFin_and_xor]
      funext y x
      dsimp [smulMatBV]
      rw [← Int.mul_assoc, ← pm1_xor]

theorem parity_kernel_obstruction_all_m {q m K : Nat}
    (c : Fin m → Bool) (hc : ∃ j0 : Fin m, c j0 = true)
    (a : Fin m → BV q) (P : Fin m → BV q → Bool)
    (menu : Fin K → SeamWord q m)
    (hker : ∀ p : Fin K, xorFin m (fun j => c j && wordParity (menu p) j) = false) :
    let P' : Fin m → BV q → Bool := fun j x => xor (c j) (P j x)
    (∃ j0 : Fin m, phaseGate (a j0) (P' j0) ≠ phaseGate (a j0) (P j0)) ∧
    ∀ p : Fin K,
      execSeamWord (fun j => phaseGate (a j) (P' j)) (menu p) =
      execSeamWord (fun j => phaseGate (a j) (P j)) (menu p) := by
  intro P'
  refine ⟨?_, ?_⟩
  · obtain ⟨j0, hj0⟩ := hc
    refine ⟨j0, fun heq => ?_⟩
    have ⟨_, hP⟩ := phaseGate_inj heq
    have hx := hP (bzero q)
    dsimp [P'] at hx
    rw [hj0] at hx
    cases h0 : P j0 (bzero q) <;> rw [h0] at hx <;> cases hx
  · intro p
    have he := execSeamWord_flipSign_all_q_m c a P (menu p)
    change execSeamWord (fun j => phaseGate (a j) (P' j)) (menu p) =
           smulMatBV (pm1 (xorFin m (fun j => c j && wordParity (menu p) j)))
                     (execSeamWord (fun j => phaseGate (a j) (P j)) (menu p)) at he
    rw [hker p] at he
    rw [he]
    funext y x; dsimp [smulMatBV, pm1, cond]; exact Int.one_mul _

/-! ### 2. Unconditional Shift-Fixed Collapse at mu = 1 (all t >= 1) and t = 1 (all S) -/

private theorem eqOutside_refl {q : Nat} (S x : BV q) : eqOutside S x x = true := by
  dsimp [eqOutside]; rw [allFin_true_iff]; intro i; rw [beqBool_self, Bool.or_true]

private theorem eval_phase_hadamard {q : Nat} (S a : BV q) (P : BV q → Bool) (y x : BV q) :
    matMulBV (phaseGate a P) (hadamardSet S) y x =
    pm1 (P (bxor y a)) * hadamardSet S (bxor y a) x := by
  dsimp [matMulBV, phaseGate]
  have h : (fun z => cond (beqBV y (bxor z a)) (pm1 (P z)) 0 * hadamardSet S z x) =
           (fun z => cond (beqBV (bxor y a) z) (pm1 (P z) * hadamardSet S z x) 0) := by
    funext z
    cases h1 : beqBV y (bxor z a) <;> cases h2 : beqBV (bxor y a) z
    · simp
    · have he := (bxor_eq_iff y a z).mp ((beqBV_true_iff _ _).mp h2)
      rw [(beqBV_true_iff _ _).mpr he] at h1; cases h1
    · have he := ((bxor_eq_iff z a y).mp ((beqBV_true_iff _ _).mp h1).symm).symm
      rw [(beqBV_true_iff _ _).mpr he] at h2; cases h2
    · simp
  rw [h, sumBV_delta_left q (bxor y a)]

private theorem eval_hadamard_trans_phase {q : Nat} (S a : BV q) (P : BV q → Bool) (y x : BV q) :
    matMulBV (hadamardSet S) (transBV (phaseGate a P)) y x =
    hadamardSet S y (bxor x a) * pm1 (P (bxor x a)) := by
  dsimp [matMulBV, transBV, phaseGate]
  have h2 : (fun z => hadamardSet S y z * cond (beqBV x (bxor z a)) (pm1 (P z)) 0) =
            (fun z => cond (beqBV z (bxor x a)) (hadamardSet S y z * pm1 (P (bxor x a))) 0) := by
    funext z
    cases h1 : beqBV x (bxor z a) <;> cases h2 : beqBV z (bxor x a)
    · simp
    · have he := (beqBV_true_iff _ _).mp h2
      have hx : x = bxor z a := ((bxor_eq_iff z a x).mpr he).symm
      rw [(beqBV_true_iff _ _).mpr hx] at h1; cases h1
    · have he := (beqBV_true_iff _ _).mp h1
      have hz : z = bxor x a := (bxor_eq_iff z a x).mp he.symm
      rw [(beqBV_true_iff _ _).mpr hz] at h2; cases h2
    · dsimp [cond]
      have he := (beqBV_true_iff _ _).mp h2
      rw [he]
  rw [h2, sumBV_delta_right q (bxor x a)]

private theorem shift_fixed_conj_eq {q : Nat} (S a1 a2 aL aV : BV q)
    (P1 P2 PL PV : BV q → Bool)
    (h1 : matMulBV (phaseGate aL PL) (hadamardSet S) =
          matMulBV (hadamardSet S) (transBV (phaseGate aV PV)))
    (h2 : matMulBV (matMulBV (phaseGate a1 P1) (phaseGate aL PL))
            (matMulBV (hadamardSet S)
              (matMulBV (matMulBV (phaseGate a1 P1) (phaseGate aL PL))
                        (matMulBV (phaseGate aV PV) (phaseGate a2 P2)))) =
          matMulBV (phaseGate a1 P1)
            (matMulBV (hadamardSet S)
              (matMulBV (phaseGate a1 P1) (phaseGate a2 P2)))) :
    matMulBV (transBV (phaseGate a1 P1)) (matMulBV (phaseGate aV PV) (phaseGate a1 P1)) =
    matMulBV (phaseGate aL PL) (phaseGate aV PV) := by
  let U1 := phaseGate a1 P1
  let U2 := phaseGate a2 P2
  let WL := phaseGate aL PL
  let V := phaseGate aV PV
  let HS := hadamardSet S
  have hs1 : matMulBV (matMulBV U1 WL) (matMulBV HS (matMulBV (matMulBV U1 WL) (matMulBV V U2))) =
             matMulBV U1 (matMulBV HS (matMulBV U1 U2)) := h2
  have hs2 := congrArg (fun M => matMulBV (transBV U1) (matMulBV M (transBV U2))) hs1
  simp only [matMulBV_assoc] at hs2
  have hU1L : matMulBV (transBV U1) U1 = idBV q := phaseGate_unitary_left a1 P1
  have hU2R : matMulBV U2 (transBV U2) = idBV q := phaseGate_unitary_right a2 P2
  rw [← matMulBV_assoc (transBV U1) U1, hU1L, matMulBV_id_left,
      ← matMulBV_assoc (transBV U1) U1, hU1L, matMulBV_id_left,
      hU2R, matMulBV_id_right, matMulBV_id_right] at hs2
  have hWHS : matMulBV WL HS = matMulBV HS (transBV V) := h1
  have hs3 : matMulBV HS (matMulBV (transBV V) (matMulBV U1 (matMulBV WL V))) =
             matMulBV HS U1 := by
    calc matMulBV HS (matMulBV (transBV V) (matMulBV U1 (matMulBV WL V)))
        = matMulBV (matMulBV HS (transBV V)) (matMulBV U1 (matMulBV WL V)) := by
            simp only [matMulBV_assoc]
      _ = matMulBV (matMulBV WL HS) (matMulBV U1 (matMulBV WL V)) := by rw [← hWHS]
      _ = matMulBV WL (matMulBV HS (matMulBV U1 (matMulBV WL V))) := by
            simp only [matMulBV_assoc]
      _ = matMulBV HS U1 := hs2
  have hs4 := congrArg (matMulBV HS) hs3
  rw [← matMulBV_assoc HS HS, ← matMulBV_assoc HS HS, hadamardSet_sq_all_q q S,
      matMulBV_smul_left, matMulBV_smul_left, matMulBV_id_left, matMulBV_id_left] at hs4
  have hs5 := smulMatBV_inj (pow2_ne_zero _) hs4
  have hs6 := congrArg (fun M => matMulBV (transBV U1) (matMulBV V M)) hs5
  have hVR : matMulBV V (transBV V) = idBV q := phaseGate_unitary_right aV PV
  rw [← matMulBV_assoc V (transBV V), hVR, matMulBV_id_left,
      ← matMulBV_assoc (transBV U1) U1, hU1L, matMulBV_id_left] at hs6
  exact hs6.symm

private theorem shift_fixed_intertwine_conseq {q : Nat} (S aL aV : BV q)
    (PL PV : BV q → Bool)
    (h1 : matMulBV (phaseGate aL PL) (hadamardSet S) =
          matMulBV (hadamardSet S) (transBV (phaseGate aV PV))) :
    (∀ i : Fin q, S i = false → aL i = aV i) ∧
    (∀ y : BV q,
      PL (bxor y aL) = xor (bdotS S (bxor y aL) (bandNot S (bxor y aL)))
                           (xor (bdotS S y (bxor (bandNot S (bxor y aL)) aV))
                                (PV (bxor (bandNot S (bxor y aL)) aV)))) := by
  have hpt : ∀ y x : BV q,
      pm1 (PL (bxor y aL)) * hadamardSet S (bxor y aL) x =
      hadamardSet S y (bxor x aV) * pm1 (PV (bxor x aV)) := by
    intro y x
    have hc := congrFun (congrFun h1 y) x
    rw [eval_phase_hadamard, eval_hadamard_trans_phase] at hc
    exact hc
  have ha_out : ∀ i : Fin q, S i = false → aL i = aV i := by
    intro i hSi
    have hpt0 := hpt aL (bzero q)
    have houtL : eqOutside S (bxor aL aL) (bzero q) = true := by
      rw [bxor_self]; exact eqOutside_refl S (bzero q)
    dsimp [hadamardSet] at hpt0
    rw [houtL] at hpt0
    dsimp [cond] at hpt0
    cases houtR : eqOutside S aL (bxor (bzero q) aV)
    · rw [houtR] at hpt0; dsimp [cond] at hpt0
      rw [Int.zero_mul] at hpt0
      have hl : pm1 (PL (bxor aL aL)) * pm1 (bdotS S (bxor aL aL) (bzero q)) ≠ 0 :=
        Int.mul_ne_zero (pm1_ne_zero _) (pm1_ne_zero _)
      exact absurd hpt0 hl
    · have hcoord := ((allFin_true_iff q _).mp houtR) i
      dsimp [bxor, bzero] at hcoord
      rw [hSi, Bool.false_or, Bool.false_xor] at hcoord
      exact (beqBool_true_iff _ _).mp hcoord
  refine ⟨ha_out, ?_⟩
  intro y
  have hpt0 := hpt y (bandNot S (bxor y aL))
  have houtL : eqOutside S (bxor y aL) (bandNot S (bxor y aL)) = true := by
    dsimp [eqOutside, bandNot]
    rw [allFin_true_iff]; intro i
    cases hSi : S i
    · simp only [Bool.false_or, Bool.not_false, Bool.true_and, beqBool_self]
    · simp only [Bool.true_or]
  have houtR : eqOutside S y (bxor (bandNot S (bxor y aL)) aV) = true := by
    dsimp [eqOutside, bxor, bandNot]
    rw [allFin_true_iff]; intro i
    cases hSi : S i
    · have hLV := ha_out i hSi
      simp only [Bool.false_or, Bool.not_false, Bool.true_and, hLV]
      have hx : ((y i ^^ aV i) ^^ aV i) = y i := by
        cases y i <;> cases aV i <;> rfl
      rw [hx, beqBool_self]
    · simp only [Bool.true_or]
  dsimp [hadamardSet] at hpt0
  rw [houtL, houtR] at hpt0
  dsimp [cond] at hpt0
  rw [← pm1_xor, ← pm1_xor] at hpt0
  have heq := pm1_inj _ _ hpt0
  cases hA : PL (bxor y aL) <;>
    cases hB : bdotS S (bxor y aL) (bandNot S (bxor y aL)) <;>
    cases hC : bdotS S y (bxor (bandNot S (bxor y aL)) aV) <;>
    cases hD : PV (bxor (bandNot S (bxor y aL)) aV) <;>
    rw [hA, hB, hC, hD] at heq <;> first | rfl | cases heq

private theorem bdotS_bunit {q : Nat} (r : Fin q) (y x : BV q) :
    bdotS (bunit r) y x = (y r && x r) := by
  dsimp [bdotS, bdot]
  have h : ∀ i : Fin q, ((bunit r i && y i) && x i) = (bunit r i && (y i && x i)) :=
    fun i => Bool.and_assoc (bunit r i) (y i) (x i)
  rw [xorFin_congr q h]
  dsimp [bunit]
  rw [xorFin_single q r]

theorem mu_one_shift_fixed_collapse_all_q_t {q : Nat} (r : Fin q)
    (a1 a2 aL aV : BV q) (P1 P2 PL PV : BV q → Bool)
    (h1 : matMulBV (phaseGate aL PL) (hadamardSet (bunit r)) =
          matMulBV (hadamardSet (bunit r)) (transBV (phaseGate aV PV)))
    (h2 : matMulBV (matMulBV (phaseGate a1 P1) (phaseGate aL PL))
            (matMulBV (hadamardSet (bunit r))
              (matMulBV (matMulBV (phaseGate a1 P1) (phaseGate aL PL))
                        (matMulBV (phaseGate aV PV) (phaseGate a2 P2)))) =
          matMulBV (phaseGate a1 P1)
            (matMulBV (hadamardSet (bunit r))
              (matMulBV (phaseGate a1 P1) (phaseGate a2 P2)))) :
    aL = bzero q ∧ aV = bzero q ∧ (∀ x, PL x = false) ∧ (∀ x, PV x = false) := by
  have hconj := shift_fixed_conj_eq (bunit r) a1 a2 aL aV P1 P2 PL PV h1 h2
  have ha_eq : aV = bxor aL aV := by
    have hL : matMulBV (transBV (phaseGate a1 P1)) (matMulBV (phaseGate aV PV) (phaseGate a1 P1)) =
              phaseGate aV (fun x => xor (PV (bxor x a1)) (xor (P1 x) (P1 (bxor x aV)))) := by
      rw [phaseGate_trans, phaseGate_mul_all_q, phaseGate_mul_all_q]
      congr 1
      · rw [bxor_comm a1 (bxor aV a1), bxor_cancel_right]
      · funext x
        rw [bxor_assoc x (bxor aV a1) a1, bxor_cancel_right]
        cases P1 x <;> cases PV (bxor x a1) <;> cases P1 (bxor x aV) <;> rfl
    have hR : matMulBV (phaseGate aL PL) (phaseGate aV PV) =
              phaseGate (bxor aL aV) (fun x => xor (PV x) (PL (bxor x aV))) := by
      rw [phaseGate_mul_all_q]
    rw [hL, hR] at hconj
    exact (phaseGate_inj hconj).1
  have haL : aL = bzero q := by
    have hzero := congrArg (fun z => bxor z aV) ha_eq
    rw [bxor_self, bxor_cancel_right] at hzero
    exact hzero.symm
  have hpt : ∀ y x : BV q,
      pm1 (PL y) * hadamardSet (bunit r) y x =
      hadamardSet (bunit r) y (bxor x aV) * pm1 (PV (bxor x aV)) := by
    intro y x
    have hc := congrFun (congrFun h1 y) x
    rw [eval_phase_hadamard, eval_hadamard_trans_phase, haL, bxor_zero] at hc
    exact hc
  have hcon := shift_fixed_intertwine_conseq (bunit r) aL aV PL PV h1
  have haV_out : ∀ i : Fin q, i ≠ r → aV i = false := by
    intro i hir
    have hi := hcon.1 i (bunit_ne hir)
    rw [haL] at hi; exact hi.symm
  have hPV_inv : ∀ z : BV q, PV (bxor z (bunit r)) = PV z := by
    intro z
    let x := bxor z aV
    let y := bandNot (bunit r) x
    have hpt1 := hpt y x
    have hpt2 := hpt y (bxor x (bunit r))
    have hout1 : eqOutside (bunit r) y x = true := by
      dsimp [y, eqOutside, bandNot]; rw [allFin_true_iff]; intro i
      cases hri : bunit r i
      · simp only [Bool.false_or, Bool.not_false, Bool.true_and, beqBool_self]
      · simp only [Bool.true_or]
    have hout2 : eqOutside (bunit r) y (bxor x (bunit r)) = true := by
      dsimp [y, eqOutside, bandNot, bxor]; rw [allFin_true_iff]; intro i
      by_cases hir : i = r
      · subst hir; rw [bunit_self, Bool.true_or]
      · simp only [bunit_ne hir, Bool.xor_false, Bool.false_or, Bool.not_false, Bool.true_and, beqBool_self]
    have houtr1 : eqOutside (bunit r) y z = true := by
      dsimp [y, eqOutside, bandNot, x, bxor]; rw [allFin_true_iff]; intro i
      by_cases hir : i = r
      · subst hir; rw [bunit_self, Bool.true_or]
      · simp only [bunit_ne hir, haV_out i hir, Bool.xor_false, Bool.not_false, Bool.true_and,
                   Bool.false_or, beqBool_self]
    have houtr2 : eqOutside (bunit r) y (bxor z (bunit r)) = true := by
      dsimp [y, eqOutside, bandNot, x, bxor]; rw [allFin_true_iff]; intro i
      by_cases hir : i = r
      · subst hir; rw [bunit_self, Bool.true_or]
      · simp only [bunit_ne hir, haV_out i hir, Bool.xor_false, Bool.not_false, Bool.true_and,
                   Bool.false_or, beqBool_self]
    have hz1 : bxor x aV = z := by dsimp [x]; exact bxor_cancel_right z aV
    have hz2 : bxor (bxor x (bunit r)) aV = bxor z (bunit r) := by
      rw [bxor_assoc x (bunit r) aV, bxor_comm (bunit r) aV, ← bxor_assoc x aV (bunit r), hz1]
    rw [hz1] at hpt1
    rw [hz2] at hpt2
    dsimp [hadamardSet] at hpt1 hpt2
    rw [hout1, houtr1] at hpt1
    rw [hout2, houtr2] at hpt2
    dsimp [cond] at hpt1 hpt2
    have hyr : y r = false := by dsimp [y, bandNot]; rw [bunit_self]; rfl
    have hdot0 : ∀ w : BV q, bdotS (bunit r) y w = false := by
      intro w; rw [bdotS_bunit, hyr, Bool.false_and]
    rw [hdot0 x, hdot0 z] at hpt1
    rw [hdot0 (bxor x (bunit r)), hdot0 (bxor z (bunit r))] at hpt2
    dsimp [pm1, cond] at hpt1 hpt2
    rw [Int.mul_one, Int.one_mul] at hpt1 hpt2
    have hpm : pm1 (PV (bxor z (bunit r))) = pm1 (PV z) := hpt2.symm.trans hpt1
    exact pm1_inj _ _ hpm
  have hPL_eq : ∀ y : BV q, PL y = xor (y r && aV r) (PV (bxor y aV)) := by
    intro y
    have hc := hcon.2 y
    rw [haL, bxor_zero] at hc
    have hb1 : bdotS (bunit r) y (bandNot (bunit r) y) = false := by
      rw [bdotS_bunit]; dsimp [bandNot]; rw [bunit_self]; simp
    have hb2 : bdotS (bunit r) y (bxor (bandNot (bunit r) y) aV) = (y r && aV r) := by
      rw [bdotS_bunit]; dsimp [bxor, bandNot]; rw [bunit_self]; simp
    have hPV_bnd : PV (bxor (bandNot (bunit r) y) aV) = PV (bxor y aV) := by
      cases hyr : y r
      · have hby : bandNot (bunit r) y = y := by
          funext i; dsimp [bandNot]
          by_cases hir : i = r
          · subst hir; rw [hyr, Bool.and_false]
          · rw [bunit_ne hir, Bool.not_false, Bool.true_and]
        rw [hby]
      · have hby : bandNot (bunit r) y = bxor y (bunit r) := by
          funext i; dsimp [bandNot, bxor]
          by_cases hir : i = r
          · subst hir; rw [bunit_self, hyr]; rfl
          · rw [bunit_ne hir, Bool.not_false, Bool.true_and, Bool.xor_false]
        rw [hby, bxor_assoc y (bunit r) aV, bxor_comm (bunit r) aV,
            ← bxor_assoc y aV (bunit r), hPV_inv (bxor y aV)]
    rw [hb1, hb2, hPV_bnd, Bool.false_xor] at hc
    exact hc
  have hphase_eq : ∀ x : BV q,
      xor (PV (bxor x a1)) (xor (P1 x) (P1 (bxor x aV))) = (bxor x aV r && aV r) := by
    have hL : matMulBV (transBV (phaseGate a1 P1)) (matMulBV (phaseGate aV PV) (phaseGate a1 P1)) =
              phaseGate aV (fun x => xor (PV (bxor x a1)) (xor (P1 x) (P1 (bxor x aV)))) := by
      rw [phaseGate_trans, phaseGate_mul_all_q, phaseGate_mul_all_q]
      congr 1
      · rw [bxor_comm a1 (bxor aV a1), bxor_cancel_right]
      · funext x
        rw [bxor_assoc x (bxor aV a1) a1, bxor_cancel_right]
        cases P1 x <;> cases PV (bxor x a1) <;> cases P1 (bxor x aV) <;> rfl
    have hR : matMulBV (phaseGate aL PL) (phaseGate aV PV) =
              phaseGate aV (fun x => xor (bxor x aV r && aV r) false) := by
      rw [haL, phaseGate_mul_all_q, zero_bxor]
      congr 1; funext x
      rw [hPL_eq (bxor x aV), bxor_cancel_right]
      cases (bxor x aV r && aV r) <;> cases PV x <;> rfl
    rw [hL, hR] at hconj
    have he := (phaseGate_inj hconj).2
    intro x; have hx := he x; rw [Bool.xor_false] at hx; exact hx
  have haVr : aV r = false := by
    cases har : aV r
    · rfl
    · have haV_eq : aV = bunit r := by
        funext i; by_cases hir : i = r
        · subst hir; rw [bunit_self]; exact har
        · rw [bunit_ne hir]; exact haV_out i hir
      have hx0 := hphase_eq (bzero q)
      have hxr := hphase_eq (bunit r)
      have hb0 : bzero q r = false := rfl
      rw [haV_eq] at hx0 hxr
      simp only [zero_bxor, bxor_self, bxor, bunit_self, hb0,
                 Bool.false_xor, Bool.true_and] at hx0 hxr
      have hPV_shift : PV (bxor (bunit r) a1) = PV a1 := by
        rw [bxor_comm, hPV_inv a1]
      rw [hPV_shift, Bool.xor_comm (P1 (bunit r)) (P1 (bzero q))] at hxr
      rw [hxr] at hx0
      cases hx0
  have haV : aV = bzero q := by
    funext i; by_cases hir : i = r
    · subst hir; exact haVr
    · exact haV_out i hir
  have hPV : ∀ x : BV q, PV x = false := by
    intro x
    have hx := hphase_eq (bxor x a1)
    have hb0 : bzero q r = false := rfl
    rw [haV, bxor_cancel_right, bxor_zero, Bool.xor_self, Bool.xor_false, hb0, Bool.and_false] at hx
    exact hx
  have hPL : ∀ y : BV q, PL y = false := by
    intro y; rw [hPL_eq y, haVr, Bool.and_false, Bool.false_xor, hPV]
  exact ⟨haL, haV, hPL, hPV⟩

theorem t_one_shift_fixed_collapse_all_q {q : Nat} (S a1 a2 aL aV : BV q)
    (l1 : BV q) (σ1 : Bool) (P2 PL PV : BV q → Bool)
    (h1 : matMulBV (phaseGate aL PL) (hadamardSet S) =
          matMulBV (hadamardSet S) (transBV (phaseGate aV PV)))
    (h2 : matMulBV (matMulBV (phaseGate a1 (fun x => xor σ1 (bdot l1 x))) (phaseGate aL PL))
            (matMulBV (hadamardSet S)
              (matMulBV (matMulBV (phaseGate a1 (fun x => xor σ1 (bdot l1 x))) (phaseGate aL PL))
                        (matMulBV (phaseGate aV PV) (phaseGate a2 P2)))) =
          matMulBV (phaseGate a1 (fun x => xor σ1 (bdot l1 x)))
            (matMulBV (hadamardSet S)
              (matMulBV (phaseGate a1 (fun x => xor σ1 (bdot l1 x))) (phaseGate a2 P2)))) :
    aL = bzero q ∧ aV = bzero q ∧ (∀ x, PL x = false) ∧ (∀ x, PV x = false) := by
  let P1 : BV q → Bool := fun x => xor σ1 (bdot l1 x)
  have hconj := shift_fixed_conj_eq S a1 a2 aL aV P1 P2 PL PV h1 h2
  have ha_eq : aV = bxor aL aV := by
    have hL : matMulBV (transBV (phaseGate a1 P1)) (matMulBV (phaseGate aV PV) (phaseGate a1 P1)) =
              phaseGate aV (fun x => xor (PV (bxor x a1)) (xor (P1 x) (P1 (bxor x aV)))) := by
      rw [phaseGate_trans, phaseGate_mul_all_q, phaseGate_mul_all_q]
      congr 1
      · rw [bxor_comm a1 (bxor aV a1), bxor_cancel_right]
      · funext x
        rw [bxor_assoc x (bxor aV a1) a1, bxor_cancel_right]
        cases P1 x <;> cases PV (bxor x a1) <;> cases P1 (bxor x aV) <;> rfl
    have hR : matMulBV (phaseGate aL PL) (phaseGate aV PV) =
              phaseGate (bxor aL aV) (fun x => xor (PV x) (PL (bxor x aV))) := by
      rw [phaseGate_mul_all_q]
    rw [hL, hR] at hconj
    exact (phaseGate_inj hconj).1
  have haL : aL = bzero q := by
    have hz := congrArg (fun z => bxor z aV) ha_eq
    rw [bxor_self, bxor_cancel_right] at hz
    exact hz.symm
  have hcon := shift_fixed_intertwine_conseq S aL aV PL PV h1
  have haV_out : ∀ i : Fin q, S i = false → aV i = false := by
    intro i hSi
    have hi := hcon.1 i hSi
    rw [haL] at hi; exact hi.symm
  have hpt : ∀ y x : BV q,
      pm1 (PL y) * hadamardSet S y x =
      hadamardSet S y (bxor x aV) * pm1 (PV (bxor x aV)) := by
    intro y x
    have hc := congrFun (congrFun h1 y) x
    rw [eval_phase_hadamard, eval_hadamard_trans_phase, haL, bxor_zero] at hc
    exact hc
  have hPV_invS : ∀ r : Fin q, S r = true → ∀ z : BV q, PV (bxor z (bunit r)) = PV z := by
    intro r hSr z
    let x := bxor z aV
    let y := bandNot S x
    have houtL1 : eqOutside S y x = true := by
      dsimp [y, eqOutside, bandNot]; rw [allFin_true_iff]; intro i
      cases hSi : S i
      · simp only [Bool.false_or, Bool.not_false, Bool.true_and, beqBool_self]
      · simp only [Bool.true_or]
    have houtL2 : eqOutside S y (bxor x (bunit r)) = true := by
      dsimp [y, eqOutside, bandNot, bxor]; rw [allFin_true_iff]; intro i
      cases hSi : S i
      · have hne : i ≠ r := fun he => by subst he; rw [hSr] at hSi; cases hSi
        simp only [bunit_ne hne, Bool.xor_false, Bool.false_or, Bool.not_false, Bool.true_and, beqBool_self]
      · simp only [Bool.true_or]
    have houtR1 : eqOutside S y z = true := by
      dsimp [y, eqOutside, bandNot, x, bxor]; rw [allFin_true_iff]; intro i
      cases hSi : S i
      · simp only [haV_out i hSi, Bool.xor_false, Bool.false_or, Bool.not_false, Bool.true_and, beqBool_self]
      · simp only [Bool.true_or]
    have houtR2 : eqOutside S y (bxor z (bunit r)) = true := by
      dsimp [y, eqOutside, bandNot, x, bxor]; rw [allFin_true_iff]; intro i
      cases hSi : S i
      · have hne : i ≠ r := fun he => by subst he; rw [hSr] at hSi; cases hSi
        simp only [haV_out i hSi, bunit_ne hne, Bool.xor_false, Bool.false_or,
                   Bool.not_false, Bool.true_and, beqBool_self]
      · simp only [Bool.true_or]
    have hzeroS : ∀ w : BV q, bdotS S y w = false := by
      intro w; dsimp [y, bdotS, bdot, bandNot]
      have hz : ∀ i : Fin q, ((S i && (!(S i) && x i)) && w i) = false := by
        intro i; cases S i <;> rfl
      rw [xorFin_congr q hz, xorFin_false q]
    have hz1 : bxor x aV = z := bxor_cancel_right z aV
    have hz2 : bxor (bxor x (bunit r)) aV = bxor z (bunit r) := by
      rw [bxor_assoc x (bunit r) aV, bxor_comm (bunit r) aV, ← bxor_assoc x aV (bunit r), hz1]
    have hpt1 := hpt y x
    have hpt2 := hpt y (bxor x (bunit r))
    rw [hz1] at hpt1; rw [hz2] at hpt2
    dsimp [hadamardSet] at hpt1 hpt2
    rw [houtL1, houtR1] at hpt1; rw [houtL2, houtR2] at hpt2
    rw [hzeroS x, hzeroS z] at hpt1
    rw [hzeroS (bxor x (bunit r)), hzeroS (bxor z (bunit r))] at hpt2
    dsimp [cond, pm1] at hpt1 hpt2
    rw [Int.mul_one, Int.one_mul] at hpt1 hpt2
    exact pm1_inj _ _ (hpt2.symm.trans hpt1)
  have hPL_eq : ∀ y : BV q, PL y = xor (bdotS S y aV) (PV (bxor y aV)) := by
    intro y
    have hc := hcon.2 y
    rw [haL, bxor_zero] at hc
    have hb1 : bdotS S y (bandNot S y) = false := by
      dsimp [bdotS, bdot, bandNot]
      have hz : ∀ i : Fin q, ((S i && y i) && (!(S i) && y i)) = false := by
        intro i; cases S i <;> cases y i <;> rfl
      rw [xorFin_congr q hz, xorFin_false q]
    have hb2 : bdotS S y (bxor (bandNot S y) aV) = bdotS S y aV := by
      dsimp [bdotS, bdot, bxor, bandNot]
      refine xorFin_congr q (fun i => ?_)
      cases S i <;> cases y i <;> cases aV i <;> rfl
    have hPV_bnd : PV (bxor (bandNot S y) aV) = PV (bxor y aV) := by
      have hstep : ∀ (k : Nat) (hk : k ≤ q) (u v : BV q),
          (∀ i : Fin q, (S i = false ∨ k ≤ i.1) → u i = v i) →
          PV u = PV v := by
        intro k
        induction k with
        | zero =>
            intro hk u v huv
            have heq : u = v := funext fun i => huv i (Or.inr (Nat.zero_le i.1))
            rw [heq]
        | succ k' ih =>
            intro hk u v huv
            let r0 : Fin q := ⟨k', by omega⟩
            cases hSr0 : S r0
            · refine ih (by omega) u v (fun i hi => ?_)
              cases hi with
              | inl hSf => exact huv i (Or.inl hSf)
              | inr hle =>
                  by_cases heq : i.1 = k'
                  · exact huv i (Or.inl (by have hir : i = r0 := Fin.ext heq; rw [hir]; exact hSr0))
                  · exact huv i (Or.inr (by omega))
            · cases hbit : (u r0 == v r0)
              · let u' := bxor u (bunit r0)
                have hinv := hPV_invS r0 hSr0 u
                have hsub : PV u' = PV v := by
                  refine ih (by omega) u' v (fun i hi => ?_)
                  cases hi with
                  | inl hSf =>
                      have hne : i ≠ r0 := fun he => by subst he; rw [hSr0] at hSf; cases hSf
                      dsimp [u', bxor]; rw [bunit_ne hne, Bool.xor_false]; exact huv i (Or.inl hSf)
                  | inr hle =>
                      by_cases heq : i.1 = k'
                      · have hir : i = r0 := Fin.ext heq
                        rw [hir]; dsimp [u', bxor]; rw [bunit_self]
                        cases hu : u r0 <;> cases hv : v r0
                        · rw [hu, hv] at hbit; cases hbit
                        · rfl
                        · rfl
                        · rw [hu, hv] at hbit; cases hbit
                      · have hne : i ≠ r0 := fun he => heq (congrArg Fin.val he)
                        dsimp [u', bxor]; rw [bunit_ne hne, Bool.xor_false]
                        exact huv i (Or.inr (by omega))
                exact hinv.symm.trans hsub
              · refine ih (by omega) u v (fun i hi => ?_)
                cases hi with
                | inl hSf => exact huv i (Or.inl hSf)
                | inr hle =>
                    by_cases heq : i.1 = k'
                    · have hir : i = r0 := Fin.ext heq
                      rw [hir]; exact (beqBool_true_iff _ _).mp hbit
                    · exact huv i (Or.inr (by omega))
      refine hstep q (Nat.le_refl q) _ _ (fun i hi => ?_)
      cases hi with
      | inl hSf => dsimp [bxor, bandNot]; rw [hSf, Bool.not_false, Bool.true_and]
      | inr hle => omega
    rw [hb1, hb2, hPV_bnd, Bool.false_xor] at hc
    exact hc
  have hphase_eq : ∀ x : BV q,
      xor (PV (bxor x a1)) (bdot l1 aV) = bdotS S (bxor x aV) aV := by
    have hL : matMulBV (transBV (phaseGate a1 P1)) (matMulBV (phaseGate aV PV) (phaseGate a1 P1)) =
              phaseGate aV (fun x => xor (PV (bxor x a1)) (bdot l1 aV)) := by
      rw [phaseGate_trans, phaseGate_mul_all_q, phaseGate_mul_all_q]
      congr 1
      · rw [bxor_comm a1 (bxor aV a1), bxor_cancel_right]
      · funext x
        rw [bxor_assoc x (bxor aV a1) a1, bxor_cancel_right]
        dsimp [P1]
        have hdot : bdot l1 (bxor x aV) = xor (bdot l1 x) (bdot l1 aV) := by
          rw [bdot_comm l1 _, bdot_xor_left, bdot_comm x l1, bdot_comm aV l1]
        rw [hdot]
        cases σ1 <;> cases bdot l1 x <;> cases bdot l1 aV <;> cases PV (bxor x a1) <;> rfl
    have hR : matMulBV (phaseGate aL PL) (phaseGate aV PV) =
              phaseGate aV (fun x => xor (bdotS S (bxor x aV) aV) false) := by
      rw [haL, phaseGate_mul_all_q, zero_bxor]
      congr 1; funext x
      rw [hPL_eq (bxor x aV), bxor_cancel_right]
      cases bdotS S (bxor x aV) aV <;> cases PV x <;> rfl
    rw [hL, hR] at hconj
    have he := (phaseGate_inj hconj).2
    intro x; have hx := he x; rw [Bool.xor_false] at hx; exact hx
  have haV_in : ∀ r : Fin q, S r = true → aV r = false := by
    intro r hSr
    have hx0 := hphase_eq (bzero q)
    have hxr := hphase_eq (bunit r)
    have hPV_shift : PV (bxor (bunit r) a1) = PV (bxor (bzero q) a1) := by
      rw [zero_bxor, bxor_comm (bunit r) a1]; exact hPV_invS r hSr a1
    rw [hPV_shift] at hxr
    have heq := hx0.symm.trans hxr
    have hdot : bdotS S (bxor (bunit r) aV) aV = xor (S r && aV r) (bdotS S (bxor (bzero q) aV) aV) := by
      dsimp [bdotS, bdot, bxor]
      have hs : ∀ i : Fin q,
          ((S i && (bunit r i ^^ aV i)) && aV i) =
          (xor (bunit r i && (S i && aV i)) ((S i && (false ^^ aV i)) && aV i)) := by
        intro i
        by_cases hir : i = r
        · subst hir; rw [bunit_self]; cases S i <;> cases aV i <;> rfl
        · rw [bunit_ne hir, Bool.false_and, Bool.false_xor, Bool.false_xor]
      rw [xorFin_congr q hs, xorFin_xor]
      dsimp [bunit]
      change (xor (xorFin q (fun i => decide (i = r) && (S i && aV i)))
                  (xorFin q (fun i => S i && (false ^^ aV i) && aV i))) =
             (xor (S r && aV r) (xorFin q (fun i => S i && (bzero q i ^^ aV i) && aV i)))
      rw [xorFin_single q r]; rfl
    rw [hdot, hSr, Bool.true_and] at heq
    cases ha : aV r
    · rfl
    · rw [ha] at heq
      cases hb : bdotS S (bxor (bzero q) aV) aV <;> rw [hb] at heq <;> cases heq
  have haV : aV = bzero q := by
    funext r
    cases hSr : S r
    · exact haV_out r hSr
    · exact haV_in r hSr
  have hPV : ∀ x : BV q, PV x = false := by
    intro x
    have hx := hphase_eq (bxor x a1)
    have hb1 : bdot l1 (bzero q) = false := by
      dsimp [bdot, bzero]
      rw [xorFin_congr q (fun i => Bool.and_false (l1 i)), xorFin_false q]
    have hb2 : bdotS S (bxor (bxor x a1) (bzero q)) (bzero q) = false := by
      dsimp [bdotS, bdot, bzero]
      rw [xorFin_congr q (fun i => Bool.and_false _), xorFin_false q]
    rw [haV, bxor_cancel_right, hb1, hb2, Bool.xor_false] at hx
    exact hx
  have hPL : ∀ y : BV q, PL y = false := by
    intro y
    have hb : bdotS S y (bzero q) = false := by
      dsimp [bdotS, bdot, bzero]
      rw [xorFin_congr q (fun i => Bool.and_false _), xorFin_false q]
    rw [hPL_eq y, haV, hb, Bool.false_xor, hPV]
  exact ⟨haL, haV, hPL, hPV⟩

/-! ### 3. Exact Two-Seam Weyl Chart & Right-Action Reduction (Proposition 2.1) -/

def weylChart {q : Nat} (M : MatBV q) (u x : BV q) : Int :=
  sumBV q (fun y => pm1 (bdot u (bxor y x)) * M y x)

theorem weylChart_phaseGate_right_all_q {q : Nat} (T : MatBV q)
    (a : BV q) (P : BV q → Bool) (u x : BV q) :
    weylChart (matMulBV T (phaseGate a P)) u x =
      pm1 (xor (P x) (bdot u a)) * weylChart T u (bxor x a) := by
  dsimp [weylChart, matMulBV, phaseGate]
  have hsum : ∀ y : BV q,
      sumBV q (fun z => T y z * cond (beqBV z (bxor x a)) (pm1 (P x)) 0) =
      pm1 (P x) * T y (bxor x a) := by
    intro y
    have hz : (fun z => T y z * cond (beqBV z (bxor x a)) (pm1 (P x)) 0) =
              (fun z => cond (beqBV z (bxor x a)) (T y z * pm1 (P x)) 0) := by
      funext z; cases beqBV z (bxor x a) <;> simp
    rw [hz, sumBV_delta_right q (bxor x a), Int.mul_comm]
  have hfun : ∀ y : BV q,
      pm1 (bdot u (bxor y x)) *
        sumBV q (fun z => T y z * cond (beqBV z (bxor x a)) (pm1 (P x)) 0) =
      pm1 (xor (P x) (bdot u a)) *
        (pm1 (bdot u (bxor y (bxor x a))) * T y (bxor x a)) := by
    intro y
    rw [hsum y]
    have hdot : bdot u (bxor y x) = xor (bdot u a) (bdot u (bxor y (bxor x a))) := by
      have hvec : bxor y x = bxor a (bxor y (bxor x a)) := by
        rw [bxor_comm a (bxor y (bxor x a)), bxor_assoc y (bxor x a) a, bxor_cancel_right x a]
      rw [hvec, bdot_comm u _, bdot_xor_left, bdot_comm _ u, bdot_comm _ u]
    rw [hdot, pm1_xor, pm1_xor]
    simp only [Int.mul_assoc]
    rw [Int.mul_comm (pm1 (bdot u (bxor y (bxor x a)))) (pm1 (P x) * T y (bxor x a)),
        ← Int.mul_assoc (pm1 (P x)) (pm1 (bdot u a)) _,
        Int.mul_comm (pm1 (P x)) (pm1 (bdot u a)),
        Int.mul_assoc (pm1 (bdot u a)) (pm1 (P x)) _,
        Int.mul_assoc (pm1 (P x)) (T y (bxor x a)) _,
        Int.mul_comm (T y (bxor x a)) (pm1 (bdot u (bxor y (bxor x a)))),
        ← Int.mul_assoc (pm1 (P x)) _ _]
  rw [sumBV_congr q hfun, ← sumBV_mul_left q]

theorem two_seam_right_action_all_q {q : Nat} (S1 S2 a1 a2 a3 : BV q)
    (P1 P2 P3 : BV q → Bool) (u x : BV q) :
    let W := matMulBV (phaseGate a1 P1)
               (matMulBV (hadamardSet S1)
                 (matMulBV (phaseGate a2 P2)
                   (matMulBV (hadamardSet S2) (phaseGate a3 P3))))
    let W0 := matMulBV (phaseGate a1 P1)
                (matMulBV (hadamardSet S1)
                  (matMulBV (phaseGate a2 P2) (hadamardSet S2)))
    weylChart W u x = pm1 (xor (P3 x) (bdot u a3)) * weylChart W0 u (bxor x a3) := by
  intro W W0
  have hW : W = matMulBV W0 (phaseGate a3 P3) := by
    dsimp [W, W0]; simp only [matMulBV_assoc]
  rw [hW]
  exact weylChart_phaseGate_right_all_q W0 a3 P3 u x

end MultiSeam.Extras
