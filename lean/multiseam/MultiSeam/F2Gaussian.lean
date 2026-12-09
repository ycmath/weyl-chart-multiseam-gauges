/-
  MultiSeam.F2Gaussian — Constructive F_2 Gaussian Rank Factorization
  and Full Sumset Theorem GL_m(F_2) + GL_m(F_2) = Mat_m(F_2) (m >= 2).

  Core Lean 4 (v4.35.0) only: 0 mathlib, 0 sorry, 0 native_decide, 0 Classical.choice.
-/
import MultiSeam.SumsetGL

namespace MultiSeam.F2Gaussian

open MultiSeam.SumsetGL

/-! ### 1. Constructive Fin search, index-0 XOR peel, and elementary operations -/

private def isZeroNat : Nat → Bool
  | 0     => true
  | _ + 1 => false

private def isPosNat : Nat → Bool
  | 0     => false
  | _ + 1 => true

def beqFin {n : Nat} (i j : Fin n) : Bool := Nat.beq i.1 j.1

theorem beqFin_self {n : Nat} (i : Fin n) : beqFin i i = true :=
  Nat.beq_refl i.1

theorem beqFin_comm {n : Nat} (i j : Fin n) : beqFin i j = beqFin j i := by
  dsimp [beqFin]
  cases h1 : Nat.beq i.1 j.1 <;> cases h2 : Nat.beq j.1 i.1
  · rfl
  · have he := Nat.eq_of_beq_eq_true h2; rw [he, Nat.beq_refl] at h1; cases h1
  · have he := Nat.eq_of_beq_eq_true h1; rw [he, Nat.beq_refl] at h2; cases h2
  · rfl

theorem beqFin_true_iff {n : Nat} (i j : Fin n) : beqFin i j = true ↔ i = j :=
  ⟨fun h => Fin.ext (Nat.eq_of_beq_eq_true h), fun h => by rw [h]; exact beqFin_self j⟩

theorem idMat_eq_beqFin {n : Nat} (i j : Fin n) : idMat n i j = beqFin i j := by
  dsimp [idMat, beqFin]
  cases h : Nat.beq i.1 j.1
  · have hne : i ≠ j := fun he => by subst he; rw [Nat.beq_refl] at h; cases h
    exact decide_eq_false hne
  · have he : i = j := Fin.ext (Nat.eq_of_beq_eq_true h)
    subst he; exact decide_eq_true rfl

def findFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0,     _ => none
  | n + 1, f =>
      match findFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with
      | some i => some ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      | none   =>
          match f ⟨n, Nat.lt_succ_self n⟩ with
          | true  => some ⟨n, Nat.lt_succ_self n⟩
          | false => none

theorem findFin_some : (n : Nat) → (f : Fin n → Bool) → (i : Fin n) →
    findFin n f = some i → f i = true
  | 0,     _, i, _ => Fin.elim0 i
  | n + 1, f, i, h => by
      dsimp [findFin] at h
      cases hs : findFin n (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩) with
      | some k =>
          rw [hs] at h; cases h
          exact findFin_some n (fun x => f ⟨x.1, Nat.lt_succ_of_lt x.2⟩) k hs
      | none =>
          rw [hs] at h
          cases hb : f ⟨n, Nat.lt_succ_self n⟩ with
          | true  => rw [hb] at h; cases h; exact hb
          | false => rw [hb] at h; cases h

theorem findFin_none : (n : Nat) → (f : Fin n → Bool) →
    findFin n f = none → ∀ i : Fin n, f i = false
  | 0,     _, _, i => Fin.elim0 i
  | n + 1, f, h, i => by
      dsimp [findFin] at h
      cases hs : findFin n (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩) with
      | some k => rw [hs] at h; cases h
      | none =>
          rw [hs] at h
          cases hb : f ⟨n, Nat.lt_succ_self n⟩ with
          | true  => rw [hb] at h; cases h
          | false =>
              by_cases hilt : i.1 < n
              · have hi' := findFin_none n (fun x => f ⟨x.1, Nat.lt_succ_of_lt x.2⟩) hs ⟨i.1, hilt⟩
                exact hi'
              · have hin : i.1 = n := by omega
                have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hin
                rw [hieq]; exact hb

def findPivot (n : Nat) (M : Mat n) : Option (Fin n × Fin n) :=
  match findFin n (fun i => match findFin n (M i) with | some _ => true | none => false) with
  | none   => none
  | some i =>
      match findFin n (M i) with
      | some j => some (i, j)
      | none   => none

theorem findPivot_some {n : Nat} (M : Mat n) {i0 j0 : Fin n}
    (hp : findPivot n M = some (i0, j0)) : M i0 j0 = true := by
  dsimp [findPivot] at hp
  cases hi : findFin n (fun i => match findFin n (M i) with | some _ => true | none => false) with
  | none   => rw [hi] at hp; cases hp
  | some i =>
      rw [hi] at hp; dsimp only at hp
      cases hj : findFin n (M i) with
      | none   => rw [hj] at hp; cases hp
      | some j => rw [hj] at hp; cases hp; exact findFin_some n (M i0) j0 hj

theorem findPivot_none {n : Nat} (M : Mat n)
    (hp : findPivot n M = none) : ∀ i j : Fin n, M i j = false := by
  intro i j
  dsimp [findPivot] at hp
  cases hi : findFin n (fun r => match findFin n (M r) with | some _ => true | none => false) with
  | none =>
      have hrow := findFin_none n _ hi i
      cases hj : findFin n (M i) with
      | none   => exact findFin_none n (M i) hj j
      | some _ => rw [hj] at hrow; cases hrow
  | some r =>
      rw [hi] at hp; dsimp only at hp
      have hr := findFin_some n (fun r => match findFin n (M r) with | some _ => true | none => false) r hi
      cases hj : findFin n (M r) with
      | none   => rw [hj] at hr; cases hr
      | some c => rw [hj] at hp; cases hp

theorem xorFin_split_zero : (n : Nat) → (f : Fin (n + 1) → Bool) →
    xorFin (n + 1) f = xor (f ⟨0, Nat.zero_lt_succ n⟩)
                           (xorFin n (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
  | 0,     f => by
      dsimp [xorFin]
      rw [Bool.false_xor, Bool.xor_false]
  | n + 1, f => by
      have ih := xorFin_split_zero n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      calc xorFin (n + 2) f
          = xor (xorFin (n + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := rfl
        _ = xor (xor (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
                     (xorFin n (fun i => f ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.2)⟩)))
                (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := by
              rw [ih]
        _ = xor (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
                (xor (xorFin n (fun i => f ⟨i.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.2)⟩))
                     (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)) := by
              exact Bool.xor_assoc _ _ _
        _ = xor (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)
                (xorFin (n + 1) (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := rfl

theorem xorFin_delta_beq_left {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    xorFin n (fun i => beqFin k i && f i) = f k := by
  have h : (fun i => beqFin k i && f i) = (fun i => decide (i = k) && f i) := by
    funext i; rw [beqFin_comm k i, ← idMat_eq_beqFin i k]; rfl
  rw [h, xorFin_delta_left n k f]

theorem xorFin_delta_beq_right {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    xorFin n (fun i => f i && beqFin i k) = f k := by
  have h : (fun i => f i && beqFin i k) = (fun i => f i && decide (i = k)) := by
    funext i; rw [← idMat_eq_beqFin i k]; rfl
  rw [h, xorFin_delta_right n k f]

/-! ### 2. Transpose, Swap Matrices, and Row/Column Elimination Matrices -/

def transMat {n : Nat} (A : Mat n) : Mat n := fun i j => A j i

theorem transMat_invol {n : Nat} (A : Mat n) : transMat (transMat A) = A := rfl

theorem transMat_id {n : Nat} : transMat (idMat n) = idMat n := by
  funext i j
  rw [transMat, idMat_eq_beqFin, idMat_eq_beqFin, beqFin_comm]

theorem transMat_mul {n : Nat} (A B : Mat n) :
    transMat (matMul A B) = matMul (transMat B) (transMat A) := by
  funext i j
  dsimp [transMat, matMul]
  refine xorFin_congr n (fun k => ?_)
  exact Bool.and_comm _ _

theorem isInvertible_trans {n : Nat} {A : Mat n} (hA : isInvertible A) :
    isInvertible (transMat A) := by
  obtain ⟨B, hAB, hBA⟩ := hA
  refine ⟨transMat B, ?_, ?_⟩
  · rw [← transMat_mul, hBA, transMat_id]
  · rw [← transMat_mul, hAB, transMat_id]

def swapIdx {n : Nat} (a b x : Fin n) : Fin n :=
  match beqFin x a, beqFin x b with
  | true,  _     => b
  | false, true  => a
  | false, false => x

theorem swapIdx_invol {n : Nat} (a b x : Fin n) : swapIdx a b (swapIdx a b x) = x := by
  dsimp [swapIdx]
  cases hxa : beqFin x a <;> cases hxb : beqFin x b <;> dsimp
  · rw [hxa, hxb]
  · have hxb' := (beqFin_true_iff x b).mp hxb
    subst hxb'
    rw [beqFin_comm a x, hxa, beqFin_self]
  · have hxa' := (beqFin_true_iff x a).mp hxa
    subst hxa'
    cases hba : beqFin b x
    · rw [beqFin_self]
    · rw [beqFin_self]; exact (beqFin_true_iff b x).mp hba
  · have hxa' := (beqFin_true_iff x a).mp hxa
    subst hxa'
    cases hba : beqFin b x
    · rw [beqFin_self]
    · rw [beqFin_self]; exact (beqFin_true_iff b x).mp hba

theorem swapIdx_eq_iff {n : Nat} (a b x y : Fin n) :
    beqFin (swapIdx a b x) y = beqFin x (swapIdx a b y) := by
  cases h1 : beqFin (swapIdx a b x) y <;> cases h2 : beqFin x (swapIdx a b y)
  · rfl
  · have hx := (beqFin_true_iff _ _).mp h2
    have hinv := congrArg (swapIdx a b) hx
    rw [swapIdx_invol] at hinv
    rw [(beqFin_true_iff _ _).mpr hinv] at h1; cases h1
  · have hy := (beqFin_true_iff _ _).mp h1
    have hinv := congrArg (swapIdx a b) hy
    rw [swapIdx_invol] at hinv
    rw [(beqFin_true_iff _ _).mpr hinv] at h2; cases h2
  · rfl

theorem swapIdx_a {n : Nat} (a b : Fin n) : swapIdx a b a = b := by
  dsimp [swapIdx]; rw [beqFin_self]

def swapMat (n : Nat) (a b : Fin n) : Mat n :=
  fun i j => beqFin (swapIdx a b i) j

theorem swapMat_left_mul {n : Nat} (a b : Fin n) (M : Mat n) (i j : Fin n) :
    matMul (swapMat n a b) M i j = M (swapIdx a b i) j := by
  dsimp [matMul, swapMat]
  exact xorFin_delta_beq_left (swapIdx a b i) (fun k => M k j)

theorem swapMat_right_mul {n : Nat} (a b : Fin n) (M : Mat n) (i j : Fin n) :
    matMul M (swapMat n a b) i j = M i (swapIdx a b j) := by
  dsimp [matMul, swapMat]
  have h : (fun k => M i k && beqFin (swapIdx a b k) j) =
           (fun k => M i k && beqFin k (swapIdx a b j)) := by
    funext k; rw [swapIdx_eq_iff]
  rw [h, xorFin_delta_beq_right (swapIdx a b j) (fun k => M i k)]

theorem swapMat_sq {n : Nat} (a b : Fin n) :
    matMul (swapMat n a b) (swapMat n a b) = idMat n := by
  funext i j
  rw [swapMat_left_mul]
  dsimp [swapMat]; rw [swapIdx_invol, ← idMat_eq_beqFin]

theorem swapMat_invertible {n : Nat} (a b : Fin n) : isInvertible (swapMat n a b) :=
  ⟨swapMat n a b, swapMat_sq a b, swapMat_sq a b⟩

def elimColMat (n : Nat) (v : Fin (n + 1) → Bool) : Mat (n + 1) :=
  fun i j => xor (beqFin i j) (isPosNat i.1 && isZeroNat j.1 && v i)

private theorem xorFin_only_zero {n : Nat} (f : Fin (n + 1) → Bool) :
    xorFin (n + 1) (fun k => isZeroNat k.1 && f k) = f (0 : Fin (n + 1)) := by
  rw [xorFin_split_zero n (fun k => isZeroNat k.1 && f k)]
  have hz : xorFin n (fun i => isZeroNat (i.1 + 1) && f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = false := by
    have h0 : (fun i : Fin n => isZeroNat (i.1 + 1) && f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) = (fun _ => false) := by
      funext i; rfl
    rw [h0, xorFin_false]
  rw [hz, Bool.xor_false]
  rfl

theorem elimColMat_left_mul (n : Nat) (v : Fin (n + 1) → Bool) (M : Mat (n + 1)) (i j : Fin (n + 1)) :
    matMul (elimColMat n v) M i j = xor (M i j) (isPosNat i.1 && v i && M (0 : Fin (n + 1)) j) := by
  dsimp [matMul, elimColMat]
  have hsplit : (fun k => xor (beqFin i k) (isPosNat i.1 && isZeroNat k.1 && v i) && M k j) =
                (fun k => xor (beqFin i k && M k j) (isZeroNat k.1 && (isPosNat i.1 && v i && M k j))) := by
    funext k
    rw [Bool.and_xor_distrib_right]
    congr 1
    cases isPosNat i.1 <;> cases isZeroNat k.1 <;> cases v i <;> cases M k j <;> rfl
  rw [hsplit, xorFin_xor, xorFin_delta_beq_left i (fun k => M k j),
      xorFin_only_zero (fun k => isPosNat i.1 && v i && M k j)]

theorem elimColMat_sq (n : Nat) (v : Fin (n + 1) → Bool) :
    matMul (elimColMat n v) (elimColMat n v) = idMat (n + 1) := by
  funext i j
  rw [elimColMat_left_mul]
  dsimp [elimColMat]
  have h0 : isPosNat (0 : Nat) = false := rfl
  have hz : elimColMat n v (0 : Fin (n + 1)) j = isZeroNat j.1 := by
    dsimp [elimColMat]
    change xor (beqFin 0 j) (isPosNat 0 && isZeroNat j.1 && v 0) = isZeroNat j.1
    rw [h0, Bool.false_and, Bool.false_and, Bool.xor_false]
    dsimp [beqFin]
    cases hj : j.1 with
    | zero => rfl
    | succ m => rfl
  dsimp [elimColMat] at hz
  rw [hz, ← idMat_eq_beqFin]
  cases isPosNat i.1 <;> cases isZeroNat j.1 <;> cases v i <;> simp

theorem elimColMat_invertible (n : Nat) (v : Fin (n + 1) → Bool) : isInvertible (elimColMat n v) :=
  ⟨elimColMat n v, elimColMat_sq n v, elimColMat_sq n v⟩

def elimRowMat (n : Nat) (w : Fin (n + 1) → Bool) : Mat (n + 1) :=
  transMat (elimColMat n w)

theorem elimRowMat_invertible (n : Nat) (w : Fin (n + 1) → Bool) : isInvertible (elimRowMat n w) :=
  isInvertible_trans (elimColMat_invertible n w)

theorem elimRowMat_right_mul (n : Nat) (w : Fin (n + 1) → Bool) (M : Mat (n + 1)) (i j : Fin (n + 1)) :
    matMul M (elimRowMat n w) i j = xor (M i j) (isPosNat j.1 && w j && M i (0 : Fin (n + 1))) := by
  have ht : matMul M (elimRowMat n w) i j = transMat (matMul (elimColMat n w) (transMat M)) i j := by
    rw [transMat_mul, transMat_invol]; rfl
  rw [ht, transMat, elimColMat_left_mul]
  rfl

/-! ### 3. Block-1 Splitting (diag1Block / subMat) and Constructive Rank Factorization -/

def subMat {n : Nat} (M : Mat (n + 1)) : Mat n :=
  fun i j => M i.succ j.succ

def diag1Block {n : Nat} (M : Mat n) : Mat (n + 1) := fun i j =>
  match i, j with
  | ⟨0, _⟩,      ⟨0, _⟩      => true
  | ⟨0, _⟩,      ⟨_ + 1, _⟩  => false
  | ⟨_ + 1, _⟩,  ⟨0, _⟩      => false
  | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ => M ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩

theorem eq_diag1Block_of_cleared {n : Nat} (M : Mat (n + 1))
    (h00 : M ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = true)
    (hcol : ∀ i : Fin n, M i.succ ⟨0, Nat.zero_lt_succ n⟩ = false)
    (hrow : ∀ j : Fin n, M ⟨0, Nat.zero_lt_succ n⟩ j.succ = false) :
    M = diag1Block (subMat M) := by
  funext i j
  cases i with
  | mk iv hi =>
      cases iv with
      | zero =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero => exact h00
              | succ j' => exact hrow ⟨j', Nat.lt_of_succ_lt_succ hj⟩
      | succ i' =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero => exact hcol ⟨i', Nat.lt_of_succ_lt_succ hi⟩
              | succ j' => rfl

theorem diag1Block_id (n : Nat) : diag1Block (idMat n) = idMat (n + 1) := by
  funext i j
  rw [idMat_eq_beqFin]
  cases i with
  | mk iv hi =>
      cases iv with
      | zero =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero => rfl
              | succ j' => rfl
      | succ i' =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero => rfl
              | succ j' =>
                  dsimp [diag1Block]
                  rw [idMat_eq_beqFin]
                  dsimp [beqFin]
                  rfl

theorem diag1Block_mul {n : Nat} (A B : Mat n) :
    matMul (diag1Block A) (diag1Block B) = diag1Block (matMul A B) := by
  funext i j
  dsimp [matMul]
  rw [xorFin_split_zero n]
  cases i with
  | mk iv hi =>
      cases iv with
      | zero =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero =>
                  have htail : xorFin n (fun k =>
                      diag1Block A ⟨0, hi⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ &&
                      diag1Block B ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ⟨0, hj⟩) = false := by
                    have hz : (fun k : Fin n =>
                        diag1Block A ⟨0, hi⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ &&
                        diag1Block B ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ⟨0, hj⟩) = (fun _ => false) := by
                      funext k; rfl
                    rw [hz, xorFin_false]
                  rw [htail, Bool.xor_false]
                  rfl
              | succ j' =>
                  have hhead : (diag1Block A ⟨0, hi⟩ ⟨0, Nat.zero_lt_succ n⟩ &&
                                diag1Block B ⟨0, Nat.zero_lt_succ n⟩ ⟨j' + 1, hj⟩) = false := rfl
                  have htail : xorFin n (fun k =>
                      diag1Block A ⟨0, hi⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ &&
                      diag1Block B ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ⟨j' + 1, hj⟩) = false := by
                    have hz : (fun k : Fin n =>
                        diag1Block A ⟨0, hi⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ &&
                        diag1Block B ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ⟨j' + 1, hj⟩) = (fun _ => false) := by
                      funext k; rfl
                    rw [hz, xorFin_false]
                  rw [hhead, htail]; rfl
      | succ i' =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero =>
                  have hhead : (diag1Block A ⟨i' + 1, hi⟩ ⟨0, Nat.zero_lt_succ n⟩ &&
                                diag1Block B ⟨0, Nat.zero_lt_succ n⟩ ⟨0, hj⟩) = false := rfl
                  have htail : xorFin n (fun k =>
                      diag1Block A ⟨i' + 1, hi⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ &&
                      diag1Block B ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ⟨0, hj⟩) = false := by
                    have hz : (fun k : Fin n =>
                        diag1Block A ⟨i' + 1, hi⟩ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ &&
                        diag1Block B ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ⟨0, hj⟩) = (fun _ => false) := by
                      funext k
                      have hB0 : diag1Block B ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ ⟨0, hj⟩ = false := rfl
                      rw [hB0, Bool.and_false]
                    rw [hz, xorFin_false]
                  rw [hhead, htail]; rfl
              | succ j' =>
                  have hhead : (diag1Block A ⟨i' + 1, hi⟩ ⟨0, Nat.zero_lt_succ n⟩ &&
                                diag1Block B ⟨0, Nat.zero_lt_succ n⟩ ⟨j' + 1, hj⟩) = false := rfl
                  rw [hhead, Bool.false_xor]
                  rfl

theorem diag1Block_invertible {n : Nat} {A : Mat n} (hA : isInvertible A) :
    isInvertible (diag1Block A) := by
  obtain ⟨Ai, hAAi, hAiA⟩ := hA
  refine ⟨diag1Block Ai, ?_, ?_⟩
  · rw [diag1Block_mul, hAAi, diag1Block_id]
  · rw [diag1Block_mul, hAiA, diag1Block_id]

private theorem decide_eq_beqFin {n : Nat} (i j : Fin n) :
    decide (i = j) = beqFin i j :=
  idMat_eq_beqFin i j

theorem diag1Block_diagRankMat (n r : Nat) :
    diag1Block (diagRankMat n r) = diagRankMat (n + 1) (r + 1) := by
  funext i j
  dsimp [diagRankMat]
  rw [decide_eq_beqFin]
  cases i with
  | mk iv hi =>
      cases iv with
      | zero =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero =>
                  have h0 : decide (0 < r + 1) = true := decide_eq_true (Nat.zero_lt_succ r)
                  change true = (beqFin ⟨0, hi⟩ ⟨0, hj⟩ && decide (0 < r + 1))
                  rw [beqFin_self, h0]; rfl
              | succ j' =>
                  have hbf : beqFin ⟨0, hi⟩ ⟨j' + 1, hj⟩ = false := rfl
                  change false = (beqFin ⟨0, hi⟩ ⟨j' + 1, hj⟩ && decide (0 < r + 1))
                  rw [hbf, Bool.false_and]
      | succ i' =>
          cases j with
          | mk jv hj =>
              cases jv with
              | zero =>
                  have hbf : beqFin ⟨i' + 1, hi⟩ ⟨0, hj⟩ = false := rfl
                  change false = (beqFin ⟨i' + 1, hi⟩ ⟨0, hj⟩ && decide (i' + 1 < r + 1))
                  rw [hbf, Bool.false_and]
              | succ j' =>
                  dsimp [diag1Block, diagRankMat]
                  rw [decide_eq_beqFin]
                  have hbeq : beqFin ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ =
                              beqFin ⟨i' + 1, hi⟩ ⟨j' + 1, hj⟩ := by
                    dsimp [beqFin]; rfl
                  have hlt : decide (i' < r) = decide (i' + 1 < r + 1) := by
                    by_cases hc : i' < r
                    · rw [decide_eq_true hc, decide_eq_true (by omega)]
                    · rw [decide_eq_false hc, decide_eq_false (by omega)]
                  change (beqFin ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ && decide (i' < r)) =
                         (beqFin ⟨i' + 1, hi⟩ ⟨j' + 1, hj⟩ && decide (i' + 1 < r + 1))
                  rw [hbeq, hlt]

theorem gaussian_rank_factorization : (n : Nat) → (M : Mat n) →
    ∃ r : Nat, ∃ P Q : Mat n, r ≤ n ∧ isInvertible P ∧ isInvertible Q ∧
      matMul (matMul P M) Q = diagRankMat n r
  | 0, M => by
      refine ⟨0, idMat 0, idMat 0, Nat.le_refl 0,
              ⟨idMat 0, matMul_id_left _, matMul_id_left _⟩,
              ⟨idMat 0, matMul_id_left _, matMul_id_left _⟩, ?_⟩
      funext i; exact Fin.elim0 i
  | n + 1, M => by
      cases hp : findPivot (n + 1) M with
      | none =>
          have hzero := findPivot_none M hp
          refine ⟨0, idMat (n + 1), idMat (n + 1), Nat.zero_le (n + 1),
                  ⟨idMat (n + 1), matMul_id_left _, matMul_id_left _⟩,
                  ⟨idMat (n + 1), matMul_id_left _, matMul_id_left _⟩, ?_⟩
          rw [matMul_id_left, matMul_id_right]
          funext i j
          rw [hzero i j]
          dsimp [diagRankMat]
          have hfalse : decide (i.1 < 0) = false := decide_eq_false (Nat.not_lt_zero i.1)
          rw [hfalse, Bool.and_false]
      | some ij =>
          rcases ij with ⟨i0, j0⟩
          have hpiv : M i0 j0 = true := findPivot_some M hp
          let S_L := swapMat (n + 1) (0 : Fin (n + 1)) i0
          let S_R := swapMat (n + 1) (0 : Fin (n + 1)) j0
          let M1 := matMul (matMul S_L M) S_R
          have hM1_00 : M1 (0 : Fin (n + 1)) (0 : Fin (n + 1)) = true := by
            dsimp [M1, S_L, S_R]
            rw [swapMat_right_mul, swapMat_left_mul, swapIdx_a, swapIdx_a]
            exact hpiv
          let E_L := elimColMat n (fun i => M1 i (0 : Fin (n + 1)))
          let M2 := matMul E_L M1
          have h0p : isPosNat (0 : Fin (n + 1)).1 = false := rfl
          have hM2_00 : M2 (0 : Fin (n + 1)) (0 : Fin (n + 1)) = true := by
            dsimp [M2, E_L]
            rw [elimColMat_left_mul, h0p, Bool.false_and, Bool.false_and, Bool.xor_false]
            exact hM1_00
          have hM2_col : ∀ i : Fin n, M2 i.succ (0 : Fin (n + 1)) = false := by
            intro i
            dsimp [M2, E_L]
            rw [elimColMat_left_mul]
            have hp_pos : isPosNat i.succ.1 = true := rfl
            rw [hp_pos, Bool.true_and, hM1_00, Bool.and_true, Bool.xor_self]
          let E_R := elimRowMat n (fun j => M2 (0 : Fin (n + 1)) j)
          let M3 := matMul M2 E_R
          have hM3_00 : M3 (0 : Fin (n + 1)) (0 : Fin (n + 1)) = true := by
            dsimp [M3, E_R]
            rw [elimRowMat_right_mul, h0p, Bool.false_and, Bool.false_and, Bool.xor_false]
            exact hM2_00
          have hM3_col : ∀ i : Fin n, M3 i.succ (0 : Fin (n + 1)) = false := by
            intro i
            dsimp [M3, E_R]
            rw [elimRowMat_right_mul, h0p, Bool.false_and, Bool.false_and, Bool.xor_false]
            exact hM2_col i
          have hM3_row : ∀ j : Fin n, M3 (0 : Fin (n + 1)) j.succ = false := by
            intro j
            dsimp [M3, E_R]
            rw [elimRowMat_right_mul]
            have hp_pos : isPosNat j.succ.1 = true := rfl
            rw [hp_pos, Bool.true_and, hM2_00, Bool.and_true, Bool.xor_self]
          have hM3_block : M3 = diag1Block (subMat M3) :=
            eq_diag1Block_of_cleared M3 hM3_00 hM3_col hM3_row
          obtain ⟨r', Psub, Qsub, hr', hPsub, hQsub, hfac⟩ := gaussian_rank_factorization n (subMat M3)
          let P := matMul (diag1Block Psub) (matMul E_L S_L)
          let Q := matMul (matMul S_R E_R) (diag1Block Qsub)
          have hP : isInvertible P :=
            isInvertible_mul (diag1Block_invertible hPsub)
                             (isInvertible_mul (elimColMat_invertible n _) (swapMat_invertible _ _))
          have hQ : isInvertible Q :=
            isInvertible_mul (isInvertible_mul (swapMat_invertible _ _) (elimRowMat_invertible n _))
                             (diag1Block_invertible hQsub)
          refine ⟨r' + 1, P, Q, Nat.succ_le_succ hr', hP, hQ, ?_⟩
          have hstep1 : matMul (matMul P M) Q = matMul (diag1Block Psub) (matMul M3 (diag1Block Qsub)) := by
            simp only [P, Q, M3, M2, M1, matMul_assoc]
          have hstep2 : matMul (diag1Block Psub) (matMul M3 (diag1Block Qsub)) =
                        diag1Block (matMul (matMul Psub (subMat M3)) Qsub) := by
            have hb := congrArg (fun X => matMul (diag1Block Psub) (matMul X (diag1Block Qsub))) hM3_block
            rw [hb, diag1Block_mul, diag1Block_mul, ← matMul_assoc]
          rw [hstep1, hstep2, hfac, diag1Block_diagRankMat]

/-- Complete Constructive Target A1 Matrix Sumset Closure:
    GL_m(F_2) + GL_m(F_2) = Mat_m(F_2) for ALL m >= 2 and ALL M in Mat_m(F_2). -/
theorem all_mat_in_GL_sumset (m : Nat) (hm : 2 ≤ m) (M : Mat m) :
    ∃ A B : Mat m, isInvertible A ∧ isInvertible B ∧ matXor A B = M := by
  obtain ⟨r, P, Q, hr, hP, hQ, hfac⟩ := gaussian_rank_factorization m M
  obtain ⟨D1, D2, hD1, hD2, hDX⟩ := diagRankMat_in_GL_sumset_all_m m r hm hr
  rw [← hfac] at hDX
  exact conj_GL_sumset_all_m M P Q D1 D2 hP hQ hD1 hD2 hDX

end MultiSeam.F2Gaussian
