/-
  MultiSeam.SumsetGL — Constructive all-m matrix sumset theorem
  GL_m(F_2) + GL_m(F_2) = Mat_m(F_2) for m >= 2 (and GL_1 singleton collapse),
  forming the core lower-bound engine for Target A1 (Known-Support Real-Clifford
  Predetermined vs. Adaptive 1-Query Trichotomy).

  Core Lean 4 (v4.35.0) only: 0 mathlib, 0 sorry, 0 native_decide, 0 Classical.choice.
-/

namespace MultiSeam.SumsetGL

/-! ### 1. Constructive F_2 matrix algebra via top-peeling xorFin -/

/-- m x m matrix over F_2. -/
abbrev Mat (m : Nat) := Fin m → Fin m → Bool

def zeroMat (m : Nat) : Mat m := fun _ _ => false

def idMat (m : Nat) : Mat m := fun i j => decide (i = j)

def matXor {m : Nat} (A B : Mat m) : Mat m := fun i j => xor (A i j) (B i j)

/-- Constructive XOR reduction over Fin n (peeling from index n) without Classical.choice. -/
def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0,     _ => false
  | n + 1, f => xor (xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => xorFin m (fun k => A i k && B k j)

def isInvertible {m : Nat} (A : Mat m) : Prop :=
  ∃ B : Mat m, matMul A B = idMat m ∧ matMul B A = idMat m

theorem xorFin_congr : (n : Nat) → {f g : Fin n → Bool} →
    (∀ i, f i = g i) → xorFin n f = xorFin n g
  | 0,     _, _, _ => rfl
  | n + 1, _, _, h => by
      dsimp [xorFin]
      rw [h ⟨n, Nat.lt_succ_self n⟩]
      exact congrArg (fun b => xor b _)
        (xorFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩))

theorem xorFin_false : (n : Nat) → xorFin n (fun _ => false) = false
  | 0     => rfl
  | n + 1 => by dsimp [xorFin]; rw [xorFin_false n]; rfl

theorem xorFin_xor : (n : Nat) → (f g : Fin n → Bool) →
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g)
  | 0,     _, _ => rfl
  | n + 1, f, g => by
      dsimp [xorFin]
      rw [xorFin_xor n]
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> cases g ⟨n, Nat.lt_succ_self n⟩ <;>
        cases xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;>
        cases xorFin n (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;> rfl

theorem xorFin_and_left : (n : Nat) → (c : Bool) → (f : Fin n → Bool) →
    xorFin n (fun i => c && f i) = (c && xorFin n f)
  | 0,     c, _ => by cases c <;> rfl
  | n + 1, c, f => by
      dsimp [xorFin]
      rw [xorFin_and_left n c]
      cases c <;> cases f ⟨n, Nat.lt_succ_self n⟩ <;>
        cases xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;> rfl

theorem xorFin_and_right : (n : Nat) → (f : Fin n → Bool) → (c : Bool) →
    xorFin n (fun i => f i && c) = (xorFin n f && c)
  | 0,     _, c => by cases c <;> rfl
  | n + 1, f, c => by
      dsimp [xorFin]
      rw [xorFin_and_right n _ c]
      cases c <;> cases f ⟨n, Nat.lt_succ_self n⟩ <;>
        cases xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;> rfl

theorem xorFin_swap : (n1 n2 : Nat) → (f : Fin n1 → Fin n2 → Bool) →
    xorFin n1 (fun i => xorFin n2 (fun j => f i j)) =
    xorFin n2 (fun j => xorFin n1 (fun i => f i j))
  | 0,     n2, _ => (xorFin_false n2).symm
  | n1 + 1, n2, f => by
      dsimp [xorFin]
      rw [xorFin_swap n1 n2, ← xorFin_xor]

theorem xorFin_delta_left : (n : Nat) → (k : Fin n) → (f : Fin n → Bool) →
    xorFin n (fun i => decide (i = k) && f i) = f k
  | 0,     k, _ => Fin.elim0 k
  | n + 1, ⟨kv, hkv⟩, f => by
      dsimp [xorFin]
      by_cases hkn : kv = n
      · subst hkn
        have hrest : ∀ i : Fin kv,
            (decide ((⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (kv + 1)) = ⟨kv, hkv⟩) &&
              f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = false := by
          intro ⟨iv, hiv⟩
          have hne : (⟨iv, Nat.lt_succ_of_lt hiv⟩ : Fin (kv + 1)) ≠ ⟨kv, hkv⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only at hv
            omega
          rw [decide_eq_false hne, Bool.false_and]
        have heq_f : f ⟨kv, Nat.lt_succ_self kv⟩ = f ⟨kv, hkv⟩ := rfl
        rw [xorFin_congr kv hrest, xorFin_false kv, Bool.false_xor, heq_f,
            decide_eq_true rfl, Bool.true_and]
      · have hlt : kv < n := by omega
        have htop_ne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨kv, hkv⟩ := by
          intro heq
          exact hkn (congrArg Fin.val heq).symm
        have hsub : ∀ i : Fin n,
            decide ((⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨kv, hkv⟩) =
            decide (i = ⟨kv, hlt⟩) := by
          intro ⟨iv, hiv⟩
          by_cases hik : iv = kv
          · subst hik
            rw [decide_eq_true (Fin.ext rfl), decide_eq_true (Fin.ext rfl)]
          · have h1 : (⟨iv, Nat.lt_succ_of_lt hiv⟩ : Fin (n + 1)) ≠ ⟨kv, hkv⟩ :=
              fun heq => hik (congrArg Fin.val heq)
            have h2 : (⟨iv, hiv⟩ : Fin n) ≠ ⟨kv, hlt⟩ :=
              fun heq => hik (congrArg Fin.val heq)
            rw [decide_eq_false h1, decide_eq_false h2]
        have hcon : xorFin n (fun i =>
              decide ((⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨kv, hkv⟩) &&
                f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            xorFin n (fun i => decide (i = ⟨kv, hlt⟩) && f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
          xorFin_congr n (fun i => by rw [hsub i])
        rw [decide_eq_false htop_ne, Bool.false_and, Bool.xor_false, hcon,
            xorFin_delta_left n ⟨kv, hlt⟩]

theorem xorFin_delta_right (n : Nat) (k : Fin n) (f : Fin n → Bool) :
    xorFin n (fun i => f i && decide (i = k)) = f k := by
  have hc : (fun i => f i && decide (i = k)) = (fun i => decide (i = k) && f i) :=
    funext (fun i => Bool.and_comm _ _)
  rw [hc, xorFin_delta_left]

theorem matMul_assoc {m : Nat} (A B C : Mat m) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp [matMul]
  have hl : (fun k => xorFin m (fun l => A i l && B l k) && C k j) =
      (fun k => xorFin m (fun l => (A i l && B l k) && C k j)) :=
    funext (fun k => (xorFin_and_right m _ _).symm)
  have hr : (fun l => A i l && xorFin m (fun k => B l k && C k j)) =
      (fun l => xorFin m (fun k => A i l && (B l k && C k j))) :=
    funext (fun l => (xorFin_and_left m _ _).symm)
  rw [hl, hr, xorFin_swap]
  exact xorFin_congr m (fun l => xorFin_congr m (fun k => Bool.and_assoc _ _ _))

theorem matMul_id_left {m : Nat} (A : Mat m) : matMul (idMat m) A = A := by
  funext i j
  dsimp [matMul, idMat]
  have hs : (fun k => decide (i = k) && A k j) = (fun k => decide (k = i) && A k j) :=
    funext (fun k => by
      by_cases h : k = i
      · subst h; simp
      · have h' : i ≠ k := fun he => h he.symm
        simp [h, h'])
  rw [hs, xorFin_delta_left]

theorem matMul_id_right {m : Nat} (A : Mat m) : matMul A (idMat m) = A := by
  funext i j
  dsimp [matMul, idMat]
  exact xorFin_delta_right m j (fun k => A i k)

theorem matMul_xor_left {m : Nat} (A1 A2 B : Mat m) :
    matMul (matXor A1 A2) B = matXor (matMul A1 B) (matMul A2 B) := by
  funext i j
  dsimp [matMul, matXor]
  have hd : (fun k => xor (A1 i k) (A2 i k) && B k j) =
      (fun k => xor (A1 i k && B k j) (A2 i k && B k j)) :=
    funext (fun k => by cases A1 i k <;> cases A2 i k <;> cases B k j <;> rfl)
  rw [hd, xorFin_xor]

theorem matMul_xor_right {m : Nat} (A B1 B2 : Mat m) :
    matMul A (matXor B1 B2) = matXor (matMul A B1) (matMul A B2) := by
  funext i j
  dsimp [matMul, matXor]
  have hd : (fun k => A i k && xor (B1 k j) (B2 k j)) =
      (fun k => xor (A i k && B1 k j) (A i k && B2 k j)) :=
    funext (fun k => by cases A i k <;> cases B1 k j <;> cases B2 k j <;> rfl)
  rw [hd, xorFin_xor]

theorem isInvertible_mul {m : Nat} {A B : Mat m}
    (hA : isInvertible A) (hB : isInvertible B) : isInvertible (matMul A B) := by
  obtain ⟨Ai, hAAi, hAiA⟩ := hA
  obtain ⟨Bi, hBBi, hBiB⟩ := hB
  refine ⟨matMul Bi Ai, ?_, ?_⟩
  · rw [matMul_assoc, ← matMul_assoc B Bi Ai, hBBi, matMul_id_left, hAAi]
  · rw [matMul_assoc, ← matMul_assoc Ai A B, hAiA, matMul_id_left, hBiB]

/-- Conjugation preservation: if M = Pinv * diag * Qinv and diag = A ^ B with A, B in GL_m,
    then M = (Pinv * A * Qinv) ^ (Pinv * B * Qinv) with both summands in GL_m(F_2)! -/
theorem conj_GL_sumset_all_m {m : Nat} (M P Q A B : Mat m)
    (hP : isInvertible P) (hQ : isInvertible Q)
    (hA : isInvertible A) (hB : isInvertible B)
    (hfac : matXor A B = matMul (matMul P M) Q) :
    ∃ C1 C2 : Mat m, isInvertible C1 ∧ isInvertible C2 ∧ matXor C1 C2 = M := by
  obtain ⟨Pi, hPPi, hPiP⟩ := hP
  obtain ⟨Qi, hQQi, hQiQ⟩ := hQ
  have hPi_inv : isInvertible Pi := ⟨P, hPiP, hPPi⟩
  have hQi_inv : isInvertible Qi := ⟨Q, hQiQ, hQQi⟩
  refine ⟨matMul (matMul Pi A) Qi, matMul (matMul Pi B) Qi,
          isInvertible_mul (isInvertible_mul hPi_inv hA) hQi_inv,
          isInvertible_mul (isInvertible_mul hPi_inv hB) hQi_inv, ?_⟩
  rw [← matMul_xor_left, ← matMul_xor_right, hfac]
  rw [matMul_assoc Pi (matMul (matMul P M) Q) Qi,
      matMul_assoc (matMul P M) Q Qi, hQQi, matMul_id_right,
      ← matMul_assoc Pi P M, hPiP, matMul_id_left]

/-! ### 2. Block-diagonal join, invertibility preservation, and canonical rank-r decomposition -/

/-- Canonical rank-r normal form diag(I_r, 0_{m-r}) in Mat m. -/
def diagRankMat (m r : Nat) : Mat m :=
  fun i j => decide (i = j) && decide (i.1 < r)

/-- Block-diagonal join of Mat a and Mat b into Mat (a + b). -/
def blockDiag {a b : Nat} (A : Mat a) (B : Mat b) : Mat (a + b) :=
  fun i j =>
    if hi : i.1 < a then
      if hj : j.1 < a then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else false
    else
      if hj : j.1 < a then false else B ⟨i.1 - a, by omega⟩ ⟨j.1 - a, by omega⟩

private theorem blockDiag_lt_lt {a b : Nat} (A : Mat a) (B : Mat b)
    (i j : Fin (a + b)) (hi : i.1 < a) (hj : j.1 < a) :
    blockDiag A B i j = A ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
  dsimp [blockDiag]; split <;> first | rfl | contradiction

private theorem blockDiag_lt_ge {a b : Nat} (A : Mat a) (B : Mat b)
    (i j : Fin (a + b)) (hi : i.1 < a) (hj : ¬ j.1 < a) :
    blockDiag A B i j = false := by
  dsimp [blockDiag]; split <;> first | rfl | contradiction

private theorem blockDiag_ge_lt {a b : Nat} (A : Mat a) (B : Mat b)
    (i j : Fin (a + b)) (hi : ¬ i.1 < a) (hj : j.1 < a) :
    blockDiag A B i j = false := by
  dsimp [blockDiag]; split <;> first | rfl | contradiction

private theorem blockDiag_ge_ge {a b : Nat} (A : Mat a) (B : Mat b)
    (i j : Fin (a + b)) (hi : ¬ i.1 < a) (hj : ¬ j.1 < a) :
    blockDiag A B i j = B ⟨i.1 - a, by omega⟩ ⟨j.1 - a, by omega⟩ := by
  dsimp [blockDiag]; split <;> first | rfl | contradiction

theorem blockDiag_xor {a b : Nat} (A1 A2 : Mat a) (B1 B2 : Mat b) :
    matXor (blockDiag A1 B1) (blockDiag A2 B2) = blockDiag (matXor A1 A2) (matXor B1 B2) := by
  funext i j
  dsimp [matXor]
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · rw [blockDiag_lt_lt A1 B1 i j hi hj, blockDiag_lt_lt A2 B2 i j hi hj,
        blockDiag_lt_lt (matXor A1 A2) (matXor B1 B2) i j hi hj]; rfl
  · rw [blockDiag_lt_ge A1 B1 i j hi hj, blockDiag_lt_ge A2 B2 i j hi hj,
        blockDiag_lt_ge (matXor A1 A2) (matXor B1 B2) i j hi hj]; rfl
  · rw [blockDiag_ge_lt A1 B1 i j hi hj, blockDiag_ge_lt A2 B2 i j hi hj,
        blockDiag_ge_lt (matXor A1 A2) (matXor B1 B2) i j hi hj]; rfl
  · rw [blockDiag_ge_ge A1 B1 i j hi hj, blockDiag_ge_ge A2 B2 i j hi hj,
        blockDiag_ge_ge (matXor A1 A2) (matXor B1 B2) i j hi hj]; rfl

private theorem xorFin_split : (a b : Nat) → (f : Fin (a + b) → Bool) →
    xorFin (a + b) f =
      xor (xorFin a (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b)⟩))
          (xorFin b (fun j => f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩))
  | a, 0, f => by
      dsimp [xorFin]
      rw [Bool.xor_false]
  | a, b + 1, f => by
      dsimp [xorFin]
      rw [xorFin_split a b (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩)]
      have hL : xorFin a (fun i => f ⟨i.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a b))⟩) =
                xorFin a (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a (b + 1))⟩) :=
        xorFin_congr a (fun i => rfl)
      have hR : xorFin b (fun j => f ⟨a + j.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 a)⟩) =
                xorFin b (fun j => f ⟨a + j.1, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.2) a⟩) :=
        xorFin_congr b (fun j => rfl)
      rw [hL, hR]
      cases xorFin a (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right a (b + 1))⟩) <;>
        cases xorFin b (fun j => f ⟨a + j.1, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.2) a⟩) <;>
        cases f ⟨a + b, Nat.lt_succ_self (a + b)⟩ <;> rfl

theorem blockDiag_mul {a b : Nat} (A1 A2 : Mat a) (B1 B2 : Mat b) :
    matMul (blockDiag A1 B1) (blockDiag A2 B2) = blockDiag (matMul A1 A2) (matMul B1 B2) := by
  funext i j
  dsimp [matMul]
  rw [xorFin_split a b]
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · have hR : xorFin b (fun k =>
        blockDiag A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ &&
        blockDiag A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j) = false := by
      have hz : ∀ k : Fin b,
          (blockDiag A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ &&
           blockDiag A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j) = false := by
        intro k
        have hnk : ¬ (a + k.1 < a) := by omega
        rw [blockDiag_lt_ge A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ hi hnk, Bool.false_and]
      rw [xorFin_congr b hz, xorFin_false b]
    have hL : xorFin a (fun k =>
        blockDiag A1 B1 i ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ &&
        blockDiag A2 B2 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ j) =
              xorFin a (fun k => A1 ⟨i.1, hi⟩ k && A2 k ⟨j.1, hj⟩) := by
      refine xorFin_congr a (fun k => ?_)
      rw [blockDiag_lt_lt A1 B1 i ⟨k.1, _⟩ hi k.2, blockDiag_lt_lt A2 B2 ⟨k.1, _⟩ j k.2 hj]
    rw [hR, Bool.xor_false, hL, blockDiag_lt_lt (matMul A1 A2) (matMul B1 B2) i j hi hj]
    rfl
  · have hL : xorFin a (fun k =>
        blockDiag A1 B1 i ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ &&
        blockDiag A2 B2 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ j) = false := by
      have hz : ∀ k : Fin a,
          (blockDiag A1 B1 i ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ &&
           blockDiag A2 B2 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ j) = false := by
        intro k
        rw [blockDiag_lt_ge A2 B2 ⟨k.1, _⟩ j k.2 hj, Bool.and_false]
      rw [xorFin_congr a hz, xorFin_false a]
    have hR : xorFin b (fun k =>
        blockDiag A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ &&
        blockDiag A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j) = false := by
      have hz : ∀ k : Fin b,
          (blockDiag A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ &&
           blockDiag A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j) = false := by
        intro k
        have hnk : ¬ (a + k.1 < a) := by omega
        rw [blockDiag_lt_ge A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ hi hnk, Bool.false_and]
      rw [xorFin_congr b hz, xorFin_false b]
    rw [hL, hR, blockDiag_lt_ge (matMul A1 A2) (matMul B1 B2) i j hi hj]; rfl
  · have hL : xorFin a (fun k =>
        blockDiag A1 B1 i ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ &&
        blockDiag A2 B2 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ j) = false := by
      have hz : ∀ k : Fin a,
          (blockDiag A1 B1 i ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ &&
           blockDiag A2 B2 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ j) = false := by
        intro k
        rw [blockDiag_ge_lt A1 B1 i ⟨k.1, _⟩ hi k.2, Bool.false_and]
      rw [xorFin_congr a hz, xorFin_false a]
    have hR : xorFin b (fun k =>
        blockDiag A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ &&
        blockDiag A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j) = false := by
      have hz : ∀ k : Fin b,
          (blockDiag A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ &&
           blockDiag A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j) = false := by
        intro k
        have hnk : ¬ (a + k.1 < a) := by omega
        rw [blockDiag_ge_lt A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j hnk hj, Bool.and_false]
      rw [xorFin_congr b hz, xorFin_false b]
    rw [hL, hR, blockDiag_ge_lt (matMul A1 A2) (matMul B1 B2) i j hi hj]; rfl
  · have hL : xorFin a (fun k =>
        blockDiag A1 B1 i ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ &&
        blockDiag A2 B2 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ j) = false := by
      have hz : ∀ k : Fin a,
          (blockDiag A1 B1 i ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ &&
           blockDiag A2 B2 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right a b)⟩ j) = false := by
        intro k
        rw [blockDiag_ge_lt A1 B1 i ⟨k.1, _⟩ hi k.2, Bool.false_and]
      rw [xorFin_congr a hz, xorFin_false a]
    have hR : xorFin b (fun k =>
        blockDiag A1 B1 i ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ &&
        blockDiag A2 B2 ⟨a + k.1, Nat.add_lt_add_left k.2 a⟩ j) =
              xorFin b (fun k => B1 ⟨i.1 - a, by omega⟩ k && B2 k ⟨j.1 - a, by omega⟩) := by
      refine xorFin_congr b (fun k => ?_)
      have hnk : ¬ (a + k.1 < a) := by omega
      rw [blockDiag_ge_ge A1 B1 i ⟨a + k.1, _⟩ hi hnk, blockDiag_ge_ge A2 B2 ⟨a + k.1, _⟩ j hnk hj]
      have hkeq : (⟨a + k.1 - a, by omega⟩ : Fin b) = k := Fin.ext (by dsimp; omega)
      rw [hkeq]
    rw [hL, Bool.false_xor, hR, blockDiag_ge_ge (matMul A1 A2) (matMul B1 B2) i j hi hj]
    rfl

theorem blockDiag_idMat (a b : Nat) : blockDiag (idMat a) (idMat b) = idMat (a + b) := by
  funext i j
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · rw [blockDiag_lt_lt _ _ i j hi hj]
    dsimp [idMat]
    by_cases he : i = j
    · subst he; rw [decide_eq_true rfl, decide_eq_true rfl]
    · have h1 : (⟨i.1, hi⟩ : Fin a) ≠ ⟨j.1, hj⟩ :=
        fun h => he (Fin.ext (congrArg (Fin.val : Fin a → Nat) h))
      rw [decide_eq_false h1, decide_eq_false he]
  · rw [blockDiag_lt_ge _ _ i j hi hj]
    dsimp [idMat]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    exact (decide_eq_false hne).symm
  · rw [blockDiag_ge_lt _ _ i j hi hj]
    dsimp [idMat]
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    exact (decide_eq_false hne).symm
  · rw [blockDiag_ge_ge _ _ i j hi hj]
    dsimp [idMat]
    by_cases he : i = j
    · subst he; rw [decide_eq_true rfl, decide_eq_true rfl]
    · have h1 : (⟨i.1 - a, by omega⟩ : Fin b) ≠ ⟨j.1 - a, by omega⟩ := by
        intro h
        have hv := congrArg (Fin.val : Fin b → Nat) h
        dsimp only at hv
        exact he (Fin.ext (by omega))
      rw [decide_eq_false h1, decide_eq_false he]

theorem blockDiag_invertible {a b : Nat} {A : Mat a} {B : Mat b}
    (hA : isInvertible A) (hB : isInvertible B) : isInvertible (blockDiag A B) := by
  obtain ⟨Ai, hAAi, hAiA⟩ := hA
  obtain ⟨Bi, hBBi, hBiB⟩ := hB
  refine ⟨blockDiag Ai Bi, ?_, ?_⟩
  · rw [blockDiag_mul, hAAi, hBBi, blockDiag_idMat]
  · rw [blockDiag_mul, hAiA, hBiB, blockDiag_idMat]

/-! ### 3. The 4 atomic invertible block pairs and constructive all-m >= 2 sumset theorem -/

private def matFromList {m : Nat} (rows : List (List Bool)) : Mat m :=
  fun i j => ((rows.getD i.1 []).getD j.1 false)

private theorem mat_ext_decide {m : Nat} {A B : Mat m}
    (h : decide (∀ i : Fin m, ∀ j : Fin m, A i j = B i j) = true) : A = B := by
  funext i j
  exact of_decide_eq_true h i j

-- Atomic (1x1, rank 0): Z1 = [1], Z2 = [1]
private def atomZ1 : Mat 1 := idMat 1
private def atomZ2 : Mat 1 := idMat 1

private theorem atomZ_spec :
    isInvertible atomZ1 ∧ isInvertible atomZ2 ∧ matXor atomZ1 atomZ2 = diagRankMat 1 0 := by
  refine ⟨⟨atomZ1, ?_, ?_⟩, ⟨atomZ2, ?_, ?_⟩, ?_⟩
  · exact matMul_id_left atomZ1
  · exact matMul_id_left atomZ1
  · exact matMul_id_left atomZ2
  · exact matMul_id_left atomZ2
  · apply mat_ext_decide; decide

-- Atomic (2x2, rank 1): D1 = [[0,1],[1,0]], D2 = [[1,1],[1,0]]
private def atomD1 : Mat 2 := fun i j => decide (i.1 ≠ j.1)
private def atomD2 : Mat 2 := fun i j => !(decide (i.1 = 1) && decide (j.1 = 1))
private def atomD2Inv : Mat 2 := fun i j => !(decide (i.1 = 0) && decide (j.1 = 0))

private theorem atomD_spec :
    isInvertible atomD1 ∧ isInvertible atomD2 ∧ matXor atomD1 atomD2 = diagRankMat 2 1 := by
  refine ⟨⟨atomD1, ?_, ?_⟩, ⟨atomD2Inv, ?_, ?_⟩, ?_⟩
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide

-- Atomic (2x2, rank 2): B1 = [[1,1],[1,0]], B2 = [[0,1],[1,1]]
private def atomB1 : Mat 2 := fun i j => !(decide (i.1 = 1) && decide (j.1 = 1))
private def atomB1Inv : Mat 2 := fun i j => !(decide (i.1 = 0) && decide (j.1 = 0))
private def atomB2 : Mat 2 := fun i j => !(decide (i.1 = 0) && decide (j.1 = 0))

private theorem atomB_spec :
    isInvertible atomB1 ∧ isInvertible atomB2 ∧ matXor atomB1 atomB2 = diagRankMat 2 2 := by
  refine ⟨⟨atomB1Inv, ?_, ?_⟩, ⟨atomB1, ?_, ?_⟩, ?_⟩
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide

-- Atomic (3x3, rank 3): T1 = [[0,1,0],[0,0,1],[1,1,0]], T2 = [[1,1,0],[0,1,1],[1,1,1]]
private def atomT1 : Mat 3 := fun i j =>
  (decide (i.1 = 0) && decide (j.1 = 1)) ||
  (decide (i.1 = 1) && decide (j.1 = 2)) ||
  (decide (i.1 = 2) && (decide (j.1 = 0) || decide (j.1 = 1)))

private def atomT1Inv : Mat 3 := fun i j =>
  (decide (i.1 = 0) && (decide (j.1 = 0) || decide (j.1 = 2))) ||
  (decide (i.1 = 1) && decide (j.1 = 0)) ||
  (decide (i.1 = 2) && decide (j.1 = 1))

private def atomT2 : Mat 3 := fun i j =>
  !((decide (i.1 = 0) && decide (j.1 = 2)) || (decide (i.1 = 1) && decide (j.1 = 0)))

private def atomT2Inv : Mat 3 := fun i j =>
  (decide (i.1 = 0) && (decide (j.1 = 1) || decide (j.1 = 2))) ||
  (decide (i.1 = 1) && (decide (j.1 = 0) || decide (j.1 = 1) || decide (j.1 = 2))) ||
  (decide (i.1 = 2) && (decide (j.1 = 0) || decide (j.1 = 2)))

private theorem atomT_spec :
    isInvertible atomT1 ∧ isInvertible atomT2 ∧ matXor atomT1 atomT2 = diagRankMat 3 3 := by
  refine ⟨⟨atomT1Inv, ?_, ?_⟩, ⟨atomT2Inv, ?_, ?_⟩, ?_⟩
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide
  · apply mat_ext_decide; decide

private theorem diagRankMat_blockDiag (a b r1 r2 : Nat) (hr1 : r1 ≤ a)
    (hfull : r2 = 0 ∨ r1 = a) :
    blockDiag (diagRankMat a r1) (diagRankMat b r2) = diagRankMat (a + b) (r1 + r2) := by
  funext i j
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · rw [blockDiag_lt_lt _ _ i j hi hj]
    dsimp [diagRankMat]
    have hlt_eq : decide (i.1 < r1) = decide (i.1 < r1 + r2) := by
      cases hfull with
      | inl hr2 => subst hr2; rfl
      | inr hra =>
          subst hra
          have h1 : i.1 < r1 := hi
          have h2 : i.1 < r1 + r2 := by omega
          rw [decide_eq_true h1, decide_eq_true h2]
    by_cases hij : i = j
    · subst hij; rw [decide_eq_true rfl, decide_eq_true rfl, Bool.true_and, Bool.true_and, hlt_eq]
    · have h1 : (⟨i.1, hi⟩ : Fin a) ≠ ⟨j.1, hj⟩ :=
        fun h => hij (Fin.ext (congrArg (Fin.val : Fin a → Nat) h))
      rw [decide_eq_false h1, decide_eq_false hij]; rfl
  · rw [blockDiag_lt_ge _ _ i j hi hj]
    dsimp [diagRankMat]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    rw [decide_eq_false hne]; rfl
  · rw [blockDiag_ge_lt _ _ i j hi hj]
    dsimp [diagRankMat]
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [decide_eq_false hne]; rfl
  · rw [blockDiag_ge_ge _ _ i j hi hj]
    dsimp [diagRankMat]
    by_cases hij : i = j
    · subst hij
      rw [decide_eq_true rfl, decide_eq_true rfl, Bool.true_and, Bool.true_and]
      cases hfull with
      | inl hr2 =>
          subst hr2
          have hf1 : ¬ (i.1 - a < 0) := by omega
          have hf2 : ¬ (i.1 < r1 + 0) := by omega
          rw [decide_eq_false hf1, decide_eq_false hf2]
      | inr hra =>
          subst hra
          by_cases hc : i.1 - r1 < r2
          · have hc2 : i.1 < r1 + r2 := by omega
            rw [decide_eq_true hc, decide_eq_true hc2]
          · have hc2 : ¬ (i.1 < r1 + r2) := by omega
            rw [decide_eq_false hc, decide_eq_false hc2]
    · have h1 : (⟨i.1 - a, by omega⟩ : Fin b) ≠ ⟨j.1 - a, by omega⟩ := by
        intro h; have hv := congrArg (Fin.val : Fin b → Nat) h; dsimp only at hv; exact hij (Fin.ext (by omega))
      rw [decide_eq_false h1, decide_eq_false hij]; rfl

private theorem pad_zero_sumset {r : Nat} (A B : Mat r)
    (hA : isInvertible A) (hB : isInvertible B)
    (hxor : matXor A B = diagRankMat r r) :
    ∀ k : Nat, ∃ C1 C2 : Mat (r + k),
      isInvertible C1 ∧ isInvertible C2 ∧ matXor C1 C2 = diagRankMat (r + k) r
  | 0     => ⟨A, B, hA, hB, hxor⟩
  | k + 1 => by
      obtain ⟨C1, C2, hC1, hC2, hCxor⟩ := pad_zero_sumset A B hA hB hxor k
      obtain ⟨hZ1, hZ2, hZxor⟩ := atomZ_spec
      refine ⟨blockDiag (a := r + k) (b := 1) C1 atomZ1,
              blockDiag (a := r + k) (b := 1) C2 atomZ2,
              blockDiag_invertible hC1 hZ1, blockDiag_invertible hC2 hZ2, ?_⟩
      rw [blockDiag_xor, hCxor, hZxor, diagRankMat_blockDiag (r + k) 1 r 0 (by omega) (Or.inl rfl)]
      rfl

private theorem diagFull_even_sumset : (s : Nat) →
    ∃ A B : Mat (2 * s), isInvertible A ∧ isInvertible B ∧ matXor A B = diagRankMat (2 * s) (2 * s)
  | 0     => ⟨idMat 0, idMat 0, ⟨idMat 0, matMul_id_left _, matMul_id_left _⟩,
              ⟨idMat 0, matMul_id_left _, matMul_id_left _⟩,
              by funext i; exact Fin.elim0 i⟩
  | s + 1 => by
      obtain ⟨A0, B0, hA0, hB0, hX0⟩ := diagFull_even_sumset s
      obtain ⟨hB1, hB2, hBX⟩ := atomB_spec
      have heq : 2 * (s + 1) = 2 * s + 2 := by omega
      rw [heq]
      refine ⟨blockDiag A0 atomB1, blockDiag B0 atomB2,
              blockDiag_invertible hA0 hB1, blockDiag_invertible hB0 hB2, ?_⟩
      rw [blockDiag_xor, hX0, hBX, diagRankMat_blockDiag (2 * s) 2 (2 * s) 2 (Nat.le_refl _) (Or.inr rfl)]

private theorem diagFull_odd_ge3_sumset (s : Nat) :
    ∃ A B : Mat (2 * s + 3), isInvertible A ∧ isInvertible B ∧ matXor A B = diagRankMat (2 * s + 3) (2 * s + 3) := by
  obtain ⟨A0, B0, hA0, hB0, hX0⟩ := diagFull_even_sumset s
  obtain ⟨hT1, hT2, hTX⟩ := atomT_spec
  refine ⟨blockDiag A0 atomT1, blockDiag B0 atomT2,
          blockDiag_invertible hA0 hT1, blockDiag_invertible hB0 hT2, ?_⟩
  rw [blockDiag_xor, hX0, hTX, diagRankMat_blockDiag (2 * s) 3 (2 * s) 3 (Nat.le_refl _) (Or.inr rfl)]

private def mat_cast {a b : Nat} (h : a = b) (A : Mat a) : Mat b :=
  fun i j => A ⟨i.1, h ▸ i.2⟩ ⟨j.1, h ▸ j.2⟩

private theorem isInvertible_cast {a b : Nat} (h : a = b) (A : Mat a) (hA : isInvertible A) :
    isInvertible (mat_cast h A) := by
  subst h; exact hA

private theorem matXor_cast {a b : Nat} (h : a = b) (A B : Mat a) :
    matXor (mat_cast h A) (mat_cast h B) = mat_cast h (matXor A B) := by
  subst h; rfl

private theorem diagRankMat_cast {a b r : Nat} (h : a = b) :
    mat_cast h (diagRankMat a r) = diagRankMat b r := by
  subst h; rfl

private theorem diagRankMat_cast_eq {a b r1 r2 : Nat} (h : a = b) (hr : r1 = r2) :
    mat_cast h (diagRankMat a r1) = diagRankMat b r2 := by
  subst h; subst hr; rfl

/-- Main Constructive Sumset Theorem (Target A1 Core):
    for ALL m >= 2 and ALL ranks 0 <= r <= m, diag(I_r, 0_{m-r}) decomposes as A ^ B
    with both A, B invertible in GL_m(F_2). Combined with `conj_GL_sumset_all_m`,
    this yields GL_m(F_2) + GL_m(F_2) = Mat_m(F_2) for every m >= 2. -/
theorem diagRankMat_in_GL_sumset_all_m (m r : Nat) (hm : 2 ≤ m) (hr : r ≤ m) :
    ∃ A B : Mat m, isInvertible A ∧ isInvertible B ∧ matXor A B = diagRankMat m r := by
  by_cases hr0 : r = 0
  · subst hr0
    have h0 : isInvertible (idMat 0) := ⟨idMat 0, matMul_id_left _, matMul_id_left _⟩
    have hz : matXor (idMat 0) (idMat 0) = diagRankMat 0 0 := by funext i; exact Fin.elim0 i
    obtain ⟨C1, C2, h1, h2, hx⟩ := pad_zero_sumset (idMat 0) (idMat 0) h0 h0 hz m
    have heq : 0 + m = m := Nat.zero_add m
    exact ⟨mat_cast heq C1, mat_cast heq C2,
           isInvertible_cast heq C1 h1, isInvertible_cast heq C2 h2,
           by rw [matXor_cast, hx, diagRankMat_cast]⟩
  · by_cases hr1 : r = 1
    · subst hr1
      obtain ⟨hD1, hD2, hDX⟩ := atomD_spec
      have hrec : ∀ k : Nat, ∃ P1 P2 : Mat (2 + k),
          isInvertible P1 ∧ isInvertible P2 ∧ matXor P1 P2 = diagRankMat (2 + k) 1 := by
        intro k
        induction k with
        | zero => exact ⟨atomD1, atomD2, hD1, hD2, hDX⟩
        | succ k' ih =>
            obtain ⟨P1, P2, hp1, hp2, hpx⟩ := ih
            obtain ⟨hZ1, hZ2, hZX⟩ := atomZ_spec
            refine ⟨blockDiag (a := 2 + k') (b := 1) P1 atomZ1,
                    blockDiag (a := 2 + k') (b := 1) P2 atomZ2,
                    blockDiag_invertible hp1 hZ1, blockDiag_invertible hp2 hZ2, ?_⟩
            rw [blockDiag_xor, hpx, hZX,
                diagRankMat_blockDiag (2 + k') 1 1 0 (by omega) (Or.inl rfl)]
            rfl
      obtain ⟨P1, P2, hp1, hp2, hpx⟩ := hrec (m - 2)
      have heq : 2 + (m - 2) = m := by omega
      exact ⟨mat_cast heq P1, mat_cast heq P2,
             isInvertible_cast heq P1 hp1, isInvertible_cast heq P2 hp2,
             by rw [matXor_cast, hpx, diagRankMat_cast]⟩
    · by_cases heven : r % 2 = 0
      · let s := r / 2
        have hrs : r = 2 * s := by omega
        obtain ⟨A0, B0, hA0, hB0, hX0⟩ := diagFull_even_sumset s
        obtain ⟨C1, C2, h1, h2, hx⟩ := pad_zero_sumset A0 B0 hA0 hB0 hX0 (m - r)
        have heq : 2 * s + (m - r) = m := by omega
        have heqr : 2 * s = r := hrs.symm
        refine ⟨mat_cast heq C1, mat_cast heq C2,
                isInvertible_cast heq C1 h1, isInvertible_cast heq C2 h2, ?_⟩
        rw [matXor_cast, hx, diagRankMat_cast_eq heq heqr]
      · have hr3 : 3 ≤ r := by omega
        let s := (r - 3) / 2
        have hrs : r = 2 * s + 3 := by omega
        obtain ⟨A0, B0, hA0, hB0, hX0⟩ := diagFull_odd_ge3_sumset s
        obtain ⟨C1, C2, h1, h2, hx⟩ := pad_zero_sumset A0 B0 hA0 hB0 hX0 (m - r)
        have heq : 2 * s + 3 + (m - r) = m := by omega
        have heqr : 2 * s + 3 = r := hrs.symm
        refine ⟨mat_cast heq C1, mat_cast heq C2,
                isInvertible_cast heq C1 h1, isInvertible_cast heq C2 h2, ?_⟩
        rw [matXor_cast, hx, diagRankMat_cast_eq heq heqr]

/-- Contrast at m = 1: GL_1(F_2) = {I_1}, so GL_1(F_2) + GL_1(F_2) = {0} (forcing Q_nonadapt* = Q_adapt* at k = q - 1). -/
theorem gl1_singleton_no_sumset (A B : Mat 1) (hA : isInvertible A) (hB : isInvertible B) :
    matXor A B = zeroMat 1 := by
  obtain ⟨Ai, hAAi, _⟩ := hA
  obtain ⟨Bi, hBBi, _⟩ := hB
  have h1 : ∀ (X Xi : Mat 1), matMul X Xi = idMat 1 → X 0 0 = true := by
    intro X Xi hmul
    have h0 := congrFun (congrFun hmul 0) 0
    dsimp [matMul, idMat, xorFin] at h0
    change (false ^^ (X 0 0 && Xi 0 0)) = true at h0
    cases hX : X 0 0
    · rw [hX, Bool.false_and, Bool.false_xor] at h0; cases h0
    · rfl
  have hA1 := h1 A Ai hAAi
  have hB1 := h1 B Bi hBBi
  funext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi; subst hj
  dsimp [matXor, zeroMat]
  rw [hA1, hB1]
  rfl

end MultiSeam.SumsetGL
