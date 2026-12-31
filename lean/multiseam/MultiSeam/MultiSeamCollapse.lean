/-
  MultiSeam/MultiSeamCollapse.lean

  Self-contained pure core Lean v4.35.0 formalization of Target A2 / Target A3
  all-q multi-seam operator identities, untied Pauli gauge equivalence,
  non-power-of-2 s=3 witness, tied-library anchor collapse, commutant collapse,
  and outer-tied CNOT/CZ survival dichotomy.

  Prior series foundations cited by Concept DOI:
    - EDROH (#15): 10.5281/zenodo.24722511
    - Weyl-Chart Multi-Hadamard (#16): 10.5281/zenodo.24722581
  Core axioms allowed: at most [propext, Quot.sound] (zero Classical.choice,
  zero sorry, zero native_decide, zero mathlib).
-/

namespace MultiSeam.Collapse

/-! ### 1. Constructive Bitvector & Exact Sum Primitives (0 Classical.choice) -/

abbrev BV (q : Nat) := Fin q → Bool

def bzero (q : Nat) : BV q := fun _ => false

def bxor {q : Nat} (x y : BV q) : BV q := fun i => xor (x i) (y i)

def bunit {q : Nat} (r : Fin q) : BV q := fun i => decide (i = r)

def band {q : Nat} (x y : BV q) : BV q := fun i => x i && y i

def bandNot {q : Nat} (S x : BV q) : BV q := fun i => !(S i) && x i

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0,     _ => false
  | n + 1, f => xor (xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0,     _ => true
  | n + 1, f => allFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) && f ⟨n, Nat.lt_succ_self n⟩

def bdot {q : Nat} (x y : BV q) : Bool := xorFin q (fun i => x i && y i)

def beqBV {q : Nat} (x y : BV q) : Bool := allFin q (fun i => x i == y i)

def pm1 (b : Bool) : Int := cond b (-1) 1

theorem pm1_xor (a b : Bool) : pm1 (xor a b) = pm1 a * pm1 b := by
  cases a <;> cases b <;> rfl

theorem pm1_sq (a : Bool) : pm1 a * pm1 a = 1 := by
  cases a <;> rfl

theorem pm1_inj (a b : Bool) (h : pm1 a = pm1 b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem pm1_ne_zero (b : Bool) : pm1 b ≠ 0 := by
  cases b <;> decide

theorem beqBool_self (a : Bool) : (a == a) = true := by
  cases a <;> rfl

theorem beqBool_comm (a b : Bool) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl

theorem beqBool_true_iff (a b : Bool) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem bxor_assoc {q : Nat} (x y z : BV q) : bxor (bxor x y) z = bxor x (bxor y z) := by
  funext i; exact Bool.xor_assoc (x i) (y i) (z i)

theorem bxor_comm {q : Nat} (x y : BV q) : bxor x y = bxor y x := by
  funext i; exact Bool.xor_comm (x i) (y i)

theorem bxor_self {q : Nat} (x : BV q) : bxor x x = bzero q := by
  funext i; exact Bool.xor_self (x i)

theorem bxor_zero {q : Nat} (x : BV q) : bxor x (bzero q) = x := by
  funext i; exact Bool.xor_false (x i)

theorem zero_bxor {q : Nat} (x : BV q) : bxor (bzero q) x = x := by
  funext i; exact Bool.false_xor (x i)

theorem bxor_cancel_right {q : Nat} (x y : BV q) : bxor (bxor x y) y = x := by
  rw [bxor_assoc, bxor_self, bxor_zero]

theorem bxor_eq_iff {q : Nat} (x y z : BV q) : (bxor x y = z) ↔ (x = bxor z y) := by
  constructor
  · intro h; subst h; exact (bxor_cancel_right x y).symm
  · intro h; subst h; exact bxor_cancel_right z y

theorem bxor_right_inj {q : Nat} (x y a : BV q) : (bxor x a = bxor y a) ↔ (x = y) := by
  constructor
  · intro h; rw [← bxor_cancel_right x a, ← bxor_cancel_right y a, h]
  · intro h; subst h; rfl

theorem bunit_self {q : Nat} (r : Fin q) : bunit r r = true := by
  dsimp [bunit]; exact decide_eq_true rfl

theorem bunit_ne {q : Nat} {r i : Fin q} (h : i ≠ r) : bunit r i = false := by
  dsimp [bunit]; exact decide_eq_false h

theorem xorFin_congr : (n : Nat) → {f g : Fin n → Bool} →
    (∀ i, f i = g i) → xorFin n f = xorFin n g
  | 0,     _, _, _ => rfl
  | n + 1, _, _, h => by
      dsimp [xorFin]
      rw [xorFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem xorFin_false : (n : Nat) → xorFin n (fun _ => false) = false
  | 0     => rfl
  | n + 1 => by dsimp [xorFin]; rw [xorFin_false n]; rfl

theorem xorFin_xor : (n : Nat) → (f g : Fin n → Bool) →
    xorFin n (fun i => xor (f i) (g i)) = xor (xorFin n f) (xorFin n g)
  | 0,     _, _ => rfl
  | n + 1, f, g => by
      dsimp [xorFin]
      rw [xorFin_xor n]
      cases xorFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;>
        cases xorFin n (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;>
        cases f ⟨n, Nat.lt_succ_self n⟩ <;> cases g ⟨n, Nat.lt_succ_self n⟩ <;> rfl

theorem xorFin_single : (n : Nat) → (r : Fin n) → (f : Fin n → Bool) →
    xorFin n (fun i => decide (i = r) && f i) = f r
  | 0,     r, _ => Fin.elim0 r
  | n + 1, ⟨rv, hrv⟩, f => by
      dsimp [xorFin]
      by_cases hrn : rv = n
      · subst hrn
        have hrest : ∀ i : Fin rv,
            (decide ((⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (rv + 1)) = ⟨rv, hrv⟩) &&
              f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = false := by
          intro ⟨iv, hiv⟩
          have hne : (⟨iv, Nat.lt_succ_of_lt hiv⟩ : Fin (rv + 1)) ≠ ⟨rv, hrv⟩ := by
            intro h; have hv := congrArg (Fin.val : Fin (rv + 1) → Nat) h; dsimp only at hv; omega
          rw [decide_eq_false hne, Bool.false_and]
        have htop : (⟨rv, Nat.lt_succ_self rv⟩ : Fin (rv + 1)) = ⟨rv, hrv⟩ := rfl
        rw [xorFin_congr rv hrest, xorFin_false rv, Bool.false_xor, htop, decide_eq_true rfl, Bool.true_and]
      · have hlt : rv < n := by omega
        have htop_ne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨rv, hrv⟩ := by
          intro h; exact hrn (congrArg (Fin.val : Fin (n + 1) → Nat) h).symm
        have hsub : ∀ i : Fin n,
            (decide ((⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨rv, hrv⟩) &&
              f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            (decide (i = ⟨rv, hlt⟩) && f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
          intro ⟨iv, hiv⟩
          by_cases he : iv = rv
          · subst he
            have ha : (⟨iv, Nat.lt_succ_of_lt hiv⟩ : Fin (n + 1)) = ⟨iv, hrv⟩ := rfl
            have hb : (⟨iv, hiv⟩ : Fin n) = ⟨iv, hlt⟩ := rfl
            rw [decide_eq_true ha, decide_eq_true hb]
          · have ha : (⟨iv, Nat.lt_succ_of_lt hiv⟩ : Fin (n + 1)) ≠ ⟨rv, hrv⟩ := by
              intro h; exact he (congrArg (Fin.val : Fin (n + 1) → Nat) h)
            have hb : (⟨iv, hiv⟩ : Fin n) ≠ ⟨rv, hlt⟩ := by
              intro h; exact he (congrArg (Fin.val : Fin n → Nat) h)
            rw [decide_eq_false ha, decide_eq_false hb]
        rw [decide_eq_false htop_ne, Bool.false_and, Bool.xor_false,
            xorFin_congr n hsub, xorFin_single n ⟨rv, hlt⟩ (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem bdot_comm {q : Nat} (x y : BV q) : bdot x y = bdot y x := by
  dsimp [bdot]
  exact xorFin_congr q (fun i => Bool.and_comm (x i) (y i))

theorem bdot_xor_left {q : Nat} (x1 x2 y : BV q) :
    bdot (bxor x1 x2) y = xor (bdot x1 y) (bdot x2 y) := by
  dsimp [bdot, bxor]
  rw [← xorFin_xor]
  exact xorFin_congr q (fun i => by cases x1 i <;> cases x2 i <;> cases y i <;> rfl)

theorem bdot_bunit_left {q : Nat} (r : Fin q) (x : BV q) : bdot (bunit r) x = x r := by
  dsimp [bdot, bunit]
  exact xorFin_single q r x

theorem allFin_true_iff : (n : Nat) → (f : Fin n → Bool) →
    (allFin n f = true ↔ ∀ i, f i = true)
  | 0,     _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
      dsimp [allFin]
      rw [Bool.and_eq_true, allFin_true_iff n]
      constructor
      · intro ⟨hhead, hlast⟩ ⟨iv, hiv⟩
        by_cases hn : iv = n
        · subst hn; exact hlast
        · exact hhead ⟨iv, by omega⟩
      · intro h
        exact ⟨fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, h ⟨n, Nat.lt_succ_self n⟩⟩

theorem allFin_congr : (n : Nat) → {f g : Fin n → Bool} →
    (∀ i, f i = g i) → allFin n f = allFin n g
  | 0,     _, _, _ => rfl
  | n + 1, _, _, h => by
      dsimp [allFin]
      rw [allFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem beqBV_true_iff {q : Nat} (x y : BV q) : beqBV x y = true ↔ x = y := by
  dsimp [beqBV]
  rw [allFin_true_iff]
  constructor
  · intro h; funext i; exact (beqBool_true_iff (x i) (y i)).mp (h i)
  · intro h i; subst h; exact beqBool_self (x i)

theorem beqBV_self {q : Nat} (x : BV q) : beqBV x x = true :=
  (beqBV_true_iff x x).mpr rfl

theorem beqBV_comm {q : Nat} (x y : BV q) : beqBV x y = beqBV y x := by
  dsimp [beqBV]
  exact allFin_congr q (fun i => beqBool_comm (x i) (y i))

theorem beqBV_symm_eq {q : Nat} (y x : BV q) : beqBV y x = beqBV x y :=
  beqBV_comm y x

/-! ### 2. Inductive Sum Over F_2^q (`sumBV`) and Matrix Algebra -/

def bsnoc {n : Nat} (x : BV n) (b : Bool) : BV (n + 1) :=
  fun i => if h : i.1 < n then x ⟨i.1, h⟩ else b

def binit {n : Nat} (x : BV (n + 1)) : BV n :=
  fun i => x ⟨i.1, Nat.lt_succ_of_lt i.2⟩

def blast {n : Nat} (x : BV (n + 1)) : Bool :=
  x ⟨n, Nat.lt_succ_self n⟩

private theorem bsnoc_lt {n : Nat} (x : BV n) (b : Bool) (i : Fin (n + 1)) (hi : i.1 < n) :
    bsnoc x b i = x ⟨i.1, hi⟩ := by
  dsimp [bsnoc]
  split
  · rfl
  · next h => exact absurd hi h

private theorem bsnoc_top {n : Nat} (x : BV n) (b : Bool) :
    bsnoc x b ⟨n, Nat.lt_succ_self n⟩ = b := by
  dsimp [bsnoc]
  split
  · next h => exact absurd h (Nat.lt_irrefl n)
  · rfl

private theorem binit_bsnoc {n : Nat} (x : BV n) (b : Bool) : binit (bsnoc x b) = x := by
  funext i
  dsimp [binit]
  exact bsnoc_lt x b ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2

private theorem blast_bsnoc {n : Nat} (x : BV n) (b : Bool) : blast (bsnoc x b) = b :=
  bsnoc_top x b

private theorem bsnoc_binit_blast {n : Nat} (x : BV (n + 1)) : bsnoc (binit x) (blast x) = x := by
  funext ⟨iv, hiv⟩
  by_cases h : iv < n
  · exact bsnoc_lt (binit x) (blast x) ⟨iv, hiv⟩ h
  · have heq : iv = n := by omega
    subst heq
    exact bsnoc_top (binit x) (blast x)

def sumBV : (q : Nat) → (BV q → Int) → Int
  | 0,     f => f (bzero 0)
  | n + 1, f => sumBV n (fun x => f (bsnoc x false)) + sumBV n (fun x => f (bsnoc x true))

theorem sumBV_congr : (q : Nat) → {f g : BV q → Int} →
    (∀ x, f x = g x) → sumBV q f = sumBV q g
  | 0,     _, _, h => h (bzero 0)
  | n + 1, _, _, h => by
      dsimp [sumBV]
      rw [sumBV_congr n (fun x => h (bsnoc x false)),
          sumBV_congr n (fun x => h (bsnoc x true))]

theorem sumBV_zero : (q : Nat) → sumBV q (fun _ => 0) = 0
  | 0     => rfl
  | n + 1 => by dsimp [sumBV]; rw [sumBV_zero n]; rfl

theorem sumBV_add : (q : Nat) → (f g : BV q → Int) →
    sumBV q (fun x => f x + g x) = sumBV q f + sumBV q g
  | 0,     _, _ => rfl
  | n + 1, f, g => by
      dsimp [sumBV]
      rw [sumBV_add n, sumBV_add n]
      omega

theorem sumBV_mul_left : (q : Nat) → (c : Int) → (f : BV q → Int) →
    sumBV q (fun x => c * f x) = c * sumBV q f
  | 0,     _, _ => rfl
  | n + 1, c, f => by
      dsimp [sumBV]
      rw [sumBV_mul_left n c, sumBV_mul_left n c, Int.mul_add]

theorem sumBV_mul_right : (q : Nat) → (f : BV q → Int) → (c : Int) →
    sumBV q (fun x => f x * c) = sumBV q f * c
  | 0,     _, _ => rfl
  | n + 1, f, c => by
      dsimp [sumBV]
      rw [sumBV_mul_right n _ c, sumBV_mul_right n _ c, Int.add_mul]

theorem sumBV_swap : (q1 q2 : Nat) → (f : BV q1 → BV q2 → Int) →
    sumBV q1 (fun x => sumBV q2 (f x)) = sumBV q2 (fun y => sumBV q1 (fun x => f x y))
  | 0,     q2, _ => rfl
  | n + 1, q2, f => by
      dsimp [sumBV]
      rw [sumBV_swap n q2, sumBV_swap n q2, ← sumBV_add]

theorem sumBV_delta_right : (q : Nat) → (a : BV q) → (f : BV q → Int) →
    sumBV q (fun x => cond (beqBV x a) (f x) 0) = f a
  | 0,     a, f => by
      dsimp [sumBV]
      have hz : bzero 0 = a := by funext i; exact Fin.elim0 i
      rw [hz, beqBV_self]; rfl
  | n + 1, a, f => by
      dsimp [sumBV]
      cases hb : blast a
      · have hT : ∀ x : BV n, cond (beqBV (bsnoc x true) a) (f (bsnoc x true)) 0 = 0 := by
          intro x
          have hne : beqBV (bsnoc x true) a = false := by
            cases hq : beqBV (bsnoc x true) a
            · rfl
            · have heq := (beqBV_true_iff _ _).mp hq
              have hlast := congrArg blast heq
              rw [blast_bsnoc, hb] at hlast
              cases hlast
          rw [hne]; rfl
        have hF : ∀ x : BV n, cond (beqBV (bsnoc x false) a) (f (bsnoc x false)) 0 =
                              cond (beqBV x (binit a)) (f (bsnoc x false)) 0 := by
          intro x
          cases hxb : beqBV x (binit a)
          · have hne : beqBV (bsnoc x false) a = false := by
              cases hq : beqBV (bsnoc x false) a
              · rfl
              · have heq := (beqBV_true_iff _ _).mp hq
                have hi := congrArg binit heq
                rw [binit_bsnoc] at hi
                rw [(beqBV_true_iff _ _).mpr hi] at hxb
                cases hxb
            rw [hne]
          · have hxb' := (beqBV_true_iff _ _).mp hxb
            subst hxb'
            have heq : bsnoc (binit a) false = a := by rw [← hb]; exact bsnoc_binit_blast a
            rw [(beqBV_true_iff _ _).mpr heq]
        rw [sumBV_congr n hT, sumBV_zero n, Int.add_zero, sumBV_congr n hF,
            sumBV_delta_right n (binit a) (fun x => f (bsnoc x false)), ← hb, bsnoc_binit_blast]
      · have hF : ∀ x : BV n, cond (beqBV (bsnoc x false) a) (f (bsnoc x false)) 0 = 0 := by
          intro x
          have hne : beqBV (bsnoc x false) a = false := by
            cases hq : beqBV (bsnoc x false) a
            · rfl
            · have heq := (beqBV_true_iff _ _).mp hq
              have hlast := congrArg blast heq
              rw [blast_bsnoc, hb] at hlast
              cases hlast
          rw [hne]; rfl
        have hT : ∀ x : BV n, cond (beqBV (bsnoc x true) a) (f (bsnoc x true)) 0 =
                              cond (beqBV x (binit a)) (f (bsnoc x true)) 0 := by
          intro x
          cases hxb : beqBV x (binit a)
          · have hne : beqBV (bsnoc x true) a = false := by
              cases hq : beqBV (bsnoc x true) a
              · rfl
              · have heq := (beqBV_true_iff _ _).mp hq
                have hi := congrArg binit heq
                rw [binit_bsnoc] at hi
                rw [(beqBV_true_iff _ _).mpr hi] at hxb
                cases hxb
            rw [hne]
          · have hxb' := (beqBV_true_iff _ _).mp hxb
            subst hxb'
            have heq : bsnoc (binit a) true = a := by rw [← hb]; exact bsnoc_binit_blast a
            rw [(beqBV_true_iff _ _).mpr heq]
        rw [sumBV_congr n hF, sumBV_zero n, Int.zero_add, sumBV_congr n hT,
            sumBV_delta_right n (binit a) (fun x => f (bsnoc x true)), ← hb, bsnoc_binit_blast]

theorem sumBV_delta_left (q : Nat) (a : BV q) (f : BV q → Int) :
    sumBV q (fun x => cond (beqBV a x) (f x) 0) = f a := by
  have h : (fun x => cond (beqBV a x) (f x) 0) = (fun x => cond (beqBV x a) (f x) 0) := by
    funext x; rw [beqBV_comm a x]
  rw [h, sumBV_delta_right q a f]

/-! ### 3. Operator Matrix Algebra (`phaseGate`, `hadamardSet`, `cnotMat`) -/

abbrev MatBV (q : Nat) := BV q → BV q → Int

def matMulBV {q : Nat} (A B : MatBV q) : MatBV q :=
  fun y x => sumBV q (fun z => A y z * B z x)

def idBV (q : Nat) : MatBV q :=
  fun y x => cond (beqBV y x) 1 0

def smulMatBV {q : Nat} (c : Int) (A : MatBV q) : MatBV q :=
  fun y x => c * A y x

def transBV {q : Nat} (A : MatBV q) : MatBV q :=
  fun y x => A x y

theorem matMulBV_assoc {q : Nat} (A B C : MatBV q) :
    matMulBV (matMulBV A B) C = matMulBV A (matMulBV B C) := by
  funext y x
  dsimp [matMulBV]
  have h1 : sumBV q (fun w => sumBV q (fun z => A y z * B z w) * C w x) =
            sumBV q (fun w => sumBV q (fun z => (A y z * B z w) * C w x)) :=
    sumBV_congr q (fun w => (sumBV_mul_right q _ (C w x)).symm)
  have h2 : sumBV q (fun z => A y z * sumBV q (fun w => B z w * C w x)) =
            sumBV q (fun z => sumBV q (fun w => A y z * (B z w * C w x))) :=
    sumBV_congr q (fun z => (sumBV_mul_left q (A y z) _).symm)
  rw [h1, h2, sumBV_swap q q]
  refine sumBV_congr q (fun z => sumBV_congr q (fun w => Int.mul_assoc _ _ _))

theorem matMulBV_id_left {q : Nat} (A : MatBV q) : matMulBV (idBV q) A = A := by
  funext y x
  dsimp [matMulBV, idBV]
  have h : (fun z => cond (beqBV y z) (1 : Int) 0 * A z x) =
           (fun z => cond (beqBV y z) (A z x) 0) := by
    funext z; cases beqBV y z <;> simp
  rw [h, sumBV_delta_left q y (fun z => A z x)]

theorem matMulBV_id_right {q : Nat} (A : MatBV q) : matMulBV A (idBV q) = A := by
  funext y x
  dsimp [matMulBV, idBV]
  have h : (fun z => A y z * cond (beqBV z x) (1 : Int) 0) =
           (fun z => cond (beqBV z x) (A y z) 0) := by
    funext z; cases beqBV z x <;> simp
  rw [h, sumBV_delta_right q x (fun z => A y z)]

theorem matMulBV_smul_left {q : Nat} (c : Int) (A B : MatBV q) :
    matMulBV (smulMatBV c A) B = smulMatBV c (matMulBV A B) := by
  funext y x
  dsimp [matMulBV, smulMatBV]
  have h : (fun z => (c * A y z) * B z x) = (fun z => c * (A y z * B z x)) := by
    funext z; exact Int.mul_assoc c (A y z) (B z x)
  rw [h, sumBV_mul_left]

theorem matMulBV_smul_right {q : Nat} (c : Int) (A B : MatBV q) :
    matMulBV A (smulMatBV c B) = smulMatBV c (matMulBV A B) := by
  funext y x
  dsimp [matMulBV, smulMatBV]
  have h : (fun z => A y z * (c * B z x)) = (fun z => c * (A y z * B z x)) := by
    funext z; rw [← Int.mul_assoc, Int.mul_comm (A y z) c, Int.mul_assoc]
  rw [h, sumBV_mul_left]

theorem transBV_invol {q : Nat} (A : MatBV q) : transBV (transBV A) = A := rfl

theorem transBV_mul {q : Nat} (A B : MatBV q) :
    transBV (matMulBV A B) = matMulBV (transBV B) (transBV A) := by
  funext y x
  dsimp [transBV, matMulBV]
  exact sumBV_congr q (fun z => Int.mul_comm (A x z) (B z y))

theorem smulMatBV_inj {q : Nat} {c : Int} (hc : c ≠ 0) {A B : MatBV q}
    (h : smulMatBV c A = smulMatBV c B) : A = B := by
  funext y x
  have he := congrFun (congrFun h y) x
  dsimp [smulMatBV] at he
  exact Int.eq_of_mul_eq_mul_left hc he

def phaseGate {q : Nat} (a : BV q) (P : BV q → Bool) : MatBV q :=
  fun y x => cond (beqBV y (bxor x a)) (pm1 (P x)) 0

private theorem beqBV_xor_shift {q : Nat} (y z a : BV q) :
    beqBV y (bxor z a) = beqBV (bxor y a) z := by
  cases h1 : beqBV y (bxor z a) <;> cases h2 : beqBV (bxor y a) z
  · rfl
  · have hxy := (bxor_eq_iff y a z).mp ((beqBV_true_iff (bxor y a) z).mp h2)
    rw [(beqBV_true_iff _ _).mpr hxy] at h1; cases h1
  · have hxy := ((bxor_eq_iff z a y).mp ((beqBV_true_iff y (bxor z a)).mp h1).symm).symm
    rw [(beqBV_true_iff _ _).mpr hxy] at h2; cases h2
  · rfl

theorem phaseGate_unitary_left {q : Nat} (a : BV q) (P : BV q → Bool) :
    matMulBV (transBV (phaseGate a P)) (phaseGate a P) = idBV q := by
  funext y x
  dsimp [matMulBV, transBV, phaseGate, idBV]
  have h : (fun z => cond (beqBV z (bxor y a)) (pm1 (P y)) 0 *
                     cond (beqBV z (bxor x a)) (pm1 (P x)) 0) =
           (fun z => cond (beqBV z (bxor y a))
                       (cond (beqBV z (bxor x a)) (pm1 (P y) * pm1 (P x)) 0) 0) := by
    funext z; cases beqBV z (bxor y a) <;> cases beqBV z (bxor x a) <;> simp
  rw [h, sumBV_delta_right q (bxor y a)]
  cases hyx : beqBV y x
  · have hne1 : beqBV (bxor y a) (bxor x a) = false := by
      cases hq : beqBV (bxor y a) (bxor x a)
      · rfl
      · have heq := (bxor_right_inj y x a).mp ((beqBV_true_iff _ _).mp hq)
        rw [(beqBV_true_iff _ _).mpr heq] at hyx
        cases hyx
    rw [hne1]; rfl
  · have heq := (beqBV_true_iff _ _).mp hyx
    subst heq; simp only [beqBV_self]; exact pm1_sq (P y)

theorem phaseGate_unitary_right {q : Nat} (a : BV q) (P : BV q → Bool) :
    matMulBV (phaseGate a P) (transBV (phaseGate a P)) = idBV q := by
  funext y x
  dsimp [matMulBV, transBV, phaseGate, idBV]
  have h : (fun z => cond (beqBV y (bxor z a)) (pm1 (P z)) 0 *
                     cond (beqBV x (bxor z a)) (pm1 (P z)) 0) =
           (fun z => cond (beqBV (bxor y a) z)
                       (cond (beqBV x (bxor z a)) (pm1 (P z) * pm1 (P z)) 0) 0) := by
    funext z; rw [beqBV_xor_shift y z a]; cases beqBV (bxor y a) z <;> cases beqBV x (bxor z a) <;> simp
  rw [h, sumBV_delta_left q (bxor y a), bxor_cancel_right]
  cases hyx : beqBV y x
  · have hne1 : beqBV x y = false := by
      rw [beqBV_comm x y]; exact hyx
    rw [hne1]; rfl
  · have heq := (beqBV_true_iff _ _).mp hyx
    subst heq; rw [beqBV_self]; exact pm1_sq (P (bxor y a))

theorem phaseGate_trans {q : Nat} (a : BV q) (P : BV q → Bool) :
    transBV (phaseGate a P) = phaseGate a (fun x => P (bxor x a)) := by
  funext y x
  dsimp [transBV, phaseGate]
  rw [beqBV_xor_shift x y a, beqBV_comm (bxor x a) y]
  cases h : beqBV y (bxor x a)
  · rfl
  · have hy := (beqBV_true_iff _ _).mp h
    rw [hy]

theorem phaseGate_mul_all_q {q : Nat} (a1 a2 : BV q) (P1 P2 : BV q → Bool) :
    matMulBV (phaseGate a1 P1) (phaseGate a2 P2) =
    phaseGate (bxor a1 a2) (fun x => xor (P2 x) (P1 (bxor x a2))) := by
  funext y x
  dsimp [matMulBV, phaseGate]
  have h : (fun z => cond (beqBV y (bxor z a1)) (pm1 (P1 z)) 0 *
                     cond (beqBV z (bxor x a2)) (pm1 (P2 x)) 0) =
           (fun z => cond (beqBV z (bxor x a2))
                       (cond (beqBV y (bxor z a1)) (pm1 (P1 z) * pm1 (P2 x)) 0) 0) := by
    funext z; cases beqBV z (bxor x a2) <;> cases beqBV y (bxor z a1) <;> simp
  rw [h, sumBV_delta_right q (bxor x a2)]
  have hassoc : bxor (bxor x a2) a1 = bxor x (bxor a1 a2) := by
    rw [bxor_assoc, bxor_comm a2 a1]
  rw [hassoc]
  cases beqBV y (bxor x (bxor a1 a2))
  · rfl
  · dsimp [cond]; rw [pm1_xor, Int.mul_comm]

theorem phaseGate_inj {q : Nat} {a1 a2 : BV q} {P1 P2 : BV q → Bool}
    (h : phaseGate a1 P1 = phaseGate a2 P2) : a1 = a2 ∧ ∀ x, P1 x = P2 x := by
  have ha : a1 = a2 := by
    have h0 := congrFun (congrFun h a1) (bzero q)
    dsimp [phaseGate] at h0
    rw [zero_bxor, zero_bxor, beqBV_self] at h0
    cases hq : beqBV a1 a2
    · rw [hq] at h0; exact absurd h0 (pm1_ne_zero _)
    · exact (beqBV_true_iff a1 a2).mp hq
  refine ⟨ha, fun x => ?_⟩
  subst ha
  have hx := congrFun (congrFun h (bxor x a1)) x
  dsimp [phaseGate] at hx
  rw [beqBV_self] at hx
  exact pm1_inj _ _ hx

/-! ### 4. Arbitrary-Subset Partial Hadamards H_S & Involution Law -/

def eqOutside {q : Nat} (S y x : BV q) : Bool :=
  allFin q (fun i => S i || (y i == x i))

def bdotS {q : Nat} (S y x : BV q) : Bool :=
  xorFin q (fun i => S i && y i && x i)

def hadamardSet {q : Nat} (S : BV q) : MatBV q :=
  fun y x => cond (eqOutside S y x) (pm1 (bdotS S y x)) 0

def weightBV : (q : Nat) → BV q → Nat
  | 0,     _ => 0
  | n + 1, S => weightBV n (binit S) + cond (blast S) 1 0

theorem hadamardSet_symm {q : Nat} (S : BV q) : transBV (hadamardSet S) = hadamardSet S := by
  funext y x
  dsimp [transBV, hadamardSet, eqOutside, bdotS]
  have heq : allFin q (fun i => S i || (x i == y i)) =
             allFin q (fun i => S i || (y i == x i)) :=
    allFin_congr q (fun i => by rw [beqBool_comm (x i) (y i)])
  have hdot : xorFin q (fun i => S i && x i && y i) = xorFin q (fun i => S i && y i && x i) :=
    xorFin_congr q (fun i => by cases S i <;> cases x i <;> cases y i <;> rfl)
  rw [heq, hdot]

private def wireH (s u v : Bool) : Int :=
  cond (s || (u == v)) (pm1 (s && u && v)) 0

private theorem hadamardSet_bsnoc {n : Nat} (S y x : BV n) (sb yb xb : Bool) :
    hadamardSet (bsnoc S sb) (bsnoc y yb) (bsnoc x xb) =
    hadamardSet S y x * wireH sb yb xb := by
  dsimp [hadamardSet, eqOutside, bdotS, allFin, xorFin, wireH]
  have ha : allFin n (fun i => bsnoc S sb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ||
              (bsnoc y yb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ==
               bsnoc x xb ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
            allFin n (fun i => S i || (y i == x i)) :=
    allFin_congr n (fun i => by
      rw [bsnoc_lt S sb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2,
          bsnoc_lt y yb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2,
          bsnoc_lt x xb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2])
  have hx : xorFin n (fun i => bsnoc S sb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ &&
              bsnoc y yb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ &&
              bsnoc x xb ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            xorFin n (fun i => S i && y i && x i) :=
    xorFin_congr n (fun i => by
      rw [bsnoc_lt S sb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2,
          bsnoc_lt y yb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2,
          bsnoc_lt x xb ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2])
  rw [ha, hx, bsnoc_top S sb, bsnoc_top y yb, bsnoc_top x xb]
  cases allFin n (fun i => S i || (y i == x i)) <;> cases (sb || (yb == xb))
  · rfl
  · simp
  · simp
  · have hand : (true && true) = true := rfl
    dsimp [cond]; rw [hand]; exact pm1_xor (bdotS S y x) (sb && yb && xb)

private theorem wireH_sq (sb yb xb : Bool) :
    wireH sb yb false * wireH sb xb false + wireH sb yb true * wireH sb xb true =
    cond sb 2 1 * cond (yb == xb) 1 0 := by
  cases sb <;> cases yb <;> cases xb <;> rfl

private theorem int_mul_pair_comm (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

theorem hadamardSet_sq_all_q : (q : Nat) → (S : BV q) →
    matMulBV (hadamardSet S) (hadamardSet S) = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q)
  | 0, S => by
      funext y x
      dsimp [matMulBV, sumBV, hadamardSet, eqOutside, bdotS, allFin, xorFin, smulMatBV, weightBV, idBV]
      have hy : bzero 0 = y := by funext i; exact Fin.elim0 i
      have hx : bzero 0 = x := by funext i; exact Fin.elim0 i
      rw [← hy, ← hx, beqBV_self]; rfl
  | n + 1, S => by
      funext y x
      have hy : y = bsnoc (binit y) (blast y) := (bsnoc_binit_blast y).symm
      have hx : x = bsnoc (binit x) (blast x) := (bsnoc_binit_blast x).symm
      have hS : S = bsnoc (binit S) (blast S) := (bsnoc_binit_blast S).symm
      rw [hy, hx, hS]
      dsimp [matMulBV, sumBV]
      have hF : (fun z => hadamardSet (bsnoc (binit S) (blast S)) (bsnoc (binit y) (blast y)) (bsnoc z false) *
                          hadamardSet (bsnoc (binit S) (blast S)) (bsnoc z false) (bsnoc (binit x) (blast x))) =
                (fun z => (hadamardSet (binit S) (binit y) z * hadamardSet (binit S) z (binit x)) *
                          (wireH (blast S) (blast y) false * wireH (blast S) false (blast x))) := by
        funext z
        rw [hadamardSet_bsnoc, hadamardSet_bsnoc, int_mul_pair_comm]
      have hT : (fun z => hadamardSet (bsnoc (binit S) (blast S)) (bsnoc (binit y) (blast y)) (bsnoc z true) *
                          hadamardSet (bsnoc (binit S) (blast S)) (bsnoc z true) (bsnoc (binit x) (blast x))) =
                (fun z => (hadamardSet (binit S) (binit y) z * hadamardSet (binit S) z (binit x)) *
                          (wireH (blast S) (blast y) true * wireH (blast S) true (blast x))) := by
        funext z
        rw [hadamardSet_bsnoc, hadamardSet_bsnoc, int_mul_pair_comm]
      rw [hF, hT, sumBV_mul_right, sumBV_mul_right]
      have ih := congrFun (congrFun (hadamardSet_sq_all_q n (binit S)) (binit y)) (binit x)
      dsimp [matMulBV, smulMatBV, idBV] at ih
      rw [ih, ← Int.mul_add]
      have hsym : ∀ u, wireH (blast S) u (blast x) = wireH (blast S) (blast x) u := by
        intro u; cases blast S <;> cases u <;> cases blast x <;> rfl
      rw [hsym false, hsym true, wireH_sq]
      dsimp [smulMatBV, weightBV, idBV]
      rw [binit_bsnoc, blast_bsnoc]
      have hbeq : beqBV (bsnoc (binit y) (blast y)) (bsnoc (binit x) (blast x)) =
                  (beqBV (binit y) (binit x) && (blast y == blast x)) := by
        dsimp [beqBV, allFin]
        have hc : allFin n (fun i => (bsnoc (binit y) (blast y) ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ==
                    bsnoc (binit x) (blast x) ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
                  allFin n (fun i => (binit y i == binit x i)) :=
          allFin_congr n (fun i => by
            rw [bsnoc_lt _ _ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2,
                bsnoc_lt _ _ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ i.2])
        rw [hc, bsnoc_top (binit y) (blast y), bsnoc_top (binit x) (blast x)]
      rw [hbeq]
      cases blast S <;> cases beqBV (binit y) (binit x) <;> cases (blast y == blast x)
      · rfl
      · rfl
      · rfl
      · have hand : (true && true) = true := rfl
        dsimp [cond]; rw [hand]; dsimp [cond]; simp
      · rfl
      · rfl
      · rfl
      · have hand : (true && true) = true := rfl
        dsimp [cond]; rw [hand]; dsimp [cond]
        rw [Int.pow_succ, Int.mul_one]
        exact (Int.mul_one _).symm

theorem pow2_ne_zero (k : Nat) : ((2 : Int) ^ k) ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Int.pow_succ]
      exact Int.mul_ne_zero ih (by decide)

/-! ### 5. Target A3(i): Untied s-Seam 2^{(2q+1)s} Pauli Gauge (All q) & s=3 Non-Power-of-2 Witness -/

/-- Exact 2q+1-parameter Pauli gauge intertwiner across any Hadamard seam S:
    phaseGate u (sigma ^ <v, x>) * H_S = H_S * phaseGate u' (sigma' ^ <v', x>),
    swapping S-coordinates of (u, v) and adding <u_S, v_S> to sigma. All q >= 1, all S. -/
theorem untied_pauli_seam_intertwine_all_q {q : Nat} (S u v : BV q) (σ : Bool) :
    matMulBV (phaseGate u (fun x => xor σ (bdot v x))) (hadamardSet S) =
    matMulBV (hadamardSet S)
      (phaseGate (bxor (bandNot S u) (band S v))
                 (fun x => xor (xor σ (bdot (band S u) v))
                               (bdot (bxor (bandNot S v) (band S u)) x))) := by
  funext y x
  dsimp [matMulBV, phaseGate]
  have hL : (fun z => cond (beqBV y (bxor z u)) (pm1 (xor σ (bdot v z))) 0 * hadamardSet S z x) =
            (fun z => cond (beqBV (bxor y u) z) (pm1 (xor σ (bdot v z)) * hadamardSet S z x) 0) := by
    funext z; rw [beqBV_xor_shift y z u]; cases beqBV (bxor y u) z <;> simp
  let u' := bxor (bandNot S u) (band S v)
  let v' := bxor (bandNot S v) (band S u)
  let σ' := xor σ (bdot (band S u) v)
  have hR : (fun z => hadamardSet S y z * cond (beqBV z (bxor x u')) (pm1 (xor σ' (bdot v' x))) 0) =
            (fun z => cond (beqBV z (bxor x u')) (hadamardSet S y z * pm1 (xor σ' (bdot v' x))) 0) := by
    funext z; cases beqBV z (bxor x u') <;> simp
  rw [hL, hR, sumBV_delta_left q (bxor y u), sumBV_delta_right q (bxor x u')]
  dsimp [hadamardSet]
  have heqOut : eqOutside S (bxor y u) x = eqOutside S y (bxor x u') := by
    dsimp [u', eqOutside, bxor, bandNot, band]
    refine allFin_congr q (fun i => ?_)
    cases S i <;> cases y i <;> cases u i <;> cases x i <;> cases v i <;> rfl
  rw [heqOut]
  cases hout : eqOutside S y (bxor x u')
  · dsimp [cond]; simp
  · dsimp [cond]
    rw [← pm1_xor, ← pm1_xor]
    congr 1
    dsimp [σ', v', u', bdotS, bdot]
    have hcoord := (allFin_true_iff q _).mp hout
    have hbody : xor (xor σ (xorFin q (fun i => v i && bxor y u i)))
                     (xorFin q (fun i => S i && bxor y u i && x i)) =
                 xor σ (xorFin q (fun i =>
                   xor (v i && bxor y u i) (S i && bxor y u i && x i))) := by
      rw [xorFin_xor]
      cases σ <;>
        cases xorFin q (fun i => v i && bxor y u i) <;>
        cases xorFin q (fun i => S i && bxor y u i && x i) <;> rfl
    have hbodyR : xor (xorFin q (fun i => S i && y i && bxor x (bxor (bandNot S u) (band S v)) i))
                    (xor (xor σ (xorFin q (fun i => band S u i && v i)))
                         (xorFin q (fun i => bxor (bandNot S v) (band S u) i && x i))) =
                  xor σ (xorFin q (fun i =>
                    xor (S i && y i && bxor x (bxor (bandNot S u) (band S v)) i)
                        (xor (band S u i && v i)
                             (bxor (bandNot S v) (band S u) i && x i)))) := by
      rw [xorFin_xor, xorFin_xor]
      cases σ <;>
        cases xorFin q (fun i => S i && y i && bxor x (bxor (bandNot S u) (band S v)) i) <;>
        cases xorFin q (fun i => band S u i && v i) <;>
        cases xorFin q (fun i => bxor (bandNot S v) (band S u) i && x i) <;> rfl
    rw [hbody, hbodyR]
    congr 1
    refine xorFin_congr q (fun i => ?_)
    have hi := hcoord i
    dsimp [u', bxor, bandNot, band] at hi ⊢
    cases hSi : S i <;> cases hyi : y i <;> cases hui : u i <;> cases hvi : v i <;> cases hxi : x i
    all_goals try rfl
    all_goals (rw [hSi, hyi, hui, hvi, hxi] at hi; exact absurd hi (by decide))

/-- Untied seam conjugation action: for ALL q, S, and (a1, P1, a2, P2), any of the
    2^(2q+1) Pauli tuples (u, v, sigma) gives a gauge-equivalent seam pair
    (U1 * L) H_S (R^{-1} * U2) = U1 H_S U2 inside G_t for all t >= 1. -/
theorem untied_seam_gauge_action_all_q {q : Nat} (S a1 a2 u v : BV q) (σ : Bool)
    (P1 P2 : BV q → Bool) :
    let u' := bxor (bandNot S u) (band S v)
    let v' := bxor (bandNot S v) (band S u)
    let σ' := xor σ (bdot (band S u) v)
    let U1 := phaseGate a1 P1
    let U2 := phaseGate a2 P2
    let L := phaseGate u (fun x => xor σ (bdot v x))
    let Rinv := phaseGate u' (fun x => xor σ' (bdot v' (bxor x u')))
    matMulBV (matMulBV U1 L) (matMulBV (hadamardSet S) (matMulBV Rinv U2)) =
    matMulBV U1 (matMulBV (hadamardSet S) U2) := by
  intro u' v' σ' U1 U2 L Rinv
  let R := phaseGate u' (fun x => xor σ' (bdot v' x))
  have hRRinv : matMulBV R Rinv = idBV q := by
    dsimp [R, Rinv]
    rw [phaseGate_mul_all_q, bxor_self]
    funext y x
    dsimp [phaseGate, idBV]
    rw [bxor_zero]
    have hfalse : xor (xor σ' (bdot v' (bxor x u'))) (xor σ' (bdot v' (bxor x u'))) = false :=
      Bool.xor_self _
    rw [hfalse]
    rfl
  have hinter : matMulBV L (hadamardSet S) = matMulBV (hadamardSet S) R :=
    untied_pauli_seam_intertwine_all_q S u v σ
  calc matMulBV (matMulBV U1 L) (matMulBV (hadamardSet S) (matMulBV Rinv U2))
      = matMulBV U1 (matMulBV (matMulBV L (hadamardSet S)) (matMulBV Rinv U2)) := by
          rw [matMulBV_assoc, matMulBV_assoc]
    _ = matMulBV U1 (matMulBV (matMulBV (hadamardSet S) R) (matMulBV Rinv U2)) := by
          rw [hinter]
    _ = matMulBV U1 (matMulBV (hadamardSet S) (matMulBV (matMulBV R Rinv) U2)) := by
          rw [matMulBV_assoc (hadamardSet S) R (matMulBV Rinv U2), ← matMulBV_assoc R Rinv U2]
    _ = matMulBV U1 (matMulBV (hadamardSet S) U2) := by
          rw [hRRinv, matMulBV_id_left]

/-- Exact witness of non-power-of-2 nonlocal gauge at q=2, s=3, t=2 (Theorem 5.1(iv)):
    For 3-seam skeleton U0 H_{0,1} U1 H_{0,1} U2 H_{0,1} U3 = H_{0,1}^3 (with S = {0, 1}),
    all three interior G_2 tuples (I,I,I,I), (CZ,I,CZ,I), and (I,CZ,I,CZ) produce the exact
    same 3-seam operator H_{0,1}^3 AND lie in 3 genuinely distinct nonlocal orbits modulo
    the entire 2^(2q+1) Pauli gauge group (since CZ cannot be absorbed by any Pauli). -/
theorem s3_full_seam_non_power2_witness_q2 :
    let S : BV 2 := fun _ => true
    let HS := hadamardSet S
    let I2 := phaseGate (bzero 2) (fun _ => false)
    let CZ := phaseGate (bzero 2) (fun x => x 0 && x 1)
    let eval3 (U0 U1 U2 U3 : MatBV 2) : MatBV 2 :=
      matMulBV U0 (matMulBV HS (matMulBV U1 (matMulBV HS (matMulBV U2 (matMulBV HS U3)))))
    (eval3 CZ I2 CZ I2 = eval3 I2 I2 I2 I2) ∧
    (eval3 I2 CZ I2 CZ = eval3 I2 I2 I2 I2) ∧
    (∀ u v : BV 2, ∀ σ : Bool,
       CZ ≠ phaseGate u (fun x => xor σ (bdot v x))) := by
  intro S HS I2 CZ eval3
  have hI2 : I2 = idBV 2 := by
    funext y x; dsimp [I2, phaseGate, idBV]; rw [bxor_zero]; rfl
  have hCZ_sq : matMulBV CZ CZ = idBV 2 := by
    dsimp [CZ]; rw [phaseGate_mul_all_q, bxor_zero]
    funext y x; dsimp [phaseGate, idBV]; rw [bxor_zero]
    have hfalse : xor (x 0 && x 1) (x 0 && x 1) = false := Bool.xor_self _
    rw [hfalse]; rfl
  have hHS2 : matMulBV HS HS = smulMatBV 4 (idBV 2) := by
    have h := hadamardSet_sq_all_q 2 S
    have hw : weightBV 2 S = 2 := rfl
    rw [hw] at h
    exact h
  have heq1 : eval3 CZ I2 CZ I2 = eval3 I2 I2 I2 I2 := by
    dsimp [eval3]
    simp only [hI2, matMulBV_id_left, matMulBV_id_right]
    calc matMulBV CZ (matMulBV HS (matMulBV HS (matMulBV CZ HS)))
        = matMulBV CZ (matMulBV (matMulBV HS HS) (matMulBV CZ HS)) := by
            rw [← matMulBV_assoc HS HS]
      _ = smulMatBV 4 (matMulBV CZ (matMulBV CZ HS)) := by
            rw [hHS2, matMulBV_smul_left, matMulBV_id_left, matMulBV_smul_right]
      _ = smulMatBV 4 HS := by
            rw [← matMulBV_assoc CZ CZ HS, hCZ_sq, matMulBV_id_left]
      _ = matMulBV (smulMatBV 4 (idBV 2)) HS := by
            rw [matMulBV_smul_left, matMulBV_id_left]
      _ = matMulBV (matMulBV HS HS) HS := by
            rw [hHS2]
      _ = matMulBV HS (matMulBV HS HS) := matMulBV_assoc HS HS HS
  have heq2 : eval3 I2 CZ I2 CZ = eval3 I2 I2 I2 I2 := by
    dsimp [eval3]
    simp only [hI2, matMulBV_id_left, matMulBV_id_right]
    calc matMulBV HS (matMulBV CZ (matMulBV HS (matMulBV HS CZ)))
        = matMulBV HS (matMulBV CZ (matMulBV (matMulBV HS HS) CZ)) := by
            rw [← matMulBV_assoc HS HS CZ]
      _ = smulMatBV 4 (matMulBV HS (matMulBV CZ CZ)) := by
            rw [hHS2, matMulBV_smul_left, matMulBV_id_left,
                matMulBV_smul_right, matMulBV_smul_right]
      _ = smulMatBV 4 HS := by rw [hCZ_sq, matMulBV_id_right]
      _ = matMulBV (smulMatBV 4 (idBV 2)) HS := by
            rw [matMulBV_smul_left, matMulBV_id_left]
      _ = matMulBV (matMulBV HS HS) HS := by
            rw [hHS2]
      _ = matMulBV HS (matMulBV HS HS) := matMulBV_assoc HS HS HS
  refine ⟨heq1, heq2, fun u v σ heq => ?_⟩
  have ⟨_, hP⟩ := phaseGate_inj heq
  let x00 : BV 2 := fun _ => false
  let x01 : BV 2 := fun i => (i.1 == 1)
  let x10 : BV 2 := fun i => (i.1 == 0)
  let x11 : BV 2 := fun _ => true
  have h00 : (false : Bool) = xor σ (bdot v x00) := hP x00
  have h01 : (false : Bool) = xor σ (bdot v x01) := hP x01
  have h10 : (false : Bool) = xor σ (bdot v x10) := hP x10
  have h11 : (true : Bool) = xor σ (bdot v x11) := hP x11
  have h4 : xor (xor false false) (xor false true) =
            xor (xor (xor σ (bdot v x00)) (xor σ (bdot v x01)))
                (xor (xor σ (bdot v x10)) (xor σ (bdot v x11))) := by
    rw [← h00, ← h01, ← h10, ← h11]
  have hdot : xor (xor (bdot v x00) (bdot v x01)) (xor (bdot v x10) (bdot v x11)) = false := by
    dsimp [bdot, xorFin, x00, x01, x10, x11]
    cases v 0 <;> cases v 1 <;> rfl
  have hcancel : xor (xor (xor σ (bdot v x00)) (xor σ (bdot v x01)))
                     (xor (xor σ (bdot v x10)) (xor σ (bdot v x11))) =
                 xor (xor (bdot v x00) (bdot v x01)) (xor (bdot v x10) (bdot v x11)) := by
    cases σ <;>
      cases bdot v x00 <;> cases bdot v x01 <;> cases bdot v x10 <;> cases bdot v x11 <;> rfl
  rw [hcancel, hdot] at h4
  cases h4

/-! ### 6. Target A3(ii): Anchorless Tied-Library Collapse & Commutant Collapse (All q) -/

/-- Anchorless Tied-Pair + Tied-Triple Collapse (Target A3(ii) Core, all q, all S, all degrees):
    If U0 = phaseGate a0 P0 appears on both sides of W = U0 H_S U0 and W' = U0 H_S U0 H_S U0
    (with ZERO external anchor), then (a0, P0) is UNIQUELY determined for all q >= 1, all S, all P0. -/
theorem tied_pair_triple_unique_all_q {q : Nat} (S a0 a0' : BV q) (P0 P0' : BV q → Bool)
    (h2 : matMulBV (phaseGate a0' P0') (matMulBV (hadamardSet S) (phaseGate a0' P0')) =
          matMulBV (phaseGate a0 P0) (matMulBV (hadamardSet S) (phaseGate a0 P0)))
    (h3 : matMulBV (phaseGate a0' P0')
            (matMulBV (hadamardSet S)
              (matMulBV (phaseGate a0' P0') (matMulBV (hadamardSet S) (phaseGate a0' P0')))) =
          matMulBV (phaseGate a0 P0)
            (matMulBV (hadamardSet S)
              (matMulBV (phaseGate a0 P0) (matMulBV (hadamardSet S) (phaseGate a0 P0))))) :
    a0' = a0 ∧ ∀ x, P0' x = P0 x := by
  let U0 := phaseGate a0 P0
  let U0' := phaseGate a0' P0'
  let HS := hadamardSet S
  let W := matMulBV U0 (matMulBV HS U0)
  have hStep : matMulBV W (matMulBV HS U0') = matMulBV W (matMulBV HS U0) := by
    calc matMulBV W (matMulBV HS U0')
        = matMulBV (matMulBV U0' (matMulBV HS U0')) (matMulBV HS U0') := by
            dsimp [W]; rw [← h2]
      _ = matMulBV U0' (matMulBV HS (matMulBV U0' (matMulBV HS U0'))) := by
            simp only [matMulBV_assoc]
      _ = matMulBV U0 (matMulBV HS (matMulBV U0 (matMulBV HS U0))) := h3
      _ = matMulBV W (matMulBV HS U0) := by
            simp only [W, matMulBV_assoc]
  let P := matMulBV HS (matMulBV (transBV U0) (matMulBV HS (transBV U0)))
  have hLHS : matMulBV P (matMulBV W HS) =
              smulMatBV ((2 : Int) ^ (weightBV q S + weightBV q S)) (idBV q) := by
    have hHS2 := hadamardSet_sq_all_q q S
    have hU0L := phaseGate_unitary_left a0 P0
    calc matMulBV P (matMulBV W HS)
        = matMulBV HS (matMulBV (transBV U0) (matMulBV HS
            (matMulBV (matMulBV (transBV U0) U0) (matMulBV HS (matMulBV U0 HS))))) := by
            simp only [P, W, matMulBV_assoc]
      _ = matMulBV HS (matMulBV (transBV U0) (matMulBV HS (matMulBV HS (matMulBV U0 HS)))) := by
            rw [hU0L, matMulBV_id_left]
      _ = matMulBV HS (matMulBV (transBV U0) (matMulBV (matMulBV HS HS) (matMulBV U0 HS))) := by
            rw [← matMulBV_assoc HS HS]
      _ = smulMatBV ((2 : Int) ^ weightBV q S)
            (matMulBV HS (matMulBV (transBV U0) (matMulBV U0 HS))) := by
            rw [hHS2, matMulBV_smul_left, matMulBV_id_left,
                matMulBV_smul_right, matMulBV_smul_right]
      _ = smulMatBV ((2 : Int) ^ weightBV q S) (matMulBV HS HS) := by
            rw [← matMulBV_assoc (transBV U0) U0 HS, hU0L, matMulBV_id_left]
      _ = smulMatBV ((2 : Int) ^ weightBV q S) (smulMatBV ((2 : Int) ^ weightBV q S) (idBV q)) := by
            rw [hHS2]
      _ = smulMatBV ((2 : Int) ^ (weightBV q S + weightBV q S)) (idBV q) := by
            funext y x; dsimp [smulMatBV]; rw [Int.pow_add]; exact (Int.mul_assoc _ _ _).symm
  have hp := congrArg (matMulBV P) hStep
  rw [← matMulBV_assoc P W (matMulBV HS U0'), ← matMulBV_assoc (matMulBV P W) HS U0',
      ← matMulBV_assoc P W (matMulBV HS U0), ← matMulBV_assoc (matMulBV P W) HS U0,
      matMulBV_assoc P W HS, hLHS, matMulBV_smul_left, matMulBV_id_left,
      matMulBV_smul_left, matMulBV_id_left] at hp
  exact phaseGate_inj (smulMatBV_inj (pow2_ne_zero _) hp)

/-- Right-Anchored 1-Seam Unique Peeling (all q, all S, all phase degrees):
    Once U0 is known, U' H_S U0 = U H_S U0 uniquely identifies U' = U. -/
theorem right_anchored_one_seam_peel_all_q {q : Nat} (S a0 a a' : BV q) (P0 P P' : BV q → Bool)
    (h : matMulBV (phaseGate a' P') (matMulBV (hadamardSet S) (phaseGate a0 P0)) =
         matMulBV (phaseGate a P) (matMulBV (hadamardSet S) (phaseGate a0 P0))) :
    a' = a ∧ ∀ x, P' x = P x := by
  let HS := hadamardSet S
  let U0 := phaseGate a0 P0
  let R := matMulBV (transBV U0) HS
  have hright := congrArg (fun M => matMulBV M R) h
  have hRHS : matMulBV (matMulBV HS U0) R = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := by
    calc matMulBV (matMulBV HS U0) (matMulBV (transBV U0) HS)
        = matMulBV HS (matMulBV (matMulBV U0 (transBV U0)) HS) := by
            simp only [matMulBV_assoc]
      _ = matMulBV HS HS := by rw [phaseGate_unitary_right, matMulBV_id_left]
      _ = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := hadamardSet_sq_all_q q S
  have hRHS' : matMulBV HS (matMulBV U0 R) = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := by
    rw [← matMulBV_assoc HS U0 R]; exact hRHS
  simp only [matMulBV_assoc] at hright
  rw [hRHS', matMulBV_smul_right, matMulBV_smul_right,
      matMulBV_id_right, matMulBV_id_right] at hright
  exact phaseGate_inj (smulMatBV_inj (pow2_ne_zero _) hright)

/-- Single-wire Hadamard centralizer in phase-permutation group O_q:
    If phaseGate a P commutes with H_{r}, then a_r = false AND P(x ^ e_r) = P(x) for all x. -/
theorem commutant_single_wire_all_q {q : Nat} (r : Fin q) (a : BV q) (P : BV q → Bool)
    (hcomm : matMulBV (phaseGate a P) (hadamardSet (bunit r)) =
             matMulBV (hadamardSet (bunit r)) (phaseGate a P)) :
    a r = false ∧ ∀ x : BV q, P (bxor x (bunit r)) = P x := by
  have eval_L : ∀ y x : BV q,
      matMulBV (phaseGate a P) (hadamardSet (bunit r)) y x =
      pm1 (P (bxor y a)) * hadamardSet (bunit r) (bxor y a) x := by
    intro y x
    dsimp [matMulBV, phaseGate]
    have h : (fun z => cond (beqBV y (bxor z a)) (pm1 (P z)) 0 * hadamardSet (bunit r) z x) =
             (fun z => cond (beqBV (bxor y a) z) (pm1 (P z) * hadamardSet (bunit r) z x) 0) := by
      funext z; rw [beqBV_xor_shift y z a]; cases beqBV (bxor y a) z <;> simp
    rw [h, sumBV_delta_left q (bxor y a)]
  have eval_R : ∀ y x : BV q,
      matMulBV (hadamardSet (bunit r)) (phaseGate a P) y x =
      hadamardSet (bunit r) y (bxor x a) * pm1 (P x) := by
    intro y x
    dsimp [matMulBV, phaseGate]
    have h : (fun z => hadamardSet (bunit r) y z * cond (beqBV z (bxor x a)) (pm1 (P x)) 0) =
             (fun z => cond (beqBV z (bxor x a)) (hadamardSet (bunit r) y z * pm1 (P x)) 0) := by
      funext z; cases beqBV z (bxor x a) <;> simp
    rw [h, sumBV_delta_right q (bxor x a)]
  have hout_self : ∀ x : BV q, eqOutside (bunit r) x x = true := by
    intro x; dsimp [eqOutside]; rw [allFin_true_iff]
    intro i; rw [beqBool_self, Bool.or_true]
  have hout_flip : ∀ x : BV q, eqOutside (bunit r) (bxor x (bunit r)) x = true := by
    intro x; dsimp [eqOutside]; rw [allFin_true_iff]
    intro i
    by_cases hir : i = r
    · rw [hir, bunit_self]; rfl
    · rw [bunit_ne hir, Bool.false_or]; dsimp [bxor]; rw [bunit_ne hir, Bool.xor_false, beqBool_self]
  have hdot_same : ∀ u v : BV q, bdotS (bunit r) u v = (u r && v r) := by
    intro u v; dsimp [bdotS, bunit]
    have h := xorFin_single q r (fun i => u i && v i)
    refine Eq.trans (xorFin_congr q (fun i => ?_)) h
    cases decide (i = r) <;> cases u i <;> cases v i <;> rfl
  have ha_false : a r = false := by
    let x0 : BV q := bunit r
    have h1 := congrFun (congrFun hcomm (bxor x0 a)) x0
    rw [eval_L, eval_R, bxor_cancel_right] at h1
    dsimp [hadamardSet] at h1
    rw [hout_self x0, hout_self (bxor x0 a), hdot_same, hdot_same] at h1
    have hx0r : x0 r = true := bunit_self r
    have hxa : bxor x0 a r = !(a r) := by dsimp [bxor]; rw [hx0r, Bool.true_xor]
    rw [hx0r, Bool.and_true, hxa, Bool.and_self] at h1
    dsimp [cond] at h1
    rw [← pm1_xor, ← pm1_xor] at h1
    have hbit := pm1_inj _ _ h1
    cases hP : P x0 <;> cases har : a r <;> rw [hP, har] at hbit <;> first | rfl | cases hbit
  refine ⟨ha_false, fun x => ?_⟩
  have h2 := congrFun (congrFun hcomm (bxor (bxor x (bunit r)) a)) x
  rw [eval_L, eval_R, bxor_cancel_right] at h2
  dsimp [hadamardSet] at h2
  have hout2 : eqOutside (bunit r) (bxor (bxor x (bunit r)) a) (bxor x a) = true := by
    dsimp [eqOutside]; rw [allFin_true_iff]
    intro i
    by_cases hir : i = r
    · rw [hir, bunit_self]; rfl
    · rw [bunit_ne hir, Bool.false_or]; dsimp [bxor]; rw [bunit_ne hir, Bool.xor_false, beqBool_self]
  rw [hout_flip x, hout2, hdot_same, hdot_same] at h2
  have hb1 : bxor x (bunit r) r = !(x r) := by dsimp [bxor]; rw [bunit_self]; cases x r <;> rfl
  have hb2 : bxor (bxor x (bunit r)) a r = !(x r) := by
    dsimp [bxor]; rw [bunit_self, ha_false]; cases x r <;> rfl
  have hb3 : bxor x a r = x r := by dsimp [bxor]; rw [ha_false, Bool.xor_false]
  rw [hb1, hb2, hb3] at h2
  have hzero1 : (!(x r) && x r) = false := by cases x r <;> rfl
  rw [hzero1] at h2
  dsimp [cond] at h2
  have hpm1f : pm1 false = 1 := rfl
  rw [hpm1f, Int.mul_one, Int.one_mul] at h2
  exact pm1_inj _ _ h2

private def truncBV {q : Nat} (k : Nat) (x : BV q) : BV q :=
  fun i => cond (decide (i.1 < k)) (x i) false

private theorem const_of_flip_inv {q : Nat} (P : BV q → Bool)
    (hinv : ∀ r : Fin q, ∀ x : BV q, P (bxor x (bunit r)) = P x) :
    ∀ x : BV q, P x = P (bzero q) := by
  have hpref : ∀ k : Nat, k ≤ q → ∀ x : BV q, P (truncBV k x) = P (bzero q) := by
    intro k hk x
    induction k with
    | zero =>
        have hz : truncBV 0 x = bzero q := by
          funext i; dsimp [truncBV, bzero]
          have h0 : ¬ (i.1 < 0) := by omega
          rw [decide_eq_false h0]; rfl
        rw [hz]
    | succ k' ih =>
        have hk' : k' < q := by omega
        have hprev := ih (by omega)
        let r : Fin q := ⟨k', hk'⟩
        cases hxk : x r
        · have heq : truncBV (k' + 1) x = truncBV k' x := by
            funext i
            dsimp [truncBV]
            by_cases h1 : i.1 < k' + 1
            · by_cases h2 : i.1 < k'
              · rw [decide_eq_true h1, decide_eq_true h2]
              · have hir : i = r := Fin.ext (by dsimp [r]; omega)
                rw [decide_eq_true h1, decide_eq_false h2, hir, hxk]; rfl
            · have h2 : ¬ (i.1 < k') := by omega
              rw [decide_eq_false h1, decide_eq_false h2]
          rw [heq, hprev]
        · have heq : truncBV (k' + 1) x = bxor (truncBV k' x) (bunit r) := by
            funext i
            dsimp [truncBV, bxor, bunit]
            by_cases h1 : i.1 < k' + 1
            · by_cases h2 : i.1 < k'
              · have hne : i ≠ r := fun h => by have := congrArg (Fin.val : Fin q → Nat) h; dsimp [r] at this; omega
                rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false hne, Bool.xor_false]
              · have hir : i = r := Fin.ext (by dsimp [r]; omega)
                rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true hir, hir, hxk]; rfl
            · have h2 : ¬ (i.1 < k') := by omega
              have hne : i ≠ r := fun h => by have := congrArg (Fin.val : Fin q → Nat) h; dsimp [r] at this; omega
              rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hne]; rfl
          rw [heq, hinv r (truncBV k' x), hprev]
  intro x
  have hq : truncBV q x = x := by
    funext i; dsimp [truncBV]; rw [decide_eq_true i.2]; rfl
  rw [← hq]
  exact hpref q (Nat.le_refl q) x

/-- Complete Anchorless 2-Gate Collapse Across Pure + All-Single-Wire Menu (all q, all degrees):
    If (U1, U2) and (U1', U2') share both U1 U2 and U1 H_{r} U2 for EVERY r : Fin q,
    then the entire gauge collapses to at most a global sign (-1)^sigma! -/
theorem pure_plus_all_wires_collapse_all_q {q : Nat} (a1 a1' a2 a2' : BV q)
    (P1 P1' P2 P2' : BV q → Bool)
    (hpure : matMulBV (phaseGate a1' P1') (phaseGate a2' P2') =
             matMulBV (phaseGate a1 P1) (phaseGate a2 P2))
    (hseam : ∀ r : Fin q,
               matMulBV (phaseGate a1' P1') (matMulBV (hadamardSet (bunit r)) (phaseGate a2' P2')) =
               matMulBV (phaseGate a1 P1) (matMulBV (hadamardSet (bunit r)) (phaseGate a2 P2))) :
    a1' = a1 ∧ a2' = a2 ∧ ∃ σ : Bool,
      (∀ x, P1' x = xor σ (P1 x)) ∧ (∀ x, P2' x = xor σ (P2 x)) := by
  let U1 := phaseGate a1 P1
  let U1' := phaseGate a1' P1'
  let U2 := phaseGate a2 P2
  let U2' := phaseGate a2' P2'
  let aR := bxor a1 a1'
  let PR : BV q → Bool := fun x => xor (P1' x) (P1 (bxor (bxor x a1') a1))
  have hR_def : matMulBV (transBV U1) U1' = phaseGate aR PR := by
    dsimp [U1, U1']
    rw [phaseGate_trans, phaseGate_mul_all_q]
  let R := phaseGate aR PR
  have hU2_rel : U2' = matMulBV (transBV R) U2 := by
    have hp := congrArg (matMulBV (transBV U1')) hpure
    have h1 : matMulBV (transBV U1') U1' = idBV q := phaseGate_unitary_left a1' P1'
    change matMulBV (transBV U1') (matMulBV U1' U2') = matMulBV (transBV U1') (matMulBV U1 U2) at hp
    rw [← matMulBV_assoc, h1, matMulBV_id_left] at hp
    have h2 : transBV R = matMulBV (transBV U1') U1 := by
      dsimp [R]; rw [← hR_def, transBV_mul, transBV_invol]
    rw [hp, h2, matMulBV_assoc]
  have hR_comm : ∀ r : Fin q, matMulBV R (hadamardSet (bunit r)) = matMulBV (hadamardSet (bunit r)) R := by
    intro r
    have hsr : matMulBV U1' (matMulBV (hadamardSet (bunit r)) U2') =
               matMulBV U1 (matMulBV (hadamardSet (bunit r)) U2) := hseam r
    have hsr1 := congrArg (matMulBV (transBV U1)) hsr
    have hU1L : matMulBV (transBV U1) U1 = idBV q := phaseGate_unitary_left a1 P1
    rw [← matMulBV_assoc (transBV U1) U1' _, hR_def,
        ← matMulBV_assoc (transBV U1) U1 _, hU1L, matMulBV_id_left] at hsr1
    rw [hU2_rel] at hsr1
    have hU2R : matMulBV U2 (transBV U2) = idBV q := phaseGate_unitary_right a2 P2
    have hRconj : matMulBV (matMulBV R (hadamardSet (bunit r))) (transBV R) = hadamardSet (bunit r) := by
      have hsr3 := congrArg (fun M => matMulBV M (transBV U2)) hsr1
      simp only [matMulBV_assoc] at hsr3
      rw [hU2R, matMulBV_id_right, matMulBV_id_right, ← matMulBV_assoc R (hadamardSet (bunit r)) (transBV R)] at hsr3
      exact hsr3
    have hsr4 := congrArg (fun M => matMulBV M R) hRconj
    have hRL : matMulBV (transBV R) R = idBV q := phaseGate_unitary_left aR PR
    rw [matMulBV_assoc, hRL, matMulBV_id_right] at hsr4
    exact hsr4
  have haR : aR = bzero q := by
    funext r
    exact (commutant_single_wire_all_q r aR PR (hR_comm r)).1
  have hPR : ∀ x : BV q, PR x = PR (bzero q) :=
    const_of_flip_inv PR (fun r => (commutant_single_wire_all_q r aR PR (hR_comm r)).2)
  let σ : Bool := PR (bzero q)
  have hR_scalar : R = phaseGate (bzero q) (fun _ => σ) := by
    funext y x
    dsimp [R, phaseGate]
    rw [haR, hPR x]
  have ha1 : a1' = a1 := by
    have hzero : bxor a1 a1' = bzero q := haR
    rw [← zero_bxor a1', ← bxor_self a1, bxor_assoc, hzero, bxor_zero]
  have hU1p : U1' = matMulBV U1 R := by
    calc U1' = matMulBV (idBV q) U1' := (matMulBV_id_left U1').symm
      _ = matMulBV (matMulBV U1 (transBV U1)) U1' := by rw [phaseGate_unitary_right]
      _ = matMulBV U1 (matMulBV (transBV U1) U1') := by rw [matMulBV_assoc]
      _ = matMulBV U1 R := by rw [hR_def]
  rw [hR_scalar, phaseGate_mul_all_q, bxor_zero] at hU1p
  have ⟨_, hP1_rel⟩ := phaseGate_inj hU1p
  rw [hR_scalar, phaseGate_trans, phaseGate_mul_all_q, zero_bxor] at hU2_rel
  have ⟨ha2, hP2_rel⟩ := phaseGate_inj hU2_rel
  refine ⟨ha1, ha2, σ, ?_, ?_⟩
  · intro x
    have h' := hP1_rel x
    rw [bxor_zero] at h'
    exact h'
  · intro x; exact (hP2_rel x).trans (Bool.xor_comm (P2 x) σ)

/-! ### 7. Target A3(ii) Counterexample: All-q (q >= 2) Outer-Tied Non-Collapse via CZ / CNOT -/

def cnotMat {q : Nat} (r s : Fin q) : MatBV q :=
  fun y x => cond (beqBV y (bxor x (cond (x s) (bunit r) (bzero q)))) 1 0

theorem cz_hadamard_wire_all_q {q : Nat} {r s : Fin q} (hne : r ≠ s) :
    matMulBV (phaseGate (bzero q) (fun x => x r && x s)) (hadamardSet (bunit r)) =
    matMulBV (hadamardSet (bunit r)) (cnotMat r s) := by
  funext y x
  dsimp [matMulBV, phaseGate, cnotMat]
  have hL : (fun z => cond (beqBV y (bxor z (bzero q))) (pm1 (z r && z s)) 0 *
                      hadamardSet (bunit r) z x) =
            (fun z => cond (beqBV y z) (pm1 (z r && z s) * hadamardSet (bunit r) z x) 0) := by
    funext z; rw [bxor_zero]; cases beqBV y z <;> simp
  let xt := bxor x (cond (x s) (bunit r) (bzero q))
  have hR : (fun z => hadamardSet (bunit r) y z * cond (beqBV z xt) (1 : Int) 0) =
            (fun z => cond (beqBV z xt) (hadamardSet (bunit r) y z) 0) := by
    funext z; cases beqBV z xt <;> simp
  rw [hL, hR, sumBV_delta_left q y, sumBV_delta_right q xt]
  dsimp [hadamardSet]
  have heq : eqOutside (bunit r) y x = eqOutside (bunit r) y xt := by
    dsimp [xt, eqOutside, bxor]
    refine allFin_congr q (fun i => ?_)
    by_cases hir : i = r
    · rw [hir, bunit_self]; rfl
    · have hb0 : bzero q i = false := rfl
      rw [bunit_ne hir]
      cases x s <;> dsimp [cond]
      · rw [hb0, Bool.xor_false]
      · rw [bunit_ne hir, Bool.xor_false]
  rw [heq]
  cases hout : eqOutside (bunit r) y xt
  · dsimp [cond]; simp
  · dsimp [cond]
    rw [← pm1_xor]
    congr 1
    dsimp [bdotS, xt, bxor]
    have h1 : xorFin q (fun i => bunit r i && y i && x i) = (y r && x r) := by
      have h := xorFin_single q r (fun i => y i && x i)
      refine Eq.trans (xorFin_congr q (fun i => ?_)) h
      dsimp [bunit]; cases decide (i = r) <;> cases y i <;> cases x i <;> rfl
    have h2 : xorFin q (fun i => bunit r i && y i &&
                xor (x i) (cond (x s) (bunit r) (bzero q) i)) =
              (y r && xor (x r) (x s)) := by
      have h := xorFin_single q r (fun i => y i && xor (x i) (cond (x s) (bunit r) (bzero q) i))
      have hsub : (fun i => bunit r i && y i && xor (x i) (cond (x s) (bunit r) (bzero q) i)) =
                  (fun i => decide (i = r) && (y i && xor (x i) (cond (x s) (bunit r) (bzero q) i))) := by
        funext i; dsimp [bunit]; exact Bool.and_assoc _ _ _
      rw [hsub, h]
      have hb0r : bzero q r = false := rfl
      cases x s <;> dsimp [cond]
      · rw [hb0r]
      · rw [bunit_self]
    rw [h1, h2]
    have hcoord := (allFin_true_iff q _).mp hout s
    have hsr : s ≠ r := hne.symm
    rw [bunit_ne hsr, Bool.false_or, beqBool_true_iff] at hcoord
    have hb0s : bzero q s = false := rfl
    have hxts : xt s = x s := by
      dsimp [xt, bxor]; cases x s <;> dsimp [cond]
      · rw [hb0s]; rfl
      · rw [bunit_ne hsr]; rfl
    rw [hxts] at hcoord
    rw [hcoord]
    cases y r <;> cases x r <;> cases x s <;> rfl

theorem cnotMat_symm {q : Nat} {r s : Fin q} (hne : r ≠ s) :
    transBV (cnotMat r s) = cnotMat r s := by
  funext y x
  dsimp [transBV, cnotMat]
  have hs : ∀ u : BV q, bxor u (cond (u s) (bunit r) (bzero q)) s = u s := by
    intro u; dsimp [bxor]; cases h : u s <;> dsimp [cond]
    · have hb0s : bzero q s = false := rfl; rw [hb0s]; rfl
    · rw [bunit_ne hne.symm]; rfl
  cases h1 : beqBV x (bxor y (cond (y s) (bunit r) (bzero q))) <;>
    cases h2 : beqBV y (bxor x (cond (x s) (bunit r) (bzero q)))
  · rfl
  · have hy := (beqBV_true_iff _ _).mp h2
    have hx : x = bxor y (cond (y s) (bunit r) (bzero q)) := by
      rw [hy, hs x]; exact (bxor_cancel_right x _).symm
    rw [(beqBV_true_iff _ _).mpr hx] at h1; cases h1
  · have hx := (beqBV_true_iff _ _).mp h1
    have hy : y = bxor x (cond (x s) (bunit r) (bzero q)) := by
      rw [hx, hs y]; exact (bxor_cancel_right y _).symm
    rw [(beqBV_true_iff _ _).mpr hy] at h2; cases h2
  · rfl

theorem hadamard_wire_cz_all_q {q : Nat} {r s : Fin q} (hne : r ≠ s) :
    matMulBV (hadamardSet (bunit r)) (phaseGate (bzero q) (fun x => x r && x s)) =
    matMulBV (cnotMat r s) (hadamardSet (bunit r)) := by
  have ht := congrArg transBV (cz_hadamard_wire_all_q hne)
  rw [transBV_mul, transBV_mul, hadamardSet_symm, cnotMat_symm hne] at ht
  have hcz_symm : transBV (phaseGate (bzero q) (fun x => x r && x s)) =
                  phaseGate (bzero q) (fun x => x r && x s) := by
    rw [phaseGate_trans]
    funext y x; dsimp [phaseGate]; rw [bxor_zero]
  rw [hcz_symm] at ht
  exact ht

private theorem bool_cnot_iff (yr xr a2r xs a1s a2s : Bool) :
    (xor yr (xor xs a2s) = xor (xor xr xs) (xor a2r (xor a2s a1s))) ↔
    (yr = xor xr (xor a2r a1s)) := by
  cases yr <;> cases xr <;> cases a2r <;> cases xs <;> cases a1s <;> cases a2s <;> decide

/-- All-q (q >= 2, t >= 2) Outer-Tied Non-Collapse Theorem (Target A3(ii) Counterexample):
    For ALL q >= 2, ALL distinct wires r != s, and ALL permutation-phase pairs (U1, U2) of ANY
    degree (in particular inside G_2 subset G_t), the outer-tied 2-seam word
      U1 * H_{r} * U2 * H_{r} * U1
    admits a strictly distinct gauge-equivalent pair (U1', U2') with U1' = U1 * CZ_{r, s} != U1
    and U2' = CNOT_{s->r} U2 Q CNOT_{s->r} of the SAME degree <= max(2, deg(P2))! -/
theorem outer_tied_two_seam_gauge_all_q {q : Nat} {r s : Fin q} (hne : r ≠ s)
    (a1 a2 : BV q) (P1 P2 : BV q → Bool) :
    let U1 := phaseGate a1 P1
    let U2 := phaseGate a2 P2
    let HS := hadamardSet (bunit r)
    let U1' := phaseGate a1 (fun x => xor (P1 x) (x r && x s))
    let a2' := bxor a2 (cond (xor (a2 s) (a1 s)) (bunit r) (bzero q))
    let P2' := fun x : BV q =>
      xor (P2 (bxor x (cond (xor (x s) (a1 s)) (bunit r) (bzero q))))
          (xor (a1 r && x s) (a1 r && a1 s))
    let U2' := phaseGate a2' P2'
    U1' ≠ U1 ∧
    matMulBV U1' (matMulBV HS (matMulBV U2' (matMulBV HS U1'))) =
    matMulBV U1 (matMulBV HS (matMulBV U2 (matMulBV HS U1))) := by
  intro U1 U2 HS U1' a2' P2' U2'
  refine ⟨?_, ?_⟩
  · intro heq
    have ⟨_, hP⟩ := phaseGate_inj heq
    have hx := hP (bxor (bunit r) (bunit s))
    have hxr : bxor (bunit r) (bunit s) r = true := by
      dsimp [bxor]; rw [bunit_self, bunit_ne hne]; rfl
    have hxs : bxor (bunit r) (bunit s) s = true := by
      dsimp [bxor]; rw [bunit_ne hne.symm, bunit_self]; rfl
    rw [hxr, hxs] at hx
    cases hb : P1 (bxor (bunit r) (bunit s)) <;> rw [hb] at hx <;> cases hx
  · let CZ := phaseGate (bzero q) (fun x => x r && x s)
    let CN := cnotMat r s
    let D := phaseGate (bzero q) (fun x => xor (a1 s && x r) (xor (a1 r && x s) (a1 r && a1 s)))
    let Q := phaseGate (cond (a1 s) (bunit r) (bzero q)) (fun x => xor (a1 r && x s) (a1 r && a1 s))
    have hU1'_right : U1' = matMulBV U1 CZ := by
      dsimp [U1', U1, CZ]
      rw [phaseGate_mul_all_q, bxor_zero]
      congr 1; funext x; rw [bxor_zero, Bool.xor_comm]
    have hU1'_left : U1' = matMulBV CZ (matMulBV D U1) := by
      dsimp [U1', CZ, D, U1]
      rw [phaseGate_mul_all_q, zero_bxor, phaseGate_mul_all_q, zero_bxor]
      funext y x
      dsimp [phaseGate]
      cases beqBV y (bxor x a1)
      · rfl
      · dsimp [cond]
        have hxor_r : bxor x a1 r = xor (x r) (a1 r) := rfl
        have hxor_s : bxor x a1 s = xor (x s) (a1 s) := rfl
        rw [hxor_r, hxor_s]
        cases P1 x <;> cases x r <;> cases x s <;> cases a1 r <;> cases a1 s <;> rfl
    have hQ_H : matMulBV Q HS = matMulBV HS D := by
      let u : BV q := cond (a1 s) (bunit r) (bzero q)
      let v : BV q := cond (a1 r) (bunit s) (bzero q)
      let σ : Bool := a1 r && a1 s
      have hinter := untied_pauli_seam_intertwine_all_q (bunit r) u v σ
      have hdot_v : ∀ x : BV q, bdot v x = (a1 r && x s) := by
        intro x; cases ha1r : a1 r
        · dsimp [v]; rw [ha1r]; dsimp [cond, bdot, bzero]
          rw [xorFin_congr q (fun i => Bool.false_and (x i)), xorFin_false q]; rfl
        · dsimp [v]; rw [ha1r]; dsimp [cond]; rw [bdot_bunit_left]; rfl
      have hdot_u : ∀ x : BV q, bdot u x = (a1 s && x r) := by
        intro x; cases ha1s : a1 s
        · dsimp [u]; rw [ha1s]; dsimp [cond, bdot, bzero]
          rw [xorFin_congr q (fun i => Bool.false_and (x i)), xorFin_false q]; rfl
        · dsimp [u]; rw [ha1s]; dsimp [cond]; rw [bdot_bunit_left]; rfl
      have hL_eq : phaseGate u (fun x => xor σ (bdot v x)) = Q := by
        funext y x; dsimp [Q, phaseGate, σ, u]
        rw [hdot_v x]; cases beqBV y (bxor x (cond (a1 s) (bunit r) (bzero q))) <;> simp [Bool.xor_comm]
      have hR_eq : phaseGate (bxor (bandNot (bunit r) u) (band (bunit r) v))
                     (fun x => xor (xor σ (bdot (band (bunit r) u) v))
                                   (bdot (bxor (bandNot (bunit r) v) (band (bunit r) u)) x)) = D := by
        funext y x; dsimp [D, phaseGate]
        have hb0 : ∀ k : Fin q, bzero q k = false := fun _ => rfl
        have hu' : bxor (bandNot (bunit r) u) (band (bunit r) v) = bzero q := by
          funext i; dsimp [u, v, bxor, bandNot, band]
          cases a1 r <;> cases a1 s <;> dsimp [cond] <;>
            by_cases hir : i = r <;> by_cases his : i = s <;>
            simp [hir, his, hb0, bunit_self, bunit_ne, hne, hne.symm]
        have huv : bdot (band (bunit r) u) v = false := by
          dsimp [bdot, band, u, v]
          rw [xorFin_congr q (fun i => ?_), xorFin_false q]
          cases a1 r <;> cases a1 s <;> dsimp [cond] <;>
            by_cases hir : i = r <;> by_cases his : i = s <;>
            simp [hir, his, hb0, bunit_self, bunit_ne, hne, hne.symm]
        have hv' : ∀ z : BV q,
            bdot (bxor (bandNot (bunit r) v) (band (bunit r) u)) z =
            xor (a1 r && z s) (a1 s && z r) := by
          intro z
          have hvec : bxor (bandNot (bunit r) v) (band (bunit r) u) = bxor v u := by
            funext i; dsimp [u, v, bxor, bandNot, band]
            cases a1 r <;> cases a1 s <;> dsimp [cond] <;>
              by_cases hir : i = r <;> by_cases his : i = s <;>
              simp [hir, his, hb0, bunit_self, bunit_ne, hne, hne.symm]
          rw [hvec, bdot_xor_left, hdot_v z, hdot_u z]
        rw [hu', huv, Bool.xor_false, hv' x]
        cases beqBV y (bxor x (bzero q))
        · rfl
        · dsimp [σ, cond]; cases a1 s <;> cases x r <;> cases a1 r <;> cases x s <;> rfl
      rw [hL_eq, hR_eq] at hinter
      exact hinter
    have hQQ : matMulBV Q Q = idBV q := by
      dsimp [Q]; rw [phaseGate_mul_all_q, bxor_self]
      funext y x; dsimp [phaseGate, idBV]
      rw [bxor_zero]
      have hx_s : (bxor x (cond (a1 s) (bunit r) (bzero q))) s = x s := by
        dsimp [bxor]; cases a1 s <;> dsimp [cond]
        · have hb0s : bzero q s = false := rfl; rw [hb0s, Bool.xor_false]
        · rw [bunit_ne hne.symm, Bool.xor_false]
      rw [hx_s]
      have hfalse : xor (xor (a1 r && x s) (a1 r && a1 s)) (xor (a1 r && x s) (a1 r && a1 s)) = false :=
        Bool.xor_self _
      rw [hfalse]; rfl
    have hU2'_conj : matMulBV CN (matMulBV U2' CN) = matMulBV U2 Q := by
      have hU2Q : matMulBV U2 Q = phaseGate (bxor a2 (cond (a1 s) (bunit r) (bzero q)))
                    (fun x => xor (xor (a1 r && x s) (a1 r && a1 s))
                                  (P2 (bxor x (cond (a1 s) (bunit r) (bzero q))))) := by
        dsimp [U2, Q]; rw [phaseGate_mul_all_q]
      rw [hU2Q]
      have hs_cnot : ∀ u : BV q, (bxor u (cond (u s) (bunit r) (bzero q))) s = u s := by
        intro u; dsimp [bxor]; cases u s <;> dsimp [cond]
        · have hb0s : bzero q s = false := rfl; rw [hb0s, Bool.xor_false]
        · rw [bunit_ne hne.symm, Bool.xor_false]
      have eval_CN_left : ∀ (M : MatBV q) (y0 x0 : BV q),
          matMulBV CN M y0 x0 = M (bxor y0 (cond (y0 s) (bunit r) (bzero q))) x0 := by
        intro M y0 x0
        dsimp [matMulBV, CN, cnotMat]
        let yt := bxor y0 (cond (y0 s) (bunit r) (bzero q))
        have hsym : ∀ z : BV q, beqBV y0 (bxor z (cond (z s) (bunit r) (bzero q))) =
                                beqBV yt z := by
          intro z
          cases h1 : beqBV y0 (bxor z (cond (z s) (bunit r) (bzero q))) <;>
            cases h2 : beqBV yt z
          · rfl
          · have hz := (beqBV_true_iff _ _).mp h2
            have hy : y0 = bxor z (cond (z s) (bunit r) (bzero q)) := by
              rw [← hz]; dsimp [yt]; rw [hs_cnot y0]; exact (bxor_cancel_right y0 _).symm
            rw [(beqBV_true_iff _ _).mpr hy] at h1; cases h1
          · have hy := (beqBV_true_iff _ _).mp h1
            have hz : yt = z := by
              dsimp [yt]; rw [hy, hs_cnot z, bxor_cancel_right]
            rw [(beqBV_true_iff _ _).mpr hz] at h2; cases h2
          · rfl
        have hbody : (fun z => cond (beqBV y0 (bxor z (cond (z s) (bunit r) (bzero q)))) (1 : Int) 0 * M z x0) =
                     (fun z => cond (beqBV yt z) (M z x0) 0) := by
          funext z; rw [hsym z]; cases beqBV yt z <;> simp
        rw [hbody, sumBV_delta_left q yt (fun z => M z x0)]
      have eval_CN_right : ∀ (M : MatBV q) (y0 x0 : BV q),
          matMulBV M CN y0 x0 = M y0 (bxor x0 (cond (x0 s) (bunit r) (bzero q))) := by
        intro M y0 x0
        dsimp [matMulBV, CN, cnotMat]
        let xt := bxor x0 (cond (x0 s) (bunit r) (bzero q))
        have hbody : (fun z => M y0 z * cond (beqBV z xt) (1 : Int) 0) =
                     (fun z => cond (beqBV z xt) (M y0 z) 0) := by
          funext z; cases beqBV z xt <;> simp
        rw [hbody, sumBV_delta_right q xt (fun z => M y0 z)]
      funext y x
      rw [eval_CN_left, eval_CN_right]
      let yt := bxor y (cond (y s) (bunit r) (bzero q))
      let xt := bxor x (cond (x s) (bunit r) (bzero q))
      have ha2s : a2' s = a2 s := by
        dsimp [a2', bxor]; cases xor (a2 s) (a1 s) <;> dsimp [cond]
        · have hb0s : bzero q s = false := rfl; rw [hb0s, Bool.xor_false]
        · rw [bunit_ne hne.symm, Bool.xor_false]
      have hb0 : ∀ k : Fin q, bzero q k = false := fun _ => rfl
      have hbeq : beqBV yt (bxor xt a2') = beqBV y (bxor x (bxor a2 (cond (a1 s) (bunit r) (bzero q)))) := by
        cases h1 : beqBV yt (bxor xt a2') <;>
          cases h2 : beqBV y (bxor x (bxor a2 (cond (a1 s) (bunit r) (bzero q))))
        · rfl
        · have hy := (beqBV_true_iff _ _).mp h2
          have hys : y s = xor (x s) (a2 s) := by
            have := congrFun hy s
            dsimp [bxor] at this
            cases ha1s : a1 s <;> rw [ha1s] at this <;> dsimp [cond] at this
            · rw [hb0 s, Bool.xor_false] at this; exact this
            · rw [bunit_ne hne.symm, Bool.xor_false] at this; exact this
          have hyt : yt = bxor xt a2' := by
            funext i
            have hi := congrFun hy i
            dsimp [yt, xt, a2', bxor] at hi ⊢
            by_cases hir : i = r
            · have h_r : ∀ b : Bool, cond b (bunit r) (bzero q) r = b := fun b => by
                cases b <;> dsimp [cond] <;> first | exact bunit_self r | exact hb0 r
              rw [hir] at hi ⊢
              simp only [h_r, hys] at hi ⊢
              exact (bool_cnot_iff (y r) (x r) (a2 r) (x s) (a1 s) (a2 s)).mpr hi
            · have h_nonr : ∀ b : Bool, cond b (bunit r) (bzero q) i = false := fun b => by
                cases b <;> dsimp [cond] <;> first | exact bunit_ne hir | exact hb0 i
              simp only [h_nonr, Bool.xor_false] at hi ⊢
              exact hi
          rw [(beqBV_true_iff _ _).mpr hyt] at h1; cases h1
        · have hyt := (beqBV_true_iff _ _).mp h1
          have hys : y s = xor (x s) (a2 s) := by
            have := congrFun hyt s
            dsimp [yt] at this
            rw [hs_cnot y] at this
            have hxts : xt s = x s := hs_cnot x
            dsimp [bxor] at this
            rw [hxts, ha2s] at this
            exact this
          have hy : y = bxor x (bxor a2 (cond (a1 s) (bunit r) (bzero q))) := by
            funext i
            have hi := congrFun hyt i
            dsimp [yt, xt, a2', bxor] at hi ⊢
            by_cases hir : i = r
            · have h_r : ∀ b : Bool, cond b (bunit r) (bzero q) r = b := fun b => by
                cases b <;> dsimp [cond] <;> first | exact bunit_self r | exact hb0 r
              rw [hir] at hi ⊢
              simp only [h_r, hys] at hi ⊢
              exact (bool_cnot_iff (y r) (x r) (a2 r) (x s) (a1 s) (a2 s)).mp hi
            · have h_nonr : ∀ b : Bool, cond b (bunit r) (bzero q) i = false := fun b => by
                cases b <;> dsimp [cond] <;> first | exact bunit_ne hir | exact hb0 i
              simp only [h_nonr, Bool.xor_false] at hi ⊢
              exact hi
          rw [(beqBV_true_iff _ _).mpr hy] at h2; cases h2
        · rfl
      have hP2'_xt : P2' xt = xor (xor (a1 r && x s) (a1 r && a1 s))
                                  (P2 (bxor x (cond (a1 s) (bunit r) (bzero q)))) := by
        dsimp [P2']
        have hxts : xt s = x s := hs_cnot x
        have hshift : bxor xt (cond (xor (xt s) (a1 s)) (bunit r) (bzero q)) =
                      bxor x (cond (a1 s) (bunit r) (bzero q)) := by
          rw [hxts]
          funext i; dsimp [xt, bxor]
          cases x s <;> cases a1 s <;> dsimp [cond] <;> by_cases hir : i = r <;>
            simp [hir, hb0, bunit_self, bunit_ne] <;> cases x r <;> rfl
        rw [hshift, hxts, Bool.xor_comm]
      dsimp [U2', phaseGate]
      change cond (beqBV yt (bxor xt a2')) (pm1 (P2' xt)) 0 =
             cond (beqBV y (bxor x (bxor a2 (cond (a1 s) (bunit r) (bzero q)))))
                  (pm1 (xor (xor (a1 r && x s) (a1 r && a1 s)) (P2 (bxor x (cond (a1 s) (bunit r) (bzero q)))))) 0
      rw [hbeq, hP2'_xt]
    calc matMulBV U1' (matMulBV HS (matMulBV U2' (matMulBV HS U1')))
        = matMulBV (matMulBV U1 CZ) (matMulBV HS (matMulBV U2' (matMulBV HS (matMulBV CZ (matMulBV D U1))))) := by
            rw [← hU1'_right, ← hU1'_left]
      _ = matMulBV U1 (matMulBV (matMulBV CZ HS) (matMulBV U2' (matMulBV (matMulBV HS CZ) (matMulBV D U1)))) := by
            simp only [matMulBV_assoc]
      _ = matMulBV U1 (matMulBV (matMulBV HS CN) (matMulBV U2' (matMulBV (matMulBV CN HS) (matMulBV D U1)))) := by
            rw [cz_hadamard_wire_all_q hne, hadamard_wire_cz_all_q hne]
      _ = matMulBV U1 (matMulBV HS (matMulBV (matMulBV CN (matMulBV U2' CN)) (matMulBV (matMulBV HS D) U1))) := by
            simp only [matMulBV_assoc]
      _ = matMulBV U1 (matMulBV HS (matMulBV (matMulBV U2 Q) (matMulBV (matMulBV Q HS) U1))) := by
            rw [hU2'_conj, hQ_H]
      _ = matMulBV U1 (matMulBV HS (matMulBV U2 (matMulBV (matMulBV (matMulBV Q Q) HS) U1))) := by
            simp only [matMulBV_assoc]
      _ = matMulBV U1 (matMulBV HS (matMulBV U2 (matMulBV HS U1))) := by
            rw [hQQ, matMulBV_id_left]

/-! ### 8. Anchorless 2-Gate Tied Menus M_2 and 2-Word M_3 Collapse (Theorem 5.4(i), All q) -/

/-- Anchorless 2-Gate Collapse for Menu M_2 = {U1 H_S U2, U1 H_S U2 H_S U1} (all q, all S, all degrees):
    If (U1', U2') and (U1, U2) share both U1 H_S U2 and U1 H_S U2 H_S U1,
    then (U1', U2') = (U1, U2) uniquely with zero residual sign ambiguity. -/
theorem m2_unique_all_q {q : Nat} (S a1 a1' a2 a2' : BV q) (P1 P1' P2 P2' : BV q → Bool)
    (h1 : matMulBV (phaseGate a1' P1') (matMulBV (hadamardSet S) (phaseGate a2' P2')) =
          matMulBV (phaseGate a1 P1) (matMulBV (hadamardSet S) (phaseGate a2 P2)))
    (h2 : matMulBV (phaseGate a1' P1')
            (matMulBV (hadamardSet S)
              (matMulBV (phaseGate a2' P2') (matMulBV (hadamardSet S) (phaseGate a1' P1')))) =
          matMulBV (phaseGate a1 P1)
            (matMulBV (hadamardSet S)
              (matMulBV (phaseGate a2 P2) (matMulBV (hadamardSet S) (phaseGate a1 P1))))) :
    (a1' = a1 ∧ ∀ x, P1' x = P1 x) ∧ (a2' = a2 ∧ ∀ x, P2' x = P2 x) := by
  let U1 := phaseGate a1 P1
  let U1' := phaseGate a1' P1'
  let U2 := phaseGate a2 P2
  let U2' := phaseGate a2' P2'
  let HS := hadamardSet S
  let W1 := matMulBV U1 (matMulBV HS U2)
  have hW1_eq : matMulBV U1' (matMulBV HS U2') = W1 := h1
  have h2' : matMulBV W1 (matMulBV HS U1') = matMulBV W1 (matMulBV HS U1) := by
    have hL : matMulBV U1' (matMulBV HS (matMulBV U2' (matMulBV HS U1'))) =
              matMulBV (matMulBV U1' (matMulBV HS U2')) (matMulBV HS U1') := by
      simp only [matMulBV_assoc]
    have hR : matMulBV U1 (matMulBV HS (matMulBV U2 (matMulBV HS U1))) =
              matMulBV W1 (matMulBV HS U1) := by
      dsimp [W1]; simp only [matMulBV_assoc]
    rw [hL, hR, hW1_eq] at h2; exact h2
  let L := matMulBV HS (transBV W1)
  have hLW1 : matMulBV L (matMulBV W1 HS) =
      smulMatBV ((2 : Int) ^ weightBV q S * (2 : Int) ^ weightBV q S) (idBV q) := by
    have hW1T : transBV W1 = matMulBV (transBV U2) (matMulBV HS (transBV U1)) := by
      dsimp [W1]; rw [transBV_mul, transBV_mul, hadamardSet_symm, matMulBV_assoc]
    have hWTW : matMulBV (transBV W1) W1 = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := by
      rw [hW1T]; dsimp [W1]
      calc matMulBV (matMulBV (transBV U2) (matMulBV HS (transBV U1))) (matMulBV U1 (matMulBV HS U2))
          = matMulBV (transBV U2) (matMulBV HS (matMulBV (matMulBV (transBV U1) U1) (matMulBV HS U2))) := by
              simp only [matMulBV_assoc]
        _ = matMulBV (transBV U2) (matMulBV (matMulBV HS HS) U2) := by
              rw [phaseGate_unitary_left, matMulBV_id_left]; simp only [matMulBV_assoc]
        _ = smulMatBV ((2 : Int) ^ weightBV q S) (matMulBV (transBV U2) U2) := by
              rw [hadamardSet_sq_all_q, matMulBV_smul_left, matMulBV_id_left, matMulBV_smul_right]
        _ = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := by rw [phaseGate_unitary_left]
    dsimp [L]
    calc matMulBV (matMulBV HS (transBV W1)) (matMulBV W1 HS)
        = matMulBV HS (matMulBV (matMulBV (transBV W1) W1) HS) := by simp only [matMulBV_assoc]
      _ = smulMatBV ((2 : Int) ^ weightBV q S) (matMulBV HS HS) := by
            rw [hWTW, matMulBV_smul_left, matMulBV_id_left, matMulBV_smul_right]
      _ = smulMatBV ((2 : Int) ^ weightBV q S * (2 : Int) ^ weightBV q S) (idBV q) := by
            rw [hadamardSet_sq_all_q]; funext y x; dsimp [smulMatBV]; rw [Int.mul_assoc]
  have h1c := congrArg (matMulBV L) h2'
  rw [← matMulBV_assoc L W1, ← matMulBV_assoc (matMulBV L W1) HS,
      ← matMulBV_assoc L W1, ← matMulBV_assoc (matMulBV L W1) HS] at h1c
  have hLW1' : matMulBV (matMulBV L W1) HS =
      smulMatBV ((2 : Int) ^ weightBV q S * (2 : Int) ^ weightBV q S) (idBV q) := by
    rw [matMulBV_assoc L W1 HS]; exact hLW1
  rw [hLW1', matMulBV_smul_left, matMulBV_smul_left, matMulBV_id_left, matMulBV_id_left] at h1c
  have hne : (2 : Int) ^ weightBV q S * (2 : Int) ^ weightBV q S ≠ 0 :=
    Int.mul_ne_zero (pow2_ne_zero _) (pow2_ne_zero _)
  have hU1_eq : U1' = U1 := smulMatBV_inj hne h1c
  have hU1_pair : a1' = a1 ∧ ∀ x, P1' x = P1 x := phaseGate_inj hU1_eq
  have hU2_eq : U2' = U2 := by
    change matMulBV U1' (matMulBV HS U2') = matMulBV U1 (matMulBV HS U2) at h1
    rw [hU1_eq] at h1
    have hL2 := congrArg (matMulBV (matMulBV HS (transBV U1))) h1
    have hStep : matMulBV (matMulBV HS (transBV U1)) (matMulBV U1 HS) =
        smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := by
      calc matMulBV (matMulBV HS (transBV U1)) (matMulBV U1 HS)
          = matMulBV HS (matMulBV (matMulBV (transBV U1) U1) HS) := by simp only [matMulBV_assoc]
        _ = matMulBV HS HS := by rw [phaseGate_unitary_left, matMulBV_id_left]
        _ = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := hadamardSet_sq_all_q q S
    rw [← matMulBV_assoc _ U1, ← matMulBV_assoc _ HS,
        ← matMulBV_assoc _ U1, ← matMulBV_assoc _ HS] at hL2
    have hStep' : matMulBV (matMulBV (matMulBV HS (transBV U1)) U1) HS =
        smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := by
      rw [matMulBV_assoc (matMulBV HS (transBV U1)) U1 HS]; exact hStep
    rw [hStep', matMulBV_smul_left, matMulBV_smul_left, matMulBV_id_left, matMulBV_id_left] at hL2
    exact smulMatBV_inj (pow2_ne_zero _) hL2
  exact ⟨hU1_pair, phaseGate_inj hU2_eq⟩

/-- Anchorless 2-Gate Collapse for 2-Word Menu M_3 = {U1 U2, U1 H_S U1 U2} (all q, all S, all degrees):
    If (U1', U2') and (U1, U2) share U1 U2 and U1 H_S U1 U2 (without requiring U1 H_S U2),
    then (U1', U2') = (U1, U2) uniquely with zero residual sign ambiguity. -/
theorem m3_two_word_unique_all_q {q : Nat} (S a1 a1' a2 a2' : BV q) (P1 P1' P2 P2' : BV q → Bool)
    (hpure : matMulBV (phaseGate a1' P1') (phaseGate a2' P2') =
             matMulBV (phaseGate a1 P1) (phaseGate a2 P2))
    (hshift : matMulBV (phaseGate a1' P1')
                (matMulBV (hadamardSet S) (matMulBV (phaseGate a1' P1') (phaseGate a2' P2'))) =
              matMulBV (phaseGate a1 P1)
                (matMulBV (hadamardSet S) (matMulBV (phaseGate a1 P1) (phaseGate a2 P2)))) :
    (a1' = a1 ∧ ∀ x, P1' x = P1 x) ∧ (a2' = a2 ∧ ∀ x, P2' x = P2 x) := by
  let U1 := phaseGate a1 P1
  let U1' := phaseGate a1' P1'
  let U2 := phaseGate a2 P2
  let U2' := phaseGate a2' P2'
  let HS := hadamardSet S
  let W2 := matMulBV U1 U2
  have hW2T : matMulBV W2 (transBV W2) = idBV q := by
    dsimp [W2]; rw [transBV_mul]
    calc matMulBV (matMulBV U1 U2) (matMulBV (transBV U2) (transBV U1))
        = matMulBV U1 (matMulBV (matMulBV U2 (transBV U2)) (transBV U1)) := by simp only [matMulBV_assoc]
      _ = matMulBV U1 (transBV U1) := by rw [phaseGate_unitary_right, matMulBV_id_left]
      _ = idBV q := phaseGate_unitary_right a1 P1
  change matMulBV U1' (matMulBV HS (matMulBV U1' U2')) = matMulBV U1 (matMulBV HS W2) at hshift
  rw [hpure] at hshift
  have hR := congrArg (fun M => matMulBV M (matMulBV (transBV W2) HS)) hshift
  have hCancel : matMulBV (matMulBV HS W2) (matMulBV (transBV W2) HS) =
      smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := by
    calc matMulBV (matMulBV HS W2) (matMulBV (transBV W2) HS)
        = matMulBV HS (matMulBV (matMulBV W2 (transBV W2)) HS) := by simp only [matMulBV_assoc]
      _ = matMulBV HS HS := by rw [hW2T, matMulBV_id_left]
      _ = smulMatBV ((2 : Int) ^ weightBV q S) (idBV q) := hadamardSet_sq_all_q q S
  rw [matMulBV_assoc U1' (matMulBV HS W2), matMulBV_assoc U1 (matMulBV HS W2),
      hCancel, matMulBV_smul_right, matMulBV_smul_right, matMulBV_id_right, matMulBV_id_right] at hR
  have hU1_eq : U1' = U1 := smulMatBV_inj (pow2_ne_zero _) hR
  have hU2_eq : U2' = U2 := by
    change matMulBV U1' U2' = matMulBV U1 U2 at hpure
    rw [hU1_eq] at hpure
    have hL := congrArg (matMulBV (transBV U1)) hpure
    rw [← matMulBV_assoc, ← matMulBV_assoc, phaseGate_unitary_left, matMulBV_id_left, matMulBV_id_left] at hL
    exact hL
  exact ⟨phaseGate_inj hU1_eq, phaseGate_inj hU2_eq⟩

end MultiSeam.Collapse
