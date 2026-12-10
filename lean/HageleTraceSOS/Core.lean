/-
  HageleTraceSOS/Core.lean
  Standalone Init-only Lean 4.36.0 formalization of:
    1. Exact Gaussian-integer arithmetic CInt = Z[i] and constructive finite sums.
    2. Weighted Matrix-Trace Sum-of-Squares Theorem for arbitrary dimension d : Nat
       and arbitrary indefinite Hermitian matrices B = B^* (weighted_trace_sos_nonneg).
    3. Dihedral D_4 invariance of 4-cycle Hermitian traces (trace4_d4Sum_re).
    4. Sound canonical normalizer for 4-variable integer polynomials Poly4 (eval_eq_of_canon_eq).
    5. Master certification theorem (master_trace4_ineq_from_sos).
  Zero Mathlib, zero sorry, zero Classical.choice, zero Lean.ofReduceBool.
-/

namespace HageleTraceSOS

-- ============================================================================
-- 1. Exact Gaussian integers CInt = Z[i]
-- ============================================================================
structure CInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace CInt

def zero : CInt := ⟨0, 0⟩
def one : CInt := ⟨1, 0⟩
def ofInt (x : Int) : CInt := ⟨x, 0⟩
def conj (z : CInt) : CInt := ⟨z.re, -z.im⟩
def add (z w : CInt) : CInt := ⟨z.re + w.re, z.im + w.im⟩
def mul (z w : CInt) : CInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def normSq (z : CInt) : Int := z.re * z.re + z.im * z.im

instance : Zero CInt := ⟨zero⟩
instance : One CInt := ⟨one⟩
instance : Add CInt := ⟨add⟩
instance : Mul CInt := ⟨mul⟩

@[simp] theorem zero_re : (0 : CInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : CInt).im = 0 := rfl
@[simp] theorem ofInt_re (x : Int) : (ofInt x).re = x := rfl
@[simp] theorem ofInt_im (x : Int) : (ofInt x).im = 0 := rfl
@[simp] theorem conj_re (z : CInt) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : CInt) : (conj z).im = -z.im := rfl
@[simp] theorem add_re (z w : CInt) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : CInt) : (z + w).im = z.im + w.im := rfl
@[simp] theorem mul_re (z w : CInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : CInt) : (z * w).im = z.re * w.im + z.im * w.re := rfl

theorem ext {z w : CInt} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; subst hre; subst him; rfl

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := (Int.neg_mul_neg x x).symm
    rw [heq]
    exact Int.mul_nonneg h' h'

theorem normSq_nonneg (z : CInt) : 0 ≤ z.normSq := by
  unfold normSq
  have h1 : 0 ≤ z.re * z.re := int_sq_nonneg z.re
  have h2 : 0 ≤ z.im * z.im := int_sq_nonneg z.im
  omega

theorem mul_conj_re (z : CInt) : (z * conj z).re = z.normSq := by
  simp only [mul_re, conj_re, conj_im, normSq]
  have h : z.im * -z.im = -(z.im * z.im) := Int.mul_neg z.im z.im
  omega

theorem conj_zero : conj 0 = 0 := by apply ext <;> simp
theorem conj_ofInt (x : Int) : conj (ofInt x) = ofInt x := by apply ext <;> simp
theorem conj_conj (z : CInt) : conj (conj z) = z := by apply ext <;> simp

theorem conj_add (z w : CInt) : conj (z + w) = conj z + conj w := by
  apply ext <;> simp; omega

theorem conj_mul (z w : CInt) : conj (z * w) = conj z * conj w := by
  apply ext
  · simp [Int.neg_mul, Int.mul_neg]
  · simp [Int.neg_mul, Int.mul_neg]; omega

theorem add_zero (z : CInt) : z + 0 = z := by apply ext <;> simp
theorem zero_add (z : CInt) : 0 + z = z := by apply ext <;> simp
theorem add_comm (z w : CInt) : z + w = w + z := by apply ext <;> simp <;> omega
theorem add_assoc (a b c : CInt) : (a + b) + c = a + (b + c) := by
  apply ext <;> simp <;> omega

theorem mul_zero (z : CInt) : z * 0 = 0 := by apply ext <;> simp
theorem zero_mul (z : CInt) : 0 * z = 0 := by apply ext <;> simp

theorem mul_comm (z w : CInt) : z * w = w * z := by
  apply ext
  · simp [Int.mul_comm]
  · simp [Int.mul_comm, Int.add_comm]

theorem mul_assoc (a b c : CInt) : (a * b) * c = a * (b * c) := by
  apply ext
  · simp only [mul_re, mul_im]
    have h1 := Int.sub_mul (a.re * b.re) (a.im * b.im) c.re
    have h2 := Int.add_mul (a.re * b.im) (a.im * b.re) c.im
    have h3 := Int.mul_sub a.re (b.re * c.re) (b.im * c.im)
    have h4 := Int.mul_add a.im (b.re * c.im) (b.im * c.re)
    have ha : a.re * b.re * c.re = a.re * (b.re * c.re) := Int.mul_assoc _ _ _
    have hb : a.im * b.im * c.re = a.im * (b.im * c.re) := Int.mul_assoc _ _ _
    have hc : a.re * b.im * c.im = a.re * (b.im * c.im) := Int.mul_assoc _ _ _
    have hd : a.im * b.re * c.im = a.im * (b.re * c.im) := Int.mul_assoc _ _ _
    omega
  · simp only [mul_re, mul_im]
    have h1 := Int.sub_mul (a.re * b.re) (a.im * b.im) c.im
    have h2 := Int.add_mul (a.re * b.im) (a.im * b.re) c.re
    have h3 := Int.mul_add a.re (b.re * c.im) (b.im * c.re)
    have h4 := Int.mul_sub a.im (b.re * c.re) (b.im * c.im)
    have ha : a.re * b.re * c.im = a.re * (b.re * c.im) := Int.mul_assoc _ _ _
    have hb : a.im * b.im * c.im = a.im * (b.im * c.im) := Int.mul_assoc _ _ _
    have hc : a.re * b.im * c.re = a.re * (b.im * c.re) := Int.mul_assoc _ _ _
    have hd : a.im * b.re * c.re = a.im * (b.re * c.re) := Int.mul_assoc _ _ _
    omega

theorem left_distrib (a b c : CInt) : a * (b + c) = a * b + a * c := by
  apply ext
  · simp only [mul_re, add_re, add_im]
    have h1 := Int.mul_add a.re b.re c.re
    have h2 := Int.mul_add a.im b.im c.im
    omega
  · simp only [mul_im, add_re, add_im]
    have h1 := Int.mul_add a.re b.im c.im
    have h2 := Int.mul_add a.im b.re c.re
    omega

theorem right_distrib (a b c : CInt) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem ofInt_mul (x y : Int) : ofInt (x * y) = ofInt x * ofInt y := by
  apply ext <;> simp

theorem ofInt_add (x y : Int) : ofInt (x + y) = ofInt x + ofInt y := by
  apply ext <;> simp

theorem ofInt_mul_re (x : Int) (z : CInt) : (ofInt x * z).re = x * z.re := by
  simp

end CInt

-- ============================================================================
-- 2. Constructive Finite Sums over Lists
-- ============================================================================
def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + sumListInt xs f

def sumListC {α : Type} (l : List α) (f : α → CInt) : CInt :=
  match l with
  | [] => 0
  | x :: xs => f x + sumListC xs f

theorem sumListInt_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x, f x = g x) :
    sumListInt l f = sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, h x, ih]

theorem sumListC_congr {α : Type} (l : List α) (f g : α → CInt) (h : ∀ x, f x = g x) :
    sumListC l f = sumListC l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListC, h x, ih]

theorem sumListInt_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x, 0 ≤ f x) :
    0 ≤ sumListInt l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumListInt]
    have hx := h x
    omega

theorem sumListC_add {α : Type} (l : List α) (f g : α → CInt) :
    sumListC l (fun x => f x + g x) = sumListC l f + sumListC l g := by
  induction l with
  | nil => simp [sumListC, CInt.add_zero]
  | cons x xs ih =>
    simp only [sumListC, ih]
    apply CInt.ext <;> simp <;> omega

theorem sumListC_re {α : Type} (l : List α) (f : α → CInt) :
    (sumListC l f).re = sumListInt l (fun x => (f x).re) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [sumListC, sumListInt, CInt.add_re, ih]

theorem sumListC_conj {α : Type} (l : List α) (f : α → CInt) :
    CInt.conj (sumListC l f) = sumListC l (fun x => CInt.conj (f x)) := by
  induction l with
  | nil => exact CInt.conj_zero
  | cons x xs ih => simp only [sumListC, CInt.conj_add, ih]

theorem sumListC_mul_left {α : Type} (l : List α) (c : CInt) (f : α → CInt) :
    c * sumListC l f = sumListC l (fun x => c * f x) := by
  induction l with
  | nil => exact CInt.mul_zero c
  | cons x xs ih => simp only [sumListC, CInt.left_distrib, ih]

theorem sumListC_mul_right {α : Type} (l : List α) (f : α → CInt) (c : CInt) :
    sumListC l f * c = sumListC l (fun x => f x * c) := by
  induction l with
  | nil => exact CInt.zero_mul c
  | cons x xs ih => simp only [sumListC, CInt.right_distrib, ih]

theorem sumListC_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → CInt) :
    sumListC la (fun a => sumListC lb (fun b => f a b)) =
    sumListC lb (fun b => sumListC la (fun a => f a b)) := by
  induction la with
  | nil =>
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [sumListC, CInt.zero_add]; exact ihb
  | cons a as iha =>
    simp only [sumListC]
    rw [iha, ← sumListC_add]

def sumFinC (d : Nat) (f : Fin d → CInt) : CInt := sumListC (List.finRange d) f

-- ============================================================================
-- 3. Hermitian 4-Cycle Trace, Weighted Trace-SOS, and D_4 Invariance
-- ============================================================================
def IsHermitian {d : Nat} (B : Fin d → Fin d → CInt) : Prop :=
  ∀ i j : Fin d, B j i = CInt.conj (B i j)

def trace4 (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt)
    (P : Int → Int → Int → Int → Int) : CInt :=
  sumFinC d fun i =>
    sumFinC d fun j =>
      sumFinC d fun k =>
        sumFinC d fun l =>
          B i j * B j k * B k l * B l i * CInt.ofInt (P (a i) (a j) (a k) (a l))

theorem trace4_congr (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt)
    (P Q : Int → Int → Int → Int → Int) (h : ∀ x y z w, P x y z w = Q x y z w) :
    trace4 d a B P = trace4 d a B Q := by
  unfold trace4 sumFinC
  apply sumListC_congr; intro i
  apply sumListC_congr; intro j
  apply sumListC_congr; intro k
  apply sumListC_congr; intro l
  rw [h]

theorem trace4_add (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt)
    (P Q : Int → Int → Int → Int → Int) :
    trace4 d a B (fun x y z w => P x y z w + Q x y z w) = trace4 d a B P + trace4 d a B Q := by
  unfold trace4 sumFinC
  have hstep : ∀ i j k l : Fin d,
      B i j * B j k * B k l * B l i * CInt.ofInt (P (a i) (a j) (a k) (a l) + Q (a i) (a j) (a k) (a l)) =
      B i j * B j k * B k l * B l i * CInt.ofInt (P (a i) (a j) (a k) (a l)) +
      B i j * B j k * B k l * B l i * CInt.ofInt (Q (a i) (a j) (a k) (a l)) := by
    intro i j k l; rw [CInt.ofInt_add, CInt.left_distrib]
  simp only [hstep, sumListC_add]

theorem trace4_scale (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt)
    (c : Int) (P : Int → Int → Int → Int → Int) :
    trace4 d a B (fun x y z w => c * P x y z w) = CInt.ofInt c * trace4 d a B P := by
  unfold trace4 sumFinC
  rw [sumListC_mul_left]
  apply sumListC_congr; intro i
  rw [sumListC_mul_left]
  apply sumListC_congr; intro j
  rw [sumListC_mul_left]
  apply sumListC_congr; intro k
  rw [sumListC_mul_left]
  apply sumListC_congr; intro l
  rw [CInt.ofInt_mul]
  let X := B i j * B j k * B k l * B l i
  change X * (CInt.ofInt c * CInt.ofInt (P (a i) (a j) (a k) (a l))) =
         CInt.ofInt c * (X * CInt.ofInt (P (a i) (a j) (a k) (a l)))
  rw [← CInt.mul_assoc X, CInt.mul_comm X (CInt.ofInt c), CInt.mul_assoc]

theorem pow_int_nonneg (x : Int) (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (pow_int_nonneg x hx n) hx

theorem weighted_trace_sos_nonneg (d : Nat) (a : Fin d → Int) (ha : ∀ i, 0 ≤ a i)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B)
    (r s : Nat) (C : Int) (hC : 0 ≤ C) (F : Int → Int → Int → Int) :
    0 ≤ (trace4 d a B (fun x y z w => C * (x ^ r * z ^ s * (F x y z * F x w z)))).re := by
  unfold trace4 sumFinC
  have h_reord :
      sumListC (List.finRange d) (fun i =>
        sumListC (List.finRange d) (fun j =>
          sumListC (List.finRange d) (fun k =>
            sumListC (List.finRange d) (fun l =>
              B i j * B j k * B k l * B l i *
                CInt.ofInt (C * (a i ^ r * a k ^ s * (F (a i) (a j) (a k) * F (a i) (a l) (a k)))))))) =
      sumListC (List.finRange d) (fun i =>
        sumListC (List.finRange d) (fun k =>
          CInt.ofInt (C * (a i ^ r * a k ^ s)) *
            ((sumListC (List.finRange d) (fun j => B i j * B j k * CInt.ofInt (F (a i) (a j) (a k)))) *
             CInt.conj (sumListC (List.finRange d) (fun l => B i l * B l k * CInt.ofInt (F (a i) (a l) (a k))))))) := by
    apply sumListC_congr; intro i
    rw [sumListC_swap]
    apply sumListC_congr; intro k
    rw [sumListC_conj, sumListC_mul_right, sumListC_mul_left]
    apply sumListC_congr; intro j
    rw [sumListC_mul_left, sumListC_mul_left]
    apply sumListC_congr; intro l
    have hconj : CInt.conj (B i l * B l k * CInt.ofInt (F (a i) (a l) (a k))) =
        B k l * B l i * CInt.ofInt (F (a i) (a l) (a k)) := by
      rw [CInt.conj_mul, CInt.conj_mul, CInt.conj_ofInt, hB i l, hB l k, CInt.mul_comm (B i l).conj (B l k).conj]
    rw [hconj]
    simp only [CInt.ofInt_mul]
    let p1 := B i j * B j k; let p2 := B k l * B l i
    let q := CInt.ofInt C * (CInt.ofInt (a i ^ r) * CInt.ofInt (a k ^ s))
    let f1 := CInt.ofInt (F (a i) (a j) (a k)); let f2 := CInt.ofInt (F (a i) (a l) (a k))
    have hprod : p1 * p2 * (q * (f1 * f2)) = q * (p1 * f1 * (p2 * f2)) := by
      have h1 : p1 * f1 * (p2 * f2) = (p1 * p2) * (f1 * f2) := by
        rw [← CInt.mul_assoc (p1 * f1) p2 f2, CInt.mul_assoc p1 f1 p2, CInt.mul_comm f1 p2,
            ← CInt.mul_assoc p1 p2 f1, CInt.mul_assoc (p1 * p2) f1 f2]
      rw [h1, ← CInt.mul_assoc (p1 * p2) q (f1 * f2), CInt.mul_comm (p1 * p2) q,
          CInt.mul_assoc q (p1 * p2) (f1 * f2)]
    have hBprod : B i j * B j k * B k l * B l i = p1 * p2 := by
      dsimp only [p1, p2]; rw [CInt.mul_assoc (B i j * B j k)]
    rw [hBprod, ← CInt.mul_assoc (CInt.ofInt C) (CInt.ofInt (a i ^ r) * CInt.ofInt (a k ^ s)) (f1 * f2)]
    exact hprod
  rw [h_reord, sumListC_re]
  apply sumListInt_nonneg; intro i
  rw [sumListC_re]
  apply sumListInt_nonneg; intro k
  rw [CInt.ofInt_mul_re, CInt.mul_conj_re]
  have h1 : 0 ≤ a i ^ r := pow_int_nonneg (a i) (ha i) r
  have h2 : 0 ≤ a k ^ s := pow_int_nonneg (a k) (ha k) s
  have h3 : 0 ≤ C * (a i ^ r * a k ^ s) := Int.mul_nonneg hC (Int.mul_nonneg h1 h2)
  exact Int.mul_nonneg h3 (CInt.normSq_nonneg _)

def d4Sum (P : Int → Int → Int → Int → Int) (x y z w : Int) : Int :=
  P x y z w + P y z w x + P z w x y + P w x y z +
  P x w z y + P w z y x + P z y x w + P y x w z

theorem trace4_rot1 (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt)
    (P : Int → Int → Int → Int → Int) :
    trace4 d a B (fun x y z w => P y z w x) = trace4 d a B P := by
  unfold trace4 sumFinC
  rw [sumListC_swap]
  apply sumListC_congr; intro j
  rw [sumListC_swap]
  apply sumListC_congr; intro k
  rw [sumListC_swap]
  apply sumListC_congr; intro l
  apply sumListC_congr; intro i
  rw [CInt.mul_comm (B i j * B j k * B k l * B l i), CInt.mul_comm (B j k * B k l * B l i * B i j)]
  congr 1
  simp only [CInt.mul_assoc]
  rw [CInt.mul_comm (B i j) (B j k * (B k l * B l i))]
  simp only [CInt.mul_assoc]

theorem trace4_rev_re (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt) (hB : IsHermitian B)
    (P : Int → Int → Int → Int → Int) :
    (trace4 d a B (fun x y z w => P x w z y)).re = (trace4 d a B P).re := by
  have hconj : CInt.conj (trace4 d a B P) = trace4 d a B (fun x y z w => P x w z y) := by
    unfold trace4 sumFinC
    rw [sumListC_conj]
    apply sumListC_congr; intro i
    rw [sumListC_conj]
    have h1 : sumListC (List.finRange d) (fun j => CInt.conj (sumListC (List.finRange d) (fun k =>
        sumListC (List.finRange d) (fun l => B i j * B j k * B k l * B l i * CInt.ofInt (P (a i) (a j) (a k) (a l)))))) =
        sumListC (List.finRange d) (fun j => sumListC (List.finRange d) (fun k =>
        sumListC (List.finRange d) (fun l => B i l * B l k * B k j * B j i * CInt.ofInt (P (a i) (a j) (a k) (a l))))) := by
      apply sumListC_congr; intro j
      rw [sumListC_conj]
      apply sumListC_congr; intro k
      rw [sumListC_conj]
      apply sumListC_congr; intro l
      rw [CInt.conj_mul, CInt.conj_mul, CInt.conj_mul, CInt.conj_mul, CInt.conj_ofInt]
      rw [hB i j, hB j k, hB k l, hB l i]
      congr 1
      let b1 := (B i j).conj; let b2 := (B j k).conj; let b3 := (B k l).conj; let b4 := (B l i).conj
      change b1 * b2 * b3 * b4 = b4 * b3 * b2 * b1
      rw [CInt.mul_comm (b1 * b2 * b3) b4, CInt.mul_comm (b1 * b2) b3, CInt.mul_comm b1 b2]
      simp only [CInt.mul_assoc]
    rw [h1]
    rw [sumListC_swap]
    have h2 : sumListC (List.finRange d) (fun k => sumListC (List.finRange d) (fun j =>
        sumListC (List.finRange d) (fun l => B i l * B l k * B k j * B j i * CInt.ofInt (P (a i) (a j) (a k) (a l))))) =
        sumListC (List.finRange d) (fun k => sumListC (List.finRange d) (fun l =>
        sumListC (List.finRange d) (fun j => B i l * B l k * B k j * B j i * CInt.ofInt (P (a i) (a j) (a k) (a l))))) := by
      apply sumListC_congr; intro k; exact sumListC_swap _ _ _
    rw [h2, sumListC_swap]
  rw [← hconj, CInt.conj_re]

theorem trace4_d4Sum_re (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt) (hB : IsHermitian B)
    (P : Int → Int → Int → Int → Int) :
    (trace4 d a B (d4Sum P)).re = 8 * (trace4 d a B P).re := by
  unfold d4Sum
  simp only [trace4_add, CInt.add_re]
  have hr1 : trace4 d a B (fun x y z w => P y z w x) = trace4 d a B P := trace4_rot1 d a B P
  have hr2 : trace4 d a B (fun x y z w => P z w x y) = trace4 d a B P := by
    have h := trace4_rot1 d a B (fun x y z w => P y z w x)
    exact h.trans hr1
  have hr3 : trace4 d a B (fun x y z w => P w x y z) = trace4 d a B P := by
    have h := trace4_rot1 d a B (fun x y z w => P z w x y)
    exact h.trans hr2
  have hv0 : (trace4 d a B (fun x y z w => P x w z y)).re = (trace4 d a B P).re :=
    trace4_rev_re d a B hB P
  have hv3 : (trace4 d a B (fun x y z w => P y x w z)).re = (trace4 d a B P).re := by
    have h := trace4_rot1 d a B (fun x y z w => P x w z y)
    rw [congrArg CInt.re h, hv0]
  have hv2 : (trace4 d a B (fun x y z w => P z y x w)).re = (trace4 d a B P).re := by
    have h := trace4_rot1 d a B (fun x y z w => P y x w z)
    rw [congrArg CInt.re h, hv3]
  have hv1 : (trace4 d a B (fun x y z w => P w z y x)).re = (trace4 d a B P).re := by
    have h := trace4_rot1 d a B (fun x y z w => P z y x w)
    rw [congrArg CInt.re h, hv2]
  rw [hr1, hr2, hr3, hv0, hv1, hv2, hv3]
  omega

-- ============================================================================
-- 4. Sound Canonical Normalizer for 4-Variable Integer Polynomials Poly4
-- ============================================================================
abbrev Mon4 := Nat × Nat × Nat × Nat
abbrev Poly4 := List (Mon4 × Int)

def evalMon4 (m : Mon4) (x y z w : Int) : Int :=
  x ^ m.1 * y ^ m.2.1 * z ^ m.2.2.1 * w ^ m.2.2.2

def evalPoly4 (p : Poly4) (x y z w : Int) : Int :=
  match p with
  | [] => 0
  | (m, c) :: rest => c * evalMon4 m x y z w + evalPoly4 rest x y z w

def mon4Eq (a b : Mon4) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2

theorem mon4Eq_iff (a b : Mon4) : mon4Eq a b = true ↔ a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  simp [mon4Eq, Bool.and_eq_true, Nat.beq_eq, and_assoc]

def mon4Lt (a b : Mon4) : Bool :=
  if Nat.beq a.1 b.1 then
    if Nat.beq a.2.1 b.2.1 then
      if Nat.beq a.2.2.1 b.2.2.1 then Nat.blt a.2.2.2 b.2.2.2
      else Nat.blt a.2.2.1 b.2.2.1
    else Nat.blt a.2.1 b.2.1
  else Nat.blt a.1 b.1

theorem evalPoly4_append (p q : Poly4) (x y z w : Int) :
    evalPoly4 (p ++ q) x y z w = evalPoly4 p x y z w + evalPoly4 q x y z w := by
  induction p with
  | nil => simp [evalPoly4]
  | cons hd tl ih =>
    cases hd with
    | mk m c => simp only [List.cons_append, evalPoly4, ih]; omega

def mergeSortedAux : Nat → Poly4 → Poly4 → Poly4
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, (m1, c1) :: r1, (m2, c2) :: r2 =>
    if mon4Eq m1 m2 then
      let s := c1 + c2
      if s == 0 then mergeSortedAux n r1 r2 else (m1, s) :: mergeSortedAux n r1 r2
    else if mon4Lt m1 m2 then
      (m1, c1) :: mergeSortedAux n r1 ((m2, c2) :: r2)
    else
      (m2, c2) :: mergeSortedAux n ((m1, c1) :: r1) r2

theorem evalPoly4_mergeSortedAux (n : Nat) (p q : Poly4) (x y z w : Int) :
    evalPoly4 (mergeSortedAux n p q) x y z w = evalPoly4 p x y z w + evalPoly4 q x y z w := by
  induction n generalizing p q with
  | zero => exact evalPoly4_append p q x y z w
  | succ n ih =>
    cases p with
    | nil => simp [mergeSortedAux, evalPoly4]
    | cons hd1 r1 =>
      cases hd1 with
      | mk m1 c1 =>
        cases q with
        | nil => simp [mergeSortedAux, evalPoly4]
        | cons hd2 r2 =>
          cases hd2 with
          | mk m2 c2 =>
            unfold mergeSortedAux
            cases hmeq : mon4Eq m1 m2
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases mon4Lt m1 m2
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPoly4, ih]; omega
              · simp only [↓reduceIte, evalPoly4, ih]; omega
            · have hm : m1 = m2 := (mon4Eq_iff m1 m2).mp hmeq
              subst hm
              simp only [↓reduceIte]
              by_cases hs : c1 + c2 = 0
              · have hsb : (c1 + c2 == 0) = true := beq_iff_eq.mpr hs
                simp only [hsb, ↓reduceIte, evalPoly4, ih]
                have hd := Int.add_mul c1 c2 (evalMon4 m1 x y z w)
                rw [hs, Int.zero_mul] at hd
                omega
              · have hsb : (c1 + c2 == 0) = false := beq_false_of_ne hs
                simp only [hsb, Bool.false_eq_true, ↓reduceIte, evalPoly4, ih]
                have hd := Int.add_mul c1 c2 (evalMon4 m1 x y z w)
                omega

def mergePoly4 (p q : Poly4) : Poly4 :=
  mergeSortedAux (p.length + q.length) p q

theorem evalPoly4_merge (p q : Poly4) (x y z w : Int) :
    evalPoly4 (mergePoly4 p q) x y z w = evalPoly4 p x y z w + evalPoly4 q x y z w :=
  evalPoly4_mergeSortedAux (p.length + q.length) p q x y z w

def evalPoly4List (ps : List Poly4) (x y z w : Int) : Int :=
  match ps with
  | [] => 0
  | p :: rest => evalPoly4 p x y z w + evalPoly4List rest x y z w

def mergePairs : List Poly4 → List Poly4
  | [] => []
  | [p] => [p]
  | p :: q :: rest => mergePoly4 p q :: mergePairs rest

theorem evalPoly4List_mergePairs (ps : List Poly4) (x y z w : Int) :
    evalPoly4List (mergePairs ps) x y z w = evalPoly4List ps x y z w := by
  match ps with
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest =>
    simp only [mergePairs, evalPoly4List, evalPoly4_merge]
    have ih := evalPoly4List_mergePairs rest x y z w
    omega

def mergeAll : Nat → List Poly4 → Poly4
  | 0, ps => ps.foldr (fun p acc => p ++ acc) []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, ps => mergeAll n (mergePairs ps)

theorem evalPoly4_foldr_append (ps : List Poly4) (x y z w : Int) :
    evalPoly4 (ps.foldr (fun p acc => p ++ acc) []) x y z w = evalPoly4List ps x y z w := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp only [List.foldr_cons, evalPoly4_append, evalPoly4List, ih]

theorem evalPoly4_mergeAll (n : Nat) (ps : List Poly4) (x y z w : Int) :
    evalPoly4 (mergeAll n ps) x y z w = evalPoly4List ps x y z w := by
  induction n generalizing ps with
  | zero => exact evalPoly4_foldr_append ps x y z w
  | succ n ih =>
    match ps with
    | [] => rfl
    | [p] => simp [mergeAll, evalPoly4List]
    | p :: q :: rest =>
      simp only [mergeAll, ih, evalPoly4List_mergePairs]

def toSingletons : Poly4 → List Poly4
  | [] => []
  | (m, c) :: rest => (if c == 0 then [] else [(m, c)]) :: toSingletons rest

theorem evalPoly4List_toSingletons (p : Poly4) (x y z w : Int) :
    evalPoly4List (toSingletons p) x y z w = evalPoly4 p x y z w := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    cases hd with
    | mk m c =>
      simp only [toSingletons, evalPoly4List, evalPoly4, ih]
      by_cases hc : c = 0
      · subst hc; simp [evalPoly4]
      · have hcb : (c == 0) = false := beq_false_of_ne hc
        simp [hcb, evalPoly4]

def canon (p : Poly4) : Poly4 :=
  mergeAll p.length (toSingletons p)

theorem evalPoly4_canon (p : Poly4) (x y z w : Int) :
    evalPoly4 (canon p) x y z w = evalPoly4 p x y z w := by
  unfold canon
  rw [evalPoly4_mergeAll, evalPoly4List_toSingletons]

theorem eval_eq_of_canon_eq {p q : Poly4} (h : canon p = canon q) (x y z w : Int) :
    evalPoly4 p x y z w = evalPoly4 q x y z w := by
  rw [← evalPoly4_canon p, ← evalPoly4_canon q, h]

def pScale (c : Int) (p : Poly4) : Poly4 :=
  if c == 0 then [] else p.map (fun (m, a) => (m, c * a))

theorem evalPoly4_pScale (c : Int) (p : Poly4) (x y z w : Int) :
    evalPoly4 (pScale c p) x y z w = c * evalPoly4 p x y z w := by
  by_cases hc : c = 0
  · subst hc; simp [pScale, evalPoly4]
  · have hcb : (c == 0) = false := beq_false_of_ne hc
    unfold pScale; simp only [hcb, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [evalPoly4]
    | cons hd tl ih =>
      cases hd with
      | mk m a =>
        simp only [List.map_cons, evalPoly4, ih, Int.mul_add, Int.mul_assoc]

def pMulTerm (m1 : Mon4) (c1 : Int) (p : Poly4) : Poly4 :=
  match p with
  | [] => []
  | (m2, c2) :: rest =>
    ((m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1, m1.2.2.2 + m2.2.2.2), c1 * c2) ::
      pMulTerm m1 c1 rest

theorem pow_int_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem evalMon4_add (m1 m2 : Mon4) (x y z w : Int) :
    evalMon4 (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1, m1.2.2.2 + m2.2.2.2) x y z w =
    evalMon4 m1 x y z w * evalMon4 m2 x y z w := by
  unfold evalMon4
  simp only [pow_int_add]
  let x1 := x ^ m1.1; let x2 := x ^ m2.1
  let y1 := y ^ m1.2.1; let y2 := y ^ m2.2.1
  let z1 := z ^ m1.2.2.1; let z2 := z ^ m2.2.2.1
  let w1 := w ^ m1.2.2.2; let w2 := w ^ m2.2.2.2
  change x1 * x2 * (y1 * y2) * (z1 * z2) * (w1 * w2) = x1 * y1 * z1 * w1 * (x2 * y2 * z2 * w2)
  have s1 : x1 * x2 * (y1 * y2) = (x1 * y1) * (x2 * y2) := by
    rw [Int.mul_assoc x1 x2 (y1 * y2), ← Int.mul_assoc x2 y1 y2, Int.mul_comm x2 y1,
        Int.mul_assoc y1 x2 y2, ← Int.mul_assoc x1 y1 (x2 * y2)]
  rw [s1]
  have s2 : (x1 * y1) * (x2 * y2) * (z1 * z2) = (x1 * y1 * z1) * (x2 * y2 * z2) := by
    rw [Int.mul_assoc (x1 * y1) (x2 * y2) (z1 * z2), ← Int.mul_assoc (x2 * y2) z1 z2,
        Int.mul_comm (x2 * y2) z1, Int.mul_assoc z1 (x2 * y2) z2, ← Int.mul_assoc (x1 * y1) z1 _]
  rw [s2]
  rw [Int.mul_assoc (x1 * y1 * z1) (x2 * y2 * z2) (w1 * w2), ← Int.mul_assoc (x2 * y2 * z2) w1 w2,
      Int.mul_comm (x2 * y2 * z2) w1, Int.mul_assoc w1 (x2 * y2 * z2) w2, ← Int.mul_assoc (x1 * y1 * z1) w1 _]

theorem evalPoly4_pMulTerm (m1 : Mon4) (c1 : Int) (p : Poly4) (x y z w : Int) :
    evalPoly4 (pMulTerm m1 c1 p) x y z w = c1 * evalMon4 m1 x y z w * evalPoly4 p x y z w := by
  induction p with
  | nil => simp [pMulTerm, evalPoly4]
  | cons hd tl ih =>
    cases hd with
    | mk m2 c2 =>
      simp only [pMulTerm, evalPoly4, evalMon4_add, ih, Int.mul_add]
      congr 1
      rw [Int.mul_assoc c1 c2 _, ← Int.mul_assoc c2 (evalMon4 m1 x y z w) _,
          Int.mul_comm c2 (evalMon4 m1 x y z w), Int.mul_assoc (evalMon4 m1 x y z w) c2 _,
          ← Int.mul_assoc c1 (evalMon4 m1 x y z w) _]

def pMul (p q : Poly4) : Poly4 :=
  match p with
  | [] => []
  | (m, c) :: rest => mergePoly4 (canon (pMulTerm m c q)) (pMul rest q)

theorem evalPoly4_pMul (p q : Poly4) (x y z w : Int) :
    evalPoly4 (pMul p q) x y z w = evalPoly4 p x y z w * evalPoly4 q x y z w := by
  induction p with
  | nil => simp [pMul, evalPoly4]
  | cons hd tl ih =>
    cases hd with
    | mk m c =>
      simp only [pMul, evalPoly4, evalPoly4_merge, evalPoly4_canon, evalPoly4_pMulTerm, ih, Int.add_mul]

abbrev Poly3 := List ((Nat × Nat × Nat) × Int)

def evalPoly3 (f : Poly3) (x y z : Int) : Int :=
  match f with
  | [] => 0
  | ((a, b, c), v) :: rest => v * (x ^ a * y ^ b * z ^ c) + evalPoly3 rest x y z

def liftY (f : Poly3) : Poly4 :=
  match f with
  | [] => []
  | ((a, b, c), v) :: rest => ((a, b, c, 0), v) :: liftY rest

def liftW (f : Poly3) : Poly4 :=
  match f with
  | [] => []
  | ((a, b, c), v) :: rest => ((a, 0, c, b), v) :: liftW rest

theorem evalPoly4_liftY (f : Poly3) (x y z w : Int) :
    evalPoly4 (liftY f) x y z w = evalPoly3 f x y z := by
  induction f with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk mon v =>
      cases mon with
      | mk a bc =>
        cases bc with
        | mk b c =>
          simp only [liftY, evalPoly4, evalPoly3, evalMon4, Int.pow_zero, Int.mul_one, ih]

theorem evalPoly4_liftW (f : Poly3) (x y z w : Int) :
    evalPoly4 (liftW f) x y z w = evalPoly3 f x w z := by
  induction f with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk mon v =>
      cases mon with
      | mk a bc =>
        cases bc with
        | mk b c =>
          simp only [liftW, evalPoly4, evalPoly3, evalMon4, Int.pow_zero, Int.mul_one, ih]
          congr 1; congr 1
          rw [Int.mul_assoc (x ^ a), Int.mul_comm (z ^ c) (w ^ b), ← Int.mul_assoc (x ^ a)]

def permPoly4 (σ : Mon4 → Mon4) (p : Poly4) : Poly4 :=
  match p with
  | [] => []
  | (m, c) :: rest => (σ m, c) :: permPoly4 σ rest

def pD4Sum (p : Poly4) : Poly4 :=
  let s0 := canon p
  let s1 := canon (permPoly4 (fun (a,b,c,d) => (d,a,b,c)) p)
  let s2 := canon (permPoly4 (fun (a,b,c,d) => (c,d,a,b)) p)
  let s3 := canon (permPoly4 (fun (a,b,c,d) => (b,c,d,a)) p)
  let s4 := canon (permPoly4 (fun (a,b,c,d) => (a,d,c,b)) p)
  let s5 := canon (permPoly4 (fun (a,b,c,d) => (d,c,b,a)) p)
  let s6 := canon (permPoly4 (fun (a,b,c,d) => (c,b,a,d)) p)
  let s7 := canon (permPoly4 (fun (a,b,c,d) => (b,a,d,c)) p)
  mergePoly4 (mergePoly4 (mergePoly4 s0 s1) (mergePoly4 s2 s3))
             (mergePoly4 (mergePoly4 s4 s5) (mergePoly4 s6 s7))

theorem pD4Sum_eq_of_perms (p s0 s1 s2 s3 s4 s5 s6 s7 out : Poly4)
    (h0 : canon p = s0)
    (h1 : canon (permPoly4 (fun (a,b,c,d) => (d,a,b,c)) p) = s1)
    (h2 : canon (permPoly4 (fun (a,b,c,d) => (c,d,a,b)) p) = s2)
    (h3 : canon (permPoly4 (fun (a,b,c,d) => (b,c,d,a)) p) = s3)
    (h4 : canon (permPoly4 (fun (a,b,c,d) => (a,d,c,b)) p) = s4)
    (h5 : canon (permPoly4 (fun (a,b,c,d) => (d,c,b,a)) p) = s5)
    (h6 : canon (permPoly4 (fun (a,b,c,d) => (c,b,a,d)) p) = s6)
    (h7 : canon (permPoly4 (fun (a,b,c,d) => (b,a,d,c)) p) = s7)
    (hm : mergePoly4 (mergePoly4 (mergePoly4 s0 s1) (mergePoly4 s2 s3))
                     (mergePoly4 (mergePoly4 s4 s5) (mergePoly4 s6 s7)) = out) :
    pD4Sum p = out := by
  unfold pD4Sum
  rw [h0, h1, h2, h3, h4, h5, h6, h7, hm]

theorem evalPoly4_perm (σ : Mon4 → Mon4) (p : Poly4) (x y z w x' y' z' w' : Int)
    (h : ∀ m, evalMon4 (σ m) x y z w = evalMon4 m x' y' z' w') :
    evalPoly4 (permPoly4 σ p) x y z w = evalPoly4 p x' y' z' w' := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk m c => simp only [permPoly4, evalPoly4, h m, ih]

theorem evalPoly4_pD4Sum (p : Poly4) (x y z w : Int) :
    evalPoly4 (pD4Sum p) x y z w = d4Sum (evalPoly4 p) x y z w := by
  unfold pD4Sum d4Sum
  simp only [evalPoly4_merge, evalPoly4_canon]
  have h1 : evalPoly4 (permPoly4 (fun (a,b,c,d) => (d,a,b,c)) p) x y z w = evalPoly4 p y z w x := by
    apply evalPoly4_perm; intro ⟨a,b,c,d⟩; unfold evalMon4
    simp only [Int.mul_assoc]; rw [Int.mul_comm (x^d)]; simp only [Int.mul_assoc]
  have h2 : evalPoly4 (permPoly4 (fun (a,b,c,d) => (c,d,a,b)) p) x y z w = evalPoly4 p z w x y := by
    apply evalPoly4_perm; intro ⟨a,b,c,d⟩; unfold evalMon4
    let A := z^a; let B := w^b; let C := x^c; let D := y^d
    change C * D * A * B = A * B * C * D
    rw [Int.mul_assoc (C * D) A B, Int.mul_comm (C * D) (A * B), ← Int.mul_assoc (A * B) C D]
  have h3 : evalPoly4 (permPoly4 (fun (a,b,c,d) => (b,c,d,a)) p) x y z w = evalPoly4 p w x y z := by
    apply evalPoly4_perm; intro ⟨a,b,c,d⟩; unfold evalMon4
    let A := w^a; let B := x^b; let C := y^c; let D := z^d
    change B * C * D * A = A * B * C * D
    rw [Int.mul_comm (B * C * D) A]; simp only [Int.mul_assoc]
  have h4 : evalPoly4 (permPoly4 (fun (a,b,c,d) => (a,d,c,b)) p) x y z w = evalPoly4 p x w z y := by
    apply evalPoly4_perm; intro ⟨a,b,c,d⟩; unfold evalMon4
    let A := x^a; let B := w^b; let C := z^c; let D := y^d
    change A * D * C * B = A * B * C * D
    simp only [Int.mul_assoc]; congr 1
    rw [Int.mul_comm C B, ← Int.mul_assoc D B C, Int.mul_comm D B, Int.mul_assoc B D C, Int.mul_comm D C]
  have h5 : evalPoly4 (permPoly4 (fun (a,b,c,d) => (d,c,b,a)) p) x y z w = evalPoly4 p w z y x := by
    apply evalPoly4_perm; intro ⟨a,b,c,d⟩; unfold evalMon4
    let A := w^a; let B := z^b; let C := y^c; let D := x^d
    change D * C * B * A = A * B * C * D
    rw [Int.mul_comm (D * C * B) A, Int.mul_comm (D * C) B, Int.mul_comm D C]; simp only [Int.mul_assoc]
  have h6 : evalPoly4 (permPoly4 (fun (a,b,c,d) => (c,b,a,d)) p) x y z w = evalPoly4 p z y x w := by
    apply evalPoly4_perm; intro ⟨a,b,c,d⟩; unfold evalMon4
    let A := z^a; let B := y^b; let C := x^c; let D := w^d
    change C * B * A * D = A * B * C * D
    congr 1; rw [Int.mul_comm (C * B) A, Int.mul_comm C B, Int.mul_assoc]
  have h7 : evalPoly4 (permPoly4 (fun (a,b,c,d) => (b,a,d,c)) p) x y z w = evalPoly4 p y x w z := by
    apply evalPoly4_perm; intro ⟨a,b,c,d⟩; unfold evalMon4
    let A := y^a; let B := x^b; let C := w^c; let D := z^d
    change B * A * D * C = A * B * C * D
    rw [Int.mul_comm B A, Int.mul_assoc (A * B) D C, Int.mul_comm D C, ← Int.mul_assoc (A * B) C D]
  rw [h1, h2, h3, h4, h5, h6, h7]; omega

-- ============================================================================
-- 5. SOS Term Representation & Master All-Dimension Certification Theorem
-- ============================================================================
structure SOSTerm where
  r : Nat
  s : Nat
  C : Int
  F : Poly3

def sosTermPoly (t : SOSTerm) : Poly4 :=
  pD4Sum (pMul [((t.r, 0, t.s, 0), t.C)] (pMul (liftY t.F) (liftW t.F)))

def sosTermsPoly (terms : List SOSTerm) : Poly4 :=
  match terms with
  | [] => []
  | t :: ts => mergePoly4 (sosTermPoly t) (sosTermsPoly ts)

theorem evalPoly4_sosTermPoly (t : SOSTerm) (x y z w : Int) :
    evalPoly4 (sosTermPoly t) x y z w =
    d4Sum (fun x y z w => t.C * (x ^ t.r * z ^ t.s * (evalPoly3 t.F x y z * evalPoly3 t.F x w z))) x y z w := by
  unfold sosTermPoly
  rw [evalPoly4_pD4Sum]
  have heq : ∀ a b c d,
      evalPoly4 (pMul [((t.r, 0, t.s, 0), t.C)] (pMul (liftY t.F) (liftW t.F))) a b c d =
      t.C * (a ^ t.r * c ^ t.s * (evalPoly3 t.F a b c * evalPoly3 t.F a d c)) := by
    intro a b c d
    simp only [evalPoly4_pMul, evalPoly4, evalMon4, Int.pow_zero, Int.mul_one, Int.add_zero,
               evalPoly4_liftY, evalPoly4_liftW, Int.mul_assoc]
  unfold d4Sum
  simp only [heq]

theorem trace4_sosTermsPoly_nonneg (d : Nat) (a : Fin d → Int) (ha : ∀ i, 0 ≤ a i)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B)
    (terms : List SOSTerm) (hC : ∀ t ∈ terms, 0 ≤ t.C) :
    0 ≤ (trace4 d a B (evalPoly4 (sosTermsPoly terms))).re := by
  induction terms with
  | nil =>
    have hz : trace4 d a B (evalPoly4 []) = 0 := by
      unfold trace4 sumFinC
      have h0 : ∀ i j k l : Fin d, B i j * B j k * B k l * B l i * CInt.ofInt (evalPoly4 [] (a i) (a j) (a k) (a l)) = 0 := by
        intro i j k l
        have hz0 : CInt.ofInt (evalPoly4 [] (a i) (a j) (a k) (a l)) = 0 := rfl
        rw [hz0]
        exact CInt.mul_zero _
      have hsum0 : ∀ {α : Type} (l : List α), sumListC l (fun _ => (0 : CInt)) = 0 := by
        intro α l; induction l with | nil => rfl | cons _ _ ih => simp [sumListC, CInt.zero_add, ih]
      simp only [h0, hsum0]
    simp [sosTermsPoly, hz]
  | cons t ts ih =>
    have ht_nonneg : 0 ≤ t.C := hC t (List.Mem.head ts)
    have hts_nonneg : ∀ t' ∈ ts, 0 ≤ t'.C := fun t' hm => hC t' (List.Mem.tail t hm)
    have h_split : trace4 d a B (evalPoly4 (sosTermsPoly (t :: ts))) =
        trace4 d a B (evalPoly4 (sosTermPoly t)) + trace4 d a B (evalPoly4 (sosTermsPoly ts)) := by
      rw [← trace4_add]
      apply trace4_congr
      intro x y z w
      simp only [sosTermsPoly, evalPoly4_merge]
    rw [h_split, CInt.add_re]
    have h_head : 0 ≤ (trace4 d a B (evalPoly4 (sosTermPoly t))).re := by
      have hcongr : trace4 d a B (evalPoly4 (sosTermPoly t)) =
          trace4 d a B (d4Sum (fun x y z w => t.C * (x ^ t.r * z ^ t.s * (evalPoly3 t.F x y z * evalPoly3 t.F x w z)))) := by
        apply trace4_congr; intro x y z w; exact evalPoly4_sosTermPoly t x y z w
      rw [hcongr, trace4_d4Sum_re d a B hB]
      have hw := weighted_trace_sos_nonneg d a ha B hB t.r t.s t.C ht_nonneg (evalPoly3 t.F)
      omega
    have h_tail := ih hts_nonneg
    omega

theorem master_trace4_ineq_from_sos (M : Int) (hM : 0 < M) (target : Poly4) (terms : List SOSTerm)
    (hC : ∀ t ∈ terms, 0 ≤ t.C)
    (hcert : canon (pScale M target) = sosTermsPoly terms)
    (d : Nat) (a : Fin d → Int) (ha : ∀ i, 0 ≤ a i)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B) :
    0 ≤ (trace4 d a B (evalPoly4 target)).re := by
  have heq : trace4 d a B (evalPoly4 (pScale M target)) = trace4 d a B (evalPoly4 (sosTermsPoly terms)) := by
    apply trace4_congr; intro x y z w
    rw [← evalPoly4_canon (pScale M target), hcert]
  have hsc : trace4 d a B (evalPoly4 (pScale M target)) = CInt.ofInt M * trace4 d a B (evalPoly4 target) := by
    rw [← trace4_scale]
    apply trace4_congr; intro x y z w; exact evalPoly4_pScale M target x y z w
  have hnonneg : 0 ≤ (CInt.ofInt M * trace4 d a B (evalPoly4 target)).re := by
    rw [← hsc, heq]
    exact trace4_sosTermsPoly_nonneg d a ha B hB terms hC
  rw [CInt.ofInt_mul_re] at hnonneg
  exact Int.nonneg_of_mul_nonneg_right hnonneg hM

end HageleTraceSOS
