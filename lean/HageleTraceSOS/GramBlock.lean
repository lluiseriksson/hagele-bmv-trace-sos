import HageleTraceSOS.Core

/-!
# Direct Exact-Integer Gram Block Certification (Cholesky + Diagonally Dominant Remainder)

For any symmetric integer Gram matrix `G : Fin q → Fin q → Int` with scale `S > 0`,
integer factor `R : Fin q → Fin q → Int`, and symmetric diagonally dominant integer remainder
`E : Fin q → Fin q → Int` satisfying `S^2 * G = R^T R + E`, this module proves unconditionally
that for ALL `d : Nat`, ALL `a : Fin d → Int` with `0 ≤ a i`, and ALL Hermitian `B : Fin d → Fin d → CInt`:
  `0 ≤ (trace4 d a B (evalPoly4 (gramBlockPoly blk))).re`.

Pure `Init`-only Lean 4.36.0 (0 sorry, 0 Classical.choice, 0 Lean.ofReduceBool).
-/

namespace HageleTraceSOS

-- ============================================================================
-- 1. Finite Hermitian Quadratic Forms over CInt
-- ============================================================================

def sumFinInt (q : Nat) (f : Fin q → Int) : Int :=
  sumListInt (List.finRange q) f

theorem sumFinInt_add (q : Nat) (f g : Fin q → Int) :
    sumFinInt q (fun i => f i + g i) = sumFinInt q f + sumFinInt q g := by
  unfold sumFinInt
  induction (List.finRange q) with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumFinInt_sub (q : Nat) (f g : Fin q → Int) :
    sumFinInt q (fun i => f i - g i) = sumFinInt q f - sumFinInt q g := by
  unfold sumFinInt
  induction (List.finRange q) with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumFinInt_mul_left (q : Nat) (c : Int) (f : Fin q → Int) :
    sumFinInt q (fun i => c * f i) = c * sumFinInt q f := by
  unfold sumFinInt
  induction (List.finRange q) with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [sumListInt, ih, Int.mul_add]

theorem sumFinInt_congr (q : Nat) (f g : Fin q → Int) (h : ∀ i, f i = g i) :
    sumFinInt q f = sumFinInt q g := by
  unfold sumFinInt
  induction (List.finRange q) with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, h x, ih]

theorem sumFinInt_nonneg (q : Nat) (f : Fin q → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt q f :=
  sumListInt_nonneg (List.finRange q) f hf

theorem sumFinInt_swap (q1 q2 : Nat) (f : Fin q1 → Fin q2 → Int) :
    sumFinInt q1 (fun i => sumFinInt q2 (fun j => f i j)) =
    sumFinInt q2 (fun j => sumFinInt q1 (fun i => f i j)) := by
  unfold sumFinInt
  have gen : ∀ (l1 : List (Fin q1)) (l2 : List (Fin q2)),
      sumListInt l1 (fun i => sumListInt l2 (fun j => f i j)) =
      sumListInt l2 (fun j => sumListInt l1 (fun i => f i j)) := by
    intro l1 l2
    induction l1 with
    | nil =>
      induction l2 with
      | nil => rfl
      | cons y ys ihy =>
        change 0 = 0 + sumListInt ys (fun j => sumListInt [] (fun i => f i j))
        rw [← ihy]; rfl
    | cons x xs ihx =>
      simp only [sumListInt, ihx]
      have hadd : ∀ (l : List (Fin q2)) (g1 g2 : Fin q2 → Int),
          sumListInt l g1 + sumListInt l g2 = sumListInt l (fun y => g1 y + g2 y) := by
        intro l g1 g2
        induction l with
        | nil => rfl
        | cons y ys ihl => simp only [sumListInt, ← ihl]; omega
      exact hadd l2 (fun j => f x j) (fun j => sumListInt xs (fun i => f i j))
  exact gen (List.finRange q1) (List.finRange q2)

private theorem cInt_re_herm_pair (u v : CInt) :
    (u * CInt.conj v).re = (v * CInt.conj u).re := by
  simp only [CInt.mul_re, CInt.conj_re, CInt.conj_im]
  rw [Int.mul_comm u.re v.re, Int.mul_comm u.im (-v.im)]
  simp only [Int.mul_neg, Int.neg_mul]

private theorem cInt_normSq_add_sign (u v : CInt) (e : Int) :
    0 ≤ (if 0 ≤ e then e else -e) * (u.normSq + v.normSq) + 2 * (e * (u * CInt.conj v).re) := by
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte]
    have hns : (u + v).normSq = u.normSq + v.normSq + 2 * (u * CInt.conj v).re := by
      simp only [CInt.normSq, CInt.add_re, CInt.add_im, CInt.mul_re, CInt.conj_re, CInt.conj_im,
                 Int.add_mul, Int.mul_add, Int.mul_neg]
      rw [Int.mul_comm v.re u.re, Int.mul_comm v.im u.im]
      omega
    have hge : 0 ≤ e * (u + v).normSq := Int.mul_nonneg he (CInt.normSq_nonneg (u + v))
    rw [hns, Int.mul_add] at hge
    have h2 : e * (2 * (u * CInt.conj v).re) = 2 * (e * (u * CInt.conj v).re) := by
      rw [← Int.mul_assoc, Int.mul_comm e 2, Int.mul_assoc]
    rw [h2] at hge
    exact hge
  · simp only [he, ↓reduceIte]
    have hne : 0 ≤ -e := by omega
    let nv : CInt := ⟨-v.re, -v.im⟩
    have hns : (u + nv).normSq = u.normSq + v.normSq - 2 * (u * CInt.conj v).re := by
      simp only [CInt.normSq, CInt.add_re, CInt.add_im, CInt.mul_re, CInt.conj_re, CInt.conj_im, nv,
                 Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul]
      rw [Int.mul_comm v.re u.re, Int.mul_comm v.im u.im]
      omega
    have hge : 0 ≤ (-e) * (u + nv).normSq := Int.mul_nonneg hne (CInt.normSq_nonneg (u + nv))
    rw [hns, Int.mul_sub] at hge
    have h2 : (-e) * (2 * (u * CInt.conj v).re) = -(2 * (e * (u * CInt.conj v).re)) := by
      rw [Int.neg_mul, ← Int.mul_assoc, Int.mul_comm e 2, Int.mul_assoc]
    rw [h2] at hge
    omega

/-- Diagonally dominant symmetric integer matrix E defines a non-negative Hermitian quadratic form. -/
theorem quadForm_diagDom_nonneg (q : Nat) (E : Fin q → Fin q → Int)
    (hSym : ∀ p1 p2, E p1 p2 = E p2 p1)
    (hDom : ∀ p1, sumFinInt q (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E p1 p2 then E p1 p2 else -E p1 p2)) ≤ E p1 p1)
    (u : Fin q → CInt) :
    0 ≤ sumFinInt q (fun p1 => sumFinInt q (fun p2 => E p1 p2 * (u p1 * CInt.conj (u p2)).re)) := by
  let absE : Fin q → Fin q → Int := fun p1 p2 =>
    if p1 = p2 then 0 else (if 0 ≤ E p1 p2 then E p1 p2 else -E p1 p2)
  have hAbsSym : ∀ p1 p2, absE p1 p2 = absE p2 p1 := by
    intro p1 p2; dsimp only [absE]
    by_cases h : p1 = p2
    · subst h; simp
    · have h' : p2 ≠ p1 := fun heq => h heq.symm
      simp only [h, h', ↓reduceIte, hSym p1 p2]
  -- Off-diagonal weighted norm-squared sum ≥ 0
  have hOff : 0 ≤ sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
      if p1 = p2 then 0
      else absE p1 p2 * ((u p1).normSq + (u p2).normSq) + 2 * (E p1 p2 * (u p1 * CInt.conj (u p2)).re))) := by
    apply sumFinInt_nonneg; intro p1
    apply sumFinInt_nonneg; intro p2
    by_cases h : p1 = p2
    · simp [h]
    · simp only [h, ↓reduceIte, absE]
      exact cInt_normSq_add_sign (u p1) (u p2) (E p1 p2)
  -- Diagonal excess ≥ 0
  have hDiag : 0 ≤ sumFinInt q (fun p1 => 2 * ((E p1 p1 - sumFinInt q (fun p2 => absE p1 p2)) * (u p1).normSq)) := by
    apply sumFinInt_nonneg; intro p1
    have hd : 0 ≤ E p1 p1 - sumFinInt q (fun p2 => absE p1 p2) := by
      have h := hDom p1; dsimp only [absE]; omega
    have hm : 0 ≤ (E p1 p1 - sumFinInt q (fun p2 => absE p1 p2)) * (u p1).normSq :=
      Int.mul_nonneg hd (CInt.normSq_nonneg (u p1))
    omega
  -- Split hOff into three sums
  have hSplit1 : sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
      if p1 = p2 then 0
      else absE p1 p2 * ((u p1).normSq + (u p2).normSq) + 2 * (E p1 p2 * (u p1 * CInt.conj (u p2)).re))) =
      sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2 * (u p1).normSq)) +
      sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2 * (u p2).normSq)) +
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        if p1 = p2 then 0 else 2 * (E p1 p2 * (u p1 * CInt.conj (u p2)).re))) := by
    rw [← sumFinInt_add, ← sumFinInt_add]
    apply sumFinInt_congr; intro p1
    rw [← sumFinInt_add, ← sumFinInt_add]
    apply sumFinInt_congr; intro p2
    by_cases h : p1 = p2
    · simp [h, absE]
    · simp only [h, ↓reduceIte, Int.mul_add]
  have hSymSum : sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2 * (u p2).normSq)) =
      sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2 * (u p1).normSq)) := by
    rw [sumFinInt_swap]
    apply sumFinInt_congr; intro p1
    apply sumFinInt_congr; intro p2
    rw [hAbsSym p2 p1]
  have hFactor : sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2 * (u p1).normSq)) =
      sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2) * (u p1).normSq) := by
    apply sumFinInt_congr; intro p1
    have hmul : sumFinInt q (fun p2 => absE p1 p2 * (u p1).normSq) =
        (u p1).normSq * sumFinInt q (fun p2 => absE p1 p2) := by
      rw [← sumFinInt_mul_left]
      apply sumFinInt_congr; intro p2; exact Int.mul_comm _ _
    rw [hmul, Int.mul_comm]
  have hCombine :
      sumFinInt q (fun p1 => 2 * ((E p1 p1 - sumFinInt q (fun p2 => absE p1 p2)) * (u p1).normSq)) +
      (2 * sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2) * (u p1).normSq)) =
      sumFinInt q (fun p1 => 2 * (E p1 p1 * (u p1).normSq)) := by
    rw [← sumFinInt_mul_left, ← sumFinInt_add]
    apply sumFinInt_congr; intro p1
    rw [Int.sub_mul, Int.mul_sub]
    omega
  have hDiagSingle : ∀ p1,
      sumFinInt q (fun p2 => if p1 = p2 then 2 * (E p1 p2 * (u p1 * CInt.conj (u p2)).re) else 0) =
      2 * (E p1 p1 * (u p1).normSq) := by
    intro p1
    have hgen : ∀ (l : List (Fin q)), l.Nodup →
        sumListInt l (fun p2 => if p1 = p2 then 2 * (E p1 p2 * (u p1 * CInt.conj (u p2)).re) else 0) =
        if p1 ∈ l then 2 * (E p1 p1 * (u p1).normSq) else 0 := by
      intro l hnd
      induction l with
      | nil => simp [sumListInt]
      | cons x xs ih =>
        have hnd' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
        simp only [sumListInt, ih hnd'.2, List.mem_cons]
        by_cases hx : p1 = x
        · subst hx
          simp only [↓reduceIte, true_or, hnd'.1, CInt.mul_conj_re]
          omega
        · simp only [hx, ↓reduceIte, false_or]
          omega
    have hmem : p1 ∈ List.finRange q := List.mem_finRange p1
    have hnd : (List.finRange q).Nodup := List.nodup_finRange q
    unfold sumFinInt
    rw [hgen (List.finRange q) hnd]
    simp [hmem]
  have hTotal :
      sumFinInt q (fun p1 => 2 * ((E p1 p1 - sumFinInt q (fun p2 => absE p1 p2)) * (u p1).normSq)) +
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        if p1 = p2 then 0
        else absE p1 p2 * ((u p1).normSq + (u p2).normSq) + 2 * (E p1 p2 * (u p1 * CInt.conj (u p2)).re))) =
      2 * sumFinInt q (fun p1 => sumFinInt q (fun p2 => E p1 p2 * (u p1 * CInt.conj (u p2)).re)) := by
    rw [hSplit1, hSymSum, hFactor]
    have h2 : sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2) * (u p1).normSq) +
              sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2) * (u p1).normSq) =
              2 * sumFinInt q (fun p1 => sumFinInt q (fun p2 => absE p1 p2) * (u p1).normSq) := by omega
    rw [h2, ← Int.add_assoc, hCombine]
    rw [← sumFinInt_add, ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro p1
    rw [← hDiagSingle p1, ← sumFinInt_add, ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro p2
    by_cases h : p1 = p2 <;> simp [h]
  have hSumNonneg : 0 ≤ 2 * sumFinInt q (fun p1 => sumFinInt q (fun p2 => E p1 p2 * (u p1 * CInt.conj (u p2)).re)) := by
    rw [← hTotal]; omega
  omega

/-- Rank-q integer Cholesky factor R^T R defines a non-negative Hermitian quadratic form. -/
theorem quadForm_cholesky_nonneg (q : Nat) (R : Fin q → Fin q → Int) (u : Fin q → CInt) :
    0 ≤ sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
      (sumFinInt q (fun m => R m p1 * R m p2)) * (u p1 * CInt.conj (u p2)).re)) := by
  have hEq :
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        (sumFinInt q (fun m => R m p1 * R m p2)) * (u p1 * CInt.conj (u p2)).re)) =
      sumFinInt q (fun m => (sumFinC q (fun p => CInt.ofInt (R m p) * u p)).normSq) := by
    have hStep1 : ∀ m,
        (sumFinC q (fun p => CInt.ofInt (R m p) * u p)).normSq =
        sumFinInt q (fun p1 => sumFinInt q (fun p2 => (R m p1 * R m p2) * (u p1 * CInt.conj (u p2)).re)) := by
      intro m
      rw [← CInt.mul_conj_re]
      unfold sumFinC sumFinInt
      rw [sumListC_conj, sumListC_mul_right, sumListC_re]
      apply sumListInt_congr; intro p1
      rw [sumListC_mul_left, sumListC_re]
      apply sumListInt_congr; intro p2
      rw [CInt.conj_mul, CInt.conj_ofInt]
      have hreord : (CInt.ofInt (R m p1) * u p1) * (CInt.ofInt (R m p2) * CInt.conj (u p2)) =
          CInt.ofInt (R m p1 * R m p2) * (u p1 * CInt.conj (u p2)) := by
        rw [CInt.ofInt_mul]
        let a1 := CInt.ofInt (R m p1); let a2 := u p1
        let b1 := CInt.ofInt (R m p2); let b2 := CInt.conj (u p2)
        change (a1 * a2) * (b1 * b2) = (a1 * b1) * (a2 * b2)
        rw [← CInt.mul_assoc (a1 * a2) b1 b2, CInt.mul_assoc a1 a2 b1, CInt.mul_comm a2 b1,
            ← CInt.mul_assoc a1 b1 a2, CInt.mul_assoc (a1 * b1) a2 b2]
      rw [hreord, CInt.ofInt_mul_re]
    have hRhs : sumFinInt q (fun m => (sumFinC q (fun p => CInt.ofInt (R m p) * u p)).normSq) =
        sumFinInt q (fun m => sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
          (R m p1 * R m p2) * (u p1 * CInt.conj (u p2)).re))) :=
      sumFinInt_congr q _ _ hStep1
    rw [hRhs]
    symm
    rw [sumFinInt_swap]
    apply sumFinInt_congr; intro p1
    rw [sumFinInt_swap]
    apply sumFinInt_congr; intro p2
    rw [Int.mul_comm (sumFinInt q (fun m => R m p1 * R m p2)), ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro m
    exact Int.mul_comm _ _
  rw [hEq]
  apply sumFinInt_nonneg; intro m
  exact CInt.normSq_nonneg _

/-- Master Hermitian quadratic form positivity from S^2 * G = R^T R + E (E symmetric diag-dom). -/
theorem quadForm_nonneg_of_cholesky_diagDom (q : Nat) (S : Int) (hS : 0 < S)
    (G R E : Fin q → Fin q → Int)
    (hSym : ∀ p1 p2, E p1 p2 = E p2 p1)
    (hDom : ∀ p1, sumFinInt q (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E p1 p2 then E p1 p2 else -E p1 p2)) ≤ E p1 p1)
    (hDecomp : ∀ p1 p2, (S * S) * G p1 p2 = sumFinInt q (fun m => R m p1 * R m p2) + E p1 p2)
    (u : Fin q → CInt) :
    0 ≤ sumFinInt q (fun p1 => sumFinInt q (fun p2 => G p1 p2 * (u p1 * CInt.conj (u p2)).re)) := by
  have hScale :
      (S * S) * sumFinInt q (fun p1 => sumFinInt q (fun p2 => G p1 p2 * (u p1 * CInt.conj (u p2)).re)) =
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        (sumFinInt q (fun m => R m p1 * R m p2)) * (u p1 * CInt.conj (u p2)).re)) +
      sumFinInt q (fun p1 => sumFinInt q (fun p2 => E p1 p2 * (u p1 * CInt.conj (u p2)).re)) := by
    rw [← sumFinInt_mul_left, ← sumFinInt_add]
    apply sumFinInt_congr; intro p1
    rw [← sumFinInt_mul_left, ← sumFinInt_add]
    apply sumFinInt_congr; intro p2
    rw [← Int.mul_assoc, hDecomp p1 p2, Int.add_mul]
  have h1 := quadForm_cholesky_nonneg q R u
  have h2 := quadForm_diagDom_nonneg q E hSym hDom u
  have hSS_pos : 0 < S * S := Int.mul_pos hS hS
  have hProd : 0 ≤ (S * S) * sumFinInt q (fun p1 => sumFinInt q (fun p2 => G p1 p2 * (u p1 * CInt.conj (u p2)).re)) := by
    rw [hScale]; omega
  cases Int.le_total 0 (sumFinInt q (fun p1 => sumFinInt q (fun p2 => G p1 p2 * (u p1 * CInt.conj (u p2)).re))) with
  | inl h => exact h
  | inr hle =>
    by_cases heq : sumFinInt q (fun p1 => sumFinInt q (fun p2 => G p1 p2 * (u p1 * CInt.conj (u p2)).re)) = 0
    · rw [heq]; exact Int.le_refl 0
    · have hneg : 0 < -(sumFinInt q (fun p1 => sumFinInt q (fun p2 => G p1 p2 * (u p1 * CInt.conj (u p2)).re))) := by omega
      have hmn := Int.mul_pos hSS_pos hneg
      rw [Int.mul_neg] at hmn
      omega

-- ============================================================================
-- 2. Gram Block Matrix-Trace Lifting & Sound Polynomial Representation
-- ============================================================================

/-- Weighted 4-cycle trace of a Gram block ∑_{p1, p2} G_{p1,p2} x^r z^s v_{p1}(x,y,z) v_{p2}(x,w,z)
    equals ∑_{i,k} a_i^r a_k^s ∑_{p1,p2} G_{p1,p2} u_{p1}(i,k) conj(u_{p2}(i,k)) ≥ 0! -/
theorem trace4_gramForm_nonneg (q : Nat) (r s : Nat) (vs : Fin q → Int → Int → Int → Int)
    (S : Int) (hS : 0 < S) (G R E : Fin q → Fin q → Int)
    (hSym : ∀ p1 p2, E p1 p2 = E p2 p1)
    (hDom : ∀ p1, sumFinInt q (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E p1 p2 then E p1 p2 else -E p1 p2)) ≤ E p1 p1)
    (hDecomp : ∀ p1 p2, (S * S) * G p1 p2 = sumFinInt q (fun m => R m p1 * R m p2) + E p1 p2)
    (d : Nat) (a : Fin d → Int) (ha : ∀ i, 0 ≤ a i)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B) :
    0 ≤ (trace4 d a B (d4Sum (fun x y z w =>
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        G p1 p2 * (x ^ r * z ^ s * (vs p1 x y z * vs p2 x w z))))))).re := by
  rw [trace4_d4Sum_re d a B hB]
  suffices hinner : 0 ≤ (trace4 d a B (fun x y z w =>
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        G p1 p2 * (x ^ r * z ^ s * (vs p1 x y z * vs p2 x w z)))))).re by omega
  have hReord :
      (trace4 d a B (fun x y z w =>
        sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
          G p1 p2 * (x ^ r * z ^ s * (vs p1 x y z * vs p2 x w z)))))).re =
      sumFinInt d (fun i => sumFinInt d (fun k =>
        (a i ^ r * a k ^ s) *
          sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
            G p1 p2 *
              ((sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
               CInt.conj (sumFinC d (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))).re)))) := by
    have hPair : ∀ (p1 p2 : Fin q),
        (trace4 d a B (fun x y z w => G p1 p2 * (x ^ r * z ^ s * (vs p1 x y z * vs p2 x w z)))).re =
        sumFinInt d (fun i => sumFinInt d (fun k =>
          (a i ^ r * a k ^ s) *
            (G p1 p2 *
              ((sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
               CInt.conj (sumFinC d (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))).re))) := by
      intro p1 p2
      unfold trace4 sumFinC sumFinInt
      have hCeq :
          sumListC (List.finRange d) (fun i =>
            sumListC (List.finRange d) (fun j =>
              sumListC (List.finRange d) (fun k =>
                sumListC (List.finRange d) (fun l =>
                  B i j * B j k * B k l * B l i *
                    CInt.ofInt (G p1 p2 * (a i ^ r * a k ^ s * (vs p1 (a i) (a j) (a k) * vs p2 (a i) (a l) (a k)))))))) =
          sumListC (List.finRange d) (fun i =>
            sumListC (List.finRange d) (fun k =>
              CInt.ofInt (a i ^ r * a k ^ s * G p1 p2) *
                ((sumListC (List.finRange d) (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
                 CInt.conj (sumListC (List.finRange d) (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))))) := by
        apply sumListC_congr; intro i
        rw [sumListC_swap]
        apply sumListC_congr; intro k
        rw [sumListC_conj, sumListC_mul_right, sumListC_mul_left]
        apply sumListC_congr; intro j
        rw [sumListC_mul_left, sumListC_mul_left]
        apply sumListC_congr; intro l
        have hconj : CInt.conj (B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))) =
            B k l * B l i * CInt.ofInt (vs p2 (a i) (a l) (a k)) := by
          rw [CInt.conj_mul, CInt.conj_mul, CInt.conj_ofInt, hB i l, hB l k, CInt.mul_comm (B i l).conj (B l k).conj]
        rw [hconj]
        simp only [CInt.ofInt_mul]
        let x1 := B i j * B j k; let x2 := B k l * B l i
        let q0 := CInt.ofInt (a i ^ r) * CInt.ofInt (a k ^ s) * CInt.ofInt (G p1 p2)
        let f1 := CInt.ofInt (vs p1 (a i) (a j) (a k)); let f2 := CInt.ofInt (vs p2 (a i) (a l) (a k))
        have hBprod : B i j * B j k * B k l * B l i = x1 * x2 := by
          dsimp only [x1, x2]; rw [CInt.mul_assoc (B i j * B j k)]
        have hq : CInt.ofInt (G p1 p2) * (CInt.ofInt (a i ^ r) * CInt.ofInt (a k ^ s) * (f1 * f2)) =
            q0 * (f1 * f2) := by
          dsimp only [q0]
          rw [← CInt.mul_assoc (CInt.ofInt (G p1 p2)), CInt.mul_comm (CInt.ofInt (G p1 p2)) (CInt.ofInt (a i ^ r) * CInt.ofInt (a k ^ s))]
        rw [hBprod, hq]
        have h1 : x1 * f1 * (x2 * f2) = (x1 * x2) * (f1 * f2) := by
          rw [← CInt.mul_assoc (x1 * f1) x2 f2, CInt.mul_assoc x1 f1 x2, CInt.mul_comm f1 x2,
              ← CInt.mul_assoc x1 x2 f1, CInt.mul_assoc (x1 * x2) f1 f2]
        rw [h1, ← CInt.mul_assoc (x1 * x2) q0 (f1 * f2), CInt.mul_comm (x1 * x2) q0,
            CInt.mul_assoc q0 (x1 * x2) (f1 * f2)]
      rw [hCeq, sumListC_re]
      apply sumListInt_congr; intro i
      rw [sumListC_re]
      apply sumListInt_congr; intro k
      rw [CInt.ofInt_mul_re, Int.mul_assoc]
    -- Pull the finite sum over (p1, p2) outside trace4
    have hLin : ∀ (n : Nat) (Ps : Fin n → Int → Int → Int → Int → Int),
        (trace4 d a B (fun x y z w => sumFinInt n (fun p => Ps p x y z w))).re =
        sumFinInt n (fun p => (trace4 d a B (Ps p)).re) := by
      intro n Ps
      have hgen : ∀ (l : List (Fin n)),
          (trace4 d a B (fun x y z w => sumListInt l (fun p => Ps p x y z w))).re =
          sumListInt l (fun p => (trace4 d a B (Ps p)).re) := by
        intro l
        induction l with
        | nil =>
          simp only [sumListInt]
          have hz : trace4 d a B (fun _ _ _ _ => 0) = 0 := by
            unfold trace4 sumFinC
            have h0 : ∀ i j k l : Fin d, B i j * B j k * B k l * B l i * CInt.ofInt 0 = 0 := fun _ _ _ _ => CInt.mul_zero _
            have hsum0 : ∀ {α : Type} (ls : List α), sumListC ls (fun _ => (0 : CInt)) = 0 := by
              intro α ls; induction ls with | nil => rfl | cons _ _ ih => simp [sumListC, CInt.zero_add, ih]
            simp only [h0, hsum0]
          rw [hz]; rfl
        | cons x xs ih =>
          simp only [sumListInt]
          rw [trace4_add, CInt.add_re, ih]
      exact hgen (List.finRange n)
    rw [hLin q]
    have hLin2 : sumFinInt q (fun p1 => (trace4 d a B (fun x y z w =>
        sumFinInt q (fun p2 => G p1 p2 * (x ^ r * z ^ s * (vs p1 x y z * vs p2 x w z))))).re) =
        sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
          (trace4 d a B (fun x y z w => G p1 p2 * (x ^ r * z ^ s * (vs p1 x y z * vs p2 x w z)))).re)) :=
      sumFinInt_congr q _ _ (fun p1 => hLin q _)
    rw [hLin2]
    have hSub : sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        (trace4 d a B (fun x y z w => G p1 p2 * (x ^ r * z ^ s * (vs p1 x y z * vs p2 x w z)))).re)) =
        sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
          sumFinInt d (fun i => sumFinInt d (fun k =>
            (a i ^ r * a k ^ s) *
              (G p1 p2 *
                ((sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
                 CInt.conj (sumFinC d (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))).re))))) := by
      apply sumFinInt_congr; intro p1; apply sumFinInt_congr; intro p2; exact hPair p1 p2
    rw [hSub]
    -- Swap sums (p1, p2) inside (i, k)
    have hSwap1 :
        sumFinInt q (fun p1 => sumFinInt q (fun p2 => sumFinInt d (fun i => sumFinInt d (fun k =>
          (a i ^ r * a k ^ s) * (G p1 p2 *
            ((sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
             CInt.conj (sumFinC d (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))).re))))) =
        sumFinInt d (fun i => sumFinInt d (fun k => sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
          (a i ^ r * a k ^ s) * (G p1 p2 *
            ((sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
             CInt.conj (sumFinC d (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))).re))))) := by
      have s1 : ∀ p1, sumFinInt q (fun p2 => sumFinInt d (fun i => sumFinInt d (fun k =>
          (a i ^ r * a k ^ s) * (G p1 p2 *
            ((sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
             CInt.conj (sumFinC d (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))).re)))) =
          sumFinInt d (fun i => sumFinInt d (fun k => sumFinInt q (fun p2 =>
          (a i ^ r * a k ^ s) * (G p1 p2 *
            ((sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p1 (a i) (a j) (a k)))) *
             CInt.conj (sumFinC d (fun l => B i l * B l k * CInt.ofInt (vs p2 (a i) (a l) (a k))))).re)))) := by
        intro p1
        rw [sumFinInt_swap]
        apply sumFinInt_congr; intro i
        rw [sumFinInt_swap]
      rw [sumFinInt_congr q _ _ s1, sumFinInt_swap]
      apply sumFinInt_congr; intro i
      rw [sumFinInt_swap]
    rw [hSwap1]
    apply sumFinInt_congr; intro i
    apply sumFinInt_congr; intro k
    rw [← sumFinInt_mul_left]
    apply sumFinInt_congr; intro p1
    rw [← sumFinInt_mul_left]
  rw [hReord]
  apply sumFinInt_nonneg; intro i
  apply sumFinInt_nonneg; intro k
  have hwt : 0 ≤ a i ^ r * a k ^ s :=
    Int.mul_nonneg (pow_int_nonneg (a i) (ha i) r) (pow_int_nonneg (a k) (ha k) s)
  have hqf := quadForm_nonneg_of_cholesky_diagDom q S hS G R E hSym hDom hDecomp
    (fun p => sumFinC d (fun j => B i j * B j k * CInt.ofInt (vs p (a i) (a j) (a k))))
  exact Int.mul_nonneg hwt hqf

-- ============================================================================
-- 3. Polynomial Builder for a List of Gram Blocks & Master Theorem
-- ============================================================================

def sumFinPoly4 (q : Nat) (f : Fin q → Poly4) : Poly4 :=
  (List.finRange q).foldr (fun i acc => mergePoly4 (f i) acc) []

theorem sumFinPoly4_congr (q : Nat) (f g : Fin q → Poly4) (h : ∀ i, f i = g i) :
    sumFinPoly4 q f = sumFinPoly4 q g := by
  unfold sumFinPoly4
  induction (List.finRange q) with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, h a, ih]

theorem evalPoly4_sumFinPoly4 (q : Nat) (f : Fin q → Poly4) (x y z w : Int) :
    evalPoly4 (sumFinPoly4 q f) x y z w = sumFinInt q (fun i => evalPoly4 (f i) x y z w) := by
  unfold sumFinPoly4 sumFinInt
  induction (List.finRange q) with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, evalPoly4_merge, sumListInt, ih]

def gramBlockPoly (q r s : Nat) (vs : Fin q → Poly3) (G : Fin q → Fin q → Int) : Poly4 :=
  pD4Sum (sumFinPoly4 q (fun p1 => sumFinPoly4 q (fun p2 =>
    pScale (G p1 p2) (pMul [((r, 0, s, 0), 1)] (pMul (liftY (vs p1)) (liftW (vs p2)))))))

theorem evalPoly4_gramBlockPoly (q r s : Nat) (vs : Fin q → Poly3) (G : Fin q → Fin q → Int)
    (x y z w : Int) :
    evalPoly4 (gramBlockPoly q r s vs G) x y z w =
    d4Sum (fun x y z w =>
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        G p1 p2 * (x ^ r * z ^ s * (evalPoly3 (vs p1) x y z * evalPoly3 (vs p2) x w z))))) x y z w := by
  unfold gramBlockPoly
  rw [evalPoly4_pD4Sum]
  have heq : ∀ a b c d,
      evalPoly4 (sumFinPoly4 q (fun p1 => sumFinPoly4 q (fun p2 =>
        pScale (G p1 p2) (pMul [((r, 0, s, 0), 1)] (pMul (liftY (vs p1)) (liftW (vs p2))))))) a b c d =
      sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
        G p1 p2 * (a ^ r * c ^ s * (evalPoly3 (vs p1) a b c * evalPoly3 (vs p2) a d c)))) := by
    intro a b c d
    rw [evalPoly4_sumFinPoly4]
    apply sumFinInt_congr; intro p1
    rw [evalPoly4_sumFinPoly4]
    apply sumFinInt_congr; intro p2
    simp only [evalPoly4_pScale, evalPoly4_pMul, evalPoly4, evalMon4,
               Int.pow_zero, Int.mul_one, Int.one_mul, Int.add_zero,
               evalPoly4_liftY, evalPoly4_liftW, Int.mul_assoc]
  unfold d4Sum
  simp only [heq]

theorem trace4_gramBlockPoly_nonneg (q r s : Nat) (vs : Fin q → Poly3)
    (S : Int) (hS : 0 < S) (G R E : Fin q → Fin q → Int)
    (hSym : ∀ p1 p2, E p1 p2 = E p2 p1)
    (hDom : ∀ p1, sumFinInt q (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E p1 p2 then E p1 p2 else -E p1 p2)) ≤ E p1 p1)
    (hDecomp : ∀ p1 p2, (S * S) * G p1 p2 = sumFinInt q (fun m => R m p1 * R m p2) + E p1 p2)
    (d : Nat) (a : Fin d → Int) (ha : ∀ i, 0 ≤ a i)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B) :
    0 ≤ (trace4 d a B (evalPoly4 (gramBlockPoly q r s vs G))).re := by
  have hc : trace4 d a B (evalPoly4 (gramBlockPoly q r s vs G)) =
      trace4 d a B (d4Sum (fun x y z w =>
        sumFinInt q (fun p1 => sumFinInt q (fun p2 =>
          G p1 p2 * (x ^ r * z ^ s * (evalPoly3 (vs p1) x y z * evalPoly3 (vs p2) x w z)))))) := by
    apply trace4_congr; intro x y z w; exact evalPoly4_gramBlockPoly q r s vs G x y z w
  rw [hc]
  exact trace4_gramForm_nonneg q r s (fun p x y z => evalPoly3 (vs p) x y z) S hS G R E hSym hDom hDecomp d a ha B hB

/-- Helper to combine a list of already-certified non-negative Poly4 blocks. -/
def mergePoly4List : List Poly4 → Poly4
  | [] => []
  | p :: ps => mergePoly4 p (mergePoly4List ps)

theorem trace4_mergePoly4List_nonneg (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt)
    (ps : List Poly4) (hps : ∀ p ∈ ps, 0 ≤ (trace4 d a B (evalPoly4 p)).re) :
    0 ≤ (trace4 d a B (evalPoly4 (mergePoly4List ps))).re := by
  induction ps with
  | nil =>
    have hz : trace4 d a B (evalPoly4 []) = 0 := by
      unfold trace4 sumFinC
      have h0 : ∀ i j k l : Fin d, B i j * B j k * B k l * B l i * CInt.ofInt (evalPoly4 [] (a i) (a j) (a k) (a l)) = 0 :=
        fun _ _ _ _ => CInt.mul_zero _
      have hsum0 : ∀ {α : Type} (ls : List α), sumListC ls (fun _ => (0 : CInt)) = 0 := by
        intro α ls; induction ls with | nil => rfl | cons _ _ ih => simp [sumListC, CInt.zero_add, ih]
      simp only [h0, hsum0]
    simp [mergePoly4List, hz]
  | cons p rest ih =>
    have hsplit : trace4 d a B (evalPoly4 (mergePoly4List (p :: rest))) =
        trace4 d a B (evalPoly4 p) + trace4 d a B (evalPoly4 (mergePoly4List rest)) := by
      rw [← trace4_add]; apply trace4_congr; intro x y z w; simp [mergePoly4List, evalPoly4_merge]
    rw [hsplit, CInt.add_re]
    have h1 := hps p (List.Mem.head rest)
    have h2 := ih (fun q hq => hps q (List.Mem.tail p hq))
    omega

theorem master_trace4_ineq_from_blocks (L : Int) (hL : 0 < L) (target : Poly4) (blocks : List Poly4)
    (hcert : canon (pScale L target) = mergePoly4List blocks)
    (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt)
    (hblocks : ∀ p ∈ blocks, 0 ≤ (trace4 d a B (evalPoly4 p)).re) :
    0 ≤ (trace4 d a B (evalPoly4 target)).re := by
  have heq : trace4 d a B (evalPoly4 (pScale L target)) = trace4 d a B (evalPoly4 (mergePoly4List blocks)) := by
    apply trace4_congr; intro x y z w
    rw [← evalPoly4_canon (pScale L target), hcert]
  have hsc : trace4 d a B (evalPoly4 (pScale L target)) = CInt.ofInt L * trace4 d a B (evalPoly4 target) := by
    rw [← trace4_scale]
    apply trace4_congr; intro x y z w; exact evalPoly4_pScale L target x y z w
  have hnonneg : 0 ≤ (trace4 d a B (evalPoly4 (mergePoly4List blocks))).re :=
    trace4_mergePoly4List_nonneg d a B blocks hblocks
  rw [← heq, hsc, CInt.ofInt_mul_re] at hnonneg
  cases Int.le_total 0 (trace4 d a B (evalPoly4 target)).re with
  | inl h => exact h
  | inr hle =>
    by_cases h0 : (trace4 d a B (evalPoly4 target)).re = 0
    · rw [h0]; exact Int.le_refl 0
    · have hneg : 0 < -((trace4 d a B (evalPoly4 target)).re) := by omega
      have hmn := Int.mul_pos hL hneg
      rw [Int.mul_neg] at hmn
      omega

end HageleTraceSOS
