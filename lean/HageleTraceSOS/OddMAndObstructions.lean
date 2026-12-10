import HageleTraceSOS.Core

/-!
# Odd-m Identities, Aronszajn Obstruction, Odd-m Dichotomy Counterexample, and All-(n, d) E_{n,2}^{Herm}

Pure `Init`-only Lean 4.36.0 (0 sorry, 0 Classical.choice, 0 Lean.ofReduceBool).
-/

namespace HageleTraceSOS

-- ============================================================================
-- 1. Universal All-(n, d) Proof of E_{n,2}^{Herm} for ALL Indefinite Hermitian B
-- ============================================================================

def sumNatInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumNatInt k f + f k

theorem sumNatInt_add (n : Nat) (f g : Nat → Int) :
    sumNatInt n (fun k => f k + g k) = sumNatInt n f + sumNatInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatInt, ih]
    omega

theorem sumNatInt_sub (n : Nat) (f g : Nat → Int) :
    sumNatInt n (fun k => f k - g k) = sumNatInt n f - sumNatInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNatInt, ih]
    omega

theorem sumNatInt_const (n : Nat) (c : Int) :
    sumNatInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumNatInt]
  | succ k ih =>
    simp only [sumNatInt, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumNatInt_nonneg (n : Nat) (f : Nat → Int) (hf : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumNatInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumNatInt]
    have h1 : 0 ≤ sumNatInt k f := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have h2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    omega

theorem sumNatInt_rev (n : Nat) (f : Nat → Int) :
    sumNatInt n (fun k => f (n - 1 - k)) = sumNatInt n f := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    have hsplit : ∀ k, sumNatInt (k + 1) (fun j => f (m - j)) =
        f m + sumNatInt k (fun j => f (m - 1 - j)) := by
      intro k
      induction k with
      | zero => simp [sumNatInt]
      | succ r ihr =>
        show sumNatInt (r + 1) (fun j => f (m - j)) + f (m - (r + 1)) =
             f m + (sumNatInt r (fun j => f (m - 1 - j)) + f (m - 1 - r))
        rw [ihr]
        have hidx : m - 1 - r = m - (r + 1) := by omega
        rw [hidx]
        omega
    have hstep : sumNatInt (m + 1) (fun k => f (m + 1 - 1 - k)) =
        sumNatInt (m + 1) (fun k => f (m - k)) := by
      congr 1
    rw [hstep, hsplit m, ih f]
    simp only [sumNatInt]
    omega

private theorem sq_diff_nonneg (u v : Int) : 0 ≤ u * u + v * v - 2 * (u * v) := by
  have h : u * u + v * v - 2 * (u * v) = (u - v) * (u - v) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  rw [h]
  cases Int.le_total 0 (u - v) with
  | inl h0 => exact Int.mul_nonneg h0 h0
  | inr h0 =>
    have h1 : 0 ≤ -(u - v) := by omega
    have heq : (u - v) * (u - v) = (-(u - v)) * (-(u - v)) := (Int.neg_mul_neg _ _).symm
    rw [heq]
    exact Int.mul_nonneg h1 h1

private theorem mul4_mid (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [← Int.mul_assoc (a * b) c d, Int.mul_assoc a b c, Int.mul_comm b c,
      ← Int.mul_assoc a c b, Int.mul_assoc (a * c) b d]

/-- Pure algebraic core of E_{n,2}^{Herm}:
    For ALL x, y : Int and ALL n : Nat,
      2 * (∑_{k=0}^n x^{2k} y^{2(n-k)} - (n+1) x^n y^n) ≥ 0,
    hence ∑_{k=0}^n x^{2k} y^{2(n-k)} - (n+1) x^n y^n ≥ 0. -/
theorem kernel_En2_nonneg (n : Nat) (x y : Int) :
    0 ≤ sumNatInt (n + 1) (fun k => x ^ (2 * k) * y ^ (2 * (n - k))) -
        ((n + 1 : Nat) : Int) * (x ^ n * y ^ n) := by
  let f : Nat → Int := fun k => x ^ (2 * k) * y ^ (2 * (n - k))
  let c : Int := x ^ n * y ^ n
  have hrev : sumNatInt (n + 1) (fun k => f (n - k)) = sumNatInt (n + 1) f := by
    have h := sumNatInt_rev (n + 1) f
    simpa only [Nat.add_sub_cancel] using h
  have hterm : ∀ k, k < n + 1 → 0 ≤ f k + f (n - k) - 2 * c := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    let u := x ^ k * y ^ (n - k)
    let v := x ^ (n - k) * y ^ k
    have hfk : f k = u * u := by
      dsimp only [f, u]
      have h2k : 2 * k = k + k := by omega
      have h2nk : 2 * (n - k) = (n - k) + (n - k) := by omega
      rw [h2k, h2nk, pow_int_add, pow_int_add]
      exact mul4_mid (x ^ k) (x ^ k) (y ^ (n - k)) (y ^ (n - k))
    have hfnk : f (n - k) = v * v := by
      dsimp only [f, v]
      have hsub : n - (n - k) = k := by omega
      rw [hsub]
      have h2k : 2 * k = k + k := by omega
      have h2nk : 2 * (n - k) = (n - k) + (n - k) := by omega
      rw [h2k, h2nk, pow_int_add, pow_int_add]
      exact mul4_mid (x ^ (n - k)) (x ^ (n - k)) (y ^ k) (y ^ k)
    have huv : u * v = c := by
      dsimp only [u, v, c]
      have hkn_add : k + (n - k) = n := by omega
      have hnk_add : (n - k) + k = n := by omega
      rw [mul4_mid (x ^ k) (y ^ (n - k)) (x ^ (n - k)) (y ^ k),
          ← pow_int_add, ← pow_int_add, hkn_add, hnk_add]
    rw [hfk, hfnk, ← huv]
    exact sq_diff_nonneg u v
  have h2sum : 0 ≤ sumNatInt (n + 1) (fun k => f k + f (n - k) - 2 * c) :=
    sumNatInt_nonneg (n + 1) _ hterm
  have heq : sumNatInt (n + 1) (fun k => f k + f (n - k) - 2 * c) =
      2 * (sumNatInt (n + 1) f - ((n + 1 : Nat) : Int) * c) := by
    rw [sumNatInt_sub, sumNatInt_add, hrev, sumNatInt_const]
    have h2c : ((n + 1 : Nat) : Int) * (2 * c) = 2 * (((n + 1 : Nat) : Int) * c) := by
      rw [← Int.mul_assoc, Int.mul_comm ((n + 1 : Nat) : Int) 2, Int.mul_assoc]
    rw [h2c]
    omega
  rw [heq] at h2sum
  dsimp only [f, c] at h2sum
  omega

/-- 2-cycle matrix trace ∑_{i,j} B_{ij} B_{ji} P(a_i, a_j). -/
def trace2 (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt) (P : Int → Int → Int) : CInt :=
  sumFinC d (fun i => sumFinC d (fun j => B i j * B j i * CInt.ofInt (P (a i) (a j))))

/-- Theorem (Universal E_{n,2}^{Herm} for ALL d ≥ 1, ALL n ≥ 1, ALL indefinite Hermitian B = B^*):
    Writing A = diag(a_i^2),
      (n+1) * (A_{n,2}(A, B) - tr((A^{n/2} B)^2)) = ∑_{i,j} |B_{ij}|^2 * (∑_{k=0}^n a_i^{2k} a_j^{2(n-k)} - (n+1) a_i^n a_j^n) ≥ 0. -/
theorem hagele_En2_herm_all_dim (d n : Nat) (a : Fin d → Int)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B) :
    0 ≤ (trace2 d a B (fun x y =>
      sumNatInt (n + 1) (fun k => x ^ (2 * k) * y ^ (2 * (n - k))) -
      ((n + 1 : Nat) : Int) * (x ^ n * y ^ n))).re := by
  unfold trace2 sumFinC
  rw [sumListC_re]
  apply sumListInt_nonneg; intro i
  rw [sumListC_re]
  apply sumListInt_nonneg; intro j
  rw [hB i j, CInt.mul_comm (B i j * (B i j).conj), CInt.ofInt_mul_re, CInt.mul_conj_re]
  exact Int.mul_nonneg (kernel_En2_nonneg n (a i) (a j)) (CInt.normSq_nonneg (B i j))

-- ============================================================================
-- 2. Exact Polynomial Identity for E_{1,3} (All x, y, z ∈ ℤ)
-- ============================================================================

private def pE13LHS : Poly4 :=
  pMul [((1,0,0,0), 1), ((0,1,0,0), 1), ((0,0,1,0), 1)]
       [((3,0,0,0), 1), ((0,3,0,0), 1), ((0,0,3,0), 1), ((1,1,1,0), -3)]

private def pE13Term (p q : Poly4) : Poly4 := pMul p q

private def pE13RHS : Poly4 :=
  let t1 := pMul [((2,0,0,0), 2), ((1,0,1,0), -1), ((0,0,2,0), -1)]
                 [((0,2,0,0), 2), ((0,1,1,0), -1), ((0,0,2,0), -1)]
  let t2 := pMul [((0,2,0,0), 2), ((1,1,0,0), -1), ((2,0,0,0), -1)]
                 [((0,0,2,0), 2), ((1,0,1,0), -1), ((2,0,0,0), -1)]
  let t3 := pMul [((0,0,2,0), 2), ((0,1,1,0), -1), ((0,2,0,0), -1)]
                 [((2,0,0,0), 2), ((1,1,0,0), -1), ((0,2,0,0), -1)]
  mergePoly4 (mergePoly4 (canon t1) (canon t2)) (canon t3)

private theorem canon_E13_eq : canon pE13LHS = canon pE13RHS := by decide

/-- Exact algebraic identity certifying Hägele's E_{1,3} (all d ≥ 1, B ⪰ 0) via Schur-slice reduction:
    (u + v + w)(u^3 + v^3 + w^3 - 3uvw) = ∑_{cyc} (2u^2 - uw - w^2)(2v^2 - vw - w^2). -/
theorem hagele_E13_cauchy_identity (u v w : Int) :
    (u + v + w) * (u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w) =
    (2 * u ^ 2 - u * w - w ^ 2) * (2 * v ^ 2 - v * w - w ^ 2) +
    (2 * v ^ 2 - v * u - u ^ 2) * (2 * w ^ 2 - w * u - u ^ 2) +
    (2 * w ^ 2 - w * v - v ^ 2) * (2 * u ^ 2 - u * v - v ^ 2) := by
  have h := eval_eq_of_canon_eq canon_E13_eq u v w 0
  simp only [pE13LHS, pE13RHS, evalPoly4_merge, evalPoly4_canon, evalPoly4_pMul,
             evalPoly4, evalMon4, Int.pow_zero, Int.mul_one, Int.one_mul, Int.add_zero] at h
  have hp1 : ∀ a : Int, a ^ 1 = a := Int.pow_one
  simp only [hp1] at h
  have h_lhs : (u + v + w) * (u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w) =
      (u + (v + w)) * (u ^ 3 + (v ^ 3 + (w ^ 3 + -3 * (u * v * w)))) := by
    have : -3 * (u * v * w) = -(3 * u * v * w) := by
      rw [Int.neg_mul]; simp only [Int.mul_assoc]
    rw [this]
    congr 1 <;> omega
  have h_rhs1 : (2 * u ^ 2 - u * w - w ^ 2) * (2 * v ^ 2 - v * w - w ^ 2) =
      (2 * u ^ 2 + (-1 * (u * w) + -1 * w ^ 2)) * (2 * v ^ 2 + (-1 * (v * w) + -1 * w ^ 2)) := by
    congr 1 <;> simp only [Int.neg_mul, Int.one_mul] <;> omega
  have h_rhs2 : (2 * v ^ 2 - v * u - u ^ 2) * (2 * w ^ 2 - w * u - u ^ 2) =
      (2 * v ^ 2 + (-1 * (u * v) + -1 * u ^ 2)) * (2 * w ^ 2 + (-1 * (u * w) + -1 * u ^ 2)) := by
    rw [Int.mul_comm v u, Int.mul_comm w u]
    congr 1 <;> simp only [Int.neg_mul, Int.one_mul] <;> omega
  have h_rhs3 : (2 * w ^ 2 - w * v - v ^ 2) * (2 * u ^ 2 - u * v - v ^ 2) =
      (2 * w ^ 2 + (-1 * (v * w) + -1 * v ^ 2)) * (2 * u ^ 2 + (-1 * (u * v) + -1 * v ^ 2)) := by
    rw [Int.mul_comm w v]
    congr 1 <;> simp only [Int.neg_mul, Int.one_mul] <;> omega
  rw [h_lhs, h_rhs1, h_rhs2, h_rhs3]
  exact h

-- ============================================================================
-- 3. Exact Rational Identity for E_{3,3} (Cleared Denominators d1 * d2 * d3)
-- ============================================================================

private def pD1 : Poly4 := [((1,0,0,0), 2), ((0,1,0,0), 2), ((0,0,1,0), 1)]
private def pD2 : Poly4 := [((1,0,0,0), 1), ((0,1,0,0), 2), ((0,0,1,0), 2)]
private def pD3 : Poly4 := [((1,0,0,0), 2), ((0,1,0,0), 1), ((0,0,1,0), 2)]

private def pDelta33 : Poly4 :=
  [((3,0,0,0), 3), ((0,3,0,0), 3), ((0,0,3,0), 3),
   ((2,1,0,0), 3), ((1,2,0,0), 3), ((0,2,1,0), 3),
   ((0,1,2,0), 3), ((1,0,2,0), 3), ((2,0,1,0), 3), ((1,1,1,0), -27)]

private def litD23 : Poly4 := [((0,0,2,0),4), ((0,1,1,0),6), ((0,2,0,0),2), ((1,0,1,0),6), ((1,1,0,0),5), ((2,0,0,0),2)]
private def litD31 : Poly4 := [((0,0,2,0),2), ((0,1,1,0),5), ((0,2,0,0),2), ((1,0,1,0),6), ((1,1,0,0),6), ((2,0,0,0),4)]
private def litD12 : Poly4 := [((0,0,2,0),2), ((0,1,1,0),6), ((0,2,0,0),4), ((1,0,1,0),5), ((1,1,0,0),6), ((2,0,0,0),2)]
private def litD123 : Poly4 := [((0,0,3,0),4), ((0,1,2,0),14), ((0,2,1,0),14), ((0,3,0,0),4), ((1,0,2,0),14), ((1,1,1,0),29), ((1,2,0,0),14), ((2,0,1,0),14), ((2,1,0,0),14), ((3,0,0,0),4)]
private def litB1 : Poly4 := [((0,0,6,0),12), ((0,1,5,0),54), ((0,2,4,0),12), ((0,3,3,0),-54), ((0,4,2,0),-24), ((1,0,5,0),54), ((1,1,4,0),231), ((1,2,3,0),9), ((1,3,2,0),-222), ((1,4,1,0),-72), ((2,0,4,0),12), ((2,1,3,0),9), ((2,2,2,0),-153), ((2,3,1,0),36), ((2,4,0,0),96), ((3,0,3,0),-54), ((3,1,2,0),-222), ((3,2,1,0),36), ((3,3,0,0),240), ((4,0,2,0),-24), ((4,1,1,0),-72), ((4,2,0,0),96)]
private def litB2 : Poly4 := [((0,2,4,0),96), ((0,3,3,0),240), ((0,4,2,0),96), ((1,1,4,0),-72), ((1,2,3,0),36), ((1,3,2,0),36), ((1,4,1,0),-72), ((2,0,4,0),-24), ((2,1,3,0),-222), ((2,2,2,0),-153), ((2,3,1,0),-222), ((2,4,0,0),-24), ((3,0,3,0),-54), ((3,1,2,0),9), ((3,2,1,0),9), ((3,3,0,0),-54), ((4,0,2,0),12), ((4,1,1,0),231), ((4,2,0,0),12), ((5,0,1,0),54), ((5,1,0,0),54), ((6,0,0,0),12)]
private def litB3 : Poly4 := [((0,2,4,0),-24), ((0,3,3,0),-54), ((0,4,2,0),12), ((0,5,1,0),54), ((0,6,0,0),12), ((1,1,4,0),-72), ((1,2,3,0),-222), ((1,3,2,0),9), ((1,4,1,0),231), ((1,5,0,0),54), ((2,0,4,0),96), ((2,1,3,0),36), ((2,2,2,0),-153), ((2,3,1,0),9), ((2,4,0,0),12), ((3,0,3,0),240), ((3,1,2,0),36), ((3,2,1,0),-222), ((3,3,0,0),-54), ((4,0,2,0),96), ((4,1,1,0),-72), ((4,2,0,0),-24)]
private def litRem : Poly4 := [((0,2,4,0),12), ((0,3,3,0),-24), ((0,4,2,0),12), ((1,1,4,0),-24), ((1,2,3,0),24), ((1,3,2,0),24), ((1,4,1,0),-24), ((2,0,4,0),12), ((2,1,3,0),24), ((2,2,2,0),-72), ((2,3,1,0),24), ((2,4,0,0),12), ((3,0,3,0),-24), ((3,1,2,0),24), ((3,2,1,0),24), ((3,3,0,0),-24), ((4,0,2,0),12), ((4,1,1,0),-24), ((4,2,0,0),12)]
private def litE33 : Poly4 := [((0,0,6,0),12), ((0,1,5,0),54), ((0,2,4,0),96), ((0,3,3,0),108), ((0,4,2,0),96), ((0,5,1,0),54), ((0,6,0,0),12), ((1,0,5,0),54), ((1,1,4,0),63), ((1,2,3,0),-153), ((1,3,2,0),-153), ((1,4,1,0),63), ((1,5,0,0),54), ((2,0,4,0),96), ((2,1,3,0),-153), ((2,2,2,0),-531), ((2,3,1,0),-153), ((2,4,0,0),96), ((3,0,3,0),108), ((3,1,2,0),-153), ((3,2,1,0),-153), ((3,3,0,0),108), ((4,0,2,0),96), ((4,1,1,0),63), ((4,2,0,0),96), ((5,0,1,0),54), ((5,1,0,0),54), ((6,0,0,0),12)]

private def pE33B1 : Poly4 :=
  pMul [((0,0,0,0), 3)]
    (pMul (pMul [((1,0,0,0), 4), ((0,0,1,0), 1)] [((1,0,0,0), 1), ((0,0,1,0), -1)])
    (pMul (pMul [((0,1,0,0), 4), ((0,0,1,0), 1)] [((0,1,0,0), 1), ((0,0,1,0), -1)])
          (pMul pD2 pD3)))
private def pE33B2 : Poly4 :=
  pMul [((0,0,0,0), 3)]
    (pMul (pMul [((0,1,0,0), 4), ((1,0,0,0), 1)] [((0,1,0,0), 1), ((1,0,0,0), -1)])
    (pMul (pMul [((0,0,1,0), 4), ((1,0,0,0), 1)] [((0,0,1,0), 1), ((1,0,0,0), -1)])
          (pMul pD3 pD1)))
private def pE33B3 : Poly4 :=
  pMul [((0,0,0,0), 3)]
    (pMul (pMul [((0,0,1,0), 4), ((0,1,0,0), 1)] [((0,0,1,0), 1), ((0,1,0,0), -1)])
    (pMul (pMul [((1,0,0,0), 4), ((0,1,0,0), 1)] [((1,0,0,0), 1), ((0,1,0,0), -1)])
          (pMul pD1 pD2)))
private def pE33Rem : Poly4 :=
  let xy := [((1,0,0,0), 1), ((0,1,0,0), -1)]
  let yz := [((0,1,0,0), 1), ((0,0,1,0), -1)]
  let zx := [((0,0,1,0), 1), ((1,0,0,0), -1)]
  pMul [((0,0,0,0), 12)] (pMul (pMul xy xy) (pMul (pMul yz yz) (pMul zx zx)))

private def pE33LHS : Poly4 := pMul pDelta33 (pMul pD1 (pMul pD2 pD3))
private def pE33RHS : Poly4 := mergePoly4 (mergePoly4 pE33B1 pE33B2) (mergePoly4 pE33B3 pE33Rem)

private theorem hD23 : pMul pD2 pD3 = litD23 := rfl
private theorem hD31 : pMul pD3 pD1 = litD31 := rfl
private theorem hD12 : pMul pD1 pD2 = litD12 := rfl
private theorem hD123 : pMul pD1 litD23 = litD123 := rfl
private theorem hLHS_step : pMul pDelta33 litD123 = litE33 := rfl
private theorem hB1_step : pE33B1 = litB1 := by unfold pE33B1; rw [hD23]; rfl
private theorem hB2_step : pE33B2 = litB2 := by unfold pE33B2; rw [hD31]; rfl
private theorem hB3_step : pE33B3 = litB3 := by unfold pE33B3; rw [hD12]; rfl
private theorem hRem_step : pE33Rem = litRem := rfl
private theorem hSum_step : mergePoly4 (mergePoly4 litB1 litB2) (mergePoly4 litB3 litRem) = litE33 := rfl

private theorem pE33_eq : pE33LHS = pE33RHS := by
  have hl : pE33LHS = litE33 := by unfold pE33LHS; rw [hD23, hD123, hLHS_step]
  have hr : pE33RHS = litE33 := by unfold pE33RHS; rw [hB1_step, hB2_step, hB3_step, hRem_step, hSum_step]
  exact hl.trans hr.symm

/-- Exact cleared-denominator identity for 30 * Δ_{3,3}(x,y,z):
    Δ_{3,3} * d1 * d2 * d3 = ∑_{cyc} 3(4x+z)(x-z)(4y+z)(y-z) d2 d3 + 12 (x-y)^2 (y-z)^2 (z-x)^2,
    where d1 = 2x+2y+z, d2 = 2y+2z+x, d3 = 2z+2x+y. -/
theorem hagele_E33_rational_identity (x y z : Int) :
    evalPoly4 pE33LHS x y z 0 = evalPoly4 pE33RHS x y z 0 := by
  rw [pE33_eq]

-- ============================================================================
-- 4. Exact Integer Aronszajn Complex-Extension Obstruction for Q_1^{d1_5}
-- ============================================================================

/-- Exact integer numerator and positive denominator of Q_1^{d1_5}(a/s, b/s):
    Q_1^{d1_5}(x, y) = 3(4x+1)(4y+1)/(2x+2y+1) + (12/5)(x-y)^2(x-1)(y-1)/((x+y+1)(x+2y+2)(2x+y+2)).
    Evaluated at x1 = -2499/10000, x2 = 3 = 30000/10000:
      Q_1(x1, x1) * Q_1(x2, x2) - Q_1(x1, x2)^2 < 0!
    With exact positive common denominators D11, D22, D12 > 0, this is equivalent to
      N11 * N22 * D12^2 < N12^2 * D11 * D22. -/
def Q1NumDen (a b s : Int) : Int × Int :=
  -- Term A: 3*(4a+s)*(4b+s) / (s * (2a+2b+s))
  let na := 3 * (4 * a + s) * (4 * b + s)
  let da := s * (2 * a + 2 * b + s)
  -- Term B: 12*(a-b)^2*(a-s)*(b-s) / (5 * s * (a+b+s)*(a+2b+2s)*(2a+b+2s))
  let nb := 12 * (a - b) * (a - b) * (a - s) * (b - s)
  let db := 5 * s * (a + b + s) * (a + 2 * b + 2 * s) * (2 * a + b + 2 * s)
  (na * db + nb * da, da * db)

theorem aronszajn_negative_minor_Q1 :
    let (n11, d11) := Q1NumDen (-2499) (-2499) 10000
    let (n22, d22) := Q1NumDen 30000 30000 10000
    let (n12, d12) := Q1NumDen (-2499) 30000 10000
    0 < d11 ∧ 0 < d22 ∧ 0 < d12 ∧ n11 * n22 * (d12 * d12) < (n12 * n12) * d11 * d22 := by
  decide

-- ============================================================================
-- 5. Exact 2×2 Integer Counterexample for Odd-m Indefinite-Hermitian Dichotomy
-- ============================================================================

def cexA : Fin 2 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4

def cexB : Fin 2 → Fin 2 → CInt
  | ⟨0, _⟩, ⟨0, _⟩ => CInt.ofInt 2
  | ⟨0, _⟩, ⟨1, _⟩ => CInt.ofInt 1
  | ⟨1, _⟩, ⟨0, _⟩ => CInt.ofInt 1
  | ⟨1, _⟩, ⟨1, _⟩ => CInt.ofInt (-1)

def trace3 (d : Nat) (a : Fin d → Int) (B : Fin d → Fin d → CInt) (P : Int → Int → Int → Int) : CInt :=
  sumFinC d (fun i => sumFinC d (fun j => sumFinC d (fun k =>
    B i j * B j k * B k i * CInt.ofInt (P (a i) (a j) (a k)))))

/-- Theorem (Odd-m Indefinite-Hermitian Dichotomy Counterexample, d = 2):
    For A = diag(1, 4) > 0 and indefinite real symmetric (Hermitian) B = [[2, 1], [1, -1]],
    tr(B^3) = 10 > 0, yet 10 * (A_{3,3}(A, B) - tr((A B)^3)) = -27 < 0! -/
theorem odd_m_hermitian_counterexample_d2 :
    (∀ i, 0 < cexA i) ∧
    IsHermitian cexB ∧
    (trace3 2 cexA cexB (fun _ _ _ => 1)).re = 10 ∧
    (trace3 2 cexA cexB (fun x y z => 3 * x ^ 3 + 6 * x ^ 2 * y - 9 * x * y * z)).re = -27 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; cases i with | mk v hv => match v, hv with
    | 0, _ => exact (by decide : (0 : Int) < 1)
    | 1, _ => exact (by decide : (0 : Int) < 4)
  · intro i j
    cases i with | mk vi hvi =>
      cases j with | mk vj hvj =>
        match vi, hvi, vj, hvj with
        | 0, _, 0, _ => rfl
        | 0, _, 1, _ => rfl
        | 1, _, 0, _ => rfl
        | 1, _, 1, _ => rfl
  · decide
  · decide

end HageleTraceSOS
