import HageleTraceSOS.GramBlock

/-! # Direct Exact-Integer Gram Certificate for E24 (L = 32, 4 strictly PD blocks) -/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace HageleTraceSOS

def target_E24 : Poly4 := [((0,0,0,4),1), ((0,0,2,2),1), ((0,0,4,0),1), ((0,2,0,2),1), ((0,2,2,0),1), ((0,4,0,0),1), ((2,0,0,2),1), ((2,0,2,0),1), ((2,2,0,0),1), ((4,0,0,0),1), ((1,1,1,1),-10)]
def denomL_E24 : Int := 32

-- --- Block 0 (w(0,0)b0S): q=2, wt=(0,0), S=2 ---
private def vs_E24_b0 : Fin 2 → Poly3 :=
  fun i => ([[((2,0,0),-1), ((0,2,0),2), ((0,0,2),-1)], [((2,0,0),-1), ((1,0,1),2), ((0,0,2),-1)]] : List Poly3).getD i.val []
private def G_E24_b0 : Fin 2 → Fin 2 → Int :=
  fun i j => (([[3, -5], [-5, 14]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E24_b0 : Fin 2 → Fin 2 → Int :=
  fun i j => (([[3, -6], [0, 4]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E24_b0 : Fin 2 → Fin 2 → Int :=
  fun i j => (([[3, -2], [-2, 4]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E24_b0 : (0 : Int) < 2 := by decide
private theorem hSym_E24_b0 : ∀ p1 p2 : Fin 2, E_E24_b0 p1 p2 = E_E24_b0 p2 p1 := by decide
private theorem hDom_E24_b0 : ∀ p1 : Fin 2, sumFinInt 2 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E24_b0 p1 p2 then E_E24_b0 p1 p2 else -E_E24_b0 p1 p2)) ≤ E_E24_b0 p1 p1 := by decide
private theorem hDecomp_E24_b0 : ∀ p1 p2 : Fin 2, (2 * 2) * G_E24_b0 p1 p2 = sumFinInt 2 (fun m => R_E24_b0 m p1 * R_E24_b0 m p2) + E_E24_b0 p1 p2 := by decide
private def blkPoly_E24_b0 : Poly4 := gramBlockPoly 2 0 0 vs_E24_b0 G_E24_b0
private def blkLit_E24_b0 : Poly4 := [((0,0,0,4),28), ((0,0,2,2),32), ((0,0,4,0),28), ((0,1,0,3),-144), ((0,1,2,1),-80), ((0,2,0,2),328), ((0,2,2,0),32), ((0,3,0,1),-144), ((0,4,0,0),28), ((1,0,1,2),-80), ((1,0,3,0),-144), ((1,2,1,0),-80), ((2,0,0,2),32), ((2,0,2,0),328), ((2,1,0,1),-80), ((2,2,0,0),32), ((3,0,1,0),-144), ((4,0,0,0),28)]
private def rowVec_E24_b0 : Fin 2 → Poly4 := fun i => ([[((0,0,2,2),-6), ((0,0,4,0),-2), ((0,2,0,2),12), ((0,2,2,0),4), ((1,0,3,0),10), ((1,2,1,0),-20), ((2,0,0,2),-6), ((2,0,2,0),-4), ((2,2,0,0),4), ((3,0,1,0),10), ((4,0,0,0),-2)], [((0,0,2,2),10), ((0,0,4,0),9), ((1,0,1,2),-20), ((1,0,3,0),-46), ((2,0,0,2),10), ((2,0,2,0),74), ((3,0,1,0),-46), ((4,0,0,0),9)]] : List Poly4).getD i.val []
private theorem hRow_E24_b0_0 : sumFinPoly4 2 (fun p2 => pScale (G_E24_b0 ⟨0, by decide⟩ p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E24_b0 ⟨0, by decide⟩)) (liftW (vs_E24_b0 p2))))) = rowVec_E24_b0 ⟨0, by decide⟩ := rfl
private theorem hRow_E24_b0_1 : sumFinPoly4 2 (fun p2 => pScale (G_E24_b0 ⟨1, by decide⟩ p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E24_b0 ⟨1, by decide⟩)) (liftW (vs_E24_b0 p2))))) = rowVec_E24_b0 ⟨1, by decide⟩ := rfl
private def innerLit_E24_b0 : Poly4 := [((0,0,2,2),4), ((0,0,4,0),7), ((0,2,0,2),12), ((0,2,2,0),4), ((1,0,1,2),-20), ((1,0,3,0),-36), ((1,2,1,0),-20), ((2,0,0,2),4), ((2,0,2,0),70), ((2,2,0,0),4), ((3,0,1,0),-36), ((4,0,0,0),7)]
private theorem hInnerMerge_E24_b0 : sumFinPoly4 2 rowVec_E24_b0 = innerLit_E24_b0 := rfl
private theorem hInner_E24_b0 : sumFinPoly4 2 (fun p1 => sumFinPoly4 2 (fun p2 => pScale (G_E24_b0 p1 p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E24_b0 p1)) (liftW (vs_E24_b0 p2)))))) = innerLit_E24_b0 := by
  have hrows : ∀ p1 : Fin 2, sumFinPoly4 2 (fun p2 => pScale (G_E24_b0 p1 p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E24_b0 p1)) (liftW (vs_E24_b0 p2))))) = rowVec_E24_b0 p1 := by
    intro ⟨v, hv⟩; match v, hv with
    | 0, _ => exact hRow_E24_b0_0
    | 1, _ => exact hRow_E24_b0_1
  rw [sumFinPoly4_congr 2 _ _ hrows, hInnerMerge_E24_b0]
private def permLit_E24_b0_0 : Poly4 := [((0,0,2,2),4), ((0,0,4,0),7), ((0,2,0,2),12), ((0,2,2,0),4), ((1,0,1,2),-20), ((1,0,3,0),-36), ((1,2,1,0),-20), ((2,0,0,2),4), ((2,0,2,0),70), ((2,2,0,0),4), ((3,0,1,0),-36), ((4,0,0,0),7)]
private theorem hPerm_E24_b0_0 : canon innerLit_E24_b0 = permLit_E24_b0_0 := rfl
private def permLit_E24_b0_1 : Poly4 := [((0,0,0,4),7), ((0,0,2,2),4), ((0,1,0,3),-36), ((0,1,2,1),-20), ((0,2,0,2),70), ((0,2,2,0),4), ((0,3,0,1),-36), ((0,4,0,0),7), ((2,0,0,2),4), ((2,0,2,0),12), ((2,1,0,1),-20), ((2,2,0,0),4)]
private theorem hPerm_E24_b0_1 : canon (permPoly4 (fun (a,b,c,d) => (d,a,b,c)) innerLit_E24_b0) = permLit_E24_b0_1 := rfl
private def permLit_E24_b0_2 : Poly4 := [((0,0,2,2),4), ((0,0,4,0),7), ((0,2,0,2),12), ((0,2,2,0),4), ((1,0,1,2),-20), ((1,0,3,0),-36), ((1,2,1,0),-20), ((2,0,0,2),4), ((2,0,2,0),70), ((2,2,0,0),4), ((3,0,1,0),-36), ((4,0,0,0),7)]
private theorem hPerm_E24_b0_2 : canon (permPoly4 (fun (a,b,c,d) => (c,d,a,b)) innerLit_E24_b0) = permLit_E24_b0_2 := rfl
private def permLit_E24_b0_3 : Poly4 := [((0,0,0,4),7), ((0,0,2,2),4), ((0,1,0,3),-36), ((0,1,2,1),-20), ((0,2,0,2),70), ((0,2,2,0),4), ((0,3,0,1),-36), ((0,4,0,0),7), ((2,0,0,2),4), ((2,0,2,0),12), ((2,1,0,1),-20), ((2,2,0,0),4)]
private theorem hPerm_E24_b0_3 : canon (permPoly4 (fun (a,b,c,d) => (b,c,d,a)) innerLit_E24_b0) = permLit_E24_b0_3 := rfl
private def permLit_E24_b0_4 : Poly4 := [((0,0,2,2),4), ((0,0,4,0),7), ((0,2,0,2),12), ((0,2,2,0),4), ((1,0,1,2),-20), ((1,0,3,0),-36), ((1,2,1,0),-20), ((2,0,0,2),4), ((2,0,2,0),70), ((2,2,0,0),4), ((3,0,1,0),-36), ((4,0,0,0),7)]
private theorem hPerm_E24_b0_4 : canon (permPoly4 (fun (a,b,c,d) => (a,d,c,b)) innerLit_E24_b0) = permLit_E24_b0_4 := rfl
private def permLit_E24_b0_5 : Poly4 := [((0,0,0,4),7), ((0,0,2,2),4), ((0,1,0,3),-36), ((0,1,2,1),-20), ((0,2,0,2),70), ((0,2,2,0),4), ((0,3,0,1),-36), ((0,4,0,0),7), ((2,0,0,2),4), ((2,0,2,0),12), ((2,1,0,1),-20), ((2,2,0,0),4)]
private theorem hPerm_E24_b0_5 : canon (permPoly4 (fun (a,b,c,d) => (d,c,b,a)) innerLit_E24_b0) = permLit_E24_b0_5 := rfl
private def permLit_E24_b0_6 : Poly4 := [((0,0,2,2),4), ((0,0,4,0),7), ((0,2,0,2),12), ((0,2,2,0),4), ((1,0,1,2),-20), ((1,0,3,0),-36), ((1,2,1,0),-20), ((2,0,0,2),4), ((2,0,2,0),70), ((2,2,0,0),4), ((3,0,1,0),-36), ((4,0,0,0),7)]
private theorem hPerm_E24_b0_6 : canon (permPoly4 (fun (a,b,c,d) => (c,b,a,d)) innerLit_E24_b0) = permLit_E24_b0_6 := rfl
private def permLit_E24_b0_7 : Poly4 := [((0,0,0,4),7), ((0,0,2,2),4), ((0,1,0,3),-36), ((0,1,2,1),-20), ((0,2,0,2),70), ((0,2,2,0),4), ((0,3,0,1),-36), ((0,4,0,0),7), ((2,0,0,2),4), ((2,0,2,0),12), ((2,1,0,1),-20), ((2,2,0,0),4)]
private theorem hPerm_E24_b0_7 : canon (permPoly4 (fun (a,b,c,d) => (b,a,d,c)) innerLit_E24_b0) = permLit_E24_b0_7 := rfl
private theorem hD4Merge_E24_b0 : mergePoly4 (mergePoly4 (mergePoly4 permLit_E24_b0_0 permLit_E24_b0_1) (mergePoly4 permLit_E24_b0_2 permLit_E24_b0_3)) (mergePoly4 (mergePoly4 permLit_E24_b0_4 permLit_E24_b0_5) (mergePoly4 permLit_E24_b0_6 permLit_E24_b0_7)) = blkLit_E24_b0 := rfl
private theorem hD4_E24_b0 : pD4Sum innerLit_E24_b0 = blkLit_E24_b0 :=
  pD4Sum_eq_of_perms innerLit_E24_b0 permLit_E24_b0_0 permLit_E24_b0_1 permLit_E24_b0_2 permLit_E24_b0_3 permLit_E24_b0_4 permLit_E24_b0_5 permLit_E24_b0_6 permLit_E24_b0_7 blkLit_E24_b0 hPerm_E24_b0_0 hPerm_E24_b0_1 hPerm_E24_b0_2 hPerm_E24_b0_3 hPerm_E24_b0_4 hPerm_E24_b0_5 hPerm_E24_b0_6 hPerm_E24_b0_7 hD4Merge_E24_b0
private theorem hBlk_E24_b0 : blkPoly_E24_b0 = blkLit_E24_b0 := by
  unfold blkPoly_E24_b0 gramBlockPoly; rw [hInner_E24_b0, hD4_E24_b0]

-- --- Block 1 (w(0,0)b0A): q=1, wt=(0,0), S=1 ---
private def vs_E24_b1 : Fin 1 → Poly3 :=
  fun i => ([[((2,0,0),-1), ((0,0,2),1)]] : List Poly3).getD i.val []
private def G_E24_b1 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[1]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E24_b1 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[1]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E24_b1 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[0]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E24_b1 : (0 : Int) < 1 := by decide
private theorem hSym_E24_b1 : ∀ p1 p2 : Fin 1, E_E24_b1 p1 p2 = E_E24_b1 p2 p1 := by decide
private theorem hDom_E24_b1 : ∀ p1 : Fin 1, sumFinInt 1 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E24_b1 p1 p2 then E_E24_b1 p1 p2 else -E_E24_b1 p1 p2)) ≤ E_E24_b1 p1 p1 := by decide
private theorem hDecomp_E24_b1 : ∀ p1 p2 : Fin 1, (1 * 1) * G_E24_b1 p1 p2 = sumFinInt 1 (fun m => R_E24_b1 m p1 * R_E24_b1 m p2) + E_E24_b1 p1 p2 := by decide
private def blkPoly_E24_b1 : Poly4 := gramBlockPoly 1 0 0 vs_E24_b1 G_E24_b1
private def blkLit_E24_b1 : Poly4 := [((0,0,0,4),4), ((0,0,4,0),4), ((0,2,0,2),-8), ((0,4,0,0),4), ((2,0,2,0),-8), ((4,0,0,0),4)]
private theorem hBlk_E24_b1 : blkPoly_E24_b1 = blkLit_E24_b1 := rfl

-- --- Block 2 (w(0,0)b1A): q=1, wt=(0,0), S=1 ---
private def vs_E24_b2 : Fin 1 → Poly3 :=
  fun i => ([[((1,1,0),-1), ((0,1,1),1)]] : List Poly3).getD i.val []
private def G_E24_b2 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[20]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E24_b2 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[3]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E24_b2 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[11]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E24_b2 : (0 : Int) < 1 := by decide
private theorem hSym_E24_b2 : ∀ p1 p2 : Fin 1, E_E24_b2 p1 p2 = E_E24_b2 p2 p1 := by decide
private theorem hDom_E24_b2 : ∀ p1 : Fin 1, sumFinInt 1 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E24_b2 p1 p2 then E_E24_b2 p1 p2 else -E_E24_b2 p1 p2)) ≤ E_E24_b2 p1 p1 := by decide
private theorem hDecomp_E24_b2 : ∀ p1 p2 : Fin 1, (1 * 1) * G_E24_b2 p1 p2 = sumFinInt 1 (fun m => R_E24_b2 m p1 * R_E24_b2 m p2) + E_E24_b2 p1 p2 := by decide
private def blkPoly_E24_b2 : Poly4 := gramBlockPoly 1 0 0 vs_E24_b2 G_E24_b2
private def blkLit_E24_b2 : Poly4 := [((0,1,2,1),80), ((1,0,1,2),80), ((1,1,1,1),-320), ((1,2,1,0),80), ((2,1,0,1),80)]
private theorem hBlk_E24_b2 : blkPoly_E24_b2 = blkLit_E24_b2 := rfl

-- --- Block 3 (w(1,1)b0A): q=1, wt=(1,1), S=1 ---
private def vs_E24_b3 : Fin 1 → Poly3 :=
  fun i => ([[((1,0,0),-1), ((0,0,1),1)]] : List Poly3).getD i.val []
private def G_E24_b3 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[36]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E24_b3 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[4]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E24_b3 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[20]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E24_b3 : (0 : Int) < 1 := by decide
private theorem hSym_E24_b3 : ∀ p1 p2 : Fin 1, E_E24_b3 p1 p2 = E_E24_b3 p2 p1 := by decide
private theorem hDom_E24_b3 : ∀ p1 : Fin 1, sumFinInt 1 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E24_b3 p1 p2 then E_E24_b3 p1 p2 else -E_E24_b3 p1 p2)) ≤ E_E24_b3 p1 p1 := by decide
private theorem hDecomp_E24_b3 : ∀ p1 p2 : Fin 1, (1 * 1) * G_E24_b3 p1 p2 = sumFinInt 1 (fun m => R_E24_b3 m p1 * R_E24_b3 m p2) + E_E24_b3 p1 p2 := by decide
private def blkPoly_E24_b3 : Poly4 := gramBlockPoly 1 1 1 vs_E24_b3 G_E24_b3
private def blkLit_E24_b3 : Poly4 := [((0,1,0,3),144), ((0,2,0,2),-288), ((0,3,0,1),144), ((1,0,3,0),144), ((2,0,2,0),-288), ((3,0,1,0),144)]
private theorem hBlk_E24_b3 : blkPoly_E24_b3 = blkLit_E24_b3 := rfl

private def blocks_E24 : List Poly4 := [blkPoly_E24_b0, blkPoly_E24_b1, blkPoly_E24_b2, blkPoly_E24_b3]
private theorem hMerge_E24 : canon (pScale denomL_E24 target_E24) = mergePoly4List [blkLit_E24_b0, blkLit_E24_b1, blkLit_E24_b2, blkLit_E24_b3] := rfl
private theorem hCert_E24 : canon (pScale denomL_E24 target_E24) = mergePoly4List blocks_E24 := by
  unfold blocks_E24
  rw [hBlk_E24_b0, hBlk_E24_b1, hBlk_E24_b2, hBlk_E24_b3]
  exact hMerge_E24
private theorem hL_pos_E24 : 0 < denomL_E24 := by decide

/-- Hägele's E_{2,4}^{Herm}: all d >= 1, A = diag(a_i^2) >= 0, all indefinite Hermitian B = B^*. -/
theorem hagele_E24_herm_all_dim (d : Nat) (a : Fin d → Int) (ha : ∀ i, 0 ≤ a i)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B) :
    0 ≤ (trace4 d a B (evalPoly4 target_E24)).re := by
  apply master_trace4_ineq_from_blocks denomL_E24 hL_pos_E24 target_E24 blocks_E24 hCert_E24 d a B
  intro p hp
  simp only [blocks_E24, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact trace4_gramBlockPoly_nonneg 2 0 0 vs_E24_b0 _ hS_E24_b0 G_E24_b0 R_E24_b0 E_E24_b0 hSym_E24_b0 hDom_E24_b0 hDecomp_E24_b0 d a ha B hB
  · exact trace4_gramBlockPoly_nonneg 1 0 0 vs_E24_b1 _ hS_E24_b1 G_E24_b1 R_E24_b1 E_E24_b1 hSym_E24_b1 hDom_E24_b1 hDecomp_E24_b1 d a ha B hB
  · exact trace4_gramBlockPoly_nonneg 1 0 0 vs_E24_b2 _ hS_E24_b2 G_E24_b2 R_E24_b2 E_E24_b2 hSym_E24_b2 hDom_E24_b2 hDecomp_E24_b2 d a ha B hB
  · exact trace4_gramBlockPoly_nonneg 1 1 1 vs_E24_b3 _ hS_E24_b3 G_E24_b3 R_E24_b3 E_E24_b3 hSym_E24_b3 hDom_E24_b3 hDecomp_E24_b3 d a ha B hB

end HageleTraceSOS
