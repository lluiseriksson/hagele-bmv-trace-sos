import HageleTraceSOS.GramBlock

/-! # Direct Exact-Integer Gram Certificate for E14 (L = 32, 4 strictly PD blocks) -/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace HageleTraceSOS

def target_E14 : Poly4 := [((0,0,0,4),1), ((0,0,4,0),1), ((0,4,0,0),1), ((4,0,0,0),1), ((1,1,1,1),-4)]
def denomL_E14 : Int := 32

-- --- Block 0 (w(0,0)b0S): q=2, wt=(0,0), S=1 ---
private def vs_E14_b0 : Fin 2 → Poly3 :=
  fun i => ([[((2,0,0),-1), ((0,2,0),2), ((0,0,2),-1)], [((2,0,0),-1), ((1,0,1),2), ((0,0,2),-1)]] : List Poly3).getD i.val []
private def G_E14_b0 : Fin 2 → Fin 2 → Int :=
  fun i j => (([[2, -2], [-2, 5]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E14_b0 : Fin 2 → Fin 2 → Int :=
  fun i j => (([[1, -2], [0, 1]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E14_b0 : Fin 2 → Fin 2 → Int :=
  fun i j => (([[1, 0], [0, 0]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E14_b0 : (0 : Int) < 1 := by decide
private theorem hSym_E14_b0 : ∀ p1 p2 : Fin 2, E_E14_b0 p1 p2 = E_E14_b0 p2 p1 := by decide
private theorem hDom_E14_b0 : ∀ p1 : Fin 2, sumFinInt 2 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E14_b0 p1 p2 then E_E14_b0 p1 p2 else -E_E14_b0 p1 p2)) ≤ E_E14_b0 p1 p1 := by decide
private theorem hDecomp_E14_b0 : ∀ p1 p2 : Fin 2, (1 * 1) * G_E14_b0 p1 p2 = sumFinInt 2 (fun m => R_E14_b0 m p1 * R_E14_b0 m p2) + E_E14_b0 p1 p2 := by decide
private def blkPoly_E14_b0 : Poly4 := gramBlockPoly 2 0 0 vs_E14_b0 G_E14_b0
private def blkLit_E14_b0 : Poly4 := [((0,0,0,4),12), ((0,0,4,0),12), ((0,1,0,3),-48), ((0,1,2,1),-32), ((0,2,0,2),136), ((0,3,0,1),-48), ((0,4,0,0),12), ((1,0,1,2),-32), ((1,0,3,0),-48), ((1,2,1,0),-32), ((2,0,2,0),136), ((2,1,0,1),-32), ((3,0,1,0),-48), ((4,0,0,0),12)]
private def rowVec_E14_b0 : Fin 2 → Poly4 := fun i => ([[((0,0,2,2),-4), ((0,2,0,2),8), ((1,0,3,0),4), ((1,2,1,0),-8), ((2,0,0,2),-4), ((3,0,1,0),4)], [((0,0,2,2),4), ((0,0,4,0),3), ((1,0,1,2),-8), ((1,0,3,0),-16), ((2,0,0,2),4), ((2,0,2,0),26), ((3,0,1,0),-16), ((4,0,0,0),3)]] : List Poly4).getD i.val []
private theorem hRow_E14_b0_0 : sumFinPoly4 2 (fun p2 => pScale (G_E14_b0 ⟨0, by decide⟩ p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E14_b0 ⟨0, by decide⟩)) (liftW (vs_E14_b0 p2))))) = rowVec_E14_b0 ⟨0, by decide⟩ := rfl
private theorem hRow_E14_b0_1 : sumFinPoly4 2 (fun p2 => pScale (G_E14_b0 ⟨1, by decide⟩ p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E14_b0 ⟨1, by decide⟩)) (liftW (vs_E14_b0 p2))))) = rowVec_E14_b0 ⟨1, by decide⟩ := rfl
private def innerLit_E14_b0 : Poly4 := [((0,0,4,0),3), ((0,2,0,2),8), ((1,0,1,2),-8), ((1,0,3,0),-12), ((1,2,1,0),-8), ((2,0,2,0),26), ((3,0,1,0),-12), ((4,0,0,0),3)]
private theorem hInnerMerge_E14_b0 : sumFinPoly4 2 rowVec_E14_b0 = innerLit_E14_b0 := rfl
private theorem hInner_E14_b0 : sumFinPoly4 2 (fun p1 => sumFinPoly4 2 (fun p2 => pScale (G_E14_b0 p1 p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E14_b0 p1)) (liftW (vs_E14_b0 p2)))))) = innerLit_E14_b0 := by
  have hrows : ∀ p1 : Fin 2, sumFinPoly4 2 (fun p2 => pScale (G_E14_b0 p1 p2) (pMul [((0, 0, 0, 0), 1)] (pMul (liftY (vs_E14_b0 p1)) (liftW (vs_E14_b0 p2))))) = rowVec_E14_b0 p1 := by
    intro ⟨v, hv⟩; match v, hv with
    | 0, _ => exact hRow_E14_b0_0
    | 1, _ => exact hRow_E14_b0_1
  rw [sumFinPoly4_congr 2 _ _ hrows, hInnerMerge_E14_b0]
private def permLit_E14_b0_0 : Poly4 := [((0,0,4,0),3), ((0,2,0,2),8), ((1,0,1,2),-8), ((1,0,3,0),-12), ((1,2,1,0),-8), ((2,0,2,0),26), ((3,0,1,0),-12), ((4,0,0,0),3)]
private theorem hPerm_E14_b0_0 : canon innerLit_E14_b0 = permLit_E14_b0_0 := rfl
private def permLit_E14_b0_1 : Poly4 := [((0,0,0,4),3), ((0,1,0,3),-12), ((0,1,2,1),-8), ((0,2,0,2),26), ((0,3,0,1),-12), ((0,4,0,0),3), ((2,0,2,0),8), ((2,1,0,1),-8)]
private theorem hPerm_E14_b0_1 : canon (permPoly4 (fun (a,b,c,d) => (d,a,b,c)) innerLit_E14_b0) = permLit_E14_b0_1 := rfl
private def permLit_E14_b0_2 : Poly4 := [((0,0,4,0),3), ((0,2,0,2),8), ((1,0,1,2),-8), ((1,0,3,0),-12), ((1,2,1,0),-8), ((2,0,2,0),26), ((3,0,1,0),-12), ((4,0,0,0),3)]
private theorem hPerm_E14_b0_2 : canon (permPoly4 (fun (a,b,c,d) => (c,d,a,b)) innerLit_E14_b0) = permLit_E14_b0_2 := rfl
private def permLit_E14_b0_3 : Poly4 := [((0,0,0,4),3), ((0,1,0,3),-12), ((0,1,2,1),-8), ((0,2,0,2),26), ((0,3,0,1),-12), ((0,4,0,0),3), ((2,0,2,0),8), ((2,1,0,1),-8)]
private theorem hPerm_E14_b0_3 : canon (permPoly4 (fun (a,b,c,d) => (b,c,d,a)) innerLit_E14_b0) = permLit_E14_b0_3 := rfl
private def permLit_E14_b0_4 : Poly4 := [((0,0,4,0),3), ((0,2,0,2),8), ((1,0,1,2),-8), ((1,0,3,0),-12), ((1,2,1,0),-8), ((2,0,2,0),26), ((3,0,1,0),-12), ((4,0,0,0),3)]
private theorem hPerm_E14_b0_4 : canon (permPoly4 (fun (a,b,c,d) => (a,d,c,b)) innerLit_E14_b0) = permLit_E14_b0_4 := rfl
private def permLit_E14_b0_5 : Poly4 := [((0,0,0,4),3), ((0,1,0,3),-12), ((0,1,2,1),-8), ((0,2,0,2),26), ((0,3,0,1),-12), ((0,4,0,0),3), ((2,0,2,0),8), ((2,1,0,1),-8)]
private theorem hPerm_E14_b0_5 : canon (permPoly4 (fun (a,b,c,d) => (d,c,b,a)) innerLit_E14_b0) = permLit_E14_b0_5 := rfl
private def permLit_E14_b0_6 : Poly4 := [((0,0,4,0),3), ((0,2,0,2),8), ((1,0,1,2),-8), ((1,0,3,0),-12), ((1,2,1,0),-8), ((2,0,2,0),26), ((3,0,1,0),-12), ((4,0,0,0),3)]
private theorem hPerm_E14_b0_6 : canon (permPoly4 (fun (a,b,c,d) => (c,b,a,d)) innerLit_E14_b0) = permLit_E14_b0_6 := rfl
private def permLit_E14_b0_7 : Poly4 := [((0,0,0,4),3), ((0,1,0,3),-12), ((0,1,2,1),-8), ((0,2,0,2),26), ((0,3,0,1),-12), ((0,4,0,0),3), ((2,0,2,0),8), ((2,1,0,1),-8)]
private theorem hPerm_E14_b0_7 : canon (permPoly4 (fun (a,b,c,d) => (b,a,d,c)) innerLit_E14_b0) = permLit_E14_b0_7 := rfl
private theorem hD4Merge_E14_b0 : mergePoly4 (mergePoly4 (mergePoly4 permLit_E14_b0_0 permLit_E14_b0_1) (mergePoly4 permLit_E14_b0_2 permLit_E14_b0_3)) (mergePoly4 (mergePoly4 permLit_E14_b0_4 permLit_E14_b0_5) (mergePoly4 permLit_E14_b0_6 permLit_E14_b0_7)) = blkLit_E14_b0 := rfl
private theorem hD4_E14_b0 : pD4Sum innerLit_E14_b0 = blkLit_E14_b0 :=
  pD4Sum_eq_of_perms innerLit_E14_b0 permLit_E14_b0_0 permLit_E14_b0_1 permLit_E14_b0_2 permLit_E14_b0_3 permLit_E14_b0_4 permLit_E14_b0_5 permLit_E14_b0_6 permLit_E14_b0_7 blkLit_E14_b0 hPerm_E14_b0_0 hPerm_E14_b0_1 hPerm_E14_b0_2 hPerm_E14_b0_3 hPerm_E14_b0_4 hPerm_E14_b0_5 hPerm_E14_b0_6 hPerm_E14_b0_7 hD4Merge_E14_b0
private theorem hBlk_E14_b0 : blkPoly_E14_b0 = blkLit_E14_b0 := by
  unfold blkPoly_E14_b0 gramBlockPoly; rw [hInner_E14_b0, hD4_E14_b0]

-- --- Block 1 (w(0,0)b0A): q=1, wt=(0,0), S=1 ---
private def vs_E14_b1 : Fin 1 → Poly3 :=
  fun i => ([[((2,0,0),-1), ((0,0,2),1)]] : List Poly3).getD i.val []
private def G_E14_b1 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[5]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E14_b1 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[2]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E14_b1 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[1]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E14_b1 : (0 : Int) < 1 := by decide
private theorem hSym_E14_b1 : ∀ p1 p2 : Fin 1, E_E14_b1 p1 p2 = E_E14_b1 p2 p1 := by decide
private theorem hDom_E14_b1 : ∀ p1 : Fin 1, sumFinInt 1 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E14_b1 p1 p2 then E_E14_b1 p1 p2 else -E_E14_b1 p1 p2)) ≤ E_E14_b1 p1 p1 := by decide
private theorem hDecomp_E14_b1 : ∀ p1 p2 : Fin 1, (1 * 1) * G_E14_b1 p1 p2 = sumFinInt 1 (fun m => R_E14_b1 m p1 * R_E14_b1 m p2) + E_E14_b1 p1 p2 := by decide
private def blkPoly_E14_b1 : Poly4 := gramBlockPoly 1 0 0 vs_E14_b1 G_E14_b1
private def blkLit_E14_b1 : Poly4 := [((0,0,0,4),20), ((0,0,4,0),20), ((0,2,0,2),-40), ((0,4,0,0),20), ((2,0,2,0),-40), ((4,0,0,0),20)]
private theorem hBlk_E14_b1 : blkPoly_E14_b1 = blkLit_E14_b1 := rfl

-- --- Block 2 (w(0,0)b1A): q=1, wt=(0,0), S=1 ---
private def vs_E14_b2 : Fin 1 → Poly3 :=
  fun i => ([[((1,1,0),-1), ((0,1,1),1)]] : List Poly3).getD i.val []
private def G_E14_b2 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[8]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E14_b2 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[2]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E14_b2 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[4]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E14_b2 : (0 : Int) < 1 := by decide
private theorem hSym_E14_b2 : ∀ p1 p2 : Fin 1, E_E14_b2 p1 p2 = E_E14_b2 p2 p1 := by decide
private theorem hDom_E14_b2 : ∀ p1 : Fin 1, sumFinInt 1 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E14_b2 p1 p2 then E_E14_b2 p1 p2 else -E_E14_b2 p1 p2)) ≤ E_E14_b2 p1 p1 := by decide
private theorem hDecomp_E14_b2 : ∀ p1 p2 : Fin 1, (1 * 1) * G_E14_b2 p1 p2 = sumFinInt 1 (fun m => R_E14_b2 m p1 * R_E14_b2 m p2) + E_E14_b2 p1 p2 := by decide
private def blkPoly_E14_b2 : Poly4 := gramBlockPoly 1 0 0 vs_E14_b2 G_E14_b2
private def blkLit_E14_b2 : Poly4 := [((0,1,2,1),32), ((1,0,1,2),32), ((1,1,1,1),-128), ((1,2,1,0),32), ((2,1,0,1),32)]
private theorem hBlk_E14_b2 : blkPoly_E14_b2 = blkLit_E14_b2 := rfl

-- --- Block 3 (w(1,1)b0A): q=1, wt=(1,1), S=1 ---
private def vs_E14_b3 : Fin 1 → Poly3 :=
  fun i => ([[((1,0,0),-1), ((0,0,1),1)]] : List Poly3).getD i.val []
private def G_E14_b3 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[12]] : List (List Int)).getD i.val []).getD j.val 0
private def R_E14_b3 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[2]] : List (List Int)).getD i.val []).getD j.val 0
private def E_E14_b3 : Fin 1 → Fin 1 → Int :=
  fun i j => (([[8]] : List (List Int)).getD i.val []).getD j.val 0
private theorem hS_E14_b3 : (0 : Int) < 1 := by decide
private theorem hSym_E14_b3 : ∀ p1 p2 : Fin 1, E_E14_b3 p1 p2 = E_E14_b3 p2 p1 := by decide
private theorem hDom_E14_b3 : ∀ p1 : Fin 1, sumFinInt 1 (fun p2 => if p1 = p2 then 0 else (if 0 ≤ E_E14_b3 p1 p2 then E_E14_b3 p1 p2 else -E_E14_b3 p1 p2)) ≤ E_E14_b3 p1 p1 := by decide
private theorem hDecomp_E14_b3 : ∀ p1 p2 : Fin 1, (1 * 1) * G_E14_b3 p1 p2 = sumFinInt 1 (fun m => R_E14_b3 m p1 * R_E14_b3 m p2) + E_E14_b3 p1 p2 := by decide
private def blkPoly_E14_b3 : Poly4 := gramBlockPoly 1 1 1 vs_E14_b3 G_E14_b3
private def blkLit_E14_b3 : Poly4 := [((0,1,0,3),48), ((0,2,0,2),-96), ((0,3,0,1),48), ((1,0,3,0),48), ((2,0,2,0),-96), ((3,0,1,0),48)]
private theorem hBlk_E14_b3 : blkPoly_E14_b3 = blkLit_E14_b3 := rfl

private def blocks_E14 : List Poly4 := [blkPoly_E14_b0, blkPoly_E14_b1, blkPoly_E14_b2, blkPoly_E14_b3]
private theorem hMerge_E14 : canon (pScale denomL_E14 target_E14) = mergePoly4List [blkLit_E14_b0, blkLit_E14_b1, blkLit_E14_b2, blkLit_E14_b3] := rfl
private theorem hCert_E14 : canon (pScale denomL_E14 target_E14) = mergePoly4List blocks_E14 := by
  unfold blocks_E14
  rw [hBlk_E14_b0, hBlk_E14_b1, hBlk_E14_b2, hBlk_E14_b3]
  exact hMerge_E14
private theorem hL_pos_E14 : 0 < denomL_E14 := by decide

/-- Hägele's E_{1,4}^{Herm}: all d >= 1, A = diag(a_i^4) >= 0, all indefinite Hermitian B = B^*. -/
theorem hagele_E14_herm_all_dim (d : Nat) (a : Fin d → Int) (ha : ∀ i, 0 ≤ a i)
    (B : Fin d → Fin d → CInt) (hB : IsHermitian B) :
    0 ≤ (trace4 d a B (evalPoly4 target_E14)).re := by
  apply master_trace4_ineq_from_blocks denomL_E14 hL_pos_E14 target_E14 blocks_E14 hCert_E14 d a B
  intro p hp
  simp only [blocks_E14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact trace4_gramBlockPoly_nonneg 2 0 0 vs_E14_b0 _ hS_E14_b0 G_E14_b0 R_E14_b0 E_E14_b0 hSym_E14_b0 hDom_E14_b0 hDecomp_E14_b0 d a ha B hB
  · exact trace4_gramBlockPoly_nonneg 1 0 0 vs_E14_b1 _ hS_E14_b1 G_E14_b1 R_E14_b1 E_E14_b1 hSym_E14_b1 hDom_E14_b1 hDecomp_E14_b1 d a ha B hB
  · exact trace4_gramBlockPoly_nonneg 1 0 0 vs_E14_b2 _ hS_E14_b2 G_E14_b2 R_E14_b2 E_E14_b2 hSym_E14_b2 hDom_E14_b2 hDecomp_E14_b2 d a ha B hB
  · exact trace4_gramBlockPoly_nonneg 1 1 1 vs_E14_b3 _ hS_E14_b3 G_E14_b3 R_E14_b3 E_E14_b3 hSym_E14_b3 hDom_E14_b3 hDecomp_E14_b3 d a ha B hB

end HageleTraceSOS
