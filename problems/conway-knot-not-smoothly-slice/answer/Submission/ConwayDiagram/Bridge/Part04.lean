import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part168
import Submission.ConwayDiagram.OneHandle.Part41
import Submission.ConwayDiagram.TwoHandle.Part02
import Submission.ConwayDiagram.TorusShell.Part39
import Submission.ConwayDiagram.Bridge.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pl_knot_mitered_solid_torus (P : PLKnot) (hSimple : P.IsSimple)
    (U : Set R3) (hOpenU : IsOpen U) (hInU : P.image ⊆ U)
    (R_box : ℝ) (hR_box : 0 < R_box) (hU_sub : U ⊆ openCube3 R_box) :
    ∃ (Ψ Ψ_inv : R3 → R3) (cells_ext : List PolyCell3),
      IsPLHomeoOn (plSolidTorus 1) (Ψ '' plSolidTorus 1) Ψ Ψ_inv ∧
      Ψ '' plSolidTorus 1 ⊆ U ∧
      Ψ '' plCoreSquare = P.image ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ '' plOpenSolidTorus r)) ∧
      cells_ext ≠ [] ∧
      IsPolyCellPartition (closedCube3 R_box \ (Ψ '' plOpenSolidTorus (1 / 2))) cells_ext :=
by
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hSubApp : ∀ (a b : R3) (i : Fin 3), (a - b) i = a i - b i := fun _ _ _ => rfl
  have hCramer : ∀ T : Tet3,
      let e₁ := T.2.1 - T.1
      let e₂ := T.2.2.1 - T.1
      let e₃ := T.2.2.2 - T.1
      inner ℝ (tetNormal1 T) e₁ = tetDet T ∧
      inner ℝ (tetNormal2 T) e₁ = 0 ∧
      inner ℝ (tetNormal3 T) e₁ = 0 ∧
      inner ℝ (tetNormal1 T) e₂ = 0 ∧
      inner ℝ (tetNormal2 T) e₂ = tetDet T ∧
      inner ℝ (tetNormal3 T) e₂ = 0 ∧
      inner ℝ (tetNormal1 T) e₃ = 0 ∧
      inner ℝ (tetNormal2 T) e₃ = 0 ∧
      inner ℝ (tetNormal3 T) e₃ = tetDet T := by
    intro T
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
      simp only [hInnerEq, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
        hMk0, hMk1, hMk2, hSubApp]
      ring
    }
  have hAffVerts : ∀ (T S : Tet3), 0 < tetDet T →
      tetAffineMap T S T.1 = S.1 ∧ tetAffineMap T S T.2.1 = S.2.1 := by
    intro T S hD
    have hD_ne : tetDet T ≠ 0 := ne_of_gt hD
    obtain ⟨h11, h21, h31, _, _, _, _, _, _⟩ := hCramer T
    constructor
    · change tetLinearPart T S T.1 + (S.1 - tetLinearPart T S T.1) = S.1
      abel
    · change tetLinearPart T S T.2.1 + (S.1 - tetLinearPart T S T.1) = S.2.1
      have hLinDiff : tetLinearPart T S T.2.1 - tetLinearPart T S T.1 =
          tetLinearPart T S (T.2.1 - T.1) := (LinearMap.map_sub (tetLinearPart T S) T.2.1 T.1).symm
      have hEval : tetLinearPart T S (T.2.1 - T.1) = S.2.1 - S.1 := by
        change (inner ℝ (tetNormal1 T) (T.2.1 - T.1) / tetDet T) • (S.2.1 - S.1) +
               (inner ℝ (tetNormal2 T) (T.2.1 - T.1) / tetDet T) • (S.2.2.1 - S.1) +
               (inner ℝ (tetNormal3 T) (T.2.1 - T.1) / tetDet T) • (S.2.2.2 - S.1) =
               S.2.1 - S.1
        simp only [h11, h21, h31, div_self hD_ne, zero_div, one_smul, zero_smul, add_zero]
      calc tetLinearPart T S T.2.1 + (S.1 - tetLinearPart T S T.1)
          = S.1 + (tetLinearPart T S T.2.1 - tetLinearPart T S T.1) := by abel
        _ = S.1 + (S.2.1 - S.1) := by rw [hLinDiff, hEval]
        _ = S.2.1 := by abel
  have hTetIntNonempty : ∀ T : Tet3, 0 < tetDet T → (interior (polyCellSet (tetCell T))).Nonempty := by
    intro T hD
    obtain ⟨h11, h21, h31, h12, h22, h32, h13, h23, h33⟩ := hCramer T
    let e₁ : R3 := T.2.1 - T.1
    let e₂ : R3 := T.2.2.1 - T.1
    let e₃ : R3 := T.2.2.2 - T.1
    let δ : R3 := (1 / 4 : ℝ) • e₁ + (1 / 4 : ℝ) • e₂ + (1 / 4 : ℝ) • e₃
    let c : R3 := T.1 + δ
    have hδ1 : inner ℝ (tetNormal1 T) δ = (1 / 4 : ℝ) * tetDet T := by
      dsimp only [δ, e₁, e₂, e₃]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        h11, h12, h13]
      ring
    have hδ2 : inner ℝ (tetNormal2 T) δ = (1 / 4 : ℝ) * tetDet T := by
      dsimp only [δ, e₁, e₂, e₃]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        h21, h22, h23]
      ring
    have hδ3 : inner ℝ (tetNormal3 T) δ = (1 / 4 : ℝ) * tetDet T := by
      dsimp only [δ, e₁, e₂, e₃]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        h31, h32, h33]
      ring
    have hHalfOpen : ∀ (n : R3) (b : ℝ), IsOpen {x : R3 | inner ℝ n x < b} :=
      fun n b => isOpen_lt (continuous_const.inner continuous_id) continuous_const
    let O : Set R3 :=
      {x : R3 | inner ℝ (-tetNormal1 T) x < inner ℝ (-tetNormal1 T) T.1} ∩
      {x : R3 | inner ℝ (-tetNormal2 T) x < inner ℝ (-tetNormal2 T) T.1} ∩
      {x : R3 | inner ℝ (-tetNormal3 T) x < inner ℝ (-tetNormal3 T) T.1} ∩
      {x : R3 | inner ℝ (tetNormal0 T) x < inner ℝ (tetNormal0 T) T.1 + tetDet T}
    have hOpenO : IsOpen O :=
      (((hHalfOpen _ _).inter (hHalfOpen _ _)).inter (hHalfOpen _ _)).inter (hHalfOpen _ _)
    have hOSub : O ⊆ polyCellSet (tetCell T) := by
      rintro x ⟨⟨⟨hx1, hx2⟩, hx3⟩, hx0⟩ p hp
      simp only [tetCell, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact le_of_lt hx1
      · exact le_of_lt hx2
      · exact le_of_lt hx3
      · exact le_of_lt hx0
    have hc_in_O : c ∈ O := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change inner ℝ (-tetNormal1 T) (T.1 + δ) < inner ℝ (-tetNormal1 T) T.1
        rw [inner_add_right, inner_neg_left, inner_neg_left, hδ1]
        linarith
      · change inner ℝ (-tetNormal2 T) (T.1 + δ) < inner ℝ (-tetNormal2 T) T.1
        rw [inner_add_right, inner_neg_left, inner_neg_left, hδ2]
        linarith
      · change inner ℝ (-tetNormal3 T) (T.1 + δ) < inner ℝ (-tetNormal3 T) T.1
        rw [inner_add_right, inner_neg_left, inner_neg_left, hδ3]
        linarith
      · change inner ℝ (tetNormal0 T) (T.1 + δ) < inner ℝ (tetNormal0 T) T.1 + tetDet T
        dsimp only [tetNormal0]
        simp only [inner_add_right, inner_add_left, hδ1, hδ2, hδ3]
        linarith
    exact ⟨c, interior_maximal hOSub hOpenO hc_in_O⟩
  obtain ⟨hM10, hEdgeImg, Pc_tgt, hTgtDet, hTgtSubU, hTgtDisj, hTgtOverlap, hTgtIntOne⟩ :=
    miter_polygon_frames_and_prism_disjointness P hSimple U hOpenU hInU R_box hR_box hU_sub
  let W : List R3 := subdivEdge0Vertices P.vertices
  let M : ℕ := W.length
  let P_tgt : ℕ → R3 := fun k => W.getD (k % M) 0
  let tgtTet : ℕ → Fin 4 → Fin 3 → Tet3 := fun k j m =>
    prism12Tet (P_tgt k) (Pc_tgt (k % M)) (P_tgt ((k + 1) % M)) (Pc_tgt ((k + 1) % M)) j m
  obtain ⟨hDomDet, hDomPartBig, hDomPartOne, hDomPartHalf, hCoreSegs, hCoreInTet, hDomOverlap⟩ :=
    domain_solid_torus_12tet_complex M hM10
  let L : List (ℕ × Fin 4 × Fin 3) := allPrismIndices M
  have hM_pos : 0 < M := by
    dsimp only [M, W]
    omega
  have hMemIndices : ∀ {k : ℕ} (hk : k < M) (j : Fin 4) (m : Fin 3), (k, j, m) ∈ L := by
    intro k hk j m
    simp only [L, allPrismIndices, List.mem_flatMap, List.mem_range, List.mem_finRange, List.mem_map]
    exact ⟨k, hk, j, trivial, m, trivial, rfl⟩
  have hL_ne : L ≠ [] :=
    List.ne_nil_of_mem (hMemIndices hM_pos ⟨0, by decide⟩ ⟨0, by decide⟩)
  let domT : (ℕ × Fin 4 × Fin 3) → Tet3 := fun idx => domTet M idx.1 idx.2.1 idx.2.2
  let tgtT : (ℕ × Fin 4 × Fin 3) → Tet3 := fun idx => tgtTet idx.1 idx.2.1 idx.2.2
  let Y_big : Set R3 := {y : R3 | ∃ idx ∈ L, y ∈ polyCellSet (tetCell (tgtT idx))}
  have hPartTgtBig : IsPolyCellPartition Y_big (L.map (fun idx => tetCell (tgtT idx))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨idx, hidx, rfl⟩
      exact hTetIntNonempty (tgtT idx) (hTgtDet idx hidx)
    · intro i j hij
      have hi : i.val < L.length := by simpa only [List.length_map] using i.isLt
      have hj : j.val < L.length := by simpa only [List.length_map] using j.isLt
      change Disjoint (interior (polyCellSet ((L.map (fun idx => tetCell (tgtT idx)))[i.val]'i.isLt)))
                      (interior (polyCellSet ((L.map (fun idx => tetCell (tgtT idx)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      refine hTgtDisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
      intro hEq
      exact hij (Fin.ext (Fin.mk.inj hEq))
    · ext y
      simp only [Y_big, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨idx, hidx, hy⟩
        exact ⟨tetCell (tgtT idx), ⟨idx, hidx, rfl⟩, hy⟩
      · rintro ⟨_, ⟨idx, hidx, rfl⟩, hy⟩
        exact ⟨idx, hidx, hy⟩
  have hDetBoth : ∀ idx ∈ L, 0 < tetDet (domT idx) ∧ 0 < tetDet (tgtT idx) :=
    fun idx hidx => ⟨hDomDet idx hidx, hTgtDet idx hidx⟩
  have hDomOverlap' : ∀ a ∈ L, ∀ b ∈ L, ∀ x : R3,
      x ∈ polyCellSet (tetCell (domT a)) →
      x ∈ polyCellSet (tetCell (domT b)) →
      tetAffineMap (domT a) (tgtT a) x = tetAffineMap (domT b) (tgtT b) x := by
    intro a ha b hb x hxa hxb
    have hPtgtMod : ∀ r : ℕ, P_tgt (r % M) = P_tgt r := by
      intro r
      dsimp only [P_tgt]
      rw [Nat.mod_mod]
    have hRaw := hDomOverlap P_tgt Pc_tgt a ha b hb x hxa hxb
    simpa only [domT, tgtT, tgtTet, hPtgtMod] using hRaw
  obtain ⟨Ψ, Ψ_inv, hEqΨ, hEqΨinv, hPLBig, hYbigEq, hPLOne, hPartImgOne, hPartImgHalf⟩ :=
    simplicial_tet_bijection_pl_homeo L domT tgtT hL_ne hDetBoth
      (plSolidTorus (3 / 2)) Y_big (plSolidTorus 1) (plSolidTorus (1 / 2))
      (fun idx => idx.2.2)
      hDomPartBig hPartTgtBig hDomPartOne hDomPartHalf hDomOverlap' hTgtOverlap
  have hTruncSubTet : ∀ (T : Tet3) (m : Fin 3) (ratio : ℝ),
      polyCellSet (truncTetCell T m ratio) ⊆ polyCellSet (tetCell T) := by
    intro T m ratio y hy p hp
    exact hy p (List.mem_append_left _ hp)
  have hSubU : Ψ '' plSolidTorus 1 ⊆ U := by
    intro y hy
    rw [hPartImgOne.2.2] at hy
    rcases hy with ⟨_, hH, hyH⟩
    rcases List.mem_map.mp hH with ⟨idx, hidx, rfl⟩
    exact hTgtSubU idx hidx (hTruncSubTet (tgtT idx) idx.2.2 (2 / 3) hyH)
  have hCoreEq : Ψ '' plCoreSquare = P.image := by
    have hSegMap : ∀ k : Fin M,
        Ψ '' segment ℝ (domCorePt M k.val) (domCoreNextPt M k.val) =
          segment ℝ (W[k.val]'k.isLt)
            (W[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      intro k
      let j₀ : Fin 4 := ⟨0, by decide⟩
      let m₂ : Fin 3 := ⟨2, by decide⟩
      let idx : ℕ × Fin 4 × Fin 3 := (k.val, j₀, m₂)
      have hidx : idx ∈ L := hMemIndices k.isLt j₀ m₂
      have hSegSub : segment ℝ (domCorePt M k.val) (domCoreNextPt M k.val) ⊆
          polyCellSet (tetCell (domT idx)) := hCoreInTet k.val k.isLt
      have hEqSeg : Set.EqOn Ψ (tetAffineMap (domT idx) (tgtT idx))
          (segment ℝ (domCorePt M k.val) (domCoreNextPt M k.val)) :=
        (hEqΨ idx hidx).mono hSegSub
      have hDom1 : (domT idx).1 = domCorePt M k.val := rfl
      have hDom2 : (domT idx).2.1 = domCoreNextPt M k.val := rfl
      have hTgt1 : (tgtT idx).1 = W[k.val]'k.isLt := by
        change W.getD (k.val % M) 0 = W[k.val]'k.isLt
        have hk_mod : k.val % M = k.val := Nat.mod_eq_of_lt k.isLt
        simp only [hk_mod]
        exact List.getD_eq_getElem W 0 k.isLt
      have hTgt2 : (tgtT idx).2.1 =
          W[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
        change W.getD (((k.val + 1) % M) % M) 0 = _
        have hk1_lt : (k.val + 1) % M < M := Nat.mod_lt _ hM_pos
        have hk1_mod : ((k.val + 1) % M) % M = (k.val + 1) % M := Nat.mod_eq_of_lt hk1_lt
        simp only [hk1_mod]
        exact List.getD_eq_getElem W 0 hk1_lt
      obtain ⟨hA1, hA2⟩ := hAffVerts (domT idx) (tgtT idx) (hDomDet idx hidx)
      rw [hEqSeg.image_eq, ← hDom1, ← hDom2, image_segment ℝ (tetAffineMap (domT idx) (tgtT idx)),
        hA1, hA2, hTgt1, hTgt2]
    have hCoreUnion : plCoreSquare =
        ⋃ k : Fin M, segment ℝ (domCorePt M k.val) (domCoreNextPt M k.val) := by
      ext u
      rw [hCoreSegs u, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk, hu⟩
        exact ⟨⟨k, hk⟩, hu⟩
      · rintro ⟨k, hu⟩
        exact ⟨k.val, k.isLt, hu⟩
    rw [hCoreUnion, Set.image_iUnion]
    simp_rw [hSegMap]
    exact hEdgeImg
  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContDist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hContCoord 0).abs.max (hContCoord 1).abs).sub continuous_const).abs).max
      (hContCoord 2).abs)
  have hOpenImgIoc : ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsOpen (Ψ '' plOpenSolidTorus r) := by
    intro r hr
    let W_open : Set R3 := interior Y_big
    have hImgOneSubW : Ψ '' plSolidTorus 1 ⊆ W_open := by
      intro y hy
      rw [hPartImgOne.2.2] at hy
      rcases hy with ⟨_, hH, hyH⟩
      rcases List.mem_map.mp hH with ⟨idx, hidx, rfl⟩
      exact hTgtIntOne idx hidx hyH
    have hContInvW : ContinuousOn Ψ_inv W_open :=
      hPLBig.2.1.1.mono interior_subset
    have hOpenDomR : IsOpen (plOpenSolidTorus r) :=
      isOpen_lt hContDist continuous_const
    have hSetEq : Ψ '' plOpenSolidTorus r = W_open ∩ Ψ_inv ⁻¹' plOpenSolidTorus r := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu_dist : plTorusDist u < r := hu
        have hu1 : u ∈ plSolidTorus 1 := show plTorusDist u ≤ 1 by linarith [hr.2]
        have hu32 : u ∈ plSolidTorus (3 / 2) := show plTorusDist u ≤ 3 / 2 by linarith [hr.2]
        refine ⟨hImgOneSubW (Set.mem_image_of_mem Ψ hu1), ?_⟩
        rw [Set.mem_preimage, hPLBig.2.2.2.2.1 u hu32]
        exact hu
      · rintro ⟨hyW, hyPre⟩
        have hyBig : y ∈ Y_big := interior_subset hyW
        exact ⟨Ψ_inv y, hyPre, hPLBig.2.2.2.2.2 y hyBig⟩
    rw [hSetEq]
    exact hContInvW.isOpen_inter_preimage isOpen_interior hOpenDomR
  have hOpenImg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ '' plOpenSolidTorus r) :=
    fun r hr => hOpenImgIoc r ⟨hr.1, le_of_lt hr.2⟩
  obtain ⟨cells_ext, hCellsNe, hPartExt⟩ :=
    exterior_cube_hyperplane_chamber_partition R_box hR_box Ψ Ψ_inv
      (L.map (fun idx => truncTetCell (tgtT idx) idx.2.2 (1 / 3)))
      hPLOne
      (Set.Subset.trans hSubU hU_sub)
      (hOpenImgIoc (1 / 2) ⟨by norm_num, by norm_num⟩)
      hPartImgHalf
  exact ⟨Ψ, Ψ_inv, cells_ext, hPLOne, hSubU, hCoreEq, hOpenImg, hCellsNe, hPartExt⟩


theorem top_homeo_exterior_pl_approximation (Φ : TopAmbientIsotopy)
    (X_ext Z_fix : Set R3) (cells_ext : List PolyCell3)
    (hCompact : IsCompact X_ext)
    (hPart : IsPolyCellPartition X_ext cells_ext)
    (hClosed_fix : IsClosed Z_fix)
    (hDisj : Disjoint X_ext Z_fix)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ (H_mid H_mid_inv : R3 → R3) (E : ℝ × R3 → R3),
      Continuous H_mid ∧
      Continuous H_mid_inv ∧
      (∀ x : R3, H_mid_inv (H_mid x) = x) ∧
      (∀ y : R3, H_mid (H_mid_inv y) = y) ∧
      (∀ x : R3, ‖H_mid x - Φ.H 1 x‖ < ε₀) ∧
      (∀ x ∈ Z_fix, H_mid x = Φ.H 1 x) ∧
      IsPiecewiseAffineMapOn X_ext H_mid ∧
      Continuous E ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
      (∀ x : R3, E (0, x) = x) ∧
      (∀ x : R3, E (1, x) = H_mid x) :=
by
  classical
  have hCont_Φ1 : Continuous (Φ.H 1) := by
    change Continuous ((Function.uncurry Φ.H) ∘ fun x : R3 => ((1 : ℝ), x))
    exact Φ.continuous.comp (continuous_const.prodMk continuous_id)
  have hCont_Φinv1 : Continuous (Φ.Hinv 1) := by
    change Continuous ((Function.uncurry Φ.Hinv) ∘ fun x : R3 => ((1 : ℝ), x))
    exact Φ.continuous_inv.comp (continuous_const.prodMk continuous_id)

  
  by_cases hX_ne : X_ext.Nonempty
  swap
  · have hX_empty : X_ext = ∅ := Set.not_nonempty_iff_eq_empty.mp hX_ne
    refine ⟨Φ.H 1, Φ.Hinv 1, Function.uncurry Φ.H,
      hCont_Φ1, hCont_Φinv1, Φ.inv_left 1, Φ.inv_right 1,
      fun x => by simp [hε₀],
      fun x _ => rfl, ?_, Φ.continuous,
      fun s _ => Function.LeftInverse.injective (Φ.inv_left s),
      fun x => by change Φ.H 0 x = x; rw [Φ.start]; rfl,
      fun _ => rfl⟩
    rw [hX_empty]
    exact ⟨continuousOn_empty _, [], ⟨by simp, fun i => Fin.elim0 i, by ext x; simp⟩, by simp⟩

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  obtain ⟨x_max, _, hx_max⟩ := hCompact.exists_isMaxOn hX_ne continuous_norm.continuousOn
  have hx_max' : ∀ x ∈ X_ext, ‖x‖ ≤ ‖x_max‖ := isMaxOn_iff.mp hx_max
  let M_X : ℝ := ‖x_max‖
  have hMX_nonneg : 0 ≤ M_X := norm_nonneg x_max
  let R_big : ℝ := M_X + 1
  have hR_big : 0 < R_big := by dsimp [R_big]; linarith
  have hX_in_Rbig : X_ext ⊆ openCube3 R_big := by
    intro x hx i
    have h1 := hCoord_le_norm x i
    have h2 := hx_max' x hx
    dsimp [R_big, M_X]
    linarith

  have hExists_gap : ∃ δ_gap : ℝ, 0 < δ_gap ∧ ∀ x ∈ X_ext, ∀ z ∈ Z_fix, δ_gap ≤ ‖x - z‖ := by
    by_cases hZ_ne : Z_fix.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hZ_ne
      let R_Z : ℝ := M_X + ‖z₀‖ + 2
      let Z_near : Set R3 := Z_fix ∩ Metric.closedBall (0 : R3) R_Z
      have hCompact_Znear : IsCompact Z_near :=
        IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) R_Z)
          (hClosed_fix.inter Metric.isClosed_closedBall) Set.inter_subset_right
      have hZnear_ne : Z_near.Nonempty := by
        refine ⟨z₀, hz₀, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp [R_Z]; linarith [hMX_nonneg]
      obtain ⟨⟨x_s, z_s⟩, ⟨hx_s, hz_s⟩, hMin⟩ :=
        (hCompact.prod hCompact_Znear).exists_isMinOn (hX_ne.prod hZnear_ne)
          continuous_dist.continuousOn
      have hMin' : ∀ p ∈ X_ext ×ˢ Z_near, dist x_s z_s ≤ dist p.1 p.2 := isMinOn_iff.mp hMin
      have hxz_ne : x_s ≠ z_s := fun hEq =>
        Set.disjoint_left.mp hDisj hx_s (hEq ▸ hz_s.1)
      have hd_pos : 0 < dist x_s z_s := dist_pos.mpr hxz_ne
      refine ⟨min (dist x_s z_s) 1, lt_min hd_pos zero_lt_one, ?_⟩
      intro x hx z hz
      by_cases hz_ball : z ∈ Metric.closedBall (0 : R3) R_Z
      · rw [← dist_eq_norm]
        exact le_trans (min_le_left _ _) (hMin' (x, z) ⟨hx, hz, hz_ball⟩)
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz_ball
        have hx_le : ‖x‖ ≤ M_X := hx_max' x hx
        have htri : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
          calc ‖z‖ = ‖z - x + x‖ := by rw [sub_add_cancel]
            _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x - z‖ + ‖x‖ := by rw [norm_sub_rev]
        have hgt1 : 1 ≤ ‖x - z‖ := by dsimp [R_Z] at hz_ball; linarith [norm_nonneg z₀]
        exact le_trans (min_le_right _ _) hgt1
    · rw [Set.not_nonempty_iff_eq_empty] at hZ_ne
      refine ⟨1, zero_lt_one, fun x _ z hz => ?_⟩
      rw [hZ_ne] at hz; exact False.elim hz
  obtain ⟨δ_gap, hδ_gap, hSep_gap⟩ := hExists_gap

  
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x M (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_setOf_eq]
    have hInner : ∀ (c₀ c₁ c₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
      intro c₀ c₁ c₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * c₀ + x 1 * c₁ + x 2 * c₂ = c₀ * x 0 + c₁ * x 1 + c₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
        have hv_norm : ‖v‖ < ε := by
          have hv_le : ‖v‖ ≤ 2 * (ε / 4) := by
            refine hNorm_le_two_sup v (ε / 4) (by linarith) (fun j => ?_)
            change |if j = i then ε / 4 else 0| ≤ ε / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = ε / 4 := by change (if i = i then ε / 4 else 0) = ε / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩
  have hIntCube : ∀ r : ℝ, 0 < r → interior (closedCube3 r) = openCube3 r := by
    intro r hr
    let negR : R3 := BraidClosure.mkR3 (-r) (-r) (-r)
    let posR : R3 := BraidClosure.mkR3 r r r
    have hEqC : closedCube3 r = closedBox3 negR posR := by
      ext x; simp only [closedCube3, closedBox3, Set.mem_setOf_eq]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp [negR, posR, BraidClosure.mkR3, abs_le]
    have hEqO : openCube3 r = openBox3 negR posR := by
      ext x; simp only [openCube3, openBox3, Set.mem_setOf_eq]
      refine forall_congr' fun i => ?_
      fin_cases i <;> simp [negR, posR, BraidClosure.mkR3, abs_lt]
    rw [hEqC, hEqO]
    refine (hIntBox negR posR ?_).1
    intro i; fin_cases i <;> simp [negR, posR, BraidClosure.mkR3] <;> linarith

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ → IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := fun H hH x hx => by
      rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := fun H hH x hx => by
      rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi2 : i.val - L₁.length < L₂.length := by
          have := i.isLt; simp only [List.length_append] at this; omega
        have hj2 : j.val - L₁.length < L₂.length := by
          have := j.isLt; simp only [List.length_append] at this; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
            List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h; have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hBoxListPart : ∀ {α : Type} (L : List α) (lo hi : α → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        (L.map (fun a => boxPolyCell (lo a) (hi a))) := by
    intro α L lo hi hNodup hLt hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨a, ha, rfl⟩
      rw [hBoxCellSet]
      obtain ⟨hIntEq, hNe⟩ := hIntBox (lo a) (hi a) (hLt a ha)
      rwa [hIntEq]
    · intro i j hij
      have hiL : i.val < L.length := by simpa using i.isLt
      have hjL : j.val < L.length := by simpa using j.isLt
      change Disjoint (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[i.val]'i.isLt)))
        (interior (polyCellSet ((L.map (fun a => boxPolyCell (lo a) (hi a)))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
      rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
          (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
      refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
      intro hEq
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hEq))
    · ext x
      simp only [Set.mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨boxPolyCell (lo a) (hi a), ⟨a, ha, rfl⟩, by rwa [hBoxCellSet]⟩
      · rintro ⟨H, ⟨a, ha, rfl⟩, hx⟩
        exact ⟨a, ha, by rwa [← hBoxCellSet]⟩

  have hBoxListPA : ∀ {α : Type} (L : List α) (lo hi : α → R3) (F : R3 → R3),
      L.Nodup →
      (∀ a ∈ L, ∀ i : Fin 3, lo a i < hi a i) →
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
      (∀ a ∈ L, IsPiecewiseAffineMapOn (closedBox3 (lo a) (hi a)) F) →
      IsClosed {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
      IsPiecewiseAffineMapOn {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} F := by
    intro α L lo hi F hNodup hLt hDisj hPA
    suffices hStrong :
        IsClosed {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
        ContinuousOn F {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} ∧
        ∃ cells : List PolyCell3,
          IsPolyCellPartition {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)} cells ∧
          (∀ H ∈ cells, ∃ a ∈ L, polyCellSet H ⊆ closedBox3 (lo a) (hi a)) ∧
          (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet H)) by
      rcases hStrong with ⟨hCl, hCont, cells, hPartL, _, hAff⟩
      exact ⟨hCl, hCont, cells, hPartL, hAff⟩
    induction L with
    | nil =>
      have hEqEmpty : {x : R3 | ∃ a ∈ ([] : List α), x ∈ closedBox3 (lo a) (hi a)} = ∅ := by
        ext x; simp
      rw [hEqEmpty]
      refine ⟨isClosed_empty, continuousOn_empty F, [], ⟨by simp, fun i => Fin.elim0 i, by ext x; simp⟩, by simp, by simp⟩
    | cons a as ih =>
      rcases List.nodup_cons.mp hNodup with ⟨ha_not_mem, has_nodup⟩
      obtain ⟨hCl_as, hCont_as, cells_as, hPart_as, hSub_as, hAff_as⟩ :=
        ih has_nodup (fun b hb => hLt b (List.mem_cons_of_mem a hb))
          (fun b hb c hc => hDisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
          (fun b hb => hPA b (List.mem_cons_of_mem a hb))
      obtain ⟨hCont_a, cells_a, hPart_a, hAff_a⟩ := hPA a List.mem_cons_self
      have hSub_a : ∀ H ∈ cells_a, polyCellSet H ⊆ closedBox3 (lo a) (hi a) := by
        intro H hH x hx; rw [hPart_a.2.2]; exact ⟨H, hH, hx⟩
      have hSetUnion : {x : R3 | ∃ b ∈ a :: as, x ∈ closedBox3 (lo b) (hi b)} =
          closedBox3 (lo a) (hi a) ∪ {x : R3 | ∃ b ∈ as, x ∈ closedBox3 (lo b) (hi b)} := by
        ext x; simp [List.mem_cons, or_and_right, exists_or]
      rw [hSetUnion]
      have hCl_a : IsClosed (closedBox3 (lo a) (hi a)) := hClosedBox (lo a) (hi a)
      refine ⟨hCl_a.union hCl_as, hCont_a.union_of_isClosed hCont_as hCl_a hCl_as,
        cells_a ++ cells_as, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hPart_a.1 H h1
        · exact hPart_as.1 H h2
      · intro i j hij
        by_cases hi : i.val < cells_a.length <;> by_cases hj : j.val < cells_a.length
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hPart_a.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          obtain ⟨b, hb, hSub_b⟩ := hSub_as _ (List.getElem_mem _)
          have hab_ne : a ≠ b := fun hEq => ha_not_mem (hEq ▸ hb)
          have hDisjOpen := hDisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab_ne
          rw [← (hIntBox _ _ (hLt a List.mem_cons_self)).1,
              ← (hIntBox _ _ (hLt b (List.mem_cons_of_mem a hb))).1] at hDisjOpen
          exact hDisjOpen.mono (interior_mono (hSub_a _ (List.getElem_mem _))) (interior_mono hSub_b)
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          obtain ⟨b, hb, hSub_b⟩ := hSub_as _ (List.getElem_mem _)
          have hba_ne : b ≠ a := fun hEq => ha_not_mem (hEq ▸ hb)
          have hDisjOpen := hDisj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba_ne
          rw [← (hIntBox _ _ (hLt b (List.mem_cons_of_mem a hb))).1,
              ← (hIntBox _ _ (hLt a List.mem_cons_self)).1] at hDisjOpen
          exact hDisjOpen.mono (interior_mono hSub_b) (interior_mono (hSub_a _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((cells_a ++ cells_as)[i.val]'i.isLt)))
            (interior (polyCellSet ((cells_a ++ cells_as)[j.val]'j.isLt)))
          have hi2 : i.val - cells_a.length < cells_as.length := by
            have := i.isLt; simp only [List.length_append] at this; omega
          have hj2 : j.val - cells_a.length < cells_as.length := by
            have := j.isLt; simp only [List.length_append] at this; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hPart_as.2.1 ⟨i.val - cells_a.length, hi2⟩ ⟨j.val - cells_a.length, hj2⟩ ?_
          intro h; have hval : i.val - cells_a.length = j.val - cells_a.length := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hPart_a.2.2, hPart_as.2.2]
        constructor
        · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
          · exact ⟨H, Or.inl hH, hx⟩
          · exact ⟨H, Or.inr hH, hx⟩
        · rintro ⟨H, hH | hH, hx⟩
          · exact Or.inl ⟨H, hH, hx⟩
          · exact Or.inr ⟨H, hH, hx⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact ⟨a, List.mem_cons_self, hSub_a H h1⟩
        · obtain ⟨b, hb, hSub_b⟩ := hSub_as H h2
          exact ⟨b, List.mem_cons_of_mem a hb, hSub_b⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hAff_a H h1
        · exact hAff_as H h2

  
  have hPart_endCollar : ∀ η : ℝ, η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∃ cells : List PolyCell3, IsPolyCellPartition (oneHandleEndCollar η 2) cells := by
    intro η hη
    let loB : Bool → R3 := fun b =>
      if b then BraidClosure.mkR3 (1 - η) (-2) (-2) else BraidClosure.mkR3 (-1) (-2) (-2)
    let hiB : Bool → R3 := fun b =>
      if b then BraidClosure.mkR3 1 2 2 else BraidClosure.mkR3 (-(1 - η)) 2 2
    have hPartB := hBoxListPart [false, true] loB hiB (by decide)
      (by intro b _ i; cases b <;> fin_cases i <;> simp [loB, hiB, BraidClosure.mkR3] <;> linarith [hη.1, hη.2])
      (by
        intro b₁ _ b₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        cases b₁ <;> cases b₂
        · exact hne rfl
        · have h1 := (hx₁ 0).2; have h2 := (hx₂ 0).1; simp [loB, hiB, BraidClosure.mkR3] at h1 h2; linarith [hη.2]
        · have h1 := (hx₁ 0).1; have h2 := (hx₂ 0).2; simp [loB, hiB, BraidClosure.mkR3] at h1 h2; linarith [hη.2]
        · exact hne rfl)
    refine ⟨([false, true] : List Bool).map (fun b => boxPolyCell (loB b) (hiB b)), ?_⟩
    convert hPartB using 1
    ext x
    simp only [oneHandleEndCollar, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, closedBox3]
    constructor
    · rintro ⟨h0lo, h0hi, h1, h2⟩
      rcases abs_le.mp h0hi with ⟨h0_ge, h0_le⟩
      rcases abs_le.mp h1 with ⟨h1_ge, h1_le⟩
      rcases abs_le.mp h2 with ⟨h2_ge, h2_le⟩
      rcases le_abs.mp h0lo with hpos | hneg
      · right; intro i; fin_cases i <;> simp [loB, hiB, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · left; intro i; fin_cases i <;> simp [loB, hiB, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
    · rintro (hL | hR)
      · have h0 := hL 0; have h1 := hL 1; have h2 := hL 2
        simp [loB, hiB, BraidClosure.mkR3] at h0 h1 h2
        exact ⟨le_trans (by linarith) (neg_le_abs (x 0)), abs_le.mpr ⟨h0.1, by linarith [hη.2]⟩,
          abs_le.mpr h1, abs_le.mpr h2⟩
      · have h0 := hR 0; have h1 := hR 1; have h2 := hR 2
        simp [loB, hiB, BraidClosure.mkR3] at h0 h1 h2
        exact ⟨le_trans (by linarith) (le_abs_self (x 0)), abs_le.mpr ⟨by linarith [hη.2], h0.2⟩,
          abs_le.mpr h1, abs_le.mpr h2⟩

  have hPart_rimCollar : ∀ η : ℝ, η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∃ cells : List PolyCell3, IsPolyCellPartition (twoHandleRimCollar η 2) cells := by
    intro η hη
    let c : ℝ := 1 - η
    have hc_pos : 0 < c := by dsimp [c]; linarith [hη.2]
    have hc_lt1 : c < 1 := by dsimp [c]; linarith [hη.1]
    let loF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 c (-1) (-2)
      | 1 => BraidClosure.mkR3 (-1) (-1) (-2)
      | 2 => BraidClosure.mkR3 (-c) c (-2)
      | _ => BraidClosure.mkR3 (-c) (-1) (-2)
    let hiF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 1 1 2
      | 1 => BraidClosure.mkR3 (-c) 1 2
      | 2 => BraidClosure.mkR3 c 1 2
      | _ => BraidClosure.mkR3 c (-c) 2
    have hPartF := hBoxListPart (List.finRange 4) loF hiF (List.nodup_finRange 4)
      (by intro k _ i; fin_cases k <;> fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> linarith)
      (by
        intro k₁ _ k₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hx1_0 := hx₁ 0; have hx1_1 := hx₁ 1; have hx2_0 := hx₂ 0; have hx2_1 := hx₂ 1
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [loF, hiF, BraidClosure.mkR3] at hne hx1_0 hx1_1 hx2_0 hx2_1 <;> linarith)
    refine ⟨(List.finRange 4).map (fun k => boxPolyCell (loF k) (hiF k)), ?_⟩
    convert hPartF using 1
    ext x
    simp only [twoHandleRimCollar, Set.mem_setOf_eq, List.mem_finRange, true_and]
    constructor
    · rintro ⟨hM_lo, hM_hi, h2⟩
      have hx0_abs : |x 0| ≤ 1 := le_trans (le_max_left _ _) hM_hi
      have hx1_abs : |x 1| ≤ 1 := le_trans (le_max_right _ _) hM_hi
      rcases abs_le.mp hx0_abs with ⟨hx0_lo, hx0_hi⟩
      rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
      rcases abs_le.mp h2 with ⟨hx2_lo, hx2_hi⟩
      by_cases hE : c ≤ x 0
      · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
        fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · by_cases hW : x 0 ≤ -c
        · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · have hx1_big : c ≤ |x 1| := by
            rcases le_max_iff.mp hM_lo with h0 | h1
            · have : |x 0| < c := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
            · exact h1
          rcases le_abs.mp hx1_big with hN | hS
          · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨k, hk⟩
      have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
      fin_cases k <;> simp [loF, hiF, BraidClosure.mkR3] at h0 h1 h2
      · exact ⟨le_trans h0.1 (le_trans (le_abs_self _) (le_max_left _ _)),
          max_le (abs_le.mpr ⟨by linarith, h0.2⟩) (abs_le.mpr h1), abs_le.mpr h2⟩
      · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_left _ _)),
          max_le (abs_le.mpr ⟨h0.1, by linarith⟩) (abs_le.mpr h1), abs_le.mpr h2⟩
      · exact ⟨le_trans h1.1 (le_trans (le_abs_self _) (le_max_right _ _)),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, h1.2⟩), abs_le.mpr h2⟩
      · exact ⟨le_trans (by linarith) (le_trans (neg_le_abs _) (le_max_right _ _)),
          max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨h1.1, by linarith⟩), abs_le.mpr h2⟩

  have hPart_cubeCollar : ∀ r' : ℝ, r' ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ cells : List PolyCell3, IsPolyCellPartition (closedCube3 1 \ openCube3 r') cells := by
    intro r' hr'
    let loC : Fin 6 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 r' (-1) (-1)
      | 1 => BraidClosure.mkR3 (-1) (-1) (-1)
      | 2 => BraidClosure.mkR3 (-r') r' (-1)
      | 3 => BraidClosure.mkR3 (-r') (-1) (-1)
      | 4 => BraidClosure.mkR3 (-r') (-r') r'
      | _ => BraidClosure.mkR3 (-r') (-r') (-1)
    let hiC : Fin 6 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 1 1 1
      | 1 => BraidClosure.mkR3 (-r') 1 1
      | 2 => BraidClosure.mkR3 r' 1 1
      | 3 => BraidClosure.mkR3 r' (-r') 1
      | 4 => BraidClosure.mkR3 r' r' 1
      | _ => BraidClosure.mkR3 r' r' (-r')
    have hPartC := hBoxListPart (List.finRange 6) loC hiC (List.nodup_finRange 6)
      (by intro k _ i; fin_cases k <;> fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> linarith [hr'.1, hr'.2])
      (by
        intro k₁ _ k₂ _ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hx1_0 := hx₁ 0; have hx1_1 := hx₁ 1; have hx1_2 := hx₁ 2
        have hx2_0 := hx₂ 0; have hx2_1 := hx₂ 1; have hx2_2 := hx₂ 2
        fin_cases k₁ <;> fin_cases k₂ <;>
          simp [loC, hiC, BraidClosure.mkR3] at hne hx1_0 hx1_1 hx1_2 hx2_0 hx2_1 hx2_2 <;>
          linarith [hr'.1])
    refine ⟨(List.finRange 6).map (fun k => boxPolyCell (loC k) (hiC k)), ?_⟩
    convert hPartC using 1
    ext x
    simp only [Set.mem_diff, closedCube3, openCube3, Set.mem_setOf_eq, List.mem_finRange, true_and]
    constructor
    · rintro ⟨hc, hno⟩
      rcases abs_le.mp (hc 0) with ⟨h0lo, h0hi⟩
      rcases abs_le.mp (hc 1) with ⟨h1lo, h1hi⟩
      rcases abs_le.mp (hc 2) with ⟨h2lo, h2hi⟩
      by_cases hE : r' ≤ x 0
      · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
        fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · by_cases hW : x 0 ≤ -r'
        · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            <;> fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hN : r' ≤ x 1
          · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · by_cases hS : x 1 ≤ -r'
            · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · have h2_big : r' ≤ |x 2| := by
                by_contra hlt2
                apply hno
                intro i
                fin_cases i <;> dsimp
                · exact abs_lt.mpr ⟨by linarith, by linarith⟩
                · exact abs_lt.mpr ⟨by linarith, by linarith⟩
                · exact not_le.mp hlt2
              rcases le_abs.mp h2_big with hT | hB
              · refine ⟨⟨4, by decide⟩, fun i => ?_⟩
                fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
              · refine ⟨⟨5, by decide⟩, fun i => ?_⟩
                fin_cases i <;> simp [loC, hiC, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨k, hk⟩
      have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
      fin_cases k <;> simp [loC, hiC, BraidClosure.mkR3] at h0 h1 h2
      · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 0)).2]⟩
        fin_cases i <;> simp [abs_le] <;> exact ⟨by linarith [hr'.1, hr'.2], by linarith [hr'.1, hr'.2]⟩
      · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 0)).1]⟩
        fin_cases i <;> simp [abs_le] <;> exact ⟨by linarith [hr'.1, hr'.2], by linarith [hr'.1, hr'.2]⟩
      · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 1)).2]⟩
        fin_cases i <;> simp [abs_le] <;> exact ⟨by linarith [hr'.1, hr'.2], by linarith [hr'.1, hr'.2]⟩
      · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 1)).1]⟩
        fin_cases i <;> simp [abs_le] <;> exact ⟨by linarith [hr'.1, hr'.2], by linarith [hr'.1, hr'.2]⟩
      · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 2)).2]⟩
        fin_cases i <;> simp [abs_le] <;> exact ⟨by linarith [hr'.1, hr'.2], by linarith [hr'.1, hr'.2]⟩
      · refine ⟨fun i => ?_, fun ho => by linarith [(abs_lt.mp (ho 2)).1]⟩
        fin_cases i <;> simp [abs_le] <;> exact ⟨by linarith [hr'.1, hr'.2], by linarith [hr'.1, hr'.2]⟩

  
  let permLin (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : R3 →ₗ[ℝ] R3 :=
    { toFun := fun u => WithLp.toLp 2 (fun i : Fin 3 => s i * u (σ i))
      map_add' := fun u v => by
        ext i; change s i * (u (σ i) + v (σ i)) = s i * u (σ i) + s i * v (σ i); ring
      map_smul' := fun r u => by
        ext i; change s i * (r * u (σ i)) = r * (s i * u (σ i)); ring }
  let permAffFwd (c : R3) (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : R3 →ᵃ[ℝ] R3 :=
    (permLin s σ).toAffineMap + AffineMap.const ℝ R3 c
  let permAffInv (c : R3) (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : R3 →ᵃ[ℝ] R3 :=
    let sInv : Fin 3 → ℝ := fun k => (s (σ.symm k))⁻¹
    (permLin sInv σ.symm).toAffineMap + AffineMap.const ℝ R3 (- permLin sInv σ.symm c)
  have hPermAff_apply : ∀ c s σ u i, permAffFwd c s σ u i = c i + s i * u (σ i) := by
    intro c s σ u i; change s i * u (σ i) + c i = c i + s i * u (σ i); ring
  have hPermAffInv_apply : ∀ c s σ x k,
      permAffInv c s σ x k = (s (σ.symm k))⁻¹ * (x (σ.symm k) - c (σ.symm k)) := by
    intro c s σ x k
    change (s (σ.symm k))⁻¹ * x (σ.symm k) - (s (σ.symm k))⁻¹ * c (σ.symm k) =
      (s (σ.symm k))⁻¹ * (x (σ.symm k) - c (σ.symm k))
    ring
  have hPermAff_left : ∀ c (s : Fin 3 → ℝ) σ, (∀ i, 0 < s i) →
      ∀ u : R3, permAffInv c s σ (permAffFwd c s σ u) = u := by
    intro c s σ hs u; ext k
    rw [hPermAffInv_apply, hPermAff_apply, σ.apply_symm_apply]
    have hne : s (σ.symm k) ≠ 0 := ne_of_gt (hs (σ.symm k))
    field_simp [hne]; ring
  have hPermAff_right : ∀ c (s : Fin 3 → ℝ) σ, (∀ i, 0 < s i) →
      ∀ x : R3, permAffFwd c s σ (permAffInv c s σ x) = x := by
    intro c s σ hs x; ext i
    rw [hPermAff_apply, hPermAffInv_apply, σ.symm_apply_apply]
    have hne : s i ≠ 0 := ne_of_gt (hs i)
    field_simp [hne]; ring
  have hPullbackPA : ∀ (Y K : Set R3) (cells_K : List PolyCell3) (F : R3 → R3)
      (A A_inv : R3 →ᵃ[ℝ] R3),
      (∀ u, A_inv (A u) = u) → (∀ x, A (A_inv x) = x) →
      IsPolyCellPartition K cells_K → A '' K ⊆ Y →
      IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn K (F ∘ A) := by
    intro Y K cells_K F A A_inv hL hR hPartK hSub hPAY
    have hComp : ((F ∘ A) ∘ A_inv) = F := by funext y; simp [Function.comp, hR y]
    have hPA_img : IsPiecewiseAffineMapOn (A_inv '' Y) (F ∘ A) := by
      apply poly_cell_partition_restriction_and_pullback.2 Y A_inv A (F ∘ A) hR hL
      rwa [hComp]
    refine poly_cell_partition_restriction_and_pullback.1 K (A_inv '' Y) cells_K (F ∘ A) hPartK ?_ hPA_img
    intro u hu; exact ⟨A u, hSub (Set.mem_image_of_mem A hu), hL u⟩
  have hPushforwardPA : ∀ (C B : Set R3) (G : R3 → R3) (A A_inv : R3 →ᵃ[ℝ] R3),
      (∀ u, A_inv (A u) = u) → (∀ x, A (A_inv x) = x) →
      A '' C = B → IsPiecewiseAffineMapOn C G →
      IsPiecewiseAffineMapOn B (fun x => G (A_inv x)) := by
    intro C B G A A_inv hL hR hImg hPAC
    rw [← hImg]
    apply poly_cell_partition_restriction_and_pullback.2 C A A_inv (fun x => G (A_inv x)) hL hR
    have hComp : ((fun x => G (A_inv x)) ∘ A) = G := by funext u; simp [Function.comp, hL u]
    rwa [hComp]

  
  have hThreeHandle : ∀ (η : ℝ), η ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∀ (h h_inv : R3 → R3),
        Continuous h → Continuous h_inv →
        (∀ x : R3, h_inv (h x) = x) → (∀ y : R3, h (h_inv y) = y) →
        IsPiecewiseAffineMapOn (closedCube3 1 \ openCube3 (1 - η)) h →
        ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
          Continuous h' ∧ Continuous h'_inv ∧
          (∀ x : R3, h'_inv (h' x) = x) ∧ (∀ y : R3, h' (h'_inv y) = y) ∧
          (∀ x : R3, x ∉ openCube3 1 → h' x = h x) ∧
          IsPiecewiseAffineMapOn (closedCube3 1) h' ∧
          Continuous E ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
          (∀ x : R3, E (0, x) = h x) ∧ (∀ x : R3, E (1, x) = h' x) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : R3, x ∉ openCube3 1 → E (s, x) = h x) := by
    intro η hη h h_inv hCont hCont_inv hLeft hRight hPA_col
    let r' : ℝ := 1 - η / 2
    have hr'_mem : r' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r']; linarith [hη.2], by dsimp [r']; linarith [hη.1]⟩
    obtain ⟨F, F_inv, hPL, hBdry⟩ :=
      pl_schoenflies_collar_extension η hη h h_inv hCont hCont_inv hLeft hRight hPA_col
    change IsPLHomeoOn (closedCube3 r') (h '' closedCube3 r') F F_inv at hPL
    change ∀ x ∈ plCubeBdry r', F x = h x at hBdry
    let h' : R3 → R3 := fun x => if x ∈ closedCube3 r' then F x else h x
    let h'_inv : R3 → R3 := fun y => if h_inv y ∈ closedCube3 r' then F_inv y else h_inv y
    have hOut_r' : ∀ x : R3, x ∉ openCube3 r' → h' x = h x := by
      intro x hx
      by_cases hc : x ∈ closedCube3 r'
      · simp only [h', hc, ↓reduceIte]; exact hBdry x ⟨hc, hx⟩
      · simp only [h', hc, ↓reduceIte]
    have hOut_1 : ∀ x : R3, x ∉ openCube3 1 → h' x = h x :=
      fun x hx => hOut_r' x (fun hr => hx (fun i => lt_trans (hr i) hr'_mem.2))
    have hCont_h' : Continuous h' := by
      rw [← continuousOn_univ]
      have hUniv : (Set.univ : Set R3) = closedCube3 r' ∪ (openCube3 r')ᶜ := by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
        by_cases ho : x ∈ openCube3 r'
        · exact Or.inl (fun i => le_of_lt (ho i))
        · exact Or.inr ho
      rw [hUniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (hClosedCube r') (isClosed_compl_iff.mpr (hOpenCube r'))
      · exact hPL.1.1.congr (fun x hx => by simp [h', hx])
      · exact hCont.continuousOn.congr (fun x hx => hOut_r' x hx)
    have hCont_h'inv : Continuous h'_inv := by
      rw [← continuousOn_univ]
      let A₁ : Set R3 := h_inv ⁻¹' closedCube3 r'
      let A₂ : Set R3 := h_inv ⁻¹' (openCube3 r')ᶜ
      have hUniv : (Set.univ : Set R3) = A₁ ∪ A₂ := by
        ext y; simp only [Set.mem_univ, Set.mem_union, A₁, A₂, Set.mem_preimage, Set.mem_compl_iff, true_iff]
        by_cases ho : h_inv y ∈ openCube3 r'
        · exact Or.inl (fun i => le_of_lt (ho i))
        · exact Or.inr ho
      rw [hUniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((hClosedCube r').preimage hCont_inv)
        ((isClosed_compl_iff.mpr (hOpenCube r')).preimage hCont_inv)
      · refine (hPL.2.1.1.mono ?_).congr (fun y hy => by simp [h'_inv, show h_inv y ∈ closedCube3 r' from hy])
        intro y hy; exact ⟨h_inv y, hy, hRight y⟩
      · refine hCont_inv.continuousOn.congr (fun y hy => ?_)
        change h_inv y ∉ openCube3 r' at hy
        by_cases hc : h_inv y ∈ closedCube3 r'
        · simp only [h'_inv, hc, ↓reduceIte]
          have hFx : F (h_inv y) = y := (hBdry (h_inv y) ⟨hc, hy⟩).trans (hRight y)
          calc F_inv y = F_inv (F (h_inv y)) := by rw [hFx]
            _ = h_inv y := hPL.2.2.2.2.1 (h_inv y) hc
        · simp only [h'_inv, hc, ↓reduceIte]
    have hLeft_h' : ∀ x : R3, h'_inv (h' x) = x := by
      intro x
      by_cases hc : x ∈ closedCube3 r'
      · have hFx : h' x = F x := by simp [h', hc]
        rcases hPL.2.2.1 hc with ⟨z, hz, hz_eq⟩
        have hinv_mem : h_inv (F x) ∈ closedCube3 r' := by
          rw [← hz_eq, hLeft z]; exact hz
        dsimp only [h'_inv]
        rw [hFx]
        simp only [hinv_mem, ↓reduceIte]
        exact hPL.2.2.2.2.1 x hc
      · have hFx : h' x = h x := by simp [h', hc]
        dsimp only [h'_inv]
        rw [hFx, hLeft x]
        simp only [hc, ↓reduceIte]
    have hRight_h' : ∀ y : R3, h' (h'_inv y) = y := by
      intro y
      by_cases hc : h_inv y ∈ closedCube3 r'
      · have hy_mem : y ∈ h '' closedCube3 r' := ⟨h_inv y, hc, hRight y⟩
        have hFinv_mem : F_inv y ∈ closedCube3 r' := hPL.2.2.2.1 hy_mem
        dsimp only [h'_inv, h']
        simp only [hc, ↓reduceIte, hFinv_mem]
        exact hPL.2.2.2.2.2 y hy_mem
      · dsimp only [h'_inv, h']
        simp only [hc, ↓reduceIte, hRight y]
    obtain ⟨cells_col6, hPart_col6⟩ := hPart_cubeCollar r' hr'_mem
    have hSub_col : closedCube3 1 \ openCube3 r' ⊆ closedCube3 1 \ openCube3 (1 - η) := by
      intro x hx
      refine ⟨hx.1, fun ho => hx.2 (fun i => lt_trans (ho i) ?_)⟩
      dsimp [r']; linarith [hη.1]
    have hPA_col_h : IsPiecewiseAffineMapOn (closedCube3 1 \ openCube3 r') h :=
      poly_cell_partition_restriction_and_pullback.1 _ _ cells_col6 h hPart_col6 hSub_col hPA_col
    obtain ⟨_, cells_out, hPart_out, hAff_out⟩ := hPA_col_h
    obtain ⟨_, cells_in, hPart_in, hAff_in⟩ := hPL.1
    have hUnionCube1 : closedCube3 1 = closedCube3 r' ∪ (closedCube3 1 \ openCube3 r') := by
      ext x
      constructor
      · intro hx
        by_cases ho : x ∈ openCube3 r'
        · exact Or.inl (fun i => le_of_lt (ho i))
        · exact Or.inr ⟨hx, ho⟩
      · rintro (h1 | h2)
        · exact fun i => le_trans (h1 i) (le_of_lt hr'_mem.2)
        · exact h2.1
    have hDisjInt : Disjoint (interior (closedCube3 r')) (interior (closedCube3 1 \ openCube3 r')) := by
      rw [hIntCube r' hr'_mem.1, Set.disjoint_left]
      intro x hx_in hx_out
      exact (interior_subset hx_out).2 hx_in
    have hPA_h' : IsPiecewiseAffineMapOn (closedCube3 1) h' := by
      refine ⟨hCont_h'.continuousOn, cells_in ++ cells_out, ?_, ?_⟩
      · rw [hUnionCube1]; exact hAppendPart hPart_in hPart_out hDisjInt
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · obtain ⟨A, hA⟩ := hAff_in H h1
          refine ⟨A, (Set.EqOn.mono ?_ (fun x (hx : x ∈ closedCube3 r') => by simp [h', hx])).trans hA⟩
          intro x hx; rw [hPart_in.2.2]; exact ⟨H, h1, hx⟩
        · obtain ⟨A, hA⟩ := hAff_out H h2
          refine ⟨A, (Set.EqOn.mono ?_ (fun x (hx : x ∈ closedCube3 1 \ openCube3 r') => hOut_r' x hx.2)).trans hA⟩
          intro x hx; rw [hPart_out.2.2]; exact ⟨H, h2, hx⟩
    let G_inv : R3 → R3 := fun x => h_inv (h' x)
    have hCont_Ginv : Continuous G_inv := hCont_inv.comp hCont_h'
    have hInj_Ginv : Function.Injective G_inv :=
      (Function.LeftInverse.injective hRight).comp (Function.LeftInverse.injective hLeft_h')
    have hGinv_out : ∀ x : R3, x ∉ openCube3 r' → G_inv x = x := by
      intro x hx; dsimp [G_inv]; rw [hOut_r' x hx, hLeft x]
    have hGinv_bound : ∀ y : R3, ‖G_inv y - y‖ ≤ 4 * r' := by
      intro y
      by_cases ho : y ∈ openCube3 r'
      · have hy_c : y ∈ closedCube3 r' := fun i => le_of_lt (ho i)
        have hGy_c : G_inv y ∈ closedCube3 r' := by
          dsimp [G_inv]
          have hFy : h' y = F y := by simp [h', hy_c]
          rcases hPL.2.2.1 hy_c with ⟨z, hz, hz_eq⟩
          rw [hFy, ← hz_eq, hLeft z]; exact hz
        have h1 : ‖G_inv y‖ ≤ 2 * r' := hNorm_le_two_sup _ r' (le_of_lt hr'_mem.1) hGy_c
        have h2 : ‖y‖ ≤ 2 * r' := hNorm_le_two_sup _ r' (le_of_lt hr'_mem.1) hy_c
        calc ‖G_inv y - y‖ ≤ ‖G_inv y‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 4 * r' := by linarith
      · rw [hGinv_out y ho, sub_self, norm_zero]; linarith [hr'_mem.1]
    let Ψ_le1 : ℝ × R3 → R3 := fun p =>
      if p.1 ≤ 0 then p.2 else p.1 • G_inv (p.1⁻¹ • p.2)
    have hCont_Ψle1 : Continuous Ψ_le1 := by
      rw [continuous_iff_continuousAt]
      rintro ⟨s₀, x₀⟩
      rcases lt_trichotomy s₀ 0 with hs_neg | rfl | hs_pos
      · refine ContinuousAt.congr continuousAt_snd ?_
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hs_neg] with p hp
        change p.2 = Ψ_le1 p
        have hle : p.1 ≤ 0 := le_of_lt hp
        simp [Ψ_le1, hle]
      · rw [Metric.continuousAt_iff]
        intro ε hε
        have hΨ0 : Ψ_le1 (0, x₀) = x₀ := by simp [Ψ_le1]
        rw [hΨ0]
        let δ_s : ℝ := ε / (8 * r' + 1)
        have hδs_pos : 0 < δ_s := div_pos hε (by linarith [hr'_mem.1])
        refine ⟨min δ_s (ε / 2), lt_min hδs_pos (by linarith), ?_⟩
        rintro ⟨s, x⟩ hp
        rw [Prod.dist_eq] at hp
        have hs_dist : dist s 0 < δ_s :=
          lt_of_le_of_lt (le_max_left (dist s 0) (dist x x₀)) (lt_of_lt_of_le hp (min_le_left _ _))
        have hx_dist : ‖x - x₀‖ < ε / 2 := by
          simpa [dist_eq_norm] using
            lt_of_le_of_lt (le_max_right (dist s 0) (dist x x₀)) (lt_of_lt_of_le hp (min_le_right _ _))
        rw [Real.dist_eq, sub_zero] at hs_dist
        by_cases hs0 : s ≤ 0
        · change dist (if s ≤ 0 then x else s • G_inv (s⁻¹ • x)) x₀ < ε
          simp only [hs0, ↓reduceIte, dist_eq_norm]; linarith
        · push_neg at hs0
          change dist (if s ≤ 0 then x else s • G_inv (s⁻¹ • x)) x₀ < ε
          simp only [not_le.mpr hs0, ↓reduceIte, dist_eq_norm]
          have hdiff : s • G_inv (s⁻¹ • x) - x = s • (G_inv (s⁻¹ • x) - s⁻¹ • x) := by
            rw [smul_sub, smul_inv_smul₀ (ne_of_gt hs0)]
          have hnorm_diff : ‖s • G_inv (s⁻¹ • x) - x‖ ≤ 4 * r' * s := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hs0)]
            nlinarith [hGinv_bound (s⁻¹ • x)]
          have h8r_pos : 0 < 8 * r' + 1 := by linarith [hr'_mem.1]
          have hprod : s * (8 * r' + 1) < ε :=
            (lt_div_iff₀ h8r_pos).mp (lt_of_le_of_lt (le_abs_self s) hs_dist)
          have h4rs : 4 * r' * s < ε / 2 := by nlinarith [hr'_mem.1]
          calc ‖s • G_inv (s⁻¹ • x) - x₀‖
              ≤ ‖s • G_inv (s⁻¹ • x) - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ x _
            _ < ε / 2 + ε / 2 := by linarith
            _ = ε := by ring
      · let f_mid : ℝ × R3 → R3 := fun p => p.1 • G_inv (p.1⁻¹ • p.2)
        have hContAt_mid : ContinuousAt f_mid (s₀, x₀) :=
          continuousAt_fst.smul (hCont_Ginv.continuousAt.comp
            ((continuousAt_fst.inv₀ (ne_of_gt hs_pos)).smul continuousAt_snd))
        refine hContAt_mid.congr ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs_pos] with p hp
        change p.1 • G_inv (p.1⁻¹ • p.2) = if p.1 ≤ 0 then p.2 else p.1 • G_inv (p.1⁻¹ • p.2)
        simp only [not_le.mpr hp, ↓reduceIte]
    let Ψ_alex : ℝ × R3 → R3 := fun p =>
      if p.1 ≤ 0 then p.2
      else if 1 ≤ p.1 then G_inv p.2
      else p.1 • G_inv (p.1⁻¹ • p.2)
    have hCont_Ψalex : Continuous Ψ_alex := by
      rw [← continuousOn_univ]
      have hUniv : (Set.univ : Set (ℝ × R3)) =
          {p | p.1 ≤ (1 : ℝ)} ∪ {p | (1 : ℝ) ≤ p.1} := by
        ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
        exact le_total p.1 1
      rw [hUniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le continuous_fst continuous_const)
        (isClosed_le continuous_const continuous_fst)
      · refine hCont_Ψle1.continuousOn.congr (fun p hp => ?_)
        change p.1 ≤ 1 at hp
        by_cases h0 : p.1 ≤ 0
        · simp [Ψ_alex, Ψ_le1, h0]
        · rcases lt_or_eq_of_le hp with hlt | heq
          · simp [Ψ_alex, Ψ_le1, h0, not_le.mpr hlt]
          · simp [Ψ_alex, Ψ_le1, h0, heq]
      · refine (hCont_Ginv.comp continuous_snd).continuousOn.congr (fun p hp => ?_)
        change 1 ≤ p.1 at hp
        have hn0 : ¬ (p.1 ≤ 0) := by linarith
        simp [Ψ_alex, hn0, hp]
    let E : ℝ × R3 → R3 := fun p => h (Ψ_alex p)
    refine ⟨h', h'_inv, E, hCont_h', hCont_h'inv, hLeft_h', hRight_h', hOut_1, hPA_h',
      hCont.comp hCont_Ψalex, ?_, ?_, ?_, ?_⟩
    · intro s hs x₁ x₂ hEq
      have hΨeq : Ψ_alex (s, x₁) = Ψ_alex (s, x₂) := (Function.LeftInverse.injective hLeft) hEq
      by_cases hs0 : s ≤ 0
      · simpa [Ψ_alex, hs0] using hΨeq
      · by_cases hs1 : 1 ≤ s
        · simp only [Ψ_alex, hs0, hs1, ↓reduceIte] at hΨeq; exact hInj_Ginv hΨeq
        · push_neg at hs0
          simp only [Ψ_alex, not_le.mpr hs0, hs1, ↓reduceIte] at hΨeq
          have hGeq : G_inv (s⁻¹ • x₁) = G_inv (s⁻¹ • x₂) :=
            smul_right_injective R3 (ne_of_gt hs0) hΨeq
          exact smul_right_injective R3 (inv_ne_zero (ne_of_gt hs0)) (hInj_Ginv hGeq)
    · intro x; simp [E, Ψ_alex]
    · intro x
      have h10 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp [E, Ψ_alex, h10, G_inv, hRight]
    · intro s _ x hx
      have hxr' : x ∉ openCube3 r' := fun hr => hx (fun i => lt_trans (hr i) hr'_mem.2)
      dsimp [E]
      by_cases hs0 : s ≤ 0
      · simp [Ψ_alex, hs0]
      · by_cases hs1 : 1 ≤ s
        · simp [Ψ_alex, hs0, hs1, hGinv_out x hxr']
        · push_neg at hs0 hs1
          have hsinv_out : s⁻¹ • x ∉ openCube3 r' := by
            intro h_in; apply hxr'; intro i
            have hi : |s⁻¹ * x i| < r' := h_in i
            rw [abs_mul, abs_inv, abs_of_pos hs0] at hi
            have hs_inv_gt1 : 1 < s⁻¹ := (one_lt_inv₀ hs0).mpr hs1
            nlinarith [abs_nonneg (x i)]
          simp only [Ψ_alex, not_le.mpr hs0, not_le.mpr hs1, ↓reduceIte,
            hGinv_out (s⁻¹ • x) hsinv_out, smul_inv_smul₀ (ne_of_gt hs0)]

  
  have hStagePatch : ∀ {α : Type} [DecidableEq α] (L : List α) (hNodup : L.Nodup)
      (U : α → Set R3)
      (hDisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (U a) (U b))
      (h h_inv : R3 → R3)
      (hCont : Continuous h) (hCont_inv : Continuous h_inv)
      (hLeft : ∀ x, h_inv (h x) = x) (hRight : ∀ y, h (h_inv y) = y)
      (h'_loc h'_loc_inv : α → R3 → R3) (E_loc : α → ℝ × R3 → R3)
      (hLoc : ∀ a ∈ L,
        Continuous (h'_loc a) ∧ Continuous (h'_loc_inv a) ∧
        (∀ x, h'_loc_inv a (h'_loc a x) = x) ∧
        (∀ y, h'_loc a (h'_loc_inv a y) = y) ∧
        (∀ x, x ∉ U a → h'_loc a x = h x) ∧
        Continuous (E_loc a) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E_loc a (s, x))) ∧
        (∀ x, E_loc a (0, x) = h x) ∧ (∀ x, E_loc a (1, x) = h'_loc a x)),
      ∃ (h_next h_next_inv Φ_st : R3 → R3) (E_st : ℝ × R3 → R3),
        Continuous h_next ∧ Continuous h_next_inv ∧
        (∀ x, h_next_inv (h_next x) = x) ∧ (∀ y, h_next (h_next_inv y) = y) ∧
        (∀ x, h_next x = h (Φ_st x)) ∧
        (∀ x, (∀ b ∈ L, x ∉ U b) → Φ_st x = x) ∧
        (∀ a ∈ L, ∀ x ∈ U a, Φ_st x ∈ U a) ∧
        (∀ a ∈ L, ∀ x : R3, (∀ b ∈ L, b ≠ a → x ∉ U b) → h_next x = h'_loc a x) ∧
        Continuous E_st ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E_st (s, x))) ∧
        (∀ x, E_st (0, x) = h x) ∧ (∀ x, E_st (1, x) = h_next x) := by
    intro α _ L hNodup U hDisj h h_inv hCont hCont_inv hLeft hRight h'_loc h'_loc_inv E_loc hLoc
    let φ : α → R3 → R3 := fun a x => h_inv (h'_loc a x)
    let φ_inv : α → R3 → R3 := fun a x => h'_loc_inv a (h x)
    let Ψ : α → ℝ × R3 → R3 := fun a p => h_inv (E_loc a p)
    have hφ_props : ∀ a ∈ L,
        Continuous (φ a) ∧ Continuous (φ_inv a) ∧
        (∀ x, φ_inv a (φ a x) = x) ∧ (∀ x, φ a (φ_inv a x) = x) ∧
        (∀ x, x ∉ U a → φ a x = x) ∧ (∀ x ∈ U a, φ a x ∈ U a) ∧
        Continuous (Ψ a) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => Ψ a (s, x))) ∧
        (∀ x, Ψ a (0, x) = x) ∧ (∀ x, Ψ a (1, x) = φ a x) := by
      intro a ha
      obtain ⟨hc1, hc2, hl1, hr1, hout, hcE, hinjE, hE0, hE1⟩ := hLoc a ha
      have hφ_out : ∀ x, x ∉ U a → φ a x = x := by intro x hx; dsimp [φ]; rw [hout x hx, hLeft x]
      have hφ_left : ∀ x, φ_inv a (φ a x) = x := by intro x; dsimp [φ, φ_inv]; rw [hRight, hl1]
      have hφ_right : ∀ x, φ a (φ_inv a x) = x := by intro x; dsimp [φ, φ_inv]; rw [hr1, hLeft]
      have hφ_in : ∀ x ∈ U a, φ a x ∈ U a := by
        intro x hx; by_contra hnout
        have heq : φ a (φ a x) = φ a x := hφ_out (φ a x) hnout
        have hx_eq : φ a x = x := by
          calc φ a x = φ_inv a (φ a (φ a x)) := (hφ_left _).symm
            _ = φ_inv a (φ a x) := by rw [heq]
            _ = x := hφ_left x
        rw [hx_eq] at hnout; exact hnout hx
      refine ⟨hCont_inv.comp hc1, hc2.comp hCont, hφ_left, hφ_right, hφ_out, hφ_in,
        hCont_inv.comp hcE,
        fun s hs => (Function.LeftInverse.injective hRight).comp (hinjE s hs),
        fun x => by dsimp [Ψ]; rw [hE0 x, hLeft x],
        fun x => by dsimp [Ψ, φ]; rw [hE1 x]⟩
    suffices hDom : ∃ (Φ_st Φ_st_inv : R3 → R3) (Ψ_st : ℝ × R3 → R3),
        Continuous Φ_st ∧ Continuous Φ_st_inv ∧
        (∀ x, Φ_st_inv (Φ_st x) = x) ∧ (∀ y, Φ_st (Φ_st_inv y) = y) ∧
        (∀ x, (∀ b ∈ L, x ∉ U b) → Φ_st x = x) ∧
        (∀ a ∈ L, ∀ x ∈ U a, Φ_st x = φ a x ∧ Φ_st x ∈ U a) ∧
        Continuous Ψ_st ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => Ψ_st (s, x))) ∧
        (∀ x, Ψ_st (0, x) = x) ∧ (∀ x, Ψ_st (1, x) = Φ_st x) by
      obtain ⟨Φ_st, Φ_st_inv, Ψ_st, hCΦ, hCΦi, hLΦ, hRΦ, hOutΦ, hInΦ, hCΨ, hInjΨ, hΨ0, hΨ1⟩ := hDom
      refine ⟨fun x => h (Φ_st x), fun y => Φ_st_inv (h_inv y), Φ_st, fun p => h (Ψ_st p),
        hCont.comp hCΦ, hCΦi.comp hCont_inv,
        fun x => by dsimp only; rw [hLeft, hLΦ],
        fun y => by dsimp only; rw [hRΦ, hRight],
        fun _ => rfl, hOutΦ,
        fun a ha x hx => (hInΦ a ha x hx).2,
        ?_, hCont.comp hCΨ,
        fun s hs => (Function.LeftInverse.injective hLeft).comp (hInjΨ s hs),
        fun x => by dsimp only; rw [hΨ0],
        fun x => by dsimp only; rw [hΨ1]⟩
      intro a ha x hnot_other
      dsimp only
      by_cases hx : x ∈ U a
      · rw [(hInΦ a ha x hx).1]; dsimp [φ]; rw [hRight]
      · have hAll : ∀ b ∈ L, x ∉ U b := by
          intro b hb
          by_cases hba : b = a
          · exact hba ▸ hx
          · exact hnot_other b hb hba
        rw [hOutΦ x hAll, ((hLoc a ha).2.2.2.2.1 x hx).symm]
    induction L with
    | nil =>
      refine ⟨id, id, Prod.snd, continuous_id, continuous_id, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, by simp, continuous_snd, fun _ _ => Function.injective_id,
        fun _ => rfl, fun _ => rfl⟩
    | cons a as ih =>
      rcases List.nodup_cons.mp hNodup with ⟨ha_nmem, has_nodup⟩
      obtain ⟨Φ_as, Φ_as_inv, Ψ_as, hCΦ, hCΦi, hLΦ, hRΦ, hOutΦ, hInΦ, hCΨ, hInjΨ, hΨ0, hΨ1⟩ :=
        ih has_nodup
          (fun b hb c hc => hDisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
          (fun b hb => hLoc b (List.mem_cons_of_mem a hb))
          (fun b hb => hφ_props b (List.mem_cons_of_mem a hb))
      obtain ⟨hC_a, hCi_a, hL_a, hR_a, hOut_a, hIn_a, hCΨ_a, hInjΨ_a, hΨ0_a, hΨ1_a⟩ :=
        hφ_props a List.mem_cons_self
      refine ⟨fun x => φ a (Φ_as x), fun y => Φ_as_inv (φ_inv a y),
        fun p => Ψ a (p.1, Ψ_as p),
        hC_a.comp hCΦ, hCΦi.comp hCi_a,
        fun x => by dsimp only; rw [hL_a, hLΦ],
        fun y => by dsimp only; rw [hRΦ, hR_a],
        ?_, ?_,
        hCΨ_a.comp (continuous_fst.prodMk hCΨ),
        fun s hs => (hInjΨ_a s hs).comp (hInjΨ s hs),
        fun x => by dsimp only; rw [hΨ0, hΨ0_a],
        fun x => by dsimp only; rw [hΨ1, hΨ1_a]⟩
      · intro x hAll
        dsimp only
        rw [hOutΦ x (fun b hb => hAll b (List.mem_cons_of_mem a hb)),
            hOut_a x (hAll a List.mem_cons_self)]
      · intro c hc x hx
        dsimp only
        rcases List.mem_cons.mp hc with rfl | hc_as
        · have hNotInAs : ∀ b ∈ as, x ∉ U b := by
            intro b hb
            have hne : c ≠ b := fun hEq => ha_nmem (hEq ▸ hb)
            exact Set.disjoint_left.mp (hDisj c List.mem_cons_self b (List.mem_cons_of_mem c hb) hne) hx
          rw [hOutΦ x hNotInAs]
          exact ⟨rfl, hIn_a x hx⟩
        · obtain ⟨hEq_c, hMem_c⟩ := hInΦ c hc_as x hx
          have hne : c ≠ a := fun hEq => ha_nmem (hEq ▸ hc_as)
          have hNotInA : Φ_as x ∉ U a :=
            Set.disjoint_left.mp (hDisj c (List.mem_cons_of_mem a hc_as) a List.mem_cons_self hne) hMem_c
          rw [hOut_a (Φ_as x) hNotInA]
          exact ⟨hEq_c, hMem_c⟩

  
  let concatH (A B : ℝ × R3 → R3) : ℝ × R3 → R3 := fun p =>
    if p.1 ≤ 1 / 2 then A (2 * p.1, p.2) else B (2 * p.1 - 1, p.2)
  have hConcatH : ∀ (A B : ℝ × R3 → R3),
      Continuous A → Continuous B →
      (∀ x : R3, A (1, x) = B (0, x)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => A (s, x))) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => B (s, x))) →
      Continuous (concatH A B) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => concatH A B (s, x))) ∧
      (∀ x : R3, concatH A B (0, x) = A (0, x)) ∧
      (∀ x : R3, concatH A B (1, x) = B (1, x)) := by
    intro A B hCA hCB hMatch hInjA hInjB
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← continuousOn_univ]
      have hUniv : (Set.univ : Set (ℝ × R3)) =
          {p | p.1 ≤ (1 / 2 : ℝ)} ∪ {p | (1 / 2 : ℝ) ≤ p.1} := by
        ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
        exact le_total p.1 (1 / 2)
      rw [hUniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le continuous_fst continuous_const)
        (isClosed_le continuous_const continuous_fst)
      · have hC1 : Continuous (fun p : ℝ × R3 => A (2 * p.1, p.2)) :=
          hCA.comp (((continuous_const : Continuous (fun _ : ℝ × R3 => (2 : ℝ))).mul continuous_fst).prodMk continuous_snd)
        refine hC1.continuousOn.congr ?_
        intro p hp; change p.1 ≤ 1 / 2 at hp; dsimp [concatH]; simp only [hp, ↓reduceIte]
      · have hC2 : Continuous (fun p : ℝ × R3 => B (2 * p.1 - 1, p.2)) :=
          hCB.comp ((((continuous_const : Continuous (fun _ : ℝ × R3 => (2 : ℝ))).mul continuous_fst).sub
            (continuous_const : Continuous (fun _ : ℝ × R3 => (1 : ℝ)))).prodMk continuous_snd)
        refine hC2.continuousOn.congr ?_
        intro p hp; change 1 / 2 ≤ p.1 at hp
        rcases lt_or_eq_of_le hp with hlt | heq
        · dsimp [concatH]; simp only [not_le.mpr hlt, ↓reduceIte]
        · have hle : p.1 ≤ 1 / 2 := le_of_eq heq.symm
          dsimp [concatH]
          simp only [hle, ↓reduceIte, ← heq]
          norm_num; exact hMatch p.2
    · intro s hs
      by_cases hle : s ≤ 1 / 2
      · dsimp [concatH]; simp only [hle, ↓reduceIte]; exact hInjA (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · dsimp [concatH]; simp only [hle, ↓reduceIte]; exact hInjB (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
    · intro x
      have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hm : (2 : ℝ) * 0 = 0 := by norm_num
      change (if (0 : ℝ) ≤ 1 / 2 then A (2 * 0, x) else B (2 * 0 - 1, x)) = A (0, x)
      rw [if_pos h0, hm]
    · intro x
      have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
      have hm : (2 : ℝ) * 1 - 1 = 1 := by norm_num
      change (if (1 : ℝ) ≤ 1 / 2 then A (2 * 1, x) else B (2 * 1 - 1, x)) = B (1, x)
      rw [if_neg h1, hm]

  
  let R_unif : ℝ := R_big + δ_gap + 2
  let K_unif : Set R3 := closedCube3 R_unif
  have hUC := (hCompactCube R_unif).uniformContinuousOn_of_continuous hCont_Φ1.continuousOn
  obtain ⟨η₀, hη₀, hUC_iff⟩ := Metric.uniformContinuousOn_iff.mp hUC ε₀ hε₀
  let η_uc : ℝ := min (η₀ / 5) (min (δ_gap / 4) (1 / 4))
  have hη_uc : 0 < η_uc := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hη_uc_lt_η₀ : 4 * η_uc < η₀ := by
    have : η_uc ≤ η₀ / 5 := min_le_left _ _; linarith
  have hη_uc_le_gap : 4 * η_uc ≤ δ_gap := by
    have : η_uc ≤ δ_gap / 4 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
  have hη_uc_le_qtr : η_uc ≤ 1 / 4 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let δ : ℝ := η_uc / 8
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ

  let zCoord : (ℤ × ℤ × ℤ) → Fin 3 → ℤ := fun n i =>
    if i.val = 0 then n.1 else if i.val = 1 then n.2.1 else n.2.2
  let vPt : (ℤ × ℤ × ℤ) → R3 := fun n =>
    BraidClosure.mkR3 ((n.1 : ℝ) * δ) ((n.2.1 : ℝ) * δ) ((n.2.2 : ℝ) * δ)
  let gridHi : (ℤ × ℤ × ℤ) → R3 := fun m =>
    BraidClosure.mkR3 (((m.1 : ℝ) + 1) * δ) (((m.2.1 : ℝ) + 1) * δ) (((m.2.2 : ℝ) + 1) * δ)
  let gridCube : (ℤ × ℤ × ℤ) → Set R3 := fun m => closedBox3 (vPt m) (gridHi m)
  have hvPt_apply : ∀ n i, vPt n i = (zCoord n i : ℝ) * δ := by intro n i; fin_cases i <;> rfl
  have hgridHi_apply : ∀ m i, gridHi m i = ((zCoord m i : ℝ) + 1) * δ := by intro m i; fin_cases i <;> rfl
  have hzCoord_inj : ∀ n₁ n₂ : ℤ × ℤ × ℤ, (∀ i : Fin 3, zCoord n₁ i = zCoord n₂ i) → n₁ = n₂ := by
    intro n₁ n₂ h; have h0 := h 0; have h1 := h 1; have h2 := h 2
    rcases n₁ with ⟨a₀, a₁, a₂⟩; rcases n₂ with ⟨b₀, b₁, b₂⟩
    simp only [zCoord, Prod.mk.injEq] at h0 h1 h2 ⊢; exact ⟨h0, h1, h2⟩

  let N_lat : ℕ := (Int.ceil (R_big / δ)).toNat + 2
  let axisRange : List ℤ := (List.range (2 * N_lat + 1)).map (fun k : ℕ => (k : ℤ) - (N_lat : ℤ))
  have hAxisMem : ∀ z : ℤ, -(N_lat : ℤ) ≤ z → z ≤ (N_lat : ℤ) → z ∈ axisRange := by
    intro z hlo hhi
    rw [List.mem_map]
    refine ⟨(z + (N_lat : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩
  let allTriples : List (ℤ × ℤ × ℤ) :=
    axisRange.flatMap (fun m₀ => axisRange.flatMap (fun m₁ => axisRange.map (fun m₂ => (m₀, m₁, m₂))))
  let ℳ : List (ℤ × ℤ × ℤ) :=
    (allTriples.filter (fun m => @decide ((gridCube m ∩ X_ext).Nonempty) (Classical.propDecidable _))).dedup
  have hℳ_nodup : ℳ.Nodup := List.nodup_dedup _
  have hℳ_nonempty_inter : ∀ m ∈ ℳ, (gridCube m ∩ X_ext).Nonempty := by
    intro m hm
    have hm' := (List.mem_filter.mp (List.mem_dedup.mp hm)).2
    simpa only [decide_eq_true_eq] using hm'
  have hX_sub_grid : ∀ x ∈ X_ext, ∃ m ∈ ℳ, x ∈ gridCube m := by
    intro x hx
    have hx_cube : x ∈ openCube3 R_big := hX_in_Rbig hx
    let m : ℤ × ℤ × ℤ := (Int.floor (x 0 / δ), Int.floor (x 1 / δ), Int.floor (x 2 / δ))
    have hm_cube : x ∈ gridCube m := by
      intro i
      rw [hvPt_apply, hgridHi_apply]
      have hm_eq : zCoord m i = Int.floor (x i / δ) := by fin_cases i <;> rfl
      rw [hm_eq]
      have h1 : (Int.floor (x i / δ) : ℝ) ≤ x i / δ := Int.floor_le (x i / δ)
      have h2 : x i / δ < (Int.floor (x i / δ) : ℝ) + 1 := Int.lt_floor_add_one (x i / δ)
      exact ⟨(le_div_iff₀ hδ).mp h1, le_of_lt ((div_lt_iff₀ hδ).mp h2)⟩
    have hm_range : ∀ i : Fin 3, -(N_lat : ℤ) ≤ zCoord m i ∧ zCoord m i ≤ (N_lat : ℤ) := by
      intro i
      have hm_eq : zCoord m i = Int.floor (x i / δ) := by fin_cases i <;> rfl
      rw [hm_eq]
      have hxi : |x i| < R_big := hx_cube i
      rcases abs_lt.mp hxi with ⟨hx_lo, hx_hi⟩
      have hdiv_hi : x i / δ < R_big / δ := (div_lt_div_iff_of_pos_right hδ).mpr hx_hi
      have hdiv_lo : -(R_big / δ) < x i / δ := by
        rw [← neg_div]; exact (div_lt_div_iff_of_pos_right hδ).mpr hx_lo
      have hceil_nonneg : 0 ≤ Int.ceil (R_big / δ) :=
        Int.ceil_nonneg (le_of_lt (div_pos hR_big hδ))
      have hN_ge : R_big / δ ≤ (N_lat : ℝ) - 2 := by
        have h1 : R_big / δ ≤ (Int.ceil (R_big / δ) : ℝ) := Int.le_ceil _
        have h2 : ((Int.ceil (R_big / δ)).toNat : ℤ) = Int.ceil (R_big / δ) :=
          Int.toNat_of_nonneg hceil_nonneg
        have h3 : (N_lat : ℝ) = (Int.ceil (R_big / δ) : ℝ) + 2 := by
          dsimp [N_lat]; exact_mod_cast congrArg (· + 2) h2
        linarith
      have hfl_le : (Int.floor (x i / δ) : ℝ) ≤ (N_lat : ℝ) :=
        le_trans (Int.floor_le _) (by linarith)
      have hfl_ge : -(N_lat : ℝ) ≤ (Int.floor (x i / δ) : ℝ) := by
        have := Int.lt_floor_add_one (x i / δ); linarith
      exact ⟨by exact_mod_cast hfl_ge, by exact_mod_cast hfl_le⟩
    have hm_all : m ∈ allTriples := by
      simp only [allTriples, List.mem_flatMap, List.mem_map]
      exact ⟨m.1, hAxisMem m.1 (hm_range 0).1 (hm_range 0).2,
        m.2.1, hAxisMem m.2.1 (hm_range 1).1 (hm_range 1).2,
        m.2.2, hAxisMem m.2.2 (hm_range 2).1 (hm_range 2).2, rfl⟩
    have hm_ℳ : m ∈ ℳ := by
      rw [List.mem_dedup, List.mem_filter]
      exact ⟨hm_all, @decide_eq_true ((gridCube m ∩ X_ext).Nonempty) (Classical.propDecidable _) ⟨x, hm_cube, hx⟩⟩
    exact ⟨m, hm_ℳ, hm_cube⟩

  let N_collar : Set R3 :=
    {y : R3 | ∃ m ∈ ℳ, ∀ i : Fin 3, vPt m i - 2 * δ ≤ y i ∧ y i ≤ gridHi m i + 2 * δ}
  have hCollar_props : N_collar ⊆ K_unif ∧ ∀ z ∈ Z_fix, z ∉ N_collar := by
    refine ⟨?_, ?_⟩
    · rintro y ⟨m, hm, hy⟩ i
      obtain ⟨x_m, hxm_cube, hxm_X⟩ := hℳ_nonempty_inter m hm
      have hx_big : |x_m i| < R_big := hX_in_Rbig hxm_X i
      have hxm_i := hxm_cube i
      have hy_i := hy i
      rw [hvPt_apply, hgridHi_apply] at hxm_i hy_i
      have hdiff : |y i - x_m i| ≤ 3 * δ := by
        rw [abs_le]; constructor <;> linarith [hxm_i.1, hxm_i.2, hy_i.1, hy_i.2]
      have h3δ : 3 * δ < 2 := by dsimp [δ]; linarith [hη_uc_le_qtr]
      have htri : |y i| ≤ |x_m i| + |y i - x_m i| := by
        calc |y i| = |x_m i + (y i - x_m i)| := by ring_nf
          _ ≤ |x_m i| + |y i - x_m i| := abs_add_le _ _
      dsimp [K_unif, R_unif]
      linarith
    · intro z hz ⟨m, hm, hz_col⟩
      obtain ⟨x_m, hxm_cube, hxm_X⟩ := hℳ_nonempty_inter m hm
      have hdist_le : ‖x_m - z‖ ≤ 6 * δ := by
        have hsup : ‖x_m - z‖ ≤ 2 * (3 * δ) := by
          refine hNorm_le_two_sup (x_m - z) (3 * δ) (by linarith) (fun i => ?_)
          have hxm_i := hxm_cube i; have hz_i := hz_col i
          rw [hvPt_apply, hgridHi_apply] at hxm_i hz_i
          change |x_m i - z i| ≤ 3 * δ
          rw [abs_le]; constructor <;> linarith [hxm_i.1, hxm_i.2, hz_i.1, hz_i.2]
        linarith
      have hgap := hSep_gap x_m hxm_X z hz
      dsimp [δ] at hdist_le
      linarith [hη_uc, hη_uc_le_gap]

  
  let maskBit : (Bool × Bool × Bool) → Fin 3 → Bool := fun m i =>
    if i.val = 0 then m.1 else if i.val = 1 then m.2.1 else m.2.2
  have hmaskBit_inj : ∀ m₁ m₂ : Bool × Bool × Bool,
      (∀ i : Fin 3, maskBit m₁ i = maskBit m₂ i) → m₁ = m₂ := by
    intro m₁ m₂ h; have h0 := h 0; have h1 := h 1; have h2 := h 2
    rcases m₁ with ⟨a₀, a₁, a₂⟩; rcases m₂ with ⟨b₀, b₁, b₂⟩
    simp only [maskBit, Prod.mk.injEq] at h0 h1 h2 ⊢; exact ⟨h0, h1, h2⟩
  let maskCount : (Bool × Bool × Bool) → ℕ := fun m =>
    (if m.1 then 1 else 0) + (if m.2.1 then 1 else 0) + (if m.2.2 then 1 else 0)
  have hmaskCount_mono : ∀ m₁ m₂ : Bool × Bool × Bool,
      (∀ i : Fin 3, maskBit m₁ i = true → maskBit m₂ i = true) → maskCount m₁ ≤ maskCount m₂ := by
    intro m₁ m₂ h; have h0 := h 0; have h1 := h 1; have h2 := h 2
    rcases m₁ with ⟨a₀, a₁, a₂⟩; rcases m₂ with ⟨b₀, b₁, b₂⟩
    cases a₀ <;> cases a₁ <;> cases a₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp [maskBit, maskCount] at h0 h1 h2 ⊢
  have hmaskCount_strict : ∀ m₁ m₂ : Bool × Bool × Bool,
      (∀ i : Fin 3, maskBit m₁ i = true → maskBit m₂ i = true) →
      (∃ i₀ : Fin 3, maskBit m₁ i₀ = false ∧ maskBit m₂ i₀ = true) →
      maskCount m₁ < maskCount m₂ := by
    intro m₁ m₂ hmono ⟨i₀, hi₀⟩
    have h0 := hmono 0; have h1 := hmono 1; have h2 := hmono 2
    rcases m₁ with ⟨a₀, a₁, a₂⟩; rcases m₂ with ⟨b₀, b₁, b₂⟩
    fin_cases i₀ <;>
      cases a₀ <;> cases a₁ <;> cases a₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp [maskBit, maskCount] at h0 h1 h2 hi₀ ⊢

  let coreLo : ℝ → ℝ → (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → R3 := fun r_t r_f nm =>
    BraidClosure.mkR3
      (if nm.2.1 then vPt nm.1 0 + r_t else vPt nm.1 0 - r_f)
      (if nm.2.2.1 then vPt nm.1 1 + r_t else vPt nm.1 1 - r_f)
      (if nm.2.2.2 then vPt nm.1 2 + r_t else vPt nm.1 2 - r_f)
  let coreHi : ℝ → ℝ → (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → R3 := fun r_t r_f nm =>
    BraidClosure.mkR3
      (if nm.2.1 then vPt nm.1 0 + δ - r_t else vPt nm.1 0 + r_f)
      (if nm.2.2.1 then vPt nm.1 1 + δ - r_t else vPt nm.1 1 + r_f)
      (if nm.2.2.2 then vPt nm.1 2 + δ - r_t else vPt nm.1 2 + r_f)
  let skelLo : ℝ → (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → R3 := fun r nm => coreLo r r nm
  let skelHi : ℝ → (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → R3 := fun r nm => coreHi r r nm
  have hCoreLo_apply : ∀ r_t r_f nm i,
      coreLo r_t r_f nm i = if maskBit nm.2 i then vPt nm.1 i + r_t else vPt nm.1 i - r_f := by
    intro r_t r_f nm i; fin_cases i <;> rfl
  have hCoreHi_apply : ∀ r_t r_f nm i,
      coreHi r_t r_f nm i = if maskBit nm.2 i then vPt nm.1 i + δ - r_t else vPt nm.1 i + r_f := by
    intro r_t r_f nm i; fin_cases i <;> rfl
  have hCoreLt : ∀ r_t r_f : ℝ, r_t < δ / 2 → 0 < r_f →
      ∀ nm i, coreLo r_t r_f nm i < coreHi r_t r_f nm i := by
    intro r_t r_f hrt hrf nm i
    rw [hCoreLo_apply, hCoreHi_apply]
    cases maskBit nm.2 i <;> simp <;> linarith

  have hSkelDisj : ∀ r : ℝ, 0 < r → r < δ / 2 →
      ∀ nm₁ nm₂ : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool), nm₁ ≠ nm₂ →
        Disjoint (openBox3 (skelLo r nm₁) (skelHi r nm₁))
          (openBox3 (skelLo r nm₂) (skelHi r nm₂)) := by
    intro r hr hrδ nm₁ nm₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have hEq_i : ∀ i : Fin 3, maskBit nm₁.2 i = maskBit nm₂.2 i ∧ zCoord nm₁.1 i = zCoord nm₂.1 i := by
      intro i
      have h1 := hx₁ i; have h2 := hx₂ i
      rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply] at h1 h2
      set k₁ : ℤ := zCoord nm₁.1 i
      set k₂ : ℤ := zCoord nm₂.1 i
      cases hb₁ : maskBit nm₁.2 i <;> cases hb₂ : maskBit nm₂.2 i
      · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at h1 h2
        refine ⟨rfl, ?_⟩
        by_contra hk_ne
        have hk_ge : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
          have h1_z : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hk_ne)
          exact_mod_cast h1_z
        have hdiff : |(k₁ : ℝ) - (k₂ : ℝ)| * δ < 2 * r := by
          have hd : |(k₁ : ℝ) * δ - (k₂ : ℝ) * δ| < 2 * r := by
            rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          rwa [← sub_mul, abs_mul, abs_of_pos hδ] at hd
        nlinarith
      · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exfalso
        rcases le_or_gt k₁ k₂ with hle | hgt
        · have : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
          nlinarith [h1.2, h2.1]
        · have hge1 : k₂ + 1 ≤ k₁ := hgt
          have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hge1
          nlinarith [h1.1, h2.2]
      · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at h1 h2
        exfalso
        rcases le_or_gt k₂ k₁ with hle | hgt
        · have : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hle
          nlinarith [h2.2, h1.1]
        · have hge1 : k₁ + 1 ≤ k₂ := hgt
          have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hge1
          nlinarith [h2.1, h1.2]
      · simp only [hb₁, hb₂, ↓reduceIte] at h1 h2
        refine ⟨rfl, ?_⟩
        have hlt1 : (k₁ : ℝ) * δ < ((k₂ : ℝ) + 1) * δ := by linarith [h1.1, h2.2]
        have hlt2 : (k₂ : ℝ) * δ < ((k₁ : ℝ) + 1) * δ := by linarith [h2.1, h1.2]
        have hz1 : k₁ < k₂ + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hδ).mp hlt1
        have hz2 : k₂ < k₁ + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hδ).mp hlt2
        omega
    exact Prod.ext (hzCoord_inj _ _ (fun i => (hEq_i i).2)) (hmaskBit_inj _ _ (fun i => (hEq_i i).1))

  let cornersOf (m : ℤ × ℤ × ℤ) : List (ℤ × ℤ × ℤ) :=
    [(0 : ℤ), 1].flatMap (fun b₀ => [(0 : ℤ), 1].flatMap (fun b₁ => [(0 : ℤ), 1].map (fun b₂ =>
      (m.1 + b₀, m.2.1 + b₁, m.2.2 + b₂))))
  let allMasks : List (Bool × Bool × Bool) :=
    [false, true].flatMap (fun b₀ => [false, true].flatMap (fun b₁ => [false, true].map (fun b₂ =>
      (b₀, b₁, b₂))))
  have hAllMasks : ∀ mask : Bool × Bool × Bool, mask ∈ allMasks := by
    rintro ⟨b₀, b₁, b₂⟩; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
  let inCubeSkel (m : ℤ × ℤ × ℤ) (nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool)) : Prop :=
    ∀ i : Fin 3, if maskBit nm.2 i then zCoord nm.1 i = zCoord m i
      else (zCoord nm.1 i = zCoord m i ∨ zCoord nm.1 i = zCoord m i + 1)
  have hCornersMem : ∀ m n : ℤ × ℤ × ℤ,
      (∀ i : Fin 3, zCoord n i = zCoord m i ∨ zCoord n i = zCoord m i + 1) → n ∈ cornersOf m := by
    intro m n h
    have h0 : n.1 = m.1 ∨ n.1 = m.1 + 1 := h 0
    have h1 : n.2.1 = m.2.1 ∨ n.2.1 = m.2.1 + 1 := h 1
    have h2 : n.2.2 = m.2.2 ∨ n.2.2 = m.2.2 + 1 := h 2
    rcases m with ⟨m₀, m₁, m₂⟩; rcases n with ⟨n₀, n₁, n₂⟩
    dsimp only at h0 h1 h2
    simp only [cornersOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      Prod.mk.injEq]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, 0, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, 1, Or.inr rfl, by omega, by omega, by omega⟩
    · exact ⟨0, Or.inl rfl, 1, Or.inr rfl, 0, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨0, Or.inl rfl, 1, Or.inr rfl, 1, Or.inr rfl, by omega, by omega, by omega⟩
    · exact ⟨1, Or.inr rfl, 0, Or.inl rfl, 0, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨1, Or.inr rfl, 0, Or.inl rfl, 1, Or.inr rfl, by omega, by omega, by omega⟩
    · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, 0, Or.inl rfl, by omega, by omega, by omega⟩
    · exact ⟨1, Or.inr rfl, 1, Or.inr rfl, 1, Or.inr rfl, by omega, by omega, by omega⟩

  let allCandidates : List ((ℤ × ℤ × ℤ) × (Bool × Bool × Bool)) :=
    ℳ.flatMap (fun m => (cornersOf m).flatMap (fun n => allMasks.map (fun mask => (n, mask))))
  have hCandMem : ∀ m ∈ ℳ, ∀ nm, inCubeSkel m nm → nm ∈ allCandidates := by
    intro m hm nm hIn
    simp only [allCandidates, List.mem_flatMap, List.mem_map]
    refine ⟨m, hm, nm.1, hCornersMem m nm.1 (fun i => ?_), nm.2, hAllMasks nm.2, rfl⟩
    have hi := hIn i
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hi
    · exact hi
    · exact Or.inl hi

  let skelList (k : ℕ) : List ((ℤ × ℤ × ℤ) × (Bool × Bool × Bool)) :=
    (allCandidates.filter (fun nm =>
      @decide (maskCount nm.2 ≤ k ∧ ∃ m ∈ ℳ, inCubeSkel m nm) (Classical.propDecidable _))).dedup
  let exactList (k : ℕ) : List ((ℤ × ℤ × ℤ) × (Bool × Bool × Bool)) :=
    (allCandidates.filter (fun nm =>
      @decide (maskCount nm.2 = k ∧ ∃ m ∈ ℳ, inCubeSkel m nm) (Classical.propDecidable _))).dedup
  have hSkelList_iff : ∀ k nm, nm ∈ skelList k ↔ (maskCount nm.2 ≤ k ∧ ∃ m ∈ ℳ, inCubeSkel m nm) := by
    intro k nm
    rw [List.mem_dedup, List.mem_filter]
    constructor
    · rintro ⟨_, hdec⟩; simpa only [decide_eq_true_eq] using hdec
    · rintro ⟨hk, m, hm, hIn⟩
      exact ⟨hCandMem m hm nm hIn,
        @decide_eq_true (maskCount nm.2 ≤ k ∧ ∃ m ∈ ℳ, inCubeSkel m nm) (Classical.propDecidable _)
          ⟨hk, m, hm, hIn⟩⟩
  have hExactList_iff : ∀ k nm, nm ∈ exactList k ↔ (maskCount nm.2 = k ∧ ∃ m ∈ ℳ, inCubeSkel m nm) := by
    intro k nm
    rw [List.mem_dedup, List.mem_filter]
    constructor
    · rintro ⟨_, hdec⟩; simpa only [decide_eq_true_eq] using hdec
    · rintro ⟨hk, m, hm, hIn⟩
      exact ⟨hCandMem m hm nm hIn,
        @decide_eq_true (maskCount nm.2 = k ∧ ∃ m ∈ ℳ, inCubeSkel m nm) (Classical.propDecidable _)
          ⟨hk, m, hm, hIn⟩⟩
  let skelSet (k : ℕ) (r : ℝ) : Set R3 :=
    {x : R3 | ∃ nm ∈ skelList k, x ∈ closedBox3 (skelLo r nm) (skelHi r nm)}
  have hSkelPart : ∀ k r, 0 < r → r < δ / 2 →
      ∃ cells, IsPolyCellPartition (skelSet k r) cells := by
    intro k r hr hrδ
    exact ⟨_, hBoxListPart (skelList k) (skelLo r) (skelHi r) (List.nodup_dedup _)
      (fun nm _ => hCoreLt r r hrδ hr nm) (fun nm₁ _ nm₂ _ => hSkelDisj r hr hrδ nm₁ nm₂)⟩

  
  have hSnapCoord : ∀ (m_i n_i : ℤ) (b : Bool) (r' r x_i : ℝ),
      0 < r' → r' ≤ r → r < δ / 2 →
      (if b then n_i = m_i else (n_i = m_i ∨ n_i = m_i + 1)) →
      (if b then (n_i : ℝ) * δ + r' ≤ x_i ∧ x_i ≤ (n_i : ℝ) * δ + δ - r'
       else (n_i : ℝ) * δ - r' ≤ x_i ∧ x_i ≤ (n_i : ℝ) * δ + r') →
      ∃ (n'_i : ℤ) (b' : Bool),
        (b' = true → b = true ∧ (m_i : ℝ) * δ + r ≤ x_i ∧ x_i ≤ (m_i : ℝ) * δ + δ - r) ∧
        (if b' then n'_i = m_i else (n'_i = m_i ∨ n'_i = m_i + 1)) ∧
        (if b' then (n'_i : ℝ) * δ + r ≤ x_i ∧ x_i ≤ (n'_i : ℝ) * δ + δ - r
         else (n'_i : ℝ) * δ - r ≤ x_i ∧ x_i ≤ (n'_i : ℝ) * δ + r) := by
    intro m_i n_i b r' r x_i hr' hle hrδ hIn hx
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hIn hx
      exact ⟨n_i, false, fun h => Bool.noConfusion h, hIn, by simp; constructor <;> linarith⟩
    · simp only [↓reduceIte] at hIn hx
      subst hIn
      by_cases hlo : x_i ≤ (n_i : ℝ) * δ + r
      · exact ⟨n_i, false, fun h => Bool.noConfusion h, Or.inl rfl, by simp; constructor <;> linarith⟩
      · by_cases hhi : (n_i : ℝ) * δ + δ - r ≤ x_i
        · refine ⟨n_i + 1, false, fun h => Bool.noConfusion h, Or.inr rfl, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one, add_mul, one_mul]
          constructor <;> linarith
        · exact ⟨n_i, true, fun _ => ⟨rfl, by linarith, by linarith⟩, rfl,
            by simp; constructor <;> linarith⟩

  have hSkelMono : ∀ k (r' r : ℝ), 0 < r' → r' ≤ r → r < δ / 2 →
      skelSet k r' ⊆ skelSet k r := by
    rintro k r' r hr' hle hrδ x ⟨nm, hnm, hx⟩
    obtain ⟨hk, m, hm, hIn⟩ := (hSkelList_iff k nm).mp hnm
    have hCoord : ∀ i : Fin 3, ∃ (n'_i : ℤ) (b' : Bool),
        (b' = true → maskBit nm.2 i = true) ∧
        (if b' then n'_i = zCoord m i else (n'_i = zCoord m i ∨ n'_i = zCoord m i + 1)) ∧
        (if b' then (n'_i : ℝ) * δ + r ≤ x i ∧ x i ≤ (n'_i : ℝ) * δ + δ - r
         else (n'_i : ℝ) * δ - r ≤ x i ∧ x i ≤ (n'_i : ℝ) * δ + r) := by
      intro i
      have hxi := hx i
      rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply] at hxi
      obtain ⟨n'_i, b', hb', hIn', hx'⟩ := hSnapCoord (zCoord m i) (zCoord nm.1 i) (maskBit nm.2 i)
        r' r (x i) hr' hle hrδ (hIn i) (by cases hbit : maskBit nm.2 i <;> simpa [hbit] using hxi)
      exact ⟨n'_i, b', fun ht => (hb' ht).1, hIn', hx'⟩
    obtain ⟨n₀, b₀, hm₀, hIn₀, hx₀⟩ := hCoord 0
    obtain ⟨n₁, b₁, hm₁, hIn₁, hx₁⟩ := hCoord 1
    obtain ⟨n₂, b₂, hm₂, hIn₂, hx₂⟩ := hCoord 2
    let nm' : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) := ((n₀, n₁, n₂), (b₀, b₁, b₂))
    have hMonoMask : ∀ i : Fin 3, maskBit nm'.2 i = true → maskBit nm.2 i = true := by
      intro i; fin_cases i <;> [exact hm₀; exact hm₁; exact hm₂]
    refine ⟨nm', (hSkelList_iff k nm').mpr ⟨le_trans (hmaskCount_mono _ _ hMonoMask) hk, m, hm, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> [exact hIn₀; exact hIn₁; exact hIn₂]
    · intro i
      rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply]
      fin_cases i <;> dsimp [nm', zCoord, maskBit]
      · cases b₀ <;> simpa using hx₀
      · cases b₁ <;> simpa using hx₁
      · cases b₂ <;> simpa using hx₂

  have hSkelStepCover : ∀ (k : ℕ), 1 ≤ k → ∀ (r_next r_half : ℝ),
      0 < r_next → r_next ≤ r_half → r_half < δ / 2 →
      skelSet k r_next ⊆ skelSet (k - 1) r_half ∪
        {x : R3 | ∃ nm ∈ exactList k, x ∈ closedBox3 (coreLo r_half r_next nm) (coreHi r_half r_next nm)} := by
    rintro k hk1 r_next r_half hr_next hle hr_half x ⟨nm, hnm, hx⟩
    obtain ⟨hk, m, hm, hIn⟩ := (hSkelList_iff k nm).mp hnm
    rcases lt_or_eq_of_le hk with hlt_k | heq_k
    · left
      exact hSkelMono (k - 1) r_next r_half hr_next hle hr_half
        ⟨nm, (hSkelList_iff (k - 1) nm).mpr ⟨by omega, m, hm, hIn⟩, hx⟩
    · by_cases hAllCore : ∀ i : Fin 3, maskBit nm.2 i = true →
          vPt nm.1 i + r_half ≤ x i ∧ x i ≤ vPt nm.1 i + δ - r_half
      · right
        refine ⟨nm, (hExactList_iff k nm).mpr ⟨heq_k, m, hm, hIn⟩, fun i => ?_⟩
        have hxi := hx i
        rw [hCoreLo_apply, hCoreHi_apply] at hxi ⊢
        cases hbit : maskBit nm.2 i
        · simpa [hbit] using hxi
        · simp only [hbit, ↓reduceIte]; exact hAllCore i hbit
      · left
        push_neg at hAllCore
        obtain ⟨i₀, hi₀_true, hi₀_out⟩ := hAllCore
        have hCoord : ∀ i : Fin 3, ∃ (n'_i : ℤ) (b' : Bool),
            (b' = true → maskBit nm.2 i = true ∧
              (zCoord m i : ℝ) * δ + r_half ≤ x i ∧ x i ≤ (zCoord m i : ℝ) * δ + δ - r_half) ∧
            (if b' then n'_i = zCoord m i else (n'_i = zCoord m i ∨ n'_i = zCoord m i + 1)) ∧
            (if b' then (n'_i : ℝ) * δ + r_half ≤ x i ∧ x i ≤ (n'_i : ℝ) * δ + δ - r_half
             else (n'_i : ℝ) * δ - r_half ≤ x i ∧ x i ≤ (n'_i : ℝ) * δ + r_half) := by
          intro i
          have hxi := hx i
          rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply] at hxi
          exact hSnapCoord (zCoord m i) (zCoord nm.1 i) (maskBit nm.2 i)
            r_next r_half (x i) hr_next hle hr_half (hIn i)
            (by cases hbit : maskBit nm.2 i <;> simpa [hbit] using hxi)
        obtain ⟨n₀, b₀, hm₀, hIn₀, hx₀⟩ := hCoord 0
        obtain ⟨n₁, b₁, hm₁, hIn₁, hx₁⟩ := hCoord 1
        obtain ⟨n₂, b₂, hm₂, hIn₂, hx₂⟩ := hCoord 2
        let nm' : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) := ((n₀, n₁, n₂), (b₀, b₁, b₂))
        have hMonoMask : ∀ i : Fin 3, maskBit nm'.2 i = true → maskBit nm.2 i = true := by
          intro i ht; fin_cases i <;> [exact (hm₀ ht).1; exact (hm₁ ht).1; exact (hm₂ ht).1]
        have hb_i₀_false : maskBit nm'.2 i₀ = false := by
          by_contra hb_true
          simp only [Bool.not_eq_false] at hb_true
          have h_in_half : (zCoord m i₀ : ℝ) * δ + r_half ≤ x i₀ ∧ x i₀ ≤ (zCoord m i₀ : ℝ) * δ + δ - r_half := by
            fin_cases i₀
            · exact (hm₀ hb_true).2
            · exact (hm₁ hb_true).2
            · exact (hm₂ hb_true).2
          have hnm_eq : zCoord nm.1 i₀ = zCoord m i₀ := by
            have := hIn i₀; simpa [hi₀_true] using this
          rw [hvPt_apply, hnm_eq] at hi₀_out
          have := hi₀_out h_in_half.1
          linarith [h_in_half.2]
        have hlt_cnt : maskCount nm'.2 < maskCount nm.2 :=
          hmaskCount_strict nm'.2 nm.2 hMonoMask ⟨i₀, hb_i₀_false, hi₀_true⟩
        refine ⟨nm', (hSkelList_iff (k - 1) nm').mpr ⟨by omega, m, hm, ?_⟩, ?_⟩
        · intro i; fin_cases i <;> [exact hIn₀; exact hIn₁; exact hIn₂]
        · intro i
          rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply]
          fin_cases i <;> dsimp [nm', zCoord, maskBit]
          · cases b₀ <;> simpa using hx₀
          · cases b₁ <;> simpa using hx₁
          · cases b₂ <;> simpa using hx₂

  have hGridSubSkel3 : ∀ r : ℝ, 0 < r → r < δ / 2 →
      ∀ m ∈ ℳ, gridCube m ⊆ skelSet 3 r := by
    intro r hr hrδ m hm x hx
    have hCoord : ∀ i : Fin 3, ∃ (n'_i : ℤ) (b' : Bool),
        (if b' then n'_i = zCoord m i else (n'_i = zCoord m i ∨ n'_i = zCoord m i + 1)) ∧
        (if b' then (n'_i : ℝ) * δ + r ≤ x i ∧ x i ≤ (n'_i : ℝ) * δ + δ - r
         else (n'_i : ℝ) * δ - r ≤ x i ∧ x i ≤ (n'_i : ℝ) * δ + r) := by
      intro i
      have hxi := hx i
      rw [hvPt_apply, hgridHi_apply] at hxi
      by_cases hlo : x i ≤ (zCoord m i : ℝ) * δ + r
      · exact ⟨zCoord m i, false, Or.inl rfl, by simp; constructor <;> linarith⟩
      · by_cases hhi : (zCoord m i : ℝ) * δ + δ - r ≤ x i
        · refine ⟨zCoord m i + 1, false, Or.inr rfl, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one, add_mul, one_mul]
          constructor <;> linarith
        · exact ⟨zCoord m i, true, rfl, by simp; constructor <;> linarith⟩
    obtain ⟨n₀, b₀, hIn₀, hx₀⟩ := hCoord 0
    obtain ⟨n₁, b₁, hIn₁, hx₁⟩ := hCoord 1
    obtain ⟨n₂, b₂, hIn₂, hx₂⟩ := hCoord 2
    let nm' : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) := ((n₀, n₁, n₂), (b₀, b₁, b₂))
    have hcnt3 : maskCount nm'.2 ≤ 3 := by
      dsimp [nm', maskCount]; cases b₀ <;> cases b₁ <;> cases b₂ <;> decide
    refine ⟨nm', (hSkelList_iff 3 nm').mpr ⟨hcnt3, m, hm, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> [exact hIn₀; exact hIn₁; exact hIn₂]
    · intro i
      rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply]
      fin_cases i <;> dsimp [nm', zCoord, maskBit]
      · cases b₀ <;> simpa using hx₀
      · cases b₁ <;> simpa using hx₁
      · cases b₂ <;> simpa using hx₂

  
  have hActiveInCollarAndDiam : ∀ nm, (∃ m ∈ ℳ, inCubeSkel m nm) →
      ∀ x y : R3,
        (∀ i : Fin 3, if maskBit nm.2 i then vPt nm.1 i < x i ∧ x i < vPt nm.1 i + δ
                      else |x i - vPt nm.1 i| < δ / 2) →
        (∀ i : Fin 3, if maskBit nm.2 i then vPt nm.1 i < y i ∧ y i < vPt nm.1 i + δ
                      else |y i - vPt nm.1 i| < δ / 2) →
        y ∈ N_collar ∧ ‖y - x‖ < η_uc := by
    rintro nm ⟨m, hm, hIn⟩ x y hx hy
    refine ⟨⟨m, hm, fun i => ?_⟩, ?_⟩
    · have hyi := hy i
      have hIni := hIn i
      rw [hvPt_apply, hgridHi_apply]
      rw [hvPt_apply] at hyi
      cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hyi hIni
      · rcases abs_lt.mp hyi with ⟨h1, h2⟩
        rcases hIni with heq | heq <;> rw [heq] at h1 h2
        · constructor <;> linarith
        · push_cast at h1 h2; constructor <;> linarith
      · rw [hIni] at hyi; constructor <;> linarith
    · have hle : ‖y - x‖ ≤ 2 * δ := by
        refine hNorm_le_two_sup (y - x) δ (le_of_lt hδ) (fun i => ?_)
        have hxi := hx i; have hyi := hy i
        change |y i - x i| ≤ δ
        cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi hyi
        · rcases abs_lt.mp hxi with ⟨hx1, hx2⟩
          rcases abs_lt.mp hyi with ⟨hy1, hy2⟩
          rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
      dsimp [δ] at hle
      linarith [hη_uc]

  
  
  
  let scale0 : Fin 3 → ℝ := fun _ => δ / 6
  have hscale0 : ∀ i, 0 < scale0 i := fun _ => by dsimp [scale0]; linarith
  let A0_fwd := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) => permAffFwd (vPt nm.1) scale0 1
  let A0_inv := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) => permAffInv (vPt nm.1) scale0 1
  let U0 : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → Set R3 := fun nm =>
    {x : R3 | ∀ i : Fin 3, |x i - vPt nm.1 i| < δ / 3}
  have hStage0_each : ∀ nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool),
      ∃ (r₀ : ℝ) (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        r₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        Continuous h' ∧ Continuous h'_inv ∧
        (∀ x, h'_inv (h' x) = x) ∧ (∀ y, h' (h'_inv y) = y) ∧
        (∀ x, x ∉ U0 nm → h' x = Φ.H 1 x) ∧
        (maskCount nm.2 = 0 →
          IsPiecewiseAffineMapOn (closedBox3 (skelLo ((δ / 6) * r₀) nm) (skelHi ((δ / 6) * r₀) nm)) h') ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x, E (0, x) = Φ.H 1 x) ∧ (∀ x, E (1, x) = h' x) := by
    intro nm
    let h₀ := (Φ.H 1) ∘ (A0_fwd nm)
    let h₀_inv := (A0_inv nm) ∘ (Φ.Hinv 1)
    obtain ⟨r₀, h₀', h₀'_inv, E₀, hr₀, hCh, hChi, hLh, hRh, hOut, hPA₀, hCE, hInjE, hE0, hE1, _⟩ :=
      zero_handle_pl_straightening h₀ h₀_inv
        (hCont_Φ1.comp (A0_fwd nm).continuous_of_finiteDimensional)
        ((A0_inv nm).continuous_of_finiteDimensional.comp hCont_Φinv1)
        (fun u => by dsimp [h₀, h₀_inv]; rw [Φ.inv_left 1, hPermAff_left _ _ _ hscale0])
        (fun y => by dsimp [h₀, h₀_inv]; rw [hPermAff_right _ _ _ hscale0, Φ.inv_right 1])
    let h' : R3 → R3 := fun x => h₀' (A0_inv nm x)
    let h'_inv : R3 → R3 := fun y => A0_fwd nm (h₀'_inv y)
    let E : ℝ × R3 → R3 := fun p => E₀ (p.1, A0_inv nm p.2)
    refine ⟨r₀, h', h'_inv, E, hr₀,
      hCh.comp (A0_inv nm).continuous_of_finiteDimensional,
      (A0_fwd nm).continuous_of_finiteDimensional.comp hChi,
      fun x => by dsimp [h', h'_inv]; rw [hLh, hPermAff_right _ _ _ hscale0],
      fun y => by dsimp [h', h'_inv]; rw [hPermAff_left _ _ _ hscale0, hRh],
      ?_, ?_,
      hCE.comp (continuous_fst.prodMk ((A0_inv nm).continuous_of_finiteDimensional.comp continuous_snd)),
      fun s hs => (hInjE s hs).comp (Function.LeftInverse.injective (hPermAff_right _ _ _ hscale0)),
      fun x => by dsimp [E, h₀, A0_inv, A0_fwd]; rw [hE0]; dsimp [h₀, A0_fwd]; rw [hPermAff_right _ _ _ hscale0],
      fun x => by dsimp [E, h']; rw [hE1]⟩
    · intro x hx
      have hu_out : A0_inv nm x ∉ openCube3 2 := by
        intro hu; apply hx; intro i
        have hi : |(A0_inv nm x) i| < 2 := hu i
        rw [hPermAffInv_apply] at hi
        change |((δ / 6)⁻¹) * (x i - vPt nm.1 i)| < 2 at hi
        rw [abs_mul, abs_inv, abs_of_pos (by linarith)] at hi
        have hpos6 : (0 : ℝ) < δ / 6 := by linarith
        have := (inv_mul_lt_iff₀ hpos6).mp hi
        linarith
      dsimp [h']; rw [hOut _ hu_out]; dsimp [h₀]; rw [hPermAff_right _ _ _ hscale0]
    · intro hmc
      have hMaskFalse : ∀ i : Fin 3, maskBit nm.2 i = false := by
        rcases nm with ⟨n, b₀, b₁, b₂⟩
        cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc
        intro i; fin_cases i <;> rfl
      have hImg : A0_fwd nm '' closedCube3 r₀ =
          closedBox3 (skelLo ((δ / 6) * r₀) nm) (skelHi ((δ / 6) * r₀) nm) := by
        ext x; constructor
        · rintro ⟨u, hu, rfl⟩ i
          rw [hPermAff_apply, hCoreLo_apply, hCoreHi_apply, hMaskFalse i]
          simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
          rcases abs_le.mp (hu i) with ⟨h1, h2⟩
          dsimp [scale0]; constructor <;> nlinarith
        · intro hx
          refine ⟨A0_inv nm x, fun i => ?_, hPermAff_right _ _ _ hscale0 x⟩
          have hxi := hx i
          rw [hCoreLo_apply, hCoreHi_apply, hMaskFalse i] at hxi
          simp only [Bool.false_eq_true, ↓reduceIte] at hxi
          rw [hPermAffInv_apply]; change |(δ / 6)⁻¹ * (x i - vPt nm.1 i)| ≤ r₀
          rw [abs_mul, abs_inv, abs_of_pos (by linarith)]
          have hpos6 : (0 : ℝ) < δ / 6 := by linarith
          rw [inv_mul_le_iff₀ hpos6, abs_le]
          constructor <;> linarith [hxi.1, hxi.2]
      exact hPushforwardPA (closedCube3 r₀) _ h₀' (A0_fwd nm) (A0_inv nm)
        (hPermAff_left _ _ _ hscale0) (hPermAff_right _ _ _ hscale0) hImg hPA₀

  choose r0_of h0_loc h0_loc_inv E0_loc hStage0_props using hStage0_each
  have hU0_sub_skel : ∀ nm ∈ exactList 0, U0 nm ⊆ openBox3 (skelLo (δ / 3) nm) (skelHi (δ / 3) nm) := by
    intro nm hnm x hx i
    have hmc : maskCount nm.2 = 0 := ((hExactList_iff 0 nm).mp hnm).1
    have hMaskFalse : maskBit nm.2 i = false := by
      rcases nm with ⟨n, b₀, b₁, b₂⟩
      cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc
      fin_cases i <;> rfl
    rw [hCoreLo_apply, hCoreHi_apply, hMaskFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases abs_lt.mp (hx i) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hU0_disj : ∀ a ∈ exactList 0, ∀ b ∈ exactList 0, a ≠ b → Disjoint (U0 a) (U0 b) :=
    fun a ha b hb hne =>
      (hSkelDisj (δ / 3) (by linarith) (by linarith) a b hne).mono (hU0_sub_skel a ha) (hU0_sub_skel b hb)

  obtain ⟨h0_map, h0_inv, Φ_0, E_0, hCh0, hCh0i, hLh0, hRh0, hEqΦ0, hOutΦ0, hInΦ0, hLocEq0,
      hCE0, hInjE0, hE0_0, hE0_1⟩ :=
    hStagePatch (exactList 0) (List.nodup_dedup _) U0 hU0_disj (Φ.H 1) (Φ.Hinv 1)
      hCont_Φ1 hCont_Φinv1 (Φ.inv_left 1) (Φ.inv_right 1) h0_loc h0_loc_inv E0_loc
      (fun a _ => by
        obtain ⟨_, c1, c2, l1, r1, out1, _, cE, injE, e0, e1⟩ := hStage0_props a
        exact ⟨c1, c2, l1, r1, out1, cE, injE, e0, e1⟩)

  let ρ₀ : ℝ := (exactList 0).foldr (fun nm acc => min ((δ / 6) * r0_of nm) acc) (δ / 12)
  have hρ₀_props : 0 < ρ₀ ∧ ρ₀ ≤ δ / 12 ∧ ∀ nm ∈ exactList 0, ρ₀ ≤ (δ / 6) * r0_of nm := by
    have hFold : ∀ L : List ((ℤ × ℤ × ℤ) × (Bool × Bool × Bool)),
        0 < L.foldr (fun nm acc => min ((δ / 6) * r0_of nm) acc) (δ / 12) ∧
        L.foldr (fun nm acc => min ((δ / 6) * r0_of nm) acc) (δ / 12) ≤ δ / 12 ∧
        ∀ nm ∈ L, L.foldr (fun nm acc => min ((δ / 6) * r0_of nm) acc) (δ / 12) ≤ (δ / 6) * r0_of nm := by
      intro L; induction L with
      | nil => dsimp; exact ⟨by linarith, le_rfl, by simp⟩
      | cons a as ih =>
        have hr_a : 0 < (δ / 6) * r0_of a := mul_pos (by linarith) (hStage0_props a).1.1
        refine ⟨lt_min hr_a ih.1, le_trans (min_le_right _ _) ih.2.1, ?_⟩
        intro nm hnm
        rcases List.mem_cons.mp hnm with rfl | hmem
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih.2.2 nm hmem)
    exact hFold (exactList 0)
  obtain ⟨hρ₀_pos, hρ₀_le, hρ₀_mem_le⟩ := hρ₀_props

  have hPA_skel0 : IsPiecewiseAffineMapOn (skelSet 0 ρ₀) h0_map := by
    have hListEq : skelList 0 = exactList 0 := by
      simp only [skelList, exactList]; congr 2; funext nm; simp
    change IsPiecewiseAffineMapOn
      {x : R3 | ∃ nm ∈ skelList 0, x ∈ closedBox3 (skelLo ρ₀ nm) (skelHi ρ₀ nm)} h0_map
    rw [hListEq]
    refine (hBoxListPA (exactList 0) (skelLo ρ₀) (skelHi ρ₀) h0_map (List.nodup_dedup _)
      (fun nm _ => hCoreLt ρ₀ ρ₀ (by linarith) hρ₀_pos nm)
      (fun a _ b _ => hSkelDisj ρ₀ hρ₀_pos (by linarith) a b) ?_).2
    intro nm hnm
    have hmc : maskCount nm.2 = 0 := ((hExactList_iff 0 nm).mp hnm).1
    have hMaskFalse : ∀ i : Fin 3, maskBit nm.2 i = false := by
      rcases nm with ⟨n, b₀, b₁, b₂⟩
      cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc
      intro i; fin_cases i <;> rfl
    have hPA_big : IsPiecewiseAffineMapOn
        (closedBox3 (skelLo ((δ / 6) * r0_of nm) nm) (skelHi ((δ / 6) * r0_of nm) nm)) (h0_loc nm) :=
      (hStage0_props nm).2.2.2.2.2.2.1 hmc
    have hr_nm_pos : 0 < (δ / 6) * r0_of nm := mul_pos (by linarith) (hStage0_props nm).1.1
    have hPart_small : IsPolyCellPartition (closedBox3 (skelLo ρ₀ nm) (skelHi ρ₀ nm))
        [boxPolyCell (skelLo ρ₀ nm) (skelHi ρ₀ nm)] := by
      simpa using hBoxListPart [nm] (skelLo ρ₀) (skelHi ρ₀) (List.nodup_singleton nm)
        (fun a ha => by rw [List.mem_singleton.mp ha]; exact hCoreLt ρ₀ ρ₀ (by linarith) hρ₀_pos nm) (by simp)
    have hSub_small : closedBox3 (skelLo ρ₀ nm) (skelHi ρ₀ nm) ⊆
        closedBox3 (skelLo ((δ / 6) * r0_of nm) nm) (skelHi ((δ / 6) * r0_of nm) nm) := by
      intro x hx i
      have hxi := hx i
      rw [hCoreLo_apply, hCoreHi_apply, hMaskFalse i] at hxi ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hxi ⊢
      have hle_nm := hρ₀_mem_le nm hnm
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hPA_loc_small : IsPiecewiseAffineMapOn (closedBox3 (skelLo ρ₀ nm) (skelHi ρ₀ nm)) (h0_loc nm) :=
      poly_cell_partition_restriction_and_pullback.1 _ _ _ _ hPart_small hSub_small hPA_big
    have hEqOn_small : Set.EqOn h0_map (h0_loc nm) (closedBox3 (skelLo ρ₀ nm) (skelHi ρ₀ nm)) := by
      intro x hx
      refine hLocEq0 nm hnm x (fun b hb hne => ?_)
      have hxin : x ∈ openBox3 (skelLo (δ / 3) nm) (skelHi (δ / 3) nm) := by
        intro i; have hxi := hx i
        rw [hCoreLo_apply, hCoreHi_apply, hMaskFalse i] at hxi ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hxi ⊢
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      exact fun hxb => Set.disjoint_left.mp
        (hSkelDisj (δ / 3) (by linarith) (by linarith) nm b hne.symm) hxin (hU0_sub_skel b hb hxb)
    exact ⟨hPA_loc_small.1.congr hEqOn_small,
      let ⟨cells, hP, hA⟩ := hPA_loc_small.2
      ⟨cells, hP, fun H hH => let ⟨A, hEqA⟩ := hA H hH
        ⟨A, (hEqOn_small.mono (fun x hx => by rw [hP.2.2]; exact ⟨H, hH, hx⟩)).trans hEqA⟩⟩⟩

  
  have hPA_congr : ∀ {X : Set R3} {F G : R3 → R3},
      Set.EqOn F G X → IsPiecewiseAffineMapOn X G → IsPiecewiseAffineMapOn X F := by
    intro X F G hEq ⟨hContG, cells, hP, hA⟩
    refine ⟨hContG.congr hEq, cells, hP, fun H hH => ?_⟩
    obtain ⟨A, hEqA⟩ := hA H hH
    exact ⟨A, (hEq.mono (fun x hx => by rw [hP.2.2]; exact ⟨H, hH, hx⟩)).trans hEqA⟩

  
  have hCombineSkelAndCores : ∀ (k : ℕ), 1 ≤ k → ∀ (r_next r_half : ℝ) (F : R3 → R3),
      0 < r_next → r_next ≤ r_half → r_half < δ / 2 →
      IsPiecewiseAffineMapOn (skelSet (k - 1) r_half) F →
      (∀ nm ∈ exactList k,
        IsPiecewiseAffineMapOn (closedBox3 (coreLo r_half r_next nm) (coreHi r_half r_next nm)) F) →
      IsPiecewiseAffineMapOn (skelSet k r_next) F := by
    intro k hk1 r_next r_half F hr_next hle hr_half hPA_prev hPA_cores
    have hr_half_pos : 0 < r_half := lt_of_lt_of_le hr_next hle
    let L_comb := skelList (k - 1) ++ exactList k
    have hNodup_comb : L_comb.Nodup := by
      refine List.Nodup.append (List.nodup_dedup _) (List.nodup_dedup _) ?_
      intro nm h1 h2
      have hc1 : maskCount nm.2 ≤ k - 1 := ((hSkelList_iff (k - 1) nm).mp h1).1
      have hc2 : maskCount nm.2 = k := ((hExactList_iff k nm).mp h2).1
      omega
    let lo_c := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) =>
      if maskCount nm.2 = k then coreLo r_half r_next nm else skelLo r_half nm
    let hi_c := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) =>
      if maskCount nm.2 = k then coreHi r_half r_next nm else skelHi r_half nm
    have hSubOpen_c : ∀ nm, openBox3 (lo_c nm) (hi_c nm) ⊆ openBox3 (skelLo r_half nm) (skelHi r_half nm) := by
      intro nm x hx i
      dsimp only [lo_c, hi_c] at hx
      split_ifs at hx
      · have hxi := hx i
        rw [hCoreLo_apply, hCoreHi_apply] at hxi ⊢
        cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
        · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
        · exact hxi
      · exact hx i
    have hPA_comb : IsPiecewiseAffineMapOn {x : R3 | ∃ nm ∈ L_comb, x ∈ closedBox3 (lo_c nm) (hi_c nm)} F := by
      refine (hBoxListPA L_comb lo_c hi_c F hNodup_comb
        (fun nm _ i => by
          dsimp only [lo_c, hi_c]; split_ifs
          · exact hCoreLt r_half r_next hr_half hr_next nm i
          · exact hCoreLt r_half r_half hr_half hr_half_pos nm i)
        (fun a _ b _ hne =>
          (hSkelDisj r_half hr_half_pos hr_half a b hne).mono (hSubOpen_c a) (hSubOpen_c b))
        ?_).2
      intro nm hnm
      rcases List.mem_append.mp hnm with h1 | h2
      · have hne_k : maskCount nm.2 ≠ k := by
          have hc1 := ((hSkelList_iff (k - 1) nm).mp h1).1; omega
        simp only [lo_c, hi_c, hne_k, ↓reduceIte]
        have hP1 : IsPolyCellPartition (closedBox3 (skelLo r_half nm) (skelHi r_half nm))
            [boxPolyCell (skelLo r_half nm) (skelHi r_half nm)] := by
          simpa using hBoxListPart [nm] (skelLo r_half) (skelHi r_half) (List.nodup_singleton nm)
            (fun a ha => by rw [List.mem_singleton.mp ha]; exact hCoreLt r_half r_half hr_half hr_half_pos nm) (by simp)
        exact poly_cell_partition_restriction_and_pullback.1 _ (skelSet (k - 1) r_half) _ F hP1
          (fun x hx => ⟨nm, h1, hx⟩) hPA_prev
      · have heq_k : maskCount nm.2 = k := ((hExactList_iff k nm).mp h2).1
        simp only [lo_c, hi_c, heq_k, ↓reduceIte]
        exact hPA_cores nm h2
    obtain ⟨cells_k, hPart_k⟩ := hSkelPart k r_next hr_next (lt_of_le_of_lt hle hr_half)
    refine poly_cell_partition_restriction_and_pullback.1 _ _ cells_k F hPart_k ?_ hPA_comb
    intro x hx
    rcases hSkelStepCover k hk1 r_next r_half hr_next hle hr_half hx with ⟨nm, h1, hx1⟩ | ⟨nm, h2, hx2⟩
    · have hne_k : maskCount nm.2 ≠ k := by
        have hc1 := ((hSkelList_iff (k - 1) nm).mp h1).1; omega
      exact ⟨nm, List.mem_append_left _ h1, by simp only [lo_c, hi_c, hne_k, ↓reduceIte]; exact hx1⟩
    · have heq_k : maskCount nm.2 = k := ((hExactList_iff k nm).mp h2).1
      exact ⟨nm, List.mem_append_right _ h2, by simp only [lo_c, hi_c, heq_k, ↓reduceIte]; exact hx2⟩

  
  have hSkelPrevDisjSupport : ∀ (k : ℕ), 1 ≤ k → ∀ (r_f r_half : ℝ),
      0 < r_f → r_f ≤ r_half → r_half < δ / 2 →
      ∀ nm ∈ exactList k, ∀ x ∈ skelSet (k - 1) r_half,
        x ∉ openBox3 (coreLo r_half r_f nm) (coreHi r_half r_f nm) := by
    rintro k hk1 r_f r_half hrf hle hr_half nm hnm x ⟨nm', hnm', hx'⟩ hx_u
    have hmc : maskCount nm.2 = k := ((hExactList_iff k nm).mp hnm).1
    obtain ⟨hmc', _⟩ := (hSkelList_iff (k - 1) nm').mp hnm'
    have hMono : ∀ i : Fin 3, maskBit nm.2 i = true → maskBit nm'.2 i = true := by
      intro i hi_true
      by_contra hi'_false
      simp only [Bool.not_eq_true] at hi'_false
      have h1 := hx_u i; have h2 := hx' i
      rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply, hi_true] at h1
      rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply, hi'_false] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      set k₁ : ℤ := zCoord nm.1 i
      set k₂ : ℤ := zCoord nm'.1 i
      rcases le_or_gt k₂ k₁ with hle_z | hgt_z
      · have : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hle_z
        nlinarith [h1.1, h2.2]
      · have hge1 : k₁ + 1 ≤ k₂ := hgt_z
        have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hge1
        nlinarith [h1.2, h2.1]
    have := hmaskCount_mono nm.2 nm'.2 hMono
    omega

  
  
  
  let r₁ : ℝ := ρ₀ / 6
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁_le_half : r₁ ≤ ρ₀ / 2 := by dsimp [r₁]; linarith
  have hρ₀_half_lt : ρ₀ / 2 < δ / 2 := by linarith
  let L₁ : ℝ := (δ - ρ₀) / 2
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; linarith
  let η₁ : ℝ := min (1 / 4) (ρ₀ / (4 * L₁))
  have hη₁_mem : η₁ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (div_pos hρ₀_pos (by linarith)),
     lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hη₁_L₁ : η₁ * L₁ ≤ ρ₀ / 4 := by
    have : η₁ ≤ ρ₀ / (4 * L₁) := min_le_right _ _
    have h4L : 0 < 4 * L₁ := by linarith
    have := (le_div_iff₀ h4L).mp this
    linarith

  obtain ⟨cells_s0_half, hPart_s0_half⟩ := hSkelPart 0 (ρ₀ / 2) (by linarith) hρ₀_half_lt
  have hPA_skel0_half : IsPiecewiseAffineMapOn (skelSet 0 (ρ₀ / 2)) h0_map :=
    poly_cell_partition_restriction_and_pullback.1 _ _ cells_s0_half h0_map hPart_s0_half
      (hSkelMono 0 (ρ₀ / 2) ρ₀ (by linarith) (by linarith) (by linarith)) hPA_skel0

  let edgeAxis : Bool × Bool × Bool → Fin 3 := fun m =>
    if m.1 then 0 else if m.2.1 then 1 else 2
  have hEdgeAxis_spec : ∀ m : Bool × Bool × Bool, maskCount m = 1 →
      ∀ i : Fin 3, maskBit m i = true ↔ i = edgeAxis m := by
    rintro ⟨b₀, b₁, b₂⟩ hmc i
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc <;>
      fin_cases i <;> simp [maskBit, edgeAxis]
  let c1_of := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) =>
    WithLp.toLp 2 (fun i : Fin 3 => if i = edgeAxis nm.2 then vPt nm.1 i + δ / 2 else vPt nm.1 i)
  let s1_of := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) =>
    fun i : Fin 3 => if i = edgeAxis nm.2 then L₁ else r₁
  have hs1_pos : ∀ nm i, 0 < s1_of nm i := by intro nm i; dsimp [s1_of]; split_ifs <;> linarith
  let σ1_of := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) => Equiv.swap (0 : Fin 3) (edgeAxis nm.2)
  let A1_fwd := fun nm => permAffFwd (c1_of nm) (s1_of nm) (σ1_of nm)
  let A1_inv := fun nm => permAffInv (c1_of nm) (s1_of nm) (σ1_of nm)
  let U1 : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → Set R3 :=
    fun nm => openBox3 (coreLo (ρ₀ / 2) (2 * r₁) nm) (coreHi (ρ₀ / 2) (2 * r₁) nm)

  have hStage1_each : ∀ nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool),
      ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        Continuous h' ∧ Continuous h'_inv ∧
        (∀ x, h'_inv (h' x) = x) ∧ (∀ y, h' (h'_inv y) = y) ∧
        (∀ x, x ∉ U1 nm → h' x = h0_map x) ∧
        (nm ∈ exactList 1 →
          IsPiecewiseAffineMapOn (closedBox3 (coreLo (ρ₀ / 2) r₁ nm) (coreHi (ρ₀ / 2) r₁ nm)) h') ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x, E (0, x) = h0_map x) ∧ (∀ x, E (1, x) = h' x) := by
    intro nm
    by_cases hnm : nm ∈ exactList 1
    · obtain ⟨hmc1, m, hm, hIn⟩ := (hExactList_iff 1 nm).mp hnm
      have hBit := hEdgeAxis_spec nm.2 hmc1
      set d : Fin 3 := edgeAxis nm.2
      obtain ⟨cells_ec, hPart_ec⟩ := hPart_endCollar η₁ hη₁_mem
      have hSub_ec : A1_fwd nm '' oneHandleEndCollar η₁ 2 ⊆ skelSet 0 ρ₀ := by
        rintro x ⟨u, ⟨hu0_lo, hu0_hi, hu1, hu2⟩, rfl⟩
        have hu_trans : ∀ i : Fin 3, i ≠ d → |u (σ1_of nm i)| ≤ 2 := by
          intro i hid
          have hne0 : σ1_of nm i ≠ 0 := by
            dsimp [σ1_of]; intro heq
            exact hid ((Equiv.swap (0 : Fin 3) d).injective (heq.trans (Equiv.swap_apply_right 0 d).symm))
          match hkv : σ1_of nm i with
          | ⟨0, _⟩ => exact absurd hkv hne0
          | ⟨1, _⟩ => exact hu1
          | ⟨2, _⟩ => exact hu2
          | ⟨n + 3, hn⟩ => omega
        have hu_d : σ1_of nm d = 0 := Equiv.swap_apply_right 0 d
        rcases abs_le.mp hu0_hi with ⟨hu0_ge, hu0_le⟩
        rcases le_abs.mp hu0_lo with hpos | hneg
        · 
          let n' : ℤ × ℤ × ℤ :=
            (if d.val = 0 then nm.1.1 + 1 else nm.1.1,
             if d.val = 1 then nm.1.2.1 + 1 else nm.1.2.1,
             if d.val = 2 then nm.1.2.2 + 1 else nm.1.2.2)
          let nm' : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) := (n', (false, false, false))
          have hn'_coord : ∀ i : Fin 3, zCoord n' i = if i = d then zCoord nm.1 i + 1 else zCoord nm.1 i := by
            intro i
            have h_eq_iff : i = d ↔ i.val = d.val := ⟨congrArg Fin.val, Fin.ext⟩
            change (if i.val = 0 then (if d.val = 0 then nm.1.1 + 1 else nm.1.1)
                    else if i.val = 1 then (if d.val = 1 then nm.1.2.1 + 1 else nm.1.2.1)
                    else (if d.val = 2 then nm.1.2.2 + 1 else nm.1.2.2)) =
                   if i = d then (if i.val = 0 then nm.1.1 else if i.val = 1 then nm.1.2.1 else nm.1.2.2) + 1
                   else (if i.val = 0 then nm.1.1 else if i.val = 1 then nm.1.2.1 else nm.1.2.2)
            simp only [h_eq_iff]
            have hi_lt : i.val < 3 := i.isLt
            have hd_lt : d.val < 3 := d.isLt
            omega
          have hnm'1 : nm'.1 = n' := rfl
          refine ⟨nm', (hSkelList_iff 0 nm').mpr ⟨by simp [nm', maskCount], m, hm, ?_⟩, ?_⟩
          · intro i
            have hmb_f : maskBit nm'.2 i = false := by fin_cases i <;> rfl
            change if maskBit nm'.2 i = true then zCoord nm'.1 i = zCoord m i
                   else zCoord nm'.1 i = zCoord m i ∨ zCoord nm'.1 i = zCoord m i + 1
            rw [hmb_f, hnm'1, hn'_coord]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hid : i = d
            · simp only [hid, ↓reduceIte]
              have hd_in := hIn d; rw [(hBit d).mpr rfl] at hd_in; simp only [↓reduceIte] at hd_in
              exact Or.inr (by omega)
            · simp only [hid, ↓reduceIte]
              have hi_in := hIn i
              have hbf : maskBit nm.2 i = false := Bool.eq_false_iff.mpr (fun ht => hid ((hBit i).mp ht))
              simpa [hbf] using hi_in
          · intro i
            have hmb_f : maskBit nm'.2 i = false := by fin_cases i <;> rfl
            rw [hPermAff_apply, hCoreLo_apply, hCoreHi_apply, hvPt_apply, hmb_f, hnm'1, hn'_coord]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hid : i = d
            · rw [hid]
              have hc_d : c1_of nm d = vPt nm.1 d + δ / 2 := by change (if d = d then _ else _) = _; simp
              have hs_d : s1_of nm d = L₁ := by change (if d = d then _ else _) = _; simp
              rw [hc_d, hs_d, hvPt_apply, hu_d]
              simp only [↓reduceIte, Int.cast_add, Int.cast_one, add_mul, one_mul]
              have hm_lo : L₁ * (1 - η₁) ≤ L₁ * u 0 := mul_le_mul_of_nonneg_left hpos (le_of_lt hL₁_pos)
              have hm_hi : L₁ * u 0 ≤ L₁ * 1 := mul_le_mul_of_nonneg_left hu0_le (le_of_lt hL₁_pos)
              have hexp : L₁ * (1 - η₁) = L₁ - η₁ * L₁ := by ring
              rw [hexp] at hm_lo
              have hL₁_def : L₁ = (δ - ρ₀) / 2 := rfl
              constructor <;> linarith [hη₁_L₁, hρ₀_pos]
            · have hc_i : c1_of nm i = vPt nm.1 i := by change (if i = d then _ else _) = _; simp [hid]
              have hs_i : s1_of nm i = r₁ := by change (if i = d then _ else _) = _; simp [hid]
              rw [hc_i, hs_i, hvPt_apply]
              simp only [hid, ↓reduceIte]
              rcases abs_le.mp (hu_trans i hid) with ⟨ht1, ht2⟩
              have hm1 := mul_le_mul_of_nonneg_left ht1 (le_of_lt hr₁_pos)
              have hm2 := mul_le_mul_of_nonneg_left ht2 (le_of_lt hr₁_pos)
              have hr₁_def : r₁ = ρ₀ / 6 := rfl
              constructor <;> linarith [hρ₀_pos]
        · 
          let nm' : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) := (nm.1, (false, false, false))
          have hnm'1 : nm'.1 = nm.1 := rfl
          refine ⟨nm', (hSkelList_iff 0 nm').mpr ⟨by simp [nm', maskCount], m, hm, ?_⟩, ?_⟩
          · intro i
            have hmb_f : maskBit nm'.2 i = false := by fin_cases i <;> rfl
            change if maskBit nm'.2 i = true then zCoord nm'.1 i = zCoord m i
                   else zCoord nm'.1 i = zCoord m i ∨ zCoord nm'.1 i = zCoord m i + 1
            rw [hmb_f, hnm'1]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hi_in := hIn i
            cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hi_in
            · exact hi_in
            · exact Or.inl hi_in
          · intro i
            have hmb_f : maskBit nm'.2 i = false := by fin_cases i <;> rfl
            rw [hPermAff_apply, hCoreLo_apply, hCoreHi_apply, hvPt_apply, hmb_f, hnm'1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hid : i = d
            · rw [hid]
              have hc_d : c1_of nm d = vPt nm.1 d + δ / 2 := by change (if d = d then _ else _) = _; simp
              have hs_d : s1_of nm d = L₁ := by change (if d = d then _ else _) = _; simp
              rw [hc_d, hs_d, hvPt_apply, hu_d]
              have hm_lo : L₁ * (-1) ≤ L₁ * u 0 := mul_le_mul_of_nonneg_left hu0_ge (le_of_lt hL₁_pos)
              have hm_hi : L₁ * u 0 ≤ L₁ * (η₁ - 1) :=
                mul_le_mul_of_nonneg_left (by linarith : u 0 ≤ η₁ - 1) (le_of_lt hL₁_pos)
              have hexp : L₁ * (η₁ - 1) = η₁ * L₁ - L₁ := by ring
              rw [hexp] at hm_hi
              have hL₁_def : L₁ = (δ - ρ₀) / 2 := rfl
              constructor <;> linarith [hη₁_L₁, hρ₀_pos]
            · have hc_i : c1_of nm i = vPt nm.1 i := by change (if i = d then _ else _) = _; simp [hid]
              have hs_i : s1_of nm i = r₁ := by change (if i = d then _ else _) = _; simp [hid]
              rw [hc_i, hs_i, hvPt_apply]
              rcases abs_le.mp (hu_trans i hid) with ⟨ht1, ht2⟩
              have hm1 := mul_le_mul_of_nonneg_left ht1 (le_of_lt hr₁_pos)
              have hm2 := mul_le_mul_of_nonneg_left ht2 (le_of_lt hr₁_pos)
              have hr₁_def : r₁ = ρ₀ / 6 := rfl
              constructor <;> linarith [hρ₀_pos]
      have hPA_ec : IsPiecewiseAffineMapOn (oneHandleEndCollar η₁ 2) (h0_map ∘ A1_fwd nm) :=
        hPullbackPA (skelSet 0 ρ₀) _ cells_ec h0_map (A1_fwd nm) (A1_inv nm)
          (hPermAff_left _ _ _ (hs1_pos nm)) (hPermAff_right _ _ _ (hs1_pos nm))
          hPart_ec hSub_ec hPA_skel0
      let h_loc_in := h0_map ∘ A1_fwd nm
      let h_loc_in_inv := A1_inv nm ∘ h0_inv
      obtain ⟨h₁', h₁'_inv, E₁, hCh, hChi, hLh, hRh, hOut, hPA₁, hCE, hInjE, hE0, hE1, _⟩ :=
        one_handle_pl_straightening η₁ hη₁_mem h_loc_in h_loc_in_inv
          (hCh0.comp (A1_fwd nm).continuous_of_finiteDimensional)
          ((A1_inv nm).continuous_of_finiteDimensional.comp hCh0i)
          (fun u => by dsimp [h_loc_in, h_loc_in_inv]; rw [hLh0, hPermAff_left _ _ _ (hs1_pos nm)])
          (fun y => by dsimp [h_loc_in, h_loc_in_inv]; rw [hPermAff_right _ _ _ (hs1_pos nm), hRh0])
          hPA_ec
      let h' : R3 → R3 := fun x => h₁' (A1_inv nm x)
      let h'_inv : R3 → R3 := fun y => A1_fwd nm (h₁'_inv y)
      let E : ℝ × R3 → R3 := fun p => E₁ (p.1, A1_inv nm p.2)
      refine ⟨h', h'_inv, E,
        hCh.comp (A1_inv nm).continuous_of_finiteDimensional,
        (A1_fwd nm).continuous_of_finiteDimensional.comp hChi,
        fun x => by dsimp [h', h'_inv]; rw [hLh, hPermAff_right _ _ _ (hs1_pos nm)],
        fun y => by dsimp [h', h'_inv]; rw [hPermAff_left _ _ _ (hs1_pos nm), hRh],
        ?_, ?_,
        hCE.comp (continuous_fst.prodMk ((A1_inv nm).continuous_of_finiteDimensional.comp continuous_snd)),
        fun s hs => (hInjE s hs).comp (Function.LeftInverse.injective (hPermAff_right _ _ _ (hs1_pos nm))),
        fun x => by dsimp [E, h_loc_in, A1_inv, A1_fwd]; rw [hE0]; dsimp [h_loc_in, A1_fwd]; rw [hPermAff_right _ _ _ (hs1_pos nm)],
        fun x => by dsimp [E, h']; rw [hE1]⟩
      · intro x hx
        have hu_out : A1_inv nm x ∉ oneHandleOpen (1 - η₁ / 2) 2 := by
          rintro ⟨hu0, hu1, hu2⟩; apply hx; intro i
          rw [hCoreLo_apply, hCoreHi_apply]
          by_cases hid : i = d
          · rw [hid, (hBit d).mpr rfl]; simp only [↓reduceIte]
            have h0_eq : (σ1_of nm).symm 0 = d := Equiv.swap_apply_left 0 d
            rw [hPermAffInv_apply, h0_eq] at hu0
            have hc_d : c1_of nm d = vPt nm.1 d + δ / 2 := by change (if d = d then _ else _) = _; simp
            have hs_d : s1_of nm d = L₁ := by change (if d = d then _ else _) = _; simp
            rw [hc_d, hs_d, abs_mul, abs_inv, abs_of_pos hL₁_pos] at hu0
            have hmul := (inv_mul_lt_iff₀ hL₁_pos).mp hu0
            rcases abs_lt.mp hmul with ⟨h1, h2⟩
            dsimp only [L₁] at h1 h2 ⊢
            constructor <;> nlinarith [hη₁_mem.1, hL₁_pos]
          · have hbf : maskBit nm.2 i = false := Bool.eq_false_iff.mpr (fun ht => hid ((hBit i).mp ht))
            rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
            let k_idx : Fin 3 := σ1_of nm i
            have hk_ne0 : k_idx ≠ 0 := by
              dsimp [k_idx, σ1_of]; intro heq
              exact hid ((Equiv.swap (0 : Fin 3) d).injective (heq.trans (Equiv.swap_apply_right 0 d).symm))
            have huk : |(A1_inv nm x) k_idx| < 2 := by
              match hkv : k_idx with
              | ⟨0, _⟩ => exact absurd (Fin.ext rfl) hk_ne0
              | ⟨1, _⟩ => exact hu1
              | ⟨2, _⟩ => exact hu2
              | ⟨n + 3, hn⟩ => omega
            have hsymm_k : (σ1_of nm).symm k_idx = i := by
              dsimp [k_idx, σ1_of]; exact Equiv.swap_apply_self 0 d i
            rw [hPermAffInv_apply, hsymm_k] at huk
            have hc_i : c1_of nm i = vPt nm.1 i := by change (if i = d then _ else _) = _; simp [hid]
            have hs_i : s1_of nm i = r₁ := by change (if i = d then _ else _) = _; simp [hid]
            rw [hc_i, hs_i, abs_mul, abs_inv, abs_of_pos hr₁_pos] at huk
            rcases abs_lt.mp ((inv_mul_lt_iff₀ hr₁_pos).mp huk) with ⟨h1, h2⟩
            exact ⟨by linarith, by linarith⟩
        dsimp [h']; rw [hOut _ hu_out]; dsimp [h_loc_in, A1_fwd, A1_inv]; rw [hPermAff_right _ _ _ (hs1_pos nm)]
      · intro _
        have hImg : A1_fwd nm '' oneHandleBox 1 1 =
            closedBox3 (coreLo (ρ₀ / 2) r₁ nm) (coreHi (ρ₀ / 2) r₁ nm) := by
          have hBox11 : ∀ u : R3, u ∈ oneHandleBox 1 1 ↔ ∀ k : Fin 3, |u k| ≤ 1 := by
            intro u; simp only [oneHandleBox, Set.mem_setOf_eq]
            exact ⟨fun ⟨h0, h1, h2⟩ k => by fin_cases k <;> assumption,
                   fun h => ⟨h 0, h 1, h 2⟩⟩
          ext x; constructor
          · rintro ⟨u, hu, rfl⟩ i
            have hu_all := (hBox11 u).mp hu
            rw [hPermAff_apply, hCoreLo_apply, hCoreHi_apply]
            by_cases hid : i = d
            · rw [hid, (hBit d).mpr rfl]; simp only [↓reduceIte]
              have hc_d : c1_of nm d = vPt nm.1 d + δ / 2 := by change (if d = d then _ else _) = _; simp
              have hs_d : s1_of nm d = L₁ := by change (if d = d then _ else _) = _; simp
              rw [hc_d, hs_d]
              rcases abs_le.mp (hu_all (σ1_of nm d)) with ⟨h1, h2⟩
              have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hL₁_pos)
              have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hL₁_pos)
              have hL₁_def : L₁ = (δ - ρ₀) / 2 := rfl
              constructor <;> linarith
            · have hbf : maskBit nm.2 i = false := Bool.eq_false_iff.mpr (fun ht => hid ((hBit i).mp ht))
              rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hc_i : c1_of nm i = vPt nm.1 i := by change (if i = d then _ else _) = _; simp [hid]
              have hs_i : s1_of nm i = r₁ := by change (if i = d then _ else _) = _; simp [hid]
              rw [hc_i, hs_i]
              rcases abs_le.mp (hu_all _) with ⟨h1, h2⟩
              constructor <;> nlinarith
          · intro hx
            refine ⟨A1_inv nm x, (hBox11 _).mpr (fun k => ?_), hPermAff_right _ _ _ (hs1_pos nm) x⟩
            rw [hPermAffInv_apply, abs_mul, abs_inv]
            set i := (σ1_of nm).symm k
            rw [abs_of_pos (hs1_pos nm i), inv_mul_le_iff₀ (hs1_pos nm i), mul_one, abs_le]
            have hxi := hx i
            rw [hCoreLo_apply, hCoreHi_apply] at hxi
            by_cases hid : i = d
            · rw [hid, (hBit d).mpr rfl] at hxi; simp only [↓reduceIte] at hxi
              rw [hid]
              have hc_d : c1_of nm d = vPt nm.1 d + δ / 2 := by change (if d = d then _ else _) = _; simp
              have hs_d : s1_of nm d = L₁ := by change (if d = d then _ else _) = _; simp
              rw [hc_d, hs_d]; dsimp only [L₁]; constructor <;> linarith [hxi.1, hxi.2]
            · have hbf : maskBit nm.2 i = false := Bool.eq_false_iff.mpr (fun ht => hid ((hBit i).mp ht))
              rw [hbf] at hxi; simp only [Bool.false_eq_true, ↓reduceIte] at hxi
              have hc_i : c1_of nm i = vPt nm.1 i := by change (if i = d then _ else _) = _; simp [hid]
              have hs_i : s1_of nm i = r₁ := by change (if i = d then _ else _) = _; simp [hid]
              rw [hc_i, hs_i]; constructor <;> linarith [hxi.1, hxi.2]
        exact hPushforwardPA (oneHandleBox 1 1) _ h₁' (A1_fwd nm) (A1_inv nm)
          (hPermAff_left _ _ _ (hs1_pos nm)) (hPermAff_right _ _ _ (hs1_pos nm)) hImg hPA₁
    · exact ⟨h0_map, h0_inv, fun p => h0_map p.2, hCh0, hCh0i, hLh0, hRh0, fun _ _ => rfl,
        fun h => absurd h hnm, hCh0.comp continuous_snd,
        fun _ _ => Function.LeftInverse.injective hLh0, fun _ => rfl, fun _ => rfl⟩

  choose h1_loc h1_loc_inv E1_loc hStage1_props using hStage1_each
  have hU1_sub_skel : ∀ nm, U1 nm ⊆ openBox3 (skelLo (ρ₀ / 3) nm) (skelHi (ρ₀ / 3) nm) := by
    intro nm x hx i
    have hxi := hx i
    rw [hCoreLo_apply, hCoreHi_apply] at hxi ⊢
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    · dsimp [r₁] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hC1_sub_skel : ∀ nm,
      closedBox3 (coreLo (ρ₀ / 2) r₁ nm) (coreHi (ρ₀ / 2) r₁ nm) ⊆
        openBox3 (skelLo (ρ₀ / 3) nm) (skelHi (ρ₀ / 3) nm) := by
    intro nm x hx i
    have hxi := hx i
    rw [hCoreLo_apply, hCoreHi_apply] at hxi ⊢
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    · dsimp [r₁] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hU1_disj : ∀ a ∈ exactList 1, ∀ b ∈ exactList 1, a ≠ b → Disjoint (U1 a) (U1 b) :=
    fun a _ b _ hne =>
      (hSkelDisj (ρ₀ / 3) (by linarith) (by linarith) a b hne).mono (hU1_sub_skel a) (hU1_sub_skel b)

  obtain ⟨h1_map, h1_inv, Φ_1, E_1, hCh1, hCh1i, hLh1, hRh1, hEqΦ1, hOutΦ1, hInΦ1, hLocEq1,
      hCE1, hInjE1, hE1_0, hE1_1⟩ :=
    hStagePatch (exactList 1) (List.nodup_dedup _) U1 hU1_disj h0_map h0_inv
      hCh0 hCh0i hLh0 hRh0 h1_loc h1_loc_inv E1_loc
      (fun a _ => by
        obtain ⟨c1, c2, l1, r1, out1, _, cE, injE, e0, e1⟩ := hStage1_props a
        exact ⟨c1, c2, l1, r1, out1, cE, injE, e0, e1⟩)

  have hPA_skel1 : IsPiecewiseAffineMapOn (skelSet 1 r₁) h1_map := by
    refine hCombineSkelAndCores 1 le_rfl r₁ (ρ₀ / 2) h1_map hr₁_pos hr₁_le_half hρ₀_half_lt ?_ ?_
    · refine hPA_congr (fun x hx => ?_) hPA_skel0_half
      rw [hEqΦ1 x, hOutΦ1 x (fun nm hnm => ?_)]
      exact hSkelPrevDisjSupport 1 le_rfl (2 * r₁) (ρ₀ / 2)
        (by linarith) (by dsimp [r₁]; linarith) hρ₀_half_lt nm hnm x hx
    · intro nm hnm
      refine hPA_congr (fun x hx => hLocEq1 nm hnm x (fun b _ hne => ?_))
        ((hStage1_props nm).2.2.2.2.2.1 hnm)
      exact fun hxb => Set.disjoint_left.mp
        (hSkelDisj (ρ₀ / 3) (by linarith) (by linarith) nm b hne.symm)
        (hC1_sub_skel nm hx) (hU1_sub_skel b hxb)

  
  
  
  let r₂ : ℝ := r₁ / 6
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₂_le_half : r₂ ≤ r₁ / 2 := by dsimp [r₂]; linarith
  have hr₁_half_lt : r₁ / 2 < δ / 2 := by linarith
  let L₂ : ℝ := (δ - r₁) / 2
  have hL₂_pos : 0 < L₂ := by dsimp [L₂]; linarith
  let η₂ : ℝ := min (1 / 4) (r₁ / (4 * L₂))
  have hη₂_mem : η₂ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (div_pos hr₁_pos (by linarith)),
     lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hη₂_L₂ : η₂ * L₂ ≤ r₁ / 4 := by
    have : η₂ ≤ r₁ / (4 * L₂) := min_le_right _ _
    have h4L : 0 < 4 * L₂ := by linarith
    have := (le_div_iff₀ h4L).mp this
    linarith

  obtain ⟨cells_s1_half, hPart_s1_half⟩ := hSkelPart 1 (r₁ / 2) (by linarith) hr₁_half_lt
  have hPA_skel1_half : IsPiecewiseAffineMapOn (skelSet 1 (r₁ / 2)) h1_map :=
    poly_cell_partition_restriction_and_pullback.1 _ _ cells_s1_half h1_map hPart_s1_half
      (hSkelMono 1 (r₁ / 2) r₁ (by linarith) (by linarith) (by linarith)) hPA_skel1

  let faceAxis : Bool × Bool × Bool → Fin 3 := fun m =>
    if !m.1 then 0 else if !m.2.1 then 1 else 2
  have hFaceAxis_spec : ∀ m : Bool × Bool × Bool, maskCount m = 2 →
      ∀ i : Fin 3, maskBit m i = false ↔ i = faceAxis m := by
    rintro ⟨b₀, b₁, b₂⟩ hmc i
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc <;>
      fin_cases i <;> simp [maskBit, faceAxis]
  let c2_of := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) =>
    WithLp.toLp 2 (fun i : Fin 3 => if i = faceAxis nm.2 then vPt nm.1 i else vPt nm.1 i + δ / 2)
  let s2_of := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) =>
    fun i : Fin 3 => if i = faceAxis nm.2 then r₂ else L₂
  have hs2_pos : ∀ nm i, 0 < s2_of nm i := by intro nm i; dsimp [s2_of]; split_ifs <;> linarith
  let σ2_of := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) => Equiv.swap (2 : Fin 3) (faceAxis nm.2)
  let A2_fwd := fun nm => permAffFwd (c2_of nm) (s2_of nm) (σ2_of nm)
  let A2_inv := fun nm => permAffInv (c2_of nm) (s2_of nm) (σ2_of nm)
  let U2 : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → Set R3 :=
    fun nm => openBox3 (coreLo (r₁ / 2) (2 * r₂) nm) (coreHi (r₁ / 2) (2 * r₂) nm)

  have hStage2_each : ∀ nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool),
      ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        Continuous h' ∧ Continuous h'_inv ∧
        (∀ x, h'_inv (h' x) = x) ∧ (∀ y, h' (h'_inv y) = y) ∧
        (∀ x, x ∉ U2 nm → h' x = h1_map x) ∧
        (nm ∈ exactList 2 →
          IsPiecewiseAffineMapOn (closedBox3 (coreLo (r₁ / 2) r₂ nm) (coreHi (r₁ / 2) r₂ nm)) h') ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x, E (0, x) = h1_map x) ∧ (∀ x, E (1, x) = h' x) := by
    intro nm
    by_cases hnm : nm ∈ exactList 2
    · obtain ⟨hmc2, m, hm, hIn⟩ := (hExactList_iff 2 nm).mp hnm
      have hBit := hFaceAxis_spec nm.2 hmc2
      set d : Fin 3 := faceAxis nm.2
      obtain ⟨cells_rc, hPart_rc⟩ := hPart_rimCollar η₂ hη₂_mem
      
      have hSub_rc : A2_fwd nm '' twoHandleRimCollar η₂ 2 ⊆ skelSet 1 r₁ := by
        rintro x ⟨u, ⟨huM_lo, huM_hi, hu2⟩, rfl⟩
        have hu0_abs : |u 0| ≤ 1 := le_trans (le_max_left _ _) huM_hi
        have hu1_abs : |u 1| ≤ 1 := le_trans (le_max_right _ _) huM_hi
        have hx_in_r12 : ∀ i : Fin 3,
            (if maskBit nm.2 i then (zCoord nm.1 i : ℝ) * δ + r₁ / 2 ≤ (A2_fwd nm u) i ∧ (A2_fwd nm u) i ≤ (zCoord nm.1 i : ℝ) * δ + δ - r₁ / 2
             else (zCoord nm.1 i : ℝ) * δ - r₁ ≤ (A2_fwd nm u) i ∧ (A2_fwd nm u) i ≤ (zCoord nm.1 i : ℝ) * δ + r₁) := by
          intro i
          rw [hPermAff_apply]
          by_cases hid : i = d
          · rw [hid, (hBit d).mpr rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hc_d : c2_of nm d = vPt nm.1 d := by change (if d = d then _ else _) = _; simp
            have hs_d : s2_of nm d = r₂ := by change (if d = d then _ else _) = _; simp
            have hu_d : σ2_of nm d = 2 := Equiv.swap_apply_right 2 d
            rw [hc_d, hs_d, hvPt_apply, hu_d]
            rcases abs_le.mp hu2 with ⟨h1, h2⟩
            dsimp only [r₂]; constructor <;> nlinarith
          · have hbt : maskBit nm.2 i = true := by
              cases hmv : maskBit nm.2 i
              · exact absurd ((hBit i).mp hmv) hid
              · rfl
            rw [hbt]; simp only [↓reduceIte]
            have hc_i : c2_of nm i = vPt nm.1 i + δ / 2 := by change (if i = d then _ else _) = _; simp [hid]
            have hs_i : s2_of nm i = L₂ := by change (if i = d then _ else _) = _; simp [hid]
            have hk_ne2 : σ2_of nm i ≠ 2 := by
              dsimp [σ2_of]; intro heq
              exact hid ((Equiv.swap (2 : Fin 3) d).injective (heq.trans (Equiv.swap_apply_right 2 d).symm))
            have huk : |u (σ2_of nm i)| ≤ 1 := by
              match hkv : σ2_of nm i with
              | ⟨0, _⟩ => exact hu0_abs
              | ⟨1, _⟩ => exact hu1_abs
              | ⟨2, _⟩ => exact absurd hkv hk_ne2
              | ⟨n + 3, hn⟩ => omega
            rw [hc_i, hs_i, hvPt_apply]
            rcases abs_le.mp huk with ⟨h1, h2⟩
            dsimp only [L₂]; constructor <;> nlinarith
        
        obtain ⟨k₀, hk₀_ne2, hk₀_big⟩ : ∃ k₀ : Fin 3, k₀ ≠ 2 ∧ 1 - η₂ ≤ |u k₀| := by
          rcases le_max_iff.mp huM_lo with h0 | h1
          · exact ⟨0, by decide, h0⟩
          · exact ⟨1, by decide, h1⟩
        let i₀ : Fin 3 := (σ2_of nm).symm k₀
        have hi₀_ne_d : i₀ ≠ d := by
          intro heq
          have : k₀ = σ2_of nm d := by dsimp [i₀] at heq; rw [← heq, (σ2_of nm).apply_symm_apply]
          rw [Equiv.swap_apply_right 2 d] at this
          exact hk₀_ne2 this
        have hi₀_true : maskBit nm.2 i₀ = true := by
          cases hmv : maskBit nm.2 i₀
          · exact absurd ((hBit i₀).mp hmv) hi₀_ne_d
          · rfl
        have hx_i₀_end : (A2_fwd nm u) i₀ ≤ vPt nm.1 i₀ + r₁ ∨ vPt nm.1 i₀ + δ - r₁ ≤ (A2_fwd nm u) i₀ := by
          rw [hPermAff_apply]
          have hc_i : c2_of nm i₀ = vPt nm.1 i₀ + δ / 2 := by
            change (if i₀ = d then _ else _) = _; simp [hi₀_ne_d]
          have hs_i : s2_of nm i₀ = L₂ := by change (if i₀ = d then _ else _) = _; simp [hi₀_ne_d]
          have hσ_i : σ2_of nm i₀ = k₀ := (σ2_of nm).apply_symm_apply k₀
          rw [hc_i, hs_i, hσ_i]
          rcases le_abs.mp hk₀_big with hpos | hneg
          · have hm : L₂ * (1 - η₂) ≤ L₂ * u k₀ := mul_le_mul_of_nonneg_left hpos (le_of_lt hL₂_pos)
            have hexp : L₂ * (1 - η₂) = L₂ - η₂ * L₂ := by ring
            rw [hexp] at hm
            have hL₂_def : L₂ = (δ - r₁) / 2 := rfl
            right; linarith [hη₂_L₂, hr₁_pos]
          · have hm : L₂ * u k₀ ≤ L₂ * (η₂ - 1) :=
              mul_le_mul_of_nonneg_left (by linarith : u k₀ ≤ η₂ - 1) (le_of_lt hL₂_pos)
            have hexp : L₂ * (η₂ - 1) = η₂ * L₂ - L₂ := by ring
            rw [hexp] at hm
            have hL₂_def : L₂ = (δ - r₁) / 2 := rfl
            left; linarith [hη₂_L₂, hr₁_pos]
        have hCoord : ∀ i : Fin 3, ∃ (n'_i : ℤ) (b' : Bool),
            (b' = true → maskBit nm.2 i = true ∧
              (zCoord m i : ℝ) * δ + r₁ ≤ (A2_fwd nm u) i ∧ (A2_fwd nm u) i ≤ (zCoord m i : ℝ) * δ + δ - r₁) ∧
            (if b' then n'_i = zCoord m i else (n'_i = zCoord m i ∨ n'_i = zCoord m i + 1)) ∧
            (if b' then (n'_i : ℝ) * δ + r₁ ≤ (A2_fwd nm u) i ∧ (A2_fwd nm u) i ≤ (n'_i : ℝ) * δ + δ - r₁
             else (n'_i : ℝ) * δ - r₁ ≤ (A2_fwd nm u) i ∧ (A2_fwd nm u) i ≤ (n'_i : ℝ) * δ + r₁) := by
          intro i
          have hxi := hx_in_r12 i
          cases hbit : maskBit nm.2 i
          · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi
            have hi_in := hIn i; simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hi_in
            exact ⟨zCoord nm.1 i, false, fun h => Bool.noConfusion h, hi_in, by simpa using hxi⟩
          · simp only [hbit, ↓reduceIte] at hxi
            exact hSnapCoord (zCoord m i) (zCoord nm.1 i) true (r₁ / 2) r₁ ((A2_fwd nm u) i)
              (by linarith) (by linarith) (by linarith) (by have := hIn i; simpa [hbit] using this)
              (by simpa using hxi)
        have hCoord' : ∀ i : Fin 3, ∃ (q_i : ℤ) (c_i : Bool),
            (c_i = true → maskBit nm.2 i = true) ∧
            (i = i₀ → c_i = false) ∧
            (if c_i then q_i = zCoord m i else (q_i = zCoord m i ∨ q_i = zCoord m i + 1)) ∧
            (if c_i then (q_i : ℝ) * δ + r₁ ≤ (A2_fwd nm u) i ∧ (A2_fwd nm u) i ≤ (q_i : ℝ) * δ + δ - r₁
             else (q_i : ℝ) * δ - r₁ ≤ (A2_fwd nm u) i ∧ (A2_fwd nm u) i ≤ (q_i : ℝ) * δ + r₁) := by
          intro i
          by_cases heq : i = i₀
          · rw [heq]
            have hnm_m : zCoord nm.1 i₀ = zCoord m i₀ := by have := hIn i₀; simpa [hi₀_true] using this
            have hxi := hx_in_r12 i₀; simp only [hi₀_true, ↓reduceIte] at hxi
            have hend := hx_i₀_end
            rw [hvPt_apply, hnm_m] at hend
            rw [hnm_m] at hxi
            rcases hend with hlo | hhi
            · exact ⟨zCoord m i₀, false, fun h => Bool.noConfusion h, fun _ => rfl, Or.inl rfl,
                by simp; constructor <;> linarith [hxi.1]⟩
            · refine ⟨zCoord m i₀ + 1, false, fun h => Bool.noConfusion h, fun _ => rfl, Or.inr rfl, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one, add_mul, one_mul]
              constructor <;> linarith [hxi.2]
          · obtain ⟨q_i, c_i, hmc_i, hIn_i, hx_i⟩ := hCoord i
            exact ⟨q_i, c_i, fun ht => (hmc_i ht).1, fun h => absurd h heq, hIn_i, hx_i⟩
        obtain ⟨q₀, c₀, hmq₀, h0q, hInq₀, hxq₀⟩ := hCoord' 0
        obtain ⟨q₁, c₁, hmq₁, h1q, hInq₁, hxq₁⟩ := hCoord' 1
        obtain ⟨q₂, c₂, hmq₂, h2q, hInq₂, hxq₂⟩ := hCoord' 2
        let nm_q : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) := ((q₀, q₁, q₂), (c₀, c₁, c₂))
        have hMonoQ : ∀ i : Fin 3, maskBit nm_q.2 i = true → maskBit nm.2 i = true := by
          intro i; fin_cases i <;> [exact hmq₀; exact hmq₁; exact hmq₂]
        have hi₀_false_q : maskBit nm_q.2 i₀ = false := by
          change (if i₀.val = 0 then c₀ else if i₀.val = 1 then c₁ else c₂) = false
          by_cases h0 : i₀.val = 0
          · rw [if_pos h0]; exact h0q (Fin.ext h0.symm)
          · rw [if_neg h0]
            by_cases h1 : i₀.val = 1
            · rw [if_pos h1]; exact h1q (Fin.ext h1.symm)
            · rw [if_neg h1]
              have h2 : i₀.val = 2 := by have := i₀.isLt; omega
              exact h2q (Fin.ext h2.symm)
        have hlt_q : maskCount nm_q.2 < maskCount nm.2 :=
          hmaskCount_strict nm_q.2 nm.2 hMonoQ ⟨i₀, hi₀_false_q, hi₀_true⟩
        refine ⟨nm_q, (hSkelList_iff 1 nm_q).mpr ⟨by omega, m, hm, ?_⟩, ?_⟩
        · intro i; fin_cases i <;> [exact hInq₀; exact hInq₁; exact hInq₂]
        · intro i
          rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply]
          fin_cases i <;> dsimp [nm_q, zCoord, maskBit]
          · cases c₀ <;> simpa using hxq₀
          · cases c₁ <;> simpa using hxq₁
          · cases c₂ <;> simpa using hxq₂
      have hPA_rc : IsPiecewiseAffineMapOn (twoHandleRimCollar η₂ 2) (h1_map ∘ A2_fwd nm) :=
        hPullbackPA (skelSet 1 r₁) _ cells_rc h1_map (A2_fwd nm) (A2_inv nm)
          (hPermAff_left _ _ _ (hs2_pos nm)) (hPermAff_right _ _ _ (hs2_pos nm))
          hPart_rc hSub_rc hPA_skel1
      let h_loc_in := h1_map ∘ A2_fwd nm
      let h_loc_in_inv := A2_inv nm ∘ h1_inv
      obtain ⟨h₂', h₂'_inv, E₂, hCh, hChi, hLh, hRh, hOut, hPA₂, hCE, hInjE, hE0, hE1, _⟩ :=
        two_handle_pl_straightening η₂ hη₂_mem h_loc_in h_loc_in_inv
          (hCh1.comp (A2_fwd nm).continuous_of_finiteDimensional)
          ((A2_inv nm).continuous_of_finiteDimensional.comp hCh1i)
          (fun u => by dsimp [h_loc_in, h_loc_in_inv]; rw [hLh1, hPermAff_left _ _ _ (hs2_pos nm)])
          (fun y => by dsimp [h_loc_in, h_loc_in_inv]; rw [hPermAff_right _ _ _ (hs2_pos nm), hRh1])
          hPA_rc
      let h' : R3 → R3 := fun x => h₂' (A2_inv nm x)
      let h'_inv : R3 → R3 := fun y => A2_fwd nm (h₂'_inv y)
      let E : ℝ × R3 → R3 := fun p => E₂ (p.1, A2_inv nm p.2)
      refine ⟨h', h'_inv, E,
        hCh.comp (A2_inv nm).continuous_of_finiteDimensional,
        (A2_fwd nm).continuous_of_finiteDimensional.comp hChi,
        fun x => by dsimp [h', h'_inv]; rw [hLh, hPermAff_right _ _ _ (hs2_pos nm)],
        fun y => by dsimp [h', h'_inv]; rw [hPermAff_left _ _ _ (hs2_pos nm), hRh],
        ?_, ?_,
        hCE.comp (continuous_fst.prodMk ((A2_inv nm).continuous_of_finiteDimensional.comp continuous_snd)),
        fun s hs => (hInjE s hs).comp (Function.LeftInverse.injective (hPermAff_right _ _ _ (hs2_pos nm))),
        fun x => by dsimp [E, h_loc_in, A2_inv, A2_fwd]; rw [hE0]; dsimp [h_loc_in, A2_fwd]; rw [hPermAff_right _ _ _ (hs2_pos nm)],
        fun x => by dsimp [E, h']; rw [hE1]⟩
      · intro x hx
        have hu_out : A2_inv nm x ∉ twoHandleOpen (1 - η₂ / 2) 2 := by
          rintro ⟨hu0, hu1, hu2⟩; apply hx; intro i
          rw [hCoreLo_apply, hCoreHi_apply]
          by_cases hid : i = d
          · rw [hid, (hBit d).mpr rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
            have h2_eq : (σ2_of nm).symm 2 = d := Equiv.swap_apply_left 2 d
            rw [hPermAffInv_apply, h2_eq] at hu2
            have hc_d : c2_of nm d = vPt nm.1 d := by change (if d = d then _ else _) = _; simp
            have hs_d : s2_of nm d = r₂ := by change (if d = d then _ else _) = _; simp
            rw [hc_d, hs_d, abs_mul, abs_inv, abs_of_pos hr₂_pos] at hu2
            rcases abs_lt.mp ((inv_mul_lt_iff₀ hr₂_pos).mp hu2) with ⟨h1, h2⟩
            exact ⟨by linarith, by linarith⟩
          · have hbt : maskBit nm.2 i = true := by
              cases hmv : maskBit nm.2 i
              · exact absurd ((hBit i).mp hmv) hid
              · rfl
            rw [hbt]; simp only [↓reduceIte]
            let k_idx : Fin 3 := σ2_of nm i
            have hk_ne2 : k_idx ≠ 2 := by
              dsimp [k_idx, σ2_of]; intro heq
              exact hid ((Equiv.swap (2 : Fin 3) d).injective (heq.trans (Equiv.swap_apply_right 2 d).symm))
            have huk : |(A2_inv nm x) k_idx| < 1 - η₂ / 2 := by
              match hkv : k_idx with
              | ⟨0, _⟩ => exact hu0
              | ⟨1, _⟩ => exact hu1
              | ⟨2, _⟩ => exact absurd (Fin.ext rfl) hk_ne2
              | ⟨n + 3, hn⟩ => omega
            have hsymm_k : (σ2_of nm).symm k_idx = i := Equiv.swap_apply_self 2 d i
            rw [hPermAffInv_apply, hsymm_k] at huk
            have hc_i : c2_of nm i = vPt nm.1 i + δ / 2 := by change (if i = d then _ else _) = _; simp [hid]
            have hs_i : s2_of nm i = L₂ := by change (if i = d then _ else _) = _; simp [hid]
            rw [hc_i, hs_i, abs_mul, abs_inv, abs_of_pos hL₂_pos] at huk
            rcases abs_lt.mp ((inv_mul_lt_iff₀ hL₂_pos).mp huk) with ⟨h1, h2⟩
            dsimp only [L₂] at h1 h2 ⊢
            constructor <;> nlinarith [hη₂_mem.1, hL₂_pos]
        dsimp [h']; rw [hOut _ hu_out]; dsimp [h_loc_in, A2_fwd, A2_inv]; rw [hPermAff_right _ _ _ (hs2_pos nm)]
      · intro _
        have hImg : A2_fwd nm '' twoHandleBox 1 1 =
            closedBox3 (coreLo (r₁ / 2) r₂ nm) (coreHi (r₁ / 2) r₂ nm) := by
          have hBox11 : ∀ u : R3, u ∈ twoHandleBox 1 1 ↔ ∀ k : Fin 3, |u k| ≤ 1 := by
            intro u; simp only [twoHandleBox, Set.mem_setOf_eq]
            exact ⟨fun ⟨h0, h1, h2⟩ k => by fin_cases k <;> assumption,
                   fun h => ⟨h 0, h 1, h 2⟩⟩
          ext x; constructor
          · rintro ⟨u, hu, rfl⟩ i
            have hu_all := (hBox11 u).mp hu
            rw [hPermAff_apply, hCoreLo_apply, hCoreHi_apply]
            by_cases hid : i = d
            · rw [hid, (hBit d).mpr rfl]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hc_d : c2_of nm d = vPt nm.1 d := by change (if d = d then _ else _) = _; simp
              have hs_d : s2_of nm d = r₂ := by change (if d = d then _ else _) = _; simp
              rw [hc_d, hs_d]; rcases abs_le.mp (hu_all _) with ⟨h1, h2⟩
              constructor <;> nlinarith
            · have hbt : maskBit nm.2 i = true := by
                cases hmv : maskBit nm.2 i
                · exact absurd ((hBit i).mp hmv) hid
                · rfl
              rw [hbt]; simp only [↓reduceIte]
              have hc_i : c2_of nm i = vPt nm.1 i + δ / 2 := by change (if i = d then _ else _) = _; simp [hid]
              have hs_i : s2_of nm i = L₂ := by change (if i = d then _ else _) = _; simp [hid]
              rw [hc_i, hs_i]
              rcases abs_le.mp (hu_all (σ2_of nm i)) with ⟨h1, h2⟩
              have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hL₂_pos)
              have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hL₂_pos)
              have hL₂_def : L₂ = (δ - r₁) / 2 := rfl
              constructor <;> linarith
          · intro hx
            refine ⟨A2_inv nm x, (hBox11 _).mpr (fun k => ?_), hPermAff_right _ _ _ (hs2_pos nm) x⟩
            rw [hPermAffInv_apply, abs_mul, abs_inv]
            set i := (σ2_of nm).symm k
            rw [abs_of_pos (hs2_pos nm i), inv_mul_le_iff₀ (hs2_pos nm i), mul_one, abs_le]
            have hxi := hx i; rw [hCoreLo_apply, hCoreHi_apply] at hxi
            by_cases hid : i = d
            · rw [hid, (hBit d).mpr rfl] at hxi; simp only [Bool.false_eq_true, ↓reduceIte] at hxi
              rw [hid]
              have hc_d : c2_of nm d = vPt nm.1 d := by change (if d = d then _ else _) = _; simp
              have hs_d : s2_of nm d = r₂ := by change (if d = d then _ else _) = _; simp
              rw [hc_d, hs_d]; constructor <;> linarith [hxi.1, hxi.2]
            · have hbt : maskBit nm.2 i = true := by
                cases hmv : maskBit nm.2 i
                · exact absurd ((hBit i).mp hmv) hid
                · rfl
              rw [hbt] at hxi; simp only [↓reduceIte] at hxi
              have hc_i : c2_of nm i = vPt nm.1 i + δ / 2 := by change (if i = d then _ else _) = _; simp [hid]
              have hs_i : s2_of nm i = L₂ := by change (if i = d then _ else _) = _; simp [hid]
              rw [hc_i, hs_i]; dsimp only [L₂]; constructor <;> linarith [hxi.1, hxi.2]
        exact hPushforwardPA (twoHandleBox 1 1) _ h₂' (A2_fwd nm) (A2_inv nm)
          (hPermAff_left _ _ _ (hs2_pos nm)) (hPermAff_right _ _ _ (hs2_pos nm)) hImg hPA₂
    · exact ⟨h1_map, h1_inv, fun p => h1_map p.2, hCh1, hCh1i, hLh1, hRh1, fun _ _ => rfl,
        fun h => absurd h hnm, hCh1.comp continuous_snd,
        fun _ _ => Function.LeftInverse.injective hLh1, fun _ => rfl, fun _ => rfl⟩

  choose h2_loc h2_loc_inv E2_loc hStage2_props using hStage2_each
  have hU2_sub_skel : ∀ nm, U2 nm ⊆ openBox3 (skelLo (r₁ / 3) nm) (skelHi (r₁ / 3) nm) := by
    intro nm x hx i
    have hxi := hx i; rw [hCoreLo_apply, hCoreHi_apply] at hxi ⊢
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    · dsimp [r₂] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hC2_sub_skel : ∀ nm,
      closedBox3 (coreLo (r₁ / 2) r₂ nm) (coreHi (r₁ / 2) r₂ nm) ⊆
        openBox3 (skelLo (r₁ / 3) nm) (skelHi (r₁ / 3) nm) := by
    intro nm x hx i
    have hxi := hx i; rw [hCoreLo_apply, hCoreHi_apply] at hxi ⊢
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    · dsimp [r₂] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hU2_disj : ∀ a ∈ exactList 2, ∀ b ∈ exactList 2, a ≠ b → Disjoint (U2 a) (U2 b) :=
    fun a _ b _ hne =>
      (hSkelDisj (r₁ / 3) (by linarith) (by linarith) a b hne).mono (hU2_sub_skel a) (hU2_sub_skel b)

  obtain ⟨h2_map, h2_inv, Φ_2, E_2, hCh2, hCh2i, hLh2, hRh2, hEqΦ2, hOutΦ2, hInΦ2, hLocEq2,
      hCE2, hInjE2, hE2_0, hE2_1⟩ :=
    hStagePatch (exactList 2) (List.nodup_dedup _) U2 hU2_disj h1_map h1_inv
      hCh1 hCh1i hLh1 hRh1 h2_loc h2_loc_inv E2_loc
      (fun a _ => by
        obtain ⟨c1, c2, l1, r1, out1, _, cE, injE, e0, e1⟩ := hStage2_props a
        exact ⟨c1, c2, l1, r1, out1, cE, injE, e0, e1⟩)

  have hPA_skel2 : IsPiecewiseAffineMapOn (skelSet 2 r₂) h2_map := by
    refine hCombineSkelAndCores 2 (by omega) r₂ (r₁ / 2) h2_map hr₂_pos hr₂_le_half hr₁_half_lt ?_ ?_
    · refine hPA_congr (fun x hx => ?_) hPA_skel1_half
      rw [hEqΦ2 x, hOutΦ2 x (fun nm hnm => ?_)]
      exact hSkelPrevDisjSupport 2 (by omega) (2 * r₂) (r₁ / 2)
        (by linarith) (by dsimp [r₂]; linarith) hr₁_half_lt nm hnm x hx
    · intro nm hnm
      refine hPA_congr (fun x hx => hLocEq2 nm hnm x (fun b _ hne => ?_))
        ((hStage2_props nm).2.2.2.2.2.1 hnm)
      exact fun hxb => Set.disjoint_left.mp
        (hSkelDisj (r₁ / 3) (by linarith) (by linarith) nm b hne.symm)
        (hC2_sub_skel nm hx) (hU2_sub_skel b hxb)

  
  
  
  have hr₂_half_pos : 0 < r₂ / 2 := by linarith
  have hr₂_half_lt : r₂ / 2 < δ / 2 := by linarith
  let L₃ : ℝ := (δ - r₂) / 2
  have hL₃_pos : 0 < L₃ := by dsimp [L₃]; linarith
  let η₃ : ℝ := min (1 / 4) (r₂ / (4 * L₃))
  have hη₃_mem : η₃ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (div_pos hr₂_pos (by linarith)),
     lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hη₃_L₃ : η₃ * L₃ ≤ r₂ / 4 := by
    have : η₃ ≤ r₂ / (4 * L₃) := min_le_right _ _
    have h4L : 0 < 4 * L₃ := by linarith
    have := (le_div_iff₀ h4L).mp this
    linarith

  obtain ⟨cells_s2_half, hPart_s2_half⟩ := hSkelPart 2 (r₂ / 2) hr₂_half_pos hr₂_half_lt
  have hPA_skel2_half : IsPiecewiseAffineMapOn (skelSet 2 (r₂ / 2)) h2_map :=
    poly_cell_partition_restriction_and_pullback.1 _ _ cells_s2_half h2_map hPart_s2_half
      (hSkelMono 2 (r₂ / 2) r₂ hr₂_half_pos (by linarith) (by linarith)) hPA_skel2

  let c3_of := fun nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) =>
    WithLp.toLp 2 (fun i : Fin 3 => vPt nm.1 i + δ / 2)
  let s3_of : Fin 3 → ℝ := fun _ => L₃
  have hs3_pos : ∀ i, 0 < s3_of i := fun _ => hL₃_pos
  let A3_fwd := fun nm => permAffFwd (c3_of nm) s3_of 1
  let A3_inv := fun nm => permAffInv (c3_of nm) s3_of 1
  let U3 : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → Set R3 :=
    fun nm => openBox3 (skelLo (r₂ / 2) nm) (skelHi (r₂ / 2) nm)

  have hStage3_each : ∀ nm : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool),
      ∃ (h' h'_inv : R3 → R3) (E : ℝ × R3 → R3),
        Continuous h' ∧ Continuous h'_inv ∧
        (∀ x, h'_inv (h' x) = x) ∧ (∀ y, h' (h'_inv y) = y) ∧
        (∀ x, x ∉ U3 nm → h' x = h2_map x) ∧
        (nm ∈ exactList 3 →
          IsPiecewiseAffineMapOn (closedBox3 (skelLo (r₂ / 2) nm) (skelHi (r₂ / 2) nm)) h') ∧
        Continuous E ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E (s, x))) ∧
        (∀ x, E (0, x) = h2_map x) ∧ (∀ x, E (1, x) = h' x) := by
    intro nm
    by_cases hnm : nm ∈ exactList 3
    · obtain ⟨hmc3, m, hm, hIn⟩ := (hExactList_iff 3 nm).mp hnm
      have hMaskTrue : ∀ i : Fin 3, maskBit nm.2 i = true := by
        rcases nm with ⟨n, b₀, b₁, b₂⟩
        cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc3
        intro i; fin_cases i <;> rfl
      obtain ⟨cells_cc, hPart_cc⟩ := hPart_cubeCollar (1 - η₃)
        ⟨by linarith [hη₃_mem.2], by linarith [hη₃_mem.1]⟩
      have hSub_cc : A3_fwd nm '' (closedCube3 1 \ openCube3 (1 - η₃)) ⊆ skelSet 2 r₂ := by
        rintro x ⟨u, ⟨huc, huno⟩, rfl⟩
        obtain ⟨i₀, hi₀_big⟩ : ∃ i₀ : Fin 3, 1 - η₃ ≤ |u i₀| := by
          by_contra hall; push_neg at hall; exact huno hall
        have hx_in_r22 : ∀ i : Fin 3,
            (zCoord m i : ℝ) * δ + r₂ / 2 ≤ (A3_fwd nm u) i ∧
              (A3_fwd nm u) i ≤ (zCoord m i : ℝ) * δ + δ - r₂ / 2 := by
          intro i
          have hnm_m : zCoord nm.1 i = zCoord m i := by have := hIn i; simpa [hMaskTrue i] using this
          rw [hPermAff_apply]
          have hc3_i : c3_of nm i = vPt nm.1 i + δ / 2 := rfl
          have hs3_i : s3_of i = L₃ := rfl
          rw [hc3_i, hs3_i, hvPt_apply, hnm_m]
          simp only [Equiv.Perm.coe_one, id_eq]
          rcases abs_le.mp (huc i) with ⟨h1, h2⟩
          have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hL₃_pos)
          have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hL₃_pos)
          have hL₃_def : L₃ = (δ - r₂) / 2 := rfl
          exact ⟨by linarith, by linarith⟩
        have hx_i₀_end : (vPt nm.1 i₀ + δ / 2 + L₃ * u i₀) ≤ (zCoord m i₀ : ℝ) * δ + r₂ ∨
            (zCoord m i₀ : ℝ) * δ + δ - r₂ ≤ (vPt nm.1 i₀ + δ / 2 + L₃ * u i₀) := by
          have hnm_m : zCoord nm.1 i₀ = zCoord m i₀ := by have := hIn i₀; simpa [hMaskTrue i₀] using this
          rw [hvPt_apply, hnm_m]
          have hηL : η₃ * L₃ ≤ r₂ / 4 := hη₃_L₃
          dsimp only [L₃] at hηL ⊢
          rcases le_abs.mp hi₀_big with hpos | hneg
          · right; nlinarith
          · left; nlinarith
        have hCoord : ∀ i : Fin 3, ∃ (q_i : ℤ) (c_i : Bool),
            (i = i₀ → c_i = false) ∧
            (if c_i then q_i = zCoord m i else (q_i = zCoord m i ∨ q_i = zCoord m i + 1)) ∧
            (if c_i then (q_i : ℝ) * δ + r₂ ≤ (A3_fwd nm u) i ∧ (A3_fwd nm u) i ≤ (q_i : ℝ) * δ + δ - r₂
             else (q_i : ℝ) * δ - r₂ ≤ (A3_fwd nm u) i ∧ (A3_fwd nm u) i ≤ (q_i : ℝ) * δ + r₂) := by
          intro i
          have hxi : (zCoord m i : ℝ) * δ + r₂ / 2 ≤ (A3_fwd nm u) i ∧
              (A3_fwd nm u) i ≤ (zCoord m i : ℝ) * δ + δ - r₂ / 2 := hx_in_r22 i
          by_cases heq : i = i₀
          · subst heq
            have hA_eq : (A3_fwd nm u) i = vPt nm.1 i + δ / 2 + L₃ * u i := by
              rw [hPermAff_apply]; rfl
            rw [← hA_eq] at hx_i₀_end
            rcases hx_i₀_end with hlo | hhi
            · exact ⟨zCoord m i, false, fun _ => rfl, Or.inl rfl, by simp; constructor <;> linarith [hxi.1]⟩
            · refine ⟨zCoord m i + 1, false, fun _ => rfl, Or.inr rfl, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one, add_mul, one_mul]
              constructor <;> linarith [hxi.2]
          · obtain ⟨q_i, c_i, _, hIn_i, hx_i⟩ := hSnapCoord (zCoord m i) (zCoord m i) true
              (r₂ / 2) r₂ ((A3_fwd nm u) i) hr₂_half_pos (by linarith) (by linarith) rfl (by simpa using hxi)
            exact ⟨q_i, c_i, fun h => absurd h heq, hIn_i, hx_i⟩
        obtain ⟨q₀, c₀, h0q, hInq₀, hxq₀⟩ := hCoord 0
        obtain ⟨q₁, c₁, h1q, hInq₁, hxq₁⟩ := hCoord 1
        obtain ⟨q₂, c₂, h2q, hInq₂, hxq₂⟩ := hCoord 2
        let nm_q : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) := ((q₀, q₁, q₂), (c₀, c₁, c₂))
        have hi₀_false : maskBit nm_q.2 i₀ = false := by
          fin_cases i₀ <;> [exact h0q rfl; exact h1q rfl; exact h2q rfl]
        have hcnt_le2 : maskCount nm_q.2 ≤ 2 := by
          fin_cases i₀ <;> cases c₀ <;> cases c₁ <;> cases c₂ <;> simp [nm_q, maskBit, maskCount] at hi₀_false ⊢
        refine ⟨nm_q, (hSkelList_iff 2 nm_q).mpr ⟨hcnt_le2, m, hm, ?_⟩, ?_⟩
        · intro i; fin_cases i <;> [exact hInq₀; exact hInq₁; exact hInq₂]
        · intro i
          rw [hCoreLo_apply, hCoreHi_apply, hvPt_apply]
          fin_cases i <;> dsimp [nm_q, zCoord, maskBit]
          · cases c₀ <;> simpa using hxq₀
          · cases c₁ <;> simpa using hxq₁
          · cases c₂ <;> simpa using hxq₂
      have hPA_cc : IsPiecewiseAffineMapOn (closedCube3 1 \ openCube3 (1 - η₃)) (h2_map ∘ A3_fwd nm) :=
        hPullbackPA (skelSet 2 r₂) _ cells_cc h2_map (A3_fwd nm) (A3_inv nm)
          (hPermAff_left _ _ _ hs3_pos) (hPermAff_right _ _ _ hs3_pos)
          hPart_cc hSub_cc hPA_skel2
      let h_loc_in := h2_map ∘ A3_fwd nm
      let h_loc_in_inv := A3_inv nm ∘ h2_inv
      obtain ⟨h₃', h₃'_inv, E₃, hCh, hChi, hLh, hRh, hOut, hPA₃, hCE, hInjE, hE0, hE1, _⟩ :=
        hThreeHandle η₃ hη₃_mem h_loc_in h_loc_in_inv
          (hCh2.comp (A3_fwd nm).continuous_of_finiteDimensional)
          ((A3_inv nm).continuous_of_finiteDimensional.comp hCh2i)
          (fun u => by dsimp [h_loc_in, h_loc_in_inv]; rw [hLh2, hPermAff_left _ _ _ hs3_pos])
          (fun y => by dsimp [h_loc_in, h_loc_in_inv]; rw [hPermAff_right _ _ _ hs3_pos, hRh2])
          hPA_cc
      let h' : R3 → R3 := fun x => h₃' (A3_inv nm x)
      let h'_inv : R3 → R3 := fun y => A3_fwd nm (h₃'_inv y)
      let E : ℝ × R3 → R3 := fun p => E₃ (p.1, A3_inv nm p.2)
      refine ⟨h', h'_inv, E,
        hCh.comp (A3_inv nm).continuous_of_finiteDimensional,
        (A3_fwd nm).continuous_of_finiteDimensional.comp hChi,
        fun x => by dsimp [h', h'_inv]; rw [hLh, hPermAff_right _ _ _ hs3_pos],
        fun y => by dsimp [h', h'_inv]; rw [hPermAff_left _ _ _ hs3_pos, hRh],
        ?_, ?_,
        hCE.comp (continuous_fst.prodMk ((A3_inv nm).continuous_of_finiteDimensional.comp continuous_snd)),
        fun s hs => (hInjE s hs).comp (Function.LeftInverse.injective (hPermAff_right _ _ _ hs3_pos)),
        fun x => by dsimp [E, h_loc_in, A3_inv, A3_fwd]; rw [hE0]; dsimp [h_loc_in, A3_fwd]; rw [hPermAff_right _ _ _ hs3_pos],
        fun x => by dsimp [E, h']; rw [hE1]⟩
      · intro x hx
        have hu_out : A3_inv nm x ∉ openCube3 1 := by
          intro hu; apply hx; intro i
          have hi : |(A3_inv nm x) i| < 1 := hu i
          rw [hPermAffInv_apply] at hi
          change |L₃⁻¹ * (x i - (vPt nm.1 i + δ / 2))| < 1 at hi
          rw [abs_mul, abs_inv, abs_of_pos hL₃_pos] at hi
          rcases abs_lt.mp ((inv_mul_lt_iff₀ hL₃_pos).mp hi) with ⟨h1, h2⟩
          rw [hCoreLo_apply, hCoreHi_apply, hMaskTrue i]; simp only [↓reduceIte]
          dsimp only [L₃] at h1 h2; exact ⟨by linarith, by linarith⟩
        dsimp [h']; rw [hOut _ hu_out]; dsimp [h_loc_in, A3_fwd, A3_inv]; rw [hPermAff_right _ _ _ hs3_pos]
      · intro _
        have hImg : A3_fwd nm '' closedCube3 1 =
            closedBox3 (skelLo (r₂ / 2) nm) (skelHi (r₂ / 2) nm) := by
          ext x; constructor
          · rintro ⟨u, hu, rfl⟩ i
            rw [hPermAff_apply, hCoreLo_apply, hCoreHi_apply, hMaskTrue i]
            have hc3_i : c3_of nm i = vPt nm.1 i + δ / 2 := rfl
            have hs3_i : s3_of i = L₃ := rfl
            rw [hc3_i, hs3_i]
            simp only [↓reduceIte, Equiv.Perm.coe_one, id_eq]
            rcases abs_le.mp (hu i) with ⟨h1, h2⟩
            have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hL₃_pos)
            have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hL₃_pos)
            have hL₃_def : L₃ = (δ - r₂) / 2 := rfl
            exact ⟨by linarith, by linarith⟩
          · intro hx
            refine ⟨A3_inv nm x, fun i => ?_, hPermAff_right _ _ _ hs3_pos x⟩
            have hxi := hx i
            rw [hCoreLo_apply, hCoreHi_apply, hMaskTrue i] at hxi; simp only [↓reduceIte] at hxi
            rw [hPermAffInv_apply]; change |L₃⁻¹ * (x i - (vPt nm.1 i + δ / 2))| ≤ 1
            rw [abs_mul, abs_inv, abs_of_pos hL₃_pos, inv_mul_le_iff₀ hL₃_pos, mul_one, abs_le]
            dsimp [L₃]; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
        exact hPushforwardPA (closedCube3 1) _ h₃' (A3_fwd nm) (A3_inv nm)
          (hPermAff_left _ _ _ hs3_pos) (hPermAff_right _ _ _ hs3_pos) hImg hPA₃
    · exact ⟨h2_map, h2_inv, fun p => h2_map p.2, hCh2, hCh2i, hLh2, hRh2, fun _ _ => rfl,
        fun h => absurd h hnm, hCh2.comp continuous_snd,
        fun _ _ => Function.LeftInverse.injective hLh2, fun _ => rfl, fun _ => rfl⟩

  choose h3_loc h3_loc_inv E3_loc hStage3_props using hStage3_each
  have hU3_disj : ∀ a ∈ exactList 3, ∀ b ∈ exactList 3, a ≠ b → Disjoint (U3 a) (U3 b) :=
    fun a _ b _ hne => hSkelDisj (r₂ / 2) hr₂_half_pos hr₂_half_lt a b hne

  obtain ⟨H_mid, H_mid_inv, Φ_3, E_3, hCH, hCHi, hLH, hRH, hEqΦ3, hOutΦ3, hInΦ3, hLocEq3,
      hCE3, hInjE3, hE3_0, hE3_1⟩ :=
    hStagePatch (exactList 3) (List.nodup_dedup _) U3 hU3_disj h2_map h2_inv
      hCh2 hCh2i hLh2 hRh2 h3_loc h3_loc_inv E3_loc
      (fun a _ => by
        obtain ⟨c1, c2, l1, r1, out1, _, cE, injE, e0, e1⟩ := hStage3_props a
        exact ⟨c1, c2, l1, r1, out1, cE, injE, e0, e1⟩)

  have hPA_skel3 : IsPiecewiseAffineMapOn (skelSet 3 (r₂ / 2)) H_mid := by
    refine hCombineSkelAndCores 3 (by omega) (r₂ / 2) (r₂ / 2) H_mid hr₂_half_pos le_rfl hr₂_half_lt ?_ ?_
    · refine hPA_congr (fun x hx => ?_) hPA_skel2_half
      rw [hEqΦ3 x, hOutΦ3 x (fun nm hnm => ?_)]
      exact hSkelPrevDisjSupport 3 (by omega) (r₂ / 2) (r₂ / 2)
        hr₂_half_pos le_rfl hr₂_half_lt nm hnm x hx
    · intro nm hnm
      refine hPA_congr (fun x hx => hLocEq3 nm hnm x (fun b hb hne => ?_))
        ((hStage3_props nm).2.2.2.2.2.1 hnm)
      intro hxb
      have hmc_nm : maskCount nm.2 = 3 := ((hExactList_iff 3 nm).mp hnm).1
      have hmc_b : maskCount b.2 = 3 := ((hExactList_iff 3 b).mp hb).1
      have hMask_nm : ∀ i : Fin 3, maskBit nm.2 i = true := by
        rcases nm with ⟨_, b₀, b₁, b₂⟩; cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc_nm
        intro i; fin_cases i <;> rfl
      have hMask_b : ∀ i : Fin 3, maskBit b.2 i = true := by
        rcases b with ⟨_, b₀, b₁, b₂⟩; cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc_b
        intro i; fin_cases i <;> rfl
      have hx_qtr : x ∈ openBox3 (skelLo (r₂ / 4) nm) (skelHi (r₂ / 4) nm) := by
        intro i; have hxi := hx i
        rw [hCoreLo_apply, hCoreHi_apply, hMask_nm i] at hxi ⊢
        simp only [↓reduceIte] at hxi ⊢
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      have hxb_qtr : x ∈ openBox3 (skelLo (r₂ / 4) b) (skelHi (r₂ / 4) b) := by
        intro i; have hbi := hxb i
        rw [hCoreLo_apply, hCoreHi_apply, hMask_b i] at hbi ⊢
        simp only [↓reduceIte] at hbi ⊢
        exact ⟨by linarith [hbi.1], by linarith [hbi.2]⟩
      exact Set.disjoint_left.mp (hSkelDisj (r₂ / 4) (by linarith) (by linarith) nm b hne.symm) hx_qtr hxb_qtr

  
  have hX_sub_skel3 : X_ext ⊆ skelSet 3 (r₂ / 2) := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := hX_sub_grid x hx
    exact hGridSubSkel3 (r₂ / 2) hr₂_half_pos hr₂_half_lt m hm hxm
  have hPA_Xext : IsPiecewiseAffineMapOn X_ext H_mid :=
    poly_cell_partition_restriction_and_pullback.1 X_ext (skelSet 3 (r₂ / 2)) cells_ext H_mid
      hPart hX_sub_skel3 hPA_skel3

  
  have hDriftStage : ∀ (k : ℕ) (U_k : (ℤ × ℤ × ℤ) × (Bool × Bool × Bool) → Set R3) (Φ_k : R3 → R3),
      (∀ x, (∀ b ∈ exactList k, x ∉ U_k b) → Φ_k x = x) →
      (∀ a ∈ exactList k, ∀ x ∈ U_k a, Φ_k x ∈ U_k a) →
      (∀ nm ∈ exactList k, ∀ x ∈ U_k nm, ∀ i : Fin 3,
        if maskBit nm.2 i then vPt nm.1 i < x i ∧ x i < vPt nm.1 i + δ
        else |x i - vPt nm.1 i| < δ / 2) →
      (∀ x, x ∉ N_collar → Φ_k x = x) ∧
      (∀ x ∈ N_collar, Φ_k x ∈ N_collar) ∧
      (∀ x : R3, ‖Φ_k x - x‖ < η_uc) := by
    intro k U_k Φ_k hOut_k hIn_k hBox_k
    refine ⟨?_, ?_, ?_⟩
    · intro x hx_ncol
      refine hOut_k x (fun nm hnm hx_in => hx_ncol ?_)
      exact (hActiveInCollarAndDiam nm ((hExactList_iff k nm).mp hnm).2 x x
        (hBox_k nm hnm x hx_in) (hBox_k nm hnm x hx_in)).1
    · intro x hx_col
      by_cases hex : ∃ nm ∈ exactList k, x ∈ U_k nm
      · obtain ⟨nm, hnm, hxin⟩ := hex
        exact (hActiveInCollarAndDiam nm ((hExactList_iff k nm).mp hnm).2 x (Φ_k x)
          (hBox_k nm hnm x hxin) (hBox_k nm hnm (Φ_k x) (hIn_k nm hnm x hxin))).1
      · push_neg at hex
        rwa [hOut_k x hex]
    · intro x
      by_cases hex : ∃ nm ∈ exactList k, x ∈ U_k nm
      · obtain ⟨nm, hnm, hxin⟩ := hex
        exact (hActiveInCollarAndDiam nm ((hExactList_iff k nm).mp hnm).2 x (Φ_k x)
          (hBox_k nm hnm x hxin) (hBox_k nm hnm (Φ_k x) (hIn_k nm hnm x hxin))).2
      · push_neg at hex
        rw [hOut_k x hex, sub_self, norm_zero]
        exact hη_uc

  have hDrift0 := hDriftStage 0 U0 Φ_0 hOutΦ0 hInΦ0 (by
    intro nm hnm x hx i
    have hmc : maskCount nm.2 = 0 := ((hExactList_iff 0 nm).mp hnm).1
    have hMaskFalse : maskBit nm.2 i = false := by
      rcases nm with ⟨_, b₀, b₁, b₂⟩; cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [maskCount] at hmc
      fin_cases i <;> rfl
    rw [hMaskFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact lt_trans (hx i) (by linarith))
  have hDrift1 := hDriftStage 1 U1 Φ_1 hOutΦ1 hInΦ1 (by
    intro nm _ x hx i
    have hxi := hx i; rw [hCoreLo_apply, hCoreHi_apply] at hxi
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    · rw [abs_lt]; dsimp [r₁] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩)
  have hDrift2 := hDriftStage 2 U2 Φ_2 hOutΦ2 hInΦ2 (by
    intro nm _ x hx i
    have hxi := hx i; rw [hCoreLo_apply, hCoreHi_apply] at hxi
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    · rw [abs_lt]; dsimp [r₂, r₁] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · dsimp [r₁] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩)
  have hDrift3 := hDriftStage 3 U3 Φ_3 hOutΦ3 hInΦ3 (by
    intro nm _ x hx i
    have hxi := hx i; rw [hCoreLo_apply, hCoreHi_apply] at hxi
    cases hbit : maskBit nm.2 i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
    · rw [abs_lt]; dsimp [r₂, r₁] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · dsimp [r₂, r₁] at hxi; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩)

  have hHmid_formula : ∀ x : R3, H_mid x = Φ.H 1 (Φ_0 (Φ_1 (Φ_2 (Φ_3 x)))) := by
    intro x; rw [hEqΦ3, hEqΦ2, hEqΦ1, hEqΦ0]

  have hClose_H : ∀ x : R3, ‖H_mid x - Φ.H 1 x‖ < ε₀ := by
    intro x
    rw [hHmid_formula x]
    by_cases hx : x ∈ N_collar
    · let z₃ := Φ_3 x
      let z₂ := Φ_2 z₃
      let z₁ := Φ_1 z₂
      let z₀ := Φ_0 z₁
      have hz₃ : z₃ ∈ N_collar := hDrift3.2.1 x hx
      have hz₂ : z₂ ∈ N_collar := hDrift2.2.1 z₃ hz₃
      have hz₁ : z₁ ∈ N_collar := hDrift1.2.1 z₂ hz₂
      have hz₀ : z₀ ∈ N_collar := hDrift0.2.1 z₁ hz₁
      have hdist_z : dist z₀ x < η₀ := by
        rw [dist_eq_norm]
        have hd0 := hDrift0.2.2 z₁
        have hd1 := hDrift1.2.2 z₂
        have hd2 := hDrift2.2.2 z₃
        have hd3 := hDrift3.2.2 x
        have htri1 := norm_sub_le_norm_sub_add_norm_sub z₀ z₁ x
        have htri2 := norm_sub_le_norm_sub_add_norm_sub z₁ z₂ x
        have htri3 := norm_sub_le_norm_sub_add_norm_sub z₂ z₃ x
        linarith
      simpa only [dist_eq_norm] using
        hUC_iff z₀ (hCollar_props.1 hz₀) x (hCollar_props.1 hx) hdist_z
    · rw [hDrift3.1 x hx, hDrift2.1 x hx, hDrift1.1 x hx, hDrift0.1 x hx, sub_self, norm_zero]
      exact hε₀

  have hFix_H : ∀ x ∈ Z_fix, H_mid x = Φ.H 1 x := by
    intro x hx
    have hx_ncol : x ∉ N_collar := hCollar_props.2 x hx
    rw [hHmid_formula x, hDrift3.1 x hx_ncol, hDrift2.1 x hx_ncol, hDrift1.1 x hx_ncol, hDrift0.1 x hx_ncol]

  
  let E_init : ℝ × R3 → R3 := Function.uncurry Φ.H
  have hInj_init : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective (fun x => E_init (s, x)) :=
    fun s _ => Function.LeftInverse.injective (Φ.inv_left s)
  let E_23 := concatH E_2 E_3
  obtain ⟨hCE_23, hInj_23, h0_23, h1_23⟩ :=
    hConcatH E_2 E_3 hCE2 hCE3 (fun x => (hE2_1 x).trans (hE3_0 x).symm) hInjE2 hInjE3
  let E_123 := concatH E_1 E_23
  obtain ⟨hCE_123, hInj_123, h0_123, h1_123⟩ :=
    hConcatH E_1 E_23 hCE1 hCE_23 (fun x => (hE1_1 x).trans ((h0_23 x).trans (hE2_0 x)).symm) hInjE1 hInj_23
  let E_0123 := concatH E_0 E_123
  obtain ⟨hCE_0123, hInj_0123, h0_0123, h1_0123⟩ :=
    hConcatH E_0 E_123 hCE0 hCE_123
      (fun x => (hE0_1 x).trans ((h0_123 x).trans (hE1_0 x)).symm) hInjE0 hInj_123
  let E_all := concatH E_init E_0123
  obtain ⟨hCE_all, hInj_all, h0_all, h1_all⟩ :=
    hConcatH E_init E_0123 Φ.continuous hCE_0123
      (fun x => ((h0_0123 x).trans (hE0_0 x)).symm) hInj_init hInj_0123

  refine ⟨H_mid, H_mid_inv, E_all, hCH, hCHi, hLH, hRH, hClose_H, hFix_H, hPA_Xext,
    hCE_all, hInj_all, ?_, ?_⟩
  · intro x
    dsimp only [E_all]
    rw [h0_all x]
    change Φ.H 0 x = x
    rw [Φ.start]; rfl
  · intro x
    dsimp only [E_all]; rw [h1_all x]
    dsimp only [E_0123]; rw [h1_0123 x]
    dsimp only [E_123]; rw [h1_123 x]
    dsimp only [E_23]; rw [h1_23 x, hE3_1 x]


theorem cube_poly_cover_orient_preserving_pl_embed (R : ℝ) (hR : 0 < R)
    (F : R3 → R3)
    (hInj : Set.InjOn F (closedCube3 R))
    (hPA : IsPiecewiseAffineMapOn (closedCube3 R) F)
    (x₀ : R3) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hBall : Metric.closedBall x₀ r₀ ⊆ closedCube3 R)
    (A₀ : R3 →ᵃ[ℝ] R3)
    (hEqBall : Set.EqOn F A₀ (Metric.closedBall x₀ r₀))
    (E : ℝ × R3 → R3)
    (hContE : Continuous E)
    (hInjE : ∀ s ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (fun x => E (s, x)) (Metric.closedBall x₀ r₀))
    (hE0 : ∀ x ∈ Metric.closedBall x₀ r₀, E (0, x) = x)
    (hE1 : ∀ x ∈ Metric.closedBall x₀ r₀, E (1, x) = F x) :
    IsOrientPreservingCubePLEmbed R F :=
by
  obtain ⟨hCont, cells, hPart, hAff⟩ := hPA
  have hE1_A₀ : ∀ x ∈ Metric.closedBall x₀ r₀, E (1, x) = A₀ x :=
    fun x hx => (hE1 x hx).trans (hEqBall hx)

  
  have swap_intervalIntegral : ∀ {a b c d : ℝ}, c ≤ d → ∀ {f : ℝ → ℝ → ℝ},
      Continuous (Function.uncurry f) →
      (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
    intro a b c d hcd f hContF
    simp only [intervalIntegral.integral_of_le hcd]
    apply MeasureTheory.intervalIntegral_integral_swap
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hContF.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.Ioc_subset_Icc_self)

  
  have sphere_no_homotopy_id_to_reflectZ : ∀ (H : ℝ × R3 → R3),
      ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : R3) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.sphere (0 : R3) 1,
        H (t, u) ∈ Metric.sphere (0 : R3) 1) →
      (∀ u ∈ Metric.sphere (0 : R3) 1, H (0, u) = u) →
      (∀ u ∈ Metric.sphere (0 : R3) 1, H (1, u) = reflectZ u) →
      False := by
    intro H hContH hSphere hH0 hH1
    let e1E3 : ℝ × (ℝ × ℝ) := (1, (0, 0))
    let e2E3 : ℝ × (ℝ × ℝ) := (0, (1, 0))
    let e3E3 : ℝ × (ℝ × ℝ) := (0, (0, 1))
    let pd : (ℝ × (ℝ × ℝ)) → ((ℝ × (ℝ × ℝ)) → ℝ) → (ℝ × (ℝ × ℝ)) → ℝ :=
      fun v f x => fderiv ℝ f x v
    let det3s : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ =>
        a₀ * (b₁ * c₂ - b₂ * c₁) - a₁ * (b₀ * c₂ - b₂ * c₀) + a₂ * (b₀ * c₁ - b₁ * c₀)
    have contDiff_pd : ∀ {v : ℝ × (ℝ × ℝ)} {f : (ℝ × (ℝ × ℝ)) → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (pd v f) :=
      fun {v} {_} hf =>
        ((ContinuousLinearMap.apply ℝ ℝ v).contDiff).comp (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have pd_comm : ∀ {v w : ℝ × (ℝ × ℝ)} {f : (ℝ × (ℝ × ℝ)) → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) f → ∀ x, pd v (pd w f) x = pd w (pd v f) x := by
      intro v w f hf x
      have hDiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
        (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
      have h1 : fderiv ℝ (pd w f) x =
          (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) x) :=
        ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (pd v f) x =
          (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
      change fderiv ℝ (pd w f) x v = fderiv ℝ (pd v f) x w
      rw [h1, h2]
      exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
    have pd_add : ∀ {v : ℝ × (ℝ × ℝ)} {f h : (ℝ × (ℝ × ℝ)) → ℝ} {x : ℝ × (ℝ × ℝ)},
        DifferentiableAt ℝ f x → DifferentiableAt ℝ h x →
        pd v (fun y => f y + h y) x = pd v f x + pd v h x := by
      intro v f h x hf hh; simp [pd, fderiv_fun_add hf hh]
    have pd_sub : ∀ {v : ℝ × (ℝ × ℝ)} {f h : (ℝ × (ℝ × ℝ)) → ℝ} {x : ℝ × (ℝ × ℝ)},
        DifferentiableAt ℝ f x → DifferentiableAt ℝ h x →
        pd v (fun y => f y - h y) x = pd v f x - pd v h x := by
      intro v f h x hf hh; simp [pd, fderiv_fun_sub hf hh]
    have pd_mul : ∀ {v : ℝ × (ℝ × ℝ)} {f h : (ℝ × (ℝ × ℝ)) → ℝ} {x : ℝ × (ℝ × ℝ)},
        DifferentiableAt ℝ f x → DifferentiableAt ℝ h x →
        pd v (fun y => f y * h y) x = f x * pd v h x + h x * pd v f x := by
      intro v f h x hf hh; simp [pd, fderiv_fun_mul hf hh]
    have hasDerivAt_pd1 : ∀ {f : (ℝ × (ℝ × ℝ)) → ℝ}, Differentiable ℝ f → ∀ t θ φ : ℝ,
        HasDerivAt (fun s => f (s, (θ, φ))) (pd e1E3 f (t, (θ, φ))) t := by
      intro f hf t θ φ
      have hL : HasDerivAt (fun s : ℝ => (s, (θ, φ))) e1E3 t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (θ, φ))
      exact (hf (t, (θ, φ))).hasFDerivAt.comp_hasDerivAt t hL
    have hasDerivAt_pd2 : ∀ {f : (ℝ × (ℝ × ℝ)) → ℝ}, Differentiable ℝ f → ∀ t θ φ : ℝ,
        HasDerivAt (fun s => f (t, (s, φ))) (pd e2E3 f (t, (θ, φ))) θ := by
      intro f hf t θ φ
      have hL : HasDerivAt (fun s : ℝ => (t, (s, φ))) e2E3 θ :=
        (hasDerivAt_const θ t).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ))
      exact (hf (t, (θ, φ))).hasFDerivAt.comp_hasDerivAt θ hL
    have hasDerivAt_pd3 : ∀ {f : (ℝ × (ℝ × ℝ)) → ℝ}, Differentiable ℝ f → ∀ t θ φ : ℝ,
        HasDerivAt (fun s => f (t, (θ, s))) (pd e3E3 f (t, (θ, φ))) φ := by
      intro f hf t θ φ
      have hL : HasDerivAt (fun s : ℝ => (t, (θ, s))) e3E3 φ :=
        (hasDerivAt_const φ t).prodMk ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ))
      exact (hf (t, (θ, φ))).hasFDerivAt.comp_hasDerivAt φ hL
    have pd_det3s : ∀ {v : ℝ × (ℝ × ℝ)} {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : (ℝ × (ℝ × ℝ)) → ℝ},
        Differentiable ℝ a₀ → Differentiable ℝ a₁ → Differentiable ℝ a₂ →
        Differentiable ℝ b₀ → Differentiable ℝ b₁ → Differentiable ℝ b₂ →
        Differentiable ℝ c₀ → Differentiable ℝ c₁ → Differentiable ℝ c₂ →
        ∀ x, pd v (fun y => det3s (a₀ y) (a₁ y) (a₂ y) (b₀ y) (b₁ y) (b₂ y)
          (c₀ y) (c₁ y) (c₂ y)) x =
        det3s (pd v a₀ x) (pd v a₁ x) (pd v a₂ x) (b₀ x) (b₁ x) (b₂ x) (c₀ x) (c₁ x) (c₂ x) +
        det3s (a₀ x) (a₁ x) (a₂ x) (pd v b₀ x) (pd v b₁ x) (pd v b₂ x) (c₀ x) (c₁ x) (c₂ x) +
        det3s (a₀ x) (a₁ x) (a₂ x) (b₀ x) (b₁ x) (b₂ x) (pd v c₀ x) (pd v c₁ x) (pd v c₂ x) := by
      intro v a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ hc₀ hc₁ hc₂ x
      dsimp only [det3s]
      have d0 := ha₀ x; have d1 := ha₁ x; have d2 := ha₂ x
      have e0 := hb₀ x; have e1 := hb₁ x; have e2 := hb₂ x
      have k0 := hc₀ x; have k1 := hc₁ x; have k2 := hc₂ x
      rw [pd_add (f := fun y => a₀ y * (b₁ y * c₂ y - b₂ y * c₁ y) - a₁ y * (b₀ y * c₂ y - b₂ y * c₀ y))
            (h := fun y => a₂ y * (b₀ y * c₁ y - b₁ y * c₀ y))
            ((d0.mul ((e1.mul k2).sub (e2.mul k1))).sub (d1.mul ((e0.mul k2).sub (e2.mul k0))))
            (d2.mul ((e0.mul k1).sub (e1.mul k0))),
          pd_sub (f := fun y => a₀ y * (b₁ y * c₂ y - b₂ y * c₁ y))
            (h := fun y => a₁ y * (b₀ y * c₂ y - b₂ y * c₀ y))
            (d0.mul ((e1.mul k2).sub (e2.mul k1)))
            (d1.mul ((e0.mul k2).sub (e2.mul k0))),
          pd_mul (f := a₀) (h := fun y => b₁ y * c₂ y - b₂ y * c₁ y) d0 ((e1.mul k2).sub (e2.mul k1)),
          pd_mul (f := a₁) (h := fun y => b₀ y * c₂ y - b₂ y * c₀ y) d1 ((e0.mul k2).sub (e2.mul k0)),
          pd_mul (f := a₂) (h := fun y => b₀ y * c₁ y - b₁ y * c₀ y) d2 ((e0.mul k1).sub (e1.mul k0)),
          pd_sub (f := fun y => b₁ y * c₂ y) (h := fun y => b₂ y * c₁ y) (e1.mul k2) (e2.mul k1),
          pd_sub (f := fun y => b₀ y * c₂ y) (h := fun y => b₂ y * c₀ y) (e0.mul k2) (e2.mul k0),
          pd_sub (f := fun y => b₀ y * c₁ y) (h := fun y => b₁ y * c₀ y) (e0.mul k1) (e1.mul k0),
          pd_mul e1 k2, pd_mul e2 k1,
          pd_mul e0 k2, pd_mul e2 k0,
          pd_mul e0 k1, pd_mul e1 k0]
      ring
    let K : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : R3) 1
    have hCompactK : IsCompact K := isCompact_Icc.prod (isCompact_sphere (0 : R3) 1)
    have hCS : CompactSpace K := isCompact_iff_compactSpace.mp hCompactK
    let A_sm : Subalgebra ℝ C(K, ℝ) := {
      carrier := {f : C(K, ℝ) | ∃ p : ℝ × R3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) p ∧ ∀ z : K, f z = p z.1}
      mul_mem' := by
        rintro f₁ f₂ ⟨p₁, hp₁, hf₁⟩ ⟨p₂, hp₂, hf₂⟩
        exact ⟨fun x => p₁ x * p₂ x, hp₁.mul hp₂, fun z => by simp [hf₁ z, hf₂ z]⟩
      one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      add_mem' := by
        rintro f₁ f₂ ⟨p₁, hp₁, hf₁⟩ ⟨p₂, hp₂, hf₂⟩
        exact ⟨fun x => p₁ x + p₂ x, hp₁.add hp₂, fun z => by simp [hf₁ z, hf₂ z]⟩
      zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
    }
    have hSep : A_sm.SeparatesPoints := by
      intro z₁ z₂ hz_ne
      have hval_ne : z₁.1 ≠ z₂.1 := fun h => hz_ne (Subtype.ext h)
      by_cases hfst : z₁.1.1 ≠ z₂.1.1
      · let g_fst : C(K, ℝ) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
        exact ⟨⇑g_fst, ⟨g_fst, ⟨Prod.fst, contDiff_fst, fun _ => rfl⟩, rfl⟩, hfst⟩
      · have hfst_eq : z₁.1.1 = z₂.1.1 := not_ne_iff.mp hfst
        have hsnd : z₁.1.2 ≠ z₂.1.2 := fun h => hval_ne (Prod.ext hfst_eq h)
        have hex_i : ∃ i : Fin 3, z₁.1.2 i ≠ z₂.1.2 i := by
          by_contra hall
          exact hsnd (by ext i; exact not_ne_iff.mp (fun hne => hall ⟨i, hne⟩))
        obtain ⟨i, hi⟩ := hex_i
        let g_snd : C(K, ℝ) := ⟨fun z => inscribedProjR3 i z.1.2,
          (inscribedProjR3 i).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
        exact ⟨⇑g_snd, ⟨g_snd, ⟨fun x : ℝ × R3 => inscribedProjR3 i x.2,
          (inscribedProjR3 i).contDiff.comp contDiff_snd, fun _ => rfl⟩, rfl⟩, hi⟩
    have hApproxCoord : ∀ i : Fin 3, ∃ p : ℝ × R3 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) p ∧ ∀ z ∈ K, |p z - H z i| < 1 / 20 := by
      intro i
      let f_i : K → ℝ := fun z => inscribedProjR3 i (H z.1)
      have hf_i : Continuous f_i :=
        (inscribedProjR3 i).continuous.comp (continuousOn_iff_continuous_domRestrict.mp hContH)
      obtain ⟨⟨g_i, p, hp_smooth, hp_eq⟩, hdist⟩ :=
        ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A_sm hSep f_i hf_i
          (1 / 20) (by norm_num)
      refine ⟨p, hp_smooth, fun z hz => ?_⟩
      have hlt := hdist ⟨z, hz⟩
      change ‖g_i ⟨z, hz⟩ - f_i ⟨z, hz⟩‖ < 1 / 20 at hlt
      simpa [f_i, inscribedProjR3, hp_eq ⟨z, hz⟩, Real.norm_eq_abs] using hlt
    obtain ⟨p₀, hp₀_sm, hp₀_close⟩ := hApproxCoord 0
    obtain ⟨p₁, hp₁_sm, hp₁_close⟩ := hApproxCoord 1
    obtain ⟨p₂, hp₂_sm, hp₂_close⟩ := hApproxCoord 2
    let P_raw : ℝ × R3 → R3 := fun z => BraidClosure.mkR3 (p₀ z) (p₁ z) (p₂ z)
    have hP_close : ∀ z ∈ K, ‖P_raw z - H z‖ < 1 / 8 := by
      intro z hz
      have h0 := hp₀_close z hz
      have h1 := hp₁_close z hz
      have h2 := hp₂_close z hz
      have hsq0 : (p₀ z - H z 0) ^ 2 < (1 / 20 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using h0)
      have hsq1 : (p₁ z - H z 1) ^ 2 < (1 / 20 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using h1)
      have hsq2 : (p₂ z - H z 2) ^ 2 < (1 / 20 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using h2)
      have hnorm_sq : ‖P_raw z - H z‖ ^ 2 =
          (p₀ z - H z 0) ^ 2 + (p₁ z - H z 1) ^ 2 + (p₂ z - H z 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [P_raw, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
      have hlt_sq : ‖P_raw z - H z‖ ^ 2 < (1 / 8 : ℝ) ^ 2 := by linarith
      nlinarith [norm_nonneg (P_raw z - H z)]
    let P_corr_coord : Fin 3 → ℝ × R3 → ℝ := fun i z =>
      let p_i := if i.val = 0 then p₀ else if i.val = 1 then p₁ else p₂
      let refl_i : ℝ := if i.val = 2 then -(inscribedProjR3 i z.2) else inscribedProjR3 i z.2
      p_i z + (1 - z.1) * (inscribedProjR3 i z.2 - p_i (0, z.2)) + z.1 * (refl_i - p_i (1, z.2))
    have hPcorr_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (P_corr_coord i) := by
      intro i
      have hp_i : ContDiff ℝ (⊤ : ℕ∞) (if i.val = 0 then p₀ else if i.val = 1 then p₁ else p₂) := by
        fin_cases i <;> simp [hp₀_sm, hp₁_sm, hp₂_sm]
      have hrefl_i : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × R3 =>
          if i.val = 2 then -(inscribedProjR3 i z.2) else inscribedProjR3 i z.2) := by
        fin_cases i
        · exact (inscribedProjR3 0).contDiff.comp contDiff_snd
        · exact (inscribedProjR3 1).contDiff.comp contDiff_snd
        · exact ((inscribedProjR3 2).contDiff.comp contDiff_snd).neg
      dsimp only [P_corr_coord]
      exact (hp_i.add ((contDiff_const.sub contDiff_fst).mul
        (((inscribedProjR3 i).contDiff.comp contDiff_snd).sub
          (hp_i.comp (contDiff_const.prodMk contDiff_snd))))).add
        (contDiff_fst.mul (hrefl_i.sub (hp_i.comp (contDiff_const.prodMk contDiff_snd))))
    let P_corr : ℝ × R3 → R3 := fun z =>
      BraidClosure.mkR3 (P_corr_coord 0 z) (P_corr_coord 1 z) (P_corr_coord 2 z)
    have hPcorr_eq : ∀ (t : ℝ) (u : R3),
        P_corr (t, u) = P_raw (t, u) + (1 - t) • (u - P_raw (0, u)) +
          t • (reflectZ u - P_raw (1, u)) := by
      intro t u
      ext i
      fin_cases i <;> simp [P_corr, P_corr_coord, P_raw, BraidClosure.mkR3, reflectZ, inscribedProjR3]
    have hPcorr0 : ∀ u : R3, P_corr (0, u) = u := by
      intro u; rw [hPcorr_eq]; simp
    have hPcorr1 : ∀ u : R3, P_corr (1, u) = reflectZ u := by
      intro u; rw [hPcorr_eq]; simp
    have hPcorr_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.sphere (0 : R3) 1,
        (9 / 16 : ℝ) < (P_corr_coord 0 (t, u)) ^ 2 + (P_corr_coord 1 (t, u)) ^ 2 +
          (P_corr_coord 2 (t, u)) ^ 2 := by
      intro t ⟨ht0, ht1⟩ u hu
      have hu_norm : ‖H (t, u)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hSphere t ⟨ht0, ht1⟩ u hu
      have hdiff_eq : P_corr (t, u) - H (t, u) =
          (P_raw (t, u) - H (t, u)) + (1 - t) • (H (0, u) - P_raw (0, u)) +
            t • (H (1, u) - P_raw (1, u)) := by
        rw [hPcorr_eq, hH0 u hu, hH1 u hu]
        module
      have hc_t : ‖P_raw (t, u) - H (t, u)‖ < 1 / 8 := hP_close (t, u) ⟨⟨ht0, ht1⟩, hu⟩
      have hc_0 : ‖H (0, u) - P_raw (0, u)‖ < 1 / 8 := by
        rw [norm_sub_rev]; exact hP_close (0, u) ⟨⟨le_rfl, zero_le_one⟩, hu⟩
      have hc_1 : ‖H (1, u) - P_raw (1, u)‖ < 1 / 8 := by
        rw [norm_sub_rev]; exact hP_close (1, u) ⟨⟨zero_le_one, le_rfl⟩, hu⟩
      have hdiff_lt : ‖P_corr (t, u) - H (t, u)‖ < 1 / 4 := by
        rw [hdiff_eq]
        have h1t : 0 ≤ 1 - t := by linarith
        have htri : ‖(P_raw (t, u) - H (t, u)) + (1 - t) • (H (0, u) - P_raw (0, u)) +
              t • (H (1, u) - P_raw (1, u))‖ ≤
            ‖P_raw (t, u) - H (t, u)‖ + (1 - t) * ‖H (0, u) - P_raw (0, u)‖ +
              t * ‖H (1, u) - P_raw (1, u)‖ := by
          calc ‖(P_raw (t, u) - H (t, u)) + (1 - t) • (H (0, u) - P_raw (0, u)) +
                t • (H (1, u) - P_raw (1, u))‖
              ≤ ‖(P_raw (t, u) - H (t, u)) + (1 - t) • (H (0, u) - P_raw (0, u))‖ +
                ‖t • (H (1, u) - P_raw (1, u))‖ := norm_add_le _ _
            _ ≤ ‖P_raw (t, u) - H (t, u)‖ + ‖(1 - t) • (H (0, u) - P_raw (0, u))‖ +
                ‖t • (H (1, u) - P_raw (1, u))‖ := by gcongr; exact norm_add_le _ _
            _ = ‖P_raw (t, u) - H (t, u)‖ + (1 - t) * ‖H (0, u) - P_raw (0, u)‖ +
                t * ‖H (1, u) - P_raw (1, u)‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
        nlinarith
      have hnorm_gt : (3 / 4 : ℝ) < ‖P_corr (t, u)‖ := by
        have htri2 : ‖H (t, u)‖ ≤ ‖P_corr (t, u)‖ + ‖H (t, u) - P_corr (t, u)‖ :=
          norm_le_insert' (H (t, u)) (P_corr (t, u))
        rw [norm_sub_rev, hu_norm] at htri2
        linarith
      have hsq_eq : ‖P_corr (t, u)‖ ^ 2 =
          (P_corr_coord 0 (t, u)) ^ 2 + (P_corr_coord 1 (t, u)) ^ 2 +
            (P_corr_coord 2 (t, u)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp [P_corr, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
      rw [← hsq_eq]
      nlinarith [norm_nonneg (P_corr (t, u))]
    let ω : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3 (Real.sin p.1 * Real.cos p.2) (Real.sin p.1 * Real.sin p.2) (Real.cos p.1)
    have hω_sm : ContDiff ℝ (⊤ : ℕ∞) ω := by
      have hEquiv : ContDiff ℝ (⊤ : ℕ∞)
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff
      have hPi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fun i : Fin 3 =>
          if i.val = 0 then Real.sin p.1 * Real.cos p.2
          else if i.val = 1 then Real.sin p.1 * Real.sin p.2
          else Real.cos p.1) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
        · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
        · exact Real.contDiff_cos.comp contDiff_fst
      exact hEquiv.comp hPi
    have hω_sphere : ∀ p : ℝ × ℝ, ω p ∈ Metric.sphere (0 : R3) 1 := by
      intro p
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖ω p‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [ω, BraidClosure.mkR3, WithLp.ofLp_toLp, Fin.val_zero, Fin.val_one, Fin.val_two,
          ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Real.norm_eq_abs, sq_abs]
        calc (Real.sin p.1 * Real.cos p.2) ^ 2 + (Real.sin p.1 * Real.sin p.2) ^ 2 +
                Real.cos p.1 ^ 2
            = Real.sin p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) + Real.cos p.1 ^ 2 := by ring
          _ = Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = 1 := Real.sin_sq_add_cos_sq p.1
      nlinarith [norm_nonneg (ω p)]
    let mapE : (ℝ × (ℝ × ℝ)) → ℝ × R3 := fun x => (Real.smoothTransition x.1, ω x.2)
    have hmapE_sm : ContDiff ℝ (⊤ : ℕ∞) mapE :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (hω_sm.comp contDiff_snd)
    let Vc : Fin 3 → (ℝ × (ℝ × ℝ)) → ℝ := fun i x => P_corr_coord i (mapE x)
    have hVc_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (Vc i) :=
      fun i => (hPcorr_sm i).comp hmapE_sm
    let s_norm : (ℝ × (ℝ × ℝ)) → ℝ := fun x => Vc 0 x ^ 2 + Vc 1 x ^ 2 + Vc 2 x ^ 2
    have hs_sm : ContDiff ℝ (⊤ : ℕ∞) s_norm :=
      ((hVc_sm 0).pow 2).add ((hVc_sm 1).pow 2) |>.add ((hVc_sm 2).pow 2)
    have hs_gt : ∀ x : ℝ × (ℝ × ℝ), (9 / 16 : ℝ) < s_norm x := by
      intro x
      exact hPcorr_norm (Real.smoothTransition x.1)
        ⟨Real.smoothTransition.nonneg x.1, Real.smoothTransition.le_one x.1⟩
        (ω x.2) (hω_sphere x.2)
    have hs_pos : ∀ x : ℝ × (ℝ × ℝ), 0 < s_norm x := fun x => by linarith [hs_gt x]
    have hs_ne : ∀ x : ℝ × (ℝ × ℝ), s_norm x ≠ 0 := fun x => ne_of_gt (hs_pos x)
    let inv_r : (ℝ × (ℝ × ℝ)) → ℝ := fun x => (Real.sqrt (s_norm x))⁻¹
    have hinv_sm : ContDiff ℝ (⊤ : ℕ∞) inv_r :=
      (hs_sm.sqrt hs_ne).inv (fun x => Real.sqrt_ne_zero'.mpr (hs_pos x))
    let g₀ : (ℝ × (ℝ × ℝ)) → ℝ := fun x => inv_r x * Vc 0 x
    let g₁ : (ℝ × (ℝ × ℝ)) → ℝ := fun x => inv_r x * Vc 1 x
    let g₂ : (ℝ × (ℝ × ℝ)) → ℝ := fun x => inv_r x * Vc 2 x
    have hg₀_sm : ContDiff ℝ (⊤ : ℕ∞) g₀ := hinv_sm.mul (hVc_sm 0)
    have hg₁_sm : ContDiff ℝ (⊤ : ℕ∞) g₁ := hinv_sm.mul (hVc_sm 1)
    have hg₂_sm : ContDiff ℝ (⊤ : ℕ∞) g₂ := hinv_sm.mul (hVc_sm 2)
    have hUnit : ∀ x : ℝ × (ℝ × ℝ), g₀ x ^ 2 + g₁ x ^ 2 + g₂ x ^ 2 = 1 := by
      intro x
      have hsq_r : Real.sqrt (s_norm x) ^ 2 = s_norm x := Real.sq_sqrt (le_of_lt (hs_pos x))
      dsimp only [g₀, g₁, g₂, inv_r]
      calc ((Real.sqrt (s_norm x))⁻¹ * Vc 0 x) ^ 2 +
            ((Real.sqrt (s_norm x))⁻¹ * Vc 1 x) ^ 2 +
            ((Real.sqrt (s_norm x))⁻¹ * Vc 2 x) ^ 2
          = (Real.sqrt (s_norm x) ^ 2)⁻¹ * s_norm x := by dsimp [s_norm]; ring
        _ = (s_norm x)⁻¹ * s_norm x := by rw [hsq_r]
        _ = 1 := inv_mul_cancel₀ (hs_ne x)
    have hd₀ : Differentiable ℝ g₀ := hg₀_sm.differentiable (by simp)
    have hd₁ : Differentiable ℝ g₁ := hg₁_sm.differentiable (by simp)
    have hd₂ : Differentiable ℝ g₂ := hg₂_sm.differentiable (by simp)
    let J : (ℝ × (ℝ × ℝ)) → ℝ := fun y => det3s (g₀ y) (g₁ y) (g₂ y)
      (pd e2E3 g₀ y) (pd e2E3 g₁ y) (pd e2E3 g₂ y)
      (pd e3E3 g₀ y) (pd e3E3 g₁ y) (pd e3E3 g₂ y)
    let A : (ℝ × (ℝ × ℝ)) → ℝ := fun y => det3s (g₀ y) (g₁ y) (g₂ y)
      (pd e1E3 g₀ y) (pd e1E3 g₁ y) (pd e1E3 g₂ y)
      (pd e3E3 g₀ y) (pd e3E3 g₁ y) (pd e3E3 g₂ y)
    let B : (ℝ × (ℝ × ℝ)) → ℝ := fun y => det3s (g₀ y) (g₁ y) (g₂ y)
      (pd e1E3 g₀ y) (pd e1E3 g₁ y) (pd e1E3 g₂ y)
      (pd e2E3 g₀ y) (pd e2E3 g₁ y) (pd e2E3 g₂ y)
    have hCurl : ∀ x : ℝ × (ℝ × ℝ), pd e1E3 J x = pd e2E3 A x - pd e3E3 B x := by
      intro x
      have hOrth : ∀ v : ℝ × (ℝ × ℝ),
          g₀ x * pd v g₀ x + g₁ x * pd v g₁ x + g₂ x * pd v g₂ x = 0 := by
        intro v
        have hConst : (fun y => g₀ y * g₀ y + g₁ y * g₁ y + g₂ y * g₂ y) = fun _ => (1 : ℝ) := by
          ext y; simpa [sq] using hUnit y
        have h0 : pd v (fun y => g₀ y * g₀ y + g₁ y * g₁ y + g₂ y * g₂ y) x = 0 := by
          rw [hConst]; simp [pd]
        rw [pd_add (f := fun y => g₀ y * g₀ y + g₁ y * g₁ y) (h := fun y => g₂ y * g₂ y)
              (((hd₀ x).mul (hd₀ x)).add ((hd₁ x).mul (hd₁ x))) ((hd₂ x).mul (hd₂ x)),
            pd_add (f := fun y => g₀ y * g₀ y) (h := fun y => g₁ y * g₁ y)
              ((hd₀ x).mul (hd₀ x)) ((hd₁ x).mul (hd₁ x)),
            pd_mul (hd₀ x) (hd₀ x), pd_mul (hd₁ x) (hd₁ x), pd_mul (hd₂ x) (hd₂ x)] at h0
        linarith
      have hDetPartials : det3s
          (pd e1E3 g₀ x) (pd e1E3 g₁ x) (pd e1E3 g₂ x)
          (pd e2E3 g₀ x) (pd e2E3 g₁ x) (pd e2E3 g₂ x)
          (pd e3E3 g₀ x) (pd e3E3 g₁ x) (pd e3E3 g₂ x) = 0 := by
        have hu := hUnit x
        have ha := hOrth e1E3
        have hb := hOrth e2E3
        have hc := hOrth e3E3
        calc det3s (pd e1E3 g₀ x) (pd e1E3 g₁ x) (pd e1E3 g₂ x)
                (pd e2E3 g₀ x) (pd e2E3 g₁ x) (pd e2E3 g₂ x)
                (pd e3E3 g₀ x) (pd e3E3 g₁ x) (pd e3E3 g₂ x)
            = (g₀ x ^ 2 + g₁ x ^ 2 + g₂ x ^ 2) *
              det3s (pd e1E3 g₀ x) (pd e1E3 g₁ x) (pd e1E3 g₂ x)
                (pd e2E3 g₀ x) (pd e2E3 g₁ x) (pd e2E3 g₂ x)
                (pd e3E3 g₀ x) (pd e3E3 g₁ x) (pd e3E3 g₂ x) := by rw [hu, one_mul]
          _ = (g₀ x * pd e1E3 g₀ x + g₁ x * pd e1E3 g₁ x + g₂ x * pd e1E3 g₂ x) *
                det3s (g₀ x) (g₁ x) (g₂ x)
                  (pd e2E3 g₀ x) (pd e2E3 g₁ x) (pd e2E3 g₂ x)
                  (pd e3E3 g₀ x) (pd e3E3 g₁ x) (pd e3E3 g₂ x) -
              (g₀ x * pd e2E3 g₀ x + g₁ x * pd e2E3 g₁ x + g₂ x * pd e2E3 g₂ x) *
                det3s (g₀ x) (g₁ x) (g₂ x)
                  (pd e1E3 g₀ x) (pd e1E3 g₁ x) (pd e1E3 g₂ x)
                  (pd e3E3 g₀ x) (pd e3E3 g₁ x) (pd e3E3 g₂ x) +
              (g₀ x * pd e3E3 g₀ x + g₁ x * pd e3E3 g₁ x + g₂ x * pd e3E3 g₂ x) *
                det3s (g₀ x) (g₁ x) (g₂ x)
                  (pd e1E3 g₀ x) (pd e1E3 g₁ x) (pd e1E3 g₂ x)
                  (pd e2E3 g₀ x) (pd e2E3 g₁ x) (pd e2E3 g₂ x) := by
              dsimp only [det3s]; ring
          _ = 0 := by rw [ha, hb, hc]; ring
      have hd10 := (contDiff_pd (v := e1E3) hg₀_sm).differentiable (by simp)
      have hd11 := (contDiff_pd (v := e1E3) hg₁_sm).differentiable (by simp)
      have hd12 := (contDiff_pd (v := e1E3) hg₂_sm).differentiable (by simp)
      have hd20 := (contDiff_pd (v := e2E3) hg₀_sm).differentiable (by simp)
      have hd21 := (contDiff_pd (v := e2E3) hg₁_sm).differentiable (by simp)
      have hd22 := (contDiff_pd (v := e2E3) hg₂_sm).differentiable (by simp)
      have hd30 := (contDiff_pd (v := e3E3) hg₀_sm).differentiable (by simp)
      have hd31 := (contDiff_pd (v := e3E3) hg₁_sm).differentiable (by simp)
      have hd32 := (contDiff_pd (v := e3E3) hg₂_sm).differentiable (by simp)
      have hJ := pd_det3s (v := e1E3) hd₀ hd₁ hd₂ hd20 hd21 hd22 hd30 hd31 hd32 x
      have hA := pd_det3s (v := e2E3) hd₀ hd₁ hd₂ hd10 hd11 hd12 hd30 hd31 hd32 x
      have hB := pd_det3s (v := e3E3) hd₀ hd₁ hd₂ hd10 hd11 hd12 hd20 hd21 hd22 x
      change pd e1E3 J x = pd e2E3 A x - pd e3E3 B x
      rw [hJ, hA, hB,
        pd_comm (v := e2E3) (w := e1E3) hg₀_sm x,
        pd_comm (v := e2E3) (w := e1E3) hg₁_sm x,
        pd_comm (v := e2E3) (w := e1E3) hg₂_sm x,
        pd_comm (v := e3E3) (w := e1E3) hg₀_sm x,
        pd_comm (v := e3E3) (w := e1E3) hg₁_sm x,
        pd_comm (v := e3E3) (w := e1E3) hg₂_sm x,
        pd_comm (v := e3E3) (w := e2E3) hg₀_sm x,
        pd_comm (v := e3E3) (w := e2E3) hg₁_sm x,
        pd_comm (v := e3E3) (w := e2E3) hg₂_sm x]
      dsimp only [det3s] at hDetPartials ⊢
      linarith
    have hg_at0 : ∀ θ φ : ℝ,
        g₀ (0, (θ, φ)) = Real.sin θ * Real.cos φ ∧
        g₁ (0, (θ, φ)) = Real.sin θ * Real.sin φ ∧
        g₂ (0, (θ, φ)) = Real.cos θ := by
      intro θ φ
      have hst0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
      have hPc0 : P_corr (mapE (0, (θ, φ))) = ω (θ, φ) := by
        dsimp [mapE]; rw [hst0]; exact hPcorr0 _
      have hVc0 : Vc 0 (0, (θ, φ)) = Real.sin θ * Real.cos φ := by
        simpa [Vc, P_corr, ω, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hPc0
      have hVc1 : Vc 1 (0, (θ, φ)) = Real.sin θ * Real.sin φ := by
        simpa [Vc, P_corr, ω, BraidClosure.mkR3] using congrArg (fun v : R3 => v 1) hPc0
      have hVc2 : Vc 2 (0, (θ, φ)) = Real.cos θ := by
        simpa [Vc, P_corr, ω, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hPc0
      have hs1 : s_norm (0, (θ, φ)) = 1 := by
        dsimp [s_norm]
        rw [hVc0, hVc1, hVc2]
        calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
            = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
          _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
      have hinv1 : inv_r (0, (θ, φ)) = 1 := by simp [inv_r, hs1]
      exact ⟨by simp [g₀, hinv1, hVc0], by simp [g₁, hinv1, hVc1], by simp [g₂, hinv1, hVc2]⟩
    have hg_at1 : ∀ θ φ : ℝ,
        g₀ (1, (θ, φ)) = Real.sin θ * Real.cos φ ∧
        g₁ (1, (θ, φ)) = Real.sin θ * Real.sin φ ∧
        g₂ (1, (θ, φ)) = -Real.cos θ := by
      intro θ φ
      have hst1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
      have hPc1 : P_corr (mapE (1, (θ, φ))) = reflectZ (ω (θ, φ)) := by
        dsimp [mapE]; rw [hst1]; exact hPcorr1 _
      have hVc0 : Vc 0 (1, (θ, φ)) = Real.sin θ * Real.cos φ := by
        simpa [Vc, P_corr, reflectZ, ω, BraidClosure.mkR3] using congrArg (fun v : R3 => v 0) hPc1
      have hVc1 : Vc 1 (1, (θ, φ)) = Real.sin θ * Real.sin φ := by
        simpa [Vc, P_corr, reflectZ, ω, BraidClosure.mkR3] using congrArg (fun v : R3 => v 1) hPc1
      have hVc2 : Vc 2 (1, (θ, φ)) = -Real.cos θ := by
        simpa [Vc, P_corr, reflectZ, ω, BraidClosure.mkR3] using congrArg (fun v : R3 => v 2) hPc1
      have hs1 : s_norm (1, (θ, φ)) = 1 := by
        dsimp [s_norm]
        rw [hVc0, hVc1, hVc2]
        calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + (-Real.cos θ) ^ 2
            = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
          _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
      have hinv1 : inv_r (1, (θ, φ)) = 1 := by simp [inv_r, hs1]
      exact ⟨by simp [g₀, hinv1, hVc0], by simp [g₁, hinv1, hVc1], by simp [g₂, hinv1, hVc2]⟩
    have hω_per : ∀ θ φ : ℝ, ω (θ, φ + 2 * Real.pi) = ω (θ, φ) := by
      intro θ φ
      ext i
      fin_cases i <;> simp [ω, BraidClosure.mkR3, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hmapE_per : ∀ t θ φ : ℝ, mapE (t, (θ, φ + 2 * Real.pi)) = mapE (t, (θ, φ)) := by
      intro t θ φ; dsimp [mapE]; rw [hω_per]
    have hg_per : ∀ (f : (ℝ × (ℝ × ℝ)) → ℝ),
        (∀ t θ φ, f (t, (θ, φ + 2 * Real.pi)) = f (t, (θ, φ))) →
        Differentiable ℝ f →
        (∀ t θ φ, pd e1E3 f (t, (θ, φ + 2 * Real.pi)) = pd e1E3 f (t, (θ, φ))) ∧
        (∀ t θ φ, pd e2E3 f (t, (θ, φ + 2 * Real.pi)) = pd e2E3 f (t, (θ, φ))) := by
      intro f hper hdf
      refine ⟨fun t θ φ => ?_, fun t θ φ => ?_⟩
      · have h1 := hasDerivAt_pd1 hdf t θ (φ + 2 * Real.pi)
        have h2 : HasDerivAt (fun s => f (s, (θ, φ + 2 * Real.pi))) (pd e1E3 f (t, (θ, φ))) t := by
          simpa only [hper] using hasDerivAt_pd1 hdf t θ φ
        exact h1.unique h2
      · have h1 := hasDerivAt_pd2 hdf t θ (φ + 2 * Real.pi)
        have h2 : HasDerivAt (fun s => f (t, (s, φ + 2 * Real.pi))) (pd e2E3 f (t, (θ, φ))) θ := by
          simpa only [hper] using hasDerivAt_pd2 hdf t θ φ
        exact h1.unique h2
    have hg₀_per : ∀ t θ φ, g₀ (t, (θ, φ + 2 * Real.pi)) = g₀ (t, (θ, φ)) := by
      intro t θ φ; simp only [g₀, inv_r, s_norm, Vc, hmapE_per]
    have hg₁_per : ∀ t θ φ, g₁ (t, (θ, φ + 2 * Real.pi)) = g₁ (t, (θ, φ)) := by
      intro t θ φ; simp only [g₁, inv_r, s_norm, Vc, hmapE_per]
    have hg₂_per : ∀ t θ φ, g₂ (t, (θ, φ + 2 * Real.pi)) = g₂ (t, (θ, φ)) := by
      intro t θ φ; simp only [g₂, inv_r, s_norm, Vc, hmapE_per]
    have hω_pole0 : ∀ φ : ℝ, ω (0, φ) = ω (0, 0) := by
      intro φ; ext i; fin_cases i <;> simp [ω, BraidClosure.mkR3]
    have hω_polePi : ∀ φ : ℝ, ω (Real.pi, φ) = ω (Real.pi, 0) := by
      intro φ; ext i; fin_cases i <;> simp [ω, BraidClosure.mkR3]
    have hpd3_pole : ∀ (f : (ℝ × (ℝ × ℝ)) → ℝ), Differentiable ℝ f →
        (∀ t φ, f (t, (0, φ)) = f (t, (0, 0))) →
        (∀ t φ, f (t, (Real.pi, φ)) = f (t, (Real.pi, 0))) →
        (∀ t φ, pd e3E3 f (t, (0, φ)) = 0) ∧
        (∀ t φ, pd e3E3 f (t, (Real.pi, φ)) = 0) := by
      intro f hdf hp0 hpi
      refine ⟨fun t φ => ?_, fun t φ => ?_⟩
      · have h1 := hasDerivAt_pd3 hdf t 0 φ
        have h2 : HasDerivAt (fun s => f (t, (0, s))) 0 φ := by
          simpa only [hp0 t] using hasDerivAt_const φ (f (t, (0, 0)))
        exact h1.unique h2
      · have h1 := hasDerivAt_pd3 hdf t Real.pi φ
        have h2 : HasDerivAt (fun s => f (t, (Real.pi, s))) 0 φ := by
          simpa only [hpi t] using hasDerivAt_const φ (f (t, (Real.pi, 0)))
        exact h1.unique h2
    have hSm_det3s : ∀ {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : (ℝ × (ℝ × ℝ)) → ℝ},
        ContDiff ℝ (⊤ : ℕ∞) a₀ → ContDiff ℝ (⊤ : ℕ∞) a₁ → ContDiff ℝ (⊤ : ℕ∞) a₂ →
        ContDiff ℝ (⊤ : ℕ∞) b₀ → ContDiff ℝ (⊤ : ℕ∞) b₁ → ContDiff ℝ (⊤ : ℕ∞) b₂ →
        ContDiff ℝ (⊤ : ℕ∞) c₀ → ContDiff ℝ (⊤ : ℕ∞) c₁ → ContDiff ℝ (⊤ : ℕ∞) c₂ →
        ContDiff ℝ (⊤ : ℕ∞) (fun y => det3s (a₀ y) (a₁ y) (a₂ y) (b₀ y) (b₁ y) (b₂ y)
          (c₀ y) (c₁ y) (c₂ y)) := by
      intro a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ hc₀ hc₁ hc₂
      dsimp only [det3s]
      exact ((ha₀.mul ((hb₁.mul hc₂).sub (hb₂.mul hc₁))).sub
        (ha₁.mul ((hb₀.mul hc₂).sub (hb₂.mul hc₀)))).add
        (ha₂.mul ((hb₀.mul hc₁).sub (hb₁.mul hc₀)))
    have hJ_sm : ContDiff ℝ (⊤ : ℕ∞) J :=
      hSm_det3s hg₀_sm hg₁_sm hg₂_sm
        (contDiff_pd hg₀_sm) (contDiff_pd hg₁_sm) (contDiff_pd hg₂_sm)
        (contDiff_pd hg₀_sm) (contDiff_pd hg₁_sm) (contDiff_pd hg₂_sm)
    have hA_sm : ContDiff ℝ (⊤ : ℕ∞) A :=
      hSm_det3s hg₀_sm hg₁_sm hg₂_sm
        (contDiff_pd hg₀_sm) (contDiff_pd hg₁_sm) (contDiff_pd hg₂_sm)
        (contDiff_pd hg₀_sm) (contDiff_pd hg₁_sm) (contDiff_pd hg₂_sm)
    have hB_sm : ContDiff ℝ (⊤ : ℕ∞) B :=
      hSm_det3s hg₀_sm hg₁_sm hg₂_sm
        (contDiff_pd hg₀_sm) (contDiff_pd hg₁_sm) (contDiff_pd hg₂_sm)
        (contDiff_pd hg₀_sm) (contDiff_pd hg₁_sm) (contDiff_pd hg₂_sm)
    have hpd1J_cont : Continuous (pd e1E3 J) := (contDiff_pd hJ_sm).continuous
    have hpd2A_cont : Continuous (pd e2E3 A) := (contDiff_pd hA_sm).continuous
    have hpd3B_cont : Continuous (pd e3E3 B) := (contDiff_pd hB_sm).continuous
    have hB_per : ∀ t θ : ℝ, B (t, (θ, 2 * Real.pi)) = B (t, (θ, 0)) := by
      intro t θ
      obtain ⟨hp10, hp20⟩ := hg_per g₀ hg₀_per hd₀
      obtain ⟨hp11, hp21⟩ := hg_per g₁ hg₁_per hd₁
      obtain ⟨hp12, hp22⟩ := hg_per g₂ hg₂_per hd₂
      have hEq : (2 * Real.pi : ℝ) = 0 + 2 * Real.pi := by ring
      rw [hEq]
      dsimp only [B]
      rw [hg₀_per, hg₁_per, hg₂_per, hp10, hp11, hp12, hp20, hp21, hp22]
    have hA_poles : ∀ t φ : ℝ, A (t, (0, φ)) = 0 ∧ A (t, (Real.pi, φ)) = 0 := by
      intro t φ
      obtain ⟨h00, hpi0⟩ := hpd3_pole g₀ hd₀
        (fun t φ => by simp [g₀, inv_r, s_norm, Vc, mapE, hω_pole0 φ])
        (fun t φ => by simp [g₀, inv_r, s_norm, Vc, mapE, hω_polePi φ])
      obtain ⟨h01, hpi1⟩ := hpd3_pole g₁ hd₁
        (fun t φ => by simp [g₁, inv_r, s_norm, Vc, mapE, hω_pole0 φ])
        (fun t φ => by simp [g₁, inv_r, s_norm, Vc, mapE, hω_polePi φ])
      obtain ⟨h02, hpi2⟩ := hpd3_pole g₂ hd₂
        (fun t φ => by simp [g₂, inv_r, s_norm, Vc, mapE, hω_pole0 φ])
        (fun t φ => by simp [g₂, inv_r, s_norm, Vc, mapE, hω_polePi φ])
      constructor
      · dsimp only [A, det3s]; rw [h00, h01, h02]; ring
      · dsimp only [A, det3s]; rw [hpi0, hpi1, hpi2]; ring
    have hIntB : ∀ t θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), pd e3E3 B (t, (θ, φ))) = 0 := by
      intro t θ
      have hCont_φ : Continuous (fun φ : ℝ => pd e3E3 B (t, (θ, φ))) :=
        hpd3B_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun φ => B (t, (θ, φ))) (f' := fun φ => pd e3E3 B (t, (θ, φ)))
        (a := 0) (b := 2 * Real.pi)
        (fun φ _ => hasDerivAt_pd3 (hB_sm.differentiable (by simp)) t θ φ)
        (hCont_φ.intervalIntegrable _ _)
      rw [hFTC, hB_per t θ, sub_self]
    have hIntA : ∀ t φ : ℝ, (∫ θ in (0 : ℝ)..Real.pi, pd e2E3 A (t, (θ, φ))) = 0 := by
      intro t φ
      have hCont_θ : Continuous (fun θ : ℝ => pd e2E3 A (t, (θ, φ))) :=
        hpd2A_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => A (t, (θ, φ))) (f' := fun θ => pd e2E3 A (t, (θ, φ)))
        (a := 0) (b := Real.pi)
        (fun θ _ => hasDerivAt_pd2 (hA_sm.differentiable (by simp)) t θ φ)
        (hCont_θ.intervalIntegrable _ _)
      rw [hFTC, (hA_poles t φ).2, (hA_poles t φ).1, sub_self]
    have hSlice0 : ∀ t : ℝ,
        (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), pd e1E3 J (t, (θ, φ))) = 0 := by
      intro t
      have hInnerEq : ∀ θ : ℝ,
          (∫ φ in (0 : ℝ)..(2 * Real.pi), pd e1E3 J (t, (θ, φ))) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), pd e2E3 A (t, (θ, φ)) := by
        intro θ
        have hSubEq : (fun φ : ℝ => pd e1E3 J (t, (θ, φ))) =
            fun φ : ℝ => pd e2E3 A (t, (θ, φ)) - pd e3E3 B (t, (θ, φ)) := by
          ext φ; exact hCurl (t, (θ, φ))
        have hC1 : Continuous (fun φ : ℝ => pd e2E3 A (t, (θ, φ))) :=
          hpd2A_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        have hC2 : Continuous (fun φ : ℝ => pd e3E3 B (t, (θ, φ))) :=
          hpd3B_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        rw [hSubEq, intervalIntegral.integral_sub (hC1.intervalIntegrable _ _)
          (hC2.intervalIntegrable _ _), hIntB t θ, sub_zero]
      simp_rw [hInnerEq]
      have hC2D : Continuous (Function.uncurry (fun θ φ : ℝ => pd e2E3 A (t, (θ, φ)))) :=
        hpd2A_cont.comp (continuous_const.prodMk continuous_id)
      rw [swap_intervalIntegral (le_of_lt Real.two_pi_pos) hC2D]
      simp_rw [hIntA t]
      simp
    have hTriple0 :
        (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), pd e1E3 J (t, (θ, φ))) = 0 := by
      simp_rw [hSlice0]
      simp
    have hSwap1 :
        (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..Real.pi,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), pd e1E3 J (t, (θ, φ))) =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..1,
          ∫ φ in (0 : ℝ)..(2 * Real.pi), pd e1E3 J (t, (θ, φ)) := by
      refine swap_intervalIntegral (le_of_lt Real.pi_pos) ?_
      change Continuous (fun p : ℝ × ℝ =>
        ∫ φ in (0 : ℝ)..(2 * Real.pi), pd e1E3 J (p.1, (p.2, φ)))
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      exact hpd1J_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    have hSwap2 : ∀ θ : ℝ,
        (∫ t in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), pd e1E3 J (t, (θ, φ))) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, pd e1E3 J (t, (θ, φ)) := by
      intro θ
      have hC2D : Continuous (Function.uncurry (fun t φ : ℝ => pd e1E3 J (t, (θ, φ)))) :=
        hpd1J_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      exact swap_intervalIntegral (le_of_lt Real.two_pi_pos) hC2D
    have hIntT : ∀ θ φ : ℝ,
        (∫ t in (0 : ℝ)..1, pd e1E3 J (t, (θ, φ))) = J (1, (θ, φ)) - J (0, (θ, φ)) := by
      intro θ φ
      have hC_t : Continuous (fun t : ℝ => pd e1E3 J (t, (θ, φ))) :=
        hpd1J_cont.comp (continuous_id.prodMk continuous_const)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => J (t, (θ, φ))) (f' := fun t => pd e1E3 J (t, (θ, φ)))
        (a := 0) (b := 1)
        (fun t _ => hasDerivAt_pd1 (hJ_sm.differentiable (by simp)) t θ φ)
        (hC_t.intervalIntegrable _ _)
    have hJ0 : ∀ θ φ : ℝ, J (0, (θ, φ)) = Real.sin θ := by
      intro θ φ
      have hp20 : pd e2E3 g₀ (0, (θ, φ)) = Real.cos θ * Real.cos φ := by
        refine (hasDerivAt_pd2 hd₀ 0 θ φ).unique ?_
        simpa only [(hg_at0 _ φ).1] using (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
      have hp21 : pd e2E3 g₁ (0, (θ, φ)) = Real.cos θ * Real.sin φ := by
        refine (hasDerivAt_pd2 hd₁ 0 θ φ).unique ?_
        simpa only [(hg_at0 _ φ).2.1] using (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
      have hp22 : pd e2E3 g₂ (0, (θ, φ)) = -Real.sin θ := by
        refine (hasDerivAt_pd2 hd₂ 0 θ φ).unique ?_
        simpa only [(hg_at0 _ φ).2.2] using Real.hasDerivAt_cos θ
      have hp30 : pd e3E3 g₀ (0, (θ, φ)) = Real.sin θ * (-Real.sin φ) := by
        refine (hasDerivAt_pd3 hd₀ 0 θ φ).unique ?_
        simpa only [(hg_at0 θ _).1] using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
      have hp31 : pd e3E3 g₁ (0, (θ, φ)) = Real.sin θ * Real.cos φ := by
        refine (hasDerivAt_pd3 hd₁ 0 θ φ).unique ?_
        simpa only [(hg_at0 θ _).2.1] using (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
      have hp32 : pd e3E3 g₂ (0, (θ, φ)) = 0 := by
        refine (hasDerivAt_pd3 hd₂ 0 θ φ).unique ?_
        simpa only [(hg_at0 θ _).2.2] using hasDerivAt_const φ (Real.cos θ)
      dsimp only [J, det3s]
      rw [(hg_at0 θ φ).1, (hg_at0 θ φ).2.1, (hg_at0 θ φ).2.2,
        hp20, hp21, hp22, hp30, hp31, hp32]
      calc Real.sin θ * Real.cos φ * (Real.cos θ * Real.sin φ * 0 - -Real.sin θ * (Real.sin θ * Real.cos φ)) -
            Real.sin θ * Real.sin φ * (Real.cos θ * Real.cos φ * 0 - -Real.sin θ * (Real.sin θ * -Real.sin φ)) +
            Real.cos θ * (Real.cos θ * Real.cos φ * (Real.sin θ * Real.cos φ) -
              Real.cos θ * Real.sin φ * (Real.sin θ * -Real.sin φ))
          = Real.sin θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = Real.sin θ := by rw [Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]; ring
    have hJ1 : ∀ θ φ : ℝ, J (1, (θ, φ)) = -Real.sin θ := by
      intro θ φ
      have hp20 : pd e2E3 g₀ (1, (θ, φ)) = Real.cos θ * Real.cos φ := by
        refine (hasDerivAt_pd2 hd₀ 1 θ φ).unique ?_
        simpa only [(hg_at1 _ φ).1] using (Real.hasDerivAt_sin θ).mul_const (Real.cos φ)
      have hp21 : pd e2E3 g₁ (1, (θ, φ)) = Real.cos θ * Real.sin φ := by
        refine (hasDerivAt_pd2 hd₁ 1 θ φ).unique ?_
        simpa only [(hg_at1 _ φ).2.1] using (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
      have hp22 : pd e2E3 g₂ (1, (θ, φ)) = Real.sin θ := by
        refine (hasDerivAt_pd2 hd₂ 1 θ φ).unique ?_
        have hneg : HasDerivAt (fun s => -Real.cos s) (- -Real.sin θ) θ :=
          HasDerivAt.neg (Real.hasDerivAt_cos θ)
        rw [neg_neg] at hneg
        simpa only [(hg_at1 _ φ).2.2] using hneg
      have hp30 : pd e3E3 g₀ (1, (θ, φ)) = Real.sin θ * (-Real.sin φ) := by
        refine (hasDerivAt_pd3 hd₀ 1 θ φ).unique ?_
        simpa only [(hg_at1 θ _).1] using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
      have hp31 : pd e3E3 g₁ (1, (θ, φ)) = Real.sin θ * Real.cos φ := by
        refine (hasDerivAt_pd3 hd₁ 1 θ φ).unique ?_
        simpa only [(hg_at1 θ _).2.1] using (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
      have hp32 : pd e3E3 g₂ (1, (θ, φ)) = 0 := by
        refine (hasDerivAt_pd3 hd₂ 1 θ φ).unique ?_
        simpa only [(hg_at1 θ _).2.2] using hasDerivAt_const φ (-Real.cos θ)
      dsimp only [J, det3s]
      rw [(hg_at1 θ φ).1, (hg_at1 θ φ).2.1, (hg_at1 θ φ).2.2,
        hp20, hp21, hp22, hp30, hp31, hp32]
      calc Real.sin θ * Real.cos φ * (Real.cos θ * Real.sin φ * 0 - Real.sin θ * (Real.sin θ * Real.cos φ)) -
            Real.sin θ * Real.sin φ * (Real.cos θ * Real.cos φ * 0 - Real.sin θ * (Real.sin θ * -Real.sin φ)) +
            -Real.cos θ * (Real.cos θ * Real.cos φ * (Real.sin θ * Real.cos φ) -
              Real.cos θ * Real.sin φ * (Real.sin θ * -Real.sin φ))
          = -Real.sin θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = -Real.sin θ := by rw [Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]; ring
    rw [hSwap1] at hTriple0
    simp_rw [hSwap2, hIntT, hJ1, hJ0] at hTriple0
    have hDiffSin : ∀ θ : ℝ,
        (∫ _φ in (0 : ℝ)..(2 * Real.pi), (-Real.sin θ - Real.sin θ)) =
        (-4 * Real.pi) * Real.sin θ := by
      intro θ
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    simp_rw [hDiffSin] at hTriple0
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi] at hTriple0
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith

  
  have exists_pos_det_matrix_path : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), 0 < M.det →
      ∃ Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        Γ 0 = 1 ∧ Γ 1 = M ∧ Continuous Γ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (Γ t).det := by
    intro M hDet
    let MatPath : Matrix (Fin 3) (Fin 3) ℝ → Prop := fun A =>
      ∃ Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        Γ 0 = 1 ∧ Γ 1 = A ∧ Continuous Γ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (Γ t).det
    have hOne : MatPath 1 :=
      ⟨fun _ => 1, rfl, rfl, continuous_const, fun _ _ => by simp⟩
    have hMul : ∀ {A B}, MatPath A → MatPath B → MatPath (A * B) := by
      rintro A B ⟨Γ₁, h0₁, h1₁, hc₁, hd₁⟩ ⟨Γ₂, h0₂, h1₂, hc₂, hd₂⟩
      refine ⟨fun t => Γ₁ t * Γ₂ t, by simp [h0₁, h0₂], by simp [h1₁, h1₂],
        hc₁.mul hc₂, fun t ht => ?_⟩
      rw [Matrix.det_mul]
      exact mul_pos (hd₁ t ht) (hd₂ t ht)
    have hListProd : ∀ L : List (Matrix (Fin 3) (Fin 3) ℝ),
        (∀ A ∈ L, MatPath A) → MatPath L.prod := by
      intro L hL
      induction L with
      | nil => simpa using hOne
      | cons A As ih =>
          rw [List.prod_cons]
          exact hMul (hL A List.mem_cons_self)
            (ih fun B hB => hL B (List.mem_cons_of_mem A hB))
    have hTransv : ∀ τ : Matrix.TransvectionStruct (Fin 3) ℝ, MatPath τ.toMatrix := by
      rintro ⟨i, j, hij, c⟩
      refine ⟨fun t => Matrix.transvection i j (t * c), ?_, ?_, ?_, ?_⟩
      · simp [Matrix.transvection_zero]
      · simp [Matrix.TransvectionStruct.toMatrix_mk]
      · refine continuous_pi fun r => continuous_pi fun s => ?_
        simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
        split_ifs
        · exact continuous_const.add (continuous_id.mul continuous_const)
        · exact continuous_const.add continuous_const
      · intro t _
        rw [Matrix.det_transvection_of_ne i j hij]
        exact zero_lt_one
    have hPosDiag : ∀ d : Fin 3 → ℝ, (∀ i, 0 < d i) → MatPath (Matrix.diagonal d) := by
      intro d hd
      refine ⟨fun t => Matrix.diagonal (fun i => (1 - t) + t * d i), ?_, ?_, ?_, ?_⟩
      · ext i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      · ext i j
        by_cases hij : i = j <;> simp [hij]
      · refine continuous_pi fun i => continuous_pi fun j => ?_
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          exact (continuous_const.sub continuous_id).add (continuous_id.mul continuous_const)
        · simp only [Matrix.diagonal_apply_ne _ hij]
          exact continuous_const
      · intro t ⟨ht0, _⟩
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        have hpos : ∀ i : Fin 3, 0 < (1 - t) + t * d i := by
          intro i
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · norm_num
          · have : 0 < t * d i := mul_pos ht_pos (hd i)
            linarith
        exact mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
    have hRot01 : MatPath (Matrix.diagonal ![-1, -1, 1]) := by
      let Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
        !![Real.cos (t * Real.pi), -Real.sin (t * Real.pi), 0;
           Real.sin (t * Real.pi), Real.cos (t * Real.pi), 0;
           0, 0, 1]
      refine ⟨Γ, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
      · refine continuous_pi fun i => continuous_pi fun j => ?_
        fin_cases i <;> fin_cases j <;> dsimp [Γ]
        · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
        · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg
        · exact continuous_const
        · exact Real.continuous_sin.comp (continuous_id.mul continuous_const)
        · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
      · intro t _
        have hdet : (Γ t).det = 1 := by
          rw [Matrix.det_fin_three]; simp [Γ]
          simpa [sq] using Real.cos_sq_add_sin_sq (t * Real.pi)
        rw [hdet]
        exact zero_lt_one
    have hRot02 : MatPath (Matrix.diagonal ![-1, 1, -1]) := by
      let Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
        !![Real.cos (t * Real.pi), 0, -Real.sin (t * Real.pi);
           0, 1, 0;
           Real.sin (t * Real.pi), 0, Real.cos (t * Real.pi)]
      refine ⟨Γ, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
      · refine continuous_pi fun i => continuous_pi fun j => ?_
        fin_cases i <;> fin_cases j <;> dsimp [Γ]
        · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
        · exact continuous_const
        · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact Real.continuous_sin.comp (continuous_id.mul continuous_const)
        · exact continuous_const
        · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
      · intro t _
        have hdet : (Γ t).det = 1 := by
          rw [Matrix.det_fin_three]; simp [Γ]
          simpa [sq] using Real.cos_sq_add_sin_sq (t * Real.pi)
        rw [hdet]
        exact zero_lt_one
    have hRot12 : MatPath (Matrix.diagonal ![1, -1, -1]) := by
      let Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
        !![1, 0, 0;
           0, Real.cos (t * Real.pi), -Real.sin (t * Real.pi);
           0, Real.sin (t * Real.pi), Real.cos (t * Real.pi)]
      refine ⟨Γ, ?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Γ]
      · refine continuous_pi fun i => continuous_pi fun j => ?_
        fin_cases i <;> fin_cases j <;> dsimp [Γ]
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
        · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg
        · exact continuous_const
        · exact Real.continuous_sin.comp (continuous_id.mul continuous_const)
        · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
      · intro t _
        have hdet : (Γ t).det = 1 := by
          rw [Matrix.det_fin_three]; simp [Γ]
          simpa [sq] using Real.cos_sq_add_sin_sq (t * Real.pi)
        rw [hdet]
        exact zero_lt_one
    obtain ⟨L, L', D, hFact⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
    have hDetProd1 : ∀ L₀ : List (Matrix.TransvectionStruct (Fin 3) ℝ),
        (L₀.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := by
      intro L₀
      induction L₀ with
      | nil => simp
      | cons τ τs ih =>
          rw [List.map_cons, List.prod_cons, Matrix.det_mul, Matrix.TransvectionStruct.det, ih, mul_one]
    have hD_prod_pos : 0 < D 0 * D 1 * D 2 := by
      have hM_det : M.det = D 0 * D 1 * D 2 := by
        rw [hFact, Matrix.det_mul, Matrix.det_mul, hDetProd1, hDetProd1,
          Matrix.det_diagonal, Fin.prod_univ_three]
        ring
      linarith
    have hD_ne : ∀ i : Fin 3, D i ≠ 0 := by
      intro i
      fin_cases i <;> intro h0 <;> (dsimp at h0; rw [h0] at hD_prod_pos; norm_num at hD_prod_pos)
    have hAbs_pos : ∀ i : Fin 3, 0 < |D i| := fun i => abs_pos.mpr (hD_ne i)
    have hDiagD : MatPath (Matrix.diagonal D) := by
      rcases lt_or_gt_of_ne (hD_ne 0) with h0n | h0p <;>
      rcases lt_or_gt_of_ne (hD_ne 1) with h1n | h1p <;>
      rcases lt_or_gt_of_ne (hD_ne 2) with h2n | h2p
      · exfalso; linarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h0n h1n) h2n]
      · have hEq : Matrix.diagonal D = Matrix.diagonal ![-1, -1, 1] * Matrix.diagonal (fun i => |D i|) := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [abs_of_neg h0n, abs_of_neg h1n, abs_of_pos h2p]
        rw [hEq]; exact hMul hRot01 (hPosDiag _ hAbs_pos)
      · have hEq : Matrix.diagonal D = Matrix.diagonal ![-1, 1, -1] * Matrix.diagonal (fun i => |D i|) := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [abs_of_neg h0n, abs_of_pos h1p, abs_of_neg h2n]
        rw [hEq]; exact hMul hRot02 (hPosDiag _ hAbs_pos)
      · exfalso; linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h0n h1p) h2p]
      · have hEq : Matrix.diagonal D = Matrix.diagonal ![1, -1, -1] * Matrix.diagonal (fun i => |D i|) := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [abs_of_pos h0p, abs_of_neg h1n, abs_of_neg h2n]
        rw [hEq]; exact hMul hRot12 (hPosDiag _ hAbs_pos)
      · exfalso; linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0p h1n) h2p]
      · exfalso; linarith [mul_neg_of_pos_of_neg (mul_pos h0p h1p) h2n]
      · have hEq : Matrix.diagonal D = Matrix.diagonal (fun i => |D i|) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [abs_of_pos h0p, abs_of_pos h1p, abs_of_pos h2p]
        rw [hEq]; exact hPosDiag _ hAbs_pos
    change MatPath M
    rw [hFact]
    exact hMul (hMul
      (hListProd _ fun A hA => by
        rcases List.mem_map.mp hA with ⟨τ, _, rfl⟩; exact hTransv τ)
      hDiagD)
      (hListProd _ fun A hA => by
        rcases List.mem_map.mp hA with ⟨τ, _, rfl⟩; exact hTransv τ)

  
  have hDet₀ : 0 < LinearMap.det A₀.linear := by
    by_contra hNotPos
    have hDetNonpos : LinearMap.det A₀.linear ≤ 0 := not_lt.mp hNotPos
    have hx₀_mem : x₀ ∈ Metric.closedBall x₀ r₀ := Metric.mem_closedBall_self (le_of_lt hr₀)
    have hKerBot : LinearMap.ker A₀.linear = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let c : ℝ := r₀ / (2 * ‖v‖)
      have hc_pos : 0 < c := div_pos hr₀ (mul_pos zero_lt_two hnorm_pos)
      let y : R3 := (c • v) +ᵥ x₀
      have hy_mem : y ∈ Metric.closedBall x₀ r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        change ‖((c • v) + x₀) - x₀‖ ≤ r₀
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
        have hhalf : c * ‖v‖ = r₀ / 2 := by
          dsimp [c]; field_simp [ne_of_gt hnorm_pos]
        linarith
      have hEy : E (1, y) = E (1, x₀) := by
        rw [hE1_A₀ y hy_mem, hE1_A₀ x₀ hx₀_mem]
        change A₀ ((c • v) +ᵥ x₀) = A₀ x₀
        rw [AffineMap.map_vadd, LinearMap.map_smul, LinearMap.mem_ker.mp hv, smul_zero, zero_vadd]
      have hy_eq : y = x₀ := hInjE 1 ⟨zero_le_one, le_rfl⟩ hy_mem hx₀_mem hEy
      have hcv0 : c • v = 0 := by simpa [y] using sub_eq_zero.mpr hy_eq
      rcases smul_eq_zero.mp hcv0 with hc0 | hv0'
      · linarith
      · exact hv0 hv0'
    have hDetNe : LinearMap.det A₀.linear ≠ 0 := by
      have hUnit : IsUnit A₀.linear := A₀.linear.isUnit_iff_ker_eq_bot.mpr hKerBot
      exact IsUnit.ne_zero ((LinearMap.isUnit_iff_isUnit_det _).mp hUnit)
    have hDetNeg : LinearMap.det A₀.linear < 0 := lt_of_le_of_ne hDetNonpos hDetNe
    let Rz : R3 →ₗ[ℝ] R3 := {
      toFun := reflectZ
      map_add' := fun p q => by
        ext i; simp only [reflectZ, PiLp.add_apply, WithLp.ofLp_toLp]; split_ifs <;> ring
      map_smul' := fun r p => by
        ext i
        simp only [reflectZ, PiLp.smul_apply, WithLp.ofLp_toLp, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring
    }
    have hRz_inv : ∀ u : R3, Rz (Rz u) = u := by
      intro u; ext i
      simp only [Rz, reflectZ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      split_ifs <;> ring
    have hRz_norm : ∀ u : R3, ‖Rz u‖ = ‖u‖ := by
      intro u
      have hsq : ‖Rz u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Rz, reflectZ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Real.norm_eq_abs]
        split_ifs <;> simp
      nlinarith [norm_nonneg (Rz u), norm_nonneg u]
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have hDetRz : LinearMap.det Rz = -1 := by
      rw [← LinearMap.det_toMatrix b.toBasis]
      have hMat : LinearMap.toMatrix b.toBasis b.toBasis Rz = Matrix.diagonal ![1, 1, -1] := by
        ext i j
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply]
        simp only [Rz, reflectZ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          Matrix.diagonal_apply]
        fin_cases i <;> fin_cases j <;> simp
      rw [hMat, Matrix.det_diagonal, Fin.prod_univ_three]
      norm_num
    let L_pos : R3 →ₗ[ℝ] R3 := A₀.linear.comp Rz
    have hExistsGlin : ∃ G_lin : ℝ → (R3 →ₗ[ℝ] R3),
        G_lin 0 = LinearMap.id ∧
        G_lin 1 = L_pos ∧
        Continuous (fun p : ℝ × R3 => G_lin p.1 (Rz p.2)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (G_lin t)) := by
      let M_pos : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b.toBasis b.toBasis L_pos
      have hDetMpos : 0 < M_pos.det := by
        dsimp [M_pos, L_pos]
        rw [LinearMap.det_toMatrix, LinearMap.det_comp, hDetRz]
        linarith
      obtain ⟨Γ, hΓ0, hΓ1, hΓ_cont, hΓ_det⟩ := exists_pos_det_matrix_path M_pos hDetMpos
      let G_lin : ℝ → (R3 →ₗ[ℝ] R3) := fun t => Matrix.toLin b.toBasis b.toBasis (Γ t)
      have hGlin0 : G_lin 0 = LinearMap.id := by
        dsimp [G_lin]; rw [hΓ0]; exact Matrix.toLin_one b.toBasis
      have hGlin1 : G_lin 1 = L_pos := by
        dsimp [G_lin]; rw [hΓ1]; exact Matrix.toLin_toMatrix b.toBasis b.toBasis L_pos
      have hGlin_inj : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (G_lin t) := by
        intro t ht
        have hdet_pos : 0 < LinearMap.det (G_lin t) := by
          dsimp [G_lin]; rw [LinearMap.det_toLin]; exact hΓ_det t ht
        have hUnit : IsUnit (G_lin t) :=
          (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos))
        exact LinearMap.ker_eq_bot.mp ((G_lin t).isUnit_iff_ker_eq_bot.mp hUnit)
      have hGlin_eq : ∀ (t : ℝ) (w : R3),
          G_lin t w = ∑ j : Fin 3, (w j) • ∑ i : Fin 3, (Γ t i j) • b i := by
        intro t w
        have hw : ∀ v : R3, v = ∑ k : Fin 3, (v k) • b k := by
          intro v; ext k; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
        conv_lhs => rw [hw w]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul]
        congr 1
        rw [hw (G_lin t (b j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have htm : LinearMap.toMatrix b.toBasis b.toBasis (G_lin t) = Γ t :=
          LinearMap.toMatrix_toLin b.toBasis b.toBasis (Γ t)
        have hap := congrArg (fun M => M i j) htm
        have hentry : (G_lin t (b j)) i = Γ t i j := by
          dsimp only [b] at hap ⊢
          simpa [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
            EuclideanSpace.basisFun_apply] using hap
        rw [hentry]
      have hCont_Glin : Continuous (fun p : ℝ × R3 => G_lin p.1 (Rz p.2)) := by
        have hContRz : Continuous Rz := Rz.continuous_of_finiteDimensional
        have hEqFun : (fun p : ℝ × R3 => G_lin p.1 (Rz p.2)) =
            fun p : ℝ × R3 => ∑ j : Fin 3, ((Rz p.2) j) • ∑ i : Fin 3, (Γ p.1 i j) • b i := by
          ext p; rw [hGlin_eq]
        rw [hEqFun]
        refine continuous_finsetSum _ fun j _ => ?_
        have hCoord : Continuous (fun p : ℝ × R3 => (Rz p.2) j) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp (hContRz.comp continuous_snd)
        refine hCoord.smul (continuous_finsetSum _ fun i _ => ?_)
        have hEntry : Continuous (fun p : ℝ × R3 => Γ p.1 i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp (hΓ_cont.comp continuous_fst))
        exact hEntry.smul continuous_const
      exact ⟨G_lin, hGlin0, hGlin1, hCont_Glin, hGlin_inj⟩
    obtain ⟨G_lin, hGlin0, hGlin1, hCont_Glin, hGlin_inj⟩ := hExistsGlin
    let W₁ : ℝ × R3 → R3 := fun p =>
      r₀⁻¹ • (E (2 * p.1, x₀ + r₀ • p.2) - E (2 * p.1, x₀))
    let W₂ : ℝ × R3 → R3 := fun p =>
      G_lin (2 - 2 * p.1) (Rz p.2)
    let W : ℝ × R3 → R3 := fun p => if p.1 ≤ 1 / 2 then W₁ p else W₂ p
    let K : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : R3) 1
    let K₁ : Set (ℝ × R3) := K ∩ {p | p.1 ≤ 1 / 2}
    let K₂ : Set (ℝ × R3) := K ∩ {p | 1 / 2 ≤ p.1}
    have hContW₁ : Continuous W₁ := by
      have hsmul : Continuous (fun p : ℝ × R3 => r₀ • p.2) :=
        (continuous_const : Continuous fun _ : ℝ × R3 => r₀).smul continuous_snd
      have h1 : Continuous (fun p : ℝ × R3 => (2 * p.1, x₀ + r₀ • p.2)) :=
        (continuous_const.mul continuous_fst).prodMk (continuous_const.add hsmul)
      have h2 : Continuous (fun p : ℝ × R3 => (2 * p.1, x₀)) :=
        (continuous_const.mul continuous_fst).prodMk continuous_const
      exact (continuous_const : Continuous fun _ : ℝ × R3 => r₀⁻¹).smul
        ((hContE.comp h1).sub (hContE.comp h2))
    have hContW₂ : Continuous W₂ :=
      hCont_Glin.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd)
    have hEqK₁ : Set.EqOn W W₁ K₁ := fun _ hp => ite_eq_left_iff.mpr fun h => absurd hp.2 h
    have hEqK₂ : Set.EqOn W W₂ K₂ := by
      rintro ⟨t, u⟩ ⟨⟨_, hu⟩, ht_ge⟩
      dsimp only [W]
      split_ifs with ht_le
      · have ht_half : t = 1 / 2 := le_antisymm ht_le ht_ge
        subst ht_half
        have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
        have hxu_mem : x₀ + r₀ • u ∈ Metric.closedBall x₀ r₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hr₀), hu_norm, mul_one]
        dsimp only [W₁, W₂]
        norm_num
        rw [hE1_A₀ _ hxu_mem, hE1_A₀ _ hx₀_mem, hGlin1]
        have hAffEq : A₀ (x₀ + r₀ • u) - A₀ x₀ = r₀ • A₀.linear u := by
          have hmap : A₀ ((r₀ • u) +ᵥ x₀) = (r₀ • A₀.linear u) +ᵥ A₀ x₀ := by
            rw [AffineMap.map_vadd, LinearMap.map_smul]
          rw [vadd_eq_add, vadd_eq_add, add_comm (r₀ • u) x₀] at hmap
          rw [hmap, add_sub_cancel_right]
        rw [hAffEq, smul_smul, inv_mul_cancel₀ (ne_of_gt hr₀), one_smul]
        change A₀.linear u = A₀.linear (Rz (Rz u))
        rw [hRz_inv]
      · rfl
    have hClosedK : IsClosed K := isClosed_Icc.prod Metric.isClosed_sphere
    have hClosedK₁ : IsClosed K₁ := hClosedK.inter (isClosed_le continuous_fst continuous_const)
    have hClosedK₂ : IsClosed K₂ := hClosedK.inter (isClosed_le continuous_const continuous_fst)
    have hK_union : K = K₁ ∪ K₂ := by
      ext p
      simp only [K₁, K₂, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hp
        rcases le_total p.1 (1 / 2) with h1 | h2
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h2⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hContW : ContinuousOn W K := by
      rw [hK_union]
      exact (hContW₁.continuousOn.congr hEqK₁).union_of_isClosed
        (hContW₂.continuousOn.congr hEqK₂) hClosedK₁ hClosedK₂
    have hW_ne : ∀ p ∈ K, W p ≠ 0 := by
      rintro ⟨t, u⟩ ⟨⟨ht0, ht1⟩, hu⟩
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
      dsimp only [W]
      split_ifs with ht_le
      · dsimp only [W₁]
        intro hZero
        rcases smul_eq_zero.mp hZero with hr_inv | hSub
        · exact inv_ne_zero (ne_of_gt hr₀) hr_inv
        · have hxu_mem : x₀ + r₀ • u ∈ Metric.closedBall x₀ r₀ := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hr₀), hu_norm, mul_one]
          have hEqE : E (2 * t, x₀ + r₀ • u) = E (2 * t, x₀) := sub_eq_zero.mp hSub
          have hEqPt : x₀ + r₀ • u = x₀ :=
            hInjE (2 * t) ⟨by linarith, by linarith⟩ hxu_mem hx₀_mem hEqE
          have hr_u : r₀ • u = 0 := by simpa using congrArg (fun z => z - x₀) hEqPt
          rcases smul_eq_zero.mp hr_u with hr0 | hu0
          · linarith
          · exact hu_ne hu0
      · dsimp only [W₂]
        intro hZero
        have ht_in : 2 - 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hRz0 : Rz u = 0 := hGlin_inj (2 - 2 * t) ht_in (hZero.trans (map_zero _).symm)
        have : ‖Rz u‖ = 0 := by rw [hRz0, norm_zero]
        rw [hRz_norm, hu_norm] at this
        norm_num at this
    let H_sph : ℝ × R3 → R3 := fun p => ‖W p‖⁻¹ • W p
    have hContHsph : ContinuousOn H_sph K := by
      have hInv : ContinuousOn (fun p : ℝ × R3 => ‖W p‖⁻¹) K :=
        ContinuousOn.inv₀ (continuous_norm.comp_continuousOn hContW)
          (fun p hp => norm_ne_zero_iff.mpr (hW_ne p hp))
      exact hInv.smul hContW
    have hSphereH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Metric.sphere (0 : R3) 1,
        H_sph (t, u) ∈ Metric.sphere (0 : R3) 1 := by
      intro t ht u hu
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [H_sph]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hW_ne (t, u) ⟨ht, hu⟩))]
    have hH0 : ∀ u ∈ Metric.sphere (0 : R3) 1, H_sph (0, u) = u := by
      intro u hu
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have hxu_mem : x₀ + r₀ • u ∈ Metric.closedBall x₀ r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hr₀), hu_norm, mul_one]
      have hW0 : W (0, u) = u := by
        dsimp only [W, W₁]
        rw [ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h)]
        norm_num
        rw [hE0 _ hxu_mem, hE0 _ hx₀_mem, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ (ne_of_gt hr₀), one_smul]
      dsimp only [H_sph]
      rw [hW0, hu_norm, inv_one, one_smul]
    have hH1 : ∀ u ∈ Metric.sphere (0 : R3) 1, H_sph (1, u) = reflectZ u := by
      intro u hu
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have hW1 : W (1, u) = reflectZ u := by
        dsimp only [W, W₂]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num))]
        norm_num
        rw [hGlin0]
        rfl
      have hRefl_norm : ‖reflectZ u‖ = 1 := by
        change ‖Rz u‖ = 1
        rw [hRz_norm, hu_norm]
      dsimp only [H_sph]
      rw [hW1, hRefl_norm, inv_one, one_smul]
    exact sphere_no_homotopy_id_to_reflectZ H_sph hContHsph hSphereH hH0 hH1

  
  have eq_linear_of_eqOn_open : ∀ {U : Set R3}, IsOpen U → ∀ {x : R3}, x ∈ U →
      ∀ {A₁ A₂ : R3 →ᵃ[ℝ] R3}, Set.EqOn A₁ A₂ U → A₁.linear = A₂.linear := by
    intro U hOpen x hx A₁ A₂ hEq
    ext v : 1
    obtain ⟨r, hr, hBallU⟩ := Metric.isOpen_iff.mp hOpen x hx
    have hden : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
    let η : ℝ := r / (2 * (‖v‖ + 1))
    have hη : 0 < η := div_pos hr hden
    have hy_mem : (η • v) +ᵥ x ∈ U := by
      apply hBallU
      rw [Metric.mem_ball, dist_eq_norm, vadd_eq_add, add_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (le_of_lt hη)]
      dsimp [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [norm_nonneg v]
    have h1 : A₁ ((η • v) +ᵥ x) = A₂ ((η • v) +ᵥ x) := hEq hy_mem
    have h0 : A₁ x = A₂ x := hEq hx
    rw [AffineMap.map_vadd, AffineMap.map_vadd, LinearMap.map_smul, LinearMap.map_smul,
      h0, vadd_eq_add, vadd_eq_add, add_right_cancel_iff] at h1
    exact smul_right_injective R3 (ne_of_gt hη) h1

  have half_ball_wall_crossing : ∀ {z₀ : R3} {ρ : ℝ}, 0 < ρ → ∀ {ν : R3}, ν ≠ 0 →
      Set.InjOn F (Metric.ball z₀ ρ) →
      ∀ {A_neg A_pos : R3 →ᵃ[ℝ] R3},
      Set.EqOn F A_neg {x : R3 | x ∈ Metric.ball z₀ ρ ∧ inner ℝ ν (x - z₀) ≤ 0} →
      Set.EqOn F A_pos {x : R3 | x ∈ Metric.ball z₀ ρ ∧ 0 ≤ inner ℝ ν (x - z₀)} →
      0 < LinearMap.det A_neg.linear →
      0 < LinearMap.det A_pos.linear := by
    intro z₀ ρ hρ ν hν hInjB A_neg A_pos hEqNeg hEqPos hDetNeg
    have hUnit : IsUnit A_neg.linear :=
      (LinearMap.isUnit_iff_isUnit_det A_neg.linear).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hDetNeg))
    have hInjLin : Function.Injective A_neg.linear :=
      LinearMap.ker_eq_bot.mp (A_neg.linear.isUnit_iff_ker_eq_bot.mp hUnit)
    let L_neg : R3 ≃ₗ[ℝ] R3 :=
      LinearEquiv.ofBijective A_neg.linear ⟨hInjLin, LinearMap.injective_iff_surjective.mp hInjLin⟩
    let M : R3 →ₗ[ℝ] R3 := L_neg.symm.toLinearMap.comp A_pos.linear
    have hComp : A_neg.linear.comp M = A_pos.linear := by
      ext u : 1
      exact L_neg.apply_symm_apply (A_pos.linear u)
    have hz₀_ball : z₀ ∈ Metric.ball z₀ ρ := Metric.mem_ball_self hρ
    have hz₀_eq : A_neg z₀ = A_pos z₀ :=
      (hEqNeg ⟨hz₀_ball, by simp⟩).symm.trans (hEqPos ⟨hz₀_ball, by simp⟩)
    have hM_perp : ∀ w : R3, inner ℝ ν w = 0 → M w = w := by
      intro w hw
      have hden : 0 < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
      let η : ℝ := ρ / (2 * (‖w‖ + 1))
      have hη : 0 < η := div_pos hρ hden
      let x : R3 := (η • w) +ᵥ z₀
      have hx_ball : x ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖((η • w) + z₀) - z₀‖ < ρ
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hη)]
        dsimp [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [norm_nonneg w]
      have hx_orth : inner ℝ ν (x - z₀) = 0 := by
        change inner ℝ ν (((η • w) + z₀) - z₀) = 0
        rw [add_sub_cancel_right, inner_smul_right, hw, mul_zero]
      have hEqx : A_neg ((η • w) +ᵥ z₀) = A_pos ((η • w) +ᵥ z₀) :=
        (hEqNeg ⟨hx_ball, le_of_eq hx_orth⟩).symm.trans (hEqPos ⟨hx_ball, le_of_eq hx_orth.symm⟩)
      rw [AffineMap.map_vadd, AffineMap.map_vadd, LinearMap.map_smul, LinearMap.map_smul,
        hz₀_eq, vadd_eq_add, vadd_eq_add, add_right_cancel_iff] at hEqx
      have hLinEq : A_neg.linear w = A_pos.linear w :=
        smul_right_injective R3 (ne_of_gt hη) hEqx
      change L_neg.symm (A_pos.linear w) = w
      rw [← hLinEq]
      exact L_neg.symm_apply_apply w
    have hν_sq : 0 < ‖ν‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hν)
    let α : ℝ := inner ℝ ν (M ν) / ‖ν‖ ^ 2
    have hα_mul : α * ‖ν‖ ^ 2 = inner ℝ ν (M ν) := div_mul_cancel₀ _ (ne_of_gt hν_sq)
    have hα_pos : 0 < α := by
      by_contra hα_not_pos
      have hα_le : α ≤ 0 := not_lt.mp hα_not_pos
      have hden : 0 < 2 * (‖ν‖ + ‖M ν‖ + 1) := by linarith [norm_nonneg ν, norm_nonneg (M ν)]
      let η : ℝ := ρ / (2 * (‖ν‖ + ‖M ν‖ + 1))
      have hη : 0 < η := div_pos hρ hden
      let x_pos : R3 := (η • ν) +ᵥ z₀
      let x_neg : R3 := (η • M ν) +ᵥ z₀
      have hx_pos_ball : x_pos ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖((η • ν) + z₀) - z₀‖ < ρ
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hη)]
        dsimp [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [norm_nonneg ν, norm_nonneg (M ν)]
      have hx_neg_ball : x_neg ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖((η • M ν) + z₀) - z₀‖ < ρ
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt hη)]
        dsimp [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith [norm_nonneg ν, norm_nonneg (M ν)]
      have hx_pos_side : 0 ≤ inner ℝ ν (x_pos - z₀) := by
        change 0 ≤ inner ℝ ν (((η • ν) + z₀) - z₀)
        rw [add_sub_cancel_right, inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_nonneg (le_of_lt hη) (le_of_lt hν_sq)
      have hx_neg_side : inner ℝ ν (x_neg - z₀) ≤ 0 := by
        change inner ℝ ν (((η • M ν) + z₀) - z₀) ≤ 0
        rw [add_sub_cancel_right, inner_smul_right, ← hα_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hη)
          (mul_nonpos_of_nonpos_of_nonneg hα_le (le_of_lt hν_sq))
      have hFx : F x_neg = F x_pos := by
        rw [hEqNeg ⟨hx_neg_ball, hx_neg_side⟩, hEqPos ⟨hx_pos_ball, hx_pos_side⟩]
        change A_neg ((η • M ν) +ᵥ z₀) = A_pos ((η • ν) +ᵥ z₀)
        rw [AffineMap.map_vadd, AffineMap.map_vadd, LinearMap.map_smul, LinearMap.map_smul, hz₀_eq]
        have hAM : A_neg.linear (M ν) = A_pos.linear ν := by
          simpa using LinearMap.congr_fun hComp ν
        rw [hAM]
      have hx_eq : x_neg = x_pos := hInjB hx_neg_ball hx_pos_ball hFx
      have hsmul_eq : η • M ν = η • ν := by
        have : (η • M ν) + z₀ = (η • ν) + z₀ := hx_eq
        exact add_right_cancel this
      have hMν_eq : M ν = ν := smul_right_injective R3 (ne_of_gt hη) hsmul_eq
      have hα_one : α = 1 := by
        dsimp [α]
        rw [hMν_eq, real_inner_self_eq_norm_sq, div_self (ne_of_gt hν_sq)]
      linarith
    have hM_inner : ∀ u : R3, inner ℝ ν (M u) = α * inner ℝ ν u := by
      intro u
      let s : ℝ := inner ℝ ν u / ‖ν‖ ^ 2
      have hs_mul : s * ‖ν‖ ^ 2 = inner ℝ ν u := div_mul_cancel₀ _ (ne_of_gt hν_sq)
      let w : R3 := u - s • ν
      have hw_orth : inner ℝ ν w = 0 := by
        dsimp [w]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hs_mul, sub_self]
      have hMw : M w = w := hM_perp w hw_orth
      have hMu : M u = w + s • M ν := by
        have : M u - s • M ν = w := by simpa [w, map_sub, LinearMap.map_smul] using hMw
        exact eq_add_of_sub_eq this
      rw [hMu, inner_add_right, inner_smul_right, hw_orth, zero_add, ← hα_mul]
      calc s * (α * ‖ν‖ ^ 2) = α * (s * ‖ν‖ ^ 2) := by ring
        _ = α * inner ℝ ν u := by rw [hs_mul]
    let M_clm : ℝ → (R3 →L[ℝ] R3) := fun τ =>
      (1 - τ) • ContinuousLinearMap.id ℝ R3 + τ • M.toContinuousLinearMap
    have hDet_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ContinuousLinearMap.det (M_clm τ) ≠ 0 := by
      intro τ ⟨hτ0, _⟩
      let Lτ : R3 →ₗ[ℝ] R3 := (1 - τ) • LinearMap.id + τ • M
      have hDetEq : ContinuousLinearMap.det (M_clm τ) = LinearMap.det Lτ := by
        change LinearMap.det (M_clm τ).toLinearMap = LinearMap.det Lτ
        congr 1
      rw [hDetEq]
      have hKer : LinearMap.ker Lτ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro u hu
        have hu0 : (1 - τ) • u + τ • M u = 0 := LinearMap.mem_ker.mp hu
        have hIn0 : inner ℝ ν ((1 - τ) • u + τ • M u) = 0 := by rw [hu0, inner_zero_right]
        rw [inner_add_right, inner_smul_right, inner_smul_right, hM_inner] at hIn0
        have hProd0 : ((1 - τ) + τ * α) * inner ℝ ν u = 0 := by linarith
        have hCoeff : 0 < (1 - τ) + τ * α := by
          rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
          · norm_num
          · have : 0 < τ * α := mul_pos hτ_pos hα_pos
            linarith
        have hInu : inner ℝ ν u = 0 := (mul_eq_zero.mp hProd0).resolve_left (ne_of_gt hCoeff)
        have hMu : M u = u := hM_perp u hInu
        rw [hMu, ← add_smul, sub_add_cancel, one_smul] at hu0
        exact hu0
      exact IsUnit.ne_zero ((LinearMap.isUnit_iff_isUnit_det Lτ).mp
        (Lτ.isUnit_iff_ker_eq_bot.mpr hKer))
    let f : ℝ → ℝ := fun τ => ContinuousLinearMap.det (M_clm τ)
    have hf_cont : Continuous f :=
      ContinuousLinearMap.continuous_det.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hf0 : f 0 = 1 := by
      have h0 : M_clm 0 = (LinearMap.id : R3 →ₗ[ℝ] R3).toContinuousLinearMap := by
        ext u; simp [M_clm]
      dsimp [f]
      rw [h0, LinearMap.det_toContinuousLinearMap]
      exact LinearMap.det_id
    have hf1_eq : f 1 = LinearMap.det M := by
      have h1 : M_clm 1 = M.toContinuousLinearMap := by ext u; simp [M_clm]
      dsimp [f]
      rw [h1]
      exact LinearMap.det_toContinuousLinearMap M
    have hDetM_pos : 0 < LinearMap.det M := by
      rw [← hf1_eq]
      by_contra hf1_not_pos
      have hf1_le : f 1 ≤ 0 := not_lt.mp hf1_not_pos
      have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1_le, by linarith⟩
      obtain ⟨τ, hτ_mem, hτ_zero⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn h0_mem
      exact hDet_ne τ hτ_mem hτ_zero
    rw [← hComp, LinearMap.det_comp]
    exact mul_pos hDetNeg hDetM_pos

  have exists_avoid_planes : ∀ {U : Set R3}, IsOpen U → U.Nonempty →
      ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      ∃ x ∈ U, ∀ p ∈ L, inner ℝ p.1 x ≠ p.2 := by
    intro U hOpen hNe L
    induction L with
    | nil =>
        intro _
        obtain ⟨x, hx⟩ := hNe
        exact ⟨x, hx, fun _ hp => absurd hp List.not_mem_nil⟩
    | cons p L' ih =>
        intro hL
        have hp_ne : p.1 ≠ 0 := hL p List.mem_cons_self
        have hL' : ∀ q ∈ L', q.1 ≠ 0 := fun q hq => hL q (List.mem_cons_of_mem p hq)
        obtain ⟨x', hx'U, hx'L⟩ := ih hL'
        let U' : Set R3 := U ∩ {x : R3 | ∀ q ∈ L', inner ℝ q.1 x ≠ q.2}
        have hOpen_avoid : ∀ L₀ : List (R3 × ℝ),
            IsOpen {x : R3 | ∀ q ∈ L₀, inner ℝ q.1 x ≠ q.2} := by
          intro L₀
          induction L₀ with
          | nil => convert isOpen_univ; ext x; simp
          | cons p' qs ih_open =>
              have hEq : {x : R3 | ∀ q ∈ p' :: qs, inner ℝ q.1 x ≠ q.2} =
                  {x : R3 | inner ℝ p'.1 x ≠ p'.2} ∩ {x : R3 | ∀ q ∈ qs, inner ℝ q.1 x ≠ q.2} := by
                ext x; simp [List.mem_cons]
              rw [hEq]
              exact (isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const).inter
                ih_open
        have hOpenU' : IsOpen U' := hOpen.inter (hOpen_avoid L')
        obtain ⟨ε, hε, hBallU⟩ := Metric.isOpen_iff.mp hOpenU' x' ⟨hx'U, hx'L⟩
        by_cases hpx : inner ℝ p.1 x' = p.2
        · have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
          let c : ℝ := ε / (2 * ‖p.1‖)
          have hc : 0 < c := div_pos hε (mul_pos zero_lt_two hnorm_pos)
          let x'' : R3 := x' + c • p.1
          have hx''_ball : x'' ∈ Metric.ball x' ε := by
            rw [Metric.mem_ball, dist_eq_norm]
            change ‖(x' + c • p.1) - x'‖ < ε
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hc)]
            have : c * ‖p.1‖ = ε / 2 := by dsimp [c]; field_simp [ne_of_gt hnorm_pos]
            linarith
          obtain ⟨hx''U, hx''L⟩ := hBallU hx''_ball
          refine ⟨x'', hx''U, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with hqp | hq'
          · subst hqp
            dsimp [x'']
            rw [inner_add_right, inner_smul_right, hpx, real_inner_self_eq_norm_sq]
            have : 0 < c * ‖q.1‖ ^ 2 := mul_pos hc (sq_pos_of_pos hnorm_pos)
            linarith
          · exact hx''L q hq'
        · exact ⟨x', hx'U, fun q hq => by
            rcases List.mem_cons.mp hq with hqp | hq'
            · subst hqp; exact hpx
            · exact hx'L q hq'⟩

  
  have poly_partition_pos_det : ∀ (H : PolyCell3), H ∈ cells →
      ∀ (A_H : R3 →ᵃ[ℝ] R3), Set.EqOn F A_H (polyCellSet H) →
      0 < LinearMap.det A_H.linear := by
    intro H hH A_H hEqH
    classical
    have hOpenCube : IsOpen (openCube3 R) := by
      have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
        ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
    have hOpenSubClosed : openCube3 R ⊆ closedCube3 R := fun _ hx i => le_of_lt (hx i)
    have hBallSubCube : ∀ {c : R3} {δ : ℝ}, 0 < δ → Metric.closedBall c δ ⊆ closedCube3 R →
        c ∈ openCube3 R := by
      intro c δ hδ hSub i
      let ei : R3 := EuclideanSpace.single i 1
      have hei_norm : ‖ei‖ = 1 := by simp [ei]
      have h_pos_mem : c + δ • ei ∈ Metric.closedBall c δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ), hei_norm, mul_one]
      have h_neg_mem : c - δ • ei ∈ Metric.closedBall c δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ), hei_norm, mul_one]
      have h1 : |(c + δ • ei) i| ≤ R := hSub h_pos_mem i
      have h2 : |(c - δ • ei) i| ≤ R := hSub h_neg_mem i
      have hc1 : (c + δ • ei) i = c i + δ := by simp [ei]
      have hc2 : (c - δ • ei) i = c i - δ := by simp [ei]
      rw [hc1] at h1
      rw [hc2] at h2
      rw [abs_lt]
      exact ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h1).2]⟩
    have hHalfBallInOpen : Metric.ball x₀ (r₀ / 2) ⊆ openCube3 R := by
      intro x hx
      refine hBallSubCube (show 0 < r₀ / 2 by linarith) (fun y hy => hBall ?_)
      rw [Metric.mem_closedBall] at hy ⊢
      rw [Metric.mem_ball] at hx
      linarith [dist_triangle y x x₀]
    have hCellIntInOpen : ∀ H' ∈ cells, interior (polyCellSet H') ⊆ openCube3 R := by
      intro H' hH' x hx
      obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      refine hBallSubCube (show 0 < ε / 2 by linarith) (fun y hy => ?_)
      have hy_in : y ∈ polyCellSet H' :=
        interior_subset (hB (Metric.closedBall_subset_ball (by linarith) hy))
      rw [hPart.2.2]
      exact ⟨H', hH', hy_in⟩
    let planes_nz : List (R3 × ℝ) := cells.flatten.filter (fun p => decide (p.1 ≠ 0))
    have hpnz_ne : ∀ p ∈ planes_nz, p.1 ≠ 0 :=
      fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    have hr₀2 : 0 < r₀ / 2 := by linarith
    obtain ⟨p₀, hp₀_ball, hp₀_avoid⟩ :=
      exists_avoid_planes (U := Metric.ball x₀ (r₀ / 2)) Metric.isOpen_ball
        ⟨x₀, Metric.mem_ball_self hr₀2⟩ planes_nz hpnz_ne
    let pairPlanes : List (R3 × ℝ) :=
      (planes_nz.flatMap (fun p =>
        planes_nz.map (fun q =>
          let m : R3 := (inner ℝ q.1 p₀ - q.2) • p.1 - (inner ℝ p.1 p₀ - p.2) • q.1
          (m, inner ℝ m p₀)))).filter (fun r => decide (r.1 ≠ 0))
    have hAllAvoid_ne : ∀ r ∈ planes_nz ++ pairPlanes, r.1 ≠ 0 := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hpnz_ne r h1
      · exact of_decide_eq_true (List.mem_filter.mp h2).2
    obtain ⟨p₁, hp₁_int, hp₁_avoid_all⟩ := exists_avoid_planes isOpen_interior (hPart.1 H hH)
      (planes_nz ++ pairPlanes) hAllAvoid_ne
    have hp₁_pair : ∀ p ∈ planes_nz, ∀ q ∈ planes_nz,
        let m : R3 := (inner ℝ q.1 p₀ - q.2) • p.1 - (inner ℝ p.1 p₀ - p.2) • q.1
        m ≠ 0 → inner ℝ m p₁ ≠ inner ℝ m p₀ := by
      intro p hp q hq m hm
      apply hp₁_avoid_all (m, inner ℝ m p₀)
      apply List.mem_append_right
      rw [List.mem_filter]
      refine ⟨List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩, decide_eq_true hm⟩
    have hp₀_open : p₀ ∈ openCube3 R := hHalfBallInOpen hp₀_ball
    have hp₁_open : p₁ ∈ openCube3 R := hCellIntInOpen H hH hp₁_int
    let γ : ℝ → R3 := fun t => p₀ + t • (p₁ - p₀)
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ_open : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ openCube3 R := by
      intro t ⟨ht0, ht1⟩ i
      have h_eq : (γ t) i = (1 - t) * p₀ i + t * p₁ i := by simp [γ]; ring
      rw [h_eq, abs_lt]
      have h0 := abs_lt.mp (hp₀_open i)
      have h1 := abs_lt.mp (hp₁_open i)
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simpa using h0
      · have h1t : 0 ≤ 1 - t := by linarith
        have hlo1 : (1 - t) * (-R) ≤ (1 - t) * p₀ i := mul_le_mul_of_nonneg_left (le_of_lt h0.1) h1t
        have hlo2 : t * (-R) < t * p₁ i := mul_lt_mul_of_pos_left h1.1 ht_pos
        have hhi1 : (1 - t) * p₀ i ≤ (1 - t) * R := mul_le_mul_of_nonneg_left (le_of_lt h0.2) h1t
        have hhi2 : t * p₁ i < t * R := mul_lt_mul_of_pos_left h1.2 ht_pos
        exact ⟨by linarith, by linarith⟩
    let LocalPos : R3 → Prop := fun x =>
      ∃ V : Set R3, IsOpen V ∧ x ∈ V ∧ ∃ A : R3 →ᵃ[ℝ] R3, 0 < LinearMap.det A.linear ∧ Set.EqOn F A V
    let LocalNonpos : R3 → Prop := fun x =>
      ∃ V : Set R3, IsOpen V ∧ x ∈ V ∧ ∃ A : R3 →ᵃ[ℝ] R3, LinearMap.det A.linear ≤ 0 ∧ Set.EqOn F A V
    let O_pos : Set ℝ := {t : ℝ | ∃ δ > 0, ∀ s : ℝ, |s - t| < δ → s ≠ t → LocalPos (γ s)}
    let O_neg : Set ℝ := {t : ℝ | ∃ δ > 0, ∀ s : ℝ, |s - t| < δ → s ≠ t → LocalNonpos (γ s)}
    have hOpen_Opos : IsOpen O_pos := by
      rw [Metric.isOpen_iff]
      rintro t ⟨δ, hδ, ht⟩
      refine ⟨δ, hδ, fun t' ht' => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht'
      by_cases heq : t' = t
      · subst heq; exact ⟨δ, hδ, ht⟩
      · have hdist_pos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr heq)
        let δ' : ℝ := min (δ - |t' - t|) |t' - t|
        have hδ' : 0 < δ' := lt_min (by linarith) hdist_pos
        refine ⟨δ', hδ', fun s hs _ => ht s ?_ ?_⟩
        · have hle : δ' ≤ δ - |t' - t| := min_le_left _ _
          have htri : |s - t| ≤ |s - t'| + |t' - t| := by
            simpa [sub_add_sub_cancel] using abs_add_le (s - t') (t' - t)
          linarith
        · intro hst
          subst hst
          have hle : δ' ≤ |t' - s| := min_le_right _ _
          rw [abs_sub_comm] at hs
          linarith
    have hOpen_Oneg : IsOpen O_neg := by
      rw [Metric.isOpen_iff]
      rintro t ⟨δ, hδ, ht⟩
      refine ⟨δ, hδ, fun t' ht' => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht'
      by_cases heq : t' = t
      · subst heq; exact ⟨δ, hδ, ht⟩
      · have hdist_pos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr heq)
        let δ' : ℝ := min (δ - |t' - t|) |t' - t|
        have hδ' : 0 < δ' := lt_min (by linarith) hdist_pos
        refine ⟨δ', hδ', fun s hs _ => ht s ?_ ?_⟩
        · have hle : δ' ≤ δ - |t' - t| := min_le_left _ _
          have htri : |s - t| ≤ |s - t'| + |t' - t| := by
            simpa [sub_add_sub_cancel] using abs_add_le (s - t') (t' - t)
          linarith
        · intro hst
          subst hst
          have hle : δ' ≤ |t' - s| := min_le_right _ _
          rw [abs_sub_comm] at hs
          linarith
    have hDisj_O : Disjoint O_pos O_neg := by
      rw [Set.disjoint_left]
      rintro t ⟨δ₁, hδ₁, ht₁⟩ ⟨δ₂, hδ₂, ht₂⟩
      let h : ℝ := min δ₁ δ₂ / 2
      have hh : 0 < h := by dsimp [h]; positivity
      have hs_ne : t + h ≠ t := by linarith
      have hs₁ : |(t + h) - t| < δ₁ := by
        rw [add_sub_cancel_left, abs_of_pos hh]
        have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
        dsimp [h]; linarith
      have hs₂ : |(t + h) - t| < δ₂ := by
        rw [add_sub_cancel_left, abs_of_pos hh]
        have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
        dsimp [h]; linarith
      obtain ⟨V₁, hV₁, hx₁, A₁, hDet₁, hEq₁⟩ := ht₁ (t + h) hs₁ hs_ne
      obtain ⟨V₂, hV₂, hx₂, A₂, hDet₂, hEq₂⟩ := ht₂ (t + h) hs₂ hs_ne
      have hLin : A₁.linear = A₂.linear :=
        eq_linear_of_eqOn_open (hV₁.inter hV₂) ⟨hx₁, hx₂⟩
          (fun y hy => (hEq₁ hy.1).symm.trans (hEq₂ hy.2))
      rw [hLin] at hDet₁
      linarith
    have h0_pos : (0 : ℝ) ∈ O_pos := by
      have hγ0 : γ 0 ∈ Metric.ball x₀ r₀ := by
        have hsub : Metric.ball x₀ (r₀ / 2) ⊆ Metric.ball x₀ r₀ :=
          Metric.ball_subset_ball (by linarith)
        simpa [γ] using hsub hp₀_ball
      have hPre : IsOpen (γ ⁻¹' Metric.ball x₀ r₀) := Metric.isOpen_ball.preimage hγ_cont
      obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hPre 0 hγ0
      refine ⟨δ, hδ, fun s hs _ => ?_⟩
      have hs_mem : s ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      exact ⟨Metric.ball x₀ r₀, Metric.isOpen_ball, hB hs_mem, A₀, hDet₀,
        hEqBall.mono Metric.ball_subset_closedBall⟩
    have hNoSignFlipOnBall : ∀ {z : R3} {ρ : ℝ} {q : R3 × ℝ},
        (∀ w ∈ Metric.ball z ρ, inner ℝ q.1 w ≠ q.2) →
        ∀ {w₀ x : R3}, w₀ ∈ Metric.ball z ρ → x ∈ Metric.ball z ρ →
        inner ℝ q.1 w₀ ≤ q.2 → inner ℝ q.1 x ≤ q.2 := by
      intro z ρ q hAvoid w₀ x hw₀ hx hw₀_le
      by_contra hx_not_le
      have hx_gt : q.2 < inner ℝ q.1 x := not_le.mp hx_not_le
      have hw₀_lt : inner ℝ q.1 w₀ < q.2 := lt_of_le_of_ne hw₀_le (hAvoid w₀ hw₀)
      let g : ℝ → ℝ := fun τ => inner ℝ q.1 ((1 - τ) • w₀ + τ • x)
      have hg_cont : Continuous g :=
        continuous_const.inner
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
      have hq2_mem : q.2 ∈ Set.Icc (g 0) (g 1) := by
        dsimp [g]
        simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
        exact ⟨le_of_lt hw₀_lt, le_of_lt hx_gt⟩
      obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hq2_mem
      have hseg_ball : (1 - τ) • w₀ + τ • x ∈ Metric.ball z ρ :=
        (convex_ball z ρ) hw₀ hx (by linarith [hτ.2]) hτ.1 (by ring)
      exact hAvoid _ hseg_ball hgτ
    have hCover : Set.Icc (0 : ℝ) 1 ⊆ O_pos ∪ O_neg := by
      intro t ht
      let z : R3 := γ t
      have hz_open : z ∈ openCube3 R := hγ_open t ht
      let planes_away : List (R3 × ℝ) := planes_nz.filter (fun q => decide (inner ℝ q.1 z ≠ q.2))
      have hOpen_away : ∀ L₀ : List (R3 × ℝ), IsOpen {x : R3 | ∀ q ∈ L₀, inner ℝ q.1 x ≠ q.2} := by
        intro L₀
        induction L₀ with
        | nil => convert isOpen_univ; ext x; simp
        | cons p' qs ih =>
            have hEq : {x : R3 | ∀ q ∈ p' :: qs, inner ℝ q.1 x ≠ q.2} =
                {x : R3 | inner ℝ p'.1 x ≠ p'.2} ∩ {x : R3 | ∀ q ∈ qs, inner ℝ q.1 x ≠ q.2} := by
              ext x; simp [List.mem_cons]
            rw [hEq]
            exact (isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const).inter ih
      have hz_away : z ∈ openCube3 R ∩ {x : R3 | ∀ q ∈ planes_away, inner ℝ q.1 x ≠ q.2} :=
        ⟨hz_open, fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2⟩
      obtain ⟨ρ, hρ, hBall_z⟩ :=
        Metric.isOpen_iff.mp (hOpenCube.inter (hOpen_away planes_away)) z hz_away
      have hBall_in_open : Metric.ball z ρ ⊆ openCube3 R := fun x hx => (hBall_z hx).1
      have hBall_in_closed : Metric.ball z ρ ⊆ closedCube3 R :=
        Set.Subset.trans hBall_in_open hOpenSubClosed
      have hBall_avoid : ∀ q ∈ planes_away, ∀ x ∈ Metric.ball z ρ, inner ℝ q.1 x ≠ q.2 :=
        fun q hq x hx => (hBall_z hx).2 q hq
      by_cases hHit : ∃ p_star ∈ planes_nz, inner ℝ p_star.1 z = p_star.2
      · obtain ⟨p_star, hp_star_mem, hp_star_z⟩ := hHit
        have ht_ne0 : t ≠ 0 := by
          intro ht0
          apply hp₀_avoid p_star hp_star_mem
          simpa [z, γ, ht0] using hp_star_z
        have hdir_ne0 : inner ℝ p_star.1 (p₁ - p₀) ≠ 0 := by
          intro hdir0
          apply hp₀_avoid p_star hp_star_mem
          have hz_val : inner ℝ p_star.1 z = inner ℝ p_star.1 p₀ + t * inner ℝ p_star.1 (p₁ - p₀) := by
            simp [z, γ, inner_add_right, inner_smul_right]
          rw [hdir0, mul_zero, add_zero] at hz_val
          exact hz_val.symm.trans hp_star_z
        let ν : R3 := if 0 < inner ℝ p_star.1 (p₁ - p₀) then p_star.1 else -p_star.1
        have hν_ne0 : ν ≠ 0 := by
          dsimp [ν]
          split_ifs
          · exact hpnz_ne p_star hp_star_mem
          · exact neg_ne_zero.mpr (hpnz_ne p_star hp_star_mem)
        have hν_dir_pos : 0 < inner ℝ ν (p₁ - p₀) := by
          dsimp [ν]
          split_ifs with hpos
          · exact hpos
          · rw [inner_neg_left]
            have : inner ℝ p_star.1 (p₁ - p₀) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdir_ne0
            linarith
        have hCollinearHit : ∀ q ∈ planes_nz, inner ℝ q.1 z = q.2 →
            ∃ cq : ℝ, ∀ x : R3, inner ℝ q.1 x - q.2 = cq * inner ℝ ν (x - z) := by
          intro q hq_mem hq_z
          let α_star : ℝ := inner ℝ p_star.1 p₀ - p_star.2
          let α_q : ℝ := inner ℝ q.1 p₀ - q.2
          have hα_star_ne : α_star ≠ 0 := sub_ne_zero.mpr (hp₀_avoid p_star hp_star_mem)
          have hz_star_eq : α_star + t * inner ℝ p_star.1 (p₁ - p₀) = 0 := by
            dsimp [α_star]
            have : inner ℝ p_star.1 z = inner ℝ p_star.1 p₀ + t * inner ℝ p_star.1 (p₁ - p₀) := by
              simp [z, γ, inner_add_right, inner_smul_right]
            linarith
          have hz_q_eq : α_q + t * inner ℝ q.1 (p₁ - p₀) = 0 := by
            dsimp [α_q]
            have : inner ℝ q.1 z = inner ℝ q.1 p₀ + t * inner ℝ q.1 (p₁ - p₀) := by
              simp [z, γ, inner_add_right, inner_smul_right]
            linarith
          let m : R3 := α_q • p_star.1 - α_star • q.1
          have hm_zero : m = 0 := by
            by_contra hm_ne
            have hpair := hp₁_pair p_star hp_star_mem q hq_mem hm_ne
            apply hpair
            have htm : t * inner ℝ m (p₁ - p₀) = 0 := by
              dsimp [m]
              rw [inner_sub_left, inner_smul_left, inner_smul_left]
              simp only [conj_trivial]
              calc t * (α_q * inner ℝ p_star.1 (p₁ - p₀) - α_star * inner ℝ q.1 (p₁ - p₀))
                  = α_q * (α_star + t * inner ℝ p_star.1 (p₁ - p₀)) -
                    α_star * (α_q + t * inner ℝ q.1 (p₁ - p₀)) := by ring
                _ = 0 := by rw [hz_star_eq, hz_q_eq]; ring
            have hm_orth : inner ℝ m (p₁ - p₀) = 0 := (mul_eq_zero.mp htm).resolve_left ht_ne0
            rw [inner_sub_right] at hm_orth
            exact sub_eq_zero.mp hm_orth
          have hq1_eq : q.1 = (α_q / α_star) • p_star.1 := by
            have hsub0 : α_q • p_star.1 - α_star • q.1 = 0 := hm_zero
            have heq : α_star • q.1 = α_q • p_star.1 := (sub_eq_zero.mp hsub0).symm
            calc q.1 = α_star⁻¹ • (α_star • q.1) := by
                  rw [smul_smul, inv_mul_cancel₀ hα_star_ne, one_smul]
              _ = α_star⁻¹ • (α_q • p_star.1) := by rw [heq]
              _ = (α_q / α_star) • p_star.1 := by rw [smul_smul, div_eq_inv_mul]
          by_cases hpos : 0 < inner ℝ p_star.1 (p₁ - p₀)
          · refine ⟨α_q / α_star, fun x => ?_⟩
            have hν_eq : ν = p_star.1 := ite_eq_left_iff.mpr fun h => absurd hpos h
            rw [← hq_z, ← inner_sub_right, hq1_eq, hν_eq, inner_smul_left]
            simp
          · refine ⟨-(α_q / α_star), fun x => ?_⟩
            have hν_eq : ν = -p_star.1 := ite_eq_right_iff.mpr fun h => absurd h hpos
            have hp_eq : p_star.1 = -ν := by rw [hν_eq, neg_neg]
            rw [← hq_z, ← inner_sub_right, hq1_eq, hp_eq, smul_neg, inner_neg_left, inner_smul_left]
            simp
        have hPre_ball : IsOpen (γ ⁻¹' Metric.ball z ρ) := Metric.isOpen_ball.preimage hγ_cont
        obtain ⟨ε_γ, hε_γ, hB_γ⟩ := Metric.isOpen_iff.mp hPre_ball t (Metric.mem_ball_self hρ)
        let δ : ℝ := ε_γ / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        let z_neg : R3 := γ (t - δ)
        let z_pos : R3 := γ (t + δ)
        have hz_neg_ball : z_neg ∈ Metric.ball z ρ := by
          apply hB_γ
          rw [Metric.mem_ball, Real.dist_eq, show (t - δ) - t = -δ by ring, abs_neg, abs_of_pos hδ]
          dsimp [δ]; linarith
        have hz_pos_ball : z_pos ∈ Metric.ball z ρ := by
          apply hB_γ
          rw [Metric.mem_ball, Real.dist_eq, show (t + δ) - t = δ by ring, abs_of_pos hδ]
          dsimp [δ]; linarith
        have hz_neg_cube : z_neg ∈ closedCube3 R := hBall_in_closed hz_neg_ball
        have hz_pos_cube : z_pos ∈ closedCube3 R := hBall_in_closed hz_pos_ball
        rw [hPart.2.2] at hz_neg_cube hz_pos_cube
        obtain ⟨C_neg, hC_neg, hz_neg_C⟩ := hz_neg_cube
        obtain ⟨C_pos, hC_pos, hz_pos_C⟩ := hz_pos_cube
        obtain ⟨A_neg, hEq_Cneg⟩ := hAff C_neg hC_neg
        obtain ⟨A_pos, hEq_Cpos⟩ := hAff C_pos hC_pos
        have hHalfNeg_sub : {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) ≤ 0} ⊆
            polyCellSet C_neg := by
          rintro x ⟨hx_ball, hx_side⟩ q hq_C
          by_cases hq0 : q.1 = 0
          · have hz_le : inner ℝ q.1 z_neg ≤ q.2 := hz_neg_C q hq_C
            simpa [hq0] using hz_le
          · have hq_nz : q ∈ planes_nz :=
              List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨C_neg, hC_neg, hq_C⟩, decide_eq_true hq0⟩
            by_cases hqz : inner ℝ q.1 z = q.2
            · obtain ⟨cq, hcq⟩ := hCollinearHit q hq_nz hqz
              have hz_neg_le : inner ℝ q.1 z_neg - q.2 ≤ 0 := sub_nonpos.mpr (hz_neg_C q hq_C)
              rw [hcq z_neg] at hz_neg_le
              have hz_neg_diff : z_neg - z = (-δ) • (p₁ - p₀) := by dsimp [z_neg, z, γ]; module
              rw [hz_neg_diff, inner_smul_right] at hz_neg_le
              have hneg_prod : (-δ) * inner ℝ ν (p₁ - p₀) < 0 := by nlinarith
              have hcq_nonneg : 0 ≤ cq := by nlinarith
              have hx_diff : inner ℝ q.1 x - q.2 ≤ 0 := by
                rw [hcq x]
                exact mul_nonpos_of_nonneg_of_nonpos hcq_nonneg hx_side
              linarith
            · have hq_away : q ∈ planes_away :=
                List.mem_filter.mpr ⟨hq_nz, decide_eq_true hqz⟩
              exact hNoSignFlipOnBall (hBall_avoid q hq_away) hz_neg_ball hx_ball (hz_neg_C q hq_C)
        have hHalfPos_sub : {x : R3 | x ∈ Metric.ball z ρ ∧ 0 ≤ inner ℝ ν (x - z)} ⊆
            polyCellSet C_pos := by
          rintro x ⟨hx_ball, hx_side⟩ q hq_C
          by_cases hq0 : q.1 = 0
          · have hz_le : inner ℝ q.1 z_pos ≤ q.2 := hz_pos_C q hq_C
            simpa [hq0] using hz_le
          · have hq_nz : q ∈ planes_nz :=
              List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨C_pos, hC_pos, hq_C⟩, decide_eq_true hq0⟩
            by_cases hqz : inner ℝ q.1 z = q.2
            · obtain ⟨cq, hcq⟩ := hCollinearHit q hq_nz hqz
              have hz_pos_le : inner ℝ q.1 z_pos - q.2 ≤ 0 := sub_nonpos.mpr (hz_pos_C q hq_C)
              rw [hcq z_pos] at hz_pos_le
              have hz_pos_diff : z_pos - z = δ • (p₁ - p₀) := by dsimp [z_pos, z, γ]; module
              rw [hz_pos_diff, inner_smul_right] at hz_pos_le
              have hpos_prod : 0 < δ * inner ℝ ν (p₁ - p₀) := mul_pos hδ hν_dir_pos
              have hcq_nonpos : cq ≤ 0 := by nlinarith
              have hx_diff : inner ℝ q.1 x - q.2 ≤ 0 := by
                rw [hcq x]
                exact mul_nonpos_of_nonpos_of_nonneg hcq_nonpos hx_side
              linarith
            · have hq_away : q ∈ planes_away :=
                List.mem_filter.mpr ⟨hq_nz, decide_eq_true hqz⟩
              exact hNoSignFlipOnBall (hBall_avoid q hq_away) hz_pos_ball hx_ball (hz_pos_C q hq_C)
        have hInjBall : Set.InjOn F (Metric.ball z ρ) := hInj.mono hBall_in_closed
        have hEqHalfNeg : Set.EqOn F A_neg {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) ≤ 0} :=
          hEq_Cneg.mono hHalfNeg_sub
        have hEqHalfPos : Set.EqOn F A_pos {x : R3 | x ∈ Metric.ball z ρ ∧ 0 ≤ inner ℝ ν (x - z)} :=
          hEq_Cpos.mono hHalfPos_sub
        have hDetIff : 0 < LinearMap.det A_neg.linear ↔ 0 < LinearMap.det A_pos.linear := by
          constructor
          · exact half_ball_wall_crossing hρ hν_ne0 hInjBall hEqHalfNeg hEqHalfPos
          · intro hPos
            refine half_ball_wall_crossing hρ (neg_ne_zero.mpr hν_ne0) hInjBall
              (A_neg := A_pos) (A_pos := A_neg) ?_ ?_ hPos
            · rintro x ⟨hx_b, hx_s⟩
              rw [inner_neg_left] at hx_s
              exact hEqHalfPos ⟨hx_b, by linarith⟩
            · rintro x ⟨hx_b, hx_s⟩
              rw [inner_neg_left] at hx_s
              exact hEqHalfNeg ⟨hx_b, by linarith⟩
        let V_neg : Set R3 := Metric.ball z ρ ∩ {x : R3 | inner ℝ ν (x - z) < 0}
        let V_pos : Set R3 := Metric.ball z ρ ∩ {x : R3 | 0 < inner ℝ ν (x - z)}
        have hOpenVneg : IsOpen V_neg :=
          Metric.isOpen_ball.inter
            (isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
        have hOpenVpos : IsOpen V_pos :=
          Metric.isOpen_ball.inter
            (isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const)))
        have hSubVneg : V_neg ⊆ {x : R3 | x ∈ Metric.ball z ρ ∧ inner ℝ ν (x - z) ≤ 0} :=
          fun x hx => ⟨hx.1, le_of_lt hx.2⟩
        have hSubVpos : V_pos ⊆ {x : R3 | x ∈ Metric.ball z ρ ∧ 0 ≤ inner ℝ ν (x - z)} :=
          fun x hx => ⟨hx.1, le_of_lt hx.2⟩
        by_cases hDetN : 0 < LinearMap.det A_neg.linear
        · left
          have hDetP : 0 < LinearMap.det A_pos.linear := hDetIff.mp hDetN
          refine ⟨δ, hδ, fun s hs hst => ?_⟩
          dsimp only [LocalPos]
          have hs_ball : γ s ∈ Metric.ball z ρ := by
            apply hB_γ
            rw [Metric.mem_ball, Real.dist_eq]
            dsimp [δ] at hs; linarith
          have hs_diff : γ s - z = (s - t) • (p₁ - p₀) := by dsimp [z, γ]; module
          rcases lt_or_gt_of_ne hst with hlt | hgt
          · refine ⟨V_neg, hOpenVneg, ⟨hs_ball, ?_⟩, A_neg, hDetN, hEqHalfNeg.mono hSubVneg⟩
            change inner ℝ ν (γ s - z) < 0
            rw [hs_diff, inner_smul_right]
            nlinarith
          · refine ⟨V_pos, hOpenVpos, ⟨hs_ball, ?_⟩, A_pos, hDetP, hEqHalfPos.mono hSubVpos⟩
            change 0 < inner ℝ ν (γ s - z)
            rw [hs_diff, inner_smul_right]
            exact mul_pos (sub_pos.mpr hgt) hν_dir_pos
        · right
          have hDetN_le : LinearMap.det A_neg.linear ≤ 0 := not_lt.mp hDetN
          have hDetP_le : LinearMap.det A_pos.linear ≤ 0 :=
            not_lt.mp (fun hp => hDetN (hDetIff.mpr hp))
          refine ⟨δ, hδ, fun s hs hst => ?_⟩
          dsimp only [LocalNonpos]
          have hs_ball : γ s ∈ Metric.ball z ρ := by
            apply hB_γ
            rw [Metric.mem_ball, Real.dist_eq]
            dsimp [δ] at hs; linarith
          have hs_diff : γ s - z = (s - t) • (p₁ - p₀) := by dsimp [z, γ]; module
          rcases lt_or_gt_of_ne hst with hlt | hgt
          · refine ⟨V_neg, hOpenVneg, ⟨hs_ball, ?_⟩, A_neg, hDetN_le, hEqHalfNeg.mono hSubVneg⟩
            change inner ℝ ν (γ s - z) < 0
            rw [hs_diff, inner_smul_right]
            nlinarith
          · refine ⟨V_pos, hOpenVpos, ⟨hs_ball, ?_⟩, A_pos, hDetP_le, hEqHalfPos.mono hSubVpos⟩
            change 0 < inner ℝ ν (γ s - z)
            rw [hs_diff, inner_smul_right]
            exact mul_pos (sub_pos.mpr hgt) hν_dir_pos
      · have hNoHit : ∀ q ∈ planes_nz, inner ℝ q.1 z ≠ q.2 :=
          fun q hq hEq => hHit ⟨q, hq, hEq⟩
        have hz_cube : z ∈ closedCube3 R := hOpenSubClosed hz_open
        rw [hPart.2.2] at hz_cube
        obtain ⟨C_z, hC_z, hz_Cz⟩ := hz_cube
        obtain ⟨A_z, hEq_Cz⟩ := hAff C_z hC_z
        have hBall_sub_Cz : Metric.ball z ρ ⊆ polyCellSet C_z := by
          intro x hx_ball q hq_C
          by_cases hq0 : q.1 = 0
          · have hz_le : inner ℝ q.1 z ≤ q.2 := hz_Cz q hq_C
            simpa [hq0] using hz_le
          · have hq_nz : q ∈ planes_nz :=
              List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨C_z, hC_z, hq_C⟩, decide_eq_true hq0⟩
            have hq_away : q ∈ planes_away :=
              List.mem_filter.mpr ⟨hq_nz, decide_eq_true (hNoHit q hq_nz)⟩
            exact hNoSignFlipOnBall (hBall_avoid q hq_away) (Metric.mem_ball_self hρ) hx_ball
              (hz_Cz q hq_C)
        have hPre_ball : IsOpen (γ ⁻¹' Metric.ball z ρ) := Metric.isOpen_ball.preimage hγ_cont
        obtain ⟨δ, hδ, hB_γ⟩ := Metric.isOpen_iff.mp hPre_ball t (Metric.mem_ball_self hρ)
        by_cases hDetZ : 0 < LinearMap.det A_z.linear
        · left
          refine ⟨δ, hδ, fun s hs _ => ⟨Metric.ball z ρ, Metric.isOpen_ball, ?_,
            A_z, hDetZ, hEq_Cz.mono hBall_sub_Cz⟩⟩
          exact hB_γ (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
        · right
          refine ⟨δ, hδ, fun s hs _ => ⟨Metric.ball z ρ, Metric.isOpen_ball, ?_,
            A_z, not_lt.mp hDetZ, hEq_Cz.mono hBall_sub_Cz⟩⟩
          exact hB_γ (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hSub_pos : Set.Icc (0 : ℝ) 1 ⊆ O_pos :=
      isPreconnected_Icc.subset_left_of_subset_union hOpen_Opos hOpen_Oneg hDisj_O hCover
        ⟨0, ⟨le_rfl, zero_le_one⟩, h0_pos⟩
    obtain ⟨δ₁, hδ₁, h1_pos⟩ := hSub_pos ⟨zero_le_one, le_rfl⟩
    have hγ1_int : γ 1 ∈ interior (polyCellSet H) := by
      have : γ 1 = p₁ := by simp [γ]
      rwa [this]
    obtain ⟨δ₂, hδ₂, hB_end⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.preimage hγ_cont) 1 hγ1_int
    let s_end : ℝ := 1 - min δ₁ δ₂ / 2
    have hmin_pos : 0 < min δ₁ δ₂ / 2 := by positivity
    have hs_ne1 : s_end ≠ 1 := by dsimp [s_end]; linarith
    have hs_lt_δ₁ : |s_end - 1| < δ₁ := by
      rw [show s_end - 1 = -(min δ₁ δ₂ / 2) by dsimp [s_end]; ring, abs_neg, abs_of_pos hmin_pos]
      linarith [min_le_left δ₁ δ₂]
    have hs_in_int : γ s_end ∈ interior (polyCellSet H) := by
      apply hB_end
      rw [Metric.mem_ball, Real.dist_eq, show s_end - 1 = -(min δ₁ δ₂ / 2) by dsimp [s_end]; ring,
        abs_neg, abs_of_pos hmin_pos]
      linarith [min_le_right δ₁ δ₂]
    obtain ⟨V_end, hV_end, hx_Vend, A_end, hDet_end, hEq_end⟩ := h1_pos s_end hs_lt_δ₁ hs_ne1
    have hLinEq : A_H.linear = A_end.linear :=
      eq_linear_of_eqOn_open (isOpen_interior.inter hV_end) ⟨hs_in_int, hx_Vend⟩
        (fun y hy => (hEqH (interior_subset hy.1)).symm.trans (hEq_end hy.2))
    rwa [hLinEq]

  
  have unsplit_convex_subset_polyCell : ∀ (C : Set R3), C ⊆ closedCube3 R →
      Convex ℝ C → C.Nonempty →
      (∀ p ∈ cells.flatten,
        (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ H ∈ cells, C ⊆ polyCellSet H := by
    intro C hC_sub hConv hNe hUnsplit
    obtain ⟨x_star, hx_star⟩ := Set.Nonempty.intrinsicInterior hConv hNe
    have hx_star_C : x_star ∈ C := intrinsicInterior_subset hx_star
    have hx_star_cube : x_star ∈ closedCube3 R := hC_sub hx_star_C
    rw [hPart.2.2] at hx_star_cube
    obtain ⟨H, hH, hx_star_H⟩ := hx_star_cube
    refine ⟨H, hH, ?_⟩
    intro x hx p hp
    have hp_flat : p ∈ cells.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
    rcases hUnsplit p hp_flat with hLe | hGe
    · exact hLe x hx
    · have hx_star_le : inner ℝ p.1 x_star ≤ p.2 := hx_star_H p hp
      have hx_star_ge : p.2 ≤ inner ℝ p.1 x_star := hGe x_star hx_star_C
      have hx_star_eq : inner ℝ p.1 x_star = p.2 := le_antisymm hx_star_le hx_star_ge
      obtain ⟨y_star, hy_int, hy_eq⟩ := mem_intrinsicInterior.mp hx_star
      have hx_aff : x ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx
      have hx_star_aff : x_star ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx_star_C
      have hv_dir : x_star -ᵥ x ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction hx_star_aff hx_aff
      let ψ : ℝ → affineSpan ℝ C := fun τ =>
        ⟨(τ • (x_star -ᵥ x)) +ᵥ (y_star : R3),
          AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ τ hv_dir) y_star.2⟩
      have hψ_cont : Continuous ψ := by
        refine Continuous.subtype_mk ?_ _
        simp only [vsub_eq_sub, vadd_eq_add]
        exact (continuous_id.smul continuous_const).add continuous_const
      have hψ0 : ψ 0 ∈ interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := by
        have h0 : ψ 0 = y_star := by ext; simp [ψ]
        rwa [h0]
      have hOpen_pre : IsOpen (ψ ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C))) :=
        isOpen_interior.preimage hψ_cont
      obtain ⟨ε, hε, hBallΨ⟩ := Metric.isOpen_iff.mp hOpen_pre 0 hψ0
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hδ_mem : δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
        dsimp [δ]; linarith
      have hy_C : (ψ δ : R3) ∈ C :=
        (interior_subset : interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) ⊆ (↑) ⁻¹' C)
          (hBallΨ hδ_mem)
      have hy_ge : p.2 ≤ inner ℝ p.1 (ψ δ : R3) := hGe _ hy_C
      have hy_val : (ψ δ : R3) = x_star + δ • (x_star - x) := by
        change (δ • (x_star -ᵥ x)) +ᵥ (y_star : R3) = x_star + δ • (x_star - x)
        rw [hy_eq, vsub_eq_sub, vadd_eq_add, add_comm]
      rw [hy_val, inner_add_right, inner_smul_right, inner_sub_right, hx_star_eq] at hy_ge
      nlinarith

  
  refine ⟨hR, hCont, hInj, cells.flatten, ?_⟩
  intro C hC_sub hConv hUnsplit
  by_cases hNe : C.Nonempty
  · obtain ⟨H, hH, hC_sub_H⟩ := unsplit_convex_subset_polyCell C hC_sub hConv hNe hUnsplit
    obtain ⟨A_H, hEqH⟩ := hAff H hH
    exact ⟨A_H, poly_partition_pos_det H hH A_H hEqH, hEqH.mono hC_sub_H⟩
  · have hEmpty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
    refine ⟨AffineMap.id ℝ R3, ?_, ?_⟩
    · change 0 < LinearMap.det (LinearMap.id : R3 →ₗ[ℝ] R3)
      rw [LinearMap.det_id]
      exact zero_lt_one
    · rw [hEmpty]
      exact Set.eqOn_empty F (AffineMap.id ℝ R3)


theorem top_isotopic_to_orient_preserving_cube_pl_embed (P₁ P₂ : PLKnot)
    (hSimple₁ : P₁.IsSimple)
    (hSimple₂ : P₂.IsSimple)
    (R : ℝ) (hR : 0 < R)
    (hInCube : P₁.image ⊆ openCube3 R)
    (hTop : Set.UnorientedTopAmbIsotopic P₁.image P₂.image) :
    ∃ F : R3 → R3,
      IsOrientPreservingCubePLEmbed R F ∧
      F '' P₁.image = P₂.image :=
by
  classical
  obtain ⟨Φ, hΦ1⟩ := hTop
  have hCont_Φ1 : Continuous (Φ.H 1) := by
    change Continuous ((Function.uncurry Φ.H) ∘ fun x : R3 => ((1 : ℝ), x))
    exact Φ.continuous.comp (continuous_const.prodMk continuous_id)
  have hCont_Φinv1 : Continuous (Φ.Hinv 1) := by
    change Continuous ((Function.uncurry Φ.Hinv) ∘ fun x : R3 => ((1 : ℝ), x))
    exact Φ.continuous_inv.comp (continuous_const.prodMk continuous_id)
  let hHomeo₁ : R3 ≃ₜ R3 := {
    toFun := Φ.H 1
    invFun := Φ.Hinv 1
    left_inv := Φ.inv_left 1
    right_inv := Φ.inv_right 1
    continuous_toFun := hCont_Φ1
    continuous_invFun := hCont_Φinv1
  }
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hTorus_nonneg : ∀ u : R3, 0 ≤ plTorusDist u :=
    fun u => le_trans (abs_nonneg _) (le_max_left _ _)
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hOpenSubClosed : ∀ B : ℝ, openCube3 B ⊆ closedCube3 B :=
    fun _ _ hx i => le_of_lt (hx i)
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hCompactTorus : ∀ r : ℝ, 0 ≤ r → IsCompact (plSolidTorus r) := by
    intro r hr
    have hClosed : IsClosed (plSolidTorus r) :=
      isClosed_le hCont_dist continuous_const
    refine IsCompact.of_isClosed_subset (hCompactCube (2 + r)) hClosed ?_
    intro x hx i
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ r := hx
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ r := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ r := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 2 + r := by linarith [(abs_le.mp h1).2]
    fin_cases i
    · change |x 0| ≤ 2 + r; exact le_trans (le_max_left _ _) hm
    · change |x 1| ≤ 2 + r; exact le_trans (le_max_right _ _) hm
    · change |x 2| ≤ 2 + r; linarith
  have hCompactBdry : ∀ r : ℝ, 0 ≤ r → IsCompact (plTorusBdry r) := by
    intro r hr
    refine IsCompact.of_isClosed_subset (hCompactTorus r hr)
      (isClosed_eq hCont_dist continuous_const) ?_
    intro x hx
    exact le_of_eq hx
  have hCompactShell : ∀ r₁ r₂ : ℝ, 0 ≤ r₂ → IsCompact (plTorusShell r₁ r₂) := by
    intro r₁ r₂ hr₂
    have hClosed : IsClosed (plTorusShell r₁ r₂) :=
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
    refine IsCompact.of_isClosed_subset (hCompactTorus r₂ hr₂) hClosed ?_
    intro x hx
    exact hx.2
  have hCore_iff : ∀ u : R3, u ∈ plCoreSquare ↔ plTorusDist u = 0 := by
    intro u
    dsimp only [plCoreSquare, plTorusDist]
    change (max (|u 0|) (|u 1|) = 2 ∧ u 2 = 0) ↔
      max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = 0
    constructor
    · rintro ⟨hm, h2⟩
      simp [hm, h2]
    · intro hd
      have hnonneg1 : 0 ≤ |max (|u 0|) (|u 1|) - 2| := abs_nonneg _
      have hnonneg2 : 0 ≤ |u 2| := abs_nonneg _
      have hle1 : |max (|u 0|) (|u 1|) - 2| ≤ 0 := by
        linarith [le_max_left (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have hle2 : |u 2| ≤ 0 := by
        linarith [le_max_right (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have heq1 : |max (|u 0|) (|u 1|) - 2| = 0 := le_antisymm hle1 hnonneg1
      have heq2 : |u 2| = 0 := le_antisymm hle2 hnonneg2
      exact ⟨by linarith [abs_eq_zero.mp heq1], abs_eq_zero.mp heq2⟩
  have hPreconnTorus : IsPreconnected (plSolidTorus (1 / 4)) := by
    let B_E : Set R3 := {x | (7 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -(9 / 4) ≤ x 1 ∧ x 1 ≤ 9 / 4 ∧
      -(1 / 4) ≤ x 2 ∧ x 2 ≤ 1 / 4}
    let B_N : Set R3 := {x | -(9 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ 7 / 4 ≤ x 1 ∧ x 1 ≤ 9 / 4 ∧
      -(1 / 4) ≤ x 2 ∧ x 2 ≤ 1 / 4}
    let B_W : Set R3 := {x | -(9 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ -(7 / 4) ∧ -(9 / 4) ≤ x 1 ∧ x 1 ≤ 9 / 4 ∧
      -(1 / 4) ≤ x 2 ∧ x 2 ≤ 1 / 4}
    let B_S : Set R3 := {x | -(9 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 9 / 4 ∧ -(9 / 4) ≤ x 1 ∧ x 1 ≤ -(7 / 4) ∧
      -(1 / 4) ≤ x 2 ∧ x 2 ≤ 1 / 4}
    have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
        a ≤ α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ ≤ α * c + β * d :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
    have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
        α * c + β * d ≤ b := by
      intro α β b c d hα hβ hαβ hc hd
      calc α * c + β * d
          ≤ α * b + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
    have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
        Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
      rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
      rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
      exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
        hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
        hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩
    have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (B_E ∪ B_N) := by
      refine hPE.union (BraidClosure.mkR3 2 2 0) ?_ ?_ hPN
      · simp [B_E, BraidClosure.mkR3]; norm_num
      · simp [B_N, BraidClosure.mkR3]; norm_num
    have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
      refine hEN.union (BraidClosure.mkR3 (-2) 2 0) ?_ ?_ hPW
      · right; simp [B_N, BraidClosure.mkR3]; norm_num
      · simp [B_W, BraidClosure.mkR3]; norm_num
    have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      refine hENW.union (BraidClosure.mkR3 (-2) (-2) 0) ?_ ?_ hPS
      · right; simp [B_W, BraidClosure.mkR3]; norm_num
      · simp [B_S, BraidClosure.mkR3]; norm_num
    have hEqBoxes : plSolidTorus (1 / 4) = (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext x
      simp only [plSolidTorus, plTorusDist, B_E, B_N, B_W, B_S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hx
        have h1 : |max (|x 0|) (|x 1|) - 2| ≤ 1 / 4 := le_trans (le_max_left _ _) hx
        have h2 : |x 2| ≤ 1 / 4 := le_trans (le_max_right _ _) hx
        have hm_lo : 7 / 4 ≤ max (|x 0|) (|x 1|) := by linarith [(abs_le.mp h1).1]
        have hm_hi : max (|x 0|) (|x 1|) ≤ 9 / 4 := by linarith [(abs_le.mp h1).2]
        have hx0_abs : |x 0| ≤ 9 / 4 := le_trans (le_max_left _ _) hm_hi
        have hx1_abs : |x 1| ≤ 9 / 4 := le_trans (le_max_right _ _) hm_hi
        rcases abs_le.mp hx0_abs with ⟨hx0_lo, hx0_hi⟩
        rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp h2 with ⟨hx2_lo, hx2_hi⟩
        rcases le_max_iff.mp hm_lo with h0_big | h1_big
        · rcases le_abs.mp h0_big with h0_pos | h0_neg
          · left; left; left; exact ⟨h0_pos, hx0_hi, hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩
          · left; right; exact ⟨hx0_lo, by linarith, hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩
        · rcases le_abs.mp h1_big with h1_pos | h1_neg
          · left; left; right; exact ⟨hx0_lo, hx0_hi, h1_pos, hx1_hi, hx2_lo, hx2_hi⟩
          · right; exact ⟨hx0_lo, hx0_hi, hx1_lo, by linarith, hx2_lo, hx2_hi⟩
      · intro hx
        have hBounds : 7 / 4 ≤ max (|x 0|) (|x 1|) ∧ max (|x 0|) (|x 1|) ≤ 9 / 4 ∧ |x 2| ≤ 1 / 4 := by
          rcases hx with ((hE | hN) | hW) | hS
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _),
              max_le (abs_le.mpr ⟨by linarith, h0b⟩) (abs_le.mpr ⟨h1a, h1b⟩),
              abs_le.mpr ⟨h2a, h2b⟩⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨le_trans (by linarith [le_abs_self (x 1)]) (le_max_right _ _),
              max_le (abs_le.mpr ⟨h0a, h0b⟩) (abs_le.mpr ⟨by linarith, h1b⟩),
              abs_le.mpr ⟨h2a, h2b⟩⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨le_trans (by linarith [neg_le_abs (x 0)]) (le_max_left _ _),
              max_le (abs_le.mpr ⟨h0a, by linarith⟩) (abs_le.mpr ⟨h1a, h1b⟩),
              abs_le.mpr ⟨h2a, h2b⟩⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            refine ⟨le_trans (by linarith [neg_le_abs (x 1)]) (le_max_right _ _),
              max_le (abs_le.mpr ⟨h0a, h0b⟩) (abs_le.mpr ⟨h1a, by linarith⟩),
              abs_le.mpr ⟨h2a, h2b⟩⟩
        exact max_le (abs_le.mpr ⟨by linarith [hBounds.1], by linarith [hBounds.2.1]⟩) hBounds.2.2
    rw [hEqBoxes]
    exact hENWS
  have hTorusMono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → plSolidTorus r₁ ⊆ plSolidTorus r₂ :=
    fun hle _ hu => le_trans hu hle
  have hOpenSubTorus : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → plOpenSolidTorus r₁ ⊆ plSolidTorus r₂ :=
    fun hle _ hu => le_trans (le_of_lt hu) hle
  have hTorusSubOpen : ∀ {r₁ r₂ : ℝ}, r₁ < r₂ → plSolidTorus r₁ ⊆ plOpenSolidTorus r₂ :=
    fun hlt _ hu => lt_of_le_of_lt hu hlt
  
  obtain ⟨Ψ₁, Ψ₁_inv, cells_ext, hPL₁, hSubCube₁, hCore₁, hOpen₁, hCells_ne, hPart_ext₀⟩ :=
    pl_knot_mitered_solid_torus P₁ hSimple₁ (openCube3 R) (hOpenCube R) hInCube R hR Set.Subset.rfl
  have hInj_Ψ₁ : Set.InjOn Ψ₁ (plSolidTorus 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ₁_inv (Ψ₁ u₁) := (hPL₁.2.2.2.2.1 u₁ hu₁).symm
      _ = Ψ₁_inv (Ψ₁ u₂) := by rw [hEq]
      _ = u₂ := hPL₁.2.2.2.2.1 u₂ hu₂
  let u_base : R3 := BraidClosure.mkR3 2 0 0
  have hu_base_core : u_base ∈ plCoreSquare := by
    simp [u_base, plCoreSquare, BraidClosure.mkR3]
  have hCore_sub_torus : ∀ r : ℝ, 0 ≤ r → plCoreSquare ⊆ plSolidTorus r := by
    intro r hr u hu
    change plTorusDist u ≤ r
    rw [(hCore_iff u).mp hu]
    exact hr
  have hCore_sub_open : ∀ r : ℝ, 0 < r → plCoreSquare ⊆ plOpenSolidTorus r := by
    intro r hr u hu
    change plTorusDist u < r
    rw [(hCore_iff u).mp hu]
    exact hr
  
  let U₂ : Set R3 := Φ.H 1 '' (Ψ₁ '' plOpenSolidTorus (1 / 2))
  have hOpen_U₂ : IsOpen U₂ :=
    hHomeo₁.isOpenMap _ (hOpen₁ (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hP₂_in_U₂ : P₂.image ⊆ U₂ := by
    rw [← hΦ1, ← hCore₁]
    exact Set.image_mono (Set.image_mono (hCore_sub_open (1 / 2) (by norm_num)))
  let K₁_img : Set R3 := Φ.H 1 '' (Ψ₁ '' plSolidTorus 1)
  have hCompact_K₁_img : IsCompact K₁_img :=
    ((hCompactTorus 1 (by norm_num)).image_of_continuousOn hPL₁.1.1).image hCont_Φ1
  have hNonempty_K₁_img : K₁_img.Nonempty :=
    ⟨Φ.H 1 (Ψ₁ u_base), Set.mem_image_of_mem _
      (Set.mem_image_of_mem _ (hCore_sub_torus 1 (by norm_num) hu_base_core))⟩
  obtain ⟨y_max, _, hy_max⟩ :=
    hCompact_K₁_img.exists_isMaxOn hNonempty_K₁_img continuous_norm.continuousOn
  have hy_max' : ∀ y ∈ K₁_img, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
  let R₂ : ℝ := ‖y_max‖ + 1
  have hR₂ : 0 < R₂ := by
    dsimp only [R₂]
    linarith [norm_nonneg y_max]
  have hU₂_sub : U₂ ⊆ openCube3 R₂ := by
    intro y hy i
    have hy_mem : y ∈ K₁_img :=
      Set.image_mono (Set.image_mono (hOpenSubTorus (by norm_num))) hy
    have hnorm_le : ‖y‖ ≤ ‖y_max‖ := hy_max' y hy_mem
    have hcoord : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    dsimp only [R₂]
    linarith
  
  obtain ⟨Ψ₂, Ψ₂_inv, _, hPL₂, hSubU₂, hCore₂, hOpen₂, _, _⟩ :=
    pl_knot_mitered_solid_torus P₂ hSimple₂ U₂ hOpen_U₂ hP₂_in_U₂ R₂ hR₂ hU₂_sub
  
  let W_in : Set R3 := (Φ.H 1) ⁻¹' (Ψ₂ '' plOpenSolidTorus (1 / 4))
  have hOpen_Win : IsOpen W_in :=
    (hOpen₂ (1 / 4) ⟨by norm_num, by norm_num⟩).preimage hCont_Φ1
  have hCore_in_Win : Ψ₁ '' plCoreSquare ⊆ W_in := by
    intro x hx
    change Φ.H 1 x ∈ Ψ₂ '' plOpenSolidTorus (1 / 4)
    have hxP1 : x ∈ P₁.image := by rwa [← hCore₁]
    have hyP2 : Φ.H 1 x ∈ P₂.image := by
      rw [← hΦ1]
      exact Set.mem_image_of_mem _ hxP1
    rw [← hCore₂] at hyP2
    exact Set.image_mono (hCore_sub_open (1 / 4) (by norm_num)) hyP2
  let K_bad : Set R3 := (Ψ₁ '' plSolidTorus (1 / 8)) \ W_in
  have hSub_18_1 : plSolidTorus (1 / 8) ⊆ plSolidTorus 1 := hTorusMono (by norm_num)
  have hCompact_Kbad : IsCompact K_bad :=
    ((hCompactTorus (1 / 8) (by norm_num)).image_of_continuousOn
      (hPL₁.1.1.mono hSub_18_1)).diff hOpen_Win
  have hExists_δ₀ : ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      Φ.H 1 '' (Ψ₁ '' plSolidTorus δ₀) ⊆ Ψ₂ '' plOpenSolidTorus (1 / 4) := by
    by_cases hEmpty : K_bad.Nonempty
    · have hCont_g : ContinuousOn (fun x : R3 => plTorusDist (Ψ₁_inv x)) K_bad := by
        refine hCont_dist.comp_continuousOn (hPL₁.2.1.1.mono ?_)
        intro x hx
        exact Set.image_mono hSub_18_1 hx.1
      obtain ⟨x_min, hx_min, hMin⟩ := hCompact_Kbad.exists_isMinOn hEmpty hCont_g
      have hMin' : ∀ x ∈ K_bad, plTorusDist (Ψ₁_inv x_min) ≤ plTorusDist (Ψ₁_inv x) :=
        isMinOn_iff.mp hMin
      rcases hx_min.1 with ⟨u_min, hu_min, rfl⟩
      have hu_inv : Ψ₁_inv (Ψ₁ u_min) = u_min := hPL₁.2.2.2.2.1 u_min (hSub_18_1 hu_min)
      have hg_pos : 0 < plTorusDist u_min := by
        rcases lt_or_eq_of_le (hTorus_nonneg u_min) with hpos | hzero
        · exact hpos
        · exfalso
          have hu_core : u_min ∈ plCoreSquare := (hCore_iff u_min).mpr hzero.symm
          exact hx_min.2 (hCore_in_Win (Set.mem_image_of_mem _ hu_core))
      have hg_le : plTorusDist u_min ≤ 1 / 8 := hu_min
      refine ⟨plTorusDist u_min / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rintro y ⟨x, ⟨u, hu, rfl⟩, rfl⟩
      by_contra hny
      have hu_le : plTorusDist u ≤ plTorusDist u_min / 2 := hu
      have hu_18 : u ∈ plSolidTorus (1 / 8) := show plTorusDist u ≤ 1 / 8 by linarith
      have hx_bad : Ψ₁ u ∈ K_bad := ⟨Set.mem_image_of_mem _ hu_18, hny⟩
      have hle_min : plTorusDist (Ψ₁_inv (Ψ₁ u_min)) ≤ plTorusDist (Ψ₁_inv (Ψ₁ u)) :=
        hMin' (Ψ₁ u) hx_bad
      have hu_inv' : Ψ₁_inv (Ψ₁ u) = u := hPL₁.2.2.2.2.1 u (hSub_18_1 hu_18)
      rw [hu_inv, hu_inv'] at hle_min
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      refine ⟨1 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      by_contra hny
      have hx_bad : x ∈ K_bad := ⟨hx, hny⟩
      rw [hEmpty] at hx_bad
      exact hx_bad
  obtain ⟨δ₀, hδ₀, hNest_in₀⟩ := hExists_δ₀
  
  let K₂ : Set R3 := Ψ₂ '' plSolidTorus (1 / 4)
  let B_half : Set R3 := Φ.H 1 '' (Ψ₁ '' plTorusBdry (1 / 2))
  have hSub_14_1 : plSolidTorus (1 / 4) ⊆ plSolidTorus 1 := hTorusMono (by norm_num)
  have hSub_12_1 : plSolidTorus (1 / 2) ⊆ plSolidTorus 1 := hTorusMono (by norm_num)
  have hSub_bdry12_1 : plTorusBdry (1 / 2) ⊆ plSolidTorus 1 := by
    intro u hu
    change plTorusDist u ≤ 1
    have hEq : plTorusDist u = 1 / 2 := hu
    linarith
  have hCompact_K₂ : IsCompact K₂ :=
    (hCompactTorus (1 / 4) (by norm_num)).image_of_continuousOn (hPL₂.1.1.mono hSub_14_1)
  have hCompact_Bhalf : IsCompact B_half :=
    ((hCompactBdry (1 / 2) (by norm_num)).image_of_continuousOn
      (hPL₁.1.1.mono hSub_bdry12_1)).image hCont_Φ1
  have hNonempty_K₂ : K₂.Nonempty :=
    ⟨Ψ₂ u_base, Set.mem_image_of_mem _ (hCore_sub_torus (1 / 4) (by norm_num) hu_base_core)⟩
  let u_bdry : R3 := BraidClosure.mkR3 (5 / 2) 0 0
  have hu_bdry : u_bdry ∈ plTorusBdry (1 / 2) := by
    change max (|max (|(BraidClosure.mkR3 (5 / 2) 0 0) 0|)
      (|(BraidClosure.mkR3 (5 / 2) 0 0) 1|) - 2|) (|(BraidClosure.mkR3 (5 / 2) 0 0) 2|) = 1 / 2
    simp [BraidClosure.mkR3]
    norm_num
  have hNonempty_Bhalf : B_half.Nonempty :=
    ⟨Φ.H 1 (Ψ₁ u_bdry), Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hu_bdry)⟩
  obtain ⟨⟨y₀, z₀⟩, ⟨hy₀_mem, hz₀_mem⟩, hMin_dist⟩ :=
    (hCompact_K₂.prod hCompact_Bhalf).exists_isMinOn (hNonempty_K₂.prod hNonempty_Bhalf)
      continuous_dist.continuousOn
  have hMin_dist' : ∀ p ∈ K₂ ×ˢ B_half, dist y₀ z₀ ≤ dist p.1 p.2 :=
    isMinOn_iff.mp hMin_dist
  have hyz_ne : y₀ ≠ z₀ := by
    intro hEq
    have hy_U₂ : y₀ ∈ U₂ := hSubU₂ (Set.image_mono hSub_14_1 hy₀_mem)
    rcases hy_U₂ with ⟨_, ⟨u₁, hu₁, rfl⟩, hy_eq⟩
    rcases hz₀_mem with ⟨_, ⟨u₂, hu₂, rfl⟩, hz_eq⟩
    have hΦ_eq : Φ.H 1 (Ψ₁ u₁) = Φ.H 1 (Ψ₁ u₂) := by rw [hy_eq, hEq, hz_eq]
    have hΨ_eq : Ψ₁ u₁ = Ψ₁ u₂ := by
      calc Ψ₁ u₁ = Φ.Hinv 1 (Φ.H 1 (Ψ₁ u₁)) := (Φ.inv_left 1 _).symm
        _ = Φ.Hinv 1 (Φ.H 1 (Ψ₁ u₂)) := by rw [hΦ_eq]
        _ = Ψ₁ u₂ := Φ.inv_left 1 _
    have hu_eq : u₁ = u₂ :=
      hInj_Ψ₁ (hOpenSubTorus (by norm_num) hu₁) (hSub_bdry12_1 hu₂) hΨ_eq
    have hd1 : plTorusDist u₁ < 1 / 2 := hu₁
    have hd2 : plTorusDist u₂ = 1 / 2 := hu₂
    rw [hu_eq] at hd1
    linarith
  let ε₀ : ℝ := dist y₀ z₀ / 2
  have hdist_yz_pos : 0 < dist y₀ z₀ := dist_pos.mpr hyz_ne
  have hε₀ : 0 < ε₀ := by
    dsimp only [ε₀]
    linarith
  have hSep_ε₀ : ∀ y ∈ K₂, ∀ z ∈ B_half, 2 * ε₀ ≤ ‖y - z‖ := by
    intro y hy z hz
    have hle : dist y₀ z₀ ≤ dist y z := hMin_dist' (y, z) ⟨hy, hz⟩
    rw [← dist_eq_norm]
    dsimp only [ε₀]
    linarith
  
  let X_ext : Set R3 := closedCube3 R \ (Ψ₁ '' plOpenSolidTorus (1 / 2))
  let Z_fix : Set R3 := Ψ₁ '' plSolidTorus δ₀
  have hCompact_Xext : IsCompact X_ext :=
    (hCompactCube R).diff (hOpen₁ (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hSub_δ₀_1 : plSolidTorus δ₀ ⊆ plSolidTorus 1 :=
    hTorusMono (by linarith [hδ₀.2])
  have hCompact_Zfix : IsCompact Z_fix :=
    (hCompactTorus δ₀ (le_of_lt hδ₀.1)).image_of_continuousOn (hPL₁.1.1.mono hSub_δ₀_1)
  have hDisj_ext_fix : Disjoint X_ext Z_fix := by
    rw [Set.disjoint_left]
    intro x hx hx_fix
    exact hx.2 (Set.image_mono (hTorusSubOpen (by linarith [hδ₀.2])) hx_fix)
  obtain ⟨H_mid, H_mid_inv, E, hCont_H, hCont_Hinv, hLeft_H, hRight_H, hClose_H, hFix_H,
      hPA_ext, hContE, hInjE, hE0, hE1⟩ :=
    top_homeo_exterior_pl_approximation Φ X_ext Z_fix cells_ext hCompact_Xext hPart_ext₀
      hCompact_Zfix.isClosed hDisj_ext_fix ε₀ hε₀
  have hInj_H : Function.Injective H_mid :=
    Function.LeftInverse.injective hLeft_H
  have hEqOn_Zfix : Set.EqOn H_mid (Φ.H 1) Z_fix := fun x hx => hFix_H x hx
  have hCore_sub_Zfix : Ψ₁ '' plCoreSquare ⊆ Z_fix :=
    Set.image_mono (hCore_sub_torus δ₀ (le_of_lt hδ₀.1))
  have hCore_H : H_mid '' (Ψ₁ '' plCoreSquare) = Ψ₂ '' plCoreSquare := by
    rw [(hEqOn_Zfix.mono hCore_sub_Zfix).image_eq, hCore₁, hΦ1, hCore₂]
  have hNest_in : H_mid '' Z_fix ⊆ Ψ₂ '' plOpenSolidTorus (1 / 4) := by
    rw [hEqOn_Zfix.image_eq]
    exact hNest_in₀
  
  let O_in : Set R3 := H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2))
  let O_out : Set R3 := (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2)))ᶜ
  have hOin_eq : O_in = H_mid_inv ⁻¹' (Ψ₁ '' plOpenSolidTorus (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, hLeft_H x]
      exact hx
    · intro hy
      exact ⟨H_mid_inv y, hy, hRight_H y⟩
  have hOpen_Oin : IsOpen O_in := by
    rw [hOin_eq]
    exact (hOpen₁ (1 / 2) ⟨by norm_num, by norm_num⟩).preimage hCont_Hinv
  have hOpen_Oout : IsOpen O_out :=
    isOpen_compl_iff.mpr
      (((hCompactTorus (1 / 2) (by norm_num)).image_of_continuousOn
        (hPL₁.1.1.mono hSub_12_1)).image hCont_H).isClosed
  have hDisj_O : Disjoint O_in O_out := by
    rw [Set.disjoint_left]
    intro y hy hy_out
    exact hy_out (Set.image_mono (Set.image_mono (hOpenSubTorus le_rfl)) hy)
  have hK₂_union : K₂ ⊆ O_in ∪ O_out := by
    intro y hy
    by_cases hy_in12 : y ∈ H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))
    · left
      rcases hy_in12 with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu_le : plTorusDist u ≤ 1 / 2 := hu
      rcases lt_or_eq_of_le hu_le with hlt | heq
      · exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hlt)
      · exfalso
        have hu_b : u ∈ plTorusBdry (1 / 2) := heq
        have hz_b : Φ.H 1 (Ψ₁ u) ∈ B_half :=
          Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hu_b)
        have h1 : 2 * ε₀ ≤ ‖H_mid (Ψ₁ u) - Φ.H 1 (Ψ₁ u)‖ := hSep_ε₀ _ hy _ hz_b
        have h2 : ‖H_mid (Ψ₁ u) - Φ.H 1 (Ψ₁ u)‖ < ε₀ := hClose_H (Ψ₁ u)
        linarith
    · exact Or.inr hy_in12
  have hK₂_inter : (K₂ ∩ O_in).Nonempty := by
    refine ⟨H_mid (Ψ₁ u_base), ?_, ?_⟩
    · have hmem_core : H_mid (Ψ₁ u_base) ∈ H_mid '' (Ψ₁ '' plCoreSquare) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hu_base_core)
      rw [hCore_H] at hmem_core
      exact Set.image_mono (hCore_sub_torus (1 / 4) (by norm_num)) hmem_core
    · exact Set.mem_image_of_mem _
        (Set.mem_image_of_mem _ (hCore_sub_open (1 / 2) (by norm_num) hu_base_core))
  have hPreconn_K₂ : IsPreconnected K₂ :=
    hPreconnTorus.image Ψ₂ (hPL₂.1.1.mono hSub_14_1)
  have hNest_out : K₂ ⊆ O_in :=
    hPreconn_K₂.subset_left_of_subset_union hOpen_Oin hOpen_Oout hDisj_O hK₂_union hK₂_inter
  
  obtain ⟨ε₁, ε₂, m, F_shell, hε₁, hε₂, hPA_shell, hInj_shell, hImg_shell,
      hShell_out, hShell_in⟩ :=
    pl_torus_shell_core_alignment R hR Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPL₁ hSubCube₁ hOpen₁ hPL₂ hOpen₂
      δ₀ hδ₀ H_mid H_mid_inv hCont_H hCont_Hinv hLeft_H hRight_H hCore_H hNest_in hNest_out hPA_ext
  obtain ⟨F_core, hCore_formula, hPA_core, hInj_core, hImg_core, hBdry_core, hCore_core⟩ :=
    pl_solid_torus_framing_twists Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPL₁ hPL₂ ε₁ ε₂ m hε₁ hε₂
  
  let X_core : Set R3 := Ψ₁ '' plSolidTorus (1 / 4)
  let X_shell : Set R3 := Ψ₁ '' plTorusShell (1 / 4) (1 / 2)
  let F : R3 → R3 := fun x =>
    if x ∈ X_core then F_core x
    else if x ∈ Ψ₁ '' plOpenSolidTorus (1 / 2) then F_shell x
    else H_mid x
  have hSub_shell_1 : plTorusShell (1 / 4) (1 / 2) ⊆ plSolidTorus 1 :=
    fun _ hu => le_trans hu.2 (by norm_num)
  have hClosed_core : IsClosed X_core :=
    ((hCompactTorus (1 / 4) (by norm_num)).image_of_continuousOn
      (hPL₁.1.1.mono hSub_14_1)).isClosed
  have hClosed_shell : IsClosed X_shell :=
    ((hCompactShell (1 / 4) (1 / 2) (by norm_num)).image_of_continuousOn
      (hPL₁.1.1.mono hSub_shell_1)).isClosed
  have hClosed_ext : IsClosed X_ext := hCompact_Xext.isClosed
  have hEqOn_core : Set.EqOn F F_core X_core := by
    intro x hx
    dsimp only [F]
    simp only [hx, ↓reduceIte]
  have hEqOn_ext : Set.EqOn F H_mid X_ext := by
    intro x hx
    have hx_not_open : x ∉ Ψ₁ '' plOpenSolidTorus (1 / 2) := hx.2
    have hx_not_core : x ∉ X_core := fun hc =>
      hx_not_open (Set.image_mono (hTorusSubOpen (by norm_num)) hc)
    dsimp only [F]
    simp only [hx_not_core, hx_not_open, ↓reduceIte]
  have hEqOn_shell : Set.EqOn F F_shell X_shell := by
    rintro x ⟨u, hu, rfl⟩
    by_cases hc : Ψ₁ u ∈ X_core
    · dsimp only [F]
      simp only [hc, ↓reduceIte]
      rcases hc with ⟨v, hv, hEq⟩
      have huv : u = v := hInj_Ψ₁ (hSub_shell_1 hu) (hSub_14_1 hv) hEq.symm
      have hu_bdry : u ∈ plTorusBdry (1 / 4) := by
        change plTorusDist u = 1 / 4
        have hlo : 1 / 4 ≤ plTorusDist u := hu.1
        have hhi : plTorusDist v ≤ 1 / 4 := hv
        rw [← huv] at hhi
        linarith
      have hx_core_mem : Ψ₁ u ∈ X_core := ⟨v, hv, hEq⟩
      have hx_bdry_mem : Ψ₁ u ∈ Ψ₁ '' plTorusBdry (1 / 4) := Set.mem_image_of_mem _ hu_bdry
      rw [hCore_formula (Ψ₁ u) hx_core_mem, hShell_in (Ψ₁ u) hx_bdry_mem]
    · by_cases ho : Ψ₁ u ∈ Ψ₁ '' plOpenSolidTorus (1 / 2)
      · dsimp only [F]
        simp only [hc, ho, ↓reduceIte]
      · dsimp only [F]
        simp only [hc, ho, ↓reduceIte]
        have hu_bdry : u ∈ plTorusBdry (1 / 2) := by
          change plTorusDist u = 1 / 2
          rcases lt_or_eq_of_le hu.2 with hlt | heq
          · exfalso; exact ho (Set.mem_image_of_mem _ hlt)
          · exact heq
        exact (hShell_out (Ψ₁ u) (Set.mem_image_of_mem _ hu_bdry)).symm
  have hCoreUnionShell : X_core ∪ X_shell = Ψ₁ '' plSolidTorus (1 / 2) := by
    have hSetEq : plSolidTorus (1 / 4) ∪ plTorusShell (1 / 4) (1 / 2) = plSolidTorus (1 / 2) := by
      ext u
      simp only [plSolidTorus, plTorusShell, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro (h1 | ⟨_, h2⟩)
        · linarith
        · exact h2
      · intro h
        rcases le_total (plTorusDist u) (1 / 4) with hle | hge
        · exact Or.inl hle
        · exact Or.inr ⟨hge, h⟩
    rw [← Set.image_union, hSetEq]
  have hCubeUnion : closedCube3 R = (X_core ∪ X_shell) ∪ X_ext := by
    rw [hCoreUnionShell]
    ext x
    constructor
    · intro hx
      by_cases ho : x ∈ Ψ₁ '' plOpenSolidTorus (1 / 2)
      · exact Or.inl (Set.image_mono (hOpenSubTorus le_rfl) ho)
      · exact Or.inr ⟨hx, ho⟩
    · rintro (h_in | h_ext)
      · exact hOpenSubClosed R (hSubCube₁ (Set.image_mono hSub_12_1 h_in))
      · exact h_ext.1
  have hContF_core : ContinuousOn F X_core := hPA_core.1.congr hEqOn_core
  have hContF_shell : ContinuousOn F X_shell := hPA_shell.1.congr hEqOn_shell
  have hContF_ext : ContinuousOn F X_ext := hPA_ext.1.congr hEqOn_ext
  have hContF : ContinuousOn F (closedCube3 R) := by
    rw [hCubeUnion]
    exact (hContF_core.union_of_isClosed hContF_shell hClosed_core hClosed_shell).union_of_isClosed
      hContF_ext (hClosed_core.union hClosed_shell) hClosed_ext
  
  let radialScale : R3 → ℝ → R3 := fun u lam =>
    let M : ℝ := max (|u 0|) (|u 1|)
    let c : ℝ := (2 + lam * (M - 2)) / M
    BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)
  have hRadialProps : ∀ u : R3, plTorusDist u ≤ 1 / 2 →
      radialScale u 1 = u ∧
      Continuous (fun lam : ℝ => radialScale u lam) ∧
      (∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        plTorusDist (radialScale u lam) = lam * plTorusDist u ∧
        radialScale u lam ∈ plSolidTorus 1) := by
    intro u hu
    let M : ℝ := max (|u 0|) (|u 1|)
    have h1 : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp h1).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    refine ⟨?_, ?_, ?_⟩
    · ext i
      have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
        have hnum : 2 + (1 : ℝ) * (M - 2) = M := by ring
        rw [hnum, div_self hM_ne]
      fin_cases i
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
      · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [radialScale, BraidClosure.mkR3]
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact continuous_id.mul continuous_const
    · intro lam hlam
      rcases hlam with ⟨hlam_lo, hlam_hi⟩
      have hlam_nonneg : 0 ≤ lam := by linarith
      have hnum_pos : 0 < 2 + lam * (M - 2) := by
        have hM2_lo : -(1 / 2 : ℝ) ≤ M - 2 := by linarith [(abs_le.mp h1).1]
        nlinarith
      have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
      have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
      let c : ℝ := (2 + lam * (M - 2)) / M
      have hr0 : (radialScale u lam) 0 = c * u 0 := rfl
      have hr1 : (radialScale u lam) 1 = c * u 1 := rfl
      have hr2 : (radialScale u lam) 2 = lam * u 2 := rfl
      have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c, M]
        exact div_mul_cancel₀ _ hM_ne
      have hdist_eq : plTorusDist (radialScale u lam) = lam * plTorusDist u := by
        dsimp only [plTorusDist]
        rw [hr0, hr1, hr2, hmax_c]
        have hsub : 2 + lam * (M - 2) - 2 = lam * (M - 2) := by ring
        rw [hsub, abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
          ← mul_max_of_nonneg _ _ hlam_nonneg]
      refine ⟨hdist_eq, ?_⟩
      change plTorusDist (radialScale u lam) ≤ 1
      rw [hdist_eq]
      have hd_nonneg : 0 ≤ plTorusDist u := hTorus_nonneg u
      nlinarith
  have hDisj_intCore_shell : Disjoint (interior X_core) (interior X_shell) := by
    rw [Set.disjoint_left]
    intro x hx_core hx_shell
    rcases interior_subset hx_core with ⟨u, hu_core, rfl⟩
    rcases interior_subset hx_shell with ⟨v, hv_shell, hEq⟩
    have huv : u = v := hInj_Ψ₁ (hSub_14_1 hu_core) (hSub_shell_1 hv_shell) hEq.symm
    have hu_dist : plTorusDist u = 1 / 4 := by
      have h1 : plTorusDist u ≤ 1 / 4 := hu_core
      have h2 : 1 / 4 ≤ plTorusDist v := hv_shell.1
      rw [← huv] at h2
      linarith
    have hu_12 : plTorusDist u ≤ 1 / 2 := by linarith
    obtain ⟨hRad1, hRadCont, hRadIcc⟩ := hRadialProps u hu_12
    have hContOn_f : ContinuousOn (fun lam : ℝ => Ψ₁ (radialScale u lam))
        (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
      hPL₁.1.1.comp hRadCont.continuousOn (fun lam hlam => (hRadIcc lam hlam).2)
    have hContAt_f : ContinuousAt (fun lam : ℝ => Ψ₁ (radialScale u lam)) 1 :=
      hContOn_f.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hNhds : (fun lam : ℝ => Ψ₁ (radialScale u lam)) ⁻¹' (interior X_core) ∈ nhds (1 : ℝ) := by
      refine hContAt_f.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      rwa [hRad1]
    obtain ⟨ε_r, hε_r, hBall_r⟩ := Metric.mem_nhds_iff.mp hNhds
    let δ : ℝ := min (ε_r / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ ε_r / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    have hInBall : (1 : ℝ) + δ ∈ Metric.ball (1 : ℝ) ε_r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hInCore : Ψ₁ (radialScale u (1 + δ)) ∈ X_core :=
      interior_subset (hBall_r hInBall)
    rcases hInCore with ⟨w, hw, hw_eq⟩
    have h1δ_Icc : 1 + δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
    have hu'_eq_w : radialScale u (1 + δ) = w :=
      hInj_Ψ₁ (hRadIcc (1 + δ) h1δ_Icc).2 (hSub_14_1 hw) hw_eq.symm
    have hd_u' : plTorusDist (radialScale u (1 + δ)) = (1 + δ) * (1 / 4) := by
      rw [(hRadIcc (1 + δ) h1δ_Icc).1, hu_dist]
    have hd_w : plTorusDist w ≤ 1 / 4 := hw
    rw [← hu'_eq_w, hd_u'] at hd_w
    linarith
  have hDisj_intCS_ext : Disjoint (interior (X_core ∪ X_shell)) (interior X_ext) := by
    rw [Set.disjoint_left]
    intro x hx_cs hx_ext
    have hx_in12 : x ∈ Ψ₁ '' plSolidTorus (1 / 2) := by
      rw [← hCoreUnionShell]
      exact interior_subset hx_cs
    rcases hx_in12 with ⟨u, hu_12, rfl⟩
    have hu_12_le : plTorusDist u ≤ 1 / 2 := hu_12
    have hx_in_ext : Ψ₁ u ∈ X_ext := interior_subset hx_ext
    have hu_dist : plTorusDist u = 1 / 2 := by
      rcases lt_or_eq_of_le hu_12_le with hlt | heq
      · exfalso; exact hx_in_ext.2 (Set.mem_image_of_mem _ hlt)
      · exact heq
    obtain ⟨hRad1, hRadCont, hRadIcc⟩ := hRadialProps u hu_12
    have hContOn_f : ContinuousOn (fun lam : ℝ => Ψ₁ (radialScale u lam))
        (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
      hPL₁.1.1.comp hRadCont.continuousOn (fun lam hlam => (hRadIcc lam hlam).2)
    have hContAt_f : ContinuousAt (fun lam : ℝ => Ψ₁ (radialScale u lam)) 1 :=
      hContOn_f.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hNhds : (fun lam : ℝ => Ψ₁ (radialScale u lam)) ⁻¹' (interior X_ext) ∈ nhds (1 : ℝ) := by
      refine hContAt_f.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      rwa [hRad1]
    obtain ⟨ε_r, hε_r, hBall_r⟩ := Metric.mem_nhds_iff.mp hNhds
    let δ : ℝ := min (ε_r / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ ε_r / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    have hInBall : (1 : ℝ) - δ ∈ Metric.ball (1 : ℝ) ε_r := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub_eq : |(1 : ℝ) - δ - 1| = δ := by
        rw [show (1 : ℝ) - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      linarith
    have hInExt : Ψ₁ (radialScale u (1 - δ)) ∈ X_ext :=
      interior_subset (hBall_r hInBall)
    have h1δ_Icc : 1 - δ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
    have hd_lt : plTorusDist (radialScale u (1 - δ)) < 1 / 2 := by
      rw [(hRadIcc (1 - δ) h1δ_Icc).1, hu_dist]
      linarith
    exact hInExt.2 (Set.mem_image_of_mem _ hd_lt)
  
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hi_len : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩
  
  obtain ⟨cells_core, hPart_core, hAff_core⟩ := hPA_core.2
  obtain ⟨cells_shell, hPart_shell, hAff_shell⟩ := hPA_shell.2
  obtain ⟨cells_ext_H, hPart_ext_H, hAff_ext_H⟩ := hPA_ext.2
  have hPA_F : IsPiecewiseAffineMapOn (closedCube3 R) F := by
    refine ⟨hContF, cells_core ++ cells_shell ++ cells_ext_H, ?_, ?_⟩
    · rw [hCubeUnion]
      exact hAppendPart (hAppendPart hPart_core hPart_shell hDisj_intCore_shell)
        hPart_ext_H hDisj_intCS_ext
    · intro H hH
      rcases List.mem_append.mp hH with hCS | hExt
      · rcases List.mem_append.mp hCS with hC | hS
        · obtain ⟨A, hA⟩ := hAff_core H hC
          refine ⟨A, (hEqOn_core.mono ?_).trans hA⟩
          intro x hx
          dsimp only [X_core]
          rw [hPart_core.2.2]
          exact ⟨H, hC, hx⟩
        · obtain ⟨A, hA⟩ := hAff_shell H hS
          refine ⟨A, (hEqOn_shell.mono ?_).trans hA⟩
          intro x hx
          dsimp only [X_shell]
          rw [hPart_shell.2.2]
          exact ⟨H, hS, hx⟩
      · obtain ⟨A, hA⟩ := hAff_ext_H H hExt
        refine ⟨A, (hEqOn_ext.mono ?_).trans hA⟩
        intro x hx
        rw [hPart_ext_H.2.2]
        exact ⟨H, hExt, hx⟩
  
  have hShell_mid_props : ∀ x : R3, x ∉ X_core → x ∈ Ψ₁ '' plOpenSolidTorus (1 / 2) →
      x ∈ X_shell ∧ F_shell x ∈ O_in \ K₂ := by
    intro x hx_not_core hx_open
    rcases hx_open with ⟨u, hu_open, rfl⟩
    have hu_gt : 1 / 4 < plTorusDist u := by
      by_contra hle
      exact hx_not_core (Set.mem_image_of_mem _ (not_lt.mp hle))
    have hu_lt : plTorusDist u < 1 / 2 := hu_open
    have hu_shell : u ∈ plTorusShell (1 / 4) (1 / 2) := ⟨le_of_lt hu_gt, le_of_lt hu_lt⟩
    have hx_shell : Ψ₁ u ∈ X_shell := Set.mem_image_of_mem _ hu_shell
    have hFs_mem : F_shell (Ψ₁ u) ∈
        (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)) := by
      rw [← hImg_shell]
      exact Set.mem_image_of_mem _ hx_shell
    refine ⟨hx_shell, ?_, ?_⟩
    · rcases hFs_mem.1 with ⟨_, ⟨v, hv, rfl⟩, hEqH⟩
      have hv_le : plTorusDist v ≤ 1 / 2 := hv
      rcases lt_or_eq_of_le hv_le with hv_lt | hv_eq
      · rw [← hEqH]
        exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hv_lt)
      · exfalso
        have hv_bdry : v ∈ plTorusBdry (1 / 2) := hv_eq
        have hv_shell : v ∈ plTorusShell (1 / 4) (1 / 2) := ⟨by linarith, le_of_eq hv_eq⟩
        have hFs_v : F_shell (Ψ₁ v) = H_mid (Ψ₁ v) :=
          hShell_out (Ψ₁ v) (Set.mem_image_of_mem _ hv_bdry)
        have hFs_eq : F_shell (Ψ₁ u) = F_shell (Ψ₁ v) := by rw [← hEqH, hFs_v]
        have hΨ_eq : Ψ₁ u = Ψ₁ v :=
          hInj_shell hx_shell (Set.mem_image_of_mem _ hv_shell) hFs_eq
        have huv : u = v := hInj_Ψ₁ (hSub_shell_1 hu_shell) (hSub_shell_1 hv_shell) hΨ_eq
        rw [huv, hv_eq] at hu_lt
        linarith
    · intro hInK₂
      rcases hInK₂ with ⟨w, hw, hEqΨ₂⟩
      have hw_le : plTorusDist w ≤ 1 / 4 := hw
      rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
      · exact hFs_mem.2 (hEqΨ₂ ▸ Set.mem_image_of_mem _ hw_lt)
      · have hw_bdry : Ψ₂ w ∈ Ψ₂ '' plTorusBdry (1 / 4) := Set.mem_image_of_mem _ hw_eq
        rw [← hBdry_core] at hw_bdry
        rcases hw_bdry with ⟨_, ⟨q, hq_bdry, rfl⟩, hEqCore⟩
        have hq_dist : plTorusDist q = 1 / 4 := hq_bdry
        have hq_core : q ∈ plSolidTorus (1 / 4) := le_of_eq hq_dist
        have hq_shell : q ∈ plTorusShell (1 / 4) (1 / 2) := ⟨le_of_eq hq_dist.symm, by linarith⟩
        have hFc_eq_Fs : F_core (Ψ₁ q) = F_shell (Ψ₁ q) := by
          rw [hCore_formula (Ψ₁ q) (Set.mem_image_of_mem _ hq_core),
            hShell_in (Ψ₁ q) (Set.mem_image_of_mem _ hq_bdry)]
        have hFs_eq : F_shell (Ψ₁ q) = F_shell (Ψ₁ u) := by
          rw [← hFc_eq_Fs, hEqCore, hEqΨ₂]
        have hΨ_eq : Ψ₁ q = Ψ₁ u :=
          hInj_shell (Set.mem_image_of_mem _ hq_shell) hx_shell hFs_eq
        have hqu : q = u := hInj_Ψ₁ (hSub_shell_1 hq_shell) (hSub_shell_1 hu_shell) hΨ_eq
        rw [← hqu, hq_dist] at hu_gt
        linarith
  have hBranchTag : ∀ x ∈ closedCube3 R,
      (x ∈ X_core → F x ∈ K₂) ∧
      (x ∉ X_core → x ∈ Ψ₁ '' plOpenSolidTorus (1 / 2) → F x ∈ O_in \ K₂) ∧
      (x ∉ X_core → x ∉ Ψ₁ '' plOpenSolidTorus (1 / 2) → F x ∉ O_in) := by
    intro x _
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      dsimp only [F, K₂]
      simp only [hc, ↓reduceIte]
      rw [← hImg_core]
      exact Set.mem_image_of_mem _ hc
    · intro hnc ho
      dsimp only [F]
      simp only [hnc, ho, ↓reduceIte]
      exact (hShell_mid_props x hnc ho).2
    · intro hnc hno hInOin
      dsimp only [F] at hInOin
      simp only [hnc, hno, ↓reduceIte] at hInOin
      rcases hInOin with ⟨z, hz, hz_eq⟩
      have hxz : z = x := hInj_H hz_eq
      rw [hxz] at hz
      exact hno hz
  have hInjF : Set.InjOn F (closedCube3 R) := by
    intro x₁ hx₁ x₂ hx₂ hFeq
    obtain ⟨hB1_1, hB2_1, hB3_1⟩ := hBranchTag x₁ hx₁
    obtain ⟨hB1_2, hB2_2, hB3_2⟩ := hBranchTag x₂ hx₂
    by_cases hc₁ : x₁ ∈ X_core
    · have hy₁ : F x₁ ∈ K₂ := hB1_1 hc₁
      have hy₁_Oin : F x₁ ∈ O_in := hNest_out hy₁
      by_cases hc₂ : x₂ ∈ X_core
      · dsimp only [F] at hFeq
        simp only [hc₁, hc₂, ↓reduceIte] at hFeq
        exact hInj_core hc₁ hc₂ hFeq
      · exfalso
        by_cases ho₂ : x₂ ∈ Ψ₁ '' plOpenSolidTorus (1 / 2)
        · exact (hB2_2 hc₂ ho₂).2 (hFeq ▸ hy₁)
        · exact hB3_2 hc₂ ho₂ (hFeq ▸ hy₁_Oin)
    · by_cases ho₁ : x₁ ∈ Ψ₁ '' plOpenSolidTorus (1 / 2)
      · have hy₁ : F x₁ ∈ O_in \ K₂ := hB2_1 hc₁ ho₁
        by_cases hc₂ : x₂ ∈ X_core
        · exfalso; exact hy₁.2 (hFeq.symm ▸ hB1_2 hc₂)
        · by_cases ho₂ : x₂ ∈ Ψ₁ '' plOpenSolidTorus (1 / 2)
          · dsimp only [F] at hFeq
            simp only [hc₁, ho₁, hc₂, ho₂, ↓reduceIte] at hFeq
            exact hInj_shell (hShell_mid_props x₁ hc₁ ho₁).1
              (hShell_mid_props x₂ hc₂ ho₂).1 hFeq
          · exfalso; exact hB3_2 hc₂ ho₂ (hFeq ▸ hy₁.1)
      · have hy₁ : F x₁ ∉ O_in := hB3_1 hc₁ ho₁
        by_cases hc₂ : x₂ ∈ X_core
        · exfalso; exact hy₁ (hFeq.symm ▸ hNest_out (hB1_2 hc₂))
        · by_cases ho₂ : x₂ ∈ Ψ₁ '' plOpenSolidTorus (1 / 2)
          · exfalso; exact hy₁ (hFeq.symm ▸ (hB2_2 hc₂ ho₂).1)
          · dsimp only [F] at hFeq
            simp only [hc₁, ho₁, hc₂, ho₂, ↓reduceIte] at hFeq
            exact hInj_H hFeq
  
  have hF_image : F '' P₁.image = P₂.image := by
    have hP₁_sub_core : P₁.image ⊆ X_core := by
      rw [← hCore₁]
      exact Set.image_mono (hCore_sub_torus (1 / 4) (by norm_num))
    rw [(hEqOn_core.mono hP₁_sub_core).image_eq, ← hCore₁, hCore_core, hCore₂]
  
  cases cells_ext with
  | nil => exact absurd rfl hCells_ne
  | cons H₀ rest_cells =>
    obtain ⟨y_ext, hy_ext_int⟩ := hPart_ext₀.1 H₀ List.mem_cons_self
    have hy_ext : y_ext ∈ X_ext := by
      dsimp only [X_ext]
      rw [hPart_ext₀.2.2]
      exact ⟨H₀, List.mem_cons_self, interior_subset hy_ext_int⟩
    have hy_ext_set : y_ext ∈ {x : R3 | ∃ H ∈ cells_ext_H, x ∈ polyCellSet H} := by
      rwa [← hPart_ext_H.2.2]
    obtain ⟨H_base, hH_base_mem, _⟩ := hy_ext_set
    obtain ⟨x₀, hx₀_int⟩ := hPart_ext_H.1 H_base hH_base_mem
    obtain ⟨ε_b, hε_b, hBall_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    let r₀ : ℝ := ε_b / 2
    have hr₀ : 0 < r₀ := by
      dsimp only [r₀]
      linarith
    have hBall_in_Hbase : Metric.closedBall x₀ r₀ ⊆ polyCellSet H_base :=
      Set.Subset.trans (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith))
        (Set.Subset.trans hBall_sub interior_subset)
    have hBall_in_Xext : Metric.closedBall x₀ r₀ ⊆ X_ext := by
      intro x hx
      rw [hPart_ext_H.2.2]
      exact ⟨H_base, hH_base_mem, hBall_in_Hbase hx⟩
    have hBall_in_cube : Metric.closedBall x₀ r₀ ⊆ closedCube3 R :=
      fun x hx => (hBall_in_Xext hx).1
    obtain ⟨A₀, hA₀⟩ := hAff_ext_H H_base hH_base_mem
    have hEqBall : Set.EqOn F A₀ (Metric.closedBall x₀ r₀) :=
      (hEqOn_ext.mono hBall_in_Xext).trans (hA₀.mono hBall_in_Hbase)
    have hInjE_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Set.InjOn (fun x => E (s, x)) (Metric.closedBall x₀ r₀) :=
      fun s hs => (hInjE s hs).injOn
    have hE0_ball : ∀ x ∈ Metric.closedBall x₀ r₀, E (0, x) = x :=
      fun x _ => hE0 x
    have hE1_ball : ∀ x ∈ Metric.closedBall x₀ r₀, E (1, x) = F x :=
      fun x hx => (hE1 x).trans (hEqOn_ext (hBall_in_Xext hx)).symm
    exact ⟨F, cube_poly_cover_orient_preserving_pl_embed R hR F hInjF hPA_F
      x₀ r₀ hr₀ hBall_in_cube A₀ hEqBall E hContE hInjE_ball hE0_ball hE1_ball, hF_image⟩


theorem top_isotopic_pl_knots_delta_equiv (P₁ P₂ : PLKnot)
    (hSimple₁ : P₁.IsSimple)
    (hSimple₂ : P₂.IsSimple)
    (hTop : Set.UnorientedTopAmbIsotopic P₁.image P₂.image) :
    PLDeltaEquiv P₁ P₂ :=
by
  let S : ℝ := (P₁.vertices.map (fun v : R3 => ‖v‖)).sum
  let R : ℝ := S + 1
  have hListNonneg : ∀ x ∈ P₁.vertices.map (fun v : R3 => ‖v‖), (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact norm_nonneg v
  have hS_nonneg : 0 ≤ S := List.sum_nonneg hListNonneg
  have hR : 0 < R := by linarith
  have hInCube : P₁.image ⊆ openCube3 R := by
    rintro y ⟨t, ht, rfl⟩
    have hn3 : 3 ≤ P₁.vertices.length := P₁.three_le
    have hn_ne : P₁.vertices.length ≠ 0 := by omega
    have hn_pos : 0 < P₁.vertices.length := by omega
    have hn_rpos : (0 : ℝ) < (P₁.vertices.length : ℝ) := Nat.cast_pos.mpr hn_pos
    rcases ht with ⟨ht0, htn⟩
    have hdiv_nonneg : 0 ≤ t / (P₁.vertices.length : ℝ) := div_nonneg ht0 (le_of_lt hn_rpos)
    have hdiv_lt_one : t / (P₁.vertices.length : ℝ) < 1 := (div_lt_one hn_rpos).mpr htn
    have hfloor_div : Int.floor (t / (P₁.vertices.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨hdiv_nonneg, hdiv_lt_one⟩
    let s : ℝ := t - (P₁.vertices.length : ℝ) * (Int.floor (t / (P₁.vertices.length : ℝ)) : ℝ)
    have hs_eq : s = t := by
      dsimp only [s]
      rw [hfloor_div]
      ring
    have hs0 : 0 ≤ s := by linarith
    let k : ℕ := (Int.floor s).toNat
    have hfloor_s_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hk_int : (k : ℤ) = Int.floor s := Int.toNat_of_nonneg hfloor_s_nonneg
    have hk_real : (k : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk_int
    let α : ℝ := s - (k : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      rw [hk_real]
      linarith [Int.floor_le s]
    have hα1 : α < 1 := by
      dsimp only [α]
      rw [hk_real]
      linarith [Int.lt_floor_add_one s]
    have h1α0 : 0 ≤ 1 - α := by linarith
    let v₀ : R3 := P₁.vertices[k % P₁.vertices.length]'(Nat.mod_lt _ hn_pos)
    let v₁ : R3 := P₁.vertices[(k + 1) % P₁.vertices.length]'(Nat.mod_lt _ hn_pos)
    have hcurve_eq : plCurve P₁.vertices t = (1 - α) • v₀ + α • v₁ := by
      simp only [plCurve, hn_ne, ↓reduceDIte]
      rfl
    have hv₀_le : ‖v₀‖ ≤ S :=
      List.single_le_sum hListNonneg ‖v₀‖ (List.mem_map.mpr ⟨v₀, List.getElem_mem _, rfl⟩)
    have hv₁_le : ‖v₁‖ ≤ S :=
      List.single_le_sum hListNonneg ‖v₁‖ (List.mem_map.mpr ⟨v₁, List.getElem_mem _, rfl⟩)
    have hnorm_lt : ‖plCurve P₁.vertices t‖ < R := by
      rw [hcurve_eq]
      have htri : ‖(1 - α) • v₀ + α • v₁‖ ≤ (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
        calc ‖(1 - α) • v₀ + α • v₁‖
            ≤ ‖(1 - α) • v₀‖ + ‖α • v₁‖ := norm_add_le _ _
          _ = ‖1 - α‖ * ‖v₀‖ + ‖α‖ * ‖v₁‖ := by rw [norm_smul, norm_smul]
          _ = (1 - α) * ‖v₀‖ + α * ‖v₁‖ := by
              rw [Real.norm_of_nonneg h1α0, Real.norm_of_nonneg hα0]
      have hcomb : (1 - α) * ‖v₀‖ + α * ‖v₁‖ ≤ S := by
        calc (1 - α) * ‖v₀‖ + α * ‖v₁‖
            ≤ (1 - α) * S + α * S :=
              add_le_add (mul_le_mul_of_nonneg_left hv₀_le h1α0)
                (mul_le_mul_of_nonneg_left hv₁_le hα0)
          _ = S := by ring
      dsimp only [R]
      linarith
    intro i
    have hcoord : |plCurve P₁.vertices t i| ≤ ‖plCurve P₁.vertices t‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (plCurve P₁.vertices t) i
    exact lt_of_le_of_lt hcoord hnorm_lt
  obtain ⟨F, hPL, hF_img⟩ :=
    top_isotopic_to_orient_preserving_cube_pl_embed P₁ P₂ hSimple₁ hSimple₂ R hR hInCube hTop
  obtain ⟨P_small, Q_F, A₀, hSimple_small, hSimple_QF, hDet_A₀, hQF_img, hDelta_P1_small,
      hDelta_QF_map⟩ :=
    cube_pl_embed_reduces_to_single_affine P₁ hSimple₁ R hR hInCube F hPL
  obtain ⟨Q_small, hQ_verts, _, hDelta_small_A⟩ :=
    pl_gl3_pos_affine_delta_equiv P_small hSimple_small A₀ hDet_A₀
  have hDelta_QF_Qsmall : PLDeltaEquiv Q_F Q_small :=
    hDelta_QF_map Q_small hQ_verts
  have hDelta_QF_P2 : PLDeltaEquiv Q_F P₂ :=
    pl_same_image_delta_equiv Q_F P₂ hSimple_QF hSimple₂ (hQF_img.trans hF_img)
  have h12 : Relation.EqvGen PLDeltaStep P₁.vertices P_small.vertices := hDelta_P1_small.2.2
  have h23 : Relation.EqvGen PLDeltaStep P_small.vertices Q_small.vertices := hDelta_small_A.2.2
  have h34 : Relation.EqvGen PLDeltaStep Q_small.vertices Q_F.vertices :=
    Relation.EqvGen.symm _ _ hDelta_QF_Qsmall.2.2
  have h45 : Relation.EqvGen PLDeltaStep Q_F.vertices P₂.vertices := hDelta_QF_P2.2.2
  exact ⟨hSimple₁, hSimple₂,
    Relation.EqvGen.trans _ _ _ h12
      (Relation.EqvGen.trans _ _ _ h23
        (Relation.EqvGen.trans _ _ _ h34 h45))⟩


theorem conway_smooth_rep_represents_diagram (J : Knot)
    (hJ : conwayKnot.HasSmoothRepresentative J) :
    RepresentsDiagram J conwayDiagram :=
by
  have hTop_symm : ∀ {A B : Set R3},
      Set.UnorientedTopAmbIsotopic A B → Set.UnorientedTopAmbIsotopic B A := by
    rintro A B ⟨Φ, hΦ⟩
    refine ⟨{
      H := Φ.Hinv
      Hinv := Φ.H
      continuous := Φ.continuous_inv
      continuous_inv := Φ.continuous
      inv_left := Φ.inv_right
      inv_right := Φ.inv_left
      start := by
        funext x
        calc Φ.Hinv 0 x = Φ.Hinv 0 (Φ.H 0 x) := by rw [Φ.start]; rfl
          _ = x := Φ.inv_left 0 x
    }, ?_⟩
    rw [← hΦ, Set.image_image]
    simp only [Φ.inv_left 1, Set.image_id']
  have hTop_trans : ∀ {A B C : Set R3},
      Set.UnorientedTopAmbIsotopic A B →
      Set.UnorientedTopAmbIsotopic B C →
      Set.UnorientedTopAmbIsotopic A C := by
    rintro A B C ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩
    refine ⟨{
      H := fun t x => Φ₂.H t (Φ₁.H t x)
      Hinv := fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)
      continuous := by
        rw [show (Function.uncurry fun t x => Φ₂.H t (Φ₁.H t x)) =
          ((Function.uncurry Φ₂.H) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₁.H p)) from rfl]
        exact Φ₂.continuous.comp (continuous_fst.prodMk Φ₁.continuous)
      continuous_inv := by
        rw [show (Function.uncurry fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)) =
          ((Function.uncurry Φ₁.Hinv) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₂.Hinv p)) from rfl]
        exact Φ₁.continuous_inv.comp (continuous_fst.prodMk Φ₂.continuous_inv)
      inv_left := fun t x => by
        rw [Φ₂.inv_left, Φ₁.inv_left]
      inv_right := fun t z => by
        rw [Φ₁.inv_right, Φ₂.inv_right]
      start := by
        funext x
        simp [Φ₁.start, Φ₂.start]
    }, ?_⟩
    dsimp only
    rw [← Set.image_image, hΦ₁, hΦ₂]
  have hSmooth_trans : ∀ {A B C : Set R3},
      SmoothlyAmbIsotopicSet A B →
      SmoothlyAmbIsotopicSet B C →
      SmoothlyAmbIsotopicSet A C := by
    rintro A B C ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩
    refine ⟨{
      H := fun t x => Φ₂.H t (Φ₁.H t x)
      Hinv := fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)
      smooth := by
        rw [show (Function.uncurry fun t x => Φ₂.H t (Φ₁.H t x)) =
          ((Function.uncurry Φ₂.H) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₁.H p)) from rfl]
        exact Φ₂.smooth.comp (contDiff_fst.prodMk Φ₁.smooth)
      smooth_inv := by
        rw [show (Function.uncurry fun t z => Φ₁.Hinv t (Φ₂.Hinv t z)) =
          ((Function.uncurry Φ₁.Hinv) ∘ fun p : ℝ × R3 => (p.1, Function.uncurry Φ₂.Hinv p)) from rfl]
        exact Φ₁.smooth_inv.comp (contDiff_fst.prodMk Φ₂.smooth_inv)
      inv_left := fun t x => by
        rw [Φ₂.inv_left, Φ₁.inv_left]
      inv_right := fun t z => by
        rw [Φ₁.inv_right, Φ₂.inv_right]
      start := by
        funext x
        simp [Φ₁.start, Φ₂.start]
    }, ?_⟩
    dsimp only
    rw [← Set.image_image, hΦ₁, hΦ₂]
  obtain ⟨P_J, ε_J, K_J, hPJ_simple, hValid_J, hKJ_curve, hSmooth_JKJ, hTop_JPJ⟩ :=
    smooth_knot_isotopic_to_rounded_polygon J
  obtain ⟨hPlanar_simple, hValid_C, hTop_PlanarConway, Ctilde, hCtilde_curve, hProj⟩ :=
    planar_conway_model_and_projection
  have hTop_PJP : Set.UnorientedTopAmbIsotopic P_J.image planarConwayKnot.image :=
    hTop_trans (hTop_symm hTop_JPJ) (hTop_trans hJ (hTop_symm hTop_PlanarConway))
  have hDelta : PLDeltaEquiv P_J planarConwayKnot :=
    top_isotopic_pl_knots_delta_equiv P_J planarConwayKnot hPJ_simple hPlanar_simple hTop_PJP
  have hSmooth_KJC : SmoothlyAmbIsotopicSet (Set.range K_J.curve) (Set.range Ctilde.curve) :=
    pl_delta_equiv_rounded_smooth_isotopic P_J planarConwayKnot hDelta
      ε_J (1 / 16 : ℝ) hValid_J hValid_C K_J Ctilde hKJ_curve hCtilde_curve
  obtain ⟨Φ, hΦ⟩ := hSmooth_trans hSmooth_JKJ hSmooth_KJC
  exact ⟨Φ, Ctilde, hΦ, hProj⟩

