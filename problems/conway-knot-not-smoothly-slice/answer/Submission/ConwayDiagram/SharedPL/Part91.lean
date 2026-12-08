import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part61
import Submission.ConwayDiagram.SharedPL.Part90

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem square_interior_polygon_rel_homeo_and_separation (hWind : WindingEngineSpec)
    (hMeisters : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q ε tris ∧
        (ε = 1 →
          ∃ (uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
            ParabolaHomeoData Q tris uTris Φ))
    (P_2D : List (ℝ × ℝ))
    (hSimp : IsSimplePoly2D P_2D)
    (hInSq : ∀ p ∈ P_2D, |p.1| < 3 ∧ |p.2| < 3) :
    ∃ (D_int : Set (ℝ × ℝ)) (Ψ_2D : ℝ × ℝ → ℝ × ℝ) (goodCells : List BdryChartCell2D),
      polyEdgeSet2D P_2D ⊆ D_int ∧
      D_int ⊆ {p : ℝ × ℝ | |p.1| < 3 ∧ |p.2| < 3} ∧
      IsPreconnected (D_int \ polyEdgeSet2D P_2D) ∧
      (D_int \ polyEdgeSet2D P_2D).Nonempty ∧
      IsPreconnected (closedSquare2 3 \ D_int) ∧
      (-3, -3) ∈ closedSquare2 3 \ D_int ∧
      ContinuousOn Ψ_2D (closedSquare2 3) ∧
      Set.BijOn Ψ_2D (closedSquare2 3) (closedSquare2 3) ∧
      Ψ_2D '' closedSquare2 (3 / 2) = D_int ∧
      (∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) → Ψ_2D p = p) ∧
      (∀ c ∈ goodCells,
        (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty ∧
        0 < bdryChartCellDet c ∧
        ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ_2D p = bdryChartCellEval c p) ∧
      (∀ i j : Fin goodCells.length, i ≠ j →
        Disjoint (interior (bdryChartHalfPlaneSet goodCells[i].halfPlanes))
          (interior (bdryChartHalfPlaneSet goodCells[j].halfPlanes))) ∧
      (⋃ c ∈ goodCells, bdryChartHalfPlaneSet c.halfPlanes) = closedSquare2 3 :=
by
  classical
  
  obtain ⟨hBallConst, hRotFull, _⟩ := simple_poly_rot_and_head_chord_split hWind
  have hRotProps : ∀ (P : List (ℝ × ℝ)) (u : ℕ), u < P.length →
      (rotList2D P u).length = P.length ∧
      (IsSimplePoly2D P →
        IsSimplePoly2D (rotList2D P u) ∧
        polyEdgeSet2D (rotList2D P u) = polyEdgeSet2D P ∧
        ∀ x : ℝ × ℝ, wRay (rotList2D P u) x = wRay P x) :=
    fun P u hu => ⟨(hRotFull P u hu).1, (hRotFull P u hu).2.2.2⟩

  
  have hWitP : (∃ x₀ ∉ polyEdgeSet2D P_2D, wRay P_2D x₀ = 1) ∨
      (∃ x₀ ∉ polyEdgeSet2D P_2D, wRay P_2D x₀ = -1) := by
    obtain ⟨ε₀, tris₀, hTri₀, _⟩ := hMeisters P_2D hSimp
    have hε₀ : ε₀ = 1 ∨ ε₀ = -1 := hTri₀.1
    have hOut₀ := hTri₀.2.2.2.2.1
    have h0_P : 0 < P_2D.length := Nat.lt_of_lt_of_le (by decide : 0 < 3) hSimp.1
    obtain ⟨δ₀, hδ₀, hJumpδ⟩ := hWind.2.2.2.1 P_2D hSimp ⟨0, h0_P⟩
    obtain ⟨hp_plus, hp_minus, hJump⟩ :=
      hJumpδ (δ₀ / 2) (by linarith) (by linarith)
    have hw_plus := (hOut₀ _ hp_plus).2
    have hw_minus := (hOut₀ _ hp_minus).2
    have hEx : ∃ x₀ ∉ polyEdgeSet2D P_2D, wRay P_2D x₀ = ε₀ := by
      rcases hw_plus with hp0 | hpε
      · rcases hw_minus with hm0 | hmε
        · omega
        · exact ⟨_, hp_minus, hmε⟩
      · exact ⟨_, hp_plus, hpε⟩
    rcases hε₀ with rfl | rfl
    · exact Or.inl hEx
    · exact Or.inr hEx

  
  obtain ⟨hSubdivTgt, hModelProps⟩ := rel_sq_ccw_subdiv_and_model_poly hWind hRotProps
  obtain ⟨Q_tgt, d_max, hM6, hd2, hdM, hSimp_tgt, hEdges_tgt, hInSq_tgt,
      hWit_tgt, hSpan_tgt, hMin_tgt, hMax_tgt⟩ :=
    hSubdivTgt P_2D hSimp hInSq hWitP
  let M : ℕ := Q_tgt.length
  let Q_mod : List (ℝ × ℝ) := relSqModelPoly2D M d_max
  obtain ⟨hLen_mod, hSimp_mod, _, hInSq_mod, hOrigin_mod,
      hSpan_mod, hMin_mod, hMax_mod, hHull_mod⟩ :=
    hModelProps M d_max hM6 hd2 hdM
  have hWit_mod : ∃ x_in ∉ polyEdgeSet2D Q_mod, wRay Q_mod x_in = 1 :=
    ⟨(0, 0), hOrigin_mod.1, hOrigin_mod.2⟩

  
  obtain ⟨hBridgeReg, hSkelCompat⟩ :=
    rel_sq_three_region_bridge_partition_and_skel hWind hBallConst hRotProps
  have hM6_mod : 6 ≤ Q_mod.length := by rw [hLen_mod]; exact hM6
  have hdM_mod : d_max + 2 ≤ Q_mod.length := by rw [hLen_mod]; exact hdM
  obtain ⟨hRegProps₁, _, hTriPart₁⟩ :=
    hBridgeReg Q_mod d_max hM6_mod hd2 hdM_mod hSimp_mod hInSq_mod hWit_mod
      hSpan_mod hMin_mod hMax_mod
  obtain ⟨hRegProps₂, _, hTriPart₂⟩ :=
    hBridgeReg Q_tgt d_max hM6 hd2 hdM hSimp_tgt hInSq_tgt hWit_tgt
      hSpan_tgt hMin_tgt hMax_tgt
  let R₁ : Fin 3 → List (ℝ × ℝ) := relSqRegionPoly Q_mod d_max
  let R₂ : Fin 3 → List (ℝ × ℝ) := relSqRegionPoly Q_tgt d_max
  let skel := relSqSkelEdges2D Q_mod Q_tgt d_max
  obtain ⟨hSkelNe, hRegInSkel, hSkelEnd, hSkelOpen₁, hSkelOpen₂, _⟩ :=
    hSkelCompat Q_mod Q_tgt d_max hLen_mod hM6_mod hd2 hdM_mod hSimp_mod hSimp_tgt
      hInSq_mod hInSq_tgt hSpan_mod hMin_mod hMax_mod hSpan_tgt hMin_tgt hMax_tgt

  
  have hExMeist₁ : ∀ f : Fin 3,
      ∃ (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
        PolyTriangulationData (R₁ f) 1 tris ∧
        ParabolaHomeoData (R₁ f) tris uTris Φ := by
    intro f
    obtain ⟨_, _, hSimp_f, ⟨x_f, hx_ne, hx_w⟩⟩ := hRegProps₁ f
    obtain ⟨ε, tris, hTri, hIf1⟩ := hMeisters (R₁ f) hSimp_f
    have hε_eq : ε = 1 := by
      have hw_or := (hTri.2.2.2.2.1 x_f hx_ne).2
      rw [hx_w] at hw_or
      omega
    subst hε_eq
    obtain ⟨uTris, Φ, hParab⟩ := hIf1 rfl
    exact ⟨tris, uTris, Φ, hTri, hParab⟩
  have hExMeist₂ : ∀ f : Fin 3,
      ∃ (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
        PolyTriangulationData (R₂ f) 1 tris ∧
        ParabolaHomeoData (R₂ f) tris uTris Φ := by
    intro f
    obtain ⟨_, _, hSimp_f, ⟨x_f, hx_ne, hx_w⟩⟩ := hRegProps₂ f
    obtain ⟨ε, tris, hTri, hIf1⟩ := hMeisters (R₂ f) hSimp_f
    have hε_eq : ε = 1 := by
      have hw_or := (hTri.2.2.2.2.1 x_f hx_ne).2
      rw [hx_w] at hw_or
      omega
    subst hε_eq
    obtain ⟨uTris, Φ, hParab⟩ := hIf1 rfl
    exact ⟨tris, uTris, Φ, hTri, hParab⟩
  choose tris₁ uTris₁ Φ₁ hData₁ using hExMeist₁
  choose tris₂ uTris₂ Φ₂ hData₂ using hExMeist₂

  obtain ⟨_, hCov₁, hDisj₁⟩ := hTriPart₁ tris₁ (fun f => (hData₁ f).1)
  obtain ⟨hDint_inOpen, hCov₂, hDisj₂⟩ := hTriPart₂ tris₂ (fun f => (hData₂ f).1)
  let D_int : Set (ℝ × ℝ) := ⋃ t ∈ tris₂ 0, triHull2D t

  
  have hEdgeSubD : polyEdgeSet2D P_2D ⊆ D_int := by
    have hSub0 : polyEdgeSet2D (R₂ 0) ⊆ D_int := (hData₂ 0).1.2.2.2.1
    change polyEdgeSet2D Q_tgt ⊆ D_int at hSub0
    rwa [hEdges_tgt] at hSub0

  have hPuncInt : IsPreconnected (D_int \ polyEdgeSet2D P_2D) ∧
      (D_int \ polyEdgeSet2D P_2D).Nonempty := by
    refine (parabola_homeo_punctured_preconnected_and_tri_int
      (R₂ 0) (tris₂ 0) (uTris₂ 0) (Φ₂ 0) (hRegProps₂ 0).1 (hData₂ 0).2).2.1
      (polyEdgeSet2D P_2D) ?_
    change D_int ∩ polyEdgeSet2D P_2D ⊆ polyEdgeSet2D Q_tgt
    rw [hEdges_tgt]
    exact Set.inter_subset_right

  let outerS : List (ℝ × ℝ) := [(-3, 0), (-3, -3), (3, -3), (3, 0)]
  let outerN : List (ℝ × ℝ) := [(3, 0), (3, 3), (-3, 3), (-3, 0)]
  let northTail : List (ℝ × ℝ) → List (ℝ × ℝ) := fun Q =>
    match Q with | [] => [] | q₀ :: _ => (Q.drop d_max ++ [q₀]).reverse
  have hOutS_len : outerS.length = 4 := rfl
  have hOutN_len : outerN.length = 4 := rfl
  have hR1_1 : R₁ 1 = outerS ++ (Q_mod.take (d_max + 1)).reverse := rfl
  have hR2_1 : R₂ 1 = outerS ++ (Q_tgt.take (d_max + 1)).reverse := rfl
  have hR1_2 : R₁ 2 = outerN ++ northTail Q_mod := rfl
  have hR2_2 : R₂ 2 = outerN ++ northTail Q_tgt := rfl
  have hNorthTailPos : ∀ (Q : List (ℝ × ℝ)), 0 < Q.length → 0 < (northTail Q).length := by
    rintro (_ | ⟨q₀, qs⟩) h0
    · simp at h0
    · dsimp only [northTail]
      simp only [List.length_reverse, List.length_append, List.length_cons, List.length_nil]
      omega
  have hGetEqPrefix : ∀ {L A B : List (ℝ × ℝ)} (_hEq : L = A ++ B)
      (m : ℕ) (hmA : m < A.length) (hmL : m < L.length),
      L[m]'hmL = A[m]'hmA := by
    rintro _ A B rfl m hmA _hmL
    exact List.getElem_append_left hmA
  have hGetIdx : ∀ (L : List (ℝ × ℝ)) {i j : ℕ} (_hij : i = j)
      (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
    rintro L i _ rfl _hi _hj
    rfl

  have hPreconnExt : IsPreconnected (closedSquare2 3 \ D_int) := by
    let D₂ : Fin 3 → Set (ℝ × ℝ) := fun f => ⋃ t ∈ tris₂ f, triHull2D t
    have hPre₁ : IsPreconnected (D₂ 1 \ D_int) := by
      refine ((parabola_homeo_punctured_preconnected_and_tri_int
        (R₂ 1) (tris₂ 1) (uTris₂ 1) (Φ₂ 1) (hRegProps₂ 1).1 (hData₂ 1).2).2.1 D_int ?_).1
      exact Set.Subset.trans (hDisj₂ 1 0 (by decide)) Set.inter_subset_left
    have hPre₂ : IsPreconnected (D₂ 2 \ D_int) := by
      refine ((parabola_homeo_punctured_preconnected_and_tri_int
        (R₂ 2) (tris₂ 2) (uTris₂ 2) (Φ₂ 2) (hRegProps₂ 2).1 (hData₂ 2).2).2.1 D_int ?_).1
      exact Set.Subset.trans (hDisj₂ 2 0 (by decide)) Set.inter_subset_left
    let p_W : ℝ × ℝ := (-3, 0)
    have hpW_not_D : p_W ∉ D_int := by
      intro hp
      have hlt := (hDint_inOpen hp).1
      dsimp only [p_W] at hlt
      norm_num at hlt
    have hpW_D1 : p_W ∈ D₂ 1 := by
      apply (hData₂ 1).1.2.2.2.1
      have h0_1 : 0 < (R₂ 1).length := by
        rw [hR2_1, List.length_append, hOutS_len]
        omega
      have hget0 : (R₂ 1)[0]'h0_1 = p_W := by
        rw [hGetEqPrefix hR2_1 0 (by omega : 0 < outerS.length) h0_1]
        rfl
      refine Set.mem_iUnion.mpr ⟨⟨0, h0_1⟩, ?_⟩
      dsimp only
      rw [hget0]
      exact left_mem_segment ℝ _ _
    have hpW_D2 : p_W ∈ D₂ 2 := by
      apply (hData₂ 2).1.2.2.2.1
      have h3_2 : 3 < (R₂ 2).length := by
        rw [hR2_2, List.length_append, hOutN_len]
        omega
      have hget3 : (R₂ 2)[3]'h3_2 = p_W := by
        rw [hGetEqPrefix hR2_2 3 (by omega : 3 < outerN.length) h3_2]
        rfl
      refine Set.mem_iUnion.mpr ⟨⟨3, h3_2⟩, ?_⟩
      dsimp only
      rw [hget3]
      exact left_mem_segment ℝ _ _
    have hUnionEq : (D₂ 1 \ D_int) ∪ (D₂ 2 \ D_int) = closedSquare2 3 \ D_int := by
      ext x
      constructor
      · rintro (⟨hx1, hxn⟩ | ⟨hx2, hxn⟩)
        · refine ⟨?_, hxn⟩
          rw [← hCov₂]
          exact Set.mem_iUnion.mpr ⟨1, hx1⟩
        · refine ⟨?_, hxn⟩
          rw [← hCov₂]
          exact Set.mem_iUnion.mpr ⟨2, hx2⟩
      · rintro ⟨hx_sq, hxn⟩
        rw [← hCov₂] at hx_sq
        rcases Set.mem_iUnion.mp hx_sq with ⟨f, hxf⟩
        fin_cases f
        · exact absurd hxf hxn
        · exact Or.inl ⟨hxf, hxn⟩
        · exact Or.inr ⟨hxf, hxn⟩
    rw [← hUnionEq]
    exact hPre₁.union p_W ⟨hpW_D1, hpW_not_D⟩ ⟨hpW_D2, hpW_not_D⟩ hPre₂

  have hCornerExt : ((-3 : ℝ), (-3 : ℝ)) ∈ closedSquare2 3 \ D_int := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    intro hc
    have hlt := (hDint_inOpen hc).1
    norm_num at hlt

  
  have hRegsForPaste : ∀ f : Fin 3,
      ∃ hlen : (R₁ f).length = (R₂ f).length,
        PolyTriangulationData (R₁ f) 1 (tris₁ f) ∧
        PolyTriangulationData (R₂ f) 1 (tris₂ f) ∧
        ParabolaHomeoData (R₁ f) (tris₁ f) (uTris₁ f) (Φ₁ f) ∧
        ParabolaHomeoData (R₂ f) (tris₂ f) (uTris₂ f) (Φ₂ f) ∧
        (∀ t ∈ tris₁ f, Disjoint (triInt2D t) (polyEdgeSet2D (R₁ f))) ∧
        (∀ k : Fin (tris₂ f).length, ∀ hk : k.val < (uTris₂ f).length,
          Φ₂ f '' triInt2D ((uTris₂ f)[k.val]'hk) = triInt2D ((tris₂ f)[k.val]'k.isLt)) ∧
        ∀ i : Fin (R₁ f).length,
          let i1 := (i.val + 1) % (R₁ f).length
          let a₁ := (R₁ f)[i.val]'i.isLt
          let b₁ := (R₁ f)[i1]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let a₂ := (R₂ f)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen)
          let b₂ := (R₂ f)[i1]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen)
          (((a₁, b₁), (a₂, b₂)) ∈ skel ∨ ((b₁, a₁), (b₂, a₂)) ∈ skel) := by
    intro f
    obtain ⟨hlen, hInSkel⟩ := hRegInSkel f
    have hTriInt₁ := (parabola_homeo_punctured_preconnected_and_tri_int
      (R₁ f) (tris₁ f) (uTris₁ f) (Φ₁ f) (hRegProps₁ f).1 (hData₁ f).2).2.2
    have hTriInt₂ := (parabola_homeo_punctured_preconnected_and_tri_int
      (R₂ f) (tris₂ f) (uTris₂ f) (Φ₂ f) (hRegProps₂ f).1 (hData₂ f).2).2.2
    refine ⟨hlen, (hData₁ f).1, (hData₂ f).1, (hData₁ f).2, (hData₂ f).2, ?_, ?_, hInSkel⟩
    · intro t ht
      rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
      have hku : k < (uTris₁ f).length := by
        rw [(hData₁ f).2.1]
        exact hk
      exact (hTriInt₁ ⟨k, hk⟩ hku).2
    · intro k hk
      exact (hTriInt₂ k hk).1

  obtain ⟨Ψ_2D, goodCells, hCont_Ψ, hBij_Ψ, hImg0, hEdgeAff, hGoodProps, hGoodDisj, hGoodCov⟩ :=
    paste_three_parabola_regions_to_good_cells R₁ R₂ tris₁ uTris₁ tris₂ uTris₂ Φ₁ Φ₂ skel
      hSkelNe hSkelEnd hSkelOpen₁ hSkelOpen₂ hRegsForPaste hCov₁ hCov₂ hDisj₁ hDisj₂

  have hImgSq : Ψ_2D '' closedSquare2 (3 / 2) = D_int := by
    have hDom0 : (⋃ t ∈ tris₁ 0, triHull2D t) = closedSquare2 (3 / 2) :=
      hHull_mod (tris₁ 0) (hData₁ 0).1
    rwa [hDom0] at hImg0

  
  have hIdBdry : ∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) → Ψ_2D p = p := by
    obtain ⟨hlen₁, _⟩ := hRegInSkel 1
    obtain ⟨hlen₂, _⟩ := hRegInSkel 2
    have hLen4_S : 4 < (R₁ 1).length := by
      rw [hR1_1, List.length_append, hOutS_len, List.length_reverse, List.length_take]
      omega
    have hLen4_N : 4 < (R₁ 2).length := by
      have hpos : 0 < (northTail Q_mod).length := hNorthTailPos Q_mod (by omega)
      rw [hR1_2, List.length_append, hOutN_len]
      omega
    have hFixS : ∀ (m : ℕ) (hm3 : m < 3), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Ψ_2D ((1 - α) • outerS[m]'(by omega) + α • outerS[m + 1]'(by omega)) =
          (1 - α) • outerS[m]'(by omega) + α • outerS[m + 1]'(by omega) := by
      intro m hm3 α hα
      have hm_lt : m < (R₁ 1).length := by omega
      have hEq := hEdgeAff 1 ⟨m, hm_lt⟩ hlen₁ α hα
      dsimp only at hEq
      have hmod : (m + 1) % (R₁ 1).length = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hm1_lt : (m + 1) % (R₁ 1).length < outerS.length := by omega
      have h1a : (R₁ 1)[(m + 1) % (R₁ 1).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt)) =
          outerS[m + 1]'(by omega) := by
        rw [hGetEqPrefix hR1_1 _ hm1_lt]
        exact hGetIdx outerS hmod hm1_lt (by omega)
      have h2a : (R₂ 1)[(m + 1) % (R₁ 1).length]'(Nat.lt_of_lt_of_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt)) hlen₁) =
          outerS[m + 1]'(by omega) := by
        rw [hGetEqPrefix hR2_1 _ hm1_lt]
        exact hGetIdx outerS hmod hm1_lt (by omega)
      rw [hGetEqPrefix hR1_1 m (by omega) hm_lt, h1a,
        hGetEqPrefix hR2_1 m (by omega) (Nat.lt_of_lt_of_eq hm_lt hlen₁), h2a] at hEq
      exact hEq
    have hFixN : ∀ (m : ℕ) (hm3 : m < 3), ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Ψ_2D ((1 - α) • outerN[m]'(by omega) + α • outerN[m + 1]'(by omega)) =
          (1 - α) • outerN[m]'(by omega) + α • outerN[m + 1]'(by omega) := by
      intro m hm3 α hα
      have hm_lt : m < (R₁ 2).length := by omega
      have hEq := hEdgeAff 2 ⟨m, hm_lt⟩ hlen₂ α hα
      dsimp only at hEq
      have hmod : (m + 1) % (R₁ 2).length = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hm1_lt : (m + 1) % (R₁ 2).length < outerN.length := by omega
      have h1a : (R₁ 2)[(m + 1) % (R₁ 2).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt)) =
          outerN[m + 1]'(by omega) := by
        rw [hGetEqPrefix hR1_2 _ hm1_lt]
        exact hGetIdx outerN hmod hm1_lt (by omega)
      have h2a : (R₂ 2)[(m + 1) % (R₁ 2).length]'(Nat.lt_of_lt_of_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt)) hlen₂) =
          outerN[m + 1]'(by omega) := by
        rw [hGetEqPrefix hR2_2 _ hm1_lt]
        exact hGetIdx outerN hmod hm1_lt (by omega)
      rw [hGetEqPrefix hR1_2 m (by omega) hm_lt, h1a,
        hGetEqPrefix hR2_2 m (by omega) (Nat.lt_of_lt_of_eq hm_lt hlen₂), h2a] at hEq
      exact hEq
    rintro ⟨x, y⟩ ⟨hx_abs, hy_abs⟩ hbdry
    rcases abs_le.mp hx_abs with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
    dsimp only at hx_lo hx_hi hy_lo hy_hi hbdry
    rcases hbdry with hx_eq | hy_eq
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).mp hx_eq with rfl | rfl
      · rcases le_total y 0 with hy0 | hy0
        · have hpt : ((3 : ℝ), y) =
              (1 - (y + 3) / 3) • outerS[2]'(by decide) +
                ((y + 3) / 3) • outerS[3]'(by decide) := by
            dsimp only [outerS]
            ext <;> dsimp <;> ring
          rw [hpt]
          exact hFixS 2 (by decide) ((y + 3) / 3) ⟨by linarith, by linarith⟩
        · have hpt : ((3 : ℝ), y) =
              (1 - y / 3) • outerN[0]'(by decide) +
                (y / 3) • outerN[1]'(by decide) := by
            dsimp only [outerN]
            ext <;> dsimp <;> ring
          rw [hpt]
          exact hFixN 0 (by decide) (y / 3) ⟨by linarith, by linarith⟩
      · rcases le_total y 0 with hy0 | hy0
        · have hpt : ((-3 : ℝ), y) =
              (1 - (-y / 3)) • outerS[0]'(by decide) +
                (-y / 3) • outerS[1]'(by decide) := by
            dsimp only [outerS]
            ext <;> dsimp <;> ring
          rw [hpt]
          exact hFixS 0 (by decide) (-y / 3) ⟨by linarith, by linarith⟩
        · have hpt : ((-3 : ℝ), y) =
              (1 - (3 - y) / 3) • outerN[2]'(by decide) +
                ((3 - y) / 3) • outerN[3]'(by decide) := by
            dsimp only [outerN]
            ext <;> dsimp <;> ring
          rw [hpt]
          exact hFixN 2 (by decide) ((3 - y) / 3) ⟨by linarith, by linarith⟩
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).mp hy_eq with rfl | rfl
      · have hpt : (x, (3 : ℝ)) =
            (1 - (3 - x) / 6) • outerN[1]'(by decide) +
              ((3 - x) / 6) • outerN[2]'(by decide) := by
          dsimp only [outerN]
          ext <;> dsimp <;> ring
        rw [hpt]
        exact hFixN 1 (by decide) ((3 - x) / 6) ⟨by linarith, by linarith⟩
      · have hpt : (x, (-3 : ℝ)) =
            (1 - (x + 3) / 6) • outerS[1]'(by decide) +
              ((x + 3) / 6) • outerS[2]'(by decide) := by
          dsimp only [outerS]
          ext <;> dsimp <;> ring
        rw [hpt]
        exact hFixS 1 (by decide) ((x + 3) / 6) ⟨by linarith, by linarith⟩

  exact ⟨D_int, Ψ_2D, goodCells,
    hEdgeSubD, hDint_inOpen, hPuncInt.1, hPuncInt.2, hPreconnExt, hCornerExt,
    hCont_Ψ, hBij_Ψ, hImgSq, hIdBdry, hGoodProps, hGoodDisj, hGoodCov⟩


theorem pole_square_recentering_pl_homeo (hLat : pcut_GlobalPALatticeSpec)
    (k_pole : Fin 3) (σ_pole c₀ c₁ r_p : ℝ)
    (hσ : σ_pole = 1 ∨ σ_pole = -1)
    (hr : 0 < r_p)
    (hc₀ : |c₀| + r_p < 1)
    (hc₁ : |c₁| + r_p < 1) :
    ∃ (Θ Θ_inv : R3 → R3) (planes_Θ : List (R3 × ℝ)),
      IsPLHomeoOn (closedCube3 1) (closedCube3 1) Θ Θ_inv ∧
      (∀ x : R3, Θ_inv (Θ x) = x ∧ Θ (Θ_inv x) = x) ∧
      (∀ x : R3, bdryCubeNorm (Θ x) = bdryCubeNorm x ∧ bdryCubeNorm (Θ_inv x) = bdryCubeNorm x) ∧
      (∀ x : R3, ∀ r : ℝ, 0 ≤ r → Θ (r • x) = r • Θ x ∧ Θ_inv (r • x) = r • Θ_inv x) ∧
      (∀ q ∈ plCubeBdry 1,
        q ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p ↔
          Θ_inv q ∈ bdryPoleSquare 2 (-1) 0 0 (1 / 2)) ∧
      (∀ q ∈ plCubeBdry 1,
        q ∈ bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p ↔
          Θ_inv q ∈ bdryOpenPoleSquare 2 (-1) 0 0 (1 / 2)) ∧
      (k_pole = 2 ∧ σ_pole = -1 ∧ c₀ = 0 ∧ c₁ = 0 ∧ r_p = 1 / 2 →
        ∀ x : R3, Θ x = x ∧ Θ_inv x = x) ∧
      (∀ C : Set R3, C ⊆ closedCube3 1 → Convex ℝ C →
        (∀ p ∈ planes_Θ, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ A : R3 →ᵃ[ℝ] R3, 0 < LinearMap.det A.linear ∧ Set.EqOn Θ_inv A C) :=
by
  
  
  
  have hMkR3_coords : ∀ a b d : ℝ,
      (BraidClosure.mkR3 a b d) 0 = a ∧
      (BraidClosure.mkR3 a b d) 1 = b ∧
      (BraidClosure.mkR3 a b d) 2 = d := by
    intro a b d
    simp [BraidClosure.mkR3]

  have hEqMkR3 : ∀ z : R3, BraidClosure.mkR3 (z 0) (z 1) (z 2) = z := by
    intro z
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]

  have hInnerMk : ∀ (a b d : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a b d) y = a * y 0 + b * y 1 + d * y 2 := by
    intro a b d y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hCube_iff : ∀ z : R3, z ∈ closedCube3 1 ↔ bdryCubeNorm z ≤ 1 := by
    intro z
    constructor
    · intro hz
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) h

  have hOpenCube_iff : ∀ z : R3, z ∈ openCube3 1 ↔ bdryCubeNorm z < 1 := by
    intro z
    constructor
    · intro hz
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_max_right _ _) h

  have hBdryCube_iff : ∀ z : R3, z ∈ plCubeBdry 1 ↔ bdryCubeNorm z = 1 := by
    intro z
    rw [plCubeBdry, Set.mem_sdiff, hCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  have hNorm_nonneg : ∀ z : R3, 0 ≤ bdryCubeNorm z :=
    fun z => le_trans (abs_nonneg (z 2)) (le_max_right _ _)

  have hNorm_coord_le : ∀ (z : R3) (i : Fin 3), |z i| ≤ bdryCubeNorm z := by
    intro z i
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _

  have hNorm_achieve : ∀ z : R3,
      |z 0| = bdryCubeNorm z ∨ |z 1| = bdryCubeNorm z ∨ |z 2| = bdryCubeNorm z := by
    intro z
    dsimp only [bdryCubeNorm]
    rcases max_choice (max (|z 0|) (|z 1|)) (|z 2|) with h01 | h2
    · rw [h01]
      rcases max_choice (|z 0|) (|z 1|) with h0 | h1
      · exact Or.inl h0.symm
      · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr h2.symm)

  have hAbs_eq_or : ∀ {u R : ℝ}, |u| = R → u = R ∨ u = -R := by
    intro u R h
    rcases le_total 0 u with hu | hu
    · left; linarith [abs_of_nonneg hu]
    · right; linarith [abs_of_nonpos hu]

  have hNorm_smul : ∀ (r : ℝ), 0 ≤ r → ∀ z : R3,
      bdryCubeNorm (r • z) = r * bdryCubeNorm z := by
    intro r hr0 z
    have hcoord : ∀ i : Fin 3, |(r • z) i| = r * |z i| := by
      intro i
      change |r * z i| = r * |z i|
      rw [abs_mul, abs_of_nonneg hr0]
    dsimp only [bdryCubeNorm]
    rw [hcoord 0, hcoord 1, hcoord 2,
      ← mul_max_of_nonneg (|z 0|) (|z 1|) hr0,
      ← mul_max_of_nonneg (max (|z 0|) (|z 1|)) (|z 2|) hr0]

  let mkLin3 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (R3 →ₗ[ℝ] R3) :=
    fun m00 m01 m02 m10 m11 m12 m20 m21 m22 => {
      toFun := fun x => BraidClosure.mkR3
        (m00 * x 0 + m01 * x 1 + m02 * x 2)
        (m10 * x 0 + m11 * x 1 + m12 * x 2)
        (m20 * x 0 + m21 * x 1 + m22 * x 2)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
    }

  have hDet_mkLin3 : ∀ m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℝ,
      LinearMap.det (mkLin3 m00 m01 m02 m10 m11 m12 m20 m21 m22) =
        m00 * (m11 * m22 - m12 * m21) -
        m01 * (m10 * m22 - m12 * m20) +
        m02 * (m10 * m21 - m11 * m20) := by
    intro m00 m01 m02 m10 m11 m12 m20 m21 m22
    let b := PiLp.basisFun 2 ℝ (Fin 3)
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    simp [b, LinearMap.toMatrix_apply, PiLp.basisFun_apply, PiLp.basisFun_repr,
      mkLin3, BraidClosure.mkR3]
    ring

  
  
  
  have hMax_cab : ∀ a b c : ℝ, max (max c a) b = max (max a b) c := by
    intro a b c
    rw [max_comm c a, max_assoc, max_comm c b, ← max_assoc]
  have hMax_bca : ∀ a b c : ℝ, max (max b c) a = max (max a b) c := by
    intro a b c
    rw [max_comm (max b c) a, ← max_assoc]
  have hMax_acb : ∀ a b c : ℝ, max (max a c) b = max (max a b) c := by
    intro a b c
    rw [max_assoc, max_comm c b, ← max_assoc]

  have hSO3 : ∃ (P P_inv : R3 →ₗ[ℝ] R3) (s_sign : ℝ),
      (s_sign = 1 ∨ s_sign = -1) ∧
      (∀ x : R3, P_inv (P x) = x ∧ P (P_inv x) = x) ∧
      (∀ n q : R3, inner ℝ (P n) q = inner ℝ n (P_inv q)) ∧
      (∀ x : R3, bdryCubeNorm (P x) = bdryCubeNorm x ∧ bdryCubeNorm (P_inv x) = bdryCubeNorm x) ∧
      LinearMap.det P_inv = 1 ∧
      (k_pole = 2 ∧ σ_pole = -1 → s_sign = 1 ∧ ∀ x : R3, P x = x ∧ P_inv x = x) ∧
      (∀ q ∈ plCubeBdry 1,
        (q ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p ↔
          P_inv q ∈ bdryPoleSquare 2 (-1) (s_sign * c₀) c₁ r_p) ∧
        (q ∈ bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p ↔
          P_inv q ∈ bdryOpenPoleSquare 2 (-1) (s_sign * c₀) c₁ r_p)) := by
    fin_cases k_pole <;> rcases hσ with rfl | rfl
    · 
      let P := mkLin3 0 0 (-1) (-1) 0 0 0 1 0
      let P_inv := mkLin3 0 (-1) 0 0 0 1 (-1) 0 0
      have hNormP : ∀ x : R3,
          bdryCubeNorm (P x) = bdryCubeNorm x ∧ bdryCubeNorm (P_inv x) = bdryCubeNorm x := by
        intro x
        constructor
        · dsimp only [bdryCubeNorm, P, mkLin3]
          simp [BraidClosure.mkR3, abs_neg]
          exact hMax_cab _ _ _
        · dsimp only [bdryCubeNorm, P_inv, mkLin3]
          simp [BraidClosure.mkR3, abs_neg]
          exact hMax_bca _ _ _
      refine ⟨P, P_inv, -1, Or.inr rfl, ?_, ?_, hNormP, ?_, ?_, ?_⟩
      · intro x; constructor <;> (ext i; fin_cases i <;> simp [P, P_inv, mkLin3, BraidClosure.mkR3])
      · intro n q
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [P, P_inv, mkLin3, BraidClosure.mkR3]; ring
      · dsimp only [P_inv]; rw [hDet_mkLin3]; norm_num
      · rintro ⟨h, _⟩; exact absurd (congrArg Fin.val h) (by decide)
      · intro q hq
        have hPq : P_inv q ∈ plCubeBdry 1 := by
          rw [hBdryCube_iff, (hNormP q).2, ← hBdryCube_iff]; exact hq
        have hP2 : (P_inv q) 2 = -1 ↔ q 0 = 1 := by
          have hc : (P_inv q) 2 = -q 0 := by simp [P_inv, mkLin3, BraidClosure.mkR3]
          rw [hc]; constructor <;> intro h <;> linarith
        have hAbs0 : |(bdryFaceProj 2 (P_inv q)).1 - (-1 * c₀)| = |(bdryFaceProj 0 q).1 - c₀| := by
          have hc : (bdryFaceProj 2 (P_inv q)).1 = -q 1 := by
            simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
          have hc' : (bdryFaceProj 0 q).1 = q 1 := rfl
          rw [hc, hc', show -q 1 - -1 * c₀ = -(q 1 - c₀) by ring, abs_neg]
        have hAbs1 : |(bdryFaceProj 2 (P_inv q)).2 - c₁| = |(bdryFaceProj 0 q).2 - c₁| := by
          simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
        simp only [bdryPoleSquare, bdryOpenPoleSquare, Set.mem_ofPred_eq]
        rw [hP2, hAbs0, hAbs1]
        exact ⟨⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩,
          ⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩⟩
    · 
      let P := mkLin3 0 0 1 1 0 0 0 1 0
      let P_inv := mkLin3 0 1 0 0 0 1 1 0 0
      have hNormP : ∀ x : R3,
          bdryCubeNorm (P x) = bdryCubeNorm x ∧ bdryCubeNorm (P_inv x) = bdryCubeNorm x := by
        intro x
        constructor
        · dsimp only [bdryCubeNorm, P, mkLin3]
          simp [BraidClosure.mkR3]
          exact hMax_cab _ _ _
        · dsimp only [bdryCubeNorm, P_inv, mkLin3]
          simp [BraidClosure.mkR3]
          exact hMax_bca _ _ _
      refine ⟨P, P_inv, 1, Or.inl rfl, ?_, ?_, hNormP, ?_, ?_, ?_⟩
      · intro x; constructor <;> (ext i; fin_cases i <;> simp [P, P_inv, mkLin3, BraidClosure.mkR3])
      · intro n q
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [P, P_inv, mkLin3, BraidClosure.mkR3]; ring
      · dsimp only [P_inv]; rw [hDet_mkLin3]; norm_num
      · rintro ⟨h, _⟩; exact absurd (congrArg Fin.val h) (by decide)
      · intro q hq
        have hPq : P_inv q ∈ plCubeBdry 1 := by
          rw [hBdryCube_iff, (hNormP q).2, ← hBdryCube_iff]; exact hq
        have hP2 : (P_inv q) 2 = -1 ↔ q 0 = -1 := by
          simp [P_inv, mkLin3, BraidClosure.mkR3]
        have hAbs0 : |(bdryFaceProj 2 (P_inv q)).1 - (1 * c₀)| = |(bdryFaceProj 0 q).1 - c₀| := by
          simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
        have hAbs1 : |(bdryFaceProj 2 (P_inv q)).2 - c₁| = |(bdryFaceProj 0 q).2 - c₁| := by
          simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
        simp only [bdryPoleSquare, bdryOpenPoleSquare, Set.mem_ofPred_eq]
        rw [hP2, hAbs0, hAbs1]
        exact ⟨⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩,
          ⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩⟩
    · 
      let P := mkLin3 1 0 0 0 0 (-1) 0 1 0
      let P_inv := mkLin3 1 0 0 0 0 1 0 (-1) 0
      have hNormP : ∀ x : R3,
          bdryCubeNorm (P x) = bdryCubeNorm x ∧ bdryCubeNorm (P_inv x) = bdryCubeNorm x := by
        intro x
        constructor
        · dsimp only [bdryCubeNorm, P, mkLin3]
          simp [BraidClosure.mkR3, abs_neg]
          exact hMax_acb _ _ _
        · dsimp only [bdryCubeNorm, P_inv, mkLin3]
          simp [BraidClosure.mkR3, abs_neg]
          exact hMax_acb _ _ _
      refine ⟨P, P_inv, 1, Or.inl rfl, ?_, ?_, hNormP, ?_, ?_, ?_⟩
      · intro x; constructor <;> (ext i; fin_cases i <;> simp [P, P_inv, mkLin3, BraidClosure.mkR3])
      · intro n q
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [P, P_inv, mkLin3, BraidClosure.mkR3]; ring
      · dsimp only [P_inv]; rw [hDet_mkLin3]; norm_num
      · rintro ⟨h, _⟩; exact absurd (congrArg Fin.val h) (by decide)
      · intro q hq
        have hPq : P_inv q ∈ plCubeBdry 1 := by
          rw [hBdryCube_iff, (hNormP q).2, ← hBdryCube_iff]; exact hq
        have hP2 : (P_inv q) 2 = -1 ↔ q 1 = 1 := by
          have hc : (P_inv q) 2 = -q 1 := by simp [P_inv, mkLin3, BraidClosure.mkR3]
          rw [hc]; constructor <;> intro h <;> linarith
        have hAbs0 : |(bdryFaceProj 2 (P_inv q)).1 - (1 * c₀)| = |(bdryFaceProj 1 q).1 - c₀| := by
          simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
        have hAbs1 : |(bdryFaceProj 2 (P_inv q)).2 - c₁| = |(bdryFaceProj 1 q).2 - c₁| := by
          simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
        simp only [bdryPoleSquare, bdryOpenPoleSquare, Set.mem_ofPred_eq]
        rw [hP2, hAbs0, hAbs1]
        exact ⟨⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩,
          ⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩⟩
    · 
      let P := mkLin3 (-1) 0 0 0 0 1 0 1 0
      let P_inv := mkLin3 (-1) 0 0 0 0 1 0 1 0
      have hNormP : ∀ x : R3,
          bdryCubeNorm (P x) = bdryCubeNorm x ∧ bdryCubeNorm (P_inv x) = bdryCubeNorm x := by
        intro x
        constructor <;>
          (dsimp only [bdryCubeNorm, P, P_inv, mkLin3];
           simp [BraidClosure.mkR3, abs_neg];
           exact hMax_acb _ _ _)
      refine ⟨P, P_inv, -1, Or.inr rfl, ?_, ?_, hNormP, ?_, ?_, ?_⟩
      · intro x; constructor <;> (ext i; fin_cases i <;> simp [P, P_inv, mkLin3, BraidClosure.mkR3])
      · intro n q
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [P, P_inv, mkLin3, BraidClosure.mkR3]; ring
      · dsimp only [P_inv]; rw [hDet_mkLin3]; norm_num
      · rintro ⟨h, _⟩; exact absurd (congrArg Fin.val h) (by decide)
      · intro q hq
        have hPq : P_inv q ∈ plCubeBdry 1 := by
          rw [hBdryCube_iff, (hNormP q).2, ← hBdryCube_iff]; exact hq
        have hP2 : (P_inv q) 2 = -1 ↔ q 1 = -1 := by
          simp [P_inv, mkLin3, BraidClosure.mkR3]
        have hAbs0 : |(bdryFaceProj 2 (P_inv q)).1 - (-1 * c₀)| = |(bdryFaceProj 1 q).1 - c₀| := by
          have hc : (bdryFaceProj 2 (P_inv q)).1 = -q 0 := by
            simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
          have hc' : (bdryFaceProj 1 q).1 = q 0 := rfl
          rw [hc, hc', show -q 0 - -1 * c₀ = -(q 0 - c₀) by ring, abs_neg]
        have hAbs1 : |(bdryFaceProj 2 (P_inv q)).2 - c₁| = |(bdryFaceProj 1 q).2 - c₁| := by
          simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
        simp only [bdryPoleSquare, bdryOpenPoleSquare, Set.mem_ofPred_eq]
        rw [hP2, hAbs0, hAbs1]
        exact ⟨⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩,
          ⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩⟩
    · 
      let P := mkLin3 (-1) 0 0 0 1 0 0 0 (-1)
      let P_inv := mkLin3 (-1) 0 0 0 1 0 0 0 (-1)
      have hNormP : ∀ x : R3,
          bdryCubeNorm (P x) = bdryCubeNorm x ∧ bdryCubeNorm (P_inv x) = bdryCubeNorm x := by
        intro x
        constructor <;>
          (dsimp only [bdryCubeNorm, P, P_inv, mkLin3];
           simp [BraidClosure.mkR3, abs_neg])
      refine ⟨P, P_inv, -1, Or.inr rfl, ?_, ?_, hNormP, ?_, ?_, ?_⟩
      · intro x; constructor <;> (ext i; fin_cases i <;> simp [P, P_inv, mkLin3, BraidClosure.mkR3])
      · intro n q
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [P, P_inv, mkLin3, BraidClosure.mkR3]
      · dsimp only [P_inv]; rw [hDet_mkLin3]; norm_num
      · rintro ⟨_, h⟩; linarith
      · intro q hq
        have hPq : P_inv q ∈ plCubeBdry 1 := by
          rw [hBdryCube_iff, (hNormP q).2, ← hBdryCube_iff]; exact hq
        have hP2 : (P_inv q) 2 = -1 ↔ q 2 = 1 := by
          have hc : (P_inv q) 2 = -q 2 := by simp [P_inv, mkLin3, BraidClosure.mkR3]
          rw [hc]; constructor <;> intro h <;> linarith
        have hAbs0 : |(bdryFaceProj 2 (P_inv q)).1 - (-1 * c₀)| = |(bdryFaceProj 2 q).1 - c₀| := by
          have hc : (bdryFaceProj 2 (P_inv q)).1 = -q 0 := by
            simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
          have hc' : (bdryFaceProj 2 q).1 = q 0 := rfl
          rw [hc, hc', show -q 0 - -1 * c₀ = -(q 0 - c₀) by ring, abs_neg]
        have hAbs1 : |(bdryFaceProj 2 (P_inv q)).2 - c₁| = |(bdryFaceProj 2 q).2 - c₁| := by
          simp [bdryFaceProj, P_inv, mkLin3, BraidClosure.mkR3]
        simp only [bdryPoleSquare, bdryOpenPoleSquare, Set.mem_ofPred_eq]
        rw [hP2, hAbs0, hAbs1]
        exact ⟨⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩,
          ⟨fun h => ⟨hPq, h.2⟩, fun h => ⟨hq, h.2⟩⟩⟩
    · 
      let P := mkLin3 1 0 0 0 1 0 0 0 1
      let P_inv := mkLin3 1 0 0 0 1 0 0 0 1
      have hId : ∀ x : R3, P x = x ∧ P_inv x = x := by
        intro x
        constructor <;> (ext i; fin_cases i <;> simp [P, P_inv, mkLin3, BraidClosure.mkR3])
      refine ⟨P, P_inv, 1, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x; simp [(hId x).1, (hId x).2]
      · intro n q; simp [(hId n).1, (hId q).2]
      · intro x; simp [(hId x).1, (hId x).2]
      · dsimp only [P_inv]; rw [hDet_mkLin3]; norm_num
      · intro _; exact ⟨rfl, hId⟩
      · intro q _
        rw [(hId q).2, one_mul]
        exact ⟨Iff.rfl, Iff.rfl⟩

  obtain ⟨P, P_inv, s_sign, hs_sign, hP_inv, hP_adj, hP_norm, hP_det, hP_std, hP_pole⟩ := hSO3

  let c₀' : ℝ := s_sign * c₀
  have hc₀' : |c₀'| + r_p < 1 := by
    dsimp only [c₀']
    rcases hs_sign with rfl | rfl <;> simp [abs_neg, hc₀]

  
  
  
  have h1d_slopes : ∀ {c r : ℝ}, 0 < r → |c| + r < 1 →
      0 < 1 + c - r ∧ 0 < 1 - c - r := by
    intro c r _ hc
    have hlt : -(1 - r) < c ∧ c < 1 - r := abs_lt.mp (by linarith)
    exact ⟨by linarith, by linarith⟩

  have hPhi_eval : ∀ {c r R : ℝ}, 0 ≤ R →
      (∀ t : ℝ, t ≤ -R / 2 →
        psr_phi1d c r t R = 2 * (1 + c - r) * t + (1 + 2 * c - 2 * r) * R) ∧
      (∀ t : ℝ, -R / 2 ≤ t → t ≤ R / 2 →
        psr_phi1d c r t R = 2 * r * t + c * R) ∧
      (∀ t : ℝ, R / 2 ≤ t →
        psr_phi1d c r t R = 2 * (1 - c - r) * t + (2 * c + 2 * r - 1) * R) := by
    intro c r R hR
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      dsimp only [psr_phi1d]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · intro t ht1 ht2
      dsimp only [psr_phi1d]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · intro t ht
      dsimp only [psr_phi1d]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring

  have hPsi_eval : ∀ {c r R : ℝ}, 0 < r → |c| + r < 1 → 0 ≤ R →
      (∀ s : ℝ, s ≤ (c - r) * R →
        psr_psi1d c r s R =
          (2 * (1 + c - r))⁻¹ * s + ((2 * (1 + c - r))⁻¹ - 1) * R) ∧
      (∀ s : ℝ, (c - r) * R ≤ s → s ≤ (c + r) * R →
        psr_psi1d c r s R = (s - c * R) / (2 * r)) ∧
      (∀ s : ℝ, (c + r) * R ≤ s →
        psr_psi1d c r s R =
          (2 * (1 - c - r))⁻¹ * s + (1 - (2 * (1 - c - r))⁻¹) * R) := by
    intro c r R hr0 hc hR
    obtain ⟨hsl1, hsl2⟩ := h1d_slopes hr0 hc
    have hne1 : 2 * (1 + c - r) ≠ 0 := by linarith
    have hne0 : 2 * r ≠ 0 := by linarith
    have hne2 : 2 * (1 - c - r) ≠ 0 := by linarith
    have hcr_le : (c - r) * R ≤ (c + r) * R := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      dsimp only [psr_psi1d]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · intro s hs1 hs2
      dsimp only [psr_psi1d]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      field_simp
      ring
    · intro s hs
      dsimp only [psr_psi1d]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      field_simp
      ring

  have h1d_inv : ∀ {c r R : ℝ}, 0 < r → |c| + r < 1 → 0 ≤ R →
      (∀ t : ℝ, psr_psi1d c r (psr_phi1d c r t R) R = t) ∧
      (∀ s : ℝ, psr_phi1d c r (psr_psi1d c r s R) R = s) := by
    intro c r R hr0 hc hR
    obtain ⟨hsl1, hsl2⟩ := h1d_slopes hr0 hc
    have hne1 : 2 * (1 + c - r) ≠ 0 := by linarith
    have hne0 : 2 * r ≠ 0 := by linarith
    have hne2 : 2 * (1 - c - r) ≠ 0 := by linarith
    obtain ⟨hPhi1, hPhi2, hPhi3⟩ := hPhi_eval (c := c) (r := r) hR
    obtain ⟨hPsi1, hPsi2, hPsi3⟩ := hPsi_eval hr0 hc hR
    constructor
    · intro t
      rcases le_total t (-R / 2) with ht1 | ht1
      · rw [hPhi1 t ht1]
        have hs_le : 2 * (1 + c - r) * t + (1 + 2 * c - 2 * r) * R ≤ (c - r) * R := by nlinarith
        rw [hPsi1 _ hs_le]
        field_simp
        ring
      · rcases le_total t (R / 2) with ht2 | ht2
        · rw [hPhi2 t ht1 ht2]
          have hs_lo : (c - r) * R ≤ 2 * r * t + c * R := by nlinarith
          have hs_hi : 2 * r * t + c * R ≤ (c + r) * R := by nlinarith
          rw [hPsi2 _ hs_lo hs_hi]
          field_simp
          ring
        · rw [hPhi3 t ht2]
          have hs_ge : (c + r) * R ≤ 2 * (1 - c - r) * t + (2 * c + 2 * r - 1) * R := by nlinarith
          rw [hPsi3 _ hs_ge]
          field_simp
          ring
    · intro s
      rcases le_total s ((c - r) * R) with hs1 | hs1
      · rw [hPsi1 s hs1]
        have hb1_pos : 0 < (2 * (1 + c - r))⁻¹ := inv_pos.mpr (by linarith)
        have hmul_le : (2 * (1 + c - r))⁻¹ * (s - (c - r) * R) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb1_pos) (by linarith)
        have hmid_eq : (2 * (1 + c - r))⁻¹ * ((c - r) * R) +
            ((2 * (1 + c - r))⁻¹ - 1) * R = -R / 2 := by
          field_simp; ring
        have ht_le : (2 * (1 + c - r))⁻¹ * s + ((2 * (1 + c - r))⁻¹ - 1) * R ≤ -R / 2 := by
          linarith
        rw [hPhi1 _ ht_le]
        field_simp
        ring
      · rcases le_total s ((c + r) * R) with hs2 | hs2
        · rw [hPsi2 s hs1 hs2]
          have ht_lo : -R / 2 ≤ (s - c * R) / (2 * r) := by
            rw [le_div_iff₀ (by linarith : 0 < 2 * r)]
            linarith
          have ht_hi : (s - c * R) / (2 * r) ≤ R / 2 := by
            rw [div_le_iff₀ (by linarith : 0 < 2 * r)]
            linarith
          rw [hPhi2 _ ht_lo ht_hi]
          field_simp
          ring
        · rw [hPsi3 s hs2]
          have hb2_pos : 0 < (2 * (1 - c - r))⁻¹ := inv_pos.mpr (by linarith)
          have hmul_ge : 0 ≤ (2 * (1 - c - r))⁻¹ * (s - (c + r) * R) :=
            mul_nonneg (le_of_lt hb2_pos) (by linarith)
          have hmid_eq : (2 * (1 - c - r))⁻¹ * ((c + r) * R) +
              (1 - (2 * (1 - c - r))⁻¹) * R = R / 2 := by
            field_simp; ring
          have ht_ge : R / 2 ≤ (2 * (1 - c - r))⁻¹ * s + (1 - (2 * (1 - c - r))⁻¹) * R := by
            linarith
          rw [hPhi3 _ ht_ge]
          field_simp
          ring

  have h1d_end_bound : ∀ {c r R : ℝ}, 0 < r → |c| + r < 1 → 0 ≤ R →
      psr_phi1d c r R R = R ∧
      psr_phi1d c r (-R) R = -R ∧
      psr_psi1d c r R R = R ∧
      psr_psi1d c r (-R) R = -R ∧
      (∀ t : ℝ, |t| ≤ R → |psr_phi1d c r t R| ≤ R) ∧
      (∀ s : ℝ, |s| ≤ R → |psr_psi1d c r s R| ≤ R) := by
    intro c r R hr0 hc hR
    obtain ⟨hsl1, hsl2⟩ := h1d_slopes hr0 hc
    obtain ⟨hPhi1, hPhi2, hPhi3⟩ := hPhi_eval (c := c) (r := r) hR
    obtain ⟨hPsi1, hPsi2, hPsi3⟩ := hPsi_eval hr0 hc hR
    have hPhiR : psr_phi1d c r R R = R := by
      rw [hPhi3 R (by linarith)]; ring
    have hPhimR : psr_phi1d c r (-R) R = -R := by
      rw [hPhi1 (-R) (by linarith)]; ring
    have hPsiR : psr_psi1d c r R R = R := by
      rw [hPsi3 R (by nlinarith)]; ring
    have hPsimR : psr_psi1d c r (-R) R = -R := by
      rw [hPsi1 (-R) (by nlinarith)]; ring
    refine ⟨hPhiR, hPhimR, hPsiR, hPsimR, ?_, ?_⟩
    · intro t ht
      rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
      rcases le_total t (-R / 2) with ht1 | ht1
      · rw [hPhi1 t ht1]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · rcases le_total t (R / 2) with ht2 | ht2
        · rw [hPhi2 t ht1 ht2]
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        · rw [hPhi3 t ht2]
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · intro s hs
      rcases abs_le.mp hs with ⟨hs_lo, hs_hi⟩
      have hb1_pos : 0 < (2 * (1 + c - r))⁻¹ := inv_pos.mpr (by linarith)
      have hb2_pos : 0 < (2 * (1 - c - r))⁻¹ := inv_pos.mpr (by linarith)
      have hne1 : 2 * (1 + c - r) ≠ 0 := by linarith
      have hne2 : 2 * (1 - c - r) ≠ 0 := by linarith
      rcases le_total s ((c - r) * R) with hs1 | hs1
      · rw [hPsi1 s hs1]
        have hlo : -R ≤ (2 * (1 + c - r))⁻¹ * s + ((2 * (1 + c - r))⁻¹ - 1) * R := by
          have := mul_le_mul_of_nonneg_left hs_lo (le_of_lt hb1_pos)
          linarith
        have hhi : (2 * (1 + c - r))⁻¹ * s + ((2 * (1 + c - r))⁻¹ - 1) * R ≤ R := by
          have := mul_le_mul_of_nonneg_left hs1 (le_of_lt hb1_pos)
          have hmid : (2 * (1 + c - r))⁻¹ * ((c - r) * R) +
              ((2 * (1 + c - r))⁻¹ - 1) * R = -R / 2 := by field_simp; ring
          linarith
        exact abs_le.mpr ⟨hlo, hhi⟩
      · rcases le_total s ((c + r) * R) with hs2 | hs2
        · rw [hPsi2 s hs1 hs2]
          have hlo : -R ≤ (s - c * R) / (2 * r) := by
            rw [le_div_iff₀ (by linarith : 0 < 2 * r)]; nlinarith
          have hhi : (s - c * R) / (2 * r) ≤ R := by
            rw [div_le_iff₀ (by linarith : 0 < 2 * r)]; nlinarith
          exact abs_le.mpr ⟨hlo, hhi⟩
        · rw [hPsi3 s hs2]
          have hlo : -R ≤ (2 * (1 - c - r))⁻¹ * s + (1 - (2 * (1 - c - r))⁻¹) * R := by
            have := mul_le_mul_of_nonneg_left hs2 (le_of_lt hb2_pos)
            have hmid : (2 * (1 - c - r))⁻¹ * ((c + r) * R) +
                (1 - (2 * (1 - c - r))⁻¹) * R = R / 2 := by field_simp; ring
            linarith
          have hhi : (2 * (1 - c - r))⁻¹ * s + (1 - (2 * (1 - c - r))⁻¹) * R ≤ R := by
            have := mul_le_mul_of_nonneg_left hs_hi (le_of_lt hb2_pos)
            linarith
          exact abs_le.mpr ⟨hlo, hhi⟩

  have h1d_pole_iff : ∀ {c r : ℝ}, 0 < r → |c| + r < 1 → ∀ s : ℝ,
      (|s - c| ≤ r ↔ |psr_psi1d c r s 1| - 0 ≤ 1 / 2) ∧
      (|s - c| < r ↔ |psr_psi1d c r s 1| - 0 < 1 / 2) := by
    intro c r hr0 hc s
    obtain ⟨hsl1, hsl2⟩ := h1d_slopes hr0 hc
    obtain ⟨hPsi1, hPsi2, hPsi3⟩ := hPsi_eval hr0 hc (by norm_num : (0 : ℝ) ≤ 1)
    have hb1_pos : 0 < (2 * (1 + c - r))⁻¹ := inv_pos.mpr (by linarith)
    have hb2_pos : 0 < (2 * (1 - c - r))⁻¹ := inv_pos.mpr (by linarith)
    have hne1 : 2 * (1 + c - r) ≠ 0 := by linarith
    have hne2 : 2 * (1 - c - r) ≠ 0 := by linarith
    simp only [sub_zero]
    rcases lt_or_ge s (c - r) with hs_lt | hs_ge
    · have hs1 : s ≤ (c - r) * 1 := by linarith
      rw [hPsi1 s hs1]
      have hmul : (2 * (1 + c - r))⁻¹ * s < (2 * (1 + c - r))⁻¹ * (c - r) :=
        mul_lt_mul_of_pos_left hs_lt hb1_pos
      have hmid : (2 * (1 + c - r))⁻¹ * (c - r) + ((2 * (1 + c - r))⁻¹ - 1) * 1 = -1 / 2 := by
        field_simp; ring
      have hpsi_lt : (2 * (1 + c - r))⁻¹ * s + ((2 * (1 + c - r))⁻¹ - 1) * 1 < -1 / 2 := by
        linarith
      constructor
      · constructor <;> intro h
        · exfalso; linarith [(abs_le.mp h).1]
        · exfalso; linarith [(abs_le.mp h).1]
      · constructor <;> intro h
        · exfalso; linarith [(abs_lt.mp h).1]
        · exfalso; linarith [(abs_lt.mp h).1]
    · rcases le_or_gt s (c + r) with hs_le | hs_gt
      · rw [hPsi2 s (by linarith) (by linarith), mul_one, abs_div,
          abs_of_pos (by linarith : 0 < 2 * r)]
        constructor
        · rw [div_le_iff₀ (by linarith : 0 < 2 * r)]
          constructor <;> intro h <;> linarith
        · rw [div_lt_iff₀ (by linarith : 0 < 2 * r)]
          constructor <;> intro h <;> linarith
      · have hs2 : (c + r) * 1 ≤ s := by linarith
        rw [hPsi3 s hs2]
        have hmul : (2 * (1 - c - r))⁻¹ * (c + r) < (2 * (1 - c - r))⁻¹ * s :=
          mul_lt_mul_of_pos_left hs_gt hb2_pos
        have hmid : (2 * (1 - c - r))⁻¹ * (c + r) + (1 - (2 * (1 - c - r))⁻¹) * 1 = 1 / 2 := by
          field_simp; ring
        have hpsi_gt : 1 / 2 < (2 * (1 - c - r))⁻¹ * s + (1 - (2 * (1 - c - r))⁻¹) * 1 := by
          linarith
        constructor
        · constructor <;> intro h
          · exfalso; linarith [(abs_le.mp h).2]
          · exfalso; linarith [(abs_le.mp h).2]
        · constructor <;> intro h
          · exfalso; linarith [(abs_lt.mp h).2]
          · exfalso; linarith [(abs_lt.mp h).2]

  have h1d_hom : ∀ (c r lam t R : ℝ), 0 ≤ lam →
      psr_phi1d c r (lam * t) (lam * R) = lam * psr_phi1d c r t R ∧
      psr_psi1d c r (lam * t) (lam * R) = lam * psr_psi1d c r t R := by
    intro c r lam t R hlam
    have hmax : ∀ u : ℝ, max 0 (lam * u) = lam * max 0 u := by
      intro u
      calc max 0 (lam * u) = max (lam * 0) (lam * u) := by rw [mul_zero]
        _ = lam * max 0 u := (mul_max_of_nonneg 0 u hlam).symm
    constructor
    · dsimp only [psr_phi1d]
      rw [show lam * t + lam * R / 2 = lam * (t + R / 2) by ring,
          show lam * t - lam * R / 2 = lam * (t - R / 2) by ring,
          hmax, hmax]
      ring
    · dsimp only [psr_psi1d]
      rw [show lam * t - (c - r) * (lam * R) = lam * (t - (c - r) * R) by ring,
          show lam * t - (c + r) * (lam * R) = lam * (t - (c + r) * R) by ring,
          hmax, hmax]
      ring

  have hBot_norm : ∀ x : R3,
      bdryCubeNorm (psr_bot c₀' c₁ r_p x) = bdryCubeNorm x ∧
      bdryCubeNorm (psr_bot_inv c₀' c₁ r_p x) = bdryCubeNorm x := by
    intro x
    let R : ℝ := bdryCubeNorm x
    have hR0 : 0 ≤ R := hNorm_nonneg x
    obtain ⟨hPhiR0, hPhimR0, hPsiR0, hPsimR0, hPhiB0, hPsiB0⟩ := h1d_end_bound hr hc₀' hR0
    obtain ⟨hPhiR1, hPhimR1, hPsiR1, hPsimR1, hPhiB1, hPsiB1⟩ := h1d_end_bound hr hc₁ hR0
    have hx0 : |x 0| ≤ R := hNorm_coord_le x 0
    have hx1 : |x 1| ≤ R := hNorm_coord_le x 1
    have hx2 : |x 2| ≤ R := hNorm_coord_le x 2
    constructor
    · refine le_antisymm ?_ ?_
      · dsimp only [bdryCubeNorm, psr_bot]
        rw [(hMkR3_coords _ _ _).1, (hMkR3_coords _ _ _).2.1, (hMkR3_coords _ _ _).2.2]
        exact max_le (max_le (hPhiB0 (x 0) hx0) (hPhiB1 (x 1) hx1)) hx2
      · rcases hNorm_achieve x with h0 | h1 | h2
        · have heq : |(psr_bot c₀' c₁ r_p x) 0| = R := by
            dsimp only [psr_bot]
            rw [(hMkR3_coords _ _ _).1]
            rcases hAbs_eq_or h0 with hx0_eq | hx0_eq <;>
              (rw [hx0_eq]; simp [R, hPhiR0, hPhimR0, abs_of_nonneg hR0])
          change R ≤ _
          rw [← heq]
          exact hNorm_coord_le _ 0
        · have heq : |(psr_bot c₀' c₁ r_p x) 1| = R := by
            dsimp only [psr_bot]
            rw [(hMkR3_coords _ _ _).2.1]
            rcases hAbs_eq_or h1 with hx1_eq | hx1_eq <;>
              (rw [hx1_eq]; simp [R, hPhiR1, hPhimR1, abs_of_nonneg hR0])
          change R ≤ _
          rw [← heq]
          exact hNorm_coord_le _ 1
        · have heq : |(psr_bot c₀' c₁ r_p x) 2| = R := by
            dsimp only [psr_bot]
            rw [(hMkR3_coords _ _ _).2.2]
            exact h2
          change R ≤ _
          rw [← heq]
          exact hNorm_coord_le _ 2
    · refine le_antisymm ?_ ?_
      · dsimp only [bdryCubeNorm, psr_bot_inv]
        rw [(hMkR3_coords _ _ _).1, (hMkR3_coords _ _ _).2.1, (hMkR3_coords _ _ _).2.2]
        exact max_le (max_le (hPsiB0 (x 0) hx0) (hPsiB1 (x 1) hx1)) hx2
      · rcases hNorm_achieve x with h0 | h1 | h2
        · have heq : |(psr_bot_inv c₀' c₁ r_p x) 0| = R := by
            dsimp only [psr_bot_inv]
            rw [(hMkR3_coords _ _ _).1]
            rcases hAbs_eq_or h0 with hx0_eq | hx0_eq <;>
              (rw [hx0_eq]; simp [R, hPsiR0, hPsimR0, abs_of_nonneg hR0])
          change R ≤ _
          rw [← heq]
          exact hNorm_coord_le _ 0
        · have heq : |(psr_bot_inv c₀' c₁ r_p x) 1| = R := by
            dsimp only [psr_bot_inv]
            rw [(hMkR3_coords _ _ _).2.1]
            rcases hAbs_eq_or h1 with hx1_eq | hx1_eq <;>
              (rw [hx1_eq]; simp [R, hPsiR1, hPsimR1, abs_of_nonneg hR0])
          change R ≤ _
          rw [← heq]
          exact hNorm_coord_le _ 1
        · have heq : |(psr_bot_inv c₀' c₁ r_p x) 2| = R := by
            dsimp only [psr_bot_inv]
            rw [(hMkR3_coords _ _ _).2.2]
            exact h2
          change R ≤ _
          rw [← heq]
          exact hNorm_coord_le _ 2

  have hBot_inv : ∀ x : R3,
      psr_bot_inv c₀' c₁ r_p (psr_bot c₀' c₁ r_p x) = x ∧
      psr_bot c₀' c₁ r_p (psr_bot_inv c₀' c₁ r_p x) = x := by
    intro x
    have hR0 : 0 ≤ bdryCubeNorm x := hNorm_nonneg x
    obtain ⟨hInv0_l, hInv0_r⟩ := h1d_inv hr hc₀' hR0
    obtain ⟨hInv1_l, hInv1_r⟩ := h1d_inv hr hc₁ hR0
    constructor
    · dsimp only [psr_bot_inv]
      rw [(hBot_norm x).1]
      dsimp only [psr_bot]
      rw [(hMkR3_coords _ _ _).1, (hMkR3_coords _ _ _).2.1, (hMkR3_coords _ _ _).2.2,
          hInv0_l, hInv1_l, hEqMkR3]
    · dsimp only [psr_bot]
      rw [(hBot_norm x).2]
      dsimp only [psr_bot_inv]
      rw [(hMkR3_coords _ _ _).1, (hMkR3_coords _ _ _).2.1, (hMkR3_coords _ _ _).2.2,
          hInv0_r, hInv1_r, hEqMkR3]

  
  
  
  have hBotChamber : ∀ (Y : Set R3),
      (∀ n ∈ psr_bot_normals c₀' c₁ r_p,
        (∀ y ∈ Y, inner ℝ n y ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ inner ℝ n y)) →
      ∃ L : R3 →ₗ[ℝ] R3, 0 < LinearMap.det L ∧ Set.EqOn (psr_bot_inv c₀' c₁ r_p) L Y := by
    intro Y hY
    have hSignVec : ∀ a b d : ℝ,
        BraidClosure.mkR3 a b d ∈ psr_bot_normals c₀' c₁ r_p →
        (∀ y ∈ Y, a * y 0 + b * y 1 + d * y 2 ≤ 0) ∨
        (∀ y ∈ Y, 0 ≤ a * y 0 + b * y 1 + d * y 2) := by
      intro a b d hmem
      rcases hY (BraidClosure.mkR3 a b d) hmem with hle | hge
      · left; intro y hy; rw [← hInnerMk]; exact hle y hy
      · right; intro y hy; rw [← hInnerMk]; exact hge y hy

    have hAbsSign : ∀ {i : Fin 3},
        ((∀ y ∈ Y, y i ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y i)) →
        ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∀ y ∈ Y, |y i| = τ * y i := by
      intro i h
      rcases h with hle | hge
      · refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
        rw [abs_of_nonpos (hle y hy)]; ring
      · refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
        rw [abs_of_nonneg (hge y hy)]; ring

    have hMaxDom : ∀ {i j : Fin 3} {τi τj : ℝ},
        (τi = 1 ∨ τi = -1) → (τj = 1 ∨ τj = -1) →
        (∀ y ∈ Y, |y i| = τi * y i) → (∀ y ∈ Y, |y j| = τj * y j) →
        ((∀ y ∈ Y, y i - y j ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y i - y j)) →
        ((∀ y ∈ Y, y i + y j ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y i + y j)) →
        (∀ y ∈ Y, max (|y i|) (|y j|) = τj * y j) ∨
        (∀ y ∈ Y, max (|y i|) (|y j|) = τi * y i) := by
      intro i j τi τj hτi hτj hi hj hdiff hsum
      rcases hτi with rfl | rfl <;> rcases hτj with rfl | rfl
      · rcases hdiff with hd | hd
        · left; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_right (by linarith [hd y hy])
        · right; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_left (by linarith [hd y hy])
      · rcases hsum with hs | hs
        · left; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_right (by linarith [hs y hy])
        · right; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_left (by linarith [hs y hy])
      · rcases hsum with hs | hs
        · right; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_left (by linarith [hs y hy])
        · left; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_right (by linarith [hs y hy])
      · rcases hdiff with hd | hd
        · right; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_left (by linarith [hd y hy])
        · left; intro y hy; rw [hi y hy, hj y hy]; exact max_eq_right (by linarith [hd y hy])

    have hN0 : (∀ y ∈ Y, y 0 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 0) := by
      rcases hSignVec 1 0 0 (by simp only [psr_bot_normals, List.mem_cons, true_or]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]
    have hN1 : (∀ y ∈ Y, y 1 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 1) := by
      rcases hSignVec 0 1 0 (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]
    have hN2 : (∀ y ∈ Y, y 2 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 2) := by
      rcases hSignVec 0 0 1 (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]

    obtain ⟨τ₀, hτ₀, hAbs₀⟩ := hAbsSign hN0
    obtain ⟨τ₁, hτ₁, hAbs₁⟩ := hAbsSign hN1
    obtain ⟨τ₂, hτ₂, hAbs₂⟩ := hAbsSign hN2

    have hDiff01 : (∀ y ∈ Y, y 0 - y 1 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 0 - y 1) := by
      rcases hSignVec 1 (-1) 0 (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]
    have hSum01 : (∀ y ∈ Y, y 0 + y 1 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 0 + y 1) := by
      rcases hSignVec 1 1 0 (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]
    have hDiff02 : (∀ y ∈ Y, y 0 - y 2 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 0 - y 2) := by
      rcases hSignVec 1 0 (-1) (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]
    have hSum02 : (∀ y ∈ Y, y 0 + y 2 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 0 + y 2) := by
      rcases hSignVec 1 0 1 (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]
    have hDiff12 : (∀ y ∈ Y, y 1 - y 2 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 1 - y 2) := by
      rcases hSignVec 0 1 (-1) (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]
    have hSum12 : (∀ y ∈ Y, y 1 + y 2 ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ y 1 + y 2) := by
      rcases hSignVec 0 1 1 (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
      · left; intro y hy; linarith [h y hy]
      · right; intro y hy; linarith [h y hy]

    have hDomExists : ∃ (m : Fin 3) (τ : ℝ), (τ = 1 ∨ τ = -1) ∧
        ∀ y ∈ Y, bdryCubeNorm y = τ * y m := by
      rcases hMaxDom hτ₀ hτ₁ hAbs₀ hAbs₁ hDiff01 hSum01 with h01_1 | h01_0
      · rcases hMaxDom hτ₁ hτ₂ hAbs₁ hAbs₂ hDiff12 hSum12 with h12_2 | h12_1
        · refine ⟨2, τ₂, hτ₂, fun y hy => ?_⟩
          dsimp only [bdryCubeNorm]; rw [h01_1 y hy, ← hAbs₁ y hy, h12_2 y hy]
        · refine ⟨1, τ₁, hτ₁, fun y hy => ?_⟩
          dsimp only [bdryCubeNorm]; rw [h01_1 y hy, ← hAbs₁ y hy, h12_1 y hy, hAbs₁ y hy]
      · rcases hMaxDom hτ₀ hτ₂ hAbs₀ hAbs₂ hDiff02 hSum02 with h02_2 | h02_0
        · refine ⟨2, τ₂, hτ₂, fun y hy => ?_⟩
          dsimp only [bdryCubeNorm]; rw [h01_0 y hy, ← hAbs₀ y hy, h02_2 y hy]
        · refine ⟨0, τ₀, hτ₀, fun y hy => ?_⟩
          dsimp only [bdryCubeNorm]; rw [h01_0 y hy, ← hAbs₀ y hy, h02_0 y hy, hAbs₀ y hy]

    obtain ⟨m, τ, hτ, hDom⟩ := hDomExists

    have hSeqPsi : ∀ {c r : ℝ} (hr0 : 0 < r) (hc_abs : |c| + r < 1) {j : Fin 3}
        (h_lo : (∀ y ∈ Y, y j - (c - r) * (τ * y m) ≤ 0) ∨
                (∀ y ∈ Y, 0 ≤ y j - (c - r) * (τ * y m)))
        (h_hi : (∀ y ∈ Y, y j - (c + r) * (τ * y m) ≤ 0) ∨
                (∀ y ∈ Y, 0 ≤ y j - (c + r) * (τ * y m))),
        ∃ α γ : ℝ, 0 < α ∧
          ∀ y ∈ Y, psr_psi1d c r (y j) (bdryCubeNorm y) = α * y j + γ * y m := by
      intro c r hr0 hc_abs j h_lo h_hi
      obtain ⟨hsl1, hsl2⟩ := h1d_slopes hr0 hc_abs
      let b_neg : ℝ := (2 * (1 + c - r))⁻¹
      let b_mid : ℝ := (2 * r)⁻¹
      let b_pos : ℝ := (2 * (1 - c - r))⁻¹
      have hb_neg : 0 < b_neg := inv_pos.mpr (by linarith)
      have hb_mid : 0 < b_mid := inv_pos.mpr (by linarith)
      have hb_pos : 0 < b_pos := inv_pos.mpr (by linarith)
      rcases h_lo with hlo_le | hlo_ge
      · refine ⟨b_neg, (b_neg - 1) * τ, hb_neg, fun y hy => ?_⟩
        have hR0 : 0 ≤ τ * y m := by rw [← hDom y hy]; exact hNorm_nonneg y
        have hhi_le : y j - (c + r) * (τ * y m) ≤ 0 := by
          have h1 : (c - r) * (τ * y m) ≤ (c + r) * (τ * y m) := by nlinarith
          linarith [hlo_le y hy]
        dsimp only [psr_psi1d]
        rw [hDom y hy, max_eq_left (hlo_le y hy), max_eq_left hhi_le]
        dsimp only [b_neg]
        ring
      · rcases h_hi with hhi_le | hhi_ge
        · refine ⟨b_mid, (b_neg - 1 - (b_mid - b_neg) * (c - r)) * τ, hb_mid, fun y hy => ?_⟩
          dsimp only [psr_psi1d]
          rw [hDom y hy, max_eq_right (hlo_ge y hy), max_eq_left (hhi_le y hy)]
          dsimp only [b_neg, b_mid]
          ring
        · refine ⟨b_pos,
            (b_neg - 1 - (b_mid - b_neg) * (c - r) - (b_pos - b_mid) * (c + r)) * τ,
            hb_pos, fun y hy => ?_⟩
          dsimp only [psr_psi1d]
          rw [hDom y hy, max_eq_right (hlo_ge y hy), max_eq_right (hhi_ge y hy)]
          dsimp only [b_neg, b_mid, b_pos]
          ring

    have hDomPsi : ∀ {c r : ℝ}, 0 < r → |c| + r < 1 →
        ∀ y ∈ Y, psr_psi1d c r (y m) (bdryCubeNorm y) = y m := by
      intro c r hr0 hc_abs y hy
      have hR0 : 0 ≤ bdryCubeNorm y := hNorm_nonneg y
      obtain ⟨_, _, hPsiR, hPsimR, _, _⟩ := h1d_end_bound hr0 hc_abs hR0
      rcases hτ with rfl | rfl
      · have hy_eq : y m = bdryCubeNorm y := by linarith [hDom y hy]
        rw [hy_eq, hPsiR]
      · have hy_eq : y m = -bdryCubeNorm y := by linarith [hDom y hy]
        rw [hy_eq, hPsimR]

    fin_cases m
    · 
      have h_lo1 : (∀ y ∈ Y, y 1 - (c₁ - r_p) * (τ * y 0) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 1 - (c₁ - r_p) * (τ * y 0)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec (-(c₁ - r_p)) 1 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec (c₁ - r_p) 1 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      have h_hi1 : (∀ y ∈ Y, y 1 - (c₁ + r_p) * (τ * y 0) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 1 - (c₁ + r_p) * (τ * y 0)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec (-(c₁ + r_p)) 1 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec (c₁ + r_p) 1 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      obtain ⟨α₁, γ₁, hα₁, hEq1⟩ := hSeqPsi hr hc₁ h_lo1 h_hi1
      refine ⟨mkLin3 1 0 0 γ₁ α₁ 0 0 0 1, ?_, ?_⟩
      · rw [hDet_mkLin3]; linarith
      · intro y hy
        dsimp only [psr_bot_inv, mkLin3]
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3]
        · exact hDomPsi hr hc₀' y hy
        · rw [hEq1 y hy]
          change α₁ * y 1 + γ₁ * y 0 = _
          ring
    · 
      have h_lo0 : (∀ y ∈ Y, y 0 - (c₀' - r_p) * (τ * y 1) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 0 - (c₀' - r_p) * (τ * y 1)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec 1 (-(c₀' - r_p)) 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec 1 (c₀' - r_p) 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      have h_hi0 : (∀ y ∈ Y, y 0 - (c₀' + r_p) * (τ * y 1) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 0 - (c₀' + r_p) * (τ * y 1)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec 1 (-(c₀' + r_p)) 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec 1 (c₀' + r_p) 0
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      obtain ⟨α₀, γ₀, hα₀, hEq0⟩ := hSeqPsi hr hc₀' h_lo0 h_hi0
      refine ⟨mkLin3 α₀ γ₀ 0 0 1 0 0 0 1, ?_, ?_⟩
      · rw [hDet_mkLin3]; linarith
      · intro y hy
        dsimp only [psr_bot_inv, mkLin3]
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3]
        · exact hEq0 y hy
        · exact hDomPsi hr hc₁ y hy
    · 
      have h_lo0 : (∀ y ∈ Y, y 0 - (c₀' - r_p) * (τ * y 2) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 0 - (c₀' - r_p) * (τ * y 2)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec 1 0 (-(c₀' - r_p))
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec 1 0 (c₀' - r_p)
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      have h_hi0 : (∀ y ∈ Y, y 0 - (c₀' + r_p) * (τ * y 2) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 0 - (c₀' + r_p) * (τ * y 2)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec 1 0 (-(c₀' + r_p))
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec 1 0 (c₀' + r_p)
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      have h_lo1 : (∀ y ∈ Y, y 1 - (c₁ - r_p) * (τ * y 2) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 1 - (c₁ - r_p) * (τ * y 2)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec 0 1 (-(c₁ - r_p))
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec 0 1 (c₁ - r_p)
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      have h_hi1 : (∀ y ∈ Y, y 1 - (c₁ + r_p) * (τ * y 2) ≤ 0) ∨
          (∀ y ∈ Y, 0 ≤ y 1 - (c₁ + r_p) * (τ * y 2)) := by
        rcases hτ with rfl | rfl
        · rcases hSignVec 0 1 (-(c₁ + r_p))
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
        · rcases hSignVec 0 1 (c₁ + r_p)
            (by simp only [psr_bot_normals, List.mem_cons, true_or, or_true]) with h | h
          · left; intro y hy; linarith [h y hy]
          · right; intro y hy; linarith [h y hy]
      obtain ⟨α₀, γ₀, hα₀, hEq0⟩ := hSeqPsi hr hc₀' h_lo0 h_hi0
      obtain ⟨α₁, γ₁, hα₁, hEq1⟩ := hSeqPsi hr hc₁ h_lo1 h_hi1
      refine ⟨mkLin3 α₀ 0 γ₀ 0 α₁ γ₁ 0 0 1, ?_, ?_⟩
      · rw [hDet_mkLin3]
        have hpos : 0 < α₀ * α₁ := mul_pos hα₀ hα₁
        linarith
      · intro y hy
        dsimp only [psr_bot_inv, mkLin3]
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3]
        · exact hEq0 y hy
        · exact hEq1 y hy

  
  
  
  let Θ : R3 → R3 := fun x => P (psr_bot c₀' c₁ r_p x)
  let Θ_inv : R3 → R3 := fun q => psr_bot_inv c₀' c₁ r_p (P_inv q)
  let planes_Θ : List (R3 × ℝ) := (psr_bot_normals c₀' c₁ r_p).map (fun n => (P n, (0 : ℝ)))

  obtain ⟨hAff, hScale, hLatOps, hVecPA⟩ := hLat

  let H_cube1 : PolyCell3 :=
    [(BraidClosure.mkR3 1 0 0, 1), (BraidClosure.mkR3 (-1) 0 0, 1),
     (BraidClosure.mkR3 0 1 0, 1), (BraidClosure.mkR3 0 (-1) 0, 1),
     (BraidClosure.mkR3 0 0 1, 1), (BraidClosure.mkR3 0 0 (-1), 1)]

  have hCell_cube1 : polyCellSet H_cube1 = closedCube3 1 := by
    ext x
    simp only [polyCellSet, H_cube1, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInnerMk, closedCube3, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ i
      fin_cases i
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hx
      rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
      rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hPart_cube1 : IsPolyCellPartition (closedCube3 1) [H_cube1] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      subst hH
      rw [hCell_cube1]
      have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
      have hOpen1 : IsOpen (openCube3 1) := by
        have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
          ext x; simp [openCube3]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
      exact ⟨0, mem_interior.mpr ⟨openCube3 1, fun x hx i => le_of_lt (hx i), hOpen1,
        fun i => by simp⟩⟩
    · intro i j hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact absurd (Fin.ext (by omega)) hij
    · ext x
      simp [hCell_cube1]

  have hPA_const : ∀ d : ℝ, IsGlobalPA (fun _ => d) := by
    intro d
    simpa [inner_zero_left] using hAff 0 d

  have hPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hneg : IsGlobalPA (fun x => -f x) := by
      simpa [neg_one_mul] using hScale (-1) f hf
    simpa only [← abs_eq_max_neg] using (hLatOps f (fun x => -f x) hf hneg).2.2.1

  let u₀ : R3 := BraidClosure.mkR3 1 0 0
  let u₁ : R3 := BraidClosure.mkR3 0 1 0
  let u₂ : R3 := BraidClosure.mkR3 0 0 1

  have hPA_coord0 : IsGlobalPA (fun x => x 0) := by
    have h := hAff u₀ 0
    have heq : (fun x : R3 => inner ℝ u₀ x + 0) = (fun x : R3 => x 0) := by
      funext x; dsimp only [u₀]; rw [hInnerMk]; ring
    rwa [heq] at h

  have hPA_coord1 : IsGlobalPA (fun x => x 1) := by
    have h := hAff u₁ 0
    have heq : (fun x : R3 => inner ℝ u₁ x + 0) = (fun x : R3 => x 1) := by
      funext x; dsimp only [u₁]; rw [hInnerMk]; ring
    rwa [heq] at h

  have hPA_coord2 : IsGlobalPA (fun x => x 2) := by
    have h := hAff u₂ 0
    have heq : (fun x : R3 => inner ℝ u₂ x + 0) = (fun x : R3 => x 2) := by
      funext x; dsimp only [u₂]; rw [hInnerMk]; ring
    rwa [heq] at h

  have hPA_Pinv0 : IsGlobalPA (fun q => (P_inv q) 0) := by
    have h := hAff (P u₀) 0
    have heq : (fun q : R3 => inner ℝ (P u₀) q + 0) = (fun q : R3 => (P_inv q) 0) := by
      funext q; rw [hP_adj]; dsimp only [u₀]; rw [hInnerMk]; ring
    rwa [heq] at h

  have hPA_Pinv1 : IsGlobalPA (fun q => (P_inv q) 1) := by
    have h := hAff (P u₁) 0
    have heq : (fun q : R3 => inner ℝ (P u₁) q + 0) = (fun q : R3 => (P_inv q) 1) := by
      funext q; rw [hP_adj]; dsimp only [u₁]; rw [hInnerMk]; ring
    rwa [heq] at h

  have hPA_Pinv2 : IsGlobalPA (fun q => (P_inv q) 2) := by
    have h := hAff (P u₂) 0
    have heq : (fun q : R3 => inner ℝ (P u₂) q + 0) = (fun q : R3 => (P_inv q) 2) := by
      funext q; rw [hP_adj]; dsimp only [u₂]; rw [hInnerMk]; ring
    rwa [heq] at h

  have hPA_norm : IsGlobalPA bdryCubeNorm :=
    (hLatOps _ _
      ((hLatOps _ _ (hPA_abs hPA_coord0) (hPA_abs hPA_coord1)).2.2.1)
      (hPA_abs hPA_coord2)).2.2.1

  have hPA_phi1d : ∀ (c r : ℝ) {f g : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => psr_phi1d c r (f x) (g x)) := by
    intro c r f g hf hg
    dsimp only [psr_phi1d]
    have h1 := hScale (2 * (1 + c - r)) f hf
    have h2 := hScale (2 * (1 + c - r) - 1) g hg
    have h12 := (hLatOps _ _ h1 h2).1
    have hg2 : IsGlobalPA (fun x => g x / 2) := by
      have h := hScale (1 / 2) g hg
      have heq : (fun x => (1 / 2 : ℝ) * g x) = (fun x => g x / 2) := by funext x; ring
      rwa [heq] at h
    have hm1 := (hLatOps _ _ (hPA_const 0) ((hLatOps _ _ hf hg2).1)).2.2.1
    have hm2 := (hLatOps _ _ (hPA_const 0) ((hLatOps _ _ hf hg2).2.1)).2.2.1
    have ht1 := hScale (2 * r - 2 * (1 + c - r)) _ hm1
    have ht2 := hScale (2 * (1 - c - r) - 2 * r) _ hm2
    exact (hLatOps _ _ ((hLatOps _ _ h12 ht1).1) ht2).1

  have hPA_psi1d : ∀ (c r : ℝ) {f g : R3 → ℝ},
      IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => psr_psi1d c r (f x) (g x)) := by
    intro c r f g hf hg
    dsimp only [psr_psi1d]
    have h1 := hScale (2 * (1 + c - r))⁻¹ f hf
    have h2 := hScale ((2 * (1 + c - r))⁻¹ - 1) g hg
    have h12 := (hLatOps _ _ h1 h2).1
    have hm1 := (hLatOps _ _ (hPA_const 0)
      ((hLatOps _ _ hf (hScale (c - r) g hg)).2.1)).2.2.1
    have hm2 := (hLatOps _ _ (hPA_const 0)
      ((hLatOps _ _ hf (hScale (c + r) g hg)).2.1)).2.2.1
    have ht1 := hScale ((2 * r)⁻¹ - (2 * (1 + c - r))⁻¹) _ hm1
    have ht2 := hScale ((2 * (1 - c - r))⁻¹ - (2 * r)⁻¹) _ hm2
    exact (hLatOps _ _ ((hLatOps _ _ h12 ht1).1) ht2).1

  have hPA_Θinv : IsPiecewiseAffineMapOn (closedCube3 1) Θ_inv := by
    have hEq : Θ_inv = fun q => BraidClosure.mkR3
        (psr_psi1d c₀' r_p ((P_inv q) 0) (bdryCubeNorm q))
        (psr_psi1d c₁ r_p ((P_inv q) 1) (bdryCubeNorm q))
        ((P_inv q) 2) := by
      funext q
      dsimp only [Θ_inv, psr_bot_inv]
      rw [(hP_norm q).2]
    rw [hEq]
    exact hVecPA (closedCube3 1) [H_cube1] _ _ _ hPart_cube1
      (hPA_psi1d c₀' r_p hPA_Pinv0 hPA_norm)
      (hPA_psi1d c₁ r_p hPA_Pinv1 hPA_norm)
      hPA_Pinv2

  have hPA_Θ : IsPiecewiseAffineMapOn (closedCube3 1) Θ := by
    let g₀ : R3 → ℝ := fun x => psr_phi1d c₀' r_p (x 0) (bdryCubeNorm x)
    let g₁ : R3 → ℝ := fun x => psr_phi1d c₁ r_p (x 1) (bdryCubeNorm x)
    let g₂ : R3 → ℝ := fun x => x 2
    have hg₀ : IsGlobalPA g₀ := hPA_phi1d c₀' r_p hPA_coord0 hPA_norm
    have hg₁ : IsGlobalPA g₁ := hPA_phi1d c₁ r_p hPA_coord1 hPA_norm
    have hg₂ : IsGlobalPA g₂ := hPA_coord2
    have hP_expand : ∀ v : R3, ∀ i : Fin 3,
        (P v) i = (P u₀) i * v 0 + (P u₁) i * v 1 + (P u₂) i * v 2 := by
      intro v i
      have hv : v = (v 0) • u₀ + (v 1) • u₁ + (v 2) • u₂ := by
        ext j; fin_cases j <;> simp [u₀, u₁, u₂, BraidClosure.mkR3]
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp [mul_comm]
    have hΘ_coord : ∀ i : Fin 3, IsGlobalPA (fun x => (Θ x) i) := by
      intro i
      have heq : (fun x : R3 => (Θ x) i) =
          (fun x : R3 => (P u₀) i * g₀ x + (P u₁) i * g₁ x + (P u₂) i * g₂ x) := by
        funext x
        dsimp only [Θ, psr_bot, g₀, g₁, g₂]
        rw [hP_expand]
        simp [BraidClosure.mkR3]
      rw [heq]
      exact (hLatOps _ _
        ((hLatOps _ _ (hScale ((P u₀) i) g₀ hg₀) (hScale ((P u₁) i) g₁ hg₁)).1)
        (hScale ((P u₂) i) g₂ hg₂)).1
    have hEqΘ : Θ = fun x => BraidClosure.mkR3 ((Θ x) 0) ((Θ x) 1) ((Θ x) 2) := by
      funext x
      exact (hEqMkR3 (Θ x)).symm
    rw [hEqΘ]
    exact hVecPA (closedCube3 1) [H_cube1] _ _ _ hPart_cube1
      (hΘ_coord 0) (hΘ_coord 1) (hΘ_coord 2)

  
  
  
  have hGlobInv : ∀ x : R3, Θ_inv (Θ x) = x ∧ Θ (Θ_inv x) = x := by
    intro x
    dsimp only [Θ, Θ_inv]
    rw [(hP_inv _).1, (hBot_inv x).1, (hBot_inv (P_inv x)).2, (hP_inv x).2]
    exact ⟨rfl, rfl⟩

  have hGlobNorm : ∀ x : R3,
      bdryCubeNorm (Θ x) = bdryCubeNorm x ∧ bdryCubeNorm (Θ_inv x) = bdryCubeNorm x := by
    intro x
    dsimp only [Θ, Θ_inv]
    rw [(hP_norm _).1, (hBot_norm x).1, (hBot_norm (P_inv x)).2, (hP_norm x).2]
    exact ⟨rfl, rfl⟩

  have hMaps_Θ : Set.MapsTo Θ (closedCube3 1) (closedCube3 1) := by
    intro x hx
    rw [hCube_iff, (hGlobNorm x).1, ← hCube_iff]
    exact hx

  have hMaps_Θinv : Set.MapsTo Θ_inv (closedCube3 1) (closedCube3 1) := by
    intro q hq
    rw [hCube_iff, (hGlobNorm q).2, ← hCube_iff]
    exact hq

  have hPLHomeo : IsPLHomeoOn (closedCube3 1) (closedCube3 1) Θ Θ_inv :=
    ⟨hPA_Θ, hPA_Θinv, hMaps_Θ, hMaps_Θinv,
      fun x _ => (hGlobInv x).1, fun y _ => (hGlobInv y).2⟩

  refine ⟨Θ, Θ_inv, planes_Θ, hPLHomeo, hGlobInv, hGlobNorm, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro x r hr0
    constructor
    · dsimp only [Θ]
      have hbot : psr_bot c₀' c₁ r_p (r • x) = r • psr_bot c₀' c₁ r_p x := by
        dsimp only [psr_bot]
        rw [hNorm_smul r hr0 x]
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3]
        · exact (h1d_hom c₀' r_p r (x 0) (bdryCubeNorm x) hr0).1
        · exact (h1d_hom c₁ r_p r (x 1) (bdryCubeNorm x) hr0).1
      rw [hbot, map_smul]
    · dsimp only [Θ_inv]
      rw [map_smul]
      dsimp only [psr_bot_inv]
      rw [hNorm_smul r hr0 (P_inv x)]
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
      · exact (h1d_hom c₀' r_p r ((P_inv x) 0) (bdryCubeNorm (P_inv x)) hr0).2
      · exact (h1d_hom c₁ r_p r ((P_inv x) 1) (bdryCubeNorm (P_inv x)) hr0).2
  · 
    intro q hq
    rw [(hP_pole q hq).1]
    have hPq_norm : bdryCubeNorm (P_inv q) = 1 := by
      rw [(hP_norm q).2, ← hBdryCube_iff]; exact hq
    have hΘq_bdry : Θ_inv q ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, (hGlobNorm q).2, ← hBdryCube_iff]; exact hq
    have hPq_bdry : P_inv q ∈ plCubeBdry 1 := (hBdryCube_iff _).mpr hPq_norm
    have hΘq_0 : (Θ_inv q) 0 = psr_psi1d c₀' r_p ((P_inv q) 0) 1 := by
      dsimp only [Θ_inv, psr_bot_inv]
      rw [(hMkR3_coords _ _ _).1, hPq_norm]
    have hΘq_1 : (Θ_inv q) 1 = psr_psi1d c₁ r_p ((P_inv q) 1) 1 := by
      dsimp only [Θ_inv, psr_bot_inv]
      rw [(hMkR3_coords _ _ _).2.1, hPq_norm]
    have hΘq_2 : (Θ_inv q) 2 = (P_inv q) 2 := by
      dsimp only [Θ_inv, psr_bot_inv]
      rw [(hMkR3_coords _ _ _).2.2]
    dsimp only [bdryPoleSquare]
    simp only [Set.mem_ofPred_eq, bdryFaceProj]
    rw [hΘq_0, hΘq_1, hΘq_2, sub_zero, sub_zero]
    have h0 := (h1d_pole_iff hr hc₀' ((P_inv q) 0)).1
    have h1 := (h1d_pole_iff hr hc₁ ((P_inv q) 1)).1
    simp only [sub_zero] at h0 h1
    rw [← h0, ← h1]
    exact ⟨fun h => ⟨hΘq_bdry, h.2⟩, fun h => ⟨hPq_bdry, h.2⟩⟩
  · 
    intro q hq
    rw [(hP_pole q hq).2]
    have hPq_norm : bdryCubeNorm (P_inv q) = 1 := by
      rw [(hP_norm q).2, ← hBdryCube_iff]; exact hq
    have hΘq_bdry : Θ_inv q ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, (hGlobNorm q).2, ← hBdryCube_iff]; exact hq
    have hPq_bdry : P_inv q ∈ plCubeBdry 1 := (hBdryCube_iff _).mpr hPq_norm
    have hΘq_0 : (Θ_inv q) 0 = psr_psi1d c₀' r_p ((P_inv q) 0) 1 := by
      dsimp only [Θ_inv, psr_bot_inv]
      rw [(hMkR3_coords _ _ _).1, hPq_norm]
    have hΘq_1 : (Θ_inv q) 1 = psr_psi1d c₁ r_p ((P_inv q) 1) 1 := by
      dsimp only [Θ_inv, psr_bot_inv]
      rw [(hMkR3_coords _ _ _).2.1, hPq_norm]
    have hΘq_2 : (Θ_inv q) 2 = (P_inv q) 2 := by
      dsimp only [Θ_inv, psr_bot_inv]
      rw [(hMkR3_coords _ _ _).2.2]
    dsimp only [bdryOpenPoleSquare]
    simp only [Set.mem_ofPred_eq, bdryFaceProj]
    rw [hΘq_0, hΘq_1, hΘq_2, sub_zero, sub_zero]
    have h0 := (h1d_pole_iff hr hc₀' ((P_inv q) 0)).2
    have h1 := (h1d_pole_iff hr hc₁ ((P_inv q) 1)).2
    simp only [sub_zero] at h0 h1
    rw [← h0, ← h1]
    exact ⟨fun h => ⟨hΘq_bdry, h.2⟩, fun h => ⟨hPq_bdry, h.2⟩⟩
  · 
    rintro ⟨hk, hσ_eq, hc0_eq, hc1_eq, hr_eq⟩ x
    obtain ⟨hs_eq, hPid⟩ := hP_std ⟨hk, hσ_eq⟩
    have hc0'_eq : c₀' = 0 := by dsimp only [c₀']; rw [hs_eq, hc0_eq, mul_zero]
    have hphi_id : ∀ t R : ℝ, psr_phi1d 0 (1 / 2) t R = t := by
      intro t R; dsimp only [psr_phi1d]; norm_num
    have hpsi_id : ∀ s R : ℝ, psr_psi1d 0 (1 / 2) s R = s := by
      intro s R; dsimp only [psr_psi1d]; norm_num
    constructor
    · dsimp only [Θ]
      rw [(hPid _).1]
      dsimp only [psr_bot]
      rw [hc0'_eq, hc1_eq, hr_eq, hphi_id, hphi_id, hEqMkR3]
    · dsimp only [Θ_inv]
      rw [(hPid x).2]
      dsimp only [psr_bot_inv]
      rw [hc0'_eq, hc1_eq, hr_eq, hpsi_id, hpsi_id, hEqMkR3]
  · 
    intro C _ _ hC_planes
    let Y : Set R3 := P_inv '' C
    have hY_planes : ∀ n ∈ psr_bot_normals c₀' c₁ r_p,
        (∀ y ∈ Y, inner ℝ n y ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ inner ℝ n y) := by
      intro n hn
      have hp : (P n, (0 : ℝ)) ∈ planes_Θ := List.mem_map_of_mem hn
      rcases hC_planes (P n, 0) hp with hle | hge
      · left
        rintro _ ⟨x, hx, rfl⟩
        rw [← hP_adj]
        exact hle x hx
      · right
        rintro _ ⟨x, hx, rfl⟩
        rw [← hP_adj]
        exact hge x hx
    obtain ⟨L, hDetL, hEqY⟩ := hBotChamber Y hY_planes
    let A : R3 →ᵃ[ℝ] R3 := (L.comp P_inv).toAffineMap
    refine ⟨A, ?_, ?_⟩
    · dsimp only [A]
      rw [LinearMap.toAffineMap_linear, LinearMap.det_comp, hP_det, mul_one]
      exact hDetL
    · intro x hx
      change psr_bot_inv c₀' c₁ r_p (P_inv x) = L (P_inv x)
      exact hEqY (Set.mem_image_of_mem P_inv hx)


theorem std_punctured_cube_unfolding_pl_homeo (hLat : pcut_GlobalPALatticeSpec) :
    ∃ (Ω Ω_inv : R3 → R3) (planes_Ω : List (R3 × ℝ)),
      IsPLHomeoOn (closedCube3 1) (closedCube3 3) Ω Ω_inv ∧
      (∀ x : R3, Ω_inv (Ω x) = x) ∧
      (∀ w : R3, Ω (Ω_inv w) = w) ∧
      (∀ x : R3, bdryCubeNorm (Ω x) = 3 * bdryCubeNorm x) ∧
      (∀ x : R3, ∀ r : ℝ, 0 ≤ r → Ω (r • x) = r • Ω x) ∧
      (∀ x ∈ plCubeBdry 1,
        x ∉ bdryOpenPoleSquare 2 (-1) 0 0 (1 / 2) ↔
          ∃ p ∈ closedSquare2 3, Ω x = bdryLiftTop3 p) ∧
      (∀ x ∈ plCubeBdry 1,
        x ∉ bdryPoleSquare 2 (-1) 0 0 (1 / 2) ↔
          ∃ p : ℝ × ℝ, |p.1| < 3 ∧ |p.2| < 3 ∧ Ω x = bdryLiftTop3 p) ∧
      Ω (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1)) = bdryLiftTop3 (-3, -3) ∧
      (∀ x ∈ plCubeBdry 1,
        0 ≤ x 2 ↔ ∃ p ∈ closedSquare2 (3 / 2), Ω x = bdryLiftTop3 p) ∧
      (∀ C : Set R3, C ⊆ closedCube3 1 → Convex ℝ C →
        (∀ p ∈ planes_Ω, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ A : R3 →ᵃ[ℝ] R3, 0 < LinearMap.det A.linear ∧ Set.EqOn Ω A C) :=
by
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hInnerMk : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hCube_iff : ∀ (R : ℝ) (z : R3), z ∈ closedCube3 R ↔ bdryCubeNorm z ≤ R := by
    intro R z
    constructor
    · intro hz
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) h

  have hOpenCube_iff : ∀ (R : ℝ) (z : R3), z ∈ openCube3 R ↔ bdryCubeNorm z < R := by
    intro R z
    constructor
    · intro hz
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_max_right _ _) h

  have hBdryCube_iff : ∀ (R : ℝ) (z : R3), z ∈ plCubeBdry R ↔ bdryCubeNorm z = R := by
    intro R z
    rw [plCubeBdry, Set.mem_sdiff, hCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  have hNorm_nonneg : ∀ z : R3, 0 ≤ bdryCubeNorm z :=
    fun z => le_trans (abs_nonneg (z 2)) (le_max_right _ _)

  have hMin3_1 : ∀ {a b c : ℝ}, a ≤ b → a ≤ c → min a (min b c) = a :=
    fun h1 h2 => min_eq_left (le_min h1 h2)
  have hMin3_2 : ∀ {a b c : ℝ}, b ≤ a → b ≤ c → min a (min b c) = b := by
    intro a b c h1 h2
    rw [min_eq_left h2, min_eq_right h1]
  have hMin3_3 : ∀ {a b c : ℝ}, c ≤ a → c ≤ b → min a (min b c) = c := by
    intro a b c h1 h2
    rw [min_eq_right h2, min_eq_right h1]

  have hMax0_smul : ∀ (r x : ℝ), 0 ≤ r → max (0 : ℝ) (r * x) = r * max 0 x := by
    intro r x hr
    calc max (0 : ℝ) (r * x) = max (r * 0) (r * x) := by rw [mul_zero]
      _ = r * max 0 x := (mul_max_of_nonneg 0 x hr).symm

  have hScale12_homog : ∀ (M Mp t r : ℝ), 0 ≤ r →
      stdUnfold_scale12 (r * M) (r * Mp) (r * t) = r * stdUnfold_scale12 M Mp t := by
    intro M Mp t r hr
    unfold stdUnfold_scale12
    rw [show -(r * t) = r * (-t) by ring, hMax0_smul r t hr, hMax0_smul r (-t) hr]
    have h1 : 12 * (r * max 0 t) = r * (12 * max 0 t) := by ring
    have h2 : r * max 0 t + r * Mp - r * M = r * (max 0 t + Mp - M) := by ring
    have h3 : 12 * (r * max 0 (-t)) = r * (12 * max 0 (-t)) := by ring
    have h4 : r * max 0 (-t) + r * Mp - r * M = r * (max 0 (-t) + Mp - M) := by ring
    rw [h1, h2, h3, h4, ← mul_min_of_nonneg _ _ hr, ← mul_min_of_nonneg _ _ hr]
    ring

  have hContourU_homog : ∀ (M z R r : ℝ), 0 ≤ r →
      stdUnfold_contourU (r * M) (r * z) (r * R) = r * stdUnfold_contourU M z R := by
    intro M z R r hr
    unfold stdUnfold_contourU
    rw [show r * z - r * M = r * (z - M) by ring,
        show -(r * z) - r * M = r * (-z - M) by ring,
        hMax0_smul r (z - M) hr, hMax0_smul r (-z - M) hr]
    ring

  have hUToV_homog : ∀ (u R r : ℝ), 0 ≤ r →
      stdUnfold_uToV (r * u) (r * R) = r * stdUnfold_uToV u R := by
    intro u R r hr
    unfold stdUnfold_uToV
    rw [show r * u - r * R = r * (u - R) by ring,
        show r * u - 3 * (r * R) = r * (u - 3 * R) by ring,
        show r * u - (7 / 2 : ℝ) * (r * R) = r * (u - (7 / 2 : ℝ) * R) by ring,
        show r * u - (15 / 4 : ℝ) * (r * R) = r * (u - (15 / 4 : ℝ) * R) by ring,
        hMax0_smul r _ hr, hMax0_smul r _ hr, hMax0_smul r _ hr, hMax0_smul r _ hr]
    ring

  have hScale12_neg : ∀ M Mp t : ℝ,
      stdUnfold_scale12 M Mp (-t) = -stdUnfold_scale12 M Mp t := by
    intro M Mp t
    unfold stdUnfold_scale12
    rw [neg_neg]
    ring

  have hUnscale12_neg : ∀ M Mp s : ℝ,
      stdUnfold_unscale12 M Mp (-s) = -stdUnfold_unscale12 M Mp s := by
    intro M Mp s
    unfold stdUnfold_unscale12
    rw [neg_neg]
    ring

  have hScale12_nonneg_eval : ∀ (M Mp t : ℝ), M ≤ Mp → 0 ≤ t →
      stdUnfold_scale12 M Mp t = min (12 * t) (t + Mp - M) := by
    intro M Mp t hMMp ht0
    unfold stdUnfold_scale12
    rw [max_eq_right ht0, max_eq_left (by linarith : -t ≤ 0)]
    have h0 : min (12 * (0 : ℝ)) (0 + Mp - M) = 0 := by
      rw [mul_zero, min_eq_left (by linarith)]
    rw [h0, sub_zero]

  have hUnscale12_nonneg_eval : ∀ (M Mp s : ℝ), M ≤ Mp → 0 ≤ s →
      stdUnfold_unscale12 M Mp s = max ((1 / 12 : ℝ) * s) (s - (Mp - M)) := by
    intro M Mp s hMMp hs0
    unfold stdUnfold_unscale12
    rw [max_eq_right hs0, max_eq_left (by linarith : -s ≤ 0)]
    have h0 : max ((1 / 12 : ℝ) * 0) (0 - (Mp - M)) = 0 := by
      rw [mul_zero, max_eq_left (by linarith)]
    rw [h0, sub_zero]

  have hScale12_nonneg_props : ∀ (M Mp t : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M → 0 ≤ t → t ≤ M →
      0 ≤ stdUnfold_scale12 M Mp t ∧
      stdUnfold_scale12 M Mp t ≤ Mp ∧
      stdUnfold_unscale12 M Mp (stdUnfold_scale12 M Mp t) = t := by
    intro M Mp t _ hMMp _ ht0 htM
    rw [hScale12_nonneg_eval M Mp t hMMp ht0]
    have hs0 : 0 ≤ min (12 * t) (t + Mp - M) := le_min (by linarith) (by linarith)
    have hsMp : min (12 * t) (t + Mp - M) ≤ Mp :=
      le_trans (min_le_right _ _) (by linarith)
    refine ⟨hs0, hsMp, ?_⟩
    rw [hUnscale12_nonneg_eval M Mp _ hMMp hs0]
    rcases le_total (12 * t) (t + Mp - M) with hle | hge
    · rw [min_eq_left hle, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right hge, max_eq_right (by linarith)]
      ring

  have hUnscale12_nonneg_props : ∀ (M Mp s : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M → 0 ≤ s → s ≤ Mp →
      0 ≤ stdUnfold_unscale12 M Mp s ∧
      stdUnfold_unscale12 M Mp s ≤ M ∧
      stdUnfold_scale12 M Mp (stdUnfold_unscale12 M Mp s) = s := by
    intro M Mp s _ hMMp hMp12 hs0 hsMp
    rw [hUnscale12_nonneg_eval M Mp s hMMp hs0]
    have ht0 : 0 ≤ max ((1 / 12 : ℝ) * s) (s - (Mp - M)) :=
      le_trans (by linarith : (0 : ℝ) ≤ (1 / 12 : ℝ) * s) (le_max_left _ _)
    have htM : max ((1 / 12 : ℝ) * s) (s - (Mp - M)) ≤ M :=
      max_le (by linarith) (by linarith)
    refine ⟨ht0, htM, ?_⟩
    rw [hScale12_nonneg_eval M Mp _ hMMp ht0]
    rcases le_total ((1 / 12 : ℝ) * s) (s - (Mp - M)) with hle | hge
    · rw [max_eq_right hle, min_eq_right (by linarith)]
      ring
    · rw [max_eq_left hge, min_eq_left (by linarith)]
      ring

  have hScale12_top : ∀ (M Mp : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M →
      stdUnfold_scale12 M Mp M = Mp := by
    intro M Mp hM0 hMMp hMp12
    rw [hScale12_nonneg_eval M Mp M hMMp hM0, min_eq_right (by linarith)]
    ring

  have hUnscale12_top : ∀ (M Mp : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M →
      stdUnfold_unscale12 M Mp Mp = M := by
    intro M Mp hM0 hMMp hMp12
    rw [hUnscale12_nonneg_eval M Mp Mp hMMp (le_trans hM0 hMMp), max_eq_right (by linarith)]
    ring

  have hScale12_full : ∀ (M Mp t : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M → |t| ≤ M →
      |stdUnfold_scale12 M Mp t| = stdUnfold_scale12 M Mp |t| ∧
      |stdUnfold_scale12 M Mp t| ≤ Mp ∧
      stdUnfold_unscale12 M Mp (stdUnfold_scale12 M Mp t) = t := by
    intro M Mp t hM0 hMMp hMp12 ht
    rcases le_total 0 t with ht0 | ht_neg
    · have ht_abs : |t| = t := abs_of_nonneg ht0
      rw [ht_abs] at ht ⊢
      obtain ⟨hs0, hsMp, hinv⟩ := hScale12_nonneg_props M Mp t hM0 hMMp hMp12 ht0 ht
      rw [abs_of_nonneg hs0]
      exact ⟨rfl, hsMp, hinv⟩
    · have ht_abs : |t| = -t := abs_of_nonpos ht_neg
      rw [ht_abs] at ht ⊢
      obtain ⟨hs0, hsMp, hinv⟩ :=
        hScale12_nonneg_props M Mp (-t) hM0 hMMp hMp12 (by linarith) ht
      have hneg_t : stdUnfold_scale12 M Mp t = -stdUnfold_scale12 M Mp (-t) := by
        conv_lhs => rw [show t = -(-t) by ring, hScale12_neg]
      rw [hneg_t, abs_neg, abs_of_nonneg hs0, hUnscale12_neg, hinv, neg_neg]
      exact ⟨rfl, hsMp, rfl⟩

  have hUnscale12_full : ∀ (M Mp s : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M → |s| ≤ Mp →
      |stdUnfold_unscale12 M Mp s| = stdUnfold_unscale12 M Mp |s| ∧
      |stdUnfold_unscale12 M Mp s| ≤ M ∧
      stdUnfold_scale12 M Mp (stdUnfold_unscale12 M Mp s) = s := by
    intro M Mp s hM0 hMMp hMp12 hs
    rcases le_total 0 s with hs0 | hs_neg
    · have hs_abs : |s| = s := abs_of_nonneg hs0
      rw [hs_abs] at hs ⊢
      obtain ⟨ht0, htM, hinv⟩ := hUnscale12_nonneg_props M Mp s hM0 hMMp hMp12 hs0 hs
      rw [abs_of_nonneg ht0]
      exact ⟨rfl, htM, hinv⟩
    · have hs_abs : |s| = -s := abs_of_nonpos hs_neg
      rw [hs_abs] at hs ⊢
      obtain ⟨ht0, htM, hinv⟩ :=
        hUnscale12_nonneg_props M Mp (-s) hM0 hMMp hMp12 (by linarith) hs
      have hneg_s : stdUnfold_unscale12 M Mp s = -stdUnfold_unscale12 M Mp (-s) := by
        conv_lhs => rw [show s = -(-s) by ring, hUnscale12_neg]
      rw [hneg_s, abs_neg, abs_of_nonneg ht0, hScale12_neg, hinv, neg_neg]
      exact ⟨rfl, htM, rfl⟩

  have hScale12_max : ∀ (M Mp t₀ t₁ : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M →
      max (|t₀|) (|t₁|) = M →
      max (|stdUnfold_scale12 M Mp t₀|) (|stdUnfold_scale12 M Mp t₁|) = Mp := by
    intro M Mp t₀ t₁ hM0 hMMp hMp12 hmax
    have ht₀ : |t₀| ≤ M := hmax ▸ le_max_left _ _
    have ht₁ : |t₁| ≤ M := hmax ▸ le_max_right _ _
    obtain ⟨heq₀, hle₀, _⟩ := hScale12_full M Mp t₀ hM0 hMMp hMp12 ht₀
    obtain ⟨heq₁, hle₁, _⟩ := hScale12_full M Mp t₁ hM0 hMMp hMp12 ht₁
    refine le_antisymm (max_le hle₀ hle₁) ?_
    have hge : M ≤ max (|t₀|) (|t₁|) := ge_of_eq hmax
    rcases le_max_iff.mp hge with h0 | h1
    · have hEqM : |t₀| = M := le_antisymm ht₀ h0
      calc Mp = stdUnfold_scale12 M Mp M := (hScale12_top M Mp hM0 hMMp hMp12).symm
        _ = stdUnfold_scale12 M Mp |t₀| := by rw [hEqM]
        _ = |stdUnfold_scale12 M Mp t₀| := heq₀.symm
        _ ≤ max (|stdUnfold_scale12 M Mp t₀|) (|stdUnfold_scale12 M Mp t₁|) := le_max_left _ _
    · have hEqM : |t₁| = M := le_antisymm ht₁ h1
      calc Mp = stdUnfold_scale12 M Mp M := (hScale12_top M Mp hM0 hMMp hMp12).symm
        _ = stdUnfold_scale12 M Mp |t₁| := by rw [hEqM]
        _ = |stdUnfold_scale12 M Mp t₁| := heq₁.symm
        _ ≤ max (|stdUnfold_scale12 M Mp t₀|) (|stdUnfold_scale12 M Mp t₁|) := le_max_right _ _

  have hUnscale12_max : ∀ (M Mp s₀ s₁ : ℝ), 0 ≤ M → M ≤ Mp → Mp ≤ 12 * M →
      max (|s₀|) (|s₁|) = Mp →
      max (|stdUnfold_unscale12 M Mp s₀|) (|stdUnfold_unscale12 M Mp s₁|) = M := by
    intro M Mp s₀ s₁ hM0 hMMp hMp12 hmax
    have hs₀ : |s₀| ≤ Mp := hmax ▸ le_max_left _ _
    have hs₁ : |s₁| ≤ Mp := hmax ▸ le_max_right _ _
    obtain ⟨heq₀, hle₀, _⟩ := hUnscale12_full M Mp s₀ hM0 hMMp hMp12 hs₀
    obtain ⟨heq₁, hle₁, _⟩ := hUnscale12_full M Mp s₁ hM0 hMMp hMp12 hs₁
    refine le_antisymm (max_le hle₀ hle₁) ?_
    have hge : Mp ≤ max (|s₀|) (|s₁|) := ge_of_eq hmax
    rcases le_max_iff.mp hge with h0 | h1
    · have hEqMp : |s₀| = Mp := le_antisymm hs₀ h0
      calc M = stdUnfold_unscale12 M Mp Mp := (hUnscale12_top M Mp hM0 hMMp hMp12).symm
        _ = stdUnfold_unscale12 M Mp |s₀| := by rw [hEqMp]
        _ = |stdUnfold_unscale12 M Mp s₀| := heq₀.symm
        _ ≤ max (|stdUnfold_unscale12 M Mp s₀|) (|stdUnfold_unscale12 M Mp s₁|) := le_max_left _ _
    · have hEqMp : |s₁| = Mp := le_antisymm hs₁ h1
      calc M = stdUnfold_unscale12 M Mp Mp := (hUnscale12_top M Mp hM0 hMMp hMp12).symm
        _ = stdUnfold_unscale12 M Mp |s₁| := by rw [hEqMp]
        _ = |stdUnfold_unscale12 M Mp s₁| := heq₁.symm
        _ ≤ max (|stdUnfold_unscale12 M Mp s₀|) (|stdUnfold_unscale12 M Mp s₁|) := le_max_right _ _

  have hContour_fwd : ∀ (R M z : ℝ), 0 ≤ R → 0 ≤ M → max M (|z|) = R →
      0 ≤ stdUnfold_contourU M z R ∧
      stdUnfold_contourU M z R ≤ 4 * R ∧
      min (stdUnfold_contourU M z R) (min R (4 * R - stdUnfold_contourU M z R)) = M ∧
      max (-R) (min R (2 * R - stdUnfold_contourU M z R)) = z := by
    intro R M z hR0 hM0 hmax
    have hMR : M ≤ R := hmax ▸ le_max_left _ _
    have hz_abs : |z| ≤ R := hmax ▸ le_max_right _ _
    rcases abs_le.mp hz_abs with ⟨hz_lo, hz_hi⟩
    have hge : R ≤ max M (|z|) := ge_of_eq hmax
    rcases le_max_iff.mp hge with hM_ge | hz_ge
    · have hMR_eq : M = R := le_antisymm hMR hM_ge
      have hu_eq : stdUnfold_contourU M z R = 2 * R - z := by
        unfold stdUnfold_contourU
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      rw [hu_eq]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · rw [min_eq_left (by linarith : R ≤ 4 * R - (2 * R - z)),
            min_eq_right (by linarith : R ≤ 2 * R - z)]
        exact hMR_eq.symm
      · rw [show 2 * R - (2 * R - z) = z by ring,
            min_eq_right hz_hi, max_eq_right hz_lo]
    · rcases le_abs.mp hz_ge with hz_pos | hz_neg
      · have hz_eq : z = R := le_antisymm hz_hi hz_pos
        have hu_eq : stdUnfold_contourU M z R = M := by
          unfold stdUnfold_contourU
          rw [hz_eq, max_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        rw [hu_eq]
        refine ⟨hM0, by linarith, ?_, ?_⟩
        · rw [min_eq_left (by linarith : R ≤ 4 * R - M), min_eq_left hMR]
        · rw [min_eq_left (by linarith : R ≤ 2 * R - M), max_eq_right (by linarith)]
          exact hz_eq.symm
      · have hz_eq : z = -R := by linarith
        have hu_eq : stdUnfold_contourU M z R = 4 * R - M := by
          unfold stdUnfold_contourU
          rw [hz_eq, max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        rw [hu_eq]
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · rw [show 4 * R - (4 * R - M) = M by ring,
              min_eq_right hMR, min_eq_right (by linarith)]
        · rw [min_eq_right (by linarith : 2 * R - (4 * R - M) ≤ R),
              max_eq_left (by linarith)]
          exact hz_eq.symm

  have hContour_rev : ∀ (R u : ℝ), 0 ≤ R → 0 ≤ u → u ≤ 4 * R →
      let M := min u (min R (4 * R - u))
      let z := max (-R) (min R (2 * R - u))
      0 ≤ M ∧ max M (|z|) = R ∧ stdUnfold_contourU M z R = u := by
    intro R u hR0 hu0 hu4
    dsimp only
    rcases le_total u R with hu1 | hu1
    · have hM : min u (min R (4 * R - u)) = u := by
        rw [min_eq_left (by linarith : R ≤ 4 * R - u), min_eq_left hu1]
      have hz : max (-R) (min R (2 * R - u)) = R := by
        rw [min_eq_left (by linarith : R ≤ 2 * R - u), max_eq_right (by linarith)]
      rw [hM, hz, abs_of_nonneg hR0, max_eq_right hu1]
      refine ⟨hu0, rfl, ?_⟩
      unfold stdUnfold_contourU
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_total u (3 * R) with hu3 | hu3
      · have hM : min u (min R (4 * R - u)) = R := by
          rw [min_eq_left (by linarith : R ≤ 4 * R - u), min_eq_right hu1]
        have hz : max (-R) (min R (2 * R - u)) = 2 * R - u := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hz_abs : |2 * R - u| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hM, hz, max_eq_left hz_abs]
        refine ⟨hR0, rfl, ?_⟩
        unfold stdUnfold_contourU
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · have hM : min u (min R (4 * R - u)) = 4 * R - u := by
          rw [min_eq_right (by linarith : 4 * R - u ≤ R), min_eq_right (by linarith)]
        have hz : max (-R) (min R (2 * R - u)) = -R := by
          rw [min_eq_right (by linarith : 2 * R - u ≤ R), max_eq_left (by linarith)]
        rw [hM, hz, abs_neg, abs_of_nonneg hR0, max_eq_right (by linarith)]
        refine ⟨by linarith, rfl, ?_⟩
        unfold stdUnfold_contourU
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring

  have hUToV_fwd : ∀ (R u : ℝ), 0 ≤ R → 0 ≤ u → u ≤ 4 * R →
      let v := stdUnfold_uToV u R
      let M := min u (min R (4 * R - u))
      let Mp := min v (min (3 * R) (12 * R - v))
      0 ≤ v ∧ v ≤ 12 * R ∧ stdUnfold_vToU v R = u ∧ M ≤ Mp ∧ Mp ≤ 12 * M := by
    intro R u hR0 hu0 hu4
    dsimp only
    rcases le_total u R with hu1 | hu1
    · have hv : stdUnfold_uToV u R = u := by
        unfold stdUnfold_uToV
        rw [max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hM : min u (min R (4 * R - u)) = u := hMin3_1 hu1 (by linarith)
      rw [hv, hM]
      have hMp : min u (min (3 * R) (12 * R - u)) = u := hMin3_1 (by linarith) (by linarith)
      rw [hMp]
      refine ⟨hu0, by linarith, ?_, le_rfl, by linarith⟩
      unfold stdUnfold_vToU
      rw [max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_total u (3 * R) with hu3 | hu3
      · have hv : stdUnfold_uToV u R = (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * R := by
          unfold stdUnfold_uToV
          rw [max_eq_right (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
        have hM : min u (min R (4 * R - u)) = R := hMin3_2 hu1 (by linarith)
        rw [hv, hM]
        let v₀ : ℝ := (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * R
        have hv₀_lo : R ≤ v₀ := by dsimp [v₀]; linarith
        have hv₀_hi : v₀ ≤ 2 * R := by dsimp [v₀]; linarith
        have hMp : min v₀ (min (3 * R) (12 * R - v₀)) = v₀ :=
          hMin3_1 (by linarith) (by linarith)
        change 0 ≤ v₀ ∧ v₀ ≤ 12 * R ∧ stdUnfold_vToU v₀ R = u ∧
          R ≤ min v₀ (min (3 * R) (12 * R - v₀)) ∧ min v₀ (min (3 * R) (12 * R - v₀)) ≤ 12 * R
        rw [hMp]
        refine ⟨by linarith, by linarith, ?_, hv₀_lo, by linarith⟩
        unfold stdUnfold_vToU
        rw [max_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        dsimp [v₀]
        ring
      · have hM : min u (min R (4 * R - u)) = 4 * R - u := hMin3_3 (by linarith) (by linarith)
        rw [hM]
        rcases le_total u ((7 / 2 : ℝ) * R) with hu72 | hu72
        · have hv : stdUnfold_uToV u R = 2 * u - 4 * R := by
            unfold stdUnfold_uToV
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]
            ring
          rw [hv]
          let v₀ : ℝ := 2 * u - 4 * R
          have hv₀_lo : 2 * R ≤ v₀ := by dsimp [v₀]; linarith
          have hv₀_hi : v₀ ≤ 3 * R := by dsimp [v₀]; linarith
          have hMp : min v₀ (min (3 * R) (12 * R - v₀)) = v₀ :=
            hMin3_1 hv₀_hi (by linarith)
          change 0 ≤ v₀ ∧ v₀ ≤ 12 * R ∧ stdUnfold_vToU v₀ R = u ∧
            4 * R - u ≤ min v₀ (min (3 * R) (12 * R - v₀)) ∧
            min v₀ (min (3 * R) (12 * R - v₀)) ≤ 12 * (4 * R - u)
          rw [hMp]
          refine ⟨by linarith, by linarith, ?_, by dsimp [v₀]; linarith, by dsimp [v₀]; linarith⟩
          unfold stdUnfold_vToU
          rw [max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]
          dsimp [v₀]
          ring
        · rcases le_total u ((15 / 4 : ℝ) * R) with hu154 | hu154
          · have hv : stdUnfold_uToV u R = 24 * u - 81 * R := by
              unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_right (by linarith), max_eq_left (by linarith)]
              ring
            rw [hv]
            let v₀ : ℝ := 24 * u - 81 * R
            have hv₀_lo : 3 * R ≤ v₀ := by dsimp [v₀]; linarith
            have hv₀_hi : v₀ ≤ 9 * R := by dsimp [v₀]; linarith
            have hMp : min v₀ (min (3 * R) (12 * R - v₀)) = 3 * R :=
              hMin3_2 hv₀_lo (by linarith)
            change 0 ≤ v₀ ∧ v₀ ≤ 12 * R ∧ stdUnfold_vToU v₀ R = u ∧
              4 * R - u ≤ min v₀ (min (3 * R) (12 * R - v₀)) ∧
              min v₀ (min (3 * R) (12 * R - v₀)) ≤ 12 * (4 * R - u)
            rw [hMp]
            refine ⟨by linarith, by linarith, ?_, by linarith, by linarith⟩
            unfold stdUnfold_vToU
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_right (by linarith), max_eq_left (by linarith)]
            dsimp [v₀]
            ring
          · have hv : stdUnfold_uToV u R = 12 * u - 36 * R := by
              unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_right (by linarith), max_eq_right (by linarith)]
              ring
            rw [hv]
            let v₀ : ℝ := 12 * u - 36 * R
            have hv₀_lo : 9 * R ≤ v₀ := by dsimp [v₀]; linarith
            have hv₀_hi : v₀ ≤ 12 * R := by dsimp [v₀]; linarith
            have hMp : min v₀ (min (3 * R) (12 * R - v₀)) = 12 * R - v₀ :=
              hMin3_3 (by linarith) (by linarith)
            change 0 ≤ v₀ ∧ v₀ ≤ 12 * R ∧ stdUnfold_vToU v₀ R = u ∧
              4 * R - u ≤ min v₀ (min (3 * R) (12 * R - v₀)) ∧
              min v₀ (min (3 * R) (12 * R - v₀)) ≤ 12 * (4 * R - u)
            rw [hMp]
            refine ⟨by linarith, hv₀_hi, ?_, by dsimp [v₀]; linarith, by dsimp [v₀]; linarith⟩
            unfold stdUnfold_vToU
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_right (by linarith), max_eq_right (by linarith)]
            dsimp [v₀]
            ring

  have hVToU_fwd : ∀ (R v : ℝ), 0 ≤ R → 0 ≤ v → v ≤ 12 * R →
      0 ≤ stdUnfold_vToU v R ∧
      stdUnfold_vToU v R ≤ 4 * R ∧
      stdUnfold_uToV (stdUnfold_vToU v R) R = v := by
    intro R v hR0 hv0 hv12
    rcases le_total v R with hv1 | hv1
    · have hu : stdUnfold_vToU v R = v := by
        unfold stdUnfold_vToU
        rw [max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      rw [hu]
      refine ⟨hv0, by linarith, ?_⟩
      unfold stdUnfold_uToV
      rw [max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_total v (2 * R) with hv2 | hv2
      · have hu : stdUnfold_vToU v R = 2 * v - R := by
          unfold stdUnfold_vToU
          rw [max_eq_right (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
        rw [hu]
        refine ⟨by linarith, by linarith, ?_⟩
        unfold stdUnfold_uToV
        rw [max_eq_right (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · rcases le_total v (3 * R) with hv3 | hv3
        · have hu : stdUnfold_vToU v R = (1 / 2 : ℝ) * v + 2 * R := by
            unfold stdUnfold_vToU
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]
            ring
          rw [hu]
          refine ⟨by linarith, by linarith, ?_⟩
          unfold stdUnfold_uToV
          rw [max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
        · rcases le_total v (9 * R) with hv9 | hv9
          · have hu : stdUnfold_vToU v R = (1 / 24 : ℝ) * v + (27 / 8 : ℝ) * R := by
              unfold stdUnfold_vToU
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_right (by linarith), max_eq_left (by linarith)]
              ring
            rw [hu]
            refine ⟨by linarith, by linarith, ?_⟩
            unfold stdUnfold_uToV
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_right (by linarith), max_eq_left (by linarith)]
            ring
          · have hu : stdUnfold_vToU v R = (1 / 12 : ℝ) * v + 3 * R := by
              unfold stdUnfold_vToU
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_right (by linarith), max_eq_right (by linarith)]
              ring
            rw [hu]
            refine ⟨by linarith, by linarith, ?_⟩
            unfold stdUnfold_uToV
            rw [max_eq_right (by linarith), max_eq_right (by linarith),
                max_eq_right (by linarith), max_eq_right (by linarith)]
            ring

  have hUnitThresholds : ∀ (M z : ℝ), 0 ≤ M → max M (|z|) = 1 →
      let v := stdUnfold_uToV (stdUnfold_contourU M z 1) 1
      let Mp := min v (min 3 (12 - v))
      let w₂ := max (-3) (min 3 (6 - v))
      (¬ (z = -1 ∧ M < 1 / 2) ↔ w₂ = 3 ∧ Mp ≤ 3) ∧
      (¬ (z = -1 ∧ M ≤ 1 / 2) ↔ w₂ = 3 ∧ Mp < 3) ∧
      (0 ≤ z ↔ w₂ = 3 ∧ Mp ≤ 3 / 2) := by
    intro M z hM0 hmax
    dsimp only
    let u : ℝ := stdUnfold_contourU M z 1
    let v : ℝ := stdUnfold_uToV u 1
    let Mp : ℝ := min v (min 3 (12 - v))
    let w₂ : ℝ := max (-3) (min 3 (6 - v))
    obtain ⟨hu0, hu4, _, _⟩ := hContour_fwd 1 M z (by norm_num) hM0 hmax
    obtain ⟨hv0, hv12, _, _, _⟩ := hUToV_fwd 1 u (by norm_num) hu0 (by linarith)
    have hV_le3_props : v ≤ 3 → w₂ = 3 ∧ Mp = v := by
      intro hv3
      refine ⟨?_, ?_⟩
      · dsimp [w₂]
        rw [min_eq_left (by linarith : 3 ≤ 6 - v), max_eq_right (by norm_num)]
      · dsimp [Mp]
        rw [min_eq_left (by linarith : 3 ≤ 12 - v), min_eq_left hv3]
    have hW2_eq3_imp : w₂ = 3 → v ≤ 3 := by
      intro hw3
      by_contra hgt
      have hv_gt : 3 < v := not_le.mp hgt
      have hmin_lt : min 3 (6 - v) < 3 := by
        rw [min_eq_right (by linarith)]
        linarith
      have hw_lt : w₂ < 3 := by
        dsimp [w₂]
        exact max_lt (by norm_num) hmin_lt
      linarith
    have hCond1_v : (w₂ = 3 ∧ Mp ≤ 3) ↔ v ≤ 3 := by
      constructor
      · exact fun ⟨hw, _⟩ => hW2_eq3_imp hw
      · intro hv3
        obtain ⟨hw, hMp_eq⟩ := hV_le3_props hv3
        exact ⟨hw, hMp_eq ▸ hv3⟩
    have hCond2_v : (w₂ = 3 ∧ Mp < 3) ↔ v < 3 := by
      constructor
      · rintro ⟨hw, hMp_lt⟩
        have hv3 := hW2_eq3_imp hw
        rwa [(hV_le3_props hv3).2] at hMp_lt
      · intro hv_lt
        obtain ⟨hw, hMp_eq⟩ := hV_le3_props (le_of_lt hv_lt)
        exact ⟨hw, hMp_eq ▸ hv_lt⟩
    have hCond3_v : (w₂ = 3 ∧ Mp ≤ 3 / 2) ↔ v ≤ 3 / 2 := by
      constructor
      · rintro ⟨hw, hMp_le⟩
        have hv3 := hW2_eq3_imp hw
        rwa [(hV_le3_props hv3).2] at hMp_le
      · intro hv_le
        obtain ⟨hw, hMp_eq⟩ := hV_le3_props (by linarith)
        exact ⟨hw, hMp_eq ▸ hv_le⟩
    have hUV_3 : v ≤ 3 ↔ u ≤ 7 / 2 := by
      rcases le_total u 1 with h1 | h1
      · have hv_eq : v = u := by
          dsimp [v]; unfold stdUnfold_uToV
          rw [max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        rw [hv_eq]; constructor <;> intro <;> linarith
      · rcases le_total u 3 with h3 | h3
        · have hv_eq : v = (1 / 2 : ℝ) * u + 1 / 2 := by
            dsimp [v]; unfold stdUnfold_uToV
            rw [max_eq_right (by linarith), max_eq_left (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]; ring
          rw [hv_eq]; constructor <;> intro <;> linarith
        · rcases le_total u (7 / 2) with h72 | h72
          · have hv_eq : v = 2 * u - 4 := by
              dsimp [v]; unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_left (by linarith), max_eq_left (by linarith)]; ring
            rw [hv_eq]; constructor <;> intro <;> linarith
          · rcases le_total u (15 / 4) with h154 | h154
            · have hv_eq : v = 24 * u - 81 := by
                dsimp [v]; unfold stdUnfold_uToV
                rw [max_eq_right (by linarith), max_eq_right (by linarith),
                    max_eq_right (by linarith), max_eq_left (by linarith)]; ring
              rw [hv_eq]; constructor <;> intro h <;> linarith
            · have hv_eq : v = 12 * u - 36 := by
                dsimp [v]; unfold stdUnfold_uToV
                rw [max_eq_right (by linarith), max_eq_right (by linarith),
                    max_eq_right (by linarith), max_eq_right (by linarith)]; ring
              rw [hv_eq]; constructor <;> intro h <;> linarith
    have hUV_lt3 : v < 3 ↔ u < 7 / 2 := by
      rcases le_total u (7 / 2) with h72 | h72
      · rcases lt_or_eq_of_le h72 with hlt | heq
        · rcases le_total u 3 with h3 | h3
          · have hv_le : v ≤ 2 := by
              rcases le_total u 1 with h1 | h1
              · have hv_eq : v = u := by
                  dsimp [v]; unfold stdUnfold_uToV
                  rw [max_eq_left (by linarith), max_eq_left (by linarith),
                      max_eq_left (by linarith), max_eq_left (by linarith)]; ring
                linarith
              · have hv_eq : v = (1 / 2 : ℝ) * u + 1 / 2 := by
                  dsimp [v]; unfold stdUnfold_uToV
                  rw [max_eq_right (by linarith), max_eq_left (by linarith),
                      max_eq_left (by linarith), max_eq_left (by linarith)]; ring
                linarith
            exact ⟨fun _ => hlt, fun _ => by linarith⟩
          · have hv_eq : v = 2 * u - 4 := by
              dsimp [v]; unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_left (by linarith), max_eq_left (by linarith)]; ring
            rw [hv_eq]; constructor <;> intro h <;> linarith
        · have hv_eq : v = 3 := by
            dsimp [v]; rw [heq]; unfold stdUnfold_uToV
            rw [max_eq_right (by norm_num), max_eq_right (by norm_num),
                max_eq_left (by norm_num), max_eq_left (by norm_num)]; norm_num
          rw [hv_eq, heq]; constructor <;> intro h <;> linarith
      · have hv_ge3 : 3 ≤ v := by
          rcases le_total u (15 / 4) with h154 | h154
          · have hv_eq : v = 24 * u - 81 := by
              dsimp [v]; unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_right (by linarith), max_eq_left (by linarith)]; ring
            linarith
          · have hv_eq : v = 12 * u - 36 := by
              dsimp [v]; unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_right (by linarith), max_eq_right (by linarith)]; ring
            linarith
        exact ⟨fun h => by linarith, fun h => by linarith⟩
    have hUV_32 : v ≤ 3 / 2 ↔ u ≤ 2 := by
      rcases le_total u 1 with h1 | h1
      · have hv_eq : v = u := by
          dsimp [v]; unfold stdUnfold_uToV
          rw [max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        rw [hv_eq]; constructor <;> intro <;> linarith
      · rcases le_total u 3 with h3 | h3
        · have hv_eq : v = (1 / 2 : ℝ) * u + 1 / 2 := by
            dsimp [v]; unfold stdUnfold_uToV
            rw [max_eq_right (by linarith), max_eq_left (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]; ring
          rw [hv_eq]; constructor <;> intro <;> linarith
        · have hv_ge2 : 2 ≤ v := by
            rcases le_total u (7 / 2) with h72 | h72
            · have hv_eq : v = 2 * u - 4 := by
                dsimp [v]; unfold stdUnfold_uToV
                rw [max_eq_right (by linarith), max_eq_right (by linarith),
                    max_eq_left (by linarith), max_eq_left (by linarith)]; ring
              linarith
            · by_contra hlt2
              have hv3 : v ≤ 3 := by linarith
              have hu72 := hUV_3.mp hv3
              have h_eq : u = 7 / 2 := le_antisymm hu72 h72
              have hv_eq3 : v = 3 := by
                dsimp [v]; rw [h_eq]; unfold stdUnfold_uToV
                rw [max_eq_right (by norm_num), max_eq_right (by norm_num),
                    max_eq_left (by norm_num), max_eq_left (by norm_num)]; norm_num
              linarith
          constructor <;> intro h <;> linarith
    change (¬ (z = -1 ∧ M < 1 / 2) ↔ w₂ = 3 ∧ Mp ≤ 3) ∧
      (¬ (z = -1 ∧ M ≤ 1 / 2) ↔ w₂ = 3 ∧ Mp < 3) ∧
      (0 ≤ z ↔ w₂ = 3 ∧ Mp ≤ 3 / 2)
    rw [hCond1_v, hCond2_v, hCond3_v, hUV_3, hUV_lt3, hUV_32]
    have hM1 : M ≤ 1 := hmax ▸ le_max_left _ _
    have hz_abs : |z| ≤ 1 := hmax ▸ le_max_right _ _
    rcases abs_le.mp hz_abs with ⟨hz_lo, hz_hi⟩
    have hge : 1 ≤ max M (|z|) := ge_of_eq hmax
    rcases le_max_iff.mp hge with hM_ge | hz_ge
    · have hM_eq : M = 1 := le_antisymm hM1 hM_ge
      have hu_eq : u = 2 - z := by
        dsimp [u]; unfold stdUnfold_contourU
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      rw [hu_eq, hM_eq]
      refine ⟨⟨fun _ => by linarith, fun _ ⟨_, hlt⟩ => by norm_num at hlt⟩,
              ⟨fun _ => by linarith, fun _ ⟨_, hle⟩ => by norm_num at hle⟩,
              ⟨fun hz0 => by linarith, fun hu2 => by linarith⟩⟩
    · rcases le_abs.mp hz_ge with hz_pos | hz_neg
      · have hz_eq : z = 1 := le_antisymm hz_hi hz_pos
        have hu_eq : u = M := by
          dsimp [u]; unfold stdUnfold_contourU
          rw [hz_eq, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        rw [hu_eq, hz_eq]
        refine ⟨⟨fun _ => by linarith, fun _ ⟨hz1, _⟩ => by norm_num at hz1⟩,
                ⟨fun _ => by linarith, fun _ ⟨hz1, _⟩ => by norm_num at hz1⟩,
                ⟨fun _ => by linarith, fun _ => by norm_num⟩⟩
      · have hz_eq : z = -1 := by linarith
        have hu_eq : u = 4 - M := by
          dsimp [u]; unfold stdUnfold_contourU
          rw [hz_eq, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        rw [hu_eq, hz_eq]
        refine ⟨⟨fun h => by
                  have h' : ¬ (M < 1 / 2) := fun hm => h ⟨rfl, hm⟩
                  linarith,
                fun hu72 ⟨_, hm⟩ => by linarith⟩,
                ⟨fun h => by
                  have h' : ¬ (M ≤ 1 / 2) := fun hm => h ⟨rfl, hm⟩
                  linarith,
                fun hu72 ⟨_, hm⟩ => by linarith⟩,
                ⟨fun h => by norm_num at h, fun hu2 => by linarith⟩⟩

  have hCubePart : ∀ R : ℝ, 0 < R → IsPolyCellPartition (closedCube3 R) [pullbackCubePlanes R] := by
    intro R hR
    have hCellEq : polyCellSet (pullbackCubePlanes R) = closedCube3 R := by
      ext x
      simp only [polyCellSet, pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hInnerMk]
      constructor
      · rintro ⟨h0p, h0m, h1p, h1m, h2p, h2m⟩ i
        fin_cases i
        · change |x 0| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 1| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change |x 2| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · intro hx
        have h0 := abs_le.mp (hx 0)
        have h1 := abs_le.mp (hx 1)
        have h2 := abs_le.mp (hx 2)
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hCellEq]
      have hOpen : IsOpen (openCube3 R) := by
        have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
          ext x; simp [openCube3]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs continuous_const
      have hSub : openCube3 R ⊆ closedCube3 R := fun _ hx i => le_of_lt (hx i)
      have hZero : (0 : R3) ∈ openCube3 R := fun i => by simp [hR]
      exact ⟨0, interior_maximal hSub hOpen hZero⟩
    · intro i j hij
      exfalso
      have hi := i.isLt
      have hj := j.isLt
      simp only [List.length_singleton] at hi hj
      exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left, hCellEq]

  obtain ⟨hAff, hScale, hBin, hVec⟩ := hLat
  have hZeroPA : IsGlobalPA (fun _ : R3 => (0 : ℝ)) := by
    have h0 := hAff 0 0
    convert h0 using 1
    ext x
    simp
  have hCoord0 : IsGlobalPA (fun x : R3 => x 0) := by
    have h0 := hAff (BraidClosure.mkR3 1 0 0) 0
    convert h0 using 1
    ext x
    rw [hInnerMk]
    ring
  have hCoord1 : IsGlobalPA (fun x : R3 => x 1) := by
    have h1 := hAff (BraidClosure.mkR3 0 1 0) 0
    convert h1 using 1
    ext x
    rw [hInnerMk]
    ring
  have hCoord2 : IsGlobalPA (fun x : R3 => x 2) := by
    have h2 := hAff (BraidClosure.mkR3 0 0 1) 0
    convert h2 using 1
    ext x
    rw [hInnerMk]
    ring
  have hNegPA : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    have h := hScale (-1) f hf
    convert h using 1
    ext x
    ring
  have hAbsPA : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have h := (hBin f (fun x => -f x) hf (hNegPA hf)).2.2.1
    convert h using 1
    ext x
    exact abs_eq_max_neg
  have hMax0PA : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => max 0 (f x)) :=
    fun hf => (hBin _ _ hZeroPA hf).2.2.1

  have hPA_M : IsGlobalPA (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hBin _ _ (hAbsPA hCoord0) (hAbsPA hCoord1)).2.2.1
  have hPA_R : IsGlobalPA bdryCubeNorm :=
    (hBin _ _ hPA_M (hAbsPA hCoord2)).2.2.1

  have hPA_contourU : ∀ {fM fz fR : R3 → ℝ},
      IsGlobalPA fM → IsGlobalPA fz → IsGlobalPA fR →
      IsGlobalPA (fun x => stdUnfold_contourU (fM x) (fz x) (fR x)) := by
    intro fM fz fR hm hz hr
    unfold stdUnfold_contourU
    have t1 := (hBin _ _ (hScale 2 fR hr) hz).2.1
    have t2 := hMax0PA ((hBin _ _ hz hm).2.1)
    have t3 := hMax0PA ((hBin _ _ (hNegPA hz) hm).2.1)
    exact (hBin _ _ ((hBin _ _ t1 t2).2.1) t3).1

  have hPA_uToV : ∀ {fu fR : R3 → ℝ},
      IsGlobalPA fu → IsGlobalPA fR →
      IsGlobalPA (fun x => stdUnfold_uToV (fu x) (fR x)) := by
    intro fu fR hu hr
    unfold stdUnfold_uToV
    have m1 := hScale (1 / 2) _ (hMax0PA ((hBin _ _ hu hr).2.1))
    have m2 := hScale (3 / 2) _ (hMax0PA ((hBin _ _ hu (hScale 3 fR hr)).2.1))
    have m3 := hScale 22 _ (hMax0PA ((hBin _ _ hu (hScale (7 / 2) fR hr)).2.1))
    have m4 := hScale 12 _ (hMax0PA ((hBin _ _ hu (hScale (15 / 4) fR hr)).2.1))
    exact (hBin _ _ ((hBin _ _ ((hBin _ _ ((hBin _ _ hu m1).2.1) m2).1) m3).1) m4).2.1

  have hPA_vToU : ∀ {fv fR : R3 → ℝ},
      IsGlobalPA fv → IsGlobalPA fR →
      IsGlobalPA (fun x => stdUnfold_vToU (fv x) (fR x)) := by
    intro fv fR hv hr
    unfold stdUnfold_vToU
    have m1 := hMax0PA ((hBin _ _ hv hr).2.1)
    have m2 := hScale (3 / 2) _ (hMax0PA ((hBin _ _ hv (hScale 2 fR hr)).2.1))
    have m3 := hScale (11 / 24) _ (hMax0PA ((hBin _ _ hv (hScale 3 fR hr)).2.1))
    have m4 := hScale (1 / 24) _ (hMax0PA ((hBin _ _ hv (hScale 9 fR hr)).2.1))
    exact (hBin _ _ ((hBin _ _ ((hBin _ _ ((hBin _ _ hv m1).1) m2).2.1) m3).2.1) m4).1

  have hPA_scale12 : ∀ {fM fMp ft : R3 → ℝ},
      IsGlobalPA fM → IsGlobalPA fMp → IsGlobalPA ft →
      IsGlobalPA (fun x => stdUnfold_scale12 (fM x) (fMp x) (ft x)) := by
    intro fM fMp ft hm hmp ht
    unfold stdUnfold_scale12
    have tp := hMax0PA ht
    have tm := hMax0PA (hNegPA ht)
    have p1 := (hBin _ _ (hScale 12 _ tp) ((hBin _ _ ((hBin _ _ tp hmp).1) hm).2.1)).2.2.2
    have p2 := (hBin _ _ (hScale 12 _ tm) ((hBin _ _ ((hBin _ _ tm hmp).1) hm).2.1)).2.2.2
    exact (hBin _ _ p1 p2).2.1

  have hPA_unscale12 : ∀ {fM fMp fs : R3 → ℝ},
      IsGlobalPA fM → IsGlobalPA fMp → IsGlobalPA fs →
      IsGlobalPA (fun x => stdUnfold_unscale12 (fM x) (fMp x) (fs x)) := by
    intro fM fMp fs hm hmp hs
    unfold stdUnfold_unscale12
    have sp := hMax0PA hs
    have sm := hMax0PA (hNegPA hs)
    have diff := (hBin _ _ hmp hm).2.1
    have q1 := (hBin _ _ (hScale (1 / 12) _ sp) ((hBin _ _ sp diff).2.1)).2.2.1
    have q2 := (hBin _ _ (hScale (1 / 12) _ sm) ((hBin _ _ sm diff).2.1)).2.2.1
    exact (hBin _ _ q1 q2).2.1

  have hPA_Omega : IsPiecewiseAffineMapOn (closedCube3 1) stdUnfold_Omega := by
    have hu := hPA_contourU hPA_M hCoord2 hPA_R
    have hv := hPA_uToV hu hPA_R
    have h3R := hScale 3 _ hPA_R
    have h12R_v := (hBin _ _ (hScale 12 _ hPA_R) hv).2.1
    have hMp := (hBin _ _ hv ((hBin _ _ h3R h12R_v).2.2.2)).2.2.2
    have h6R_v := (hBin _ _ (hScale 6 _ hPA_R) hv).2.1
    have hw2 := (hBin _ _ (hScale (-3) _ hPA_R) ((hBin _ _ h3R h6R_v).2.2.2)).2.2.1
    have hw0 := hPA_scale12 hPA_M hMp hCoord0
    have hw1 := hPA_scale12 hPA_M hMp hCoord1
    exact hVec (closedCube3 1) [pullbackCubePlanes 1] _ _ _ (hCubePart 1 (by norm_num)) hw0 hw1 hw2

  have hPA_OmegaInv : IsPiecewiseAffineMapOn (closedCube3 3) stdUnfold_OmegaInv := by
    have hRw := hScale (1 / 3) _ hPA_R
    have h3Rw := hScale 3 _ hRw
    have hv := hPA_contourU hPA_M hCoord2 h3Rw
    have hu := hPA_vToU hv hRw
    have h4R_u := (hBin _ _ (hScale 4 _ hRw) hu).2.1
    have hM_inv := (hBin _ _ hu ((hBin _ _ hRw h4R_u).2.2.2)).2.2.2
    have h2R_u := (hBin _ _ (hScale 2 _ hRw) hu).2.1
    have hx2 := (hBin _ _ (hNegPA hRw) ((hBin _ _ hRw h2R_u).2.2.2)).2.2.1
    have hx0 := hPA_unscale12 hM_inv hPA_M hCoord0
    have hx1 := hPA_unscale12 hM_inv hPA_M hCoord1
    exact hVec (closedCube3 3) [pullbackCubePlanes 3] _ _ _ (hCubePart 3 (by norm_num)) hx0 hx1 hx2

  have hDet_mkLin3 : ∀ (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ),
      LinearMap.det (stdUnfold_mkLin3 a00 a01 a02 a10 a11 a12 a20 a21 a22) =
        a00 * (a11 * a22 - a12 * a21) -
        a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20) := by
    intro a00 a01 a02 a10 a11 a12 a20 a21 a22
    let L := stdUnfold_mkLin3 a00 a01 a02 a10 a11 a12 a20 a21 a22
    let e : R3 ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
    change LinearMap.det L = _
    rw [← LinearMap.det_conj L e, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
    dsimp [e, L, stdUnfold_mkLin3, BraidClosure.mkR3, LinearMap.toMatrix'_apply]
    simp
    ring

  have hSectorMatrices : ∀ (Y : Set R3),
      (∀ y ∈ Y, 0 ≤ y 1 ∧ y 1 ≤ y 0) →
      (∀ n ∈ stdUnfold_fundNormals,
        (∀ y ∈ Y, inner ℝ n y ≤ 0) ∨ (∀ y ∈ Y, 0 ≤ inner ℝ n y)) →
      ∃ L : R3 →ₗ[ℝ] R3, 0 < LinearMap.det L ∧ ∀ y ∈ Y, stdUnfold_Omega y = L y := by
    intro Y hWedge hFund
    have hM_wedge : ∀ y ∈ Y, max (|y 0|) (|y 1|) = y 0 ∧ bdryCubeNorm y = max (y 0) (|y 2|) := by
      intro y hy
      obtain ⟨hy10, hy10'⟩ := hWedge y hy
      have hy0 : 0 ≤ y 0 := le_trans hy10 hy10'
      have hM : max (|y 0|) (|y 1|) = y 0 := by
        rw [abs_of_nonneg hy0, abs_of_nonneg hy10, max_eq_left hy10']
      exact ⟨hM, by unfold bdryCubeNorm; rw [hM]⟩
    have hOmega_wedge : ∀ (y : R3) (R u v Mp w₂ : ℝ),
        y ∈ Y →
        bdryCubeNorm y = R →
        stdUnfold_contourU (y 0) (y 2) R = u →
        stdUnfold_uToV u R = v →
        min v (min (3 * R) (12 * R - v)) = Mp →
        max (-3 * R) (min (3 * R) (6 * R - v)) = w₂ →
        y 0 ≤ Mp → Mp ≤ 12 * y 0 →
        stdUnfold_Omega y =
          BraidClosure.mkR3 Mp (min (12 * y 1) (y 1 + Mp - y 0)) w₂ := by
      intro y R u v Mp w₂ hy hR hu hv hMp hw₂ hlo hhi
      obtain ⟨hy1_nonneg, hy1_le⟩ := hWedge y hy
      have hy0_nonneg : 0 ≤ y 0 := le_trans hy1_nonneg hy1_le
      obtain ⟨hM, _⟩ := hM_wedge y hy
      unfold stdUnfold_Omega
      dsimp only
      rw [hM, hR, hu, hv, hMp, hw₂,
          hScale12_top (y 0) Mp hy0_nonneg hlo hhi,
          hScale12_nonneg_eval (y 0) Mp (y 1) hlo hy1_nonneg]
    have hN1 := hFund (BraidClosure.mkR3 (-1) 0 1) (by simp [stdUnfold_fundNormals])
    have hN2 := hFund (BraidClosure.mkR3 1 0 1) (by simp [stdUnfold_fundNormals])
    have hN3 := hFund (BraidClosure.mkR3 2 0 1) (by simp [stdUnfold_fundNormals])
    have hN4 := hFund (BraidClosure.mkR3 4 0 1) (by simp [stdUnfold_fundNormals])
    have hN5 := hFund (BraidClosure.mkR3 (-1) 22 1) (by simp [stdUnfold_fundNormals])
    have hN6 := hFund (BraidClosure.mkR3 3 11 4) (by simp [stdUnfold_fundNormals])
    have hN7 := hFund (BraidClosure.mkR3 1 11 3) (by simp [stdUnfold_fundNormals])
    simp only [hInnerMk] at hN1 hN2 hN3 hN4 hN5 hN6 hN7
    rcases hN1 with h1_le | h1_ge
    · rcases hN2 with h2_le | h2_ge
      · have hBot : ∀ y ∈ Y, bdryCubeNorm y = -y 2 ∧
            stdUnfold_contourU (y 0) (y 2) (-y 2) = -y 0 - 4 * y 2 := by
          intro y hy
          have hy0 : 0 ≤ y 0 := le_trans (hWedge y hy).1 (hWedge y hy).2
          have hy2 : y 0 + y 2 ≤ 0 := by linarith [h2_le y hy]
          rw [(hM_wedge y hy).2, abs_of_nonpos (by linarith : y 2 ≤ 0),
              max_eq_right (by linarith)]
          refine ⟨rfl, ?_⟩
          unfold stdUnfold_contourU
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        rcases hN3 with h3_le | h3_ge
        · rcases hN4 with h4_le | h4_ge
          · refine ⟨stdUnfold_mkLin3 12 0 0 0 12 0 0 0 3,
              by rw [hDet_mkLin3]; norm_num, ?_⟩
            intro y hy
            obtain ⟨hy1_0, hy1_le⟩ := hWedge y hy
            have hy0 : 0 ≤ y 0 := le_trans hy1_0 hy1_le
            have hn2 := h2_le y hy
            have hn3 := h3_le y hy
            have hn4 := h4_le y hy
            obtain ⟨hR, hu⟩ := hBot y hy
            have hv : stdUnfold_uToV (-y 0 - 4 * y 2) (-y 2) = -12 * y 0 - 12 * y 2 := by
              unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_right (by linarith), max_eq_right (by linarith)]
              ring
            have hMp : min (-12 * y 0 - 12 * y 2)
                (min (3 * (-y 2)) (12 * (-y 2) - (-12 * y 0 - 12 * y 2))) = 12 * y 0 :=
              (hMin3_3 (by linarith) (by linarith)).trans (by ring)
            have hw2 : max (-3 * (-y 2)) (min (3 * (-y 2)) (6 * (-y 2) - (-12 * y 0 - 12 * y 2))) =
                3 * y 2 := by
              rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              ring
            rw [hOmega_wedge y (-y 2) (-y 0 - 4 * y 2) (-12 * y 0 - 12 * y 2)
                  (12 * y 0) (3 * y 2) hy hR hu hv hMp hw2 (by linarith) le_rfl,
                min_eq_left (by linarith : 12 * y 1 ≤ y 1 + 12 * y 0 - y 0)]
            ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3]
          · have hMidBot : ∀ y ∈ Y,
                stdUnfold_Omega y =
                  BraidClosure.mkR3 (-3 * y 2) (min (12 * y 1) (y 1 + (-3 * y 2) - y 0))
                    (24 * y 0 + 9 * y 2) := by
              intro y hy
              have hy0 : 0 ≤ y 0 := le_trans (hWedge y hy).1 (hWedge y hy).2
              have hn2 := h2_le y hy
              have hn3 := h3_le y hy
              have hn4 := h4_ge y hy
              obtain ⟨hR, hu⟩ := hBot y hy
              have hv : stdUnfold_uToV (-y 0 - 4 * y 2) (-y 2) = -24 * y 0 - 15 * y 2 := by
                unfold stdUnfold_uToV
                rw [max_eq_right (by linarith), max_eq_right (by linarith),
                    max_eq_right (by linarith), max_eq_left (by linarith)]
                ring
              have hMp : min (-24 * y 0 - 15 * y 2)
                  (min (3 * (-y 2)) (12 * (-y 2) - (-24 * y 0 - 15 * y 2))) = -3 * y 2 :=
                (hMin3_2 (by linarith) (by linarith)).trans (by ring)
              have hw2 : max (-3 * (-y 2)) (min (3 * (-y 2)) (6 * (-y 2) - (-24 * y 0 - 15 * y 2))) =
                  24 * y 0 + 9 * y 2 := by
                rw [min_eq_right (by linarith), max_eq_right (by linarith)]
                ring
              exact hOmega_wedge y (-y 2) (-y 0 - 4 * y 2) (-24 * y 0 - 15 * y 2)
                (-3 * y 2) (24 * y 0 + 9 * y 2) hy hR hu hv hMp hw2 (by linarith) (by linarith)
            rcases hN7 with h7_le | h7_ge
            · refine ⟨stdUnfold_mkLin3 0 0 (-3) 0 12 0 24 0 9,
                by rw [hDet_mkLin3]; norm_num, ?_⟩
              intro y hy
              rw [hMidBot y hy, min_eq_left (by linarith [h7_le y hy])]
              ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3]
            · refine ⟨stdUnfold_mkLin3 0 0 (-3) (-1) 1 (-3) 24 0 9,
                by rw [hDet_mkLin3]; norm_num, ?_⟩
              intro y hy
              rw [hMidBot y hy, min_eq_right (by linarith [h7_ge y hy])]
              ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3] <;> ring
        · have hOutBot : ∀ y ∈ Y,
              stdUnfold_Omega y =
                BraidClosure.mkR3 (-2 * y 0 - 4 * y 2)
                  (min (12 * y 1) (y 1 + (-2 * y 0 - 4 * y 2) - y 0)) (-3 * y 2) := by
            intro y hy
            have hy0 : 0 ≤ y 0 := le_trans (hWedge y hy).1 (hWedge y hy).2
            have hn2 := h2_le y hy
            have hn3 := h3_ge y hy
            obtain ⟨hR, hu⟩ := hBot y hy
            have hv : stdUnfold_uToV (-y 0 - 4 * y 2) (-y 2) = -2 * y 0 - 4 * y 2 := by
              unfold stdUnfold_uToV
              rw [max_eq_right (by linarith), max_eq_right (by linarith),
                  max_eq_left (by linarith), max_eq_left (by linarith)]
              ring
            have hMp : min (-2 * y 0 - 4 * y 2)
                (min (3 * (-y 2)) (12 * (-y 2) - (-2 * y 0 - 4 * y 2))) = -2 * y 0 - 4 * y 2 :=
              hMin3_1 (by linarith) (by linarith)
            have hw2 : max (-3 * (-y 2)) (min (3 * (-y 2)) (6 * (-y 2) - (-2 * y 0 - 4 * y 2))) =
                -3 * y 2 := by
              rw [min_eq_left (by linarith), max_eq_right (by linarith)]
              ring
            exact hOmega_wedge y (-y 2) (-y 0 - 4 * y 2) (-2 * y 0 - 4 * y 2)
              (-2 * y 0 - 4 * y 2) (-3 * y 2) hy hR hu hv hMp hw2 (by linarith) (by linarith)
          rcases hN6 with h6_le | h6_ge
          · refine ⟨stdUnfold_mkLin3 (-2) 0 (-4) 0 12 0 0 0 (-3),
              by rw [hDet_mkLin3]; norm_num, ?_⟩
            intro y hy
            rw [hOutBot y hy, min_eq_left (by linarith [h6_le y hy])]
            ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3] <;> ring
          · refine ⟨stdUnfold_mkLin3 (-2) 0 (-4) (-3) 1 (-4) 0 0 (-3),
              by rw [hDet_mkLin3]; norm_num, ?_⟩
            intro y hy
            rw [hOutBot y hy, min_eq_right (by linarith [h6_ge y hy])]
            ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3] <;> ring
      · have hEast : ∀ y ∈ Y,
            stdUnfold_Omega y =
              BraidClosure.mkR3 ((3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2)
                (min (12 * y 1) (y 1 + ((3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2) - y 0))
                (3 * y 0) := by
          intro y hy
          have hy0 : 0 ≤ y 0 := le_trans (hWedge y hy).1 (hWedge y hy).2
          have hn1 := h1_le y hy
          have hn2 := h2_ge y hy
          have hR : bdryCubeNorm y = y 0 := by
            rw [(hM_wedge y hy).2, max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
          have hu : stdUnfold_contourU (y 0) (y 2) (y 0) = 2 * y 0 - y 2 := by
            unfold stdUnfold_contourU
            rw [max_eq_left (by linarith), max_eq_left (by linarith)]
            ring
          have hv : stdUnfold_uToV (2 * y 0 - y 2) (y 0) =
              (3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2 := by
            unfold stdUnfold_uToV
            rw [max_eq_right (by linarith), max_eq_left (by linarith),
                max_eq_left (by linarith), max_eq_left (by linarith)]
            ring
          have hMp : min ((3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2)
              (min (3 * y 0) (12 * y 0 - ((3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2))) =
              (3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2 :=
            hMin3_1 (by linarith) (by linarith)
          have hw2 : max (-3 * y 0)
              (min (3 * y 0) (6 * y 0 - ((3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2))) =
              3 * y 0 := by
            rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          exact hOmega_wedge y (y 0) (2 * y 0 - y 2)
            ((3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2)
            ((3 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * y 2) (3 * y 0)
            hy hR hu hv hMp hw2 (by linarith) (by linarith)
        rcases hN5 with h5_le | h5_ge
        · refine ⟨stdUnfold_mkLin3 (3 / 2) 0 (-1 / 2) 0 12 0 3 0 0,
            by rw [hDet_mkLin3]; norm_num, ?_⟩
          intro y hy
          rw [hEast y hy, min_eq_left (by linarith [h5_le y hy])]
          ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3] <;> ring
        · refine ⟨stdUnfold_mkLin3 (3 / 2) 0 (-1 / 2) (1 / 2) 1 (-1 / 2) 3 0 0,
            by rw [hDet_mkLin3]; norm_num, ?_⟩
          intro y hy
          rw [hEast y hy, min_eq_right (by linarith [h5_ge y hy])]
          ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3] <;> ring
    · refine ⟨stdUnfold_mkLin3 1 0 0 0 1 0 0 0 3,
        by rw [hDet_mkLin3]; norm_num, ?_⟩
      intro y hy
      obtain ⟨hy1_0, hy1_le⟩ := hWedge y hy
      have hy0 : 0 ≤ y 0 := le_trans hy1_0 hy1_le
      have hy02 : y 0 ≤ y 2 := by linarith [h1_ge y hy]
      have hy2_0 : 0 ≤ y 2 := le_trans hy0 hy02
      have hR : bdryCubeNorm y = y 2 := by
        rw [(hM_wedge y hy).2, abs_of_nonneg hy2_0, max_eq_right hy02]
      have hu : stdUnfold_contourU (y 0) (y 2) (y 2) = y 0 := by
        unfold stdUnfold_contourU
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      have hv : stdUnfold_uToV (y 0) (y 2) = y 0 := by
        unfold stdUnfold_uToV
        rw [max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hMp : min (y 0) (min (3 * y 2) (12 * y 2 - y 0)) = y 0 :=
        hMin3_1 (by linarith) (by linarith)
      have hw2 : max (-3 * y 2) (min (3 * y 2) (6 * y 2 - y 0)) = 3 * y 2 := by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [hOmega_wedge y (y 2) (y 0) (y 0) (y 0) (3 * y 2)
            hy hR hu hv hMp hw2 le_rfl (by linarith),
          min_eq_right (by linarith : y 1 + y 0 - y 0 ≤ 12 * y 1)]
      ext i; fin_cases i <;> simp [stdUnfold_mkLin3, BraidClosure.mkR3]

  have hScale12_pm1 : ∀ (M Mp t s : ℝ), (s = 1 ∨ s = -1) →
      stdUnfold_scale12 M Mp (s * t) = s * stdUnfold_scale12 M Mp t := by
    intro M Mp t s hs
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, hScale12_neg]

  have hD4_props : ∀ g ∈ stdUnfold_allD4,
      (stdUnfold_d4AdjLin g).comp (stdUnfold_d4ActLin g) = LinearMap.id ∧
      (∀ x : R3, stdUnfold_Omega (stdUnfold_d4ActLin g x) =
        stdUnfold_d4ActLin g (stdUnfold_Omega x)) ∧
      (∀ (n x : R3), inner ℝ n (stdUnfold_d4ActLin g x) =
        inner ℝ (stdUnfold_d4AdjLin g n) x) := by
    intro g hg
    have hg_signs : (g.1 = 1 ∨ g.1 = -1) ∧ (g.2.1 = 1 ∨ g.2.1 = -1) := by
      simp only [stdUnfold_allD4, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    obtain ⟨hs0, hs1⟩ := hg_signs
    have hs0_sq : g.1 * g.1 = 1 := by rcases hs0 with h | h <;> rw [h] <;> norm_num
    have hs1_sq : g.2.1 * g.2.1 = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
    have hs0_abs : |g.1| = 1 := by rcases hs0 with h | h <;> rw [h] <;> norm_num
    have hs1_abs : |g.2.1| = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
    rcases g with ⟨s0, s1, sw⟩
    dsimp only at hs0 hs1 hs0_sq hs1_sq hs0_abs hs1_abs
    refine ⟨?_, ?_, ?_⟩
    · ext x i
      cases sw <;> fin_cases i <;>
        simp [stdUnfold_d4AdjLin, stdUnfold_d4ActLin, stdUnfold_d4Adj, stdUnfold_d4Act,
          BraidClosure.mkR3, ← mul_assoc, hs0_sq, hs1_sq]
    · intro x
      have hM_eq : max (|(stdUnfold_d4Act (s0, s1, sw) x) 0|)
          (|(stdUnfold_d4Act (s0, s1, sw) x) 1|) = max (|x 0|) (|x 1|) := by
        cases sw
        · simp [stdUnfold_d4Act, BraidClosure.mkR3, abs_mul, hs0_abs, hs1_abs]
        · simp [stdUnfold_d4Act, BraidClosure.mkR3, abs_mul, hs0_abs, hs1_abs, max_comm]
      have hz_eq : (stdUnfold_d4Act (s0, s1, sw) x) 2 = x 2 := by
        cases sw <;> rfl
      have hR_eq : bdryCubeNorm (stdUnfold_d4Act (s0, s1, sw) x) = bdryCubeNorm x := by
        unfold bdryCubeNorm
        rw [hM_eq, hz_eq]
      change stdUnfold_Omega (stdUnfold_d4Act (s0, s1, sw) x) =
        stdUnfold_d4Act (s0, s1, sw) (stdUnfold_Omega x)
      unfold stdUnfold_Omega
      dsimp only
      rw [hR_eq, hM_eq, hz_eq]
      cases sw
      · ext i; fin_cases i
        · exact hScale12_pm1 _ _ (x 0) s0 hs0
        · exact hScale12_pm1 _ _ (x 1) s1 hs1
        · rfl
      · ext i; fin_cases i
        · exact hScale12_pm1 _ _ (x 1) s0 hs0
        · exact hScale12_pm1 _ _ (x 0) s1 hs1
        · rfl
    · intro n x
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      cases sw <;>
        simp [stdUnfold_d4ActLin, stdUnfold_d4AdjLin, stdUnfold_d4Act, stdUnfold_d4Adj,
          BraidClosure.mkR3] <;>
        ring

  have hD4_reduce : ∀ (C : Set R3),
      (∀ p ∈ stdUnfold_planes, (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ (S S_inv : R3 →ₗ[ℝ] R3),
        S_inv.comp S = LinearMap.id ∧
        (∀ x : R3, stdUnfold_Omega (S x) = S (stdUnfold_Omega x)) ∧
        (∀ y ∈ S '' C, 0 ≤ y 1 ∧ y 1 ≤ y 0) ∧
        (∀ n ∈ stdUnfold_fundNormals,
          (∀ y ∈ S '' C, inner ℝ n y ≤ 0) ∨ (∀ y ∈ S '' C, 0 ≤ inner ℝ n y)) := by
    intro C hSign
    have hHMem : ∀ n ∈ stdUnfold_horizNormals, (n, (0 : ℝ)) ∈ stdUnfold_planes := by
      intro n hn
      unfold stdUnfold_planes
      exact List.mem_map.mpr ⟨n, List.mem_append_left _ hn, rfl⟩
    have hX0 := hSign (BraidClosure.mkR3 1 0 0, 0) (hHMem _ (by simp [stdUnfold_horizNormals]))
    have hX1 := hSign (BraidClosure.mkR3 0 1 0, 0) (hHMem _ (by simp [stdUnfold_horizNormals]))
    have hDiff := hSign (BraidClosure.mkR3 1 (-1) 0, 0) (hHMem _ (by simp [stdUnfold_horizNormals]))
    have hSum := hSign (BraidClosure.mkR3 1 1 0, 0) (hHMem _ (by simp [stdUnfold_horizNormals]))
    simp only [hInnerMk] at hX0 hX1 hDiff hSum
    have hPickG : ∃ g ∈ stdUnfold_allD4, ∀ x ∈ C,
        0 ≤ (stdUnfold_d4ActLin g x) 1 ∧ (stdUnfold_d4ActLin g x) 1 ≤ (stdUnfold_d4ActLin g x) 0 := by
      rcases hX0 with hx0_le | hx0_ge <;> rcases hX1 with hx1_le | hx1_ge
      · rcases hDiff with hd_le | hd_ge
        · refine ⟨(-1, -1, false), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (-1 : ℝ) * x 1 ∧ (-1 : ℝ) * x 1 ≤ (-1 : ℝ) * x 0
          exact ⟨by linarith [hx1_le x hx], by linarith [hd_le x hx]⟩
        · refine ⟨(-1, -1, true), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (-1 : ℝ) * x 0 ∧ (-1 : ℝ) * x 0 ≤ (-1 : ℝ) * x 1
          exact ⟨by linarith [hx0_le x hx], by linarith [hd_ge x hx]⟩
      · rcases hSum with hs_le | hs_ge
        · refine ⟨(-1, 1, false), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (1 : ℝ) * x 1 ∧ (1 : ℝ) * x 1 ≤ (-1 : ℝ) * x 0
          exact ⟨by linarith [hx1_ge x hx], by linarith [hs_le x hx]⟩
        · refine ⟨(1, -1, true), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (-1 : ℝ) * x 0 ∧ (-1 : ℝ) * x 0 ≤ (1 : ℝ) * x 1
          exact ⟨by linarith [hx0_le x hx], by linarith [hs_ge x hx]⟩
      · rcases hSum with hs_le | hs_ge
        · refine ⟨(-1, 1, true), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (1 : ℝ) * x 0 ∧ (1 : ℝ) * x 0 ≤ (-1 : ℝ) * x 1
          exact ⟨by linarith [hx0_ge x hx], by linarith [hs_le x hx]⟩
        · refine ⟨(1, -1, false), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (-1 : ℝ) * x 1 ∧ (-1 : ℝ) * x 1 ≤ (1 : ℝ) * x 0
          exact ⟨by linarith [hx1_le x hx], by linarith [hs_ge x hx]⟩
      · rcases hDiff with hd_le | hd_ge
        · refine ⟨(1, 1, true), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (1 : ℝ) * x 0 ∧ (1 : ℝ) * x 0 ≤ (1 : ℝ) * x 1
          exact ⟨by linarith [hx0_ge x hx], by linarith [hd_le x hx]⟩
        · refine ⟨(1, 1, false), by simp [stdUnfold_allD4], fun x hx => ?_⟩
          change 0 ≤ (1 : ℝ) * x 1 ∧ (1 : ℝ) * x 1 ≤ (1 : ℝ) * x 0
          exact ⟨by linarith [hx1_ge x hx], by linarith [hd_ge x hx]⟩
    obtain ⟨g, hg, hWedgeG⟩ := hPickG
    obtain ⟨hComp, hEquiv, hAdj⟩ := hD4_props g hg
    refine ⟨stdUnfold_d4ActLin g, stdUnfold_d4AdjLin g, hComp, hEquiv, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hWedgeG x hx
    · intro n hn
      have hp_mem : (stdUnfold_d4Adj g n, (0 : ℝ)) ∈ stdUnfold_planes := by
        unfold stdUnfold_planes
        refine List.mem_map.mpr ⟨stdUnfold_d4Adj g n, List.mem_append_right _ ?_, rfl⟩
        exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨n, hn, rfl⟩⟩
      rcases hSign _ hp_mem with hle | hge
      · left
        rintro _ ⟨x, hx, rfl⟩
        rw [hAdj n x]
        exact hle x hx
      · right
        rintro _ ⟨x, hx, rfl⟩
        rw [hAdj n x]
        exact hge x hx

  have hOmega_norm_and_left : ∀ x : R3,
      bdryCubeNorm (stdUnfold_Omega x) = 3 * bdryCubeNorm x ∧
      stdUnfold_OmegaInv (stdUnfold_Omega x) = x := by
    intro x
    let R : ℝ := bdryCubeNorm x
    let M : ℝ := max (|x 0|) (|x 1|)
    have hR0 : 0 ≤ R := hNorm_nonneg x
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    have hMaxMZ : max M (|x 2|) = R := rfl
    let u : ℝ := stdUnfold_contourU M (x 2) R
    let v : ℝ := stdUnfold_uToV u R
    let Mp : ℝ := min v (min (3 * R) (12 * R - v))
    let w₂ : ℝ := max (-3 * R) (min (3 * R) (6 * R - v))
    obtain ⟨hu0, hu4, hRecM, hRecZ⟩ := hContour_fwd R M (x 2) hR0 hM0 hMaxMZ
    obtain ⟨hv0, hv12, hvToU, hMMp, hMp12⟩ := hUToV_fwd R u hR0 hu0 hu4
    rw [hRecM] at hMMp hMp12
    have hv_4_3R : v ≤ 4 * (3 * R) := by linarith
    have hMp_def : min v (min (3 * R) (4 * (3 * R) - v)) = Mp := by
      dsimp [Mp]; congr 2; ring
    have hw2_def : max (-(3 * R)) (min (3 * R) (2 * (3 * R) - v)) = w₂ := by
      dsimp [w₂]; congr 1; ring; congr 1; ring
    obtain ⟨hMp0, hMaxMpW2, hRecV⟩ := hContour_rev (3 * R) v (by linarith) hv0 hv_4_3R
    rw [hMp_def, hw2_def] at hMaxMpW2 hRecV
    have hMaxOutXY : max (|(stdUnfold_Omega x) 0|) (|(stdUnfold_Omega x) 1|) = Mp :=
      hScale12_max M Mp (x 0) (x 1) hM0 hMMp hMp12 rfl
    have hOut2 : (stdUnfold_Omega x) 2 = w₂ := rfl
    have hNormOut : bdryCubeNorm (stdUnfold_Omega x) = 3 * R := by
      unfold bdryCubeNorm
      rw [hMaxOutXY, hOut2]
      exact hMaxMpW2
    refine ⟨hNormOut, ?_⟩
    have hR_inv : (1 / 3 : ℝ) * bdryCubeNorm (stdUnfold_Omega x) = R := by
      rw [hNormOut]; ring
    have h3R_inv : 3 * ((1 / 3 : ℝ) * bdryCubeNorm (stdUnfold_Omega x)) = 3 * R := by
      rw [hR_inv]
    have hx0_le : |x 0| ≤ M := le_max_left _ _
    have hx1_le : |x 1| ≤ M := le_max_right _ _
    have hInv0 := (hScale12_full M Mp (x 0) hM0 hMMp hMp12 hx0_le).2.2
    have hInv1 := (hScale12_full M Mp (x 1) hM0 hMMp hMp12 hx1_le).2.2
    unfold stdUnfold_OmegaInv
    dsimp only
    rw [hMaxOutXY, hOut2, h3R_inv, hR_inv, hRecV, hvToU, hRecM, hRecZ]
    ext i
    fin_cases i
    · change stdUnfold_unscale12 M Mp (stdUnfold_scale12 M Mp (x 0)) = x 0
      exact hInv0
    · change stdUnfold_unscale12 M Mp (stdUnfold_scale12 M Mp (x 1)) = x 1
      exact hInv1
    · rfl

  have hOmega_right : ∀ w : R3, stdUnfold_Omega (stdUnfold_OmegaInv w) = w := by
    intro w
    let R : ℝ := (1 / 3 : ℝ) * bdryCubeNorm w
    let Mp : ℝ := max (|w 0|) (|w 1|)
    have hR0 : 0 ≤ R := by dsimp [R]; linarith [hNorm_nonneg w]
    have h3R_eq : 3 * R = bdryCubeNorm w := by dsimp [R]; ring
    have hMp0 : 0 ≤ Mp := le_trans (abs_nonneg (w 0)) (le_max_left _ _)
    have hMaxMpW : max Mp (|w 2|) = 3 * R := h3R_eq.symm
    let v : ℝ := stdUnfold_contourU Mp (w 2) (3 * R)
    obtain ⟨hv0, hv_4_3R, hRecMp, hRecW2⟩ := hContour_fwd (3 * R) Mp (w 2) (by linarith) hMp0 hMaxMpW
    have hv12 : v ≤ 12 * R := by linarith
    let u : ℝ := stdUnfold_vToU v R
    obtain ⟨hu0, hu4, huToV⟩ := hVToU_fwd R v hR0 hv0 hv12
    let M : ℝ := min u (min R (4 * R - u))
    let x₂ : ℝ := max (-R) (min R (2 * R - u))
    obtain ⟨hM0, hMaxMX2, hRecU⟩ := hContour_rev R u hR0 hu0 hu4
    obtain ⟨_, _, _, hMMp_raw, hMp12_raw⟩ := hUToV_fwd R u hR0 hu0 hu4
    have hMp_def : min v (min (3 * R) (12 * R - v)) = Mp := by
      rw [← hRecMp]; congr 2; ring
    have hw2_def : max (-3 * R) (min (3 * R) (6 * R - v)) = w 2 := by
      rw [← hRecW2]; congr 1; ring; congr 1; ring
    rw [huToV, hMp_def] at hMMp_raw hMp12_raw
    have hMaxInXY : max (|(stdUnfold_OmegaInv w) 0|) (|(stdUnfold_OmegaInv w) 1|) = M :=
      hUnscale12_max M Mp (w 0) (w 1) hM0 hMMp_raw hMp12_raw rfl
    have hIn2 : (stdUnfold_OmegaInv w) 2 = x₂ := rfl
    have hNormIn : bdryCubeNorm (stdUnfold_OmegaInv w) = R := by
      unfold bdryCubeNorm
      rw [hMaxInXY, hIn2]
      exact hMaxMX2
    have hw0_le : |w 0| ≤ Mp := le_max_left _ _
    have hw1_le : |w 1| ≤ Mp := le_max_right _ _
    have hFwd0 := (hUnscale12_full M Mp (w 0) hM0 hMMp_raw hMp12_raw hw0_le).2.2
    have hFwd1 := (hUnscale12_full M Mp (w 1) hM0 hMMp_raw hMp12_raw hw1_le).2.2
    unfold stdUnfold_Omega
    dsimp only
    rw [hNormIn, hMaxInXY, hIn2, hRecU, huToV, hMp_def, hw2_def]
    ext i
    fin_cases i
    · change stdUnfold_scale12 M Mp (stdUnfold_unscale12 M Mp (w 0)) = w 0
      exact hFwd0
    · change stdUnfold_scale12 M Mp (stdUnfold_unscale12 M Mp (w 1)) = w 1
      exact hFwd1
    · rfl

  have hLift_iff_closed : ∀ (w : R3) (B : ℝ),
      (∃ p ∈ closedSquare2 B, w = bdryLiftTop3 p) ↔
        (w 2 = 3 ∧ max (|w 0|) (|w 1|) ≤ B) := by
    intro w B
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact ⟨rfl, max_le hp1 hp2⟩
    · rintro ⟨hw2, hmax⟩
      refine ⟨(w 0, w 1), ⟨le_trans (le_max_left _ _) hmax, le_trans (le_max_right _ _) hmax⟩, ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hw2

  have hLift_iff_open : ∀ w : R3,
      (∃ p : ℝ × ℝ, |p.1| < 3 ∧ |p.2| < 3 ∧ w = bdryLiftTop3 p) ↔
        (w 2 = 3 ∧ max (|w 0|) (|w 1|) < 3) := by
    intro w
    constructor
    · rintro ⟨p, hp1, hp2, rfl⟩
      exact ⟨rfl, max_lt hp1 hp2⟩
    · rintro ⟨hw2, hmax⟩
      refine ⟨(w 0, w 1), lt_of_le_of_lt (le_max_left _ _) hmax,
        lt_of_le_of_lt (le_max_right _ _) hmax, ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact hw2

  have hBdryUnitEval : ∀ x ∈ plCubeBdry 1,
      let M := max (|x 0|) (|x 1|)
      let v := stdUnfold_uToV (stdUnfold_contourU M (x 2) 1) 1
      let Mp := min v (min 3 (12 - v))
      let w₂ := max (-3) (min 3 (6 - v))
      (stdUnfold_Omega x) 2 = w₂ ∧
      max (|(stdUnfold_Omega x) 0|) (|(stdUnfold_Omega x) 1|) = Mp := by
    intro x hx
    have hR1 : bdryCubeNorm x = 1 := (hBdryCube_iff 1 x).mp hx
    let M : ℝ := max (|x 0|) (|x 1|)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    obtain ⟨hu0, hu4, hRecM, _⟩ := hContour_fwd 1 M (x 2) (by norm_num) hM0 hR1
    obtain ⟨_, _, _, hMMp, hMp12⟩ := hUToV_fwd 1 (stdUnfold_contourU M (x 2) 1) (by norm_num) hu0 hu4
    rw [hRecM, show (3 : ℝ) * 1 = 3 by norm_num, show (12 : ℝ) * 1 = 12 by norm_num] at hMMp hMp12
    dsimp only
    refine ⟨?_, ?_⟩
    · unfold stdUnfold_Omega
      dsimp only
      rw [hMk2, hR1, show (-3 : ℝ) * 1 = -3 by norm_num,
          show (3 : ℝ) * 1 = 3 by norm_num, show (6 : ℝ) * 1 = 6 by norm_num]
    · have h0 : (stdUnfold_Omega x) 0 =
          stdUnfold_scale12 M (min (stdUnfold_uToV (stdUnfold_contourU M (x 2) 1) 1)
            (min 3 (12 - stdUnfold_uToV (stdUnfold_contourU M (x 2) 1) 1))) (x 0) := by
        unfold stdUnfold_Omega
        dsimp only [M]
        rw [hMk0, hR1, show (3 : ℝ) * 1 = 3 by norm_num, show (12 : ℝ) * 1 = 12 by norm_num]
      have h1 : (stdUnfold_Omega x) 1 =
          stdUnfold_scale12 M (min (stdUnfold_uToV (stdUnfold_contourU M (x 2) 1) 1)
            (min 3 (12 - stdUnfold_uToV (stdUnfold_contourU M (x 2) 1) 1))) (x 1) := by
        unfold stdUnfold_Omega
        dsimp only [M]
        rw [hMk1, hR1, show (3 : ℝ) * 1 = 3 by norm_num, show (12 : ℝ) * 1 = 12 by norm_num]
      rw [h0, h1]
      exact hScale12_max M _ (x 0) (x 1) hM0 hMMp hMp12 rfl

  refine ⟨stdUnfold_Omega, stdUnfold_OmegaInv, stdUnfold_planes,
    ?_, fun x => (hOmega_norm_and_left x).2, hOmega_right,
    fun x => (hOmega_norm_and_left x).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hPA_Omega, hPA_OmegaInv, ?_, ?_,
      fun x _ => (hOmega_norm_and_left x).2, fun w _ => hOmega_right w⟩
    · intro x hx
      rw [hCube_iff, (hOmega_norm_and_left x).1]
      have hx1 : bdryCubeNorm x ≤ 1 := (hCube_iff 1 x).mp hx
      linarith
    · intro w hw
      rw [hCube_iff]
      have hw3 : bdryCubeNorm w ≤ 3 := (hCube_iff 3 w).mp hw
      have hEq := (hOmega_norm_and_left (stdUnfold_OmegaInv w)).1
      rw [hOmega_right w] at hEq
      linarith
  · intro x r hr
    have hCoordSmul : ∀ i : Fin 3, |(r • x) i| = r * |x i| := by
      intro i
      change |r * x i| = r * |x i|
      rw [abs_mul, abs_of_nonneg hr]
    have hMSmul : max (|(r • x) 0|) (|(r • x) 1|) = r * max (|x 0|) (|x 1|) := by
      rw [hCoordSmul 0, hCoordSmul 1, ← mul_max_of_nonneg _ _ hr]
    have hRSmul : bdryCubeNorm (r • x) = r * bdryCubeNorm x := by
      unfold bdryCubeNorm
      rw [hMSmul, hCoordSmul 2, ← mul_max_of_nonneg _ _ hr]
    unfold stdUnfold_Omega
    dsimp only
    have hzSmul : (r • x) 2 = r * x 2 := rfl
    have hx0Smul : (r • x) 0 = r * x 0 := rfl
    have hx1Smul : (r • x) 1 = r * x 1 := rfl
    rw [hRSmul, hMSmul, hzSmul, hx0Smul, hx1Smul,
        hContourU_homog _ _ _ r hr, hUToV_homog _ _ r hr]
    let R := bdryCubeNorm x
    let M := max (|x 0|) (|x 1|)
    let u := stdUnfold_contourU M (x 2) R
    let v := stdUnfold_uToV u R
    have hMpSmul : min (r * v) (min (3 * (r * R)) (12 * (r * R) - r * v)) =
        r * min v (min (3 * R) (12 * R - v)) := by
      rw [show 3 * (r * R) = r * (3 * R) by ring,
          show 12 * (r * R) - r * v = r * (12 * R - v) by ring,
          ← mul_min_of_nonneg _ _ hr, ← mul_min_of_nonneg _ _ hr]
    have hw2Smul : max (-3 * (r * R)) (min (3 * (r * R)) (6 * (r * R) - r * v)) =
        r * max (-3 * R) (min (3 * R) (6 * R - v)) := by
      rw [show -3 * (r * R) = r * (-3 * R) by ring,
          show 3 * (r * R) = r * (3 * R) by ring,
          show 6 * (r * R) - r * v = r * (6 * R - v) by ring,
          ← mul_min_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr]
    change BraidClosure.mkR3
        (stdUnfold_scale12 (r * M) (min (r * v) (min (3 * (r * R)) (12 * (r * R) - r * v))) (r * x 0))
        (stdUnfold_scale12 (r * M) (min (r * v) (min (3 * (r * R)) (12 * (r * R) - r * v))) (r * x 1))
        (max (-3 * (r * R)) (min (3 * (r * R)) (6 * (r * R) - r * v))) =
      r • BraidClosure.mkR3
        (stdUnfold_scale12 M (min v (min (3 * R) (12 * R - v))) (x 0))
        (stdUnfold_scale12 M (min v (min (3 * R) (12 * R - v))) (x 1))
        (max (-3 * R) (min (3 * R) (6 * R - v)))
    rw [hMpSmul, hw2Smul, hScale12_homog _ _ _ r hr, hScale12_homog _ _ _ r hr]
    ext i
    fin_cases i <;> rfl
  · intro x hx
    rw [hLift_iff_closed, (hBdryUnitEval x hx).1, (hBdryUnitEval x hx).2]
    have hR1 : max (max (|x 0|) (|x 1|)) (|x 2|) = 1 := (hBdryCube_iff 1 x).mp hx
    have hM0 : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    have hOpenPole : x ∈ bdryOpenPoleSquare 2 (-1) 0 0 (1 / 2) ↔
        (x 2 = -1 ∧ max (|x 0|) (|x 1|) < 1 / 2) := by
      simp only [bdryOpenPoleSquare, bdryFaceProj, Set.mem_ofPred_eq, sub_zero, max_lt_iff]
      exact ⟨fun ⟨_, h2, h0, h1⟩ => ⟨h2, h0, h1⟩, fun ⟨h2, h0, h1⟩ => ⟨hx, h2, h0, h1⟩⟩
    rw [hOpenPole]
    exact (hUnitThresholds (max (|x 0|) (|x 1|)) (x 2) hM0 hR1).1
  · intro x hx
    rw [hLift_iff_open, (hBdryUnitEval x hx).1, (hBdryUnitEval x hx).2]
    have hR1 : max (max (|x 0|) (|x 1|)) (|x 2|) = 1 := (hBdryCube_iff 1 x).mp hx
    have hM0 : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    have hClosedPole : x ∈ bdryPoleSquare 2 (-1) 0 0 (1 / 2) ↔
        (x 2 = -1 ∧ max (|x 0|) (|x 1|) ≤ 1 / 2) := by
      simp only [bdryPoleSquare, bdryFaceProj, Set.mem_ofPred_eq, sub_zero, max_le_iff]
      exact ⟨fun ⟨_, h2, h0, h1⟩ => ⟨h2, h0, h1⟩, fun ⟨h2, h0, h1⟩ => ⟨hx, h2, h0, h1⟩⟩
    rw [hClosedPole]
    exact (hUnitThresholds (max (|x 0|) (|x 1|)) (x 2) hM0 hR1).2.1
  · unfold stdUnfold_Omega bdryLiftTop3 bdryCubeNorm stdUnfold_contourU stdUnfold_uToV stdUnfold_scale12
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
  · intro x hx
    rw [hLift_iff_closed, (hBdryUnitEval x hx).1, (hBdryUnitEval x hx).2]
    have hR1 : max (max (|x 0|) (|x 1|)) (|x 2|) = 1 := (hBdryCube_iff 1 x).mp hx
    have hM0 : 0 ≤ max (|x 0|) (|x 1|) := le_trans (abs_nonneg (x 0)) (le_max_left _ _)
    exact (hUnitThresholds (max (|x 0|) (|x 1|)) (x 2) hM0 hR1).2.2
  · intro C _ _ hSign
    obtain ⟨S, S_inv, hComp, hEquiv, hWedge, hFund⟩ := hD4_reduce C hSign
    obtain ⟨L, hDetL, hEqY⟩ := hSectorMatrices (S '' C) hWedge hFund
    let M_lin : R3 →ₗ[ℝ] R3 := (S_inv.comp L).comp S
    refine ⟨M_lin.toAffineMap, ?_, ?_⟩
    · change 0 < LinearMap.det M_lin
      dsimp only [M_lin]
      have hDetProd : LinearMap.det S_inv * LinearMap.det S = 1 := by
        rw [← LinearMap.det_comp, hComp, LinearMap.det_id]
      calc (0 : ℝ) < LinearMap.det L := hDetL
        _ = (LinearMap.det S_inv * LinearMap.det S) * LinearMap.det L := by rw [hDetProd, one_mul]
        _ = (LinearMap.det S_inv * LinearMap.det L) * LinearMap.det S := by ring
        _ = LinearMap.det ((S_inv.comp L).comp S) := by
              rw [LinearMap.det_comp, LinearMap.det_comp]
    · intro x hx
      have hSx : S x ∈ S '' C := Set.mem_image_of_mem _ hx
      have hL : stdUnfold_Omega (S x) = L (S x) := hEqY (S x) hSx
      rw [hEquiv x] at hL
      have hApp := congrArg S_inv hL
      have hLeft : S_inv (S (stdUnfold_Omega x)) = stdUnfold_Omega x :=
        LinearMap.congr_fun hComp (stdUnfold_Omega x)
      rw [hLeft] at hApp
      exact hApp


theorem top_pyramid_cone_pa_extension (Ψ_2D : ℝ × ℝ → ℝ × ℝ) (goodCells : List BdryChartCell2D)
    (hCont_Ψ2D : ContinuousOn Ψ_2D (closedSquare2 3))
    (hBij_Ψ2D : Set.BijOn Ψ_2D (closedSquare2 3) (closedSquare2 3))
    (hIdBdry_Ψ2D : ∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) → Ψ_2D p = p)
    (hGoodProps : ∀ c ∈ goodCells,
      (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty ∧
      0 < bdryChartCellDet c ∧
      ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ_2D p = bdryChartCellEval c p)
    (hGoodDisj : ∀ i j : Fin goodCells.length, i ≠ j →
      Disjoint (interior (bdryChartHalfPlaneSet goodCells[i].halfPlanes))
        (interior (bdryChartHalfPlaneSet goodCells[j].halfPlanes)))
    (hGoodCov : (⋃ c ∈ goodCells, bdryChartHalfPlaneSet c.halfPlanes) = closedSquare2 3) :
    ∃ Ψ_hat : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 3) Ψ_hat ∧
      Set.InjOn Ψ_hat (closedCube3 3) ∧
      Ψ_hat '' closedCube3 3 = closedCube3 3 ∧
      (∀ z ∈ closedCube3 3, bdryCubeNorm (Ψ_hat z) = bdryCubeNorm z) ∧
      (∀ z ∈ plCubeBdry 3, ∀ r ∈ Set.Icc (0 : ℝ) 1, Ψ_hat (r • z) = r • Ψ_hat z) ∧
      (∀ p ∈ closedSquare2 3, Ψ_hat (bdryLiftTop3 p) = bdryLiftTop3 (Ψ_2D p)) ∧
      (∀ z ∈ plCubeBdry 3, z 2 < 3 → Ψ_hat z = z) :=
by
  classical
  have _ := hCont_Ψ2D
  
  have hMk0 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 0 = a := by
    intro a b d; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 1 = b := by
    intro a b d; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b d : ℝ, (BraidClosure.mkR3 a b d) 2 = d := by
    intro a b d; simp [BraidClosure.mkR3]
  have hLift0 : ∀ p : ℝ × ℝ, (bdryLiftTop3 p) 0 = p.1 := by
    intro p; simp [bdryLiftTop3, BraidClosure.mkR3]
  have hLift1 : ∀ p : ℝ × ℝ, (bdryLiftTop3 p) 1 = p.2 := by
    intro p; simp [bdryLiftTop3, BraidClosure.mkR3]
  have hLift2 : ∀ p : ℝ × ℝ, (bdryLiftTop3 p) 2 = 3 := by
    intro p; simp [bdryLiftTop3, BraidClosure.mkR3]
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring
  have hInnerMk : ∀ (a b d : ℝ) (z : R3),
      inner ℝ (BraidClosure.mkR3 a b d) z = a * z 0 + b * z 1 + d * z 2 := by
    intro a b d z
    rw [hInnerEq, hMk0, hMk1, hMk2]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCube_iff : ∀ (R : ℝ) (z : R3), z ∈ closedCube3 R ↔ bdryCubeNorm z ≤ R := by
    intro R z
    constructor
    · intro hz
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) h
  have hOpenCube_iff : ∀ (R : ℝ) (z : R3), z ∈ openCube3 R ↔ bdryCubeNorm z < R := by
    intro R z
    constructor
    · intro hz
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_max_right _ _) h
  have hBdryCube_iff : ∀ (R : ℝ) (z : R3), z ∈ plCubeBdry R ↔ bdryCubeNorm z = R := by
    intro R z
    rw [plCubeBdry, Set.mem_sdiff, hCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  
  let π_top : R3 → ℝ × ℝ := fun z => (3 * z 0 / z 2, 3 * z 1 / z 2)
  let coneExt : (ℝ × ℝ → ℝ × ℝ) → R3 → R3 := fun F z =>
    if 0 < z 2 ∧ max (|z 0|) (|z 1|) ≤ z 2 then
      (z 2 / 3) • bdryLiftTop3 (F (π_top z))
    else z
  let Ψ_2D_inv : ℝ × ℝ → ℝ × ℝ := Function.invFunOn Ψ_2D (closedSquare2 3)
  let Ψ_hat : R3 → R3 := coneExt Ψ_2D
  let Ψ_hat_inv : R3 → R3 := coneExt Ψ_2D_inv

  have hProj_mem : ∀ {z : R3}, 0 < z 2 → max (|z 0|) (|z 1|) ≤ z 2 →
      π_top z ∈ closedSquare2 3 := by
    intro z hz2 hmax
    have hz0 : |z 0| ≤ z 2 := le_trans (le_max_left _ _) hmax
    have hz1 : |z 1| ≤ z 2 := le_trans (le_max_right _ _) hmax
    refine ⟨?_, ?_⟩
    · change |3 * z 0 / z 2| ≤ 3
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hz2]
      exact (div_le_iff₀ hz2).mpr (by linarith)
    · change |3 * z 1 / z 2| ≤ 3
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hz2]
      exact (div_le_iff₀ hz2).mpr (by linarith)

  have hScale_props : ∀ {z2 : ℝ} {q : ℝ × ℝ}, 0 < z2 → q ∈ closedSquare2 3 →
      let w := (z2 / 3) • bdryLiftTop3 q
      w 2 = z2 ∧ (0 < w 2 ∧ max (|w 0|) (|w 1|) ≤ w 2) ∧
      π_top w = q ∧ bdryCubeNorm w = z2 := by
    intro z2 q hz2 hq w
    have hw0 : w 0 = (z2 / 3) * q.1 := by
      change (z2 / 3) * (bdryLiftTop3 q) 0 = (z2 / 3) * q.1
      rw [hLift0]
    have hw1 : w 1 = (z2 / 3) * q.2 := by
      change (z2 / 3) * (bdryLiftTop3 q) 1 = (z2 / 3) * q.2
      rw [hLift1]
    have hw2 : w 2 = z2 := by
      change (z2 / 3) * (bdryLiftTop3 q) 2 = z2
      rw [hLift2]
      ring
    have hz23_pos : 0 < z2 / 3 := by linarith
    have habs0 : |w 0| ≤ z2 := by
      rw [hw0, abs_mul, abs_of_pos hz23_pos]
      calc (z2 / 3) * |q.1| ≤ (z2 / 3) * 3 :=
            mul_le_mul_of_nonneg_left hq.1 (le_of_lt hz23_pos)
        _ = z2 := by ring
    have habs1 : |w 1| ≤ z2 := by
      rw [hw1, abs_mul, abs_of_pos hz23_pos]
      calc (z2 / 3) * |q.2| ≤ (z2 / 3) * 3 :=
            mul_le_mul_of_nonneg_left hq.2 (le_of_lt hz23_pos)
        _ = z2 := by ring
    have hmax_le : max (|w 0|) (|w 1|) ≤ z2 := max_le habs0 habs1
    refine ⟨hw2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · dsimp only [π_top]
      rw [hw0, hw1, hw2]
      refine Prod.ext ?_ ?_
      · rw [show 3 * (z2 / 3 * q.1) = z2 * q.1 by ring]
        exact mul_div_cancel_left₀ q.1 hz2.ne'
      · rw [show 3 * (z2 / 3 * q.2) = z2 * q.2 by ring]
        exact mul_div_cancel_left₀ q.2 hz2.ne'
    · dsimp only [bdryCubeNorm]
      rw [hw2, abs_of_pos hz2]
      exact max_eq_right hmax_le

  have hScale_proj_id : ∀ {z : R3}, z 2 ≠ 0 →
      (z 2 / 3) • bdryLiftTop3 (π_top z) = z := by
    intro z hz2_ne
    ext i
    fin_cases i
    · change (z 2 / 3) * (bdryLiftTop3 (π_top z)) 0 = z 0
      rw [hLift0]
      dsimp only [π_top]
      calc (z 2 / 3) * (3 * z 0 / z 2)
          = (z 0 / z 2) * z 2 := by ring
        _ = z 0 := div_mul_cancel₀ (z 0) hz2_ne
    · change (z 2 / 3) * (bdryLiftTop3 (π_top z)) 1 = z 1
      rw [hLift1]
      dsimp only [π_top]
      calc (z 2 / 3) * (3 * z 1 / z 2)
          = (z 1 / z 2) * z 2 := by ring
        _ = z 1 := div_mul_cancel₀ (z 1) hz2_ne
    · change (z 2 / 3) * (bdryLiftTop3 (π_top z)) 2 = z 2
      rw [hLift2]
      ring

  have hConeNorm : ∀ {F : ℝ × ℝ → ℝ × ℝ},
      Set.MapsTo F (closedSquare2 3) (closedSquare2 3) →
      ∀ z : R3, bdryCubeNorm (coneExt F z) = bdryCubeNorm z := by
    intro F hMapsF z
    dsimp only [coneExt]
    split_ifs with hz
    · have hsp := hScale_props hz.1 (hMapsF (hProj_mem hz.1 hz.2))
      have hnorm_z : bdryCubeNorm z = z 2 := by
        dsimp only [bdryCubeNorm]
        rw [abs_of_pos hz.1]
        exact max_eq_right hz.2
      rw [hsp.2.2.2, hnorm_z]
    · rfl

  have hConeComp : ∀ {F G : ℝ × ℝ → ℝ × ℝ},
      Set.MapsTo F (closedSquare2 3) (closedSquare2 3) →
      Set.LeftInvOn G F (closedSquare2 3) →
      ∀ z : R3, coneExt G (coneExt F z) = z := by
    intro F G hMapsF hLeftGF z
    by_cases hz : 0 < z 2 ∧ max (|z 0|) (|z 1|) ≤ z 2
    · have hp : π_top z ∈ closedSquare2 3 := hProj_mem hz.1 hz.2
      have hF_eq : coneExt F z = (z 2 / 3) • bdryLiftTop3 (F (π_top z)) := by
        dsimp only [coneExt]
        simp only [hz, and_self, ↓reduceIte]
      obtain ⟨hw2, hw_top, hw_proj, _⟩ := hScale_props hz.1 (hMapsF hp)
      rw [hF_eq]
      dsimp only [coneExt]
      simp only [hw_top, and_self, ↓reduceIte]
      rw [hw2, hw_proj, hLeftGF hp]
      exact hScale_proj_id hz.1.ne'
    · have hF_eq : coneExt F z = z := by
        dsimp only [coneExt]
        simp only [hz, ↓reduceIte]
      rw [hF_eq]
      dsimp only [coneExt]
      simp only [hz, ↓reduceIte]

  have hMaps2D : Set.MapsTo Ψ_2D (closedSquare2 3) (closedSquare2 3) := hBij_Ψ2D.mapsTo
  have hMapsInv2D : Set.MapsTo Ψ_2D_inv (closedSquare2 3) (closedSquare2 3) :=
    hBij_Ψ2D.surjOn.mapsTo_invFunOn
  have hInv2D : Set.InvOn Ψ_2D_inv Ψ_2D (closedSquare2 3) (closedSquare2 3) :=
    hBij_Ψ2D.invOn_invFunOn

  have hLeftHat : ∀ z : R3, Ψ_hat_inv (Ψ_hat z) = z := hConeComp hMaps2D hInv2D.1
  have hRightHat : ∀ z : R3, Ψ_hat (Ψ_hat_inv z) = z := hConeComp hMapsInv2D hInv2D.2
  have hNormHat : ∀ z : R3, bdryCubeNorm (Ψ_hat z) = bdryCubeNorm z := hConeNorm hMaps2D
  have hNormHatInv : ∀ z : R3, bdryCubeNorm (Ψ_hat_inv z) = bdryCubeNorm z := hConeNorm hMapsInv2D

  have hInjHat : Set.InjOn Ψ_hat (closedCube3 3) :=
    (Function.LeftInverse.injective hLeftHat).injOn

  have hImgHat : Ψ_hat '' closedCube3 3 = closedCube3 3 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [hCube_iff, hNormHat z]
      exact (hCube_iff 3 z).mp hz
    · intro w hw
      refine ⟨Ψ_hat_inv w, ?_, hRightHat w⟩
      rw [hCube_iff, hNormHatInv w]
      exact (hCube_iff 3 w).mp hw

  have hRayHat : ∀ z ∈ plCubeBdry 3, ∀ r ∈ Set.Icc (0 : ℝ) 1, Ψ_hat (r • z) = r • Ψ_hat z := by
    intro z _ r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp only [zero_smul]
      have hnot0 : ¬ (0 < (0 : R3) 2 ∧ max (|(0 : R3) 0|) (|(0 : R3) 1|) ≤ (0 : R3) 2) := by
        rintro ⟨h0, _⟩
        exact lt_irrefl (0 : ℝ) h0
      dsimp only [Ψ_hat, coneExt]
      simp only [hnot0, ↓reduceIte]
    · have hr2 : (r • z) 2 = r * z 2 := rfl
      have hpos_iff : 0 < (r • z) 2 ↔ 0 < z 2 := by
        rw [hr2]
        exact mul_pos_iff_of_pos_left hr_pos
      have hmax_eq : max (|(r • z) 0|) (|(r • z) 1|) = r * max (|z 0|) (|z 1|) := by
        change max (|r * z 0|) (|r * z 1|) = r * max (|z 0|) (|z 1|)
        rw [abs_mul, abs_mul, abs_of_pos hr_pos,
          ← mul_max_of_nonneg (|z 0|) (|z 1|) (le_of_lt hr_pos)]
      have hle_iff : max (|(r • z) 0|) (|(r • z) 1|) ≤ (r • z) 2 ↔ max (|z 0|) (|z 1|) ≤ z 2 := by
        rw [hmax_eq, hr2]
        exact mul_le_mul_iff_right₀ hr_pos
      have hproj_eq : π_top (r • z) = π_top z := by
        change (3 * (r * z 0) / (r * z 2), 3 * (r * z 1) / (r * z 2)) =
          (3 * z 0 / z 2, 3 * z 1 / z 2)
        rw [show 3 * (r * z 0) = r * (3 * z 0) by ring,
            show 3 * (r * z 1) = r * (3 * z 1) by ring,
            mul_div_mul_left _ _ hr_pos.ne',
            mul_div_mul_left _ _ hr_pos.ne']
      by_cases hz : 0 < z 2 ∧ max (|z 0|) (|z 1|) ≤ z 2
      · have hrz : 0 < (r • z) 2 ∧ max (|(r • z) 0|) (|(r • z) 1|) ≤ (r • z) 2 :=
          ⟨hpos_iff.mpr hz.1, hle_iff.mpr hz.2⟩
        dsimp only [Ψ_hat, coneExt]
        simp only [hrz, hz, and_self, ↓reduceIte]
        rw [hproj_eq, hr2, show r * z 2 / 3 = r * (z 2 / 3) by ring, mul_smul]
      · have hrz : ¬ (0 < (r • z) 2 ∧ max (|(r • z) 0|) (|(r • z) 1|) ≤ (r • z) 2) :=
          fun h => hz ⟨hpos_iff.mp h.1, hle_iff.mp h.2⟩
        dsimp only [Ψ_hat, coneExt]
        simp only [hrz, hz, ↓reduceIte]

  have hLiftHat : ∀ p ∈ closedSquare2 3, Ψ_hat (bdryLiftTop3 p) = bdryLiftTop3 (Ψ_2D p) := by
    intro p hp
    have htop : 0 < (bdryLiftTop3 p) 2 ∧
        max (|(bdryLiftTop3 p) 0|) (|(bdryLiftTop3 p) 1|) ≤ (bdryLiftTop3 p) 2 := by
      rw [hLift0, hLift1, hLift2]
      exact ⟨by norm_num, max_le hp.1 hp.2⟩
    have hproj : π_top (bdryLiftTop3 p) = p := by
      dsimp only [π_top]
      rw [hLift0, hLift1, hLift2]
      refine Prod.ext ?_ ?_
      · exact mul_div_cancel_left₀ p.1 (by norm_num)
      · exact mul_div_cancel_left₀ p.2 (by norm_num)
    dsimp only [Ψ_hat, coneExt]
    simp only [htop, and_self, ↓reduceIte]
    rw [hLift2, hproj]
    norm_num

  have hLowHat : ∀ z ∈ plCubeBdry 3, z 2 < 3 → Ψ_hat z = z := by
    intro z hz_bdry hz2_lt
    have hnorm3 : bdryCubeNorm z = 3 := (hBdryCube_iff 3 z).mp hz_bdry
    have hnot : ¬ (0 < z 2 ∧ max (|z 0|) (|z 1|) ≤ z 2) := by
      rintro ⟨hz2_pos, hmax_le⟩
      have hnorm_eq : bdryCubeNorm z = z 2 := by
        dsimp only [bdryCubeNorm]
        rw [abs_of_pos hz2_pos]
        exact max_eq_right hmax_le
      linarith
    dsimp only [Ψ_hat, coneExt]
    simp only [hnot, ↓reduceIte]

  have hExtSeamId : ∀ z : R3, (z 2 ≤ 0 ∨ z 2 ≤ max (|z 0|) (|z 1|)) → Ψ_hat z = z := by
    intro z hseam
    dsimp only [Ψ_hat, coneExt]
    split_ifs with hz
    · have hge : z 2 ≤ max (|z 0|) (|z 1|) := by
        rcases hseam with hle0 | hge
        · exfalso; linarith [hz.1]
        · exact hge
      have hEqMax : max (|z 0|) (|z 1|) = z 2 := le_antisymm hz.2 hge
      have hp_mem : π_top z ∈ closedSquare2 3 := hProj_mem hz.1 hz.2
      have hp_bdry : |(π_top z).1| = 3 ∨ |(π_top z).2| = 3 := by
        rcases max_choice (|z 0|) (|z 1|) with h0 | h1
        · left
          have habs0 : |z 0| = z 2 := h0.symm.trans hEqMax
          change |3 * z 0 / z 2| = 3
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos hz.1, habs0]
          exact mul_div_cancel_right₀ 3 hz.1.ne'
        · right
          have habs1 : |z 1| = z 2 := h1.symm.trans hEqMax
          change |3 * z 1 / z 2| = 3
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos hz.1, habs1]
          exact mul_div_cancel_right₀ 3 hz.1.ne'
      rw [hIdBdry_Ψ2D (π_top z) hp_mem hp_bdry]
      exact hScale_proj_id hz.1.ne'
    · rfl

  
  let H_top_base : PolyCell3 :=
    [ (BraidClosure.mkR3 0 0 1, 3),
      (BraidClosure.mkR3 0 0 (-1), 0),
      (BraidClosure.mkR3 1 0 (-1), 0),
      (BraidClosure.mkR3 (-1) 0 (-1), 0),
      (BraidClosure.mkR3 0 1 (-1), 0),
      (BraidClosure.mkR3 0 (-1) (-1), 0) ]
  let H_top : BdryChartCell2D → PolyCell3 := fun c =>
    H_top_base ++ c.halfPlanes.map (fun h =>
      (BraidClosure.mkR3 (3 * h.1.1) (3 * h.1.2) (-h.2), 0))
  let H_bot : PolyCell3 :=
    [ (BraidClosure.mkR3 0 0 (-1), 3), (BraidClosure.mkR3 0 0 1, 0),
      (BraidClosure.mkR3 1 0 1, 0), (BraidClosure.mkR3 (-1) 0 1, 0),
      (BraidClosure.mkR3 0 1 1, 0), (BraidClosure.mkR3 0 (-1) 1, 0) ]
  let H_east : PolyCell3 :=
    [ (BraidClosure.mkR3 1 0 0, 3), (BraidClosure.mkR3 (-1) 0 0, 0),
      (BraidClosure.mkR3 (-1) 1 0, 0), (BraidClosure.mkR3 (-1) (-1) 0, 0),
      (BraidClosure.mkR3 (-1) 0 1, 0), (BraidClosure.mkR3 (-1) 0 (-1), 0) ]
  let H_west : PolyCell3 :=
    [ (BraidClosure.mkR3 (-1) 0 0, 3), (BraidClosure.mkR3 1 0 0, 0),
      (BraidClosure.mkR3 1 1 0, 0), (BraidClosure.mkR3 1 (-1) 0, 0),
      (BraidClosure.mkR3 1 0 1, 0), (BraidClosure.mkR3 1 0 (-1), 0) ]
  let H_north : PolyCell3 :=
    [ (BraidClosure.mkR3 0 1 0, 3), (BraidClosure.mkR3 0 (-1) 0, 0),
      (BraidClosure.mkR3 1 (-1) 0, 0), (BraidClosure.mkR3 (-1) (-1) 0, 0),
      (BraidClosure.mkR3 0 (-1) 1, 0), (BraidClosure.mkR3 0 (-1) (-1), 0) ]
  let H_south : PolyCell3 :=
    [ (BraidClosure.mkR3 0 (-1) 0, 3), (BraidClosure.mkR3 0 1 0, 0),
      (BraidClosure.mkR3 1 1 0, 0), (BraidClosure.mkR3 (-1) 1 0, 0),
      (BraidClosure.mkR3 0 1 1, 0), (BraidClosure.mkR3 0 1 (-1), 0) ]
  let topCells : List PolyCell3 := goodCells.map H_top
  let extCells : List PolyCell3 := [H_bot, H_east, H_west, H_north, H_south]
  let cells : List PolyCell3 := topCells ++ extCells

  let L_top : BdryChartCell2D → (R3 →ₗ[ℝ] R3) := fun c =>
    { toFun := fun z =>
        BraidClosure.mkR3
          (c.m00 * z 0 + c.m01 * z 1 + (c.b0 / 3) * z 2)
          (c.m10 * z 0 + c.m11 * z 1 + (c.b1 / 3) * z 2)
          (z 2)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
  let A_top : BdryChartCell2D → (R3 →ᵃ[ℝ] R3) := fun c => (L_top c).toAffineMap

  have hL_apply : ∀ (c : BdryChartCell2D) (z : R3),
      L_top c z = BraidClosure.mkR3
        (c.m00 * z 0 + c.m01 * z 1 + (c.b0 / 3) * z 2)
        (c.m10 * z 0 + c.m11 * z 1 + (c.b1 / 3) * z 2)
        (z 2) := fun _ _ => rfl

  have hUnpack6 : ∀ {p0 p1 p2 p3 p4 p5 : R3 × ℝ} {z : R3},
      z ∈ polyCellSet [p0, p1, p2, p3, p4, p5] →
      inner ℝ p0.1 z ≤ p0.2 ∧ inner ℝ p1.1 z ≤ p1.2 ∧ inner ℝ p2.1 z ≤ p2.2 ∧
      inner ℝ p3.1 z ≤ p3.2 ∧ inner ℝ p4.1 z ≤ p4.2 ∧ inner ℝ p5.1 z ≤ p5.2 := by
    intro p0 p1 p2 p3 p4 p5 z hz
    exact ⟨hz p0 (List.Mem.head _),
           hz p1 (List.Mem.tail _ (List.Mem.head _)),
           hz p2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
           hz p3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
           hz p4 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))),
           hz p5 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))⟩

  have hTopBaseBounds : ∀ {c : BdryChartCell2D} {z : R3},
      z ∈ polyCellSet (H_top c) →
      0 ≤ z 2 ∧ z 2 ≤ 3 ∧ |z 0| ≤ z 2 ∧ |z 1| ≤ z 2 := by
    intro c z hz
    have hz_base : z ∈ polyCellSet H_top_base :=
      fun p hp => hz p (List.mem_append_left _ hp)
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hUnpack6 hz_base
    dsimp only at h0 h1 h2 h3 h4 h5
    rw [hInnerMk] at h0 h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith,
           abs_le.mpr ⟨by linarith, by linarith⟩,
           abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hCellAff : ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_hat A (polyCellSet H) := by
    intro H hH
    rcases List.mem_append.mp hH with hTopMem | hExtMem
    · rcases List.mem_map.mp hTopMem with ⟨c, hc, rfl⟩
      refine ⟨A_top c, ?_⟩
      intro z hz
      obtain ⟨hz2_nonneg, _, hz0_abs, hz1_abs⟩ := hTopBaseBounds hz
      rcases eq_or_lt_of_le hz2_nonneg with hz2_zero | hz2_pos
      · have hz_eq0 : z = 0 := by
          ext i
          fin_cases i
          · change z 0 = 0
            exact abs_nonpos_iff.mp (by linarith)
          · change z 1 = 0
            exact abs_nonpos_iff.mp (by linarith)
          · change z 2 = 0
            exact hz2_zero.symm
        subst hz_eq0
        have hnot0 : ¬ (0 < (0 : R3) 2 ∧ max (|(0 : R3) 0|) (|(0 : R3) 1|) ≤ (0 : R3) 2) := by
          rintro ⟨h0, _⟩
          exact lt_irrefl (0 : ℝ) h0
        have hHat0 : Ψ_hat 0 = 0 := by
          dsimp only [Ψ_hat, coneExt]
          simp only [hnot0, ↓reduceIte]
        have hA0 : A_top c 0 = 0 := map_zero (L_top c)
        rw [hHat0, hA0]
      · have htop : 0 < z 2 ∧ max (|z 0|) (|z 1|) ≤ z 2 :=
          ⟨hz2_pos, max_le hz0_abs hz1_abs⟩
        have hp_cell : π_top z ∈ bdryChartHalfPlaneSet c.halfPlanes := by
          intro h hh
          have hmem_h : (BraidClosure.mkR3 (3 * h.1.1) (3 * h.1.2) (-h.2), (0 : ℝ)) ∈ H_top c :=
            List.mem_append_right _ (List.mem_map.mpr ⟨h, hh, rfl⟩)
          have hineq := hz _ hmem_h
          dsimp only at hineq
          rw [hInnerMk] at hineq
          have hprod : (h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2)) * z 2 =
              3 * h.1.1 * z 0 + 3 * h.1.2 * z 1 := by
            calc (h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2)) * z 2
                = h.1.1 * ((3 * z 0 / z 2) * z 2) + h.1.2 * ((3 * z 1 / z 2) * z 2) := by ring
              _ = 3 * h.1.1 * z 0 + 3 * h.1.2 * z 1 := by
                  rw [div_mul_cancel₀ _ hz2_pos.ne', div_mul_cancel₀ _ hz2_pos.ne']
                  ring
          have hmul_le : (h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2)) * z 2 ≤ h.2 * z 2 := by
            linarith
          exact le_of_mul_le_mul_right hmul_le hz2_pos
        have hEval := (hGoodProps c hc).2.2 (π_top z) hp_cell
        dsimp only [Ψ_hat, coneExt]
        simp only [htop, and_self, ↓reduceIte]
        rw [hEval]
        ext i
        fin_cases i
        · change (z 2 / 3) * (bdryLiftTop3 (bdryChartCellEval c (π_top z))) 0 = (L_top c z) 0
          rw [hLift0, hL_apply, hMk0]
          dsimp only [bdryChartCellEval, π_top]
          calc (z 2 / 3) * (c.m00 * (3 * z 0 / z 2) + c.m01 * (3 * z 1 / z 2) + c.b0)
              = c.m00 * ((z 0 / z 2) * z 2) + c.m01 * ((z 1 / z 2) * z 2) + (c.b0 / 3) * z 2 := by ring
            _ = c.m00 * z 0 + c.m01 * z 1 + (c.b0 / 3) * z 2 := by
                rw [div_mul_cancel₀ _ hz2_pos.ne', div_mul_cancel₀ _ hz2_pos.ne']
        · change (z 2 / 3) * (bdryLiftTop3 (bdryChartCellEval c (π_top z))) 1 = (L_top c z) 1
          rw [hLift1, hL_apply, hMk1]
          dsimp only [bdryChartCellEval, π_top]
          calc (z 2 / 3) * (c.m10 * (3 * z 0 / z 2) + c.m11 * (3 * z 1 / z 2) + c.b1)
              = c.m10 * ((z 0 / z 2) * z 2) + c.m11 * ((z 1 / z 2) * z 2) + (c.b1 / 3) * z 2 := by ring
            _ = c.m10 * z 0 + c.m11 * z 1 + (c.b1 / 3) * z 2 := by
                rw [div_mul_cancel₀ _ hz2_pos.ne', div_mul_cancel₀ _ hz2_pos.ne']
        · change (z 2 / 3) * (bdryLiftTop3 (bdryChartCellEval c (π_top z))) 2 = (L_top c z) 2
          rw [hLift2, hL_apply, hMk2]
          ring
    · refine ⟨AffineMap.id ℝ R3, ?_⟩
      intro z hz
      change Ψ_hat z = z
      apply hExtSeamId
      simp only [extCells, List.mem_cons, List.not_mem_nil, or_false] at hExtMem
      rcases hExtMem with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨_, h1, _, _, _, _⟩ := hUnpack6 hz
        rw [hInnerMk] at h1
        exact Or.inl (by linarith)
      · obtain ⟨_, _, _, _, h4, _⟩ := hUnpack6 hz
        rw [hInnerMk] at h4
        exact Or.inr (le_trans (by linarith) (le_trans (le_abs_self (z 0)) (le_max_left _ _)))
      · obtain ⟨_, _, _, _, h4, _⟩ := hUnpack6 hz
        rw [hInnerMk] at h4
        exact Or.inr (le_trans (by linarith) (le_trans (neg_le_abs (z 0)) (le_max_left _ _)))
      · obtain ⟨_, _, _, _, h4, _⟩ := hUnpack6 hz
        rw [hInnerMk] at h4
        exact Or.inr (le_trans (by linarith) (le_trans (le_abs_self (z 1)) (le_max_right _ _)))
      · obtain ⟨_, _, _, _, h4, _⟩ := hUnpack6 hz
        rw [hInnerMk] at h4
        exact Or.inr (le_trans (by linarith) (le_trans (neg_le_abs (z 1)) (le_max_right _ _)))

  
  have hOpenStrict : ∀ H : PolyCell3, IsOpen {z : R3 | ∀ p ∈ H, inner ℝ p.1 z < p.2} := by
    intro H
    induction H with
    | nil =>
      have hEq : {z : R3 | ∀ p ∈ ([] : PolyCell3), inner ℝ p.1 z < p.2} = Set.univ := by
        ext z; simp
      rw [hEq]
      exact isOpen_univ
    | cons hd tl ih =>
      have hEq : {z : R3 | ∀ p ∈ hd :: tl, inner ℝ p.1 z < p.2} =
          {z : R3 | inner ℝ hd.1 z < hd.2} ∩ {z : R3 | ∀ p ∈ tl, inner ℝ p.1 z < p.2} := by
        ext z
        simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact ⟨fun h => ⟨h hd (Or.inl rfl), fun p hp => h p (Or.inr hp)⟩,
               fun ⟨h1, h2⟩ p hp => hp.elim (fun heq => heq ▸ h1) (h2 p)⟩
      rw [hEq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  have hStrictNonempty : ∀ (H : PolyCell3) (z₀ : R3),
      (∀ p ∈ H, inner ℝ p.1 z₀ < p.2) → (interior (polyCellSet H)).Nonempty := by
    intro H z₀ hstrict
    have hSubU : {z : R3 | ∀ p ∈ H, inner ℝ p.1 z < p.2} ⊆ polyCellSet H :=
      fun z hz p hp => le_of_lt (hz p hp)
    exact ⟨z₀, interior_maximal hSubU (hOpenStrict H) hstrict⟩

  have hNonemptyCells : ∀ H ∈ cells, (interior (polyCellSet H)).Nonempty := by
    intro H hH
    rcases List.mem_append.mp hH with hTopMem | hExtMem
    · rcases List.mem_map.mp hTopMem with ⟨c, hc, rfl⟩
      obtain ⟨p₀, hp₀_int⟩ := (hGoodProps c hc).1
      have hSubSq : bdryChartHalfPlaneSet c.halfPlanes ⊆ closedSquare2 3 := by
        intro p hp
        rw [← hGoodCov]
        exact Set.mem_biUnion hc hp
      have hp₀_sq_int : p₀ ∈ interior (closedSquare2 3) := interior_mono hSubSq hp₀_int
      have hp₀_lt1 : |p₀.1| < 3 := by
        let g₁ : ℝ → ℝ × ℝ := fun t => (p₀.1 + t, p₀.2)
        have hCont₁ : Continuous g₁ := (continuous_const.add continuous_id).prodMk continuous_const
        have hg₁0 : g₁ 0 = p₀ := by dsimp [g₁]; rw [add_zero]
        have hNhds₁ : g₁ ⁻¹' interior (closedSquare2 3) ∈ nhds (0 : ℝ) := by
          refine hCont₁.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
          rwa [hg₁0]
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds₁
        have hpos : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith
        have hneg : -(ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
          linarith
        have h1 : |p₀.1 + ε / 2| ≤ 3 := (interior_subset (hBall hpos)).1
        have h2 : |p₀.1 + -(ε / 2)| ≤ 3 := (interior_subset (hBall hneg)).1
        exact abs_lt.mpr ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h1).2]⟩
      have hp₀_lt2 : |p₀.2| < 3 := by
        let g₂ : ℝ → ℝ × ℝ := fun t => (p₀.1, p₀.2 + t)
        have hCont₂ : Continuous g₂ := continuous_const.prodMk (continuous_const.add continuous_id)
        have hg₂0 : g₂ 0 = p₀ := by dsimp [g₂]; rw [add_zero]
        have hNhds₂ : g₂ ⁻¹' interior (closedSquare2 3) ∈ nhds (0 : ℝ) := by
          refine hCont₂.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
          rwa [hg₂0]
        obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds₂
        have hpos : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith
        have hneg : -(ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
          linarith
        have h1 : |p₀.2 + ε / 2| ≤ 3 := (interior_subset (hBall hpos)).2
        have h2 : |p₀.2 + -(ε / 2)| ≤ 3 := (interior_subset (hBall hneg)).2
        exact abs_lt.mpr ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h1).2]⟩
      let z₀ : R3 := BraidClosure.mkR3 (p₀.1 / 2) (p₀.2 / 2) (3 / 2)
      let U_pyr : Set R3 := {z : R3 | 0 < z 2 ∧ z 2 < 3 ∧ |z 0| < z 2 ∧ |z 1| < z 2}
      have hOpen_Upyr : IsOpen U_pyr :=
        (isOpen_lt continuous_const (hCont_coord 2)).inter
          ((isOpen_lt (hCont_coord 2) continuous_const).inter
            ((isOpen_lt (hCont_coord 0).abs (hCont_coord 2)).inter
              (isOpen_lt (hCont_coord 1).abs (hCont_coord 2))))
      have hz₀_pyr : z₀ ∈ U_pyr := by
        change 0 < z₀ 2 ∧ z₀ 2 < 3 ∧ |z₀ 0| < z₀ 2 ∧ |z₀ 1| < z₀ 2
        dsimp only [z₀]
        rw [hMk0, hMk1, hMk2]
        refine ⟨by norm_num, by norm_num, ?_, ?_⟩
        · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hz₀2_ne : z₀ 2 ≠ 0 := by
        dsimp only [z₀]; rw [hMk2]; norm_num
      have hContAt_π : ContinuousAt π_top z₀ :=
        ((continuous_const.mul (hCont_coord 0)).continuousAt.div
          (hCont_coord 2).continuousAt hz₀2_ne).prodMk
        ((continuous_const.mul (hCont_coord 1)).continuousAt.div
          (hCont_coord 2).continuousAt hz₀2_ne)
      have hπ_z₀ : π_top z₀ = p₀ := by
        dsimp only [π_top, z₀]
        rw [hMk0, hMk1, hMk2]
        exact Prod.ext (by ring) (by ring)
      have hNhds_π : π_top ⁻¹' interior (bdryChartHalfPlaneSet c.halfPlanes) ∈ nhds z₀ := by
        refine hContAt_π.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
        rwa [hπ_z₀]
      have hNhds_W :
          U_pyr ∩ π_top ⁻¹' interior (bdryChartHalfPlaneSet c.halfPlanes) ∈ nhds z₀ :=
        Filter.inter_mem (hOpen_Upyr.mem_nhds hz₀_pyr) hNhds_π
      have hSub_W :
          U_pyr ∩ π_top ⁻¹' interior (bdryChartHalfPlaneSet c.halfPlanes) ⊆
            polyCellSet (H_top c) := by
        rintro z ⟨⟨hz2_pos, hz2_lt3, hz0_lt, hz1_lt⟩, hz_π⟩ q hq
        rcases abs_lt.mp hz0_lt with ⟨hz0_lo, hz0_hi⟩
        rcases abs_lt.mp hz1_lt with ⟨hz1_lo, hz1_hi⟩
        rcases List.mem_append.mp hq with hq_base | hq_map
        · simp only [H_top_base, List.mem_cons, List.not_mem_nil, or_false] at hq_base
          rcases hq_base with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only; rw [hInnerMk]; linarith)
        · rcases List.mem_map.mp hq_map with ⟨h, hh, rfl⟩
          dsimp only
          rw [hInnerMk]
          have h2d : h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2) ≤ h.2 :=
            interior_subset hz_π h hh
          have hmul := mul_le_mul_of_nonneg_right h2d (le_of_lt hz2_pos)
          have hprod : (h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2)) * z 2 =
              3 * h.1.1 * z 0 + 3 * h.1.2 * z 1 := by
            calc (h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2)) * z 2
                = h.1.1 * ((3 * z 0 / z 2) * z 2) + h.1.2 * ((3 * z 1 / z 2) * z 2) := by ring
              _ = 3 * h.1.1 * z 0 + 3 * h.1.2 * z 1 := by
                  rw [div_mul_cancel₀ _ hz2_pos.ne', div_mul_cancel₀ _ hz2_pos.ne']
                  ring
          linarith
      exact ⟨z₀, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hNhds_W hSub_W)⟩
    · simp only [extCells, List.mem_cons, List.not_mem_nil, or_false] at hExtMem
      rcases hExtMem with rfl | rfl | rfl | rfl | rfl
      · refine hStrictNonempty H_bot (BraidClosure.mkR3 0 0 (-3 / 2)) ?_
        intro p hp
        simp only [H_bot, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [hInnerMk, hMk0, hMk1, hMk2]; norm_num)
      · refine hStrictNonempty H_east (BraidClosure.mkR3 (3 / 2) 0 0) ?_
        intro p hp
        simp only [H_east, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [hInnerMk, hMk0, hMk1, hMk2]; norm_num)
      · refine hStrictNonempty H_west (BraidClosure.mkR3 (-3 / 2) 0 0) ?_
        intro p hp
        simp only [H_west, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [hInnerMk, hMk0, hMk1, hMk2]; norm_num)
      · refine hStrictNonempty H_north (BraidClosure.mkR3 0 (3 / 2) 0) ?_
        intro p hp
        simp only [H_north, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [hInnerMk, hMk0, hMk1, hMk2]; norm_num)
      · refine hStrictNonempty H_south (BraidClosure.mkR3 0 (-3 / 2) 0) ?_
        intro p hp
        simp only [H_south, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; rw [hInnerMk, hMk0, hMk1, hMk2]; norm_num)

  
  have hDisjOpp : ∀ {H₁ H₂ : PolyCell3} (w₁ w₂ : R3),
      (w₁ 0 ≠ 0 ∨ w₁ 1 ≠ 0 ∨ w₁ 2 ≠ 0) →
      (w₂ 0 = -w₁ 0 ∧ w₂ 1 = -w₁ 1 ∧ w₂ 2 = -w₁ 2) →
      (w₁, (0 : ℝ)) ∈ H₁ →
      (w₂, (0 : ℝ)) ∈ H₂ →
      Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂)) := by
    intro H₁ H₂ w₁ w₂ hw_nz hw_opp hmem₁ hmem₂
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hle₁ : inner ℝ w₁ z ≤ 0 := interior_subset hz₁ (w₁, 0) hmem₁
    have hle₂ : inner ℝ w₂ z ≤ 0 := interior_subset hz₂ (w₂, 0) hmem₂
    have hopp_val : inner ℝ w₂ z = -inner ℝ w₁ z := by
      rw [hInnerEq, hInnerEq, hw_opp.1, hw_opp.2.1, hw_opp.2.2]
      ring
    have hzero : inner ℝ w₁ z = 0 := by linarith
    let g : ℝ → R3 := fun t => z + t • w₁
    have hCont_g : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hg0 : g 0 = z := by dsimp [g]; rw [zero_smul, add_zero]
    have hNhds : g ⁻¹' interior (polyCellSet H₁) ∈ nhds (0 : ℝ) := by
      refine hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      rwa [hg0]
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    have hInBall : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hInH₁ : g (ε / 2) ∈ polyCellSet H₁ := interior_subset (hBall hInBall)
    have hstep_le : inner ℝ w₁ (g (ε / 2)) ≤ 0 := hInH₁ (w₁, 0) hmem₁
    have hstep_eq : inner ℝ w₁ (g (ε / 2)) =
        inner ℝ w₁ z + (ε / 2) * (w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2) := by
      rw [hInnerEq w₁ (g (ε / 2)), hInnerEq w₁ z]
      change w₁ 0 * (z 0 + (ε / 2) * w₁ 0) + w₁ 1 * (z 1 + (ε / 2) * w₁ 1) +
          w₁ 2 * (z 2 + (ε / 2) * w₁ 2) = _
      ring
    have hsq_pos : 0 < w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2 := by
      rcases hw_nz with h0 | h1 | h2
      · have := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (w₁ 1), sq_nonneg (w₁ 2)]
      · have := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (w₁ 0), sq_nonneg (w₁ 2)]
      · have := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (w₁ 0), sq_nonneg (w₁ 1)]
    have hpos_prod : 0 < (ε / 2) * (w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2) :=
      mul_pos (by linarith) hsq_pos
    linarith

  have hIntTopProj : ∀ (c : BdryChartCell2D) {z : R3},
      z ∈ interior (polyCellSet (H_top c)) →
      0 < z 2 ∧ π_top z ∈ interior (bdryChartHalfPlaneSet c.halfPlanes) := by
    intro c z hz
    have hz2_pos : 0 < z 2 := by
      let g : ℝ → R3 := fun t => z - t • BraidClosure.mkR3 0 0 1
      have hCont_g : Continuous g := continuous_const.sub (continuous_id.smul continuous_const)
      have hg0 : g 0 = z := by dsimp [g]; rw [zero_smul, sub_zero]
      have hNhds : g ⁻¹' interior (polyCellSet (H_top c)) ∈ nhds (0 : ℝ) := by
        refine hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
        rwa [hg0]
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      have hInBall : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hInH : g (ε / 2) ∈ polyCellSet (H_top c) := interior_subset (hBall hInBall)
      have hnonneg : 0 ≤ (g (ε / 2)) 2 := (hTopBaseBounds hInH).1
      change 0 ≤ z 2 - (ε / 2) * (BraidClosure.mkR3 0 0 1) 2 at hnonneg
      rw [hMk2] at hnonneg
      linarith
    let slice_z : ℝ × ℝ → R3 :=
      fun p => BraidClosure.mkR3 ((z 2 / 3) * p.1) ((z 2 / 3) * p.2) (z 2)
    have hCont_slice : Continuous slice_z := by
      change Continuous (fun p : ℝ × ℝ =>
        WithLp.toLp 2 (fun i : Fin 3 =>
          if i.val = 0 then (z 2 / 3) * p.1
          else if i.val = 1 then (z 2 / 3) * p.2 else z 2))
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp
      · exact continuous_const.mul continuous_fst
      · exact continuous_const.mul continuous_snd
      · exact continuous_const
    let U_2D : Set (ℝ × ℝ) := slice_z ⁻¹' interior (polyCellSet (H_top c))
    have hOpen_U2D : IsOpen U_2D := isOpen_interior.preimage hCont_slice
    have hslice_π : slice_z (π_top z) = z := by
      ext i
      fin_cases i
      · change (slice_z (π_top z)) 0 = z 0
        dsimp only [slice_z, π_top]; rw [hMk0]
        calc (z 2 / 3) * (3 * z 0 / z 2)
            = (z 0 / z 2) * z 2 := by ring
          _ = z 0 := div_mul_cancel₀ (z 0) hz2_pos.ne'
      · change (slice_z (π_top z)) 1 = z 1
        dsimp only [slice_z, π_top]; rw [hMk1]
        calc (z 2 / 3) * (3 * z 1 / z 2)
            = (z 1 / z 2) * z 2 := by ring
          _ = z 1 := div_mul_cancel₀ (z 1) hz2_pos.ne'
      · change (slice_z (π_top z)) 2 = z 2
        dsimp only [slice_z]; rw [hMk2]
    have hMem_U2D : π_top z ∈ U_2D := by
      change slice_z (π_top z) ∈ interior (polyCellSet (H_top c))
      rwa [hslice_π]
    have hSub_U2D : U_2D ⊆ bdryChartHalfPlaneSet c.halfPlanes := by
      intro p hp h hh
      have hInH : slice_z p ∈ polyCellSet (H_top c) := interior_subset hp
      have hmem_h : (BraidClosure.mkR3 (3 * h.1.1) (3 * h.1.2) (-h.2), (0 : ℝ)) ∈ H_top c :=
        List.mem_append_right _ (List.mem_map.mpr ⟨h, hh, rfl⟩)
      have hineq := hInH _ hmem_h
      dsimp only [slice_z] at hineq
      rw [hInnerMk, hMk0, hMk1, hMk2] at hineq
      have hmul_le : (h.1.1 * p.1 + h.1.2 * p.2) * z 2 ≤ h.2 * z 2 := by linarith
      exact le_of_mul_le_mul_right hmul_le hz2_pos
    exact ⟨hz2_pos, interior_maximal hSub_U2D hOpen_U2D hMem_U2D⟩

  have hDisjTopExt : ∀ (c : BdryChartCell2D) (k : Fin 5),
      Disjoint (interior (polyCellSet (H_top c))) (interior (polyCellSet (extCells[k]))) := by
    intro c k
    fin_cases k
    · exact hDisjOpp (BraidClosure.mkR3 0 0 (-1)) (BraidClosure.mkR3 0 0 1)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.mem_append_left _ (List.Mem.tail _ (List.Mem.head _)))
        (List.Mem.tail _ (List.Mem.head _))
    · exact hDisjOpp (BraidClosure.mkR3 1 0 (-1)) (BraidClosure.mkR3 (-1) 0 1)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    · exact hDisjOpp (BraidClosure.mkR3 (-1) 0 (-1)) (BraidClosure.mkR3 1 0 1)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    · exact hDisjOpp (BraidClosure.mkR3 0 1 (-1)) (BraidClosure.mkR3 0 (-1) 1)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    · exact hDisjOpp (BraidClosure.mkR3 0 (-1) (-1)) (BraidClosure.mkR3 0 1 1)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

  have hDisjExtExt : ∀ (k₁ k₂ : Fin 5), k₁ ≠ k₂ →
      Disjoint (interior (polyCellSet (extCells[k₁]))) (interior (polyCellSet (extCells[k₂]))) := by
    have h01 : Disjoint (interior (polyCellSet H_bot)) (interior (polyCellSet H_east)) :=
      hDisjOpp (BraidClosure.mkR3 1 0 1) (BraidClosure.mkR3 (-1) 0 (-1))
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    have h02 : Disjoint (interior (polyCellSet H_bot)) (interior (polyCellSet H_west)) :=
      hDisjOpp (BraidClosure.mkR3 (-1) 0 1) (BraidClosure.mkR3 1 0 (-1))
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    have h03 : Disjoint (interior (polyCellSet H_bot)) (interior (polyCellSet H_north)) :=
      hDisjOpp (BraidClosure.mkR3 0 1 1) (BraidClosure.mkR3 0 (-1) (-1))
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    have h04 : Disjoint (interior (polyCellSet H_bot)) (interior (polyCellSet H_south)) :=
      hDisjOpp (BraidClosure.mkR3 0 (-1) 1) (BraidClosure.mkR3 0 1 (-1))
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    have h12 : Disjoint (interior (polyCellSet H_east)) (interior (polyCellSet H_west)) :=
      hDisjOpp (BraidClosure.mkR3 (-1) 0 0) (BraidClosure.mkR3 1 0 0)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.head _))
        (List.Mem.tail _ (List.Mem.head _))
    have h13 : Disjoint (interior (polyCellSet H_east)) (interior (polyCellSet H_north)) :=
      hDisjOpp (BraidClosure.mkR3 (-1) 1 0) (BraidClosure.mkR3 1 (-1) 0)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have h14 : Disjoint (interior (polyCellSet H_east)) (interior (polyCellSet H_south)) :=
      hDisjOpp (BraidClosure.mkR3 (-1) (-1) 0) (BraidClosure.mkR3 1 1 0)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have h23 : Disjoint (interior (polyCellSet H_west)) (interior (polyCellSet H_north)) :=
      hDisjOpp (BraidClosure.mkR3 1 1 0) (BraidClosure.mkR3 (-1) (-1) 0)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have h24 : Disjoint (interior (polyCellSet H_west)) (interior (polyCellSet H_south)) :=
      hDisjOpp (BraidClosure.mkR3 1 (-1) 0) (BraidClosure.mkR3 (-1) 1 0)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have h34 : Disjoint (interior (polyCellSet H_north)) (interior (polyCellSet H_south)) :=
      hDisjOpp (BraidClosure.mkR3 0 (-1) 0) (BraidClosure.mkR3 0 1 0)
        (by rw [hMk0, hMk1, hMk2]; norm_num)
        (by rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; norm_num)
        (List.Mem.tail _ (List.Mem.head _))
        (List.Mem.tail _ (List.Mem.head _))
    intro k₁ k₂ hk
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hk
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h01.symm
    · exact absurd rfl hk
    · exact h12
    · exact h13
    · exact h14
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hk
    · exact h23
    · exact h24
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hk
    · exact h34
    · exact h04.symm
    · exact h14.symm
    · exact h24.symm
    · exact h34.symm
    · exact absurd rfl hk

  have hLenTop : topCells.length = goodCells.length := List.length_map H_top
  have hLenExt : extCells.length = 5 := rfl

  have hDisjCells : ∀ i j : Fin cells.length, i ≠ j →
      Disjoint (interior (polyCellSet cells[i])) (interior (polyCellSet cells[j])) := by
    intro i j hij
    have hi_len : i.val < topCells.length + extCells.length := by
      simpa only [cells, List.length_append] using i.isLt
    have hj_len : j.val < topCells.length + extCells.length := by
      simpa only [cells, List.length_append] using j.isLt
    by_cases hi : i.val < topCells.length <;> by_cases hj : j.val < topCells.length
    · change Disjoint (interior (polyCellSet ((topCells ++ extCells)[i.val]'i.isLt)))
        (interior (polyCellSet ((topCells ++ extCells)[j.val]'j.isLt)))
      rw [List.getElem_append_left hi, List.getElem_append_left hj]
      have hi_g : i.val < goodCells.length := hLenTop ▸ hi
      have hj_g : j.val < goodCells.length := hLenTop ▸ hj
      dsimp only [topCells]
      rw [List.getElem_map, List.getElem_map]
      have hij_g : (⟨i.val, hi_g⟩ : Fin goodCells.length) ≠ ⟨j.val, hj_g⟩ := by
        intro hEq
        exact hij (Fin.ext (Fin.mk.inj hEq))
      have hDisj2D := hGoodDisj ⟨i.val, hi_g⟩ ⟨j.val, hj_g⟩ hij_g
      rw [Set.disjoint_left]
      intro z hz_i hz_j
      exact Set.disjoint_left.mp hDisj2D
        (hIntTopProj (goodCells[i.val]'hi_g) hz_i).2
        (hIntTopProj (goodCells[j.val]'hj_g) hz_j).2
    · change Disjoint (interior (polyCellSet ((topCells ++ extCells)[i.val]'i.isLt)))
        (interior (polyCellSet ((topCells ++ extCells)[j.val]'j.isLt)))
      have hj_ext : j.val - topCells.length < 5 := by omega
      rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
      have hi_g : i.val < goodCells.length := hLenTop ▸ hi
      dsimp only [topCells]
      rw [List.getElem_map]
      exact hDisjTopExt (goodCells[i.val]'hi_g) ⟨j.val - topCells.length, hj_ext⟩
    · change Disjoint (interior (polyCellSet ((topCells ++ extCells)[i.val]'i.isLt)))
        (interior (polyCellSet ((topCells ++ extCells)[j.val]'j.isLt)))
      have hi_ext : i.val - topCells.length < 5 := by omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
      have hj_g : j.val < goodCells.length := hLenTop ▸ hj
      dsimp only [topCells]
      rw [List.getElem_map]
      exact (hDisjTopExt (goodCells[j.val]'hj_g) ⟨i.val - topCells.length, hi_ext⟩).symm
    · change Disjoint (interior (polyCellSet ((topCells ++ extCells)[i.val]'i.isLt)))
        (interior (polyCellSet ((topCells ++ extCells)[j.val]'j.isLt)))
      have hi_ext : i.val - topCells.length < 5 := by omega
      have hj_ext : j.val - topCells.length < 5 := by omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
      refine hDisjExtExt ⟨i.val - topCells.length, hi_ext⟩ ⟨j.val - topCells.length, hj_ext⟩ ?_
      intro hEq
      have hval : i.val - topCells.length = j.val - topCells.length := Fin.mk.inj hEq
      exact hij (Fin.ext (by omega))

  
  have hCover : closedCube3 3 = {z : R3 | ∃ H ∈ cells, z ∈ polyCellSet H} := by
    ext z
    constructor
    · intro hz
      have hz0 : |z 0| ≤ 3 := hz 0
      have hz1 : |z 1| ≤ 3 := hz 1
      have hz2 : |z 2| ≤ 3 := hz 2
      rcases abs_le.mp hz0 with ⟨hz0_lo, hz0_hi⟩
      rcases abs_le.mp hz1 with ⟨hz1_lo, hz1_hi⟩
      rcases abs_le.mp hz2 with ⟨hz2_lo, hz2_hi⟩
      by_cases hTop : 0 < z 2 ∧ max (|z 0|) (|z 1|) ≤ z 2
      · have hp_sq : π_top z ∈ closedSquare2 3 := hProj_mem hTop.1 hTop.2
        rw [← hGoodCov] at hp_sq
        obtain ⟨c, hc, hp_c⟩ := Set.mem_iUnion₂.mp hp_sq
        refine ⟨H_top c, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), ?_⟩
        intro q hq
        have hz0_le2 : |z 0| ≤ z 2 := le_trans (le_max_left _ _) hTop.2
        have hz1_le2 : |z 1| ≤ z 2 := le_trans (le_max_right _ _) hTop.2
        rcases abs_le.mp hz0_le2 with ⟨hz0_z2_lo, hz0_z2_hi⟩
        rcases abs_le.mp hz1_le2 with ⟨hz1_z2_lo, hz1_z2_hi⟩
        rcases List.mem_append.mp hq with hq_base | hq_map
        · simp only [H_top_base, List.mem_cons, List.not_mem_nil, or_false] at hq_base
          rcases hq_base with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only; rw [hInnerMk]; linarith [hTop.1])
        · rcases List.mem_map.mp hq_map with ⟨h, hh, rfl⟩
          dsimp only
          rw [hInnerMk]
          have h2d : h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2) ≤ h.2 := hp_c h hh
          have hmul := mul_le_mul_of_nonneg_right h2d (le_of_lt hTop.1)
          have hprod : (h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2)) * z 2 =
              3 * h.1.1 * z 0 + 3 * h.1.2 * z 1 := by
            calc (h.1.1 * (3 * z 0 / z 2) + h.1.2 * (3 * z 1 / z 2)) * z 2
                = h.1.1 * ((3 * z 0 / z 2) * z 2) + h.1.2 * ((3 * z 1 / z 2) * z 2) := by ring
              _ = 3 * h.1.1 * z 0 + 3 * h.1.2 * z 1 := by
                  rw [div_mul_cancel₀ _ hTop.1.ne', div_mul_cancel₀ _ hTop.1.ne']
                  ring
          linarith
      · rcases le_total (max (|z 0|) (|z 1|)) (|z 2|) with hMaxZ2 | hZ2Max
        · have hz2_nonpos : z 2 ≤ 0 := by
            by_contra hz2_pos_neg
            have hz2_pos : 0 < z 2 := not_le.mp hz2_pos_neg
            rw [abs_of_pos hz2_pos] at hMaxZ2
            exact hTop ⟨hz2_pos, hMaxZ2⟩
          rw [abs_of_nonpos hz2_nonpos] at hMaxZ2
          rcases abs_le.mp (le_trans (le_max_left _ _) hMaxZ2) with ⟨ha0, hb0⟩
          rcases abs_le.mp (le_trans (le_max_right _ _) hMaxZ2) with ⟨ha1, hb1⟩
          refine ⟨H_bot, List.mem_append_right _ (List.Mem.head _), ?_⟩
          intro q hq
          simp only [H_bot, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only; rw [hInnerMk]; linarith)
        · rcases le_total (|z 1|) (|z 0|) with h10 | h01
          · have hmax_eq0 : max (|z 0|) (|z 1|) = |z 0| := max_eq_left h10
            rw [hmax_eq0] at hZ2Max
            rcases le_total 0 (z 0) with hz0_nonneg | hz0_nonpos
            · rw [abs_of_nonneg hz0_nonneg] at h10 hZ2Max
              rcases abs_le.mp h10 with ⟨ha1, hb1⟩
              rcases abs_le.mp hZ2Max with ⟨ha2, hb2⟩
              refine ⟨H_east, List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)), ?_⟩
              intro q hq
              simp only [H_east, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only; rw [hInnerMk]; linarith)
            · rw [abs_of_nonpos hz0_nonpos] at h10 hZ2Max
              rcases abs_le.mp h10 with ⟨ha1, hb1⟩
              rcases abs_le.mp hZ2Max with ⟨ha2, hb2⟩
              refine ⟨H_west, List.mem_append_right _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), ?_⟩
              intro q hq
              simp only [H_west, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only; rw [hInnerMk]; linarith)
          · have hmax_eq1 : max (|z 0|) (|z 1|) = |z 1| := max_eq_right h01
            rw [hmax_eq1] at hZ2Max
            rcases le_total 0 (z 1) with hz1_nonneg | hz1_nonpos
            · rw [abs_of_nonneg hz1_nonneg] at h01 hZ2Max
              rcases abs_le.mp h01 with ⟨ha0, hb0⟩
              rcases abs_le.mp hZ2Max with ⟨ha2, hb2⟩
              refine ⟨H_north, List.mem_append_right _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), ?_⟩
              intro q hq
              simp only [H_north, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only; rw [hInnerMk]; linarith)
            · rw [abs_of_nonpos hz1_nonpos] at h01 hZ2Max
              rcases abs_le.mp h01 with ⟨ha0, hb0⟩
              rcases abs_le.mp hZ2Max with ⟨ha2, hb2⟩
              refine ⟨H_south, List.mem_append_right _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), ?_⟩
              intro q hq
              simp only [H_south, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (dsimp only; rw [hInnerMk]; linarith)
    · rintro ⟨H, hH, hzH⟩ i
      rcases List.mem_append.mp hH with hTopMem | hExtMem
      · rcases List.mem_map.mp hTopMem with ⟨c, _, rfl⟩
        obtain ⟨hz2_0, hz2_3, hz0_2, hz1_2⟩ := hTopBaseBounds hzH
        fin_cases i
        · change |z 0| ≤ 3; exact le_trans hz0_2 hz2_3
        · change |z 1| ≤ 3; exact le_trans hz1_2 hz2_3
        · change |z 2| ≤ 3; exact abs_le.mpr ⟨by linarith, hz2_3⟩
      · simp only [extCells, List.mem_cons, List.not_mem_nil, or_false] at hExtMem
        rcases hExtMem with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hUnpack6 hzH
          dsimp only at h0 h1 h2 h3 h4 h5
          rw [hInnerMk] at h0 h1 h2 h3 h4 h5
          fin_cases i
          · change |z 0| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 1| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 2| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hUnpack6 hzH
          dsimp only at h0 h1 h2 h3 h4 h5
          rw [hInnerMk] at h0 h1 h2 h3 h4 h5
          fin_cases i
          · change |z 0| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 1| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 2| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hUnpack6 hzH
          dsimp only at h0 h1 h2 h3 h4 h5
          rw [hInnerMk] at h0 h1 h2 h3 h4 h5
          fin_cases i
          · change |z 0| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 1| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 2| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hUnpack6 hzH
          dsimp only at h0 h1 h2 h3 h4 h5
          rw [hInnerMk] at h0 h1 h2 h3 h4 h5
          fin_cases i
          · change |z 0| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 1| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 2| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hUnpack6 hzH
          dsimp only at h0 h1 h2 h3 h4 h5
          rw [hInnerMk] at h0 h1 h2 h3 h4 h5
          fin_cases i
          · change |z 0| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 1| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · change |z 2| ≤ 3; exact abs_le.mpr ⟨by linarith, by linarith⟩

  
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext z; simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons hd tl ih =>
      have hEq : polyCellSet (hd :: tl) =
          {z : R3 | inner ℝ hd.1 z ≤ hd.2} ∩ polyCellSet tl := by
        ext z
        simp only [polyCellSet, List.mem_cons, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact ⟨fun h => ⟨h hd (Or.inl rfl), fun p hp => h p (Or.inr hp)⟩,
               fun ⟨h1, h2⟩ p hp => hp.elim (fun heq => heq ▸ h1) (h2 p)⟩
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  let cellUnion : List PolyCell3 → Set R3 :=
    fun L => {z : R3 | ∃ H ∈ L, z ∈ polyCellSet H}

  have hClosedUnion : ∀ L : List PolyCell3, IsClosed (cellUnion L) := by
    intro L
    induction L with
    | nil =>
      have hEq : cellUnion [] = ∅ := by ext z; simp [cellUnion]
      rw [hEq]
      exact isClosed_empty
    | cons H tl ih =>
      have hEq : cellUnion (H :: tl) = polyCellSet H ∪ cellUnion tl := by
        ext z
        simp only [cellUnion, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨H', hmem, hz⟩ => hmem.elim (fun heq => Or.inl (heq ▸ hz)) (fun htl => Or.inr ⟨H', htl, hz⟩),
               fun h => h.elim (fun hz => ⟨H, Or.inl rfl, hz⟩) (fun ⟨H', htl, hz⟩ => ⟨H', Or.inr htl, hz⟩)⟩
      rw [hEq]
      exact (hClosedCell H).union ih

  have hContUnion : ∀ L : List PolyCell3,
      (∀ H ∈ L, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_hat A (polyCellSet H)) →
      ContinuousOn Ψ_hat (cellUnion L) := by
    intro L hAffL
    induction L with
    | nil =>
      have hEq : cellUnion [] = ∅ := by ext z; simp [cellUnion]
      rw [hEq]
      exact continuousOn_empty Ψ_hat
    | cons H tl ih =>
      have hEq : cellUnion (H :: tl) = polyCellSet H ∪ cellUnion tl := by
        ext z
        simp only [cellUnion, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨H', hmem, hz⟩ => hmem.elim (fun heq => Or.inl (heq ▸ hz)) (fun htl => Or.inr ⟨H', htl, hz⟩),
               fun h => h.elim (fun hz => ⟨H, Or.inl rfl, hz⟩) (fun ⟨H', htl, hz⟩ => ⟨H', Or.inr htl, hz⟩)⟩
      rw [hEq]
      obtain ⟨A, hEqA⟩ := hAffL H (List.Mem.head _)
      have hContH : ContinuousOn Ψ_hat (polyCellSet H) :=
        A.continuous_of_finiteDimensional.continuousOn.congr hEqA
      have hContTl : ContinuousOn Ψ_hat (cellUnion tl) :=
        ih (fun H' hH' => hAffL H' (List.Mem.tail _ hH'))
      exact hContH.union_of_isClosed hContTl (hClosedCell H) (hClosedUnion tl)

  have hContHat : ContinuousOn Ψ_hat (closedCube3 3) := by
    have hCovEq : closedCube3 3 = cellUnion cells := hCover
    rw [hCovEq]
    exact hContUnion cells hCellAff

  
  have hPart : IsPolyCellPartition (closedCube3 3) cells :=
    ⟨hNonemptyCells, hDisjCells, hCover⟩
  have hPA_hat : IsPiecewiseAffineMapOn (closedCube3 3) Ψ_hat :=
    ⟨hContHat, cells, hPart, hCellAff⟩
  exact ⟨Ψ_hat, hPA_hat, hInjHat, hImgHat, fun z _ => hNormHat z, hRayHat, hLiftHat, hLowHat⟩


theorem punctured_cube_unfolding_and_top_cone : (∀ (k_pole : Fin 3) (σ_pole c₀ c₁ r_p : ℝ),
      (σ_pole = 1 ∨ σ_pole = -1) →
      0 < r_p →
      |c₀| + r_p < 1 →
      |c₁| + r_p < 1 →
      ∃ Υ Υ_inv : R3 → R3,
        IsPLHomeoOn (closedCube3 1) (closedCube3 3) Υ Υ_inv ∧
        (∀ x ∈ closedCube3 1, bdryCubeNorm (Υ x) = 3 * bdryCubeNorm x) ∧
        (∀ x ∈ plCubeBdry 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, Υ (r • x) = r • Υ x) ∧
        (∀ q ∈ plCubeBdry 1,
          q ∉ bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p ↔
            ∃ p ∈ closedSquare2 3, Υ q = bdryLiftTop3 p) ∧
        (∃ q_rim ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p \
            bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p,
          Υ q_rim = bdryLiftTop3 (-3, -3)) ∧
        (k_pole = 2 ∧ σ_pole = -1 ∧ c₀ = 0 ∧ c₁ = 0 ∧ r_p = 1 / 2 →
          ∀ x ∈ plCubeBdry 1,
            0 ≤ x 2 ↔ ∃ p ∈ closedSquare2 (3 / 2), Υ x = bdryLiftTop3 p) ∧
        (∀ L : List R3,
          bdryIsFaceSimpleLoop3D L →
          Disjoint (bdryLoopSet3D L) (bdryPoleSquare k_pole σ_pole c₀ c₁ r_p) →
          ∃ P_2D : List (ℝ × ℝ),
            IsSimplePoly2D P_2D ∧
            (∀ p ∈ P_2D, |p.1| < 3 ∧ |p.2| < 3) ∧
            Υ '' bdryLoopSet3D L = bdryLiftTop3 '' polyEdgeSet2D P_2D)) ∧
    (∀ (Ψ_2D : ℝ × ℝ → ℝ × ℝ) (goodCells : List BdryChartCell2D),
      ContinuousOn Ψ_2D (closedSquare2 3) →
      Set.BijOn Ψ_2D (closedSquare2 3) (closedSquare2 3) →
      (∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) → Ψ_2D p = p) →
      (∀ c ∈ goodCells,
        (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty ∧
        0 < bdryChartCellDet c ∧
        ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ_2D p = bdryChartCellEval c p) →
      (∀ i j : Fin goodCells.length, i ≠ j →
        Disjoint (interior (bdryChartHalfPlaneSet goodCells[i].halfPlanes))
          (interior (bdryChartHalfPlaneSet goodCells[j].halfPlanes))) →
      (⋃ c ∈ goodCells, bdryChartHalfPlaneSet c.halfPlanes) = closedSquare2 3 →
      ∃ Ψ_hat : R3 → R3,
        IsPiecewiseAffineMapOn (closedCube3 3) Ψ_hat ∧
        Set.InjOn Ψ_hat (closedCube3 3) ∧
        Ψ_hat '' closedCube3 3 = closedCube3 3 ∧
        (∀ z ∈ closedCube3 3, bdryCubeNorm (Ψ_hat z) = bdryCubeNorm z) ∧
        (∀ z ∈ plCubeBdry 3, ∀ r ∈ Set.Icc (0 : ℝ) 1, Ψ_hat (r • z) = r • Ψ_hat z) ∧
        (∀ p ∈ closedSquare2 3, Ψ_hat (bdryLiftTop3 p) = bdryLiftTop3 (Ψ_2D p)) ∧
        (∀ z ∈ plCubeBdry 3, z 2 < 3 → Ψ_hat z = z)) :=
by
  refine ⟨?_, top_pyramid_cone_pa_extension⟩
  intro k_pole σ_pole c₀ c₁ r_p hσ hr_p hc₀ hc₁

  have hCube_iff : ∀ (R : ℝ) (z : R3), z ∈ closedCube3 R ↔ bdryCubeNorm z ≤ R := by
    intro R z
    constructor
    · intro hz
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) h

  have hOpenCube_iff : ∀ (R : ℝ) (z : R3), z ∈ openCube3 R ↔ bdryCubeNorm z < R := by
    intro R z
    constructor
    · intro hz
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_max_right _ _) h

  have hBdryCube_iff : ∀ (R : ℝ) (z : R3), z ∈ plCubeBdry R ↔ bdryCubeNorm z = R := by
    intro R z
    rw [plCubeBdry, Set.mem_sdiff, hCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  have hProjLift : ∀ p : ℝ × ℝ, projXY (bdryLiftTop3 p) = p := by
    intro p
    ext <;> simp [projXY, bdryLiftTop3, BraidClosure.mkR3]

  have hLiftTop_inj : Function.Injective bdryLiftTop3 :=
    Function.LeftInverse.injective hProjLift

  let liftTopLin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun p => BraidClosure.mkR3 p.1 p.2 0
    map_add' := fun p q => by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    map_smul' := fun r p => by
      ext i
      fin_cases i <;> simp [BraidClosure.mkR3]
  }

  let liftTopAff : (ℝ × ℝ) →ᵃ[ℝ] R3 := {
    toFun := bdryLiftTop3
    linear := liftTopLin
    map_vadd' := fun p v => by
      ext i
      fin_cases i <;> simp [bdryLiftTop3, liftTopLin, BraidClosure.mkR3, vadd_eq_add]
  }

  obtain ⟨hGPA1, hGPA2, hGPA3, hGPA4, _⟩ := global_pa_lattice_and_mcshane_approx
  have hLat : pcut_GlobalPALatticeSpec := ⟨hGPA1, hGPA2, hGPA3, hGPA4⟩
  have hPAComp := piecewise_affine_and_global_pl_homeo_comp.1

  obtain ⟨Θ, Θ_inv, planes_Θ, hPL_Θ, hInv_Θ, hNorm_Θ, hHom_Θ,
      hPole_Θ, hOpenPole_Θ, hStd_Θ, hPlanes_Θ⟩ :=
    pole_square_recentering_pl_homeo hLat k_pole σ_pole c₀ c₁ r_p hσ hr_p hc₀ hc₁

  obtain ⟨Ω, Ω_inv, planes_Ω, hPL_Ω, hLeft_Ω, hRight_Ω, hNorm_Ω, hHom_Ω,
      hOpenPole_Ω, hPole_Ω, hRim_Ω, hHemi_Ω, hPlanes_Ω⟩ :=
    std_punctured_cube_unfolding_pl_homeo hLat

  let Υ : R3 → R3 := Ω ∘ Θ_inv
  let Υ_inv : R3 → R3 := Θ ∘ Ω_inv

  have hInj_Θinv : Set.InjOn Θ_inv (closedCube3 1) :=
    (Function.LeftInverse.injective (fun q => (hInv_Θ q).2)).injOn

  have hInj_Ωinv : Set.InjOn Ω_inv (closedCube3 3) :=
    (Function.LeftInverse.injective hRight_Ω).injOn

  have hInj_Ω : Set.InjOn Ω (closedCube3 1) :=
    (Function.LeftInverse.injective hLeft_Ω).injOn

  have hPA_Υ : IsPiecewiseAffineMapOn (closedCube3 1) Υ :=
    hPAComp (closedCube3 1) (closedCube3 1) Θ_inv Ω
      hPL_Θ.2.1 hInj_Θinv hPL_Θ.2.2.2.1 hPL_Ω.1

  have hPA_Υinv : IsPiecewiseAffineMapOn (closedCube3 3) Υ_inv :=
    hPAComp (closedCube3 3) (closedCube3 1) Ω_inv Θ
      hPL_Ω.2.1 hInj_Ωinv hPL_Ω.2.2.2.1 hPL_Θ.1

  have hMaps_Υ : Set.MapsTo Υ (closedCube3 1) (closedCube3 3) :=
    hPL_Ω.2.2.1.comp hPL_Θ.2.2.2.1

  have hMaps_Υinv : Set.MapsTo Υ_inv (closedCube3 3) (closedCube3 1) :=
    hPL_Θ.2.2.1.comp hPL_Ω.2.2.2.1

  have hPL_Υ : IsPLHomeoOn (closedCube3 1) (closedCube3 3) Υ Υ_inv :=
    ⟨hPA_Υ, hPA_Υinv, hMaps_Υ, hMaps_Υinv,
      fun x _ => by
        dsimp only [Υ, Υ_inv, Function.comp_apply]
        rw [hLeft_Ω, (hInv_Θ x).2],
      fun y _ => by
        dsimp only [Υ, Υ_inv, Function.comp_apply]
        rw [(hInv_Θ (Ω_inv y)).1, hRight_Ω]⟩

  refine ⟨Υ, Υ_inv, hPL_Υ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro x _
    dsimp only [Υ, Function.comp_apply]
    rw [hNorm_Ω (Θ_inv x), (hNorm_Θ x).2]
  · 
    intro x _ r hr
    dsimp only [Υ, Function.comp_apply]
    rw [(hHom_Θ x r hr.1).2, hHom_Ω (Θ_inv x) r hr.1]
  · 
    intro q hq
    have hΘq_bdry : Θ_inv q ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, (hNorm_Θ q).2]
      exact (hBdryCube_iff 1 q).mp hq
    dsimp only [Υ, Function.comp_apply]
    rw [not_congr (hOpenPole_Θ q hq), hOpenPole_Ω (Θ_inv q) hΘq_bdry]
  · 
    let x_rim : R3 := BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1)
    have hx_rim_coords : x_rim 0 = -1 / 2 ∧ x_rim 1 = -1 / 2 ∧ x_rim 2 = -1 := by
      simp [x_rim, BraidClosure.mkR3]
    have hx_rim_norm : bdryCubeNorm x_rim = 1 := by
      dsimp only [bdryCubeNorm]
      rw [hx_rim_coords.1, hx_rim_coords.2.1, hx_rim_coords.2.2]
      norm_num
    have hx_rim_bdry : x_rim ∈ plCubeBdry 1 :=
      (hBdryCube_iff 1 x_rim).mpr hx_rim_norm
    have hx_rim_proj : bdryFaceProj 2 x_rim = (-1 / 2, -1 / 2) := by
      simp [bdryFaceProj, hx_rim_coords.1, hx_rim_coords.2.1]
    have hx_rim_pole : x_rim ∈ bdryPoleSquare 2 (-1) 0 0 (1 / 2) := by
      refine ⟨hx_rim_bdry, hx_rim_coords.2.2, ?_, ?_⟩ <;>
        (rw [hx_rim_proj]; norm_num)
    have hx_rim_not_open : x_rim ∉ bdryOpenPoleSquare 2 (-1) 0 0 (1 / 2) := by
      intro h_open
      have h1 := h_open.2.2.1
      rw [hx_rim_proj] at h1
      norm_num at h1
    let q_rim : R3 := Θ x_rim
    have hq_rim_bdry : q_rim ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff]
      dsimp only [q_rim]
      rw [(hNorm_Θ x_rim).1]
      exact hx_rim_norm
    have hΘinv_qrim : Θ_inv q_rim = x_rim := (hInv_Θ x_rim).1
    refine ⟨q_rim, ⟨?_, ?_⟩, ?_⟩
    · rw [hPole_Θ q_rim hq_rim_bdry, hΘinv_qrim]
      exact hx_rim_pole
    · rw [hOpenPole_Θ q_rim hq_rim_bdry, hΘinv_qrim]
      exact hx_rim_not_open
    · dsimp only [Υ, Function.comp_apply]
      rw [hΘinv_qrim, hRim_Ω]
  · 
    intro hStd x hx
    dsimp only [Υ, Function.comp_apply]
    rw [(hStd_Θ hStd x).2]
    exact hHemi_Ω x hx
  · 
    intro L hLoop hDisj
    rcases hLoop with ⟨hLenL, hNeL, hAdjL, hDisjSegL, hFaceL⟩
    have hSegSimpL : SegmentSimple L := ⟨hLenL, hNeL, hAdjL, hDisjSegL⟩
    have hLoopInBdry : bdryLoopSet3D L ⊆ plCubeBdry 1 := by
      intro q hq
      obtain ⟨i, hqi⟩ := Set.mem_iUnion.mp hq
      obtain ⟨k, σ, hσ_i, hFace_i⟩ := hFaceL i
      obtain ⟨hq_cube, hqk⟩ := hFace_i q hqi
      refine ⟨hq_cube, fun hq_open => ?_⟩
      have hlt : |q k| < 1 := hq_open k
      rcases hσ_i with rfl | rfl <;> (rw [hqk] at hlt; norm_num at hlt)
    have hLoopInCube : bdryLoopSet3D L ⊆ closedCube3 1 :=
      fun q hq => (hLoopInBdry hq).1

    obtain ⟨hPolyEqL, hSimpIffL, _⟩ := pl_curve_iff_segment_simple L hLenL
    have hImgL_eq : plPolyImage L = bdryLoopSet3D L := hPolyEqL
    have hSimpL : IsSimplePoly L := hSimpIffL.mpr hSegSimpL
    have hPolyInCubeL : plPolyImage L ⊆ closedCube3 1 := by
      rwa [hImgL_eq]

    let L₁ : List R3 := (subdivPoly planes_Θ L).map Θ_inv
    obtain ⟨hSimpL₁, hImgL₁⟩ :=
      subdivPoly_image_and_simple 1 Θ_inv hInj_Θinv planes_Θ hPlanes_Θ L hSimpL hPolyInCubeL
    have hPolyInCubeL₁ : plPolyImage L₁ ⊆ closedCube3 1 := by
      dsimp only [L₁]
      rw [hImgL₁, hImgL_eq]
      rintro _ ⟨q, hq, rfl⟩
      exact hPL_Θ.2.2.2.1 (hLoopInCube hq)

    let L₂ : List R3 := (subdivPoly planes_Ω L₁).map Ω
    obtain ⟨hSimpL₂, hImgL₂⟩ :=
      subdivPoly_image_and_simple 1 Ω hInj_Ω planes_Ω hPlanes_Ω L₁ hSimpL₁ hPolyInCubeL₁

    obtain ⟨hPolyEqL₂, hSimpIffL₂, _⟩ := pl_curve_iff_segment_simple L₂ hSimpL₂.1
    have hSegSimpL₂ : SegmentSimple L₂ := hSimpIffL₂.mp hSimpL₂
    have hEdgeL₂ : plEdgeUnion L₂ = Υ '' bdryLoopSet3D L := by
      rw [← hPolyEqL₂]
      dsimp only [L₂, L₁, Υ]
      rw [hImgL₂, hImgL₁, hImgL_eq, ← Set.image_comp]

    have hEdgeTopL₂ : ∀ w ∈ plEdgeUnion L₂,
        |(projXY w).1| < 3 ∧ |(projXY w).2| < 3 ∧ bdryLiftTop3 (projXY w) = w := by
      intro w hw
      rw [hEdgeL₂] at hw
      rcases hw with ⟨q, hqL, rfl⟩
      have hq_bdry : q ∈ plCubeBdry 1 := hLoopInBdry hqL
      have hq_not_pole : q ∉ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p :=
        Set.disjoint_left.mp hDisj hqL
      have hΘq_bdry : Θ_inv q ∈ plCubeBdry 1 := by
        rw [hBdryCube_iff, (hNorm_Θ q).2]
        exact (hBdryCube_iff 1 q).mp hq_bdry
      have hΘq_not_pole : Θ_inv q ∉ bdryPoleSquare 2 (-1) 0 0 (1 / 2) :=
        fun h => hq_not_pole ((hPole_Θ q hq_bdry).mpr h)
      obtain ⟨p, hp1, hp2, hp_eq⟩ := (hPole_Ω (Θ_inv q) hΘq_bdry).mp hΘq_not_pole
      dsimp only [Υ, Function.comp_apply]
      rw [hp_eq, hProjLift p]
      exact ⟨hp1, hp2, rfl⟩

    have hVertInEdgeL₂ : ∀ (k : ℕ) (hk : k < L₂.length), L₂[k]'hk ∈ plEdgeUnion L₂ := by
      intro k hk
      dsimp only [plEdgeUnion]
      rw [Set.mem_iUnion]
      exact ⟨⟨k, hk⟩, left_mem_segment ℝ _ _⟩

    let P_2D : List (ℝ × ℝ) := L₂.map projXY
    have hLenP : P_2D.length = L₂.length := List.length_map projXY
    have hModEq : ∀ m : ℕ, m % P_2D.length = m % L₂.length :=
      fun m => congrArg (fun n => m % n) hLenP

    have hLiftIdx : ∀ {mP mL : ℕ} (hmP : mP < P_2D.length) (hmL : mL < L₂.length),
        mP = mL → bdryLiftTop3 (P_2D[mP]'hmP) = L₂[mL]'hmL := by
      intro mP mL hmP hmL hEq
      subst hEq
      dsimp only [P_2D]
      rw [List.getElem_map]
      exact (hEdgeTopL₂ (L₂[mP]'hmL) (hVertInEdgeL₂ mP hmL)).2.2

    have hSegImg : ∀ {aP bP aL bL : ℕ}
        (haP : aP < P_2D.length) (hbP : bP < P_2D.length)
        (haL : aL < L₂.length) (hbL : bL < L₂.length),
        aP = aL → bP = bL →
        bdryLiftTop3 '' segment ℝ (P_2D[aP]'haP) (P_2D[bP]'hbP) =
          segment ℝ (L₂[aL]'haL) (L₂[bL]'hbL) := by
      intro aP bP aL bL haP hbP haL hbL haEq hbEq
      change ⇑liftTopAff '' segment ℝ (P_2D[aP]'haP) (P_2D[bP]'hbP) = _
      rw [image_segment ℝ liftTopAff]
      change segment ℝ (bdryLiftTop3 (P_2D[aP]'haP)) (bdryLiftTop3 (P_2D[bP]'hbP)) = _
      rw [hLiftIdx haP haL haEq, hLiftIdx hbP hbL hbEq]

    refine ⟨P_2D, ?_, ?_, ?_⟩
    · 
      rcases hSegSimpL₂ with ⟨hLenL₂, hNeL₂, hAdjL₂, hDisjL₂⟩
      refine ⟨by rw [hLenP]; exact hLenL₂, ?_, ?_, ?_⟩
      · intro i
        have hiL : i.val < L₂.length := hLenP ▸ i.isLt
        intro hEq2D
        apply hNeL₂ ⟨i.val, hiL⟩
        have h3D := congrArg bdryLiftTop3 hEq2D
        rwa [hLiftIdx i.isLt hiL rfl,
          hLiftIdx (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)) (hModEq (i.val + 1))] at h3D
      · intro i p ⟨hp₁, hp₂⟩
        have hiL : i.val < L₂.length := hLenP ▸ i.isLt
        have hw₁ : bdryLiftTop3 p ∈
            segment ℝ (L₂[i.val]'hiL)
              (L₂[(i.val + 1) % L₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiL))) := by
          rw [← hSegImg i.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            hiL (Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)) rfl (hModEq (i.val + 1))]
          exact Set.mem_image_of_mem bdryLiftTop3 hp₁
        have hw₂ : bdryLiftTop3 p ∈
            segment ℝ (L₂[(i.val + 1) % L₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)))
              (L₂[(i.val + 2) % L₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiL))) := by
          rw [← hSegImg (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hiL))
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hiL))
            (hModEq (i.val + 1)) (hModEq (i.val + 2))]
          exact Set.mem_image_of_mem bdryLiftTop3 hp₂
        have hw_eq : bdryLiftTop3 p =
            L₂[(i.val + 1) % L₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)) :=
          hAdjL₂ ⟨i.val, hiL⟩ ⟨hw₁, hw₂⟩
        rw [← hLiftIdx (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)) (hModEq (i.val + 1))] at hw_eq
        exact hLiftTop_inj hw_eq
      · intro i j hij hij1 hji1
        have hiL : i.val < L₂.length := hLenP ▸ i.isLt
        have hjL : j.val < L₂.length := hLenP ▸ j.isLt
        have hij1' : (i.val + 1) % L₂.length ≠ j.val := hModEq (i.val + 1) ▸ hij1
        have hji1' : (j.val + 1) % L₂.length ≠ i.val := hModEq (j.val + 1) ▸ hji1
        rw [Set.disjoint_left]
        intro p hp_i hp_j
        have hw_i : bdryLiftTop3 p ∈
            segment ℝ (L₂[i.val]'hiL)
              (L₂[(i.val + 1) % L₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hiL))) := by
          rw [← hSegImg i.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
            hiL (Nat.mod_lt _ (Nat.zero_lt_of_lt hiL)) rfl (hModEq (i.val + 1))]
          exact Set.mem_image_of_mem bdryLiftTop3 hp_i
        have hw_j : bdryLiftTop3 p ∈
            segment ℝ (L₂[j.val]'hjL)
              (L₂[(j.val + 1) % L₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjL))) := by
          rw [← hSegImg j.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
            hjL (Nat.mod_lt _ (Nat.zero_lt_of_lt hjL)) rfl (hModEq (j.val + 1))]
          exact Set.mem_image_of_mem bdryLiftTop3 hp_j
        exact Set.disjoint_left.mp
          (hDisjL₂ ⟨i.val, hiL⟩ ⟨j.val, hjL⟩ hij hij1' hji1')
          hw_i hw_j
    · 
      intro p hp
      rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
      rcases List.mem_iff_getElem.mp hw with ⟨k, hk, rfl⟩
      have hTop := hEdgeTopL₂ (L₂[k]'hk) (hVertInEdgeL₂ k hk)
      exact ⟨hTop.1, hTop.2.1⟩
    · 
      rw [← hEdgeL₂]
      dsimp only [plEdgeUnion, polyEdgeSet2D]
      rw [Set.image_iUnion]
      ext w
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨iL, hw⟩
        let iP : Fin P_2D.length := ⟨iL.val, hLenP.symm ▸ iL.isLt⟩
        refine ⟨iP, ?_⟩
        rwa [hSegImg iP.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt))
          iL.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt iL.isLt)) rfl (hModEq (iL.val + 1))]
      · rintro ⟨iP, hw⟩
        let iL : Fin L₂.length := ⟨iP.val, hLenP ▸ iP.isLt⟩
        refine ⟨iL, ?_⟩
        rwa [← hSegImg iP.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt iP.isLt))
          iL.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt iL.isLt)) rfl (hModEq (iP.val + 1))]


theorem tri_surf_swap23_reverses_bdry_cycles : ∀ (K : List AnnTri3) (C₀ C₁ : List R3),
      K ≠ [] →
      IsOrientedTriSurf2 K →
      (∀ u ∈ annSurfVerts K, ∀ w ∈ annSurfVerts K,
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K ∨ (y, x) ∈ annDirEdges K) u w) →
      IsBdryCycleDecomposition K C₀ C₁ →
      let K' := K.map (fun t => (t.1, t.2.2, t.2.1))
      K' ≠ [] ∧
      IsOrientedTriSurf2 K' ∧
      annSurfCarrier K' = annSurfCarrier K ∧
      annBdryCarrier K' = annBdryCarrier K ∧
      annNegTwoChi K' = annNegTwoChi K ∧
      (∀ u ∈ annSurfVerts K', ∀ w ∈ annSurfVerts K',
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ annDirEdges K' ∨ (y, x) ∈ annDirEdges K') u w) ∧
      IsBdryCycleDecomposition K' C₀.reverse C₁.reverse :=
by
  intro K C₀ C₁ hK_ne hSurf hSkel hDecomp
  let swap23 : AnnTri3 → AnnTri3 := fun t => (t.1, t.2.2, t.2.1)
  change (let K' := K.map swap23
    K' ≠ [] ∧
    IsOrientedTriSurf2 K' ∧
    annSurfCarrier K' = annSurfCarrier K ∧
    annBdryCarrier K' = annBdryCarrier K ∧
    annNegTwoChi K' = annNegTwoChi K ∧
    (∀ u ∈ annSurfVerts K', ∀ w ∈ annSurfVerts K',
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ annDirEdges K' ∨ (y, x) ∈ annDirEdges K') u w) ∧
    IsBdryCycleDecomposition K' C₀.reverse C₁.reverse)
  intro K'
  rcases hSurf with ⟨hNodup_K, hNodup_dir, hNC_K, hInter_K, hFans_K⟩
  have hInv : Function.Involutive swap23 := by
    rintro ⟨a, b, c⟩
    rfl
  have hInj : Function.Injective swap23 := hInv.injective
  have hK'_ne : K' ≠ [] := mt List.map_eq_nil_iff.mp hK_ne
  have hNodup_K' : K'.Nodup := hNodup_K.map hInj
  have h_vset : ∀ t : AnnTri3,
      ({(swap23 t).1, (swap23 t).2.1, (swap23 t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} :=
    fun t => congr_arg (insert t.1) (Set.pair_comm t.2.2 t.2.1)
  have h_tri : ∀ t : AnnTri3, annTriSet (swap23 t) = annTriSet t :=
    fun t => congr_arg (convexHull ℝ) (h_vset t)
  have hCar_K' : annSurfCarrier K' = annSurfCarrier K := by
    ext y
    simp only [annSurfCarrier, Set.mem_ofPred_eq, K', List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
      exact ⟨t, ht, (h_tri t) ▸ hy⟩
    · rintro ⟨t, ht, hy⟩
      exact ⟨swap23 t, ⟨t, ht, rfl⟩, (h_tri t).symm ▸ hy⟩
  have hNC_K' : ∀ t' ∈ K', ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    rw [h_vset t]
    exact hNC_K t ht
  have hInter_K' : ∀ t₁' ∈ K', ∀ t₂' ∈ K',
      annTriSet t₁' ∩ annTriSet t₂' =
        convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩ ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
    intro t₁' ht₁' t₂' ht₂'
    rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
    rw [h_tri t₁, h_tri t₂, h_vset t₁, h_vset t₂]
    exact hInter_K t₁ ht₁ t₂ ht₂
  have hNe23 : ∀ t ∈ K, t.2.1 ≠ t.2.2 := by
    intro t ht heq
    apply hNC_K t ht
    refine (collinear_pair ℝ t.1 t.2.1).subset ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← heq] at hz ⊢
    tauto
  have hMem_verts : ∀ v : R3, v ∈ annSurfVerts K' ↔ v ∈ annSurfVerts K := by
    intro v
    change v ∈ @List.dedup R3 (Classical.decEq R3)
        ((K.map swap23).flatMap fun t => [t.1, t.2.1, t.2.2]) ↔
      v ∈ @List.dedup R3 (Classical.decEq R3)
        (K.flatMap fun t => [t.1, t.2.1, t.2.2])
    rw [@List.mem_dedup R3 (Classical.decEq R3),
        @List.mem_dedup R3 (Classical.decEq R3),
        List.flatMap_map, List.mem_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hv⟩
      refine ⟨t, ht, ?_⟩
      simp only [swap23, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto
    · rintro ⟨t, ht, hv⟩
      refine ⟨t, ht, ?_⟩
      simp only [swap23, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto
  have hPerm_verts : (annSurfVerts K').Perm (annSurfVerts K) :=
    (List.perm_ext_iff_of_nodup
      (@List.nodup_dedup R3 (Classical.decEq R3) _)
      (@List.nodup_dedup R3 (Classical.decEq R3) _)).mpr hMem_verts
  have hPerm_dir : (annDirEdges K').Perm ((annDirEdges K).map Prod.swap) := by
    change ((K.map swap23).flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]).Perm
      ((K.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]).map Prod.swap)
    rw [List.flatMap_map, List.map_flatMap]
    refine List.Perm.flatMap_left K ?_
    intro t _
    exact List.reverse_perm [(t.2.1, t.1), (t.2.2, t.2.1), (t.1, t.2.2)]
  have hMem_dir : ∀ x y : R3, (x, y) ∈ annDirEdges K' ↔ (y, x) ∈ annDirEdges K := by
    intro x y
    rw [hPerm_dir.mem_iff, List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact hab
    · intro hyx
      exact ⟨(y, x), hyx, rfl⟩
  have hNodup_dir' : (annDirEdges K').Nodup :=
    hPerm_dir.nodup_iff.mpr (hNodup_dir.map Prod.swap_injective)
  have hSkel_K' : ∀ u ∈ annSurfVerts K', ∀ w ∈ annSurfVerts K',
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ annDirEdges K' ∨ (y, x) ∈ annDirEdges K') u w := by
    intro u hu w hw
    have hWalk := hSkel u ((hMem_verts u).mp hu) w ((hMem_verts w).mp hw)
    clear hu hw
    induction hWalk with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      rcases hstep with hxy | hyx
      · exact Or.inr ((hMem_dir _ _).mpr hxy)
      · exact Or.inl ((hMem_dir _ _).mpr hyx)
  have hPerm_bdry : (annBdryEdges K').Perm ((annBdryEdges K).map Prod.swap) := by
    let p' : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges K') (Classical.propDecidable _)
    let p : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)
    have h1 : ((annDirEdges K').filter p').Perm (((annDirEdges K).map Prod.swap).filter p') :=
      hPerm_dir.filter p'
    rw [List.filter_map] at h1
    have hcongr : (annDirEdges K).filter (p' ∘ Prod.swap) = (annDirEdges K).filter p := by
      refine List.filter_congr ?_
      rintro ⟨a, b⟩ _
      dsimp only [Function.comp_apply, Prod.swap_prod_mk, p', p]
      rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _)]
      exact not_congr (hMem_dir a b)
    rw [hcongr] at h1
    exact h1
  have hBdryCar_K' : annBdryCarrier K' = annBdryCarrier K := by
    ext y
    simp only [annBdryCarrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e', he', hy⟩
      rcases List.mem_map.mp (hPerm_bdry.mem_iff.mp he') with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only [Prod.swap_prod_mk] at hy
      rw [segment_symm ℝ b a] at hy
      exact ⟨(a, b), hab, hy⟩
    · rintro ⟨⟨a, b⟩, hab, hy⟩
      refine ⟨(b, a), hPerm_bdry.mem_iff.mpr (List.mem_map.mpr ⟨(a, b), hab, rfl⟩), ?_⟩
      dsimp only
      rwa [segment_symm ℝ b a]
  have hChi_K' : annNegTwoChi K' = annNegTwoChi K := by
    dsimp only [annNegTwoChi, K']
    rw [List.length_map, hPerm_bdry.length_eq, List.length_map, hPerm_verts.length_eq]
  let linDirEdges : List R3 → List (R3 × R3) := fun L =>
    (List.finRange (L.length - 1)).map fun i =>
      (L[i.val]'(by omega), L[i.val + 1]'(by omega))
  have hLinRev : ∀ L : List R3,
      linDirEdges L.reverse = ((linDirEdges L).map Prod.swap).reverse := by
    intro L
    refine List.ext_getElem ?_ ?_
    · simp only [linDirEdges, List.length_reverse, List.length_map, List.length_finRange]
    · intro k h₁ h₂
      dsimp only [linDirEdges] at h₁ h₂ ⊢
      have hk : k < L.length - 1 := by
        simpa only [List.length_map, List.length_finRange, List.length_reverse] using h₁
      simp only [List.getElem_reverse, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange, Fin.val_cast, Prod.swap_prod_mk]
      refine Prod.ext ?_ ?_ <;> (dsimp only; congr 1; omega)
  have hLinPerm : ∀ L : List R3,
      (linDirEdges L.reverse).Perm ((linDirEdges L).map Prod.swap) := by
    intro L
    rw [hLinRev L]
    exact List.reverse_perm _
  have hCycSplit : ∀ (L : List R3) (hPos : 0 < L.length),
      cycleDirEdges L =
        linDirEdges L ++ [(L[L.length - 1]'(by omega), L[0]'hPos)] := by
    intro L hPos
    refine List.ext_getElem ?_ ?_
    · simp only [cycleDirEdges, linDirEdges, List.length_append, List.length_map,
        List.length_finRange, List.length_singleton]
      omega
    · intro k h₁ h₂
      dsimp only [cycleDirEdges, linDirEdges] at h₁ h₂ ⊢
      have hk_lt : k < L.length := by
        simpa only [List.length_map, List.length_finRange] using h₁
      have hlen_lin :
          ((List.finRange (L.length - 1)).map fun i =>
            (L[i.val]'(by omega), L[i.val + 1]'(by omega))).length = L.length - 1 := by
        simp only [List.length_map, List.length_finRange]
      by_cases hk : k < L.length - 1
      · rw [List.getElem_append_left (by rw [hlen_lin]; exact hk)]
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        refine Prod.ext rfl ?_
        dsimp only
        congr 1
        exact Nat.mod_eq_of_lt (by omega)
      · rw [List.getElem_append_right (by rw [hlen_lin]; omega)]
        simp only [hlen_lin, List.getElem_map, List.getElem_finRange, Fin.val_cast,
          show k - (L.length - 1) = 0 by omega, List.getElem_cons_zero]
        refine Prod.ext ?_ ?_
        · dsimp only
          congr 1
          omega
        · dsimp only
          congr 1
          rw [show k + 1 = L.length by omega, Nat.mod_self]
  have hCycPerm : ∀ L : List R3,
      (cycleDirEdges L.reverse).Perm ((cycleDirEdges L).map Prod.swap) := by
    intro L
    by_cases hNil : L = []
    · subst hNil
      simp [cycleDirEdges]
    · have hPos : 0 < L.length := List.length_pos_of_ne_nil hNil
      have hPosRev : 0 < L.reverse.length := by
        simpa only [List.length_reverse] using hPos
      rw [hCycSplit L.reverse hPosRev, hCycSplit L hPos, List.map_append]
      have hWrap :
          [(L.reverse[L.reverse.length - 1]'(by omega), L.reverse[0]'hPosRev)] =
            ([(L[L.length - 1]'(by omega), L[0]'hPos)] : List (R3 × R3)).map Prod.swap := by
        simp only [List.getElem_reverse, List.length_reverse, List.map_cons, List.map_nil,
          Prod.swap_prod_mk, Nat.sub_zero]
        congr 2
        congr 1
        omega
      rw [hWrap]
      exact (hLinPerm L).append_right _
  have hArrows : ∀ v : R3, annLinkArrows K' v = (annLinkArrows K v).map Prod.swap := by
    intro v
    dsimp only [annLinkArrows, K']
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr ?_
    intro t ht
    have h23 : t.2.1 ≠ t.2.2 := hNe23 t ht
    dsimp only [Function.comp_apply, swap23]
    by_cases h1 : v = t.1
    · rw [@decide_eq_true (v = t.1) (Classical.propDecidable _) h1]
      rfl
    · rw [@decide_eq_false (v = t.1) (Classical.propDecidable _) h1]
      by_cases h2 : v = t.2.1
      · have h3 : v ≠ t.2.2 := fun heq => h23 (h2.symm.trans heq)
        rw [@decide_eq_false (v = t.2.2) (Classical.propDecidable _) h3,
            @decide_eq_true (v = t.2.1) (Classical.propDecidable _) h2]
        rfl
      · rw [@decide_eq_false (v = t.2.1) (Classical.propDecidable _) h2]
        by_cases h3 : v = t.2.2
        · rw [@decide_eq_true (v = t.2.2) (Classical.propDecidable _) h3]
          rfl
        · rw [@decide_eq_false (v = t.2.2) (Classical.propDecidable _) h3]
          rfl
  have hFans_K' : ∀ v ∈ annSurfVerts K', IsValidVertexFan (annLinkArrows K' v) v := by
    intro v hv
    obtain ⟨us, hNodup_us, hv_not_us, hFan⟩ := hFans_K v ((hMem_verts v).mp hv)
    refine ⟨us.reverse, List.nodup_reverse.mpr hNodup_us,
      fun hm => hv_not_us (List.mem_reverse.mp hm), ?_⟩
    rw [hArrows v]
    rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
    · left
      refine ⟨by simpa only [List.length_reverse] using h3, ?_⟩
      exact (hPerm.map Prod.swap).trans (hCycPerm us).symm
    · right
      refine ⟨by simpa only [List.length_reverse] using h2, ?_⟩
      exact (hPerm.map Prod.swap).trans (hLinPerm us).symm
  have hSurf_K' : IsOrientedTriSurf2 K' :=
    ⟨hNodup_K', hNodup_dir', hNC_K', hInter_K', hFans_K'⟩
  rcases hDecomp with ⟨h3_0, h3_1, hNodup_0, hNodup_1, hDisj_01, hPerm_01⟩
  have hDecomp_K' : IsBdryCycleDecomposition K' C₀.reverse C₁.reverse := by
    refine ⟨by simpa only [List.length_reverse] using h3_0,
      by simpa only [List.length_reverse] using h3_1,
      List.nodup_reverse.mpr hNodup_0,
      List.nodup_reverse.mpr hNodup_1,
      fun x hx0 hx1 => hDisj_01 x (List.mem_reverse.mp hx0) (List.mem_reverse.mp hx1),
      ?_⟩
    have h1 := hPerm_bdry.trans (hPerm_01.map Prod.swap)
    rw [List.map_append] at h1
    exact h1.trans (List.Perm.append (hCycPerm C₀).symm (hCycPerm C₁).symm)
  exact ⟨hK'_ne, hSurf_K', hCar_K', hBdryCar_K', hChi_K', hSkel_K', hDecomp_K'⟩


theorem inj_affine_map_preserves_tri_surf_and_chi : (∀ (p₀ p₁ p₂ : R3) (A : R3 →ᵃ[ℝ] R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      Set.InjOn A (convexHull ℝ ({p₀, p₁, p₂} : Set R3)) →
      ¬ Collinear ℝ ({A p₀, A p₁, A p₂} : Set R3)) ∧
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) :=
by
  have hCombo3 : ∀ (p₀ p₁ p₂ : R3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ → a₀ + a₁ + a₂ = 1 →
      a₀ • p₀ + a₁ • p₁ + a₂ • p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
    intro p₀ p₁ p₂ a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum
    let s : Set R3 := {p₀, p₁, p₂}
    have hConv : Convex ℝ (convexHull ℝ s) := convex_convexHull ℝ s
    have hp₀ : p₀ ∈ convexHull ℝ s := subset_convexHull ℝ s (by simp [s])
    have hp₁ : p₁ ∈ convexHull ℝ s := subset_convexHull ℝ s (by simp [s])
    have hp₂ : p₂ ∈ convexHull ℝ s := subset_convexHull ℝ s (by simp [s])
    let s₁₂ : ℝ := a₁ + a₂
    have hs₁₂_pos : 0 < s₁₂ := by dsimp only [s₁₂]; linarith
    have hs₁₂_ne : s₁₂ ≠ 0 := ne_of_gt hs₁₂_pos
    let q₁₂ : R3 := (a₁ / s₁₂) • p₁ + (a₂ / s₁₂) • p₂
    have hq₁₂ : q₁₂ ∈ convexHull ℝ s := by
      refine hConv hp₁ hp₂ (div_nonneg (le_of_lt ha₁) (le_of_lt hs₁₂_pos))
        (div_nonneg (le_of_lt ha₂) (le_of_lt hs₁₂_pos)) ?_
      rw [← add_div]
      exact div_self hs₁₂_ne
    have hmem : a₀ • p₀ + s₁₂ • q₁₂ ∈ convexHull ℝ s :=
      hConv hp₀ hq₁₂ (le_of_lt ha₀) (le_of_lt hs₁₂_pos) (by dsimp only [s₁₂]; linarith)
    have hEq : a₀ • p₀ + s₁₂ • q₁₂ = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
      dsimp only [q₁₂]
      rw [smul_add, smul_smul, smul_smul,
        mul_comm s₁₂ (a₁ / s₁₂), div_mul_cancel₀ a₁ hs₁₂_ne,
        mul_comm s₁₂ (a₂ / s₁₂), div_mul_cancel₀ a₂ hs₁₂_ne, ← add_assoc]
    rwa [hEq] at hmem

  have hAffNonColl : ∀ (p₀ p₁ p₂ : R3) (A : R3 →ᵃ[ℝ] R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      Set.InjOn A (convexHull ℝ ({p₀, p₁, p₂} : Set R3)) →
      ¬ Collinear ℝ ({A p₀, A p₁, A p₂} : Set R3) := by
    intro p₀ p₁ p₂ A hNonColl hInjA hColA
    have hAp₀_mem : A p₀ ∈ ({A p₀, A p₁, A p₂} : Set R3) := by simp
    obtain ⟨w, hw⟩ := (collinear_iff_of_mem hAp₀_mem).mp hColA
    obtain ⟨r₁, hr₁⟩ := hw (A p₁) (by simp)
    obtain ⟨r₂, hr₂⟩ := hw (A p₂) (by simp)
    rw [vadd_eq_add] at hr₁ hr₂
    let M : ℝ := |r₁| + |r₂| + 1
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [abs_nonneg r₁, abs_nonneg r₂]
    have h3M_pos : 0 < 3 * M := by linarith
    have h3M_ne : 3 * M ≠ 0 := ne_of_gt h3M_pos
    let ε : ℝ := 1 / (3 * M)
    have hε_pos : 0 < ε := div_pos one_pos h3M_pos
    have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
    have hε3M : ε * (3 * M) = 1 := div_mul_cancel₀ 1 h3M_ne
    have hεM : ε * M = 1 / 3 := by linarith
    let a₀ : ℝ := 1 / 3 + ε * (r₁ - r₂)
    let a₁ : ℝ := 1 / 3 + ε * r₂
    let a₂ : ℝ := 1 / 3 - ε * r₁
    have hr₁₂_gt : -M < r₁ - r₂ := by
      dsimp only [M]
      linarith [neg_abs_le r₁, le_abs_self r₂]
    have hr₂_gt : -M < r₂ := by
      dsimp only [M]
      linarith [abs_nonneg r₁, neg_abs_le r₂]
    have hr₁_lt : r₁ < M := by
      dsimp only [M]
      linarith [le_abs_self r₁, abs_nonneg r₂]
    have ha₀ : 0 < a₀ := by
      have hmul : ε * (-M) < ε * (r₁ - r₂) := mul_lt_mul_of_pos_left hr₁₂_gt hε_pos
      dsimp only [a₀]
      linarith
    have ha₁ : 0 < a₁ := by
      have hmul : ε * (-M) < ε * r₂ := mul_lt_mul_of_pos_left hr₂_gt hε_pos
      dsimp only [a₁]
      linarith
    have ha₂ : 0 < a₂ := by
      have hmul : ε * r₁ < ε * M := mul_lt_mul_of_pos_left hr₁_lt hε_pos
      dsimp only [a₂]
      linarith
    have ha_sum : a₀ + a₁ + a₂ = 1 := by
      dsimp only [a₀, a₁, a₂]
      ring
    let c : R3 := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
    let c' : R3 := a₀ • p₀ + a₁ • p₁ + a₂ • p₂
    have hc : c ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
      hCombo3 p₀ p₁ p₂ (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hc' : c' ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
      hCombo3 p₀ p₁ p₂ a₀ a₁ a₂ ha₀ ha₁ ha₂ ha_sum
    have hdiff_c : c' - c = (ε * r₂) • (p₁ - p₀) - (ε * r₁) • (p₂ - p₀) := by
      ext i
      simp only [c, c', a₀, a₁, a₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hLinSub : ∀ x y : R3, A.linear (x - y) = A x - A y := by
      intro x y
      simpa only [vsub_eq_sub] using A.linear_apply_vsub x y
    have hLin₁ : A.linear (p₁ - p₀) = r₁ • w := by
      rw [hLinSub, hr₁, add_sub_cancel_right]
    have hLin₂ : A.linear (p₂ - p₀) = r₂ • w := by
      rw [hLinSub, hr₂, add_sub_cancel_right]
    have hAc_sub : A c' - A c = 0 := by
      rw [← hLinSub, hdiff_c, map_sub, map_smul, map_smul, hLin₁, hLin₂,
        smul_smul, smul_smul, ← sub_smul]
      have hzero : (ε * r₂) * r₁ - (ε * r₁) * r₂ = 0 := by ring
      rw [hzero, zero_smul]
    have hAc_eq : A c' = A c := sub_eq_zero.mp hAc_sub
    have hc_eq : c' = c := hInjA hc' hc hAc_eq
    have hcomb_eq : (ε * r₂) • (p₁ - p₀) = (ε * r₁) • (p₂ - p₀) := by
      apply sub_eq_zero.mp
      rw [← hdiff_c, hc_eq, sub_self]
    have hr_rel : r₂ • (p₁ - p₀) = r₁ • (p₂ - p₀) := by
      have hsc := congrArg (fun z : R3 => ε⁻¹ • z) hcomb_eq
      rwa [smul_smul, smul_smul, inv_mul_cancel_left₀ hε_ne, inv_mul_cancel_left₀ hε_ne] at hsc
    by_cases hr₁0 : r₁ = 0
    · have hAp₁₀ : A p₁ = A p₀ := by
        rw [hr₁, hr₁0, zero_smul, zero_add]
      have hp₁_mem : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hp₀_mem : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (by simp)
      have hp₁₀ : p₁ = p₀ := hInjA hp₁_mem hp₀_mem hAp₁₀
      have hSetEq : ({p₀, p₁, p₂} : Set R3) = ({p₀, p₂} : Set R3) := by
        ext z
        simp [hp₁₀]
      apply hNonColl
      rw [hSetEq]
      exact collinear_pair ℝ p₀ p₂
    · have hp₂_sub : p₂ - p₀ = (r₁⁻¹ * r₂) • (p₁ - p₀) := by
        have hsc := congrArg (fun z : R3 => r₁⁻¹ • z) hr_rel.symm
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ hr₁0, one_smul] at hsc
      have hp₂_eq : p₂ = (r₁⁻¹ * r₂) • (p₁ - p₀) + p₀ := sub_eq_iff_eq_add.mp hp₂_sub
      apply hNonColl
      refine (collinear_iff_of_mem (show p₀ ∈ ({p₀, p₁, p₂} : Set R3) by simp)).mpr ⟨p₁ - p₀, ?_⟩
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
      · exact ⟨r₁⁻¹ * r₂, by rw [vadd_eq_add, hp₂_eq]⟩

  refine ⟨hAffNonColl, ?_⟩
  intro S f hOri hInj hAff
  let mapTri : AnnTri3 → AnnTri3 := fun t => (f t.1, f t.2.1, f t.2.2)
  let S' : List AnnTri3 := S.map mapTri
  let X : Set R3 := annSurfCarrier S
  change IsOrientedTriSurf2 S' ∧
    annSurfCarrier S' = f '' annSurfCarrier S ∧
    annBdryCarrier S' = f '' annBdryCarrier S ∧
    annNegTwoChi S' = annNegTwoChi S
  obtain ⟨hS_nd, hDir_nd, hS_noncol, hS_inter, hS_fans⟩ := hOri

  have ht_sub : ∀ t ∈ S, annTriSet t ⊆ X := fun t ht y hy => ⟨t, ht, hy⟩

  have ht_mem_tri : ∀ t : AnnTri3,
      t.1 ∈ annTriSet t ∧ t.2.1 ∈ annTriSet t ∧ t.2.2 ∈ annTriSet t := by
    intro t
    exact ⟨subset_convexHull ℝ _ (by simp),
           subset_convexHull ℝ _ (by simp),
           subset_convexHull ℝ _ (by simp)⟩

  have ht_X : ∀ t ∈ S, t.1 ∈ X ∧ t.2.1 ∈ X ∧ t.2.2 ∈ X := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := ht_mem_tri t
    exact ⟨ht_sub t ht h1, ht_sub t ht h2, ht_sub t ht h3⟩

  have hDir_X : ∀ e ∈ annDirEdges S, e.1 ∈ X ∧ e.2 ∈ X := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
    obtain ⟨h1, h2, h3⟩ := ht_X t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩

  have hMem_verts : ∀ (K : List AnnTri3) (x : R3),
      x ∈ annSurfVerts K ↔ ∃ t ∈ K, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro K x
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hVerts_X : ∀ v ∈ annSurfVerts S, v ∈ X := by
    intro v hv
    obtain ⟨t, ht, hvt⟩ := (hMem_verts S v).mp hv
    obtain ⟨h1, h2, h3⟩ := ht_X t ht
    rcases hvt with rfl | rfl | rfl <;> assumption

  have hArrow_X : ∀ (v : R3) (p : R3 × R3), p ∈ annLinkArrows S v → p.1 ∈ X ∧ p.2 ∈ X := by
    intro v p hp
    unfold annLinkArrows at hp
    rcases List.mem_filterMap.mp hp with ⟨t, ht, hopt⟩
    obtain ⟨h1, h2, h3⟩ := ht_X t ht
    by_cases c1 : @decide (v = t.1) (Classical.propDecidable _) = true
    · rw [ite_eq_left c1] at hopt
      injection hopt with hp_eq
      rw [← hp_eq]; exact ⟨h2, h3⟩
    · rw [ite_eq_right c1] at hopt
      by_cases c2 : @decide (v = t.2.1) (Classical.propDecidable _) = true
      · rw [ite_eq_left c2] at hopt
        injection hopt with hp_eq
        rw [← hp_eq]; exact ⟨h3, h1⟩
      · rw [ite_eq_right c2] at hopt
        by_cases c3 : @decide (v = t.2.2) (Classical.propDecidable _) = true
        · rw [ite_eq_left c3] at hopt
          injection hopt with hp_eq
          rw [← hp_eq]; exact ⟨h1, h2⟩
        · rw [ite_eq_right c3] at hopt
          cases hopt

  have hTri_img : ∀ t ∈ S, annTriSet (mapTri t) = f '' annTriSet t := by
    intro t ht
    obtain ⟨A, hA⟩ := hAff t ht
    obtain ⟨hm1, hm2, hm3⟩ := ht_mem_tri t
    have hf1 : f t.1 = A t.1 := hA hm1
    have hf2 : f t.2.1 = A t.2.1 := hA hm2
    have hf3 : f t.2.2 = A t.2.2 := hA hm3
    dsimp only [annTriSet, mapTri]
    rw [hf1, hf2, hf3]
    have hImgVerts : ({A t.1, A t.2.1, A t.2.2} : Set R3) =
        A '' ({t.1, t.2.1, t.2.2} : Set R3) := by
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rw [hImgVerts, ← AffineMap.image_convexHull A ({t.1, t.2.1, t.2.2} : Set R3)]
    exact hA.image_eq.symm

  have hCar_eq : annSurfCarrier S' = f '' annSurfCarrier S := by
    ext z
    simp only [annSurfCarrier, S', Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨t', ⟨t, ht, rfl⟩, hz⟩
      rw [hTri_img t ht] at hz
      rcases hz with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨t, ht, hy⟩, rfl⟩
    · rintro ⟨y, ⟨t, ht, hy⟩, rfl⟩
      refine ⟨mapTri t, ⟨t, ht, rfl⟩, ?_⟩
      rw [hTri_img t ht]
      exact ⟨y, hy, rfl⟩

  have hSeg_img : ∀ e ∈ annDirEdges S, segment ℝ (f e.1) (f e.2) = f '' segment ℝ e.1 e.2 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    have hSub_e : ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases het with rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> simp
    have hSeg_sub : segment ℝ e.1 e.2 ⊆ annTriSet t := by
      rw [← convexHull_pair]
      exact convexHull_mono hSub_e
    have he1_mem : e.1 ∈ annTriSet t :=
      subset_convexHull ℝ _ (hSub_e (by simp))
    have he2_mem : e.2 ∈ annTriSet t :=
      subset_convexHull ℝ _ (hSub_e (by simp))
    obtain ⟨A, hA⟩ := hAff t ht
    rw [← convexHull_pair (f e.1) (f e.2), hA he1_mem, hA he2_mem]
    have hPairImg : ({A e.1, A e.2} : Set R3) = A '' ({e.1, e.2} : Set R3) := by
      rw [Set.image_insert_eq, Set.image_singleton]
    rw [hPairImg, ← AffineMap.image_convexHull A ({e.1, e.2} : Set R3), convexHull_pair]
    exact ((hA.mono hSeg_sub).image_eq).symm

  have hS'_nd : S'.Nodup := by
    refine hS_nd.map_on ?_
    intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only [mapTri] at hEq
    obtain ⟨h1, h23⟩ := Prod.mk.inj hEq
    obtain ⟨h2, h3⟩ := Prod.mk.inj h23
    obtain ⟨hx1_1, hx1_2, hx1_3⟩ := ht_X t₁ ht₁
    obtain ⟨hx2_1, hx2_2, hx2_3⟩ := ht_X t₂ ht₂
    exact Prod.ext (hInj hx1_1 hx2_1 h1)
      (Prod.ext (hInj hx1_2 hx2_2 h2) (hInj hx1_3 hx2_3 h3))

  have hDir_eq : annDirEdges S' = (annDirEdges S).map (Prod.map f f) := by
    dsimp only [annDirEdges, S', mapTri]
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  have hDir'_nd : (annDirEdges S').Nodup := by
    rw [hDir_eq]
    refine hDir_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ hEq
    dsimp only [Prod.map] at hEq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    obtain ⟨hx1_1, hx1_2⟩ := hDir_X e₁ he₁
    obtain ⟨hx2_1, hx2_2⟩ := hDir_X e₂ he₂
    exact Prod.ext (hInj hx1_1 hx2_1 h1) (hInj hx1_2 hx2_2 h2)

  have hS'_noncol : ∀ t' ∈ S', ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    obtain ⟨A, hA⟩ := hAff t ht
    have hInj_A : Set.InjOn A (annTriSet t) := by
      intro x hx y hy hAeq
      have hfeq : f x = f y := (hA hx).trans (hAeq.trans (hA hy).symm)
      exact hInj (ht_sub t ht hx) (ht_sub t ht hy) hfeq
    have hNC_A : ¬ Collinear ℝ ({A t.1, A t.2.1, A t.2.2} : Set R3) :=
      hAffNonColl t.1 t.2.1 t.2.2 A (hS_noncol t ht) hInj_A
    obtain ⟨hm1, hm2, hm3⟩ := ht_mem_tri t
    dsimp only [mapTri]
    rwa [hA hm1, hA hm2, hA hm3]

  have hS'_inter : ∀ t₁' ∈ S', ∀ t₂' ∈ S',
      annTriSet t₁' ∩ annTriSet t₂' =
        convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
          ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
    intro t₁' ht₁' t₂' ht₂'
    rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
    let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    obtain ⟨A₁, hA₁⟩ := hAff t₁ ht₁
    have hV₁_X : V₁ ⊆ X := by
      obtain ⟨h1, h2, h3⟩ := ht_X t₁ ht₁
      intro z hz
      simp only [V₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hV₂_X : V₂ ⊆ X := by
      obtain ⟨h1, h2, h3⟩ := ht_X t₂ ht₂
      intro z hz
      simp only [V₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hInter_sub_t₁ : V₁ ∩ V₂ ⊆ annTriSet t₁ :=
      Set.inter_subset_left.trans (subset_convexHull ℝ V₁)
    have hHull_sub_t₁ : convexHull ℝ (V₁ ∩ V₂) ⊆ annTriSet t₁ :=
      convexHull_mono Set.inter_subset_left
    have hfV₁ : f '' V₁ = ({f t₁.1, f t₁.2.1, f t₁.2.2} : Set R3) := by
      dsimp only [V₁]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    have hfV₂ : f '' V₂ = ({f t₂.1, f t₂.2.1, f t₂.2.2} : Set R3) := by
      dsimp only [V₂]
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    calc annTriSet (mapTri t₁) ∩ annTriSet (mapTri t₂)
        = (f '' annTriSet t₁) ∩ (f '' annTriSet t₂) := by
            rw [hTri_img t₁ ht₁, hTri_img t₂ ht₂]
      _ = f '' (annTriSet t₁ ∩ annTriSet t₂) :=
            (hInj.image_inter (ht_sub t₁ ht₁) (ht_sub t₂ ht₂)).symm
      _ = f '' convexHull ℝ (V₁ ∩ V₂) := by
            rw [hS_inter t₁ ht₁ t₂ ht₂]
      _ = A₁ '' convexHull ℝ (V₁ ∩ V₂) :=
            (hA₁.mono hHull_sub_t₁).image_eq
      _ = convexHull ℝ (A₁ '' (V₁ ∩ V₂)) :=
            AffineMap.image_convexHull A₁ (V₁ ∩ V₂)
      _ = convexHull ℝ (f '' (V₁ ∩ V₂)) := by
            rw [((hA₁.mono hInter_sub_t₁).image_eq).symm]
      _ = convexHull ℝ ((f '' V₁) ∩ (f '' V₂)) := by
            rw [hInj.image_inter hV₁_X hV₂_X]
      _ = convexHull ℝ (({f t₁.1, f t₁.2.1, f t₁.2.2} : Set R3) ∩
            ({f t₂.1, f t₂.2.1, f t₂.2.2} : Set R3)) := by
            rw [hfV₁, hfV₂]

  have hV'_nd : (annSurfVerts S').Nodup := @List.nodup_dedup R3 (Classical.decEq R3) _
  have hV_nd : (annSurfVerts S).Nodup := @List.nodup_dedup R3 (Classical.decEq R3) _
  have hVf_nd : ((annSurfVerts S).map f).Nodup :=
    hV_nd.map_on (fun u hu w hw h => hInj (hVerts_X u hu) (hVerts_X w hw) h)

  have hVerts_perm : (annSurfVerts S').Perm ((annSurfVerts S).map f) := by
    refine (List.perm_ext_iff_of_nodup hV'_nd hVf_nd).mpr ?_
    intro y
    rw [hMem_verts S', List.mem_map]
    constructor
    · rintro ⟨t', ht', hyt'⟩
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      dsimp only [mapTri] at hyt'
      rcases hyt' with rfl | rfl | rfl
      · exact ⟨t.1, (hMem_verts S t.1).mpr ⟨t, ht, Or.inl rfl⟩, rfl⟩
      · exact ⟨t.2.1, (hMem_verts S t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩, rfl⟩
      · exact ⟨t.2.2, (hMem_verts S t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨t, ht, hvt⟩ := (hMem_verts S v).mp hv
      refine ⟨mapTri t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      dsimp only [mapTri]
      rcases hvt with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

  have hVerts_len : (annSurfVerts S').length = (annSurfVerts S).length := by
    rw [hVerts_perm.length_eq, List.length_map]

  have hArrows_eq : ∀ v ∈ annSurfVerts S,
      annLinkArrows S' (f v) = (annLinkArrows S v).map (Prod.map f f) := by
    have hDecTrue : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
      fun {P} hP => (@decide_eq_true_iff P (Classical.propDecidable P)).mpr hP
    have hDecFalse : ∀ {P : Prop}, ¬ P → ¬ (@decide P (Classical.propDecidable P) = true) :=
      fun {P} hnP h => hnP ((@decide_eq_true_iff P (Classical.propDecidable P)).mp h)
    intro v hv
    have hv_X : v ∈ X := hVerts_X v hv
    dsimp only [annLinkArrows, S']
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr ?_
    intro t ht
    obtain ⟨ht1, ht2, ht3⟩ := ht_X t ht
    dsimp only [Function.comp_apply]
    by_cases h1 : v = t.1
    · have hf1 : f v = (mapTri t).1 := congrArg f h1
      rw [ite_eq_left (hDecTrue hf1), ite_eq_left (hDecTrue h1)]
      rfl
    · have hf1 : f v ≠ (mapTri t).1 := fun h => h1 (hInj hv_X ht1 h)
      rw [ite_eq_right (hDecFalse hf1), ite_eq_right (hDecFalse h1)]
      by_cases h2 : v = t.2.1
      · have hf2 : f v = (mapTri t).2.1 := congrArg f h2
        rw [ite_eq_left (hDecTrue hf2), ite_eq_left (hDecTrue h2)]
        rfl
      · have hf2 : f v ≠ (mapTri t).2.1 := fun h => h2 (hInj hv_X ht2 h)
        rw [ite_eq_right (hDecFalse hf2), ite_eq_right (hDecFalse h2)]
        by_cases h3 : v = t.2.2
        · have hf3 : f v = (mapTri t).2.2 := congrArg f h3
          rw [ite_eq_left (hDecTrue hf3), ite_eq_left (hDecTrue h3)]
          rfl
        · have hf3 : f v ≠ (mapTri t).2.2 := fun h => h3 (hInj hv_X ht3 h)
          rw [ite_eq_right (hDecFalse hf3), ite_eq_right (hDecFalse h3)]
          rfl

  have hS'_fans : ∀ v' ∈ annSurfVerts S', IsValidVertexFan (annLinkArrows S' v') v' := by
    intro v' hv'
    have hv'_map : v' ∈ (annSurfVerts S).map f := hVerts_perm.mem_iff.mp hv'
    rcases List.mem_map.mp hv'_map with ⟨v, hv, rfl⟩
    have hv_X : v ∈ X := hVerts_X v hv
    obtain ⟨us, hus_nd, hv_not, hBranch⟩ := hS_fans v hv
    have hGetCongr : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < us.length) (hk₂ : k₂ < us.length),
        k₁ = k₂ → us[k₁]'hk₁ = us[k₂]'hk₂ := by
      rintro k₁ _ hk₁ hk₂ rfl
      rfl
    have hus_X : ∀ u ∈ us, u ∈ X := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rcases hBranch with ⟨hLen3, hPerm_cyc⟩ | ⟨hLen2, hPerm_lin⟩
      · have hMemFin : (⟨j, hj⟩ : Fin us.length) ∈ List.finRange us.length :=
          List.mem_finRange _
        have hMemRhs :
            (us[j]'hj, us[(j + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))) ∈
              (List.finRange us.length).map (fun i =>
                (us[i.val]'i.isLt,
                 us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
          List.mem_map.mpr ⟨⟨j, hj⟩, hMemFin, rfl⟩
        have hMemArr := hPerm_cyc.mem_iff.mpr hMemRhs
        exact (hArrow_X v _ hMemArr).1
      · by_cases hj_lt : j < us.length - 1
        · have hMemFin : (⟨j, hj_lt⟩ : Fin (us.length - 1)) ∈ List.finRange (us.length - 1) :=
            List.mem_finRange _
          have hMemRhs :
              (us[j]'(by omega), us[j + 1]'(by omega)) ∈
                (List.finRange (us.length - 1)).map (fun i =>
                  (us[i.val]'(by omega), us[i.val + 1]'(by omega))) :=
            List.mem_map.mpr ⟨⟨j, hj_lt⟩, hMemFin, rfl⟩
          have hMemArr := hPerm_lin.mem_iff.mpr hMemRhs
          exact (hArrow_X v _ hMemArr).1
        · have hjm1_lt : j - 1 < us.length - 1 := by omega
          have hMemFin : (⟨j - 1, hjm1_lt⟩ : Fin (us.length - 1)) ∈ List.finRange (us.length - 1) :=
            List.mem_finRange _
          have hMemRhs :
              (us[j - 1]'(by omega), us[j - 1 + 1]'(by omega)) ∈
                (List.finRange (us.length - 1)).map (fun i =>
                  (us[i.val]'(by omega), us[i.val + 1]'(by omega))) :=
            List.mem_map.mpr ⟨⟨j - 1, hjm1_lt⟩, hMemFin, rfl⟩
          have hMemArr := hPerm_lin.mem_iff.mpr hMemRhs
          have hSnd_X : us[j - 1 + 1]'(by omega) ∈ X := (hArrow_X v _ hMemArr).2
          rwa [hGetCongr (j - 1 + 1) j (by omega) hj (by omega)] at hSnd_X
    let us' : List R3 := us.map f
    have hus'_nd : us'.Nodup :=
      hus_nd.map_on (fun a ha b hb h => hInj (hus_X a ha) (hus_X b hb) h)
    have hfv_not : f v ∉ us' := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, hfu⟩
      exact hv_not (hInj (hus_X u hu) hv_X hfu ▸ hu)
    refine ⟨us', hus'_nd, hfv_not, ?_⟩
    rcases hBranch with ⟨hLen3, hPerm_cyc⟩ | ⟨hLen2, hPerm_lin⟩
    · left
      have hLen3' : 3 ≤ us'.length := by
        dsimp only [us']
        rwa [List.length_map]
      refine ⟨hLen3', ?_⟩
      have hPerm_map := hPerm_cyc.map (Prod.map f f)
      rw [← hArrows_eq v hv] at hPerm_map
      have hListEq :
          ((List.finRange us.length).map (fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).map
            (Prod.map f f) =
          (List.finRange us'.length).map (fun i =>
            (us'[i.val]'i.isLt,
             us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
        refine List.ext_getElem (by simp [us']) ?_
        intro k hk₁ hk₂
        simp [us', Prod.map]
      rwa [hListEq] at hPerm_map
    · right
      have hLen2' : 2 ≤ us'.length := by
        dsimp only [us']
        rwa [List.length_map]
      refine ⟨hLen2', ?_⟩
      have hPerm_map := hPerm_lin.map (Prod.map f f)
      rw [← hArrows_eq v hv] at hPerm_map
      have hListEq :
          ((List.finRange (us.length - 1)).map (fun i =>
            (us[i.val]'(by omega), us[i.val + 1]'(by omega)))).map (Prod.map f f) =
          (List.finRange (us'.length - 1)).map (fun i =>
            (us'[i.val]'(by omega), us'[i.val + 1]'(by omega))) := by
        refine List.ext_getElem (by simp [us']) ?_
        intro k hk₁ hk₂
        simp [us', Prod.map]
      rwa [hListEq] at hPerm_map

  have hDir_mem_iff : ∀ a ∈ X, ∀ b ∈ X,
      (f a, f b) ∈ annDirEdges S' ↔ (a, b) ∈ annDirEdges S := by
    intro a ha b hb
    rw [hDir_eq, List.mem_map]
    constructor
    · rintro ⟨e, he, hfe⟩
      dsimp only [Prod.map] at hfe
      obtain ⟨h1, h2⟩ := Prod.mk.inj hfe
      obtain ⟨he1, he2⟩ := hDir_X e he
      have ha_eq : e.1 = a := hInj he1 ha h1
      have hb_eq : e.2 = b := hInj he2 hb h2
      have he_eq : e = (a, b) := Prod.ext ha_eq hb_eq
      rwa [← he_eq]
    · intro hab
      exact ⟨(a, b), hab, rfl⟩

  have hBdry_outer : annBdryEdges S' =
      ((annDirEdges S).map (Prod.map f f)).filter (fun e' =>
        @decide ((e'.2, e'.1) ∉ annDirEdges S') (Classical.propDecidable _)) :=
    congrArg (List.filter _) hDir_eq

  have hBdry_eq : annBdryEdges S' = (annBdryEdges S).map (Prod.map f f) := by
    rw [hBdry_outer, List.filter_map]
    unfold annBdryEdges
    refine congrArg (List.map (Prod.map f f)) (List.filter_congr ?_)
    intro e he
    obtain ⟨he1, he2⟩ := hDir_X e he
    dsimp only [Function.comp_apply, Prod.map]
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_iff _ (Classical.propDecidable _),
        @decide_eq_true_iff _ (Classical.propDecidable _)]
    exact not_congr (hDir_mem_iff e.2 he2 e.1 he1)

  have hBdryCar_eq : annBdryCarrier S' = f '' annBdryCarrier S := by
    ext z
    simp only [annBdryCarrier, Set.mem_ofPred_eq, Set.mem_image]
    rw [hBdry_eq]
    simp only [List.mem_map]
    constructor
    · rintro ⟨e', ⟨e, he, rfl⟩, hz⟩
      dsimp only [Prod.map] at hz
      have he_dir : e ∈ annDirEdges S := List.mem_of_mem_filter he
      rw [hSeg_img e he_dir] at hz
      rcases hz with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨e, he, hy⟩, rfl⟩
    · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
      have he_dir : e ∈ annDirEdges S := List.mem_of_mem_filter he
      refine ⟨Prod.map f f e, ⟨e, he, rfl⟩, ?_⟩
      dsimp only [Prod.map]
      rw [hSeg_img e he_dir]
      exact ⟨y, hy, rfl⟩

  have hChi_eq : annNegTwoChi S' = annNegTwoChi S := by
    unfold annNegTwoChi
    have hLenS : S'.length = S.length := by
      dsimp only [S']
      rw [List.length_map]
    have hLenB : (annBdryEdges S').length = (annBdryEdges S).length := by
      rw [hBdry_eq, List.length_map]
    rw [hLenS, hLenB, hVerts_len]

  have hOri' : IsOrientedTriSurf2 S' :=
    ⟨hS'_nd, hDir'_nd, hS'_noncol, hS'_inter, hS'_fans⟩

  exact ⟨hOri', hCar_eq, hBdryCar_eq, hChi_eq⟩


theorem tri_surf_partition_valid_fans_and_chi_add : ∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
      IsOrientedTriSurf2 S →
      (∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂)) →
      (let S_lo := S.filter (fun t => P t)
       let S_hi := S.filter (fun t => !P t)
       IsOrientedTriSurf2 S_lo ∧
       IsOrientedTriSurf2 S_hi ∧
       annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
       (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
         ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
         (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
         (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo))) :=
by
  have hGetCongr : ∀ (L : List R3) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro L i _ hi _ rfl; rfl

  have hModPrevSucc : ∀ (k i : ℕ), 3 ≤ k → i < k → ((i + k - 1) % k + 1) % k = i := by
    intro k i hk3 hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [show 0 + k - 1 = k - 1 from by omega,
          Nat.mod_eq_of_lt (by omega : k - 1 < k),
          show k - 1 + 1 = k from by omega, Nat.mod_self]
    · have h1 : (i + k - 1) % k = i - 1 := by
        have htmp : (i + k - 1) % k = ((i - 1) + k) % k := by
          congr 1; omega
        rw [htmp, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega : i - 1 < k)
      rw [h1, show i - 1 + 1 = i from by omega]
      exact Nat.mod_eq_of_lt hi

  
  
  
  have hCycSplit : ∀ (v u₁ u₂ : R3) (us : List R3) (Q : R3 × R3 → Bool),
      us.Nodup → v ∉ us → 3 ≤ us.length →
      (let cyc := (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
       cyc.filter Q ≠ [] →
       cyc.filter (fun a => !Q a) ≠ [] →
       (∀ i : Fin us.length,
         let prev := (i.val + us.length - 1) % us.length
         Q (us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)), us[i.val]'i.isLt) ≠
           Q (us[i.val]'i.isLt,
              us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) →
         us[i.val]'i.isLt = u₁ ∨ us[i.val]'i.isLt = u₂) →
       IsValidVertexFan (cyc.filter Q) v ∧
       IsValidVertexFan (cyc.filter (fun a => !Q a)) v ∧
       ∃ x : R3,
         ((∃ y : R3, (x, y) ∈ cyc.filter Q) ∧
          (∃ z : R3, (z, x) ∈ cyc.filter (fun a => !Q a))) ∧
         ∀ x' : R3,
           (∃ y : R3, (x', y) ∈ cyc.filter Q) →
           (∃ z : R3, (z, x') ∈ cyc.filter (fun a => !Q a)) →
           x' = x) := by
    intro v u₁ u₂ us Q hus_nodup hv_not_us hk3 cyc hNe_lo hNe_hi hTrans
    set k : ℕ := us.length with hk_def
    have hk_pos : 0 < k := by omega
    have hModSuccPrev : ∀ a : ℕ, ((a + 1) % k + k - 1) % k = a % k := by
      intro a
      have hr_lt : a % k < k := Nat.mod_lt a hk_pos
      have ha1 : (a + 1) % k = (a % k + 1) % k := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
      rw [ha1]
      rcases Nat.lt_or_eq_of_le (by omega : a % k + 1 ≤ k) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt, show a % k + 1 + k - 1 = a % k + k from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
      · rw [heq, Nat.mod_self, show 0 + k - 1 = k - 1 from by omega,
            Nat.mod_eq_of_lt (by omega)]
        omega
    have hAddModLt2k : ∀ s₀ j : ℕ, s₀ < k → j < k →
        (s₀ + j < k ∧ (s₀ + j) % k = s₀ + j) ∨
        (k ≤ s₀ + j ∧ (s₀ + j) % k = s₀ + j - k) := by
      intro s₀ j hs₀ hj
      by_cases hlt : s₀ + j < k
      · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
      · refine Or.inr ⟨by omega, ?_⟩
        have htmp : (s₀ + j) % k = ((s₀ + j - k) + k) % k := by
          congr 1; omega
        rw [htmp, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega : s₀ + j - k < k)
    let f_cyc : Fin k → R3 × R3 := fun i =>
      (us[i.val]'i.isLt, us[(i.val + 1) % k]'(Nat.mod_lt _ hk_pos))
    let b : Fin k → Bool := fun i => Q (f_cyc i)
    let prev : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
    have hb_prev : ∀ i : Fin k,
        b (prev i) = Q (us[(prev i).val]'(prev i).isLt, us[i.val]'i.isLt) := by
      intro i
      dsimp only [b, f_cyc]
      have h_eq : us[((prev i).val + 1) % k]'(Nat.mod_lt _ hk_pos) = us[i.val]'i.isLt :=
        hGetCongr us _ _ (hModPrevSucc k i.val hk3 i.isLt)
      rw [h_eq]
    have hAtMost2Idx : ∀ i₁ i₂ i₃ : Fin k,
        b (prev i₁) ≠ b i₁ → b (prev i₂) ≠ b i₂ → b (prev i₃) ≠ b i₃ →
        i₁ = i₂ ∨ i₂ = i₃ ∨ i₁ = i₃ := by
      intro i₁ i₂ i₃ ht₁ ht₂ ht₃
      rw [hb_prev] at ht₁ ht₂ ht₃
      have hu₁ := hTrans i₁ ht₁
      have hu₂ := hTrans i₂ ht₂
      have hu₃ := hTrans i₃ ht₃
      have hinj : ∀ x y : Fin k, us[x.val]'x.isLt = us[y.val]'y.isLt → x = y := by
        intro x y hxy
        exact Fin.ext ((hus_nodup.getElem_inj_iff).mp hxy)
      rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2 <;> rcases hu₃ with h3 | h3
      · exact Or.inl (hinj _ _ (h1.trans h2.symm))
      · exact Or.inl (hinj _ _ (h1.trans h2.symm))
      · exact Or.inr (Or.inr (hinj _ _ (h1.trans h3.symm)))
      · exact Or.inr (Or.inl (hinj _ _ (h2.trans h3.symm)))
      · exact Or.inr (Or.inl (hinj _ _ (h2.trans h3.symm)))
      · exact Or.inr (Or.inr (hinj _ _ (h1.trans h3.symm)))
      · exact Or.inl (hinj _ _ (h1.trans h2.symm))
      · exact Or.inl (hinj _ _ (h1.trans h2.symm))
    
    have hex_t : ∃ i_t : Fin k, b i_t = true := by
      cases hfilt : cyc.filter Q with
      | nil => exact absurd hfilt hNe_lo
      | cons a as =>
        have ha : a ∈ cyc.filter Q := by rw [hfilt]; simp
        obtain ⟨ha_cyc, ha_Q⟩ := List.mem_filter.mp ha
        obtain ⟨i_t, _, rfl⟩ := List.mem_map.mp ha_cyc
        exact ⟨i_t, ha_Q⟩
    have hex_f : ∃ i_f : Fin k, b i_f = false := by
      cases hfilt : cyc.filter (fun a => !Q a) with
      | nil => exact absurd hfilt hNe_hi
      | cons a as =>
        have ha : a ∈ cyc.filter (fun a => !Q a) := by rw [hfilt]; simp
        obtain ⟨ha_cyc, ha_Q⟩ := List.mem_filter.mp ha
        obtain ⟨i_f, _, rfl⟩ := List.mem_map.mp ha_cyc
        exact ⟨i_f, by simpa using ha_Q⟩
    obtain ⟨i_t, hi_t⟩ := hex_t
    obtain ⟨i_f, hi_f⟩ := hex_f
    
    let f_step : ℕ → Bool := fun d => b ⟨(i_f.val + d) % k, Nat.mod_lt _ hk_pos⟩
    have hf0 : f_step 0 = false := by
      dsimp only [f_step]
      have h0 : (⟨(i_f.val + 0) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i_f := by
        ext; simp [Nat.mod_eq_of_lt i_f.isLt]
      rw [h0]; exact hi_f
    have hex_d : ∃ d : ℕ, f_step d = true := by
      refine ⟨i_t.val + k - i_f.val, ?_⟩
      dsimp only [f_step]
      have hd : (⟨(i_f.val + (i_t.val + k - i_f.val)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i_t := by
        ext
        dsimp only
        rw [show i_f.val + (i_t.val + k - i_f.val) = i_t.val + k from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i_t.isLt]
      rw [hd]; exact hi_t
    let d₀ : ℕ := Nat.find hex_d
    have hd₀_true : f_step d₀ = true := Nat.find_spec hex_d
    have hd₀_pos : 1 ≤ d₀ := by
      rcases Nat.eq_zero_or_pos d₀ with h0 | hpos
      · exfalso; rw [h0, hf0] at hd₀_true; cases hd₀_true
      · exact hpos
    have hd₀_prev : f_step (d₀ - 1) = false := by
      have hnot : ¬ (f_step (d₀ - 1) = true) := Nat.find_min hex_d (by omega)
      cases hval : f_step (d₀ - 1)
      · rfl
      · exact absurd hval hnot
    let s : Fin k := ⟨(i_f.val + d₀) % k, Nat.mod_lt _ hk_pos⟩
    have hbs : b s = true := hd₀_true
    have hb_prev_s : b (prev s) = false := by
      have hp : prev s = ⟨(i_f.val + (d₀ - 1)) % k, Nat.mod_lt _ hk_pos⟩ := by
        ext
        dsimp only [prev, s]
        rw [show i_f.val + d₀ = (i_f.val + (d₀ - 1)) + 1 from by omega]
        exact hModSuccPrev (i_f.val + (d₀ - 1))
      rw [hp]; exact hd₀_prev
    
    let rot : Fin k → Fin k := fun j => ⟨(s.val + j.val) % k, Nat.mod_lt _ hk_pos⟩
    let b' : Fin k → Bool := fun j => b (rot j)
    have hRotInj : Function.Injective rot := by
      intro j₁ j₂ hEq
      have hval : (s.val + j₁.val) % k = (s.val + j₂.val) % k := congrArg Fin.val hEq
      rcases hAddModLt2k s.val j₁.val s.isLt j₁.isLt with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        rcases hAddModLt2k s.val j₂.val s.isLt j₂.isLt with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        exact Fin.ext (by omega)
    have hRot0 : rot ⟨0, hk_pos⟩ = s := by
      ext; dsimp only [rot]; simp [Nat.mod_eq_of_lt s.isLt]
    have hb'0 : b' ⟨0, hk_pos⟩ = true := by
      dsimp only [b']; rw [hRot0]; exact hbs
    have hRotLast : rot ⟨k - 1, by omega⟩ = prev s := by
      ext; dsimp only [rot, prev]; congr 1; omega
    have hb'Last : b' ⟨k - 1, by omega⟩ = false := by
      dsimp only [b']; rw [hRotLast]; exact hb_prev_s
    have hPrevRotSucc : ∀ (j : ℕ) (hj1 : j + 1 < k),
        prev (rot ⟨j + 1, hj1⟩) = rot ⟨j, by omega⟩ := by
      intro j hj1
      ext
      dsimp only [prev, rot]
      rw [show s.val + (j + 1) = (s.val + j) + 1 from by omega]
      exact hModSuccPrev (s.val + j)
    
    let g_false : ℕ → Bool := fun j => if hj : j < k then b' ⟨j, hj⟩ else false
    have hg_last : g_false (k - 1) = false := by
      have hk1 : k - 1 < k := by omega
      simp only [g_false, hk1, ↓reduceDIte, hb'Last]
    have hex_m : ∃ m : ℕ, g_false m = false := ⟨k - 1, hg_last⟩
    let m : ℕ := Nat.find hex_m
    have hm_le : m ≤ k - 1 := Nat.find_min' hex_m hg_last
    have hm_lt : m < k := by omega
    have hm_spec : b' ⟨m, hm_lt⟩ = false := by
      have hgm : g_false m = false := Nat.find_spec hex_m
      simpa only [g_false, hm_lt, ↓reduceDIte] using hgm
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exfalso
        have h0' : b' ⟨0, hk_pos⟩ = false := by simpa [h0] using hm_spec
        rw [hb'0] at h0'; cases h0'
      · exact hpos
    have hb'_lt_m : ∀ (j : ℕ) (hj : j < m), b' ⟨j, by omega⟩ = true := by
      intro j hj
      have hnot : ¬ (g_false j = false) := Nat.find_min hex_m hj
      have hjk : j < k := by omega
      simp only [g_false, hjk, ↓reduceDIte] at hnot
      cases hval : b' ⟨j, hjk⟩
      · exact absurd hval hnot
      · rfl
    have hTrans_s : b (prev (rot ⟨0, hk_pos⟩)) ≠ b (rot ⟨0, hk_pos⟩) := by
      rw [hRot0, hb_prev_s, hbs]; decide
    have hTrans_m : b (prev (rot ⟨m, hm_lt⟩)) ≠ b (rot ⟨m, hm_lt⟩) := by
      have hm1 : (⟨m, hm_lt⟩ : Fin k) = ⟨(m - 1) + 1, by omega⟩ := by ext; dsimp; omega
      rw [hm1, hPrevRotSucc (m - 1) (by omega)]
      change b' ⟨m - 1, by omega⟩ ≠ b' ⟨(m - 1) + 1, by omega⟩
      rw [hb'_lt_m (m - 1) (by omega), ← hm1, hm_spec]
      decide
    have hb'_ge_m : ∀ (d : ℕ) (hd : m + d < k), b' ⟨m + d, hd⟩ = false := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa using hm_spec
      | succ d ih =>
        intro hd1
        have hprev_f : b' ⟨m + d, by omega⟩ = false := ih (by omega)
        cases hcurr : b' ⟨m + (d + 1), hd1⟩
        · rfl
        · exfalso
          have hTrans_d1 : b (prev (rot ⟨m + (d + 1), hd1⟩)) ≠ b (rot ⟨m + (d + 1), hd1⟩) := by
            have heq_idx : (⟨m + (d + 1), hd1⟩ : Fin k) = ⟨(m + d) + 1, by omega⟩ := by
              ext; dsimp; omega
            rw [heq_idx, hPrevRotSucc (m + d) (by omega)]
            change b' ⟨m + d, by omega⟩ ≠ b' ⟨(m + d) + 1, by omega⟩
            rw [hprev_f, ← heq_idx, hcurr]
            decide
          rcases hAtMost2Idx (rot ⟨0, hk_pos⟩) (rot ⟨m, hm_lt⟩) (rot ⟨m + (d + 1), hd1⟩)
              hTrans_s hTrans_m hTrans_d1 with h12 | h23 | h13
          · have := congrArg Fin.val (hRotInj h12); dsimp at this; omega
          · have := congrArg Fin.val (hRotInj h23); dsimp at this; omega
          · have := congrArg Fin.val (hRotInj h13); dsimp at this; omega
    have hModAddMod : ∀ (a₀ b₀ : ℕ), (a₀ + b₀ % k) % k = (a₀ + b₀) % k := by
      intro a₀ b₀
      rw [Nat.add_mod a₀ (b₀ % k) k, Nat.mod_mod, ← Nat.add_mod a₀ b₀ k]
    have hModAddLeft : ∀ (a₀ b₀ : ℕ), (a₀ % k + b₀) % k = (a₀ + b₀) % k := by
      intro a₀ b₀
      rw [Nat.add_mod (a₀ % k) b₀ k, Nat.mod_mod, ← Nat.add_mod a₀ b₀ k]
    
    let us' : List R3 := us.drop s.val ++ us.take s.val
    have hus'_perm : us'.Perm us :=
      (List.perm_append_comm).trans (List.Perm.of_eq (List.take_append_drop s.val us))
    have hus'_len : us'.length = k := hus'_perm.length_eq
    have hus'_nodup : us'.Nodup := hus'_perm.nodup_iff.mpr hus_nodup
    have hv_not_us' : v ∉ us' := fun hv => hv_not_us (hus'_perm.mem_iff.mp hv)
    have hus'_get : ∀ (j : ℕ) (hj : j < k),
        us'[j]'(by omega) = us[(s.val + j) % k]'(Nat.mod_lt _ hk_pos) := by
      intro j hj
      have hdrop_len : (us.drop s.val).length = k - s.val := List.length_drop
      by_cases hlt : j < k - s.val
      · have hj_drop : j < (us.drop s.val).length := by omega
        rw [show us'[j]'(by omega) = (us.drop s.val)[j]'hj_drop from
              List.getElem_append_left hj_drop,
            List.getElem_drop]
        exact hGetCongr us _ _ (Nat.mod_eq_of_lt (by omega : s.val + j < k)).symm
      · have hle : (us.drop s.val).length ≤ j := by omega
        rw [List.getElem_append_right hle, List.getElem_take]
        rcases hAddModLt2k s.val j s.isLt hj with ⟨h_imp, _⟩ | ⟨_, hmod⟩
        · omega
        · exact hGetCongr us _ _ (by omega)
    let f_cyc' : Fin k → R3 × R3 := fun j =>
      (us'[j.val]'(by omega),
       us'[(j.val + 1) % k]'(by have := Nat.mod_lt (j.val + 1) hk_pos; omega))
    have hf_cyc'_eq : ∀ j : Fin k, f_cyc' j = f_cyc (rot j) := by
      intro j
      dsimp only [f_cyc', f_cyc, rot]
      refine Prod.ext (hus'_get j.val j.isLt) ?_
      rw [hus'_get ((j.val + 1) % k) (Nat.mod_lt _ hk_pos)]
      refine hGetCongr us _ _ ?_
      rw [hModAddMod s.val (j.val + 1), hModAddLeft (s.val + j.val) 1, Nat.add_assoc]
    let cyc' : List (R3 × R3) := (List.finRange k).map f_cyc'
    have hPerm_rot_fin : ((List.finRange k).map rot).Perm (List.finRange k) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map hRotInj) (List.nodup_finRange k)]
      intro i
      constructor
      · intro _; exact List.mem_finRange i
      · intro _
        refine List.mem_map.mpr ⟨⟨(i.val + k - s.val) % k, Nat.mod_lt _ hk_pos⟩,
          List.mem_finRange _, ?_⟩
        ext
        dsimp only [rot]
        rw [hModAddMod s.val (i.val + k - s.val),
            show s.val + (i.val + k - s.val) = i.val + k from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hPerm_cyc' : cyc'.Perm cyc := by
      have hmap_eq : cyc' = ((List.finRange k).map rot).map f_cyc := by
        dsimp only [cyc']
        rw [List.map_map]
        congr 1
        funext j
        exact hf_cyc'_eq j
      rw [hmap_eq]
      exact hPerm_rot_fin.map f_cyc
    
    let idx_lo : List (Fin k) := (List.finRange m).map fun r => ⟨r.val, by omega⟩
    let idx_hi : List (Fin k) := (List.finRange (k - m)).map fun r => ⟨m + r.val, by omega⟩
    have hNodup_idx_lo : idx_lo.Nodup := by
      refine (List.nodup_finRange m).map ?_
      intro r₁ r₂ hEq
      have := congrArg Fin.val hEq
      dsimp at this
      exact Fin.ext this
    have hNodup_idx_hi : idx_hi.Nodup := by
      refine (List.nodup_finRange (k - m)).map ?_
      intro r₁ r₂ hEq
      have := congrArg Fin.val hEq
      dsimp at this
      exact Fin.ext (by omega)
    have hPerm_idx : (idx_lo ++ idx_hi).Perm (List.finRange k) := by
      have hNodup_app : (idx_lo ++ idx_hi).Nodup := by
        refine List.nodup_append.mpr ⟨hNodup_idx_lo, hNodup_idx_hi, ?_⟩
        intro x hx_lo y hy_hi hxy
        obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hx_lo
        obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp hy_hi
        have := congrArg Fin.val hxy
        dsimp at this
        omega
      rw [List.perm_ext_iff_of_nodup hNodup_app (List.nodup_finRange k)]
      intro j
      constructor
      · intro _; exact List.mem_finRange j
      · intro _
        rw [List.mem_append]
        by_cases hj : j.val < m
        · exact Or.inl (List.mem_map.mpr ⟨⟨j.val, hj⟩, List.mem_finRange _, by ext; rfl⟩)
        · refine Or.inr (List.mem_map.mpr ⟨⟨j.val - m, by omega⟩, List.mem_finRange _, ?_⟩)
          ext; dsimp; omega
    have hPerm_map_idx : (idx_lo.map f_cyc' ++ idx_hi.map f_cyc').Perm cyc := by
      rw [← List.map_append]
      exact (hPerm_idx.map f_cyc').trans hPerm_cyc'
    have hQ_on_lo : ∀ a ∈ idx_lo.map f_cyc', Q a = true := by
      intro a ha
      obtain ⟨j, hj_lo, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj_lo
      rw [hf_cyc'_eq]
      exact hb'_lt_m r.val r.isLt
    have hQ_on_hi : ∀ a ∈ idx_hi.map f_cyc', Q a = false := by
      intro a ha
      obtain ⟨j, hj_hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj_hi
      rw [hf_cyc'_eq]
      exact hb'_ge_m r.val (by omega)
    have hPerm_filt_lo : (cyc.filter Q).Perm (idx_lo.map f_cyc') := by
      have h1 : ((idx_lo.map f_cyc' ++ idx_hi.map f_cyc').filter Q).Perm (cyc.filter Q) :=
        hPerm_map_idx.filter Q
      have h2 : (idx_lo.map f_cyc' ++ idx_hi.map f_cyc').filter Q = idx_lo.map f_cyc' := by
        rw [List.filter_append,
            List.filter_eq_self.mpr hQ_on_lo,
            List.filter_eq_nil_iff.mpr (fun a ha => by rw [hQ_on_hi a ha]; decide),
            List.append_nil]
      rw [h2] at h1
      exact h1.symm
    have hPerm_filt_hi : (cyc.filter (fun a => !Q a)).Perm (idx_hi.map f_cyc') := by
      have h1 : ((idx_lo.map f_cyc' ++ idx_hi.map f_cyc').filter (fun a => !Q a)).Perm
          (cyc.filter (fun a => !Q a)) :=
        hPerm_map_idx.filter (fun a => !Q a)
      have h2 : (idx_lo.map f_cyc' ++ idx_hi.map f_cyc').filter (fun a => !Q a) =
          idx_hi.map f_cyc' := by
        rw [List.filter_append,
            List.filter_eq_nil_iff.mpr (fun a ha => by rw [hQ_on_lo a ha]; decide),
            List.filter_eq_self.mpr (fun a ha => by rw [hQ_on_hi a ha]; rfl),
            List.nil_append]
      rw [h2] at h1
      exact h1.symm
    
    have hFan_lo : IsValidVertexFan (cyc.filter Q) v := by
      let us_lo : List R3 := us'.take (m + 1)
      have hus_lo_len : us_lo.length = m + 1 := by
        rw [List.length_take, hus'_len]
        omega
      refine ⟨us_lo, (List.take_sublist (m + 1) us').nodup hus'_nodup,
        fun hv => hv_not_us' (List.mem_of_mem_take hv), Or.inr ⟨by omega, ?_⟩⟩
      refine hPerm_filt_lo.trans (List.Perm.of_eq ?_)
      refine List.ext_getElem (by simp [idx_lo, hus_lo_len]) ?_
      intro r hr₁ hr₂
      have hr_m : r < m := by simpa [idx_lo] using hr₁
      simp only [idx_lo, List.getElem_map, List.getElem_finRange]
      dsimp
      refine Prod.ext ?_ ?_
      · dsimp; exact (List.getElem_take).symm
      · dsimp
        rw [List.getElem_take]
        exact hGetCongr us' _ _ (Nat.mod_eq_of_lt (by omega : r + 1 < k))
    
    have hFan_hi : IsValidVertexFan (cyc.filter (fun a => !Q a)) v := by
      let x₀ : R3 := us'[0]'(by omega)
      let us_hi : List R3 := us'.drop m ++ [x₀]
      have hdrop_m_len : (us'.drop m).length = k - m := by
        rw [List.length_drop, hus'_len]
      have hus_hi_len : us_hi.length = (k - m) + 1 := by
        rw [List.length_append, hdrop_m_len, List.length_singleton]
      have hus_hi_nodup : us_hi.Nodup := by
        refine List.nodup_append.mpr ⟨(List.drop_sublist m us').nodup hus'_nodup,
          List.nodup_singleton x₀, ?_⟩
        intro y hy_drop z hz_sing hyz
        have hz_eq : z = x₀ := List.mem_singleton.mp hz_sing
        rw [hyz, hz_eq] at hy_drop
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hy_drop
        rw [List.getElem_drop] at hget
        have hidx_eq : m + r = 0 := (hus'_nodup.getElem_inj_iff).mp hget
        omega
      have hv_not_hi : v ∉ us_hi := by
        intro hv
        rcases List.mem_append.mp hv with hv_drop | hv_sing
        · exact hv_not_us' (List.mem_of_mem_drop hv_drop)
        · rw [List.mem_singleton.mp hv_sing] at hv_not_us'
          exact hv_not_us' (List.getElem_mem _)
      refine ⟨us_hi, hus_hi_nodup, hv_not_hi, Or.inr ⟨by omega, ?_⟩⟩
      refine hPerm_filt_hi.trans (List.Perm.of_eq ?_)
      refine List.ext_getElem (by simp [idx_hi, hus_hi_len]) ?_
      intro r hr₁ hr₂
      have hr_km : r < k - m := by simpa [idx_hi] using hr₁
      simp only [idx_hi, List.getElem_map, List.getElem_finRange]
      dsimp
      refine Prod.ext ?_ ?_
      · dsimp
        have hr_drop : r < (us'.drop m).length := by omega
        rw [show us_hi[r]'(by omega) = (us'.drop m)[r]'hr_drop from
              List.getElem_append_left hr_drop,
            List.getElem_drop]
      · dsimp
        rcases Nat.lt_or_eq_of_le (by omega : r + 1 ≤ k - m) with hlt | heq
        · have hr1_drop : r + 1 < (us'.drop m).length := by omega
          rw [show us_hi[r + 1]'(by omega) = (us'.drop m)[r + 1]'hr1_drop from
                List.getElem_append_left hr1_drop,
              List.getElem_drop]
          exact hGetCongr us' _ _ (by rw [Nat.mod_eq_of_lt (by omega : m + r + 1 < k)]; omega)
        · have hle_drop : (us'.drop m).length ≤ r + 1 := by omega
          have hidx0 : r + 1 - (us'.drop m).length = 0 := by omega
          have hlt_sing : r + 1 - (us'.drop m).length < [x₀].length := by rw [hidx0]; simp
          rw [show us_hi[r + 1]'(by omega) = [x₀][r + 1 - (us'.drop m).length]'hlt_sing from
                List.getElem_append_right hle_drop]
          have hsing : [x₀][r + 1 - (us'.drop m).length]'hlt_sing = x₀ := by
            simp only [hidx0]; rfl
          rw [hsing]
          exact hGetCongr us' _ _ (by rw [show m + r + 1 = k from by omega, Nat.mod_self])
    
    refine ⟨hFan_lo, hFan_hi, us'[0]'(by omega), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · refine ⟨us'[1 % k]'(by have := Nat.mod_lt 1 hk_pos; omega),
        hPerm_filt_lo.mem_iff.mpr ?_⟩
      refine List.mem_map.mpr ⟨⟨0, hk_pos⟩, ?_, rfl⟩
      exact List.mem_map.mpr ⟨⟨0, hm_pos⟩, List.mem_finRange _, rfl⟩
    · refine ⟨us'[k - 1]'(by omega), hPerm_filt_hi.mem_iff.mpr ?_⟩
      have h_last_eq : f_cyc' ⟨k - 1, by omega⟩ = (us'[k - 1]'(by omega), us'[0]'(by omega)) := by
        dsimp only [f_cyc']
        refine Prod.ext rfl (hGetCongr us' _ _ ?_)
        rw [show k - 1 + 1 = k from by omega, Nat.mod_self]
      rw [← h_last_eq]
      refine List.mem_map.mpr ⟨⟨k - 1, by omega⟩, ?_, rfl⟩
      refine List.mem_map.mpr ⟨⟨k - m - 1, by omega⟩, List.mem_finRange _, ?_⟩
      ext; dsimp; omega
    · rintro x' ⟨y, hy⟩ ⟨z, hz⟩
      have hy' : (x', y) ∈ idx_lo.map f_cyc' := hPerm_filt_lo.mem_iff.mp hy
      have hz' : (z, x') ∈ idx_hi.map f_cyc' := hPerm_filt_hi.mem_iff.mp hz
      obtain ⟨j₁, hj₁_lo, heq₁⟩ := List.mem_map.mp hy'
      obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hj₁_lo
      obtain ⟨j₂, hj₂_hi, heq₂⟩ := List.mem_map.mp hz'
      obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp hj₂_hi
      have hx'₁ : us'[r₁.val]'(by omega) = x' := congrArg Prod.fst heq₁
      have hx'₂ : us'[(m + r₂.val + 1) % k]'(by have := Nat.mod_lt (m + r₂.val + 1) hk_pos; omega) = x' :=
        congrArg Prod.snd heq₂
      have h_idx_eq : r₁.val = (m + r₂.val + 1) % k :=
        (hus'_nodup.getElem_inj_iff).mp (hx'₁.trans hx'₂.symm)
      rcases Nat.lt_or_eq_of_le (by omega : m + r₂.val + 1 ≤ k) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at h_idx_eq
        have := r₁.isLt
        omega
      · rw [heq, Nat.mod_self] at h_idx_eq
        rw [← hx'₁]
        exact hGetCongr us' _ _ h_idx_eq

  
  
  
  intro S P hS hMixed
  letI : DecidableEq R3 := Classical.decEq R3
  rcases hS with ⟨hNodup, hDirNodup, hNonColl, hConform, hFans⟩
  intro S_lo S_hi

  
  have hTriDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hNC := hNonColl t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h; apply hNC; rw [h]
      exact (collinear_pair ℝ t.2.1 t.2.2).subset (by intro z hz; simp at hz ⊢; tauto)
    · intro h; apply hNC; rw [h]
      exact (collinear_pair ℝ t.1 t.2.2).subset (by intro z hz; simp at hz ⊢; tauto)
    · intro h; apply hNC; rw [h]
      exact (collinear_pair ℝ t.1 t.2.1).subset (by intro z hz; simp at hz ⊢; tauto)

  
  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, ht, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; exact hv⟩
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, ht, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv; simpa using hv⟩

  have hMem_lo : ∀ v : R3, v ∈ annSurfVerts S_lo ↔
      ∃ t ∈ S, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ P t = true := by
    intro v
    rw [hMemVerts]
    constructor
    · rintro ⟨t, ht, hv⟩
      obtain ⟨htS, hPt⟩ := List.mem_filter.mp ht
      exact ⟨t, htS, hv, hPt⟩
    · rintro ⟨t, htS, hv, hPt⟩
      exact ⟨t, List.mem_filter.mpr ⟨htS, hPt⟩, hv⟩

  have hMem_hi : ∀ v : R3, v ∈ annSurfVerts S_hi ↔
      ∃ t ∈ S, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ P t = false := by
    intro v
    rw [hMemVerts]
    constructor
    · rintro ⟨t, ht, hv⟩
      obtain ⟨htS, hPt⟩ := List.mem_filter.mp ht
      exact ⟨t, htS, hv, by simpa using hPt⟩
    · rintro ⟨t, htS, hv, hPt⟩
      exact ⟨t, List.mem_filter.mpr ⟨htS, by simp [hPt]⟩, hv⟩

  have hVertUnion : ∀ v : R3,
      v ∈ annSurfVerts S ↔ v ∈ annSurfVerts S_lo ∨ v ∈ annSurfVerts S_hi := by
    intro v
    rw [hMemVerts, hMem_lo, hMem_hi]
    constructor
    · rintro ⟨t, ht, hv⟩
      cases hPt : P t
      · exact Or.inr ⟨t, ht, hv, hPt⟩
      · exact Or.inl ⟨t, ht, hv, hPt⟩
    · rintro (⟨t, ht, hv, _⟩ | ⟨t, ht, hv, _⟩) <;> exact ⟨t, ht, hv⟩

  
  have hSub_lo : S_lo.Sublist S := List.filter_sublist
  have hSub_hi : S_hi.Sublist S := List.filter_sublist
  have hNodup_lo : S_lo.Nodup := hSub_lo.nodup hNodup
  have hNodup_hi : S_hi.Nodup := hSub_hi.nodup hNodup
  have hDirNodup_lo : (annDirEdges S_lo).Nodup := (hSub_lo.flatMap _).nodup hDirNodup
  have hDirNodup_hi : (annDirEdges S_hi).Nodup := (hSub_hi.flatMap _).nodup hDirNodup

  
  let triEdges : AnnTri3 → List (R3 × R3) := fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  have hTriUniq : ∀ (L : List AnnTri3), (annDirEdges L).Nodup →
      ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e : R3 × R3,
        e ∈ triEdges t₁ → e ∈ triEdges t₂ → t₁ = t₂ := by
    intro L
    induction L with
    | nil => intro _ _ ht₁; cases ht₁
    | cons t ts ih =>
      intro hND t₁ ht₁ t₂ ht₂ e he₁ he₂
      have hND' : (triEdges t ++ annDirEdges ts).Nodup := hND
      obtain ⟨_, hND_ts, hDisj⟩ := List.nodup_append.mp hND'
      rcases List.mem_cons.mp ht₁ with rfl | ht₁_ts <;>
        rcases List.mem_cons.mp ht₂ with rfl | ht₂_ts
      · rfl
      · exfalso
        exact hDisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂_ts, he₂⟩) rfl
      · exfalso
        exact hDisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁_ts, he₁⟩) rfl
      · exact ih hND_ts t₁ ht₁_ts t₂ ht₂_ts e he₁ he₂

  
  have hDirPart : ∀ e : R3 × R3,
      e ∈ annDirEdges S ↔ e ∈ annDirEdges S_lo ∨ e ∈ annDirEdges S_hi := by
    intro e
    simp only [annDirEdges, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, he⟩
      cases hPt : P t
      · exact Or.inr ⟨t, List.mem_filter.mpr ⟨ht, by simp [hPt]⟩, he⟩
      · exact Or.inl ⟨t, List.mem_filter.mpr ⟨ht, hPt⟩, he⟩
    · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
      · exact ⟨t, (List.mem_filter.mp ht).1, he⟩
      · exact ⟨t, (List.mem_filter.mp ht).1, he⟩

  have hDisjDir : ∀ e : R3 × R3, e ∈ annDirEdges S_lo → e ∉ annDirEdges S_hi := by
    intro e he_lo he_hi
    obtain ⟨t₁, ht₁_lo, he₁⟩ := List.mem_flatMap.mp he_lo
    obtain ⟨t₂, ht₂_hi, he₂⟩ := List.mem_flatMap.mp he_hi
    obtain ⟨ht₁, hPt₁⟩ := List.mem_filter.mp ht₁_lo
    obtain ⟨ht₂, hPt₂⟩ := List.mem_filter.mp ht₂_hi
    have heq : t₁ = t₂ := hTriUniq S hDirNodup t₁ ht₁ t₂ ht₂ e he₁ he₂
    rw [← heq, hPt₁] at hPt₂
    simp at hPt₂

  
  have hMemBdry : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro K e
    unfold annBdryEdges
    rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]

  have hBdry_lo : ∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
      (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
      (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi) := by
    intro e
    rw [hMemBdry, hMemBdry]
    constructor
    · rintro ⟨he_lo, hnot_lo⟩
      have he_S : e ∈ annDirEdges S := (hDirPart e).mpr (Or.inl he_lo)
      by_cases hrev_S : (e.2, e.1) ∈ annDirEdges S
      · rcases (hDirPart (e.2, e.1)).mp hrev_S with hrev_lo | hrev_hi
        · exact absurd hrev_lo hnot_lo
        · exact Or.inr ⟨he_lo, hrev_hi⟩
      · exact Or.inl ⟨⟨he_S, hrev_S⟩, he_lo⟩
    · rintro (⟨⟨_, hnot_S⟩, he_lo⟩ | ⟨he_lo, hrev_hi⟩)
      · exact ⟨he_lo, fun hrev_lo => hnot_S ((hDirPart (e.2, e.1)).mpr (Or.inl hrev_lo))⟩
      · exact ⟨he_lo, fun hrev_lo => hDisjDir (e.2, e.1) hrev_lo hrev_hi⟩

  have hBdry_hi : ∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
      (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
      (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo) := by
    intro e
    rw [hMemBdry, hMemBdry]
    constructor
    · rintro ⟨he_hi, hnot_hi⟩
      have he_S : e ∈ annDirEdges S := (hDirPart e).mpr (Or.inr he_hi)
      by_cases hrev_S : (e.2, e.1) ∈ annDirEdges S
      · rcases (hDirPart (e.2, e.1)).mp hrev_S with hrev_lo | hrev_hi
        · exact Or.inr ⟨he_hi, hrev_lo⟩
        · exact absurd hrev_hi hnot_hi
      · exact Or.inl ⟨⟨he_S, hrev_S⟩, he_hi⟩
    · rintro (⟨⟨_, hnot_S⟩, he_hi⟩ | ⟨he_hi, hrev_lo⟩)
      · exact ⟨he_hi, fun hrev_hi => hnot_S ((hDirPart (e.2, e.1)).mpr (Or.inr hrev_hi))⟩
      · exact ⟨he_hi, fun hrev_hi => hDisjDir (e.2, e.1) hrev_lo hrev_hi⟩

  
  let linkAt : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
    if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
    else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
    else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
    else none

  have hLinkArrows_eq : ∀ (K : List AnnTri3) (v : R3),
      annLinkArrows K v = K.filterMap (linkAt v) := fun _ _ => rfl

  have hLinkAtSpec : ∀ (v : R3) (t : AnnTri3) (a : R3 × R3),
      linkAt v t = some a →
      v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      a.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      a.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      (v, a.1) ∈ triEdges t ∧
      (a.2, v) ∈ triEdges t := by
    intro v t a h
    dsimp only [linkAt] at h
    by_cases h1 : v = t.1
    · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = true :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1
      rw [hd1] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h1; rw [← h]
      simp [triEdges]
    · by_cases h2 : v = t.2.1
      · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
          @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr h1
        have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = true :=
          @decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr h2
        rw [hd1] at h; dsimp at h; rw [hd2] at h; simp only [↓reduceIte, Option.some.injEq] at h
        subst h2; rw [← h]
        simp [triEdges]
      · by_cases h3 : v = t.2.2
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
            @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr h1
          have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
            @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr h2
          have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = true :=
            @decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr h3
          rw [hd1] at h; dsimp at h; rw [hd2] at h; dsimp at h; rw [hd3] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h3; rw [← h]
          simp [triEdges]
        · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
            @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr h1
          have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
            @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr h2
          have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
            @decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr h3
          rw [hd1] at h; dsimp at h; rw [hd2] at h; dsimp at h; rw [hd3] at h
          simp at h

  have hOutToLinkAt : ∀ t ∈ S, ∀ v x : R3,
      (v, x) ∈ triEdges t → ∃ y : R3, linkAt v t = some (x, y) := by
    intro t ht v x hvx
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hvx
    rcases hvx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨t.2.2, ?_⟩
      dsimp only [linkAt]
      rw [show @decide (t.1 = t.1) (Classical.propDecidable _) = true from
            (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl]
      rfl
    · refine ⟨t.1, ?_⟩
      dsimp only [linkAt]
      rw [show @decide (t.2.1 = t.1) (Classical.propDecidable _) = false from
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h12.symm,
          show @decide (t.2.1 = t.2.1) (Classical.propDecidable _) = true from
            (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl]
      rfl
    · refine ⟨t.2.1, ?_⟩
      dsimp only [linkAt]
      rw [show @decide (t.2.2 = t.1) (Classical.propDecidable _) = false from
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h31,
          show @decide (t.2.2 = t.2.1) (Classical.propDecidable _) = false from
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h23.symm,
          show @decide (t.2.2 = t.2.2) (Classical.propDecidable _) = true from
            (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl]
      rfl

  have hInToLinkAt : ∀ t ∈ S, ∀ v x : R3,
      (x, v) ∈ triEdges t → ∃ z : R3, linkAt v t = some (z, x) := by
    intro t ht v x hxv
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxv
    rcases hxv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨t.2.2, ?_⟩
      dsimp only [linkAt]
      rw [show @decide (t.2.1 = t.1) (Classical.propDecidable _) = false from
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h12.symm,
          show @decide (t.2.1 = t.2.1) (Classical.propDecidable _) = true from
            (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl]
      rfl
    · refine ⟨t.1, ?_⟩
      dsimp only [linkAt]
      rw [show @decide (t.2.2 = t.1) (Classical.propDecidable _) = false from
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h31,
          show @decide (t.2.2 = t.2.1) (Classical.propDecidable _) = false from
            (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h23.symm,
          show @decide (t.2.2 = t.2.2) (Classical.propDecidable _) = true from
            (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl]
      rfl
    · refine ⟨t.2.1, ?_⟩
      dsimp only [linkAt]
      rw [show @decide (t.1 = t.1) (Classical.propDecidable _) = true from
            (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl]
      rfl

  have hVertToLinkAt : ∀ (t : AnnTri3) (v : R3),
      v ∈ ({t.1, t.2.1, t.2.2} : Set R3) → ∃ a : R3 × R3, linkAt v t = some a := by
    intro t v hv
    dsimp only [linkAt]
    by_cases h1 : v = t.1
    · exact ⟨(t.2.1, t.2.2), by
        rw [(@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1]; rfl⟩
    · by_cases h2 : v = t.2.1
      · exact ⟨(t.2.2, t.1), by
          rw [(@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h1,
              (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h2]; rfl⟩
      · have h3 : v = t.2.2 := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl
          · exact absurd rfl h1
          · exact absurd rfl h2
          · rfl
        exact ⟨(t.1, t.2.1), by
          rw [(@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h1,
              (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h2,
              (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h3]; rfl⟩

  have hDirOutIff : ∀ (K : List AnnTri3), (∀ t ∈ K, t ∈ S) → ∀ v x : R3,
      (v, x) ∈ annDirEdges K ↔ ∃ y : R3, (x, y) ∈ annLinkArrows K v := by
    intro K hSub v x
    rw [hLinkArrows_eq]
    simp only [annDirEdges, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hvx⟩
      obtain ⟨y, hy⟩ := hOutToLinkAt t (hSub t ht) v x hvx
      exact ⟨y, t, ht, hy⟩
    · rintro ⟨y, t, ht, hlink⟩
      exact ⟨t, ht, (hLinkAtSpec v t (x, y) hlink).2.2.2.1⟩

  have hDirInIff : ∀ (K : List AnnTri3), (∀ t ∈ K, t ∈ S) → ∀ v x : R3,
      (x, v) ∈ annDirEdges K ↔ ∃ z : R3, (z, x) ∈ annLinkArrows K v := by
    intro K hSub v x
    rw [hLinkArrows_eq]
    simp only [annDirEdges, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hxv⟩
      obtain ⟨z, hz⟩ := hInToLinkAt t (hSub t ht) v x hxv
      exact ⟨z, t, ht, hz⟩
    · rintro ⟨z, t, ht, hlink⟩
      exact ⟨t, ht, (hLinkAtSpec v t (z, x) hlink).2.2.2.2⟩

  
  have hFilterMapComm : ∀ (v : R3) (p_tri : AnnTri3 → Bool) (q_arr : R3 × R3 → Bool)
      (L : List AnnTri3),
      (∀ t ∈ L, ∀ a : R3 × R3, linkAt v t = some a → q_arr a = p_tri t) →
      (L.filter p_tri).filterMap (linkAt v) = (L.filterMap (linkAt v)).filter q_arr := by
    intro v p_tri q_arr L
    induction L with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro hAgree
      have hTail : ∀ t' ∈ ts, ∀ a, linkAt v t' = some a → q_arr a = p_tri t' :=
        fun t' ht' => hAgree t' (List.mem_cons_of_mem t ht')
      cases hpt : p_tri t <;> cases hlk : linkAt v t
      · simp [hpt, hlk, ih hTail]
      · rename_i a
        have hqa : q_arr a = false := (hAgree t List.mem_cons_self a hlk).trans hpt
        simp [hpt, hlk, hqa, ih hTail]
      · simp [hpt, hlk, ih hTail]
      · rename_i a
        have hqa : q_arr a = true := (hAgree t List.mem_cons_self a hlk).trans hpt
        simp [hpt, hlk, hqa, ih hTail]

  let Q_v : R3 → R3 × R3 → Bool := fun v a =>
    @decide (∃ t ∈ S, P t = true ∧ linkAt v t = some a) (Classical.propDecidable _)

  have hQv_eq : ∀ (v : R3) (t : AnnTri3), t ∈ S → ∀ a : R3 × R3,
      linkAt v t = some a → Q_v v a = P t := by
    intro v t ht a hlk
    cases hPt : P t
    · dsimp only [Q_v]
      refine (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr ?_
      rintro ⟨t', ht', hPt', hlk'⟩
      have he₁ : (v, a.1) ∈ triEdges t := (hLinkAtSpec v t a hlk).2.2.2.1
      have he₂ : (v, a.1) ∈ triEdges t' := (hLinkAtSpec v t' a hlk').2.2.2.1
      have heq : t = t' := hTriUniq S hDirNodup t ht t' ht' (v, a.1) he₁ he₂
      rw [← heq, hPt] at hPt'
      cases hPt'
    · dsimp only [Q_v]
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ⟨t, ht, hPt, hlk⟩

  have hLink_lo_eq : ∀ v : R3,
      annLinkArrows S_lo v = (annLinkArrows S v).filter (Q_v v) := by
    intro v
    exact hFilterMapComm v (fun t => P t) (Q_v v) S (fun t ht a hlk => hQv_eq v t ht a hlk)

  have hLink_hi_eq : ∀ v : R3,
      annLinkArrows S_hi v = (annLinkArrows S v).filter (fun a => !Q_v v a) := by
    intro v
    exact hFilterMapComm v (fun t => !P t) (fun a => !Q_v v a) S
      (fun t ht a hlk => congrArg Bool.not (hQv_eq v t ht a hlk))

  
  have hUnmixed_lo : ∀ v ∈ annSurfVerts S_lo, v ∉ annSurfVerts S_hi →
      IsValidVertexFan (annLinkArrows S_lo v) v := by
    intro v hv_lo hv_not_hi
    have hvS : v ∈ annSurfVerts S := (hVertUnion v).mpr (Or.inl hv_lo)
    have hEq : annLinkArrows S_lo v = annLinkArrows S v := by
      rw [hLink_lo_eq, List.filter_eq_self]
      intro a ha
      rw [hLinkArrows_eq, List.mem_filterMap] at ha
      obtain ⟨t, ht, hlk⟩ := ha
      rw [hQv_eq v t ht a hlk]
      cases hPt : P t
      · exfalso
        exact hv_not_hi ((hMem_hi v).mpr ⟨t, ht, (hLinkAtSpec v t a hlk).1, hPt⟩)
      · rfl
    rw [hEq]
    exact hFans v hvS

  have hUnmixed_hi : ∀ v ∈ annSurfVerts S_hi, v ∉ annSurfVerts S_lo →
      IsValidVertexFan (annLinkArrows S_hi v) v := by
    intro v hv_hi hv_not_lo
    have hvS : v ∈ annSurfVerts S := (hVertUnion v).mpr (Or.inr hv_hi)
    have hEq : annLinkArrows S_hi v = annLinkArrows S v := by
      rw [hLink_hi_eq, List.filter_eq_self]
      intro a ha
      rw [hLinkArrows_eq, List.mem_filterMap] at ha
      obtain ⟨t, ht, hlk⟩ := ha
      rw [hQv_eq v t ht a hlk]
      cases hPt : P t
      · rfl
      · exfalso
        exact hv_not_lo ((hMem_lo v).mpr ⟨t, ht, (hLinkAtSpec v t a hlk).1, hPt⟩)
    rw [hEq]
    exact hFans v hvS

  
  have hMixedCore : ∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
      IsValidVertexFan (annLinkArrows S_lo v) v ∧
      IsValidVertexFan (annLinkArrows S_hi v) v ∧
      ∃ x : R3,
        ((v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
        ∀ x' : R3, (v, x') ∈ annDirEdges S_lo → (x', v) ∈ annDirEdges S_hi → x' = x := by
    intro v hv_lo hv_hi
    have hvS : v ∈ annSurfVerts S := (hVertUnion v).mpr (Or.inl hv_lo)
    have h1 := (hMem_lo v).mp hv_lo
    have h2 := (hMem_hi v).mp hv_hi
    obtain ⟨hNoBdry, u₁, u₂, hTwo⟩ := hMixed v hvS h1 h2
    obtain ⟨us, hus_nodup, hv_not_us, hFan_or⟩ := hFans v hvS
    
    rcases hFan_or with ⟨hk3, hPerm_cyc⟩ | ⟨hk2, hPerm_lin⟩
    · 
      let cyc := (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      have hPerm_lo : (annLinkArrows S_lo v).Perm (cyc.filter (Q_v v)) := by
        rw [hLink_lo_eq]; exact hPerm_cyc.filter (Q_v v)
      have hPerm_hi : (annLinkArrows S_hi v).Perm (cyc.filter (fun a => !Q_v v a)) := by
        rw [hLink_hi_eq]; exact hPerm_cyc.filter (fun a => !Q_v v a)
      have hNe_lo : cyc.filter (Q_v v) ≠ [] := by
        obtain ⟨t₁, ht₁, hvt₁, hPt₁⟩ := h1
        obtain ⟨a₁, ha₁⟩ := hVertToLinkAt t₁ v hvt₁
        have hmem : a₁ ∈ annLinkArrows S_lo v := by
          rw [hLinkArrows_eq, List.mem_filterMap]
          exact ⟨t₁, List.mem_filter.mpr ⟨ht₁, hPt₁⟩, ha₁⟩
        have hmem' : a₁ ∈ cyc.filter (Q_v v) := hPerm_lo.mem_iff.mp hmem
        intro hnil; rw [hnil] at hmem'; cases hmem'
      have hNe_hi : cyc.filter (fun a => !Q_v v a) ≠ [] := by
        obtain ⟨t₂, ht₂, hvt₂, hPt₂⟩ := h2
        obtain ⟨a₂, ha₂⟩ := hVertToLinkAt t₂ v hvt₂
        have hmem : a₂ ∈ annLinkArrows S_hi v := by
          rw [hLinkArrows_eq, List.mem_filterMap]
          exact ⟨t₂, List.mem_filter.mpr ⟨ht₂, by simp [hPt₂]⟩, ha₂⟩
        have hmem' : a₂ ∈ cyc.filter (fun a => !Q_v v a) := hPerm_hi.mem_iff.mp hmem
        intro hnil; rw [hnil] at hmem'; cases hmem'
      have hCycWitness : ∀ a ∈ cyc, ∃ t ∈ S,
          v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          a.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          a.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          Q_v v a = P t := by
        intro a ha_cyc
        have ha_S : a ∈ annLinkArrows S v := hPerm_cyc.mem_iff.mpr ha_cyc
        rw [hLinkArrows_eq, List.mem_filterMap] at ha_S
        obtain ⟨t, ht, hlk⟩ := ha_S
        have hsp := hLinkAtSpec v t a hlk
        exact ⟨t, ht, hsp.1, hsp.2.1, hsp.2.2.1, hQv_eq v t ht a hlk⟩
      have hTrans_v : ∀ i : Fin us.length,
          let prev := (i.val + us.length - 1) % us.length
          Q_v v (us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)), us[i.val]'i.isLt) ≠
            Q_v v (us[i.val]'i.isLt,
              us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) →
          us[i.val]'i.isLt = u₁ ∨ us[i.val]'i.isLt = u₂ := by
        intro i prev hNeQ
        have h_prev_lt : prev < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        let a_prev : R3 × R3 := (us[prev]'h_prev_lt, us[i.val]'i.isLt)
        let a_curr : R3 × R3 :=
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        have ha_prev_mem : a_prev ∈ cyc := by
          refine List.mem_map.mpr ⟨⟨prev, h_prev_lt⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl (hGetCongr us _ _ ?_)
          exact hModPrevSucc us.length i.val hk3 i.isLt
        have ha_curr_mem : a_curr ∈ cyc :=
          List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩
        obtain ⟨t_p, ht_p, hv_p, _, hx_p, hQ_p⟩ := hCycWitness a_prev ha_prev_mem
        obtain ⟨t_c, ht_c, hv_c, hx_c, _, hQ_c⟩ := hCycWitness a_curr ha_curr_mem
        have hne_v : us[i.val]'i.isLt ≠ v := by
          intro heq
          exact hv_not_us (heq ▸ List.getElem_mem _)
        change Q_v v a_prev ≠ Q_v v a_curr at hNeQ
        cases hQp_val : Q_v v a_prev <;> cases hQc_val : Q_v v a_curr
        · exact absurd (hQp_val.trans hQc_val.symm) hNeQ
        · exact hTwo _ hne_v
            ⟨t_c, ht_c, hv_c, hx_c, hQ_c.symm.trans hQc_val⟩
            ⟨t_p, ht_p, hv_p, hx_p, hQ_p.symm.trans hQp_val⟩
        · exact hTwo _ hne_v
            ⟨t_p, ht_p, hv_p, hx_p, hQ_p.symm.trans hQp_val⟩
            ⟨t_c, ht_c, hv_c, hx_c, hQ_c.symm.trans hQc_val⟩
        · exact absurd (hQp_val.trans hQc_val.symm) hNeQ
      obtain ⟨hFan_cyc_lo, hFan_cyc_hi, x, ⟨hx_lo_cyc, hx_hi_cyc⟩, hUniq_cyc⟩ :=
        hCycSplit v u₁ u₂ us (Q_v v) hus_nodup hv_not_us hk3 hNe_lo hNe_hi hTrans_v
      have hTransferFan : ∀ {L₁ L₂ : List (R3 × R3)},
          L₁.Perm L₂ → IsValidVertexFan L₂ v → IsValidVertexFan L₁ v := by
        rintro L₁ L₂ hP ⟨ws, hws_nd, hv_ws, hOr⟩
        refine ⟨ws, hws_nd, hv_ws, ?_⟩
        rcases hOr with ⟨h3, hP'⟩ | ⟨h2, hP'⟩
        · exact Or.inl ⟨h3, hP.trans hP'⟩
        · exact Or.inr ⟨h2, hP.trans hP'⟩
      have hSub_lo_S : ∀ t ∈ S_lo, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1
      have hSub_hi_S : ∀ t ∈ S_hi, t ∈ S := fun _ ht => (List.mem_filter.mp ht).1
      have hIffOut_lo : ∀ w : R3,
          (v, w) ∈ annDirEdges S_lo ↔ ∃ y : R3, (w, y) ∈ cyc.filter (Q_v v) := by
        intro w
        rw [hDirOutIff S_lo hSub_lo_S v w]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, hPerm_lo.mem_iff.mp hy⟩,
               fun ⟨y, hy⟩ => ⟨y, hPerm_lo.mem_iff.mpr hy⟩⟩
      have hIffIn_hi : ∀ w : R3,
          (w, v) ∈ annDirEdges S_hi ↔ ∃ z : R3, (z, w) ∈ cyc.filter (fun a => !Q_v v a) := by
        intro w
        rw [hDirInIff S_hi hSub_hi_S v w]
        exact ⟨fun ⟨z, hz⟩ => ⟨z, hPerm_hi.mem_iff.mp hz⟩,
               fun ⟨z, hz⟩ => ⟨z, hPerm_hi.mem_iff.mpr hz⟩⟩
      refine ⟨hTransferFan hPerm_lo hFan_cyc_lo,
              hTransferFan hPerm_hi hFan_cyc_hi,
              x, ⟨⟨(hIffOut_lo x).mpr hx_lo_cyc, (hIffIn_hi x).mpr hx_hi_cyc⟩, ?_⟩⟩
      intro x' hx'_lo hx'_hi
      exact hUniq_cyc x' ((hIffOut_lo x').mp hx'_lo) ((hIffIn_hi x').mp hx'_hi)
    · 
      exfalso
      let u₀ : R3 := us[0]'(by omega)
      let u₁' : R3 := us[1]'(by omega)
      have hmem_lin : (u₀, u₁') ∈ annLinkArrows S v := by
        refine hPerm_lin.mem_iff.mpr ?_
        exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
      have h_out : (v, u₀) ∈ annDirEdges S :=
        (hDirOutIff S (fun _ h => h) v u₀).mpr ⟨u₁', hmem_lin⟩
      have h_not_in : (u₀, v) ∉ annDirEdges S := by
        intro h_in
        obtain ⟨z, hz⟩ := (hDirInIff S (fun _ h => h) v u₀).mp h_in
        have hz_lin := hPerm_lin.mem_iff.mp hz
        obtain ⟨j, _, hj_eq⟩ := List.mem_map.mp hz_lin
        have hu_eq : us[j.val + 1]'(by omega) = u₀ := congrArg Prod.snd hj_eq
        have hidx : j.val + 1 = 0 := (hus_nodup.getElem_inj_iff).mp hu_eq
        omega
      exact hNoBdry u₀ ((hMemBdry S (v, u₀)).mpr ⟨h_out, h_not_in⟩)

  
  have hSurf_lo : IsOrientedTriSurf2 S_lo := by
    refine ⟨hNodup_lo, hDirNodup_lo,
      fun t ht => hNonColl t (List.mem_filter.mp ht).1,
      fun t₁ ht₁ t₂ ht₂ => hConform t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1,
      ?_⟩
    intro v hv_lo
    by_cases hv_hi : v ∈ annSurfVerts S_hi
    · exact (hMixedCore v hv_lo hv_hi).1
    · exact hUnmixed_lo v hv_lo hv_hi

  have hSurf_hi : IsOrientedTriSurf2 S_hi := by
    refine ⟨hNodup_hi, hDirNodup_hi,
      fun t ht => hNonColl t (List.mem_filter.mp ht).1,
      fun t₁ ht₁ t₂ ht₂ => hConform t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1,
      ?_⟩
    intro v hv_hi
    by_cases hv_lo : v ∈ annSurfVerts S_lo
    · exact (hMixedCore v hv_lo hv_hi).2.1
    · exact hUnmixed_hi v hv_hi hv_lo

  
  have hLenS : S.length = S_lo.length + S_hi.length := by
    have hGen : ∀ L : List AnnTri3,
        L.length = (L.filter (fun t => P t)).length + (L.filter (fun t => !P t)).length := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih => cases hPt : P t <;> simp [hPt] <;> omega
    exact hGen S

  let V_S : Finset R3 := (annSurfVerts S).toFinset
  let V_lo : Finset R3 := (annSurfVerts S_lo).toFinset
  let V_hi : Finset R3 := (annSurfVerts S_hi).toFinset
  let V_seam : Finset R3 := V_lo ∩ V_hi

  have hCardVerts : ∀ K : List AnnTri3, (annSurfVerts K).toFinset.card = (annSurfVerts K).length := by
    intro K
    exact List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)

  have hV_union : V_lo ∪ V_hi = V_S := by
    ext v
    simp only [V_lo, V_hi, V_S, Finset.mem_union, List.mem_toFinset]
    exact (hVertUnion v).symm

  have hLenVerts :
      (annSurfVerts S).length + V_seam.card =
      (annSurfVerts S_lo).length + (annSurfVerts S_hi).length := by
    rw [← hCardVerts S, ← hCardVerts S_lo, ← hCardVerts S_hi]
    change V_S.card + (V_lo ∩ V_hi).card = V_lo.card + V_hi.card
    rw [← hV_union]
    exact Finset.card_union_add_card_inter V_lo V_hi

  let D_lo : Finset (R3 × R3) := (annDirEdges S_lo).toFinset
  let D_hi : Finset (R3 × R3) := (annDirEdges S_hi).toFinset
  let B : Finset (R3 × R3) := (annBdryEdges S).toFinset
  let B_lo : Finset (R3 × R3) := (annBdryEdges S_lo).toFinset
  let B_hi : Finset (R3 × R3) := (annBdryEdges S_hi).toFinset
  let E_lo_hi : Finset (R3 × R3) := D_lo.filter fun e => (e.2, e.1) ∈ D_hi
  let E_hi_lo : Finset (R3 × R3) := D_hi.filter fun e => (e.2, e.1) ∈ D_lo

  have hBlo_eq : B_lo = B.filter (fun e => e ∈ D_lo) ∪ E_lo_hi := by
    ext e
    simp only [B_lo, B, D_lo, D_hi, E_lo_hi, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
    exact hBdry_lo e

  have hBhi_eq : B_hi = B.filter (fun e => e ∈ D_hi) ∪ E_hi_lo := by
    ext e
    simp only [B_hi, B, D_lo, D_hi, E_hi_lo, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
    exact hBdry_hi e

  have hDisj_Blo : Disjoint (B.filter (fun e => e ∈ D_lo)) E_lo_hi := by
    rw [Finset.disjoint_left]
    intro e heB heE
    simp only [B, D_lo, D_hi, E_lo_hi, Finset.mem_filter, List.mem_toFinset] at heB heE
    exact ((hMemBdry S e).mp heB.1).2 ((hDirPart (e.2, e.1)).mpr (Or.inr heE.2))

  have hDisj_Bhi : Disjoint (B.filter (fun e => e ∈ D_hi)) E_hi_lo := by
    rw [Finset.disjoint_left]
    intro e heB heE
    simp only [B, D_lo, D_hi, E_hi_lo, Finset.mem_filter, List.mem_toFinset] at heB heE
    exact ((hMemBdry S e).mp heB.1).2 ((hDirPart (e.2, e.1)).mpr (Or.inl heE.2))

  have hB_filt_hi : B.filter (fun e => e ∈ D_hi) = B.filter (fun e => e ∉ D_lo) := by
    refine Finset.filter_congr ?_
    intro e heB
    simp only [B, D_lo, D_hi, List.mem_toFinset] at heB ⊢
    have heS : e ∈ annDirEdges S := ((hMemBdry S e).mp heB).1
    constructor
    · intro he_hi he_lo
      exact hDisjDir e he_lo he_hi
    · intro hnot_lo
      rcases (hDirPart e).mp heS with he_lo | he_hi
      · exact absurd he_lo hnot_lo
      · exact he_hi

  have hCard_E_swap : E_lo_hi.card = E_hi_lo.card := by
    refine Finset.card_nbij Prod.swap ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, E_lo_hi, E_hi_lo, Finset.mem_filter] at he ⊢
      exact ⟨he.2, he.1⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h; rfl
    · intro e he
      simp only [Set.mem_image, Finset.mem_coe, E_lo_hi, E_hi_lo, Finset.mem_filter] at he ⊢
      exact ⟨e.swap, ⟨he.2, he.1⟩, Prod.swap_swap e⟩

  have hLenBdry :
      (annBdryEdges S_lo).length + (annBdryEdges S_hi).length =
      (annBdryEdges S).length + 2 * E_lo_hi.card := by
    have hcS : B.card = (annBdryEdges S).length :=
      List.toFinset_card_of_nodup (hDirNodup.filter _)
    have hcLo : B_lo.card = (annBdryEdges S_lo).length :=
      List.toFinset_card_of_nodup (hDirNodup_lo.filter _)
    have hcHi : B_hi.card = (annBdryEdges S_hi).length :=
      List.toFinset_card_of_nodup (hDirNodup_hi.filter _)
    rw [← hcLo, ← hcHi, ← hcS, hBlo_eq, hBhi_eq,
        Finset.card_union_of_disjoint hDisj_Blo,
        Finset.card_union_of_disjoint hDisj_Bhi,
        hB_filt_hi, ← hCard_E_swap]
    have hBsum := Finset.card_filter_add_card_filter_not (s := B) (p := fun e => e ∈ D_lo)
    omega

  have hDirVerts : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K → e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
    intro K e he
    obtain ⟨t, ht, het⟩ := List.mem_flatMap.mp he
    rw [hMemVerts, hMemVerts]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl
    · exact ⟨⟨t, ht, by simp⟩, ⟨t, ht, by simp⟩⟩
    · exact ⟨⟨t, ht, by simp⟩, ⟨t, ht, by simp⟩⟩
    · exact ⟨⟨t, ht, by simp⟩, ⟨t, ht, by simp⟩⟩

  have hCardSeam : E_lo_hi.card = V_seam.card := by
    refine Finset.card_nbij Prod.fst ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, E_lo_hi, V_seam, V_lo, V_hi, D_lo, D_hi,
        Finset.mem_filter, Finset.mem_inter, List.mem_toFinset] at he ⊢
      exact ⟨(hDirVerts S_lo e he.1).1, (hDirVerts S_hi (e.2, e.1) he.2).2⟩
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, E_lo_hi, D_lo, D_hi, Finset.mem_filter,
        List.mem_toFinset] at he₁ he₂
      have hv_lo : e₁.1 ∈ annSurfVerts S_lo := (hDirVerts S_lo e₁ he₁.1).1
      have hv_hi : e₁.1 ∈ annSurfVerts S_hi := (hDirVerts S_hi (e₁.2, e₁.1) he₁.2).2
      obtain ⟨x, _, hUniq⟩ := (hMixedCore e₁.1 hv_lo hv_hi).2.2
      have hx1 : e₁.2 = x := hUniq e₁.2 he₁.1 he₁.2
      have he₂_1 : (e₁.1, e₂.2) ∈ annDirEdges S_lo := by rw [heq]; exact he₂.1
      have he₂_2 : (e₂.2, e₁.1) ∈ annDirEdges S_hi := by rw [heq]; exact he₂.2
      have hx2 : e₂.2 = x := hUniq e₂.2 he₂_1 he₂_2
      exact Prod.ext heq (hx1.trans hx2.symm)
    · intro v hv
      simp only [Set.mem_image, Finset.mem_coe, V_seam, V_lo, V_hi, E_lo_hi, D_lo, D_hi,
        Finset.mem_inter, Finset.mem_filter, List.mem_toFinset] at hv ⊢
      obtain ⟨x, ⟨hvx_lo, hxv_hi⟩, _⟩ := (hMixedCore v hv.1 hv.2).2.2
      exact ⟨(v, x), ⟨hvx_lo, hxv_hi⟩, rfl⟩

  have hChi : annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi := by
    unfold annNegTwoChi
    omega

  exact ⟨hSurf_lo, hSurf_hi, hChi,
    fun v hv_lo hv_hi =>
      let ⟨x, hx, _⟩ := (hMixedCore v hv_lo hv_hi).2.2
      ⟨x, hx⟩,
    hBdry_lo, hBdry_hi⟩

