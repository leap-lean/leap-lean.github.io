import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part82

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem saddle_level_innermost_cycle_ear_surgery (K : List (R3 × R3 × R3)) (e_dir : R3)
    (hSphere : IsPoly2Sphere K)
    (hGen : IsGenericHeightDir K e_dir)
    (hPos : 0 < sphereSaddleMult K e_dir) :
    ∃ (U₁_plus U₂_plus U₁_trim U₂_trim D_elev D_dep : List (R3 × R3 × R3))
      (V_γ_hi V_γ_lo : List R3)
      (Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3)
      (q₀ : R3),
      IsPoly2Sphere (U₁_trim ++ D_elev) ∧
      IsGenericHeightDir (U₁_trim ++ D_elev) e_dir ∧
      Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₁_trim ++ D_elev) e_dir) (sphereComplexity K e_dir) ∧
      IsPoly2Sphere (U₂_trim ++ D_dep) ∧
      IsGenericHeightDir (U₂_trim ++ D_dep) e_dir ∧
      Prod.Lex (· < ·) (· < ·) (sphereComplexity (U₂_trim ++ D_dep) e_dir) (sphereComplexity K e_dir) ∧
      surfCarrier K = surfCarrier U₁_plus ∪ surfCarrier U₂_trim ∧
      surfCarrier K = surfCarrier U₂_plus ∪ surfCarrier U₁_trim ∧
      IsPoly2Sphere (U₁_plus ++ U₂_trim) ∧
      IsPoly2Sphere (U₁_plus ++ D_dep) ∧
      SegmentSimple V_γ_lo ∧
      surfCarrier U₁_plus ∩ surfCarrier U₂_trim = plEdgeUnion V_γ_lo ∧
      surfCarrier U₁_plus ∩ surfCarrier D_dep = plEdgeUnion V_γ_lo ∧
      surfCarrier D_dep ∩ surfCarrier U₂_trim = plEdgeUnion V_γ_lo ∧
      (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo).Nonempty ∧
      IsPreconnected (surfCarrier U₁_plus \ plEdgeUnion V_γ_lo) ∧
      IsPreconnected (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo) ∧
      (surfCarrier D_dep \ plEdgeUnion V_γ_lo).Nonempty ∧
      IsPreconnected (surfCarrier D_dep \ plEdgeUnion V_γ_lo) ∧
      IsPoly2Sphere (U₂_plus ++ U₁_trim) ∧
      IsPoly2Sphere (U₂_plus ++ D_elev) ∧
      SegmentSimple V_γ_hi ∧
      surfCarrier U₂_plus ∩ surfCarrier U₁_trim = plEdgeUnion V_γ_hi ∧
      surfCarrier U₂_plus ∩ surfCarrier D_elev = plEdgeUnion V_γ_hi ∧
      surfCarrier D_elev ∩ surfCarrier U₁_trim = plEdgeUnion V_γ_hi ∧
      (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi).Nonempty ∧
      IsPreconnected (surfCarrier U₂_plus \ plEdgeUnion V_γ_hi) ∧
      IsPreconnected (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∧
      (surfCarrier D_elev \ plEdgeUnion V_γ_hi).Nonempty ∧
      IsPreconnected (surfCarrier D_elev \ plEdgeUnion V_γ_hi) ∧
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv ∧
      Φ₁ '' surfCarrier (U₁_trim ++ D_elev) = surfCarrier (U₁_plus ++ D_dep) ∧
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv ∧
      Φ₂ '' surfCarrier (U₂_trim ++ D_dep) = surfCarrier (U₂_plus ++ D_elev) ∧
      (∀ y ∈ (surfCarrier K \ ((surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo))) ∪
          surfCarrier D_elev ∪ surfCarrier D_dep,
        y = q₀ ∨ ∃ z ∈ (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo), ‖y - q₀‖ < ‖z - q₀‖) :=
by
  classical
  
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c).ofLp 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c).ofLp 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c).ofLp 2 = c := fun _ _ _ => rfl
  have hNormVert : ‖eVertical‖ = 1 := by
    have hsq : ‖eVertical‖ ^ 2 = ∑ i : Fin 3, ‖eVertical.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) eVertical
    rw [Fin.sum_univ_three] at hsq
    have hsq1 : ‖eVertical‖ ^ 2 = 1 := by
      dsimp only [eVertical] at hsq ⊢
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hMk0, hMk1, hMk2,
          abs_zero, abs_one] at hsq
      linarith
    have hnn : 0 ≤ ‖eVertical‖ := norm_nonneg _
    nlinarith
  have hInnerVert : ∀ x : R3, inner ℝ eVertical x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    dsimp only [eVertical]
    rw [hMk0, hMk1, hMk2]
    simp
  have hEmbed2 : ∀ (z : ℝ) (p : ℝ × ℝ), (embedXYAtZ z p) 2 = z := fun _ _ => rfl
  have hProjEmbed : ∀ (z : ℝ) (p : ℝ × ℝ), projXY (embedXYAtZ z p) = p := by
    intro z p
    ext <;> rfl
  have hEmbedProj : ∀ (z : ℝ) (y : R3), y 2 = z → embedXYAtZ z (projXY y) = y := by
    intro z y hy
    ext i
    fin_cases i <;> simp [embedXYAtZ, projXY, hMk0, hMk1, hMk2, hy]
  have hCarrierAppend : ∀ A B : List (R3 × R3 × R3),
      surfCarrier (A ++ B) = surfCarrier A ∪ surfCarrier B := by
    intro A B
    ext x
    simp only [surfCarrier, Set.mem_iUnion, Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨t, htA | htB, hx⟩
      · exact Or.inl ⟨t, htA, hx⟩
      · exact Or.inr ⟨t, htB, hx⟩
    · rintro (⟨t, htA, hx⟩ | ⟨t, htB, hx⟩)
      · exact ⟨t, Or.inl htA, hx⟩
      · exact ⟨t, Or.inr htB, hx⟩

  have hExistsU : ∃ U : R3 →ₗ[ℝ] R3,
      (∀ x : R3, U (U x) = x) ∧
      (∀ x y : R3, inner ℝ (U x) (U y) = inner ℝ x y) ∧
      (∀ x : R3, ‖U x‖ = ‖x‖) ∧
      U e_dir = eVertical := by
    by_cases hEqDir : e_dir = eVertical
    · refine ⟨LinearMap.id, (fun _ => rfl), (fun _ _ => rfl), (fun _ => rfl), ?_⟩
      simpa using hEqDir
    · let d : R3 := e_dir - eVertical
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hEqDir
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      have hd_norm_ne : ‖d‖ ≠ 0 := ne_of_gt hd_pos
      obtain ⟨w, hw_def, hw_inner⟩ : ∃ w : R3, w = ‖d‖⁻¹ • d ∧ inner ℝ w w = 1 := by
        refine ⟨‖d‖⁻¹ • d, rfl, ?_⟩
        rw [real_inner_self_eq_norm_sq, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hd_pos)),
            inv_mul_cancel₀ hd_norm_ne, one_pow]
      let U : R3 →ₗ[ℝ] R3 := {
        toFun := fun x => x - (2 * inner ℝ w x) • w
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_smul]
          abel
        map_smul' := fun r x => by
          rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
          congr 1
          congr 1
          ring
      }
      have hU_apply : ∀ x : R3, U x = x - (2 * inner ℝ w x) • w := fun _ => rfl
      have hU_inner : ∀ x y : R3, inner ℝ (U x) (U y) = inner ℝ x y := by
        intro x y
        rw [hU_apply, hU_apply, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_comm w x, hw_inner]
        ring
      have hU_norm : ∀ x : R3, ‖U x‖ = ‖x‖ := by
        intro x
        have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hU_inner]
        have h1 : 0 ≤ ‖U x‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x‖ := norm_nonneg _
        nlinarith
      refine ⟨U, ?_, hU_inner, hU_norm, ?_⟩
      · intro x
        rw [hU_apply (U x), hU_apply x, inner_sub_right, real_inner_smul_right, hw_inner]
        have hsc : 2 * (inner ℝ w x - 2 * inner ℝ w x * 1) = -(2 * inner ℝ w x) := by ring
        rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
      · rw [hU_apply]
        have hd_sq : ‖d‖ ^ 2 = 2 * inner ℝ d e_dir := by
          have hns : ‖d‖ ^ 2 = ‖e_dir‖ ^ 2 - 2 * inner ℝ e_dir eVertical + ‖eVertical‖ ^ 2 :=
            norm_sub_sq_real e_dir eVertical
          have hid : inner ℝ d e_dir = inner ℝ e_dir e_dir - inner ℝ eVertical e_dir := by
            dsimp only [d]
            exact inner_sub_left e_dir eVertical e_dir
          rw [real_inner_self_eq_norm_sq, real_inner_comm e_dir eVertical] at hid
          rw [hGen.1, hNormVert] at hns
          rw [hGen.1] at hid
          linarith
        have hw_e : 2 * inner ℝ w e_dir = ‖d‖ := by
          rw [hw_def, real_inner_smul_left]
          calc 2 * (‖d‖⁻¹ * inner ℝ d e_dir)
              = ‖d‖⁻¹ * (2 * inner ℝ d e_dir) := by ring
            _ = ‖d‖⁻¹ * ‖d‖ ^ 2 := by rw [← hd_sq]
            _ = ‖d‖ := by
                rw [sq, ← mul_assoc, inv_mul_cancel₀ hd_norm_ne, one_mul]
        have hsm : (2 * inner ℝ w e_dir) • w = d := by
          rw [hw_e, hw_def, smul_smul, mul_inv_cancel₀ hd_norm_ne, one_smul]
        rw [hsm]
        dsimp only [d]
        abel

  obtain ⟨U, hU_invol, hU_inner, hU_norm, hU_dir⟩ := hExistsU
  have hU_vert : U eVertical = e_dir := by
    rw [← hU_dir, hU_invol]
  have hU_inj : Function.Injective U := Function.LeftInverse.injective hU_invol
  have hU_cont : Continuous U := U.continuous_of_finiteDimensional
  have hU_img_inv : ∀ S : Set R3, U '' (U '' S) = S := by
    intro S
    rw [Set.image_image]
    simp [hU_invol]
  have hCompPL := global_pl_comp_arrangement_and_hull_push.1
  have hSplitCube := global_pl_comp_arrangement_and_hull_push.2.1
  have hPL_U : IsGlobalPLHomeoR3 U U := by
    refine ⟨hU_cont, hU_cont, hU_invol, hU_invol, fun R hR => ?_⟩
    obtain ⟨cells, hPart, _⟩ := hSplitCube R hR []
    have hPA : IsPiecewiseAffineMapOn (closedCube3 R) U :=
      ⟨hU_cont.continuousOn, cells, hPart, fun _ _ => ⟨U.toAffineMap, fun _ _ => rfl⟩⟩
    exact ⟨hPA, hPA⟩

  let mapTri : R3 × R3 × R3 → R3 × R3 × R3 := fun t => (U t.1, U t.2.1, U t.2.2)
  have hMapTri_invol : ∀ t : R3 × R3 × R3, mapTri (mapTri t) = t := by
    rintro ⟨a, b, c⟩
    simp [mapTri, hU_invol]
  have hMapList_invol : ∀ M : List (R3 × R3 × R3), (M.map mapTri).map mapTri = M := by
    intro M
    induction M with
    | nil => rfl
    | cons t ts ih => simp [hMapTri_invol, ih]
  have hU_seg : ∀ a b : R3, U '' segment ℝ a b = segment ℝ (U a) (U b) := by
    intro a b
    rw [← convexHull_pair, ← convexHull_pair, U.image_convexHull, Set.image_pair]
  have hU_verts : ∀ t : R3 × R3 × R3, surfTriVerts (mapTri t) = U '' surfTriVerts t := by
    intro t
    simp [surfTriVerts, mapTri, Set.image_insert_eq, Set.image_singleton]
  have hU_hull : ∀ t : R3 × R3 × R3, surfTriHull (mapTri t) = U '' surfTriHull t := by
    intro t
    simp [surfTriHull, hU_verts, ← U.image_convexHull]
  have hU_edges : ∀ t : R3 × R3 × R3, surfTriEdges (mapTri t) = U '' surfTriEdges t := by
    intro t
    simp only [surfTriEdges, mapTri, Set.image_union, hU_seg]
  have hU_open : ∀ t : R3 × R3 × R3, surfTriOpen (mapTri t) = U '' surfTriOpen t := by
    intro t
    simp only [surfTriOpen, hU_hull, hU_edges, Set.image_sdiff hU_inj]
  have hU_carrier : ∀ M : List (R3 × R3 × R3), surfCarrier (M.map mapTri) = U '' surfCarrier M := by
    intro M
    ext y
    simp only [surfCarrier, Set.mem_iUnion, List.mem_map, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
      rw [hU_hull] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
    · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
      refine ⟨mapTri t, ⟨t, ht, rfl⟩, ?_⟩
      rw [hU_hull]
      exact Set.mem_image_of_mem _ hx
  have hU_plEdge : ∀ V : List R3, plEdgeUnion (V.map U) = U '' plEdgeUnion V := by
    intro V
    ext y
    simp only [plEdgeUnion, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, hy⟩
      have hi : i.val < V.length := by simpa using i.isLt
      have hn : (i.val + 1) % V.length < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
      have hseg : y ∈ U '' segment ℝ (V[i.val]'hi) (V[(i.val + 1) % V.length]'hn) := by
        rw [hU_seg]
        simpa [List.length_map, List.getElem_map] using hy
      rcases hseg with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨⟨i.val, hi⟩, hx⟩, rfl⟩
    · rintro ⟨x, ⟨i, hx⟩, rfl⟩
      have hi_map : i.val < (V.map U).length := by simp
      refine ⟨⟨i.val, hi_map⟩, ?_⟩
      have hmem : U x ∈ segment ℝ (U (V[i.val]'i.isLt))
          (U (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
        rw [← hU_seg]
        exact Set.mem_image_of_mem _ hx
      simpa [List.length_map, List.getElem_map] using hmem
  have hU_collinear_imp : ∀ S : Set R3, Collinear ℝ S → Collinear ℝ (U '' S) := by
    intro S hCol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol ⊢
    obtain ⟨p₀, v, hS⟩ := hCol
    refine ⟨U p₀, U v, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := hS x hx
    exact ⟨r, by simp [vadd_eq_add]⟩
  have hU_conf : ∀ M : List (R3 × R3 × R3),
      IsConformingTriList M → IsConformingTriList (M.map mapTri) := by
    intro M ⟨hNe, hNonCol, hPairDisj, hInter⟩
    refine ⟨by simpa using hNe, ?_, ?_, ?_⟩
    · intro t' ht' hCol
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      apply hNonCol t ht
      rw [hU_verts] at hCol
      have hCol' := hU_collinear_imp _ hCol
      rwa [hU_img_inv] at hCol'
    · rw [List.pairwise_map]
      refine hPairDisj.imp ?_
      intro t₁ t₂ hDisj
      rw [hU_open, hU_open, Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hx12 : x₁ = x₂ := hU_inj hEq.symm
      exact Set.disjoint_left.mp hDisj hx₁ (hx12 ▸ hx₂)
    · intro t₁' ht₁' t₂' ht₂'
      rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
      rw [hU_hull, hU_hull, ← Set.image_inter hU_inj, hInter t₁ ht₁ t₂ ht₂,
          U.image_convexHull, Set.image_inter hU_inj, hU_verts, hU_verts]
  have hU_sphere : ∀ M : List (R3 × R3 × R3),
      IsPoly2Sphere M → IsPoly2Sphere (M.map mapTri) := by
    rintro M ⟨hConf, domTris, f, hDomConf, hDomCarr, hContF, hInjF, hAffF, hImgF⟩
    refine ⟨hU_conf M hConf, domTris, U ∘ f, hDomConf, hDomCarr,
      hU_cont.comp_continuousOn hContF, hU_inj.comp_injOn hInjF, ?_, ?_⟩
    · intro d hd
      obtain ⟨A, hA⟩ := hAffF d hd
      exact ⟨U.toAffineMap.comp A, fun x hx => congrArg U (hA hx)⟩
    · rw [Set.image_comp, hImgF, hU_carrier]
  have hU_segSimple : ∀ V : List R3, SegmentSimple V → SegmentSimple (V.map U) := by
    rintro V ⟨hLen, hNe, hAdj, hDisj⟩
    refine ⟨by simpa using hLen, ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < V.length := by simpa using i.isLt
      intro hEq
      have hEq' : U (V[i.val]'hi) =
          U (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
        simpa [List.length_map, List.getElem_map] using hEq
      exact hNe ⟨i.val, hi⟩ (hU_inj hEq')
    · intro i
      have hi : i.val < V.length := by simpa using i.isLt
      intro y hy
      have hy' : y ∈ (U '' segment ℝ (V[i.val]'hi)
            (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))) ∩
          (U '' segment ℝ (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
            (V[(i.val + 2) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))) := by
        rw [hU_seg, hU_seg]
        simpa [List.length_map, List.getElem_map] using hy
      rw [← Set.image_inter hU_inj] at hy'
      have hy_sub := Set.image_mono (hAdj ⟨i.val, hi⟩) hy'
      simpa [List.length_map, List.getElem_map] using hy_sub
    · intro i j hij hij1 hji1
      have hi : i.val < V.length := by simpa using i.isLt
      have hj : j.val < V.length := by simpa using j.isLt
      have hij1' : (i.val + 1) % V.length ≠ j.val := by simpa using hij1
      have hji1' : (j.val + 1) % V.length ≠ i.val := by simpa using hji1
      have hD := hDisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hij1' hji1'
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hy₁' : y ∈ U '' segment ℝ (V[i.val]'hi)
          (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
        rw [hU_seg]
        simpa [List.length_map, List.getElem_map] using hy₁
      have hy₂' : y ∈ U '' segment ℝ (V[j.val]'hj)
          (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))) := by
        rw [hU_seg]
        simpa [List.length_map, List.getElem_map] using hy₂
      rcases hy₁' with ⟨x₁, hx₁, rfl⟩
      rcases hy₂' with ⟨x₂, hx₂, hEq⟩
      have hx12 : x₁ = x₂ := hU_inj hEq.symm
      exact Set.disjoint_left.mp hD hx₁ (hx12 ▸ hx₂)

  have hFlatMapU : ∀ M : List (R3 × R3 × R3),
      (M.map mapTri).flatMap surfTriVertList = (M.flatMap surfTriVertList).map U := by
    intro M
    induction M with
    | nil => rfl
    | cons t ts ih => simp [surfTriVertList, mapTri, ih]
  have hDecTrue : ∀ {P_prop : Prop} (dP : Decidable P_prop), P_prop → @decide P_prop dP = true := by
    intro P_prop dP h
    cases dP with
    | isTrue _ => rfl
    | isFalse hn => exact absurd h hn
  have hDecFalse : ∀ {P_prop : Prop} (dP : Decidable P_prop), ¬ P_prop → @decide P_prop dP = false := by
    intro P_prop dP hn
    cases dP with
    | isTrue h => exact absurd h hn
    | isFalse _ => rfl
  have hNotDecTrue : ∀ {P_prop : Prop} (dP : Decidable P_prop), ¬ P_prop → ¬ (@decide P_prop dP = true) := by
    intro P_prop dP hn hEq
    rw [hDecFalse dP hn] at hEq
    cases hEq
  have hOfDecTrue : ∀ {P_prop : Prop} {dP : Decidable P_prop}, @decide P_prop dP = true → P_prop := by
    intro P_prop dP h
    cases dP with
    | isTrue hp => exact hp
    | isFalse _ => cases h
  have hDecideEq : ∀ (P Q : Prop) (dP : Decidable P) (dQ : Decidable Q),
      (P ↔ Q) → @decide P dP = @decide Q dQ := by
    intro P Q dP dQ hPQ
    by_cases h : P
    · rw [hDecTrue dP h, hDecTrue dQ (hPQ.mp h)]
    · rw [hDecFalse dP h, hDecFalse dQ (fun hq => h (hPQ.mpr hq))]
  have hU_gen : ∀ (M : List (R3 × R3 × R3)) (e₁ e₂ : R3),
      U e₁ = e₂ → IsGenericHeightDir M e₁ → IsGenericHeightDir (M.map mapTri) e₂ := by
    intro M e₁ e₂ hUe ⟨hNorm, hGenM⟩
    refine ⟨by rw [← hUe, hU_norm]; exact hNorm, ?_⟩
    intro u' hu' v' hv' hEqIn
    rw [hFlatMapU, List.mem_map] at hu' hv'
    rcases hu' with ⟨u, hu, rfl⟩
    rcases hv' with ⟨v, hv, rfl⟩
    rw [← hUe, hU_inner, hU_inner] at hEqIn
    rw [hGenM u hu v hv hEqIn]
  have hU_midCount : ∀ (M : List (R3 × R3 × R3)) (e₁ e₂ : R3) (v : R3),
      U e₁ = e₂ → surfMidTriCount (M.map mapTri) e₂ (U v) = surfMidTriCount M e₁ v := by
    intro M e₁ e₂ v hUe
    dsimp only [surfMidTriCount]
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro t _
    apply hDecideEq
    have hL : surfTriVertList (mapTri t) = (surfTriVertList t).map U := rfl
    rw [hL]
    constructor
    · rintro ⟨hv, ⟨u', hu', hlt_u⟩, ⟨w', hw', hlt_w⟩⟩
      rcases List.mem_map.mp hv with ⟨v₀, hv₀, hv_eq⟩
      have hv₀_eq : v₀ = v := hU_inj hv_eq
      rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
      rw [← hUe, hU_inner, hU_inner] at hlt_u hlt_w
      exact ⟨hv₀_eq ▸ hv₀, ⟨u, hu, hlt_u⟩, ⟨w, hw, hlt_w⟩⟩
    · rintro ⟨hv, ⟨u, hu, hlt_u⟩, ⟨w, hw, hlt_w⟩⟩
      refine ⟨List.mem_map_of_mem hv, ⟨U u, List.mem_map_of_mem hu, ?_⟩,
        ⟨U w, List.mem_map_of_mem hw, ?_⟩⟩
      · rwa [← hUe, hU_inner, hU_inner]
      · rwa [← hUe, hU_inner, hU_inner]
  have hU_vertFinset : ∀ (M : List (R3 × R3 × R3)) (y : R3),
      y ∈ surfVertFinset (M.map mapTri) ↔ ∃ v ∈ surfVertFinset M, U v = y := by
    intro M y
    let _ := Classical.decEq R3
    simp only [surfVertFinset, List.mem_toFinset, hFlatMapU, List.mem_map]
  have hU_saddleMem : ∀ (M : List (R3 × R3 × R3)) (e₁ e₂ : R3),
      U e₁ = e₂ → ∀ y : R3,
        y ∈ surfSaddleFinset (M.map mapTri) e₂ ↔ ∃ v ∈ surfSaddleFinset M e₁, U v = y := by
    intro M e₁ e₂ hUe y
    simp only [surfSaddleFinset, Finset.mem_filter, hU_vertFinset]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h4⟩
      rw [hU_midCount M e₁ e₂ v hUe] at h4
      exact ⟨v, ⟨hv, h4⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h4⟩, rfl⟩
      rw [hU_midCount M e₁ e₂ v hUe]
      exact ⟨⟨v, hv, rfl⟩, h4⟩
  have hU_saddleMult : ∀ (M : List (R3 × R3 × R3)) (e₁ e₂ : R3),
      U e₁ = e₂ → sphereSaddleMult (M.map mapTri) e₂ = sphereSaddleMult M e₁ := by
    intro M e₁ e₂ hUe
    let _ := Classical.decEq R3
    have hSetEq : surfSaddleFinset (M.map mapTri) e₂ = (surfSaddleFinset M e₁).image U := by
      ext y
      rw [Finset.mem_image]
      exact hU_saddleMem M e₁ e₂ hUe y
    dsimp only [sphereSaddleMult]
    rw [hSetEq, Finset.sum_image (fun x _ y _ hxy => hU_inj hxy)]
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [hU_midCount M e₁ e₂ v hUe]
  have hU_straddles : ∀ (M : List (R3 × R3 × R3)) (e₁ e₂ : R3),
      U e₁ = e₂ → lowestSaddleStraddles (M.map mapTri) e₂ = lowestSaddleStraddles M e₁ := by
    intro M e₁ e₂ hUe
    let _ := Classical.decEq ℝ
    dsimp only [lowestSaddleStraddles]
    by_cases hNe₁ : (surfSaddleFinset M e₁).Nonempty
    · have hNe₂ : (surfSaddleFinset (M.map mapTri) e₂).Nonempty := by
        rcases hNe₁ with ⟨v, hv⟩
        exact ⟨U v, (hU_saddleMem M e₁ e₂ hUe (U v)).mpr ⟨v, hv, rfl⟩⟩
      rw [dif_pos hNe₂, dif_pos hNe₁]
      let S₁ : Finset ℝ := (surfSaddleFinset M e₁).image (fun v => inner ℝ e₁ v)
      let S₂ : Finset ℝ := (surfSaddleFinset (M.map mapTri) e₂).image (fun y => inner ℝ e₂ y)
      have hSEq : S₂ = S₁ := by
        ext r
        simp only [S₁, S₂, Finset.mem_image, hU_saddleMem M e₁ e₂ hUe]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨v, hv, by rw [← hUe, hU_inner]⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨U v, ⟨v, hv, rfl⟩, by rw [← hUe, hU_inner]⟩
      let c₁ : ℝ := S₁.min' (hNe₁.image _)
      let c₂ : ℝ := S₂.min' (hNe₂.image _)
      have hcEq : c₂ = c₁ := by
        apply le_antisymm
        · apply Finset.min'_le S₂ c₁
          rw [hSEq]
          exact Finset.min'_mem S₁ (hNe₁.image _)
        · apply Finset.min'_le S₁ c₂
          rw [← hSEq]
          exact Finset.min'_mem S₂ (hNe₂.image _)
      change ((M.map mapTri).filter (fun t =>
          @decide ((∃ u ∈ surfTriVertList t, inner ℝ e₂ u < c₂) ∧
                   (∃ w ∈ surfTriVertList t, c₂ < inner ℝ e₂ w))
            (Classical.propDecidable _))).length =
        (M.filter (fun t =>
          @decide ((∃ u ∈ surfTriVertList t, inner ℝ e₁ u < c₁) ∧
                   (∃ w ∈ surfTriVertList t, c₁ < inner ℝ e₁ w))
            (Classical.propDecidable _))).length
      rw [hcEq, List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro t _
      apply hDecideEq
      have hL : surfTriVertList (mapTri t) = (surfTriVertList t).map U := rfl
      rw [hL]
      constructor
      · rintro ⟨⟨u', hu', hlt_u⟩, ⟨w', hw', hlt_w⟩⟩
        rcases List.mem_map.mp hu' with ⟨u, hu, rfl⟩
        rcases List.mem_map.mp hw' with ⟨w, hw, rfl⟩
        rw [← hUe, hU_inner] at hlt_u hlt_w
        exact ⟨⟨u, hu, hlt_u⟩, ⟨w, hw, hlt_w⟩⟩
      · rintro ⟨⟨u, hu, hlt_u⟩, ⟨w, hw, hlt_w⟩⟩
        refine ⟨⟨U u, List.mem_map_of_mem hu, ?_⟩, ⟨U w, List.mem_map_of_mem hw, ?_⟩⟩
        · rwa [← hUe, hU_inner]
        · rwa [← hUe, hU_inner]
    · have hNe₂ : ¬ (surfSaddleFinset (M.map mapTri) e₂).Nonempty := by
        rintro ⟨y, hy⟩
        rcases (hU_saddleMem M e₁ e₂ hUe y).mp hy with ⟨v, hv, _⟩
        exact hNe₁ ⟨v, hv⟩
      rw [dif_neg hNe₂, dif_neg hNe₁]
  have hU_comp : ∀ (M : List (R3 × R3 × R3)) (e₁ e₂ : R3),
      U e₁ = e₂ → sphereComplexity (M.map mapTri) e₂ = sphereComplexity M e₁ := by
    intro M e₁ e₂ hUe
    exact Prod.ext (hU_saddleMult M e₁ e₂ hUe) (hU_straddles M e₁ e₂ hUe)

  
  let K' : List (R3 × R3 × R3) := K.map mapTri
  have hSphere' : IsPoly2Sphere K' := hU_sphere K hSphere
  have hGen' : IsGenericHeightDir K' eVertical := hU_gen K e_dir eVertical hU_dir hGen
  have hPos' : 0 < sphereSaddleMult K' eVertical := by
    rwa [hU_saddleMult K e_dir eVertical hU_dir]
  have hConf' : IsConformingTriList K' := hSphere'.1

  obtain ⟨hLinks, ⟨Q, W_γ, S₁_open, S₂_open, hSlice⟩, hCapBuilder⟩ :=
    poly_sphere_manifold_links_and_jordan_split K' hSphere' hGen' hPos'
  obtain ⟨hQ_sad, _, hW_len3, hP_simp, hW_shoe, hW_inner, hW_rootCases,
      hW_verts, hW_strad, hW_nonSlice, _⟩ := id hSlice

  have h0_lt_W : 0 < W_γ.length := by omega
  let c_min : ℝ := Q 2
  let P : List (ℝ × ℝ) := W_γ.map projXY
  have h0_lt_P : 0 < P.length := by
    dsimp only [P]
    rw [List.length_map]
    exact h0_lt_W

  have hQ_vertFinset : Q ∈ surfVertFinset K' := (Finset.mem_filter.mp hQ_sad).1
  have hQ_flatMem : Q ∈ K'.flatMap surfTriVertList := by
    letI := Classical.decEq R3
    exact List.mem_toFinset.mp hQ_vertFinset
  have hVertListIff : ∀ (t : R3 × R3 × R3) (v : R3),
      v ∈ surfTriVertList t ↔ v ∈ surfTriVerts t := by
    intro t v
    simp [surfTriVertList, surfTriVerts]
  have hUniqueZ : ∀ t ∈ K', ∀ v ∈ surfTriVerts t, v 2 = c_min ↔ v = Q := by
    intro t ht v hv
    constructor
    · intro hv2
      have hv_flat : v ∈ K'.flatMap surfTriVertList :=
        List.mem_flatMap.mpr ⟨t, ht, (hVertListIff t v).mpr hv⟩
      apply hGen'.2 v hv_flat Q hQ_flatMem
      rw [hInnerVert, hInnerVert]
      exact hv2
    · rintro rfl
      rfl

  have hTriBary : ∀ (t : R3 × R3 × R3), ∀ y ∈ surfTriHull t,
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
    intro t y hy
    let B : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧ z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2}
    have hSub : surfTriVerts t ⊆ B := by
      intro v hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_refl 0, le_refl 0, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_refl 0, zero_le_one, le_refl 0, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_refl 0, le_refl 0, zero_le_one, by norm_num, by simp⟩
    have hConvB : Convex ℝ B := by
      rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩
             z ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩ α β hα hβ hαβ
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · linear_combination α * ha + β * hb + hαβ
      · module
    exact convexHull_min hSub hConvB hy

  have hNotMemTwoSpan : ∀ {t : R3 × R3 × R3}, ¬ Collinear ℝ (surfTriVerts t) →
      ∀ (v u₁ u₂ : R3), surfTriVerts t = {v, u₁, u₂} → v ∉ convexHull ℝ ({u₁, u₂} : Set R3) := by
    intro t hNonCol v u₁ u₂ hEq hv
    apply hNonCol
    rw [convexHull_pair, segment_eq_image₂] at hv
    rcases hv with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hv_eq⟩
    dsimp only at hαβ hv_eq
    rw [hEq, collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨u₁, u₂ - u₁, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨β, ?_⟩
      have hα1 : α = 1 - β := by linarith
      rw [← hv_eq, hα1, vadd_eq_add]
      module
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

  have hVertInHull : ∀ v ∈ surfVertFinset K', ∀ t ∈ K',
      v ∈ surfTriHull t → v ∈ surfTriVerts t := by
    intro v hv t ht hv_hull
    let _ := Classical.decEq R3
    obtain ⟨t_v, ht_v, hv_list⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
    have hv_verts : v ∈ surfTriVerts t_v := (hVertListIff t_v v).mp hv_list
    have hv_inter : v ∈ convexHull ℝ (surfTriVerts t ∩ surfTriVerts t_v) := by
      rw [← hConf'.2.2.2 t ht t_v ht_v]
      exact ⟨hv_hull, subset_convexHull ℝ _ hv_verts⟩
    by_contra hv_not_t
    have hNonCol := hConf'.2.1 t_v ht_v
    rcases hv_verts with rfl | rfl | rfl
    · have hSub : surfTriVerts t ∩ surfTriVerts t_v ⊆ {t_v.2.1, t_v.2.2} := by
        rintro x ⟨hxt, hxv⟩
        rcases hxv with rfl | h2 | h3
        · exact absurd hxt hv_not_t
        · exact Or.inl h2
        · exact Or.inr h3
      exact hNotMemTwoSpan hNonCol t_v.1 t_v.2.1 t_v.2.2 rfl (convexHull_mono hSub hv_inter)
    · have hSub : surfTriVerts t ∩ surfTriVerts t_v ⊆ {t_v.1, t_v.2.2} := by
        rintro x ⟨hxt, hxv⟩
        rcases hxv with h1 | rfl | h3
        · exact Or.inl h1
        · exact absurd hxt hv_not_t
        · exact Or.inr h3
      have hPerm : surfTriVerts t_v = {t_v.2.1, t_v.1, t_v.2.2} := by
        dsimp only [surfTriVerts]
        exact Set.insert_comm t_v.1 t_v.2.1 {t_v.2.2}
      exact hNotMemTwoSpan hNonCol t_v.2.1 t_v.1 t_v.2.2 hPerm (convexHull_mono hSub hv_inter)
    · have hSub : surfTriVerts t ∩ surfTriVerts t_v ⊆ {t_v.1, t_v.2.1} := by
        rintro x ⟨hxt, hxv⟩
        rcases hxv with h1 | h2 | rfl
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd hxt hv_not_t
      have hPerm : surfTriVerts t_v = {t_v.2.2, t_v.1, t_v.2.1} := by
        dsimp only [surfTriVerts]
        rw [Set.pair_comm t_v.2.1 t_v.2.2, Set.insert_comm t_v.1 t_v.2.2]
      exact hNotMemTwoSpan hNonCol t_v.2.2 t_v.1 t_v.2.1 hPerm (convexHull_mono hSub hv_inter)

  have hVertExtreme : ∀ t ∈ K', ∀ v₀ ∈ surfTriVerts t,
      ∀ x₁ ∈ surfTriHull t, ∀ x₂ ∈ surfTriHull t,
      v₀ ∈ segment ℝ x₁ x₂ → v₀ = x₁ ∨ v₀ = x₂ := by
    intro t ht v₀ hv₀ x₁ hx₁ x₂ hx₂ hseg
    have hNonCol := hConf'.2.1 t ht
    obtain ⟨u₁, u₂, hEqV⟩ : ∃ u₁ u₂ : R3, surfTriVerts t = {v₀, u₁, u₂} := by
      rcases hv₀ with rfl | rfl | rfl
      · exact ⟨t.2.1, t.2.2, rfl⟩
      · exact ⟨t.1, t.2.2, Set.insert_comm t.1 t.2.1 {t.2.2}⟩
      · exact ⟨t.1, t.2.1, by
          dsimp only [surfTriVerts]
          rw [Set.pair_comm t.2.1 t.2.2, Set.insert_comm t.1 t.2.2]⟩
    have hTriPerm : surfTriHull t = surfTriHull (v₀, u₁, u₂) := by
      dsimp only [surfTriHull]
      rw [hEqV]
      rfl
    rw [hTriPerm] at hx₁ hx₂
    obtain ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩ := hTriBary (v₀, u₁, u₂) x₁ hx₁
    obtain ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, rfl⟩ := hTriBary (v₀, u₁, u₂) x₂ hx₂
    rw [segment_eq_image₂] at hseg
    rcases hseg with ⟨⟨α, β⟩, ⟨hα, hβ, hαβ⟩, hComb⟩
    dsimp only at hα hβ hαβ hComb
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1
      right
      simpa using hComb.symm
    · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · have hα1 : α = 1 := by linarith
        subst hα1
        left
        simpa using hComb.symm
      · let lam : ℝ := α * a₁ + β * a₂
        have hlam_le : lam ≤ 1 := by
          dsimp only [lam]
          nlinarith
        rcases eq_or_lt_of_le hlam_le with hlam1 | hlam_lt
        · have ha1_eq : a₁ = 1 := by
            dsimp only [lam] at hlam1
            nlinarith
          have hb1_eq : b₁ = 0 := by linarith
          have hc1_eq : c₁ = 0 := by linarith
          left
          simp [ha1_eq, hb1_eq, hc1_eq]
        · exfalso
          have h1lam_pos : 0 < 1 - lam := by linarith
          have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
          let μ₁ : ℝ := (α * b₁ + β * b₂) / (1 - lam)
          let μ₂ : ℝ := (α * c₁ + β * c₂) / (1 - lam)
          have hμ₁ : 0 ≤ μ₁ := div_nonneg (by positivity) (le_of_lt h1lam_pos)
          have hμ₂ : 0 ≤ μ₂ := div_nonneg (by positivity) (le_of_lt h1lam_pos)
          have hμ_sum : μ₁ + μ₂ = 1 := by
            dsimp only [μ₁, μ₂, lam]
            rw [← add_div, div_eq_iff h1lam_ne]
            linear_combination α * hsum₁ + β * hsum₂ + hαβ
          have hv₀_eq : μ₁ • u₁ + μ₂ • u₂ = v₀ := by
            have hSub : (1 - lam) • v₀ = (α * b₁ + β * b₂) • u₁ + (α * c₁ + β * c₂) • u₂ := by
              calc (1 - lam) • v₀
                  = v₀ - (α * a₁ + β * a₂) • v₀ := by
                      dsimp only [lam]; rw [sub_smul, one_smul]
                _ = (α • (a₁ • v₀ + b₁ • u₁ + c₁ • u₂) + β • (a₂ • v₀ + b₂ • u₁ + c₂ • u₂)) -
                      (α * a₁ + β * a₂) • v₀ := by rw [hComb]
                _ = (α * b₁ + β * b₂) • u₁ + (α * c₁ + β * c₂) • u₂ := by module
            calc μ₁ • u₁ + μ₂ • u₂
                = (1 - lam)⁻¹ • ((α * b₁ + β * b₂) • u₁ + (α * c₁ + β * c₂) • u₂) := by
                    dsimp only [μ₁, μ₂]
                    rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
              _ = (1 - lam)⁻¹ • ((1 - lam) • v₀) := by rw [← hSub]
              _ = v₀ := inv_smul_smul₀ h1lam_ne v₀
          have hv₀_seg : v₀ ∈ convexHull ℝ ({u₁, u₂} : Set R3) := by
            rw [convexHull_pair, segment_eq_image₂]
            exact ⟨(μ₁, μ₂), ⟨hμ₁, hμ₂, hμ_sum⟩, hv₀_eq⟩
          exact hNotMemTwoSpan hNonCol v₀ u₁ u₂ hEqV hv₀_seg

  
  have hPts_sub : ∀ (c : ℝ) (t : R3 × R3 × R3),
      ∀ p ∈ triLevelPts3D c t, p ∈ surfTriHull t ∧ p 2 = c := by
    intro c t p hp
    simp only [triLevelPts3D, List.mem_append, List.mem_filter, List.mem_filterMap] at hp
    rcases hp with ⟨hp_v, hp_dec⟩ | ⟨e, he_mem, he_opt⟩
    · have hp_c : p 2 = c := hOfDecTrue hp_dec
      exact ⟨subset_convexHull ℝ _ ((hVertListIff t p).mp hp_v), hp_c⟩
    · split_ifs at he_opt with hstrad
      simp only [Option.some.injEq] at he_opt
      subst he_opt
      have hstrad' : (e.1 2 < c ∧ c < e.2 2) ∨ (e.2 2 < c ∧ c < e.1 2) :=
        hOfDecTrue hstrad
      have he_verts : e.1 ∈ surfTriVerts t ∧ e.2 ∈ surfTriVerts t := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
        rcases he_mem with rfl | rfl | rfl <;> simp [surfTriVerts]
      have hden_ne : e.2 2 - e.1 2 ≠ 0 := by
        rcases hstrad' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      let α : ℝ := (e.2 2 - c) / (e.2 2 - e.1 2)
      let β : ℝ := (c - e.1 2) / (e.2 2 - e.1 2)
      have hα_nn : 0 ≤ α := by
        dsimp only [α]
        rcases hstrad' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg (by linarith) (by linarith)
        · have hflip : (e.2 2 - c) / (e.2 2 - e.1 2) = (c - e.2 2) / (e.1 2 - e.2 2) := by
            field_simp [hden_ne, show e.1 2 - e.2 2 ≠ 0 by linarith]; ring
          rw [hflip]
          exact div_nonneg (by linarith) (by linarith)
      have hβ_nn : 0 ≤ β := by
        dsimp only [β]
        rcases hstrad' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_nonneg (by linarith) (by linarith)
        · have hflip : (c - e.1 2) / (e.2 2 - e.1 2) = (e.1 2 - c) / (e.1 2 - e.2 2) := by
            field_simp [hden_ne, show e.1 2 - e.2 2 ≠ 0 by linarith]; ring
          rw [hflip]
          exact div_nonneg (by linarith) (by linarith)
      have hαβ : α + β = 1 := by
        dsimp only [α, β]
        field_simp [hden_ne]
        ring
      have hp_seg : α • e.1 + β • e.2 ∈ segment ℝ e.1 e.2 := by
        rw [segment_eq_image₂]
        exact ⟨(α, β), ⟨hα_nn, hβ_nn, hαβ⟩, rfl⟩
      have hp_hull : α • e.1 + β • e.2 ∈ surfTriHull t :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ he_verts.1) (subset_convexHull ℝ _ he_verts.2) hp_seg
      have hp_z : (α • e.1 + β • e.2) 2 = c := by
        change α * e.1 2 + β * e.2 2 = c
        dsimp only [α, β]
        field_simp [hden_ne]
        ring
      exact ⟨hp_hull, hp_z⟩

  have hProjSeg : ∀ a b : R3, projXY '' segment ℝ a b = segment ℝ (projXY a) (projXY b) := by
    intro a b
    let P_lin : R3 →ₗ[ℝ] ℝ × ℝ := {
      toFun := projXY
      map_add' := fun x y => by ext <;> rfl
      map_smul' := fun r x => by ext <;> rfl
    }
    change P_lin '' segment ℝ a b = segment ℝ (P_lin a) (P_lin b)
    rw [← convexHull_pair, ← convexHull_pair, P_lin.image_convexHull, Set.image_pair]

  have hSegs_sub : ∀ (c : ℝ) (t : R3 × R3 × R3),
      ∀ seg ∈ triLevelSegs2D c t, ∀ x ∈ segment ℝ seg.1 seg.2,
        embedXYAtZ c x ∈ surfTriHull t ∧ (embedXYAtZ c x) 2 = c := by
    intro c t seg hseg x hx
    simp only [triLevelSegs2D, List.mem_flatMap, List.mem_map] at hseg
    rcases hseg with ⟨p, hp, q, hq, rfl⟩
    obtain ⟨hp_h, hp_z⟩ := hPts_sub c t p hp
    obtain ⟨hq_h, hq_z⟩ := hPts_sub c t q hq
    rw [← hProjSeg p q] at hx
    rcases hx with ⟨y, hy_seg, rfl⟩
    have hy_hull : y ∈ surfTriHull t := (convex_convexHull ℝ _).segment_subset hp_h hq_h hy_seg
    have hy_z : y 2 = c := by
      rw [segment_eq_image₂] at hy_seg
      rcases hy_seg with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, rfl⟩
      dsimp only at hαβ ⊢
      change α * p 2 + β * q 2 = c
      rw [hp_z, hq_z]
      linear_combination c * hαβ
    rw [hEmbedProj c y hy_z]
    exact ⟨hy_hull, hy_z⟩

  have hCrossMem : ∀ (c : ℝ) (t : R3 × R3 × R3) (e : R3 × R3),
      e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      ((e.1 2 < c ∧ c < e.2 2) ∨ (e.2 2 < c ∧ c < e.1 2)) →
      ((e.2 2 - c) / (e.2 2 - e.1 2)) • e.1 + ((c - e.1 2) / (e.2 2 - e.1 2)) • e.2 ∈
        triLevelPts3D c t := by
    intro c t e he hstrad
    simp only [triLevelPts3D, List.mem_append, List.mem_filterMap]
    right
    refine ⟨e, he, ?_⟩
    rw [if_pos (hDecTrue _ hstrad)]

  have hVertMemPts : ∀ (c : ℝ) (t : R3 × R3 × R3) (v : R3),
      v ∈ surfTriVerts t → v 2 = c → v ∈ triLevelPts3D c t := by
    intro c t v hv hvc
    simp only [triLevelPts3D, List.mem_append, List.mem_filter]
    exact Or.inl ⟨(hVertListIff t v).mpr hv, hDecTrue _ hvc⟩

  have hSliceOneEq : ∀ (c : ℝ) (t : R3 × R3 × R3) (a b d : R3),
      a ∈ surfTriVerts t →
      (b, d) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      a 2 = c →
      ((b 2 < c ∧ c < d 2) ∨ (d 2 < c ∧ c < b 2)) →
      let p_bd := ((d 2 - c) / (d 2 - b 2)) • b + ((c - b 2) / (d 2 - b 2)) • d
      a ∈ triLevelPts3D c t ∧
      p_bd ∈ triLevelPts3D c t ∧
      (∀ w_a w_b w_d : ℝ, 0 ≤ w_a → 0 ≤ w_b → 0 ≤ w_d → w_a + w_b + w_d = 1 →
        (w_a • a + w_b • b + w_d • d) 2 = c →
        w_a • a + w_b • b + w_d • d ∈ segment ℝ a p_bd) := by
    intro c t a b d ha hbd hac hstrad p_bd
    refine ⟨hVertMemPts c t a ha hac, hCrossMem c t (b, d) hbd hstrad, ?_⟩
    intro w_a w_b w_d hw_a hw_b hw_d hw_sum hz
    have hz' : w_a * a 2 + w_b * b 2 + w_d * d 2 = c := hz
    let s : ℝ := w_b + w_d
    have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
    have hwas : w_a + s = 1 := by dsimp only [s]; linarith
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hwb0 : w_b = 0 := by dsimp only [s] at hs0; linarith
      have hwd0 : w_d = 0 := by dsimp only [s] at hs0; linarith
      have hwa1 : w_a = 1 := by linarith
      rw [hwa1, hwb0, hwd0]
      simpa using left_mem_segment ℝ a p_bd
    · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hden_ne : d 2 - b 2 ≠ 0 := by
        rcases hstrad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hwb_eq : s * ((d 2 - c) / (d 2 - b 2)) = w_b := by
        dsimp only [s]
        field_simp [hden_ne]
        linear_combination hz' - c * hw_sum - w_a * hac
      have hwd_eq : s * ((c - b 2) / (d 2 - b 2)) = w_d := by
        dsimp only [s]
        field_simp [hden_ne]
        linear_combination -hz' + c * hw_sum + w_a * hac
      rw [segment_eq_image₂]
      refine ⟨(w_a, s), ⟨hw_a, hs_nn, hwas⟩, ?_⟩
      dsimp only [p_bd]
      rw [smul_add, smul_smul, smul_smul, hwb_eq, hwd_eq, add_assoc]

  have hSliceZeroEq : ∀ (c : ℝ) (t : R3 × R3 × R3) (a b d : R3),
      (a, b) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      (d, a) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      ((a 2 < c ∧ c < b 2 ∧ c < d 2) ∨ (c < a 2 ∧ b 2 < c ∧ d 2 < c)) →
      let p_ab := ((b 2 - c) / (b 2 - a 2)) • a + ((c - a 2) / (b 2 - a 2)) • b
      let p_da := ((a 2 - c) / (a 2 - d 2)) • d + ((c - d 2) / (a 2 - d 2)) • a
      p_ab ∈ triLevelPts3D c t ∧
      p_da ∈ triLevelPts3D c t ∧
      (∀ w_a w_b w_d : ℝ, 0 ≤ w_a → 0 ≤ w_b → 0 ≤ w_d → w_a + w_b + w_d = 1 →
        (w_a • a + w_b • b + w_d • d) 2 = c →
        w_a • a + w_b • b + w_d • d ∈ segment ℝ p_ab p_da) := by
    intro c t a b d hab hda hsigns p_ab p_da
    have hstrad_ab : (a 2 < c ∧ c < b 2) ∨ (b 2 < c ∧ c < a 2) := by
      rcases hsigns with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
    have hstrad_da : (d 2 < c ∧ c < a 2) ∨ (a 2 < c ∧ c < d 2) := by
      rcases hsigns with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact Or.inr ⟨h1, h3⟩
      · exact Or.inl ⟨h3, h1⟩
    refine ⟨hCrossMem c t (a, b) hab hstrad_ab, hCrossMem c t (d, a) hda hstrad_da, ?_⟩
    intro w_a w_b w_d hw_a hw_b hw_d hw_sum hz
    have hz' : w_a * a 2 + w_b * b 2 + w_d * d 2 = c := hz
    have hca_ne : c - a 2 ≠ 0 := by
      rcases hsigns with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> linarith
    have hba_ne : b 2 - a 2 ≠ 0 := by
      rcases hsigns with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> linarith
    have had_ne : a 2 - d 2 ≠ 0 := by
      rcases hsigns with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> linarith
    let μ₁ : ℝ := w_b * (b 2 - a 2) / (c - a 2)
    let μ₂ : ℝ := w_d * (d 2 - a 2) / (c - a 2)
    have hμ₁ : 0 ≤ μ₁ := by
      dsimp only [μ₁]
      rcases hsigns with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact div_nonneg (mul_nonneg hw_b (by linarith)) (by linarith)
      · have : w_b * (b 2 - a 2) / (c - a 2) = w_b * (a 2 - b 2) / (a 2 - c) := by
          field_simp [hca_ne, show a 2 - c ≠ 0 by linarith]; ring
        rw [this]
        exact div_nonneg (mul_nonneg hw_b (by linarith)) (by linarith)
    have hμ₂ : 0 ≤ μ₂ := by
      dsimp only [μ₂]
      rcases hsigns with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact div_nonneg (mul_nonneg hw_d (by linarith)) (by linarith)
      · have : w_d * (d 2 - a 2) / (c - a 2) = w_d * (a 2 - d 2) / (a 2 - c) := by
          field_simp [hca_ne, show a 2 - c ≠ 0 by linarith]; ring
        rw [this]
        exact div_nonneg (mul_nonneg hw_d (by linarith)) (by linarith)
    have hμ_sum : μ₁ + μ₂ = 1 := by
      dsimp only [μ₁, μ₂]
      rw [← add_div, div_eq_iff hca_ne]
      linear_combination hz' - a 2 * hw_sum
    have hc_a : μ₁ * ((b 2 - c) / (b 2 - a 2)) + μ₂ * ((c - d 2) / (a 2 - d 2)) = w_a := by
      dsimp only [μ₁, μ₂]
      field_simp [hca_ne, hba_ne, had_ne]
      linear_combination (a 2 - d 2) * hz' - c * (a 2 - d 2) * hw_sum
    have hc_b : μ₁ * ((c - a 2) / (b 2 - a 2)) = w_b := by
      dsimp only [μ₁]
      field_simp [hca_ne, hba_ne]
    have hc_d : μ₂ * ((a 2 - c) / (a 2 - d 2)) = w_d := by
      dsimp only [μ₂]
      field_simp [hca_ne, had_ne]
      ring
    rw [segment_eq_image₂]
    refine ⟨(μ₁, μ₂), ⟨hμ₁, hμ₂, hμ_sum⟩, ?_⟩
    dsimp only
    calc μ₁ • p_ab + μ₂ • p_da
        = (μ₁ * ((b 2 - c) / (b 2 - a 2)) + μ₂ * ((c - d 2) / (a 2 - d 2))) • a +
          (μ₁ * ((c - a 2) / (b 2 - a 2))) • b +
          (μ₂ * ((a 2 - c) / (a 2 - d 2))) • d := by
            dsimp only [p_ab, p_da]; module
      _ = w_a • a + w_b • b + w_d • d := by rw [hc_a, hc_b, hc_d]

  have hHullSlicePts : ∀ t ∈ K', ∀ y ∈ surfTriHull t, y 2 = c_min →
      ∃ p ∈ triLevelPts3D c_min t, ∃ q ∈ triLevelPts3D c_min t, y ∈ segment ℝ p q := by
    intro t ht y hy hy_z
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩ := hTriBary t y hy
    have hz : w₀ * t.1 2 + w₁ * t.2.1 2 + w₂ * t.2.2 2 = c_min := hy_z
    have hNonCol := hConf'.2.1 t ht
    have h12_ne : t.1 ≠ t.2.1 := by
      intro hEq
      apply hNonCol
      have hPair : surfTriVerts t = {t.2.1, t.2.2} := by
        dsimp only [surfTriVerts]
        rw [hEq, Set.insert_idem]
      rw [hPair]
      exact collinear_pair ℝ _ _
    have h23_ne : t.2.1 ≠ t.2.2 := by
      intro hEq
      apply hNonCol
      have hPair : surfTriVerts t = {t.1, t.2.2} := by
        dsimp only [surfTriVerts]
        rw [hEq, Set.pair_eq_singleton]
      rw [hPair]
      exact collinear_pair ℝ _ _
    have h31_ne : t.2.2 ≠ t.1 := by
      intro hEq
      apply hNonCol
      have hPair : surfTriVerts t = {t.2.1, t.1} := by
        dsimp only [surfTriVerts]
        rw [hEq, Set.insert_comm t.1 t.2.1, Set.pair_eq_singleton]
      rw [hPair]
      exact collinear_pair ℝ _ _
    have hv1 : t.1 ∈ surfTriVerts t := by simp [surfTriVerts]
    have hv2 : t.2.1 ∈ surfTriVerts t := by simp [surfTriVerts]
    have hv3 : t.2.2 ∈ surfTriVerts t := by simp [surfTriVerts]
    have he1 : (t.1, t.2.1) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by simp
    have he2 : (t.2.1, t.2.2) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by simp
    have he3 : (t.2.2, t.1) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by simp
    have hOneSideWeights : ∀ {c a b d wa wb wd : ℝ},
        0 ≤ wa → 0 ≤ wb → 0 ≤ wd → wa + wb + wd = 1 →
        wa * a + wb * b + wd * d = c →
        a = c → c < b → c < d →
        wa = 1 ∧ wb = 0 ∧ wd = 0 := by
      intro c a b d wa wb wd hwa hwb hwd hws hzc hac hcb hcd
      have hdiff : wb * (b - c) + wd * (d - c) = 0 := by
        linear_combination hzc - c * hws - wa * hac
      have h1 : 0 ≤ wb * (b - c) := mul_nonneg hwb (by linarith)
      have h2 : 0 ≤ wd * (d - c) := mul_nonneg hwd (by linarith)
      have hwb0 : wb = 0 := by
        rcases eq_or_lt_of_le hwb with rfl | hpos
        · rfl
        · exfalso; have : 0 < wb * (b - c) := mul_pos hpos (by linarith); linarith
      have hwd0 : wd = 0 := by
        rcases eq_or_lt_of_le hwd with rfl | hpos
        · rfl
        · exfalso; have : 0 < wd * (d - c) := mul_pos hpos (by linarith); linarith
      exact ⟨by linarith, hwb0, hwd0⟩
    have hStrictOneSideFalse : ∀ {c a b d wa wb wd : ℝ},
        0 ≤ wa → 0 ≤ wb → 0 ≤ wd → wa + wb + wd = 1 →
        wa * a + wb * b + wd * d = c →
        c < a → c < b → c < d → False := by
      intro c a b d wa wb wd hwa hwb hwd hws hzc hca hcb hcd
      have hdiff : wa * (a - c) + wb * (b - c) + wd * (d - c) = 0 := by
        linear_combination hzc - c * hws
      have h0 : 0 ≤ wa * (a - c) := mul_nonneg hwa (by linarith)
      have h1 : 0 ≤ wb * (b - c) := mul_nonneg hwb (by linarith)
      have h2 : 0 ≤ wd * (d - c) := mul_nonneg hwd (by linarith)
      rcases eq_or_lt_of_le hwa with rfl | hpa
      · rcases eq_or_lt_of_le hwb with rfl | hpb
        · have hpc : 0 < wd := by linarith
          linarith [mul_pos hpc (show 0 < d - c by linarith)]
        · linarith [mul_pos hpb (show 0 < b - c by linarith)]
      · linarith [mul_pos hpa (show 0 < a - c by linarith)]
    
    by_cases hAllGe : c_min ≤ t.1 2 ∧ c_min ≤ t.2.1 2 ∧ c_min ≤ t.2.2 2
    · rcases hAllGe with ⟨hg0, hg1, hg2⟩
      rcases eq_or_lt_of_le hg0 with heq0 | hlt0
      · have hgt1 : c_min < t.2.1 2 := lt_of_le_of_ne hg1 fun h =>
          h12_ne (((hUniqueZ t ht _ hv1).mp heq0.symm).trans ((hUniqueZ t ht _ hv2).mp h.symm).symm)
        have hgt2 : c_min < t.2.2 2 := lt_of_le_of_ne hg2 fun h =>
          h31_ne (((hUniqueZ t ht _ hv3).mp h.symm).trans ((hUniqueZ t ht _ hv1).mp heq0.symm).symm)
        obtain ⟨hw0_1, hw1_0, hw2_0⟩ :=
          hOneSideWeights hw₀ hw₁ hw₂ hw_sum hz heq0.symm hgt1 hgt2
        refine ⟨t.1, hVertMemPts c_min t t.1 hv1 heq0.symm, t.1,
          hVertMemPts c_min t t.1 hv1 heq0.symm, ?_⟩
        rw [hw0_1, hw1_0, hw2_0]; simp
      · rcases eq_or_lt_of_le hg1 with heq1 | hlt1
        · have hgt2 : c_min < t.2.2 2 := lt_of_le_of_ne hg2 fun h =>
            h23_ne (((hUniqueZ t ht _ hv2).mp heq1.symm).trans ((hUniqueZ t ht _ hv3).mp h.symm).symm)
          obtain ⟨hw1_1, hw0_0, hw2_0⟩ :=
            hOneSideWeights hw₁ hw₀ hw₂ (by linarith) (by linarith) heq1.symm hlt0 hgt2
          refine ⟨t.2.1, hVertMemPts c_min t t.2.1 hv2 heq1.symm, t.2.1,
            hVertMemPts c_min t t.2.1 hv2 heq1.symm, ?_⟩
          rw [hw0_0, hw1_1, hw2_0]; simp
        · rcases eq_or_lt_of_le hg2 with heq2 | hlt2
          · obtain ⟨hw2_1, hw0_0, hw1_0⟩ :=
              hOneSideWeights hw₂ hw₀ hw₁ (by linarith) (by linarith) heq2.symm hlt0 hlt1
            refine ⟨t.2.2, hVertMemPts c_min t t.2.2 hv3 heq2.symm, t.2.2,
              hVertMemPts c_min t t.2.2 hv3 heq2.symm, ?_⟩
            rw [hw0_0, hw1_0, hw2_1]; simp
          · exact False.elim (hStrictOneSideFalse hw₀ hw₁ hw₂ hw_sum hz hlt0 hlt1 hlt2)
    · by_cases hAllLe : t.1 2 ≤ c_min ∧ t.2.1 2 ≤ c_min ∧ t.2.2 2 ≤ c_min
      · rcases hAllLe with ⟨hl0, hl1, hl2⟩
        rcases lt_or_eq_of_le hl0 with hlt0 | heq0
        · rcases lt_or_eq_of_le hl1 with hlt1 | heq1
          · rcases lt_or_eq_of_le hl2 with hlt2 | heq2
            · exact False.elim (hStrictOneSideFalse hw₀ hw₁ hw₂ hw_sum
                (show w₀ * (-t.1 2) + w₁ * (-t.2.1 2) + w₂ * (-t.2.2 2) = -c_min by linarith)
                (by linarith) (by linarith) (by linarith))
            · obtain ⟨hw2_1, hw0_0, hw1_0⟩ :=
                hOneSideWeights hw₂ hw₀ hw₁ (by linarith)
                  (show w₂ * (-t.2.2 2) + w₀ * (-t.1 2) + w₁ * (-t.2.1 2) = -c_min by linarith)
                  (by linarith) (by linarith) (by linarith)
              refine ⟨t.2.2, hVertMemPts c_min t t.2.2 hv3 heq2, t.2.2,
                hVertMemPts c_min t t.2.2 hv3 heq2, ?_⟩
              rw [hw0_0, hw1_0, hw2_1]; simp
          · have hlt2 : t.2.2 2 < c_min := lt_of_le_of_ne hl2 fun h =>
              h23_ne (((hUniqueZ t ht _ hv2).mp heq1).trans ((hUniqueZ t ht _ hv3).mp h).symm)
            obtain ⟨hw1_1, hw0_0, hw2_0⟩ :=
              hOneSideWeights hw₁ hw₀ hw₂ (by linarith)
                (show w₁ * (-t.2.1 2) + w₀ * (-t.1 2) + w₂ * (-t.2.2 2) = -c_min by linarith)
                (by linarith) (by linarith) (by linarith)
            refine ⟨t.2.1, hVertMemPts c_min t t.2.1 hv2 heq1, t.2.1,
              hVertMemPts c_min t t.2.1 hv2 heq1, ?_⟩
            rw [hw0_0, hw1_1, hw2_0]; simp
        · have hlt1 : t.2.1 2 < c_min := lt_of_le_of_ne hl1 fun h =>
            h12_ne (((hUniqueZ t ht _ hv1).mp heq0).trans ((hUniqueZ t ht _ hv2).mp h).symm)
          have hlt2 : t.2.2 2 < c_min := lt_of_le_of_ne hl2 fun h =>
            h31_ne (((hUniqueZ t ht _ hv3).mp h).trans ((hUniqueZ t ht _ hv1).mp heq0).symm)
          obtain ⟨hw0_1, hw1_0, hw2_0⟩ :=
            hOneSideWeights hw₀ hw₁ hw₂ hw_sum
              (show w₀ * (-t.1 2) + w₁ * (-t.2.1 2) + w₂ * (-t.2.2 2) = -c_min by linarith)
              (by linarith) (by linarith) (by linarith)
          refine ⟨t.1, hVertMemPts c_min t t.1 hv1 heq0, t.1,
            hVertMemPts c_min t t.1 hv1 heq0, ?_⟩
          rw [hw0_1, hw1_0, hw2_0]; simp
      · 
        rcases lt_trichotomy (t.1 2) c_min with h0_lt | h0_eq | h0_gt <;>
          rcases lt_trichotomy (t.2.1 2) c_min with h1_lt | h1_eq | h1_gt <;>
          rcases lt_trichotomy (t.2.2 2) c_min with h2_lt | h2_eq | h2_gt
        · exfalso; exact hAllLe ⟨le_of_lt h0_lt, le_of_lt h1_lt, le_of_lt h2_lt⟩
        · exfalso; exact hAllLe ⟨le_of_lt h0_lt, le_of_lt h1_lt, le_of_eq h2_eq⟩
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceZeroEq c_min t t.2.2 t.1 t.2.1 he3 he2
            (Or.inr ⟨h2_gt, h0_lt, h1_lt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₂ • t.2.2 + w₀ • t.1 + w₁ • t.2.1 := by abel
          rw [hcomb]
          exact hseg w₂ w₀ w₁ hw₂ hw₀ hw₁ (by linarith) (by rw [← hcomb]; exact hy_z)
        · exfalso; exact hAllLe ⟨le_of_lt h0_lt, le_of_eq h1_eq, le_of_lt h2_lt⟩
        · exfalso; exact h23_ne (((hUniqueZ t ht _ hv2).mp h1_eq).trans
            ((hUniqueZ t ht _ hv3).mp h2_eq).symm)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceOneEq c_min t t.2.1 t.2.2 t.1 hv2 he3 h1_eq
            (Or.inr ⟨h0_lt, h2_gt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₁ • t.2.1 + w₂ • t.2.2 + w₀ • t.1 := by abel
          rw [hcomb]
          exact hseg w₁ w₂ w₀ hw₁ hw₂ hw₀ (by linarith) (by rw [← hcomb]; exact hy_z)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceZeroEq c_min t t.2.1 t.2.2 t.1 he2 he1
            (Or.inr ⟨h1_gt, h2_lt, h0_lt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₁ • t.2.1 + w₂ • t.2.2 + w₀ • t.1 := by abel
          rw [hcomb]
          exact hseg w₁ w₂ w₀ hw₁ hw₂ hw₀ (by linarith) (by rw [← hcomb]; exact hy_z)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceOneEq c_min t t.2.2 t.1 t.2.1 hv3 he1 h2_eq
            (Or.inl ⟨h0_lt, h1_gt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₂ • t.2.2 + w₀ • t.1 + w₁ • t.2.1 := by abel
          rw [hcomb]
          exact hseg w₂ w₀ w₁ hw₂ hw₀ hw₁ (by linarith) (by rw [← hcomb]; exact hy_z)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceZeroEq c_min t t.1 t.2.1 t.2.2 he1 he3
            (Or.inl ⟨h0_lt, h1_gt, h2_gt⟩)
          exact ⟨_, hp1, _, hp2, hseg w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum hy_z⟩
        · exfalso; exact hAllLe ⟨le_of_eq h0_eq, le_of_lt h1_lt, le_of_lt h2_lt⟩
        · exfalso; exact h31_ne (((hUniqueZ t ht _ hv3).mp h2_eq).trans
            ((hUniqueZ t ht _ hv1).mp h0_eq).symm)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceOneEq c_min t t.1 t.2.1 t.2.2 hv1 he2 h0_eq
            (Or.inl ⟨h1_lt, h2_gt⟩)
          exact ⟨_, hp1, _, hp2, hseg w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum hy_z⟩
        · exfalso; exact h12_ne (((hUniqueZ t ht _ hv1).mp h0_eq).trans
            ((hUniqueZ t ht _ hv2).mp h1_eq).symm)
        · exfalso; exact h12_ne (((hUniqueZ t ht _ hv1).mp h0_eq).trans
            ((hUniqueZ t ht _ hv2).mp h1_eq).symm)
        · exfalso; exact h12_ne (((hUniqueZ t ht _ hv1).mp h0_eq).trans
            ((hUniqueZ t ht _ hv2).mp h1_eq).symm)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceOneEq c_min t t.1 t.2.1 t.2.2 hv1 he2 h0_eq
            (Or.inr ⟨h2_lt, h1_gt⟩)
          exact ⟨_, hp1, _, hp2, hseg w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum hy_z⟩
        · exfalso; exact h31_ne (((hUniqueZ t ht _ hv3).mp h2_eq).trans
            ((hUniqueZ t ht _ hv1).mp h0_eq).symm)
        · exfalso; exact hAllGe ⟨le_of_eq h0_eq.symm, le_of_lt h1_gt, le_of_lt h2_gt⟩
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceZeroEq c_min t t.1 t.2.1 t.2.2 he1 he3
            (Or.inr ⟨h0_gt, h1_lt, h2_lt⟩)
          exact ⟨_, hp1, _, hp2, hseg w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum hy_z⟩
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceOneEq c_min t t.2.2 t.1 t.2.1 hv3 he1 h2_eq
            (Or.inr ⟨h1_lt, h0_gt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₂ • t.2.2 + w₀ • t.1 + w₁ • t.2.1 := by abel
          rw [hcomb]
          exact hseg w₂ w₀ w₁ hw₂ hw₀ hw₁ (by linarith) (by rw [← hcomb]; exact hy_z)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceZeroEq c_min t t.2.1 t.2.2 t.1 he2 he1
            (Or.inl ⟨h1_lt, h2_gt, h0_gt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₁ • t.2.1 + w₂ • t.2.2 + w₀ • t.1 := by abel
          rw [hcomb]
          exact hseg w₁ w₂ w₀ hw₁ hw₂ hw₀ (by linarith) (by rw [← hcomb]; exact hy_z)
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceOneEq c_min t t.2.1 t.2.2 t.1 hv2 he3 h1_eq
            (Or.inl ⟨h2_lt, h0_gt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₁ • t.2.1 + w₂ • t.2.2 + w₀ • t.1 := by abel
          rw [hcomb]
          exact hseg w₁ w₂ w₀ hw₁ hw₂ hw₀ (by linarith) (by rw [← hcomb]; exact hy_z)
        · exfalso; exact h23_ne (((hUniqueZ t ht _ hv2).mp h1_eq).trans
            ((hUniqueZ t ht _ hv3).mp h2_eq).symm)
        · exfalso; exact hAllGe ⟨le_of_lt h0_gt, le_of_eq h1_eq.symm, le_of_lt h2_gt⟩
        · 
          obtain ⟨hp1, hp2, hseg⟩ := hSliceZeroEq c_min t t.2.2 t.1 t.2.1 he3 he2
            (Or.inl ⟨h2_lt, h0_gt, h1_gt⟩)
          refine ⟨_, hp1, _, hp2, ?_⟩
          have hcomb : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 =
              w₂ • t.2.2 + w₀ • t.1 + w₁ • t.2.1 := by abel
          rw [hcomb]
          exact hseg w₂ w₀ w₁ hw₂ hw₀ hw₁ (by linarith) (by rw [← hcomb]; exact hy_z)
        · exfalso; exact hAllGe ⟨le_of_lt h0_gt, le_of_lt h1_gt, le_of_eq h2_eq.symm⟩
        · exfalso; exact hAllGe ⟨le_of_lt h0_gt, le_of_lt h1_gt, le_of_lt h2_gt⟩

  let pinchRoot : Bool := @decide (W_γ[0]? = some Q) (Classical.propDecidable _)
  let K_other : List (R3 × R3 × R3) := nonSliceTris K' W_γ
  let segs_avoid : List ((ℝ × ℝ) × (ℝ × ℝ)) := K_other.flatMap (triLevelSegs2D c_min)

  have hShoeP : 0 < ((List.finRange P.length).map (fun i =>
      det2D (P[i.val]'i.isLt)
        (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).sum := by
    have hListEq : ((List.finRange P.length).map (fun i =>
        det2D (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) =
      ((List.finRange W_γ.length).map (fun i =>
        let next := (i.val + 1) % W_γ.length
        have hn : next < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        det2D (projXY (W_γ[i.val]'i.isLt)) (projXY (W_γ[next]'hn)))) := by
      apply List.ext_getElem
      · simp [P]
      · intro i hi₁ hi₂
        simp [P]
    rw [hListEq]
    exact hW_shoe

  have hEmbedPolyEdge : ∀ x ∈ polyEdgeSet2D P, embedXYAtZ c_min x ∈ plEdgeUnion W_γ := by
    intro x hx
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hx
    rcases hx with ⟨i, hx_seg⟩
    have hi : i.val < W_γ.length := by simpa [P] using i.isLt
    have hn : (i.val + 1) % W_γ.length < W_γ.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
    have hx_seg' : x ∈ projXY '' segment ℝ (W_γ[i.val]'hi) (W_γ[(i.val + 1) % W_γ.length]'hn) := by
      rw [hProjSeg]
      simpa [P] using hx_seg
    rcases hx_seg' with ⟨y, hy_seg, rfl⟩
    have hy_z : y 2 = c_min := by
      rw [segment_eq_image₂] at hy_seg
      rcases hy_seg with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, rfl⟩
      dsimp only at hαβ ⊢
      change α * (W_γ[i.val]'hi) 2 + β * (W_γ[(i.val + 1) % W_γ.length]'hn) 2 = c_min
      rw [(hW_verts ⟨i.val, hi⟩).1, (hW_verts ⟨(i.val + 1) % W_γ.length, hn⟩).1]
      dsimp only [c_min]
      linear_combination (Q 2) * hαβ
    rw [hEmbedProj c_min y hy_z]
    exact Set.mem_iUnion.mpr ⟨⟨i.val, hi⟩, hy_seg⟩

  have hQ_in_plEdge : Q ∈ plEdgeUnion W_γ → W_γ[0]? = some Q := by
    intro hQ_pl
    simp only [plEdgeUnion, Set.mem_iUnion] at hQ_pl
    rcases hQ_pl with ⟨k, hQ_seg⟩
    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨τ, hτ_K, _, hτ_slice, _⟩ := hW_strad k
    have hSub_τ : segment ℝ (W_γ[k.val]'k.isLt) (W_γ[kn.val]'kn.isLt) ⊆ surfTriHull τ := by
      intro z hz
      have hz' : z ∈ surfTriHull τ ∩ {y : R3 | y 2 = Q 2} := by
        rw [hτ_slice]
        exact hz
      exact hz'.1
    have hQ_hull : Q ∈ surfTriHull τ := hSub_τ hQ_seg
    have hQ_vert_τ : Q ∈ surfTriVerts τ := hVertInHull Q hQ_vertFinset τ hτ_K hQ_hull
    have hEnd : Q = W_γ[k.val]'k.isLt ∨ Q = W_γ[kn.val]'kn.isLt :=
      hVertExtreme τ hτ_K Q hQ_vert_τ _
        (hSub_τ (left_mem_segment ℝ _ _)) _ (hSub_τ (right_mem_segment ℝ _ _)) hQ_seg
    rcases hW_rootCases with ⟨h0_eq, _⟩ | hNoQ
    · exact h0_eq
    · exfalso
      rcases hEnd with hEq | hEq
      · exact hNoQ k hEq.symm
      · exact hNoQ kn hEq.symm

  have hAvoidIn_s3 : ∀ x : ℝ × ℝ, (x ∈ polyEdgeSet2D P ∨ wRay P x = 1) →
      x ∈ (⋃ s ∈ segs_avoid, segment ℝ s.1 s.2) →
      pinchRoot = true ∧ P[0]? = some x := by
    intro x hx_dom hx_seg
    simp only [Set.mem_iUnion, exists_prop, segs_avoid, List.mem_flatMap] at hx_seg
    rcases hx_seg with ⟨seg, ⟨t, ht_other, hseg_mem⟩, hx_in_seg⟩
    have ht_filt := List.mem_filter.mp ht_other
    have ht_K : t ∈ K' := ht_filt.1
    have ht_ns := hOfDecTrue ht_filt.2
    obtain ⟨hy_hull, _⟩ := hSegs_sub c_min t seg hseg_mem x hx_in_seg
    have hy_carr : embedXYAtZ c_min x ∈ surfCarrier K' :=
      Set.mem_iUnion₂.mpr ⟨t, ht_K, hy_hull⟩
    have hx_edge : x ∈ polyEdgeSet2D P := by
      rcases hx_dom with hx_e | hw1
      · exact hx_e
      · by_contra hx_ne
        exact hW_inner x hx_ne hw1 hy_carr
    have hy_pl : embedXYAtZ c_min x ∈ plEdgeUnion W_γ := hEmbedPolyEdge x hx_edge
    have hy_eq_Q : embedXYAtZ c_min x = Q :=
      Set.mem_singleton_iff.mp (hW_nonSlice t ht_K ht_ns ⟨hy_hull, hy_pl⟩)
    have hx_eq_Q : x = projXY Q := by
      rw [← hProjEmbed c_min x, hy_eq_Q]
    have hW0_Q : W_γ[0]? = some Q := hQ_in_plEdge (hy_eq_Q ▸ hy_pl)
    refine ⟨hDecTrue _ hW0_Q, ?_⟩
    rw [hx_eq_Q]
    simp [P, List.getElem?_map, hW0_Q]

  obtain ⟨ear_idx, rk, V_ext, all_tris, hEarShell, hNodup_V2d, hPolyEdges,
      hEarSub, hAllAct, hConf2D, hUniqueBdry, hAvoidAll⟩ :=
    polyhedral_nonroot_ear_shelling_and_miter_ribbon P pinchRoot segs_avoid
      hP_simp hShoeP hAvoidIn_s3

  
  let V_2d : List (ℝ × ℝ) := P ++ V_ext
  have hSubLen : P.length ≤ V_2d.length :=
    le_trans (Nat.le_add_right P.length V_ext.length) (le_of_eq (List.length_append).symm)
  have hPW_len : P.length = W_γ.length := List.length_map _
  have hWV_len : W_γ.length ≤ V_2d.length := hPW_len ▸ hSubLen
  have h0_lt_V : 0 < V_2d.length := Nat.lt_of_lt_of_le h0_lt_P hSubLen

  let M_act : Finset (Fin V_2d.length) :=
    Finset.univ.filter (fun i : Fin V_2d.length =>
      i.val < P.length ∧ (pinchRoot = false ∨ 0 < i.val))
  let ιP : Fin P.length → Fin V_2d.length :=
    fun k => ⟨k.val, Nat.lt_of_lt_of_le k.isLt hSubLen⟩
  let ιW : Fin W_γ.length → Fin V_2d.length :=
    fun k => ⟨k.val, Nat.lt_of_lt_of_le k.isLt hWV_len⟩

  have hActIffW : ∀ k : Fin W_γ.length,
      ιW k ∈ M_act ↔ W_γ[k.val]'k.isLt ≠ Q := by
    intro k
    simp only [M_act, Finset.mem_filter, Finset.mem_univ, true_and, ιW, hPW_len, k.isLt]
    rcases hW_rootCases with ⟨h0_eq, hPosNe⟩ | hAllNe
    · have hPinchT : pinchRoot = true := hDecTrue _ h0_eq
      simp only [hPinchT, Bool.true_eq_false, false_or]
      constructor
      · intro hk_pos
        exact hPosNe k hk_pos
      · intro hk_ne
        by_contra hk0
        have hk_zero : k.val = 0 := by omega
        have hWk : W_γ[k.val]'k.isLt = Q := by
          have h0' : W_γ[0]'h0_lt_W = Q := Option.some.inj ((List.getElem?_eq_getElem h0_lt_W).symm.trans h0_eq)
          simpa [hk_zero] using h0'
        exact hk_ne hWk
    · have hW0_ne : W_γ[0]? ≠ some Q := by
        intro h0_eq
        have h0' : W_γ[0]'h0_lt_W = Q := Option.some.inj ((List.getElem?_eq_getElem h0_lt_W).symm.trans h0_eq)
        exact hAllNe ⟨0, h0_lt_W⟩ h0'
      have hPinchF : pinchRoot = false := hDecFalse _ hW0_ne
      simp [hPinchF, hAllNe k]

  let u_lo : Fin W_γ.length → R3 := fun k =>
    if hk : W_γ[k.val]'k.isLt ≠ Q then Classical.choose ((hW_verts k).2 hk) else 0
  let u_hi : Fin W_γ.length → R3 := fun k =>
    if hk : W_γ[k.val]'k.isLt ≠ Q then
      Classical.choose (Classical.choose_spec ((hW_verts k).2 hk)).2
    else 0
  have hu_props : ∀ k : Fin W_γ.length, W_γ[k.val]'k.isLt ≠ Q →
      u_lo k ∈ surfVertFinset K' ∧
      u_hi k ∈ surfVertFinset K' ∧
      (u_lo k) 2 < Q 2 ∧
      Q 2 < (u_hi k) 2 ∧
      W_γ[k.val]'k.isLt ∈ openSegment ℝ (u_lo k) (u_hi k) ∧
      (∀ t ∈ K', W_γ[k.val]'k.isLt ∈ surfTriHull t ↔
        u_lo k ∈ surfTriVerts t ∧ u_hi k ∈ surfTriVerts t) := by
    intro k hk
    have h1 := Classical.choose_spec ((hW_verts k).2 hk)
    have h2 := Classical.choose_spec h1.2
    dsimp only [u_lo, u_hi]
    rw [dif_pos hk, dif_pos hk]
    exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

  let slopes : Fin V_2d.length → ℝ × ℝ := fun i =>
    if hi : i.val < W_γ.length then
      let k : Fin W_γ.length := ⟨i.val, hi⟩
      let lo := u_lo k
      let hi_v := u_hi k
      (((hi_v 0 - lo 0) / (hi_v 2 - lo 2)), ((hi_v 1 - lo 1) / (hi_v 2 - lo 2)))
    else (0, 0)

  have hLiftEq : ∀ (k : Fin W_γ.length) (z : ℝ),
      liftPtAtZ c_min V_2d M_act slopes (ιW k) z = wLiftAtZ Q W_γ u_lo u_hi k z := by
    intro k z
    have hV_get : V_2d[k.val]'(ιW k).isLt = projXY (W_γ[k.val]'k.isLt) := by
      have hkP : k.val < P.length := by rw [hPW_len]; exact k.isLt
      change (P ++ V_ext)[k.val]'(ιW k).isLt = projXY (W_γ[k.val]'k.isLt)
      rw [List.getElem_append_left hkP]
      simp [P]
    by_cases hkQ : W_γ[k.val]'k.isLt = Q
    · have hNotAct : ιW k ∉ M_act := fun h => (hActIffW k).mp h hkQ
      dsimp only [liftPtAtZ, wLiftAtZ]
      rw [if_neg hNotAct, if_pos (hDecTrue _ hkQ), hV_get, hkQ]
      exact hEmbedProj c_min Q rfl
    · have hAct : ιW k ∈ M_act := (hActIffW k).mpr hkQ
      obtain ⟨_, _, hlo_lt, hhi_gt, hWk_seg, _⟩ := hu_props k hkQ
      let lo := u_lo k
      let hi_v := u_hi k
      have hden_ne : hi_v 2 - lo 2 ≠ 0 := by dsimp only [lo, hi_v]; linarith
      rw [openSegment_eq_image₂] at hWk_seg
      rcases hWk_seg with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, hWk_eq⟩
      dsimp only at hαβ hWk_eq
      have hWk_z : α * lo 2 + β * hi_v 2 = c_min := by
        have hz_eq : (α • lo + β • hi_v) 2 = (W_γ[k.val]'k.isLt) 2 := congrArg (fun v : R3 => v 2) hWk_eq
        simpa [c_min, (hW_verts k).1] using hz_eq
      have hα_val : α = (hi_v 2 - c_min) / (hi_v 2 - lo 2) := by
        rw [eq_div_iff hden_ne]
        linear_combination (hi_v 2) * hαβ - hWk_z
      have hβ_val : β = (c_min - lo 2) / (hi_v 2 - lo 2) := by
        rw [eq_div_iff hden_ne]
        linear_combination hWk_z - (lo 2) * hαβ
      have hWk0 : (W_γ[k.val]'k.isLt) 0 = α * lo 0 + β * hi_v 0 := by
        simpa using (congrArg (fun v : R3 => v 0) hWk_eq).symm
      have hWk1 : (W_γ[k.val]'k.isLt) 1 = α * lo 1 + β * hi_v 1 := by
        simpa using (congrArg (fun v : R3 => v 1) hWk_eq).symm
      dsimp only [liftPtAtZ, wLiftAtZ, slopes]
      rw [if_pos hAct, if_neg (hNotDecTrue _ hkQ)]
      simp only [ιW, k.isLt, ↓reduceDIte, hV_get, projXY]
      ext idx
      fin_cases idx
      · change (W_γ[k.val]'k.isLt) 0 + (z - c_min) * ((hi_v 0 - lo 0) / (hi_v 2 - lo 2)) =
            ((hi_v 2 - z) / (hi_v 2 - lo 2)) * lo 0 + ((z - lo 2) / (hi_v 2 - lo 2)) * hi_v 0
        rw [hWk0, hα_val, hβ_val]
        field_simp [hden_ne]
        ring
      · change (W_γ[k.val]'k.isLt) 1 + (z - c_min) * ((hi_v 1 - lo 1) / (hi_v 2 - lo 2)) =
            ((hi_v 2 - z) / (hi_v 2 - lo 2)) * lo 1 + ((z - lo 2) / (hi_v 2 - lo 2)) * hi_v 1
        rw [hWk1, hα_val, hβ_val]
        field_simp [hden_ne]
        ring
      · change z = ((hi_v 2 - z) / (hi_v 2 - lo 2)) * lo 2 + ((z - lo 2) / (hi_v 2 - lo 2)) * hi_v 2
        field_simp [hden_ne]
        ring

  let ear_sub : List (Fin V_2d.length × Fin V_2d.length × Fin V_2d.length) :=
    ear_idx.map (castTriIdx hSubLen)
  have hEarSubMem : ∀ t ∈ ear_sub, t ∈ all_tris := by
    intro t' ht'
    rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
    exact hEarSub t ht
  have hAllActM : ∀ t ∈ all_tris, t.1 ∈ M_act ∨ t.2.1 ∈ M_act ∨ t.2.2 ∈ M_act := by
    intro t ht
    rcases hAllAct t ht with h1 | h2 | h3
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hBdryPinchM : ∀ f : Fin V_2d.length × Fin V_2d.length, f.1 ≠ f.2 →
      (∃! t : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length,
        t ∈ all_tris ∧
        (f.1 = t.1 ∨ f.1 = t.2.1 ∨ f.1 = t.2.2) ∧
        (f.2 = t.1 ∨ f.2 = t.2.1 ∨ f.2 = t.2.2)) →
      f.1 ∉ M_act ∧ f.2 ∉ M_act := by
    intro f hne hex
    obtain ⟨h1, h2⟩ := hUniqueBdry f hne hex
    constructor
    · intro hm1
      rcases Finset.mem_filter.mp hm1 with ⟨_, hlt1, hp1⟩
      rcases h1 with hge1 | ⟨hpt, hz1⟩
      · omega
      · rcases hp1 with hpf | hpos1
        · rw [hpt] at hpf; cases hpf
        · omega
    · intro hm2
      rcases Finset.mem_filter.mp hm2 with ⟨_, hlt2, hp2⟩
      rcases h2 with hge2 | ⟨hpt, hz2⟩
      · omega
      · rcases hp2 with hpf | hpos2
        · rw [hpt] at hpf; cases hpf
        · omega

  
  have hKAvoid_pinch : ∀ t ∈ K_other, ∀ x ∈ surfTriHull t, ∀ s ∈ all_tris,
      x ∈ embedXYAtZ c_min '' triHull2D (eval2DTri V_2d s) →
      ∃ i : Fin V_2d.length,
        (i = s.1 ∨ i = s.2.1 ∨ i = s.2.2) ∧
        i ∉ M_act ∧
        x = embedXYAtZ c_min (V_2d[i.val]'i.isLt) ∧
        x ∈ surfTriVerts t ∧
        ((∀ u ∈ surfTriVerts t, u ≠ x → c_min < u 2) ∨
         (∀ u ∈ surfTriVerts t, u ≠ x → u 2 < c_min) ∨
         (∃ w_seg : R3,
           surfTriHull t ∩ {y : R3 | y 2 = c_min} = segment ℝ x w_seg ∧
           w_seg ≠ x ∧
           segment ℝ x w_seg ∩
             (⋃ r ∈ all_tris, embedXYAtZ c_min '' triHull2D (eval2DTri V_2d r)) = {x})) := by
    intro t ht_other x hx_hull s hs_all hx_in_s
    have ht_K : t ∈ K' := (List.mem_filter.mp ht_other).1
    rcases hx_in_s with ⟨p, hp_s, rfl⟩
    have hx_z : (embedXYAtZ c_min p) 2 = c_min := rfl
    obtain ⟨q₁, hq₁, q₂, hq₂, hx_seg_q⟩ := hHullSlicePts t ht_K _ hx_hull hx_z
    have hp_seg_avoid : p ∈ (⋃ seg ∈ segs_avoid, segment ℝ seg.1 seg.2) := by
      have hp_proj : p ∈ projXY '' segment ℝ q₁ q₂ := by
        rw [← hProjEmbed c_min p]
        exact Set.mem_image_of_mem _ hx_seg_q
      rw [hProjSeg] at hp_proj
      refine Set.mem_iUnion₂.mpr ⟨(projXY q₁, projXY q₂), ?_, hp_proj⟩
      exact List.mem_flatMap.mpr ⟨t, ht_other,
        List.mem_flatMap.mpr ⟨q₁, hq₁, List.mem_map.mpr ⟨q₂, hq₂, rfl⟩⟩⟩
    have hp_all_2d : p ∈ (⋃ tr ∈ all_tris.map (eval2DTri V_2d), triHull2D tr) :=
      Set.mem_iUnion₂.mpr ⟨eval2DTri V_2d s, List.mem_map_of_mem hs_all, hp_s⟩
    obtain ⟨hPinchT, hP0_p⟩ := hAvoidAll p hp_all_2d hp_seg_avoid
    have hW0_Q : W_γ[0]? = some Q := hOfDecTrue hPinchT
    have hP0_Q : P[0]? = some (projXY Q) := by simp only [P, List.getElem?_map, hW0_Q, Option.map_some]
    have hp_eq_Q : p = projXY Q := Option.some.inj (hP0_p.symm.trans hP0_Q)
    have hx_eq_Q : embedXYAtZ c_min p = Q := by
      rw [hp_eq_Q]
      exact hEmbedProj c_min Q rfl
    let i₀ : Fin V_2d.length := ⟨0, h0_lt_V⟩
    have hi₀_not_act : i₀ ∉ M_act := by
      intro hm
      rcases Finset.mem_filter.mp hm with ⟨_, _, hpf | hpos⟩
      · rw [hPinchT] at hpf; cases hpf
      · exact Nat.lt_irrefl 0 hpos
    have hV2d_0 : V_2d[i₀.val]'i₀.isLt = p := by
      change (P ++ V_ext)[0]'h0_lt_V = p
      rw [List.getElem_append_left h0_lt_P]
      exact Option.some.inj ((List.getElem?_eq_getElem h0_lt_P).symm.trans hP0_p)
    
    obtain ⟨t₀, ht₀_ear, ht₀_0, _⟩ := hPolyEdges ⟨0, h0_lt_P⟩
    let r₀ : Fin V_2d.length × Fin V_2d.length × Fin V_2d.length := castTriIdx hSubLen t₀
    have hr₀_all : r₀ ∈ all_tris := hEarSub t₀ ht₀_ear
    have hi₀_r₀ : i₀ = r₀.1 ∨ i₀ = r₀.2.1 ∨ i₀ = r₀.2.2 := by
      rcases ht₀_0 with h | h | h
      · left
        have hv : (0 : ℕ) = t₀.1.val := congrArg Fin.val h
        exact Fin.ext hv
      · right; left
        have hv : (0 : ℕ) = t₀.2.1.val := congrArg Fin.val h
        exact Fin.ext hv
      · right; right
        have hv : (0 : ℕ) = t₀.2.2.val := congrArg Fin.val h
        exact Fin.ext hv
    let tr_s := eval2DTri V_2d s
    let tr_r := eval2DTri V_2d r₀
    have htr_s_mem : tr_s ∈ all_tris.map (eval2DTri V_2d) := List.mem_map_of_mem hs_all
    have htr_r_mem : tr_r ∈ all_tris.map (eval2DTri V_2d) := List.mem_map_of_mem hr₀_all
    have hp_vert_r : p ∈ ({tr_r.1, tr_r.2.1, tr_r.2.2} : Set (ℝ × ℝ)) := by
      rw [← hV2d_0]
      rcases hi₀_r₀ with h | h | h
      · left; exact congrArg (fun idx : Fin V_2d.length => V_2d[idx.val]'idx.isLt) h
      · right; left; exact congrArg (fun idx : Fin V_2d.length => V_2d[idx.val]'idx.isLt) h
      · right; right; exact congrArg (fun idx : Fin V_2d.length => V_2d[idx.val]'idx.isLt) h
    have hp_inter_2d : p ∈ convexHull ℝ
        (({tr_s.1, tr_s.2.1, tr_s.2.2} : Set (ℝ × ℝ)) ∩ {tr_r.1, tr_r.2.1, tr_r.2.2}) := by
      rw [← hConf2D.2.2.2 tr_s htr_s_mem tr_r htr_r_mem]
      exact ⟨hp_s, subset_convexHull ℝ _ hp_vert_r⟩
    have hp_vert_s : p ∈ ({tr_s.1, tr_s.2.1, tr_s.2.2} : Set (ℝ × ℝ)) := by
      by_contra hp_not_s
      have hdet_pos : 0 < det2D (tr_r.2.1 - tr_r.1) (tr_r.2.2 - tr_r.1) :=
        hConf2D.2.1 tr_r htr_r_mem
      rcases hp_vert_r with hp_r1 | hp_r2 | hp_r3
      · have hSub : ({tr_s.1, tr_s.2.1, tr_s.2.2} : Set (ℝ × ℝ)) ∩ {tr_r.1, tr_r.2.1, tr_r.2.2} ⊆
            {tr_r.2.1, tr_r.2.2} := by
          rintro z ⟨hzs, hzr⟩
          rcases hzr with h1 | h2 | h3
          · exact absurd (hp_r1.trans h1.symm ▸ hzs) hp_not_s
          · exact Or.inl h2
          · exact Or.inr h3
        have hp_seg2 := convexHull_mono hSub hp_inter_2d
        rw [convexHull_pair, segment_eq_image₂] at hp_seg2
        rcases hp_seg2 with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hp_comb⟩
        dsimp only at hab hp_comb
        have ha : a = 1 - b := by linarith
        have hc1 : (1 - b) * tr_r.2.1.1 + b * tr_r.2.2.1 = tr_r.1.1 := by
          simpa only [ha, hp_r1, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hp_comb
        have hc2 : (1 - b) * tr_r.2.1.2 + b * tr_r.2.2.2 = tr_r.1.2 := by
          simpa only [ha, hp_r1, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hp_comb
        have hdet0 : det2D (tr_r.2.1 - tr_r.1) (tr_r.2.2 - tr_r.1) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          rw [← hc1, ← hc2]
          ring
        linarith
      · have hSub : ({tr_s.1, tr_s.2.1, tr_s.2.2} : Set (ℝ × ℝ)) ∩ {tr_r.1, tr_r.2.1, tr_r.2.2} ⊆
            {tr_r.1, tr_r.2.2} := by
          rintro z ⟨hzs, hzr⟩
          rcases hzr with h1 | h2 | h3
          · exact Or.inl h1
          · exact absurd (hp_r2.trans h2.symm ▸ hzs) hp_not_s
          · exact Or.inr h3
        have hp_seg2 := convexHull_mono hSub hp_inter_2d
        rw [convexHull_pair, segment_eq_image₂] at hp_seg2
        rcases hp_seg2 with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hp_comb⟩
        dsimp only at hab hp_comb
        have ha : a = 1 - b := by linarith
        have hc1 : (1 - b) * tr_r.1.1 + b * tr_r.2.2.1 = tr_r.2.1.1 := by
          simpa only [ha, hp_r2, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hp_comb
        have hc2 : (1 - b) * tr_r.1.2 + b * tr_r.2.2.2 = tr_r.2.1.2 := by
          simpa only [ha, hp_r2, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hp_comb
        have hdet0 : det2D (tr_r.2.1 - tr_r.1) (tr_r.2.2 - tr_r.1) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          rw [← hc1, ← hc2]
          ring
        linarith
      · have hSub : ({tr_s.1, tr_s.2.1, tr_s.2.2} : Set (ℝ × ℝ)) ∩ {tr_r.1, tr_r.2.1, tr_r.2.2} ⊆
            {tr_r.1, tr_r.2.1} := by
          rintro z ⟨hzs, hzr⟩
          rcases hzr with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd (hp_r3.trans h3.symm ▸ hzs) hp_not_s
        have hp_seg2 := convexHull_mono hSub hp_inter_2d
        rw [convexHull_pair, segment_eq_image₂] at hp_seg2
        rcases hp_seg2 with ⟨⟨a, b⟩, ⟨_, _, hab⟩, hp_comb⟩
        dsimp only at hab hp_comb
        have ha : a = 1 - b := by linarith
        have hp_r3' : p = tr_r.2.2 := hp_r3
        have hc1 : (1 - b) * tr_r.1.1 + b * tr_r.2.1.1 = tr_r.2.2.1 := by
          simpa only [ha, hp_r3', Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hp_comb
        have hc2 : (1 - b) * tr_r.1.2 + b * tr_r.2.1.2 = tr_r.2.2.2 := by
          simpa only [ha, hp_r3', Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hp_comb
        have hdet0 : det2D (tr_r.2.1 - tr_r.1) (tr_r.2.2 - tr_r.1) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          rw [← hc1, ← hc2]
          ring
        linarith
    have hi₀_s : i₀ = s.1 ∨ i₀ = s.2.1 ∨ i₀ = s.2.2 := by
      rw [← hV2d_0] at hp_vert_s
      rcases hp_vert_s with h1 | h2 | h3
      · left; exact Fin.ext ((hNodup_V2d.getElem_inj_iff).mp h1)
      · right; left; exact Fin.ext ((hNodup_V2d.getElem_inj_iff).mp h2)
      · right; right; exact Fin.ext ((hNodup_V2d.getElem_inj_iff).mp h3)
    have hQ_vert_t : Q ∈ surfTriVerts t := hVertInHull Q hQ_vertFinset t ht_K (hx_eq_Q ▸ hx_hull)
    refine ⟨i₀, hi₀_s, hi₀_not_act, by rw [hV2d_0], hx_eq_Q.symm ▸ hQ_vert_t, ?_⟩
    rw [hx_eq_Q]
    
    have hClassifyAtQ : ∀ (b d : R3),
        surfTriVerts t = {Q, b, d} →
        b ∈ surfTriVerts t →
        d ∈ surfTriVerts t →
        (b, d) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
        (∀ u ∈ surfTriVerts t, u ≠ Q → c_min < u 2) ∨
        (∀ u ∈ surfTriVerts t, u ≠ Q → u 2 < c_min) ∨
        (∃ w_seg : R3,
          surfTriHull t ∩ {y : R3 | y 2 = c_min} = segment ℝ Q w_seg ∧
          w_seg ≠ Q ∧
          segment ℝ Q w_seg ∩
            (⋃ r ∈ all_tris, embedXYAtZ c_min '' triHull2D (eval2DTri V_2d r)) = {Q}) := by
      intro b d hVertsEq hb_mem hd_mem hbd_mem
      have hb_ne_Q : b ≠ Q := by
        intro hEq
        apply hConf'.2.1 t ht_K
        have hPairEq : surfTriVerts t = {Q, d} := by
          rw [hVertsEq, hEq, Set.insert_idem]
        rw [hPairEq]
        exact collinear_pair ℝ Q d
      have hd_ne_Q : d ≠ Q := by
        intro hEq
        apply hConf'.2.1 t ht_K
        have hPairEq : surfTriVerts t = {b, Q} := by
          rw [hVertsEq, hEq, Set.insert_comm Q b, Set.pair_eq_singleton]
        rw [hPairEq]
        exact collinear_pair ℝ b Q
      have hb_ne_c : b 2 ≠ c_min := fun h => hb_ne_Q ((hUniqueZ t ht_K b hb_mem).mp h)
      have hd_ne_c : d 2 ≠ c_min := fun h => hd_ne_Q ((hUniqueZ t ht_K d hd_mem).mp h)
      have hSub3 : ((b 2 < c_min ∧ c_min < d 2) ∨ (d 2 < c_min ∧ c_min < b 2)) →
          ∃ w_seg : R3,
            surfTriHull t ∩ {y : R3 | y 2 = c_min} = segment ℝ Q w_seg ∧
            w_seg ≠ Q ∧
            segment ℝ Q w_seg ∩
              (⋃ r ∈ all_tris, embedXYAtZ c_min '' triHull2D (eval2DTri V_2d r)) = {Q} := by
        intro hstrad
        let w_seg : R3 := ((d 2 - c_min) / (d 2 - b 2)) • b + ((c_min - b 2) / (d 2 - b 2)) • d
        obtain ⟨hQ_pts, hw_pts, hSliceSub⟩ := hSliceOneEq c_min t Q b d hQ_vert_t hbd_mem rfl hstrad
        have hHullEq : surfTriHull t = surfTriHull (Q, b, d) := by
          dsimp only [surfTriHull]
          rw [hVertsEq]
          rfl
        have hInterEq : surfTriHull t ∩ {y : R3 | y 2 = c_min} = segment ℝ Q w_seg := by
          apply Set.Subset.antisymm
          · rintro y ⟨hy_h, hy_c⟩
            rw [hHullEq] at hy_h
            obtain ⟨w_a, w_b, w_d, hwa, hwb, hwd, hw_s, rfl⟩ := hTriBary (Q, b, d) y hy_h
            exact hSliceSub w_a w_b w_d hwa hwb hwd hw_s hy_c
          · intro y hy_seg
            obtain ⟨hw_h, hw_c⟩ := hPts_sub c_min t w_seg hw_pts
            refine ⟨(convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ hQ_vert_t) hw_h hy_seg, ?_⟩
            rw [segment_eq_image₂] at hy_seg
            rcases hy_seg with ⟨⟨α, β⟩, ⟨_, _, hαβ⟩, rfl⟩
            dsimp only at hαβ ⊢
            change α * Q 2 + β * w_seg 2 = c_min
            rw [hw_c]
            dsimp only [c_min]
            linear_combination (Q 2) * hαβ
        have hw_ne_Q : w_seg ≠ Q := by
          intro hEq
          have hden_ne : d 2 - b 2 ≠ 0 := by
            rcases hstrad with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          have h1 : 0 ≤ (d 2 - c_min) / (d 2 - b 2) := by
            rcases hstrad with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact div_nonneg (by linarith) (by linarith)
            · have hflip : (d 2 - c_min) / (d 2 - b 2) = (c_min - d 2) / (b 2 - d 2) := by
                field_simp [hden_ne, show b 2 - d 2 ≠ 0 by linarith]; ring
              rw [hflip]
              exact div_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ (c_min - b 2) / (d 2 - b 2) := by
            rcases hstrad with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact div_nonneg (by linarith) (by linarith)
            · have hflip : (c_min - b 2) / (d 2 - b 2) = (b 2 - c_min) / (b 2 - d 2) := by
                field_simp [hden_ne, show b 2 - d 2 ≠ 0 by linarith]; ring
              rw [hflip]
              exact div_nonneg (by linarith) (by linarith)
          have hsum : (d 2 - c_min) / (d 2 - b 2) + (c_min - b 2) / (d 2 - b 2) = 1 := by
            field_simp [hden_ne]; ring
          have hQ_in_bd : Q ∈ convexHull ℝ ({b, d} : Set R3) := by
            rw [convexHull_pair, segment_eq_image₂]
            exact ⟨(_, _), ⟨h1, h2, hsum⟩, hEq⟩
          exact hNotMemTwoSpan (hConf'.2.1 t ht_K) Q b d hVertsEq hQ_in_bd
        have hSegInter : segment ℝ Q w_seg ∩
            (⋃ r ∈ all_tris, embedXYAtZ c_min '' triHull2D (eval2DTri V_2d r)) = {Q} := by
          apply Set.Subset.antisymm
          · rintro z ⟨hz_seg, hz_all⟩
            simp only [Set.mem_iUnion, exists_prop] at hz_all
            rcases hz_all with ⟨r, hr_all, q, hq_r, rfl⟩
            have hq_seg : q ∈ segment ℝ (projXY Q) (projXY w_seg) := by
              rw [← hProjSeg, ← hProjEmbed c_min q]
              exact Set.mem_image_of_mem _ hz_seg
            have hq_avoid : q ∈ (⋃ seg ∈ segs_avoid, segment ℝ seg.1 seg.2) := by
              refine Set.mem_iUnion₂.mpr ⟨(projXY Q, projXY w_seg), ?_, hq_seg⟩
              exact List.mem_flatMap.mpr ⟨t, ht_other,
                List.mem_flatMap.mpr ⟨Q, hQ_pts, List.mem_map.mpr ⟨w_seg, hw_pts, rfl⟩⟩⟩
            have hq_2d : q ∈ (⋃ tr ∈ all_tris.map (eval2DTri V_2d), triHull2D tr) :=
              Set.mem_iUnion₂.mpr ⟨eval2DTri V_2d r, List.mem_map_of_mem hr_all, hq_r⟩
            obtain ⟨_, hP0_q⟩ := hAvoidAll q hq_2d hq_avoid
            have hq_eq_Q : q = projXY Q := Option.some.inj (hP0_q.symm.trans hP0_Q)
            rw [hq_eq_Q, hEmbedProj c_min Q rfl]
            exact rfl
          · intro z hz
            rw [Set.mem_singleton_iff.mp hz]
            refine ⟨left_mem_segment ℝ Q w_seg, Set.mem_iUnion₂.mpr ⟨s, hs_all, ?_⟩⟩
            rw [← hx_eq_Q]
            exact Set.mem_image_of_mem _ hp_s
        exact ⟨w_seg, hInterEq, hw_ne_Q, hSegInter⟩
      rcases lt_or_gt_of_ne hb_ne_c with hb_lt | hb_gt <;>
        rcases lt_or_gt_of_ne hd_ne_c with hd_lt | hd_gt
      · right; left
        intro u hu hu_ne
        rw [hVertsEq] at hu
        rcases hu with rfl | rfl | rfl
        · exact absurd rfl hu_ne
        · exact hb_lt
        · exact hd_lt
      · exact Or.inr (Or.inr (hSub3 (Or.inl ⟨hb_lt, hd_gt⟩)))
      · exact Or.inr (Or.inr (hSub3 (Or.inr ⟨hd_lt, hb_gt⟩)))
      · left
        intro u hu hu_ne
        rw [hVertsEq] at hu
        rcases hu with rfl | rfl | rfl
        · exact absurd rfl hu_ne
        · exact hb_gt
        · exact hd_gt
    have hv1 : t.1 ∈ surfTriVerts t := Or.inl rfl
    have hv2 : t.2.1 ∈ surfTriVerts t := Or.inr (Or.inl rfl)
    have hv3 : t.2.2 ∈ surfTriVerts t := Or.inr (Or.inr rfl)
    have he1 : (t.1, t.2.1) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := List.mem_cons_self
    have he2 : (t.2.1, t.2.2) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] :=
      List.Mem.tail _ List.mem_cons_self
    have he3 : (t.2.2, t.1) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] :=
      List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)
    rcases hQ_vert_t with hQt1 | hQt2 | hQt3
    · refine hClassifyAtQ t.2.1 t.2.2 ?_ hv2 hv3 he2
      dsimp only [surfTriVerts]; rw [← hQt1]
    · refine hClassifyAtQ t.2.2 t.1 ?_ hv3 hv1 he3
      dsimp only [surfTriVerts]
      rw [← hQt2, Set.insert_comm t.1 Q, Set.pair_comm t.1 t.2.2]
    · refine hClassifyAtQ t.1 t.2.1 ?_ hv1 hv2 he1
      dsimp only [surfTriVerts]
      rw [← hQt3, Set.pair_comm t.2.1 Q, Set.insert_comm t.1 Q]

  
  obtain ⟨δ₁, hδ₁_pos, hCollarAt⟩ :=
    slanted_collar_trim_and_complexity_drop K' Q W_γ S₁_open S₂_open u_lo u_hi ear_idx rk
      hConf' hGen' hPos' hLinks hSlice hu_props hEarShell
  obtain ⟨δ₂, hδ₂_pos, hHomeoAt⟩ :=
    pinched_bicollar_tet_slide_global_homeo_in_mesh c_min V_2d M_act slopes ear_sub all_tris K_other
      hNodup_V2d hConf2D hEarSubMem hAllActM hBdryPinchM hKAvoid_pinch

  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hδ_lt1 : δ < δ₁ := by
    dsimp only [δ]
    linarith [min_le_left δ₁ δ₂]
  have hδ_lt2 : δ < δ₂ := by
    dsimp only [δ]
    linarith [min_le_right δ₁ δ₂]

  obtain ⟨U₁_plus', U₂_plus', U₁_trim', U₂_trim', D_elev', D_dep',
      V_γ_hi', V_γ_lo', z_dep_W, z_elev_W, hSpec⟩ :=
    hCollarAt δ ⟨hδ_pos, hδ_lt1⟩
  obtain ⟨hConf_K1', hGen_K1', hLex_K1',
      hConf_K2', hGen_K2', hLex_K2',
      hK'_eq1, hK'_eq2,
      hConf_P1n2, hConf_P1D, hConf_P2n1, hConf_P2D,
      hSimp_lo', hSimp_hi', hCapParam_lo, hCapParam_hi,
      hInt_P1n2', hInt_DdepK', hInt_P2n1', hInt_DelevK',
      hNe_P1', hPre_P1', hNe_U2o', hPre_U2o', hNe_Ddep', hPre_Ddep',
      hNe_P2', hPre_P2', hNe_U1o', hPre_U1o', hNe_Delev', hPre_Delev',
      hNormGuard', hz_eq_Q, hz_bounds,
      hDelev_carr, hDdep_carr,
      ⟨S₁_fixed, S₂_fixed, hS1_fix_cases, hS2_fix_cases,
        hU1t_eq, hU1p_eq, hU2p_eq, hU2t_eq⟩⟩ := hSpec

  let z_dep_V : Fin V_2d.length → ℝ := fun i =>
    if hi : i.val < W_γ.length then z_dep_W ⟨i.val, hi⟩ else c_min
  let z_elev_V : Fin V_2d.length → ℝ := fun i =>
    if hi : i.val < W_γ.length then z_elev_W ⟨i.val, hi⟩ else c_min

  have hzV_act : ∀ i ∈ M_act,
      z_dep_V i ∈ Set.Ioo (c_min - δ) c_min ∧ z_elev_V i ∈ Set.Ioo c_min (c_min + δ) := by
    intro i hi_act
    have hi_P : i.val < P.length := (Finset.mem_filter.mp hi_act).2.1
    have hi_W : i.val < W_γ.length := hPW_len ▸ hi_P
    let k : Fin W_γ.length := ⟨i.val, hi_W⟩
    have hi_eq : i = ιW k := Fin.ext rfl
    have hk_ne : W_γ[k.val]'k.isLt ≠ Q := (hActIffW k).mp (hi_eq ▸ hi_act)
    obtain ⟨h1, h2, _, _⟩ := hz_bounds k hk_ne
    dsimp only [z_dep_V, z_elev_V]
    rw [dif_pos hi_W, dif_pos hi_W]
    exact ⟨h1, h2⟩

  have hzV_inact : ∀ i ∉ M_act, z_dep_V i = c_min ∧ z_elev_V i = c_min := by
    intro i hi_not_act
    by_cases hi_W : i.val < W_γ.length
    · let k : Fin W_γ.length := ⟨i.val, hi_W⟩
      have hi_eq : i = ιW k := Fin.ext rfl
      have hk_Q : W_γ[k.val]'k.isLt = Q := by
        by_contra hk_ne
        exact hi_not_act (hi_eq ▸ (hActIffW k).mpr hk_ne)
      dsimp only [z_dep_V, z_elev_V]
      rw [dif_pos hi_W, dif_pos hi_W]
      exact hz_eq_Q k hk_Q
    · dsimp only [z_dep_V, z_elev_V]
      rw [dif_neg hi_W, dif_neg hi_W]
      exact ⟨rfl, rfl⟩

  obtain ⟨Φ₁', Φ₁_inv', hPL_Φ₁', hFixAvoid, hFixFar, hFixWing, hCapImg, hWallImg⟩ :=
    hHomeoAt δ ⟨hδ_pos, hδ_lt2⟩ z_dep_V z_elev_V hzV_act hzV_inact

  
  have hInt_P1D' : surfCarrier U₁_plus' ∩ surfCarrier D_dep' = plEdgeUnion V_γ_lo' := by
    apply Set.Subset.antisymm
    · intro y ⟨hy1, hyD⟩
      rw [← hInt_DdepK']
      exact ⟨hyD, hK'_eq1 ▸ Or.inl hy1⟩
    · intro y hy
      exact ⟨(hInt_P1n2' ▸ hy).1, (hInt_DdepK' ▸ hy).1⟩
  have hInt_Dn2' : surfCarrier D_dep' ∩ surfCarrier U₂_trim' = plEdgeUnion V_γ_lo' := by
    apply Set.Subset.antisymm
    · intro y ⟨hyD, hy2⟩
      rw [← hInt_DdepK']
      exact ⟨hyD, hK'_eq1 ▸ Or.inr hy2⟩
    · intro y hy
      exact ⟨(hInt_DdepK' ▸ hy).1, (hInt_P1n2' ▸ hy).2⟩
  have hInt_P2D' : surfCarrier U₂_plus' ∩ surfCarrier D_elev' = plEdgeUnion V_γ_hi' := by
    apply Set.Subset.antisymm
    · intro y ⟨hy2, hyD⟩
      rw [← hInt_DelevK']
      exact ⟨hyD, hK'_eq2 ▸ Or.inl hy2⟩
    · intro y hy
      exact ⟨(hInt_P2n1' ▸ hy).1, (hInt_DelevK' ▸ hy).1⟩
  have hInt_Dn1' : surfCarrier D_elev' ∩ surfCarrier U₁_trim' = plEdgeUnion V_γ_hi' := by
    apply Set.Subset.antisymm
    · intro y ⟨hyD, hy1⟩
      rw [← hInt_DelevK']
      exact ⟨hyD, hK'_eq2 ▸ Or.inr hy1⟩
    · intro y hy
      exact ⟨(hInt_DelevK' ▸ hy).1, (hInt_P2n1' ▸ hy).2⟩

  have hSph_K1' : IsPoly2Sphere (U₁_trim' ++ D_elev') :=
    hCapBuilder U₁_trim' U₂_plus' D_elev' V_γ_hi' hConf_K1' hSimp_hi'
      (hK'_eq2.trans (Set.union_comm _ _)) (Set.inter_comm _ _ ▸ hInt_P2n1')
      (Set.inter_comm _ _ ▸ hInt_Dn1') hNe_U1o' hPre_U1o' hNe_P2' hPre_P2' hCapParam_hi
  have hSph_K2' : IsPoly2Sphere (U₂_trim' ++ D_dep') :=
    hCapBuilder U₂_trim' U₁_plus' D_dep' V_γ_lo' hConf_K2' hSimp_lo'
      (hK'_eq1.trans (Set.union_comm _ _)) (Set.inter_comm _ _ ▸ hInt_P1n2')
      (Set.inter_comm _ _ ▸ hInt_Dn2') hNe_U2o' hPre_U2o' hNe_P1' hPre_P1' hCapParam_lo
  have hSph_Cap1' : IsPoly2Sphere (U₁_plus' ++ D_dep') :=
    hCapBuilder U₁_plus' U₂_trim' D_dep' V_γ_lo' hConf_P1D hSimp_lo'
      hK'_eq1 hInt_P1n2' hInt_P1D' hNe_P1' hPre_P1' hNe_U2o' hPre_U2o' hCapParam_lo
  have hSph_Cap2' : IsPoly2Sphere (U₂_plus' ++ D_elev') :=
    hCapBuilder U₂_plus' U₁_trim' D_elev' V_γ_hi' hConf_P2D hSimp_hi'
      hK'_eq2 hInt_P2n1' hInt_P2D' hNe_P2' hPre_P2' hNe_U1o' hPre_U1o' hCapParam_hi
  have hSph_Orig1' : IsPoly2Sphere (U₁_plus' ++ U₂_trim') := by
    obtain ⟨_, domTris, f, h1, h2, h3, h4, h5, h6⟩ := hSphere'
    exact ⟨hConf_P1n2, domTris, f, h1, h2, h3, h4, h5,
      h6.trans (hK'_eq1.trans (hCarrierAppend U₁_plus' U₂_trim').symm)⟩
  have hSph_Orig2' : IsPoly2Sphere (U₂_plus' ++ U₁_trim') := by
    obtain ⟨_, domTris, f, h1, h2, h3, h4, h5, h6⟩ := hSphere'
    exact ⟨hConf_P2n1, domTris, f, h1, h2, h3, h4, h5,
      h6.trans (hK'_eq2.trans (hCarrierAppend U₂_plus' U₁_trim').symm)⟩

  
  have hEdgeInAll : ∀ k : Fin W_γ.length,
      let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
      ιW k ≠ ιW kn ∧
      ∃ s ∈ all_tris,
        (ιW k = s.1 ∨ ιW k = s.2.1 ∨ ιW k = s.2.2) ∧
        (ιW kn = s.1 ∨ ιW kn = s.2.1 ∨ ιW kn = s.2.2) := by
    intro k
    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    have hkP_lt : k.val < P.length := by rw [hPW_len]; exact k.isLt
    let kP : Fin P.length := ⟨k.val, hkP_lt⟩
    let knP : Fin P.length := ⟨(kP.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt kP.isLt)⟩
    have hNeP : P[kP.val]'kP.isLt ≠ P[knP.val]'knP.isLt := hP_simp.2.1 kP
    have hk_ne_kn : ιW k ≠ ιW kn := by
      intro hEq
      have hval : k.val = kn.val := congrArg (Fin.val : Fin V_2d.length → ℕ) hEq
      have hkn_val : knP.val = kn.val := by dsimp only [knP, kn, kP]; rw [hPW_len]
      have hkP_eq : kP = knP := Fin.ext (hval.trans hkn_val.symm)
      exact hNeP (congrArg (fun idx : Fin P.length => P[idx.val]'idx.isLt) hkP_eq)
    obtain ⟨t, ht_ear, ht1, ht2⟩ := hPolyEdges kP
    refine ⟨hk_ne_kn, castTriIdx hSubLen t, hEarSub t ht_ear, ?_, ?_⟩
    · rcases ht1 with h | h | h
      · left; exact Fin.ext (show k.val = t.1.val from congrArg Fin.val h)
      · right; left; exact Fin.ext (show k.val = t.2.1.val from congrArg Fin.val h)
      · right; right; exact Fin.ext (show k.val = t.2.2.val from congrArg Fin.val h)
    · have hkn_eq : kn.val = knP.val := by dsimp only [kn, knP, kP]; rw [hPW_len]
      rcases ht2 with h | h | h
      · left; exact Fin.ext (show kn.val = t.1.val from hkn_eq.trans (congrArg Fin.val h))
      · right; left; exact Fin.ext (show kn.val = t.2.1.val from hkn_eq.trans (congrArg Fin.val h))
      · right; right; exact Fin.ext (show kn.val = t.2.2.val from hkn_eq.trans (congrArg Fin.val h))

  have hwLiftEnd : ∀ b : Fin W_γ.length, W_γ[b.val]'b.isLt ≠ Q →
      wLiftAtZ Q W_γ u_lo u_hi b ((u_hi b) 2) = u_hi b ∧
      wLiftAtZ Q W_γ u_lo u_hi b ((u_lo b) 2) = u_lo b := by
    intro b hb_ne
    obtain ⟨_, _, hlo_lt, hhi_gt, _, _⟩ := hu_props b hb_ne
    have hden_ne : (u_hi b) 2 - (u_lo b) 2 ≠ 0 := by linarith
    dsimp only [wLiftAtZ]
    constructor
    · rw [if_neg (hNotDecTrue _ hb_ne), sub_self, zero_div, zero_smul, zero_add, div_self hden_ne, one_smul]
    · rw [if_neg (hNotDecTrue _ hb_ne), sub_self, zero_div, zero_smul, add_zero, div_self hden_ne, one_smul]

  have hFixS1 : ∀ x ∈ S₁_fixed, Φ₁' x = x := by
    intro x hx
    rcases hS1_fix_cases x hx with hAv | hFar | ⟨a, b, haQ, hbNe, hab_adj, hx_wing⟩
    · exact hFixAvoid x hAv
    · exact hFixFar x hFar
    · have ha_not : ιW a ∉ M_act := fun h => (hActIffW a).mp h haQ
      have hb_act : ιW b ∈ M_act := (hActIffW b).mpr hbNe
      have hex_s : ∃ s ∈ all_tris,
          (ιW a = s.1 ∨ ιW a = s.2.1 ∨ ιW a = s.2.2) ∧
          (ιW b = s.1 ∨ ιW b = s.2.1 ∨ ιW b = s.2.2) := by
        rcases hab_adj with hba | hab
        · obtain ⟨_, s, hs, h1, h2⟩ := hEdgeInAll a
          have hb_eq : ιW b = ιW ⟨(a.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ :=
            Fin.ext hba
          exact ⟨s, hs, h1, hb_eq ▸ h2⟩
        · obtain ⟨_, s, hs, h1, h2⟩ := hEdgeInAll b
          have ha_eq : ιW a = ιW ⟨(b.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt)⟩ :=
            Fin.ext hab
          exact ⟨s, hs, ha_eq ▸ h2, h1⟩
      have hz_hi : c_min + 2 * δ ≤ (u_hi b) 2 := (hz_bounds b hbNe).2.2.2
      have hLa : liftPtAtZ c_min V_2d M_act slopes (ιW a) c_min = Q := by
        rw [hLiftEq a c_min]
        dsimp only [wLiftAtZ]
        rw [if_pos (hDecTrue _ haQ)]
      have hLb1 : liftPtAtZ c_min V_2d M_act slopes (ιW b) (c_min + 2 * δ) =
          wLiftAtZ Q W_γ u_lo u_hi b (Q 2 + 2 * δ) := hLiftEq b (c_min + 2 * δ)
      have hLb2 : liftPtAtZ c_min V_2d M_act slopes (ιW b) ((u_hi b) 2) = u_hi b :=
        (hLiftEq b ((u_hi b) 2)).trans (hwLiftEnd b hbNe).1
      refine (hFixWing (ιW a) (ιW b) ha_not hb_act hex_s).1 ((u_hi b) 2) hz_hi x ?_
      rwa [hLa, hLb1, hLb2]

  have hFixS2 : ∀ x ∈ S₂_fixed, Φ₁' x = x := by
    intro x hx
    rcases hS2_fix_cases x hx with hAv | hFar | ⟨a, b, haQ, hbNe, hab_adj, hx_wing⟩
    · exact hFixAvoid x hAv
    · exact hFixFar x hFar
    · have ha_not : ιW a ∉ M_act := fun h => (hActIffW a).mp h haQ
      have hb_act : ιW b ∈ M_act := (hActIffW b).mpr hbNe
      have hex_s : ∃ s ∈ all_tris,
          (ιW a = s.1 ∨ ιW a = s.2.1 ∨ ιW a = s.2.2) ∧
          (ιW b = s.1 ∨ ιW b = s.2.1 ∨ ιW b = s.2.2) := by
        rcases hab_adj with hba | hab
        · obtain ⟨_, s, hs, h1, h2⟩ := hEdgeInAll a
          have hb_eq : ιW b = ιW ⟨(a.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ :=
            Fin.ext hba
          exact ⟨s, hs, h1, hb_eq ▸ h2⟩
        · obtain ⟨_, s, hs, h1, h2⟩ := hEdgeInAll b
          have ha_eq : ιW a = ιW ⟨(b.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt)⟩ :=
            Fin.ext hab
          exact ⟨s, hs, ha_eq ▸ h2, h1⟩
      have hz_lo : (u_lo b) 2 ≤ c_min - 2 * δ := (hz_bounds b hbNe).2.2.1
      have hLa : liftPtAtZ c_min V_2d M_act slopes (ιW a) c_min = Q := by
        rw [hLiftEq a c_min]
        dsimp only [wLiftAtZ]
        rw [if_pos (hDecTrue _ haQ)]
      have hLb1 : liftPtAtZ c_min V_2d M_act slopes (ιW b) ((u_lo b) 2) = u_lo b :=
        (hLiftEq b ((u_lo b) 2)).trans (hwLiftEnd b hbNe).2
      have hLb2 : liftPtAtZ c_min V_2d M_act slopes (ιW b) (c_min - 2 * δ) =
          wLiftAtZ Q W_γ u_lo u_hi b (Q 2 - 2 * δ) := hLiftEq b (c_min - 2 * δ)
      refine (hFixWing (ιW a) (ιW b) ha_not hb_act hex_s).2 ((u_lo b) 2) hz_lo x ?_
      rwa [hLa, hLb1, hLb2]

  have hWallEq : ∀ (zb_V zt_V : Fin V_2d.length → ℝ) (zb_W zt_W : Fin W_γ.length → ℝ),
      (∀ k : Fin W_γ.length, zb_V (ιW k) = zb_W k) →
      (∀ k : Fin W_γ.length, zt_V (ιW k) = zt_W k) →
      ∀ a b : Fin W_γ.length,
        collarWallSet c_min V_2d M_act slopes zb_V zt_V (ιW a) (ιW b) =
          wCollarWallSet Q W_γ u_lo u_hi zb_W zt_W a b := by
    intro zb_V zt_V zb_W zt_W hzb hzt a b
    by_cases ha : W_γ[a.val]'a.isLt ≠ Q <;> by_cases hb : W_γ[b.val]'b.isLt ≠ Q
    · have haM : ιW a ∈ M_act := (hActIffW a).mpr ha
      have hbM : ιW b ∈ M_act := (hActIffW b).mpr hb
      dsimp only [collarWallSet, wCollarWallSet]
      rw [if_pos haM, if_pos hbM, if_pos (hDecTrue _ ha), if_pos (hDecTrue _ hb)]
      by_cases hab : a.val < b.val
      · have hab' : (ιW a).val < (ιW b).val := hab
        simp only [hab, hab', ↓reduceIte, hLiftEq, hzb, hzt]
      · have hab' : ¬ (ιW a).val < (ιW b).val := hab
        simp only [hab, hab', ↓reduceIte, hLiftEq, hzb, hzt]
    · have haM : ιW a ∈ M_act := (hActIffW a).mpr ha
      have hbM : ιW b ∉ M_act := fun h => hb ((hActIffW b).mp h)
      have hbQ : W_γ[b.val]'b.isLt = Q := not_not.mp hb
      have hLb : liftPtAtZ c_min V_2d M_act slopes (ιW b) c_min = Q := by
        rw [hLiftEq b c_min]; dsimp only [wLiftAtZ]; rw [if_pos (hDecTrue _ hbQ)]
      dsimp only [collarWallSet, wCollarWallSet]
      rw [if_pos haM, if_neg hbM, if_pos (hDecTrue _ ha), if_neg (hNotDecTrue _ hb),
          hLb, hLiftEq, hLiftEq, hzb, hzt]
    · have haM : ιW a ∉ M_act := fun h => ha ((hActIffW a).mp h)
      have hbM : ιW b ∈ M_act := (hActIffW b).mpr hb
      have haQ : W_γ[a.val]'a.isLt = Q := not_not.mp ha
      have hLa : liftPtAtZ c_min V_2d M_act slopes (ιW a) c_min = Q := by
        rw [hLiftEq a c_min]; dsimp only [wLiftAtZ]; rw [if_pos (hDecTrue _ haQ)]
      dsimp only [collarWallSet, wCollarWallSet]
      rw [if_neg haM, if_pos hbM, if_neg (hNotDecTrue _ ha), if_pos (hDecTrue _ hb),
          hLa, hLiftEq, hLiftEq, hzb, hzt]
    · have haM : ιW a ∉ M_act := fun h => ha ((hActIffW a).mp h)
      have hbM : ιW b ∉ M_act := fun h => hb ((hActIffW b).mp h)
      dsimp only [collarWallSet, wCollarWallSet]
      rw [if_neg haM, if_neg hbM, if_neg (hNotDecTrue _ ha), if_neg (hNotDecTrue _ hb)]

  have hzb_dep : ∀ k : Fin W_γ.length, z_dep_V (ιW k) = z_dep_W k := by
    intro k; dsimp only [z_dep_V, ιW]; rw [dif_pos k.isLt]
  have hzb_elev : ∀ k : Fin W_γ.length, z_elev_V (ιW k) = z_elev_W k := by
    intro k; dsimp only [z_elev_V, ιW]; rw [dif_pos k.isLt]

  have hCapCarrierEq : ∀ (z_V : Fin V_2d.length → ℝ) (z_W : Fin W_γ.length → ℝ),
      (∀ k : Fin W_γ.length, z_V (ιW k) = z_W k) →
      (⋃ t ∈ ear_sub,
        surfTriHull (liftPtAtZ c_min V_2d M_act slopes t.1 (z_V t.1),
                     liftPtAtZ c_min V_2d M_act slopes t.2.1 (z_V t.2.1),
                     liftPtAtZ c_min V_2d M_act slopes t.2.2 (z_V t.2.2))) =
      (⋃ t ∈ ear_idx.map (castTriIdx (le_of_eq (List.length_map _))),
        surfTriHull (wLiftAtZ Q W_γ u_lo u_hi t.1 (z_W t.1),
                     wLiftAtZ Q W_γ u_lo u_hi t.2.1 (z_W t.2.1),
                     wLiftAtZ Q W_γ u_lo u_hi t.2.2 (z_W t.2.2))) := by
    intro z_V z_W hz_eq
    simp only [ear_sub, List.mem_map]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
      let tw := castTriIdx (le_of_eq (List.length_map _)) t
      have h1 : castTriIdx hSubLen t = (ιW tw.1, ιW tw.2.1, ιW tw.2.2) := by
        ext <;> rfl
      refine ⟨tw, ⟨t, ht, rfl⟩, ?_⟩
      rw [h1] at hy
      simpa only [hLiftEq, hz_eq] using hy
    · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
      let tw := castTriIdx (le_of_eq (List.length_map _)) t
      have h1 : castTriIdx hSubLen t = (ιW tw.1, ιW tw.2.1, ιW tw.2.2) := by
        ext <;> rfl
      refine ⟨castTriIdx hSubLen t, ⟨t, ht, rfl⟩, ?_⟩
      rw [h1]
      simpa only [hLiftEq, hz_eq] using hy

  have hImg_Delev : Φ₁' '' surfCarrier D_elev' = surfCarrier D_dep' := by
    rw [hDelev_carr, hDdep_carr,
        ← hCapCarrierEq z_elev_V z_elev_W hzb_elev,
        ← hCapCarrierEq z_dep_V z_dep_W hzb_dep]
    exact hCapImg

  have hImg_U1 : Φ₁' '' surfCarrier U₁_trim' = surfCarrier U₁_plus' := by
    rw [hU1t_eq, hU1p_eq, Set.image_union,
        (show Set.EqOn Φ₁' id S₁_fixed from fun x hx => hFixS1 x hx).image_eq, Set.image_id,
        Set.image_iUnion]
    congr 1
    ext y
    simp only [Set.mem_iUnion]
    refine exists_congr fun k => ?_
    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨hk_ne, hex_s⟩ := hEdgeInAll k
    have hW1 := hWallEq z_elev_V (fun _ => c_min + 2 * δ) z_elev_W (fun _ => Q 2 + 2 * δ)
      hzb_elev (fun _ => rfl) k kn
    have hW2 := hWallEq z_dep_V (fun _ => c_min + 2 * δ) z_dep_W (fun _ => Q 2 + 2 * δ)
      hzb_dep (fun _ => rfl) k kn
    have hImgW := (hWallImg (ιW k) (ιW kn) hk_ne hex_s).1
    rw [← hW1, ← hW2, hImgW]

  have hImg_U2_fwd : Φ₁' '' surfCarrier U₂_plus' = surfCarrier U₂_trim' := by
    rw [hU2p_eq, hU2t_eq, Set.image_union,
        (show Set.EqOn Φ₁' id S₂_fixed from fun x hx => hFixS2 x hx).image_eq, Set.image_id,
        Set.image_iUnion]
    congr 1
    ext y
    simp only [Set.mem_iUnion]
    refine exists_congr fun k => ?_
    let kn : Fin W_γ.length := ⟨(k.val + 1) % W_γ.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
    obtain ⟨hk_ne, hex_s⟩ := hEdgeInAll k
    have hW1 := hWallEq (fun _ => c_min - 2 * δ) z_elev_V (fun _ => Q 2 - 2 * δ) z_elev_W
      (fun _ => rfl) hzb_elev k kn
    have hW2 := hWallEq (fun _ => c_min - 2 * δ) z_dep_V (fun _ => Q 2 - 2 * δ) z_dep_W
      (fun _ => rfl) hzb_dep k kn
    have hImgW := (hWallImg (ιW k) (ιW kn) hk_ne hex_s).2
    rw [← hW1, ← hW2, hImgW]

  have hImg_Φ₁' : Φ₁' '' surfCarrier (U₁_trim' ++ D_elev') = surfCarrier (U₁_plus' ++ D_dep') := by
    rw [hCarrierAppend, hCarrierAppend, Set.image_union, hImg_U1, hImg_Delev]

  let Φ₂' : R3 → R3 := Φ₁_inv'
  let Φ₂_inv' : R3 → R3 := Φ₁'
  have hPL_Φ₂' : IsGlobalPLHomeoR3 Φ₂' Φ₂_inv' :=
    ⟨hPL_Φ₁'.2.1, hPL_Φ₁'.1, hPL_Φ₁'.2.2.2.1, hPL_Φ₁'.2.2.1,
      fun R hR => ⟨(hPL_Φ₁'.2.2.2.2 R hR).2, (hPL_Φ₁'.2.2.2.2 R hR).1⟩⟩
  have hImg_Φ₂' : Φ₂' '' surfCarrier (U₂_trim' ++ D_dep') = surfCarrier (U₂_plus' ++ D_elev') := by
    have hFwd : Φ₁' '' surfCarrier (U₂_plus' ++ D_elev') = surfCarrier (U₂_trim' ++ D_dep') := by
      rw [hCarrierAppend, hCarrierAppend, Set.image_union, hImg_U2_fwd, hImg_Delev]
    rw [← hFwd, Set.image_image]
    dsimp only [Φ₂']
    simp [hPL_Φ₁'.2.2.1]

  
  let U₁_plus : List (R3 × R3 × R3) := U₁_plus'.map mapTri
  let U₂_plus : List (R3 × R3 × R3) := U₂_plus'.map mapTri
  let U₁_trim : List (R3 × R3 × R3) := U₁_trim'.map mapTri
  let U₂_trim : List (R3 × R3 × R3) := U₂_trim'.map mapTri
  let D_elev : List (R3 × R3 × R3) := D_elev'.map mapTri
  let D_dep : List (R3 × R3 × R3) := D_dep'.map mapTri
  let V_γ_hi : List R3 := V_γ_hi'.map U
  let V_γ_lo : List R3 := V_γ_lo'.map U
  let Φ₁ : R3 → R3 := U ∘ (Φ₁' ∘ U)
  let Φ₁_inv : R3 → R3 := (U ∘ Φ₁_inv') ∘ U
  let Φ₂ : R3 → R3 := U ∘ (Φ₂' ∘ U)
  let Φ₂_inv : R3 → R3 := (U ∘ Φ₂_inv') ∘ U
  let q₀ : R3 := U Q

  have hPL_Φ₁ : IsGlobalPLHomeoR3 Φ₁ Φ₁_inv :=
    hCompPL (Φ₁' ∘ U) (U ∘ Φ₁_inv') U U (hCompPL U U Φ₁' Φ₁_inv' hPL_U hPL_Φ₁') hPL_U
  have hPL_Φ₂ : IsGlobalPLHomeoR3 Φ₂ Φ₂_inv :=
    hCompPL (Φ₂' ∘ U) (U ∘ Φ₂_inv') U U (hCompPL U U Φ₂' Φ₂_inv' hPL_U hPL_Φ₂') hPL_U

  have hK_carrier_U : surfCarrier K = U '' surfCarrier K' := by
    have hK_inv : K'.map mapTri = K := hMapList_invol K
    rw [← hK_inv, hU_carrier]
  have hConjImg : ∀ (F : R3 → R3) (A B : List (R3 × R3 × R3)),
      F '' surfCarrier A = surfCarrier B →
      (U ∘ (F ∘ U)) '' surfCarrier (A.map mapTri) = surfCarrier (B.map mapTri) := by
    intro F A B hImg
    rw [hU_carrier, hU_carrier, Set.image_comp, Set.image_comp, hU_img_inv, hImg]

  refine ⟨U₁_plus, U₂_plus, U₁_trim, U₂_trim, D_elev, D_dep,
    V_γ_hi, V_γ_lo, Φ₁, Φ₁_inv, Φ₂, Φ₂_inv, q₀,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hPL_Φ₁, ?_, hPL_Φ₂, ?_, ?_⟩
  · 
    dsimp only [U₁_trim, D_elev]; rw [← List.map_append]
    exact hU_sphere _ hSph_K1'
  · 
    dsimp only [U₁_trim, D_elev]; rw [← List.map_append]
    exact hU_gen _ eVertical e_dir hU_vert hGen_K1'
  · 
    dsimp only [U₁_trim, D_elev]; rw [← List.map_append]
    rw [hU_comp _ eVertical e_dir hU_vert, ← hU_comp K e_dir eVertical hU_dir]
    exact hLex_K1'
  · 
    dsimp only [U₂_trim, D_dep]; rw [← List.map_append]
    exact hU_sphere _ hSph_K2'
  · 
    dsimp only [U₂_trim, D_dep]; rw [← List.map_append]
    exact hU_gen _ eVertical e_dir hU_vert hGen_K2'
  · 
    dsimp only [U₂_trim, D_dep]; rw [← List.map_append]
    rw [hU_comp _ eVertical e_dir hU_vert, ← hU_comp K e_dir eVertical hU_dir]
    exact hLex_K2'
  · 
    rw [hK_carrier_U, hK'_eq1, Set.image_union, ← hU_carrier, ← hU_carrier]
  · 
    rw [hK_carrier_U, hK'_eq2, Set.image_union, ← hU_carrier, ← hU_carrier]
  · 
    dsimp only [U₁_plus, U₂_trim]; rw [← List.map_append]
    exact hU_sphere _ hSph_Orig1'
  · 
    dsimp only [U₁_plus, D_dep]; rw [← List.map_append]
    exact hU_sphere _ hSph_Cap1'
  · 
    exact hU_segSimple _ hSimp_lo'
  · 
    dsimp only [U₁_plus, U₂_trim, V_γ_lo]
    rw [hU_carrier, hU_carrier, ← Set.image_inter hU_inj, hInt_P1n2', hU_plEdge]
  · 
    dsimp only [U₁_plus, D_dep, V_γ_lo]
    rw [hU_carrier, hU_carrier, ← Set.image_inter hU_inj, hInt_P1D', hU_plEdge]
  · 
    dsimp only [D_dep, U₂_trim, V_γ_lo]
    rw [hU_carrier, hU_carrier, ← Set.image_inter hU_inj, hInt_Dn2', hU_plEdge]
  · 
    dsimp only [U₁_plus, V_γ_lo]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hNe_P1'.image U
  · 
    dsimp only [U₁_plus, V_γ_lo]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hPre_P1'.image U hU_cont.continuousOn
  · 
    dsimp only [U₂_trim, V_γ_lo]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hPre_U2o'.image U hU_cont.continuousOn
  · 
    dsimp only [D_dep, V_γ_lo]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hNe_Ddep'.image U
  · 
    dsimp only [D_dep, V_γ_lo]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hPre_Ddep'.image U hU_cont.continuousOn
  · 
    dsimp only [U₂_plus, U₁_trim]; rw [← List.map_append]
    exact hU_sphere _ hSph_Orig2'
  · 
    dsimp only [U₂_plus, D_elev]; rw [← List.map_append]
    exact hU_sphere _ hSph_Cap2'
  · 
    exact hU_segSimple _ hSimp_hi'
  · 
    dsimp only [U₂_plus, U₁_trim, V_γ_hi]
    rw [hU_carrier, hU_carrier, ← Set.image_inter hU_inj, hInt_P2n1', hU_plEdge]
  · 
    dsimp only [U₂_plus, D_elev, V_γ_hi]
    rw [hU_carrier, hU_carrier, ← Set.image_inter hU_inj, hInt_P2D', hU_plEdge]
  · 
    dsimp only [D_elev, U₁_trim, V_γ_hi]
    rw [hU_carrier, hU_carrier, ← Set.image_inter hU_inj, hInt_Dn1', hU_plEdge]
  · 
    dsimp only [U₂_plus, V_γ_hi]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hNe_P2'.image U
  · 
    dsimp only [U₂_plus, V_γ_hi]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hPre_P2'.image U hU_cont.continuousOn
  · 
    dsimp only [U₁_trim, V_γ_hi]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hPre_U1o'.image U hU_cont.continuousOn
  · 
    dsimp only [D_elev, V_γ_hi]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hNe_Delev'.image U
  · 
    dsimp only [D_elev, V_γ_hi]
    rw [hU_carrier, hU_plEdge, ← Set.image_sdiff hU_inj]
    exact hPre_Delev'.image U hU_cont.continuousOn
  · 
    dsimp only [Φ₁, U₁_trim, D_elev, U₁_plus, D_dep]
    rw [← List.map_append, ← List.map_append]
    exact hConjImg Φ₁' (U₁_trim' ++ D_elev') (U₁_plus' ++ D_dep') hImg_Φ₁'
  · 
    dsimp only [Φ₂, U₂_trim, D_dep, U₂_plus, D_elev]
    rw [← List.map_append, ← List.map_append]
    exact hConjImg Φ₂' (U₂_trim' ++ D_dep') (U₂_plus' ++ D_elev') hImg_Φ₂'
  · 
    intro y hy
    have hOpenEq :
        (surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo) =
        U '' ((surfCarrier U₁_trim' \ plEdgeUnion V_γ_hi') ∪
          (surfCarrier U₂_trim' \ plEdgeUnion V_γ_lo')) := by
      dsimp only [U₁_trim, U₂_trim, V_γ_hi, V_γ_lo]
      rw [hU_carrier, hU_carrier, hU_plEdge, hU_plEdge,
          ← Set.image_sdiff hU_inj, ← Set.image_sdiff hU_inj, Set.image_union]
    have hDomEq :
        (surfCarrier K \ ((surfCarrier U₁_trim \ plEdgeUnion V_γ_hi) ∪
          (surfCarrier U₂_trim \ plEdgeUnion V_γ_lo))) ∪
          surfCarrier D_elev ∪ surfCarrier D_dep =
        U '' ((surfCarrier K' \ ((surfCarrier U₁_trim' \ plEdgeUnion V_γ_hi') ∪
          (surfCarrier U₂_trim' \ plEdgeUnion V_γ_lo'))) ∪
          surfCarrier D_elev' ∪ surfCarrier D_dep') := by
      rw [hOpenEq, hK_carrier_U, ← Set.image_sdiff hU_inj]
      dsimp only [D_elev, D_dep]
      rw [hU_carrier D_elev', hU_carrier D_dep', ← Set.image_union, ← Set.image_union]
    rw [hDomEq] at hy
    rcases hy with ⟨y', hy', rfl⟩
    rcases hNormGuard' y' hy' with rfl | ⟨z', hz', hz_gt⟩
    · exact Or.inl rfl
    · right
      refine ⟨U z', ?_, ?_⟩
      · rw [hOpenEq]
        exact Set.mem_image_of_mem _ hz'
      · dsimp only [q₀]
        rw [← map_sub U y' Q, ← map_sub U z' Q, hU_norm, hU_norm]
        exact hz_gt


theorem ball_disk_replacement_global_pl_push (U_pos U_neg D_cap : List (R3 × R3 × R3)) (V_γ : List R3) (Ψ_pos Ψ_pos_inv : R3 → R3)
    (hSphere_orig : IsPoly2Sphere (U_pos ++ U_neg))
    (hSphere_cap : IsPoly2Sphere (U_pos ++ D_cap))
    (hSimp : SegmentSimple V_γ)
    (hInter_pn : surfCarrier U_pos ∩ surfCarrier U_neg = plEdgeUnion V_γ)
    (hInter_pc : surfCarrier U_pos ∩ surfCarrier D_cap = plEdgeUnion V_γ)
    (hInter_cn : surfCarrier D_cap ∩ surfCarrier U_neg = plEdgeUnion V_γ)
    (hNe_pos : (surfCarrier U_pos \ plEdgeUnion V_γ).Nonempty)
    (hPre_pos : IsPreconnected (surfCarrier U_pos \ plEdgeUnion V_γ))
    (hNe_cap : (surfCarrier D_cap \ plEdgeUnion V_γ).Nonempty)
    (hPre_cap : IsPreconnected (surfCarrier D_cap \ plEdgeUnion V_γ))
    (hPL_pos : IsGlobalPLHomeoR3 Ψ_pos Ψ_pos_inv)
    (hImg_pos : Ψ_pos '' surfCarrier (U_pos ++ D_cap) = plCubeBdry 1)
    (hExt_neg : surfCarrier U_neg \ plEdgeUnion V_γ ⊆ (Ψ_pos_inv '' closedCube3 1)ᶜ) :
    ∃ Θ Θ_inv : R3 → R3,
      IsGlobalPLHomeoR3 Θ Θ_inv ∧
      Θ '' surfCarrier (U_pos ++ U_neg) = surfCarrier (D_cap ++ U_neg) :=
by
  have hPLSymm : ∀ {Φ Φ_inv : R3 → R3},
      IsGlobalPLHomeoR3 Φ Φ_inv → IsGlobalPLHomeoR3 Φ_inv Φ := by
    rintro Φ Φ_inv ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, fun R hR => ⟨(h5 R hR).2, (h5 R hR).1⟩⟩

  have hCarrierAppend : ∀ L₁ L₂ : List (R3 × R3 × R3),
      surfCarrier (L₁ ++ L₂) = surfCarrier L₁ ∪ surfCarrier L₂ := by
    intro L₁ L₂
    ext x
    simp only [surfCarrier, Set.mem_iUnion, Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨t, ht₁ | ht₂, hxt⟩
      · exact Or.inl ⟨t, ht₁, hxt⟩
      · exact Or.inr ⟨t, ht₂, hxt⟩
    · rintro (⟨t, ht₁, hxt⟩ | ⟨t, ht₂, hxt⟩)
      · exact ⟨t, Or.inl ht₁, hxt⟩
      · exact ⟨t, Or.inr ht₂, hxt⟩

  have hCompactTri : ∀ t : R3 × R3 × R3, IsCompact (surfTriHull t) := by
    intro t
    change IsCompact (convexHull ℝ (surfTriVerts t))
    have hFin : (surfTriVerts t).Finite :=
      ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
    exact Set.Finite.isCompact_convexHull ℝ hFin

  have hCompactSurf : ∀ K : List (R3 × R3 × R3), IsCompact (surfCarrier K) := by
    intro K
    induction K with
    | nil =>
      have hEmpty : surfCarrier [] = ∅ := by
        ext x
        simp [surfCarrier]
      rw [hEmpty]
      exact isCompact_empty
    | cons t ts ih =>
      have hCons : surfCarrier (t :: ts) = surfTriHull t ∪ surfCarrier ts := by
        ext x
        simp only [surfCarrier, Set.mem_iUnion, Set.mem_union, List.mem_cons]
        constructor
        · rintro ⟨u, rfl | huts, hxu⟩
          · exact Or.inl hxu
          · exact Or.inr ⟨u, huts, hxu⟩
        · rintro (hxt | ⟨u, huts, hxu⟩)
          · exact ⟨t, Or.inl rfl, hxt⟩
          · exact ⟨u, Or.inr huts, hxu⟩
      rw [hCons]
      exact (hCompactTri t).union ih

  let A_pos : Set R3 := Ψ_pos '' surfCarrier U_pos
  let A_cap : Set R3 := Ψ_pos '' surfCarrier D_cap
  let A_neg : Set R3 := Ψ_pos '' surfCarrier U_neg
  let Γ : Set R3 := Ψ_pos '' plEdgeUnion V_γ
  have hInj_pos : Function.Injective Ψ_pos :=
    Function.LeftInverse.injective hPL_pos.2.2.1
  have hClosed_pos : IsClosed A_pos :=
    ((hCompactSurf U_pos).image hPL_pos.1).isClosed
  have hUnion_pc : A_pos ∪ A_cap = plCubeBdry 1 := by
    dsimp only [A_pos, A_cap]
    rw [← Set.image_union, ← hCarrierAppend, hImg_pos]
  have hInter_A_pc : A_pos ∩ A_cap = Γ := by
    dsimp only [A_pos, A_cap, Γ]
    rw [← Set.image_inter hInj_pos, hInter_pc]
  have hInter_A_pn : A_pos ∩ A_neg = Γ := by
    dsimp only [A_pos, A_neg, Γ]
    rw [← Set.image_inter hInj_pos, hInter_pn]
  have hDiff_Apos : A_pos \ Γ = Ψ_pos '' (surfCarrier U_pos \ plEdgeUnion V_γ) := by
    dsimp only [A_pos, Γ]
    exact (Set.image_sdiff hInj_pos _ _).symm
  have hDiff_Acap : A_cap \ Γ = Ψ_pos '' (surfCarrier D_cap \ plEdgeUnion V_γ) := by
    dsimp only [A_cap, Γ]
    exact (Set.image_sdiff hInj_pos _ _).symm
  have hNe_Acap : (A_cap \ Γ).Nonempty := by
    rw [hDiff_Acap]
    exact hNe_cap.image Ψ_pos
  have hPre_Apos : IsPreconnected (A_pos \ Γ) := by
    rw [hDiff_Apos]
    exact hPre_pos.image Ψ_pos hPL_pos.1.continuousOn
  have hPre_Acap : IsPreconnected (A_cap \ Γ) := by
    rw [hDiff_Acap]
    exact hPre_cap.image Ψ_pos hPL_pos.1.continuousOn

  have hExt_Aneg : A_neg ∩ closedCube3 1 = Γ := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨z, hz_neg, rfl⟩, hx_cube⟩
      by_cases hz_γ : z ∈ plEdgeUnion V_γ
      · exact Set.mem_image_of_mem Ψ_pos hz_γ
      · exfalso
        have hz_compl : z ∈ (Ψ_pos_inv '' closedCube3 1)ᶜ := hExt_neg ⟨hz_neg, hz_γ⟩
        exact hz_compl ⟨Ψ_pos z, hx_cube, hPL_pos.2.2.1 z⟩
    · intro x hx_γ
      have hx_pn : x ∈ A_pos ∩ A_neg := by rwa [hInter_A_pn]
      have hx_bdry : x ∈ plCubeBdry 1 := by
        rw [← hUnion_pc]
        exact Or.inl hx_pn.1
      exact ⟨hx_pn.2, hx_bdry.1⟩

  have hEquator_iff : ∀ x : R3, x ∈ plCubeEquator ↔ x ∈ plCubeBdry 1 ∧ x 2 = 0 := by
    intro x
    constructor
    · rintro ⟨hmax, hx2⟩
      refine ⟨⟨?_, ?_⟩, hx2⟩
      · intro i
        fin_cases i
        · change |x 0| ≤ 1
          exact le_trans (le_max_left (|x 0|) (|x 1|)) (le_of_eq hmax)
        · change |x 1| ≤ 1
          exact le_trans (le_max_right (|x 0|) (|x 1|)) (le_of_eq hmax)
        · change |x 2| ≤ 1
          rw [hx2, abs_zero]
          norm_num
      · intro hopen
        have h0 : |x 0| < 1 := hopen 0
        have h1 : |x 1| < 1 := hopen 1
        have hlt : max (|x 0|) (|x 1|) < 1 := max_lt h0 h1
        linarith
    · rintro ⟨⟨hclosed, hnotopen⟩, hx2⟩
      refine ⟨?_, hx2⟩
      have hle : max (|x 0|) (|x 1|) ≤ 1 := max_le (hclosed 0) (hclosed 1)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        apply hnotopen
        intro i
        fin_cases i
        · change |x 0| < 1
          exact lt_of_le_of_lt (le_max_left (|x 0|) (|x 1|)) hlt
        · change |x 1| < 1
          exact lt_of_le_of_lt (le_max_right (|x 0|) (|x 1|)) hlt
        · change |x 2| < 1
          rw [hx2, abs_zero]
          norm_num
      · exact heq

  obtain ⟨hCompPL, hSplitCube, hPushSurf⟩ := global_pl_comp_arrangement_and_hull_push
  obtain ⟨Ψ_norm, Ψ_norm_inv, Q, hPL_norm, hNorm_cube, hNorm_bdry, hBot_sub,
      hSimp_Q, hInSq_Q, hLift⟩ :=
    punctured_cube_unfold_and_cone_lift hCompPL hSplitCube V_γ Ψ_pos Ψ_pos_inv A_pos A_cap
      hSimp hPL_pos hClosed_pos hUnion_pc hInter_A_pc hNe_Acap
  obtain ⟨Φ₂, Φ₂_inv, hPA_Φ₂, hImg_Φ₂⟩ :=
    ambient_pl_schoenflies_square4 Q hSimp_Q hInSq_Q
  obtain ⟨Ψ_align, Ψ_align_inv, hPL_align, hAlign_cube, hAlign_bdry, hAlign_bot, hAlign_eq⟩ :=
    hLift Φ₂ Φ₂_inv hPA_Φ₂ hImg_Φ₂

  let Ψ_eq : R3 → R3 := Ψ_align ∘ Ψ_norm
  let Ψ_eq_inv : R3 → R3 := Ψ_norm_inv ∘ Ψ_align_inv
  have hPL_eq : IsGlobalPLHomeoR3 Ψ_eq Ψ_eq_inv :=
    hCompPL Ψ_norm Ψ_norm_inv Ψ_align Ψ_align_inv hPL_norm hPL_align
  have hInj_eq : Function.Injective Ψ_eq :=
    Function.LeftInverse.injective hPL_eq.2.2.1
  have hEq_cube : Ψ_eq '' closedCube3 1 = closedCube3 1 := by
    dsimp only [Ψ_eq]
    rw [Set.image_comp, hNorm_cube, hAlign_cube]
  have hEq_bdry : Ψ_eq '' plCubeBdry 1 = plCubeBdry 1 := by
    dsimp only [Ψ_eq]
    rw [Set.image_comp, hNorm_bdry, hAlign_bdry]
  have hEq_Γ : Ψ_eq '' Γ = plCubeEquator := by
    dsimp only [Ψ_eq, Γ]
    rw [Set.image_comp]
    exact hAlign_eq

  let S_pos : Set R3 := Ψ_eq '' (A_pos \ Γ)
  let S_cap : Set R3 := Ψ_eq '' (A_cap \ Γ)
  have hPre_Spos : IsPreconnected S_pos :=
    hPre_Apos.image Ψ_eq hPL_eq.1.continuousOn
  have hPre_Scap : IsPreconnected S_cap :=
    hPre_Acap.image Ψ_eq hPL_eq.1.continuousOn
  have hSplit_bdry_Γ : (A_pos \ Γ) ∪ (A_cap \ Γ) = (plCubeBdry 1) \ Γ := by
    rw [← Set.union_sdiff_distrib, hUnion_pc]
  have hUnion_S : S_pos ∪ S_cap = (plCubeBdry 1) \ plCubeEquator := by
    dsimp only [S_pos, S_cap]
    rw [← Set.image_union, hSplit_bdry_Γ, Set.image_sdiff hInj_eq, hEq_bdry, hEq_Γ]
  let O_up : Set R3 := {x : R3 | 0 < x 2}
  let O_lo : Set R3 := {x : R3 | x 2 < 0}
  have hCont2 : Continuous (fun x : R3 => x 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hOpen_up : IsOpen O_up := isOpen_lt continuous_const hCont2
  have hOpen_lo : IsOpen O_lo := isOpen_lt hCont2 continuous_const
  have hDisj_up_lo : Disjoint O_up O_lo := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact lt_asymm (show 0 < x 2 from h1) (show x 2 < 0 from h2)
  have hBdryDiff_sub : (plCubeBdry 1) \ plCubeEquator ⊆ O_up ∪ O_lo := by
    intro x ⟨hx_b, hx_neq⟩
    rcases lt_trichotomy 0 (x 2) with hpos | hzero | hneg
    · exact Or.inl hpos
    · exfalso
      exact hx_neq ((hEquator_iff x).mpr ⟨hx_b, hzero.symm⟩)
    · exact Or.inr hneg
  have hSpos_sub_O : S_pos ⊆ O_up ∪ O_lo :=
    Set.Subset.trans Set.subset_union_left (hUnion_S ▸ hBdryDiff_sub)
  have hScap_sub_O : S_cap ⊆ O_up ∪ O_lo :=
    Set.Subset.trans Set.subset_union_right (hUnion_S ▸ hBdryDiff_sub)

  let p_bot : R3 := BraidClosure.mkR3 0 0 (-1)
  have hp_bot_patch : p_bot ∈ plCubeBotPatch := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [p_bot, BraidClosure.mkR3]
  obtain ⟨u_bot, hu_bot_mem, hu_bot_eq⟩ := hBot_sub hp_bot_patch
  have hp_bot_Scap : p_bot ∈ S_cap := by
    refine ⟨u_bot, hu_bot_mem, ?_⟩
    change Ψ_align (Ψ_norm u_bot) = p_bot
    rw [hu_bot_eq]
    exact hAlign_bot
  have hp_bot_Olo : p_bot ∈ O_lo := by
    change p_bot 2 < 0
    simp [p_bot, BraidClosure.mkR3]
  have hScap_sub_lo : S_cap ⊆ O_lo :=
    hPre_Scap.subset_right_of_subset_union hOpen_up hOpen_lo hDisj_up_lo hScap_sub_O
      ⟨p_bot, hp_bot_Scap, hp_bot_Olo⟩

  let p_top : R3 := BraidClosure.mkR3 0 0 1
  have hp_top_bdry_diff : p_top ∈ (plCubeBdry 1) \ plCubeEquator := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> simp [p_top, BraidClosure.mkR3]
    · intro hopen
      have h2 : |p_top 2| < 1 := hopen 2
      simp [p_top, BraidClosure.mkR3] at h2
    · intro heq
      have h2 : p_top 2 = 0 := heq.2
      simp [p_top, BraidClosure.mkR3] at h2
  have hp_top_Oup : p_top ∈ O_up := by
    change 0 < p_top 2
    simp [p_top, BraidClosure.mkR3]
  have hp_top_Spos : p_top ∈ S_pos := by
    have hmem : p_top ∈ S_pos ∪ S_cap := by rwa [hUnion_S]
    rcases hmem with hpos | hcap
    · exact hpos
    · exfalso
      exact Set.disjoint_left.mp hDisj_up_lo hp_top_Oup (hScap_sub_lo hcap)
  have hSpos_sub_up : S_pos ⊆ O_up :=
    hPre_Spos.subset_left_of_subset_union hOpen_up hOpen_lo hDisj_up_lo hSpos_sub_O
      ⟨p_top, hp_top_Spos, hp_top_Oup⟩

  have hSpos_eq : S_pos = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 < x 2} := by
    apply Set.Subset.antisymm
    · intro x hx
      have hbdry : x ∈ (plCubeBdry 1) \ plCubeEquator :=
        hUnion_S ▸ Set.mem_union_left S_cap hx
      exact ⟨hbdry.1, hSpos_sub_up hx⟩
    · rintro x ⟨hx_b, hx_pos⟩
      have hx_neq : x ∉ plCubeEquator := fun heq => by
        have h0 : x 2 = 0 := heq.2
        linarith
      have hmem : x ∈ S_pos ∪ S_cap := by
        rw [hUnion_S]
        exact ⟨hx_b, hx_neq⟩
      rcases hmem with hpos | hcap
      · exact hpos
      · exfalso
        exact lt_asymm hx_pos (hScap_sub_lo hcap)

  have hScap_eq : S_cap = {x : R3 | x ∈ plCubeBdry 1 ∧ x 2 < 0} := by
    apply Set.Subset.antisymm
    · intro x hx
      have hbdry : x ∈ (plCubeBdry 1) \ plCubeEquator :=
        hUnion_S ▸ Set.mem_union_right S_pos hx
      exact ⟨hbdry.1, hScap_sub_lo hx⟩
    · rintro x ⟨hx_b, hx_neg⟩
      have hx_neq : x ∉ plCubeEquator := fun heq => by
        have h0 : x 2 = 0 := heq.2
        linarith
      have hmem : x ∈ S_pos ∪ S_cap := by
        rw [hUnion_S]
        exact ⟨hx_b, hx_neq⟩
      rcases hmem with hpos | hcap
      · exfalso
        exact lt_asymm (hSpos_sub_up hpos) hx_neg
      · exact hcap

  have hImg_Apos : Ψ_eq '' A_pos = plCubeUpper := by
    have hApos_split : A_pos = (A_pos \ Γ) ∪ Γ :=
      (Set.sdiff_union_of_subset (hInter_A_pc ▸ Set.inter_subset_left)).symm
    calc Ψ_eq '' A_pos
        = Ψ_eq '' ((A_pos \ Γ) ∪ Γ) := by rw [← hApos_split]
      _ = S_pos ∪ (Ψ_eq '' Γ) := Set.image_union _ _ _
      _ = {x : R3 | x ∈ plCubeBdry 1 ∧ 0 < x 2} ∪ plCubeEquator := by rw [hSpos_eq, hEq_Γ]
      _ = plCubeUpper := by
          ext x
          simp only [Set.mem_union, Set.mem_ofPred_eq, plCubeUpper]
          constructor
          · rintro (⟨hxb, hpos⟩ | heq)
            · exact ⟨hxb, le_of_lt hpos⟩
            · have hx' := (hEquator_iff x).mp heq
              exact ⟨hx'.1, le_of_eq hx'.2.symm⟩
          · rintro ⟨hxb, hnn⟩
            rcases lt_or_eq_of_le hnn with hpos | hzero
            · exact Or.inl ⟨hxb, hpos⟩
            · exact Or.inr ((hEquator_iff x).mpr ⟨hxb, hzero.symm⟩)

  have hImg_Acap : Ψ_eq '' A_cap = plCubeLower := by
    have hAcap_split : A_cap = (A_cap \ Γ) ∪ Γ :=
      (Set.sdiff_union_of_subset (hInter_A_pc ▸ Set.inter_subset_right)).symm
    calc Ψ_eq '' A_cap
        = Ψ_eq '' ((A_cap \ Γ) ∪ Γ) := by rw [← hAcap_split]
      _ = S_cap ∪ (Ψ_eq '' Γ) := Set.image_union _ _ _
      _ = {x : R3 | x ∈ plCubeBdry 1 ∧ x 2 < 0} ∪ plCubeEquator := by rw [hScap_eq, hEq_Γ]
      _ = plCubeLower := by
          ext x
          simp only [Set.mem_union, Set.mem_ofPred_eq, plCubeLower]
          constructor
          · rintro (⟨hxb, hneg⟩ | heq)
            · exact ⟨hxb, le_of_lt hneg⟩
            · have hx' := (hEquator_iff x).mp heq
              exact ⟨hx'.1, le_of_eq hx'.2⟩
          · rintro ⟨hxb, hnp⟩
            rcases lt_or_eq_of_le hnp with hneg | hzero
            · exact Or.inl ⟨hxb, hneg⟩
            · exact Or.inr ((hEquator_iff x).mpr ⟨hxb, hzero⟩)

  obtain ⟨⟨F_pyr, F_pyr_inv, hPL_pyr, hPyr_cube, hPyr_up, hPyr_lo, hPyr_eq⟩, hLensSpec⟩ :=
    bipyramid_conjugation_and_lens_shear hSplitCube
  have hInj_pyr : Function.Injective F_pyr :=
    Function.LeftInverse.injective hPL_pyr.2.2.1

  let Ψ_mid : R3 → R3 := Ψ_eq ∘ Ψ_pos
  let Ψ_mid_inv : R3 → R3 := Ψ_pos_inv ∘ Ψ_eq_inv
  have hPL_mid : IsGlobalPLHomeoR3 Ψ_mid Ψ_mid_inv :=
    hCompPL Ψ_pos Ψ_pos_inv Ψ_eq Ψ_eq_inv hPL_pos hPL_eq

  let Ψ_tot : R3 → R3 := F_pyr ∘ Ψ_mid
  let Ψ_tot_inv : R3 → R3 := Ψ_mid_inv ∘ F_pyr_inv
  have hPL_tot : IsGlobalPLHomeoR3 Ψ_tot Ψ_tot_inv :=
    hCompPL Ψ_mid Ψ_mid_inv F_pyr F_pyr_inv hPL_mid hPL_pyr

  have hTot_pos : Ψ_tot '' surfCarrier U_pos = plBipyramidUpper := by
    dsimp only [Ψ_tot, Ψ_mid]
    rw [Set.image_comp, Set.image_comp]
    change F_pyr '' (Ψ_eq '' A_pos) = plBipyramidUpper
    rw [hImg_Apos, hPyr_up]

  have hTot_cap : Ψ_tot '' surfCarrier D_cap = plBipyramidLower := by
    dsimp only [Ψ_tot, Ψ_mid]
    rw [Set.image_comp, Set.image_comp]
    change F_pyr '' (Ψ_eq '' A_cap) = plBipyramidLower
    rw [hImg_Acap, hPyr_lo]

  obtain ⟨polys_pyr, hPolysEq⟩ := hPushSurf U_neg Ψ_tot Ψ_tot_inv hPL_tot

  have hPolys_ext : ∀ P ∈ polys_pyr, ∀ y ∈ convexHull ℝ {v : R3 | v ∈ P},
      y ∈ plBipyramid → y ∈ plCubeEquator := by
    intro P hP y hy_hull hy_bip
    have hy_tot : y ∈ Ψ_tot '' surfCarrier U_neg := by
      rw [hPolysEq]
      exact Set.mem_biUnion hP hy_hull
    have hy_pyr_neg : y ∈ F_pyr '' (Ψ_eq '' A_neg) := by
      dsimp only [Ψ_tot, Ψ_mid, A_neg] at hy_tot ⊢
      rwa [Set.image_comp, Set.image_comp] at hy_tot
    rcases hy_pyr_neg with ⟨_, ⟨z, hz_neg, rfl⟩, rfl⟩
    rw [← hPyr_cube] at hy_bip
    rcases hy_bip with ⟨w, hw_cube, hw_eq⟩
    have hΨz_eq_w : Ψ_eq z = w := hInj_pyr hw_eq.symm
    have hΨz_cube : Ψ_eq z ∈ Ψ_eq '' closedCube3 1 := by
      rw [hEq_cube, hΨz_eq_w]
      exact hw_cube
    rcases hΨz_cube with ⟨z', hz'_cube, hz'_eq⟩
    have hzz' : z = z' := hInj_eq hz'_eq.symm
    have hz_Γ : z ∈ Γ := by
      rw [← hExt_Aneg]
      exact ⟨hz_neg, hzz' ▸ hz'_cube⟩
    have hΨz_eq0 : Ψ_eq z ∈ plCubeEquator := by
      rw [← hEq_Γ]
      exact Set.mem_image_of_mem Ψ_eq hz_Γ
    rw [hPyr_eq (Ψ_eq z) hΨz_eq0]
    exact hΨz_eq0

  obtain ⟨Θ_mod, Θ_mod_inv, hPL_mod, hMod_push, hMod_fix⟩ :=
    hLensSpec polys_pyr hPolys_ext

  have hMod_neg : Θ_mod '' (Ψ_tot '' surfCarrier U_neg) = Ψ_tot '' surfCarrier U_neg := by
    have hEqOn : Set.EqOn Θ_mod id (Ψ_tot '' surfCarrier U_neg) := by
      intro y hy
      rw [hPolysEq] at hy
      rcases Set.mem_iUnion₂.mp hy with ⟨P, hP, hy_P⟩
      exact hMod_fix P hP y hy_P
    rw [hEqOn.image_eq, Set.image_id]

  have hTotInv_img : ∀ S : Set R3, Ψ_tot_inv '' (Ψ_tot '' S) = S := by
    intro S
    rw [Set.image_image]
    have hId : (fun x => Ψ_tot_inv (Ψ_tot x)) = id := by
      funext x
      exact hPL_tot.2.2.1 x
    rw [hId, Set.image_id]

  let Θ : R3 → R3 := Ψ_tot_inv ∘ (Θ_mod ∘ Ψ_tot)
  let Θ_inv : R3 → R3 := (Ψ_tot_inv ∘ Θ_mod_inv) ∘ Ψ_tot
  have hPL_step : IsGlobalPLHomeoR3 (Θ_mod ∘ Ψ_tot) (Ψ_tot_inv ∘ Θ_mod_inv) :=
    hCompPL Ψ_tot Ψ_tot_inv Θ_mod Θ_mod_inv hPL_tot hPL_mod
  have hPL_Θ : IsGlobalPLHomeoR3 Θ Θ_inv :=
    hCompPL (Θ_mod ∘ Ψ_tot) (Ψ_tot_inv ∘ Θ_mod_inv) Ψ_tot_inv Ψ_tot
      hPL_step (hPLSymm hPL_tot)

  refine ⟨Θ, Θ_inv, hPL_Θ, ?_⟩
  calc Θ '' surfCarrier (U_pos ++ U_neg)
      = Ψ_tot_inv '' ((Θ_mod ∘ Ψ_tot) '' surfCarrier (U_pos ++ U_neg)) :=
          Set.image_comp Ψ_tot_inv (Θ_mod ∘ Ψ_tot) _
    _ = Ψ_tot_inv '' (Θ_mod '' (Ψ_tot '' surfCarrier (U_pos ++ U_neg))) := by
          rw [Set.image_comp Θ_mod Ψ_tot]
    _ = Ψ_tot_inv '' (Θ_mod '' (Ψ_tot '' surfCarrier U_pos) ∪
          Θ_mod '' (Ψ_tot '' surfCarrier U_neg)) := by
          rw [hCarrierAppend, Set.image_union, Set.image_union]
    _ = Ψ_tot_inv '' (plBipyramidLower ∪ Ψ_tot '' surfCarrier U_neg) := by
          rw [hTot_pos, hMod_push, hMod_neg]
    _ = Ψ_tot_inv '' (Ψ_tot '' surfCarrier D_cap) ∪
          Ψ_tot_inv '' (Ψ_tot '' surfCarrier U_neg) := by
          rw [← hTot_cap, Set.image_union]
    _ = surfCarrier (D_cap ++ U_neg) := by
          rw [hTotInv_img, hTotInv_img, ← hCarrierAppend]


theorem alexander_pl_schoenflies_ball_fill (W_ball : Set R3)
    (cells_B : List PolyCell3)
    (b_collar : R3 → R3)
    (hComp : IsCompact W_ball)
    (hPart : IsPolyCellPartition W_ball cells_B)
    (hPA_collar : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1) b_collar)
    (hInj_bdry : Set.InjOn b_collar (plCubeBdry 1))
    (hBdry : b_collar '' plCubeBdry 1 = W_ball \ interior W_ball) :
    ∃ G_cube : R3 → R3,
      IsPiecewiseAffineMapOn (closedCube3 1) G_cube ∧
      Set.InjOn G_cube (closedCube3 1) ∧
      G_cube '' closedCube3 1 = W_ball ∧
      (∀ x ∈ plCubeBdry 1, G_cube x = b_collar x) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hNormMkR3 : ∀ a b c : ℝ, ‖BraidClosure.mkR3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    have hsq : ‖BraidClosure.mkR3 a b c‖ ^ 2 =
        ∑ i : Fin 3, ‖(BraidClosure.mkR3 a b c).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (BraidClosure.mkR3 a b c)
    rw [Fin.sum_univ_three] at hsq
    simpa [BraidClosure.mkR3, Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  have hInnerMkR3 : ∀ (a b c : ℝ) (d : R3),
      inner ℝ (BraidClosure.mkR3 a b c) d = a * d 0 + b * d 1 + c * d 2 := by
    intro a b c d
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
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
  have hZeroInOpenCube1 : (0 : R3) ∈ openCube3 1 := by
    intro i
    simp
  have hConvClosedCube1 : Convex ℝ (closedCube3 1) := by
    intro x hx y hy a b ha hb hab i
    have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [hcoord]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
      _ = 1 := by linarith
  have hConvOpenCube1 : Convex ℝ (openCube3 1) := by
    intro x hx y hy a b ha hb hab i
    have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [hcoord]
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hxi : |x i| < 1 := hx i
    have hyi : |y i| < 1 := hy i
    rcases lt_or_eq_of_le ha with ha_pos | ha_zero
    · have h1 : a * |x i| < a * 1 := mul_lt_mul_of_pos_left hxi ha_pos
      have h2 : b * |y i| ≤ b * 1 := mul_le_mul_of_nonneg_left (le_of_lt hyi) hb
      linarith
    · have hb_pos : 0 < b := by linarith
      have h1 : a * |x i| ≤ a * 1 := mul_le_mul_of_nonneg_left (le_of_lt hxi) ha
      have h2 : b * |y i| < b * 1 := mul_lt_mul_of_pos_left hyi hb_pos
      linarith
  have hPreconnOpenCube1 : IsPreconnected (openCube3 1) := hConvOpenCube1.isPreconnected
  have hIntCube1 : interior (closedCube3 1) = openCube3 1 := by
    apply Set.Subset.antisymm
    · intro x hx i
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let v : R3 :=
        if i = 0 then BraidClosure.mkR3 δ 0 0
        else if i = 1 then BraidClosure.mkR3 0 δ 0
        else BraidClosure.mkR3 0 0 δ
      have hv_norm : ‖v‖ = δ := by
        have hv_sq : ‖v‖ ^ 2 = δ ^ 2 := by
          fin_cases i <;> dsimp only [v] <;> simp [hNormMkR3]
        have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith
      have h_plus : x + v ∈ closedCube3 1 := by
        apply interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
        dsimp only [δ]
        linarith
      have h_minus : x - v ∈ closedCube3 1 := by
        apply interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]
        dsimp only [δ]
        linarith
      have hvi : v i = δ := by
        fin_cases i <;> simp [v, BraidClosure.mkR3]
      have hp_coord : |(x + v) i| ≤ 1 := h_plus i
      have hm_coord : |(x - v) i| ≤ 1 := h_minus i
      have hp_eq : (x + v) i = x i + δ := by change x i + v i = x i + δ; rw [hvi]
      have hm_eq : (x - v) i = x i - δ := by change x i - v i = x i - δ; rw [hvi]
      rw [hp_eq] at hp_coord
      rw [hm_eq] at hm_coord
      exact abs_lt.mpr ⟨by linarith [(abs_le.mp hm_coord).1], by linarith [(abs_le.mp hp_coord).2]⟩
    · exact interior_maximal (fun _ hx i => le_of_lt (hx i)) hOpenCube1
  have hClosOpenCube1 : closure (openCube3 1) = closedCube3 1 := by
    rw [← hIntCube1,
        hConvClosedCube1.closure_interior_eq_closure_of_nonempty_interior
          (hIntCube1.symm ▸ ⟨0, hZeroInOpenCube1⟩),
        hClosedCube1.closure_eq]
  have hPreconnComplCube1 : IsPreconnected ((closedCube3 1)ᶜ) := by
    let Hp : Fin 3 → Set R3 := fun i => {x : R3 | 1 < x i}
    let Hm : Fin 3 → Set R3 := fun i => {x : R3 | x i < -1}
    have hConvHp : ∀ i : Fin 3, IsPreconnected (Hp i) := by
      intro i
      refine (show Convex ℝ (Hp i) from ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      change 1 < a * x i + b * y i
      have hx' : 1 < x i := hx
      have hy' : 1 < y i := hy
      rcases lt_or_eq_of_le ha with ha_pos | ha_zero
      · nlinarith
      · have hb_pos : 0 < b := by linarith
        nlinarith
    have hConvHm : ∀ i : Fin 3, IsPreconnected (Hm i) := by
      intro i
      refine (show Convex ℝ (Hm i) from ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      change a * x i + b * y i < -1
      have hx' : x i < -1 := hx
      have hy' : y i < -1 := hy
      rcases lt_or_eq_of_le ha with ha_pos | ha_zero
      · nlinarith
      · have hb_pos : 0 < b := by linarith
        nlinarith
    have hU1 : IsPreconnected (Hp 0 ∪ Hp 1) := by
      refine (hConvHp 0).union (BraidClosure.mkR3 2 2 0) ?_ ?_ (hConvHp 1)
      · simp [Hp, BraidClosure.mkR3]
      · simp [Hp, BraidClosure.mkR3]
    have hU2 : IsPreconnected ((Hp 0 ∪ Hp 1) ∪ Hm 0) := by
      refine hU1.union (BraidClosure.mkR3 (-2) 2 0) ?_ ?_ (hConvHm 0)
      · right; simp [Hp, BraidClosure.mkR3]
      · simp [Hm, BraidClosure.mkR3]
    have hU3 : IsPreconnected (((Hp 0 ∪ Hp 1) ∪ Hm 0) ∪ Hm 1) := by
      refine hU2.union (BraidClosure.mkR3 (-2) (-2) 0) ?_ ?_ (hConvHm 1)
      · right; simp [Hm, BraidClosure.mkR3]
      · simp [Hm, BraidClosure.mkR3]
    have hU4 : IsPreconnected ((((Hp 0 ∪ Hp 1) ∪ Hm 0) ∪ Hm 1) ∪ Hp 2) := by
      refine hU3.union (BraidClosure.mkR3 2 0 2) ?_ ?_ (hConvHp 2)
      · left; left; left; simp [Hp, BraidClosure.mkR3]
      · simp [Hp, BraidClosure.mkR3]
    have hU5 : IsPreconnected (((((Hp 0 ∪ Hp 1) ∪ Hm 0) ∪ Hm 1) ∪ Hp 2) ∪ Hm 2) := by
      refine hU4.union (BraidClosure.mkR3 2 0 (-2)) ?_ ?_ (hConvHm 2)
      · left; left; left; left; simp [Hp, BraidClosure.mkR3]
      · simp [Hm, BraidClosure.mkR3]
    have hComplEq : (closedCube3 1)ᶜ = (((((Hp 0 ∪ Hp 1) ∪ Hm 0) ∪ Hm 1) ∪ Hp 2) ∪ Hm 2) := by
      ext x
      simp only [closedCube3, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
        Set.mem_union, Hp, Hm]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> dsimp at hi
        · rcases lt_abs.mp hi with hpos | hneg
          · left; left; left; left; left; exact hpos
          · left; left; left; right; linarith
        · rcases lt_abs.mp hi with hpos | hneg
          · left; left; left; left; right; exact hpos
          · left; left; right; linarith
        · rcases lt_abs.mp hi with hpos | hneg
          · left; right; exact hpos
          · right; linarith
      · rintro (((((h0p | h1p) | h0m) | h1m) | h2p) | h2m)
        · exact ⟨0, lt_of_lt_of_le h0p (le_abs_self _)⟩
        · exact ⟨1, lt_of_lt_of_le h1p (le_abs_self _)⟩
        · exact ⟨0, lt_abs.mpr (Or.inr (by linarith))⟩
        · exact ⟨1, lt_abs.mpr (Or.inr (by linarith))⟩
        · exact ⟨2, lt_of_lt_of_le h2p (le_abs_self _)⟩
        · exact ⟨2, lt_abs.mpr (Or.inr (by linarith))⟩
    rw [hComplEq]
    exact hU5

  
  have hNonemptyIntW : (interior W_ball).Nonempty := by
    let x_bdry : R3 := BraidClosure.mkR3 1 0 0
    have hx_bdry : x_bdry ∈ plCubeBdry 1 := by
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i <;> simp [x_bdry, BraidClosure.mkR3]
      · intro hopen
        have h0 : |x_bdry 0| < 1 := hopen 0
        simp [x_bdry, BraidClosure.mkR3] at h0
    have hy_W : b_collar x_bdry ∈ W_ball := by
      have hy_diff : b_collar x_bdry ∈ W_ball \ interior W_ball := by
        rw [← hBdry]
        exact Set.mem_image_of_mem _ hx_bdry
      exact hy_diff.1
    have hy_part : b_collar x_bdry ∈ {x : R3 | ∃ H ∈ cells_B, x ∈ polyCellSet H} := by
      rwa [← hPart.2.2]
    rcases hy_part with ⟨H₀, hH₀, _⟩
    have hSubH₀ : polyCellSet H₀ ⊆ W_ball := by
      intro z hz
      rw [hPart.2.2]
      exact ⟨H₀, hH₀, hz⟩
    exact (hPart.1 H₀ hH₀).mono (interior_mono hSubH₀)

  
  obtain ⟨hCompPL, hCollarSpec⟩ := collar_boundary_triangulation_and_cone_matching
  obtain ⟨⟨K₀, hSphere_K₀, hCarrier_K₀⟩, hConeMatch⟩ :=
    hCollarSpec b_collar hPA_collar hInj_bdry

  have hPLSymm : ∀ {Φ Φ_inv : R3 → R3},
      IsGlobalPLHomeoR3 Φ Φ_inv → IsGlobalPLHomeoR3 Φ_inv Φ := by
    rintro Φ Φ_inv ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, fun R hR => ⟨(h5 R hR).2, (h5 R hR).1⟩⟩

  have hCarrierAppend : ∀ A B : List (R3 × R3 × R3),
      surfCarrier (A ++ B) = surfCarrier A ∪ surfCarrier B := by
    intro A B
    ext x
    simp only [surfCarrier, Set.mem_iUnion, Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨t, htA | htB, hxt⟩
      · exact Or.inl ⟨t, htA, hxt⟩
      · exact Or.inr ⟨t, htB, hxt⟩
    · rintro (⟨t, htA, hxt⟩ | ⟨t, htB, hxt⟩)
      · exact ⟨t, Or.inl htA, hxt⟩
      · exact ⟨t, Or.inr htB, hxt⟩

  have hBallPkg : ∀ (Ψ Ψ_inv : R3 → R3) (S : Set R3),
      IsGlobalPLHomeoR3 Ψ Ψ_inv →
      Ψ '' S = plCubeBdry 1 →
      IsCompact (Ψ_inv '' closedCube3 1) ∧
      IsClosed (Ψ_inv '' closedCube3 1) ∧
      interior (Ψ_inv '' closedCube3 1) = Ψ_inv '' openCube3 1 ∧
      closure (interior (Ψ_inv '' closedCube3 1)) = Ψ_inv '' closedCube3 1 ∧
      (Ψ_inv '' closedCube3 1) \ interior (Ψ_inv '' closedCube3 1) = S ∧
      IsPreconnected (interior (Ψ_inv '' closedCube3 1)) ∧
      IsPreconnected ((Ψ_inv '' closedCube3 1)ᶜ) := by
    intro Ψ Ψ_inv S hPL hImgS
    let hHomeo : R3 ≃ₜ R3 := {
      toFun := Ψ_inv
      invFun := Ψ
      left_inv := hPL.2.2.2.1
      right_inv := hPL.2.2.1
      continuous_toFun := hPL.2.1
      continuous_invFun := hPL.1
    }
    have hCompB : IsCompact (Ψ_inv '' closedCube3 1) := hCompactCube1.image hPL.2.1
    have hClosedB : IsClosed (Ψ_inv '' closedCube3 1) := hCompB.isClosed
    have hIntB : interior (Ψ_inv '' closedCube3 1) = Ψ_inv '' openCube3 1 := by
      have hImgInt : hHomeo '' interior (closedCube3 1) = interior (hHomeo '' closedCube3 1) :=
        hHomeo.image_interior (closedCube3 1)
      rw [hIntCube1] at hImgInt
      exact hImgInt.symm
    have hClosB : closure (interior (Ψ_inv '' closedCube3 1)) = Ψ_inv '' closedCube3 1 := by
      rw [hIntB]
      have hImgClos : hHomeo '' closure (openCube3 1) = closure (hHomeo '' openCube3 1) :=
        hHomeo.image_closure (openCube3 1)
      rw [hClosOpenCube1] at hImgClos
      exact hImgClos.symm
    have hInjΨinv : Function.Injective Ψ_inv :=
      Function.LeftInverse.injective hPL.2.2.2.1
    have hDiffB : (Ψ_inv '' closedCube3 1) \ interior (Ψ_inv '' closedCube3 1) = S := by
      rw [hIntB, ← Set.image_sdiff hInjΨinv]
      change Ψ_inv '' plCubeBdry 1 = S
      rw [← hImgS, Set.image_image]
      simp [hPL.2.2.1]
    have hPreIntB : IsPreconnected (interior (Ψ_inv '' closedCube3 1)) := by
      rw [hIntB]
      exact hPreconnOpenCube1.image Ψ_inv hPL.2.1.continuousOn
    have hComplEq : (Ψ_inv '' closedCube3 1)ᶜ = Ψ_inv '' (closedCube3 1)ᶜ := by
      ext y
      constructor
      · intro hy
        refine ⟨Ψ y, ?_, hPL.2.2.1 y⟩
        intro hx
        exact hy ⟨Ψ y, hx, hPL.2.2.1 y⟩
      · rintro ⟨x, hx, rfl⟩ ⟨x', hx', hEq⟩
        have hxx' : x' = x := hInjΨinv hEq
        exact hx (hxx' ▸ hx')
    have hPreComplB : IsPreconnected ((Ψ_inv '' closedCube3 1)ᶜ) := by
      rw [hComplEq]
      exact hPreconnComplCube1.image Ψ_inv hPL.2.1.continuousOn
    exact ⟨hCompB, hClosedB, hIntB, hClosB, hDiffB, hPreIntB, hPreComplB⟩

  have hInteriorBump : ∀ (M : Set R3) (q y : R3),
      y ∈ interior M → ∃ y' ∈ M, ‖y - q‖ < ‖y' - q‖ := by
    intro M q y hy
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    by_cases hyeq : y = q
    · subst hyeq
      let v : R3 := BraidClosure.mkR3 δ 0 0
      have hv_norm : ‖v‖ = δ := by
        have hv_sq : ‖v‖ ^ 2 = δ ^ 2 := by simp [v, hNormMkR3]
        have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith
      refine ⟨y + v, interior_subset (hBall ?_), ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
        dsimp only [δ]
        linarith
      · rw [sub_self, norm_zero, add_sub_cancel_left, hv_norm]
        exact hδ
    · let r : ℝ := ‖y - q‖
      have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hyeq)
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      let u : R3 := r⁻¹ • (y - q)
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
        exact inv_mul_cancel₀ hr_ne
      refine ⟨y + δ • u, interior_subset (hBall ?_), ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ), hu_norm, mul_one]
        dsimp only [δ]
        linarith
      · have hru : r • u = y - q := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
        have hdiff : y + δ • u - q = (r + δ) • u := by
          calc y + δ • u - q = (y - q) + δ • u := by abel
            _ = r • u + δ • u := by rw [hru]
            _ = (r + δ) • u := (add_smul r δ u).symm
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
        dsimp only [r]
        linarith

  
  let L_verts : List R3 := K₀.flatMap surfTriVertList
  let rootBound : R3 → ℝ := fun d =>
    if d 2 ≠ 0 then (|d 0| + |d 1|) / |d 2| + 1
    else if d 1 ≠ 0 then |d 0| / |d 1| + 1
    else 1
  have hRootNonneg : ∀ d : R3, 0 ≤ rootBound d := by
    intro d
    dsimp only [rootBound]
    split_ifs with h2 h1
    · positivity
    · positivity
    · norm_num
  let diffPairs : List R3 := L_verts.flatMap (fun u => L_verts.map (fun v => u - v))
  have hMapNonneg : ∀ x ∈ diffPairs.map rootBound, 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    exact hRootNonneg d
  let T_star : ℝ := 1 + (diffPairs.map rootBound).sum
  have hSumNonneg : 0 ≤ (diffPairs.map rootBound).sum := List.sum_nonneg hMapNonneg
  have hT_one_le : 1 ≤ T_star := by dsimp only [T_star]; linarith
  let p_star : R3 := BraidClosure.mkR3 1 T_star (T_star ^ 2)
  have hp_norm_pos : 0 < ‖p_star‖ := by
    have hp_sq : ‖p_star‖ ^ 2 = 1 ^ 2 + T_star ^ 2 + (T_star ^ 2) ^ 2 :=
      hNormMkR3 1 T_star (T_star ^ 2)
    have hp_nn : 0 ≤ ‖p_star‖ := norm_nonneg p_star
    nlinarith
  have hp_norm_ne : ‖p_star‖ ≠ 0 := ne_of_gt hp_norm_pos
  let e_dir : R3 := ‖p_star‖⁻¹ • p_star
  have hGen_K₀ : IsGenericHeightDir K₀ e_dir := by
    refine ⟨?_, ?_⟩
    · dsimp only [e_dir]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hp_norm_pos))]
      exact inv_mul_cancel₀ hp_norm_ne
    · intro u hu v hv hEqInner
      let d : R3 := u - v
      have hd_mem : d ∈ diffPairs :=
        List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
      have hd_le_sum : rootBound d ≤ (diffPairs.map rootBound).sum :=
        List.single_le_sum hMapNonneg (rootBound d) (List.mem_map.mpr ⟨d, hd_mem, rfl⟩)
      have hd_lt_T : rootBound d < T_star := by dsimp only [T_star]; linarith
      have hInnerZero : inner ℝ p_star d = 0 := by
        have h1 : inner ℝ e_dir d = 0 := by
          dsimp only [d]
          rw [inner_sub_right, hEqInner, sub_self]
        dsimp only [e_dir] at h1
        rw [real_inner_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hp_norm_ne)
      have hPolyZero : d 0 + T_star * d 1 + T_star ^ 2 * d 2 = 0 := by
        have hExp := hInnerMkR3 1 T_star (T_star ^ 2) d
        dsimp only [p_star] at hInnerZero
        linarith
      have hd2_zero : d 2 = 0 := by
        by_contra h2
        have h2_pos : 0 < |d 2| := abs_pos.mpr h2
        have hrb : (|d 0| + |d 1|) / |d 2| + 1 < T_star := by
          have htmp := hd_lt_T
          dsimp only [rootBound] at htmp
          rwa [ite_eq_left h2] at htmp
        have hmul1 : |d 0| + |d 1| + |d 2| < T_star * |d 2| := by
          have h := mul_lt_mul_of_pos_right hrb h2_pos
          rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt h2_pos), one_mul] at h
        have hmul2 : T_star * |d 0| + T_star * |d 1| + T_star * |d 2| < T_star ^ 2 * |d 2| := by
          have hT_pos : 0 < T_star := by linarith
          have h := mul_lt_mul_of_pos_left hmul1 hT_pos
          nlinarith
        have hd0_le : |d 0| ≤ T_star * |d 0| := le_mul_of_one_le_left (abs_nonneg _) hT_one_le
        have hT2_nonneg : 0 ≤ T_star ^ 2 := sq_nonneg T_star
        have hT_nonneg : 0 ≤ T_star := by linarith
        have heq_abs : T_star ^ 2 * |d 2| = |-(d 0 + T_star * d 1)| := by
          calc T_star ^ 2 * |d 2| = |T_star ^ 2 * d 2| := by
                rw [abs_mul, abs_of_nonneg hT2_nonneg]
            _ = |-(d 0 + T_star * d 1)| := by
                congr 1
                linarith
        have htri_abs : |-(d 0 + T_star * d 1)| ≤ |d 0| + T_star * |d 1| := by
          rw [abs_neg]
          calc |d 0 + T_star * d 1| ≤ |d 0| + |T_star * d 1| := abs_add_le _ _
            _ = |d 0| + T_star * |d 1| := by rw [abs_mul, abs_of_nonneg hT_nonneg]
        have hpos_term : 0 ≤ T_star * |d 2| := mul_nonneg hT_nonneg (le_of_lt h2_pos)
        linarith
      have hPoly1 : d 0 + T_star * d 1 = 0 := by
        rw [hd2_zero, mul_zero, add_zero] at hPolyZero
        exact hPolyZero
      have hd1_zero : d 1 = 0 := by
        by_contra h1
        have h1_pos : 0 < |d 1| := abs_pos.mpr h1
        have hrb : |d 0| / |d 1| + 1 < T_star := by
          have htmp := hd_lt_T
          dsimp only [rootBound] at htmp
          rwa [ite_eq_right (not_not.mpr hd2_zero), ite_eq_left h1] at htmp
        have hmul : |d 0| + |d 1| < T_star * |d 1| := by
          have h := mul_lt_mul_of_pos_right hrb h1_pos
          rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt h1_pos), one_mul] at h
        have hT_nonneg : 0 ≤ T_star := by linarith
        have heq_abs : T_star * |d 1| = |d 0| := by
          calc T_star * |d 1| = |T_star * d 1| := by rw [abs_mul, abs_of_nonneg hT_nonneg]
            _ = |-d 0| := by
                congr 1
                linarith [hPoly1]
            _ = |d 0| := abs_neg (d 0)
        linarith
      have hd0_zero : d 0 = 0 := by
        rw [hd1_zero, mul_zero, add_zero] at hPoly1
        exact hPoly1
      have hd_eq_zero : d = 0 := by
        ext i
        fin_cases i
        · exact hd0_zero
        · exact hd1_zero
        · exact hd2_zero
      exact sub_eq_zero.mp hd_eq_zero

  
  let R_lex : List (R3 × R3 × R3) → List (R3 × R3 × R3) → Prop :=
    InvImage (Prod.Lex (· < ·) (· < ·)) (fun K => sphereComplexity K e_dir)
  have hWF : WellFounded R_lex :=
    InvImage.wf (fun K => sphereComplexity K e_dir)
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  have hStraighten : ∀ K : List (R3 × R3 × R3),
      IsPoly2Sphere K →
      IsGenericHeightDir K e_dir →
      ∃ Ψ Ψ_inv : R3 → R3,
        IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
        Ψ '' surfCarrier K = plCubeBdry 1 := by
    intro K
    refine @WellFounded.induction _ R_lex hWF
      (fun K =>
        IsPoly2Sphere K →
        IsGenericHeightDir K e_dir →
        ∃ Ψ Ψ_inv : R3 → R3,
          IsGlobalPLHomeoR3 Ψ Ψ_inv ∧
          Ψ '' surfCarrier K = plCubeBdry 1) K ?_
    intro K ih hSphere hGen
    rcases Nat.eq_zero_or_pos (sphereSaddleMult K e_dir) with hZero | hPos
    · exact zero_saddle_sphere_global_pl_straightening K e_dir hSphere hGen hZero
    · obtain ⟨U₁_plus, U₂_plus, U₁_trim, U₂_trim, D_elev, D_dep,
          V_γ_hi, V_γ_lo, Φ₁, Φ₁_inv, Φ₂, Φ₂_inv, q₀,
          hSph_K₁, hGen_K₁, hLex_K₁,
          hSph_K₂, hGen_K₂, hLex_K₂,
          hK_eq1, hK_eq2,
          hSph_P1, hSph_Cap1, hSimp_lo,
          hInt1_pn, hInt1_pc, hInt1_cn,
          hNe_P1, hPre_P1, hPre_U2o, hNe_Ddep, hPre_Ddep,
          hSph_P2, hSph_Cap2, hSimp_hi,
          hInt2_pn, hInt2_pc, hInt2_cn,
          hNe_P2, hPre_P2, hPre_U1o, hNe_Delev, hPre_Delev,
          hPL_Φ₁, hImg_Φ₁, hPL_Φ₂, hImg_Φ₂, hNormGuard⟩ :=
        saddle_level_innermost_cycle_ear_surgery K e_dir hSphere hGen hPos
      obtain ⟨Ψ₁, Ψ₁_inv, hPL_Ψ₁, hImg_Ψ₁⟩ :=
        ih (U₁_trim ++ D_elev) hLex_K₁ hSph_K₁ hGen_K₁
      obtain ⟨Ψ₂, Ψ₂_inv, hPL_Ψ₂, hImg_Ψ₂⟩ :=
        ih (U₂_trim ++ D_dep) hLex_K₂ hSph_K₂ hGen_K₂
      let Ψ₁_pos : R3 → R3 := Ψ₁ ∘ Φ₁_inv
      let Ψ₁_pos_inv : R3 → R3 := Φ₁ ∘ Ψ₁_inv
      have hPL_Ψ₁_pos : IsGlobalPLHomeoR3 Ψ₁_pos Ψ₁_pos_inv :=
        hCompPL Φ₁_inv Φ₁ Ψ₁ Ψ₁_inv (hPLSymm hPL_Φ₁) hPL_Ψ₁
      have hImg_Ψ₁_pos : Ψ₁_pos '' surfCarrier (U₁_plus ++ D_dep) = plCubeBdry 1 := by
        dsimp only [Ψ₁_pos]
        rw [← hImg_Φ₁, Set.image_image]
        simpa [Function.comp_apply, hPL_Φ₁.2.2.1] using hImg_Ψ₁
      let Ψ₂_pos : R3 → R3 := Ψ₂ ∘ Φ₂_inv
      let Ψ₂_pos_inv : R3 → R3 := Φ₂ ∘ Ψ₂_inv
      have hPL_Ψ₂_pos : IsGlobalPLHomeoR3 Ψ₂_pos Ψ₂_pos_inv :=
        hCompPL Φ₂_inv Φ₂ Ψ₂ Ψ₂_inv (hPLSymm hPL_Φ₂) hPL_Ψ₂
      have hImg_Ψ₂_pos : Ψ₂_pos '' surfCarrier (U₂_plus ++ D_elev) = plCubeBdry 1 := by
        dsimp only [Ψ₂_pos]
        rw [← hImg_Φ₂, Set.image_image]
        simpa [Function.comp_apply, hPL_Φ₂.2.2.1] using hImg_Ψ₂

      let B₁ : Set R3 := Ψ₁_pos_inv '' closedCube3 1
      let B₂ : Set R3 := Ψ₂_pos_inv '' closedCube3 1
      let U₂_open : Set R3 := surfCarrier U₂_trim \ plEdgeUnion V_γ_lo
      let U₁_open : Set R3 := surfCarrier U₁_trim \ plEdgeUnion V_γ_hi
      obtain ⟨hComp_B₁, hClosed_B₁, hInt_B₁, _, hBdry_B₁, _, _⟩ :=
        hBallPkg Ψ₁_pos Ψ₁_pos_inv (surfCarrier (U₁_plus ++ D_dep)) hPL_Ψ₁_pos hImg_Ψ₁_pos
      obtain ⟨hComp_B₂, hClosed_B₂, _, _, hBdry_B₂, _, _⟩ :=
        hBallPkg Ψ₂_pos Ψ₂_pos_inv (surfCarrier (U₂_plus ++ D_elev)) hPL_Ψ₂_pos hImg_Ψ₂_pos

      have hDisj_U2_bdry1 : Disjoint U₂_open (B₁ \ interior B₁) := by
        rw [Set.disjoint_left]
        intro y hy hb
        dsimp only [B₁] at hb
        rw [hBdry_B₁, hCarrierAppend] at hb
        rcases hb with hP | hD
        · have hmem : y ∈ plEdgeUnion V_γ_lo := by
            rw [← hInt1_pn]
            exact ⟨hP, hy.1⟩
          exact hy.2 hmem
        · have hmem : y ∈ plEdgeUnion V_γ_lo := by
            rw [← hInt1_cn]
            exact ⟨hD, hy.1⟩
          exact hy.2 hmem
      have hDisj_U1_bdry2 : Disjoint U₁_open (B₂ \ interior B₂) := by
        rw [Set.disjoint_left]
        intro y hy hb
        dsimp only [B₂] at hb
        rw [hBdry_B₂, hCarrierAppend] at hb
        rcases hb with hP | hD
        · have hmem : y ∈ plEdgeUnion V_γ_hi := by
            rw [← hInt2_pn]
            exact ⟨hP, hy.1⟩
          exact hy.2 hmem
        · have hmem : y ∈ plEdgeUnion V_γ_hi := by
            rw [← hInt2_cn]
            exact ⟨hD, hy.1⟩
          exact hy.2 hmem

      have hDichotomy : U₂_open ⊆ B₁ᶜ ∨ U₁_open ⊆ B₂ᶜ := by
        by_contra hNotOr
        rcases not_or.mp hNotOr with ⟨hNot1, hNot2⟩
        rw [Set.not_subset] at hNot1 hNot2
        rcases hNot1 with ⟨y₂, hy₂_U2, hy₂_nn⟩
        rcases hNot2 with ⟨y₁, hy₁_U1, hy₁_nn⟩
        have hy₂_B1 : y₂ ∈ B₁ := not_not.mp hy₂_nn
        have hy₁_B2 : y₁ ∈ B₂ := not_not.mp hy₁_nn
        have hy₂_int : y₂ ∈ interior B₁ := by
          by_contra hni
          exact Set.disjoint_left.mp hDisj_U2_bdry1 hy₂_U2 ⟨hy₂_B1, hni⟩
        have hy₁_int : y₁ ∈ interior B₂ := by
          by_contra hni
          exact Set.disjoint_left.mp hDisj_U1_bdry2 hy₁_U1 ⟨hy₁_B2, hni⟩
        have hCover1 : U₂_open ⊆ interior B₁ ∪ B₁ᶜ := by
          intro z hz
          by_cases hzB : z ∈ B₁
          · left
            by_contra hni
            exact Set.disjoint_left.mp hDisj_U2_bdry1 hz ⟨hzB, hni⟩
          · exact Or.inr hzB
        have hCover2 : U₁_open ⊆ interior B₂ ∪ B₂ᶜ := by
          intro z hz
          by_cases hzB : z ∈ B₂
          · left
            by_contra hni
            exact Set.disjoint_left.mp hDisj_U1_bdry2 hz ⟨hzB, hni⟩
          · exact Or.inr hzB
        have hDisjIntCompl1 : Disjoint (interior B₁) (B₁ᶜ) :=
          Set.disjoint_left.mpr fun _ hx hxc => hxc (interior_subset hx)
        have hDisjIntCompl2 : Disjoint (interior B₂) (B₂ᶜ) :=
          Set.disjoint_left.mpr fun _ hx hxc => hxc (interior_subset hx)
        have hSub_U2 : U₂_open ⊆ interior B₁ :=
          hPre_U2o.subset_left_of_subset_union isOpen_interior (isOpen_compl_iff.mpr hClosed_B₁)
            hDisjIntCompl1 hCover1 ⟨y₂, hy₂_U2, hy₂_int⟩
        have hSub_U1 : U₁_open ⊆ interior B₂ :=
          hPre_U1o.subset_left_of_subset_union isOpen_interior (isOpen_compl_iff.mpr hClosed_B₂)
            hDisjIntCompl2 hCover2 ⟨y₁, hy₁_U1, hy₁_int⟩

        let M : Set R3 := B₁ ∪ B₂
        have hComp_M : IsCompact M := hComp_B₁.union hComp_B₂
        have hy₀_intB₁ : Ψ₁_pos_inv 0 ∈ interior B₁ := by
          dsimp only [B₁]
          rw [hInt_B₁]
          exact Set.mem_image_of_mem _ hZeroInOpenCube1
        have hy₀_intM : Ψ₁_pos_inv 0 ∈ interior M :=
          interior_mono Set.subset_union_left hy₀_intB₁
        have hNonempty_M : M.Nonempty := ⟨Ψ₁_pos_inv 0, interior_subset hy₀_intM⟩
        have hContNormQ : Continuous (fun y : R3 => ‖y - q₀‖) :=
          continuous_norm.comp (continuous_id.sub continuous_const)
        obtain ⟨y_max, hy_max_M, hMax⟩ :=
          hComp_M.exists_isMaxOn hNonempty_M hContNormQ.continuousOn
        have hMax' : ∀ y ∈ M, ‖y - q₀‖ ≤ ‖y_max - q₀‖ := isMaxOn_iff.mp hMax
        have hy_max_ne_q : y_max ≠ q₀ := by
          intro hEqQ
          obtain ⟨y', hy'_M, hy'_gt⟩ := hInteriorBump M q₀ (Ψ₁_pos_inv 0) hy₀_intM
          have h1 : 0 ≤ ‖Ψ₁_pos_inv 0 - q₀‖ := norm_nonneg _
          have h2 : ‖y' - q₀‖ ≤ ‖y_max - q₀‖ := hMax' y' hy'_M
          rw [hEqQ, sub_self, norm_zero] at h2
          linarith
        have hy_max_not_intM : y_max ∉ interior M := by
          intro hint
          obtain ⟨y', hy'_M, hy'_gt⟩ := hInteriorBump M q₀ y_max hint
          have h2 : ‖y' - q₀‖ ≤ ‖y_max - q₀‖ := hMax' y' hy'_M
          linarith
        have hy_max_not_int1 : y_max ∉ interior B₁ :=
          fun h1 => hy_max_not_intM (interior_mono Set.subset_union_left h1)
        have hy_max_not_int2 : y_max ∉ interior B₂ :=
          fun h2 => hy_max_not_intM (interior_mono Set.subset_union_right h2)
        have hy_max_not_open : y_max ∉ U₁_open ∪ U₂_open := by
          rintro (h1 | h2)
          · exact hy_max_not_int2 (hSub_U1 h1)
          · exact hy_max_not_int1 (hSub_U2 h2)
        have hy_max_guard_dom :
            y_max ∈ (surfCarrier K \ (U₁_open ∪ U₂_open)) ∪ surfCarrier D_elev ∪ surfCarrier D_dep := by
          rcases hy_max_M with hB1 | hB2
          · have hbdry1 : y_max ∈ B₁ \ interior B₁ := ⟨hB1, hy_max_not_int1⟩
            dsimp only [B₁] at hbdry1
            rw [hBdry_B₁, hCarrierAppend] at hbdry1
            rcases hbdry1 with hP1 | hDdep
            · left; left
              refine ⟨?_, hy_max_not_open⟩
              rw [hK_eq1]
              exact Or.inl hP1
            · exact Or.inr hDdep
          · have hbdry2 : y_max ∈ B₂ \ interior B₂ := ⟨hB2, hy_max_not_int2⟩
            dsimp only [B₂] at hbdry2
            rw [hBdry_B₂, hCarrierAppend] at hbdry2
            rcases hbdry2 with hP2 | hDelev
            · left; left
              refine ⟨?_, hy_max_not_open⟩
              rw [hK_eq2]
              exact Or.inl hP2
            · exact Or.inl (Or.inr hDelev)
        rcases hNormGuard y_max hy_max_guard_dom with hEqQ | ⟨z, hz_open, hz_gt⟩
        · exact hy_max_ne_q hEqQ
        · have hz_M : z ∈ M := by
            rcases hz_open with hz1 | hz2
            · exact Or.inr (interior_subset (hSub_U1 hz1))
            · exact Or.inl (interior_subset (hSub_U2 hz2))
          have hz_le : ‖z - q₀‖ ≤ ‖y_max - q₀‖ := hMax' z hz_M
          linarith

      rcases hDichotomy with hExt2 | hExt1
      · obtain ⟨Θ, Θ_inv, hPL_Θ, hImg_Θ⟩ :=
          ball_disk_replacement_global_pl_push U₁_plus U₂_trim D_dep V_γ_lo Ψ₁_pos Ψ₁_pos_inv
            hSph_P1 hSph_Cap1 hSimp_lo hInt1_pn hInt1_pc hInt1_cn
            hNe_P1 hPre_P1 hNe_Ddep hPre_Ddep hPL_Ψ₁_pos hImg_Ψ₁_pos hExt2
        refine ⟨Ψ₂ ∘ Θ, Θ_inv ∘ Ψ₂_inv, hCompPL Θ Θ_inv Ψ₂ Ψ₂_inv hPL_Θ hPL_Ψ₂, ?_⟩
        rw [Set.image_comp, hK_eq1, ← hCarrierAppend, hImg_Θ,
            hCarrierAppend D_dep U₂_trim, Set.union_comm, ← hCarrierAppend U₂_trim D_dep, hImg_Ψ₂]
      · obtain ⟨Θ, Θ_inv, hPL_Θ, hImg_Θ⟩ :=
          ball_disk_replacement_global_pl_push U₂_plus U₁_trim D_elev V_γ_hi Ψ₂_pos Ψ₂_pos_inv
            hSph_P2 hSph_Cap2 hSimp_hi hInt2_pn hInt2_pc hInt2_cn
            hNe_P2 hPre_P2 hNe_Delev hPre_Delev hPL_Ψ₂_pos hImg_Ψ₂_pos hExt1
        refine ⟨Ψ₁ ∘ Θ, Θ_inv ∘ Ψ₁_inv, hCompPL Θ Θ_inv Ψ₁ Ψ₁_inv hPL_Θ hPL_Ψ₁, ?_⟩
        rw [Set.image_comp, hK_eq2, ← hCarrierAppend, hImg_Θ,
            hCarrierAppend D_elev U₁_trim, Set.union_comm, ← hCarrierAppend U₁_trim D_elev, hImg_Ψ₁]

  
  obtain ⟨Ψ, Ψ_inv, hPL_Ψ, hImg_Ψ0⟩ := hStraighten K₀ hSphere_K₀ hGen_K₀
  rw [hCarrier_K₀] at hImg_Ψ0
  let B_S : Set R3 := Ψ_inv '' closedCube3 1
  obtain ⟨hComp_BS, hClosed_BS, _, hClos_BS, hBdry_BS_raw, hPre_IntBS, hPre_ComplBS⟩ :=
    hBallPkg Ψ Ψ_inv (b_collar '' plCubeBdry 1) hPL_Ψ hImg_Ψ0
  have hBdry_BS : B_S \ interior B_S = W_ball \ interior W_ball :=
    hBdry_BS_raw.trans hBdry

  have hW_sub_BS : W_ball ⊆ B_S := by
    let U₁ : Set R3 := interior W_ball ∩ B_Sᶜ
    let U₂ : Set R3 := W_ballᶜ ∩ B_Sᶜ
    have hOpen_ComplBS : IsOpen (B_Sᶜ) := isOpen_compl_iff.mpr hClosed_BS
    have hOpen_U₁ : IsOpen U₁ := isOpen_interior.inter hOpen_ComplBS
    have hOpen_U₂ : IsOpen U₂ := (isOpen_compl_iff.mpr hComp.isClosed).inter hOpen_ComplBS
    have hDisj_U : Disjoint U₁ U₂ :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ => hx₂.1 (interior_subset hx₁.1)
    have hCover_Compl : B_Sᶜ ⊆ U₁ ∪ U₂ := by
      intro z hz
      by_cases hzW : z ∈ W_ball
      · left
        refine ⟨?_, hz⟩
        by_contra hni
        have hbdry : z ∈ B_S \ interior B_S := by
          rw [hBdry_BS]
          exact ⟨hzW, hni⟩
        exact hz hbdry.1
      · exact Or.inr ⟨hzW, hz⟩
    obtain ⟨R_max, hR_max⟩ := (hComp.union hComp_BS).isBounded.exists_norm_le
    let M_far : ℝ := max R_max 0 + 1
    have hM_pos : 0 < M_far := by
      dsimp only [M_far]
      linarith [le_max_right R_max 0]
    have hR_lt_M : R_max < M_far := by
      dsimp only [M_far]
      linarith [le_max_left R_max 0]
    let z_far : R3 := BraidClosure.mkR3 M_far 0 0
    have hz_far_norm : ‖z_far‖ = M_far := by
      have hsq : ‖z_far‖ ^ 2 = M_far ^ 2 := by simp [z_far, hNormMkR3]
      have hnn : 0 ≤ ‖z_far‖ := norm_nonneg z_far
      nlinarith
    have hz_not_union : z_far ∉ W_ball ∪ B_S := by
      intro hmem
      have hle : ‖z_far‖ ≤ R_max := hR_max z_far hmem
      linarith
    have hz_in_inter : (B_Sᶜ ∩ U₂).Nonempty := by
      refine ⟨z_far, ?_, ?_, ?_⟩
      · exact fun h => hz_not_union (Or.inr h)
      · exact fun h => hz_not_union (Or.inl h)
      · exact fun h => hz_not_union (Or.inr h)
    have hSubRight : B_Sᶜ ⊆ U₂ :=
      hPre_ComplBS.subset_right_of_subset_union hOpen_U₁ hOpen_U₂ hDisj_U hCover_Compl hz_in_inter
    intro y hyW
    by_contra hy_not_BS
    exact (hSubRight hy_not_BS).1 hyW

  have hBS_sub_W : B_S ⊆ W_ball := by
    have hIntSub : interior W_ball ⊆ interior B_S := interior_mono hW_sub_BS
    let V₁ : Set R3 := interior W_ball
    let V₂ : Set R3 := W_ballᶜ ∩ interior B_S
    have hOpen_V₁ : IsOpen V₁ := isOpen_interior
    have hOpen_V₂ : IsOpen V₂ := (isOpen_compl_iff.mpr hComp.isClosed).inter isOpen_interior
    have hDisj_V : Disjoint V₁ V₂ :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ => hx₂.1 (interior_subset hx₁)
    have hCover_Int : interior B_S ⊆ V₁ ∪ V₂ := by
      intro z hz
      by_cases hzW : z ∈ W_ball
      · left
        by_contra hni
        have hbdry : z ∈ B_S \ interior B_S := by
          rw [hBdry_BS]
          exact ⟨hzW, hni⟩
        exact hbdry.2 hz
      · exact Or.inr ⟨hzW, hz⟩
    have hInter_ne : (interior B_S ∩ V₁).Nonempty := by
      rcases hNonemptyIntW with ⟨z₀, hz₀⟩
      exact ⟨z₀, hIntSub hz₀, hz₀⟩
    have hIntBS_sub_V₁ : interior B_S ⊆ V₁ :=
      hPre_IntBS.subset_left_of_subset_union hOpen_V₁ hOpen_V₂ hDisj_V hCover_Int hInter_ne
    have hIntBS_sub_W : interior B_S ⊆ W_ball :=
      Set.Subset.trans hIntBS_sub_V₁ interior_subset
    have hClosSub : closure (interior B_S) ⊆ W_ball :=
      closure_minimal hIntBS_sub_W hComp.isClosed
    dsimp only [B_S] at hClosSub ⊢
    rwa [hClos_BS] at hClosSub

  have hBS_eq_W : Ψ_inv '' closedCube3 1 = W_ball :=
    Set.Subset.antisymm hBS_sub_W hW_sub_BS

  obtain ⟨G_cube, hPA_G, hInj_G, hImg_G, hBdry_G⟩ :=
    hConeMatch Ψ Ψ_inv hPL_Ψ hImg_Ψ0
  exact ⟨G_cube, hPA_G, hInj_G, hImg_G.trans hBS_eq_W, hBdry_G⟩


theorem farkas_pa_extension_and_collar_inverse : (∀ (X : Set R3) (b : R3 → R3),
      IsCompact X → IsPiecewiseAffineMapOn X b → Set.InjOn b X →
      ∃ b_inv : R3 → R3,
        IsPiecewiseAffineMapOn (b '' X) b_inv ∧
        (∀ u ∈ X, b_inv (b u) = u) ∧
        (∀ y ∈ b '' X, b (b_inv y) = y)) ∧
    (∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ (cells_b : List PolyCell3) (M : ℝ) (w : Fin 3 → PolyCell3 → R3)
        (c : Fin 3 → PolyCell3 → ℝ),
        cells_b ≠ [] ∧
        0 ≤ M ∧
        K = {x : R3 | ∃ H ∈ cells_b, x ∈ polyCellSet H} ∧
        ∀ i : Fin 3, ∀ y ∈ K,
          (∀ H ∈ cells_b, F y i ≤ inner ℝ (w i H) y + c i H + M * cellDist H y) ∧
          (∃ H₀ ∈ cells_b, cellDist H₀ y = 0 ∧ F y i = inner ℝ (w i H₀) y + c i H₀)) :=
by
  classical
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1

  have hR3_decomp : ∀ x : R3, x = (x 0) • e₀ + (x 1) • e₁ + (x 2) • e₂ := by
    intro x
    ext j
    fin_cases j <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]

  have hInner_mkR3 : ∀ (a b c : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
    intro a b c y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hAff_decomp : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 := by
    intro A x
    simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : R3) x

  have hCellClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCellAppend : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    change (∀ p ∈ H₁ ++ H₂, inner ℝ p.1 x ≤ p.2) ↔
      (∀ p ∈ H₁, inner ℝ p.1 x ≤ p.2) ∧ (∀ p ∈ H₂, inner ℝ p.1 x ≤ p.2)
    simp only [List.mem_append]
    constructor
    · intro h
      exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨h1, h2⟩ p (hp | hp)
      · exact h1 p hp
      · exact h2 p hp

  have hFoldMax : ∀ {α : Type} (g : α → ℝ) (L : List α),
      0 ≤ L.foldr (fun a acc => max (g a) acc) 0 ∧
      ∀ a ∈ L, g a ≤ L.foldr (fun a acc => max (g a) acc) 0 := by
    intro α g L
    induction L with
    | nil =>
      refine ⟨le_rfl, ?_⟩
      intro a ha
      cases ha
    | cons a₀ tl ih =>
      refine ⟨le_trans ih.1 (le_max_right _ _), ?_⟩
      intro a ha
      change g a ≤ max (g a₀) (tl.foldr (fun b acc => max (g b) acc) 0)
      rcases List.mem_cons.mp ha with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih.2 a htl) (le_max_right _ _)

  refine ⟨?_, ?_⟩
  · 
    intro X b hComp_X hPA_b hInj_b
    obtain ⟨hCont_b, cells_X, hPart_X, hAff_X⟩ := hPA_b
    have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hComp_X
    let e_bij : ↥X ≃ ↥(b '' X) := Set.BijOn.equiv b hInj_b.bijOn_image
    have hCont_dom : Continuous (X.domRestrict b) :=
      continuousOn_iff_continuous_domRestrict.mp hCont_b
    have hCont_ebij : Continuous e_bij :=
      hCont_dom.subtype_mk (fun x => ⟨x.val, x.2, rfl⟩)
    let h_homeo : ↥X ≃ₜ ↥(b '' X) := hCont_ebij.homeoOfEquivCompactToT2
    let b_inv : R3 → R3 := fun y =>
      if hy : y ∈ b '' X then (h_homeo.symm ⟨y, hy⟩).val else 0

    have hLeft_inv : ∀ u ∈ X, b_inv (b u) = u := by
      intro u hu
      have hy : b u ∈ b '' X := ⟨u, hu, rfl⟩
      have h_eq : h_homeo ⟨u, hu⟩ = ⟨b u, hy⟩ := Subtype.ext rfl
      have h_symm : h_homeo.symm ⟨b u, hy⟩ = ⟨u, hu⟩ := by
        rw [← h_eq, h_homeo.symm_apply_apply]
      dsimp only [b_inv]
      simp only [hy, ↓reduceDIte]
      rw [h_symm]

    have hRight_inv : ∀ y ∈ b '' X, b (b_inv y) = y := by
      intro y hy
      dsimp only [b_inv]
      simp only [hy, ↓reduceDIte]
      let x_sub : ↥X := h_homeo.symm ⟨y, hy⟩
      have hx : b x_sub.val = (h_homeo x_sub).val := rfl
      change b x_sub.val = y
      rw [hx, h_homeo.apply_symm_apply]

    have hCont_binv : ContinuousOn b_inv (b '' X) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq_dom : (b '' X).domRestrict b_inv = fun z : ↥(b '' X) => (h_homeo.symm z).val := by
        funext z
        change b_inv z.val = (h_homeo.symm z).val
        dsimp only [b_inv]
        simp only [z.2, ↓reduceDIte]
      rw [hEq_dom]
      exact continuous_subtype_val.comp h_homeo.symm.continuous

    have hSub_cell : ∀ i : Fin cells_X.length, polyCellSet cells_X[i] ⊆ X := by
      intro i x hx
      rw [hPart_X.2.2]
      exact ⟨cells_X[i], List.getElem_mem _, hx⟩

    let A_fn : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) :=
      fun i => Classical.choose (hAff_X cells_X[i] (List.getElem_mem _))
    have hEqA : ∀ i : Fin cells_X.length, Set.EqOn b (A_fn i) (polyCellSet cells_X[i]) :=
      fun i => Classical.choose_spec (hAff_X cells_X[i] (List.getElem_mem _))

    have hInjLin : ∀ i : Fin cells_X.length, Function.Injective (A_fn i).linear := by
      intro i v₁ v₂ hv_eq
      by_contra hv_ne
      let v : R3 := v₁ - v₂
      have hv0 : v ≠ 0 := sub_ne_zero.mpr hv_ne
      have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hLv0 : (A_fn i).linear v = 0 := by
        dsimp only [v]
        rw [map_sub, hv_eq, sub_self]
      obtain ⟨x₀, hx₀_int⟩ := hPart_X.1 cells_X[i] (List.getElem_mem _)
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      let t : ℝ := δ / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
      have hx₀_cell : x₀ ∈ polyCellSet cells_X[i] := interior_subset hx₀_int
      have htv_ball : t • v + x₀ ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have h_half : t * ‖v‖ = δ / 2 := by
          dsimp only [t]
          field_simp [ne_of_gt hv_norm]
        linarith
      have htv_cell : t • v + x₀ ∈ polyCellSet cells_X[i] :=
        interior_subset (hBall htv_ball)
      have hA_eq : A_fn i (t • v + x₀) = A_fn i x₀ := by
        have hm := (A_fn i).map_vadd x₀ (t • v)
        simpa only [vadd_eq_add, map_smul, hLv0, smul_zero, zero_add] using hm
      have hb_eq : b (t • v + x₀) = b x₀ := by
        rw [hEqA i htv_cell, hEqA i hx₀_cell, hA_eq]
      have hpt_eq : t • v + x₀ = x₀ :=
        hInj_b (hSub_cell i htv_cell) (hSub_cell i hx₀_cell) hb_eq
      have hsmul0 : t • v = 0 := by
        have hsub := congrArg (fun z => z - x₀) hpt_eq
        simpa only [add_sub_cancel_right, sub_self] using hsub
      rcases smul_eq_zero.mp hsmul0 with ht0 | hv_zero
      · linarith
      · exact hv0 hv_zero

    let e_lin : Fin cells_X.length → (R3 ≃ₗ[ℝ] R3) :=
      fun i => LinearEquiv.ofInjectiveEndo (A_fn i).linear (hInjLin i)
    let A_inv : Fin cells_X.length → (R3 →ᵃ[ℝ] R3) := fun i => {
      toFun := fun y => (e_lin i).symm (y - A_fn i 0)
      linear := (e_lin i).symm.toLinearMap
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, LinearEquiv.coe_toLinearMap]
        rw [show v + p - A_fn i 0 = v + (p - A_fn i 0) by abel, map_add]
    }
    have hA_left : ∀ (i : Fin cells_X.length) (x : R3), A_inv i (A_fn i x) = x := by
      intro i x
      change (e_lin i).symm (A_fn i x - A_fn i 0) = x
      rw [hAff_decomp (A_fn i) x, add_sub_cancel_right]
      exact (e_lin i).symm_apply_apply x
    have hA_right : ∀ (i : Fin cells_X.length) (y : R3), A_fn i (A_inv i y) = y := by
      intro i y
      rw [hAff_decomp (A_fn i) (A_inv i y)]
      change (e_lin i) ((e_lin i).symm (y - A_fn i 0)) + A_fn i 0 = y
      rw [(e_lin i).apply_symm_apply, sub_add_cancel]

    let h_hom : Fin cells_X.length → (R3 ≃ₜ R3) := fun i => {
      toFun := A_fn i
      invFun := A_inv i
      left_inv := hA_left i
      right_inv := hA_right i
      continuous_toFun := AffineMap.continuous_of_finiteDimensional (A_fn i)
      continuous_invFun := AffineMap.continuous_of_finiteDimensional (A_inv i)
    }

    let pullbackCell : (R3 →ᵃ[ℝ] R3) → PolyCell3 → PolyCell3 :=
      fun B H => H.map (fun p => (LinearMap.adjoint B.linear p.1, p.2 - inner ℝ p.1 (B 0)))

    have hPullbackSet : ∀ (B : R3 →ᵃ[ℝ] R3) (H : PolyCell3),
        polyCellSet (pullbackCell B H) = B ⁻¹' polyCellSet H := by
      intro B H
      ext y
      change (∀ q ∈ pullbackCell B H, inner ℝ q.1 y ≤ q.2) ↔
        (∀ p ∈ H, inner ℝ p.1 (B y) ≤ p.2)
      simp only [pullbackCell, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · intro h p hp
        have hp' := h p hp
        rw [LinearMap.adjoint_inner_left B.linear y p.1] at hp'
        rw [hAff_decomp B y, inner_add_right]
        linarith
      · intro h p hp
        have hp' := h p hp
        rw [hAff_decomp B y, inner_add_right] at hp'
        rw [LinearMap.adjoint_inner_left B.linear y p.1]
        linarith

    let imgCell : Fin cells_X.length → PolyCell3 :=
      fun i => pullbackCell (A_inv i) cells_X[i]
    let cells_img : List PolyCell3 := List.ofFn imgCell

    have hImgCellSet : ∀ i : Fin cells_X.length,
        polyCellSet (imgCell i) = (h_hom i) '' polyCellSet cells_X[i] := by
      intro i
      dsimp only [imgCell]
      rw [hPullbackSet (A_inv i) cells_X[i]]
      ext y
      constructor
      · intro hy
        exact ⟨A_inv i y, hy, hA_right i y⟩
      · rintro ⟨x, hx, rfl⟩
        change A_inv i (A_fn i x) ∈ polyCellSet cells_X[i]
        rwa [hA_left i x]

    have hImgCellB : ∀ i : Fin cells_X.length,
        polyCellSet (imgCell i) = b '' polyCellSet cells_X[i] := by
      intro i
      rw [hImgCellSet i]
      exact (hEqA i).symm.image_eq

    have hImgCellInt : ∀ i : Fin cells_X.length,
        interior (polyCellSet (imgCell i)) = b '' interior (polyCellSet cells_X[i]) := by
      intro i
      rw [hImgCellSet i, ← (h_hom i).image_interior (polyCellSet cells_X[i])]
      exact ((hEqA i).symm.mono interior_subset).image_eq

    refine ⟨b_inv, ⟨hCont_binv, cells_img, ?_, ?_⟩, hLeft_inv, hRight_inv⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_ofFn.mp hH with ⟨i, rfl⟩
        rw [hImgCellInt i]
        exact (hPart_X.1 cells_X[i] (List.getElem_mem _)).image b
      · intro k₁ k₂ hk_ne
        have hk₁_lt : k₁.val < cells_X.length := by
          simpa only [cells_img, List.length_ofFn] using k₁.isLt
        have hk₂_lt : k₂.val < cells_X.length := by
          simpa only [cells_img, List.length_ofFn] using k₂.isLt
        let i₁ : Fin cells_X.length := ⟨k₁.val, hk₁_lt⟩
        let i₂ : Fin cells_X.length := ⟨k₂.val, hk₂_lt⟩
        have hi_ne : i₁ ≠ i₂ := by
          intro h
          exact hk_ne (Fin.ext (Fin.mk.inj h))
        change Disjoint (interior (polyCellSet (cells_img[k₁.val]'k₁.isLt)))
          (interior (polyCellSet (cells_img[k₂.val]'k₂.isLt)))
        simp only [cells_img, List.getElem_ofFn]
        change Disjoint (interior (polyCellSet (imgCell i₁)))
          (interior (polyCellSet (imgCell i₂)))
        rw [hImgCellInt i₁, hImgCellInt i₂, Set.disjoint_left]
        rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hbx_eq⟩
        have hx₁_X : x₁ ∈ X := hSub_cell i₁ (interior_subset hx₁)
        have hx₂_X : x₂ ∈ X := hSub_cell i₂ (interior_subset hx₂)
        have hx_eq : x₁ = x₂ := (hInj_b hx₂_X hx₁_X hbx_eq).symm
        rw [hx_eq] at hx₁
        exact Set.disjoint_left.mp (hPart_X.2.1 i₁ i₂ hi_ne) hx₁ hx₂
      · ext y
        simp only [cells_img, List.mem_ofFn, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨x, hxX, rfl⟩
          rw [hPart_X.2.2] at hxX
          rcases hxX with ⟨H, hH, hxH⟩
          rcases List.mem_iff_getElem.mp hH with ⟨n, hn, rfl⟩
          let i : Fin cells_X.length := ⟨n, hn⟩
          refine ⟨imgCell i, ⟨i, rfl⟩, ?_⟩
          rw [hImgCellB i]
          exact ⟨x, hxH, rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, hyH⟩
          rw [hImgCellB i] at hyH
          rcases hyH with ⟨x, hxH, rfl⟩
          exact ⟨x, hSub_cell i hxH, rfl⟩
    · intro H hH
      rcases List.mem_ofFn.mp hH with ⟨i, rfl⟩
      refine ⟨A_inv i, ?_⟩
      intro y hy
      rw [hImgCellB i] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [hLeft_inv x (hSub_cell i hx), hEqA i hx, hA_left i x]

  · 
    let coneSet : Finset (R3 × ℝ) → Set (R3 × ℝ) := fun S =>
      {z | ∃ α : R3 × ℝ → ℝ, (∀ v ∈ S, 0 ≤ α v) ∧ ∑ v ∈ S, α v • v = z}

    have hZeroCone : ∀ S : Finset (R3 × ℝ), (0 : R3 × ℝ) ∈ coneSet S :=
      fun S => ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩

    have hGenCone : ∀ (S : Finset (R3 × ℝ)) {v : R3 × ℝ}, v ∈ S → v ∈ coneSet S := by
      intro S v hv
      refine ⟨fun u => if u = v then 1 else 0, ?_, ?_⟩
      · intro u _
        dsimp only
        split_ifs <;> norm_num
      · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hv, ↓reduceIte]

    have hSmulCone : ∀ (S : Finset (R3 × ℝ)) {r : ℝ}, 0 ≤ r →
        ∀ {z : R3 × ℝ}, z ∈ coneSet S → r • z ∈ coneSet S := by
      intro S r hr z ⟨α, hα_nn, hα_sum⟩
      refine ⟨fun v => r * α v, fun v hv => mul_nonneg hr (hα_nn v hv), ?_⟩
      simp only [mul_smul, ← Finset.smul_sum, hα_sum]

    have hAddCone : ∀ (S : Finset (R3 × ℝ)) {z₁ z₂ : R3 × ℝ},
        z₁ ∈ coneSet S → z₂ ∈ coneSet S → z₁ + z₂ ∈ coneSet S := by
      intro S z₁ z₂ ⟨α₁, hα₁_nn, hα₁_sum⟩ ⟨α₂, hα₂_nn, hα₂_sum⟩
      refine ⟨fun v => α₁ v + α₂ v, fun v hv => add_nonneg (hα₁_nn v hv) (hα₂_nn v hv), ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, hα₁_sum, hα₂_sum]

    have hConvexCone : ∀ S : Finset (R3 × ℝ), Convex ℝ (coneSet S) :=
      fun S _ hz₁ _ hz₂ _ _ ha hb _ => hAddCone S (hSmulCone S ha hz₁) (hSmulCone S hb hz₂)

    have hMonoCone : ∀ {T S : Finset (R3 × ℝ)}, T ⊆ S → coneSet T ⊆ coneSet S := by
      intro T S hTS z ⟨α, hα_nn, hα_sum⟩
      let α' : R3 × ℝ → ℝ := fun v => if v ∈ T then α v else 0
      refine ⟨α', ?_, ?_⟩
      · intro v _
        dsimp only [α']
        split_ifs with hv
        · exact hα_nn v hv
        · exact le_rfl
      · have hsub : ∑ v ∈ S, α' v • v = ∑ v ∈ T, α' v • v := by
          refine (Finset.sum_subset hTS ?_).symm
          intro v _ hvT
          dsimp only [α']
          simp only [hvT, ↓reduceIte, zero_smul]
        rw [hsub]
        have hcongr : ∑ v ∈ T, α' v • v = ∑ v ∈ T, α v • v := by
          refine Finset.sum_congr rfl fun v hv => ?_
          dsimp only [α']
          simp only [hv, ↓reduceIte]
        rw [hcongr, hα_sum]

    have hCarath : ∀ (n : ℕ) (S : Finset (R3 × ℝ)), S.card = n →
        ∀ z ∈ coneSet S, ∃ T ⊆ S, LinearIndependent ℝ (fun v : ↥T => v.val) ∧ z ∈ coneSet T := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro S hCard z hz
        by_cases hLI : LinearIndependent ℝ (fun v : ↥S => v.val)
        · exact ⟨S, Finset.Subset.rfl, hLI, hz⟩
        · rcases hz with ⟨α, hα_nn, hα_sum⟩
          by_cases hZero : ∃ v₀ ∈ S, α v₀ = 0
          · rcases hZero with ⟨v₀, hv₀, hα0⟩
            let S' : Finset (R3 × ℝ) := S.erase v₀
            have hSub' : S' ⊆ S := Finset.erase_subset v₀ S
            have hCard' : S'.card < n := hCard ▸ Finset.card_erase_lt_of_mem hv₀
            have hz' : z ∈ coneSet S' := by
              refine ⟨α, fun v hv => hα_nn v (hSub' hv), ?_⟩
              have hErase := Finset.add_sum_erase S (fun v => α v • v) hv₀
              rw [hα0, zero_smul, zero_add, hα_sum] at hErase
              exact hErase
            obtain ⟨T, hTS', hLI_T, hzT⟩ := ih S'.card hCard' S' rfl z hz'
            exact ⟨T, Finset.Subset.trans hTS' hSub', hLI_T, hzT⟩
          · have hα_pos : ∀ v ∈ S, 0 < α v := by
              intro v hv
              exact lt_of_le_of_ne (hα_nn v hv) (Ne.symm fun h0 => hZero ⟨v, hv, h0⟩)
            rw [Fintype.linearIndependent_iff] at hLI
            push Not at hLI
            rcases hLI with ⟨g₀, hg₀_sum, v₁, hg₀_ne⟩
            let G_raw : R3 × ℝ → ℝ := fun w => if hw : w ∈ S then g₀ ⟨w, hw⟩ else 0
            have hGraw_sum : ∑ w ∈ S, G_raw w • w = 0 := by
              rw [← Finset.sum_attach S (fun w => G_raw w • w)]
              have hEq : ∑ x ∈ S.attach, G_raw x.val • x.val = ∑ x : ↥S, g₀ x • x.val := by
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp only [G_raw]
                simp only [x.2, ↓reduceDIte]
              rw [hEq, hg₀_sum]
            have hGraw_ne : G_raw v₁.val ≠ 0 := by
              dsimp only [G_raw]
              simp only [v₁.2, ↓reduceDIte]
              exact hg₀_ne
            let G : R3 × ℝ → ℝ := if 0 < G_raw v₁.val then G_raw else fun w => -G_raw w
            have hG_sum : ∑ w ∈ S, G w • w = 0 := by
              dsimp only [G]
              split_ifs
              · exact hGraw_sum
              · simp only [neg_smul, Finset.sum_neg_distrib, hGraw_sum, neg_zero]
            have hG_pos1 : 0 < G v₁.val := by
              dsimp only [G]
              split_ifs with hpos
              · exact hpos
              · have hlt : G_raw v₁.val < 0 := lt_of_le_of_ne (not_lt.mp hpos) hGraw_ne
                linarith
            let S_pos : Finset (R3 × ℝ) := S.filter (fun w => 0 < G w)
            have hSpos_ne : S_pos.Nonempty :=
              ⟨v₁.val, Finset.mem_filter.mpr ⟨v₁.2, hG_pos1⟩⟩
            obtain ⟨v_star, hv_star_pos, hv_star_min⟩ :=
              Finset.exists_min_image S_pos (fun w => α w / G w) hSpos_ne
            obtain ⟨hv_star_S, hGv_star⟩ := Finset.mem_filter.mp hv_star_pos
            let t_star : ℝ := α v_star / G v_star
            have ht_star_pos : 0 < t_star := div_pos (hα_pos v_star hv_star_S) hGv_star
            let α' : R3 × ℝ → ℝ := fun w => α w - t_star * G w
            let S' : Finset (R3 × ℝ) := S.erase v_star
            have hSub' : S' ⊆ S := Finset.erase_subset v_star S
            have hCard' : S'.card < n := hCard ▸ Finset.card_erase_lt_of_mem hv_star_S
            have hα'_star : α' v_star = 0 := by
              dsimp only [α', t_star]
              rw [div_mul_cancel₀ _ (ne_of_gt hGv_star), sub_self]
            have hα'_nn : ∀ w ∈ S', 0 ≤ α' w := by
              intro w hw
              have hwS : w ∈ S := hSub' hw
              dsimp only [α']
              by_cases hGw : 0 < G w
              · have hw_pos : w ∈ S_pos := Finset.mem_filter.mpr ⟨hwS, hGw⟩
                have hle : t_star ≤ α w / G w := hv_star_min w hw_pos
                have hmul : t_star * G w ≤ α w := (le_div_iff₀ hGw).mp hle
                linarith
              · have hGw_le : G w ≤ 0 := not_lt.mp hGw
                have hmul_le : t_star * G w ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_star_pos) hGw_le
                linarith [hα_nn w hwS]
            have hα'_sum_S : ∑ w ∈ S, α' w • w = z := by
              have hterm : ∀ w : R3 × ℝ, α' w • w = α w • w - t_star • (G w • w) := by
                intro w
                dsimp only [α']
                rw [sub_smul, mul_smul]
              simp_rw [hterm]
              rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hα_sum, hG_sum, smul_zero, sub_zero]
            have hz' : z ∈ coneSet S' := by
              refine ⟨α', hα'_nn, ?_⟩
              have hErase := Finset.add_sum_erase S (fun w => α' w • w) hv_star_S
              rw [hα'_star, zero_smul, zero_add, hα'_sum_S] at hErase
              exact hErase
            obtain ⟨T, hTS', hLI_T, hzT⟩ := ih S'.card hCard' S' rfl z hz'
            exact ⟨T, Finset.Subset.trans hTS' hSub', hLI_T, hzT⟩

    have hClosedIndepCone : ∀ (T : Finset (R3 × ℝ)),
        LinearIndependent ℝ (fun v : ↥T => v.val) → IsClosed (coneSet T) := by
      intro T hLI
      let Φ_T : (↥T → ℝ) →ₗ[ℝ] (R3 × ℝ) := {
        toFun := fun γ => ∑ v : ↥T, γ v • v.val
        map_add' := fun γ₁ γ₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c γ => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
      }
      have hKer : Φ_T.ker = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro γ hγ
        funext v
        exact Fintype.linearIndependent_iff.mp hLI γ hγ v
      have hEmb : Topology.IsClosedEmbedding Φ_T :=
        LinearMap.isClosedEmbedding_of_injective hKer
      let Q_T : Set (↥T → ℝ) := {γ | ∀ v : ↥T, 0 ≤ γ v}
      have hClosed_QT : IsClosed Q_T := by
        have hEqQ : Q_T = ⋂ v : ↥T, {γ : ↥T → ℝ | 0 ≤ γ v} := by
          ext γ
          simp [Q_T]
        rw [hEqQ]
        exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
      have hConeEq : coneSet T = Φ_T '' Q_T := by
        ext z
        constructor
        · rintro ⟨α, hα_nn, rfl⟩
          refine ⟨fun v => α v.val, fun v => hα_nn v.val v.2, ?_⟩
          change ∑ v ∈ T.attach, α v.val • v.val = ∑ w ∈ T, α w • w
          exact Finset.sum_attach T (fun w => α w • w)
        · rintro ⟨γ, hγ_nn, rfl⟩
          let α : R3 × ℝ → ℝ := fun w => if hw : w ∈ T then γ ⟨w, hw⟩ else 0
          refine ⟨α, ?_, ?_⟩
          · intro w hw
            dsimp only [α]
            simp only [hw, ↓reduceDIte]
            exact hγ_nn ⟨w, hw⟩
          · rw [← Finset.sum_attach T (fun w => α w • w)]
            refine Finset.sum_congr rfl fun v _ => ?_
            dsimp only [α]
            simp only [v.2, ↓reduceDIte]
      rw [hConeEq]
      exact hEmb.isClosedMap Q_T hClosed_QT

    have hClosedCone : ∀ S : Finset (R3 × ℝ), IsClosed (coneSet S) := by
      intro S
      let indepSubs : Finset (Finset (R3 × ℝ)) :=
        S.powerset.filter (fun T => LinearIndependent ℝ (fun v : ↥T => v.val))
      have hUnionEq : coneSet S = ⋃ T ∈ indepSubs, coneSet T := by
        ext z
        simp only [Set.mem_iUnion, indepSubs, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hz
          obtain ⟨T, hTS, hLI_T, hzT⟩ := hCarath S.card S rfl z hz
          exact ⟨T, ⟨hTS, hLI_T⟩, hzT⟩
        · rintro ⟨T, ⟨hTS, _⟩, hzT⟩
          exact hMonoCone hTS hzT
      rw [hUnionEq]
      exact isClosed_biUnion_finset fun T hT =>
        hClosedIndepCone T (Finset.mem_filter.mp hT).2

    have hFarkasCell : ∀ (L : PolyCell3) (w : R3) (d : ℝ),
        (polyCellSet L).Nonempty →
        (∀ y ∈ polyCellSet L, inner ℝ w y ≤ d) →
        ∃ β : R3 × ℝ → ℝ,
          (∀ p ∈ L.toFinset, 0 ≤ β p) ∧
          ∑ p ∈ L.toFinset, β p • p.1 = w ∧
          ∑ p ∈ L.toFinset, β p * p.2 ≤ d := by
      intro L w d ⟨y₀, hy₀⟩ hBound
      let e_slack : R3 × ℝ := ((0 : R3), (1 : ℝ))
      let S : Finset (R3 × ℝ) := insert e_slack L.toFinset
      have hMemCone : (w, d) ∈ coneSet S := by
        by_contra hNotMem
        obtain ⟨f, u, hf_lt, hu_lt⟩ :=
          geometric_hahn_banach_closed_point (hConvexCone S) (hClosedCone S) hNotMem
        have hu_pos : 0 < u := by
          have h0 := hf_lt 0 (hZeroCone S)
          rwa [map_zero] at h0
        have hfwd_pos : 0 < f (w, d) := lt_trans hu_pos hu_lt
        have hf_nonpos : ∀ z ∈ coneSet S, f z ≤ 0 := by
          intro z hz
          by_contra hfz_gt
          have hfz_pos : 0 < f z := not_le.mp hfz_gt
          let r : ℝ := (u + 1) / f z
          have hr_nn : 0 ≤ r := le_of_lt (div_pos (by linarith) hfz_pos)
          have hrz_lt : f (r • z) < u := hf_lt (r • z) (hSmulCone S hr_nn hz)
          have hrz_eq : f (r • z) = u + 1 := by
            rw [map_smul, smul_eq_mul]
            dsimp only [r]
            exact div_mul_cancel₀ (u + 1) (ne_of_gt hfz_pos)
          linarith
        let y_star : R3 := BraidClosure.mkR3 (f (e₀, 0)) (f (e₁, 0)) (f (e₂, 0))
        let lam : ℝ := -f e_slack
        have hf_eq : ∀ (a : R3) (b : ℝ), f (a, b) = inner ℝ a y_star - lam * b := by
          intro a b
          have h_ab : (a, b) =
              (a 0) • (e₀, (0 : ℝ)) + (a 1) • (e₁, (0 : ℝ)) +
                (a 2) • (e₂, (0 : ℝ)) + b • e_slack := by
            apply Prod.ext
            · simpa only [e_slack, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] using
                hR3_decomp a
            · simp [e_slack]
          conv_lhs => rw [h_ab]
          simp only [map_add, map_smul, smul_eq_mul]
          rw [real_inner_comm, hInner_mkR3]
          dsimp only [lam]
          ring
        have hlam_nn : 0 ≤ lam := by
          have hslack : f e_slack ≤ 0 :=
            hf_nonpos e_slack (hGenCone S (Finset.mem_insert_self _ _))
          dsimp only [lam]
          linarith
        have hp_ineq : ∀ p ∈ L, inner ℝ p.1 y_star ≤ lam * p.2 := by
          intro p hp
          have hpS : p ∈ S := Finset.mem_insert_of_mem (List.mem_toFinset.mpr hp)
          have hfp : f (p.1, p.2) ≤ 0 := hf_nonpos p (hGenCone S hpS)
          rw [hf_eq p.1 p.2] at hfp
          linarith
        have hwd_gt : lam * d < inner ℝ w y_star := by
          rw [hf_eq w d] at hfwd_pos
          linarith
        rcases lt_or_eq_of_le hlam_nn with hlam_pos | hlam_zero
        · let y : R3 := lam⁻¹ • y_star
          have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
          have hy_mem : y ∈ polyCellSet L := by
            intro p hp
            dsimp only [y]
            rw [real_inner_smul_right]
            calc lam⁻¹ * inner ℝ p.1 y_star
                ≤ lam⁻¹ * (lam * p.2) :=
                  mul_le_mul_of_nonneg_left (hp_ineq p hp) (le_of_lt hinv_pos)
              _ = p.2 := inv_mul_cancel_left₀ (ne_of_gt hlam_pos) p.2
          have hwy_le : inner ℝ w y ≤ d := hBound y hy_mem
          dsimp only [y] at hwy_le
          rw [real_inner_smul_right] at hwy_le
          have hmul_le : lam * (lam⁻¹ * inner ℝ w y_star) ≤ lam * d :=
            mul_le_mul_of_nonneg_left hwy_le (le_of_lt hlam_pos)
          rw [mul_inv_cancel_left₀ (ne_of_gt hlam_pos)] at hmul_le
          linarith
        · have hlam0 : lam = 0 := hlam_zero.symm
          rw [hlam0, zero_mul] at hwd_gt
          let t : ℝ := max 1 ((d - inner ℝ w y₀ + 1) / inner ℝ w y_star)
          have ht_nn : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
          have hy_ray : y₀ + t • y_star ∈ polyCellSet L := by
            intro p hp
            have hp0 : inner ℝ p.1 y₀ ≤ p.2 := hy₀ p hp
            have hp_star : inner ℝ p.1 y_star ≤ 0 := by
              have h := hp_ineq p hp
              rwa [hlam0, zero_mul] at h
            have hmul_le : t * inner ℝ p.1 y_star ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_nn hp_star
            rw [inner_add_right, real_inner_smul_right]
            linarith
          have hray_le : inner ℝ w (y₀ + t • y_star) ≤ d := hBound _ hy_ray
          rw [inner_add_right, real_inner_smul_right] at hray_le
          have ht_ge : (d - inner ℝ w y₀ + 1) / inner ℝ w y_star ≤ t := le_max_right _ _
          have hmul_ge : d - inner ℝ w y₀ + 1 ≤ t * inner ℝ w y_star :=
            (div_le_iff₀ hwd_gt).mp ht_ge
          linarith
      rcases hMemCone with ⟨α, hα_nn, hα_sum⟩
      have hSum1 : ∑ v ∈ S, α v • v.1 = w := by
        have h := congrArg (LinearMap.fst ℝ R3 ℝ) hα_sum
        simpa only [map_sum, LinearMap.fst_apply, Prod.smul_fst] using h
      have hSum2 : ∑ v ∈ S, α v * v.2 = d := by
        have h := congrArg (LinearMap.snd ℝ R3 ℝ) hα_sum
        simpa only [map_sum, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul] using h
      let β : R3 × ℝ → ℝ := fun p => if p = e_slack then 0 else α p
      have hβ_fst : ∀ p : R3 × ℝ, β p • p.1 = α p • p.1 := by
        intro p
        dsimp only [β]
        split_ifs with hp
        · rw [hp]
          simp [e_slack]
        · rfl
      refine ⟨β, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only [β]
        split_ifs
        · exact le_rfl
        · exact hα_nn p (Finset.mem_insert_of_mem hp)
      · simp_rw [hβ_fst]
        by_cases h01 : e_slack ∈ L.toFinset
        · have hS_eq : S = L.toFinset := Finset.insert_eq_of_mem h01
          rwa [← hS_eq]
        · dsimp only [S] at hSum1
          rw [Finset.sum_insert h01] at hSum1
          simpa only [e_slack, smul_zero, zero_add] using hSum1
      · have hα_slack_nn : 0 ≤ α e_slack := hα_nn e_slack (Finset.mem_insert_self _ _)
        by_cases h01 : e_slack ∈ L.toFinset
        · have hS_eq : S = L.toFinset := Finset.insert_eq_of_mem h01
          have hle_sum : ∑ p ∈ L.toFinset, β p * p.2 ≤ ∑ p ∈ L.toFinset, α p * p.2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            dsimp only [β]
            split_ifs with hp
            · rw [hp]
              dsimp only [e_slack]
              linarith
            · exact le_rfl
          rw [hS_eq] at hSum2
          exact le_trans hle_sum (le_of_eq hSum2)
        · dsimp only [S] at hSum2
          rw [Finset.sum_insert h01] at hSum2
          have hcongr : ∑ p ∈ L.toFinset, β p * p.2 = ∑ p ∈ L.toFinset, α p * p.2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_ne : p ≠ e_slack := fun h => h01 (h ▸ hp)
            dsimp only [β]
            simp only [hp_ne, ↓reduceIte]
          rw [hcongr]
          dsimp only [e_slack] at hSum2
          linarith

    have hCellProps : ∀ H : PolyCell3,
        Continuous (cellDist H) ∧
        (∀ x : R3, 0 ≤ cellDist H x) ∧
        (∀ x : R3, cellDist H x = 0 ↔ x ∈ polyCellSet H) ∧
        (∀ x : R3, ∀ p ∈ H, inner ℝ p.1 x - p.2 ≤ cellDist H x) := by
      intro H
      induction H with
      | nil =>
        refine ⟨continuous_const, fun _ => le_rfl, fun x => ?_, fun _ _ hp => ?_⟩
        · simp [cellDist, polyCellSet]
        · cases hp
      | cons p ps ih =>
        have hCont : Continuous (cellDist (p :: ps)) :=
          ((continuous_const.inner continuous_id).sub continuous_const).max ih.1
        refine ⟨hCont, fun x => le_trans (ih.2.1 x) (le_max_right _ _), fun x => ?_,
          fun x q hq => ?_⟩
        · change max (inner ℝ p.1 x - p.2) (cellDist ps x) = 0 ↔ x ∈ polyCellSet (p :: ps)
          constructor
          · intro h0 q hq
            have hp_le : inner ℝ p.1 x - p.2 ≤ 0 := by
              linarith [le_max_left (inner ℝ p.1 x - p.2) (cellDist ps x)]
            have hps_le : cellDist ps x ≤ 0 := by
              linarith [le_max_right (inner ℝ p.1 x - p.2) (cellDist ps x)]
            have hps_zero : cellDist ps x = 0 := le_antisymm hps_le (ih.2.1 x)
            rcases List.mem_cons.mp hq with rfl | hq_ps
            · linarith
            · exact (ih.2.2.1 x).mp hps_zero q hq_ps
          · intro hx
            have hp_le : inner ℝ p.1 x - p.2 ≤ 0 := by
              linarith [hx p List.mem_cons_self]
            have hps_mem : x ∈ polyCellSet ps :=
              fun q hq => hx q (List.mem_cons_of_mem _ hq)
            rw [(ih.2.2.1 x).mpr hps_mem]
            exact max_eq_right hp_le
        · change inner ℝ q.1 x - q.2 ≤ max (inner ℝ p.1 x - p.2) (cellDist ps x)
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · exact le_max_left _ _
          · exact le_trans (ih.2.2.2 x q hq_ps) (le_max_right _ _)

    have hAffCoord : ∀ (A : R3 →ᵃ[ℝ] R3) (i : Fin 3),
        ∃ (w : R3) (c : ℝ), ∀ y : R3, A y i = inner ℝ w y + c := by
      intro A i
      let w : R3 := BraidClosure.mkR3 (A.linear e₀ i) (A.linear e₁ i) (A.linear e₂ i)
      let c : ℝ := A 0 i
      refine ⟨w, c, fun y => ?_⟩
      have hLin : A.linear y =
          (y 0) • A.linear e₀ + (y 1) • A.linear e₁ + (y 2) • A.linear e₂ := by
        conv_lhs => rw [hR3_decomp y]
        simp only [map_add, map_smul]
      rw [hAff_decomp A y, hLin]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [w, c]
      rw [hInner_mkR3]
      ring

    have hDisjBound : ∀ (H₁ H₂ : PolyCell3) (Δw : R3) (Δc : ℝ),
        IsCompact (polyCellSet H₂) →
        (polyCellSet H₂).Nonempty →
        Disjoint (polyCellSet H₁) (polyCellSet H₂) →
        ∃ M_disj : ℝ, 0 ≤ M_disj ∧
          ∀ y ∈ polyCellSet H₂, inner ℝ Δw y + Δc ≤ M_disj * cellDist H₁ y := by
      intro H₁ H₂ Δw Δc hComp₂ hNe₂ hDisj
      obtain ⟨y_min, hy_min, hMin⟩ :=
        hComp₂.exists_isMinOn hNe₂ (hCellProps H₁).1.continuousOn
      have hMin' : ∀ y ∈ polyCellSet H₂, cellDist H₁ y_min ≤ cellDist H₁ y :=
        isMinOn_iff.mp hMin
      let μ : ℝ := cellDist H₁ y_min
      have hμ_nn : 0 ≤ μ := (hCellProps H₁).2.1 y_min
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have hy₁ : y_min ∈ polyCellSet H₁ := ((hCellProps H₁).2.2.1 y_min).mp h0
        exact Set.disjoint_left.mp hDisj hy₁ hy_min
      have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ_ne)
      have hCont_aff : Continuous (fun y : R3 => inner ℝ Δw y + Δc) :=
        (continuous_const.inner continuous_id).add continuous_const
      obtain ⟨y_max, _, hMax⟩ :=
        hComp₂.exists_isMaxOn hNe₂ hCont_aff.continuousOn
      have hMax' : ∀ y ∈ polyCellSet H₂, inner ℝ Δw y + Δc ≤ inner ℝ Δw y_max + Δc :=
        isMaxOn_iff.mp hMax
      let U : ℝ := max 0 (inner ℝ Δw y_max + Δc)
      have hU_nn : 0 ≤ U := le_max_left _ _
      let M_disj : ℝ := U / μ
      have hM_nn : 0 ≤ M_disj := div_nonneg hU_nn (le_of_lt hμ_pos)
      refine ⟨M_disj, hM_nn, fun y hy => ?_⟩
      calc inner ℝ Δw y + Δc
          ≤ U := le_trans (hMax' y hy) (le_max_right _ _)
        _ = M_disj * μ := by
            dsimp only [M_disj]
            exact (div_mul_cancel₀ U (ne_of_gt hμ_pos)).symm
        _ ≤ M_disj * cellDist H₁ y :=
            mul_le_mul_of_nonneg_left (hMin' y hy) hM_nn

    intro K F hComp_K hNe_K hPA_F
    obtain ⟨_, cells_b, hPart_K, hAff_K⟩ := hPA_F
    have hCells_ne : cells_b ≠ [] := by
      intro hNil
      rcases hNe_K with ⟨x₀, hx₀⟩
      rw [hPart_K.2.2, hNil] at hx₀
      rcases hx₀ with ⟨H, hH, _⟩
      cases hH

    have hSub_K : ∀ H ∈ cells_b, polyCellSet H ⊆ K := by
      intro H hH x hx
      rw [hPart_K.2.2]
      exact ⟨H, hH, hx⟩
    have hComp_cell : ∀ H ∈ cells_b, IsCompact (polyCellSet H) :=
      fun H hH => hComp_K.of_isClosed_subset (hCellClosed H) (hSub_K H hH)
    have hNe_cell : ∀ H ∈ cells_b, (polyCellSet H).Nonempty :=
      fun H hH => (hPart_K.1 H hH).mono interior_subset

    let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if hH : H ∈ cells_b then Classical.choose (hAff_K H hH) else AffineMap.id ℝ R3
    let w : Fin 3 → PolyCell3 → R3 := fun i H =>
      Classical.choose (hAffCoord (A_of H) i)
    let c : Fin 3 → PolyCell3 → ℝ := fun i H =>
      Classical.choose (Classical.choose_spec (hAffCoord (A_of H) i))

    have hF_cell : ∀ (i : Fin 3) (H : PolyCell3), H ∈ cells_b →
        ∀ y ∈ polyCellSet H, F y i = inner ℝ (w i H) y + c i H := by
      intro i H hH y hy
      have hEqF : Set.EqOn F (A_of H) (polyCellSet H) := by
        dsimp only [A_of]
        simp only [hH, ↓reduceDIte]
        exact Classical.choose_spec (hAff_K H hH)
      have hCoord := Classical.choose_spec (Classical.choose_spec (hAffCoord (A_of H) i)) y
      rw [hEqF hy]
      exact hCoord

    have hPair : ∀ (i : Fin 3) (H₁ : PolyCell3), H₁ ∈ cells_b →
        ∀ (H₂ : PolyCell3), H₂ ∈ cells_b →
        ∃ M_loc : ℝ, 0 ≤ M_loc ∧
          ∀ y ∈ polyCellSet H₂,
            inner ℝ (w i H₂) y + c i H₂ ≤
              inner ℝ (w i H₁) y + c i H₁ + M_loc * cellDist H₁ y := by
      intro i H₁ hH₁ H₂ hH₂
      by_cases hInter : (polyCellSet H₁ ∩ polyCellSet H₂).Nonempty
      · have hNe_app : (polyCellSet (H₁ ++ H₂)).Nonempty := by
          rwa [hCellAppend H₁ H₂]
        have hBound_app : ∀ y ∈ polyCellSet (H₁ ++ H₂),
            inner ℝ (w i H₂ - w i H₁) y ≤ c i H₁ - c i H₂ := by
          intro y hy
          rw [hCellAppend H₁ H₂] at hy
          have h1 := hF_cell i H₁ hH₁ y hy.1
          have h2 := hF_cell i H₂ hH₂ y hy.2
          rw [inner_sub_left]
          linarith
        obtain ⟨β, hβ_nn, hβ_w, hβ_d⟩ :=
          hFarkasCell (H₁ ++ H₂) (w i H₂ - w i H₁) (c i H₁ - c i H₂) hNe_app hBound_app
        let M_loc : ℝ := ∑ p ∈ (H₁ ++ H₂).toFinset, β p
        have hM_nn : 0 ≤ M_loc := Finset.sum_nonneg hβ_nn
        refine ⟨M_loc, hM_nn, fun y hy₂ => ?_⟩
        have hTerm_le : ∀ p ∈ (H₁ ++ H₂).toFinset,
            β p * inner ℝ p.1 y - β p * p.2 ≤ β p * cellDist H₁ y := by
          intro p hp
          have hp_le : inner ℝ p.1 y - p.2 ≤ cellDist H₁ y := by
            rcases List.mem_append.mp (List.mem_toFinset.mp hp) with hp₁ | hp₂
            · exact (hCellProps H₁).2.2.2 y p hp₁
            · have hy_p : inner ℝ p.1 y ≤ p.2 := hy₂ p hp₂
              have hd_nn : 0 ≤ cellDist H₁ y := (hCellProps H₁).2.1 y
              linarith
          have hmul := mul_le_mul_of_nonneg_left hp_le (hβ_nn p hp)
          linarith
        have hSum_le := Finset.sum_le_sum hTerm_le
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hSum_le
        have hInner_sum : ∑ p ∈ (H₁ ++ H₂).toFinset, β p * inner ℝ p.1 y =
            inner ℝ (w i H₂) y - inner ℝ (w i H₁) y := by
          have hsmul : ∑ p ∈ (H₁ ++ H₂).toFinset, β p * inner ℝ p.1 y =
              ∑ p ∈ (H₁ ++ H₂).toFinset, inner ℝ (β p • p.1) y := by
            refine Finset.sum_congr rfl fun p _ => ?_
            exact (real_inner_smul_left p.1 y (β p)).symm
          rw [hsmul, ← sum_inner, hβ_w, inner_sub_left]
        rw [hInner_sum] at hSum_le
        dsimp only [M_loc]
        linarith
      · have hDisj : Disjoint (polyCellSet H₁) (polyCellSet H₂) :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hInter)
        obtain ⟨M_loc, hM_nn, hM_bd⟩ :=
          hDisjBound H₁ H₂ (w i H₂ - w i H₁) (c i H₂ - c i H₁)
            (hComp_cell H₂ hH₂) (hNe_cell H₂ hH₂) hDisj
        refine ⟨M_loc, hM_nn, fun y hy₂ => ?_⟩
        have h := hM_bd y hy₂
        rw [inner_sub_left] at h
        linarith

    let M_fn : Fin 3 → PolyCell3 → PolyCell3 → ℝ := fun i H₁ H₂ =>
      if h : H₁ ∈ cells_b ∧ H₂ ∈ cells_b then
        Classical.choose (hPair i H₁ h.1 H₂ h.2)
      else 0

    let triples : List (Fin 3 × PolyCell3 × PolyCell3) :=
      ([0, 1, 2] : List (Fin 3)).flatMap (fun i =>
        cells_b.flatMap (fun H₁ =>
          cells_b.map (fun H₂ => (i, H₁, H₂))))
    let M : ℝ := triples.foldr (fun t acc => max (M_fn t.1 t.2.1 t.2.2) acc) 0
    obtain ⟨hM_nn, hM_ub⟩ :=
      hFoldMax (fun t : Fin 3 × PolyCell3 × PolyCell3 => M_fn t.1 t.2.1 t.2.2) triples

    have hM_le : ∀ (i : Fin 3) (H₁ : PolyCell3), H₁ ∈ cells_b →
        ∀ (H₂ : PolyCell3), H₂ ∈ cells_b → M_fn i H₁ H₂ ≤ M := by
      intro i H₁ hH₁ H₂ hH₂
      have hi_mem : i ∈ ([0, 1, 2] : List (Fin 3)) := by
        fin_cases i <;> simp
      have ht_mem : (i, H₁, H₂) ∈ triples := by
        dsimp only [triples]
        rw [List.mem_flatMap]
        refine ⟨i, hi_mem, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨H₁, hH₁, ?_⟩
        exact List.mem_map.mpr ⟨H₂, hH₂, rfl⟩
      exact hM_ub (i, H₁, H₂) ht_mem

    refine ⟨cells_b, M, w, c, hCells_ne, hM_nn, hPart_K.2.2, ?_⟩
    intro i y hyK
    have hy_ex : ∃ H₀ ∈ cells_b, y ∈ polyCellSet H₀ := by
      rwa [hPart_K.2.2] at hyK
    rcases hy_ex with ⟨H₀, hH₀, hy_H₀⟩
    refine ⟨?_, H₀, hH₀, ((hCellProps H₀).2.2.1 y).mpr hy_H₀, hF_cell i H₀ hH₀ y hy_H₀⟩
    intro H hH
    have hSpec := Classical.choose_spec (hPair i H hH H₀ hH₀)
    have hMfn_eq : M_fn i H H₀ = Classical.choose (hPair i H hH H₀ hH₀) := by
      dsimp only [M_fn]
      simp only [hH, hH₀, and_self, ↓reduceDIte]
    have h1 : inner ℝ (w i H₀) y + c i H₀ ≤
        inner ℝ (w i H) y + c i H + M_fn i H H₀ * cellDist H y := by
      rw [hMfn_eq]
      exact hSpec.2 y hy_H₀
    have h2 : M_fn i H H₀ * cellDist H y ≤ M * cellDist H y :=
      mul_le_mul_of_nonneg_right (hM_le i H hH H₀ hH₀) ((hCellProps H).2.1 y)
    rw [hF_cell i H₀ hH₀ y hy_H₀]
    linarith


theorem pa_oriented_open_map_and_chamber_toolkit : PAOrientedToolkitProp :=
by
  classical
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_inner : ∀ u : R3, Continuous (fun x : R3 => inner ℝ u x) := by
    intro u
    have hEq : (fun x : R3 => inner ℝ u x) =
        fun x : R3 => x 0 * u 0 + x 1 * u 1 + x 2 * u 2 := by
      ext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp
    rw [hEq]
    exact ((((hCont_coord 0).mul continuous_const).add
      ((hCont_coord 1).mul continuous_const)).add
      ((hCont_coord 2).mul continuous_const))
  have hAffShift : ∀ (A : R3 →ᵃ[ℝ] R3) (p d : R3), A (p + d) = A.linear d + A p := by
    intro A p d
    simpa [vadd_eq_add, add_comm] using A.map_vadd p d
  have hPerturbBall : ∀ (z u : R3) {r : ℝ}, 0 < r →
      let s : ℝ := r / (2 * (‖u‖ + 1))
      0 < s ∧ z + s • u ∈ Metric.ball z r ∧ z - s • u ∈ Metric.ball z r := by
    intro z u r hr
    dsimp only
    let s : ℝ := r / (2 * (‖u‖ + 1))
    have hden : 0 < 2 * (‖u‖ + 1) := by linarith [norm_nonneg u]
    have hs : 0 < s := div_pos hr hden
    have hnorm_lt : ‖s • u‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
      have hle : s * ‖u‖ ≤ s * (‖u‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs)
      have heq : s * (‖u‖ + 1) = r / 2 := by
        dsimp only [s]
        field_simp [ne_of_gt hden]
      linarith
    refine ⟨hs, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hnorm_lt
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hnorm_lt
  have hInnerSelfPos : ∀ {u : R3}, u ≠ 0 → 0 < inner ℝ u u := by
    intro u hu
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hu) 2
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p : R3 × ℝ, ⋂ (_ : p ∈ H), {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (hCont_inner p.1) continuous_const
  have hClosedCellList : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ Q ∈ L, x ∈ polyCellSet Q} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ Q ∈ ([] : List PolyCell3), x ∈ polyCellSet Q} = ∅ := by
        ext x; simp
      rw [hEq]
      exact isClosed_empty
    | cons Q rest ih =>
      have hEq : {x : R3 | ∃ Q' ∈ Q :: rest, x ∈ polyCellSet Q'} =
          polyCellSet Q ∪ {x : R3 | ∃ Q' ∈ rest, x ∈ polyCellSet Q'} := by
        ext x
        simp only [List.mem_cons, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨Q', rfl | hmem, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨Q', hmem, hx⟩
        · rintro (hx | ⟨Q', hmem, hx⟩)
          · exact ⟨Q, Or.inl rfl, hx⟩
          · exact ⟨Q', Or.inr hmem, hx⟩
      rw [hEq]
      exact (hClosedCell Q).union ih
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : inner ℝ p.1 x ≤ p.2 := hx p hp
    have h2 : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hRegCell : ∀ H : PolyCell3, (interior (polyCellSet H)).Nonempty →
      closure (interior (polyCellSet H)) = polyCellSet H := by
    intro H hne
    rw [(hConvCell H).closure_interior_eq_closure_of_nonempty_interior hne,
      (hClosedCell H).closure_eq]
  let DisjInt : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
  have hPairwiseIff : ∀ L : List PolyCell3,
      (∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j]))) ↔
      L.Pairwise DisjInt := by
    intro L
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hi hj hij
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => Nat.ne_of_lt hij (Fin.mk.inj heq))
    · intro h i j hij
      have hne_val : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · exact h i.val j.val i.isLt j.isLt hlt
      · exact (h j.val i.val j.isLt i.isLt hgt).symm
  let splitCellOne : PolyCell3 → R3 × ℝ → List PolyCell3 := fun H p =>
    if p.1 = 0 then [H]
    else
      ([(p.1, p.2) :: H, (-p.1, -p.2) :: H]).filter
        (fun Q => decide (interior (polyCellSet Q)).Nonempty)
  have hSplitCellOne : ∀ (H : PolyCell3) (p : R3 × ℝ),
      (interior (polyCellSet H)).Nonempty →
      (∀ Q ∈ splitCellOne H p,
        (interior (polyCellSet Q)).Nonempty ∧ polyCellSet Q ⊆ polyCellSet H) ∧
      (p.1 ≠ 0 → ∀ Q ∈ splitCellOne H p,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) ∧
      (splitCellOne H p).Pairwise DisjInt ∧
      polyCellSet H = {x : R3 | ∃ Q ∈ splitCellOne H p, x ∈ polyCellSet Q} := by
    intro H p hneH
    by_cases hp0 : p.1 = 0
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro Q hQ
        dsimp only [splitCellOne] at hQ
        simp only [hp0, ↓reduceIte, List.mem_singleton] at hQ
        subst hQ
        exact ⟨hneH, Set.Subset.rfl⟩
      · intro hp_ne
        exact absurd hp0 hp_ne
      · dsimp only [splitCellOne]
        simp [hp0]
      · ext x
        dsimp only [splitCellOne]
        simp [hp0]
    · have hSub_lo : polyCellSet ((p.1, p.2) :: H) ⊆ polyCellSet H :=
        fun x hx q hq => hx q (List.mem_cons_of_mem _ hq)
      have hSub_hi : polyCellSet ((-p.1, -p.2) :: H) ⊆ polyCellSet H :=
        fun x hx q hq => hx q (List.mem_cons_of_mem _ hq)
      have hMemSub : ∀ Q ∈ splitCellOne H p,
          (interior (polyCellSet Q)).Nonempty ∧ polyCellSet Q ⊆ polyCellSet H := by
        intro Q hQ
        dsimp only [splitCellOne] at hQ
        simp only [hp0, ↓reduceIte, List.mem_filter, decide_eq_true_eq] at hQ
        rcases hQ with ⟨hQ_two, hQ_ne⟩
        refine ⟨hQ_ne, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ_two
        rcases hQ_two with rfl | rfl
        · exact hSub_lo
        · exact hSub_hi
      refine ⟨hMemSub, ?_, ?_, ?_⟩
      · intro _ Q hQ
        dsimp only [splitCellOne] at hQ
        simp only [hp0, ↓reduceIte, List.mem_filter] at hQ
        have hQ_two := hQ.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ_two
        rcases hQ_two with rfl | rfl
        · exact Or.inl fun x hx => hx (p.1, p.2) List.mem_cons_self
        · refine Or.inr fun x hx => ?_
          have hneg : inner ℝ (-p.1) x ≤ -p.2 := hx (-p.1, -p.2) List.mem_cons_self
          rw [inner_neg_left] at hneg
          linarith
      · dsimp only [splitCellOne]
        simp only [hp0, ↓reduceIte]
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro Q hQ
        simp only [List.mem_singleton] at hQ
        subst hQ
        dsimp only [DisjInt]
        rw [Set.disjoint_left]
        intro x hx_lo hx_hi
        have hle : inner ℝ p.1 x ≤ p.2 := (interior_subset hx_lo) (p.1, p.2) List.mem_cons_self
        have hge_neg : inner ℝ (-p.1) x ≤ -p.2 :=
          (interior_subset hx_hi) (-p.1, -p.2) List.mem_cons_self
        rw [inner_neg_left] at hge_neg
        obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_lo
        obtain ⟨hs, hx_plus, _⟩ := hPerturbBall x p.1 hr
        have hx_plus_cell : x + (r / (2 * (‖p.1‖ + 1))) • p.1 ∈ polyCellSet ((p.1, p.2) :: H) :=
          interior_subset (hBall hx_plus)
        have hle' : inner ℝ p.1 (x + (r / (2 * (‖p.1‖ + 1))) • p.1) ≤ p.2 :=
          hx_plus_cell (p.1, p.2) List.mem_cons_self
        rw [inner_add_right, inner_smul_right] at hle'
        have hpos_step : 0 < (r / (2 * (‖p.1‖ + 1))) * inner ℝ p.1 p.1 :=
          mul_pos hs (hInnerSelfPos hp0)
        linarith
      · refine Set.Subset.antisymm ?_ ?_
        · let U_cov : Set R3 := {x : R3 | ∃ Q ∈ splitCellOne H p, x ∈ polyCellSet Q}
          have hClosed_cov : IsClosed U_cov := hClosedCellList (splitCellOne H p)
          rw [← hRegCell H hneH]
          refine closure_minimal ?_ hClosed_cov
          intro z hz
          have hInt_lo : ∀ w ∈ interior (polyCellSet H), inner ℝ p.1 w < p.2 →
              w ∈ interior (polyCellSet ((p.1, p.2) :: H)) := by
            intro w hw hlt
            refine mem_interior.mpr ⟨interior (polyCellSet H) ∩ {y : R3 | inner ℝ p.1 y < p.2},
              ?_, isOpen_interior.inter (isOpen_lt (hCont_inner p.1) continuous_const), ⟨hw, hlt⟩⟩
            intro y ⟨hyH, hy_lt⟩ q hq
            rcases List.mem_cons.mp hq with rfl | hqH
            · exact le_of_lt hy_lt
            · exact (interior_subset hyH) q hqH
          have hInt_hi : ∀ w ∈ interior (polyCellSet H), p.2 < inner ℝ p.1 w →
              w ∈ interior (polyCellSet ((-p.1, -p.2) :: H)) := by
            intro w hw hgt
            refine mem_interior.mpr ⟨interior (polyCellSet H) ∩ {y : R3 | p.2 < inner ℝ p.1 y},
              ?_, isOpen_interior.inter (isOpen_lt continuous_const (hCont_inner p.1)), ⟨hw, hgt⟩⟩
            intro y ⟨hyH, hy_gt⟩ q hq
            change p.2 < inner ℝ p.1 y at hy_gt
            rcases List.mem_cons.mp hq with rfl | hqH
            · dsimp only
              rw [inner_neg_left]
              linarith
            · exact (interior_subset hyH) q hqH
          rcases lt_trichotomy (inner ℝ p.1 z) p.2 with hlt | heq | hgt
          · have hz_int : z ∈ interior (polyCellSet ((p.1, p.2) :: H)) := hInt_lo z hz hlt
            refine ⟨(p.1, p.2) :: H, ?_, interior_subset hz_int⟩
            dsimp only [splitCellOne]
            simp only [hp0, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
            exact ⟨List.mem_cons_self, ⟨z, hz_int⟩⟩
          · obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
            obtain ⟨hs, _, hz_minus⟩ := hPerturbBall z p.1 hr
            let z' : R3 := z - (r / (2 * (‖p.1‖ + 1))) • p.1
            have hz'_H : z' ∈ interior (polyCellSet H) := hBall hz_minus
            have hz'_lt : inner ℝ p.1 z' < p.2 := by
              dsimp only [z']
              rw [inner_sub_right, inner_smul_right, heq]
              have hpos_step : 0 < (r / (2 * (‖p.1‖ + 1))) * inner ℝ p.1 p.1 :=
                mul_pos hs (hInnerSelfPos hp0)
              linarith
            have hz'_int : z' ∈ interior (polyCellSet ((p.1, p.2) :: H)) := hInt_lo z' hz'_H hz'_lt
            refine ⟨(p.1, p.2) :: H, ?_, ?_⟩
            · dsimp only [splitCellOne]
              simp only [hp0, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
              exact ⟨List.mem_cons_self, ⟨z', hz'_int⟩⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hqH
              · exact le_of_eq heq
              · exact (interior_subset hz) q hqH
          · have hz_int : z ∈ interior (polyCellSet ((-p.1, -p.2) :: H)) := hInt_hi z hz hgt
            refine ⟨(-p.1, -p.2) :: H, ?_, interior_subset hz_int⟩
            dsimp only [splitCellOne]
            simp only [hp0, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
            exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, ⟨z, hz_int⟩⟩
        · rintro x ⟨Q, hQ, hx⟩
          exact (hMemSub Q hQ).2 hx
  let refineOne : List PolyCell3 → R3 × ℝ → List PolyCell3 :=
    fun L p => L.flatMap (fun H => splitCellOne H p)
  have hRefineOne : ∀ {S : Set R3} {L : List PolyCell3} (p : R3 × ℝ),
      IsPolyCellPartition S L →
      IsPolyCellPartition S (refineOne L p) ∧
      (∀ Q ∈ refineOne L p, ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (p.1 ≠ 0 → ∀ Q ∈ refineOne L p,
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) := by
    intro S L p hPart
    have hPairL : L.Pairwise DisjInt := (hPairwiseIff L).mp hPart.2.1
    have hPairRef : ∀ M : List PolyCell3,
        (∀ H ∈ M, (interior (polyCellSet H)).Nonempty) →
        M.Pairwise DisjInt →
        (refineOne M p).Pairwise DisjInt := by
      intro M hNeM hPM
      induction M with
      | nil => simp [refineOne]
      | cons H rest ih =>
        rcases List.pairwise_cons.mp hPM with ⟨hHead, hTail⟩
        have hNeH : (interior (polyCellSet H)).Nonempty := hNeM H List.mem_cons_self
        have hNeRest : ∀ H' ∈ rest, (interior (polyCellSet H')).Nonempty :=
          fun H' hH' => hNeM H' (List.mem_cons_of_mem _ hH')
        change (splitCellOne H p ++ refineOne rest p).Pairwise DisjInt
        rw [List.pairwise_append]
        refine ⟨(hSplitCellOne H p hNeH).2.2.1, ih hNeRest hTail, ?_⟩
        intro Q₁ hQ₁ Q₂ hQ₂
        rcases List.mem_flatMap.mp hQ₂ with ⟨H₂, hH₂, hQ₂_mem⟩
        have hSub₁ : polyCellSet Q₁ ⊆ polyCellSet H :=
          ((hSplitCellOne H p hNeH).1 Q₁ hQ₁).2
        have hSub₂ : polyCellSet Q₂ ⊆ polyCellSet H₂ :=
          ((hSplitCellOne H₂ p (hNeRest H₂ hH₂)).1 Q₂ hQ₂_mem).2
        exact (hHead H₂ hH₂).mono (interior_mono hSub₁) (interior_mono hSub₂)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQ_mem⟩
      exact ((hSplitCellOne H p (hPart.1 H hH)).1 Q hQ_mem).1
    · rw [hPairwiseIff]
      exact hPairRef L hPart.1 hPairL
    · rw [hPart.2.2]
      ext x
      simp only [Set.mem_setOf_eq, refineOne, List.mem_flatMap]
      constructor
      · rintro ⟨H, hH, hx⟩
        rw [(hSplitCellOne H p (hPart.1 H hH)).2.2.2] at hx
        rcases hx with ⟨Q, hQ, hxQ⟩
        exact ⟨Q, ⟨H, hH, hQ⟩, hxQ⟩
      · rintro ⟨Q, ⟨H, hH, hQ⟩, hxQ⟩
        exact ⟨H, hH, ((hSplitCellOne H p (hPart.1 H hH)).1 Q hQ).2 hxQ⟩
    · intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQ_mem⟩
      exact ⟨H, hH, ((hSplitCellOne H p (hPart.1 H hH)).1 Q hQ_mem).2⟩
    · intro hp_ne Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQ_mem⟩
      exact (hSplitCellOne H p (hPart.1 H hH)).2.1 hp_ne Q hQ_mem
  let refinePlanes : List PolyCell3 → List (R3 × ℝ) → List PolyCell3 :=
    fun L planes => planes.foldl refineOne L
  have hRefinePlanes : ∀ (planes : List (R3 × ℝ)) {S : Set R3} (L : List PolyCell3),
      IsPolyCellPartition S L →
      IsPolyCellPartition S (refinePlanes L planes) ∧
      (∀ Q ∈ refinePlanes L planes, ∃ H ∈ L, polyCellSet Q ⊆ polyCellSet H) ∧
      (∀ Q ∈ refinePlanes L planes, ∀ p ∈ planes, p.1 ≠ 0 →
        (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
        (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) := by
    intro planes
    induction planes with
    | nil =>
      intro S L hPart
      exact ⟨hPart, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, fun _ _ p hp => absurd hp List.not_mem_nil⟩
    | cons p ps ih =>
      intro S L hPart
      obtain ⟨hPart₁, hSub₁, hSign₁⟩ := hRefineOne p hPart
      obtain ⟨hPart₂, hSub₂, hSign₂⟩ := ih (refineOne L p) hPart₁
      refine ⟨hPart₂, ?_, ?_⟩
      · intro Q hQ
        obtain ⟨Q₁, hQ₁, hSubQ⟩ := hSub₂ Q hQ
        obtain ⟨H, hH, hSubH⟩ := hSub₁ Q₁ hQ₁
        exact ⟨H, hH, Set.Subset.trans hSubQ hSubH⟩
      · intro Q hQ q hq hq_ne
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · obtain ⟨Q₁, hQ₁, hSubQ⟩ := hSub₂ Q hQ
          rcases hSign₁ hq_ne Q₁ hQ₁ with hle | hge
          · exact Or.inl fun x hx => hle x (hSubQ hx)
          · exact Or.inr fun x hx => hge x (hSubQ hx)
        · exact hSign₂ Q hQ q hq_ps hq_ne
  have hSinglePart : ∀ H : PolyCell3, (interior (polyCellSet H)).Nonempty →
      IsPolyCellPartition (polyCellSet H) [H] := by
    intro H hne
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rw [List.mem_singleton] at hQ
      rwa [hQ]
    · rw [hPairwiseIff]
      exact List.pairwise_singleton _ _
    · ext x
      simp
  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisj
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx; rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx; rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · rw [hPairwiseIff, List.pairwise_append]
      exact ⟨(hPairwiseIff L₁).mp hP₁.2.1, (hPairwiseIff L₂).mp hP₂.2.1,
        fun H₁ hH₁ H₂ hH₂ => hDisj.mono (interior_mono (hSub₁ H₁ hH₁))
          (interior_mono (hSub₂ H₂ hH₂))⟩
    · ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, h1 | h2, hx⟩
        · exact Or.inl ⟨H, h1, hx⟩
        · exact Or.inr ⟨H, h2, hx⟩
  let e_unit0 : R3 := BraidClosure.mkR3 1 0 0
  have he_unit0_sq : ‖e_unit0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [e_unit0, BraidClosure.mkR3]
  have he_unit0_norm : ‖e_unit0‖ = 1 := by nlinarith [norm_nonneg e_unit0]
  have he_unit0_ne : e_unit0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he_unit0_norm; norm_num at he_unit0_norm
  have hOpenAvoid : ∀ (ps : List (R3 × ℝ)) {U : Set R3},
      IsOpen U → IsOpen {w : R3 | w ∈ U ∧ ∀ p ∈ ps, inner ℝ p.1 w ≠ p.2} := by
    intro ps
    induction ps with
    | nil =>
      intro U hOpenU
      have hEq : {w : R3 | w ∈ U ∧ ∀ p ∈ ([] : List (R3 × ℝ)), inner ℝ p.1 w ≠ p.2} = U := by
        ext w; simp
      rwa [hEq]
    | cons p rest ih =>
      intro U hOpenU
      have hEq : {w : R3 | w ∈ U ∧ ∀ q ∈ p :: rest, inner ℝ q.1 w ≠ q.2} =
          {w : R3 | w ∈ U ∧ ∀ q ∈ rest, inner ℝ q.1 w ≠ q.2} ∩
            {w : R3 | inner ℝ p.1 w = p.2}ᶜ := by
        ext w
        simp only [List.mem_cons, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨hwU, hAll⟩
          exact ⟨⟨hwU, fun q hq => hAll q (Or.inr hq)⟩, hAll p (Or.inl rfl)⟩
        · rintro ⟨⟨hwU, hRest⟩, hp⟩
          refine ⟨hwU, fun q hq => ?_⟩
          rcases hq with rfl | hq
          · exact hp
          · exact hRest q hq
      rw [hEq]
      exact (ih hOpenU).inter (isClosed_eq (hCont_inner p.1) continuous_const).isOpen_compl
  have hAvoidPlanes : ∀ (ps : List (R3 × ℝ)) {U : Set R3},
      (∀ p ∈ ps, p.1 ≠ 0) → IsOpen U → U.Nonempty →
      ∃ w ∈ U, ∀ p ∈ ps, inner ℝ p.1 w ≠ p.2 := by
    intro ps
    induction ps with
    | nil =>
      intro U _ _ ⟨z, hz⟩
      exact ⟨z, hz, fun _ hp => absurd hp List.not_mem_nil⟩
    | cons p rest ih =>
      intro U hNz hOpenU hNeU
      have hp_nz : p.1 ≠ 0 := hNz p List.mem_cons_self
      have hRest_nz : ∀ q ∈ rest, q.1 ≠ 0 := fun q hq => hNz q (List.mem_cons_of_mem _ hq)
      obtain ⟨z, hzU, hzRest⟩ := ih hRest_nz hOpenU hNeU
      by_cases hpz : inner ℝ p.1 z = p.2
      · let U' : Set R3 := {w : R3 | w ∈ U ∧ ∀ q ∈ rest, inner ℝ q.1 w ≠ q.2}
        have hOpenU' : IsOpen U' := hOpenAvoid rest hOpenU
        obtain ⟨r, hr, hBallU'⟩ := Metric.isOpen_iff.mp hOpenU' z ⟨hzU, hzRest⟩
        obtain ⟨hs, hz_plus, _⟩ := hPerturbBall z p.1 hr
        let z' : R3 := z + (r / (2 * (‖p.1‖ + 1))) • p.1
        have hz'U' : z' ∈ U' := hBallU' hz_plus
        refine ⟨z', hz'U'.1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq_rest
        · rw [hqp]
          dsimp only [z']
          rw [inner_add_right, inner_smul_right, hpz]
          have hpos : 0 < (r / (2 * (‖p.1‖ + 1))) * inner ℝ p.1 p.1 :=
            mul_pos hs (hInnerSelfPos hp_nz)
          linarith
        · exact hz'U'.2 q hq_rest
      · exact ⟨z, hzU, fun q hq => by
          rcases List.mem_cons.mp hq with hqp | hq_rest
          · rwa [hqp]
          · exact hzRest q hq_rest⟩
  have hExistsCodim2FreeEndpoint : ∀ (ps : List (R3 × ℝ)) (p₀ : R3) {U₁ : Set R3},
      (∀ p ∈ ps, p.1 ≠ 0) →
      (∀ p ∈ ps, inner ℝ p.1 p₀ ≠ p.2) →
      IsOpen U₁ → U₁.Nonempty →
      ∃ p₁ ∈ U₁, (∀ p ∈ ps, inner ℝ p.1 p₁ ≠ p.2) ∧
        ∀ (t : ℝ), ∀ p ∈ ps, ∀ q ∈ ps,
          inner ℝ p.1 ((1 - t) • p₀ + t • p₁) = p.2 →
          inner ℝ q.1 ((1 - t) • p₀ + t • p₁) = q.2 →
          ∀ w : R3, (inner ℝ q.1 w = q.2 ↔ inner ℝ p.1 w = p.2) := by
    intro ps p₀ U₁ hPsNz hp₀_avoid hOpenU₁ hNeU₁
    let α_pl : R3 × ℝ → ℝ := fun p => inner ℝ p.1 p₀ - p.2
    have hα_ne : ∀ p ∈ ps, α_pl p ≠ 0 :=
      fun p hp => sub_ne_zero.mpr (hp₀_avoid p hp)
    let pairRaw : List (R3 × ℝ) :=
      ps.flatMap (fun p => ps.map (fun q =>
        let m : R3 := α_pl q • p.1 - α_pl p • q.1
        (m, inner ℝ m p₀)))
    let bad₁ : List (R3 × ℝ) := ps ++ pairRaw.filter (fun r => decide (r.1 ≠ 0))
    have hBad₁Nz : ∀ r ∈ bad₁, r.1 ≠ 0 := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hPsNz r h1
      · exact of_decide_eq_true (List.mem_filter.mp h2).2
    obtain ⟨p₁, hp₁U₁, hp₁_avoid⟩ := hAvoidPlanes bad₁ hBad₁Nz hOpenU₁ hNeU₁
    refine ⟨p₁, hp₁U₁, fun p hp => hp₁_avoid p (List.mem_append_left _ hp), ?_⟩
    intro t p hp q hq hp_eq hq_eq w
    have hshift : (1 - t) • p₀ + t • p₁ = p₀ + t • (p₁ - p₀) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0] at hp_eq
      simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_eq
      exact hp₀_avoid p hp hp_eq
    have hp_lin : t * inner ℝ p.1 (p₁ - p₀) = -α_pl p := by
      rw [hshift, inner_add_right, inner_smul_right] at hp_eq
      dsimp only [α_pl]
      linarith
    have hq_lin : t * inner ℝ q.1 (p₁ - p₀) = -α_pl q := by
      rw [hshift, inner_add_right, inner_smul_right] at hq_eq
      dsimp only [α_pl]
      linarith
    let m : R3 := α_pl q • p.1 - α_pl p • q.1
    have hm_zero : m = 0 := by
      by_contra hm_ne
      have hm_bad : (m, inner ℝ m p₀) ∈ bad₁ := by
        apply List.mem_append_right
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hm_ne⟩
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
      have hm_orth : t * inner ℝ m (p₁ - p₀) = 0 := by
        dsimp only [m]
        rw [inner_sub_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real]
        calc t * (α_pl q * inner ℝ p.1 (p₁ - p₀) - α_pl p * inner ℝ q.1 (p₁ - p₀))
            = α_pl q * (t * inner ℝ p.1 (p₁ - p₀)) - α_pl p * (t * inner ℝ q.1 (p₁ - p₀)) := by
              ring
          _ = α_pl q * (-α_pl p) - α_pl p * (-α_pl q) := by rw [hp_lin, hq_lin]
          _ = 0 := by ring
      have hm_diff : inner ℝ m (p₁ - p₀) = 0 :=
        (mul_eq_zero.mp hm_orth).resolve_left ht_ne
      rw [inner_sub_right] at hm_diff
      exact hp₁_avoid (m, inner ℝ m p₀) hm_bad (sub_eq_zero.mp hm_diff)
    have hsmul_eq : α_pl q • p.1 = α_pl p • q.1 := sub_eq_zero.mp hm_zero
    let c_pq : ℝ := α_pl p / α_pl q
    have hc_ne : c_pq ≠ 0 := div_ne_zero (hα_ne p hp) (hα_ne q hq)
    have hp1_eq : p.1 = c_pq • q.1 := by
      calc p.1 = (α_pl q)⁻¹ • (α_pl q • p.1) := (inv_smul_smul₀ (hα_ne q hq) _).symm
        _ = (α_pl q)⁻¹ • (α_pl p • q.1) := by rw [hsmul_eq]
        _ = c_pq • q.1 := by dsimp only [c_pq]; rw [smul_smul, div_eq_inv_mul]
    have hp2_eq : p.2 = c_pq * q.2 := by
      calc p.2 = inner ℝ p.1 ((1 - t) • p₀ + t • p₁) := hp_eq.symm
        _ = inner ℝ (c_pq • q.1) ((1 - t) • p₀ + t • p₁) := by rw [hp1_eq]
        _ = c_pq * inner ℝ q.1 ((1 - t) • p₀ + t • p₁) := by rw [inner_smul_left]; simp
        _ = c_pq * q.2 := by rw [hq_eq]
    rw [hp1_eq, hp2_eq, inner_smul_left]
    simp only [RCLike.conj_to_real]
    exact (mul_right_inj' hc_ne).symm
  have hAffUnique : ∀ {F : R3 → R3} {W : Set R3} {A₁ A₂ : R3 →ᵃ[ℝ] R3},
      IsOpen W → W.Nonempty → Set.EqOn F A₁ W → Set.EqOn F A₂ W → A₁.linear = A₂.linear := by
    intro F W A₁ A₂ hOpenW ⟨z, hzW⟩ hEq₁ hEq₂
    obtain ⟨ρ, hρ, hBallW⟩ := Metric.isOpen_iff.mp hOpenW z hzW
    have hAz : A₁ z = A₂ z := (hEq₁ hzW).symm.trans (hEq₂ hzW)
    ext v : 1
    obtain ⟨hs, hz_plus, _⟩ := hPerturbBall z v hρ
    have hwW : z + (ρ / (2 * (‖v‖ + 1))) • v ∈ W := hBallW hz_plus
    have hAw : A₁ (z + (ρ / (2 * (‖v‖ + 1))) • v) = A₂ (z + (ρ / (2 * (‖v‖ + 1))) • v) :=
      (hEq₁ hwW).symm.trans (hEq₂ hwW)
    rw [hAffShift, hAffShift, map_smul, map_smul, hAz] at hAw
    have hsmul : (ρ / (2 * (‖v‖ + 1))) • A₁.linear v = (ρ / (2 * (‖v‖ + 1))) • A₂.linear v :=
      add_right_cancel hAw
    have hs_ne : ρ / (2 * (‖v‖ + 1)) ≠ 0 := ne_of_gt hs
    calc A₁.linear v
        = (ρ / (2 * (‖v‖ + 1)))⁻¹ • ((ρ / (2 * (‖v‖ + 1))) • A₁.linear v) :=
          (inv_smul_smul₀ hs_ne _).symm
      _ = (ρ / (2 * (‖v‖ + 1)))⁻¹ • ((ρ / (2 * (‖v‖ + 1))) • A₂.linear v) := by rw [hsmul]
      _ = A₂.linear v := inv_smul_smul₀ hs_ne _
  have hAffInjDet : ∀ {X W : Set R3} {F : R3 → R3} {A : R3 →ᵃ[ℝ] R3},
      Set.InjOn F X → IsOpen W → W.Nonempty → W ⊆ X → Set.EqOn F A W →
      Function.Injective A.linear ∧ LinearMap.det A.linear ≠ 0 := by
    intro X W F A hInj hOpenW ⟨z, hzW⟩ hSubWX hEqW
    obtain ⟨ρ, hρ, hBallW⟩ := Metric.isOpen_iff.mp hOpenW z hzW
    have hInjLin : Function.Injective A.linear := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      change A.linear v = 0 at hv
      obtain ⟨hs, hz_plus, _⟩ := hPerturbBall z v hρ
      have hwW : z + (ρ / (2 * (‖v‖ + 1))) • v ∈ W := hBallW hz_plus
      have hFeq : F (z + (ρ / (2 * (‖v‖ + 1))) • v) = F z := by
        rw [hEqW hwW, hEqW hzW, hAffShift, map_smul, hv, smul_zero, zero_add]
      have hzeq : z + (ρ / (2 * (‖v‖ + 1))) • v = z := hInj (hSubWX hwW) (hSubWX hzW) hFeq
      have hsv : (ρ / (2 * (‖v‖ + 1))) • v = 0 :=
        add_left_cancel (hzeq.trans (add_zero z).symm)
      calc v = (ρ / (2 * (‖v‖ + 1)))⁻¹ • ((ρ / (2 * (‖v‖ + 1))) • v) :=
          (inv_smul_smul₀ (ne_of_gt hs) v).symm
        _ = 0 := by rw [hsv, smul_zero]
    let e : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A.linear hInjLin
    have hCompId : A.linear.comp e.symm.toLinearMap = LinearMap.id := by
      ext v : 1; exact e.apply_symm_apply v
    have hDetProd : LinearMap.det A.linear * LinearMap.det e.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hCompId, LinearMap.det_id]
    refine ⟨hInjLin, fun hZero => ?_⟩
    rw [hZero, zero_mul] at hDetProd
    exact zero_ne_one hDetProd
  have hHalfBallCrossAndOpen :
      ∀ {X : Set R3} {F : R3 → R3} (z₀ : R3) {r : ℝ} (ν : R3) (A_lo A_hi : R3 →ᵃ[ℝ] R3),
        Set.InjOn F X → 0 < r → Metric.ball z₀ r ⊆ X → ν ≠ 0 →
        (∀ w ∈ Metric.ball z₀ r, inner ℝ ν (w - z₀) ≤ 0 → F w = A_lo w) →
        (∀ w ∈ Metric.ball z₀ r, 0 ≤ inner ℝ ν (w - z₀) → F w = A_hi w) →
        0 < LinearMap.det A_lo.linear * LinearMap.det A_hi.linear ∧
        F z₀ ∈ interior (F '' Metric.ball z₀ r) := by
    intro X F z₀ r ν A_lo A_hi hInj hr hBallX hν hEq_lo hEq_hi
    have hz₀_ball : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
    have h0_orth : inner ℝ ν (z₀ - z₀) = 0 := by simp
    have hAz₀ : A_lo z₀ = A_hi z₀ :=
      (hEq_lo z₀ hz₀_ball (le_of_eq h0_orth)).symm.trans
        (hEq_hi z₀ hz₀_ball (le_of_eq h0_orth.symm))
    have hEqKer : ∀ u : R3, inner ℝ ν u = 0 → A_lo.linear u = A_hi.linear u := by
      intro u hu
      obtain ⟨hs, hz_plus, _⟩ := hPerturbBall z₀ u hr
      let s : ℝ := r / (2 * (‖u‖ + 1))
      have hw_orth : inner ℝ ν ((z₀ + s • u) - z₀) = 0 := by
        rw [add_sub_cancel_left, inner_smul_right, hu, mul_zero]
      have hAw : A_lo (z₀ + s • u) = A_hi (z₀ + s • u) :=
        (hEq_lo _ hz_plus (le_of_eq hw_orth)).symm.trans
          (hEq_hi _ hz_plus (le_of_eq hw_orth.symm))
      rw [hAffShift, hAffShift, map_smul, map_smul, hAz₀] at hAw
      have hsmul : s • A_lo.linear u = s • A_hi.linear u := add_right_cancel hAw
      calc A_lo.linear u = s⁻¹ • (s • A_lo.linear u) := (inv_smul_smul₀ (ne_of_gt hs) _).symm
        _ = s⁻¹ • (s • A_hi.linear u) := by rw [hsmul]
        _ = A_hi.linear u := inv_smul_smul₀ (ne_of_gt hs) _
    let B_lo : Set R3 := {w : R3 | w ∈ Metric.ball z₀ r ∧ inner ℝ ν (w - z₀) < 0}
    have hOpen_Blo : IsOpen B_lo :=
      Metric.isOpen_ball.inter
        (isOpen_lt ((hCont_inner ν).comp (continuous_id.sub continuous_const)) continuous_const)
    have hNe_Blo : B_lo.Nonempty := by
      obtain ⟨hs, _, hz_minus⟩ := hPerturbBall z₀ ν hr
      refine ⟨z₀ - (r / (2 * (‖ν‖ + 1))) • ν, hz_minus, ?_⟩
      rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right]
      have hpos : 0 < (r / (2 * (‖ν‖ + 1))) * inner ℝ ν ν := mul_pos hs (hInnerSelfPos hν)
      linarith
    obtain ⟨hInj_lo, hDet_lo⟩ := hAffInjDet hInj hOpen_Blo hNe_Blo
      (fun w hw => hBallX hw.1) (fun w hw => hEq_lo w hw.1 (le_of_lt hw.2))
    let e_lo : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo A_lo.linear hInj_lo
    let M : R3 →ₗ[ℝ] R3 := e_lo.symm.toLinearMap.comp A_hi.linear
    have hCompM : A_lo.linear.comp M = A_hi.linear := by
      ext v : 1; exact e_lo.apply_symm_apply (A_hi.linear v)
    have hMKer : ∀ u : R3, inner ℝ ν u = 0 → M u = u := by
      intro u hu
      change e_lo.symm (A_hi.linear u) = u
      rw [← hEqKer u hu]
      exact e_lo.symm_apply_apply u
    have hPosInner : 0 < inner ℝ ν (M ν) := by
      by_contra hnot
      have hle : inner ℝ ν (M ν) ≤ 0 := not_lt.mp hnot
      let K_step : ℝ := 2 * (‖ν‖ + ‖M ν‖ + 1)
      have hK_pos : 0 < K_step := by
        dsimp only [K_step]; linarith [norm_nonneg ν, norm_nonneg (M ν)]
      let η : ℝ := r / K_step
      have hη_pos : 0 < η := div_pos hr hK_pos
      have hηK : η * K_step = r := div_mul_cancel₀ r (ne_of_gt hK_pos)
      let x_hi : R3 := z₀ + η • ν
      let x_lo : R3 := z₀ + η • M ν
      have hx_hi_ball : x_hi ∈ Metric.ball z₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hη_pos)]
        have h1 : η * ‖ν‖ ≤ η * (‖ν‖ + ‖M ν‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (M ν)]) (le_of_lt hη_pos)
        have h2 : 2 * (η * (‖ν‖ + ‖M ν‖ + 1)) = r := by
          calc 2 * (η * (‖ν‖ + ‖M ν‖ + 1)) = η * K_step := by dsimp [K_step]; ring
            _ = r := hηK
        linarith
      have hx_lo_ball : x_lo ∈ Metric.ball z₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hη_pos)]
        have h1 : η * ‖M ν‖ ≤ η * (‖ν‖ + ‖M ν‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ν]) (le_of_lt hη_pos)
        have h2 : 2 * (η * (‖ν‖ + ‖M ν‖ + 1)) = r := by
          calc 2 * (η * (‖ν‖ + ‖M ν‖ + 1)) = η * K_step := by dsimp [K_step]; ring
            _ = r := hηK
        linarith
      have h_in_hi : 0 ≤ inner ℝ ν (x_hi - z₀) := by
        dsimp only [x_hi]
        rw [add_sub_cancel_left, inner_smul_right]
        exact mul_nonneg (le_of_lt hη_pos) real_inner_self_nonneg
      have h_in_lo : inner ℝ ν (x_lo - z₀) ≤ 0 := by
        dsimp only [x_lo]
        rw [add_sub_cancel_left, inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hη_pos) hle
      have hAloM : A_lo.linear (M ν) = A_hi.linear ν :=
        LinearMap.congr_fun hCompM ν
      have hFeq : F x_lo = F x_hi := by
        rw [hEq_lo x_lo hx_lo_ball h_in_lo, hEq_hi x_hi hx_hi_ball h_in_hi]
        dsimp only [x_lo, x_hi]
        rw [hAffShift, hAffShift, map_smul, map_smul, hAloM, hAz₀]
      have hxeq : x_lo = x_hi := hInj (hBallX hx_lo_ball) (hBallX hx_hi_ball) hFeq
      have hsmul : η • M ν = η • ν := add_left_cancel hxeq
      have hMν_eq : M ν = ν := by
        calc M ν = η⁻¹ • (η • M ν) := (inv_smul_smul₀ (ne_of_gt hη_pos) _).symm
          _ = η⁻¹ • (η • ν) := by rw [hsmul]
          _ = ν := inv_smul_smul₀ (ne_of_gt hη_pos) _
      rw [hMν_eq] at hle
      linarith [hInnerSelfPos hν]
    let M_τ : ℝ → (R3 →ₗ[ℝ] R3) := fun τ => (1 - τ) • LinearMap.id + τ • M
    have hDetNe : ∀ τ ∈ Set.Icc (0 : ℝ) 1, LinearMap.det (M_τ τ) ≠ 0 := by
      intro τ ⟨hτ0, hτ1⟩
      have hInjτ : Function.Injective (M_τ τ) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        change M_τ τ x = 0 at hx
        dsimp only [M_τ] at hx
        let nn : ℝ := inner ℝ ν ν
        have hnn_pos : 0 < nn := hInnerSelfPos hν
        let c : ℝ := inner ℝ ν x / nn
        let w : R3 := x - c • ν
        have hw_orth : inner ℝ ν w = 0 := by
          dsimp only [w, c]
          rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (ne_of_gt hnn_pos), sub_self]
        have hMw : M w = w := hMKer w hw_orth
        have hx_decomp : x = c • ν + w := by dsimp only [w]; abel
        have hEval : ((1 - τ) • (LinearMap.id : R3 →ₗ[ℝ] R3) + τ • M) x =
            c • ((1 - τ) • ν + τ • M ν) + w := by
          rw [hx_decomp, map_add, map_smul]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hMw]
          have hw_sum : (1 - τ) • w + τ • w = w := by
            rw [← add_smul, sub_add_cancel, one_smul]
          rw [hw_sum]
        rw [hEval] at hx
        have hInnerZero : inner ℝ ν (c • ((1 - τ) • ν + τ • M ν) + w) = 0 := by
          rw [hx, inner_zero_right]
        rw [inner_add_right, hw_orth, add_zero, inner_smul_right,
          inner_add_right, inner_smul_right, inner_smul_right] at hInnerZero
        have hFactorPos : 0 < (1 - τ) * inner ℝ ν ν + τ * inner ℝ ν (M ν) := by
          rcases eq_or_lt_of_le hτ0 with hτ_eq | hτ_pos
          · rw [← hτ_eq, sub_zero, one_mul, zero_mul, add_zero]
            exact hInnerSelfPos hν
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg (by linarith) (le_of_lt (hInnerSelfPos hν)))
              (mul_pos hτ_pos hPosInner)
        have hc_zero : c = 0 :=
          (mul_eq_zero.mp hInnerZero).resolve_right (ne_of_gt hFactorPos)
        rw [hc_zero, zero_smul, zero_add] at hx_decomp
        rw [hc_zero, zero_smul, zero_add] at hx
        exact hx_decomp.trans hx
      let eτ : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo (M_τ τ) hInjτ
      have hCompτ : (M_τ τ).comp eτ.symm.toLinearMap = LinearMap.id := by
        ext v : 1; exact eτ.apply_symm_apply v
      have hProdτ : LinearMap.det (M_τ τ) * LinearMap.det eτ.symm.toLinearMap = 1 := by
        rw [← LinearMap.det_comp, hCompτ, LinearMap.det_id]
      intro hZero
      rw [hZero, zero_mul] at hProdτ
      exact zero_ne_one hProdτ
    have hContDet : Continuous (fun τ : ℝ => LinearMap.det (M_τ τ)) := by
      let L_τ : ℝ → (R3 →L[ℝ] R3) := fun τ =>
        (1 - τ) • ContinuousLinearMap.id ℝ R3 + τ • M.toContinuousLinearMap
      have hEqDet : ∀ τ : ℝ, LinearMap.det (M_τ τ) = (L_τ τ).det := by
        intro τ
        rw [← LinearMap.det_toContinuousLinearMap]
        rfl
      simp_rw [hEqDet]
      exact ContinuousLinearMap.continuous_det.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hM0 : M_τ 0 = LinearMap.id := by
      ext v : 1; simp [M_τ]
    have hM1 : M_τ 1 = M := by
      ext v : 1; simp [M_τ]
    have hDetM_pos : 0 < LinearMap.det M := by
      by_contra hnot
      have hle : LinearMap.det (M_τ 1) ≤ 0 := by rw [hM1]; exact not_lt.mp hnot
      have h0_val : LinearMap.det (M_τ 0) = 1 := by rw [hM0, LinearMap.det_id]
      have hMemIcc : (0 : ℝ) ∈ Set.Icc (LinearMap.det (M_τ 1)) (LinearMap.det (M_τ 0)) :=
        ⟨hle, by linarith⟩
      obtain ⟨τ₀, hτ₀, hZeroτ₀⟩ :=
        intermediate_value_Icc' (zero_le_one' ℝ) hContDet.continuousOn hMemIcc
      exact hDetNe τ₀ hτ₀ hZeroτ₀
    have hDetProdPos : 0 < LinearMap.det A_lo.linear * LinearMap.det A_hi.linear := by
      have hDetHi : LinearMap.det A_hi.linear = LinearMap.det A_lo.linear * LinearMap.det M := by
        rw [← hCompM, LinearMap.det_comp]
      rw [hDetHi]
      have hSqPos : 0 < (LinearMap.det A_lo.linear) ^ 2 := sq_pos_of_ne_zero hDet_lo
      nlinarith
    let denom : ℝ := inner ℝ ν (M ν)
    have hDenomNe : denom ≠ 0 := ne_of_gt hPosInner
    let Q_inv : R3 → R3 := fun v =>
      v + (max (inner ℝ ν v) 0 / denom) • (ν - M ν)
    let P_inv : R3 → R3 := fun y => z₀ + Q_inv (e_lo.symm (y - A_lo z₀))
    have hCont_Qinv : Continuous Q_inv :=
      continuous_id.add
        ((((hCont_inner ν).max continuous_const).div_const denom).smul continuous_const)
    have hCont_elo_symm : Continuous (fun y : R3 => e_lo.symm y) :=
      (e_lo.symm.toLinearMap).toContinuousLinearMap.continuous
    have hCont_Pinv : Continuous P_inv :=
      continuous_const.add (hCont_Qinv.comp (hCont_elo_symm.comp (continuous_id.sub continuous_const)))
    have hPinv_center : P_inv (F z₀) = z₀ := by
      have hFz₀ : F z₀ = A_lo z₀ := hEq_lo z₀ hz₀_ball (le_of_eq h0_orth)
      dsimp only [P_inv, Q_inv]
      rw [hFz₀, sub_self, map_zero, inner_zero_right, max_self, zero_div, zero_smul,
        add_zero, add_zero]
    have hRightInv : ∀ y : R3, P_inv y ∈ Metric.ball z₀ r → F (P_inv y) = y := by
      intro y hy_ball
      let v : R3 := e_lo.symm (y - A_lo z₀)
      have hAlo_v : A_lo.linear v + A_lo z₀ = y := by
        have hev : A_lo.linear v = y - A_lo z₀ := e_lo.apply_symm_apply (y - A_lo z₀)
        rw [hev, sub_add_cancel]
      rcases le_total (inner ℝ ν v) 0 with hv_le | hv_ge
      · have hQ_eq : Q_inv v = v := by
          dsimp only [Q_inv]
          rw [max_eq_right hv_le, zero_div, zero_smul, add_zero]
        have hPin_eq : P_inv y = z₀ + v := by dsimp only [P_inv, v]; rw [hQ_eq]
        have h_side : inner ℝ ν (P_inv y - z₀) ≤ 0 := by
          rw [hPin_eq, add_sub_cancel_left]; exact hv_le
        rw [hEq_lo (P_inv y) hy_ball h_side, hPin_eq, hAffShift, hAlo_v]
      · let c : ℝ := inner ℝ ν v / denom
        have hc_nonneg : 0 ≤ c := div_nonneg hv_ge (le_of_lt hPosInner)
        have hQ_eq : Q_inv v = v + c • (ν - M ν) := by
          dsimp only [Q_inv, c]
          rw [max_eq_left hv_ge]
        have hPin_eq : P_inv y = z₀ + (v + c • (ν - M ν)) := by
          dsimp only [P_inv, v]; rw [hQ_eq]
        have hw_orth : inner ℝ ν (v - c • M ν) = 0 := by
          dsimp only [c, denom]
          rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hDenomNe, sub_self]
        have hu_split : v + c • (ν - M ν) = (v - c • M ν) + c • ν := by
          rw [smul_sub]; abel
        have h_side : 0 ≤ inner ℝ ν (P_inv y - z₀) := by
          rw [hPin_eq, add_sub_cancel_left, hu_split, inner_add_right, hw_orth, zero_add,
            inner_smul_right]
          exact mul_nonneg hc_nonneg real_inner_self_nonneg
        have hAhi_u : A_hi.linear (v + c • (ν - M ν)) = A_lo.linear v := by
          have hAloM : A_lo.linear (M ν) = A_hi.linear ν :=
            e_lo.apply_symm_apply (A_hi.linear ν)
          rw [hu_split, map_add, map_smul, ← hEqKer (v - c • M ν) hw_orth,
            map_sub, map_smul, hAloM, sub_add_cancel]
        rw [hEq_hi (P_inv y) hy_ball h_side, hPin_eq, hAffShift, hAhi_u, ← hAz₀, hAlo_v]
    refine ⟨hDetProdPos, mem_interior.mpr ⟨P_inv ⁻¹' Metric.ball z₀ r,
      fun y hy => ⟨P_inv y, hy, hRightInv y hy⟩,
      Metric.isOpen_ball.preimage hCont_Pinv,
      by rw [Set.mem_preimage, hPinv_center]; exact hz₀_ball⟩⟩
  have hAtMostOneWallLocal :
      ∀ {X O_amb : Set R3} {F : R3 → R3} {cells : List PolyCell3}
        (A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3)),
        Set.InjOn F X →
        IsPolyCellPartition X cells →
        (∀ H ∈ cells, Set.EqOn F (A_of H) (polyCellSet H)) →
        IsOpen O_amb → O_amb ⊆ X →
        ∀ z_t ∈ O_amb,
        let planes_nz : List (R3 × ℝ) := (cells.flatten).filter (fun p => decide (p.1 ≠ 0))
        (∀ p ∈ planes_nz, ∀ q ∈ planes_nz,
          inner ℝ p.1 z_t = p.2 → inner ℝ q.1 z_t = q.2 →
          ∀ w : R3, (inner ℝ q.1 w = q.2 ↔ inner ℝ p.1 w = p.2)) →
        ∃ r_t > 0, Metric.ball z_t r_t ⊆ O_amb ∧
          F z_t ∈ interior (F '' Metric.ball z_t r_t) ∧
          ((∀ A : R3 →ᵃ[ℝ] R3,
              (∃ W : Set R3, IsOpen W ∧ W.Nonempty ∧ W ⊆ Metric.ball z_t r_t ∧ Set.EqOn F A W) →
              0 < LinearMap.det A.linear) ∨
           (∀ A : R3 →ᵃ[ℝ] R3,
              (∃ W : Set R3, IsOpen W ∧ W.Nonempty ∧ W ⊆ Metric.ball z_t r_t ∧ Set.EqOn F A W) →
              LinearMap.det A.linear < 0)) := by
    intro X O_amb F cells A_of hInj hPart hEq_Aof hOpenAmb hSubAmb z_t hz_amb planes_nz hOneWall
    have hPlanesNz : ∀ p ∈ planes_nz, p.1 ≠ 0 :=
      fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    have hConvCellContain : ∀ {C : Set R3} {z : R3},
        C ⊆ X → Convex ℝ C → z ∈ C →
        (∀ w ∈ C, ∀ p ∈ planes_nz, inner ℝ p.1 w ≠ p.2) →
        ∃ H ∈ cells, C ⊆ polyCellSet H := by
      intro C z hCX hConvC hzC hAvoidC
      have hzX : z ∈ X := hCX hzC
      rw [hPart.2.2] at hzX
      rcases hzX with ⟨H, hH, hzH⟩
      refine ⟨H, hH, fun w hwC p hpH => ?_⟩
      by_cases hp0 : p.1 = 0
      · have hz_le : inner ℝ p.1 z ≤ p.2 := hzH p hpH
        rw [hp0, inner_zero_left] at hz_le ⊢
        exact hz_le
      · have hp_nz : p ∈ planes_nz :=
          List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨H, hH, hpH⟩, decide_eq_true hp0⟩
        have hz_lt : inner ℝ p.1 z < p.2 :=
          lt_of_le_of_ne (hzH p hpH) (hAvoidC z hzC p hp_nz)
        by_contra hnot
        have hw_gt : p.2 < inner ℝ p.1 w := not_le.mp hnot
        let g : ℝ → ℝ := fun s => inner ℝ p.1 ((1 - s) • z + s • w)
        have hCont_g : Continuous g :=
          (hCont_inner p.1).comp
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        have hg0 : g 0 = inner ℝ p.1 z := by dsimp [g]; simp
        have hg1 : g 1 = inner ℝ p.1 w := by dsimp [g]; simp
        have hMem : p.2 ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
        obtain ⟨s, ⟨hs0, _⟩, hgs⟩ :=
          intermediate_value_Icc (zero_le_one' ℝ) hCont_g.continuousOn hMem
        have hsegC : (1 - s) • z + s • w ∈ C :=
          hConvC hzC hwC (by linarith) hs0 (by ring)
        exact hAvoidC _ hsegC p hp_nz hgs
    let nonHit : List (R3 × ℝ) := planes_nz.filter (fun q => decide (inner ℝ q.1 z_t ≠ q.2))
    let Ω_t : Set R3 := {w : R3 | w ∈ O_amb ∧ ∀ q ∈ nonHit, inner ℝ q.1 w ≠ q.2}
    have hOpenΩ : IsOpen Ω_t := hOpenAvoid nonHit hOpenAmb
    have hMemΩ : z_t ∈ Ω_t := ⟨hz_amb, fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2⟩
    obtain ⟨r_t, hr_t, hBallΩ⟩ := Metric.isOpen_iff.mp hOpenΩ z_t hMemΩ
    have hBallSubAmb : Metric.ball z_t r_t ⊆ O_amb := fun w hw => (hBallΩ hw).1
    have hBallSubXt : Metric.ball z_t r_t ⊆ X := Set.Subset.trans hBallSubAmb hSubAmb
    by_cases hHit : ∃ p ∈ planes_nz, inner ℝ p.1 z_t = p.2
    · rcases hHit with ⟨p_s, hp_s, hp_s_eq⟩
      let ν : R3 := p_s.1
      have hν_ne : ν ≠ 0 := hPlanesNz p_s hp_s
      let B_lo : Set R3 := {w : R3 | w ∈ Metric.ball z_t r_t ∧ inner ℝ ν (w - z_t) < 0}
      let B_hi : Set R3 := {w : R3 | w ∈ Metric.ball z_t r_t ∧ 0 < inner ℝ ν (w - z_t)}
      have hConv_lo : Convex ℝ B_lo := by
        refine (convex_ball z_t r_t).inter ?_
        intro x hx y hy a b ha hb hab
        change inner ℝ ν ((a • x + b • y) - z_t) < 0
        have hsub : (a • x + b • y) - z_t = a • (x - z_t) + b • (y - z_t) := by
          calc (a • x + b • y) - z_t
              = (a • x + b • y) - (a + b) • z_t := by rw [hab, one_smul]
            _ = (a • x + b • y) - (a • z_t + b • z_t) := by rw [add_smul]
            _ = a • (x - z_t) + b • (y - z_t) := by rw [smul_sub, smul_sub]; abel
        rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢
          rw [hab, one_mul]; exact hy
        · have h1 : a * inner ℝ ν (x - z_t) < 0 := mul_neg_of_pos_of_neg ha_pos hx
          have h2 : b * inner ℝ ν (y - z_t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)
          linarith
      have hConv_hi : Convex ℝ B_hi := by
        refine (convex_ball z_t r_t).inter ?_
        intro x hx y hy a b ha hb hab
        change 0 < inner ℝ ν ((a • x + b • y) - z_t)
        have hsub : (a • x + b • y) - z_t = a • (x - z_t) + b • (y - z_t) := by
          calc (a • x + b • y) - z_t
              = (a • x + b • y) - (a + b) • z_t := by rw [hab, one_smul]
            _ = (a • x + b • y) - (a • z_t + b • z_t) := by rw [add_smul]
            _ = a • (x - z_t) + b • (y - z_t) := by rw [smul_sub, smul_sub]; abel
        rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢
          rw [hab, one_mul]; exact hy
        · have h1 : 0 < a * inner ℝ ν (x - z_t) := mul_pos ha_pos hx
          have h2 : 0 ≤ b * inner ℝ ν (y - z_t) := mul_nonneg hb (le_of_lt hy)
          linarith
      obtain ⟨hs_ν, hw_hi_ball, hw_lo_ball⟩ := hPerturbBall z_t ν hr_t
      let w_lo₀ : R3 := z_t - (r_t / (2 * (‖ν‖ + 1))) • ν
      let w_hi₀ : R3 := z_t + (r_t / (2 * (‖ν‖ + 1))) • ν
      have hw_lo₀ : w_lo₀ ∈ B_lo := ⟨hw_lo_ball, by
        dsimp only [w_lo₀]; rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right]
        linarith [mul_pos hs_ν (hInnerSelfPos hν_ne)]⟩
      have hw_hi₀ : w_hi₀ ∈ B_hi := ⟨hw_hi_ball, by
        dsimp only [w_hi₀]; rw [add_sub_cancel_left, inner_smul_right]
        linarith [mul_pos hs_ν (hInnerSelfPos hν_ne)]⟩
      have hAvoidHalf : ∀ w ∈ Metric.ball z_t r_t, inner ℝ ν (w - z_t) ≠ 0 →
          ∀ q ∈ planes_nz, inner ℝ q.1 w ≠ q.2 := by
        intro w hw hne_ν q hq
        by_cases hq_hit : inner ℝ q.1 z_t = q.2
        · intro hqeq
          rw [hOneWall p_s hp_s q hq hp_s_eq hq_hit w] at hqeq
          apply hne_ν
          dsimp only [ν]
          rw [inner_sub_right, hqeq, hp_s_eq, sub_self]
        · exact (hBallΩ hw).2 q (List.mem_filter.mpr ⟨hq, decide_eq_true hq_hit⟩)
      obtain ⟨H_lo, hH_lo, hSub_Blo⟩ := hConvCellContain
        (fun w hw => hBallSubXt hw.1) hConv_lo hw_lo₀
        (fun w hw => hAvoidHalf w hw.1 (ne_of_lt hw.2))
      obtain ⟨H_hi, hH_hi, hSub_Bhi⟩ := hConvCellContain
        (fun w hw => hBallSubXt hw.1) hConv_hi hw_hi₀
        (fun w hw => hAvoidHalf w hw.1 (ne_of_gt hw.2))
      have hCl_lo : ∀ w ∈ Metric.ball z_t r_t, inner ℝ ν (w - z_t) ≤ 0 →
          w ∈ polyCellSet H_lo := by
        intro w hw hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hSub_Blo ⟨hw, hlt⟩
        · rw [← (hClosedCell H_lo).closure_eq, mem_closure_iff]
          intro V hOV hwV
          obtain ⟨ρ, hρ, hBallV⟩ := Metric.isOpen_iff.mp
            (hOV.inter Metric.isOpen_ball) w ⟨hwV, hw⟩
          obtain ⟨hs, _, hw_minus⟩ := hPerturbBall w ν hρ
          let w' : R3 := w - (ρ / (2 * (‖ν‖ + 1))) • ν
          have hw'V : w' ∈ V ∩ Metric.ball z_t r_t := hBallV hw_minus
          refine ⟨w', hw'V.1, hSub_Blo ⟨hw'V.2, ?_⟩⟩
          have hsub : w' - z_t = (w - z_t) - (ρ / (2 * (‖ν‖ + 1))) • ν := by
            dsimp only [w']; abel
          rw [hsub, inner_sub_right, heq, zero_sub, inner_smul_right]
          linarith [mul_pos hs (hInnerSelfPos hν_ne)]
      have hCl_hi : ∀ w ∈ Metric.ball z_t r_t, 0 ≤ inner ℝ ν (w - z_t) →
          w ∈ polyCellSet H_hi := by
        intro w hw hge
        rcases lt_or_eq_of_le hge with hgt | heq
        · exact hSub_Bhi ⟨hw, hgt⟩
        · rw [← (hClosedCell H_hi).closure_eq, mem_closure_iff]
          intro V hOV hwV
          obtain ⟨ρ, hρ, hBallV⟩ := Metric.isOpen_iff.mp
            (hOV.inter Metric.isOpen_ball) w ⟨hwV, hw⟩
          obtain ⟨hs, hw_plus, _⟩ := hPerturbBall w ν hρ
          let w' : R3 := w + (ρ / (2 * (‖ν‖ + 1))) • ν
          have hw'V : w' ∈ V ∩ Metric.ball z_t r_t := hBallV hw_plus
          refine ⟨w', hw'V.1, hSub_Bhi ⟨hw'V.2, ?_⟩⟩
          have hsub : w' - z_t = (w - z_t) + (ρ / (2 * (‖ν‖ + 1))) • ν := by
            dsimp only [w']; abel
          rw [hsub, inner_add_right, ← heq, zero_add, inner_smul_right]
          linarith [mul_pos hs (hInnerSelfPos hν_ne)]
      obtain ⟨hCrossProd, hOpenImg⟩ :=
        hHalfBallCrossAndOpen z_t ν (A_of H_lo) (A_of H_hi) hInj hr_t hBallSubXt hν_ne
          (fun w hw hle => hEq_Aof H_lo hH_lo (hCl_lo w hw hle))
          (fun w hw hge => hEq_Aof H_hi hH_hi (hCl_hi w hw hge))
      have hDetLoNe : LinearMap.det (A_of H_lo).linear ≠ 0 :=
        fun h0 => by rw [h0, zero_mul] at hCrossProd; exact lt_irrefl 0 hCrossProd
      have hMatchW : ∀ A : R3 →ᵃ[ℝ] R3,
          (∃ W : Set R3, IsOpen W ∧ W.Nonempty ∧ W ⊆ Metric.ball z_t r_t ∧ Set.EqOn F A W) →
          A.linear = (A_of H_lo).linear ∨ A.linear = (A_of H_hi).linear := by
        rintro A ⟨W, hOW, hNeW, hSubW, hEqW⟩
        obtain ⟨w₀, hw₀W, hw₀_ne⟩ := hAvoidPlanes [(ν, inner ℝ ν z_t)]
          (by intro q hq; rw [List.mem_singleton] at hq; rw [hq]; exact hν_ne) hOW hNeW
        have hw₀_diff : inner ℝ ν (w₀ - z_t) ≠ 0 := by
          rw [inner_sub_right]
          exact sub_ne_zero.mpr (hw₀_ne _ List.mem_cons_self)
        rcases lt_or_gt_of_ne hw₀_diff with hlt | hgt
        · left
          have hOBlo : IsOpen B_lo := Metric.isOpen_ball.inter
            (isOpen_lt ((hCont_inner ν).comp (continuous_id.sub continuous_const))
              continuous_const)
          exact hAffUnique (hOW.inter hOBlo) ⟨w₀, hw₀W, hSubW hw₀W, hlt⟩
            (hEqW.mono Set.inter_subset_left)
            ((hEq_Aof H_lo hH_lo).mono (Set.Subset.trans Set.inter_subset_right hSub_Blo))
        · right
          have hOBhi : IsOpen B_hi := Metric.isOpen_ball.inter
            (isOpen_lt continuous_const
              ((hCont_inner ν).comp (continuous_id.sub continuous_const)))
          exact hAffUnique (hOW.inter hOBhi) ⟨w₀, hw₀W, hSubW hw₀W, hgt⟩
            (hEqW.mono Set.inter_subset_left)
            ((hEq_Aof H_hi hH_hi).mono (Set.Subset.trans Set.inter_subset_right hSub_Bhi))
      refine ⟨r_t, hr_t, hBallSubAmb, hOpenImg, ?_⟩
      rcases lt_or_gt_of_ne hDetLoNe with hNegLo | hPosLo
      · right
        have hNegHi : LinearMap.det (A_of H_hi).linear < 0 := by nlinarith
        intro A hWA
        rcases hMatchW A hWA with hEqLo | hEqHi
        · rwa [hEqLo]
        · rwa [hEqHi]
      · left
        have hPosHi : 0 < LinearMap.det (A_of H_hi).linear := by nlinarith
        intro A hWA
        rcases hMatchW A hWA with hEqLo | hEqHi
        · rwa [hEqLo]
        · rwa [hEqHi]
    · have hNoHit : ∀ w ∈ Metric.ball z_t r_t, ∀ q ∈ planes_nz, inner ℝ q.1 w ≠ q.2 := by
        intro w hw q hq
        have hq_nh : inner ℝ q.1 z_t ≠ q.2 := fun heq => hHit ⟨q, hq, heq⟩
        exact (hBallΩ hw).2 q (List.mem_filter.mpr ⟨hq, decide_eq_true hq_nh⟩)
      obtain ⟨H_t, hH_t, hSub_Ht⟩ := hConvCellContain hBallSubXt
        (convex_ball z_t r_t) (Metric.mem_ball_self hr_t) hNoHit
      obtain ⟨_, hOpenImg0⟩ :=
        hHalfBallCrossAndOpen z_t e_unit0 (A_of H_t) (A_of H_t) hInj hr_t hBallSubXt he_unit0_ne
          (fun w hw _ => hEq_Aof H_t hH_t (hSub_Ht hw))
          (fun w hw _ => hEq_Aof H_t hH_t (hSub_Ht hw))
      have hDetHt : LinearMap.det (A_of H_t).linear ≠ 0 :=
        (hAffInjDet hInj Metric.isOpen_ball ⟨z_t, Metric.mem_ball_self hr_t⟩ hBallSubXt
          ((hEq_Aof H_t hH_t).mono hSub_Ht)).2
      refine ⟨r_t, hr_t, hBallSubAmb, hOpenImg0, ?_⟩
      rcases lt_or_gt_of_ne hDetHt with hNeg | hPos
      · right
        intro A ⟨W, hOW, hNeW, hSubW, hEqW⟩
        have hLinEq : A.linear = (A_of H_t).linear :=
          hAffUnique hOW hNeW hEqW ((hEq_Aof H_t hH_t).mono (Set.Subset.trans hSubW hSub_Ht))
        rwa [hLinEq]
      · left
        intro A ⟨W, hOW, hNeW, hSubW, hEqW⟩
        have hLinEq : A.linear = (A_of H_t).linear :=
          hAffUnique hOW hNeW hEqW ((hEq_Aof H_t hH_t).mono (Set.Subset.trans hSubW hSub_Ht))
        rwa [hLinEq]
  
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  
  · intro X Y F G hPA_F hMaps hPA_G
    obtain ⟨hContF, cells_X, hPart_X, hAff_X⟩ := hPA_F
    obtain ⟨hContG, cells_Y, hPart_Y, hAff_Y⟩ := hPA_G
    let pullbackPlane : (R3 →ᵃ[ℝ] R3) → R3 × ℝ → R3 × ℝ :=
      fun A p => (LinearMap.adjoint A.linear p.1, p.2 - inner ℝ p.1 (A 0))
    have hPullbackIff : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (x : R3),
        inner ℝ (pullbackPlane A p).1 x ≤ (pullbackPlane A p).2 ↔
          inner ℝ p.1 (A x) ≤ p.2 := by
      intro A p x
      dsimp only [pullbackPlane]
      rw [LinearMap.adjoint_inner_left]
      have hAx : A x = A.linear x + A 0 := by
        simpa only [zero_add] using hAffShift A 0 x
      rw [hAx, inner_add_right]
      constructor <;> intro h <;> linarith
    let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if hH : H ∈ cells_X then Classical.choose (hAff_X H hH) else AffineMap.id ℝ R3
    have hEq_Aof : ∀ H ∈ cells_X, Set.EqOn F (A_of H) (polyCellSet H) := by
      intro H hH
      dsimp only [A_of]
      rw [dif_pos hH]
      exact Classical.choose_spec (hAff_X H hH)
    let subCells : PolyCell3 → List PolyCell3 := fun H =>
      refinePlanes [H] ((cells_Y.flatten).map (pullbackPlane (A_of H)))
    have hSubCellsProps : ∀ H ∈ cells_X,
        IsPolyCellPartition (polyCellSet H) (subCells H) ∧
        (∀ Q ∈ subCells H, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ subCells H, ∀ q ∈ (cells_Y.flatten).map (pullbackPlane (A_of H)), q.1 ≠ 0 →
          (∀ x ∈ polyCellSet Q, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ polyCellSet Q, q.2 ≤ inner ℝ q.1 x)) := by
      intro H hH
      obtain ⟨hP, hSub, hSign⟩ := hRefinePlanes ((cells_Y.flatten).map (pullbackPlane (A_of H))) [H]
        (hSinglePart H (hPart_X.1 H hH))
      refine ⟨hP, ?_, hSign⟩
      intro Q hQ
      rcases hSub Q hQ with ⟨H', hH', hSubQ⟩
      rw [List.mem_singleton] at hH'
      rwa [← hH']
    let cells_comp : List PolyCell3 := cells_X.flatMap subCells
    have hPair_comp : ∀ M : List PolyCell3,
        (∀ H ∈ M, H ∈ cells_X) →
        M.Pairwise DisjInt →
        (M.flatMap subCells).Pairwise DisjInt := by
      intro M hSubM hPM
      induction M with
      | nil => simp
      | cons H rest ih =>
        rcases List.pairwise_cons.mp hPM with ⟨hHead, hTail⟩
        have hH_mem : H ∈ cells_X := hSubM H List.mem_cons_self
        have hRest_mem : ∀ H' ∈ rest, H' ∈ cells_X :=
          fun H' hH' => hSubM H' (List.mem_cons_of_mem _ hH')
        change (subCells H ++ rest.flatMap subCells).Pairwise DisjInt
        rw [List.pairwise_append]
        refine ⟨(hPairwiseIff (subCells H)).mp (hSubCellsProps H hH_mem).1.2.1,
          ih hRest_mem hTail, ?_⟩
        intro Q₁ hQ₁ Q₂ hQ₂
        rcases List.mem_flatMap.mp hQ₂ with ⟨H₂, hH₂, hQ₂_mem⟩
        exact (hHead H₂ hH₂).mono
          (interior_mono ((hSubCellsProps H hH_mem).2.1 Q₁ hQ₁))
          (interior_mono ((hSubCellsProps H₂ (hRest_mem H₂ hH₂)).2.1 Q₂ hQ₂_mem))
    have hPart_comp : IsPolyCellPartition X cells_comp := by
      refine ⟨?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQ_mem⟩
        exact (hSubCellsProps H hH).1.1 Q hQ_mem
      · rw [hPairwiseIff]
        exact hPair_comp cells_X (fun _ h => h) ((hPairwiseIff cells_X).mp hPart_X.2.1)
      · rw [hPart_X.2.2]
        ext x
        simp only [Set.mem_setOf_eq, cells_comp, List.mem_flatMap]
        constructor
        · rintro ⟨H, hH, hx⟩
          rw [(hSubCellsProps H hH).1.2.2] at hx
          rcases hx with ⟨Q, hQ, hxQ⟩
          exact ⟨Q, ⟨H, hH, hQ⟩, hxQ⟩
        · rintro ⟨Q, ⟨H, hH, hQ⟩, hxQ⟩
          exact ⟨H, hH, (hSubCellsProps H hH).2.1 Q hQ hxQ⟩
    refine ⟨hContG.comp hContF hMaps, cells_comp, hPart_comp, ?_⟩
    intro Q hQ
    rcases List.mem_flatMap.mp hQ with ⟨H, hH, hQ_sub⟩
    obtain ⟨hP_sub, hSub_QH, hSign_sub⟩ := hSubCellsProps H hH
    obtain ⟨x₀, hx₀_int⟩ := hP_sub.1 Q hQ_sub
    obtain ⟨r₀, hr₀, hBall_Q⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    have hx₀_Q : x₀ ∈ polyCellSet Q := interior_subset hx₀_int
    have hx₀_H : x₀ ∈ polyCellSet H := hSub_QH Q hQ_sub hx₀_Q
    have hx₀_X : x₀ ∈ X := by rw [hPart_X.2.2]; exact ⟨H, hH, hx₀_H⟩
    have hFx₀_eq : F x₀ = A_of H x₀ := hEq_Aof H hH hx₀_H
    have hAx₀_Y : A_of H x₀ ∈ Y := hFx₀_eq ▸ hMaps hx₀_X
    rw [hPart_Y.2.2] at hAx₀_Y
    rcases hAx₀_Y with ⟨K₀, hK₀, hx₀_K₀⟩
    obtain ⟨B₀, hEq_B₀⟩ := hAff_Y K₀ hK₀
    have hMaps_QK₀ : ∀ x ∈ polyCellSet Q, A_of H x ∈ polyCellSet K₀ := by
      intro x hx p hp
      let q : R3 × ℝ := pullbackPlane (A_of H) p
      have hq_mem : q ∈ (cells_Y.flatten).map (pullbackPlane (A_of H)) :=
        List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨K₀, hK₀, hp⟩, rfl⟩
      have hx₀_le : inner ℝ q.1 x₀ ≤ q.2 :=
        (hPullbackIff (A_of H) p x₀).mpr (hx₀_K₀ p hp)
      rw [← hPullbackIff (A_of H) p x]
      by_cases hq0 : q.1 = 0
      · rw [hq0, inner_zero_left] at hx₀_le ⊢
        exact hx₀_le
      · rcases hSign_sub Q hQ_sub q hq_mem hq0 with hle_all | hge_all
        · exact hle_all x hx
        · exfalso
          obtain ⟨hs, _, hx_minus⟩ := hPerturbBall x₀ q.1 hr₀
          have hx_minus_Q : x₀ - (r₀ / (2 * (‖q.1‖ + 1))) • q.1 ∈ polyCellSet Q :=
            interior_subset (hBall_Q hx_minus)
          have hge' : q.2 ≤ inner ℝ q.1 (x₀ - (r₀ / (2 * (‖q.1‖ + 1))) • q.1) :=
            hge_all _ hx_minus_Q
          rw [inner_sub_right, inner_smul_right] at hge'
          have hpos_step : 0 < (r₀ / (2 * (‖q.1‖ + 1))) * inner ℝ q.1 q.1 :=
            mul_pos hs (hInnerSelfPos hq0)
          linarith
    refine ⟨B₀.comp (A_of H), ?_⟩
    intro x hx
    change G (F x) = B₀ (A_of H x)
    rw [hEq_Aof H hH (hSub_QH Q hQ_sub hx), hEq_B₀ (hMaps_QK₀ x hx)]
  
  · intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx; rw [hP₁.2.2]; exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx; rw [hP₂.2.2]; exact ⟨H, h2, hx⟩
  
  · intro X U F _hComp hPA hInj hOpenU hSubU
    obtain ⟨hContF, cells, hPart, hAff⟩ := hPA
    let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if hH : H ∈ cells then Classical.choose (hAff H hH) else AffineMap.id ℝ R3
    have hEq_Aof : ∀ H ∈ cells, Set.EqOn F (A_of H) (polyCellSet H) := by
      intro H hH
      dsimp only [A_of]
      rw [dif_pos hH]
      exact Classical.choose_spec (hAff H hH)
    have hSubCellX : ∀ H ∈ cells, polyCellSet H ⊆ X := by
      intro H hH x hx; rw [hPart.2.2]; exact ⟨H, hH, hx⟩
    have hInj_Aof : ∀ H : PolyCell3, Function.Injective (A_of H).linear := by
      intro H
      by_cases hH : H ∈ cells
      · exact (hAffInjDet hInj isOpen_interior (hPart.1 H hH)
          (Set.Subset.trans interior_subset (hSubCellX H hH))
          ((hEq_Aof H hH).mono interior_subset)).1
      · dsimp only [A_of]
        rw [dif_neg hH]
        exact Function.injective_id
    let e_of : PolyCell3 → (R3 ≃ₗ[ℝ] R3) :=
      fun H => LinearEquiv.ofInjectiveEndo (A_of H).linear (hInj_Aof H)
    let pushPlane : PolyCell3 → R3 × ℝ → R3 × ℝ := fun H p =>
      (LinearMap.adjoint (e_of H).symm.toLinearMap p.1,
       p.2 + inner ℝ p.1 ((e_of H).symm (A_of H 0)))
    have hPushNz : ∀ (H : PolyCell3) {p : R3 × ℝ}, p.1 ≠ 0 → (pushPlane H p).1 ≠ 0 := by
      intro H p hp h0
      have h1 : inner ℝ (LinearMap.adjoint (e_of H).symm.toLinearMap p.1) ((e_of H) p.1) = 0 := by
        dsimp only [pushPlane] at h0
        rw [h0, inner_zero_left]
      rw [LinearMap.adjoint_inner_left] at h1
      change inner ℝ p.1 ((e_of H).symm ((e_of H) p.1)) = 0 at h1
      rw [(e_of H).symm_apply_apply p.1] at h1
      exact ne_of_gt (hInnerSelfPos hp) h1
    have hPushIff : ∀ (H : PolyCell3) (p : R3 × ℝ) (x : R3),
        inner ℝ (pushPlane H p).1 (A_of H x) = (pushPlane H p).2 ↔ inner ℝ p.1 x = p.2 := by
      intro H p x
      dsimp only [pushPlane]
      rw [LinearMap.adjoint_inner_left]
      have hAx : A_of H x = (A_of H).linear x + A_of H 0 := by
        simpa only [zero_add] using hAffShift (A_of H) 0 x
      rw [hAx, map_add]
      have hsymm : (e_of H).symm.toLinearMap ((A_of H).linear x) = x :=
        (e_of H).symm_apply_apply x
      rw [hsymm, inner_add_right]
      exact add_right_cancel_iff
    let planes_nz : List (R3 × ℝ) := (cells.flatten).filter (fun p => decide (p.1 ≠ 0))
    have hPlanesNz : ∀ p ∈ planes_nz, p.1 ≠ 0 :=
      fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    let allTgtPlanes : List (R3 × ℝ) :=
      cells.flatMap (fun H => planes_nz.map (pushPlane H))
    have hAllTgtNz : ∀ q ∈ allTgtPlanes, q.1 ≠ 0 := by
      intro q hq
      rcases List.mem_flatMap.mp hq with ⟨H, _, hq_map⟩
      rcases List.mem_map.mp hq_map with ⟨p, hp, rfl⟩
      exact hPushNz H (hPlanesNz p hp)
    rw [Metric.isOpen_iff]
    rintro _ ⟨x₀, hx₀U, rfl⟩
    obtain ⟨R_u, hR_u, hBallU⟩ := Metric.isOpen_iff.mp hOpenU x₀ hx₀U
    let r₀ : ℝ := R_u / 2
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
    let K : Set R3 := Metric.closedBall x₀ r₀
    let S : Set R3 := {x : R3 | dist x x₀ = r₀}
    have hK_sub_U : K ⊆ U :=
      Set.Subset.trans (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith)) hBallU
    have hK_sub_X : K ⊆ X :=
      Set.Subset.trans hK_sub_U (Set.Subset.trans hSubU interior_subset)
    have hBall_sub_K : Metric.ball x₀ r₀ ⊆ K := Metric.ball_subset_closedBall
    have hBall_sub_U : Metric.ball x₀ r₀ ⊆ U := Set.Subset.trans hBall_sub_K hK_sub_U
    have hBall_sub_X : Metric.ball x₀ r₀ ⊆ X := Set.Subset.trans hBall_sub_K hK_sub_X
    have hS_sub_K : S ⊆ K := fun x hx => le_of_eq hx
    have hCompK : IsCompact K := isCompact_closedBall x₀ r₀
    have hClosedFK : IsClosed (F '' K) :=
      (hCompK.image_of_continuousOn (hContF.mono hK_sub_X)).isClosed
    have hClosedS : IsClosed S := isClosed_eq (continuous_id.dist continuous_const) continuous_const
    have hCompS : IsCompact S := IsCompact.of_isClosed_subset hCompK hClosedS hS_sub_K
    have hNeS : S.Nonempty := by
      refine ⟨x₀ + r₀ • e_unit0, ?_⟩
      change dist (x₀ + r₀ • e_unit0) x₀ = r₀
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt hr₀), he_unit0_norm, mul_one]
    have hContDistS : ContinuousOn (fun x : R3 => ‖F x - F x₀‖) S :=
      ((hContF.mono (Set.Subset.trans hS_sub_K hK_sub_X)).sub continuousOn_const).norm
    obtain ⟨x_min, hx_minS, hMinS⟩ := hCompS.exists_isMinOn hNeS hContDistS
    have hx_min_ne : x_min ≠ x₀ := by
      intro heq
      have hd : dist x_min x₀ = r₀ := hx_minS
      rw [heq, dist_self] at hd
      linarith
    have hFx_min_ne : F x_min ≠ F x₀ := fun hFeq =>
      hx_min_ne (hInj (hK_sub_X (hS_sub_K hx_minS))
        (hK_sub_X (Metric.mem_closedBall_self (le_of_lt hr₀))) hFeq)
    let δ : ℝ := ‖F x_min - F x₀‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hFx_min_ne)
    have hS_far : ∀ x ∈ S, δ ≤ ‖F x - F x₀‖ := isMinOn_iff.mp hMinS
    have hFK_in_ball : ∀ y ∈ Metric.ball (F x₀) δ, y ∈ F '' K → y ∈ F '' Metric.ball x₀ r₀ := by
      rintro y hy_ball ⟨x, hxK, rfl⟩
      rw [Metric.mem_closedBall] at hxK
      rcases lt_or_eq_of_le hxK with hlt | heq
      · exact Set.mem_image_of_mem F hlt
      · exfalso
        have hge : δ ≤ ‖F x - F x₀‖ := hS_far x heq
        rw [Metric.mem_ball, dist_eq_norm] at hy_ball
        linarith
    refine ⟨δ, hδ_pos, ?_⟩
    let W_pre : Set R3 := Metric.ball x₀ r₀ ∩ F ⁻¹' Metric.ball (F x₀) δ
    have hOpenWpre : IsOpen W_pre :=
      (hContF.mono hBall_sub_X).isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
    have hx₀_Wpre : x₀ ∈ W_pre :=
      ⟨Metric.mem_ball_self hr₀, Metric.mem_ball_self hδ_pos⟩
    obtain ⟨x_a, hx_a_W, hx_a_avoid⟩ :=
      hAvoidPlanes planes_nz hPlanesNz hOpenWpre ⟨x₀, hx₀_Wpre⟩
    obtain ⟨r_xa, _, hSub_xa, hOpen_Fxa, _⟩ :=
      hAtMostOneWallLocal A_of hInj hPart hEq_Aof Metric.isOpen_ball hBall_sub_X x_a hx_a_W.1
        (fun p hp _ _ hp_eq _ => absurd hp_eq (hx_a_avoid p hp))
    have hFxa_int : F x_a ∈ interior (F '' Metric.ball x₀ r₀) :=
      interior_mono (Set.image_mono hSub_xa) hOpen_Fxa
    let U_start : Set R3 := Metric.ball (F x₀) δ ∩ interior (F '' Metric.ball x₀ r₀)
    have hOpenUstart : IsOpen U_start := Metric.isOpen_ball.inter isOpen_interior
    obtain ⟨y_a, hy_a_U, hy_a_avoid⟩ :=
      hAvoidPlanes allTgtPlanes hAllTgtNz hOpenUstart ⟨F x_a, hx_a_W.2, hFxa_int⟩
    intro y hy_ball
    have hy_in_FK : y ∈ F '' K := by
      rw [← hClosedFK.closure_eq, mem_closure_iff]
      intro V hOV hyV
      let V_sub : Set R3 := V ∩ Metric.ball (F x₀) δ
      have hOVsub : IsOpen V_sub := hOV.inter Metric.isOpen_ball
      obtain ⟨y_b, hy_b_V, _, hSameWall_tgt⟩ :=
        hExistsCodim2FreeEndpoint allTgtPlanes y_a hAllTgtNz hy_a_avoid hOVsub ⟨y, hyV, hy_ball⟩
      let γ : ℝ → R3 := fun t => (1 - t) • y_a + t • y_b
      have hCont_γ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball (F x₀) δ := by
        intro t ⟨ht0, ht1⟩
        exact convex_ball (F x₀) δ hy_a_U.1 hy_b_V.2 (by linarith) ht0 (by ring)
      let S_in : Set ℝ := γ ⁻¹' interior (F '' Metric.ball x₀ r₀)
      let S_out : Set ℝ := γ ⁻¹' (F '' K)ᶜ
      have hOpen_Sin : IsOpen S_in := isOpen_interior.preimage hCont_γ
      have hOpen_Sout : IsOpen S_out := hClosedFK.isOpen_compl.preimage hCont_γ
      have hDisj_S : Disjoint S_in S_out := by
        rw [Set.disjoint_left]
        intro t ht_in ht_out
        exact ht_out (Set.image_mono hBall_sub_K (interior_subset ht_in))
      have hCov_S : Set.Icc (0 : ℝ) 1 ⊆ S_in ∪ S_out := by
        intro t ht
        by_cases hInFK : γ t ∈ F '' K
        · left
          rcases hFK_in_ball (γ t) (hγ_ball t ht) hInFK with ⟨x_t, hx_t_ball, hFxt_eq⟩
          have hx_t_X : x_t ∈ X := hBall_sub_X hx_t_ball
          rw [hPart.2.2] at hx_t_X
          rcases hx_t_X with ⟨H_x, hH_x, hx_t_Hx⟩
          have hAxt_eq : A_of H_x x_t = γ t := (hEq_Aof H_x hH_x hx_t_Hx).symm.trans hFxt_eq
          have hOneWall_xt : ∀ p₁ ∈ planes_nz, ∀ p₂ ∈ planes_nz,
              inner ℝ p₁.1 x_t = p₁.2 → inner ℝ p₂.1 x_t = p₂.2 →
              ∀ w : R3, (inner ℝ p₂.1 w = p₂.2 ↔ inner ℝ p₁.1 w = p₁.2) := by
            intro p₁ hp₁ p₂ hp₂ hp₁_eq hp₂_eq w
            let q₁ : R3 × ℝ := pushPlane H_x p₁
            let q₂ : R3 × ℝ := pushPlane H_x p₂
            have hq₁_mem : q₁ ∈ allTgtPlanes :=
              List.mem_flatMap.mpr ⟨H_x, hH_x, List.mem_map.mpr ⟨p₁, hp₁, rfl⟩⟩
            have hq₂_mem : q₂ ∈ allTgtPlanes :=
              List.mem_flatMap.mpr ⟨H_x, hH_x, List.mem_map.mpr ⟨p₂, hp₂, rfl⟩⟩
            have hq₁_hit : inner ℝ q₁.1 (γ t) = q₁.2 := by
              rw [← hAxt_eq]; exact (hPushIff H_x p₁ x_t).mpr hp₁_eq
            have hq₂_hit : inner ℝ q₂.1 (γ t) = q₂.2 := by
              rw [← hAxt_eq]; exact (hPushIff H_x p₂ x_t).mpr hp₂_eq
            rw [← hPushIff H_x p₂ w, ← hPushIff H_x p₁ w]
            exact hSameWall_tgt t q₁ hq₁_mem q₂ hq₂_mem hq₁_hit hq₂_hit (A_of H_x w)
          obtain ⟨r_xt, _, hSub_xt, hOpen_Fxt, _⟩ :=
            hAtMostOneWallLocal A_of hInj hPart hEq_Aof Metric.isOpen_ball hBall_sub_X
              x_t hx_t_ball hOneWall_xt
          change γ t ∈ interior (F '' Metric.ball x₀ r₀)
          rw [← hFxt_eq]
          exact interior_mono (Set.image_mono hSub_xt) hOpen_Fxt
        · exact Or.inr hInFK
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have h0_Sin : (0 : ℝ) ∈ S_in := by
        change γ 0 ∈ interior (F '' Metric.ball x₀ r₀)
        have hγ0 : γ 0 = y_a := by dsimp [γ]; simp
        rw [hγ0]
        exact hy_a_U.2
      have hAllSin : Set.Icc (0 : ℝ) 1 ⊆ S_in :=
        isPreconnected_Icc.subset_left_of_subset_union hOpen_Sin hOpen_Sout hDisj_S
          hCov_S ⟨0, h0_mem, h0_Sin⟩
      have h1_Sin : γ 1 ∈ interior (F '' Metric.ball x₀ r₀) := hAllSin h1_mem
      have hγ1 : γ 1 = y_b := by dsimp [γ]; simp
      rw [hγ1] at h1_Sin
      exact ⟨y_b, hy_b_V.1, Set.image_mono hBall_sub_K (interior_subset h1_Sin)⟩
    exact Set.image_mono hBall_sub_U (hFK_in_ball y hy_ball hy_in_FK)
  
  · intro σ X F hσ hPA hInj hPreconn hSeed
    obtain ⟨hContF, cells, hPart, hAff⟩ := hPA
    obtain ⟨x₀, r₀, hr₀, hSeedSub, A₀, hSeedSign, hSeedEq⟩ := hSeed
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if hH : H ∈ cells then Classical.choose (hAff H hH) else AffineMap.id ℝ R3
    have hEq_Aof : ∀ H ∈ cells, Set.EqOn F (A_of H) (polyCellSet H) := by
      intro H hH
      dsimp only [A_of]
      rw [dif_pos hH]
      exact Classical.choose_spec (hAff H hH)
    have hSubCellX : ∀ H ∈ cells, polyCellSet H ⊆ X := by
      intro H hH x hx; rw [hPart.2.2]; exact ⟨H, hH, hx⟩
    have hBallMeetsCellInt : ∀ (z : R3) {r : ℝ}, 0 < r → Metric.ball z r ⊆ X →
        ∃ H ∈ cells, (interior (polyCellSet H) ∩ Metric.ball z r).Nonempty := by
      intro z r hr hSubX
      have hzX : z ∈ X := hSubX (Metric.mem_ball_self hr)
      rw [hPart.2.2] at hzX
      rcases hzX with ⟨H, hH, hzH⟩
      rw [← hRegCell H (hPart.1 H hH)] at hzH
      obtain ⟨w, hw_ball, hw_int⟩ :=
        mem_closure_iff.mp hzH (Metric.ball z r) Metric.isOpen_ball (Metric.mem_ball_self hr)
      exact ⟨H, hH, w, hw_int, hw_ball⟩
    let planes_nz : List (R3 × ℝ) := (cells.flatten).filter (fun p => decide (p.1 ≠ 0))
    have hPlanesNz : ∀ p ∈ planes_nz, p.1 ≠ 0 :=
      fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2
    have hBallSignConst : ∀ (x_c : R3) {ε : ℝ} {U₀ U₁ : Set R3} {A₀' A₁' : R3 →ᵃ[ℝ] R3},
        0 < ε → Metric.ball x_c ε ⊆ interior X →
        IsOpen U₀ → U₀.Nonempty → U₀ ⊆ Metric.ball x_c ε → Set.EqOn F A₀' U₀ →
        IsOpen U₁ → U₁.Nonempty → U₁ ⊆ Metric.ball x_c ε → Set.EqOn F A₁' U₁ →
        0 < LinearMap.det A₀'.linear * LinearMap.det A₁'.linear := by
      intro x_c ε U₀ U₁ A₀' A₁' _hε hBallInt hOpenU₀ hNeU₀ hSubU₀ hEqU₀
        hOpenU₁ hNeU₁ hSubU₁ hEqU₁
      have hBallSubX : Metric.ball x_c ε ⊆ X := Set.Subset.trans hBallInt interior_subset
      obtain ⟨p₀, hp₀U₀, hp₀_avoid⟩ := hAvoidPlanes planes_nz hPlanesNz hOpenU₀ hNeU₀
      obtain ⟨p₁, hp₁U₁, _, hSameWall⟩ :=
        hExistsCodim2FreeEndpoint planes_nz p₀ hPlanesNz hp₀_avoid hOpenU₁ hNeU₁
      let γ : ℝ → R3 := fun t => (1 - t) • p₀ + t • p₁
      have hγ_shift : ∀ t : ℝ, γ t = p₀ + t • (p₁ - p₀) := by
        intro t; dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x_c ε := by
        intro t ⟨ht0, ht1⟩
        exact convex_ball x_c ε (hSubU₀ hp₀U₀) (hSubU₁ hp₁U₁) (by linarith) ht0 (by ring)
      let S_pos : Set ℝ := {t : ℝ | ∃ r > 0, Metric.ball (γ t) r ⊆ X ∧
        ∀ A : R3 →ᵃ[ℝ] R3,
          (∃ W : Set R3, IsOpen W ∧ W.Nonempty ∧ W ⊆ Metric.ball (γ t) r ∧ Set.EqOn F A W) →
          0 < LinearMap.det A.linear}
      let S_neg : Set ℝ := {t : ℝ | ∃ r > 0, Metric.ball (γ t) r ⊆ X ∧
        ∀ A : R3 →ᵃ[ℝ] R3,
          (∃ W : Set R3, IsOpen W ∧ W.Nonempty ∧ W ⊆ Metric.ball (γ t) r ∧ Set.EqOn F A W) →
          LinearMap.det A.linear < 0}
      have hOpen_Spos : IsOpen S_pos := by
        rw [Metric.isOpen_iff]
        rintro t ⟨r, hr, hSubX, hProp⟩
        let L_step : ℝ := 2 * (‖p₁ - p₀‖ + 1)
        have hL_pos : 0 < L_step := by dsimp [L_step]; linarith [norm_nonneg (p₁ - p₀)]
        refine ⟨r / L_step, div_pos hr hL_pos, fun t' ht' => ?_⟩
        have ht'_lt : |t' - t| < r / L_step := by rwa [Metric.mem_ball, Real.dist_eq] at ht'
        have hγ_dist : dist (γ t') (γ t) < r / 2 := by
          have hdiff : γ t' - γ t = (t' - t) • (p₁ - p₀) := by
            rw [hγ_shift t', hγ_shift t, add_sub_add_left_eq_sub, ← sub_smul]
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
          have h1 : |t' - t| * ‖p₁ - p₀‖ ≤ |t' - t| * (‖p₁ - p₀‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          have h2 : |t' - t| * (‖p₁ - p₀‖ + 1) < (r / L_step) * (‖p₁ - p₀‖ + 1) :=
            mul_lt_mul_of_pos_right ht'_lt (by linarith [norm_nonneg (p₁ - p₀)])
          have h3 : (r / L_step) * (‖p₁ - p₀‖ + 1) = r / 2 := by
            dsimp only [L_step]; field_simp [ne_of_gt hL_pos]
          linarith
        have hBallSub : Metric.ball (γ t') (r / 2) ⊆ Metric.ball (γ t) r := by
          intro w hw
          rw [Metric.mem_ball] at hw ⊢
          calc dist w (γ t) ≤ dist w (γ t') + dist (γ t') (γ t) := dist_triangle _ _ _
            _ < r / 2 + r / 2 := add_lt_add hw hγ_dist
            _ = r := by ring
        exact ⟨r / 2, by linarith, Set.Subset.trans hBallSub hSubX,
          fun A ⟨W, hOW, hNeW, hSubW, hEqW⟩ =>
            hProp A ⟨W, hOW, hNeW, Set.Subset.trans hSubW hBallSub, hEqW⟩⟩
      have hOpen_Sneg : IsOpen S_neg := by
        rw [Metric.isOpen_iff]
        rintro t ⟨r, hr, hSubX, hProp⟩
        let L_step : ℝ := 2 * (‖p₁ - p₀‖ + 1)
        have hL_pos : 0 < L_step := by dsimp [L_step]; linarith [norm_nonneg (p₁ - p₀)]
        refine ⟨r / L_step, div_pos hr hL_pos, fun t' ht' => ?_⟩
        have ht'_lt : |t' - t| < r / L_step := by rwa [Metric.mem_ball, Real.dist_eq] at ht'
        have hγ_dist : dist (γ t') (γ t) < r / 2 := by
          have hdiff : γ t' - γ t = (t' - t) • (p₁ - p₀) := by
            rw [hγ_shift t', hγ_shift t, add_sub_add_left_eq_sub, ← sub_smul]
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
          have h1 : |t' - t| * ‖p₁ - p₀‖ ≤ |t' - t| * (‖p₁ - p₀‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          have h2 : |t' - t| * (‖p₁ - p₀‖ + 1) < (r / L_step) * (‖p₁ - p₀‖ + 1) :=
            mul_lt_mul_of_pos_right ht'_lt (by linarith [norm_nonneg (p₁ - p₀)])
          have h3 : (r / L_step) * (‖p₁ - p₀‖ + 1) = r / 2 := by
            dsimp only [L_step]; field_simp [ne_of_gt hL_pos]
          linarith
        have hBallSub : Metric.ball (γ t') (r / 2) ⊆ Metric.ball (γ t) r := by
          intro w hw
          rw [Metric.mem_ball] at hw ⊢
          calc dist w (γ t) ≤ dist w (γ t') + dist (γ t') (γ t) := dist_triangle _ _ _
            _ < r / 2 + r / 2 := add_lt_add hw hγ_dist
            _ = r := by ring
        exact ⟨r / 2, by linarith, Set.Subset.trans hBallSub hSubX,
          fun A ⟨W, hOW, hNeW, hSubW, hEqW⟩ =>
            hProp A ⟨W, hOW, hNeW, Set.Subset.trans hSubW hBallSub, hEqW⟩⟩
      have hDisj_S : Disjoint S_pos S_neg := by
        rw [Set.disjoint_left]
        rintro t ⟨r₁, hr₁, hSub₁, hPos⟩ ⟨r₂, hr₂, _, hNeg⟩
        let r : ℝ := min r₁ r₂
        have hr : 0 < r := lt_min hr₁ hr₂
        have hSub_r₁ : Metric.ball (γ t) r ⊆ Metric.ball (γ t) r₁ :=
          Metric.ball_subset_ball (min_le_left _ _)
        have hSub_r₂ : Metric.ball (γ t) r ⊆ Metric.ball (γ t) r₂ :=
          Metric.ball_subset_ball (min_le_right _ _)
        obtain ⟨H, hH, hMeet⟩ := hBallMeetsCellInt (γ t) hr (Set.Subset.trans hSub_r₁ hSub₁)
        let W : Set R3 := interior (polyCellSet H) ∩ Metric.ball (γ t) r
        have hOW : IsOpen W := isOpen_interior.inter Metric.isOpen_ball
        have hEqW : Set.EqOn F (A_of H) W :=
          (hEq_Aof H hH).mono (Set.Subset.trans Set.inter_subset_left interior_subset)
        have h1 : 0 < LinearMap.det (A_of H).linear :=
          hPos (A_of H) ⟨W, hOW, hMeet, Set.Subset.trans Set.inter_subset_right hSub_r₁, hEqW⟩
        have h2 : LinearMap.det (A_of H).linear < 0 :=
          hNeg (A_of H) ⟨W, hOW, hMeet, Set.Subset.trans Set.inter_subset_right hSub_r₂, hEqW⟩
        linarith
      have hCov_S : Set.Icc (0 : ℝ) 1 ⊆ S_pos ∪ S_neg := by
        intro t ht
        obtain ⟨r_t, hr_t, hSub_rt, _, hCases⟩ :=
          hAtMostOneWallLocal A_of hInj hPart hEq_Aof Metric.isOpen_ball hBallSubX
            (γ t) (hγ_ball t ht) (hSameWall t)
        rcases hCases with hPos | hNeg
        · exact Or.inl ⟨r_t, hr_t, Set.Subset.trans hSub_rt hBallSubX, hPos⟩
        · exact Or.inr ⟨r_t, hr_t, Set.Subset.trans hSub_rt hBallSubX, hNeg⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hγ0 : γ 0 = p₀ := by dsimp [γ]; simp
      have hγ1 : γ 1 = p₁ := by dsimp [γ]; simp
      rcases hCov_S h0_mem with h0_pos | h0_neg
      · have hAllPos : Set.Icc (0 : ℝ) 1 ⊆ S_pos :=
          isPreconnected_Icc.subset_left_of_subset_union hOpen_Spos hOpen_Sneg hDisj_S
            hCov_S ⟨0, h0_mem, h0_pos⟩
        rcases hAllPos h0_mem with ⟨r_a, hr_a, _, hPosA⟩
        rcases hAllPos h1_mem with ⟨r_b, hr_b, _, hPosB⟩
        have hDet0 : 0 < LinearMap.det A₀'.linear :=
          hPosA A₀' ⟨U₀ ∩ Metric.ball (γ 0) r_a, hOpenU₀.inter Metric.isOpen_ball,
            ⟨p₀, hp₀U₀, by rw [hγ0]; exact Metric.mem_ball_self hr_a⟩,
            Set.inter_subset_right, hEqU₀.mono Set.inter_subset_left⟩
        have hDet1 : 0 < LinearMap.det A₁'.linear :=
          hPosB A₁' ⟨U₁ ∩ Metric.ball (γ 1) r_b, hOpenU₁.inter Metric.isOpen_ball,
            ⟨p₁, hp₁U₁, by rw [hγ1]; exact Metric.mem_ball_self hr_b⟩,
            Set.inter_subset_right, hEqU₁.mono Set.inter_subset_left⟩
        exact mul_pos hDet0 hDet1
      · have hAllNeg : Set.Icc (0 : ℝ) 1 ⊆ S_neg :=
          isPreconnected_Icc.subset_right_of_subset_union hOpen_Spos hOpen_Sneg hDisj_S
            hCov_S ⟨0, h0_mem, h0_neg⟩
        rcases hAllNeg h0_mem with ⟨r_a, hr_a, _, hNegA⟩
        rcases hAllNeg h1_mem with ⟨r_b, hr_b, _, hNegB⟩
        have hDet0 : LinearMap.det A₀'.linear < 0 :=
          hNegA A₀' ⟨U₀ ∩ Metric.ball (γ 0) r_a, hOpenU₀.inter Metric.isOpen_ball,
            ⟨p₀, hp₀U₀, by rw [hγ0]; exact Metric.mem_ball_self hr_a⟩,
            Set.inter_subset_right, hEqU₀.mono Set.inter_subset_left⟩
        have hDet1 : LinearMap.det A₁'.linear < 0 :=
          hNegB A₁' ⟨U₁ ∩ Metric.ball (γ 1) r_b, hOpenU₁.inter Metric.isOpen_ball,
            ⟨p₁, hp₁U₁, by rw [hγ1]; exact Metric.mem_ball_self hr_b⟩,
            Set.inter_subset_right, hEqU₁.mono Set.inter_subset_left⟩
        exact mul_pos_of_neg_of_neg hDet0 hDet1
    let V_pos : Set R3 := {x : R3 | ∃ ε > 0, Metric.ball x ε ⊆ interior X ∧
      ∀ H ∈ cells, (interior (polyCellSet H) ∩ Metric.ball x ε).Nonempty →
        0 < σ * LinearMap.det (A_of H).linear}
    let V_neg : Set R3 := {x : R3 | ∃ ε > 0, Metric.ball x ε ⊆ interior X ∧
      ∀ H ∈ cells, (interior (polyCellSet H) ∩ Metric.ball x ε).Nonempty →
        σ * LinearMap.det (A_of H).linear < 0}
    have hOpen_Vpos : IsOpen V_pos := by
      rw [Metric.isOpen_iff]
      rintro x ⟨ε, hε, hSubInt, hProp⟩
      refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
      have hSubBall : Metric.ball y (ε / 2) ⊆ Metric.ball x ε := by
        intro w hw
        rw [Metric.mem_ball] at hy hw ⊢
        calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hw hy
          _ = ε := by ring
      exact ⟨ε / 2, by linarith, Set.Subset.trans hSubBall hSubInt,
        fun H hH hNe => hProp H hH (hNe.mono (Set.inter_subset_inter_right _ hSubBall))⟩
    have hOpen_Vneg : IsOpen V_neg := by
      rw [Metric.isOpen_iff]
      rintro x ⟨ε, hε, hSubInt, hProp⟩
      refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
      have hSubBall : Metric.ball y (ε / 2) ⊆ Metric.ball x ε := by
        intro w hw
        rw [Metric.mem_ball] at hy hw ⊢
        calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hw hy
          _ = ε := by ring
      exact ⟨ε / 2, by linarith, Set.Subset.trans hSubBall hSubInt,
        fun H hH hNe => hProp H hH (hNe.mono (Set.inter_subset_inter_right _ hSubBall))⟩
    have hDisj_V : Disjoint V_pos V_neg := by
      rw [Set.disjoint_left]
      rintro x ⟨ε₁, hε₁, hSub₁, hPos⟩ ⟨ε₂, hε₂, _, hNeg⟩
      let ε : ℝ := min ε₁ ε₂
      have hε : 0 < ε := lt_min hε₁ hε₂
      have hSub_1 : Metric.ball x ε ⊆ Metric.ball x ε₁ := Metric.ball_subset_ball (min_le_left _ _)
      have hSub_2 : Metric.ball x ε ⊆ Metric.ball x ε₂ := Metric.ball_subset_ball (min_le_right _ _)
      obtain ⟨H, hH, hMeet⟩ := hBallMeetsCellInt x hε
        (Set.Subset.trans hSub_1 (Set.Subset.trans hSub₁ interior_subset))
      have h1 : 0 < σ * LinearMap.det (A_of H).linear :=
        hPos H hH (hMeet.mono (Set.inter_subset_inter_right _ hSub_1))
      have h2 : σ * LinearMap.det (A_of H).linear < 0 :=
        hNeg H hH (hMeet.mono (Set.inter_subset_inter_right _ hSub_2))
      linarith
    have hCov_V : interior X ⊆ V_pos ∪ V_neg := by
      intro x hx
      obtain ⟨ε, hε, hSubInt⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      obtain ⟨H₀, hH₀, hMeet₀⟩ := hBallMeetsCellInt x hε (Set.Subset.trans hSubInt interior_subset)
      let U₀ : Set R3 := interior (polyCellSet H₀) ∩ Metric.ball x ε
      have hOU₀ : IsOpen U₀ := isOpen_interior.inter Metric.isOpen_ball
      have hEqU₀ : Set.EqOn F (A_of H₀) U₀ :=
        (hEq_Aof H₀ hH₀).mono (Set.Subset.trans Set.inter_subset_left interior_subset)
      have hDet₀_ne : LinearMap.det (A_of H₀).linear ≠ 0 :=
        (hAffInjDet hInj hOU₀ hMeet₀
          (Set.Subset.trans Set.inter_subset_right (Set.Subset.trans hSubInt interior_subset))
          hEqU₀).2
      have hSigDet₀_ne : σ * LinearMap.det (A_of H₀).linear ≠ 0 := mul_ne_zero hσ_ne hDet₀_ne
      rcases lt_or_gt_of_ne hSigDet₀_ne with hNeg₀ | hPos₀
      · right
        refine ⟨ε, hε, hSubInt, fun H hH hMeetH => ?_⟩
        have hProd : 0 < LinearMap.det (A_of H₀).linear * LinearMap.det (A_of H).linear :=
          hBallSignConst x hε hSubInt
            hOU₀ hMeet₀ Set.inter_subset_right hEqU₀
            (isOpen_interior.inter Metric.isOpen_ball) hMeetH Set.inter_subset_right
            ((hEq_Aof H hH).mono (Set.Subset.trans Set.inter_subset_left interior_subset))
        have hSigProd : 0 < (σ * LinearMap.det (A_of H₀).linear) *
            (σ * LinearMap.det (A_of H).linear) := by
          calc 0 < LinearMap.det (A_of H₀).linear * LinearMap.det (A_of H).linear := hProd
            _ = (σ * σ) * (LinearMap.det (A_of H₀).linear * LinearMap.det (A_of H).linear) := by
              rw [hσ_sq, one_mul]
            _ = (σ * LinearMap.det (A_of H₀).linear) * (σ * LinearMap.det (A_of H).linear) := by
              ring
        nlinarith
      · left
        refine ⟨ε, hε, hSubInt, fun H hH hMeetH => ?_⟩
        have hProd : 0 < LinearMap.det (A_of H₀).linear * LinearMap.det (A_of H).linear :=
          hBallSignConst x hε hSubInt
            hOU₀ hMeet₀ Set.inter_subset_right hEqU₀
            (isOpen_interior.inter Metric.isOpen_ball) hMeetH Set.inter_subset_right
            ((hEq_Aof H hH).mono (Set.Subset.trans Set.inter_subset_left interior_subset))
        have hSigProd : 0 < (σ * LinearMap.det (A_of H₀).linear) *
            (σ * LinearMap.det (A_of H).linear) := by
          calc 0 < LinearMap.det (A_of H₀).linear * LinearMap.det (A_of H).linear := hProd
            _ = (σ * σ) * (LinearMap.det (A_of H₀).linear * LinearMap.det (A_of H).linear) := by
              rw [hσ_sq, one_mul]
            _ = (σ * LinearMap.det (A_of H₀).linear) * (σ * LinearMap.det (A_of H).linear) := by
              ring
        nlinarith
    have hx₀_Vpos : x₀ ∈ interior X ∩ V_pos := by
      refine ⟨hSeedSub (Metric.mem_ball_self hr₀), r₀, hr₀, hSeedSub, fun H hH hMeet => ?_⟩
      have hLinEq : (A_of H).linear = A₀.linear :=
        hAffUnique (isOpen_interior.inter Metric.isOpen_ball) hMeet
          ((hEq_Aof H hH).mono (Set.Subset.trans Set.inter_subset_left interior_subset))
          (hSeedEq.mono Set.inter_subset_right)
      rwa [hLinEq]
    have hAllIntPos : interior X ⊆ V_pos :=
      hPreconn.subset_left_of_subset_union hOpen_Vpos hOpen_Vneg hDisj_V hCov_V ⟨x₀, hx₀_Vpos⟩
    refine ⟨hContF, cells, hPart, fun H hH => ⟨A_of H, ?_, hEq_Aof H hH⟩⟩
    obtain ⟨z, hz_intH⟩ := hPart.1 H hH
    have hz_intX : z ∈ interior X := interior_mono (hSubCellX H hH) hz_intH
    rcases hAllIntPos hz_intX with ⟨ε, hε, _, hPropZ⟩
    exact hPropZ H hH ⟨z, hz_intH, Metric.mem_ball_self hε⟩
  
  · intro M R_box seedCells hR hClosedM hSubCube hRegM hDichot
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let cubeCell : PolyCell3 :=
      [(e₀, R_box), (-e₀, R_box), (e₁, R_box), (-e₁, R_box), (e₂, R_box), (-e₂, R_box)]
    have he₀ : ∀ x : R3, inner ℝ e₀ x = x 0 := by
      intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₀, BraidClosure.mkR3]
    have he₁ : ∀ x : R3, inner ℝ e₁ x = x 1 := by
      intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₁, BraidClosure.mkR3]
    have he₂ : ∀ x : R3, inner ℝ e₂ x = x 2 := by
      intro x; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [e₂, BraidClosure.mkR3]
    have hCubeCellEq : polyCellSet cubeCell = closedCube3 R_box := by
      ext x
      simp only [polyCellSet, cubeCell, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, inner_neg_left, he₀, he₁, he₂, closedCube3, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
        fin_cases i
        · change |x 0| ≤ R_box; exact abs_le.mpr ⟨by linarith, h0a⟩
        · change |x 1| ≤ R_box; exact abs_le.mpr ⟨by linarith, h1a⟩
        · change |x 2| ≤ R_box; exact abs_le.mpr ⟨by linarith, h2a⟩
      · intro hx
        have h0 := abs_le.mp (hx 0)
        have h1 := abs_le.mp (hx 1)
        have h2 := abs_le.mp (hx 2)
        exact ⟨h0.2, by linarith, h1.2, by linarith, h2.2, by linarith⟩
    have hOpenCube : IsOpen (openCube3 R_box) := by
      have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
        ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hCubeIntNe : (interior (polyCellSet cubeCell)).Nonempty := by
      refine ⟨0, mem_interior.mpr ⟨openCube3 R_box, ?_, hOpenCube, ?_⟩⟩
      · rw [hCubeCellEq]
        exact fun x hx i => le_of_lt (hx i)
      · intro i
        change |(0 : R3) i| < R_box
        simp [hR]
    have hCubePart : IsPolyCellPartition (closedCube3 R_box) [cubeCell] := by
      rw [← hCubeCellEq]
      exact hSinglePart cubeCell hCubeIntNe
    let chambers : List PolyCell3 := refinePlanes [cubeCell] seedCells.flatten
    obtain ⟨hPart_ch, hSub_ch, hSign_ch⟩ := hRefinePlanes seedCells.flatten [cubeCell] hCubePart
    have hSubCube_ch : ∀ Q ∈ chambers, polyCellSet Q ⊆ closedCube3 R_box := by
      intro Q hQ
      rcases hSub_ch Q hQ with ⟨H, hH, hSubQ⟩
      rw [List.mem_singleton] at hH
      rw [← hCubeCellEq, ← hH]
      exact hSubQ
    let cells_M : List PolyCell3 :=
      chambers.filter (fun Q => decide (interior (polyCellSet Q) ∩ interior M).Nonempty)
    refine ⟨cells_M, ?_, ?_, ?_⟩
    · intro Q hQ
      exact hPart_ch.1 Q (List.mem_of_mem_filter hQ)
    · rw [hPairwiseIff]
      exact List.Pairwise.filter _ ((hPairwiseIff chambers).mp hPart_ch.2.1)
    · refine Set.Subset.antisymm ?_ ?_
      · let U_cov : Set R3 := {x : R3 | ∃ Q ∈ cells_M, x ∈ polyCellSet Q}
        have hClosed_cov : IsClosed U_cov := hClosedCellList cells_M
        rw [← hRegM]
        refine closure_minimal ?_ hClosed_cov
        intro y hy_intM
        have hy_cube : y ∈ closedCube3 R_box := hSubCube (interior_subset hy_intM)
        rw [hPart_ch.2.2] at hy_cube
        rcases hy_cube with ⟨Q₁, hQ₁, hyQ₁⟩
        have hy_clos : y ∈ closure (interior (polyCellSet Q₁)) := by
          rwa [hRegCell Q₁ (hPart_ch.1 Q₁ hQ₁)]
        obtain ⟨z, hz_intM, hz_intQ₁⟩ :=
          mem_closure_iff.mp hy_clos (interior M) isOpen_interior hy_intM
        have hQ₁_M : Q₁ ∈ cells_M :=
          List.mem_filter.mpr ⟨hQ₁, decide_eq_true ⟨z, hz_intQ₁, hz_intM⟩⟩
        exact ⟨Q₁, hQ₁_M, hyQ₁⟩
      · rintro x ⟨Q, hQ, hxQ⟩
        have hQ_filt := List.mem_filter.mp hQ
        have hQ_ch : Q ∈ chambers := hQ_filt.1
        have hQ_inter : (interior (polyCellSet Q) ∩ interior M).Nonempty :=
          of_decide_eq_true hQ_filt.2
        have hIntSub : interior (polyCellSet Q) ⊆ interior M :=
          hDichot Q (hPart_ch.1 Q hQ_ch) (hSubCube_ch Q hQ_ch)
            (fun H hH p hp hp_ne => hSign_ch Q hQ_ch p (List.mem_flatten.mpr ⟨H, hH, hp⟩) hp_ne)
            hQ_inter
        have hClosSub : polyCellSet Q ⊆ M := by
          rw [← hRegCell Q (hPart_ch.1 Q hQ_ch), ← hClosedM.closure_eq]
          exact closure_mono (Set.Subset.trans hIntSub interior_subset)
        exact hClosSub hxQ

