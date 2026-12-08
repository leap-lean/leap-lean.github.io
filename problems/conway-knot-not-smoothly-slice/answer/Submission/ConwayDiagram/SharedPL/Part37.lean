import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.SharedPL.Part34
import Submission.ConwayDiagram.SharedPL.Part35
import Submission.ConwayDiagram.SharedPL.Part36

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem arrangement_flag_triangulation_combman3 : Simplicial2EulerLeOneProp →
    ∀ (M M₀ : Set R3) (cells_M₀ : List PolyCell3) (δ_mesh : ℝ),
      M₀ ⊆ M →
      M₀.Nonempty →
      IsCompact M₀ →
      IsPreconnected M₀ →
      IsPolyCellPartition M₀ cells_M₀ →
      M₀ \ interior M₀ = M₀ ∩ (M \ interior M) →
      0 < δ_mesh →
      (∀ y ∈ M₀ \ interior M₀, ∀ ρ : ℝ, 0 < ρ →
        ∃ V : Set R3,
          IsOpen V ∧
          y ∈ V ∧
          V ⊆ Metric.ball y ρ ∧
          (V ∩ interior M₀).Nonempty ∧
          IsPreconnected (V ∩ interior M₀) ∧
          (V \ M₀).Nonempty ∧
          IsPreconnected (V \ M₀)) →
      (∀ (W : Set R3) (lines : List (R3 × R3)),
        IsOpen W →
        IsPreconnected W →
        IsPreconnected (W \ {x : R3 | ∃ l ∈ lines, ∃ t : ℝ, x = l.1 + t • l.2})) →
      ∃ K₀ : CombMan3,
        IsValidCombMan3 M K₀ ∧
        Set.InjOn K₀.geomMap K₀.carrier ∧
        K₀.geomMap '' K₀.carrier = M₀ ∧
        K₀.geomMap '' K₀.bdryCarrier = M₀ \ interior M₀ ∧
        K₀.newBdryCarrier = ∅ ∧
        (∀ t ∈ K₀.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t,
          ‖K₀.pos u - K₀.pos v‖ < δ_mesh) :=
by
  intro hEulerLe1 M M₀ cells_M₀ δ_mesh hSub_M₀ hM₀_ne hComp_M₀ hPreconn_M₀
    hPart_M₀ hBdry_M₀ hδ_pos hLocalBdry hAvoidLines
  obtain ⟨y_max, _, hy_max⟩ :=
    hComp_M₀.exists_isMaxOn hM₀_ne continuous_norm.continuousOn
  have hy_max' : ∀ y ∈ M₀, ‖y‖ ≤ ‖y_max‖ := isMaxOn_iff.mp hy_max
  let R_box : ℝ := ‖y_max‖ + 1
  have hR_box : 0 < R_box := by
    dsimp only [R_box]
    linarith [norm_nonneg y_max]
  have hM₀_cube : M₀ ⊆ openCube3 R_box := by
    intro y hy i
    have hnorm_le : ‖y‖ ≤ ‖y_max‖ := hy_max' y hy
    have hcoord : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    dsimp only [R_box]
    linarith
  let N_grid : ℕ := Nat.ceil (4 * R_box / δ_mesh) + 1
  have hN_grid_ge1 : 1 ≤ N_grid := Nat.le_add_left 1 _
  have hN_grid_pos : (0 : ℝ) < (N_grid : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN_grid_ge1)
  have hMesh_bound : 2 * (R_box / (N_grid : ℝ)) < δ_mesh := by
    have hceil : 4 * R_box / δ_mesh ≤ (Nat.ceil (4 * R_box / δ_mesh) : ℝ) :=
      Nat.le_ceil (4 * R_box / δ_mesh)
    have hlt_N : 4 * R_box / δ_mesh < (N_grid : ℝ) := by
      dsimp only [N_grid]
      push_cast
      linarith
    have hmul1 : 4 * R_box < (N_grid : ℝ) * δ_mesh := (div_lt_iff₀ hδ_pos).mp hlt_N
    have hdiv1 : R_box / (N_grid : ℝ) < δ_mesh / 4 := by
      rw [div_lt_div_iff₀ hN_grid_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  let planes : List (R3 × ℝ) :=
    arrGridPlanes R_box N_grid ++
      (cells_M₀.flatMap id).filter (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))
  have hAxisNe0 : ∀ j : Fin 3, arrAxisVec j ≠ 0 := by
    intro j h0
    have hj : (arrAxisVec j) j = (0 : R3) j := congrArg (fun x : R3 => x j) h0
    fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
  have hGrid : HasCubeGridPlanes planes R_box N_grid := by
    refine ⟨hR_box, hN_grid_ge1, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hG | hF
      · simp only [arrGridPlanes, List.mem_flatMap, List.mem_map] at hG
        rcases hG with ⟨j, _, _, _, rfl⟩
        exact hAxisNe0 j
      · rw [List.mem_filter] at hF
        exact @of_decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hF.2
    · intro p hp
      exact List.mem_append_left _ hp
  have hCellsPlanes : ∀ H ∈ cells_M₀, ∀ p ∈ H, p.1 ≠ 0 → p ∈ planes := by
    intro H hH p hpH hp0
    refine List.mem_append_right _ ?_
    rw [List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨H, hH, hpH⟩, ?_⟩
    exact @decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hp0
  have hSpec2 : ArrPosetDiamondAndCarrierSpec planes R_box N_grid :=
    arrangement_face_poset_barycenters_and_carrier_bij planes R_box N_grid hGrid
  have hSpec3 : ArrPolytopeAndCentralEulerSpec planes R_box :=
    polytope_and_central_arrangement_euler_eq_two planes R_box N_grid hGrid hSpec2
  obtain ⟨chambers_in, chambers_out, hSpec4⟩ :=
    pl_manifold_chamber_partition_and_local_chamber_conn M₀ cells_M₀ R_box N_grid planes
      hGrid hSpec2 hM₀_cube hM₀_ne hComp_M₀ hPart_M₀ hCellsPlanes hLocalBdry hAvoidLines
  obtain ⟨hCl6, hImgBdry_K₀, hCl7, hCl8⟩ :=
    graded_poset_combman3_links_and_bdry hEulerLe1 M₀ planes R_box N_grid
      chambers_in chambers_out hGrid hSpec2 hSpec3 hSpec4
  rcases hSpec4 with ⟨hChIn_ne, _, hChUnion, hM₀_eq_union, _⟩
  have hChIn_rk3 : ∀ τ ∈ chambers_in, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 := by
    intro τ hτ
    have hmem : τ ∈ chambers_in ∪ chambers_out := Finset.mem_union_left chambers_out hτ
    rw [hChUnion] at hmem
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem
  rcases hSpec2 with ⟨hLe_refl, hLe_trans, _, _, hClosedChar, hSubIff, _, _, _, hVerts0,
    _, _, _, hDiam, _, _, _, _, _, _, hCombBundle⟩
  let K₀ : CombMan3 := arrBuildCombMan3 planes R_box chambers_in
  obtain ⟨_, _, _, hPosEq, hTetsNe, hTetsNodup, hVertInTet, hDetPos,
      hInjCarrier, hImgCarrier, hNewBdry, hOldBdry, hTetFlags, _⟩ :=
    hCombBundle chambers_in hChIn_ne hChIn_rk3
  have hImg_K₀ : K₀.geomMap '' K₀.carrier = M₀ := hImgCarrier.trans hM₀_eq_union.symm
  have hSimplexCompact : ∀ s : Finset (Fin K₀.n), IsCompact (simplexCarrier K₀.n s) := by
    intro s
    let boxN : Set (Fin K₀.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact boxN := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed1 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} := by
      have hEq : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} =
          ⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hClosed2 : IsClosed {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hClosed3 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ s → w i = 0} := by
      have hEq : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ s → w i = 0} =
          ⋂ i : Fin K₀.n, if i ∈ s then Set.univ else {w : Fin K₀.n → ℝ | w i = 0} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hw i
          by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, hw i hi]
        · intro hw i hi
          have hwi := hw i
          simp [hi] at hwi
          exact hwi
      rw [hEq]
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simp [hi]; exact isClosed_eq (continuous_apply i) continuous_const
    have hClosedSimp : IsClosed (simplexCarrier K₀.n s) := by
      have hEq : simplexCarrier K₀.n s =
          {w | ∀ i, 0 ≤ w i} ∩ ({w | ∑ i, w i = 1} ∩ {w | ∀ i, i ∉ s → w i = 0}) := rfl
      rw [hEq]
      exact hClosed1.inter (hClosed2.inter hClosed3)
    refine IsCompact.of_isClosed_subset hCompBox hClosedSimp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin K₀.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hListCompact : ∀ L : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
      IsCompact {w : Fin K₀.n → ℝ | ∃ t ∈ L, w ∈ simplexCarrier K₀.n (tetFinset t)} := by
    intro L
    induction L with
    | nil =>
      have hEq : {w : Fin K₀.n → ℝ | ∃ t ∈ ([] : List _), w ∈ simplexCarrier K₀.n (tetFinset t)} = ∅ := by
        ext w; simp
      rw [hEq]
      exact isCompact_empty
    | cons t₀ ts ih =>
      have hEq : {w : Fin K₀.n → ℝ | ∃ t ∈ t₀ :: ts, w ∈ simplexCarrier K₀.n (tetFinset t)} =
          simplexCarrier K₀.n (tetFinset t₀) ∪
            {w : Fin K₀.n → ℝ | ∃ t ∈ ts, w ∈ simplexCarrier K₀.n (tetFinset t)} := by
        ext w; simp [List.mem_cons, exists_eq_or_imp]
      rw [hEq]
      exact (hSimplexCompact (tetFinset t₀)).union ih
  have hComp_carr : IsCompact K₀.carrier := hListCompact K₀.tets
  have hPreconn_carr : IsPreconnected K₀.carrier := by
    have : CompactSpace ↥K₀.carrier := isCompact_iff_compactSpace.mp hComp_carr
    have : PreconnectedSpace ↥M₀ := isPreconnected_iff_preconnectedSpace.mp hPreconn_M₀
    have hCont_geom : Continuous K₀.geomMap :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
    let g : ↥K₀.carrier → ↥M₀ := fun x =>
      ⟨K₀.geomMap x.1, hImg_K₀ ▸ Set.mem_image_of_mem K₀.geomMap x.2⟩
    have hCont_g : Continuous g :=
      (hCont_geom.comp continuous_subtype_val).subtype_mk _
    have hBij_g : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · intro x₁ x₂ hEq
        exact Subtype.ext (hInjCarrier x₁.2 x₂.2 (congrArg Subtype.val hEq))
      · rintro ⟨y, hy⟩
        rw [← hImg_K₀] at hy
        rcases hy with ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
    let e_carr : ↥K₀.carrier ≃ ↥M₀ := Equiv.ofBijective g hBij_g
    have hCont_e : Continuous (e_carr : ↥K₀.carrier → ↥M₀) := hCont_g
    let φ : ↥K₀.carrier ≃ₜ ↥M₀ := Continuous.homeoOfEquivCompactToT2 hCont_e
    have hUniv_M₀ : IsPreconnected (Set.univ : Set ↥M₀) := isPreconnected_univ
    have hImg1 : IsPreconnected ((φ.symm : ↥M₀ → ↥K₀.carrier) '' Set.univ) :=
      hUniv_M₀.image φ.symm φ.symm.continuous.continuousOn
    have hImg2 : IsPreconnected ((Subtype.val : ↥K₀.carrier → (Fin K₀.n → ℝ)) ''
        ((φ.symm : ↥M₀ → ↥K₀.carrier) '' Set.univ)) :=
      hImg1.image Subtype.val continuous_subtype_val.continuousOn
    have hSetEq : (Subtype.val : ↥K₀.carrier → (Fin K₀.n → ℝ)) ''
        ((φ.symm : ↥M₀ → ↥K₀.carrier) '' Set.univ) = K₀.carrier := by
      ext w
      constructor
      · rintro ⟨x, _, rfl⟩
        exact x.2
      · intro hw
        exact ⟨⟨w, hw⟩, ⟨φ ⟨w, hw⟩, Set.mem_univ _, φ.symm_apply_apply ⟨w, hw⟩⟩, rfl⟩
    rwa [hSetEq] at hImg2
  have hInjStar : ∀ v : Fin K₀.n, Set.InjOn K₀.geomMap (K₀.closedStar v) := by
    intro v
    refine hInjCarrier.mono ?_
    rintro w ⟨t, ht, _, hw⟩
    exact ⟨t, ht, hw⟩
  have hMapsTo_M : Set.MapsTo K₀.geomMap K₀.carrier M := by
    intro w hw
    apply hSub_M₀
    rw [← hImg_K₀]
    exact Set.mem_image_of_mem K₀.geomMap hw
  have hOldBdryValid : ∀ f ∈ K₀.oldBdry,
      K₀.isBdryFace f ∧ K₀.geomMap '' (simplexCarrier K₀.n f) ⊆ M \ interior M := by
    intro f hf
    have hf_bdry : K₀.isBdryFace f := (hOldBdry f).mp hf
    refine ⟨hf_bdry, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    have hw_bdry : w ∈ K₀.bdryCarrier := ⟨f, hf_bdry, hw⟩
    have hy_bdryM₀ : K₀.geomMap w ∈ M₀ \ interior M₀ := by
      rw [← hImgBdry_K₀]
      exact Set.mem_image_of_mem K₀.geomMap hw_bdry
    rw [hBdry_M₀] at hy_bdryM₀
    exact hy_bdryM₀.2
  have hValid_K₀ : IsValidCombMan3 M K₀ :=
    ⟨hTetsNe, hTetsNodup, hVertInTet, hDetPos, hInjStar,
      hCl6, hCl7, hCl8, hPreconn_carr, hMapsTo_M, hOldBdryValid⟩
  refine ⟨K₀, hValid_K₀, hInjCarrier, hImg_K₀, hImgBdry_K₀, hNewBdry, ?_⟩
  intro t ht u hu v hv
  have hTetMemMap : tetFinset t ∈ K₀.tets.map tetFinset := List.mem_map_of_mem ht
  obtain ⟨_, F, hF_mem, hImg_tet⟩ := (hTetFlags (tetFinset t)).mp hTetMemMap
  have hF_flag : IsArrFlag4 planes R_box chambers_in F := by
    dsimp only [arrFlags] at hF_mem
    exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_mem).2
  rcases hF_flag with ⟨hF0_real, hF1_real, hF2_real, hF3_in, _, _, _, _, hLe01, hLe12, hLe23⟩
  have hF3_real : F.2.2.2 ∈ arrRealizable planes R_box := (hChIn_rk3 F.2.2.2 hF3_in).1
  have hInTopFace : ∀ w ∈ tetFinset t, K₀.pos w ∈ arrClosedFace planes R_box F.2.2.2 := by
    intro w hw
    let σ := arrVertOf planes R_box chambers_in w
    have hσ_in_set : σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)) := by
      rw [← hImg_tet]
      exact Finset.mem_image_of_mem _ hw
    have hσ_prop : σ ∈ arrRealizable planes R_box ∧ arrSignLe σ F.2.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_in_set
      rcases hσ_in_set with hEq | hEq | hEq | hEq <;> rw [hEq]
      · exact ⟨hF0_real, hLe_trans _ _ _ hLe01 (hLe_trans _ _ _ hLe12 hLe23)⟩
      · exact ⟨hF1_real, hLe_trans _ _ _ hLe12 hLe23⟩
      · exact ⟨hF2_real, hLe23⟩
      · exact ⟨hF3_real, hLe_refl _⟩
    have hPos_eq : K₀.pos w = arrBary planes R_box σ := (hPosEq w).2
    have hBary_rel : arrBary planes R_box σ ∈ arrRelInt planes R_box σ :=
      (hVerts0 σ hσ_prop.1).2.2.1
    have hBary_closed_σ : arrBary planes R_box σ ∈ arrClosedFace planes R_box σ := by
      rcases hBary_rel with ⟨hCube, hSignEq⟩
      rw [hClosedChar σ hσ_prop.1 _ hCube, hSignEq]
      exact hLe_refl σ
    have hSub_face : arrClosedFace planes R_box σ ⊆ arrClosedFace planes R_box F.2.2.2 :=
      (hSubIff σ hσ_prop.1 F.2.2.2 hF3_real).mpr hσ_prop.2
    rw [hPos_eq]
    exact hSub_face hBary_closed_σ
  exact lt_trans (hDiam F.2.2.2 hF3_real (K₀.pos u) (hInTopFace u hu) (K₀.pos v) (hInTopFace v hv))
    hMesh_bound


theorem lebesgue_star_simplicial_grid_disk_approx : ∀ (M M₀ O_B : Set R3) (γ₀ : ℝ → R3) (ε_B : ℝ) (K₀ : CombMan3),
      M₀ ⊆ M →
      IsCompact M₀ →
      M₀ \ interior M₀ = M₀ ∩ (M \ interior M) →
      0 < ε_B →
      (∀ y : R3, (∃ t ∈ Set.Icc (0 : ℝ) 1, dist y (γ₀ t) < ε_B) → y ∈ O_B) →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (M₀ \ interior M₀) →
      IsNullhomotopicLoopIn M₀ γ₀ →
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) γ₀ →
      IsValidCombMan3 M K₀ →
      Set.InjOn K₀.geomMap K₀.carrier →
      K₀.geomMap '' K₀.carrier = M₀ →
      K₀.geomMap '' K₀.bdryCarrier = M₀ \ interior M₀ →
      K₀.newBdryCarrier = ∅ →
      (∀ t ∈ K₀.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t,
        ‖K₀.pos u - K₀.pos v‖ < ε_B / 4) →
      ∃ (m : ℕ) (f₀ : GridVert m → Fin K₀.n),
        IsValidGridDiskMap M O_B m K₀ f₀ :=
by
  classical
  intro M M₀ O_B γ₀ ε_B K₀ _hM₀_sub hComp_M₀ hBdry_M₀ hε_B hBall_OB hCont_γ hClosed_γ
    hMaps_γ hNull_M₀ hNotNull_OB _hValid_K₀ hInj_K₀ hImg_K₀ hImgBdry_K₀ hNewBdry_K₀ hMesh_K₀
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hDist0 : ∀ q : ℝ × ℝ, dist q (0, 0) = max (|q.1|) (|q.2|) :=
    fun q => by simp [Prod.dist_eq]
  have hClosedSq : IsClosed (closedSquare2 1) :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)

  
  have hStep1 : ∃ f_raw : ℝ × ℝ → R3,
      ContinuousOn f_raw (closedSquare2 1) ∧
      Set.MapsTo f_raw (closedSquare2 1) M₀ ∧
      (∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, f_raw p = γ₀ t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        sqPerimParam 1 (8 * t) ∈ closedSquare2 1 ∧
        max (|(sqPerimParam 1 (8 * t)).1|) (|(sqPerimParam 1 (8 * t)).2|) = 1 ∧
        f_raw (sqPerimParam 1 (8 * t)) = γ₀ t) := by
    obtain ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩ := hNull_M₀
    let I₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hγ0_M₀ : γ₀ 0 ∈ M₀ := by
      rw [← (hEnd_H 0 h0_Icc).1]
      exact hMaps_H 0 h0_Icc 0 h0_Icc
    have hUC_H : ∀ ε > 0, ∃ δ > 0, ∀ a ∈ I₂, ∀ b ∈ I₂, dist a b < δ → dist (H a) (H b) < ε :=
      Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hCont_H)
    have hSector : ∀ (T : Set (ℝ × ℝ)) (r θ : ℝ × ℝ → ℝ),
        Continuous r →
        ContinuousOn θ {q : ℝ × ℝ | r q ≠ 0} →
        (∀ q ∈ T, 0 ≤ r q ∧ r q ≤ 1 ∧ r q ≤ dist q (0, 0) ∧
          (r q = 0 → q = (0, 0)) ∧ (r q ≠ 0 → θ q ∈ Set.Icc (0 : ℝ) 1)) →
        ContinuousOn (fun q => if r q = 0 then γ₀ 0 else H (1 - r q, θ q)) T ∧
        Set.MapsTo (fun q => if r q = 0 then γ₀ 0 else H (1 - r q, θ q)) T M₀ := by
      intro T r θ hCont_r hCont_θ hProps
      refine ⟨?_, ?_⟩
      · intro q₀ hq₀
        obtain ⟨_, _, _, hEq0, _⟩ := hProps q₀ hq₀
        by_cases hz₀ : r q₀ = 0
        · have hq₀_eq : q₀ = (0, 0) := hEq0 hz₀
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hH_δ⟩ := hUC_H ε hε
          refine ⟨δ, hδ, ?_⟩
          intro q hq hdist
          simp only [hz₀, ↓reduceIte]
          obtain ⟨hr0, hr1, hr_dist, _, hθ⟩ := hProps q hq
          by_cases hz : r q = 0
          · simp only [hz, ↓reduceIte, dist_self]; exact hε
          · simp only [hz, ↓reduceIte]
            have hθ_mem : θ q ∈ Set.Icc (0 : ℝ) 1 := hθ hz
            have ha_mem : (1 - r q, θ q) ∈ I₂ := ⟨⟨by linarith, by linarith⟩, hθ_mem⟩
            have hb_mem : ((1 : ℝ), θ q) ∈ I₂ := ⟨h1_Icc, hθ_mem⟩
            rw [← (hEnd_H (θ q) hθ_mem).2]
            refine hH_δ (1 - r q, θ q) ha_mem ((1 : ℝ), θ q) hb_mem ?_
            have hdist_ab : dist (1 - r q, θ q) ((1 : ℝ), θ q) = r q := by
              rw [Prod.dist_eq, dist_self, Real.dist_eq]
              have hsub : (1 - r q) - 1 = -r q := by ring
              rw [hsub, abs_neg, abs_of_nonneg hr0, max_eq_left hr0]
            rw [hdist_ab]
            rw [hq₀_eq] at hdist
            exact lt_of_le_of_lt hr_dist hdist
        · let U_r : Set (ℝ × ℝ) := {q : ℝ × ℝ | r q ≠ 0}
          have hOpen_Ur : IsOpen U_r := isOpen_ne_fun hCont_r continuous_const
          let φ : ℝ × ℝ → ℝ × ℝ := fun q => (1 - r q, θ q)
          have hCont_φ : ContinuousOn φ (T ∩ U_r) :=
            (continuous_const.sub hCont_r).continuousOn.prodMk
              (hCont_θ.mono Set.inter_subset_right)
          have hMaps_φ : Set.MapsTo φ (T ∩ U_r) I₂ := by
            rintro q ⟨hqT, hqU⟩
            obtain ⟨hr0, hr1, _, _, hθ⟩ := hProps q hqT
            exact ⟨⟨by linarith, by linarith⟩, hθ hqU⟩
          have hCont_TU :
              ContinuousOn (fun q => if r q = 0 then γ₀ 0 else H (1 - r q, θ q)) (T ∩ U_r) := by
            refine (hCont_H.comp hCont_φ hMaps_φ).congr ?_
            rintro q ⟨_, hqU⟩
            exact ite_eq_right hqU
          exact (hCont_TU q₀ ⟨hq₀, hz₀⟩).mono_of_mem_nhdsWithin
            (inter_mem_nhdsWithin T (hOpen_Ur.mem_nhds hz₀))
      · intro q hq
        obtain ⟨hr0, hr1, _, _, hθ⟩ := hProps q hq
        by_cases hz : r q = 0
        · simp only [hz, ↓reduceIte]; exact hγ0_M₀
        · simp only [hz, ↓reduceIte]
          exact hMaps_H (1 - r q) ⟨by linarith, by linarith⟩ (θ q) (hθ hz)

    let T_E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.2| ≤ p.1}
    let T_N : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.1| ≤ p.2}
    let T_W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.2| ≤ -p.1}
    let T_S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ |p.1| ≤ -p.2}
    let θ_E : ℝ × ℝ → ℝ := fun p => (p.1 + p.2) / (8 * p.1)
    let θ_N : ℝ × ℝ → ℝ := fun p => (3 * p.2 - p.1) / (8 * p.2)
    let θ_W : ℝ × ℝ → ℝ := fun p => (5 * (-p.1) - p.2) / (8 * (-p.1))
    let θ_S : ℝ × ℝ → ℝ := fun p => (7 * (-p.2) + p.1) / (8 * (-p.2))
    let g_E : ℝ × ℝ → R3 := fun p => if p.1 = 0 then γ₀ 0 else H (1 - p.1, θ_E p)
    let g_N : ℝ × ℝ → R3 := fun p => if p.2 = 0 then γ₀ 0 else H (1 - p.2, θ_N p)
    let g_W : ℝ × ℝ → R3 := fun p => if -p.1 = 0 then γ₀ 0 else H (1 - (-p.1), θ_W p)
    let g_S : ℝ × ℝ → R3 := fun p => if -p.2 = 0 then γ₀ 0 else H (1 - (-p.2), θ_S p)
    let f_raw : ℝ × ℝ → R3 := fun p =>
      if |p.2| ≤ p.1 then g_E p
      else if |p.1| ≤ p.2 then g_N p
      else if |p.2| ≤ -p.1 then g_W p
      else g_S p

    have hCl_E : IsClosed T_E := hClosedSq.inter (isClosed_le continuous_snd.abs continuous_fst)
    have hCl_N : IsClosed T_N := hClosedSq.inter (isClosed_le continuous_fst.abs continuous_snd)
    have hCl_W : IsClosed T_W := hClosedSq.inter (isClosed_le continuous_snd.abs continuous_fst.neg)
    have hCl_S : IsClosed T_S := hClosedSq.inter (isClosed_le continuous_fst.abs continuous_snd.neg)

    have hCoverSq : closedSquare2 1 = (T_E ∪ T_N) ∪ (T_W ∪ T_S) := by
      ext p
      simp only [T_E, T_N, T_W, T_S, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hp
        rcases le_total (|p.2|) (|p.1|) with h21 | h12
        · rcases le_abs.mp h21 with hp1 | hp1
          · exact Or.inl (Or.inl ⟨hp, hp1⟩)
          · exact Or.inr (Or.inl ⟨hp, hp1⟩)
        · rcases le_abs.mp h12 with hp2 | hp2
          · exact Or.inl (Or.inr ⟨hp, hp2⟩)
          · exact Or.inr (Or.inr ⟨hp, hp2⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp

    have hθE_mem : ∀ q ∈ T_E, q.1 ≠ 0 → θ_E q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < q.1 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hθN_mem : ∀ q ∈ T_N, q.2 ≠ 0 → θ_N q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < q.2 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hθW_mem : ∀ q ∈ T_W, -q.1 ≠ 0 → θ_W q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < -q.1 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hθS_mem : ∀ q ∈ T_S, -q.2 ≠ 0 → θ_S q ∈ Set.Icc (0 : ℝ) 1 := by
      intro q hq hne
      have hpos : 0 < -q.2 := lt_of_le_of_ne (le_trans (abs_nonneg _) hq.2) (Ne.symm hne)
      rcases abs_le.mp hq.2 with ⟨hlo, hhi⟩
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

    obtain ⟨hCont_gE, hMaps_gE⟩ := hSector T_E Prod.fst θ_E continuous_fst
      (((continuous_fst.add continuous_snd).continuousOn).div
        ((continuous_const.mul continuous_fst).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (le_abs_self _) hq.1.1,
        by rw [hDist0]; exact le_trans (le_abs_self _) (le_max_left _ _),
        fun hz => Prod.ext hz (abs_nonpos_iff.mp (hz ▸ hq.2)), hθE_mem q hq⟩)
    obtain ⟨hCont_gN, hMaps_gN⟩ := hSector T_N Prod.snd θ_N continuous_snd
      ((((continuous_const.mul continuous_snd).sub continuous_fst).continuousOn).div
        ((continuous_const.mul continuous_snd).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (le_abs_self _) hq.1.2,
        by rw [hDist0]; exact le_trans (le_abs_self _) (le_max_right _ _),
        fun hz => Prod.ext (abs_nonpos_iff.mp (hz ▸ hq.2)) hz, hθN_mem q hq⟩)
    obtain ⟨hCont_gW, hMaps_gW⟩ := hSector T_W (fun q => -q.1) θ_W continuous_fst.neg
      ((((continuous_const.mul continuous_fst.neg).sub continuous_snd).continuousOn).div
        ((continuous_const.mul continuous_fst.neg).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (neg_le_abs _) hq.1.1,
        by rw [hDist0]; exact le_trans (neg_le_abs _) (le_max_left _ _),
        fun hz => by
          have hq1 : q.1 = 0 := neg_eq_zero.mp hz
          exact Prod.ext hq1 (abs_nonpos_iff.mp (hz ▸ hq.2)), hθW_mem q hq⟩)
    obtain ⟨hCont_gS, hMaps_gS⟩ := hSector T_S (fun q => -q.2) θ_S continuous_snd.neg
      ((((continuous_const.mul continuous_snd.neg).add continuous_fst).continuousOn).div
        ((continuous_const.mul continuous_snd.neg).continuousOn)
        (fun _ hne => mul_ne_zero (by norm_num) hne))
      (fun q hq => ⟨le_trans (abs_nonneg _) hq.2, le_trans (neg_le_abs _) hq.1.2,
        by rw [hDist0]; exact le_trans (neg_le_abs _) (le_max_right _ _),
        fun hz => by
          have hq2 : q.2 = 0 := neg_eq_zero.mp hz
          exact Prod.ext (abs_nonpos_iff.mp (hz ▸ hq.2)) hq2, hθS_mem q hq⟩)

    have hEq_E : Set.EqOn f_raw g_E T_E := fun p hp => ite_eq_left hp.2
    have hEq_N : Set.EqOn f_raw g_N T_N := by
      intro p hp
      dsimp only [f_raw]
      by_cases hE : |p.2| ≤ p.1
      · rw [ite_eq_left hE]
        have heq : p.1 = p.2 := le_antisymm (le_trans (le_abs_self _) hp.2)
          (le_trans (le_abs_self _) hE)
        dsimp only [g_E, g_N, θ_E, θ_N]
        rw [heq]
        by_cases hz : p.2 = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte]
          congr 1; ext <;> [rfl; (field_simp; ring)]
      · rw [ite_eq_right hE, ite_eq_left hp.2]
    have hEq_W : Set.EqOn f_raw g_W T_W := by
      intro p hp
      dsimp only [f_raw]
      by_cases hE : |p.2| ≤ p.1
      · rw [ite_eq_left hE]
        have hp1 : p.1 = 0 := le_antisymm
          (by linarith [abs_nonneg p.2, hp.2]) (le_trans (abs_nonneg _) hE)
        dsimp only [g_E, g_W]
        simp [hp1]
      · rw [ite_eq_right hE]
        by_cases hN : |p.1| ≤ p.2
        · rw [ite_eq_left hN]
          have heq : p.2 = -p.1 := le_antisymm
            (le_trans (le_abs_self _) hp.2) (le_trans (neg_le_abs _) hN)
          dsimp only [g_N, g_W, θ_N, θ_W]
          rw [heq]
          by_cases hz : -p.1 = 0
          · simp [hz]
          · have hp1_ne : p.1 ≠ 0 := neg_ne_zero.mp hz
            simp only [hz, ↓reduceIte]
            congr 1; ext <;> [rfl; (field_simp; ring)]
        · rw [ite_eq_right hN, ite_eq_left hp.2]
    have hEq_S : Set.EqOn f_raw g_S T_S := by
      intro p hp
      dsimp only [f_raw]
      by_cases hE : |p.2| ≤ p.1
      · rw [ite_eq_left hE]
        have heq : p.1 = -p.2 := le_antisymm
          (le_trans (le_abs_self _) hp.2) (le_trans (neg_le_abs _) hE)
        dsimp only [g_E, g_S, θ_E, θ_S]
        rw [heq]
        by_cases hz : -p.2 = 0
        · simp [hz]
        · have hp2_ne : p.2 ≠ 0 := neg_ne_zero.mp hz
          simp only [hz, ↓reduceIte]
          have hr_le : -p.2 ≤ 1 := le_trans (neg_le_abs _) hp.1.2
          have hr_ge : 0 ≤ -p.2 := le_trans (abs_nonneg _) hp.2
          have ht0 : (-p.2 + p.2) / (8 * -p.2) = 0 := by field_simp; ring
          have ht1 : (7 * -p.2 + -p.2) / (8 * -p.2) = 1 := by field_simp; ring
          rw [ht0, ht1]
          exact hPer_H (1 - -p.2) ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hE]
        by_cases hN : |p.1| ≤ p.2
        · rw [ite_eq_left hN]
          have hp2 : p.2 = 0 := le_antisymm
            (by linarith [abs_nonneg p.1, hp.2]) (le_trans (abs_nonneg _) hN)
          dsimp only [g_N, g_S]
          simp [hp2]
        · rw [ite_eq_right hN]
          by_cases hW : |p.2| ≤ -p.1
          · rw [ite_eq_left hW]
            have heq : -p.1 = -p.2 := le_antisymm
              (by linarith [neg_le_abs p.1, hp.2]) (by linarith [neg_le_abs p.2, hW])
            dsimp only [g_W, g_S, θ_W, θ_S]
            have hp12 : p.1 = p.2 := by linarith
            rw [hp12]
            by_cases hz : -p.2 = 0
            · simp [hz]
            · have hp2_ne : p.2 ≠ 0 := neg_ne_zero.mp hz
              simp only [hz, ↓reduceIte]
              congr 1; ext <;> [rfl; (field_simp; ring)]
          · rw [ite_eq_right hW]

    have hCont_fraw : ContinuousOn f_raw (closedSquare2 1) := by
      rw [hCoverSq]
      exact ((hCont_gE.congr hEq_E).union_of_isClosed (hCont_gN.congr hEq_N) hCl_E hCl_N).union_of_isClosed
        ((hCont_gW.congr hEq_W).union_of_isClosed (hCont_gS.congr hEq_S) hCl_W hCl_S)
        (hCl_E.union hCl_N) (hCl_W.union hCl_S)

    have hMaps_fraw : Set.MapsTo f_raw (closedSquare2 1) M₀ := by
      intro p hp
      rw [hCoverSq] at hp
      rcases hp with (hpE | hpN) | (hpW | hpS)
      · rw [hEq_E hpE]; exact hMaps_gE hpE
      · rw [hEq_N hpN]; exact hMaps_gN hpN
      · rw [hEq_W hpW]; exact hMaps_gW hpW
      · rw [hEq_S hpS]; exact hMaps_gS hpS

    refine ⟨f_raw, hCont_fraw, hMaps_fraw, ?_, ?_⟩
    · intro p hp hmax
      have hp_u : p ∈ (T_E ∪ T_N) ∪ (T_W ∪ T_S) := hCoverSq ▸ hp
      rcases hp_u with (hpE | hpN) | (hpW | hpS)
      · have hr1 : p.1 = 1 := le_antisymm (le_trans (le_abs_self _) hp.1)
          (by rw [← hmax]; exact max_le (abs_le.mpr ⟨by linarith [abs_nonneg p.2, hpE.2], le_rfl⟩) hpE.2)
        have hne : p.1 ≠ 0 := by linarith
        refine ⟨θ_E p, hθE_mem p hpE hne, ?_⟩
        rw [hEq_E hpE]
        dsimp only [g_E]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_E p) (hθE_mem p hpE hne)).1
      · have hr1 : p.2 = 1 := le_antisymm (le_trans (le_abs_self _) hp.2)
          (by rw [← hmax]; exact max_le hpN.2 (abs_le.mpr ⟨by linarith [abs_nonneg p.1, hpN.2], le_rfl⟩))
        have hne : p.2 ≠ 0 := by linarith
        refine ⟨θ_N p, hθN_mem p hpN hne, ?_⟩
        rw [hEq_N hpN]
        dsimp only [g_N]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_N p) (hθN_mem p hpN hne)).1
      · have hr1 : -p.1 = 1 := le_antisymm (le_trans (neg_le_abs _) hp.1)
          (by rw [← hmax]; exact max_le (abs_le.mpr ⟨by linarith, by linarith [abs_nonneg p.2, hpW.2]⟩) hpW.2)
        have hne : -p.1 ≠ 0 := by linarith
        refine ⟨θ_W p, hθW_mem p hpW hne, ?_⟩
        rw [hEq_W hpW]
        dsimp only [g_W]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_W p) (hθW_mem p hpW hne)).1
      · have hr1 : -p.2 = 1 := le_antisymm (le_trans (neg_le_abs _) hp.2)
          (by rw [← hmax]; exact max_le hpS.2 (abs_le.mpr ⟨by linarith, by linarith [abs_nonneg p.1, hpS.2]⟩))
        have hne : -p.2 ≠ 0 := by linarith
        refine ⟨θ_S p, hθS_mem p hpS hne, ?_⟩
        rw [hEq_S hpS]
        dsimp only [g_S]
        simp only [hr1, one_ne_zero, ↓reduceIte, sub_self]
        exact (hEnd_H (θ_S p) (hθS_mem p hpS hne)).1
    · intro t ht
      rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
      · have hdiv : (8 * t) / (8 * (1 : ℝ)) = t := by ring
        have hfl : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]
          exact ⟨by norm_num; exact ht.1, by norm_num; exact ht_lt⟩
        have hparam : sqPerimParam 1 (8 * t) =
            if 8 * t < 2 then (1, -1 + 8 * t)
            else if 8 * t < 4 then (3 - 8 * t, 1)
            else if 8 * t < 6 then (-1, 5 - 8 * t)
            else (-7 + 8 * t, -1) := by
          unfold sqPerimParam
          rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
          dsimp only
          rw [hdiv, hfl]
          norm_num
        rw [hparam]
        split_ifs with h2 h4 h6
        · have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
          have hpE : ((1 : ℝ), -1 + 8 * t) ∈ T_E := ⟨⟨by norm_num, habs⟩, habs⟩
          refine ⟨hpE.1, by rw [abs_one, max_eq_left habs], ?_⟩
          rw [hEq_E hpE]
          dsimp only [g_E, θ_E]
          simp only [one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (1 + (-1 + 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
        · have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hpN : (3 - 8 * t, (1 : ℝ)) ∈ T_N := ⟨⟨habs, by norm_num⟩, habs⟩
          refine ⟨hpN.1, by rw [abs_one, max_eq_right habs], ?_⟩
          rw [hEq_N hpN]
          dsimp only [g_N, θ_N]
          simp only [one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (3 * 1 - (3 - 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
        · have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hpW : ((-1 : ℝ), 5 - 8 * t) ∈ T_W := ⟨⟨by norm_num, habs⟩, by norm_num; exact habs⟩
          refine ⟨hpW.1, by rw [abs_neg, abs_one, max_eq_left habs], ?_⟩
          rw [hEq_W hpW]
          dsimp only [g_W, θ_W]
          have hneg1 : -(-1 : ℝ) = 1 := by norm_num
          simp only [hneg1, one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (5 * 1 - (5 - 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
        · have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hpS : (-7 + 8 * t, (-1 : ℝ)) ∈ T_S := ⟨⟨habs, by norm_num⟩, by norm_num; exact habs⟩
          refine ⟨hpS.1, by rw [abs_neg, abs_one, max_eq_right habs], ?_⟩
          rw [hEq_S hpS]
          dsimp only [g_S, θ_S]
          have hneg1 : -(-1 : ℝ) = 1 := by norm_num
          simp only [hneg1, one_ne_zero, ↓reduceIte, sub_self]
          have hθ : (7 * 1 + (-7 + 8 * t)) / (8 * 1) = t := by ring
          rw [hθ, (hEnd_H t ht).1]
      · have hparam1 : sqPerimParam 1 (8 * 1) = (1, -1) := by
          unfold sqPerimParam
          norm_num
        rw [hparam1]
        have hpE : ((1 : ℝ), (-1 : ℝ)) ∈ T_E := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        refine ⟨hpE.1, by norm_num, ?_⟩
        rw [hEq_E hpE]
        dsimp only [g_E, θ_E]
        norm_num
        rw [(hEnd_H 0 h0_Icc).1, hClosed_γ]

  
  have hComp_simp : ∀ s : Finset (Fin K₀.n), IsCompact (simplexCarrier K₀.n s) := by
    intro s
    have hCl1 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} := by
      have hEq : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, 0 ≤ w i} =
          ⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | 0 ≤ w i} := by ext w; simp
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hCl2 : IsClosed {w : Fin K₀.n → ℝ | ∑ i : Fin K₀.n, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hCl3 : IsClosed {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ s → w i = 0} := by
      have hEq : {w : Fin K₀.n → ℝ | ∀ i : Fin K₀.n, i ∉ s → w i = 0} =
          ⋂ i : Fin K₀.n, {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} := by ext w; simp
      rw [hEq]
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin K₀.n → ℝ | i ∉ s → w i = 0} = {w : Fin K₀.n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    have hCl : IsClosed (simplexCarrier K₀.n s) := by
      have hEq : simplexCarrier K₀.n s =
          {w | ∀ i, 0 ≤ w i} ∩ ({w | ∑ i, w i = 1} ∩ {w | ∀ i, i ∉ s → w i = 0}) := rfl
      rw [hEq]
      exact hCl1.inter (hCl2.inter hCl3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin K₀.n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))) hCl ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hComp_carrier : IsCompact K₀.carrier := by
    have hList : ∀ L : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n),
        IsCompact {w : Fin K₀.n → ℝ | ∃ t ∈ L, w ∈ simplexCarrier K₀.n (tetFinset t)} := by
      intro L
      induction L with
      | nil =>
        have hEmpty : {w : Fin K₀.n → ℝ | ∃ t ∈ ([] : List _),
            w ∈ simplexCarrier K₀.n (tetFinset t)} = ∅ := by ext w; simp
        rw [hEmpty]; exact isCompact_empty
      | cons t rest ih =>
        have hUnion : {w : Fin K₀.n → ℝ | ∃ t' ∈ t :: rest,
            w ∈ simplexCarrier K₀.n (tetFinset t')} =
            simplexCarrier K₀.n (tetFinset t) ∪
            {w : Fin K₀.n → ℝ | ∃ t' ∈ rest, w ∈ simplexCarrier K₀.n (tetFinset t')} := by
          ext w; simp [List.mem_cons, exists_eq_or_imp]
        rw [hUnion]
        exact (hComp_simp (tetFinset t)).union ih
    exact hList K₀.tets

  have hCont_geom : Continuous K₀.geomMap := by
    unfold CombMan3.geomMap
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

  let U : Fin K₀.n → Set R3 := fun v =>
    (K₀.geomMap '' (K₀.carrier ∩ {w : Fin K₀.n → ℝ | w v = 0}))ᶜ
  have hOpen_U : ∀ v : Fin K₀.n, IsOpen (U v) := fun v =>
    isOpen_compl_iff.mpr
      (((hComp_carrier.inter_right (isClosed_eq (continuous_apply v) continuous_const)).image
        hCont_geom).isClosed)

  have hStar_iff : ∀ w ∈ K₀.carrier, ∀ v : Fin K₀.n, K₀.geomMap w ∈ U v ↔ 0 < w v := by
    intro w hw_car v
    rcases hw_car with ⟨t_w, ht_w, hw⟩
    have hw_car' : w ∈ K₀.carrier := ⟨t_w, ht_w, hw⟩
    constructor
    · intro hU
      have hne : w v ≠ 0 := fun hz =>
        hU ⟨w, ⟨hw_car', hz⟩, rfl⟩
      exact lt_of_le_of_ne (hw.1 v) (Ne.symm hne)
    · rintro hpos ⟨w', ⟨hw'_car, hw'_z⟩, hEq_geom⟩
      have heq : w' = w := hInj_K₀ hw'_car hw_car' hEq_geom
      have hz : w v = 0 := heq ▸ hw'_z
      linarith

  have hBdryFace_props : ∀ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b →
      (∃ t ∈ K₀.tets, f_b ⊆ tetFinset t) ∧ f_b ∈ K₀.oldBdry := by
    intro f_b hf
    have hExTet : ∃ t ∈ K₀.tets, f_b ⊆ tetFinset t := by
      cases hL : K₀.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) with
      | nil =>
        have hlen := hf.2; rw [hL] at hlen; simp at hlen
      | cons t rest =>
        have ht_mem : t ∈ K₀.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at ht_mem
        exact ⟨t, ht_mem.1, of_decide_eq_true ht_mem.2⟩
    refine ⟨hExTet, ?_⟩
    by_contra hf_not_old
    let w_b : Fin K₀.n → ℝ := fun i => if i ∈ f_b then (1 / 3 : ℝ) else 0
    have hw_b : w_b ∈ simplexCarrier K₀.n f_b := by
      refine ⟨fun i => by dsimp only [w_b]; split_ifs <;> norm_num, ?_,
        fun i hi => ite_eq_right hi⟩
      rw [← Finset.sum_subset (Finset.subset_univ f_b) (fun i _ hi => ite_eq_right hi)]
      have hcongr : ∑ i ∈ f_b, w_b i = ∑ _i ∈ f_b, (1 / 3 : ℝ) :=
        Finset.sum_congr rfl fun i hi => ite_eq_left hi
      rw [hcongr, Finset.sum_const, hf.1]
      norm_num
    have hmem_new : w_b ∈ K₀.newBdryCarrier := ⟨f_b, hf, hf_not_old, hw_b⟩
    rw [hNewBdry_K₀] at hmem_new
    exact hmem_new

  have hBdrySub : K₀.bdryCarrier ⊆ K₀.carrier := by
    rintro w ⟨f_b, hf_b, hw_fb⟩
    obtain ⟨⟨t, ht, hf_sub⟩, _⟩ := hBdryFace_props f_b hf_b
    exact ⟨t, ht, hw_fb.1, hw_fb.2.1, fun i hi => hw_fb.2.2 i (fun h => hi (hf_sub h))⟩

  have hExistsPosWeight : ∀ {s : Finset (Fin K₀.n)} {w : Fin K₀.n → ℝ},
      w ∈ simplexCarrier K₀.n s → ∃ v ∈ s, 0 < w v := by
    intro s w hw
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ i : Fin K₀.n, w i = 0 := by
      intro i
      by_cases hi : i ∈ s
      · exact le_antisymm (hnone i hi) (hw.1 i)
      · exact hw.2.2 i hi
    have hsum0 : ∑ i : Fin K₀.n, w i = 0 := Finset.sum_eq_zero fun i _ => hall0 i
    linarith [hw.2.1]

  let bdryVerts : Finset (Fin K₀.n) :=
    Finset.univ.filter (fun v : Fin K₀.n => ∃ f_b ∈ K₀.oldBdry, v ∈ f_b)

  have hCover_M₀ : M₀ ⊆ ⋃ v : Fin K₀.n, U v := by
    intro y hy
    rw [← hImg_K₀] at hy
    rcases hy with ⟨w, hw_car, rfl⟩
    rcases hw_car with ⟨t, ht, hw⟩
    obtain ⟨v, _, hv_pos⟩ := hExistsPosWeight hw
    exact Set.mem_iUnion.mpr ⟨v, (hStar_iff w ⟨t, ht, hw⟩ v).mpr hv_pos⟩

  have hCover_bdry : M₀ \ interior M₀ ⊆ ⋃ v : bdryVerts, U v.1 := by
    intro y hy
    rw [← hImgBdry_K₀] at hy
    rcases hy with ⟨w, ⟨f_b, hf_b, hw_fb⟩, rfl⟩
    have hf_old : f_b ∈ K₀.oldBdry := (hBdryFace_props f_b hf_b).2
    obtain ⟨v, hv_fb, hv_pos⟩ := hExistsPosWeight hw_fb
    have hv_bv : v ∈ bdryVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ v, f_b, hf_old, hv_fb⟩
    exact Set.mem_iUnion.mpr ⟨⟨v, hv_bv⟩,
      (hStar_iff w (hBdrySub ⟨f_b, hf_b, hw_fb⟩) v).mpr hv_pos⟩

  have hConvLin : ∀ (s : Finset (Fin K₀.n)) (w₁ w₂ : Fin K₀.n → ℝ) (α : ℝ),
      w₁ ∈ simplexCarrier K₀.n s → w₂ ∈ simplexCarrier K₀.n s → α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • w₁ + α • w₂ ∈ simplexCarrier K₀.n s ∧
      K₀.geomMap ((1 - α) • w₁ + α • w₂) = (1 - α) • K₀.geomMap w₁ + α • K₀.geomMap w₂ := by
    intro s w₁ w₂ α hw₁ hw₂ hα
    have hα0 : 0 ≤ α := hα.1
    have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      change 0 ≤ (1 - α) * w₁ i + α * w₂ i
      exact add_nonneg (mul_nonneg h1α0 (hw₁.1 i)) (mul_nonneg hα0 (hw₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hw₁.2.1, hw₂.2.1]
      ring
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi, mul_zero,
        add_zero]
    · unfold CombMan3.geomMap
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]

  have hTetBall : ∀ t ∈ K₀.tets, ∀ v ∈ tetFinset t, ∀ w ∈ simplexCarrier K₀.n (tetFinset t),
      ‖K₀.geomMap w - K₀.pos v‖ < ε_B / 4 := by
    intro t ht v hv w hw
    have hgeom_sub : K₀.geomMap w = ∑ i ∈ tetFinset t, w i • K₀.pos i := by
      unfold CombMan3.geomMap
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])).symm
    have hsum_w : ∑ i ∈ tetFinset t, w i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)]
      exact hw.2.1
    have hdiff : K₀.geomMap w - K₀.pos v = ∑ i ∈ tetFinset t, w i • (K₀.pos i - K₀.pos v) := by
      rw [hgeom_sub]
      conv_lhs => rw [← one_smul ℝ (K₀.pos v), ← hsum_w, Finset.sum_smul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (smul_sub (w i) (K₀.pos i) (K₀.pos v)).symm
    rw [hdiff]
    obtain ⟨i₀, hi₀_tet, hi₀_pos⟩ := hExistsPosWeight hw
    calc ‖∑ i ∈ tetFinset t, w i • (K₀.pos i - K₀.pos v)‖
        ≤ ∑ i ∈ tetFinset t, ‖w i • (K₀.pos i - K₀.pos v)‖ := norm_sum_le _ _
      _ = ∑ i ∈ tetFinset t, w i * ‖K₀.pos i - K₀.pos v‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hw.1 i)]
      _ < ∑ i ∈ tetFinset t, w i * (ε_B / 4) := by
          refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
            (le_of_lt (hMesh_K₀ t ht i hi v hv)) (hw.1 i)) ⟨i₀, hi₀_tet, ?_⟩
          exact mul_lt_mul_of_pos_left (hMesh_K₀ t ht i₀ hi₀_tet v hv) hi₀_pos
      _ = (∑ i ∈ tetFinset t, w i) * (ε_B / 4) := (Finset.sum_mul _ _ _).symm
      _ = ε_B / 4 := by rw [hsum_w, one_mul]

  have hTwoHop : ∀ (v : Fin K₀.n) (y : R3), y ∈ M₀ → y ∈ U v →
      ∀ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b → v ∈ f_b →
      ∀ z ∈ K₀.geomMap '' (simplexCarrier K₀.n f_b), dist z y < ε_B / 2 := by
    intro v y hy_M₀ hy_U f_b hf_b hv_fb z hz
    rw [← hImg_K₀] at hy_M₀
    rcases hy_M₀ with ⟨w₁, hw₁_car, rfl⟩
    have hw₁_pos : 0 < w₁ v := (hStar_iff w₁ hw₁_car v).mp hy_U
    rcases hw₁_car with ⟨t₁, ht₁, hw₁⟩
    have hv_t₁ : v ∈ tetFinset t₁ := by
      by_contra hnv
      linarith [hw₁.2.2 v hnv]
    have hd₁ : dist (K₀.pos v) (K₀.geomMap w₁) < ε_B / 4 := by
      rw [dist_comm, dist_eq_norm]
      exact hTetBall t₁ ht₁ v hv_t₁ w₁ hw₁
    obtain ⟨⟨t₂, ht₂, hf_sub₂⟩, _⟩ := hBdryFace_props f_b hf_b
    rcases hz with ⟨w₂, hw₂_fb, rfl⟩
    have hw₂_tet : w₂ ∈ simplexCarrier K₀.n (tetFinset t₂) :=
      ⟨hw₂_fb.1, hw₂_fb.2.1, fun i hi => hw₂_fb.2.2 i (fun h => hi (hf_sub₂ h))⟩
    have hd₂ : dist (K₀.geomMap w₂) (K₀.pos v) < ε_B / 4 := by
      rw [dist_eq_norm]
      exact hTetBall t₂ ht₂ v (hf_sub₂ hv_fb) w₂ hw₂_tet
    linarith [dist_triangle (K₀.geomMap w₂) (K₀.pos v) (K₀.geomMap w₁)]

  
  obtain ⟨f_raw, hCont_fraw, hMaps_fraw, hBdry_fraw, hPerim_fraw⟩ := hStep1
  obtain ⟨lam_int, hlam_int, hLeb_int⟩ :=
    lebesgue_number_lemma_of_metric hComp_M₀ hOpen_U hCover_M₀
  obtain ⟨lam_bdry, hlam_bdry, hLeb_bdry⟩ :=
    lebesgue_number_lemma_of_metric (hComp_M₀.diff isOpen_interior)
      (fun v : bdryVerts => hOpen_U v.1) hCover_bdry
  let lam_star : ℝ := min lam_int lam_bdry
  have hlam_star : 0 < lam_star := lt_min hlam_int hlam_bdry

  have hComp_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc

  obtain ⟨δ_sq, hδ_sq, hUC_fraw⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_sq.uniformContinuousOn_of_continuous hCont_fraw) lam_star hlam_star

  let m : ℕ := Nat.ceil (2 / δ_sq) + 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hInv_lt_δ : 1 / (m : ℝ) < δ_sq := by
    have hle_ceil : 2 / δ_sq ≤ (Nat.ceil (2 / δ_sq) : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (Nat.ceil (2 / δ_sq) : ℝ) + 1 := by simp [m]
    have hlt_m : 2 / δ_sq < (m : ℝ) := by linarith
    have hmul : 2 < (m : ℝ) * δ_sq := (div_lt_iff₀ hδ_sq).mp hlt_m
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)

  
  let gridVertPt : GridVert m → ℝ × ℝ := fun u =>
    (-1 + (u.1.val : ℝ) / (m : ℝ), -1 + (u.2.val : ℝ) / (m : ℝ))

  have hCoord_abs : ∀ k : ℕ, k ≤ 2 * m → |-1 + (k : ℝ) / (m : ℝ)| ≤ 1 := by
    intro k hk
    have hk_r : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hm_pos)
    have h2 : (k : ℝ) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hCoord_end : ∀ k : ℕ, (k = 0 ∨ k = 2 * m) → |-1 + (k : ℝ) / (m : ℝ)| = 1 := by
    rintro k (rfl | rfl)
    · simp
    · have h2 : ((2 * m : ℕ) : ℝ) / (m : ℝ) = 2 := by
        push_cast; field_simp
      rw [h2]; norm_num

  have hGridSq : ∀ u : GridVert m, gridVertPt u ∈ closedSquare2 1 := fun u =>
    ⟨hCoord_abs u.1.val (by omega), hCoord_abs u.2.val (by omega)⟩

  have hGridBdryMax : ∀ u : GridVert m, isGridBdryVert m u →
      max (|(gridVertPt u).1|) (|(gridVertPt u).2|) = 1 := by
    intro u hb
    have hsq := hGridSq u
    rcases hb with h1 | h1 | h2 | h2
    · have ha : |(gridVertPt u).1| = 1 := hCoord_end u.1.val (Or.inl h1)
      rw [ha, max_eq_left hsq.2]
    · have ha : |(gridVertPt u).1| = 1 := hCoord_end u.1.val (Or.inr h1)
      rw [ha, max_eq_left hsq.2]
    · have ha : |(gridVertPt u).2| = 1 := hCoord_end u.2.val (Or.inl h2)
      rw [ha, max_eq_right hsq.1]
    · have ha : |(gridVertPt u).2| = 1 := hCoord_end u.2.val (Or.inr h2)
      rw [ha, max_eq_right hsq.1]

  have hGridStepDist : ∀ u v : GridVert m,
      |(u.1.val : ℝ) - (v.1.val : ℝ)| ≤ 1 →
      |(u.2.val : ℝ) - (v.2.val : ℝ)| ≤ 1 →
      dist (gridVertPt u) (gridVertPt v) ≤ 1 / (m : ℝ) := by
    intro u v hdx hdy
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx : |(-1 + (u.1.val : ℝ) / (m : ℝ)) - (-1 + (v.1.val : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : (-1 + (u.1.val : ℝ) / (m : ℝ)) - (-1 + (v.1.val : ℝ) / (m : ℝ)) =
          ((u.1.val : ℝ) - (v.1.val : ℝ)) / (m : ℝ) := by ring
      rw [hsub, abs_div, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right hdx (le_of_lt hm_pos)
    have hy : |(-1 + (u.2.val : ℝ) / (m : ℝ)) - (-1 + (v.2.val : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : (-1 + (u.2.val : ℝ) / (m : ℝ)) - (-1 + (v.2.val : ℝ) / (m : ℝ)) =
          ((u.2.val : ℝ) - (v.2.val : ℝ)) / (m : ℝ) := by ring
      rw [hsub, abs_div, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right hdy (le_of_lt hm_pos)
    exact max_le hx hy

  have hClamp1D : ∀ x : ℝ, |x| ≤ 1 →
      let u : ℝ := (m : ℝ) * (x + 1)
      let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
      let t : ℝ := u - (i : ℝ)
      i ≤ 2 * m - 1 ∧
      0 ≤ t ∧ t ≤ 1 ∧
      |x - (-1 + (i : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) ∧
      |x - (-1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) ∧
      (x = -1 → i = 0 ∧ t = 0) ∧
      (x = 1 → i = 2 * m - 1 ∧ t = 1) := by
    intro x hx
    dsimp only
    rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
    let u : ℝ := (m : ℝ) * (x + 1)
    let i : ℕ := min (2 * m - 1) (Int.floor u).toNat
    let t : ℝ := u - (i : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg (le_of_lt hm_pos) (by linarith)
    have hu2m : u ≤ 2 * (m : ℝ) := by dsimp only [u]; nlinarith
    have hfl_nonneg : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
    have htoNat_z : ((Int.floor u).toNat : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl_nonneg
    have htoNat_r : ((Int.floor u).toNat : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast htoNat_z
    have hfl_le_u : (Int.floor u : ℝ) ≤ u := Int.floor_le u
    have htoNat_le_2m : (Int.floor u).toNat ≤ 2 * m := by
      have hr : ((Int.floor u).toNat : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
        rw [htoNat_r]; push_cast; linarith
      exact_mod_cast hr
    have hi_le : i ≤ 2 * m - 1 := Nat.min_le_left _ _
    have ht_bounds : 0 ≤ t ∧ t ≤ 1 := by
      by_cases hle : (Int.floor u).toNat ≤ 2 * m - 1
      · have hi_eq : i = (Int.floor u).toNat := Nat.min_eq_right hle
        have hi_r : (i : ℝ) = (Int.floor u : ℝ) := by rw [hi_eq, htoNat_r]
        dsimp only [t]
        rw [hi_r]
        exact ⟨by linarith, le_of_lt (by linarith [Int.lt_floor_add_one u])⟩
      · have h2m_eq : (Int.floor u).toNat = 2 * m := by omega
        have hu_eq : u = 2 * (m : ℝ) := by
          have hge : 2 * (m : ℝ) ≤ (Int.floor u : ℝ) := by
            rw [← htoNat_r, h2m_eq]; push_cast; rfl
          linarith
        have hi_eq : i = 2 * m - 1 := Nat.min_eq_left (by omega)
        have hi_r : (i : ℝ) = 2 * (m : ℝ) - 1 := by
          rw [hi_eq, Nat.cast_sub (by omega)]; push_cast; rfl
        dsimp only [t]
        rw [hu_eq, hi_r]
        exact ⟨by norm_num, by norm_num⟩
    have hx_eq : x = -1 + ((i : ℝ) + t) / (m : ℝ) := by
      have hu_def : u = (m : ℝ) * (x + 1) := rfl
      have ht_def : (i : ℝ) + t = u := by dsimp only [t]; ring
      rw [ht_def, hu_def, mul_div_cancel_left₀ _ hm_ne]
      ring
    have hd0 : |x - (-1 + (i : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : x - (-1 + (i : ℝ) / (m : ℝ)) = t / (m : ℝ) := by rw [hx_eq]; ring
      rw [hsub, abs_div, abs_of_nonneg ht_bounds.1, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right ht_bounds.2 (le_of_lt hm_pos)
    have hd1 : |x - (-1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ))| ≤ 1 / (m : ℝ) := by
      have hsub : x - (-1 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) = -(1 - t) / (m : ℝ) := by
        rw [hx_eq]; push_cast; ring
      rw [hsub, abs_div, abs_neg, abs_of_nonneg (by linarith [ht_bounds.2]), abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right (by linarith [ht_bounds.1]) (le_of_lt hm_pos)
    refine ⟨hi_le, ht_bounds.1, ht_bounds.2, hd0, hd1, ?_, ?_⟩
    · intro hxm1
      have hu_z : u = 0 := by dsimp only [u]; rw [hxm1]; ring
      have hi_z : i = 0 := by simp [i, hu_z]
      refine ⟨hi_z, ?_⟩
      show u - (i : ℝ) = 0
      rw [hu_z, hi_z]; norm_num
    · intro hx1
      have hu_2m : u = ((2 * m : ℕ) : ℝ) := by
        dsimp only [u]; rw [hx1]; push_cast; ring
      have hfl_2m : (Int.floor u).toNat = 2 * m := by
        rw [hu_2m, Int.floor_natCast]; rfl
      have hi_2m1 : i = 2 * m - 1 := by
        dsimp only [i]; rw [hfl_2m]; exact Nat.min_eq_left (by omega)
      refine ⟨hi_2m1, ?_⟩
      show u - (i : ℝ) = 1
      rw [hu_2m, hi_2m1, Nat.cast_sub (by omega)]
      push_cast; ring

  let twoPtBary : Fin K₀.n → Fin K₀.n → ℝ → (Fin K₀.n → ℝ) := fun a b α k =>
    (if k = a then 1 - α else 0) + (if k = b then α else 0)

  have hTwoPtCarrier : ∀ (a b : Fin K₀.n) (α : ℝ) (s : Finset (Fin K₀.n)),
      0 ≤ α → α ≤ 1 → a ∈ s → b ∈ s → twoPtBary a b α ∈ simplexCarrier K₀.n s := by
    intro a b α s hα0 hα1 ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro k
      dsimp only [twoPtBary]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith
    · dsimp only [twoPtBary]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ a), ite_eq_left (Finset.mem_univ b)]
      ring
    · intro k hk
      have hka : k ≠ a := fun h => hk (h ▸ ha)
      have hkb : k ≠ b := fun h => hk (h ▸ hb)
      simp [twoPtBary, hka, hkb]

  have hBdryBarySupport : ∀ (f : GridVert m → Fin K₀.n) (p : ℝ × ℝ),
      p ∈ closedSquare2 1 → max (|p.1|) (|p.2|) = 1 →
      ∃ u₁ u₂ : GridVert m,
        isGridBdryVert m u₁ ∧ isGridBdryVert m u₂ ∧
        dist p (gridVertPt u₁) ≤ 1 / (m : ℝ) ∧
        dist p (gridVertPt u₂) ≤ 1 / (m : ℝ) ∧
        ∀ s : Finset (Fin K₀.n), f u₁ ∈ s → f u₂ ∈ s →
          gridDiskBary m f p ∈ simplexCarrier K₀.n s := by
    intro f p hp hmax
    obtain ⟨hix_le, htx0, htx1, hdx0, hdx1, hx_m1, hx_p1⟩ := hClamp1D p.1 hp.1
    obtain ⟨hiy_le, hty0, hty1, hdy0, hdy1, hy_m1, hy_p1⟩ := hClamp1D p.2 hp.2
    let ux : ℝ := (m : ℝ) * (p.1 + 1)
    let uy : ℝ := (m : ℝ) * (p.2 + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    let tx : ℝ := ux - (ix : ℝ)
    let ty : ℝ := uy - (iy : ℝ)
    have hix0 : ix < 2 * m + 1 := by omega
    have hix1 : ix + 1 < 2 * m + 1 := by omega
    have hiy0 : iy < 2 * m + 1 := by omega
    have hiy1 : iy + 1 < 2 * m + 1 := by omega
    let v00 : GridVert m := (⟨ix, hix0⟩, ⟨iy, hiy0⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, hiy0⟩)
    let v01 : GridVert m := (⟨ix, hix0⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    have hd_v00 : dist p (gridVertPt v00) ≤ 1 / (m : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx0 hdy0
    have hd_v10 : dist p (gridVertPt v10) ≤ 1 / (m : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx1 hdy0
    have hd_v01 : dist p (gridVertPt v01) ≤ 1 / (m : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx0 hdy1
    have hd_v11 : dist p (gridVertPt v11) ≤ 1 / (m : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_le hdx1 hdy1
    have hBaryUnfold : gridDiskBary m f p =
        if ty ≤ tx then
          fun k => (if k = f v00 then 1 - tx else 0) +
            (if k = f v10 then tx - ty else 0) + (if k = f v11 then ty else 0)
        else
          fun k => (if k = f v00 then 1 - ty else 0) +
            (if k = f v01 then ty - tx else 0) + (if k = f v11 then tx else 0) := by
      unfold gridDiskBary
      rw [dite_eq_left hm]
    rcases max_eq_iff.mp hmax with ⟨hp1_abs, _⟩ | ⟨hp2_abs, _⟩
    · rcases eq_or_eq_neg_of_abs_eq hp1_abs with hp1 | hp1
      · obtain ⟨hix_eq, htx_eq⟩ := hx_p1 hp1
        have hix_val : ix = 2 * m - 1 := hix_eq
        have htx_val : tx = 1 := htx_eq
        have hix1_2m : ix + 1 = 2 * m := by omega
        refine ⟨v10, v11, Or.inr (Or.inl hix1_2m), Or.inr (Or.inl hix1_2m),
          hd_v10, hd_v11, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v10) (f v11) ty := by
          rw [hBaryUnfold, ite_eq_left (show ty ≤ tx by linarith)]
          funext k
          dsimp only [twoPtBary]
          rw [htx_val]
          simp only [sub_self, ite_self, zero_add]
        rw [hEq]
        exact hTwoPtCarrier (f v10) (f v11) ty s hty0 hty1 hs1 hs2
      · obtain ⟨hix_eq, htx_eq⟩ := hx_m1 hp1
        have hix_val : ix = 0 := hix_eq
        have htx_val : tx = 0 := htx_eq
        refine ⟨v00, v01, Or.inl hix_val, Or.inl hix_val, hd_v00, hd_v01, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v00) (f v01) ty := by
          rw [hBaryUnfold]
          split_ifs with hle
          · have hty_z : ty = 0 := le_antisymm (by linarith) hty0
            funext k; dsimp only [twoPtBary]; rw [htx_val, hty_z]; simp
          · funext k; dsimp only [twoPtBary]; rw [htx_val]; simp
        rw [hEq]
        exact hTwoPtCarrier (f v00) (f v01) ty s hty0 hty1 hs1 hs2
    · rcases eq_or_eq_neg_of_abs_eq hp2_abs with hp2 | hp2
      · obtain ⟨hiy_eq, hty_eq⟩ := hy_p1 hp2
        have hiy_val : iy = 2 * m - 1 := hiy_eq
        have hty_val : ty = 1 := hty_eq
        have hiy1_2m : iy + 1 = 2 * m := by omega
        refine ⟨v01, v11, Or.inr (Or.inr (Or.inr hiy1_2m)),
          Or.inr (Or.inr (Or.inr hiy1_2m)), hd_v01, hd_v11, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v01) (f v11) tx := by
          rw [hBaryUnfold]
          split_ifs with hle
          · have htx_1 : tx = 1 := le_antisymm htx1 (by linarith)
            funext k; dsimp only [twoPtBary]; rw [htx_1, hty_val]; simp
          · funext k; dsimp only [twoPtBary]; rw [hty_val]; simp
        rw [hEq]
        exact hTwoPtCarrier (f v01) (f v11) tx s htx0 htx1 hs1 hs2
      · obtain ⟨hiy_eq, hty_eq⟩ := hy_m1 hp2
        have hiy_val : iy = 0 := hiy_eq
        have hty_val : ty = 0 := hty_eq
        refine ⟨v00, v10, Or.inr (Or.inr (Or.inl hiy_val)),
          Or.inr (Or.inr (Or.inl hiy_val)), hd_v00, hd_v10, ?_⟩
        intro s hs1 hs2
        have hEq : gridDiskBary m f p = twoPtBary (f v00) (f v10) tx := by
          rw [hBaryUnfold, ite_eq_left (show ty ≤ tx by linarith)]
          funext k; dsimp only [twoPtBary]; rw [hty_val]; simp
        rw [hEq]
        exact hTwoPtCarrier (f v00) (f v10) tx s htx0 htx1 hs1 hs2

  
  have hSegHomotopy : ∀ (X : Set R3) (rim : ℝ → R3),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • γ₀ t + α • rim t ∈ X) →
      ¬ IsNullhomotopicLoopIn X γ₀ →
      ¬ IsNullhomotopicLoopIn X rim := by
    rintro X rim hSeg hNotNull ⟨H_rim, hCont_Hrim, hMaps_Hrim, hEnd_Hrim, hPer_Hrim⟩
    have hCont_rim : ContinuousOn rim (Set.Icc (0 : ℝ) 1) := by
      have hComp0 : ContinuousOn (fun t : ℝ => H_rim (0, t)) (Set.Icc (0 : ℝ) 1) :=
        hCont_Hrim.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨h0_Icc, ht⟩)
      exact hComp0.congr (fun t ht => (hEnd_Hrim t ht).1.symm)
    have hClosed_rim : rim 0 = rim 1 := by
      calc rim 0 = H_rim (0, 0) := (hEnd_Hrim 0 h0_Icc).1.symm
        _ = H_rim (0, 1) := hPer_Hrim 0 h0_Icc
        _ = rim 1 := (hEnd_Hrim 1 h1_Icc).1
    let F₁ : ℝ × ℝ → R3 := fun p => (1 - 3 * p.1) • γ₀ p.2 + (3 * p.1) • rim p.2
    let F₂ : ℝ × ℝ → R3 := fun p => H_rim (3 * p.1 - 1, p.2)
    let F₃ : ℝ × ℝ → R3 := fun p => (3 - 3 * p.1) • rim 0 + (3 * p.1 - 2) • γ₀ 0
    let H_comb : ℝ × ℝ → R3 := fun p =>
      if p.1 ≤ 1 / 3 then F₁ p
      else if p.1 ≤ 2 / 3 then F₂ p
      else F₃ p
    let S₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) 1
    let S₂ : Set (ℝ × ℝ) := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Icc (0 : ℝ) 1
    let S₃ : Set (ℝ × ℝ) := Set.Icc (2 / 3 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCl_S₁ : IsClosed S₁ := isClosed_Icc.prod isClosed_Icc
    have hCl_S₂ : IsClosed S₂ := isClosed_Icc.prod isClosed_Icc
    have hCl_S₃ : IsClosed S₃ := isClosed_Icc.prod isClosed_Icc
    have hCoverI₂ : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = (S₁ ∪ S₂) ∪ S₃ := by
      ext p
      simp only [S₁, S₂, S₃, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_total p.1 (1 / 3) with h13 | h13
        · exact Or.inl (Or.inl ⟨⟨hs0, h13⟩, ht⟩)
        · rcases le_total p.1 (2 / 3) with h23 | h23
          · exact Or.inl (Or.inr ⟨⟨h13, h23⟩, ht⟩)
          · exact Or.inr ⟨⟨h23, hs1⟩, ht⟩
      · rintro ((⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩) | ⟨⟨hs0, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
    have hCont_F₁ : ContinuousOn F₁ S₁ :=
      ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
        (hCont_γ.comp continuous_snd.continuousOn (fun _ hp => hp.2))).add
      (((continuous_const.mul continuous_fst).continuousOn).smul
        (hCont_rim.comp continuous_snd.continuousOn (fun _ hp => hp.2)))
    have hCont_F₂ : ContinuousOn F₂ S₂ :=
      hCont_Hrim.comp
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          continuous_snd).continuousOn
        (fun _ hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
    have hCont_F₃ : ContinuousOn F₃ S₃ :=
      (((continuous_const.sub (continuous_const.mul continuous_fst)).smul continuous_const).add
        (((continuous_const.mul continuous_fst).sub continuous_const).smul
          continuous_const)).continuousOn
    have hEq_S₁ : Set.EqOn H_comb F₁ S₁ := fun p hp => ite_eq_left hp.1.2
    have hEq_S₂ : Set.EqOn H_comb F₂ S₂ := by
      intro p hp
      dsimp only [H_comb]
      by_cases h13 : p.1 ≤ 1 / 3
      · rw [ite_eq_left h13]
        have hs : p.1 = 1 / 3 := le_antisymm h13 hp.1.1
        dsimp only [F₁, F₂]
        rw [hs]
        norm_num
        exact (hEnd_Hrim p.2 hp.2).1.symm
      · rw [ite_eq_right h13, ite_eq_left hp.1.2]
    have hEq_S₃ : Set.EqOn H_comb F₃ S₃ := by
      intro p hp
      dsimp only [H_comb]
      rw [ite_eq_right (show ¬ (p.1 ≤ 1 / 3) by linarith [hp.1.1])]
      split_ifs with h23
      · have hs : p.1 = 2 / 3 := le_antisymm h23 hp.1.1
        dsimp only [F₂, F₃]
        rw [hs, show (3 : ℝ) * (2 / 3) - 1 = 1 by ring,
          show (3 : ℝ) - 3 * (2 / 3) = 1 by ring, show (3 : ℝ) * (2 / 3) - 2 = 0 by ring,
          one_smul, zero_smul, add_zero, (hEnd_Hrim p.2 hp.2).2]
      · rfl
    have hCont_comb : ContinuousOn H_comb (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [hCoverI₂]
      exact ((hCont_F₁.congr hEq_S₁).union_of_isClosed (hCont_F₂.congr hEq_S₂) hCl_S₁ hCl_S₂).union_of_isClosed
        (hCont_F₃.congr hEq_S₃) (hCl_S₁.union hCl_S₂) hCl_S₃
    refine hNotNull ⟨H_comb, hCont_comb, ?_, ?_, ?_⟩
    · intro s hs t ht
      dsimp only [H_comb, F₁, F₂, F₃]
      split_ifs with h13 h23
      · exact hSeg t ht (3 * s) ⟨by linarith [hs.1], by linarith⟩
      · exact hMaps_Hrim (3 * s - 1) ⟨by linarith, by linarith⟩ t ht
      · have hmem := hSeg 0 h0_Icc (3 - 3 * s) ⟨by linarith [hs.2], by linarith⟩
        have h1α : 1 - (3 - 3 * s) = 3 * s - 2 := by ring
        rw [h1α, add_comm] at hmem
        exact hmem
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_comb, F₁]
        rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        simp
      · dsimp only [H_comb, F₃]
        rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 3)),
          ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 2 / 3))]
        rw [show (3 : ℝ) - 3 * 1 = 0 by ring, show (3 : ℝ) * 1 - 2 = 1 by ring,
          zero_smul, one_smul, zero_add]
    · intro s hs
      dsimp only [H_comb, F₁, F₂, F₃]
      split_ifs with h13 h23
      · rw [hClosed_γ, hClosed_rim]
      · exact hPer_Hrim (3 * s - 1) ⟨by linarith, by linarith⟩
      · rfl

  
  have hBdryVertImg : ∀ u : GridVert m, isGridBdryVert m u →
      f_raw (gridVertPt u) ∈ M₀ \ interior M₀ := by
    intro u hb
    obtain ⟨t_u, ht_u, heq_u⟩ := hBdry_fraw (gridVertPt u) (hGridSq u) (hGridBdryMax u hb)
    rw [heq_u]
    exact hMaps_γ ht_u

  let f₀ : GridVert m → Fin K₀.n := fun u =>
    if hb : isGridBdryVert m u then
      (Classical.choose (hLeb_bdry (f_raw (gridVertPt u)) (hBdryVertImg u hb))).1
    else
      Classical.choose (hLeb_int (f_raw (gridVertPt u)) (hMaps_fraw (hGridSq u)))

  have hf₀_bdry : ∀ u : GridVert m, isGridBdryVert m u →
      ∃ f_b ∈ K₀.oldBdry, f₀ u ∈ f_b := by
    intro u hb
    have hf₀_eq : f₀ u =
        (Classical.choose (hLeb_bdry (f_raw (gridVertPt u)) (hBdryVertImg u hb))).1 :=
      dite_eq_left hb
    have hmem_bv : f₀ u ∈ bdryVerts := by
      rw [hf₀_eq]
      exact (Classical.choose (hLeb_bdry (f_raw (gridVertPt u)) (hBdryVertImg u hb))).2
    exact (Finset.mem_filter.mp hmem_bv).2

  have hf₀_ball : ∀ u : GridVert m,
      Metric.ball (f_raw (gridVertPt u)) lam_star ⊆ U (f₀ u) := by
    intro u
    by_cases hb : isGridBdryVert m u
    · have hf₀_eq : f₀ u =
          (Classical.choose (hLeb_bdry (f_raw (gridVertPt u)) (hBdryVertImg u hb))).1 :=
        dite_eq_left hb
      rw [hf₀_eq]
      exact Set.Subset.trans (Metric.ball_subset_ball (min_le_right _ _))
        (Classical.choose_spec (hLeb_bdry (f_raw (gridVertPt u)) (hBdryVertImg u hb)))
    · have hf₀_eq : f₀ u =
          Classical.choose (hLeb_int (f_raw (gridVertPt u)) (hMaps_fraw (hGridSq u))) :=
        dite_eq_right hb
      rw [hf₀_eq]
      exact Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _))
        (Classical.choose_spec (hLeb_int (f_raw (gridVertPt u)) (hMaps_fraw (hGridSq u))))

  have hStar : ∀ (u : GridVert m) (q : ℝ × ℝ), q ∈ closedSquare2 1 →
      dist q (gridVertPt u) ≤ 1 / (m : ℝ) → f_raw q ∈ U (f₀ u) := by
    intro u q hq_sq hdist_le
    have hdist_lt : dist q (gridVertPt u) < δ_sq := lt_of_le_of_lt hdist_le hInv_lt_δ
    have hdist_f : dist (f_raw q) (f_raw (gridVertPt u)) < lam_star :=
      hUC_fraw q hq_sq (gridVertPt u) (hGridSq u) hdist_lt
    exact hf₀_ball u (Metric.mem_ball.mpr hdist_f)

  have hSimpInTet : ∀ (q : ℝ × ℝ) (s : Finset (Fin K₀.n)), q ∈ closedSquare2 1 →
      (∀ a ∈ s, f_raw q ∈ U a) → ∃ t ∈ K₀.tets, s ⊆ tetFinset t := by
    intro q s hq_sq hall
    have hy : f_raw q ∈ M₀ := hMaps_fraw hq_sq
    rw [← hImg_K₀] at hy
    rcases hy with ⟨w, ⟨t, ht, hw⟩, heq_w⟩
    refine ⟨t, ht, ?_⟩
    intro a ha
    have hw_pos : 0 < w a := (hStar_iff w ⟨t, ht, hw⟩ a).mp (heq_w.symm ▸ hall a ha)
    by_contra hna
    linarith [hw.2.2 a hna]

  have hEdgeInOldBdry : ∀ (u₁ u₂ : GridVert m), isGridBdryVert m u₁ →
      dist (gridVertPt u₁) (gridVertPt u₂) ≤ 1 / (m : ℝ) →
      ∃ f_b ∈ K₀.oldBdry, ({f₀ u₁, f₀ u₂} : Finset (Fin K₀.n)) ⊆ f_b := by
    intro u₁ u₂ hb₁ hdist₁₂
    have hy_bdry : f_raw (gridVertPt u₁) ∈ M₀ \ interior M₀ := hBdryVertImg u₁ hb₁
    rw [← hImgBdry_K₀] at hy_bdry
    rcases hy_bdry with ⟨w, ⟨f_b, hf_b, hw_fb⟩, heq_w⟩
    have hw_car : w ∈ K₀.carrier := hBdrySub ⟨f_b, hf_b, hw_fb⟩
    refine ⟨f_b, (hBdryFace_props f_b hf_b).2, ?_⟩
    intro a ha
    have hInU : f_raw (gridVertPt u₁) ∈ U a := by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hStar u₁ (gridVertPt u₁) (hGridSq u₁)
          (by rw [dist_self]; exact div_nonneg zero_le_one (le_of_lt hm_pos))
      · rw [Finset.mem_singleton.mp ha']
        exact hStar u₂ (gridVertPt u₁) (hGridSq u₁) hdist₁₂
    have hw_pos : 0 < w a := (hStar_iff w hw_car a).mp (heq_w.symm ▸ hInU)
    by_contra hna
    linarith [hw_fb.2.2 a hna]

  have hClause6 : ∀ f_b : Finset (Fin K₀.n), K₀.isBdryFace f_b →
      (∃ u : GridVert m, isGridBdryVert m u ∧ f₀ u ∈ f_b) →
      f_b ∈ K₀.oldBdry ∧ K₀.geomMap '' (simplexCarrier K₀.n f_b) ⊆ O_B := by
    rintro f_b hf_b ⟨u, hb_u, hfu_fb⟩
    refine ⟨(hBdryFace_props f_b hf_b).2, ?_⟩
    intro z hz
    obtain ⟨t_u, ht_u, heq_u⟩ := hBdry_fraw (gridVertPt u) (hGridSq u) (hGridBdryMax u hb_u)
    have hy_M₀ : f_raw (gridVertPt u) ∈ M₀ := hMaps_fraw (hGridSq u)
    have hy_U : f_raw (gridVertPt u) ∈ U (f₀ u) :=
      hStar u (gridVertPt u) (hGridSq u)
        (by rw [dist_self]; exact div_nonneg zero_le_one (le_of_lt hm_pos))
    have hd_half : dist z (f_raw (gridVertPt u)) < ε_B / 2 :=
      hTwoHop (f₀ u) (f_raw (gridVertPt u)) hy_M₀ hy_U f_b hf_b hfu_fb z hz
    rw [heq_u] at hd_half
    exact hBall_OB z ⟨t_u, ht_u, by linarith⟩

  refine ⟨m, f₀, hm, ?_, hf₀_bdry, ?_, ?_, hClause6, ?_⟩
  · 
    intro ix iy hix1 hiy1
    let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
    let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    have hd00 : dist (gridVertPt v00) (gridVertPt v00) ≤ 1 / (m : ℝ) := by
      rw [dist_self]; exact div_nonneg zero_le_one (le_of_lt hm_pos)
    have hd10 : dist (gridVertPt v00) (gridVertPt v10) ≤ 1 / (m : ℝ) :=
      hGridStepDist v00 v10 (by dsimp only [v00, v10]; push_cast; norm_num)
        (by dsimp only [v00, v10]; simp)
    have hd01 : dist (gridVertPt v00) (gridVertPt v01) ≤ 1 / (m : ℝ) :=
      hGridStepDist v00 v01 (by dsimp only [v00, v01]; simp)
        (by dsimp only [v00, v01]; push_cast; norm_num)
    have hd11 : dist (gridVertPt v00) (gridVertPt v11) ≤ 1 / (m : ℝ) :=
      hGridStepDist v00 v11 (by dsimp only [v00, v11]; push_cast; norm_num)
        (by dsimp only [v00, v11]; push_cast; norm_num)
    refine ⟨?_, ?_⟩
    · refine hSimpInTet (gridVertPt v00) {f₀ v00, f₀ v10, f₀ v11} (hGridSq v00) ?_
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hStar v00 (gridVertPt v00) (hGridSq v00) hd00
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hStar v10 (gridVertPt v00) (hGridSq v00) hd10
        · rw [Finset.mem_singleton.mp ha]
          exact hStar v11 (gridVertPt v00) (hGridSq v00) hd11
    · refine hSimpInTet (gridVertPt v00) {f₀ v00, f₀ v01, f₀ v11} (hGridSq v00) ?_
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hStar v00 (gridVertPt v00) (hGridSq v00) hd00
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hStar v01 (gridVertPt v00) (hGridSq v00) hd01
        · rw [Finset.mem_singleton.mp ha]
          exact hStar v11 (gridVertPt v00) (hGridSq v00) hd11
  · 
    intro ix hix1
    refine ⟨?_, ?_⟩
    · exact hEdgeInOldBdry (⟨ix, by omega⟩, ⟨0, by omega⟩) (⟨ix + 1, hix1⟩, ⟨0, by omega⟩)
        (Or.inr (Or.inr (Or.inl rfl)))
        (hGridStepDist _ _ (by push_cast; norm_num) (by simp))
    · exact hEdgeInOldBdry (⟨ix, by omega⟩, ⟨2 * m, by omega⟩) (⟨ix + 1, hix1⟩, ⟨2 * m, by omega⟩)
        (Or.inr (Or.inr (Or.inr rfl)))
        (hGridStepDist _ _ (by push_cast; norm_num) (by simp))
  · 
    intro iy hiy1
    refine ⟨?_, ?_⟩
    · exact hEdgeInOldBdry (⟨0, by omega⟩, ⟨iy, by omega⟩) (⟨0, by omega⟩, ⟨iy + 1, hiy1⟩)
        (Or.inl rfl)
        (hGridStepDist _ _ (by simp) (by push_cast; norm_num))
    · exact hEdgeInOldBdry (⟨2 * m, by omega⟩, ⟨iy, by omega⟩) (⟨2 * m, by omega⟩, ⟨iy + 1, hiy1⟩)
        (Or.inr (Or.inl rfl))
        (hGridStepDist _ _ (by simp) (by push_cast; norm_num))
  · 
    refine hSegHomotopy (O_B ∩ (M \ interior M))
      (fun t => K₀.geomMap (gridDiskBary m f₀ (sqPerimParam 1 (8 * t)))) ?_ hNotNull_OB
    intro t ht α hα
    let p_t : ℝ × ℝ := sqPerimParam 1 (8 * t)
    obtain ⟨hp_sq, hp_max, hp_val⟩ := hPerim_fraw t ht
    have hγ_bdry : γ₀ t ∈ M₀ \ interior M₀ := hMaps_γ ht
    rw [← hImgBdry_K₀] at hγ_bdry
    rcases hγ_bdry with ⟨w_t, ⟨f_b, hf_b, hw_fb⟩, hw_geom⟩
    have hw_car : w_t ∈ K₀.carrier := hBdrySub ⟨f_b, hf_b, hw_fb⟩
    obtain ⟨u₁, u₂, hb₁, _, hd₁, hd₂, hSupp⟩ := hBdryBarySupport f₀ p_t hp_sq hp_max
    have hfu₁ : f₀ u₁ ∈ f_b := by
      have hU₁ : K₀.geomMap w_t ∈ U (f₀ u₁) := by
        rw [hw_geom, ← hp_val]
        exact hStar u₁ p_t hp_sq hd₁
      have hpos₁ : 0 < w_t (f₀ u₁) := (hStar_iff w_t hw_car (f₀ u₁)).mp hU₁
      by_contra hna
      linarith [hw_fb.2.2 (f₀ u₁) hna]
    have hfu₂ : f₀ u₂ ∈ f_b := by
      have hU₂ : K₀.geomMap w_t ∈ U (f₀ u₂) := by
        rw [hw_geom, ← hp_val]
        exact hStar u₂ p_t hp_sq hd₂
      have hpos₂ : 0 < w_t (f₀ u₂) := (hStar_iff w_t hw_car (f₀ u₂)).mp hU₂
      by_contra hna
      linarith [hw_fb.2.2 (f₀ u₂) hna]
    have hb_fb : gridDiskBary m f₀ p_t ∈ simplexCarrier K₀.n f_b := hSupp f_b hfu₁ hfu₂
    obtain ⟨hz_fb, hz_geom⟩ := hConvLin f_b w_t (gridDiskBary m f₀ p_t) α hw_fb hb_fb hα
    have hSegEq : (1 - α) • γ₀ t + α • K₀.geomMap (gridDiskBary m f₀ p_t) =
        K₀.geomMap ((1 - α) • w_t + α • gridDiskBary m f₀ p_t) := by
      rw [hz_geom, hw_geom]
    rw [hSegEq]
    refine ⟨?_, ?_⟩
    · exact (hClause6 f_b hf_b ⟨u₁, hb₁, hfu₁⟩).2 (Set.mem_image_of_mem _ hz_fb)
    · have hInBdryM₀ : K₀.geomMap ((1 - α) • w_t + α • gridDiskBary m f₀ p_t) ∈
          M₀ \ interior M₀ := by
        rw [← hImgBdry_K₀]
        exact Set.mem_image_of_mem _ ⟨f_b, hf_b, hz_fb⟩
      rw [hBdry_M₀] at hInBdryM₀
      exact hInBdryM₀.2


theorem poly_manifold_triangulation_and_simplicial_disk : ∀ (M : Set R3) (cells_M : List PolyCell3) (O_B : Set R3) (γ₀ : ℝ → R3),
      IsCompact M →
      IsPolyCellPartition M cells_M →
      IsPLManifoldWithBdry3 M →
      IsOpen O_B →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ (M \ interior M)) →
      IsNullhomotopicLoopIn M γ₀ →
      ¬ IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) γ₀ →
      ∃ (M₀ : Set R3) (K₀ : CombMan3) (m : ℕ) (f₀ : GridVert m → Fin K₀.n),
        M₀ ⊆ M ∧
        M₀ \ interior M₀ = M₀ ∩ (M \ interior M) ∧
        IsValidCombMan3 M K₀ ∧
        Set.InjOn K₀.geomMap K₀.carrier ∧
        K₀.geomMap '' K₀.carrier = M₀ ∧
        K₀.geomMap '' K₀.bdryCarrier = M₀ \ interior M₀ ∧
        K₀.newBdryCarrier = ∅ ∧
        IsValidGridDiskMap M O_B m K₀ f₀ :=
by
  intro M cells_M O_B γ₀ hComp_M hPart_M hMan_M hOpen_OB hCont_γ hClosed_γ hMaps_γ hNull_M hNotNull_OB
  have hMaps_OB : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) O_B :=
    fun t ht => (hMaps_γ ht).1
  have hMaps_bdry : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (M \ interior M) :=
    fun t ht => (hMaps_γ ht).2
  have hComp_γ : IsCompact (γ₀ '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hCont_γ
  have hSub_OB : γ₀ '' Set.Icc (0 : ℝ) 1 ⊆ ⋃ (_ : Unit), O_B := by
    rintro y ⟨t, ht, rfl⟩
    exact Set.mem_iUnion.mpr ⟨(), hMaps_OB ht⟩
  obtain ⟨ε_B, hε_B, hLeb_OB⟩ :=
    lebesgue_number_lemma_of_metric hComp_γ (fun _ : Unit => hOpen_OB) hSub_OB
  have hBall_OB : ∀ y : R3, (∃ t ∈ Set.Icc (0 : ℝ) 1, dist y (γ₀ t) < ε_B) → y ∈ O_B := by
    rintro y ⟨t, ht, hdist⟩
    obtain ⟨_, hSub⟩ := hLeb_OB (γ₀ t) (Set.mem_image_of_mem γ₀ ht)
    exact hSub (Metric.mem_ball.mpr hdist)
  obtain ⟨M₀, cells_M₀, hM₀_sub, hComp_M₀, hPreconn_M₀, hPart_M₀, hBdry_M₀,
      hMaps_γ_M₀, hNull_M₀, hLocalBdry, hAvoidLines⟩ :=
    clopen_component_and_pl_bdry_local_connectivity M cells_M γ₀
      hComp_M hPart_M hMan_M hCont_γ hMaps_bdry hNull_M
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hM₀_ne : M₀.Nonempty := ⟨γ₀ 0, (hMaps_γ_M₀ h0_mem).1⟩
  have hδ_pos : 0 < ε_B / 4 := by linarith
  obtain ⟨K₀, hValid_K₀, hInj_K₀, hImg_K₀, hImgBdry_K₀, hNewBdry_K₀, hMesh_K₀⟩ :=
    arrangement_flag_triangulation_combman3 simplicial_2complex_f2_euler_le_one
      M M₀ cells_M₀ (ε_B / 4)
      hM₀_sub hM₀_ne hComp_M₀ hPreconn_M₀ hPart_M₀ hBdry_M₀ hδ_pos hLocalBdry hAvoidLines
  obtain ⟨m, f₀, hDisk_f₀⟩ :=
    lebesgue_star_simplicial_grid_disk_approx M M₀ O_B γ₀ ε_B K₀
      hM₀_sub hComp_M₀ hBdry_M₀ hε_B hBall_OB hCont_γ hClosed_γ hMaps_γ_M₀
      hNull_M₀ hNotNull_OB hValid_K₀ hInj_K₀ hImg_K₀ hImgBdry_K₀ hNewBdry_K₀ hMesh_K₀
  exact ⟨M₀, K₀, m, f₀,
    hM₀_sub, hBdry_M₀, hValid_K₀, hInj_K₀, hImg_K₀, hImgBdry_K₀, hNewBdry_K₀, hDisk_f₀⟩

