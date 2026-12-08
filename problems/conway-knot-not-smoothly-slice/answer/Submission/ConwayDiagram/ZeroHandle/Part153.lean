import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part064
import Submission.ConwayDiagram.ZeroHandle.Part142
import Submission.ConwayDiagram.ZeroHandle.Part152

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2c_preconn_incompress_and_meridian : ∀ (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ X₂ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ s₂ : ℝ)
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (h' : Fin K'.n → ℝ)
      (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (vMap : Fin N₂ → Fin K'.n),
      let N_A2 := g₂_skel_inv '' (torus3Proj ''
        {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|})
      Set.InjOn ι₁_ext M₁_ext.carrier →
      ContinuousOn φ₁ M₁_ext.carrier →
      IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
        r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
        K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
        M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
      X₂ = X₁ ∪ N_A2 →
      N_A2 = cut2eWeightedCollarSet K' ι_K' h' c₁ δ (Finset.univ.image vMap) →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      ContinuousOn g₂_skel X₂ →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) →
      g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel →
      (∀ x ∈ closedCube3 (1 / 2), x 0 = -(1 / 8 : ℝ) →
        ∃ w ∈ T_K'_m, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
          ψ' w = QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)) ∧
          y₂' w = QuotientAddGroup.mk (s₂ * x 2)) →
      (∀ x ∈ closedCube3 (1 / 2), x 0 = (1 / 8 : ℝ) →
        ∃ w ∈ T_K'_p, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
          ψ' w = QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)) ∧
          y₂' w = QuotientAddGroup.mk (s₂ * x 2)) →
      (∀ x ∈ closedCube3 (1 / 2), |x 0| ≤ 1 / 8 → x 1 = (1 / 8 : ℝ) →
        ∃ w ∈ K'.carrier, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
          ψ' w = QuotientAddGroup.mk (c₁ - δ)) →
      (∀ x ∈ closedCube3 (1 / 2), |x 0| ≤ 1 / 8 → x 1 = -(1 / 8 : ℝ) →
        ∃ w ∈ K'.carrier, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
          ψ' w = QuotientAddGroup.mk (c₁ + δ)) →
      ∃ γ_mer : ℝ → (Fin M₂_ext.n → ℝ),
        IsPreconnected M₂_ext.carrier ∧
        (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) N_A2 →
          IsZHNullhomotopicLoopIn (ι₁_ext '' M₁_ext.carrier) γ →
          IsZHNullhomotopicLoopIn N_A2 γ) ∧
        ContinuousOn γ_mer (Set.Icc (0 : ℝ) 1) ∧
        γ_mer 0 = γ_mer 1 ∧
        Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) T_mer ∧
        ¬ IsZHNullhomotopicLoopIn T_mer γ_mer ∧
        (∀ w₁ : ℝ → (Fin M₁_ext.n → ℝ),
          ContinuousOn w₁ (Set.Icc (0 : ℝ) 1) →
          Set.MapsTo w₁ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁ t) = ι₂_ext (γ_mer t)) →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (w₁ t)).2)) :=
by
  classical
  intro W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁ X₂ T'_minus T'_plus
    T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab g₂_skel g₂_skel_inv φ₁ r₂ r₃ c₁ δ s₂
    v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
    N_A2 _hInj_ι1 _hCont_φ1 hExc hX2_eq hNA2_col hX2_inter_M2
    hCont_g2 hCont_g2inv _hMaps_g2 _hMaps_g2inv hg2_left hg2_right hImg_Tmer
    hEval_m hEval_p hEval_lo hEval_hi

  
  rcases hExc with ⟨_, _, _, _, _, _, _, hs2_pm, _, _, hPreK', hInj_ιK', hImg_KM1,
    _, _, _, hTKm_bdry, hTKp_bdry, _, _, _, _, _, hCont_ψ', hCont_y2', hy2_compat,
    ⟨G', hCont_G', hG'0, hG'1⟩, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hInj_ι2, _, _, _, hM2_sub_M1, hNcol_sub_M1, hM1_eq_union, _, _, _, hM2_bdry, _⟩

  
  have hFact1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hc1 : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.continuous_mk' (1 : ℝ)

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a : α => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ h0 h1 h2
    have hEq : (fun a : α => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) =
        fun a => f₀ a • BraidClosure.mkR3 1 0 0 + f₁ a • BraidClosure.mkR3 0 1 0 +
          f₂ a • BraidClosure.mkR3 0 0 1 := by
      funext a; ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    rw [hEq]
    exact ((h0.smul continuous_const).add (h1.smul continuous_const)).add (h2.smul continuous_const)

  have hCont_proj : Continuous torus3Proj :=
    (hCont_mk.comp (hCont_coord 0)).prodMk
      ((hCont_mk.comp (hCont_coord 1)).prodMk (hCont_mk.comp (hCont_coord 2)))

  have hAddCircleDiff : ∀ u v : ℝ,
      (QuotientAddGroup.mk u : AddCircle (1 : ℝ)) = QuotientAddGroup.mk v ↔
        ∃ k : ℤ, u - v = (k : ℝ) := by
    intro u v
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub]
    change ((u - v : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩

  let clampI : ℝ → ↑unitInterval := fun x =>
    ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hCont_clampI : Continuous clampI :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hClamp_id : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1), clampI x = ⟨x, hx⟩ := by
    intro x ⟨hx0, hx1⟩; ext; simp [clampI, min_eq_right hx1, max_eq_right hx0]
  have hClamp_val : ∀ x ∈ Set.Icc (0 : ℝ) 1, (clampI x).1 = x := by
    intro x hx; exact congrArg Subtype.val (hClamp_id x hx)

  have hBdrySub : ∀ M : ZHCombMan3, M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hpos : 0 < (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by omega
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨ht_in, hf_sub⟩ := List.mem_filter.mp ht_filt
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_in, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hTKm_carr : T_K'_m ⊆ K'.carrier := hTKm_bdry.trans (hBdrySub K')
  have hTKp_carr : T_K'_p ⊆ K'.carrier := hTKp_bdry.trans (hBdrySub K')
  have hTmer_carr : T_mer ⊆ M₂_ext.carrier := by
    have hsub : T_mer ⊆ M₂_ext.bdryCarrier := by rw [hM2_bdry]; exact Set.subset_union_left
    exact hsub.trans (hBdrySub M₂_ext)

  have hCompactSimp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hCl : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
          (⋂ i ∈ (Finset.univ \ s), {w : Fin n → ℝ | w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
      exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hCl ?_
    intro w ⟨hw0, hw1, _⟩ i _
    exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

  have hCompactMan : ∀ M : ZHCombMan3, IsCompact M.carrier := by
    intro M
    have hList : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
        IsCompact {w : Fin M.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} := by
      intro L; induction L with
      | nil =>
        have : {w : Fin M.n → ℝ | ∃ t ∈ ([] : List _), w ∈ zhSimplexCarrier M.n (zhTetFinset t)} = ∅ := by
          ext w; simp
        rw [this]; exact isCompact_empty
      | cons t rest ih =>
        have : {w : Fin M.n → ℝ | ∃ t' ∈ t :: rest, w ∈ zhSimplexCarrier M.n (zhTetFinset t')} =
            zhSimplexCarrier M.n (zhTetFinset t) ∪
            {w : Fin M.n → ℝ | ∃ t' ∈ rest, w ∈ zhSimplexCarrier M.n (zhTetFinset t')} := by
          ext w; simp [List.mem_cons, or_and_right, exists_or]
        rw [this]; exact (hCompactSimp M.n (zhTetFinset t)).union ih
    exact hList M.tets

  have hExistsInv : ∀ {m n : ℕ} (C : Set (Fin m → ℝ)) (ι : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      IsCompact C → Set.InjOn ι C →
      ∃ j_inv : (Fin n → ℝ) → (Fin m → ℝ),
        ContinuousOn j_inv (ι '' C) ∧
        Set.MapsTo j_inv (ι '' C) C ∧
        (∀ w ∈ C, j_inv (ι w) = w) ∧
        (∀ z ∈ ι '' C, ι (j_inv z) = z) := by
    intro m n C ι hComp hInj
    have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hComp
    let e : ↥C ≃ ↥(ι '' C) :=
      Equiv.ofBijective (fun w => ⟨ι w.1, ⟨w.1, w.2, rfl⟩⟩)
        ⟨fun w₁ w₂ h => Subtype.ext (hInj w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨z, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
    have hCont_e : Continuous ⇑e :=
      (ι.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    let h_homeo : ↥C ≃ₜ ↥(ι '' C) := hCont_e.homeoOfEquivCompactToT2
    let j_inv : (Fin n → ℝ) → (Fin m → ℝ) := fun z =>
      if hz : z ∈ ι '' C then (h_homeo.symm ⟨z, hz⟩).1 else 0
    refine ⟨j_inv, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : (ι '' C).domRestrict j_inv = fun z : ↥(ι '' C) => (h_homeo.symm z).1 := by
        funext ⟨z, hz⟩
        change (if hz' : z ∈ ι '' C then (h_homeo.symm ⟨z, hz'⟩).1 else 0) = (h_homeo.symm ⟨z, hz⟩).1
        simp only [hz, ↓reduceDIte]
      rw [hEqDom]; exact continuous_subtype_val.comp h_homeo.continuous_symm
    · intro z hz; simp only [j_inv, hz, ↓reduceDIte]; exact (h_homeo.symm ⟨z, hz⟩).2
    · intro w hw
      have hz : ι w ∈ ι '' C := ⟨w, hw, rfl⟩
      simp only [j_inv, hz, ↓reduceDIte]
      exact congrArg Subtype.val (h_homeo.symm_apply_apply ⟨w, hw⟩)
    · intro z hz
      simp only [j_inv, hz, ↓reduceDIte]
      exact congrArg Subtype.val (h_homeo.apply_symm_apply ⟨z, hz⟩)

  let M_set : Set (Fin W₁₁.n → ℝ) := ι₁_ext '' M₁_ext.carrier
  let Img₂ : Set (Fin W₁₁.n → ℝ) := ι₂_ext '' M₂_ext.carrier
  let S_A2 : Set R3 := {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|}
  let P_A2 : Set Torus3 := torus3Proj '' S_A2

  obtain ⟨j_K'_inv, hCont_jKinv_raw, hMaps_jKinv_raw, hjK_left, hjK_right_raw⟩ :=
    hExistsInv K'.carrier ι_K' (hCompactMan K') hInj_ιK'
  have hCont_jKinv : ContinuousOn j_K'_inv M_set := by dsimp [M_set]; rwa [← hImg_KM1]
  have hMaps_jKinv : Set.MapsTo j_K'_inv M_set K'.carrier := by dsimp [M_set]; rwa [← hImg_KM1]
  have hjK_right : ∀ z ∈ M_set, ι_K' (j_K'_inv z) = z := by dsimp [M_set]; rwa [← hImg_KM1]

  obtain ⟨j₂_inv, hCont_j2inv, hMaps_j2inv, hj2_left, hj2_right⟩ :=
    hExistsInv M₂_ext.carrier ι₂_ext (hCompactMan M₂_ext) hInj_ι2

  have hNA2_sub_X2 : N_A2 ⊆ X₂ := by rw [hX2_eq]; exact Set.subset_union_right
  have hNA2_sub_M1 : N_A2 ⊆ M_set := by rw [hNA2_col]; exact hNcol_sub_M1
  have hK_eq_M2_NA2 : ι_K' '' K'.carrier = Img₂ ∪ N_A2 := by
    rw [hImg_KM1]; change M_set = Img₂ ∪ N_A2
    rw [hNA2_col]; exact hM1_eq_union
  have hTmer_sub_X2 : ι₂_ext '' T_mer ⊆ X₂ := by
    rw [← hX2_inter_M2]; exact Set.inter_subset_left
  have hTmer_sub_Img2 : ι₂_ext '' T_mer ⊆ Img₂ := Set.image_mono hTmer_carr
  have hTmer_sub_P12 : wtCutTmerModel ⊆ wtCutP12 := by
    rintro _ ⟨x, ⟨hc, hmax⟩, rfl⟩
    exact ⟨x, ⟨hc, le_of_eq hmax.symm⟩, rfl⟩
  have hPA2_sub_P12 : P_A2 ⊆ wtCutP12 := by
    rintro _ ⟨x, ⟨hc, _, hx1⟩, rfl⟩
    exact ⟨x, ⟨hc, le_trans hx1 (le_max_right _ _)⟩, rfl⟩

  have hImg_Tmer_inv : g₂_skel_inv '' wtCutTmerModel = ι₂_ext '' T_mer := by
    rw [← hImg_Tmer]
    ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hg2_left w (hTmer_sub_X2 hw)]; exact hw
    · intro hw
      exact ⟨g₂_skel z, ⟨z, hw, rfl⟩, hg2_left z (hTmer_sub_X2 hw)⟩

  
  have hCompact_CubeHalf : IsCompact (closedCube3 (1 / 2)) := by
    have hCl : IsClosed (closedCube3 (1 / 2)) := by
      have hEq : closedCube3 (1 / 2) = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1 / 2} := by
        ext x; simp [closedCube3]
      rw [hEq]; exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 1) hCl ?_
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 / 4 := by
      have := hx 0; have := abs_nonneg (x 0); change |x 0| ^ 2 ≤ 1 / 4; nlinarith
    have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 / 4 := by
      have := hx 1; have := abs_nonneg (x 1); change |x 1| ^ 2 ≤ 1 / 4; nlinarith
    have h2 : ‖x.ofLp 2‖ ^ 2 ≤ 1 / 4 := by
      have := hx 2; have := abs_nonneg (x 2); change |x 2| ^ 2 ≤ 1 / 4; nlinarith
    have hnn := norm_nonneg x; nlinarith

  have hCl_NA2 : IsClosed N_A2 := by
    have hCl_SA2 : IsClosed S_A2 :=
      hCompact_CubeHalf.isClosed.inter
        ((isClosed_le (hCont_coord 0).abs continuous_const).inter
          (isClosed_le continuous_const (hCont_coord 1).abs))
    have hComp_SA2 : IsCompact S_A2 :=
      IsCompact.of_isClosed_subset hCompact_CubeHalf hCl_SA2 (fun _ hx => hx.1)
    have hComp_PA2 : IsCompact P_A2 := hComp_SA2.image hCont_proj
    exact (hComp_PA2.image_of_continuousOn (hCont_g2inv.mono hPA2_sub_P12)).isClosed

  have hPreconn_TmerModel : IsPreconnected wtCutTmerModel := by
    let F_E : Set R3 := {x | (1 / 8 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 8 ∧ -(1 / 8) ≤ x 1 ∧ x 1 ≤ 1 / 8 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    let F_N : Set R3 := {x | -(1 / 8 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 8 ∧ 1 / 8 ≤ x 1 ∧ x 1 ≤ 1 / 8 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    let F_W : Set R3 := {x | -(1 / 8 : ℝ) ≤ x 0 ∧ x 0 ≤ -(1 / 8) ∧ -(1 / 8) ≤ x 1 ∧ x 1 ≤ 1 / 8 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    let F_S : Set R3 := {x | -(1 / 8 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 8 ∧ -(1 / 8) ≤ x 1 ∧ x 1 ≤ -(1 / 8) ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
        Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
      intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
      rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
      rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
      have hLo : ∀ (a c d : ℝ), a ≤ c → a ≤ d → a ≤ α * c + β * d := fun a c d hc hd => by
        calc a = (α + β) * a := by rw [hαβ, one_mul]
          _ ≤ α * c + β * d := by nlinarith
      have hHi : ∀ (b c d : ℝ), c ≤ b → d ≤ b → α * c + β * d ≤ b := fun b c d hc hd => by
        calc α * c + β * d ≤ (α + β) * b := by nlinarith
          _ = b := by rw [hαβ, one_mul]
      exact ⟨hLo _ _ _ hx0a hy0a, hHi _ _ _ hx0b hy0b,
        hLo _ _ _ hx1a hy1a, hHi _ _ _ hx1b hy1b,
        hLo _ _ _ hx2a hy2a, hHi _ _ _ hx2b hy2b⟩
    have hPE : IsPreconnected F_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected F_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected F_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected F_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (F_E ∪ F_N) :=
      hPE.union (BraidClosure.mkR3 (1 / 8) (1 / 8) 0)
        (by simp [F_E, BraidClosure.mkR3]) (by simp [F_N, BraidClosure.mkR3]) hPN
    have hENW : IsPreconnected ((F_E ∪ F_N) ∪ F_W) :=
      hEN.union (BraidClosure.mkR3 (-(1 / 8)) (1 / 8) 0)
        (Or.inr (by simp [F_N, BraidClosure.mkR3])) (by simp [F_W, BraidClosure.mkR3]) hPW
    have hENWS : IsPreconnected (((F_E ∪ F_N) ∪ F_W) ∪ F_S) :=
      hENW.union (BraidClosure.mkR3 (-(1 / 8)) (-(1 / 8)) 0)
        (Or.inr (by simp [F_W, BraidClosure.mkR3])) (by simp [F_S, BraidClosure.mkR3]) hPS
    have hEq : {x : R3 | x ∈ closedCube3 (1 / 2) ∧ max (|x 0|) (|x 1|) = 1 / 8} =
        (((F_E ∪ F_N) ∪ F_W) ∪ F_S) := by
      ext x
      simp only [closedCube3, F_E, F_N, F_W, F_S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hc, hmax⟩
        have h0 : |x 0| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hmax)
        have h1 : |x 1| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hmax)
        rcases abs_le.mp h0 with ⟨h0a, h0b⟩
        rcases abs_le.mp h1 with ⟨h1a, h1b⟩
        rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        rcases max_choice (|x 0|) (|x 1|) with hm0 | hm1
        · have hx0 : |x 0| = 1 / 8 := hm0 ▸ hmax
          rcases le_or_gt 0 (x 0) with hnn | hneg
          · left; left; left; exact ⟨by linarith [abs_of_nonneg hnn], h0b, h1a, h1b, h2a, h2b⟩
          · left; right; exact ⟨h0a, by linarith [abs_of_neg hneg], h1a, h1b, h2a, h2b⟩
        · have hx1 : |x 1| = 1 / 8 := hm1 ▸ hmax
          rcases le_or_gt 0 (x 1) with hnn | hneg
          · left; left; right; exact ⟨h0a, h0b, by linarith [abs_of_nonneg hnn], h1b, h2a, h2b⟩
          · right; exact ⟨h0a, h0b, h1a, by linarith [abs_of_neg hneg], h2a, h2b⟩
      · intro hx
        have hAll : |x 0| ≤ 1 / 8 ∧ |x 1| ≤ 1 / 8 ∧ |x 2| ≤ 1 / 2 ∧ max (|x 0|) (|x 1|) = 1 / 8 := by
          rcases hx with (((hE | hN) | hW) | hS)
          · rcases hE with ⟨a, b, c, d, e, f⟩
            have hx0 : x 0 = 1 / 8 := le_antisymm b a
            refine ⟨by rw [hx0]; norm_num, abs_le.mpr ⟨c, d⟩, abs_le.mpr ⟨e, f⟩, ?_⟩
            rw [hx0, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_left (abs_le.mpr ⟨c, d⟩)]
          · rcases hN with ⟨a, b, c, d, e, f⟩
            have hx1 : x 1 = 1 / 8 := le_antisymm d c
            refine ⟨abs_le.mpr ⟨a, b⟩, by rw [hx1]; norm_num, abs_le.mpr ⟨e, f⟩, ?_⟩
            rw [hx1, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right (abs_le.mpr ⟨a, b⟩)]
          · rcases hW with ⟨a, b, c, d, e, f⟩
            have hx0 : x 0 = -(1 / 8 : ℝ) := le_antisymm b a
            refine ⟨by rw [hx0]; norm_num, abs_le.mpr ⟨c, d⟩, abs_le.mpr ⟨e, f⟩, ?_⟩
            rw [hx0, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_left (abs_le.mpr ⟨c, d⟩)]
          · rcases hS with ⟨a, b, c, d, e, f⟩
            have hx1 : x 1 = -(1 / 8 : ℝ) := le_antisymm d c
            refine ⟨abs_le.mpr ⟨a, b⟩, by rw [hx1]; norm_num, abs_le.mpr ⟨e, f⟩, ?_⟩
            rw [hx1, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right (abs_le.mpr ⟨a, b⟩)]
        refine ⟨fun i => ?_, hAll.2.2.2⟩
        fin_cases i
        · exact le_trans hAll.1 (by norm_num)
        · exact le_trans hAll.2.1 (by norm_num)
        · exact hAll.2.2.1
    unfold wtCutTmerModel; rw [hEq]
    exact hENWS.image torus3Proj hCont_proj.continuousOn

  have hPreconn_M2 : IsPreconnected M₂_ext.carrier := by
    have hPre_TmerImg : IsPreconnected (ι₂_ext '' T_mer) := by
      rw [← hImg_Tmer_inv]
      exact hPreconn_TmerModel.image g₂_skel_inv (hCont_g2inv.mono hTmer_sub_P12)
    have hNonempty_TmerImg : (ι₂_ext '' T_mer).Nonempty := by
      rw [← hImg_Tmer_inv]
      refine ⟨g₂_skel_inv (torus3Proj (BraidClosure.mkR3 (1 / 8) 0 0)),
        torus3Proj (BraidClosure.mkR3 (1 / 8) 0 0), ?_, rfl⟩
      refine ⟨BraidClosure.mkR3 (1 / 8) 0 0, ⟨fun i => ?_, ?_⟩, rfl⟩
      · fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
      · simp [BraidClosure.mkR3]
    obtain ⟨z₀, hz₀_Tmer⟩ := hNonempty_TmerImg
    have hPre_KImg : IsPreconnected (ι_K' '' K'.carrier) :=
      hPreK'.image ι_K' ι_K'.continuous_of_finiteDimensional.continuousOn
    have hElim : ∀ {C D : Set (Fin W₁₁.n → ℝ)},
        IsClosed C → IsClosed D → C ∩ D = ∅ → Img₂ = C ∪ D → ι₂_ext '' T_mer ⊆ C → D = ∅ := by
      intro C D hClC hClD hCD_empty hImgCD hTmerC
      have hCovK : ι_K' '' K'.carrier ⊆ (C ∪ N_A2) ∪ D := by
        rw [hK_eq_M2_NA2, hImgCD]
        intro z hz; rcases hz with (hC | hD) | hN
        · exact Or.inl (Or.inl hC)
        · exact Or.inr hD
        · exact Or.inl (Or.inr hN)
      have hDisjK : (C ∪ N_A2) ∩ D = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hCN, hD⟩
        rcases hCN with hC | hN
        · have hmem : z ∈ C ∩ D := ⟨hC, hD⟩; rwa [hCD_empty] at hmem
        · have hzX2 : z ∈ X₂ := hNA2_sub_X2 hN
          have hzImg2 : z ∈ Img₂ := by rw [hImgCD]; exact Or.inr hD
          have hzTmer : z ∈ ι₂_ext '' T_mer := by rw [← hX2_inter_M2]; exact ⟨hzX2, hzImg2⟩
          have hmem : z ∈ C ∩ D := ⟨hTmerC hzTmer, hD⟩; rwa [hCD_empty] at hmem
      have hSplitK := (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_KImg)
        (C ∪ N_A2) D (hClC.union hCl_NA2) hClD hCovK (by rw [hDisjK, Set.inter_empty])
      rcases hSplitK with hSubCN | hSubD
      · ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hzD
        have hzK : z ∈ ι_K' '' K'.carrier := by
          rw [hK_eq_M2_NA2, hImgCD]; exact Or.inl (Or.inr hzD)
        have hmem : z ∈ (C ∪ N_A2) ∩ D := ⟨hSubCN hzK, hzD⟩
        rwa [hDisjK] at hmem
      · exfalso
        have hz₀_K : z₀ ∈ ι_K' '' K'.carrier := by
          rw [hK_eq_M2_NA2]; exact Or.inl (hTmer_sub_Img2 hz₀_Tmer)
        have hmem : z₀ ∈ C ∩ D := ⟨hTmerC hz₀_Tmer, hSubD hz₀_K⟩
        rwa [hCD_empty] at hmem
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U V hClU hClV hSubUV hDisjUV
    let A' : Set (Fin W₁₁.n → ℝ) := ι₂_ext '' (M₂_ext.carrier ∩ U)
    let B' : Set (Fin W₁₁.n → ℝ) := ι₂_ext '' (M₂_ext.carrier ∩ V)
    have hComp_M2 : IsCompact M₂_ext.carrier := hCompactMan M₂_ext
    have hClA' : IsClosed A' :=
      ((IsCompact.of_isClosed_subset hComp_M2 (hComp_M2.isClosed.inter hClU)
        Set.inter_subset_left).image ι₂_ext.continuous_of_finiteDimensional).isClosed
    have hClB' : IsClosed B' :=
      ((IsCompact.of_isClosed_subset hComp_M2 (hComp_M2.isClosed.inter hClV)
        Set.inter_subset_left).image ι₂_ext.continuous_of_finiteDimensional).isClosed
    have hImg2_AB : Img₂ = A' ∪ B' := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hSubUV hw with hU | hV
        · exact Or.inl ⟨w, ⟨hw, hU⟩, rfl⟩
        · exact Or.inr ⟨w, ⟨hw, hV⟩, rfl⟩
      · rintro (⟨w, ⟨hw, _⟩, rfl⟩ | ⟨w, ⟨hw, _⟩, rfl⟩) <;> exact ⟨w, hw, rfl⟩
    have hAB_empty : A' ∩ B' = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨u, ⟨huM, huU⟩, rfl⟩, ⟨v, ⟨hvM, hvV⟩, hv_eq⟩⟩
      have huv : u = v := hInj_ι2 huM hvM hv_eq.symm
      subst huv
      have hmem : u ∈ M₂_ext.carrier ∩ (U ∩ V) := ⟨huM, huU, hvV⟩
      rwa [hDisjUV] at hmem
    have hTmer_AB : ι₂_ext '' T_mer ⊆ A' ∪ B' := hImg2_AB ▸ hTmer_sub_Img2
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_TmerImg) A' B' hClA' hClB'
        hTmer_AB (by rw [hAB_empty, Set.inter_empty]) with hInA | hInB
    · have hB_empty : B' = ∅ := hElim hClA' hClB' hAB_empty hImg2_AB hInA
      left; intro w hw
      rcases hSubUV hw with hU | hV
      · exact hU
      · exfalso
        have hmem : ι₂_ext w ∈ B' := ⟨w, ⟨hw, hV⟩, rfl⟩
        rwa [hB_empty] at hmem
    · have hA_empty : A' = ∅ :=
        hElim hClB' hClA' (by rw [Set.inter_comm, hAB_empty]) (by rw [Set.union_comm, ← hImg2_AB]) hInB
      right; intro w hw
      rcases hSubUV hw with hU | hV
      · exfalso
        have hmem : ι₂_ext w ∈ A' := ⟨w, ⟨hw, hU⟩, rfl⟩
        rwa [hA_empty] at hmem
      · exact hV

  
  have hHomotopyTransNull : ∀ {α : Type} [TopologicalSpace α] (S : Set α)
      (γ₀ γ₁ : ℝ → α) (H₁ : ℝ × ℝ → α),
      ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (s, t) ∈ S) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H₁ (s, 0) = H₁ (s, 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (0, t) = γ₀ t ∧ H₁ (1, t) = γ₁ t) →
      IsZHNullhomotopicLoopIn S γ₁ →
      IsZHNullhomotopicLoopIn S γ₀ := by
    intro α _ S γ₀ γ₁ H₁ hCont₁ hMaps₁ hPer₁ hEnds₁ ⟨H₂, p₀, hp₀, hCont₂, hMaps₂, hPer₂, hEnds₂⟩
    let H_cat : ℝ × ℝ → α := fun p =>
      if p.1 ≤ 1 / 2 then H₁ (2 * p.1, p.2) else H₂ (2 * p.1 - 1, p.2)
    let D_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let D_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hCl_lo : IsClosed D_lo := isClosed_Icc.prod isClosed_Icc
    have hCl_hi : IsClosed D_hi := isClosed_Icc.prod isClosed_Icc
    have hDom_eq : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = D_lo ∪ D_hi := by
      ext p; simp only [D_lo, D_hi, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        by_cases hs : p.1 ≤ 1 / 2
        · exact Or.inl ⟨⟨hs0, hs⟩, ht⟩
        · exact Or.inr ⟨⟨le_of_not_ge hs, hs1⟩, ht⟩
      · rintro (⟨⟨hs0, hs⟩, ht⟩ | ⟨⟨hs, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
    have hCont_cat : ContinuousOn H_cat (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hC_lo : ContinuousOn H_cat D_lo := by
        have hC_lo_base : ContinuousOn (fun p : ℝ × ℝ => H₁ (2 * p.1, p.2)) D_lo :=
          hCont₁.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
            (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
        exact hC_lo_base.congr (fun p hp => by dsimp only [H_cat]; simp only [hp.1.2, ↓reduceIte])
      have hC_hi : ContinuousOn H_cat D_hi := by
        have hC_hi_base : ContinuousOn (fun p : ℝ × ℝ => H₂ (2 * p.1 - 1, p.2)) D_hi :=
          hCont₂.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
            continuous_snd).continuousOn
            (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
        refine hC_hi_base.congr (fun p hp => ?_)
        dsimp only [H_cat]
        by_cases hle : p.1 ≤ 1 / 2
        · have heq : p.1 = 1 / 2 := le_antisymm hle hp.1.1
          simp only [hle, ↓reduceIte]
          rw [heq, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num]
          rw [(hEnds₁ p.2 hp.2).2, (hEnds₂ p.2 hp.2).1]
        · simp only [hle, ↓reduceIte]
      rw [hDom_eq]
      exact ContinuousOn.union_of_isClosed hC_lo hC_hi hCl_lo hCl_hi
    refine ⟨H_cat, p₀, hp₀, hCont_cat, ?_, ?_, ?_⟩
    · intro s ⟨hs0, hs1⟩ t ht
      dsimp [H_cat]
      by_cases hs : s ≤ 1 / 2
      · simp only [hs, ↓reduceIte]; exact hMaps₁ (2 * s) ⟨by linarith, by linarith⟩ t ht
      · simp only [hs, ↓reduceIte]; exact hMaps₂ (2 * s - 1) ⟨by linarith, by linarith⟩ t ht
    · intro s ⟨hs0, hs1⟩
      dsimp [H_cat]
      by_cases hs : s ≤ 1 / 2
      · simp only [hs, ↓reduceIte]; exact hPer₁ (2 * s) ⟨by linarith, by linarith⟩
      · simp only [hs, ↓reduceIte]; exact hPer₂ (2 * s - 1) ⟨by linarith, by linarith⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp [H_cat]; norm_num; exact (hEnds₁ t ht).1
      · dsimp [H_cat]; norm_num; exact (hEnds₂ t ht).2

  have hNullLoopZeroShift : ∀ (γ_c : ℝ → AddCircle (1 : ℝ)) (f_til : ℝ → ℝ),
      ContinuousOn f_til (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (QuotientAddGroup.mk (f_til t) : AddCircle (1 : ℝ)) = γ_c t) →
      IsZHNullhomotopicLoopIn Set.univ γ_c →
      f_til 1 = f_til 0 := by
    intro γ_c f_til hCont_f hf_mk ⟨H, p₀, _, hCont_H, _, hPer_H, hEnds_H⟩
    let H_u : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun p => H (p.1.1, p.2.1),
       hCont_H.comp_continuous
         ((continuous_subtype_val.comp continuous_fst).prodMk
           (continuous_subtype_val.comp continuous_snd))
         (fun p => ⟨p.1.2, p.2.2⟩)⟩
    let f₀_u : C(↑unitInterval, ℝ) :=
      ⟨fun t => f_til t.1, hCont_f.comp_continuous continuous_subtype_val (fun t => t.2)⟩
    have hH0 : ∀ t : ↑unitInterval, H_u (0, t) = QuotientAddGroup.mk (f₀_u t) := by
      intro t
      change H (0, t.1) = QuotientAddGroup.mk (f_til t.1)
      rw [(hEnds_H t.1 t.2).1, hf_mk t.1 t.2]
    let H_til := hc1.liftHomotopy H_u f₀_u hH0
    have hLifts : ∀ p : ↑unitInterval × ↑unitInterval,
        (QuotientAddGroup.mk (H_til p) : AddCircle (1 : ℝ)) = H_u p :=
      fun p => congrFun (hc1.liftHomotopy_lifts H_u f₀_u hH0) p
    have hTop_const : (fun t : ↑unitInterval => H_til (1, t)) = (fun _ => H_til (1, 0)) := by
      refine hc1.eq_of_comp_eq (H_til.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const ?_ 0 rfl
      ext t
      change QuotientAddGroup.mk (H_til (1, t)) = QuotientAddGroup.mk (H_til (1, 0))
      rw [hLifts (1, t), hLifts (1, 0)]
      change H (1, t.1) = H (1, 0)
      rw [(hEnds_H t.1 t.2).2, (hEnds_H 0 ⟨le_rfl, zero_le_one⟩).2]
    have hTop_diff : H_til (1, 1) - H_til (1, 0) = 0 := by
      rw [congrFun hTop_const 1, sub_self]
    have hSide_zero : (fun s : ↑unitInterval => H_til (s, 1) - H_til (s, 0)) = (fun _ => 0) := by
      refine hc1.eq_of_comp_eq
        ((H_til.continuous.comp (continuous_id.prodMk continuous_const)).sub
          (H_til.continuous.comp (continuous_id.prodMk continuous_const)))
        continuous_const ?_ 1 hTop_diff
      ext s
      change QuotientAddGroup.mk (H_til (s, 1) - H_til (s, 0)) = QuotientAddGroup.mk (0 : ℝ)
      rw [QuotientAddGroup.mk_sub, hLifts (s, 1), hLifts (s, 0), QuotientAddGroup.mk_zero]
      change H (s.1, 1) - H (s.1, 0) = 0
      rw [hPer_H s.1 s.2, sub_self]
    have hBot_diff : H_til (0, 1) - H_til (0, 0) = 0 := congrFun hSide_zero 0
    have h00 : H_til (0, 0) = f_til 0 := hc1.liftHomotopy_zero H_u f₀_u hH0 0
    have h01 : H_til (0, 1) = f_til 1 := hc1.liftHomotopy_zero H_u f₀_u hH0 1
    linarith

  let tent0 : ℝ → ℝ := fun t =>
    if t ≤ -(1 / 8 : ℝ) then -(1 / 6 : ℝ) - (1 / 3 : ℝ) * t
    else if t ≤ (1 / 8 : ℝ) then t
    else (1 / 6 : ℝ) - (1 / 3 : ℝ) * t
  have hCont_tent0 : Continuous tent0 := by
    refine Continuous.if_le (continuous_const.sub (continuous_const.mul continuous_id))
      (Continuous.if_le continuous_id (continuous_const.sub (continuous_const.mul continuous_id))
        continuous_id continuous_const (fun t ht => by rw [ht]; ring))
      continuous_id continuous_const (fun t ht => ?_)
    have hle : t ≤ (1 / 8 : ℝ) := by linarith
    simp only [hle, ↓reduceIte]; rw [ht]; ring
  have hTent0_end : tent0 (-1 / 2) = tent0 (-1 / 2 + 1) := by dsimp [tent0]; norm_num
  let π₀ : AddCircle (1 : ℝ) → ℝ := AddCircle.liftIco (1 : ℝ) (-1 / 2) tent0
  have hCont_π₀ : Continuous π₀ := AddCircle.liftIco_continuous hTent0_end hCont_tent0.continuousOn
  have hπ₀_Icc : ∀ u ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8), π₀ (QuotientAddGroup.mk u) = u := by
    intro u ⟨hu1, hu2⟩
    have hu_mem : u ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by linarith, by linarith⟩
    change AddCircle.liftIco (1 : ℝ) (-1 / 2) tent0 ↑u = u
    rw [AddCircle.liftIco_coe_apply hu_mem]; dsimp [tent0]
    by_cases h1 : u ≤ -(1 / 8 : ℝ)
    · have heq : u = -(1 / 8 : ℝ) := le_antisymm h1 hu1; rw [heq]; norm_num
    · simp only [h1, hu2, ↓reduceIte]

  let tent1 : ℝ → ℝ := fun t =>
    if t ≤ (1 / 8 : ℝ) then (1 / 2 : ℝ) - 3 * t
    else if t ≤ (7 / 8 : ℝ) then t
    else (7 / 2 : ℝ) - 3 * t
  have hCont_tent1 : Continuous tent1 := by
    refine Continuous.if_le (continuous_const.sub (continuous_const.mul continuous_id))
      (Continuous.if_le continuous_id (continuous_const.sub (continuous_const.mul continuous_id))
        continuous_id continuous_const (fun t ht => by rw [ht]; ring))
      continuous_id continuous_const (fun t ht => ?_)
    have hle : t ≤ (7 / 8 : ℝ) := by linarith
    simp only [hle, ↓reduceIte]; rw [ht]; ring
  have hTent1_end : tent1 0 = tent1 (0 + 1) := by dsimp [tent1]; norm_num
  let π₁ : AddCircle (1 : ℝ) → ℝ := AddCircle.liftIco (1 : ℝ) 0 tent1
  have hCont_π₁ : Continuous π₁ := AddCircle.liftIco_continuous hTent1_end hCont_tent1.continuousOn
  have hπ₁_Icc : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), π₁ (QuotientAddGroup.mk u) = u := by
    intro u ⟨hu1, hu2⟩
    have hu_mem : u ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨by linarith, by linarith⟩
    change AddCircle.liftIco (1 : ℝ) 0 tent1 ↑u = u
    rw [AddCircle.liftIco_coe_apply hu_mem]; dsimp [tent1]
    by_cases h1 : u ≤ (1 / 8 : ℝ)
    · have heq : u = (1 / 8 : ℝ) := le_antisymm h1 hu1; rw [heq]; norm_num
    · simp only [h1, hu2, ↓reduceIte]

  have hPA2_coords : ∀ q ∈ P_A2,
      π₀ q.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧
      π₁ q.2.1 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) ∧
      (QuotientAddGroup.mk (π₀ q.1) : AddCircle (1 : ℝ)) = q.1 ∧
      (QuotientAddGroup.mk (π₁ q.2.1) : AddCircle (1 : ℝ)) = q.2.1 := by
    rintro _ ⟨x, ⟨hc, hx0, hx1⟩, rfl⟩
    unfold torus3Proj
    have hx0_mem : x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := abs_le.mp hx0
    have hp0 : π₀ (QuotientAddGroup.mk (x 0)) = x 0 := hπ₀_Icc (x 0) hx0_mem
    let u₁ : ℝ := if 0 ≤ x 1 then x 1 else x 1 + 1
    have hu₁_mem : u₁ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
      rcases abs_le.mp (hc 1) with ⟨hc1a, hc1b⟩
      dsimp [u₁]
      by_cases hnn : 0 ≤ x 1
      · simp only [hnn, ↓reduceIte]
        exact ⟨by rwa [abs_of_nonneg hnn] at hx1, by linarith⟩
      · simp only [hnn, ↓reduceIte]
        have hneg : x 1 < 0 := lt_of_not_ge hnn
        have hx1' : 1 / 8 ≤ -x 1 := by rwa [abs_of_neg hneg] at hx1
        exact ⟨by linarith, by linarith⟩
    have hu₁_mk : (QuotientAddGroup.mk u₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x 1) := by
      dsimp [u₁]; split_ifs
      · rfl
      · rw [hAddCircleDiff]; exact ⟨1, by norm_num⟩
    have hp1 : π₁ (QuotientAddGroup.mk (x 1)) = u₁ := by
      rw [← hu₁_mk]; exact hπ₁_Icc u₁ hu₁_mem
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp; rwa [hp0]
    · dsimp; rwa [hp1]
    · dsimp; rw [hp0]
    · dsimp; rw [hp1, hu₁_mk]

  have hWrapSA2 : ∀ u : R3,
      u 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) →
      u 1 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
      torus3Proj u ∈ P_A2 := by
    intro u ⟨hu0a, hu0b⟩ ⟨hu1a, hu1b⟩
    let x₁ : ℝ := if u 1 ≤ 1 / 2 then u 1 else u 1 - 1
    let m₂ : ℤ := Int.floor (u 2 + 1 / 2)
    let x₂ : ℝ := u 2 - (m₂ : ℝ)
    let x' : R3 := BraidClosure.mkR3 (u 0) x₁ x₂
    have hx₁_bounds : |x₁| ≤ 1 / 2 ∧ 1 / 8 ≤ |x₁| ∧
        (QuotientAddGroup.mk x₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (u 1) := by
      dsimp only [x₁]
      by_cases hle : u 1 ≤ 1 / 2
      · simp only [hle, ↓reduceIte]
        exact ⟨abs_le.mpr ⟨by linarith, hle⟩, le_trans hu1a (le_abs_self _), trivial⟩
      · simp only [hle, ↓reduceIte]
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
          le_trans (by linarith : (1 / 8 : ℝ) ≤ -(u 1 - 1)) (neg_le_abs _), ?_⟩
        rw [hAddCircleDiff]; exact ⟨-1, by norm_num⟩
    have hx₂_abs : |x₂| ≤ 1 / 2 := abs_le.mpr
      ⟨by dsimp [x₂, m₂]; linarith [Int.floor_le (u 2 + 1 / 2)],
       by dsimp [x₂, m₂]; linarith [Int.lt_floor_add_one (u 2 + 1 / 2)]⟩
    have hx₂_mk : (QuotientAddGroup.mk x₂ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (u 2) := by
      rw [hAddCircleDiff]; exact ⟨-m₂, by dsimp [x₂]; push_cast; ring⟩
    refine ⟨x', ⟨fun i => ?_, ?_, ?_⟩, ?_⟩
    · fin_cases i
      · simp only [x', Fin.zero_eta, hMkR3_0]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [x', Fin.mk_one, hMkR3_1]; exact hx₁_bounds.1
      · simp only [x', Fin.reduceFinMk, hMkR3_2]; exact hx₂_abs
    · simp only [x', hMkR3_0]; exact abs_le.mpr ⟨hu0a, hu0b⟩
    · simp only [x', hMkR3_1]; exact hx₁_bounds.2.1
    · unfold torus3Proj
      simp only [x', hMkR3_0, hMkR3_1, hMkR3_2, hx₁_bounds.2.2, hx₂_mk]

  let Ψ : (Fin W₁₁.n → ℝ) → AddCircle (1 : ℝ) := ψ' ∘ j_K'_inv
  let Y₂ : (Fin W₁₁.n → ℝ) → AddCircle (1 : ℝ) := y₂' ∘ j_K'_inv
  have hCont_Y2 : ContinuousOn Y₂ M_set := hCont_y2'.comp hCont_jKinv hMaps_jKinv

  have hEval_Y2_m : ∀ x ∈ closedCube3 (1 / 2), x 0 = -(1 / 8 : ℝ) →
      Y₂ (g₂_skel_inv (torus3Proj x)) = QuotientAddGroup.mk (s₂ * x 2) := by
    intro x hc hx0
    obtain ⟨w, hw_m, hzw, _, hy2w⟩ := hEval_m x hc hx0
    dsimp [Y₂]; rw [← hzw, hjK_left w (hTKm_carr hw_m), hy2w]

  have hEval_Y2_p : ∀ x ∈ closedCube3 (1 / 2), x 0 = (1 / 8 : ℝ) →
      Y₂ (g₂_skel_inv (torus3Proj x)) = QuotientAddGroup.mk (s₂ * x 2) := by
    intro x hc hx0
    obtain ⟨w, hw_p, hzw, _, hy2w⟩ := hEval_p x hc hx0
    dsimp [Y₂]; rw [← hzw, hjK_left w (hTKp_carr hw_p), hy2w]

  
  have hNA2_incomp : ∀ γ : ℝ → (Fin W₁₁.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) N_A2 →
      IsZHNullhomotopicLoopIn M_set γ →
      IsZHNullhomotopicLoopIn N_A2 γ := by
    intro γ hCont_γ hLoop_γ hMaps_γ hNull_M
    let γ_cl : ℝ → (Fin W₁₁.n → ℝ) := fun t => γ (clampI t).1
    have hCont_γcl : Continuous γ_cl :=
      hCont_γ.comp_continuous (continuous_subtype_val.comp hCont_clampI) (fun t => (clampI t).2)
    have hMaps_γcl : ∀ t : ℝ, γ_cl t ∈ N_A2 := fun t => hMaps_γ (clampI t).2
    let q_cl : ℝ → Torus3 := fun t => g₂_skel (γ_cl t)
    have hCont_qcl : Continuous q_cl :=
      hCont_g2.comp_continuous hCont_γcl (fun t => hNA2_sub_X2 (hMaps_γcl t))
    have hq_cl_PA2 : ∀ t : ℝ, q_cl t ∈ P_A2 ∧ g₂_skel_inv (q_cl t) = γ_cl t := by
      intro t
      obtain ⟨q, hq, hq_eq⟩ := hMaps_γcl t
      refine ⟨?_, hg2_left (γ_cl t) (hNA2_sub_X2 (hMaps_γcl t))⟩
      dsimp [q_cl]; rw [← hq_eq, hg2_right q (hPA2_sub_P12 hq)]; exact hq
    obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (q_cl 0).2.2
    let γ_z : C(↑unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun t => (q_cl t.1).2.2, continuous_snd.comp (continuous_snd.comp (hCont_qcl.comp continuous_subtype_val))⟩
    let c₂ := hc1.liftPath γ_z e₀ he₀.symm
    let x2_til : ℝ → ℝ := fun t => c₂ (clampI t)
    have hCont_x2_til : Continuous x2_til := c₂.continuous.comp hCont_clampI
    have hq_cl_idem : ∀ t : ℝ, q_cl (clampI t).1 = q_cl t := by
      intro t; dsimp [q_cl, γ_cl]; rw [hClamp_val (clampI t).1 (clampI t).2]
    have hx2_lifts : ∀ t : ℝ, (QuotientAddGroup.mk (x2_til t) : AddCircle (1 : ℝ)) = (q_cl t).2.2 := by
      intro t
      have h1 : (QuotientAddGroup.mk (x2_til t) : AddCircle (1 : ℝ)) = (q_cl (clampI t).1).2.2 :=
        congrFun (hc1.liftPath_lifts γ_z e₀ he₀.symm) (clampI t)
      rw [h1, hq_cl_idem t]
    have hq_ends : q_cl 0 = q_cl 1 := by
      dsimp [q_cl, γ_cl]
      rw [hClamp_val 0 ⟨le_rfl, zero_le_one⟩, hClamp_val 1 ⟨zero_le_one, le_rfl⟩, hLoop_γ]
    have hx2_diff_mk : (QuotientAddGroup.mk (x2_til 1) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x2_til 0) := by
      rw [hx2_lifts 1, hx2_lifts 0, hq_ends]
    obtain ⟨k, hk⟩ := (hAddCircleDiff (x2_til 1) (x2_til 0)).mp hx2_diff_mk
    have hx2_1_eq : x2_til 1 = x2_til 0 + (k : ℝ) := by linarith
    let H_push_til : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3
        ((1 - p.1) * π₀ (q_cl p.2).1 + p.1 * (-(1 / 8 : ℝ)))
        ((1 - p.1) * π₁ (q_cl p.2).2.1 + p.1 * (1 / 2 : ℝ))
        ((1 - p.1) * x2_til p.2 + p.1 * ((1 - p.2) * x2_til 0 + p.2 * x2_til 1))
    have hCont_Hpush_til : Continuous H_push_til :=
      hCont_mkR3
        (((continuous_const.sub continuous_fst).mul (hCont_π₀.comp (continuous_fst.comp (hCont_qcl.comp continuous_snd)))).add
          (continuous_fst.mul continuous_const))
        (((continuous_const.sub continuous_fst).mul (hCont_π₁.comp (continuous_fst.comp (continuous_snd.comp (hCont_qcl.comp continuous_snd))))).add
          (continuous_fst.mul continuous_const))
        (((continuous_const.sub continuous_fst).mul (hCont_x2_til.comp continuous_snd)).add
          (continuous_fst.mul (((continuous_const.sub continuous_snd).mul continuous_const).add
            (continuous_snd.mul continuous_const))))
    have hH_in_PA2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ, torus3Proj (H_push_til (s, t)) ∈ P_A2 := by
      intro s ⟨hs0, hs1⟩ t
      obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, _, _⟩ := hPA2_coords (q_cl t) (hq_cl_PA2 t).1
      refine hWrapSA2 (H_push_til (s, t)) ?_ ?_
      · simp only [H_push_til, hMkR3_0]; exact ⟨by nlinarith, by nlinarith⟩
      · simp only [H_push_til, hMkR3_1]; exact ⟨by nlinarith, by nlinarith⟩
    let H_push : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun p => g₂_skel_inv (torus3Proj (H_push_til p))
    have hCont_Hpush : ContinuousOn H_push (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (hCont_g2inv.mono hPA2_sub_P12).comp (hCont_proj.comp hCont_Hpush_til).continuousOn
        (fun p hp => hH_in_PA2 p.1 hp.1 p.2)
    have hMaps_Hpush : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H_push (s, t) ∈ N_A2 :=
      fun s hs t _ => ⟨torus3Proj (H_push_til (s, t)), hH_in_PA2 s hs t, rfl⟩
    have hHpush_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, H_push (0, t) = γ t := by
      intro t ht
      obtain ⟨_, _, hm0, hm1⟩ := hPA2_coords (q_cl t) (hq_cl_PA2 t).1
      have hproj : torus3Proj (H_push_til (0, t)) = q_cl t := by
        unfold torus3Proj
        simp only [H_push_til, hMkR3_0, hMkR3_1, hMkR3_2, sub_zero, one_mul, zero_mul, add_zero]
        rw [hm0, hm1, hx2_lifts t]
      dsimp [H_push]; rw [hproj, (hq_cl_PA2 t).2]
      dsimp [γ_cl]; rw [hClamp_val t ht]
    have hHpush_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H_push (s, 0) = H_push (s, 1) := by
      intro s _
      have hproj : torus3Proj (H_push_til (s, 0)) = torus3Proj (H_push_til (s, 1)) := by
        unfold torus3Proj
        simp only [H_push_til, hMkR3_0, hMkR3_1, hMkR3_2, hq_ends]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [hAddCircleDiff]
        exact ⟨-k, by push_cast; linarith⟩
      dsimp [H_push]; rw [hproj]
    have hHpush_1_Y2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Y₂ (H_push (1, t)) = QuotientAddGroup.mk (s₂ * (x2_til 0 + t * (k : ℝ))) := by
      intro t _
      let z_val : ℝ := x2_til 0 + t * (k : ℝ)
      let m_z : ℤ := Int.floor (z_val + 1 / 2)
      let z_rep : ℝ := z_val - (m_z : ℝ)
      let x_rep : R3 := BraidClosure.mkR3 (-(1 / 8 : ℝ)) (1 / 2) z_rep
      have hc_rep : x_rep ∈ closedCube3 (1 / 2) := by
        intro i; fin_cases i
        · simp [x_rep, hMkR3_0] <;> norm_num
        · simp [x_rep, hMkR3_1] <;> norm_num
        · simp only [x_rep, Fin.reduceFinMk, hMkR3_2]
          exact abs_le.mpr
            ⟨by dsimp [z_rep, m_z]; linarith [Int.floor_le (z_val + 1 / 2)],
             by dsimp [z_rep, m_z]; linarith [Int.lt_floor_add_one (z_val + 1 / 2)]⟩
      have hproj_eq : torus3Proj (H_push_til (1, t)) = torus3Proj x_rep := by
        unfold torus3Proj
        simp only [H_push_til, x_rep, hMkR3_0, hMkR3_1, hMkR3_2, sub_self, zero_mul, one_mul, zero_add]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [hAddCircleDiff]
        exact ⟨m_z, by rw [hx2_1_eq]; dsimp [z_rep, z_val]; ring⟩
      dsimp [H_push]
      rw [hproj_eq, hEval_Y2_m x_rep hc_rep (hMkR3_0 _ _ _)]
      simp only [x_rep, hMkR3_2]
      rw [hAddCircleDiff]
      rcases hs2_pm with rfl | rfl
      · exact ⟨-m_z, by dsimp [z_rep, z_val]; push_cast; ring⟩
      · exact ⟨m_z, by dsimp [z_rep, z_val]; push_cast; ring⟩
    have hNull_Y2_γ : IsZHNullhomotopicLoopIn Set.univ (fun t => Y₂ (γ t)) := by
      obtain ⟨H_M, p_M, hp_M, hCont_HM, hMaps_HM, hPer_HM, hEnds_HM⟩ := hNull_M
      refine ⟨fun p => Y₂ (H_M p), Y₂ p_M, Set.mem_univ _,
        hCont_Y2.comp hCont_HM (fun p hp => hMaps_HM p.1 hp.1 p.2 hp.2),
        fun _ _ _ _ => Set.mem_univ _,
        fun s hs => congrArg Y₂ (hPer_HM s hs),
        fun t ht => ⟨congrArg Y₂ (hEnds_HM t ht).1, congrArg Y₂ (hEnds_HM t ht).2⟩⟩
    have hNull_Y2_bdry : IsZHNullhomotopicLoopIn Set.univ (fun t => Y₂ (H_push (1, t))) := by
      have hCont_rev : ContinuousOn (fun p : ℝ × ℝ => H_push (1 - p.1, p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        hCont_Hpush.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
      refine hHomotopyTransNull Set.univ (fun t => Y₂ (H_push (1, t))) (fun t => Y₂ (γ t))
        (fun p => Y₂ (H_push (1 - p.1, p.2))) ?_ (fun _ _ _ _ => Set.mem_univ _) ?_ ?_ hNull_Y2_γ
      · exact hCont_Y2.comp hCont_rev
          (fun p hp => hNA2_sub_M1 (hMaps_Hpush (1 - p.1) ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩ p.2 hp.2))
      · intro s ⟨hs0, hs1⟩; exact congrArg Y₂ (hHpush_per (1 - s) ⟨by linarith, by linarith⟩)
      · intro t ht
        refine ⟨by dsimp; rw [sub_zero], ?_⟩
        dsimp; rw [sub_self]; exact congrArg Y₂ (hHpush_0 t ht)
    have hf_shift := hNullLoopZeroShift (fun t => Y₂ (H_push (1, t)))
      (fun t => s₂ * (x2_til 0 + t * (k : ℝ)))
      (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
      (fun t ht => (hHpush_1_Y2 t ht).symm) hNull_Y2_bdry
    have hk_zero : (k : ℝ) = 0 := by rcases hs2_pm with rfl | rfl <;> linarith
    have hx2_ends : x2_til 0 = x2_til 1 := by linarith
    let α_til : ℝ → R3 := fun t => BraidClosure.mkR3 (π₀ (q_cl t).1) (π₁ (q_cl t).2.1) (x2_til t)
    have hCont_α_til : Continuous α_til :=
      hCont_mkR3 (hCont_π₀.comp (continuous_fst.comp hCont_qcl))
        (hCont_π₁.comp (continuous_fst.comp (continuous_snd.comp hCont_qcl))) hCont_x2_til
    have hα_ends : α_til 0 = α_til 1 := by dsimp [α_til]; rw [hq_ends, hx2_ends]
    let H_N : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun p =>
      g₂_skel_inv (torus3Proj ((1 - p.1) • α_til p.2 + p.1 • α_til 0))
    have hHN_in_PA2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
        torus3Proj ((1 - s) • α_til t + s • α_til 0) ∈ P_A2 := by
      intro s ⟨hs0, hs1⟩ t
      obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, _, _⟩ := hPA2_coords (q_cl t) (hq_cl_PA2 t).1
      obtain ⟨⟨g0a, g0b⟩, ⟨g1a, g1b⟩, _, _⟩ := hPA2_coords (q_cl 0) (hq_cl_PA2 0).1
      refine hWrapSA2 ((1 - s) • α_til t + s • α_til 0) ?_ ?_
      · simp only [α_til, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0]
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [α_til, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1]
        exact ⟨by nlinarith, by nlinarith⟩
    have hα_proj : ∀ t : ℝ, torus3Proj (α_til t) = q_cl t := by
      intro t
      obtain ⟨_, _, hm0, hm1⟩ := hPA2_coords (q_cl t) (hq_cl_PA2 t).1
      unfold torus3Proj; simp only [α_til, hMkR3_0, hMkR3_1, hMkR3_2]
      rw [hm0, hm1, hx2_lifts t]
    refine ⟨H_N, γ 0, hMaps_γ ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_, ?_⟩
    · exact (hCont_g2inv.mono hPA2_sub_P12).comp
        (hCont_proj.comp (((continuous_const.sub continuous_fst).smul (hCont_α_til.comp continuous_snd)).add
          (continuous_fst.smul continuous_const))).continuousOn
        (fun p hp => hHN_in_PA2 p.1 hp.1 p.2)
    · exact fun s hs t _ => ⟨_, hHN_in_PA2 s hs t, rfl⟩
    · intro s _; dsimp [H_N]; rw [hα_ends]
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp [H_N]; rw [sub_zero, one_smul, zero_smul, add_zero, hα_proj t, (hq_cl_PA2 t).2]
        dsimp [γ_cl]; rw [hClamp_val t ht]
      · dsimp [H_N]; rw [sub_self, zero_smul, one_smul, zero_add, hα_proj 0, (hq_cl_PA2 0).2]
        dsimp [γ_cl]; rw [hClamp_val 0 ⟨le_rfl, zero_le_one⟩]

  
  let sqLoop : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 1 / 4 then (1 / 8, -1 / 8 + t)
    else if t ≤ 1 / 2 then (3 / 8 - t, 1 / 8)
    else if t ≤ 3 / 4 then (-1 / 8, 5 / 8 - t)
    else (-7 / 8 + t, -1 / 8)
  have hCont_sqLoop : Continuous sqLoop := by
    refine Continuous.if_le
      (continuous_const.prodMk (continuous_const.add continuous_id))
      (Continuous.if_le
        ((continuous_const.sub continuous_id).prodMk continuous_const)
        (Continuous.if_le
          (continuous_const.prodMk (continuous_const.sub continuous_id))
          ((continuous_const.add continuous_id).prodMk continuous_const)
          continuous_id continuous_const (fun t ht => by ext <;> dsimp <;> linarith))
        continuous_id continuous_const (fun t ht => by
          have hle : t ≤ (3 / 4 : ℝ) := by linarith
          simp only [hle, ↓reduceIte]; ext <;> dsimp <;> linarith))
      continuous_id continuous_const (fun t ht => by
        have hle : t ≤ (1 / 2 : ℝ) := by linarith
        simp only [hle, ↓reduceIte]; ext <;> dsimp <;> linarith)

  let merModelPt : ℝ → R3 := fun t => BraidClosure.mkR3 (sqLoop t).1 (sqLoop t).2 0
  have hCont_mPt : Continuous merModelPt :=
    hCont_mkR3 (continuous_fst.comp hCont_sqLoop) (continuous_snd.comp hCont_sqLoop) continuous_const
  have hmPt_ends : merModelPt 0 = merModelPt 1 := by
    ext i; fin_cases i <;> simp [merModelPt, sqLoop, BraidClosure.mkR3] <;> norm_num
  have hmPt_cube_max : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      merModelPt t ∈ closedCube3 (1 / 2) ∧ max (|(merModelPt t) 0|) (|(merModelPt t) 1|) = 1 / 8 := by
    intro t ⟨ht0, ht1⟩
    have hsq : |(sqLoop t).1| ≤ 1 / 8 ∧ |(sqLoop t).2| ≤ 1 / 8 ∧
        max (|(sqLoop t).1|) (|(sqLoop t).2|) = 1 / 8 := by
      dsimp only [sqLoop]
      by_cases h1 : t ≤ 1 / 4
      · simp only [h1, ↓reduceIte]
        have hb : |-1 / 8 + t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨by norm_num, hb, by rw [show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_left hb]⟩
      · by_cases h2 : t ≤ 1 / 2
        · simp only [h1, h2, ↓reduceIte]
          have hb : |3 / 8 - t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨hb, by norm_num, by rw [show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right hb]⟩
        · by_cases h3 : t ≤ 3 / 4
          · simp only [h1, h2, h3, ↓reduceIte]
            have hb : |5 / 8 - t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
            exact ⟨by norm_num, hb, by rw [show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_left hb]⟩
          · simp only [h1, h2, h3, ↓reduceIte]
            have hb : |-7 / 8 + t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
            exact ⟨hb, by norm_num, by rw [show |(-1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right hb]⟩
    refine ⟨fun i => ?_, by simpa [merModelPt, hMkR3_0, hMkR3_1] using hsq.2.2⟩
    fin_cases i
    · simp only [merModelPt, Fin.zero_eta, hMkR3_0]; exact le_trans hsq.1 (by norm_num)
    · simp only [merModelPt, Fin.mk_one, hMkR3_1]; exact le_trans hsq.2.1 (by norm_num)
    · simp [merModelPt, hMkR3_2]

  have hmPt_Tmer : ∀ t ∈ Set.Icc (0 : ℝ) 1, torus3Proj (merModelPt t) ∈ wtCutTmerModel :=
    fun t ht => ⟨merModelPt t, hmPt_cube_max t ht, rfl⟩

  let perimCircle : ℝ × ℝ → AddCircle (1 : ℝ) := fun p =>
    if p.1 = (1 / 8 : ℝ) then QuotientAddGroup.mk (1 / 8 + p.2)
    else if p.2 = (1 / 8 : ℝ) then QuotientAddGroup.mk (3 / 8 - p.1)
    else if p.1 = -(1 / 8 : ℝ) then QuotientAddGroup.mk (5 / 8 - p.2)
    else QuotientAddGroup.mk (7 / 8 + p.1)

  let S_sq : Set (ℝ × ℝ) := {p | max (|p.1|) (|p.2|) = 1 / 8}
  have hCont_perim : ContinuousOn perimCircle S_sq := by
    let E_seg : Set (ℝ × ℝ) := {p | p.1 = 1 / 8 ∧ |p.2| ≤ 1 / 8}
    let N_seg : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 8 ∧ p.2 = 1 / 8}
    let W_seg : Set (ℝ × ℝ) := {p | p.1 = -(1 / 8 : ℝ) ∧ |p.2| ≤ 1 / 8}
    let S_seg : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 8 ∧ p.2 = -(1 / 8 : ℝ)}
    have hCl_E : IsClosed E_seg :=
      (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_snd.abs continuous_const)
    have hCl_N : IsClosed N_seg :=
      (isClosed_le continuous_fst.abs continuous_const).inter (isClosed_eq continuous_snd continuous_const)
    have hCl_W : IsClosed W_seg :=
      (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_snd.abs continuous_const)
    have hCl_S : IsClosed S_seg :=
      (isClosed_le continuous_fst.abs continuous_const).inter (isClosed_eq continuous_snd continuous_const)
    have hSsq_eq : S_sq = ((E_seg ∪ N_seg) ∪ W_seg) ∪ S_seg := by
      ext p; simp only [S_sq, E_seg, N_seg, W_seg, S_seg, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hmax
        have h1 : |p.1| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hmax)
        have h2 : |p.2| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hmax)
        rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
        · have hp1 : |p.1| = 1 / 8 := hm1 ▸ hmax
          rcases le_or_gt 0 p.1 with hnn | hneg
          · left; left; left; exact ⟨by rwa [abs_of_nonneg hnn] at hp1, h2⟩
          · left; right; exact ⟨by rw [abs_of_neg hneg] at hp1; linarith, h2⟩
        · have hp2 : |p.2| = 1 / 8 := hm2 ▸ hmax
          rcases le_or_gt 0 p.2 with hnn | hneg
          · left; left; right; exact ⟨h1, by rwa [abs_of_nonneg hnn] at hp2⟩
          · right; exact ⟨h1, by rw [abs_of_neg hneg] at hp2; linarith⟩
      · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · rw [h1, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_left h2]
        · rw [h2, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right h1]
        · rw [h1, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_left h2]
        · rw [h2, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right h1]
    have hCE : ContinuousOn perimCircle E_seg := by
      have hc : Continuous (fun p : ℝ × ℝ => (QuotientAddGroup.mk (1 / 8 + p.2) : AddCircle (1 : ℝ))) :=
        hCont_mk.comp (continuous_const.add continuous_snd)
      exact hc.continuousOn.congr (fun p hp => by dsimp only [perimCircle]; simp only [hp.1, ↓reduceIte])
    have hCN : ContinuousOn perimCircle N_seg := by
      have hc : Continuous (fun p : ℝ × ℝ => (QuotientAddGroup.mk (3 / 8 - p.1) : AddCircle (1 : ℝ))) :=
        hCont_mk.comp (continuous_const.sub continuous_fst)
      exact hc.continuousOn.congr (fun p hp => by
        dsimp only [perimCircle]
        by_cases h1 : p.1 = (1 / 8 : ℝ)
        · simp only [h1, ↓reduceIte]; rw [hp.2]
          exact congrArg QuotientAddGroup.mk (by norm_num)
        · simp only [h1, hp.2, ↓reduceIte])
    have hCW : ContinuousOn perimCircle W_seg := by
      have hc : Continuous (fun p : ℝ × ℝ => (QuotientAddGroup.mk (5 / 8 - p.2) : AddCircle (1 : ℝ))) :=
        hCont_mk.comp (continuous_const.sub continuous_snd)
      exact hc.continuousOn.congr (fun p hp => by
        dsimp only [perimCircle]
        have hne1 : p.1 ≠ (1 / 8 : ℝ) := by linarith [hp.1]
        simp only [hne1, ↓reduceIte]
        by_cases h2 : p.2 = (1 / 8 : ℝ)
        · simp only [h2, ↓reduceIte]; rw [hp.1]
          exact congrArg QuotientAddGroup.mk (by norm_num)
        · simp only [h2, hp.1, ↓reduceIte])
    have hCS : ContinuousOn perimCircle S_seg := by
      have hc : Continuous (fun p : ℝ × ℝ => (QuotientAddGroup.mk (7 / 8 + p.1) : AddCircle (1 : ℝ))) :=
        hCont_mk.comp (continuous_const.add continuous_fst)
      exact hc.continuousOn.congr (fun p hp => by
        dsimp only [perimCircle]
        have hne2 : p.2 ≠ (1 / 8 : ℝ) := by linarith [hp.2]
        by_cases h1 : p.1 = (1 / 8 : ℝ)
        · simp only [h1, ↓reduceIte]; rw [hp.2, hAddCircleDiff]
          exact ⟨-1, by norm_num⟩
        · simp only [h1, hne2, ↓reduceIte]
          by_cases h1m : p.1 = -(1 / 8 : ℝ)
          · simp only [h1m, ↓reduceIte]; rw [hp.2]
            exact congrArg QuotientAddGroup.mk (by norm_num)
          · simp only [h1m, ↓reduceIte])
    rw [hSsq_eq]
    exact ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed
        (ContinuousOn.union_of_isClosed hCE hCN hCl_E hCl_N) hCW (hCl_E.union hCl_N) hCl_W)
      hCS ((hCl_E.union hCl_N).union hCl_W) hCl_S

  have hPerim_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      perimCircle (sqLoop t) = QuotientAddGroup.mk t := by
    intro t ⟨ht0, ht1⟩
    dsimp only [sqLoop, perimCircle]
    by_cases h1 : t ≤ 1 / 4
    · simp only [h1, ↓reduceIte]; congr 1; ring
    · by_cases h2 : t ≤ 1 / 2
      · have hne : (3 / 8 - t : ℝ) ≠ 1 / 8 := by linarith
        simp only [h1, h2, hne, ↓reduceIte]; congr 1; ring
      · by_cases h3 : t ≤ 3 / 4
        · have hne2 : (5 / 8 - t : ℝ) ≠ 1 / 8 := by linarith
          simp only [h1, h2, h3, hne2, ↓reduceIte]; norm_num
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases ht_one : (-7 / 8 + t : ℝ) = 1 / 8
          · simp only [ht_one, ↓reduceIte]
            rw [hAddCircleDiff]; exact ⟨-1, by linarith⟩
          · have hnem : (-7 / 8 + t : ℝ) ≠ -(1 / 8 : ℝ) := by linarith
            simp only [ht_one, hnem, ↓reduceIte]; norm_num

  let Θ_wind : Torus3 → AddCircle (1 : ℝ) := fun q => perimCircle (π₀ q.1, π₀ q.2.1)
  have hTmer_to_Ssq : ∀ q ∈ wtCutTmerModel, (π₀ q.1, π₀ q.2.1) ∈ S_sq := by
    rintro _ ⟨x, ⟨_, hmax⟩, rfl⟩
    have h0 : x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) :=
      abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hmax))
    have h1 : x 1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) :=
      abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hmax))
    dsimp only [S_sq, torus3Proj, Set.mem_ofPred_eq]
    rw [hπ₀_Icc (x 0) h0, hπ₀_Icc (x 1) h1]; exact hmax
  have hCont_Θwind : ContinuousOn Θ_wind wtCutTmerModel :=
    hCont_perim.comp
      ((hCont_π₀.comp continuous_fst).prodMk (hCont_π₀.comp (continuous_fst.comp continuous_snd))).continuousOn
      hTmer_to_Ssq
  have hΘwind_mPt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Θ_wind (torus3Proj (merModelPt t)) = QuotientAddGroup.mk t := by
    intro t ht
    have hcm := hmPt_cube_max t ht
    have h0 : (sqLoop t).1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      have : |(merModelPt t) 0| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hcm.2)
      simpa [merModelPt, hMkR3_0] using abs_le.mp this
    have h1 : (sqLoop t).2 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      have : |(merModelPt t) 1| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hcm.2)
      simpa [merModelPt, hMkR3_1] using abs_le.mp this
    dsimp only [Θ_wind, merModelPt, torus3Proj]
    rw [hMkR3_0, hMkR3_1, hπ₀_Icc _ h0, hπ₀_Icc _ h1, Prod.mk.eta]
    exact hPerim_sq t ht

  let γ_mer : ℝ → (Fin M₂_ext.n → ℝ) := fun t => j₂_inv (g₂_skel_inv (torus3Proj (merModelPt t)))
  have hMaps_g2inv_Tmer : ∀ q ∈ wtCutTmerModel,
      g₂_skel_inv q ∈ Img₂ ∧ j₂_inv (g₂_skel_inv q) ∈ T_mer := by
    intro q hq
    have hz_Tmer : g₂_skel_inv q ∈ ι₂_ext '' T_mer := by
      rw [← hImg_Tmer_inv]; exact ⟨q, hq, rfl⟩
    obtain ⟨z, hz, hzq⟩ := hz_Tmer
    refine ⟨⟨z, hTmer_carr hz, hzq⟩, ?_⟩
    rw [← hzq, hj2_left z (hTmer_carr hz)]; exact hz

  have hCont_γmer : ContinuousOn γ_mer (Set.Icc (0 : ℝ) 1) := by
    have hCont_g2m : ContinuousOn (fun t => g₂_skel_inv (torus3Proj (merModelPt t))) (Set.Icc (0 : ℝ) 1) :=
      (hCont_g2inv.mono hTmer_sub_P12).comp (hCont_proj.comp hCont_mPt).continuousOn hmPt_Tmer
    exact hCont_j2inv.comp hCont_g2m (fun t ht => (hMaps_g2inv_Tmer _ (hmPt_Tmer t ht)).1)
  have hLoop_γmer : γ_mer 0 = γ_mer 1 := by dsimp [γ_mer]; rw [hmPt_ends]
  have hMaps_γmer : Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) T_mer :=
    fun t ht => (hMaps_g2inv_Tmer _ (hmPt_Tmer t ht)).2
  have hι2_γmer : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ι₂_ext (γ_mer t) = g₂_skel_inv (torus3Proj (merModelPt t)) :=
    fun t ht => hj2_right _ (hMaps_g2inv_Tmer _ (hmPt_Tmer t ht)).1

  have hEss_γmer : ¬ IsZHNullhomotopicLoopIn T_mer γ_mer := by
    rintro ⟨H, z₀, hz₀, hCont_H, hMaps_H, hPer_H, hEnds_H⟩
    have hz₀_Tmer : g₂_skel (ι₂_ext z₀) ∈ wtCutTmerModel := by
      rw [← hImg_Tmer]; exact ⟨ι₂_ext z₀, ⟨z₀, hz₀, rfl⟩, rfl⟩
    have hMaps_H_Tmer : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        g₂_skel (ι₂_ext (H p)) ∈ wtCutTmerModel := by
      intro p ⟨hs, ht⟩
      rw [← hImg_Tmer]; exact ⟨ι₂_ext (H p), ⟨H p, hMaps_H p.1 hs p.2 ht, rfl⟩, rfl⟩
    have hCont_ιH : ContinuousOn (fun p => ι₂_ext (H p)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ι₂_ext.continuous_of_finiteDimensional.continuousOn.comp hCont_H (fun _ _ => Set.mem_univ _)
    have hCont_g2H : ContinuousOn (fun p => g₂_skel (ι₂_ext (H p))) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hCont_g2.comp hCont_ιH (fun p hp => hTmer_sub_X2 ⟨H p, hMaps_H p.1 hp.1 p.2 hp.2, rfl⟩)
    have hCont_push : ContinuousOn (fun p => Θ_wind (g₂_skel (ι₂_ext (H p))))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hCont_Θwind.comp hCont_g2H hMaps_H_Tmer
    have hNull_wind : IsZHNullhomotopicLoopIn Set.univ (fun t => Θ_wind (torus3Proj (merModelPt t))) := by
      refine ⟨fun p => Θ_wind (g₂_skel (ι₂_ext (H p))), Θ_wind (g₂_skel (ι₂_ext z₀)),
        Set.mem_univ _, hCont_push, fun _ _ _ _ => Set.mem_univ _,
        fun s hs => by dsimp; rw [hPer_H s hs], fun t ht => ⟨?_, ?_⟩⟩
      · dsimp; rw [(hEnds_H t ht).1, hι2_γmer t ht,
          hg2_right _ (hTmer_sub_P12 (hmPt_Tmer t ht))]
      · dsimp; rw [(hEnds_H t ht).2]
    have h10 : (1 : ℝ) = 0 :=
      hNullLoopZeroShift (fun t => Θ_wind (torus3Proj (merModelPt t))) id
        continuous_id.continuousOn (fun t ht => (hΘwind_mPt t ht).symm) hNull_wind
    norm_num at h10

  
  have hSigma_Icc : ∀ u ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8),
      cut2cSigma1 c₁ δ u = (c₁ - 1 / 2) + 4 * (1 - 2 * δ) * u := by
    intro u ⟨hu1, hu2⟩
    have hfl : Int.floor (u + 1 / 8) = 0 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    unfold cut2cSigma1; dsimp only; rw [hfl]; push_cast
    rw [show u + -0 = u by ring]; simp only [hu2, ↓reduceIte]; ring

  let Ψ_til : ℝ → ℝ := fun t =>
    if t ≤ 1 / 4 then (c₁ - 1 / 2) + 4 * (1 - 2 * δ) * (-1 / 8 + t)
    else if t ≤ 1 / 2 then c₁ - δ
    else if t ≤ 3 / 4 then (c₁ - 1 / 2) + 4 * (1 - 2 * δ) * (5 / 8 - t)
    else c₁ - 1 + δ
  have hCont_Ψtil : Continuous Ψ_til := by
    refine Continuous.if_le
      (continuous_const.add (continuous_const.mul (continuous_const.add continuous_id)))
      (Continuous.if_le continuous_const
        (Continuous.if_le
          (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
          continuous_const continuous_id continuous_const (fun t ht => by rw [ht]; ring))
        continuous_id continuous_const (fun t ht => by
          have hle : t ≤ (3 / 4 : ℝ) := by linarith
          simp only [hle, ↓reduceIte]; rw [ht]; ring))
      continuous_id continuous_const (fun t ht => by
        have hle : t ≤ (1 / 2 : ℝ) := by linarith
        simp only [hle, ↓reduceIte]; rw [ht]; ring)
  have hΨtil_ends : Ψ_til 0 = Ψ_til 1 := by dsimp [Ψ_til]; norm_num; ring

  have hΨ_lifts_mer : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Ψ (ι₂_ext (γ_mer t)) = QuotientAddGroup.mk (Ψ_til t) := by
    intro t ⟨ht0, ht1⟩
    rw [hι2_γmer t ⟨ht0, ht1⟩]
    have hc : merModelPt t ∈ closedCube3 (1 / 2) := (hmPt_cube_max t ⟨ht0, ht1⟩).1
    dsimp only [Ψ_til]
    by_cases h1 : t ≤ 1 / 4
    · simp only [h1, ↓reduceIte]
      have hx0 : (merModelPt t) 0 = (1 / 8 : ℝ) := by
        simp only [merModelPt, sqLoop, h1, ↓reduceIte, hMkR3_0]
      have hx1 : (merModelPt t) 1 = -1 / 8 + t := by
        simp only [merModelPt, sqLoop, h1, ↓reduceIte, hMkR3_1]
      obtain ⟨w, hw_p, hzw, hψw, _⟩ := hEval_p (merModelPt t) hc hx0
      dsimp only [Ψ, Function.comp_apply]; rw [← hzw, hjK_left w (hTKp_carr hw_p), hψw, hx1,
        hSigma_Icc (-1 / 8 + t) ⟨by linarith, by linarith⟩]
    · by_cases h2 : t ≤ 1 / 2
      · simp only [h1, h2, ↓reduceIte]
        have hx0 : |(merModelPt t) 0| ≤ 1 / 8 := by
          simp only [merModelPt, sqLoop, h1, h2, ↓reduceIte, hMkR3_0]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hx1 : (merModelPt t) 1 = (1 / 8 : ℝ) := by
          simp only [merModelPt, sqLoop, h1, h2, ↓reduceIte, hMkR3_1]
        obtain ⟨w, hw_c, hzw, hψw⟩ := hEval_lo (merModelPt t) hc hx0 hx1
        dsimp only [Ψ, Function.comp_apply]; rw [← hzw, hjK_left w hw_c, hψw]
      · by_cases h3 : t ≤ 3 / 4
        · simp only [h1, h2, h3, ↓reduceIte]
          have hx0 : (merModelPt t) 0 = -(1 / 8 : ℝ) := by
            simp only [merModelPt, sqLoop, h1, h2, h3, ↓reduceIte, hMkR3_0]; norm_num
          have hx1 : (merModelPt t) 1 = 5 / 8 - t := by
            simp only [merModelPt, sqLoop, h1, h2, h3, ↓reduceIte, hMkR3_1]
          obtain ⟨w, hw_m, hzw, hψw, _⟩ := hEval_m (merModelPt t) hc hx0
          dsimp only [Ψ, Function.comp_apply]; rw [← hzw, hjK_left w (hTKm_carr hw_m), hψw, hx1,
            hSigma_Icc (5 / 8 - t) ⟨by linarith, by linarith⟩]
        · simp only [h1, h2, h3, ↓reduceIte]
          have hx0 : |(merModelPt t) 0| ≤ 1 / 8 := by
            simp only [merModelPt, sqLoop, h1, h2, h3, ↓reduceIte, hMkR3_0]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hx1 : (merModelPt t) 1 = -(1 / 8 : ℝ) := by
            simp only [merModelPt, sqLoop, h1, h2, h3, ↓reduceIte, hMkR3_1]; norm_num
          obtain ⟨w, hw_c, hzw, hψw⟩ := hEval_hi (merModelPt t) hc hx0 hx1
          dsimp only [Ψ, Function.comp_apply]; rw [← hzw, hjK_left w hw_c, hψw, hAddCircleDiff]
          exact ⟨1, by ring⟩

  let rPt : ℝ → ℝ → R3 := fun s τ =>
    BraidClosure.mkR3 (-1 / 8 + (1 / 4) * τ) (1 / 8 + (3 / 4) * s) 0
  have hCont_rPt : Continuous (fun p : ℝ × ℝ => rPt p.1 p.2) :=
    hCont_mkR3 (continuous_const.add (continuous_const.mul continuous_snd))
      (continuous_const.add (continuous_const.mul continuous_fst)) continuous_const
  have hrPt_PA2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      torus3Proj (rPt s τ) ∈ P_A2 := by
    intro s ⟨hs0, hs1⟩ τ ⟨hτ0, hτ1⟩
    exact hWrapSA2 (rPt s τ)
      (by simp only [rPt, hMkR3_0]; exact ⟨by linarith, by linarith⟩)
      (by simp only [rPt, hMkR3_1]; exact ⟨by linarith, by linarith⟩)

  have hCont_g2rPt : ContinuousOn (fun p : ℝ × ℝ => g₂_skel_inv (torus3Proj (rPt p.1 p.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hCont_g2inv.mono hPA2_sub_P12).comp (hCont_proj.comp hCont_rPt).continuousOn
      (fun p hp => hrPt_PA2 p.1 hp.1 p.2 hp.2)
  have hCont_Frect_R2 : ContinuousOn (fun p : ℝ × ℝ => Y₂ (g₂_skel_inv (torus3Proj (rPt p.1 p.2))))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hCont_Y2.comp hCont_g2rPt
      (fun p hp => hNA2_sub_M1 ⟨torus3Proj (rPt p.1 p.2), hrPt_PA2 p.1 hp.1 p.2 hp.2, rfl⟩)
  let F_rect : C(↑unitInterval × ↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun p => Y₂ (g₂_skel_inv (torus3Proj (rPt p.1.1 p.2.1))),
     hCont_Frect_R2.comp_continuous
       ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
       (fun p => ⟨p.1.2, p.2.2⟩)⟩

  have hF_rect_s0 : ∀ s : ↑unitInterval, F_rect (s, 0) = 0 := by
    intro s
    rcases s.2 with ⟨hs0, hs1⟩
    let u₁ : ℝ := 1 / 8 + (3 / 4) * s.1
    let x₁_rep : ℝ := if u₁ ≤ 1 / 2 then u₁ else u₁ - 1
    let x_m : R3 := BraidClosure.mkR3 (-(1 / 8 : ℝ)) x₁_rep 0
    have hx₁_abs : |x₁_rep| ≤ 1 / 2 := by
      dsimp [x₁_rep, u₁]; split_ifs with hle <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc_m : x_m ∈ closedCube3 (1 / 2) := by
      intro i; fin_cases i
      · simp [x_m, hMkR3_0] <;> norm_num
      · simpa [x_m, hMkR3_1] using hx₁_abs
      · simp [x_m, hMkR3_2]
    have hproj : torus3Proj (rPt s.1 0) = torus3Proj x_m := by
      unfold torus3Proj; simp only [rPt, x_m, hMkR3_0, hMkR3_1, hMkR3_2]
      refine Prod.ext (congrArg QuotientAddGroup.mk (by norm_num)) (Prod.ext ?_ rfl)
      dsimp only [x₁_rep, u₁]
      by_cases hle : 1 / 8 + (3 / 4) * s.1 ≤ 1 / 2
      · simp only [hle, ↓reduceIte]
      · simp only [hle, ↓reduceIte]; rw [hAddCircleDiff]; exact ⟨1, by ring⟩
    change Y₂ (g₂_skel_inv (torus3Proj (rPt s.1 0))) = 0
    rw [hproj, hEval_Y2_m x_m hc_m (hMkR3_0 _ _ _), hMkR3_2, mul_zero, QuotientAddGroup.mk_zero]

  have hF_rect_s1 : ∀ s : ↑unitInterval, F_rect (s, 1) = 0 := by
    intro s
    rcases s.2 with ⟨hs0, hs1⟩
    let u₁ : ℝ := 1 / 8 + (3 / 4) * s.1
    let x₁_rep : ℝ := if u₁ ≤ 1 / 2 then u₁ else u₁ - 1
    let x_p : R3 := BraidClosure.mkR3 (1 / 8 : ℝ) x₁_rep 0
    have hx₁_abs : |x₁_rep| ≤ 1 / 2 := by
      dsimp [x₁_rep, u₁]; split_ifs with hle <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc_p : x_p ∈ closedCube3 (1 / 2) := by
      intro i; fin_cases i
      · simp [x_p, hMkR3_0] <;> norm_num
      · simpa [x_p, hMkR3_1] using hx₁_abs
      · simp [x_p, hMkR3_2]
    have hproj : torus3Proj (rPt s.1 1) = torus3Proj x_p := by
      unfold torus3Proj; simp only [rPt, x_p, hMkR3_0, hMkR3_1, hMkR3_2]
      refine Prod.ext (congrArg QuotientAddGroup.mk (by norm_num)) (Prod.ext ?_ rfl)
      dsimp only [x₁_rep, u₁]
      by_cases hle : 1 / 8 + (3 / 4) * s.1 ≤ 1 / 2
      · simp only [hle, ↓reduceIte]
      · simp only [hle, ↓reduceIte]; rw [hAddCircleDiff]; exact ⟨1, by ring⟩
    change Y₂ (g₂_skel_inv (torus3Proj (rPt s.1 1))) = 0
    rw [hproj, hEval_Y2_p x_p hc_p (hMkR3_0 _ _ _), hMkR3_2, mul_zero, QuotientAddGroup.mk_zero]

  let γ_bot : C(↑unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun τ => F_rect (0, τ), F_rect.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hγ_bot0 : γ_bot 0 = QuotientAddGroup.mk (0 : ℝ) := by
    change F_rect (0, 0) = QuotientAddGroup.mk 0
    rw [hF_rect_s0 0, QuotientAddGroup.mk_zero]
  let f_bot := hc1.liftPath γ_bot 0 hγ_bot0
  have hf_bot_lifts : ∀ τ : ↑unitInterval, F_rect (0, τ) = QuotientAddGroup.mk (f_bot τ) :=
    fun τ => (congrFun (hc1.liftPath_lifts γ_bot 0 hγ_bot0) τ).symm
  let Y_til := hc1.liftHomotopy F_rect f_bot hf_bot_lifts
  have hY_lifts : ∀ p : ↑unitInterval × ↑unitInterval,
      (QuotientAddGroup.mk (Y_til p) : AddCircle (1 : ℝ)) = F_rect p :=
    fun p => congrFun (hc1.liftHomotopy_lifts F_rect f_bot hf_bot_lifts) p
  have hY00 : Y_til (0, 0) = 0 := by
    rw [hc1.liftHomotopy_zero F_rect f_bot hf_bot_lifts 0]
    exact hc1.liftPath_zero γ_bot 0 hγ_bot0
  have hY_s0 : ∀ s : ↑unitInterval, Y_til (s, 0) = 0 := by
    intro s
    have heq : (fun s' : ↑unitInterval => Y_til (s', 0)) = (fun _ => 0) := by
      refine hc1.eq_of_comp_eq (Y_til.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const ?_ 0 hY00
      ext s'
      change QuotientAddGroup.mk (Y_til (s', 0)) = QuotientAddGroup.mk (0 : ℝ)
      rw [hY_lifts (s', 0), hF_rect_s0 s', QuotientAddGroup.mk_zero]
    exact congrFun heq s
  have hmk_01 : (QuotientAddGroup.mk (Y_til (0, 1)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk 0 := by
    rw [hY_lifts (0, 1), hF_rect_s1 0, QuotientAddGroup.mk_zero]
  obtain ⟨k₀, hk₀⟩ := (hAddCircleDiff (Y_til (0, 1)) 0).mp hmk_01
  have hY01 : Y_til (0, 1) = (k₀ : ℝ) := by linarith
  have hY_s1 : ∀ s : ↑unitInterval, Y_til (s, 1) = (k₀ : ℝ) := by
    intro s
    have heq : (fun s' : ↑unitInterval => Y_til (s', 1)) = (fun _ => (k₀ : ℝ)) := by
      refine hc1.eq_of_comp_eq (Y_til.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const ?_ 0 hY01
      ext s'
      change QuotientAddGroup.mk (Y_til (s', 1)) = QuotientAddGroup.mk (k₀ : ℝ)
      rw [hY_lifts (s', 1), hF_rect_s1 s']
      symm
      rw [← QuotientAddGroup.mk_zero, hAddCircleDiff]
      exact ⟨k₀, by ring⟩
    exact congrFun heq s

  let Y_ext : ℝ → ℝ → ℝ := fun s τ => Y_til (clampI s, clampI τ)
  let Y₂_til : ℝ → ℝ := fun t =>
    if t ≤ 1 / 4 then (k₀ : ℝ)
    else if t ≤ 1 / 2 then Y_ext 0 (2 - 4 * t)
    else if t ≤ 3 / 4 then 0
    else Y_ext 1 (4 * t - 3)
  have hCont_Y2til : Continuous Y₂_til := by
    refine Continuous.if_le continuous_const
      (Continuous.if_le
        (Y_til.continuous.comp ((hCont_clampI.comp continuous_const).prodMk
          (hCont_clampI.comp (continuous_const.sub (continuous_const.mul continuous_id)))))
        (Continuous.if_le continuous_const
          (Y_til.continuous.comp ((hCont_clampI.comp continuous_const).prodMk
            (hCont_clampI.comp ((continuous_const.mul continuous_id).sub continuous_const))))
          continuous_id continuous_const (fun t ht => by
            dsimp [Y_ext]; rw [ht]
            rw [show (4 : ℝ) * (3 / 4) - 3 = 0 by norm_num]
            have hc1_eq : clampI 1 = 1 := by ext; simp [clampI]
            have hc0_eq : clampI 0 = 0 := by ext; simp [clampI]
            rw [hc1_eq, hc0_eq, hY_s0 1]))
        continuous_id continuous_const (fun t ht => by
          have hle : t ≤ (3 / 4 : ℝ) := by linarith
          simp only [hle, ↓reduceIte]; dsimp [Y_ext]; rw [ht]
          rw [show (2 : ℝ) - 4 * (1 / 2) = 0 by norm_num]
          have hc0_eq : clampI 0 = 0 := by ext; simp [clampI]
          rw [hc0_eq, hY_s0 0]))
      continuous_id continuous_const (fun t ht => by
        have hle : t ≤ (1 / 2 : ℝ) := by linarith
        simp only [hle, ↓reduceIte]; dsimp [Y_ext]; rw [ht]
        rw [show (2 : ℝ) - 4 * (1 / 4) = 1 by norm_num]
        have hc0_eq : clampI 0 = 0 := by ext; simp [clampI]
        have hc1_eq : clampI 1 = 1 := by ext; simp [clampI]
        rw [hc0_eq, hc1_eq, hY01])
  have hY2til_ends : Y₂_til 0 = Y₂_til 1 := by
    dsimp [Y₂_til, Y_ext]; norm_num
    have hc1_eq : clampI 1 = 1 := by ext; simp [clampI]
    rw [hc1_eq, hY_s1 1]

  have hY2_lifts_mer : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Y₂ (ι₂_ext (γ_mer t)) = QuotientAddGroup.mk (Y₂_til t) := by
    intro t ⟨ht0, ht1⟩
    rw [hι2_γmer t ⟨ht0, ht1⟩]
    have hc : merModelPt t ∈ closedCube3 (1 / 2) := (hmPt_cube_max t ⟨ht0, ht1⟩).1
    dsimp only [Y₂_til]
    by_cases h1 : t ≤ 1 / 4
    · simp only [h1, ↓reduceIte]
      have hx0 : (merModelPt t) 0 = (1 / 8 : ℝ) := by
        simp only [merModelPt, sqLoop, h1, ↓reduceIte, hMkR3_0]
      have hx2 : (merModelPt t) 2 = 0 := hMkR3_2 _ _ _
      rw [hEval_Y2_p (merModelPt t) hc hx0, hx2, mul_zero, hAddCircleDiff]
      exact ⟨-k₀, by push_cast; ring⟩
    · by_cases h2 : t ≤ 1 / 2
      · simp only [h1, h2, ↓reduceIte]; dsimp only [Y_ext]
        have hc0_eq : clampI 0 = 0 := by ext; simp [clampI]
        have hτ : 2 - 4 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [hc0_eq, hClamp_id _ hτ, hY_lifts]
        change _ = Y₂ (g₂_skel_inv (torus3Proj (rPt 0 (2 - 4 * t))))
        have h0_eq : (-1 / 8 + (1 / 4) * (2 - 4 * t) : ℝ) = (sqLoop t).1 := by
          simp only [sqLoop, h1, h2, ↓reduceIte]; ring
        have h1_eq : (1 / 8 + (3 / 4) * (0 : ℝ) : ℝ) = (sqLoop t).2 := by
          simp only [sqLoop, h1, h2, ↓reduceIte]; ring
        have hr_eq : rPt 0 (2 - 4 * t) = merModelPt t := by
          dsimp only [rPt, merModelPt]; rw [h0_eq, h1_eq]
        rw [hr_eq]
      · by_cases h3 : t ≤ 3 / 4
        · simp only [h1, h2, h3, ↓reduceIte]
          have hx0 : (merModelPt t) 0 = -(1 / 8 : ℝ) := by
            simp only [merModelPt, sqLoop, h1, h2, h3, ↓reduceIte, hMkR3_0]; norm_num
          have hx2 : (merModelPt t) 2 = 0 := hMkR3_2 _ _ _
          rw [hEval_Y2_m (merModelPt t) hc hx0, hx2, mul_zero]
        · simp only [h1, h2, h3, ↓reduceIte]; dsimp only [Y_ext]
          have hc1_eq : clampI 1 = 1 := by ext; simp [clampI]
          have hτ : 4 * t - 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          rw [hc1_eq, hClamp_id _ hτ, hY_lifts]
          change _ = Y₂ (g₂_skel_inv (torus3Proj (rPt 1 (4 * t - 3))))
          have hproj : torus3Proj (rPt 1 (4 * t - 3)) = torus3Proj (merModelPt t) := by
            unfold torus3Proj
            simp only [rPt, merModelPt, sqLoop, h1, h2, h3, ↓reduceIte, hMkR3_0, hMkR3_1, hMkR3_2]
            refine Prod.ext (congrArg QuotientAddGroup.mk (by ring)) (Prod.ext ?_ rfl)
            rw [hAddCircleDiff]; exact ⟨1, by norm_num⟩
          rw [hproj]

  have hNull_φ1 : ∀ w₁ : ℝ → (Fin M₁_ext.n → ℝ),
      ContinuousOn w₁ (Set.Icc (0 : ℝ) 1) →
      Set.MapsTo w₁ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁ t) = ι₂_ext (γ_mer t)) →
      IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (w₁ t)).2) := by
    intro w₁ _hCont_w1 hMaps_w1 hLift_w1
    let w' : ℝ → (Fin K'.n → ℝ) := fun t => j_K'_inv (ι₂_ext (γ_mer t))
    have hMaps_mer_M1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ι₂_ext (γ_mer t) ∈ M_set :=
      fun t ht => hM2_sub_M1 ⟨γ_mer t, hTmer_carr (hMaps_γmer ht), rfl⟩
    have hCont_ιmer : ContinuousOn (fun t => ι₂_ext (γ_mer t)) (Set.Icc (0 : ℝ) 1) :=
      ι₂_ext.continuous_of_finiteDimensional.continuousOn.comp hCont_γmer (fun _ _ => Set.mem_univ _)
    have hCont_w' : ContinuousOn w' (Set.Icc (0 : ℝ) 1) :=
      hCont_jKinv.comp hCont_ιmer hMaps_mer_M1
    have hw'_carr : ∀ t ∈ Set.Icc (0 : ℝ) 1, w' t ∈ K'.carrier :=
      fun t ht => hMaps_jKinv (hMaps_mer_M1 t ht)
    have hw'_ends : w' 0 = w' 1 := by dsimp [w']; rw [hLoop_γmer]
    have hNull_target : IsZHNullhomotopicLoopIn Set.univ
        (fun t => ((QuotientAddGroup.mk (Ψ_til t), QuotientAddGroup.mk (Y₂_til t)) : wtTorus2)) := by
      refine ⟨fun p => (QuotientAddGroup.mk ((1 - p.1) * Ψ_til p.2 + p.1 * Ψ_til 0),
          QuotientAddGroup.mk ((1 - p.1) * Y₂_til p.2 + p.1 * Y₂_til 0)),
        (QuotientAddGroup.mk (Ψ_til 0), QuotientAddGroup.mk (Y₂_til 0)), Set.mem_univ _,
        ((hCont_mk.comp (((continuous_const.sub continuous_fst).mul (hCont_Ψtil.comp continuous_snd)).add
            (continuous_fst.mul continuous_const))).prodMk
          (hCont_mk.comp (((continuous_const.sub continuous_fst).mul (hCont_Y2til.comp continuous_snd)).add
            (continuous_fst.mul continuous_const)))).continuousOn,
        fun _ _ _ _ => Set.mem_univ _,
        fun s _ => by dsimp; rw [hΨtil_ends, hY2til_ends],
        fun t _ => ⟨by simp, by simp⟩⟩
    have hCont_w'_snd : ContinuousOn (fun p : ℝ × ℝ => w' p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hCont_w'.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    refine hHomotopyTransNull Set.univ (fun t => (φ₁ (w₁ t)).2)
      (fun t => (QuotientAddGroup.mk (Ψ_til t), QuotientAddGroup.mk (Y₂_til t)))
      (fun p => (G' (p.1, w' p.2), y₂' (w' p.2))) ?_ (fun _ _ _ _ => Set.mem_univ _) ?_ ?_ hNull_target
    · exact (hCont_G'.comp (continuous_fst.continuousOn.prodMk hCont_w'_snd)
        (fun p hp => ⟨hp.1, hw'_carr p.2 hp.2⟩)).prodMk
        (hCont_y2'.comp hCont_w'_snd (fun p hp => hw'_carr p.2 hp.2))
    · intro s _; dsimp; rw [hw'_ends]
    · intro t ht
      have hι_eq : ι_K' (w' t) = ι₁_ext (w₁ t) := by
        dsimp [w']; rw [hjK_right _ (hMaps_mer_M1 t ht), hLift_w1 t ht]
      refine ⟨?_, ?_⟩
      · dsimp
        rw [hG'0 (w' t) (hw'_carr t ht) (w₁ t) (hMaps_w1 ht) hι_eq,
          hy2_compat (w' t) (hw'_carr t ht) (w₁ t) (hMaps_w1 ht) hι_eq]
      · dsimp
        rw [hG'1 (w' t) (hw'_carr t ht)]
        change (Ψ (ι₂_ext (γ_mer t)), Y₂ (ι₂_ext (γ_mer t))) = _
        rw [hΨ_lifts_mer t ht, hY2_lifts_mer t ht]

  exact ⟨γ_mer, hPreconn_M2, hNA2_incomp, hCont_γmer, hLoop_γmer, hMaps_γmer, hEss_γmer, hNull_φ1⟩


theorem cut2e_periodic_dual_cup_collar_charts_and_meridian : CombDisk2SquareParamProp →
    ((∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn X F) ∧
     (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
        (∀ x : R3, A_inv (A x) = x) → (∀ y : R3, A (A_inv y) = y) →
        IsPiecewiseAffineMapOn X (F ∘ A) → IsPiecewiseAffineMapOn (A '' X) F)) →
    ∀ (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ s₂ : ℝ)
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (h' : Fin K'.n → ℝ)
      (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ)
      (sh₁ sh₂ : CombTri N₂ → ℤ)
      (vMap : Fin N₂ → Fin K'.n),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
      X₁ ⊆ W₁₁.carrier →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      Disjoint T'_minus T'_plus →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      IsZHChartPAOn B_slab_neg (g'₁_slab_inv ∘ torus3Proj) →
      IsZHChartPAOn B_slab_pos (g'₁_slab_inv ∘ torus3Proj) →
      ContinuousOn φ₁ M₁_ext.carrier →
      IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
        r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
        K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
        M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
      ∃ (X₂ : Set (Fin W₁₁.n → ℝ))
        (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
        (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
        (γ_mer : ℝ → (Fin M₂_ext.n → ℝ)),
        let N_A2 := g₂_skel_inv '' (torus3Proj ''
          {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|})
        IsPreconnected M₂_ext.carrier ∧
        IsCompact X₂ ∧
        Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
        X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = W₁₁.carrier ∧
        X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer ∧
        X₂ = X₁ ∪ N_A2 ∧
        N_A2 ⊆ (ι₁_ext '' M₁_ext.carrier) ∧
        (ι₁_ext '' M₁_ext.carrier) = (ι₂_ext '' M₂_ext.carrier) ∪ N_A2 ∧
        ContinuousOn g₂_skel X₂ ∧
        ContinuousOn g₂_skel_inv wtCutP12 ∧
        Set.MapsTo g₂_skel X₂ wtCutP12 ∧
        Set.MapsTo g₂_skel_inv wtCutP12 X₂ ∧
        (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) ∧
        (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) ∧
        g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel ∧
        (∀ k : Fin 4, IsZHChartPAOn (wtColBox k) (g₂_skel_inv ∘ torus3Proj)) ∧
        (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) N_A2 →
          IsZHNullhomotopicLoopIn (ι₁_ext '' M₁_ext.carrier) γ →
          IsZHNullhomotopicLoopIn N_A2 γ) ∧
        ContinuousOn γ_mer (Set.Icc (0 : ℝ) 1) ∧
        γ_mer 0 = γ_mer 1 ∧
        Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) T_mer ∧
        ¬ IsZHNullhomotopicLoopIn T_mer γ_mer ∧
        (∀ w₁ : ℝ → (Fin M₁_ext.n → ℝ),
          ContinuousOn w₁ (Set.Icc (0 : ℝ) 1) →
          Set.MapsTo w₁ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁ t) = ι₂_ext (γ_mer t)) →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (w₁ t)).2)) :=
by
  classical
  intro hCombDiskParam _hPA_pair W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext
    X₁ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab g'₁_slab_inv φ₁
    r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
    P₁ B_slab_neg B_slab_pos
    ht₀_in hInj_ι1 hComp_X1 hX1_sub_W11 hM1_exc hX1_inter_M1 _hDisj_TmTp
    _hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hg1_left hg1_right
    hImg_Tm hImg_Tp hPA_Bneg hPA_Bpos hCont_φ1 hExc

  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let N_col := cut2eWeightedCollarSet K' ι_K' h' c₁ δ C'₂
  let A_lo := cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ false
  let A_hi := cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ true
  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap

  
  obtain ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi, hδ_pos, hδ_hi, hs2_pm,
    hStripGeom, _hManK', _hPreconnK', hInj_ιK', _hImg_K'_M1,
    _hCl_TKm, _hCl_TKp, _hDisj_TK, hTKm_sub, hTKp_sub,
    _hSmidK', _hBdryCycM, _hBdryCycP,
    hImg_TKm_Tm, hImg_TKp_Tp, _hCont_ψ', _hCont_y2', _hy2_compat, _hG',
    hg1_on_TKm, hg1_on_TKp, _hAffLocal, hInj_vMap, _hvMapBdry,
    _hTetNotSubC, _hEdgeC, _hTriC, _hTwoSidedTri, hh'_on_C,
    hActiveTetProps, _hShearBound, _hManM2, _hInj_ι2,
    hDisj_X1_r3, hDisj_Ncol_r3, _hDisj_M2_r2,
    hM2_sub_M1, hNcol_sub_M1, hM1_eq_M2_Ncol,
    _hCl_Tmer, _hCl_Smid2, _hDisj_Tmer_Smid2, _hM2_bdry, _hShell12,
    hTmer_decomp, hM2_inter_Ncol, hX1_inter_M2,
    hNcol_inter_TKm, hNcol_inter_TKp, _hΨext_rest⟩ := id hExc

  obtain ⟨hOriAnn, _hpFundInj, _hpFundBounds, hpFund_m, hpFund_p,
    hTriEdgeSmall, _hTriDisj, _hStripCover⟩ := id hStripGeom

  have hTriVertsDist : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hOriAnn.2.2.2.1
  have hDirEdgesNodup : (combDirEdges tris₂).Nodup :=
    hOriAnn.2.2.2.2.2.2.2.2.2.2.2.1
  have hBdryDirOneWay : ∀ e ∈ bdryDir, e ∈ combDirEdges tris₂ ∧ (e.2, e.1) ∉ combDirEdges tris₂ :=
    hOriAnn.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDirEdgeRevIff : ∀ e ∈ combDirEdges tris₂, (e.2, e.1) ∈ combDirEdges tris₂ ↔ e ∉ bdryDir :=
    hOriAnn.2.2.2.2.2.2.2.2.2.2.2.2.2.1

  
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => by simp [BraidClosure.mkR3]
  have hColPt_eta : ∀ x : R3, cut2cMkColPt (x 1) (x 0, x 2) = x := by
    intro x; ext i; fin_cases i <;> simp [cut2cMkColPt, BraidClosure.mkR3]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hAddZ1_zero : ∀ p : ℝ × ℝ, cut2eAddZ1 p 0 = p := by
    intro p; ext <;> simp [cut2eAddZ1]
  have hAddZ1_add : ∀ (p : ℝ × ℝ) (k₁ k₂ : ℤ),
      cut2eAddZ1 (cut2eAddZ1 p k₁) k₂ = cut2eAddZ1 p (k₁ + k₂) := by
    intro p k₁ k₂; ext <;> simp [cut2eAddZ1] <;> ring
  have hAddZ1_sub_cancel : ∀ (p : ℝ × ℝ) (k : ℤ), cut2eAddZ1 (cut2eAddZ1 p k) (-k) = p := by
    intro p k; rw [hAddZ1_add]; simp [hAddZ1_zero]
  have hAddZ1_neg_cancel : ∀ (p : ℝ × ℝ) (k : ℤ), cut2eAddZ1 (cut2eAddZ1 p (-k)) k = p := by
    intro p k; rw [hAddZ1_add]; simp [hAddZ1_zero]
  have hShiftZ_zero : ∀ x : R3, cut2cShiftZ 0 x = x := by
    intro x; ext i; fin_cases i <;> simp [cut2cShiftZ, BraidClosure.mkR3]
  have hShiftZ_add : ∀ (k₁ k₂ : ℤ) (x : R3),
      cut2cShiftZ k₂ (cut2cShiftZ k₁ x) = cut2cShiftZ (k₁ + k₂) x := by
    intro k₁ k₂ x; ext i; fin_cases i <;> simp [cut2cShiftZ, BraidClosure.mkR3] <;> ring
  have hShiftZ_neg_cancel : ∀ (k : ℤ) (x : R3), cut2cShiftZ k (cut2cShiftZ (-k) x) = x := by
    intro k x; rw [hShiftZ_add]; simp [hShiftZ_zero]
  have hAddCircleDiff : ∀ a b : ℝ,
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
        ∃ k : ℤ, a - b = (k : ℝ) := by
    intro a b
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff (1 : ℝ)]
    simp [eq_comm]

  
  obtain ⟨usOf, shOf, mBotZ, pVertZ, qCtrOf, hStarSys⟩ :=
    cut2c_periodic_slanted_dual_stars_and_rim_mono W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext
      X₁ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab g'₁_slab_inv φ₁
      r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
      hX1_inter_M1 hg1_left hExc

  obtain ⟨hLiftInj, hFanLink, hFanDistSymm, hFanTriLift, _hqCtrProps,
    hmBotZProps, _hBdryRimProps, hStarCoverStrip, hStarCoverBox, hStarInter⟩ := id hStarSys

  let QOf : Fin N₂ → List (ℝ × ℝ) := fun u =>
    List.ofFn (fun i : Fin (usOf u).length =>
      cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
  have hQlen : ∀ u : Fin N₂, (QOf u).length = (usOf u).length := fun u => List.length_ofFn

  obtain ⟨hFlagUniq, hChainIntAll, hChainBdryAll, hLidAndArcAll⟩ :=
    cut2c_link_chains_and_lid_comb_disk W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext
      X₁ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap hExc

  have hTriEq : ∀ {α β γ : Type} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ},
      (a₁, b₁, c₁) = (a₂, b₂, c₂) → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    rintro _ _ _ _ _ _ _ _ _ h
    exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩

  have hBdryDirEndpoints : ∀ a b : Fin N₂,
      (a, b) ∈ bdryDir → (a ∈ cyc₂_m ∨ a ∈ cyc₂_p) ∧ (b ∈ cyc₂_m ∨ b ∈ cyc₂_p) := by
    intro a b hab
    simp only [bdryDir, cut2eCycleDirEdges, List.mem_append, List.mem_map, List.mem_finRange,
      true_and, Prod.swap] at hab
    rcases hab with ⟨i, heq⟩ | ⟨p, ⟨i, hp⟩, heq⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
      exact ⟨Or.inr (List.getElem_mem _), Or.inr (List.getElem_mem _)⟩
    · subst hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
      exact ⟨Or.inl (List.getElem_mem _), Or.inl (List.getElem_mem _)⟩

  have hTriLiftGivesDirEdge : ∀ (u : Fin N₂) (i : Fin (usOf u).length),
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length) →
      (u, (usOf u)[i.val]'i.isLt) ∈ combDirEdges tris₂ ∧
      ((usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)), u) ∈
        combDirEdges tris₂ := by
    intro u i hcond
    obtain ⟨_, τ, hτ, _, hcyc, _⟩ := hFanTriLift u i hcond
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc
    constructor
    · unfold combDirEdges; rw [List.mem_flatMap]; refine ⟨τ, hτ, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hcyc with h | h | h
      · obtain ⟨ha, hb, _⟩ := hTriEq h; exact Or.inl (Prod.ext ha hb)
      · obtain ⟨ha, hb, _⟩ := hTriEq h; exact Or.inr (Or.inl (Prod.ext ha hb))
      · obtain ⟨ha, hb, _⟩ := hTriEq h; exact Or.inr (Or.inr (Prod.ext ha hb))
    · unfold combDirEdges; rw [List.mem_flatMap]; refine ⟨τ, hτ, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hcyc with h | h | h
      · obtain ⟨ha, _, hc⟩ := hTriEq h; exact Or.inr (Or.inr (Prod.ext hc ha))
      · obtain ⟨ha, _, hc⟩ := hTriEq h; exact Or.inl (Prod.ext hc ha)
      · obtain ⟨ha, _, hc⟩ := hTriEq h; exact Or.inr (Or.inl (Prod.ext hc ha))

  obtain ⟨tChainInt, wChainInt, hChainIntSpec⟩ :
      ∃ (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
        (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n)),
        ∀ (u v : Fin N₂), (u, v) ∈ combDirEdges tris₂ → (u, v) ∉ bdryDir → (v, u) ∉ bdryDir →
          ∀ b : Bool, IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
            (tChainInt u v b) (wChainInt u v b) := by
    refine ⟨fun u v b => if h : (u, v) ∈ combDirEdges tris₂ ∧ (u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir then
        Classical.choose ((hChainIntAll u v h.1 h.2.1 h.2.2 b).1) else [],
      fun u v b => if h : (u, v) ∈ combDirEdges tris₂ ∧ (u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir then
        Classical.choose (Classical.choose_spec ((hChainIntAll u v h.1 h.2.1 h.2.2 b).1)) else [], ?_⟩
    intro u v h1 h2 h3 b
    have h : (u, v) ∈ combDirEdges tris₂ ∧ (u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir := ⟨h1, h2, h3⟩
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec ((hChainIntAll u v h1 h2 h3 b).1))

  have hChainIntRev : ∀ (u v : Fin N₂),
      (u, v) ∈ combDirEdges tris₂ → (u, v) ∉ bdryDir → (v, u) ∉ bdryDir → ∀ b : Bool,
      tChainInt v u b = (tChainInt u v b).reverse ∧
      wChainInt v u b = (wChainInt u v b).reverse := by
    intro u v h1 h2 h3 b
    have hvu : (v, u) ∈ combDirEdges tris₂ := (hDirEdgeRevIff (u, v) h1).mpr h2
    have hrev := (hChainIntAll u v h1 h2 h3 b).2.2 _ _ (hChainIntSpec u v h1 h2 h3 b)
    exact (hChainIntAll v u hvu h3 h2 b).2.1 _ _ _ _ (hChainIntSpec v u hvu h3 h2 b) hrev

  obtain ⟨tChainBdry, wChainBdry, hChainBdrySpec⟩ :
      ∃ (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
        (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n)),
        ∀ (u v : Fin N₂), ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) → ∀ b : Bool,
          IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
            (tChainBdry u v b) (wChainBdry u v b) := by
    refine ⟨fun u v b => if h : (u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir then
        Classical.choose ((hChainBdryAll u v h b).1) else [],
      fun u v b => if h : (u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir then
        Classical.choose (Classical.choose_spec ((hChainBdryAll u v h b).1)) else [], ?_⟩
    intro u v h b
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec ((hChainBdryAll u v h b).1))

  have hChainBdrySymm : ∀ (u v : Fin N₂),
      ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) → ∀ b : Bool,
      tChainBdry v u b = tChainBdry u v b ∧ wChainBdry v u b = wChainBdry u v b := by
    intro u v h b
    have h'symm : (v, u) ∈ bdryDir ∨ (u, v) ∈ bdryDir := h.symm
    have hsym := (hChainBdryAll u v h b).2.2 _ _ (hChainBdrySpec u v h b)
    exact (hChainBdryAll v u h'symm b).2.1 _ _ _ _ (hChainBdrySpec v u h'symm b) hsym

  have hFanIntChains : ∀ (u : Fin N₂) (b : Bool),
      u ∉ cyc₂_m ∧ u ∉ cyc₂_p → ∀ v ∈ usOf u,
      IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
        (tChainInt u v b) (wChainInt u v b) := by
    intro u b hu_int v hv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    have hdir := (hTriLiftGivesDirEdge u ⟨idx, hidx⟩ (Or.inl hu_int)).1
    have hnot1 : (u, (usOf u)[idx]'hidx) ∉ bdryDir := fun hb => by
      rcases (hBdryDirEndpoints _ _ hb).1 with hm | hp
      · exact hu_int.1 hm
      · exact hu_int.2 hp
    have hnot2 : ((usOf u)[idx]'hidx, u) ∉ bdryDir := fun hb => by
      rcases (hBdryDirEndpoints _ _ hb).2 with hm | hp
      · exact hu_int.1 hm
      · exact hu_int.2 hp
    exact hChainIntSpec u _ hdir hnot1 hnot2 b

  have hFanBdryChains : ∀ (u : Fin N₂) (b : Bool),
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u ((usOf u)[i.val]'i.isLt) b
          (tChainInt u ((usOf u)[i.val]'i.isLt) b) (wChainInt u ((usOf u)[i.val]'i.isLt) b)) ∧
      (∀ h0 : 0 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[0]'h0) b
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)) ∧
      (∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[(usOf u).length - 1]'hL) b
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)) := by
    intro u b hu_bdry
    rcases (hFanLink u).2.2.2 with ⟨h1, h2, _⟩ | ⟨_, hmid_int, hend0, hendL, _⟩
    · exfalso; rcases hu_bdry with hm | hp <;> [exact h1 hm; exact h2 hp]
    refine ⟨fun i hi0 hiL => ?_, fun h0 => hChainBdrySpec u _ (hend0 h0) b,
      fun hL => hChainBdrySpec u _ (hendL hL) b⟩
    have hv_int := hmid_int i hi0 hiL
    have hi_lt : i.val + 1 < (usOf u).length := by have := i.isLt; omega
    have hdir := (hTriLiftGivesDirEdge u i (Or.inr hi_lt)).1
    have hnot1 : (u, (usOf u)[i.val]'i.isLt) ∉ bdryDir := fun hb => by
      rcases (hBdryDirEndpoints _ _ hb).2 with hm | hp
      · exact hv_int.1 hm
      · exact hv_int.2 hp
    have hnot2 : ((usOf u)[i.val]'i.isLt, u) ∉ bdryDir := fun hb => by
      rcases (hBdryDirEndpoints _ _ hb).1 with hm | hp
      · exact hv_int.1 hm
      · exact hv_int.2 hp
    exact hChainIntSpec u _ hdir hnot1 hnot2 b

  have hLidPack : ∀ (u : Fin N₂) (b : Bool),
      ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → ∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
        ∃! bChain : List (Fin K'.n),
          IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0) ((usOf u)[(usOf u).length - 1]'hL) b bChain) ∧
      ∃ cyc_lid : List (Fin (cut2cSdCard K')),
        IsCombDisk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) ∧
        IsBdryCycleWalk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) cyc_lid ∧
        (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
            (List.finRange (usOf u).length).flatMap (fun i =>
              let v := (usOf u)[i.val]'i.isLt
              (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ∧
        (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length, ∀ bChain : List (Fin K'.n),
          (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0) ((usOf u)[(usOf u).length - 1]'hL) b bChain →
          (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
            (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[0]'h0))
              (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)).dropLast ++
            ((List.finRange ((usOf u).length - 2)).flatMap (fun i =>
              let v := (usOf u)[i.val + 1]'(by omega)
              (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ++
            (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[(usOf u).length - 1]'hL))
              (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
              (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)).reverse ++
            cut2cBdryArcRimSimps (vMap u) bChain) ∧
        cut2cSdWeightedIncl K' h' c₁ δ C'₂ '' surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) =
          cut2cLocalLidSet K' h' c₁ δ vMap u b ∧
        Set.InjOn (cut2cSdWeightedIncl K' h' c₁ δ C'₂)
          (surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b)) :=
    fun u b => hLidAndArcAll u b (usOf u) (hFanLink u).1 (hFanLink u).2.1 (hFanLink u).2.2.1
      (hFanLink u).2.2.2 (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
      (hFanIntChains u b) (hFanBdryChains u b)

  obtain ⟨bChainOf, hbChainSpec⟩ :
      ∃ bChainOf : Fin N₂ → Bool → List (Fin K'.n),
        ∀ (u : Fin N₂) (b : Bool), (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          ∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
          IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0)
            ((usOf u)[(usOf u).length - 1]'hL) b (bChainOf u b) := by
    refine ⟨fun u b => if hu : u ∈ cyc₂_m ∨ u ∈ cyc₂_p then
        Classical.choose ((hLidPack u b).1 hu
          (Nat.lt_of_lt_of_le (by decide : 0 < 3) (hFanLink u).1)
          (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) (hFanLink u).1) Nat.one_pos)).exists
      else [], fun u b hu h0 hL => ?_⟩
    simp only [hu, ↓reduceDIte]
    exact Classical.choose_spec ((hLidPack u b).1 hu
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) (hFanLink u).1)
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 3) (hFanLink u).1) Nat.one_pos)).exists

  have hCupAll := fun (u : Fin N₂) (b : Bool) =>
    cut2c_slanted_cup_cone_bijection hCombDiskParam W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext
      X₁ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
      usOf shOf mBotZ pVertZ qCtrOf tChainInt wChainInt tChainBdry wChainBdry bChainOf
      hExc hStarSys hFlagUniq u b
      ⟨hFanIntChains u b, fun hu =>
        ⟨(hFanBdryChains u b hu).1, (hFanBdryChains u b hu).2.1, (hFanBdryChains u b hu).2.2,
         hbChainSpec u b hu⟩⟩
      (by
        obtain ⟨cyc_lid, h1, h2, h3, h4, h5, h6⟩ := (hLidPack u b).2
        exact ⟨cyc_lid, h1, h2, h3, fun h0 hL hu => h4 h0 hL (bChainOf u b) hu (hbChainSpec u b hu h0 hL), h5, h6⟩)

  obtain ⟨Ψ_cup, cupTets, hCup⟩ :
      ∃ (Ψ_cup : Fin N₂ → Bool → R3 → (Fin K'.n → ℝ)) (cupTets : Fin N₂ → Bool → List Tet3),
        ∀ (u : Fin N₂) (b : Bool),
          IsCut2CCupWitness K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ cyc₂_m cyc₂_p vMap pFund
            (usOf u) (QOf u) (fun v => mBotZ u v b)
            (fun v => tChainInt u v b) (fun v => wChainInt u v b)
            (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
            u b (Ψ_cup u b) (cupTets u b) :=
    ⟨fun u b => Classical.choose (hCupAll u b),
     fun u b => Classical.choose (Classical.choose_spec (hCupAll u b)),
     fun u b => Classical.choose_spec (Classical.choose_spec (hCupAll u b))⟩

  let CylOf : Fin N₂ → Bool → Set R3 := fun u b =>
    cut2cSlantedCupModelSet (pFund u) (usOf u) (QOf u) (fun v => mBotZ u v b)
      (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p))

  
  have hAltFlatGet : ∀ {α : Type} (L : List (α × α)),
      ((L.flatMap (fun p => [p.1, p.2])).length = 2 * L.length) ∧
      (∀ r : ℕ, ∀ hr : r < L.length,
        ∀ h0 : 2 * r < (L.flatMap (fun p => [p.1, p.2])).length,
        ∀ h1 : 2 * r + 1 < (L.flatMap (fun p => [p.1, p.2])).length,
          (L.flatMap (fun p => [p.1, p.2]))[2 * r]'h0 = (L[r]'hr).1 ∧
          (L.flatMap (fun p => [p.1, p.2]))[2 * r + 1]'h1 = (L[r]'hr).2) := by
    intro α L
    induction L with
    | nil => exact ⟨by simp, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | cons hd tl ih =>
      obtain ⟨hlen, hget⟩ := ih
      refine ⟨by simp [List.flatMap_cons, hlen]; omega, fun r hr h0 h1 => ?_⟩
      cases r with
      | zero => simp [List.flatMap_cons]
      | succ r' =>
        have hr' : r' < tl.length := Nat.lt_of_succ_lt_succ hr
        have hpair := hget r' hr' (by omega) (by omega)
        have heq0 : (hd.1 :: hd.2 :: tl.flatMap (fun p => [p.1, p.2]))[2 * r' + 2]'(by
            simpa [Nat.mul_add] using h0) =
            (tl.flatMap (fun p => [p.1, p.2]))[2 * r']'(by omega) := rfl
        have heq1 : (hd.1 :: hd.2 :: tl.flatMap (fun p => [p.1, p.2]))[(2 * r' + 1) + 2]'(by
            have : (2 * r' + 1) + 2 = 2 * (r' + 1) + 1 := by omega
            simpa [this] using h1) =
            (tl.flatMap (fun p => [p.1, p.2]))[2 * r' + 1]'(by omega) := rfl
        exact ⟨by have hidx : 2 * (r' + 1) = 2 * r' + 2 := by omega
                  simpa [List.flatMap_cons, hidx] using heq0.trans hpair.1,
               by have hidx : 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 := by omega
                  simpa [List.flatMap_cons, hidx] using heq1.trans hpair.2⟩

  have hIntRimSimpsRev : ∀ (v_u v_v : Fin K'.n)
      (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChain : List (Fin K'.n)),
      wChain.length + 1 = tChain.length →
      (cut2cIntEdgeRimSimps v_u v_v tChain wChain).length = 2 * wChain.length + 1 ∧
      cut2cIntEdgeRimSimps v_v v_u tChain.reverse wChain.reverse =
        (cut2cIntEdgeRimSimps v_u v_v tChain wChain).reverse := by
    have haux : ∀ (u₀ v₀ : Fin K'.n)
        (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wC : List (Fin K'.n)),
        wC.length + 1 = tC.length →
        let R := cut2cIntEdgeRimSimps u₀ v₀ tC wC
        R.length = 2 * wC.length + 1 ∧
        (∀ r : ℕ, ∀ hr : r < tC.length, ∀ h2r : 2 * r < R.length,
          R[2 * r]'h2r = zhTetFinset (tC[r]'hr)) ∧
        (∀ r : ℕ, ∀ hr : r < wC.length, ∀ h2r1 : 2 * r + 1 < R.length,
          R[2 * r + 1]'h2r1 = ({u₀, v₀, wC[r]'hr} : Finset (Fin K'.n))) := by
      intro u₀ v₀ tC wC htw
      let pairs : List (Finset (Fin K'.n) × Finset (Fin K'.n)) :=
        (List.finRange wC.length).map (fun r =>
          (zhTetFinset (tC.getD r.val (u₀, u₀, u₀, u₀)),
           ({u₀, v₀, wC[r.val]'r.isLt} : Finset (Fin K'.n))))
      have hpairs_len : pairs.length = wC.length := by simp [pairs]
      have hlast : tC.getLast? = some (tC[wC.length]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      obtain ⟨hflen, hfget⟩ := hAltFlatGet pairs
      have hR_eq : cut2cIntEdgeRimSimps u₀ v₀ tC wC =
          pairs.flatMap (fun p => [p.1, p.2]) ++ [zhTetFinset (tC[wC.length]'(by omega))] := by
        unfold cut2cIntEdgeRimSimps
        rw [show (List.finRange wC.length).flatMap (fun r =>
            let t_r := tC.getD r.val (u₀, u₀, u₀, u₀)
            [zhTetFinset t_r, ({u₀, v₀, wC[r.val]'r.isLt} : Finset (Fin K'.n))]) =
          pairs.flatMap (fun p => [p.1, p.2]) by simp [pairs, List.flatMap_map], hlast]
      refine ⟨?_, ?_, ?_⟩
      · rw [hR_eq, List.length_append, hflen, hpairs_len]; simp
      · intro r hr h2r
        simp only [hR_eq]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : r < wC.length + 1)) with hlt | rfl
        · rw [List.getElem_append_left (by omega)]
          rw [(hfget r (by omega) (by omega) (by omega)).1]
          have hp_eq : pairs[r]'(by omega) =
              (zhTetFinset (tC.getD r (u₀, u₀, u₀, u₀)),
               ({u₀, v₀, wC[r]'hlt} : Finset (Fin K'.n))) := by simp [pairs]
          rw [hp_eq]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        · rw [List.getElem_append_right (by omega)]
          simp [hflen, hpairs_len]
      · intro r hr h2r1
        simp only [hR_eq]
        rw [List.getElem_append_left (by omega)]
        rw [(hfget r (by omega) (by omega) (by omega)).2]
        simp [pairs]
    intro v_u v_v tChain wChain hlen
    have h1 := haux v_u v_v tChain wChain hlen
    have hlen_rev : wChain.reverse.length + 1 = tChain.reverse.length := by simp [hlen]
    have h2 := haux v_v v_u tChain.reverse wChain.reverse hlen_rev
    refine ⟨h1.1, List.ext_getElem (by simp [h1.1, h2.1]) (fun k hk1 hk2 => ?_)⟩
    rw [List.getElem_reverse]
    have hR1_len : (cut2cIntEdgeRimSimps v_u v_v tChain wChain).length = 2 * wChain.length + 1 := h1.1
    have hR2_len : (cut2cIntEdgeRimSimps v_v v_u tChain.reverse wChain.reverse).length = 2 * wChain.length + 1 := by
      simpa using h2.1
    have ht_rev_len : tChain.reverse.length = tChain.length := List.length_reverse
    have hw_rev_len : wChain.reverse.length = wChain.length := List.length_reverse
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · have hr_t : r < tChain.reverse.length := by omega
      rw [h2.2.1 r hr_t hk1]
      have hidx : (cut2cIntEdgeRimSimps v_u v_v tChain wChain).length - 1 - 2 * r =
          2 * (wChain.length - r) := by omega
      simp only [hidx]
      rw [h1.2.1 (wChain.length - r) (by omega) (by omega), List.getElem_reverse]
      congr 2; omega
    · have hr_w : r < wChain.reverse.length := by omega
      rw [h2.2.2 r hr_w hk1]
      have hidx : (cut2cIntEdgeRimSimps v_u v_v tChain wChain).length - 1 - (2 * r + 1) =
          2 * (wChain.length - 1 - r) + 1 := by omega
      simp only [hidx]
      rw [h1.2.2 (wChain.length - 1 - r) (by omega) (by omega), List.getElem_reverse]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
             fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

  have hBdryRimSimpsSymm : ∀ (v_u v_v : Fin K'.n)
      (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChain : List (Fin K'.n)),
      (∀ r : Fin wChain.length, r.val < tChain.length) →
      cut2cBdryEdgeRimSimps v_v v_u tChain wChain =
        cut2cBdryEdgeRimSimps v_u v_v tChain wChain := by
    intro v_u v_v tChain wChain hlt
    unfold cut2cBdryEdgeRimSimps
    congr 1; funext r
    have hr := hlt r
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    congr 1
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
           fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

  
  have hUniqueTriOfDirEdge : ∀ (τ₁ τ₂ : CombTri N₂) (a c : Fin N₂),
      τ₁ ∈ tris₂ → τ₂ ∈ tris₂ →
      (a, c) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
      (a, c) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
      τ₁ = τ₂ := by
    have hgen : ∀ (L : List (CombTri N₂)) (τ₁ τ₂ : CombTri N₂) (a c : Fin N₂),
        (combDirEdges L).Nodup → τ₁ ∈ L → τ₂ ∈ L →
        (a, c) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
        (a, c) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] → τ₁ = τ₂ := by
      intro L; induction L with
      | nil => intro _ _ _ _ _ h1; cases h1
      | cons hd tl ih =>
        intro τ₁ τ₂ a c hnd h1 h2 he1 he2
        simp only [combDirEdges, List.flatMap_cons] at hnd
        have hdisj := (List.nodup_append.mp hnd).2.2
        have hnd_tl := (List.nodup_append.mp hnd).2.1
        rcases List.mem_cons.mp h1 with rfl | h1_tl
        · rcases List.mem_cons.mp h2 with rfl | h2_tl
          · rfl
          · exfalso; exact hdisj (a, c) he1 (a, c) (List.mem_flatMap.mpr ⟨τ₂, h2_tl, he2⟩) rfl
        · rcases List.mem_cons.mp h2 with rfl | h2_tl
          · exfalso; exact hdisj (a, c) he2 (a, c) (List.mem_flatMap.mpr ⟨τ₁, h1_tl, he1⟩) rfl
          · exact ih τ₁ τ₂ a c hnd_tl h1_tl h2_tl he1 he2
    exact fun τ₁ τ₂ a c h1 h2 he1 he2 => hgen tris₂ τ₁ τ₂ a c hDirEdgesNodup h1 h2 he1 he2

  have hLiftTriMatch : ∀ (τ : CombTri N₂) (k : ℤ) (a b c : Fin N₂)
      (pa pb pc : ℝ × ℝ) (ka kb kc : ℤ),
      a ≠ b → b ≠ c → c ≠ a →
      pa = cut2eAddZ1 (pFund a) ka → pb = cut2eAddZ1 (pFund b) kb → pc = cut2eAddZ1 (pFund c) kc →
      (a, b, c) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
      tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {pa, pb, pc} →
      ((a = τ.1 ∧ b = τ.2.1 ∧ c = τ.2.2 ∧
          pa = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).1 ∧
          pb = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.1 ∧
          pc = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.2) ∨
       (a = τ.2.1 ∧ b = τ.2.2 ∧ c = τ.1 ∧
          pa = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.1 ∧
          pb = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.2 ∧
          pc = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).1) ∨
       (a = τ.2.2 ∧ b = τ.1 ∧ c = τ.2.1 ∧
          pa = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.2 ∧
          pb = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).1 ∧
          pc = (cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.1)) := by
    intro τ k a b c pa pb pc ka kb kc hab hbc hca hpa hpb hpc hcyc hverts
    let T := cut2eLiftTri2D pFund sh₁ sh₂ τ k
    have hT1_mem : T.1 ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) := hverts ▸ Or.inl rfl
    have hT2_mem : T.2.1 ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) := hverts ▸ Or.inr (Or.inl rfl)
    have hT3_mem : T.2.2 ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) := hverts ▸ Or.inr (Or.inr rfl)
    have hpin : ∀ (x : Fin N₂) (kx : ℤ) (pt : ℝ × ℝ),
        pt = cut2eAddZ1 (pFund x) kx → pt ∈ ({pa, pb, pc} : Set (ℝ × ℝ)) →
        (x = a → pt = pa) ∧ (x = b → pt = pb) ∧ (x = c → pt = pc) := by
      intro x kx pt hpt hmem
      refine ⟨fun hxa => ?_, fun hxb => ?_, fun hxc => ?_⟩
      · rcases hmem with rfl | rfl | rfl
        · rfl
        · exfalso; exact hab (hxa.symm.trans (hLiftInj x b kx kb (hpt.symm.trans hpb)).1)
        · exfalso; exact hca.symm (hxa.symm.trans (hLiftInj x c kx kc (hpt.symm.trans hpc)).1)
      · rcases hmem with rfl | rfl | rfl
        · exfalso; exact hab ((hLiftInj x a kx ka (hpt.symm.trans hpa)).1.symm.trans hxb)
        · rfl
        · exfalso; exact hbc (hxb.symm.trans (hLiftInj x c kx kc (hpt.symm.trans hpc)).1)
      · rcases hmem with rfl | rfl | rfl
        · exfalso; exact hca (hxc.symm.trans (hLiftInj x a kx ka (hpt.symm.trans hpa)).1)
        · exfalso; exact hbc ((hLiftInj x b kx kb (hpt.symm.trans hpb)).1.symm.trans hxc)
        · rfl
    have hp1 := hpin τ.1 k T.1 rfl hT1_mem
    have hp2 := hpin τ.2.1 (sh₁ τ + k) T.2.1 rfl hT2_mem
    have hp3 := hpin τ.2.2 (sh₂ τ + k) T.2.2 rfl hT3_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc
    rcases hcyc with h1 | h2 | h3
    · obtain ⟨ha, hb, hc⟩ := hTriEq h1
      exact Or.inl ⟨ha, hb, hc, (hp1.1 ha.symm).symm, (hp2.2.1 hb.symm).symm, (hp3.2.2 hc.symm).symm⟩
    · obtain ⟨ha, hb, hc⟩ := hTriEq h2
      exact Or.inr (Or.inl ⟨ha, hb, hc, (hp2.1 ha.symm).symm, (hp3.2.1 hb.symm).symm, (hp1.2.2 hc.symm).symm⟩)
    · obtain ⟨ha, hb, hc⟩ := hTriEq h3
      exact Or.inr (Or.inr ⟨ha, hb, hc, (hp3.1 ha.symm).symm, (hp1.2.1 hb.symm).symm, (hp2.2.2 hc.symm).symm⟩)

  
  have hLeftWallShift : ∀ (u₁ u₂ : Fin N₂) (i : Fin (usOf u₁).length) (j : Fin (usOf u₂).length)
      (b : Bool) (τ s : ℝ),
      ((u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p) ∨ i.val + 1 < (usOf u₁).length) →
      (usOf u₁)[i.val]'i.isLt = u₂ →
      (usOf u₂)[j.val]'j.isLt = u₁ →
      shOf u₂ j = -(shOf u₁ i) →
      τ ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
      let next₁ := (i.val + 1) % (usOf u₁).length
      let prev₂ := (j.val + (usOf u₂).length - 1) % (usOf u₂).length
      let B₁ := (QOf u₁)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (hQlen u₁).symm)
      let C₁ := (QOf u₁)[next₁]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hQlen u₁).symm)
      let A₂ := (QOf u₂)[prev₂]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) (hQlen u₂).symm)
      let B₂ := (QOf u₂)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (hQlen u₂).symm)
      let m0₁ := cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u₁ + (1 / 2 : ℝ) • B₁)
      let m1₁ := cut2cMkColPt 1 (((pFund u₁).1 + B₁.1) / 2, mBotZ u₁ u₂ b)
      let cL₁ := (1 / 3 : ℝ) • pFund u₁ + (1 / 3 : ℝ) • B₁ + (1 / 3 : ℝ) • C₁
      let m0₂ := cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u₂ + (1 / 2 : ℝ) • B₂)
      let m1₂ := cut2cMkColPt 1 (((pFund u₂).1 + B₂.1) / 2, mBotZ u₂ u₁ b)
      let cR₂ := (1 / 3 : ℝ) • pFund u₂ + (1 / 3 : ℝ) • A₂ + (1 / 3 : ℝ) • B₂
      let ptL := if hsτ : s ≤ τ then (1 - τ) • m0₁ + (τ - s) • m1₁ + s • cut2cMkColPt 1 cL₁
        else (1 - s) • m0₁ + (s - τ) • cut2cMkColPt 0 cL₁ + τ • cut2cMkColPt 1 cL₁
      let ptR₂ := if hsτ : s ≤ τ then (1 - τ) • m0₂ + (τ - s) • m1₂ + s • cut2cMkColPt 1 cR₂
        else (1 - s) • m0₂ + (s - τ) • cut2cMkColPt 0 cR₂ + τ • cut2cMkColPt 1 cR₂
      ((u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p) ∨ 0 < j.val) ∧
      ptL ∈ CylOf u₁ b ∧
      cut2cShiftZ (-(shOf u₁ i)) ptL = ptR₂ ∧
      cut2cShiftZ (-(shOf u₁ i)) ptL ∈ CylOf u₂ b ∧
      Ψ_cup u₁ b ptL = Ψ_cup u₂ b (cut2cShiftZ (-(shOf u₁ i)) ptL) := by
    intro u₁ u₂ i j b τ s hcond₁ hi_eq hj_eq hsh_inv hτ hs
      next₁ prev₂ B₁ C₁ A₂ B₂ m0₁ m1₁ cL₁ m0₂ m1₂ cR₂ ptL ptR₂
    have huv_dir : (u₁, u₂) ∈ combDirEdges tris₂ := by
      rw [← hi_eq]; exact (hTriLiftGivesDirEdge u₁ i hcond₁).1
    have hcond₂_R : (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p) ∨ 0 < j.val := by
      by_cases hu2_int : u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p
      · exact Or.inl hu2_int
      · right
        by_contra hj0_not
        have hj0 : j.val = 0 := by omega
        have hk₂ : 3 ≤ (usOf u₂).length := (hFanLink u₂).1
        have h0_lt₂ : 0 < (usOf u₂).length := by omega
        have hu2_bdry : u₂ ∈ cyc₂_m ∨ u₂ ∈ cyc₂_p := by
          by_cases hm : u₂ ∈ cyc₂_m
          · exact Or.inl hm
          · exact Or.inr (Classical.byContradiction fun hp => hu2_int ⟨hm, hp⟩)
        rcases (hFanLink u₂).2.2.2 with ⟨h1, h2, _⟩ | ⟨_, _, hend0, _, _⟩
        · exfalso; rcases hu2_bdry with hm | hp <;> [exact h1 hm; exact h2 hp]
        have hbdry0 := hend0 h0_lt₂
        have hj_get : (usOf u₂)[0]'h0_lt₂ = u₁ := by simpa [hj0] using hj_eq
        rw [hj_get] at hbdry0
        have hvu_dir : (u₂, u₁) ∈ combDirEdges tris₂ := by
          have hj_lt : j.val + 1 < (usOf u₂).length := by omega
          have hd := (hTriLiftGivesDirEdge u₂ j (Or.inr hj_lt)).1
          rwa [hj_eq] at hd
        rcases hbdry0 with hb1 | hb2
        · exact (hBdryDirOneWay _ hb1).2 huv_dir
        · exact (hBdryDirOneWay _ hb2).2 hvu_dir
    have hn₁ : next₁ < (usOf u₁).length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    have hp₂ : prev₂ < (usOf u₂).length := Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
    have hprev₂_cond : (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p) ∨ prev₂ + 1 < (usOf u₂).length := by
      rcases hcond₂_R with hu2_int | hj_pos
      · exact Or.inl hu2_int
      · right
        have hmod : prev₂ = j.val - 1 := by
          dsimp [prev₂]
          have hadd : j.val + (usOf u₂).length - 1 = (j.val - 1) + (usOf u₂).length := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
        have := j.isLt; omega
    have hprev_succ : (prev₂ + 1) % (usOf u₂).length = j.val := by
      dsimp [prev₂]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hk₂ := (hFanLink u₂).1
      have hadd : j.val + (usOf u₂).length - 1 + 1 = j.val + (usOf u₂).length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    obtain ⟨_, τ₁, hτ₁, k₁, hcyc₁, hverts₁⟩ := hFanTriLift u₁ i hcond₁
    obtain ⟨_, τ₂, hτ₂, k₂, hcyc₂, hverts₂⟩ := hFanTriLift u₂ ⟨prev₂, hp₂⟩ hprev₂_cond
    let y₁ := (usOf u₁)[next₁]'hn₁
    let y₂ := (usOf u₂)[prev₂]'hp₂
    have hu2_prev_succ : (usOf u₂)[(prev₂ + 1) % (usOf u₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)) = u₁ := by
      simpa [hprev_succ] using hj_eq
    have hcyc₁' : (u₁, u₂, y₁) ∈ [(τ₁.1, τ₁.2.1, τ₁.2.2), (τ₁.2.1, τ₁.2.2, τ₁.1), (τ₁.2.2, τ₁.1, τ₁.2.1)] := by
      rw [← hi_eq]; exact hcyc₁
    have hcyc₂' : (u₂, y₂, u₁) ∈ [(τ₂.1, τ₂.2.1, τ₂.2.2), (τ₂.2.1, τ₂.2.2, τ₂.1), (τ₂.2.2, τ₂.1, τ₂.2.1)] := by
      rw [← hu2_prev_succ]; exact hcyc₂
    have hedge₁ : (u₁, u₂) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc₁' ⊢
      rcases hcyc₁' with h | h | h
      · obtain ⟨rfl, rfl, _⟩ := hTriEq h; exact Or.inl rfl
      · obtain ⟨rfl, rfl, _⟩ := hTriEq h; exact Or.inr (Or.inl rfl)
      · obtain ⟨rfl, rfl, _⟩ := hTriEq h; exact Or.inr (Or.inr rfl)
    have hedge₂ : (u₁, u₂) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc₂' ⊢
      rcases hcyc₂' with h | h | h
      · obtain ⟨rfl, _, rfl⟩ := hTriEq h; exact Or.inr (Or.inr rfl)
      · obtain ⟨rfl, _, rfl⟩ := hTriEq h; exact Or.inl rfl
      · obtain ⟨rfl, _, rfl⟩ := hTriEq h; exact Or.inr (Or.inl rfl)
    have hτ_eq : τ₁ = τ₂ := hUniqueTriOfDirEdge τ₁ τ₂ u₁ u₂ hτ₁ hτ₂ hedge₁ hedge₂
    subst hτ_eq
    have hτ_dist := hTriVertsDist τ₁ hτ₁
    have hy_eq : y₁ = y₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc₁' hcyc₂'
      rcases hcyc₁' with h1 | h1 | h1 <;> rcases hcyc₂' with h2 | h2 | h2
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.2.symm
      · obtain ⟨_, _, hc1⟩ := hTriEq h1; obtain ⟨_, hc2, _⟩ := hTriEq h2
        exact hc1.trans hc2.symm
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.1
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.1
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.1.symm
      · obtain ⟨_, _, hc1⟩ := hTriEq h1; obtain ⟨_, hc2, _⟩ := hTriEq h2
        exact hc1.trans hc2.symm
      · obtain ⟨_, _, hc1⟩ := hTriEq h1; obtain ⟨_, hc2, _⟩ := hTriEq h2
        exact hc1.trans hc2.symm
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.2
      · obtain ⟨ha, _, _⟩ := hTriEq h1; obtain ⟨_, _, hc⟩ := hTriEq h2
        exact absurd (ha.symm.trans hc) hτ_dist.2.1.symm
    have hNotEqMem : ∀ {α : Type} {a c : α} {L : List α}, a ∉ L → c ∈ L → a ≠ c :=
      fun hna hc h => hna (h ▸ hc)
    have hu1_ne_u2 : u₁ ≠ u₂ := hNotEqMem (hFanLink u₁).2.2.1 (hi_eq ▸ List.getElem_mem _)
    have hu1_ne_y1 : u₁ ≠ y₁ := hNotEqMem (hFanLink u₁).2.2.1 (List.getElem_mem _)
    have hu2_ne_y1 : u₂ ≠ y₁ := by
      intro h
      have hidx_eq : i.val = next₁ :=
        (List.Nodup.getElem_inj_iff (hFanLink u₁).2.1).mp (hi_eq.trans h)
      dsimp [next₁] at hidx_eq
      have hk₁ := (hFanLink u₁).1
      by_cases hlast : i.val + 1 = (usOf u₁).length
      · rw [hlast, Nat.mod_self] at hidx_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega
    let sh := shOf u₁ i
    have hB1_val : B₁ = cut2eAddZ1 (pFund u₂) sh := by simp [B₁, QOf, hi_eq, sh]
    have hC1_val : C₁ = cut2eAddZ1 (pFund y₁) (shOf u₁ ⟨next₁, hn₁⟩) := by simp [C₁, QOf, y₁]
    have hA2_val : A₂ = cut2eAddZ1 (pFund y₁) (shOf u₂ ⟨prev₂, hp₂⟩) := by simp [A₂, QOf, ← hy_eq, y₂]
    have hB2_val : B₂ = cut2eAddZ1 (pFund u₁) (-sh) := by simp [B₂, QOf, hj_eq, hsh_inv, sh]
    have hC2_prev : cut2eAddZ1 (pFund ((usOf u₂)[(prev₂ + 1) % (usOf u₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂))))
        (shOf u₂ ⟨(prev₂ + 1) % (usOf u₂).length, Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)⟩) = B₂ := by
      have hj_fin : (⟨(prev₂ + 1) % (usOf u₂).length, Nat.mod_lt _ (Nat.zero_lt_of_lt hp₂)⟩ :
          Fin (usOf u₂).length) = j := Fin.ext hprev_succ
      rw [hj_fin]; simp [hprev_succ, B₂, QOf]
    have hverts₁' : tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁) = {pFund u₁, B₁, C₁} := by
      simpa [B₁, C₁, next₁, QOf] using hverts₁
    have hverts₂' : tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₂) = {pFund u₂, A₂, B₂} := by
      rw [← hC2_prev]; simpa [A₂, QOf] using hverts₂
    have hm1 := hLiftTriMatch τ₁ k₁ u₁ u₂ y₁
      (pFund u₁) B₁ C₁ 0 sh (shOf u₁ ⟨next₁, hn₁⟩)
      hu1_ne_u2 hu2_ne_y1 hu1_ne_y1.symm (hAddZ1_zero _).symm hB1_val hC1_val hcyc₁' hverts₁'
    have hm2 := hLiftTriMatch τ₁ k₂ u₂ y₁ u₁
      (pFund u₂) A₂ B₂ 0 (shOf u₂ ⟨prev₂, hp₂⟩) (-sh)
      hu2_ne_y1 hu1_ne_y1.symm hu1_ne_u2 (hAddZ1_zero _).symm hA2_val hB2_val
      (hy_eq ▸ hcyc₂') hverts₂'
    have hShiftRel : ∀ (τ : CombTri N₂) (μ₁ μ₂ d : ℤ), μ₂ = μ₁ + d →
        let T₁ := cut2eLiftTri2D pFund sh₁ sh₂ τ μ₁
        let T₂ := cut2eLiftTri2D pFund sh₁ sh₂ τ μ₂
        T₂.1 = cut2eAddZ1 T₁.1 d ∧ T₂.2.1 = cut2eAddZ1 T₁.2.1 d ∧ T₂.2.2 = cut2eAddZ1 T₁.2.2 d := by
      rintro τ μ₁ μ₂ d rfl
      refine ⟨?_, ?_, ?_⟩ <;> (dsimp [cut2eLiftTri2D]; ext <;> simp [cut2eAddZ1] <;> ring)
    have hA2_shift : A₂ = cut2eAddZ1 C₁ (-sh) := by
      rcases hm1 with ⟨_, hu2, _, _, hpB1, hpC1⟩ | ⟨_, hu2, _, _, hpB1, hpC1⟩ | ⟨_, hu2, _, _, hpB1, hpC1⟩
      · rcases hm2 with ⟨hbad, _⟩ | ⟨_, _, _, hp1, hp2, _⟩ | ⟨hbad, _⟩
        · exact absurd (hbad.symm.trans hu2) hτ_dist.1
        · have hk : k₂ = k₁ - sh := by
            have z1 := (hLiftInj _ _ _ _ (hpB1.symm.trans (by rw [hB1_val, hu2]))).2
            have z2 := (hLiftInj _ _ _ _ (hp1.symm.trans (by rw [hu2, hAddZ1_zero]))).2
            omega
          rw [hp2, hpC1]; exact (hShiftRel τ₁ k₁ k₂ (-sh) (by omega)).2.2
        · exact absurd (hu2.symm.trans hbad) hτ_dist.2.1
      · rcases hm2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, _, hp1, hp2, _⟩
        · exact absurd (hu2.symm.trans hbad) hτ_dist.2.2
        · exact absurd (hbad.symm.trans hu2) hτ_dist.2.1
        · have hk : k₂ = k₁ - sh := by
            have z1 := (hLiftInj _ _ _ _ (hpB1.symm.trans (by rw [hB1_val, hu2]))).2
            have z2 := (hLiftInj _ _ _ _ (hp1.symm.trans (by rw [hu2, hAddZ1_zero]))).2
            omega
          rw [hp2, hpC1]; exact (hShiftRel τ₁ k₁ k₂ (-sh) (by omega)).1
      · rcases hm2 with ⟨_, _, _, hp1, hp2, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
        · have hk : k₂ = k₁ - sh := by
            have z1 := (hLiftInj _ _ _ _ (hpB1.symm.trans (by rw [hB1_val, hu2]))).2
            have z2 := (hLiftInj _ _ _ _ (hp1.symm.trans (by rw [hu2, hAddZ1_zero]))).2
            omega
          rw [hp2, hpC1]; exact (hShiftRel τ₁ k₁ k₂ (-sh) (by omega)).2.1
        · exact absurd (hu2.symm.trans hbad) hτ_dist.1
        · exact absurd (hbad.symm.trans hu2) hτ_dist.2.2
    
    have hmBot_shift : mBotZ u₂ u₁ b = mBotZ u₁ u₂ b - (sh : ℝ) := by
      by_cases hbdry_e : (u₁, u₂) ∈ bdryDir ∨ (u₂, u₁) ∈ bdryDir
      · have hm_raw := (hmBotZProps u₁ i b).1
        have hm : mBotZ ((usOf u₁)[i.val]'i.isLt) u₁ b = mBotZ u₁ ((usOf u₁)[i.val]'i.isLt) b - (shOf u₁ i : ℝ) :=
          (hm_raw (by rwa [hi_eq])).2.1
        rwa [hi_eq] at hm
      · push_neg at hbdry_e
        have hm₁ : mBotZ u₁ ((usOf u₁)[i.val]'i.isLt) b =
            ((pFund u₁).2 + (cut2eAddZ1 (pFund ((usOf u₁)[i.val]'i.isLt)) (shOf u₁ i)).2) / 2 :=
          (hmBotZProps u₁ i b).2 (by rwa [hi_eq])
        have hm₂ : mBotZ u₂ ((usOf u₂)[j.val]'j.isLt) b =
            ((pFund u₂).2 + (cut2eAddZ1 (pFund ((usOf u₂)[j.val]'j.isLt)) (shOf u₂ j)).2) / 2 :=
          (hmBotZProps u₂ j b).2 (by rw [hj_eq]; exact ⟨hbdry_e.2, hbdry_e.1⟩)
        rw [hi_eq] at hm₁
        rw [hj_eq, hsh_inv] at hm₂
        rw [hm₁, hm₂]
        simp [cut2eAddZ1, sh]; ring
    
    have hm0_sh : cut2cShiftZ (-sh) m0₁ = m0₂ := by
      ext r; fin_cases r <;> simp [m0₁, m0₂, hB1_val, hB2_val, cut2cShiftZ, cut2cMkColPt,
        cut2eAddZ1, BraidClosure.mkR3] <;> ring
    have hm1_sh : cut2cShiftZ (-sh) m1₁ = m1₂ := by
      ext r; fin_cases r <;> simp [m1₁, m1₂, hB1_val, hB2_val, hmBot_shift, cut2cShiftZ,
        cut2cMkColPt, cut2eAddZ1, BraidClosure.mkR3] <;> ring
    have hc_sh : ∀ τ₀ : ℝ, cut2cShiftZ (-sh) (cut2cMkColPt τ₀ cL₁) = cut2cMkColPt τ₀ cR₂ := by
      intro τ₀
      ext r; fin_cases r <;> simp [cL₁, cR₂, hB1_val, hB2_val, hA2_shift, cut2cShiftZ,
        cut2cMkColPt, cut2eAddZ1, BraidClosure.mkR3] <;> ring
    have hAffShift : ∀ (a₁ a₂ a₃ : ℝ) (P₁ P₂ P₃ : R3), a₁ + a₂ + a₃ = 1 →
        cut2cShiftZ (-sh) (a₁ • P₁ + a₂ • P₂ + a₃ • P₃) =
          a₁ • cut2cShiftZ (-sh) P₁ + a₂ • cut2cShiftZ (-sh) P₂ + a₃ • cut2cShiftZ (-sh) P₃ := by
      intro a₁ a₂ a₃ P₁ P₂ P₃ hsum
      ext r; fin_cases r
      · simp [cut2cShiftZ, BraidClosure.mkR3]
      · simp [cut2cShiftZ, BraidClosure.mkR3]
      · simp only [cut2cShiftZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2]
        calc a₁ * P₁ 2 + a₂ * P₂ 2 + a₃ * P₃ 2 + ↑(-sh)
            = a₁ * P₁ 2 + a₂ * P₂ 2 + a₃ * P₃ 2 + (a₁ + a₂ + a₃) * ↑(-sh) := by rw [hsum]; ring
          _ = a₁ * (P₁ 2 + ↑(-sh)) + a₂ * (P₂ 2 + ↑(-sh)) + a₃ * (P₃ 2 + ↑(-sh)) := by ring
    have hpt_shift : cut2cShiftZ (-sh) ptL = ptR₂ := by
      dsimp only [ptL, ptR₂]
      by_cases hsτ : s ≤ τ
      · simp only [hsτ, ↓reduceDIte]
        rw [hAffShift _ _ _ _ _ _ (by ring), hm0_sh, hm1_sh, hc_sh 1]
      · simp only [hsτ, ↓reduceDIte]
        rw [hAffShift _ _ _ _ _ _ (by ring), hm0_sh, hc_sh 0, hc_sh 1]
    
    let isInt₁ := decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)
    let isInt₂ := decide (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p)
    have hBdryIff₁ : (isInt₁ = false ∧ i.val = 0) ↔ ((u₁, u₂) ∈ bdryDir ∨ (u₂, u₁) ∈ bdryDir) := by
      constructor
      · rintro ⟨hf, hi0⟩
        have hnot_int : ¬ (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p) := decide_eq_false_iff_not.mp hf
        have hu1_bdry : u₁ ∈ cyc₂_m ∨ u₁ ∈ cyc₂_p := by
          by_cases hm : u₁ ∈ cyc₂_m
          · exact Or.inl hm
          · exact Or.inr (Classical.byContradiction fun hp => hnot_int ⟨hm, hp⟩)
        rcases (hFanLink u₁).2.2.2 with ⟨h1, h2, _⟩ | ⟨_, _, hend0, _, _⟩
        · exfalso; rcases hu1_bdry with hm | hp <;> [exact h1 hm; exact h2 hp]
        have h0 : 0 < (usOf u₁).length := by have := (hFanLink u₁).1; omega
        have hi_get : (usOf u₁)[0]'h0 = u₂ := by simpa [hi0] using hi_eq
        have hend := hend0 h0; rwa [hi_get] at hend
      · intro hbdry
        have hu1_bdry : u₁ ∈ cyc₂_m ∨ u₁ ∈ cyc₂_p := by
          rcases hbdry with hb | hb
          · exact (hBdryDirEndpoints _ _ hb).1
          · exact (hBdryDirEndpoints _ _ hb).2
        have hf : isInt₁ = false := decide_eq_false (fun ⟨hm, hp⟩ => hu1_bdry.elim hm hp)
        refine ⟨hf, ?_⟩
        by_contra hi_pos
        have hp_lt : i.val - 1 + 1 < (usOf u₁).length := by have := i.isLt; omega
        have hp_idx : i.val - 1 < (usOf u₁).length := by omega
        have hrev_dir := (hTriLiftGivesDirEdge u₁ ⟨i.val - 1, hp_idx⟩ (Or.inr hp_lt)).2
        have hmod : (i.val - 1 + 1) % (usOf u₁).length = i.val := by
          rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hget : (usOf u₁)[(i.val - 1 + 1) % (usOf u₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp_idx)) = u₂ := by
          simpa [hmod] using hi_eq
        rw [hget] at hrev_dir
        rcases hbdry with hb | hb
        · exact (hBdryDirOneWay _ hb).2 hrev_dir
        · exact (hBdryDirOneWay _ hb).2 huv_dir
    have hBdryIff₂ : (isInt₂ = false ∧ j.val = (usOf u₂).length - 1) ↔
        ((u₁, u₂) ∈ bdryDir ∨ (u₂, u₁) ∈ bdryDir) := by
      constructor
      · rintro ⟨hf, hjL⟩
        have hnot_int : ¬ (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p) := decide_eq_false_iff_not.mp hf
        have hu2_bdry : u₂ ∈ cyc₂_m ∨ u₂ ∈ cyc₂_p := by
          by_cases hm : u₂ ∈ cyc₂_m
          · exact Or.inl hm
          · exact Or.inr (Classical.byContradiction fun hp => hnot_int ⟨hm, hp⟩)
        rcases (hFanLink u₂).2.2.2 with ⟨h1, h2, _⟩ | ⟨_, _, _, hendL, _⟩
        · exfalso; rcases hu2_bdry with hm | hp <;> [exact h1 hm; exact h2 hp]
        have hL : (usOf u₂).length - 1 < (usOf u₂).length := by have := (hFanLink u₂).1; omega
        have hj_get : (usOf u₂)[(usOf u₂).length - 1]'hL = u₁ := by simpa [hjL] using hj_eq
        have hend := hendL hL; rw [hj_get] at hend; exact hend.symm
      · intro hbdry
        have hu2_bdry : u₂ ∈ cyc₂_m ∨ u₂ ∈ cyc₂_p := by
          rcases hbdry with hb | hb
          · exact (hBdryDirEndpoints _ _ hb).2
          · exact (hBdryDirEndpoints _ _ hb).1
        have hf : isInt₂ = false := decide_eq_false (fun ⟨hm, hp⟩ => hu2_bdry.elim hm hp)
        refine ⟨hf, ?_⟩
        by_contra hj_notL
        have hj_lt : j.val + 1 < (usOf u₂).length := by have := j.isLt; omega
        have hvu_dir : (u₂, u₁) ∈ combDirEdges tris₂ := by
          rw [← hj_eq]; exact (hTriLiftGivesDirEdge u₂ j (Or.inr hj_lt)).1
        rcases hbdry with hb | hb
        · exact (hBdryDirOneWay _ hb).2 hvu_dir
        · exact (hBdryDirOneWay _ hb).2 huv_dir
    
    let rimL₁ := if isInt₁ = false ∧ i.val = 0 then
        cut2cBdryEdgeRimSimps (vMap u₁) (vMap u₂) (tChainBdry u₁ u₂ b) (wChainBdry u₁ u₂ b)
      else
        (cut2cIntEdgeRimSimps (vMap u₁) (vMap u₂) (tChainInt u₁ u₂ b) (wChainInt u₁ u₂ b)).drop
          (wChainInt u₁ u₂ b).length
    let rimR₂ := if isInt₂ = false ∧ j.val = (usOf u₂).length - 1 then
        cut2cBdryEdgeRimSimps (vMap u₂) (vMap u₁) (tChainBdry u₂ u₁ b) (wChainBdry u₂ u₁ b)
      else
        ((cut2cIntEdgeRimSimps (vMap u₂) (vMap u₁) (tChainInt u₂ u₁ b) (wChainInt u₂ u₁ b)).take
          ((wChainInt u₂ u₁ b).length + 1)).reverse
    have hRimEq : rimR₂ = rimL₁ := by
      by_cases hbdry : (u₁, u₂) ∈ bdryDir ∨ (u₂, u₁) ∈ bdryDir
      · have hc1 := hBdryIff₁.mpr hbdry
        have hc2 := hBdryIff₂.mpr hbdry
        simp only [rimL₁, rimR₂, hc1, hc2, and_self, ↓reduceIte]
        obtain ⟨ht_eq, hw_eq⟩ := hChainBdrySymm u₁ u₂ hbdry b
        rw [ht_eq, hw_eq]
        have hspec := hChainBdrySpec u₁ u₂ hbdry b
        exact hBdryRimSimpsSymm (vMap u₁) (vMap u₂) _ _ (fun r => hspec.2.1 ▸ r.isLt)
      · have hc1 : ¬ (isInt₁ = false ∧ i.val = 0) := fun h => hbdry (hBdryIff₁.mp h)
        have hc2 : ¬ (isInt₂ = false ∧ j.val = (usOf u₂).length - 1) := fun h => hbdry (hBdryIff₂.mp h)
        simp only [rimL₁, rimR₂, hc1, hc2, ↓reduceIte]
        push_neg at hbdry
        obtain ⟨ht_rev, hw_rev⟩ := hChainIntRev u₁ u₂ huv_dir hbdry.1 hbdry.2 b
        have hspec := hChainIntSpec u₁ u₂ huv_dir hbdry.1 hbdry.2 b
        obtain ⟨hRimLen, hRimRev⟩ := hIntRimSimpsRev (vMap u₁) (vMap u₂)
          (tChainInt u₁ u₂ b) (wChainInt u₁ u₂ b) hspec.2.2.2.2.1
        rw [ht_rev, hw_rev, List.length_reverse, hRimRev, List.take_reverse, List.reverse_reverse, hRimLen]
        congr 1; omega
    
    have hcond₁_bool : isInt₁ = true ∨ i.val + 1 < (usOf u₁).length := by
      rcases hcond₁ with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr h
    have hcond₂_bool : isInt₂ = true ∨ 0 < j.val := by
      rcases hcond₂_R with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr h
    have hWall₁ := ((hCup u₁ b).2.2.2.2.2.2.2.2.2.1 i (hQlen u₁) τ hτ s hs).2 hcond₁_bool
    have hWall₂ := ((hCup u₂ b).2.2.2.2.2.2.2.2.2.1 j (hQlen u₂) τ hτ s hs).1 hcond₂_bool
    have hWall₁_mem : ptL ∈ CylOf u₁ b := by
      dsimp only [CylOf]; rw [← (hCup u₁ b).1]
      by_cases hsτ : s ≤ τ <;>
        simpa [ptL, C'₂, hsτ, isInt₁, hi_eq, B₁, C₁, m0₁, m1₁, cL₁, next₁] using hWall₁.1
    have hWall₁_val : Ψ_cup u₁ b ptL =
        cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u₁, vMap u₂} {vMap u₁, vMap u₂, vMap y₁} rimL₁ τ s := by
      by_cases hsτ : s ≤ τ <;>
        simpa [ptL, C'₂, hsτ, isInt₁, hi_eq, B₁, C₁, m0₁, m1₁, cL₁, rimL₁, y₁, next₁] using hWall₁.2
    have hWall₂_mem : ptR₂ ∈ CylOf u₂ b := by
      dsimp only [CylOf]; rw [← (hCup u₂ b).1]
      by_cases hsτ : s ≤ τ <;>
        simpa [ptR₂, C'₂, hsτ, isInt₂, hj_eq, A₂, B₂, m0₂, m1₂, cR₂, prev₂] using hWall₂.1
    have hWall₂_val : Ψ_cup u₂ b ptR₂ =
        cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u₂, vMap u₁} {vMap u₂, vMap u₁, vMap y₂} rimR₂ τ s := by
      by_cases hsτ : s ≤ τ <;>
        simpa [ptR₂, C'₂, hsτ, isInt₂, hj_eq, A₂, B₂, m0₂, m1₂, cR₂, rimR₂, y₂, prev₂] using hWall₂.2
    have he_pair : ({vMap u₂, vMap u₁} : Finset (Fin K'.n)) = {vMap u₁, vMap u₂} := Finset.pair_comm _ _
    have hf_tri : ({vMap u₂, vMap u₁, vMap y₂} : Finset (Fin K'.n)) = {vMap u₁, vMap u₂, vMap y₁} := by
      rw [← hy_eq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
             fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩
    refine ⟨hcond₂_R, hWall₁_mem, hpt_shift, hpt_shift ▸ hWall₂_mem, ?_⟩
    rw [hpt_shift, hWall₁_val, hWall₂_val, he_pair, hf_tri, hRimEq]

  
  have hWallTriParam : ∀ (m_0 m_1 C_0 C_1 x : R3),
      x ∈ convexHull ℝ ({m_0, C_0, C_1} : Set R3) ∪ convexHull ℝ ({m_0, C_1, m_1} : Set R3) →
      ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        x = if hsτ : s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • C_1
            else (1 - s) • m_0 + (s - τ) • C_0 + τ • C_1 := by
    intro m_0 m_1 C_0 C_1 x hx
    have hConv3 : ∀ P₀ P₁ P₂ : R3,
        convexHull ℝ ({P₀, P₁, P₂} : Set R3) ⊆
          {z : R3 | ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧
            μ₀ + μ₁ + μ₂ = 1 ∧ z = μ₀ • P₀ + μ₁ • P₁ + μ₂ • P₂} := by
      intro P₀ P₁ P₂
      refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsa, rfl⟩
          z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsb, rfl⟩ w₁ w₂ hw₁ hw₂ hw
        refine ⟨w₁ * a₀ + w₂ * b₀, w₁ * a₁ + w₂ * b₁, w₁ * a₂ + w₂ * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext r; simp [PiLp.add_apply, PiLp.smul_apply]; ring
    rcases hx with hx1 | hx2
    · obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, rfl⟩ := hConv3 m_0 C_0 C_1 hx1
      refine ⟨μ₂, ⟨h2, by linarith⟩, μ₁ + μ₂, ⟨by linarith, by linarith⟩, ?_⟩
      by_cases hsτ : μ₁ + μ₂ ≤ μ₂
      · have hμ1_0 : μ₁ = 0 := by linarith
        simp only [hsτ, ↓reduceDIte]
        rw [hμ1_0, show 1 - μ₂ = μ₀ by linarith]
        simp
      · simp only [hsτ, ↓reduceDIte]
        rw [show 1 - (μ₁ + μ₂) = μ₀ by linarith, show μ₁ + μ₂ - μ₂ = μ₁ by ring]
    · obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, rfl⟩ := hConv3 m_0 C_1 m_1 hx2
      have hsτ : μ₁ ≤ μ₁ + μ₂ := by linarith
      refine ⟨μ₁ + μ₂, ⟨by linarith, by linarith⟩, μ₁, ⟨h1, by linarith⟩, ?_⟩
      simp only [hsτ, ↓reduceDIte]
      rw [show 1 - (μ₁ + μ₂) = μ₀ by linarith, show μ₁ + μ₂ - μ₁ = μ₂ by ring]
      abel

  have hWallShiftCompat : ∀ (u₁ : Fin N₂) (i : Fin (usOf u₁).length) (b : Bool) (x : R3),
      x ∈ cut2cDualWallSet (pFund u₁) (usOf u₁) (QOf u₁) (fun v => mBotZ u₁ v b)
            (decide (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p)) i (hQlen u₁) →
      let u₂ := (usOf u₁)[i.val]'i.isLt
      let sh := shOf u₁ i
      cut2cShiftZ (-sh) x ∈ CylOf u₂ b ∧
      Ψ_cup u₁ b x = Ψ_cup u₂ b (cut2cShiftZ (-sh) x) := by
    intro u₁ i b x hx u₂ sh
    obtain ⟨j, hj_eq, hsh_j⟩ := (hFanDistSymm u₁ i).2.2
    have hj_eq' : (usOf u₂)[j.val]'j.isLt = u₁ := hj_eq
    have hsh_j' : shOf u₂ j = -sh := hsh_j
    unfold cut2cDualWallSet at hx
    dsimp only at hx
    rcases hx with hxR | hxL
    · 
      split_ifs at hxR with hcondR₁
      swap; · cases hxR
      have hcond₁_prop : (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p) ∨ 0 < i.val := by
        rcases hcondR₁ with h | h
        · exact Or.inl (of_decide_eq_true h)
        · exact Or.inr h
      
      let prev₁ := (i.val + (usOf u₁).length - 1) % (usOf u₁).length
      have hp₁ : prev₁ < (usOf u₁).length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hprev₁_cond : (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p) ∨ prev₁ + 1 < (usOf u₁).length := by
        rcases hcond₁_prop with hu1_int | hi_pos
        · exact Or.inl hu1_int
        · right
          have hmod : prev₁ = i.val - 1 := by
            dsimp [prev₁]
            have hadd : i.val + (usOf u₁).length - 1 = (i.val - 1) + (usOf u₁).length := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          have := i.isLt; omega
      have hprev₁_succ : (prev₁ + 1) % (usOf u₁).length = i.val := by
        dsimp [prev₁]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hk₁ := (hFanLink u₁).1
        rw [show i.val + (usOf u₁).length - 1 + 1 = i.val + (usOf u₁).length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hvu_dir : (u₂, u₁) ∈ combDirEdges tris₂ := by
        have hd := (hTriLiftGivesDirEdge u₁ ⟨prev₁, hp₁⟩ hprev₁_cond).2
        have hget : (usOf u₁)[(prev₁ + 1) % (usOf u₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hp₁)) = u₂ := by
          simp [hprev₁_succ, u₂]
        rwa [hget] at hd
      have hcond₂_L : (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p) ∨ j.val + 1 < (usOf u₂).length := by
        by_cases hu2_int : u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p
        · exact Or.inl hu2_int
        · right
          by_contra hjL_not
          have hj_lt : j.val < (usOf u₂).length := j.isLt
          have hjL : j.val = (usOf u₂).length - 1 := by omega
          have hk₂ := (hFanLink u₂).1
          have hL_lt : (usOf u₂).length - 1 < (usOf u₂).length := by omega
          have hu2_bdry : u₂ ∈ cyc₂_m ∨ u₂ ∈ cyc₂_p := by
            by_cases hm : u₂ ∈ cyc₂_m
            · exact Or.inl hm
            · exact Or.inr (Classical.byContradiction fun hp => hu2_int ⟨hm, hp⟩)
          rcases (hFanLink u₂).2.2.2 with ⟨h1, h2, _⟩ | ⟨_, _, _, hendL, _⟩
          · exfalso; rcases hu2_bdry with hm | hp <;> [exact h1 hm; exact h2 hp]
          have hbdryL := hendL hL_lt
          have hj_get : (usOf u₂)[(usOf u₂).length - 1]'hL_lt = u₁ := by simpa [hjL] using hj_eq'
          rw [hj_get] at hbdryL
          have huv_dir : (u₁, u₂) ∈ combDirEdges tris₂ := by
            have hjm1_lt : j.val - 1 + 1 < (usOf u₂).length := by omega
            have hjm1 : j.val - 1 < (usOf u₂).length := by omega
            have hd := (hTriLiftGivesDirEdge u₂ ⟨j.val - 1, hjm1⟩ (Or.inr hjm1_lt)).2
            have hmod : (j.val - 1 + 1) % (usOf u₂).length = j.val := by
              rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
            have hget : (usOf u₂)[(j.val - 1 + 1) % (usOf u₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjm1)) = u₁ := by
              simpa [hmod] using hj_eq'
            rwa [hget] at hd
          rcases hbdryL with hb1 | hb2
          · exact (hBdryDirOneWay _ hb1).2 huv_dir
          · exact (hBdryDirOneWay _ hb2).2 hvu_dir
      obtain ⟨τ, hτ, s, hs, hx_param⟩ := hWallTriParam _ _ _ _ x hxR
      
      have hsh_i_inv : shOf u₁ i = -(shOf u₂ j) := by rw [hsh_j']; simp [sh]
      have hL2 := hLeftWallShift u₂ u₁ j i b τ s hcond₂_L hj_eq' rfl hsh_i_inv hτ hs
      
      let next₂ := (j.val + 1) % (usOf u₂).length
      let B₂ := (QOf u₂)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (hQlen u₂).symm)
      let C₂ := (QOf u₂)[next₂]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) (hQlen u₂).symm)
      let m0₂ := cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u₂ + (1 / 2 : ℝ) • B₂)
      let m1₂ := cut2cMkColPt 1 (((pFund u₂).1 + B₂.1) / 2, mBotZ u₂ u₁ b)
      let cL₂ := (1 / 3 : ℝ) • pFund u₂ + (1 / 3 : ℝ) • B₂ + (1 / 3 : ℝ) • C₂
      let ptL₂ := if hsτ : s ≤ τ then (1 - τ) • m0₂ + (τ - s) • m1₂ + s • cut2cMkColPt 1 cL₂
        else (1 - s) • m0₂ + (s - τ) • cut2cMkColPt 0 cL₂ + τ • cut2cMkColPt 1 cL₂
      obtain ⟨_, hptL₂_mem, hptL₂_shift, _, hptL₂_val⟩ := hL2
      have hsh_ptR₁ : cut2cShiftZ (-(shOf u₂ j)) ptL₂ = x := by
        rw [hptL₂_shift, hx_param]
      have hptL₂_eq : ptL₂ = cut2cShiftZ (-sh) x := by
        rw [← hsh_ptR₁, hsh_j', neg_neg, hShiftZ_add]; simp [hShiftZ_zero]
      exact ⟨hptL₂_eq ▸ hptL₂_mem, by rw [← hptL₂_eq, hptL₂_val, hsh_ptR₁]⟩
    · 
      split_ifs at hxL with hcondL₁
      swap; · cases hxL
      have hcond₁_prop : (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p) ∨ i.val + 1 < (usOf u₁).length := by
        rcases hcondL₁ with h | h
        · exact Or.inl (of_decide_eq_true h)
        · exact Or.inr h
      obtain ⟨τ, hτ, s, hs, hx_param⟩ := hWallTriParam _ _ _ _ x hxL
      obtain ⟨_, _, _, hsh_mem, hsh_val⟩ :=
        hLeftWallShift u₁ u₂ i j b τ s hcond₁_prop rfl hj_eq' hsh_j' hτ hs
      rw [hx_param]
      exact ⟨hsh_mem, hsh_val⟩

  
  have hPairCompat : ∀ (b : Bool) (u₁ u₂ : Fin N₂) (k₁ k₂ : ℤ) (x : R3),
      cut2cShiftZ (-k₁) x ∈ CylOf u₁ b →
      cut2cShiftZ (-k₂) x ∈ CylOf u₂ b →
      Ψ_cup u₁ b (cut2cShiftZ (-k₁) x) = Ψ_cup u₂ b (cut2cShiftZ (-k₂) x) := by
    intro b u₁ u₂ k₁ k₂ x hx₁ hx₂
    by_cases heq : (u₁, k₁) = (u₂, k₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; rfl
    · obtain ⟨i, hi_u2, hk2_eq, hx1_wall⟩ :=
        (hStarInter b u₁ u₂ k₁ k₂ heq).2 x hx₁ hx₂ (hQlen u₁)
      have hsh := (hWallShiftCompat u₁ i b (cut2cShiftZ (-k₁) x) hx1_wall).2
      subst hi_u2
      have hk_shift : cut2cShiftZ (-(shOf u₁ i)) (cut2cShiftZ (-k₁) x) = cut2cShiftZ (-k₂) x := by
        rw [hShiftZ_add, hk2_eq]; congr 1; omega
      rwa [hk_shift] at hsh

  have hCylBounds : ∀ (u : Fin N₂) (b : Bool) (y : R3),
      y ∈ CylOf u b → y 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ y 1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro u b y hy
    dsimp only [CylOf] at hy
    rw [← (hCup u b).1] at hy
    obtain ⟨T, hT, hyT⟩ := hy
    have hbnd := ((hCup u b).2.1 T hT).2 y hyT
    exact ⟨hbnd.1, hbnd.2.1⟩

  obtain ⟨Ψ_per, hΨ_per_eq⟩ :
      ∃ Ψ_per : Bool → R3 → (Fin K'.n → ℝ),
        ∀ (b : Bool) (x : R3) (u : Fin N₂) (k : ℤ),
          cut2cShiftZ (-k) x ∈ CylOf u b →
          Ψ_per b x = Ψ_cup u b (cut2cShiftZ (-k) x) := by
    refine ⟨fun b x => if hx : x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 then
        let u := Classical.choose (hStarCoverStrip b x hx.1 hx.2)
        let k := Classical.choose (Classical.choose_spec (hStarCoverStrip b x hx.1 hx.2))
        Ψ_cup u b (cut2cShiftZ (-k) x)
      else 0, fun b x u k hmem => ?_⟩
    have hbd := hCylBounds u b (cut2cShiftZ (-k) x) hmem
    have hx01 : x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [cut2cShiftZ, hMkR3_0, hMkR3_1] using hbd
    simp only [hx01, ↓reduceDIte]
    have hmem₀ : cut2cShiftZ (-(Classical.choose (Classical.choose_spec (hStarCoverStrip b x hx01.1 hx01.2)))) x ∈
        CylOf (Classical.choose (hStarCoverStrip b x hx01.1 hx01.2)) b :=
      Classical.choose_spec (Classical.choose_spec (hStarCoverStrip b x hx01.1 hx01.2))
    exact hPairCompat b _ u _ k x hmem₀ hmem

  have hΨ_per_periodic : ∀ (b : Bool) (x : R3) (m : ℤ),
      x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) → x 1 ∈ Set.Icc (0 : ℝ) 1 →
      Ψ_per b (cut2cShiftZ m x) = Ψ_per b x := by
    intro b x m hx0 hx1
    obtain ⟨u, k, hmem⟩ := hStarCoverStrip b x hx0 hx1
    have h1 := hΨ_per_eq b x u k hmem
    have hsh : cut2cShiftZ (-(k + m)) (cut2cShiftZ m x) = cut2cShiftZ (-k) x := by
      rw [hShiftZ_add]; congr 1; omega
    have h2 := hΨ_per_eq b (cut2cShiftZ m x) u (k + m) (hsh ▸ hmem)
    rw [h2, hsh, h1]

  
  have hCylZeroDecomp : ∀ (u : Fin N₂) (b : Bool) (y : R3),
      y ∈ CylOf u b → y 1 = 0 →
      (∀ b' : Bool, y ∈ CylOf u b') ∧
      ∃ (i : Fin (usOf u).length),
        (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ i.val + 1 < (usOf u).length) ∧
        ∃ (α₀ α₁ α₂ : ℝ), 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          y = cut2cMkColPt 0 (α₀ • pFund u +
            α₁ • ((QOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (hQlen u).symm)) +
            α₂ • ((QOf u)[(i.val + 1) % (usOf u).length]'
              (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hQlen u).symm))) := by
    intro u b y hy hy1
    obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hy
    dsimp only [CylOf, cut2cSlantedCupModelSet] at hi_mem
    split_ifs at hi_mem with hlen_i
    swap; · cases hi_mem
    have hConv4 : ∀ P₀ P₁ P₂ P₃ : R3,
        convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) ⊆
          {z : R3 | ∃ μ₀ μ₁ μ₂ μ₃ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧
            μ₀ + μ₁ + μ₂ + μ₃ = 1 ∧ z = μ₀ • P₀ + μ₁ • P₁ + μ₂ • P₂ + μ₃ • P₃} := by
      intro P₀ P₁ P₂ P₃
      refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl | rfl)
        · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro z₁ ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃, hsa, rfl⟩
          z₂ ⟨d₀, d₁, d₂, d₃, hd₀, hd₁, hd₂, hd₃, hsd, rfl⟩ w₁ w₂ hw₁ hw₂ hw
        refine ⟨w₁ * a₀ + w₂ * d₀, w₁ * a₁ + w₂ * d₁, w₁ * a₂ + w₂ * d₂, w₁ * a₃ + w₂ * d₃,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext r; simp [PiLp.add_apply, PiLp.smul_apply]; ring
    let B := (QOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (hQlen u).symm)
    let C := (QOf u)[(i.val + 1) % (usOf u).length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hQlen u).symm)
    let c_T := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let O_0 := cut2cMkColPt 0 (pFund u)
    let m_B0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B)
    let m_C0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C)
    let C_0 := cut2cMkColPt 0 c_T
    let C_1 := cut2cMkColPt 1 c_T
    
    have hy_base : (∃ ν₀ ν₁ ν₂ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
          y = ν₀ • O_0 + ν₁ • m_B0 + ν₂ • C_0) ∨
        (∃ ν₀ ν₁ ν₂ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ ν₂ ∧ ν₀ + ν₁ + ν₂ = 1 ∧
          y = ν₀ • O_0 + ν₁ • m_C0 + ν₂ • C_0) := by
      rcases hi_mem with ((((h1 | h2) | h3) | h4) | h5) | h6
      · obtain ⟨μ₀, μ₁, μ₂, μ₃, h0, h1', h2', h3', hsum, hy_eq⟩ := hConv4 _ _ _ _ h1
        have h1_coord : y 1 = μ₁ + μ₂ + μ₃ := by
          rw [hy_eq]; simp [cut2cMkColPt, PiLp.add_apply, PiLp.smul_apply, hMkR3_1]
        have hz1 : μ₁ = 0 := by linarith
        have hz2 : μ₂ = 0 := by linarith
        have hz3 : μ₃ = 0 := by linarith
        have hz0 : μ₀ = 1 := by linarith
        left; refine ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [hy_eq, hz0, hz1, hz2, hz3]; simp [O_0]
      · obtain ⟨μ₀, μ₁, μ₂, μ₃, h0, h1', h2', h3', hsum, hy_eq⟩ := hConv4 _ _ _ _ h2
        have h1_coord : y 1 = μ₂ + μ₃ := by
          rw [hy_eq]; simp [cut2cMkColPt, PiLp.add_apply, PiLp.smul_apply, hMkR3_1]
        have hz2 : μ₂ = 0 := by linarith
        have hz3 : μ₃ = 0 := by linarith
        left; refine ⟨μ₀, μ₁, 0, h0, h1', by norm_num, by linarith, ?_⟩
        rw [hy_eq, hz2, hz3]; simp [O_0, m_B0, B]
      · obtain ⟨μ₀, μ₁, μ₂, μ₃, h0, h1', h2', h3', hsum, hy_eq⟩ := hConv4 _ _ _ _ h3
        have h1_coord : y 1 = μ₃ := by
          rw [hy_eq]; simp [cut2cMkColPt, PiLp.add_apply, PiLp.smul_apply, hMkR3_1]
        have hz3 : μ₃ = 0 := by linarith
        left; refine ⟨μ₀, μ₁, μ₂, h0, h1', h2', by linarith, ?_⟩
        rw [hy_eq, hz3]; simp [O_0, m_B0, C_0, B, C, c_T]
      · obtain ⟨μ₀, μ₁, μ₂, μ₃, h0, h1', h2', h3', hsum, hy_eq⟩ := hConv4 _ _ _ _ h4
        have h1_coord : y 1 = μ₁ + μ₂ + μ₃ := by
          rw [hy_eq]; simp [cut2cMkColPt, PiLp.add_apply, PiLp.smul_apply, hMkR3_1]
        have hz1 : μ₁ = 0 := by linarith
        have hz2 : μ₂ = 0 := by linarith
        have hz3 : μ₃ = 0 := by linarith
        have hz0 : μ₀ = 1 := by linarith
        right; refine ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [hy_eq, hz0, hz1, hz2, hz3]; simp [O_0]
      · obtain ⟨μ₀, μ₁, μ₂, μ₃, h0, h1', h2', h3', hsum, hy_eq⟩ := hConv4 _ _ _ _ h5
        have h1_coord : y 1 = μ₂ + μ₃ := by
          rw [hy_eq]; simp [cut2cMkColPt, PiLp.add_apply, PiLp.smul_apply, hMkR3_1]
        have hz2 : μ₂ = 0 := by linarith
        have hz3 : μ₃ = 0 := by linarith
        right; refine ⟨μ₀, μ₁, 0, h0, h1', by norm_num, by linarith, ?_⟩
        rw [hy_eq, hz2, hz3]; simp [O_0, m_C0, C]
      · obtain ⟨μ₀, μ₁, μ₂, μ₃, h0, h1', h2', h3', hsum, hy_eq⟩ := hConv4 _ _ _ _ h6
        have h1_coord : y 1 = μ₃ := by
          rw [hy_eq]; simp [cut2cMkColPt, PiLp.add_apply, PiLp.smul_apply, hMkR3_1]
        have hz3 : μ₃ = 0 := by linarith
        right; refine ⟨μ₀, μ₁, μ₂, h0, h1', h2', by linarith, ?_⟩
        rw [hy_eq, hz3]; simp [O_0, m_C0, C_0, B, C, c_T]
    have hInHull3 : ∀ (P₀ P₁ P₂ P₃ : R3) (ν₀ ν₁ ν₂ : ℝ),
        0 ≤ ν₀ → 0 ≤ ν₁ → 0 ≤ ν₂ → ν₀ + ν₁ + ν₂ = 1 →
        ν₀ • P₀ + ν₁ • P₁ + ν₂ • P₂ ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) := by
      intro P₀ P₁ P₂ P₃ ν₀ ν₁ ν₂ hν0 hν1 hν2 hνsum
      have hS := convex_convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3)
      have hm0 : P₀ ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) :=
        subset_convexHull ℝ _ (Or.inl rfl)
      have hm1 : P₁ ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) :=
        subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hm2 : P₂ ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) :=
        subset_convexHull ℝ _ (Or.inr (Or.inr (Or.inl rfl)))
      rcases eq_or_lt_of_le (show ν₁ + ν₂ ≥ 0 by linarith) with hzero | hpos
      · have h1 : ν₁ = 0 := by linarith
        have h2 : ν₂ = 0 := by linarith
        have h0 : ν₀ = 1 := by linarith
        rw [h0, h1, h2]; simpa using hm0
      · have hq : (ν₁ / (ν₁ + ν₂)) • P₁ + (ν₂ / (ν₁ + ν₂)) • P₂ ∈
            convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) :=
          hS hm1 hm2 (div_nonneg hν1 (le_of_lt hpos)) (div_nonneg hν2 (le_of_lt hpos))
            (by rw [← add_div, div_self (ne_of_gt hpos)])
        have hcomb := hS hm0 hq hν0 (le_of_lt hpos) (by linarith)
        have hrew : ν₀ • P₀ + (ν₁ + ν₂) • ((ν₁ / (ν₁ + ν₂)) • P₁ + (ν₂ / (ν₁ + ν₂)) • P₂) =
            ν₀ • P₀ + ν₁ • P₁ + ν₂ • P₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hpos),
              mul_div_cancel₀ _ (ne_of_gt hpos), add_assoc]
        rwa [← hrew]
    refine ⟨fun b' => ?_, ?_⟩
    · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      dsimp only [cut2cSlantedCupModelSet]
      rw [dif_pos hlen_i]
      rcases hy_base with ⟨ν₀, ν₁, ν₂, h0, h1', h2', hsum, rfl⟩ | ⟨ν₀, ν₁, ν₂, h0, h1', h2', hsum, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hInHull3 O_0 m_B0 C_0 C_1 ν₀ ν₁ ν₂ h0 h1' h2' hsum))))
      · exact Or.inr (hInHull3 O_0 m_C0 C_0 C_1 ν₀ ν₁ ν₂ h0 h1' h2' hsum)
    · rcases hy_base with ⟨ν₀, ν₁, ν₂, h0, h1', h2', hsum, rfl⟩ | ⟨ν₀, ν₁, ν₂, h0, h1', h2', hsum, rfl⟩
      · refine ⟨i, hlen_i.2, ν₀ + (1 / 2) * ν₁ + (1 / 3) * ν₂,
          (1 / 2) * ν₁ + (1 / 3) * ν₂, (1 / 3) * ν₂,
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        ext r; fin_cases r <;> simp [O_0, m_B0, C_0, c_T, B, C, cut2cMkColPt, BraidClosure.mkR3] <;> ring
      · refine ⟨i, hlen_i.2, ν₀ + (1 / 2) * ν₁ + (1 / 3) * ν₂,
          (1 / 3) * ν₂, (1 / 2) * ν₁ + (1 / 3) * ν₂,
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        ext r; fin_cases r <;> simp [O_0, m_C0, C_0, c_T, B, C, cut2cMkColPt, BraidClosure.mkR3] <;> ring

  have hΨ_per_core_agree : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) →
      Ψ_per false (cut2cMkColPt 0 q) = Ψ_per true (cut2cMkColPt 0 q) := by
    intro q hq1
    have hx0 : (cut2cMkColPt 0 q) 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      simpa [cut2cMkColPt, hMkR3_0] using hq1
    have hx1 : (cut2cMkColPt 0 q) 1 ∈ Set.Icc (0 : ℝ) 1 := by simp [cut2cMkColPt, hMkR3_1]
    obtain ⟨u, k, hmemF⟩ := hStarCoverStrip false (cut2cMkColPt 0 q) hx0 hx1
    have hy1_0 : (cut2cShiftZ (-k) (cut2cMkColPt 0 q)) 1 = 0 := by
      simp [cut2cShiftZ, cut2cMkColPt, hMkR3_1]
    obtain ⟨hmemAll, i, hi_cond, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hy_eq⟩ :=
      hCylZeroDecomp u false _ hmemF hy1_0
    have hmemT := hmemAll true
    rw [hΨ_per_eq false _ u k hmemF, hΨ_per_eq true _ u k hmemT]
    have hCoreF := (hCup u false).2.2.2.2.2.2.2.2.1 i hi_cond
      (Nat.lt_of_lt_of_eq i.isLt (hQlen u).symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hQlen u).symm)
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum (by rw [← hy_eq, (hCup u false).1]; exact hmemF)
    have hCoreT := (hCup u true).2.2.2.2.2.2.2.2.1 i hi_cond
      (Nat.lt_of_lt_of_eq i.isLt (hQlen u).symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) (hQlen u).symm)
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum (by rw [← hy_eq, (hCup u true).1]; exact hmemT)
    rw [hy_eq, hCoreF, hCoreT]

  
  let F_std : Bool → R3 → (Fin W₁₁.n → ℝ) := fun b x => ι_K' (Ψ_per b x)
  let vShiftZ : ℤ → R3 := fun k => BraidClosure.mkR3 0 0 (k : ℝ)
  let shiftTetZ : ℤ → Tet3 → Tet3 := fun k T =>
    (T.1 + vShiftZ k, T.2.1 + vShiftZ k, T.2.2.1 + vShiftZ k, T.2.2.2 + vShiftZ k)

  have hSubVShift_eq : ∀ (k : ℤ) (x : R3), x - vShiftZ k = cut2cShiftZ (-k) x := by
    intro k x; ext r; fin_cases r <;> simp [vShiftZ, cut2cShiftZ, PiLp.sub_apply, BraidClosure.mkR3] <;> ring
  have hAddVShift_eq : ∀ (k : ℤ) (x : R3), x + vShiftZ k = cut2cShiftZ k x := by
    intro k x; ext r; fin_cases r <;> simp [vShiftZ, cut2cShiftZ, PiLp.add_apply, BraidClosure.mkR3]

  have hShiftTetZProps : ∀ (k : ℤ) (T : Tet3),
      tetDet (shiftTetZ k T) = tetDet T ∧
      polyCellSet (tetCell (shiftTetZ k T)) = (fun x => x - vShiftZ k) ⁻¹' polyCellSet (tetCell T) ∧
      interior (polyCellSet (tetCell (shiftTetZ k T))) =
        (fun x => x - vShiftZ k) ⁻¹' interior (polyCellSet (tetCell T)) := by
    intro k T
    let T' := shiftTetZ k T
    have h1 : T'.2.1 - T'.1 = T.2.1 - T.1 := add_sub_add_right_eq_sub _ _ _
    have h2 : T'.2.2.1 - T'.1 = T.2.2.1 - T.1 := add_sub_add_right_eq_sub _ _ _
    have h3 : T'.2.2.2 - T'.1 = T.2.2.2 - T.1 := add_sub_add_right_eq_sub _ _ _
    have hdet : tetDet T' = tetDet T := by simp only [tetDet, h1, h2, h3]
    have hn1 : tetNormal1 T' = tetNormal1 T := by simp only [tetNormal1, h2, h3]
    have hn2 : tetNormal2 T' = tetNormal2 T := by simp only [tetNormal2, h3, h1]
    have hn3 : tetNormal3 T' = tetNormal3 T := by simp only [tetNormal3, h1, h2]
    have hn0 : tetNormal0 T' = tetNormal0 T := by simp only [tetNormal0, hn1, hn2, hn3]
    have hset : polyCellSet (tetCell T') = (fun x => x - vShiftZ k) ⁻¹' polyCellSet (tetCell T) := by
      ext x
      simp only [polyCellSet, tetCell, hn1, hn2, hn3, hn0, hdet, Set.mem_ofPred_eq,
        Set.mem_preimage, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        inner_sub_right]
      have ht1 : T'.1 = T.1 + vShiftZ k := rfl
      simp only [ht1, inner_add_right]
      constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨hdet, hset, ?_⟩
    rw [hset]
    exact ((Homeomorph.subRight (vShiftZ k)).preimage_interior (polyCellSet (tetCell T))).symm

  let shifts3 : List ℤ := [-1, 0, 1]
  have hShifts3_nodup : shifts3.Nodup := by decide
  let allCupKeys : List (Fin N₂ × ℤ) :=
    (List.finRange N₂).flatMap (fun u => shifts3.map (fun k => (u, k)))
  have hCupKeys_nodup : allCupKeys.Nodup := by
    have hgen : ∀ L : List (Fin N₂), L.Nodup →
        (L.flatMap (fun u => shifts3.map (fun k => (u, k)))).Nodup := by
      intro L hnd; induction L with
      | nil => simp
      | cons u tl ih =>
        obtain ⟨hu_not, htl_nd⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hShifts3_nodup.map (fun k₁ k₂ h => (Prod.mk.inj h).2), ih htl_nd, ?_⟩
        rintro p hp₁ _ hp₂ rfl
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
        obtain ⟨u₂, hu₂, hp₂'⟩ := List.mem_flatMap.mp hp₂
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂'
        exact hu_not ((Prod.mk.inj heq).1 ▸ hu₂)
    exact hgen (List.finRange N₂) (List.nodup_finRange N₂)

  let tets_std : Bool → List Tet3 := fun b =>
    allCupKeys.flatMap (fun uk => (cupTets uk.1 b).map (shiftTetZ uk.2))

  have hFlatDisjNat : ∀ {α : Type} (items : List α), items.Nodup →
      ∀ (f : α → List Tet3),
        (∀ a ∈ items, ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < (f a).length) (hr₂ : r₂ < (f a).length),
          r₁ ≠ r₂ →
          Disjoint (interior (polyCellSet (tetCell ((f a)[r₁]'hr₁))))
                   (interior (polyCellSet (tetCell ((f a)[r₂]'hr₂))))) →
        (∀ a₁ ∈ items, ∀ a₂ ∈ items, a₁ ≠ a₂ →
          ∀ T₁ ∈ f a₁, ∀ T₂ ∈ f a₂,
            Disjoint (interior (polyCellSet (tetCell T₁)))
                     (interior (polyCellSet (tetCell T₂)))) →
        ∀ (r₁ r₂ : ℕ) (hr₁ : r₁ < (items.flatMap f).length)
          (hr₂ : r₂ < (items.flatMap f).length), r₁ ≠ r₂ →
          Disjoint (interior (polyCellSet (tetCell ((items.flatMap f)[r₁]'hr₁))))
                   (interior (polyCellSet (tetCell ((items.flatMap f)[r₂]'hr₂)))) := by
    intro α items hnd f hW hA
    induction items with
    | nil => intro r₁ _ hr₁; exact absurd hr₁ (Nat.not_lt_zero _)
    | cons a rest ih =>
      obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hnd
      intro r₁ r₂ hr₁ hr₂ hr_ne
      simp only [List.flatMap_cons] at hr₁ hr₂ ⊢
      by_cases h1 : r₁ < (f a).length
      · by_cases h2 : r₂ < (f a).length
        · rw [List.getElem_append_left h1, List.getElem_append_left h2]
          exact hW a List.mem_cons_self r₁ r₂ h1 h2 hr_ne
        · rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_not_lt h2)]
          have hm1 : (f a)[r₁]'h1 ∈ f a := List.getElem_mem _
          have hm2 : (rest.flatMap f)[r₂ - (f a).length]'(by
              simp only [List.length_append] at hr₂; omega) ∈ rest.flatMap f := List.getElem_mem _
          obtain ⟨a₂, ha₂, hT₂⟩ := List.mem_flatMap.mp hm2
          exact hA a List.mem_cons_self a₂ (List.mem_cons_of_mem _ ha₂)
            (fun hEq => ha_not (hEq ▸ ha₂)) _ hm1 _ hT₂
      · by_cases h2 : r₂ < (f a).length
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_append_left h2]
          have hm2 : (f a)[r₂]'h2 ∈ f a := List.getElem_mem _
          have hm1 : (rest.flatMap f)[r₁ - (f a).length]'(by
              simp only [List.length_append] at hr₁; omega) ∈ rest.flatMap f := List.getElem_mem _
          obtain ⟨a₁, ha₁, hT₁⟩ := List.mem_flatMap.mp hm1
          exact hA a₁ (List.mem_cons_of_mem _ ha₁) a List.mem_cons_self
            (fun hEq => ha_not (hEq ▸ ha₁)) _ hT₁ _ hm2
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1),
              List.getElem_append_right (Nat.le_of_not_lt h2)]
          exact ih hrest_nd
            (fun b' hb' => hW b' (List.mem_cons_of_mem _ hb'))
            (fun b₁ hb₁ b₂ hb₂ => hA b₁ (List.mem_cons_of_mem _ hb₁) b₂ (List.mem_cons_of_mem _ hb₂))
            (r₁ - (f a).length) (r₂ - (f a).length)
            (by simp only [List.length_append] at hr₁; omega)
            (by simp only [List.length_append] at hr₂; omega) (by omega)

  have hClosedBox : ∀ a₀ b₀ : R3, IsClosed (closedBox3 a₀ b₀) := by
    intro a₀ b₀
    have hEq : closedBox3 a₀ b₀ = ⋂ i : Fin 3, {x : R3 | a₀ i ≤ x i ∧ x i ≤ b₀ i} := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter (isClosed_le (hCont_coord i) continuous_const)

  have hTetsStdProps : ∀ b : Bool,
      ContinuousOn (F_std b) cut2cBStd ∧
      (∀ T ∈ tets_std b, 0 < tetDet T) ∧
      (∀ i j : Fin (tets_std b).length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell ((tets_std b)[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell ((tets_std b)[j.val]'j.isLt))))) ∧
      (∀ x ∈ cut2cBStd, ∃ T ∈ tets_std b, x ∈ polyCellSet (tetCell T)) ∧
      (∀ T ∈ tets_std b, ∃ A : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ),
        Set.EqOn (F_std b) A (cut2cBStd ∩ polyCellSet (tetCell T))) := by
    intro b
    have hDet : ∀ T ∈ tets_std b, 0 < tetDet T := by
      intro T hT
      obtain ⟨uk, _, hTm⟩ := List.mem_flatMap.mp hT
      obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hTm
      rw [(hShiftTetZProps uk.2 T₀).1]
      exact ((hCup uk.1 b).2.1 T₀ hT₀).1
    have hDisj : ∀ i j : Fin (tets_std b).length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell ((tets_std b)[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell ((tets_std b)[j.val]'j.isLt)))) := by
      intro i j hij
      refine hFlatDisjNat allCupKeys hCupKeys_nodup
        (fun uk => (cupTets uk.1 b).map (shiftTetZ uk.2)) ?_ ?_
        i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))
      · intro uk _ r₁ r₂ hr₁ hr₂ hr_ne
        simp only [List.length_map] at hr₁ hr₂
        simp only [List.getElem_map]
        rw [(hShiftTetZProps uk.2 _).2.2, (hShiftTetZProps uk.2 _).2.2]
        exact ((hCup uk.1 b).2.2.1 ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (fun h => hr_ne (congrArg Fin.val h))).preimage _
      · intro uk₁ _ uk₂ _ huk_ne T₁ hT₁ T₂ hT₂
        obtain ⟨T₁₀, hT₁₀, rfl⟩ := List.mem_map.mp hT₁
        obtain ⟨T₂₀, hT₂₀, rfl⟩ := List.mem_map.mp hT₂
        have hSubInt : ∀ (u : Fin N₂) (k : ℤ) (T₀ : Tet3), T₀ ∈ cupTets u b →
            interior (polyCellSet (tetCell (shiftTetZ k T₀))) ⊆
              interior (cut2cShiftZ k '' CylOf u b) := by
          intro u k T₀ hT₀
          apply interior_mono
          intro x hx
          rw [(hShiftTetZProps k T₀).2.1, Set.mem_preimage, hSubVShift_eq] at hx
          refine ⟨cut2cShiftZ (-k) x, ?_, hShiftZ_neg_cancel k x⟩
          dsimp only [CylOf]; rw [← (hCup u b).1]
          exact ⟨T₀, hT₀, hx⟩
        exact (hStarInter b uk₁.1 uk₂.1 uk₁.2 uk₂.2 huk_ne).1.mono
          (hSubInt uk₁.1 uk₁.2 T₁₀ hT₁₀) (hSubInt uk₂.1 uk₂.2 T₂₀ hT₂₀)
    have hCover : ∀ x ∈ cut2cBStd, ∃ T ∈ tets_std b, x ∈ polyCellSet (tetCell T) := by
      intro x hx
      obtain ⟨u, k, hk_mem, hx_cyl⟩ := hStarCoverBox b x hx
      have hx_cyl' : cut2cShiftZ (-k) x ∈ CylOf u b := hx_cyl
      dsimp only [CylOf] at hx_cyl'
      rw [← (hCup u b).1] at hx_cyl'
      obtain ⟨T₀, hT₀, hx_T₀⟩ := hx_cyl'
      refine ⟨shiftTetZ k T₀, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨(u, k),
          List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨k, hk_mem, rfl⟩⟩,
          List.mem_map.mpr ⟨T₀, hT₀, rfl⟩⟩
      · rw [(hShiftTetZProps k T₀).2.1, Set.mem_preimage, hSubVShift_eq]
        exact hx_T₀
    have hAff : ∀ T ∈ tets_std b, ∃ A : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ),
        Set.EqOn (F_std b) A (cut2cBStd ∩ polyCellSet (tetCell T)) := by
      intro T hT
      obtain ⟨uk, _, hTm⟩ := List.mem_flatMap.mp hT
      obtain ⟨T₀, hT₀, rfl⟩ := List.mem_map.mp hTm
      obtain ⟨A₀, hA₀⟩ := (hCup uk.1 b).2.2.2.2.2.1 T₀ hT₀
      let shiftSubAff : R3 →ᵃ[ℝ] R3 := {
        toFun := fun x => x - vShiftZ uk.2
        linear := LinearMap.id
        map_vadd' := fun p v => by dsimp; abel }
      refine ⟨ι_K'.toAffineMap.comp (A₀.comp shiftSubAff), ?_⟩
      intro x ⟨_, hx_cell⟩
      rw [(hShiftTetZProps uk.2 T₀).2.1, Set.mem_preimage] at hx_cell
      have hmem_cyl : cut2cShiftZ (-uk.2) x ∈ CylOf uk.1 b := by
        dsimp only [CylOf]; rw [← (hCup uk.1 b).1, ← hSubVShift_eq]
        exact ⟨T₀, hT₀, hx_cell⟩
      dsimp [F_std]
      rw [hΨ_per_eq b x uk.1 uk.2 hmem_cyl, ← hSubVShift_eq, hA₀ hx_cell]
      rfl
    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact isClosed_biInter fun p _ =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hClosedPiece : ∀ T : Tet3, IsClosed (cut2cBStd ∩ polyCellSet (tetCell T)) :=
      fun T => (hClosedBox _ _).inter (hClosedCell _)
    have hContUnion : ∀ L : List Tet3,
        (∀ T ∈ L, ∃ A : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ),
          Set.EqOn (F_std b) A (cut2cBStd ∩ polyCellSet (tetCell T))) →
        IsClosed {x : R3 | ∃ T ∈ L, x ∈ cut2cBStd ∩ polyCellSet (tetCell T)} ∧
        ContinuousOn (F_std b) {x : R3 | ∃ T ∈ L, x ∈ cut2cBStd ∩ polyCellSet (tetCell T)} := by
      intro L; induction L with
      | nil =>
        intro _
        have hempty : {x : R3 | ∃ T ∈ ([] : List Tet3), x ∈ cut2cBStd ∩ polyCellSet (tetCell T)} = ∅ := by
          ext x; simp
        rw [hempty]; exact ⟨isClosed_empty, continuousOn_empty _⟩
      | cons T rest ih =>
        intro hL
        obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun T' hT' => hL T' (List.mem_cons_of_mem _ hT'))
        obtain ⟨A, hA⟩ := hL T List.mem_cons_self
        have hUnionEq :
            {x : R3 | ∃ T' ∈ T :: rest, x ∈ cut2cBStd ∩ polyCellSet (tetCell T')} =
            (cut2cBStd ∩ polyCellSet (tetCell T)) ∪
              {x : R3 | ∃ T' ∈ rest, x ∈ cut2cBStd ∩ polyCellSet (tetCell T')} := by
          ext x; simp [List.mem_cons, or_and_right, exists_or]
        rw [hUnionEq]
        have hCont_head : ContinuousOn (F_std b) (cut2cBStd ∩ polyCellSet (tetCell T)) :=
          A.continuous_of_finiteDimensional.continuousOn.congr (fun x hx => hA hx)
        exact ⟨(hClosedPiece T).union hCl_rest,
          ContinuousOn.union_of_isClosed hCont_head hCont_rest (hClosedPiece T) hCl_rest⟩
    have hBStd_eq_union :
        cut2cBStd = {x : R3 | ∃ T ∈ tets_std b, x ∈ cut2cBStd ∩ polyCellSet (tetCell T)} := by
      ext x; constructor
      · intro hx; obtain ⟨T, hT, hxT⟩ := hCover x hx; exact ⟨T, hT, hx, hxT⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    exact ⟨by rw [hBStd_eq_union]; exact (hContUnion (tets_std b) hAff).2, hDet, hDisj, hCover, hAff⟩

  
  have hNcol_decomp : N_col = ⋃ (b : Bool), ⋃ (u : Fin N₂),
      ι_K' '' cut2cLocalHalfCupSet K' h' c₁ δ vMap u b := by
    ext z
    simp only [N_col, cut2eWeightedCollarSet, cut2cLocalHalfCupSet, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨t, ht, hne_inter, w, hw_simp, hw_col, rfl⟩
      let S_u := Finset.univ.filter (fun u' : Fin N₂ => vMap u' ∈ zhTetFinset t)
      have hSu_ne : S_u.Nonempty := by
        obtain ⟨v, hv⟩ := hne_inter
        obtain ⟨ht_v, hC_v⟩ := Finset.mem_inter.mp hv
        obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hC_v
        exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_v⟩⟩
      obtain ⟨u, hu_Su, hu_max⟩ := Finset.exists_max_image S_u (fun u' => w (vMap u')) hSu_ne
      have hu_t : vMap u ∈ zhTetFinset t := (Finset.mem_filter.mp hu_Su).2
      have hu_dom : ∀ u' : Fin N₂, w (vMap u') ≤ w (vMap u) := by
        intro u'
        by_cases h_in : vMap u' ∈ zhTetFinset t
        · exact hu_max u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_in⟩)
        · rw [hw_simp.2.2 _ h_in]; exact hw_simp.1 _
      rcases (hActiveTetProps t ht hne_inter).2.2.2.2.1 with hlt | hgt
      · exact ⟨false, u, w, ⟨t, ht, hu_t, hlt, hw_simp, hw_col, hu_dom⟩, rfl⟩
      · exact ⟨true, u, w, ⟨t, ht, hu_t, hgt, hw_simp, hw_col, hu_dom⟩, rfl⟩
    · rintro ⟨b, u, w, ⟨t, ht, hu_t, _, hw_simp, hw_col, _⟩, rfl⟩
      have hne_inter : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hu_t, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩⟩
      exact ⟨t, ht, hne_inter, w, hw_simp, hw_col, rfl⟩

  have hLid_decomp : ∀ b : Bool,
      cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ b =
        ⋃ u : Fin N₂, ι_K' '' cut2cLocalLidSet K' h' c₁ δ vMap u b := by
    intro b; ext z
    simp only [cut2eWeightedLidSet, cut2cLocalLidSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨t, ht, hne_inter, w, hw_simp, hw_eq, rfl⟩
      let S_u := Finset.univ.filter (fun u' : Fin N₂ => vMap u' ∈ zhTetFinset t)
      have hSu_ne : S_u.Nonempty := by
        obtain ⟨v, hv⟩ := hne_inter
        obtain ⟨ht_v, hC_v⟩ := Finset.mem_inter.mp hv
        obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hC_v
        exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_v⟩⟩
      obtain ⟨u, hu_Su, hu_max⟩ := Finset.exists_max_image S_u (fun u' => w (vMap u')) hSu_ne
      have hu_t : vMap u ∈ zhTetFinset t := (Finset.mem_filter.mp hu_Su).2
      have hu_dom : ∀ u' : Fin N₂, w (vMap u') ≤ w (vMap u) := by
        intro u'
        by_cases h_in : vMap u' ∈ zhTetFinset t
        · exact hu_max u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_in⟩)
        · rw [hw_simp.2.2 _ h_in]; exact hw_simp.1 _
      
      have hSumDiff : (∑ i : Fin K'.n, w i * h' i) - c₁ =
          ∑ i : Fin K'.n, w i * (h' i - c₁) := by
        have h1 : (∑ i : Fin K'.n, w i * (h' i - c₁)) =
            (∑ i : Fin K'.n, w i * h' i) - c₁ * (∑ i : Fin K'.n, w i) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm c₁, ← Finset.sum_mul]
        rw [h1, hw_simp.2.1, mul_one]
      have hSide : ∀ v ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b v := by
        rcases (hActiveTetProps t ht hne_inter).2.2.2.2.1 with hlt | hgt
        · cases b
          · exact hlt
          · exfalso
            have hnonpos : (∑ i : Fin K'.n, w i * (h' i - c₁)) ≤ 0 := by
              refine Finset.sum_nonpos fun i _ => ?_
              by_cases hi_t : i ∈ zhTetFinset t
              · by_cases hi_C : i ∈ C'₂
                · rw [hh'_on_C i hi_C, sub_self, mul_zero]
                · exact mul_nonpos_of_nonneg_of_nonpos (hw_simp.1 i)
                    (sub_nonpos.mpr (le_of_lt (hlt i (Finset.mem_sdiff.mpr ⟨hi_t, hi_C⟩))))
              · rw [hw_simp.2.2 i hi_t, zero_mul]
            simp only [↓reduceIte] at hw_eq
            linarith
        · cases b
          · exfalso
            have hnonneg : 0 ≤ (∑ i : Fin K'.n, w i * (h' i - c₁)) := by
              refine Finset.sum_nonneg fun i _ => ?_
              by_cases hi_t : i ∈ zhTetFinset t
              · by_cases hi_C : i ∈ C'₂
                · rw [hh'_on_C i hi_C, sub_self, mul_zero]
                · exact mul_nonneg (hw_simp.1 i)
                    (sub_nonneg.mpr (le_of_lt (hgt i (Finset.mem_sdiff.mpr ⟨hi_t, hi_C⟩))))
              · rw [hw_simp.2.2 i hi_t, zero_mul]
            simp only [Bool.false_eq_true, ↓reduceIte] at hw_eq
            linarith
          · exact hgt
      exact ⟨u, w, ⟨t, ht, hu_t, hSide, hw_simp, hw_eq, hu_dom⟩, rfl⟩
    · rintro ⟨u, w, ⟨t, ht, hu_t, _, hw_simp, hw_eq, _⟩, rfl⟩
      have hne_inter : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hu_t, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩⟩
      exact ⟨t, ht, hne_inter, w, hw_simp, hw_eq, rfl⟩

  have hCupSubCarrier : ∀ (u : Fin N₂) (b : Bool),
      cut2cLocalHalfCupSet K' h' c₁ δ vMap u b ⊆ K'.carrier := by
    rintro u b z ⟨t, ht, _, _, hz_simp, _, _⟩
    exact ⟨t, ht, hz_simp⟩

  
  let B_A2_neg := closedBox3 (BraidClosure.mkR3 (-1 / 8) (-1 / 2) (-1 / 2))
    (BraidClosure.mkR3 (1 / 8) (-1 / 8) (1 / 2))
  let B_A2_pos := closedBox3 (BraidClosure.mkR3 (-1 / 8) (1 / 8) (-1 / 2))
    (BraidClosure.mkR3 (1 / 8) (1 / 2) (1 / 2))
  let S_A2 : Set R3 := {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|}
  let P_A2 : Set Torus3 := torus3Proj '' S_A2

  have hS_A2_eq : S_A2 = B_A2_neg ∪ B_A2_pos := by
    ext x; constructor
    · rintro ⟨hcube, hx0_abs, hx1_abs⟩
      rcases abs_le.mp hx0_abs with ⟨h0a, h0b⟩
      rcases abs_le.mp (hcube 1) with ⟨h1a, h1b⟩
      rcases abs_le.mp (hcube 2) with ⟨h2a, h2b⟩
      rcases le_abs.mp hx1_abs with hpos | hneg
      · right; intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      · left; intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
    · intro hx; rcases hx with hneg | hpos
      · have h0 := hneg 0; have h1 := hneg 1; have h2 := hneg 2
        simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
        refine ⟨fun i => ?_, abs_le.mpr ⟨by linarith [h0.1], h0.2⟩, le_trans (by linarith) (neg_le_abs (x 1))⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
        simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
        refine ⟨fun i => ?_, abs_le.mpr ⟨by linarith [h0.1], h0.2⟩, le_trans h1.1 (le_abs_self (x 1))⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hAffColNeg_maps : ∀ x ∈ B_A2_neg, cut2cAffColNeg x ∈ cut2cBStd := by
    intro x hx i
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
    fin_cases i <;> simp [cut2cAffColNeg, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
  have hAffColPos_maps : ∀ x ∈ B_A2_pos, cut2cAffColPos x ∈ cut2cBStd := by
    intro x hx i
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
    fin_cases i <;> simp [cut2cAffColPos, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith

  let G_tilde_A2 : R3 → (Fin W₁₁.n → ℝ) := fun x =>
    if h : x 1 ≤ 0 then F_std true (cut2cAffColNeg x) else F_std false (cut2cAffColPos x)

  have hGtildeA2_neg : ∀ x ∈ B_A2_neg, G_tilde_A2 x = F_std true (cut2cAffColNeg x) := by
    intro x hx
    have h1 := hx 1; simp only [hMkR3_1] at h1
    have hle : x 1 ≤ 0 := by linarith
    simp [G_tilde_A2, hle]
  have hGtildeA2_pos : ∀ x ∈ B_A2_pos, G_tilde_A2 x = F_std false (cut2cAffColPos x) := by
    intro x hx
    have h1 := hx 1; simp only [hMkR3_1] at h1
    have hgt : ¬ (x 1 ≤ 0) := by linarith
    simp [G_tilde_A2, hgt]

  have hCompact_CubeHalf : IsCompact (closedCube3 (1 / 2)) := by
    have hCl : IsClosed (closedCube3 (1 / 2)) := by
      have hEq : closedCube3 (1 / 2) = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1 / 2} := by
        ext x; simp [closedCube3]
      rw [hEq]; exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 1) hCl ?_
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 / 4 := by
      have := hx 0; have := abs_nonneg (x 0); change |x 0| ^ 2 ≤ 1 / 4; nlinarith
    have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 / 4 := by
      have := hx 1; have := abs_nonneg (x 1); change |x 1| ^ 2 ≤ 1 / 4; nlinarith
    have h2 : ‖x.ofLp 2‖ ^ 2 ≤ 1 / 4 := by
      have := hx 2; have := abs_nonneg (x 2); change |x 2| ^ 2 ≤ 1 / 4; nlinarith
    have hnn := norm_nonneg x; nlinarith

  have hCompact_SA2 : IsCompact S_A2 := by
    rw [hS_A2_eq]
    refine IsCompact.of_isClosed_subset hCompact_CubeHalf ((hClosedBox _ _).union (hClosedBox _ _)) ?_
    intro x hx; rw [← hS_A2_eq] at hx; exact hx.1

  have hCont_GtildeA2 : ContinuousOn G_tilde_A2 S_A2 := by
    rw [hS_A2_eq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hClosedBox _ _) (hClosedBox _ _)
    · exact ((hTetsStdProps true).1.comp cut2cAffColNeg.continuous_of_finiteDimensional.continuousOn
        hAffColNeg_maps).congr hGtildeA2_neg
    · exact ((hTetsStdProps false).1.comp cut2cAffColPos.continuous_of_finiteDimensional.continuousOn
        hAffColPos_maps).congr hGtildeA2_pos

  have hGtildeA2_fiber_const : ∀ x ∈ S_A2, ∀ y ∈ S_A2,
      torus3Proj x = torus3Proj y → G_tilde_A2 x = G_tilde_A2 y := by
    intro x hx y hy hproj
    rcases Prod.mk.inj hproj with ⟨hp0, hp12⟩
    rcases Prod.mk.inj hp12 with ⟨hp1, hp2⟩
    obtain ⟨k₀, hk₀⟩ := (hAddCircleDiff (x 0) (y 0)).mp hp0
    obtain ⟨k₁, hk₁⟩ := (hAddCircleDiff (x 1) (y 1)).mp hp1
    obtain ⟨k₂, hk₂⟩ := (hAddCircleDiff (x 2) (y 2)).mp hp2
    rcases abs_le.mp hx.2.1 with ⟨hx0a, hx0b⟩
    rcases abs_le.mp hy.2.1 with ⟨hy0a, hy0b⟩
    have hx0_eq : x 0 = y 0 := by
      have hlo : (-1 : ℝ) < (k₀ : ℝ) := by linarith
      have hhi : (k₀ : ℝ) < (1 : ℝ) := by linarith
      have hzlo : (-1 : ℤ) < k₀ := by exact_mod_cast hlo
      have hzhi : k₀ < (1 : ℤ) := by exact_mod_cast hhi
      have hk0_0 : k₀ = 0 := by omega
      subst hk0_0; push_cast at hk₀; linarith
    rcases abs_le.mp (hx.1 1) with ⟨hx1a, hx1b⟩
    rcases abs_le.mp (hy.1 1) with ⟨hy1a, hy1b⟩
    have hx2_eq : x 2 = y 2 + (k₂ : ℝ) := by linarith
    have hk₁_cases : k₁ = -1 ∨ k₁ = 0 ∨ k₁ = 1 := by
      have hlo : (-2 : ℝ) < (k₁ : ℝ) := by linarith
      have hhi : (k₁ : ℝ) < (2 : ℝ) := by linarith
      have hzlo : (-2 : ℤ) < k₁ := by exact_mod_cast hlo
      have hzhi : k₁ < (2 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hS_A2_eq] at hx hy
    rcases hk₁_cases with rfl | rfl | rfl
    · have hx1_val : x 1 = -(1 / 2 : ℝ) := by push_cast at hk₁; linarith
      have hy1_val : y 1 = (1 / 2 : ℝ) := by push_cast at hk₁; linarith
      have hx_neg : x ∈ B_A2_neg := hx.resolve_right (fun h => by have := (h 1).1; simp [hMkR3_1] at this; linarith)
      have hy_pos : y ∈ B_A2_pos := hy.resolve_left (fun h => by have := (h 1).2; simp [hMkR3_1] at this; linarith)
      rw [hGtildeA2_neg x hx_neg, hGtildeA2_pos y hy_pos]; dsimp [F_std]; congr 1
      have haff_x : cut2cAffColNeg x = cut2cShiftZ k₂ (cut2cMkColPt 0 (y 0, y 2)) := by
        ext i; fin_cases i <;> simp [cut2cAffColNeg, cut2cShiftZ, cut2cMkColPt, hx0_eq, hx1_val, hx2_eq, BraidClosure.mkR3]; ring
      have haff_y : cut2cAffColPos y = cut2cMkColPt 0 (y 0, y 2) := by
        ext i; fin_cases i <;> simp [cut2cAffColPos, cut2cMkColPt, hy1_val, BraidClosure.mkR3]; ring
      rw [haff_x, haff_y]
      rw [hΨ_per_periodic true (cut2cMkColPt 0 (y 0, y 2)) k₂
        (by simp only [cut2cMkColPt, hMkR3_0]; exact ⟨hy0a, hy0b⟩)
        (by simp [cut2cMkColPt, hMkR3_1])]
      exact (hΨ_per_core_agree (y 0, y 2) ⟨hy0a, hy0b⟩).symm
    · have hx1_eq : x 1 = y 1 := by push_cast at hk₁; linarith
      rcases hx with hx_neg | hx_pos
      · have hy_neg : y ∈ B_A2_neg := hy.resolve_right (fun h => by
          have ha := (hx_neg 1).2; have hb := (h 1).1; simp [hMkR3_1] at ha hb; linarith)
        rw [hGtildeA2_neg x hx_neg, hGtildeA2_neg y hy_neg]; dsimp [F_std]; congr 1
        have haff_x : cut2cAffColNeg x = cut2cShiftZ k₂ (cut2cAffColNeg y) := by
          ext i; fin_cases i <;> simp [cut2cAffColNeg, cut2cShiftZ, hx0_eq, hx1_eq, hx2_eq, BraidClosure.mkR3]
        rw [haff_x]
        exact hΨ_per_periodic true (cut2cAffColNeg y) k₂
          (by simp only [cut2cAffColNeg, AffineMap.coe_mk, hMkR3_0]; exact ⟨hy0a, hy0b⟩)
          (by have := hAffColNeg_maps y hy_neg 1; simpa [hMkR3_1] using this)
      · have hy_pos : y ∈ B_A2_pos := hy.resolve_left (fun h => by
          have ha := (hx_pos 1).1; have hb := (h 1).2; simp [hMkR3_1] at ha hb; linarith)
        rw [hGtildeA2_pos x hx_pos, hGtildeA2_pos y hy_pos]; dsimp [F_std]; congr 1
        have haff_x : cut2cAffColPos x = cut2cShiftZ k₂ (cut2cAffColPos y) := by
          ext i; fin_cases i <;> simp [cut2cAffColPos, cut2cShiftZ, hx0_eq, hx1_eq, hx2_eq, BraidClosure.mkR3]
        rw [haff_x]
        exact hΨ_per_periodic false (cut2cAffColPos y) k₂
          (by simp only [cut2cAffColPos, AffineMap.coe_mk, hMkR3_0]; exact ⟨hy0a, hy0b⟩)
          (by have := hAffColPos_maps y hy_pos 1; simpa [hMkR3_1] using this)
    · have hx1_val : x 1 = (1 / 2 : ℝ) := by push_cast at hk₁; linarith
      have hy1_val : y 1 = -(1 / 2 : ℝ) := by push_cast at hk₁; linarith
      have hx_pos : x ∈ B_A2_pos := hx.resolve_left (fun h => by have := (h 1).2; simp [hMkR3_1] at this; linarith)
      have hy_neg : y ∈ B_A2_neg := hy.resolve_right (fun h => by have := (h 1).1; simp [hMkR3_1] at this; linarith)
      rw [hGtildeA2_pos x hx_pos, hGtildeA2_neg y hy_neg]; dsimp [F_std]; congr 1
      have haff_x : cut2cAffColPos x = cut2cShiftZ k₂ (cut2cMkColPt 0 (y 0, y 2)) := by
        ext i; fin_cases i <;> simp [cut2cAffColPos, cut2cShiftZ, cut2cMkColPt, hx0_eq, hx1_val, hx2_eq, BraidClosure.mkR3]; ring
      have haff_y : cut2cAffColNeg y = cut2cMkColPt 0 (y 0, y 2) := by
        ext i; fin_cases i <;> simp [cut2cAffColNeg, cut2cMkColPt, hy1_val, BraidClosure.mkR3]; ring
      rw [haff_x, haff_y]
      rw [hΨ_per_periodic false (cut2cMkColPt 0 (y 0, y 2)) k₂
        (by simp only [cut2cMkColPt, hMkR3_0]; exact ⟨hy0a, hy0b⟩)
        (by simp [cut2cMkColPt, hMkR3_1])]
      exact hΨ_per_core_agree (y 0, y 2) ⟨hy0a, hy0b⟩

  obtain ⟨g₂_A2_inv, hg2_A2_proj⟩ :
      ∃ g₂_A2_inv : Torus3 → (Fin W₁₁.n → ℝ),
        ∀ x ∈ S_A2, g₂_A2_inv (torus3Proj x) = G_tilde_A2 x := by
    refine ⟨fun q => if hq : q ∈ P_A2 then G_tilde_A2 (Classical.choose hq) else 0, fun x hx => ?_⟩
    have hq : torus3Proj x ∈ P_A2 := ⟨x, hx, rfl⟩
    simp only [hq, ↓reduceDIte]
    obtain ⟨hx_ch, hproj_ch⟩ := Classical.choose_spec hq
    exact hGtildeA2_fiber_const _ hx_ch x hx hproj_ch

  have hCont_proj : Continuous torus3Proj :=
    (continuous_quot_mk.comp (hCont_coord 0)).prodMk
      ((continuous_quot_mk.comp (hCont_coord 1)).prodMk (continuous_quot_mk.comp (hCont_coord 2)))

  have hCont_g2A2inv : ContinuousOn g₂_A2_inv P_A2 := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : CompactSpace ↥S_A2 := isCompact_iff_compactSpace.mp hCompact_SA2
    let π_sub : ↥S_A2 → ↥P_A2 := fun x => ⟨torus3Proj x.1, ⟨x.1, x.2, rfl⟩⟩
    have hCont_πsub : Continuous π_sub := (hCont_proj.comp continuous_subtype_val).subtype_mk _
    have hSurj_πsub : Function.Surjective π_sub := fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩
    have hCont_Gsub : Continuous (S_A2.domRestrict G_tilde_A2) :=
      continuousOn_iff_continuous_domRestrict.mp hCont_GtildeA2
    have hComp_eq : (P_A2.domRestrict g₂_A2_inv) ∘ π_sub = S_A2.domRestrict G_tilde_A2 :=
      funext fun ⟨x, hx⟩ => hg2_A2_proj x hx
    rw [continuous_iff_isClosed]; intro C hC
    have hPre_eq : (P_A2.domRestrict g₂_A2_inv) ⁻¹' C =
        π_sub '' ((S_A2.domRestrict G_tilde_A2) ⁻¹' C) := by
      rw [← hComp_eq, Set.preimage_comp]
      exact (Set.image_preimage_eq _ hSurj_πsub).symm
    rw [hPre_eq]
    exact ((hC.preimage hCont_Gsub).isCompact.image hCont_πsub).isClosed

  have hΨ_per_mem_cup : ∀ (b : Bool) (y : R3),
      y 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) → y 1 ∈ Set.Icc (0 : ℝ) 1 →
      ∃ u : Fin N₂, Ψ_per b y ∈ cut2cLocalHalfCupSet K' h' c₁ δ vMap u b := by
    intro b y hy0 hy1
    obtain ⟨u, k, hmem⟩ := hStarCoverStrip b y hy0 hy1
    refine ⟨u, ?_⟩
    rw [hΨ_per_eq b y u k hmem, ← (hCup u b).2.2.2.2.2.2.1, (hCup u b).1]
    exact ⟨cut2cShiftZ (-k) y, hmem, rfl⟩

  have hMaps_g2A2inv : Set.MapsTo g₂_A2_inv P_A2 N_col := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hg2_A2_proj x hx, hNcol_decomp]
    rcases (hS_A2_eq ▸ hx) with hx_neg | hx_pos
    · rw [hGtildeA2_neg x hx_neg]
      have hstd0 := hAffColNeg_maps x hx_neg 0; have hstd1 := hAffColNeg_maps x hx_neg 1
      simp only [hMkR3_0] at hstd0; simp only [hMkR3_1] at hstd1
      obtain ⟨u, hu_mem⟩ := hΨ_per_mem_cup true (cut2cAffColNeg x)
        ⟨by linarith [hstd0.1], hstd0.2⟩ hstd1
      exact Set.mem_iUnion.mpr ⟨true, Set.mem_iUnion.mpr ⟨u, _, hu_mem, rfl⟩⟩
    · rw [hGtildeA2_pos x hx_pos]
      have hstd0 := hAffColPos_maps x hx_pos 0; have hstd1 := hAffColPos_maps x hx_pos 1
      simp only [hMkR3_0] at hstd0; simp only [hMkR3_1] at hstd1
      obtain ⟨u, hu_mem⟩ := hΨ_per_mem_cup false (cut2cAffColPos x)
        ⟨by linarith [hstd0.1], hstd0.2⟩ hstd1
      exact Set.mem_iUnion.mpr ⟨false, Set.mem_iUnion.mpr ⟨u, _, hu_mem, rfl⟩⟩

  have hSurj_g2A2inv : ∀ z ∈ N_col, ∃ q ∈ P_A2, g₂_A2_inv q = z := by
    intro z hz; rw [hNcol_decomp] at hz
    obtain ⟨b, hu_un⟩ := Set.mem_iUnion.mp hz
    obtain ⟨u, w, hw_cup, rfl⟩ := Set.mem_iUnion.mp hu_un
    rw [← (hCup u b).2.2.2.2.2.2.1, (hCup u b).1] at hw_cup
    obtain ⟨y₀, hy₀_cyl, rfl⟩ := hw_cup
    obtain ⟨hy0_0, hy0_1⟩ := hCylBounds u b y₀ hy₀_cyl
    let k₂ : ℤ := Int.floor (y₀ 2 + 1 / 2)
    let x₂ : ℝ := y₀ 2 - (k₂ : ℝ)
    have hx2_abs : |x₂| ≤ 1 / 2 := abs_le.mpr
      ⟨by dsimp [x₂, k₂]; linarith [Int.floor_le (y₀ 2 + 1 / 2)],
       by dsimp [x₂, k₂]; linarith [Int.lt_floor_add_one (y₀ 2 + 1 / 2)]⟩
    let y_std : R3 := BraidClosure.mkR3 (y₀ 0) (y₀ 1) x₂
    have hsh_ystd : cut2cShiftZ (-(-k₂)) y_std = y₀ := by
      ext r; fin_cases r <;> simp [y_std, x₂, cut2cShiftZ, BraidClosure.mkR3]
    have hΨ_ystd : Ψ_per b y_std = Ψ_cup u b y₀ := by
      rw [hΨ_per_eq b y_std u (-k₂) (hsh_ystd ▸ hy₀_cyl), hsh_ystd]
    cases b
    · 
      let x : R3 := BraidClosure.mkR3 (y₀ 0) ((4 - 3 * y₀ 1) / 8) x₂
      have hx_pos : x ∈ B_A2_pos := by
        rcases hy0_0 with ⟨h0a, h0b⟩; rcases hy0_1 with ⟨h1a, h1b⟩
        rcases abs_le.mp hx2_abs with ⟨h2a, h2b⟩
        intro i; fin_cases i <;> simp [x, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inr hx_pos
      have haff_x : cut2cAffColPos x = y_std := by
        ext i; fin_cases i <;> simp [x, y_std, cut2cAffColPos, BraidClosure.mkR3]; ring
      refine ⟨torus3Proj x, ⟨x, hx_S, rfl⟩, ?_⟩
      rw [hg2_A2_proj x hx_S, hGtildeA2_pos x hx_pos, haff_x]; dsimp [F_std]; rw [hΨ_ystd]
    · 
      let x : R3 := BraidClosure.mkR3 (y₀ 0) ((-4 + 3 * y₀ 1) / 8) x₂
      have hx_neg : x ∈ B_A2_neg := by
        rcases hy0_0 with ⟨h0a, h0b⟩; rcases hy0_1 with ⟨h1a, h1b⟩
        rcases abs_le.mp hx2_abs with ⟨h2a, h2b⟩
        intro i; fin_cases i <;> simp [x, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inl hx_neg
      have haff_x : cut2cAffColNeg x = y_std := by
        ext i; fin_cases i <;> simp [x, y_std, cut2cAffColNeg, BraidClosure.mkR3]; ring
      refine ⟨torus3Proj x, ⟨x, hx_S, rfl⟩, ?_⟩
      rw [hg2_A2_proj x hx_S, hGtildeA2_neg x hx_neg, haff_x]; dsimp [F_std]; rw [hΨ_ystd]

  
  let S_lid_lo : Set Torus3 := torus3Proj ''
    {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ x 1 = (1 / 8 : ℝ)}
  let S_lid_hi : Set Torus3 := torus3Proj ''
    {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ x 1 = -(1 / 8 : ℝ)}

  have hImg_g2A2_lo : g₂_A2_inv '' S_lid_lo = A_lo := by
    ext z; constructor
    · rintro ⟨_, ⟨x, ⟨hc, hx0, hx1⟩, rfl⟩, rfl⟩
      have hx_pos : x ∈ B_A2_pos := by
        rcases abs_le.mp hx0 with ⟨h0a, h0b⟩; rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        intro i; fin_cases i <;>
          simp only [B_A2_pos, closedBox3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            hx1, hMkR3_0, hMkR3_1, hMkR3_2] <;>
          exact ⟨by linarith, by linarith⟩
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inr hx_pos
      rw [hg2_A2_proj x hx_S, hGtildeA2_pos x hx_pos]
      have haff1 : (cut2cAffColPos x) 1 = 1 := by simp [cut2cAffColPos, hx1, hMkR3_1]; norm_num
      obtain ⟨u, k, hmem⟩ := hStarCoverStrip false (cut2cAffColPos x)
        (by simp only [cut2cAffColPos, AffineMap.coe_mk, hMkR3_0]; exact abs_le.mp hx0)
        (by rw [haff1]; norm_num)
      change F_std false (cut2cAffColPos x) ∈ A_lo
      rw [show A_lo = cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ false from rfl, hLid_decomp false]
      refine Set.mem_iUnion.mpr ⟨u, _, ?_, rfl⟩
      rw [hΨ_per_eq false _ u k hmem, ← (hCup u false).2.2.2.2.2.2.2.1]
      exact ⟨cut2cShiftZ (-k) (cut2cAffColPos x),
        ⟨by rw [(hCup u false).1]; exact hmem, by simp [cut2cShiftZ, haff1, hMkR3_1]⟩, rfl⟩
    · intro hz
      change z ∈ cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ false at hz
      rw [hLid_decomp false] at hz
      obtain ⟨u, w, hw_lid, rfl⟩ := Set.mem_iUnion.mp hz
      rw [← (hCup u false).2.2.2.2.2.2.2.1] at hw_lid
      obtain ⟨y₀, ⟨hy₀_c, hy₀_1⟩, rfl⟩ := hw_lid
      rw [(hCup u false).1] at hy₀_c
      obtain ⟨hy0_0, _⟩ := hCylBounds u false y₀ hy₀_c
      let k₂ : ℤ := Int.floor (y₀ 2 + 1 / 2)
      let x₂ : ℝ := y₀ 2 - (k₂ : ℝ)
      have hx2_abs : |x₂| ≤ 1 / 2 := abs_le.mpr
        ⟨by dsimp [x₂, k₂]; linarith [Int.floor_le (y₀ 2 + 1 / 2)],
         by dsimp [x₂, k₂]; linarith [Int.lt_floor_add_one (y₀ 2 + 1 / 2)]⟩
      let x : R3 := BraidClosure.mkR3 (y₀ 0) (1 / 8 : ℝ) x₂
      have hx_lo : torus3Proj x ∈ S_lid_lo := by
        refine ⟨x, ⟨fun i => ?_, ?_, hMkR3_1 _ _ _⟩, rfl⟩
        · fin_cases i
          · simp only [Fin.zero_eta, x, hMkR3_0]
            exact abs_le.mpr ⟨by linarith [hy0_0.1], by linarith [hy0_0.2]⟩
          · simp only [Fin.mk_one, x, hMkR3_1]; norm_num
          · simpa [x, hMkR3_2] using hx2_abs
        · simp only [x, hMkR3_0]; exact abs_le.mpr ⟨by linarith [hy0_0.1], by linarith [hy0_0.2]⟩
      have hx_pos : x ∈ B_A2_pos := by
        rcases hy0_0 with ⟨h0a, h0b⟩; rcases abs_le.mp hx2_abs with ⟨h2a, h2b⟩
        intro i; fin_cases i <;>
          simp only [B_A2_pos, closedBox3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            x, hMkR3_0, hMkR3_1, hMkR3_2] <;>
          exact ⟨by linarith, by linarith⟩
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inr hx_pos
      have hsh : cut2cShiftZ (-(-k₂)) (cut2cAffColPos x) = y₀ := by
        ext i; fin_cases i <;> simp [x, x₂, hy₀_1, cut2cAffColPos, cut2cShiftZ, BraidClosure.mkR3]; ring
      refine ⟨torus3Proj x, hx_lo, ?_⟩
      rw [hg2_A2_proj x hx_S, hGtildeA2_pos x hx_pos]; dsimp [F_std]; congr 1
      rw [hΨ_per_eq false (cut2cAffColPos x) u (-k₂) (hsh ▸ hy₀_c), hsh]

  have hImg_g2A2_hi : g₂_A2_inv '' S_lid_hi = A_hi := by
    ext z; constructor
    · rintro ⟨_, ⟨x, ⟨hc, hx0, hx1⟩, rfl⟩, rfl⟩
      have hx_neg : x ∈ B_A2_neg := by
        rcases abs_le.mp hx0 with ⟨h0a, h0b⟩; rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        intro i; fin_cases i <;> simp [hx1, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inl hx_neg
      rw [hg2_A2_proj x hx_S, hGtildeA2_neg x hx_neg]
      have haff1 : (cut2cAffColNeg x) 1 = 1 := by simp [cut2cAffColNeg, hx1, hMkR3_1]; norm_num
      obtain ⟨u, k, hmem⟩ := hStarCoverStrip true (cut2cAffColNeg x)
        (by simp only [cut2cAffColNeg, AffineMap.coe_mk, hMkR3_0]; exact abs_le.mp hx0)
        (by rw [haff1]; norm_num)
      change F_std true (cut2cAffColNeg x) ∈ A_hi
      rw [show A_hi = cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ true from rfl, hLid_decomp true]
      refine Set.mem_iUnion.mpr ⟨u, _, ?_, rfl⟩
      rw [hΨ_per_eq true _ u k hmem, ← (hCup u true).2.2.2.2.2.2.2.1]
      exact ⟨cut2cShiftZ (-k) (cut2cAffColNeg x),
        ⟨by rw [(hCup u true).1]; exact hmem, by simp [cut2cShiftZ, haff1, hMkR3_1]⟩, rfl⟩
    · intro hz
      change z ∈ cut2eWeightedLidSet K' ι_K' h' c₁ δ C'₂ true at hz
      rw [hLid_decomp true] at hz
      obtain ⟨u, w, hw_lid, rfl⟩ := Set.mem_iUnion.mp hz
      rw [← (hCup u true).2.2.2.2.2.2.2.1] at hw_lid
      obtain ⟨y₀, ⟨hy₀_c, hy₀_1⟩, rfl⟩ := hw_lid
      rw [(hCup u true).1] at hy₀_c
      obtain ⟨hy0_0, _⟩ := hCylBounds u true y₀ hy₀_c
      let k₂ : ℤ := Int.floor (y₀ 2 + 1 / 2)
      let x₂ : ℝ := y₀ 2 - (k₂ : ℝ)
      have hx2_abs : |x₂| ≤ 1 / 2 := abs_le.mpr
        ⟨by dsimp [x₂, k₂]; linarith [Int.floor_le (y₀ 2 + 1 / 2)],
         by dsimp [x₂, k₂]; linarith [Int.lt_floor_add_one (y₀ 2 + 1 / 2)]⟩
      let x : R3 := BraidClosure.mkR3 (y₀ 0) (-(1 / 8 : ℝ)) x₂
      have hx_hi : torus3Proj x ∈ S_lid_hi := by
        refine ⟨x, ⟨fun i => ?_, ?_, hMkR3_1 _ _ _⟩, rfl⟩
        · fin_cases i
          · simp only [Fin.zero_eta, x, hMkR3_0]
            exact abs_le.mpr ⟨by linarith [hy0_0.1], by linarith [hy0_0.2]⟩
          · simp only [Fin.mk_one, x, hMkR3_1]; norm_num
          · simpa [x, hMkR3_2] using hx2_abs
        · simp only [x, hMkR3_0]; exact abs_le.mpr ⟨by linarith [hy0_0.1], by linarith [hy0_0.2]⟩
      have hx_neg : x ∈ B_A2_neg := by
        rcases hy0_0 with ⟨h0a, h0b⟩; rcases abs_le.mp hx2_abs with ⟨h2a, h2b⟩
        intro i; fin_cases i <;> simp [x, hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inl hx_neg
      have hsh : cut2cShiftZ (-(-k₂)) (cut2cAffColNeg x) = y₀ := by
        ext i; fin_cases i <;> simp [x, x₂, hy₀_1, cut2cAffColNeg, cut2cShiftZ, BraidClosure.mkR3]; ring
      refine ⟨torus3Proj x, hx_hi, ?_⟩
      rw [hg2_A2_proj x hx_S, hGtildeA2_neg x hx_neg]; dsimp [F_std]; congr 1
      rw [hΨ_per_eq true (cut2cAffColNeg x) u (-k₂) (hsh ▸ hy₀_c), hsh]

  
  have hTriVertsSmallZ : ∀ (τ : CombTri N₂), τ ∈ tris₂ → ∀ (k : ℤ)
      (p : ℝ × ℝ), p ∈ tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) →
      ∀ (q : ℝ × ℝ), q ∈ tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) →
        |(p - q).2| < 1 / 3 := by
    intro τ hτ k p hp q hq
    obtain ⟨_, h12_2, _, h13_2, _, h23_2, _⟩ := hTriEdgeSmall τ hτ
    let T₀ := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    let T := cut2eLiftTri2D pFund sh₁ sh₂ τ k
    have hd12 : T.2.1 - T.1 = T₀.2.1 - T₀.1 := by ext <;> simp [T, T₀, cut2eLiftTri2D, cut2eAddZ1] <;> ring
    have hd13 : T.2.2 - T.1 = T₀.2.2 - T₀.1 := by ext <;> simp [T, T₀, cut2eLiftTri2D, cut2eAddZ1] <;> ring
    have hd23 : T.2.2 - T.2.1 = T₀.2.2 - T₀.2.1 := by ext <;> simp [T, T₀, cut2eLiftTri2D, cut2eAddZ1] <;> ring
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · simp
    · rw [show T.1 - T.2.1 = -(T₀.2.1 - T₀.1) by rw [← hd12]; abel, Prod.snd_neg, abs_neg]; exact h12_2
    · rw [show T.1 - T.2.2 = -(T₀.2.2 - T₀.1) by rw [← hd13]; abel, Prod.snd_neg, abs_neg]; exact h13_2
    · rw [hd12]; exact h12_2
    · simp
    · rw [show T.2.1 - T.2.2 = -(T₀.2.2 - T₀.2.1) by rw [← hd23]; abel, Prod.snd_neg, abs_neg]; exact h23_2
    · rw [hd13]; exact h13_2
    · rw [hd23]; exact h23_2
    · simp

  have hRelShiftUniqZ : ∀ (a c : Fin N₂) (da dc ea ec : ℤ),
      |(cut2eAddZ1 (pFund c) dc - cut2eAddZ1 (pFund a) da).2| < 1 / 3 →
      |(cut2eAddZ1 (pFund c) ec - cut2eAddZ1 (pFund a) ea).2| < 1 / 3 →
      dc - da = ec - ea := by
    intro a c da dc ea ec h1 h2
    have heq : (((dc - da) - (ec - ea) : ℤ) : ℝ) =
        (cut2eAddZ1 (pFund c) dc - cut2eAddZ1 (pFund a) da).2 -
        (cut2eAddZ1 (pFund c) ec - cut2eAddZ1 (pFund a) ea).2 := by
      push_cast; simp [cut2eAddZ1]; ring
    rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
    rcases abs_lt.mp h2 with ⟨h2a, h2b⟩
    have hlo : (-1 : ℝ) < (((dc - da) - (ec - ea) : ℤ) : ℝ) := by linarith
    have hhi : (((dc - da) - (ec - ea) : ℤ) : ℝ) < (1 : ℝ) := by linarith
    have hzlo : (-1 : ℤ) < (dc - da) - (ec - ea) := by exact_mod_cast hlo
    have hzhi : (dc - da) - (ec - ea) < (1 : ℤ) := by exact_mod_cast hhi
    omega

  have hCoreDiffZ1 : ∀ (u₁ u₂ : Fin N₂) (y'₁ y'₂ : R3) (b₁ b₂ : Bool),
      y'₁ ∈ CylOf u₁ b₁ → y'₂ ∈ CylOf u₂ b₂ → y'₁ 1 = 0 → y'₂ 1 = 0 →
      Ψ_cup u₁ b₁ y'₁ = Ψ_cup u₂ b₂ y'₂ →
      y'₁ 0 = y'₂ 0 ∧ ∃ Δ : ℤ, y'₁ 2 = y'₂ 2 + (Δ : ℝ) := by
    intro u₁ u₂ y'₁ y'₂ b₁ b₂ hy₁ hy₂ hy₁_0 hy₂_0 hEq
    obtain ⟨_, i₁, hi₁_cond, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hy₁_eq⟩ :=
      hCylZeroDecomp u₁ b₁ y'₁ hy₁ hy₁_0
    obtain ⟨_, i₂, hi₂_cond, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, hy₂_eq⟩ :=
      hCylZeroDecomp u₂ b₂ y'₂ hy₂ hy₂_0
    have hCore₁ := (hCup u₁ b₁).2.2.2.2.2.2.2.2.1 i₁ hi₁_cond
      (Nat.lt_of_lt_of_eq i₁.isLt (hQlen u₁).symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) (hQlen u₁).symm)
      α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum (by rw [← hy₁_eq, (hCup u₁ b₁).1]; exact hy₁)
    have hCore₂ := (hCup u₂ b₂).2.2.2.2.2.2.2.2.1 i₂ hi₂_cond
      (Nat.lt_of_lt_of_eq i₂.isLt (hQlen u₂).symm)
      (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) (hQlen u₂).symm)
      β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβ_sum (by rw [← hy₂_eq, (hCup u₂ b₂).1]; exact hy₂)
    rw [← hy₁_eq] at hCore₁; rw [← hy₂_eq] at hCore₂
    have hVecEq := hCore₁.symm.trans (hEq.trans hCore₂)
    let next₁ : Fin (usOf u₁).length := ⟨(i₁.val + 1) % (usOf u₁).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)⟩
    let next₂ : Fin (usOf u₂).length := ⟨(i₂.val + 1) % (usOf u₂).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)⟩
    let a₁ : Fin 3 → Fin N₂ := ![u₁, (usOf u₁)[i₁.val]'i₁.isLt, (usOf u₁)[next₁.val]'next₁.isLt]
    let a₂ : Fin 3 → Fin N₂ := ![u₂, (usOf u₂)[i₂.val]'i₂.isLt, (usOf u₂)[next₂.val]'next₂.isLt]
    let d₁ : Fin 3 → ℤ := ![0, shOf u₁ i₁, shOf u₁ next₁]
    let d₂ : Fin 3 → ℤ := ![0, shOf u₂ i₂, shOf u₂ next₂]
    let w₁ : Fin 3 → ℝ := ![α₀, α₁, α₂]
    let w₂ : Fin 3 → ℝ := ![β₀, β₁, β₂]
    let V₁ : Fin 3 → ℝ × ℝ := fun r => cut2eAddZ1 (pFund (a₁ r)) (d₁ r)
    let V₂ : Fin 3 → ℝ × ℝ := fun s => cut2eAddZ1 (pFund (a₂ s)) (d₂ s)
    have hInj_a : ∀ (u : Fin N₂) (idx : Fin (usOf u).length),
        Function.Injective (![u, (usOf u)[idx.val]'idx.isLt,
          (usOf u)[(idx.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))] : Fin 3 → Fin N₂) := by
      intro u idx r s hrs
      have hk := (hFanLink u).1; have hnd := (hFanLink u).2.1; have hnot := (hFanLink u).2.2.1
      have hne_adj : idx.val ≠ (idx.val + 1) % (usOf u).length := by
        by_cases hl : idx.val + 1 = (usOf u).length
        · rw [hl, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hNotEqMem : ∀ {α : Type} {a c : α} {L : List α}, a ∉ L → c ∈ L → a ≠ c :=
        fun hna hc h => hna (h ▸ hc)
      fin_cases r <;> fin_cases s
      · rfl
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs.symm
      · rfl
      · exfalso; dsimp at hrs; exact hne_adj ((List.Nodup.getElem_inj_iff hnd).mp hrs)
      · exfalso; dsimp at hrs; exact hNotEqMem hnot (List.getElem_mem _) hrs.symm
      · exfalso; dsimp at hrs; exact hne_adj ((List.Nodup.getElem_inj_iff hnd).mp hrs.symm)
      · rfl
    have hInj_a1 : Function.Injective a₁ := hInj_a u₁ i₁
    have hInj_a2 : Function.Injective a₂ := hInj_a u₂ i₂
    have hcond₁_prop : (u₁ ∉ cyc₂_m ∧ u₁ ∉ cyc₂_p) ∨ i₁.val + 1 < (usOf u₁).length :=
      hi₁_cond.imp of_decide_eq_true id
    have hcond₂_prop : (u₂ ∉ cyc₂_m ∧ u₂ ∉ cyc₂_p) ∨ i₂.val + 1 < (usOf u₂).length :=
      hi₂_cond.imp of_decide_eq_true id
    have hSmall₁ : ∀ r s : Fin 3, |(V₁ r - V₁ s).2| < 1 / 3 := by
      obtain ⟨_, τ₁, hτ₁, μ₁, _, hverts₁⟩ := hFanTriLift u₁ i₁ hcond₁_prop
      have hV1_in : ∀ r : Fin 3, V₁ r ∈ tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ μ₁) := by
        intro r; rw [hverts₁]; fin_cases r
        · left; exact hAddZ1_zero _
        · right; left; simp [V₁, a₁, d₁]
        · right; right; simp [V₁, a₁, d₁, next₁]
      exact fun r s => hTriVertsSmallZ τ₁ hτ₁ μ₁ (V₁ r) (hV1_in r) (V₁ s) (hV1_in s)
    have hSmall₂ : ∀ r s : Fin 3, |(V₂ r - V₂ s).2| < 1 / 3 := by
      obtain ⟨_, τ₂, hτ₂, μ₂, _, hverts₂⟩ := hFanTriLift u₂ i₂ hcond₂_prop
      have hV2_in : ∀ r : Fin 3, V₂ r ∈ tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ μ₂) := by
        intro r; rw [hverts₂]; fin_cases r
        · left; exact hAddZ1_zero _
        · right; left; simp [V₂, a₂, d₂]
        · right; right; simp [V₂, a₂, d₂, next₂]
      exact fun r s => hTriVertsSmallZ τ₂ hτ₂ μ₂ (V₂ r) (hV2_in r) (V₂ s) (hV2_in s)
    have hEvalAt : ∀ u : Fin N₂,
        (∑ r : Fin 3, if u = a₁ r then w₁ r else 0) =
        (∑ s : Fin 3, if u = a₂ s then w₂ s else 0) := by
      intro u
      have hTermEq : ∀ (x : Fin N₂) (c : ℝ),
          (c • simpBarycenter K'.n {vMap x}) (vMap u) = if u = x then c else 0 := by
        intro x c; unfold simpBarycenter
        by_cases hux : u = x
        · subst hux; simp
        · have hvne : vMap u ≠ vMap x := fun h => hux (hInj_vMap h)
          simp [hux, hvne]
      have hval := congrFun hVecEq (vMap u)
      simp only [Pi.add_apply] at hval
      rw [hTermEq, hTermEq, hTermEq, hTermEq, hTermEq, hTermEq] at hval
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      exact hval
    have hLhs_at : ∀ r : Fin 3, (∑ r' : Fin 3, if a₁ r = a₁ r' then w₁ r' else 0) = w₁ r :=
      fun r => by simp only [hInj_a1.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hRhs_at : ∀ s : Fin 3, (∑ s' : Fin 3, if a₂ s = a₂ s' then w₂ s' else 0) = w₂ s :=
      fun s => by simp only [hInj_a2.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    obtain ⟨r₀, hr₀_pos⟩ : ∃ r₀ : Fin 3, 0 < w₁ r₀ := by
      by_contra! hall
      have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
      dsimp [w₁] at h0 h1 h2; linarith
    obtain ⟨s₀, hs₀_eq⟩ : ∃ s₀ : Fin 3, a₁ r₀ = a₂ s₀ := by
      by_contra! hno
      have hr₀_sum_pos : 0 < ∑ s : Fin 3, if a₁ r₀ = a₂ s then w₂ s else 0 := by
        rw [← hEvalAt (a₁ r₀), hLhs_at r₀]; exact hr₀_pos
      simp only [hno, ↓reduceIte, Finset.sum_const_zero] at hr₀_sum_pos; linarith
    let Δ : ℤ := d₁ r₀ - d₂ s₀
    have hTermMatch : ∀ r : Fin 3,
        w₁ r • V₁ r = ∑ s : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • cut2eAddZ1 (V₂ s) Δ := by
      intro r
      by_cases hmatch : ∃ s₁ : Fin 3, a₁ r = a₂ s₁
      · obtain ⟨s₁, hs₁⟩ := hmatch
        have hw_eq : w₁ r = w₂ s₁ := by
          have he := hEvalAt (a₁ r); rw [hLhs_at r, hs₁, hRhs_at s₁] at he; exact he
        have hrhs_collapse :
            (∑ s : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • cut2eAddZ1 (V₂ s) Δ) =
            w₂ s₁ • cut2eAddZ1 (V₂ s₁) Δ := by
          have hiff : ∀ s : Fin 3, (a₁ r = a₂ s) ↔ (s₁ = s) := fun s => by rw [hs₁]; exact hInj_a2.eq_iff
          simp only [hiff]; rw [Fin.sum_univ_three]; fin_cases s₁ <;> simp
        rw [hrhs_collapse, hw_eq]; congr 1
        have hsm1 := hSmall₁ r r₀; have hsm2 := hSmall₂ s₁ s₀
        dsimp [V₁, V₂] at hsm1 hsm2 ⊢
        rw [hs₀_eq, hs₁] at hsm1; rw [hs₁]
        have hd := hRelShiftUniqZ (a₂ s₀) (a₂ s₁) (d₁ r₀) (d₁ r) (d₂ s₀) (d₂ s₁) hsm1 hsm2
        rw [hAddZ1_add]; congr 1; dsimp [Δ]; omega
      · simp only [not_exists] at hmatch
        have hw_zero : w₁ r = 0 := by
          have he := hEvalAt (a₁ r); rw [hLhs_at r] at he
          simpa [hmatch] using he
        simp only [hw_zero, zero_smul, hmatch, ↓reduceIte, Finset.sum_const_zero]
    have hWeightSwap : ∀ s : Fin 3, (∑ r : Fin 3, if a₁ r = a₂ s then w₂ s else 0) = w₂ s := by
      intro s
      by_cases hmatch : ∃ r₁ : Fin 3, a₁ r₁ = a₂ s
      · obtain ⟨r₁, hr₁⟩ := hmatch
        have hiff : ∀ r : Fin 3, (a₁ r = a₂ s) ↔ (r = r₁) := fun r => by rw [← hr₁]; exact hInj_a1.eq_iff
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [not_exists] at hmatch
        have hw2_zero : w₂ s = 0 := by
          have he := (hEvalAt (a₂ s)).symm; rw [hRhs_at s] at he
          have hsymm : ∀ r : Fin 3, a₂ s ≠ a₁ r := fun r h => hmatch r h.symm
          simpa [hsymm] using he
        simp only [hmatch, ↓reduceIte, Finset.sum_const_zero, hw2_zero]
    have hq_eq : (y'₁ 0, y'₁ 2) = cut2eAddZ1 (y'₂ 0, y'₂ 2) Δ := by
      have hq₁ : (y'₁ 0, y'₁ 2) = ∑ r : Fin 3, w₁ r • V₁ r := by
        rw [hy₁_eq, Fin.sum_univ_three]
        have hV0 : V₁ 0 = pFund u₁ := hAddZ1_zero _
        have hV1 : V₁ 1 = (QOf u₁)[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt (hQlen u₁).symm) := by simp [V₁, a₁, d₁, QOf]
        have hV2 : V₁ 2 = (QOf u₁)[(i₁.val + 1) % (usOf u₁).length]'(Nat.lt_of_lt_of_eq next₁.isLt (hQlen u₁).symm) := by
          simp [V₁, a₁, d₁, next₁, QOf]
        rw [hV0, hV1, hV2]
        ext <;> simp [w₁, cut2cMkColPt, hMkR3_0, hMkR3_2, add_assoc]
      have hq₂ : (y'₂ 0, y'₂ 2) = ∑ s : Fin 3, w₂ s • V₂ s := by
        rw [hy₂_eq, Fin.sum_univ_three]
        have hV0 : V₂ 0 = pFund u₂ := hAddZ1_zero _
        have hV1 : V₂ 1 = (QOf u₂)[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt (hQlen u₂).symm) := by simp [V₂, a₂, d₂, QOf]
        have hV2 : V₂ 2 = (QOf u₂)[(i₂.val + 1) % (usOf u₂).length]'(Nat.lt_of_lt_of_eq next₂.isLt (hQlen u₂).symm) := by
          simp [V₂, a₂, d₂, next₂, QOf]
        rw [hV0, hV1, hV2]
        ext <;> simp [w₂, cut2cMkColPt, hMkR3_0, hMkR3_2, add_assoc]
      have hSumShift : (∑ s : Fin 3, w₂ s • cut2eAddZ1 (V₂ s) Δ) =
          cut2eAddZ1 (∑ s : Fin 3, w₂ s • V₂ s) Δ := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]; dsimp [w₂]; ext
        · simp [cut2eAddZ1]
        · simp only [cut2eAddZ1, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc β₀ * ((V₂ 0).2 + ↑Δ) + β₁ * ((V₂ 1).2 + ↑Δ) + β₂ * ((V₂ 2).2 + ↑Δ)
              = β₀ * (V₂ 0).2 + β₁ * (V₂ 1).2 + β₂ * (V₂ 2).2 + (β₀ + β₁ + β₂) * ↑Δ := by ring
            _ = β₀ * (V₂ 0).2 + β₁ * (V₂ 1).2 + β₂ * (V₂ 2).2 + ↑Δ := by rw [hβ_sum]; ring
      calc (y'₁ 0, y'₁ 2) = ∑ r : Fin 3, w₁ r • V₁ r := hq₁
        _ = ∑ r : Fin 3, ∑ s : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • cut2eAddZ1 (V₂ s) Δ :=
              Finset.sum_congr rfl fun r _ => hTermMatch r
        _ = ∑ s : Fin 3, ∑ r : Fin 3, (if a₁ r = a₂ s then w₂ s else 0) • cut2eAddZ1 (V₂ s) Δ := Finset.sum_comm
        _ = ∑ s : Fin 3, (∑ r : Fin 3, if a₁ r = a₂ s then w₂ s else 0) • cut2eAddZ1 (V₂ s) Δ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_smul.symm
        _ = ∑ s : Fin 3, w₂ s • cut2eAddZ1 (V₂ s) Δ :=
              Finset.sum_congr rfl fun s _ => by rw [hWeightSwap s]
        _ = cut2eAddZ1 (y'₂ 0, y'₂ 2) Δ := by rw [hSumShift, hq₂]
    exact ⟨congrArg Prod.fst hq_eq, ⟨Δ, congrArg Prod.snd hq_eq⟩⟩

  have hInj_g2A2inv : Set.InjOn g₂_A2_inv P_A2 := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEqG
    rw [hg2_A2_proj x₁ hx₁, hg2_A2_proj x₂ hx₂] at hEqG
    have hDecompPt : ∀ x ∈ S_A2,
        ∃ (b : Bool) (y : R3), y ∈ cut2cBStd ∧ G_tilde_A2 x = ι_K' (Ψ_per b y) ∧
          (y 0, y 2) = (x 0, x 2) ∧
          (if b then x ∈ B_A2_neg ∧ y 1 = (4 + 8 * x 1) / 3
           else x ∈ B_A2_pos ∧ y 1 = (4 - 8 * x 1) / 3) := by
      intro x hx; rw [hS_A2_eq] at hx
      rcases hx with hx_neg | hx_pos
      · refine ⟨true, cut2cAffColNeg x, hAffColNeg_maps x hx_neg, hGtildeA2_neg x hx_neg, ?_, ?_⟩
        · ext <;> simp [cut2cAffColNeg, hMkR3_0, hMkR3_2]
        · exact ⟨hx_neg, by simp [cut2cAffColNeg, hMkR3_1]⟩
      · refine ⟨false, cut2cAffColPos x, hAffColPos_maps x hx_pos, hGtildeA2_pos x hx_pos, ?_, ?_⟩
        · ext <;> simp [cut2cAffColPos, hMkR3_0, hMkR3_2]
        · exact ⟨hx_pos, by simp [cut2cAffColPos, hMkR3_1]⟩
    obtain ⟨b₁, y₁, hy₁_std, hGx₁, hy₁_xz, hy₁_rel⟩ := hDecompPt x₁ hx₁
    obtain ⟨b₂, y₂, hy₂_std, hGx₂, hy₂_xz, hy₂_rel⟩ := hDecompPt x₂ hx₂
    rw [hGx₁, hGx₂] at hEqG
    have hy₁_0 : y₁ 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      have h := hy₁_std 0; simp only [hMkR3_0] at h; exact ⟨by linarith [h.1], h.2⟩
    have hy₁_1 : y₁ 1 ∈ Set.Icc (0 : ℝ) 1 := by simpa [hMkR3_1] using hy₁_std 1
    have hy₂_0 : y₂ 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      have h := hy₂_std 0; simp only [hMkR3_0] at h; exact ⟨by linarith [h.1], h.2⟩
    have hy₂_1 : y₂ 1 ∈ Set.Icc (0 : ℝ) 1 := by simpa [hMkR3_1] using hy₂_std 1
    have hz₁_carr : Ψ_per b₁ y₁ ∈ K'.carrier := by
      obtain ⟨u, hu⟩ := hΨ_per_mem_cup b₁ y₁ hy₁_0 hy₁_1; exact hCupSubCarrier u b₁ hu
    have hz₂_carr : Ψ_per b₂ y₂ ∈ K'.carrier := by
      obtain ⟨u, hu⟩ := hΨ_per_mem_cup b₂ y₂ hy₂_0 hy₂_1; exact hCupSubCarrier u b₂ hu
    have hz_eq : Ψ_per b₁ y₁ = Ψ_per b₂ y₂ := hInj_ιK' hz₁_carr hz₂_carr hEqG
    obtain ⟨u₁, k₁, hy'₁_mem⟩ := hStarCoverStrip b₁ y₁ hy₁_0 hy₁_1
    obtain ⟨u₂, k₂, hy'₂_mem⟩ := hStarCoverStrip b₂ y₂ hy₂_0 hy₂_1
    let y'₁ := cut2cShiftZ (-k₁) y₁
    let y'₂ := cut2cShiftZ (-k₂) y₂
    have hCupEq : Ψ_cup u₁ b₁ y'₁ = Ψ_cup u₂ b₂ y'₂ := by
      rw [← hΨ_per_eq b₁ y₁ u₁ k₁ hy'₁_mem, ← hΨ_per_eq b₂ y₂ u₂ k₂ hy'₂_mem]
      exact hz_eq
    have hCyl₁ : y'₁ ∈ {x : R3 | ∃ T ∈ cupTets u₁ b₁, x ∈ polyCellSet (tetCell T)} :=
      (hCup u₁ b₁).1.symm ▸ hy'₁_mem
    have hCyl₂ : y'₂ ∈ {x : R3 | ∃ T ∈ cupTets u₂ b₂, x ∈ polyCellSet (tetCell T)} :=
      (hCup u₂ b₂).1.symm ▸ hy'₂_mem
    have hInv₁ := (hCup u₁ b₁).2.2.2.2.2.2.2.2.2.2.2 y'₁ hCyl₁
    have hInv₂ := (hCup u₂ b₂).2.2.2.2.2.2.2.2.2.2.2 y'₂ hCyl₂
    rcases eq_or_lt_of_le hy₁_1.1 with hy₁_zero | hy₁_pos
    · 
      have hy'₁_1 : y'₁ 1 = 0 := by simp [y'₁, cut2cShiftZ, hMkR3_1, ← hy₁_zero]
      have hOutZero : ∀ w : Fin K'.n, w ∉ C'₂ → Ψ_cup u₂ b₂ y'₂ w = 0 := by
        rw [← hCupEq]; exact hInv₁.2.1.mp hy'₁_1
      have hy'₂_1 : y'₂ 1 = 0 := hInv₂.2.1.mpr hOutZero
      have hy₂_zero : y₂ 1 = 0 := by simpa [y'₂, cut2cShiftZ, hMkR3_1] using hy'₂_1
      have hx₁_half : x₁ 1 = -(1 / 2 : ℝ) ∨ x₁ 1 = (1 / 2 : ℝ) := by
        cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₁_rel
        · right; linarith [hy₁_rel.2]
        · left; linarith [hy₁_rel.2]
      have hx₂_half : x₂ 1 = -(1 / 2 : ℝ) ∨ x₂ 1 = (1 / 2 : ℝ) := by
        cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₂_rel
        · right; linarith [hy₂_rel.2]
        · left; linarith [hy₂_rel.2]
      have hProj1 : (QuotientAddGroup.mk (x₁ 1) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x₂ 1) := by
        rw [hAddCircleDiff]
        rcases hx₁_half with h1 | h1 <;> rcases hx₂_half with h2 | h2 <;> rw [h1, h2]
        · exact ⟨0, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
      obtain ⟨hy'0_eq, Δ, hy'2_diff⟩ := hCoreDiffZ1 u₁ u₂ y'₁ y'₂ b₁ b₂ hy'₁_mem hy'₂_mem hy'₁_1 hy'₂_1 hCupEq
      have hx0_eq : x₁ 0 = x₂ 0 := by
        have h1 : y₁ 0 = x₁ 0 := congrArg Prod.fst hy₁_xz
        have h2 : y₂ 0 = x₂ 0 := congrArg Prod.fst hy₂_xz
        simpa [y'₁, y'₂, cut2cShiftZ, hMkR3_0, h1, h2] using hy'0_eq
      have hProj2 : (QuotientAddGroup.mk (x₁ 2) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x₂ 2) := by
        rw [hAddCircleDiff]
        have h1 : y₁ 2 = x₁ 2 := congrArg Prod.snd hy₁_xz
        have h2 : y₂ 2 = x₂ 2 := congrArg Prod.snd hy₂_xz
        simp only [y'₁, y'₂, cut2cShiftZ, hMkR3_2, h1, h2] at hy'2_diff
        exact ⟨Δ + k₁ - k₂, by push_cast at hy'2_diff ⊢; linarith⟩
      unfold torus3Proj; rw [hx0_eq, hProj1, hProj2]
    · 
      have hy'₁_pos : 0 < y'₁ 1 := by simpa [y'₁, cut2cShiftZ, hMkR3_1] using hy₁_pos
      obtain ⟨⟨w₀, hw₀_notC, hw₀_pos⟩, hw₀_side₁⟩ := hInv₁.2.2.1 hy'₁_pos
      have hSide₁ : cut2cSidePred h' c₁ b₁ w₀ := hw₀_side₁ w₀ hw₀_notC hw₀_pos
      have hy'₂_pos : 0 < y'₂ 1 := by
        have hy'₂_nn : 0 ≤ y'₂ 1 := by simpa [y'₂, cut2cShiftZ, hMkR3_1] using hy₂_1.1
        rcases eq_or_lt_of_le hy'₂_nn with hz | hpos
        · exfalso
          have h0 : Ψ_cup u₂ b₂ y'₂ w₀ = 0 := hInv₂.2.1.mp hz.symm w₀ hw₀_notC
          rw [← hCupEq] at h0; linarith
        · exact hpos
      have hw₀_pos₂ : 0 < Ψ_cup u₂ b₂ y'₂ w₀ := hCupEq ▸ hw₀_pos
      have hSide₂ : cut2cSidePred h' c₁ b₂ w₀ := (hInv₂.2.2.1 hy'₂_pos).2 w₀ hw₀_notC hw₀_pos₂
      have hb_eq : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp only [cut2cSidePred, ↓reduceIte, Bool.false_eq_true] at hSide₁ hSide₂
        · rfl
        · exfalso; linarith
        · exfalso; linarith
        · rfl
      subst hb_eq
      have hz_tie : Ψ_cup u₁ b₁ y'₁ (vMap u₂) = Ψ_cup u₁ b₁ y'₁ (vMap u₁) :=
        le_antisymm (hInv₁.1 u₂) (hCupEq ▸ hInv₂.1 u₁)
      have hSame01_and_Z1 : y₁ 0 = y₂ 0 ∧ y₁ 1 = y₂ 1 ∧ ∃ k : ℤ, y₁ 2 = y₂ 2 + (k : ℝ) := by
        by_cases hu_eq : u₂ = u₁
        · subst hu_eq
          have hinj := (hCup u₂ b₁).2.2.2.2.1 hCyl₁ hCyl₂ hCupEq
          have h0 : y₁ 0 = y₂ 0 := by simpa [y'₁, y'₂, cut2cShiftZ, hMkR3_0] using congrArg (fun p : R3 => p 0) hinj
          have h1 : y₁ 1 = y₂ 1 := by simpa [y'₁, y'₂, cut2cShiftZ, hMkR3_1] using congrArg (fun p : R3 => p 1) hinj
          have h2 := congrArg (fun p : R3 => p 2) hinj
          simp only [y'₁, y'₂, cut2cShiftZ, hMkR3_2] at h2
          exact ⟨h0, h1, ⟨k₁ - k₂, by push_cast at h2 ⊢; linarith⟩⟩
        · obtain ⟨i, hi_u2, hy'₁_wall⟩ := hInv₁.2.2.2 u₂ hu_eq hz_tie (hQlen u₁)
          obtain ⟨hy''_mem, hCupShift⟩ := hWallShiftCompat u₁ i b₁ y'₁ hy'₁_wall
          subst hi_u2
          have hCyl₁' : cut2cShiftZ (-(shOf u₁ i)) y'₁ ∈
              {x : R3 | ∃ T ∈ cupTets ((usOf u₁)[i.val]'i.isLt) b₁, x ∈ polyCellSet (tetCell T)} :=
            (hCup _ b₁).1.symm ▸ hy''_mem
          have hinj := (hCup ((usOf u₁)[i.val]'i.isLt) b₁).2.2.2.2.1 hCyl₁' hCyl₂ (hCupShift.symm.trans hCupEq)
          have h0 : y₁ 0 = y₂ 0 := by
            simpa [y'₁, y'₂, cut2cShiftZ, hMkR3_0] using congrArg (fun p : R3 => p 0) hinj
          have h1 : y₁ 1 = y₂ 1 := by
            simpa [y'₁, y'₂, cut2cShiftZ, hMkR3_1] using congrArg (fun p : R3 => p 1) hinj
          have h2 := congrArg (fun p : R3 => p 2) hinj
          simp only [y'₁, y'₂, cut2cShiftZ, hMkR3_2] at h2
          exact ⟨h0, h1, ⟨k₁ + shOf u₁ i - k₂, by push_cast at h2 ⊢; linarith⟩⟩
      obtain ⟨hy0_eq, hy1_eq, k, hy2_k⟩ := hSame01_and_Z1
      have hx0_eq : x₁ 0 = x₂ 0 := (congrArg Prod.fst hy₁_xz).symm.trans (hy0_eq.trans (congrArg Prod.fst hy₂_xz))
      have hx1_eq : x₁ 1 = x₂ 1 := by
        cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy₁_rel hy₂_rel <;>
          linarith [hy₁_rel.2, hy₂_rel.2]
      have hProj2 : (QuotientAddGroup.mk (x₁ 2) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x₂ 2) := by
        rw [hAddCircleDiff]
        have h1 : y₁ 2 = x₁ 2 := congrArg Prod.snd hy₁_xz
        have h2 : y₂ 2 = x₂ 2 := congrArg Prod.snd hy₂_xz
        exact ⟨k, by linarith⟩
      unfold torus3Proj; rw [hx0_eq, hx1_eq, hProj2]

  
  have h12δ_pos : 0 < 1 - 2 * δ := by linarith
  have h4_12δ_ne : 4 * (1 - 2 * δ) ≠ 0 := by linarith
  have h8δ_ne : 8 * δ ≠ 0 := by linarith
  have hSigma_per : ∀ (t : ℝ) (m : ℤ),
      cut2cSigma1 c₁ δ (t + (m : ℝ)) = cut2cSigma1 c₁ δ t + (m : ℝ) := by
    intro t m; unfold cut2cSigma1
    have hfl : Int.floor (t + (m : ℝ) + 1 / 8) = Int.floor (t + 1 / 8) + m := by
      rw [show t + (m : ℝ) + 1 / 8 = (t + 1 / 8) + (m : ℝ) by ring, Int.floor_add_intCast]
    have ht0 : (t + (m : ℝ)) + ((-(Int.floor (t + 1 / 8) + m) : ℤ) : ℝ) =
        t + ((-Int.floor (t + 1 / 8) : ℤ) : ℝ) := by push_cast; ring
    dsimp only; rw [hfl, ht0]; split_ifs <;> push_cast <;> ring

  let σ₀ : ℝ → ℝ := fun t =>
    if t ≤ 1 / 8 then (c₁ - 1 / 2) + 4 * (1 - 2 * δ) * t
    else c₁ + (8 * δ / 3) * (t - 1 / 2)
  have hCont_σ₀ : Continuous σ₀ := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact continuous_const.add (continuous_const.mul continuous_id)
    · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    · intro t ht; rw [ht]; ring
  have hEq_σ_Icc : Set.EqOn (cut2cSigma1 c₁ δ) σ₀ (Set.Icc (-1 / 8 : ℝ) (7 / 8)) := by
    intro t ⟨ht1, ht2⟩
    rcases lt_or_eq_of_le ht2 with hlt | rfl
    · have hfl : Int.floor (t + 1 / 8) = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      unfold cut2cSigma1; dsimp only; rw [hfl]; push_cast
      rw [show t + -0 = t by ring]; dsimp [σ₀]
      by_cases h : t ≤ 1 / 8 <;> simp [h]
    · have hfl : Int.floor ((7 / 8 : ℝ) + 1 / 8) = 1 := by norm_num
      unfold cut2cSigma1; dsimp only; rw [hfl]; push_cast
      have hle1 : (7 / 8 : ℝ) + -1 ≤ 1 / 8 := by norm_num
      have hgt2 : ¬ ((7 / 8 : ℝ) ≤ 1 / 8) := by norm_num
      simp only [σ₀, hle1, hgt2, ↓reduceIte]; ring

  let F_sig : ℝ → AddCircle (1 : ℝ) := fun t => QuotientAddGroup.mk (cut2cSigma1 c₁ δ t)
  have hFsig_end : F_sig (-1 / 8) = F_sig (-1 / 8 + 1) := by
    dsimp [F_sig]
    rw [show (-1 / 8 : ℝ) + 1 = (-1 / 8 : ℝ) + ((1 : ℤ) : ℝ) by norm_num, hSigma_per, hAddCircleDiff]
    exact ⟨-1, by push_cast; ring⟩
  have hContOn_Fsig : ContinuousOn F_sig (Set.Icc (-1 / 8) (-1 / 8 + 1)) := by
    rw [show Set.Icc (-1 / 8 : ℝ) (-1 / 8 + 1) = Set.Icc (-1 / 8) (7 / 8) by norm_num]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn (hCont_σ₀.continuousOn.congr hEq_σ_Icc)
  let θ_fun : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := AddCircle.liftIco (1 : ℝ) (-1 / 8) F_sig
  have hCont_θ : Continuous θ_fun := AddCircle.liftIco_continuous hFsig_end hContOn_Fsig
  have hθ_mk : ∀ t : ℝ, θ_fun (QuotientAddGroup.mk t) = QuotientAddGroup.mk (cut2cSigma1 c₁ δ t) := by
    intro t
    let k : ℤ := Int.floor (t + 1 / 8)
    let t₀ : ℝ := t - (k : ℝ)
    have ht₀_mem : t₀ ∈ Set.Ico (-1 / 8 : ℝ) (-1 / 8 + 1) :=
      ⟨by dsimp [t₀, k]; linarith [Int.floor_le (t + 1 / 8)],
       by dsimp [t₀, k]; linarith [Int.lt_floor_add_one (t + 1 / 8)]⟩
    have hmk_eq : (QuotientAddGroup.mk t : AddCircle (1 : ℝ)) = QuotientAddGroup.mk t₀ := by
      rw [hAddCircleDiff]; exact ⟨k, by dsimp [t₀]; ring⟩
    rw [hmk_eq]; dsimp only [θ_fun]; rw [AddCircle.liftIco_coe_apply ht₀_mem]
    dsimp [F_sig]
    rw [show t = t₀ + (k : ℝ) by dsimp [t₀]; ring, hSigma_per, hAddCircleDiff]
    exact ⟨-k, by push_cast; ring⟩

  let σ₀_inv : ℝ → ℝ := fun u =>
    if u ≤ c₁ - δ then (u - (c₁ - 1 / 2)) / (4 * (1 - 2 * δ))
    else 1 / 2 + 3 * (u - c₁) / (8 * δ)
  have hCont_σ₀_inv : Continuous σ₀_inv := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact (continuous_id.sub continuous_const).div_const _
    · exact continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
    · intro u hu; rw [hu]
      rw [div_eq_iff h4_12δ_ne]
      have hrhs : (1 / 2 + 3 * (c₁ - δ - c₁) / (8 * δ)) * (4 * (1 - 2 * δ)) =
          (c₁ - δ) - (c₁ - 1 / 2) := by
        have hdiv : 3 * (c₁ - δ - c₁) / (8 * δ) = -(3 / 8 : ℝ) := by
          rw [div_eq_iff h8δ_ne]; ring
        rw [hdiv]; ring
      exact hrhs.symm
  let σ_inv : ℝ → ℝ := fun u =>
    let m : ℤ := -Int.floor (u - (c₁ - 1 + δ))
    σ₀_inv (u + (m : ℝ)) - (m : ℝ)
  have hInv_per : ∀ (u : ℝ) (m : ℤ), σ_inv (u + (m : ℝ)) = σ_inv u + (m : ℝ) := by
    intro u m; dsimp only [σ_inv]
    have hfl : Int.floor (u + (m : ℝ) - (c₁ - 1 + δ)) = Int.floor (u - (c₁ - 1 + δ)) + m := by
      rw [show u + (m : ℝ) - (c₁ - 1 + δ) = (u - (c₁ - 1 + δ)) + (m : ℝ) by ring, Int.floor_add_intCast]
    have hu0 : (u + (m : ℝ)) + ((-(Int.floor (u - (c₁ - 1 + δ)) + m) : ℤ) : ℝ) =
        u + ((-Int.floor (u - (c₁ - 1 + δ)) : ℤ) : ℝ) := by push_cast; ring
    rw [hfl, hu0]; push_cast; ring
  have hInv_Icc : Set.EqOn σ_inv σ₀_inv (Set.Icc (c₁ - 1 + δ) (c₁ + δ)) := by
    intro u ⟨hu1, hu2⟩
    rcases lt_or_eq_of_le hu2 with hlt | rfl
    · have hfl : Int.floor (u - (c₁ - 1 + δ)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      dsimp only [σ_inv]; rw [hfl]; simp
    · have hfl : Int.floor ((c₁ + δ) - (c₁ - 1 + δ)) = 1 := by
        rw [show (c₁ + δ) - (c₁ - 1 + δ) = (1 : ℝ) by ring]; norm_num
      dsimp only [σ_inv]; rw [hfl]; push_cast
      rw [show c₁ + δ + -(1 : ℝ) = c₁ - 1 + δ by ring]
      have hle1 : c₁ - 1 + δ ≤ c₁ - δ := by linarith
      have hgt2 : ¬ (c₁ + δ ≤ c₁ - δ) := by linarith
      simp only [σ₀_inv, hle1, hgt2, ↓reduceIte]
      have h1 : (c₁ - 1 + δ - (c₁ - 1 / 2)) / (4 * (1 - 2 * δ)) = -(1 / 8 : ℝ) := by
        rw [div_eq_iff h4_12δ_ne]; ring
      have h2 : 3 * (c₁ + δ - c₁) / (8 * δ) = (3 / 8 : ℝ) := by
        rw [div_eq_iff h8δ_ne]; ring
      rw [h1, h2]; ring

  let G_sig : ℝ → AddCircle (1 : ℝ) := fun u => QuotientAddGroup.mk (σ_inv u)
  have hGsig_end : G_sig (c₁ - 1 + δ) = G_sig ((c₁ - 1 + δ) + 1) := by
    dsimp [G_sig]
    rw [show (c₁ - 1 + δ) + 1 = (c₁ - 1 + δ) + ((1 : ℤ) : ℝ) by norm_num, hInv_per, hAddCircleDiff]
    exact ⟨-1, by push_cast; ring⟩
  have hContOn_Gsig : ContinuousOn G_sig (Set.Icc (c₁ - 1 + δ) ((c₁ - 1 + δ) + 1)) := by
    rw [show Set.Icc (c₁ - 1 + δ) ((c₁ - 1 + δ) + 1) = Set.Icc (c₁ - 1 + δ) (c₁ + δ) by congr 1; ring]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn (hCont_σ₀_inv.continuousOn.congr hInv_Icc)
  let θ_inv : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := AddCircle.liftIco (1 : ℝ) (c₁ - 1 + δ) G_sig
  have hCont_θinv : Continuous θ_inv := AddCircle.liftIco_continuous hGsig_end hContOn_Gsig
  have hθinv_mk : ∀ u : ℝ, θ_inv (QuotientAddGroup.mk u) = QuotientAddGroup.mk (σ_inv u) := by
    intro u
    let m : ℤ := Int.floor (u - (c₁ - 1 + δ))
    let u₀ : ℝ := u - (m : ℝ)
    have hu₀_mem : u₀ ∈ Set.Ico (c₁ - 1 + δ) ((c₁ - 1 + δ) + 1) :=
      ⟨by dsimp [u₀, m]; linarith [Int.floor_le (u - (c₁ - 1 + δ))],
       by dsimp [u₀, m]; linarith [Int.lt_floor_add_one (u - (c₁ - 1 + δ))]⟩
    have hmk_eq : (QuotientAddGroup.mk u : AddCircle (1 : ℝ)) = QuotientAddGroup.mk u₀ := by
      rw [hAddCircleDiff]; exact ⟨m, by dsimp [u₀]; ring⟩
    rw [hmk_eq]; dsimp only [θ_inv]; rw [AddCircle.liftIco_coe_apply hu₀_mem]
    dsimp [G_sig]
    rw [show u = u₀ + (m : ℝ) by dsimp [u₀]; ring, hInv_per, hAddCircleDiff]
    exact ⟨-m, by push_cast; ring⟩

  have hSigLeft : ∀ t : ℝ, σ_inv (cut2cSigma1 c₁ δ t) = t := by
    intro t
    let k : ℤ := -Int.floor (t + 1 / 8)
    let t₀ : ℝ := t + (k : ℝ)
    have ht₀_lo : -1 / 8 ≤ t₀ := by dsimp [t₀, k]; push_cast; linarith [Int.floor_le (t + 1 / 8)]
    have ht₀_hi : t₀ < 7 / 8 := by dsimp [t₀, k]; push_cast; linarith [Int.lt_floor_add_one (t + 1 / 8)]
    have hSig_t0 : cut2cSigma1 c₁ δ t = σ₀ t₀ - (k : ℝ) := by
      unfold cut2cSigma1; dsimp only [k, t₀, σ₀]; split_ifs <;> rfl
    rw [hSig_t0, show σ₀ t₀ - (k : ℝ) = σ₀ t₀ + ((-k : ℤ) : ℝ) by push_cast; ring, hInv_per]
    have hσ0_mem : σ₀ t₀ ∈ Set.Icc (c₁ - 1 + δ) (c₁ + δ) := by
      dsimp only [σ₀]; split_ifs with hle <;> exact ⟨by nlinarith, by nlinarith⟩
    rw [hInv_Icc hσ0_mem]
    dsimp only [σ₀, σ₀_inv]
    by_cases hle : t₀ ≤ 1 / 8
    · have hle' : (c₁ - 1 / 2) + 4 * (1 - 2 * δ) * t₀ ≤ c₁ - δ := by nlinarith
      simp only [hle, hle', ↓reduceIte]
      have h1 : (c₁ - 1 / 2 + 4 * (1 - 2 * δ) * t₀ - (c₁ - 1 / 2)) / (4 * (1 - 2 * δ)) = t₀ := by
        rw [div_eq_iff h4_12δ_ne]; ring
      rw [h1]; dsimp [t₀]; push_cast; ring
    · have hgt' : ¬ (c₁ + 8 * δ / 3 * (t₀ - 1 / 2) ≤ c₁ - δ) := by nlinarith
      simp only [hle, hgt', ↓reduceIte]
      have h1 : 1 / 2 + 3 * (c₁ + 8 * δ / 3 * (t₀ - 1 / 2) - c₁) / (8 * δ) = t₀ := by
        have h2 : 3 * (c₁ + 8 * δ / 3 * (t₀ - 1 / 2) - c₁) / (8 * δ) = t₀ - 1 / 2 := by
          rw [div_eq_iff h8δ_ne]; ring
        rw [h2]; ring
      rw [h1]; dsimp [t₀]; push_cast; ring

  have hSigRight : ∀ u : ℝ, cut2cSigma1 c₁ δ (σ_inv u) = u := by
    intro u
    let m : ℤ := -Int.floor (u - (c₁ - 1 + δ))
    let u₀ : ℝ := u + (m : ℝ)
    have hu₀_lo : c₁ - 1 + δ ≤ u₀ := by dsimp [u₀, m]; push_cast; linarith [Int.floor_le (u - (c₁ - 1 + δ))]
    have hu₀_hi : u₀ < c₁ + δ := by dsimp [u₀, m]; push_cast; linarith [Int.lt_floor_add_one (u - (c₁ - 1 + δ))]
    have hInv_u0 : σ_inv u = σ₀_inv u₀ - (m : ℝ) := rfl
    rw [hInv_u0, show σ₀_inv u₀ - (m : ℝ) = σ₀_inv u₀ + ((-m : ℤ) : ℝ) by push_cast; ring, hSigma_per]
    have hinv_mem : σ₀_inv u₀ ∈ Set.Icc (-1 / 8 : ℝ) (7 / 8) := by
      dsimp only [σ₀_inv]; split_ifs with hle
      · exact ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith, by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
      · refine ⟨?_, ?_⟩
        · have : -3 / 8 ≤ 3 * (u₀ - c₁) / (8 * δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
          linarith
        · have : 3 * (u₀ - c₁) / (8 * δ) ≤ 3 / 8 := by rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
    rw [hEq_σ_Icc hinv_mem]
    dsimp only [σ₀, σ₀_inv]
    by_cases hle : u₀ ≤ c₁ - δ
    · have hle' : (u₀ - (c₁ - 1 / 2)) / (4 * (1 - 2 * δ)) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      simp only [hle, hle', ↓reduceIte]
      have h1 : 4 * (1 - 2 * δ) * ((u₀ - (c₁ - 1 / 2)) / (4 * (1 - 2 * δ))) = u₀ - (c₁ - 1 / 2) :=
        mul_div_cancel₀ _ h4_12δ_ne
      rw [h1]; dsimp [u₀]; push_cast; ring
    · have hgt' : ¬ (1 / 2 + 3 * (u₀ - c₁) / (8 * δ) ≤ 1 / 8) := by
        have : -3 / 8 < 3 * (u₀ - c₁) / (8 * δ) := by rw [lt_div_iff₀ (by linarith)]; nlinarith
        linarith
      simp only [hle, hgt', ↓reduceIte]
      have h1 : 8 * δ / 3 * (1 / 2 + 3 * (u₀ - c₁) / (8 * δ) - 1 / 2) = u₀ - c₁ := by
        rw [show 1 / 2 + 3 * (u₀ - c₁) / (8 * δ) - 1 / 2 = (3 * (u₀ - c₁)) / (8 * δ) by ring]
        have h2 : (8 * δ) * ((3 * (u₀ - c₁)) / (8 * δ)) = 3 * (u₀ - c₁) := mul_div_cancel₀ _ h8δ_ne
        linarith
      rw [h1]; dsimp [u₀]; push_cast; ring

  let θ₁ : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := {
    toFun := θ_fun
    invFun := θ_inv
    left_inv := fun q => QuotientAddGroup.induction_on q (fun t => by
      change θ_inv (θ_fun (QuotientAddGroup.mk t)) = QuotientAddGroup.mk t
      rw [hθ_mk, hθinv_mk, hSigLeft])
    right_inv := fun q => QuotientAddGroup.induction_on q (fun u => by
      change θ_fun (θ_inv (QuotientAddGroup.mk u)) = QuotientAddGroup.mk u
      rw [hθinv_mk, hθ_mk, hSigRight])
    continuous_toFun := hCont_θ
    continuous_invFun := hCont_θinv }

  obtain ⟨θ₂, hθ₂_mk⟩ : ∃ θ₂ : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ),
      ∀ t : ℝ, θ₂ (QuotientAddGroup.mk t) = QuotientAddGroup.mk (s₂ * t) := by
    rcases hs2_pm with rfl | rfl
    · exact ⟨Homeomorph.refl _, fun t => by simp⟩
    · refine ⟨Homeomorph.neg (AddCircle (1 : ℝ)), fun t => ?_⟩
      change -(QuotientAddGroup.mk t : AddCircle (1 : ℝ)) = QuotientAddGroup.mk ((-1 : ℝ) * t)
      rw [← QuotientAddGroup.mk_neg]; ring_nf

  let Θ_T3 : Torus3 ≃ₜ Torus3 :=
    (Homeomorph.refl (AddCircle (1 : ℝ))).prodCongr (θ₁.prodCongr θ₂)

  have hΘ_proj : ∀ x : R3, Θ_T3 (torus3Proj x) =
      (QuotientAddGroup.mk (x 0),
       QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)),
       QuotientAddGroup.mk (s₂ * x 2)) := by
    intro x
    change (QuotientAddGroup.mk (x 0), θ_fun (QuotientAddGroup.mk (x 1)), θ₂ (QuotientAddGroup.mk (x 2))) = _
    rw [hθ_mk, hθ₂_mk]

  have hWrapHalf : ∀ r : ℝ, ∃ r₀ : ℝ, |r₀| ≤ 1 / 2 ∧
      (QuotientAddGroup.mk r₀ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk r := by
    intro r
    let k : ℤ := Int.floor (r + 1 / 2)
    refine ⟨r - (k : ℝ), abs_le.mpr
      ⟨by dsimp [k]; linarith [Int.floor_le (r + 1 / 2)],
       by dsimp [k]; linarith [Int.lt_floor_add_one (r + 1 / 2)]⟩, ?_⟩
    rw [hAddCircleDiff]; exact ⟨-k, by push_cast; ring⟩

  have hΘ_maps_P1 : Set.MapsTo Θ_T3 P₁ P₁ := by
    rintro _ ⟨x, ⟨hc, hx0⟩, rfl⟩
    obtain ⟨u₁, hu₁_abs, hu₁_mk⟩ := hWrapHalf (cut2cSigma1 c₁ δ (x 1))
    obtain ⟨u₂, hu₂_abs, hu₂_mk⟩ := hWrapHalf (s₂ * x 2)
    let y : R3 := BraidClosure.mkR3 (x 0) u₁ u₂
    refine ⟨y, ⟨fun i => ?_, by simpa [y, hMkR3_0] using hx0⟩, ?_⟩
    · fin_cases i
      · simpa [y, hMkR3_0] using hc 0
      · simpa [y, hMkR3_1] using hu₁_abs
      · simpa [y, hMkR3_2] using hu₂_abs
    · rw [hΘ_proj]; unfold torus3Proj
      simp [y, hMkR3_0, hMkR3_1, hMkR3_2, hu₁_mk, hu₂_mk]

  have hΘinv_maps_P1 : Set.MapsTo Θ_T3.symm P₁ P₁ := by
    rintro _ ⟨y, ⟨hc, hy0⟩, rfl⟩
    obtain ⟨v_raw, hv_mk⟩ := QuotientAddGroup.mk_surjective (θ₂.symm (QuotientAddGroup.mk (y 2)))
    obtain ⟨t₁, ht₁_abs, ht₁_mk⟩ := hWrapHalf (σ_inv (y 1))
    obtain ⟨t₂, ht₂_abs, ht₂_mk⟩ := hWrapHalf v_raw
    let x : R3 := BraidClosure.mkR3 (y 0) t₁ t₂
    have hx_P1 : torus3Proj x ∈ P₁ := by
      refine ⟨x, ⟨fun i => ?_, by simpa [x, hMkR3_0] using hy0⟩, rfl⟩
      fin_cases i
      · simpa [x, hMkR3_0] using hc 0
      · simpa [x, hMkR3_1] using ht₁_abs
      · simpa [x, hMkR3_2] using ht₂_abs
    have hΘx : Θ_T3 (torus3Proj x) = torus3Proj y := by
      change (QuotientAddGroup.mk (x 0), θ_fun (QuotientAddGroup.mk (x 1)), θ₂ (QuotientAddGroup.mk (x 2))) =
        (QuotientAddGroup.mk (y 0), QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2))
      simp only [x, hMkR3_0, hMkR3_1, hMkR3_2]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · rw [ht₁_mk, hθ_mk, hSigRight]
      · rw [ht₂_mk, hv_mk, θ₂.apply_symm_apply]
    rw [← hΘx, Θ_T3.symm_apply_apply]; exact hx_P1

  let g₂_P1_inv : Torus3 → (Fin W₁₁.n → ℝ) := g'₁_slab_inv ∘ Θ_T3
  have hCont_g2P1inv : ContinuousOn g₂_P1_inv P₁ :=
    hCont_g1inv.comp Θ_T3.continuous.continuousOn hΘ_maps_P1
  have hMaps_g2P1inv : Set.MapsTo g₂_P1_inv P₁ X₁ := hMaps_g1inv.comp hΘ_maps_P1
  have hInj_g2P1inv : Set.InjOn g₂_P1_inv P₁ := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := hg1_right (Θ_T3 q₁) (hΘ_maps_P1 hq₁)
    have h2 := hg1_right (Θ_T3 q₂) (hΘ_maps_P1 hq₂)
    have hΘeq : Θ_T3 q₁ = Θ_T3 q₂ := h1.symm.trans ((congrArg g'₁_slab heq).trans h2)
    exact Θ_T3.injective hΘeq
  have hSurj_g2P1inv : ∀ w ∈ X₁, ∃ q ∈ P₁, g₂_P1_inv q = w := by
    intro w hw
    refine ⟨Θ_T3.symm (g'₁_slab w), hΘinv_maps_P1 (hMaps_g1 hw), ?_⟩
    dsimp [g₂_P1_inv]; rw [Θ_T3.apply_symm_apply, hg1_left w hw]

  
  have hCylSignX0 : ∀ (u : Fin N₂) (b : Bool) (y : R3), y ∈ CylOf u b →
      (u ∈ cyc₂_m → y 0 < 0) ∧ (u ∈ cyc₂_p → 0 < y 0) := by
    intro u b y hy
    obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp hy
    dsimp only [CylOf, cut2cSlantedCupModelSet] at hi_mem
    split_ifs at hi_mem with hlen_i
    swap; · cases hi_mem
    let j_idx : Fin (usOf u).length := ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hB_dist := (hFanDistSymm u i).1
    have hC_dist := (hFanDistSymm u j_idx).1
    have hB_eq : (QOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_i.1.symm) =
        cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i) := by simp [QOf]
    have hC_eq : (QOf u)[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hlen_i.1.symm) =
        cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx) := by simp [QOf]
    refine ⟨fun hum => ?_, fun hup => ?_⟩
    · have hp0 : (pFund u).1 = -(1 / 8 : ℝ) := (hpFund_m u).mpr hum
      have hB1_lt : ((QOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_i.1.symm)).1 < 0 := by
        rw [hB_eq]; rcases abs_lt.mp hB_dist with ⟨_, hb⟩; simp [hp0] at hb; linarith
      have hC1_lt : ((QOf u)[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hlen_i.1.symm)).1 < 0 := by
        rw [hC_eq]; rcases abs_lt.mp hC_dist with ⟨_, hc⟩; simp [hp0] at hc; linarith
      have hConvNeg : Convex ℝ {z : R3 | z 0 < 0} := by
        intro z₁ hz₁ z₂ hz₂ a c ha hc hac
        change a * z₁ 0 + c * z₂ 0 < 0
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp at hac; subst hac; simpa using hz₂
        · have : c * z₂ 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (le_of_lt hz₂)
          have : a * z₁ 0 < 0 := mul_neg_of_pos_of_neg ha_pos hz₁
          linarith
      have hSub : ∀ P₀ P₁ P₂ P₃ : R3, P₀ 0 < 0 → P₁ 0 < 0 → P₂ 0 < 0 → P₃ 0 < 0 →
          convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) ⊆ {z : R3 | z 0 < 0} := by
        intro P₀ P₁ P₂ P₃ h0 h1 h2 h3
        refine convexHull_min ?_ hConvNeg
        rintro z (rfl | rfl | rfl | rfl) <;> assumption
      rcases hi_mem with ((((h1 | h2) | h3) | h4) | h5) | h6 <;>
        refine hSub _ _ _ _ ?_ ?_ ?_ ?_ ‹_› <;>
        simp [cut2cMkColPt, hMkR3_0, hp0] <;> linarith
    · have hp0 : (pFund u).1 = (1 / 8 : ℝ) := (hpFund_p u).mpr hup
      have hB1_gt : 0 < ((QOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen_i.1.symm)).1 := by
        rw [hB_eq]; rcases abs_lt.mp hB_dist with ⟨hb, _⟩; simp [hp0] at hb; linarith
      have hC1_gt : 0 < ((QOf u)[j_idx.val]'(Nat.lt_of_lt_of_eq j_idx.isLt hlen_i.1.symm)).1 := by
        rw [hC_eq]; rcases abs_lt.mp hC_dist with ⟨hc, _⟩; simp [hp0] at hc; linarith
      have hConvPos : Convex ℝ {z : R3 | 0 < z 0} := by
        intro z₁ hz₁ z₂ hz₂ a c ha hc hac
        change 0 < a * z₁ 0 + c * z₂ 0
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp at hac; subst hac; simpa using hz₂
        · have : 0 ≤ c * z₂ 0 := mul_nonneg hc (le_of_lt hz₂)
          have : 0 < a * z₁ 0 := mul_pos ha_pos hz₁
          linarith
      have hSub : ∀ P₀ P₁ P₂ P₃ : R3, 0 < P₀ 0 → 0 < P₁ 0 → 0 < P₂ 0 → 0 < P₃ 0 →
          convexHull ℝ ({P₀, P₁, P₂, P₃} : Set R3) ⊆ {z : R3 | 0 < z 0} := by
        intro P₀ P₁ P₂ P₃ h0 h1 h2 h3
        refine convexHull_min ?_ hConvPos
        rintro z (rfl | rfl | rfl | rfl) <;> assumption
      rcases hi_mem with ((((h1 | h2) | h3) | h4) | h5) | h6 <;>
        refine hSub _ _ _ _ ?_ ?_ ?_ ?_ ‹_› <;>
        simp [cut2cMkColPt, hMkR3_0, hp0] <;> linarith

  
  have hSeamAgree : ∀ q ∈ P₁ ∩ P_A2, g₂_P1_inv q = g₂_A2_inv q := by
    rintro _ ⟨⟨x', ⟨hc', hx'0_ge⟩, hproj_eq⟩, ⟨x, hx_SA2, rfl⟩⟩
    obtain ⟨k₀, hk₀⟩ := (hAddCircleDiff (x' 0) (x 0)).mp (Prod.mk.inj hproj_eq).1
    rcases abs_le.mp (hc' 0) with ⟨hx'a, hx'b⟩
    rcases abs_le.mp hx_SA2.2.1 with ⟨hxa, hxb⟩
    have hx'0_eq : x' 0 = x 0 := by
      have hlo : (-1 : ℝ) < (k₀ : ℝ) := by linarith
      have hhi : (k₀ : ℝ) < (1 : ℝ) := by linarith
      have hzlo : (-1 : ℤ) < k₀ := by exact_mod_cast hlo
      have hzhi : k₀ < (1 : ℤ) := by exact_mod_cast hhi
      have hk0_0 : k₀ = 0 := by omega
      subst hk0_0; push_cast at hk₀; linarith
    have hx0_abs : |x 0| = 1 / 8 := le_antisymm hx_SA2.2.1 (hx'0_eq ▸ hx'0_ge)
    have hx0_cases : x 0 = -(1 / 8 : ℝ) ∨ x 0 = (1 / 8 : ℝ) := by
      rcases le_or_gt 0 (x 0) with hnn | hneg
      · right; rw [abs_of_nonneg hnn] at hx0_abs; exact hx0_abs
      · left; rw [abs_of_neg hneg] at hx0_abs; linarith
    rw [hg2_A2_proj x hx_SA2]
    
    have hBdryEval : ∀ (b : Bool) (y : R3),
        y ∈ cut2cBStd → y 0 = x 0 →
        (QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * y 1) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)) →
        y 2 = x 2 →
        ι_K' (Ψ_per b y) = g₂_P1_inv (torus3Proj x) := by
      intro b y hy_std hy0 hψ_mk hy2
      obtain ⟨u, k, hy'_mem⟩ := hStarCoverStrip b y
        (by have h := hy_std 0; simp only [hMkR3_0] at h; exact ⟨by linarith [h.1], h.2⟩)
        (by simpa [hMkR3_1] using hy_std 1)
      let y' := cut2cShiftZ (-k) y
      have hy'_cyl : y' ∈ {z : R3 | ∃ T ∈ cupTets u b, z ∈ polyCellSet (tetCell T)} :=
        (hCup u b).1.symm ▸ hy'_mem
      have hy'0 : y' 0 = x 0 := by simp [y', cut2cShiftZ, hMkR3_0, hy0]
      have hy'1 : y' 1 = y 1 := by simp [y', cut2cShiftZ, hMkR3_1]
      have hy'2 : y' 2 = x 2 - (k : ℝ) := by simp [y', cut2cShiftZ, hMkR3_2, hy2]; ring
      have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
        by_contra hnot
        have hint : u ∉ cyc₂_m ∧ u ∉ cyc₂_p := ⟨fun hm => hnot (Or.inl hm), fun hp => hnot (Or.inr hp)⟩
        obtain ⟨T, hT, hy'T⟩ := hy'_cyl
        have hlt := ((hCup u b).2.1 T hT).2 y' hy'T |>.2.2.2 hint
        rw [hy'0, hx0_abs] at hlt; linarith
      have hy2_mk : (QuotientAddGroup.mk (s₂ * y' 2) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (s₂ * x 2) := by
        rw [hy'2, hAddCircleDiff]
        rcases hs2_pm with rfl | rfl
        · exact ⟨-k, by push_cast; ring⟩
        · exact ⟨k, by push_cast; ring⟩
      have hSeamCup := (hCup u b).2.2.2.2.2.2.2.2.2.2.1 y' hy'_cyl
      rw [hΨ_per_eq b y u k hy'_mem]
      rcases hx0_cases with hx0_m | hx0_p
      · have hu_m : u ∈ cyc₂_m := hu_bdry.resolve_right (fun hup => by
          have := (hCylSignX0 u b y' hy'_mem).2 hup; rw [hy'0, hx0_m] at this; linarith)
        obtain ⟨hw_TKm, hψ_w, hy2_w⟩ := hSeamCup.1 hu_m (hy'0.trans hx0_m)
        have hz_X1 : ι_K' (Ψ_cup u b y') ∈ X₁ := by
          have : ι_K' (Ψ_cup u b y') ∈ ι_K' '' T_K'_m := ⟨_, hw_TKm, rfl⟩
          rw [hImg_TKm_Tm] at this
          have : ι_K' (Ψ_cup u b y') ∈ ι₁_ext '' (T'_minus ∪ T'_plus) :=
            Set.image_mono Set.subset_union_left this
          rw [← hX1_inter_M1] at this; exact this.1
        have hg1_val : g'₁_slab (ι_K' (Ψ_cup u b y')) = Θ_T3 (torus3Proj x) := by
          rw [← hg1_on_TKm _ hw_TKm, hΘ_proj, hx0_m, hψ_w, hy'1, hψ_mk, hy2_w, hy2_mk]
        dsimp [g₂_P1_inv]; rw [← hg1_val, hg1_left _ hz_X1]
      · have hu_p : u ∈ cyc₂_p := hu_bdry.resolve_left (fun hum => by
          have := (hCylSignX0 u b y' hy'_mem).1 hum; rw [hy'0, hx0_p] at this; linarith)
        obtain ⟨hw_TKp, hψ_w, hy2_w⟩ := hSeamCup.2 hu_p (hy'0.trans hx0_p)
        have hz_X1 : ι_K' (Ψ_cup u b y') ∈ X₁ := by
          have : ι_K' (Ψ_cup u b y') ∈ ι_K' '' T_K'_p := ⟨_, hw_TKp, rfl⟩
          rw [hImg_TKp_Tp] at this
          have : ι_K' (Ψ_cup u b y') ∈ ι₁_ext '' (T'_minus ∪ T'_plus) :=
            Set.image_mono Set.subset_union_right this
          rw [← hX1_inter_M1] at this; exact this.1
        have hg1_val : g'₁_slab (ι_K' (Ψ_cup u b y')) = Θ_T3 (torus3Proj x) := by
          rw [← hg1_on_TKp _ hw_TKp, hΘ_proj, hx0_p, hψ_w, hy'1, hψ_mk, hy2_w, hy2_mk]
        dsimp [g₂_P1_inv]; rw [← hg1_val, hg1_left _ hz_X1]
    rcases (hS_A2_eq ▸ hx_SA2) with hx_neg | hx_pos
    · rw [hGtildeA2_neg x hx_neg]
      refine (hBdryEval true (cut2cAffColNeg x) (hAffColNeg_maps x hx_neg)
        (by simp [cut2cAffColNeg, hMkR3_0]) ?_ (by simp [cut2cAffColNeg, hMkR3_2])).symm
      have h1 := hx_neg 1
      simp only [B_A2_neg, closedBox3, Fin.mk_one, hMkR3_1] at h1
      have hSigEq : cut2cSigma1 c₁ δ (x 1) = c₁ + δ * ((4 + 8 * x 1) / 3) - 1 := by
        have hsh : x 1 = (x 1 + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [hsh]
        rw [hSigma_per, hEq_σ_Icc ⟨by linarith [h1.1], by linarith [h1.2]⟩]
        dsimp only [σ₀]; have hgt : ¬ (x 1 + 1 ≤ 1 / 8) := by linarith [h1.1]
        simp only [hgt, ↓reduceIte]; push_cast; ring
      have haff1 : (cut2cAffColNeg x) 1 = (4 + 8 * x 1) / 3 := by
        simp [cut2cAffColNeg, hMkR3_1]
      rw [hSigEq, haff1, hAddCircleDiff]
      exact ⟨1, by simp⟩
    · rw [hGtildeA2_pos x hx_pos]
      refine (hBdryEval false (cut2cAffColPos x) (hAffColPos_maps x hx_pos)
        (by simp [cut2cAffColPos, hMkR3_0]) ?_ (by simp [cut2cAffColPos, hMkR3_2])).symm
      have h1 := hx_pos 1
      simp only [B_A2_pos, closedBox3, Fin.mk_one, hMkR3_1] at h1
      apply congrArg QuotientAddGroup.mk
      have haff1 : (cut2cAffColPos x) 1 = (4 - 8 * x 1) / 3 := by
        simp [cut2cAffColPos, hMkR3_1]
      rw [haff1, hEq_σ_Icc ⟨by linarith [h1.1], by linarith [h1.2]⟩]
      dsimp only [σ₀]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hle
      · have hx1_eq : x 1 = 1 / 8 := le_antisymm hle h1.1
        rw [hx1_eq]; ring
      · ring

  
  have hwtCutP12_eq : wtCutP12 = P₁ ∪ P_A2 := by
    ext q; simp only [wtCutP12, P₁, P_A2, S_A2, Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨x, ⟨hc, hmax⟩, rfl⟩
      by_cases hx0 : 1 / 8 ≤ |x 0|
      · exact Or.inl ⟨x, ⟨hc, hx0⟩, rfl⟩
      · right; refine ⟨x, ⟨hc, le_of_not_ge hx0, ?_⟩, rfl⟩
        rcases max_choice (|x 0|) (|x 1|) with hm | hm <;> rw [hm] at hmax
        · exfalso; exact hx0 hmax
        · exact hmax
    · rintro (⟨x, ⟨hc, hx0⟩, rfl⟩ | ⟨x, ⟨hc, _, hx1⟩, rfl⟩)
      · exact ⟨x, ⟨hc, le_trans hx0 (le_max_left _ _)⟩, rfl⟩
      · exact ⟨x, ⟨hc, le_trans hx1 (le_max_right _ _)⟩, rfl⟩

  have hCompact_P1 : IsCompact P₁ := by
    let S_slab : Set R3 := {x : R3 | x ∈ closedCube3 (1 / 2) ∧ (1 / 8 : ℝ) ≤ |x 0|}
    have hCl : IsClosed S_slab :=
      hCompact_CubeHalf.isClosed.inter (isClosed_le continuous_const (hCont_coord 0).abs)
    exact (IsCompact.of_isClosed_subset hCompact_CubeHalf hCl (fun _ hx => hx.1)).image hCont_proj
  have hCompact_PA2 : IsCompact P_A2 := hCompact_SA2.image hCont_proj
  have hCompact_P12 : IsCompact wtCutP12 := by rw [hwtCutP12_eq]; exact hCompact_P1.union hCompact_PA2

  let X₂ : Set (Fin W₁₁.n → ℝ) := X₁ ∪ N_col
  obtain ⟨g₂_skel_inv, hg2_on_P1, hg2_on_PA2⟩ :
      ∃ g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ),
        (∀ q ∈ P₁, g₂_skel_inv q = g₂_P1_inv q) ∧
        (∀ q ∈ P_A2, g₂_skel_inv q = g₂_A2_inv q) := by
    refine ⟨fun q => if h : q ∈ P₁ then g₂_P1_inv q else g₂_A2_inv q,
      fun q hq => by simp [hq], fun q hq => ?_⟩
    by_cases h1 : q ∈ P₁
    · simp only [h1, ↓reduceDIte]; exact hSeamAgree q ⟨h1, hq⟩
    · simp only [h1, ↓reduceDIte]

  have hCont_g2inv : ContinuousOn g₂_skel_inv wtCutP12 := by
    rw [hwtCutP12_eq]
    exact ContinuousOn.union_of_isClosed
      (hCont_g2P1inv.congr hg2_on_P1) (hCont_g2A2inv.congr hg2_on_PA2)
      hCompact_P1.isClosed hCompact_PA2.isClosed

  have hMaps_g2inv : Set.MapsTo g₂_skel_inv wtCutP12 X₂ := by
    intro q hq; rw [hwtCutP12_eq] at hq
    rcases hq with hq1 | hq2
    · rw [hg2_on_P1 q hq1]; exact Or.inl (hMaps_g2P1inv hq1)
    · rw [hg2_on_PA2 q hq2]; exact Or.inr (hMaps_g2A2inv hq2)

  have hSurj_g2inv : ∀ w ∈ X₂, ∃ q ∈ wtCutP12, g₂_skel_inv q = w := by
    rintro w (hw1 | hw2)
    · obtain ⟨q, hq, rfl⟩ := hSurj_g2P1inv w hw1
      exact ⟨q, hwtCutP12_eq ▸ Or.inl hq, hg2_on_P1 q hq⟩
    · obtain ⟨q, hq, rfl⟩ := hSurj_g2A2inv w hw2
      exact ⟨q, hwtCutP12_eq ▸ Or.inr hq, hg2_on_PA2 q hq⟩

  
  have hCrossInj : ∀ q₁ ∈ P₁, ∀ q₂ ∈ P_A2, g₂_P1_inv q₁ = g₂_A2_inv q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ heq
    let z := g₂_P1_inv q₁
    have hz_X1 : z ∈ X₁ := hMaps_g2P1inv hq₁
    have hz_Ncol : z ∈ N_col := by dsimp only [z]; rw [heq]; exact hMaps_g2A2inv hq₂
    have hz_inter : z ∈ X₁ ∩ (ι₁_ext '' M₁_ext.carrier) := ⟨hz_X1, hNcol_sub_M1 hz_Ncol⟩
    rw [hX1_inter_M1, Set.image_union, ← hImg_TKm_Tm, ← hImg_TKp_Tp] at hz_inter
    
    have hSeamWitness : ∀ (x₀_val : ℝ) (w : Fin K'.n → ℝ),
        |x₀_val| = 1 / 8 → ι_K' w = z →
        g'₁_slab z = (QuotientAddGroup.mk x₀_val, (ψ' w, y₂' w)) →
        ψ' w ∈ QuotientAddGroup.mk '' Set.Icc (c₁ - δ) (c₁ + δ) →
        q₁ = q₂ := by
      rintro x₀_val w hx₀_abs _hzw hg1_z ⟨u_val, ⟨hu_lo, hu_hi⟩, hu_mk⟩
      let t_raw := σ_inv u_val
      have ht_bounds : 1 / 8 ≤ t_raw ∧ t_raw ≤ 7 / 8 := by
        rcases lt_or_eq_of_le hu_hi with hlt | hu_eq_hi
        · dsimp only [t_raw]; rw [hInv_Icc ⟨by linarith, le_of_lt hlt⟩]; dsimp only [σ₀_inv]
          split_ifs with hle
          · have hu_eq : u_val = c₁ - δ := le_antisymm hle hu_lo
            rw [hu_eq]
            have h1 : (c₁ - δ - (c₁ - 1 / 2)) / (4 * (1 - 2 * δ)) = 1 / 8 := by
              rw [div_eq_iff h4_12δ_ne]; ring
            rw [h1]; norm_num
          · refine ⟨?_, ?_⟩
            · have : -(3 / 8 : ℝ) ≤ 3 * (u_val - c₁) / (8 * δ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
              linarith
            · have : 3 * (u_val - c₁) / (8 * δ) ≤ 3 / 8 := by rw [div_le_iff₀ (by linarith)]; nlinarith
              linarith
        · have hsh : c₁ + δ = (c₁ - 1 + δ) + ((1 : ℤ) : ℝ) := by push_cast; ring
          dsimp only [t_raw]; rw [hu_eq_hi, hsh, hInv_per, hInv_Icc ⟨le_rfl, by linarith⟩]
          dsimp only [σ₀_inv]; have hle : c₁ - 1 + δ ≤ c₁ - δ := by linarith
          simp only [hle, ↓reduceIte]
          have h1 : (c₁ - 1 + δ - (c₁ - 1 / 2)) / (4 * (1 - 2 * δ)) = -(1 / 8 : ℝ) := by
            rw [div_eq_iff h4_12δ_ne]; ring
          rw [h1]; push_cast; norm_num
      let x₁_val : ℝ := if h : t_raw ≤ 1 / 2 then t_raw else t_raw - 1
      have hx₁_abs_le : |x₁_val| ≤ 1 / 2 := by
        dsimp [x₁_val]; split_ifs with h <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hx₁_abs_ge : 1 / 8 ≤ |x₁_val| := by
        dsimp [x₁_val]; split_ifs with h
        · exact le_trans ht_bounds.1 (le_abs_self _)
        · exact le_trans (by linarith : 1 / 8 ≤ -(t_raw - 1)) (neg_le_abs _)
      have hx₁_mk : (QuotientAddGroup.mk x₁_val : AddCircle (1 : ℝ)) = QuotientAddGroup.mk t_raw := by
        dsimp [x₁_val]; split_ifs with h
        · rfl
        · rw [hAddCircleDiff]; exact ⟨-1, by push_cast; ring⟩
      obtain ⟨v_raw, hv_mk⟩ := QuotientAddGroup.mk_surjective (y₂' w)
      obtain ⟨v₀, hv₀_abs, hv₀_mk⟩ := hWrapHalf v_raw
      let x₂_val : ℝ := s₂ * v₀
      have hx₂_abs : |x₂_val| ≤ 1 / 2 := by
        rcases hs2_pm with rfl | rfl <;> simpa [x₂_val] using hv₀_abs
      have hx₂_s2_mk : (QuotientAddGroup.mk (s₂ * x₂_val) : AddCircle (1 : ℝ)) = y₂' w := by
        have hs2_sq : s₂ * (s₂ * v₀) = v₀ := by rcases hs2_pm with rfl | rfl <;> ring
        dsimp [x₂_val]; rw [hs2_sq, hv₀_mk, hv_mk]
      let x₀ : R3 := BraidClosure.mkR3 x₀_val x₁_val x₂_val
      have hx₀_cube : x₀ ∈ closedCube3 (1 / 2) := by
        intro i; fin_cases i
        · simp [x₀, Fin.zero_eta, hMkR3_0, hx₀_abs]; norm_num
        · simpa [x₀, Fin.mk_one, hMkR3_1] using hx₁_abs_le
        · simpa [x₀, Fin.reduceFinMk, hMkR3_2] using hx₂_abs
      have hq₀_P1 : torus3Proj x₀ ∈ P₁ :=
        ⟨x₀, ⟨hx₀_cube, by simp [x₀, hMkR3_0, hx₀_abs]⟩, rfl⟩
      have hq₀_PA2 : torus3Proj x₀ ∈ P_A2 :=
        ⟨x₀, ⟨hx₀_cube, by simp [x₀, hMkR3_0, hx₀_abs], by simpa [x₀, hMkR3_1] using hx₁_abs_ge⟩, rfl⟩
      have hΘ_q₀ : Θ_T3 (torus3Proj x₀) = g'₁_slab z := by
        rw [hg1_z, hΘ_proj]
        simp only [x₀, hMkR3_0, hMkR3_1, hMkR3_2]
        refine Prod.ext rfl (Prod.ext ?_ hx₂_s2_mk)
        rw [← hθ_mk, hx₁_mk, hθ_mk, hSigRight, hu_mk]
      have hg2P1_q₀ : g₂_P1_inv (torus3Proj x₀) = g₂_P1_inv q₁ := by
        dsimp only [g₂_P1_inv, Function.comp_apply]; rw [hΘ_q₀]; exact hg1_left z hz_X1
      have hq₀_eq_q₁ : torus3Proj x₀ = q₁ := hInj_g2P1inv hq₀_P1 hq₁ hg2P1_q₀
      have hg2A2_q₀ : g₂_A2_inv (torus3Proj x₀) = g₂_A2_inv q₂ := by
        rw [← hSeamAgree _ ⟨hq₀_P1, hq₀_PA2⟩, hg2P1_q₀, heq]
      have hq₀_eq_q₂ : torus3Proj x₀ = q₂ := hInj_g2A2inv hq₀_PA2 hq₂ hg2A2_q₀
      exact hq₀_eq_q₁.symm.trans hq₀_eq_q₂
    rcases hz_inter with hz_m | hz_p
    · have hz_both : z ∈ cut2eWeightedCollarSet K' ι_K' h' c₁ δ (Finset.image vMap Finset.univ) ∩
          (ι_K' '' T_K'_m) := ⟨hz_Ncol, hz_m⟩
      rw [hNcol_inter_TKm] at hz_both
      obtain ⟨w, ⟨hw_TKm, hw_ψ⟩, hzw⟩ := hz_both
      exact hSeamWitness (-(1 / 8 : ℝ)) w (by norm_num) hzw
        (by rw [← hzw]; exact (hg1_on_TKm w hw_TKm).symm) hw_ψ
    · have hz_both : z ∈ cut2eWeightedCollarSet K' ι_K' h' c₁ δ (Finset.image vMap Finset.univ) ∩
          (ι_K' '' T_K'_p) := ⟨hz_Ncol, hz_p⟩
      rw [hNcol_inter_TKp] at hz_both
      obtain ⟨w, ⟨hw_TKp, hw_ψ⟩, hzw⟩ := hz_both
      exact hSeamWitness (1 / 8 : ℝ) w (by norm_num) hzw
        (by rw [← hzw]; exact (hg1_on_TKp w hw_TKp).symm) hw_ψ

  have hInj_g2inv : Set.InjOn g₂_skel_inv wtCutP12 := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [hwtCutP12_eq] at hq₁ hq₂
    rcases hq₁ with h1 | h1 <;> rcases hq₂ with h2 | h2
    · rw [hg2_on_P1 q₁ h1, hg2_on_P1 q₂ h2] at heq; exact hInj_g2P1inv h1 h2 heq
    · rw [hg2_on_P1 q₁ h1, hg2_on_PA2 q₂ h2] at heq; exact hCrossInj q₁ h1 q₂ h2 heq
    · rw [hg2_on_PA2 q₁ h1, hg2_on_P1 q₂ h2] at heq; exact (hCrossInj q₂ h2 q₁ h1 heq.symm).symm
    · rw [hg2_on_PA2 q₁ h1, hg2_on_PA2 q₂ h2] at heq; exact hInj_g2A2inv h1 h2 heq

  
  obtain ⟨g₂_skel, hg2_left, hg2_right, hMaps_g2, hCont_g2⟩ :
      ∃ g₂_skel : (Fin W₁₁.n → ℝ) → Torus3,
        (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) ∧
        (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) ∧
        Set.MapsTo g₂_skel X₂ wtCutP12 ∧
        ContinuousOn g₂_skel X₂ := by
    have : CompactSpace ↥wtCutP12 := isCompact_iff_compactSpace.mp hCompact_P12
    let e_skel : ↥wtCutP12 ≃ ↥X₂ :=
      Equiv.ofBijective (fun q => ⟨g₂_skel_inv q.1, hMaps_g2inv q.2⟩)
        ⟨fun q₁ q₂ h => Subtype.ext (hInj_g2inv q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨w, hw⟩ => let ⟨q, hq, hqw⟩ := hSurj_g2inv w hw; ⟨⟨q, hq⟩, Subtype.ext hqw⟩⟩
    have hCont_eskel : Continuous ⇑e_skel :=
      (continuousOn_iff_continuous_domRestrict.mp hCont_g2inv).subtype_mk _
    let h_skel : ↥wtCutP12 ≃ₜ ↥X₂ := hCont_eskel.homeoOfEquivCompactToT2
    let g₂_skel : (Fin W₁₁.n → ℝ) → Torus3 := fun w =>
      if hw : w ∈ X₂ then (h_skel.symm ⟨w, hw⟩).1 else 0
    refine ⟨g₂_skel, ?_, ?_, ?_, ?_⟩
    · intro w hw; simp only [g₂_skel, hw, ↓reduceDIte]
      exact congrArg Subtype.val (h_skel.apply_symm_apply ⟨w, hw⟩)
    · intro q hq; have hw := hMaps_g2inv hq; simp only [g₂_skel, hw, ↓reduceDIte]
      exact congrArg Subtype.val (h_skel.symm_apply_apply ⟨q, hq⟩)
    · intro w hw; simp only [g₂_skel, hw, ↓reduceDIte]; exact (h_skel.symm ⟨w, hw⟩).2
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : X₂.domRestrict g₂_skel = fun w : ↥X₂ => (h_skel.symm w).1 := by
        funext ⟨w, hw⟩
        change (if hw' : w ∈ X₂ then (h_skel.symm ⟨w, hw'⟩).1 else 0) = (h_skel.symm ⟨w, hw⟩).1
        simp only [hw, ↓reduceDIte]
      rw [hEqDom]; exact continuous_subtype_val.comp h_skel.continuous_symm

  
  let N_A2 : Set (Fin W₁₁.n → ℝ) := g₂_skel_inv '' P_A2
  have hNA2_eq_Ncol : N_A2 = N_col := by
    ext z; constructor
    · rintro ⟨q, hq, rfl⟩; rw [hg2_on_PA2 q hq]; exact hMaps_g2A2inv hq
    · intro hz; obtain ⟨q, hq, rfl⟩ := hSurj_g2A2inv z hz
      exact ⟨q, hq, hg2_on_PA2 q hq⟩

  have hX2_inter_M2 : X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer := by
    change (X₁ ∪ N_col) ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer
    rw [Set.union_inter_distrib_right, hX1_inter_M2, Set.inter_comm N_col, hM2_inter_Ncol,
        Set.union_comm, ← hTmer_decomp]

  
  have hEval_bdry_m : ∀ x ∈ closedCube3 (1 / 2), x 0 = -(1 / 8 : ℝ) →
      ∃ w ∈ T_K'_m, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
        ψ' w = QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)) ∧
        y₂' w = QuotientAddGroup.mk (s₂ * x 2) := by
    intro x hc hx0
    have hq_P1 : torus3Proj x ∈ P₁ := ⟨x, ⟨hc, by rw [hx0]; norm_num⟩, rfl⟩
    obtain ⟨u₁, hu₁_abs, hu₁_mk⟩ := hWrapHalf (cut2cSigma1 c₁ δ (x 1))
    obtain ⟨u₂, hu₂_abs, hu₂_mk⟩ := hWrapHalf (s₂ * x 2)
    let y : R3 := BraidClosure.mkR3 (-(1 / 8 : ℝ)) u₁ u₂
    have hy_Sm : torus3Proj y ∈ torus3Proj '' {z : R3 | z ∈ closedCube3 (1 / 2) ∧ z 0 = -(1 / 8 : ℝ)} := by
      refine ⟨y, ⟨fun i => ?_, hMkR3_0 _ _ _⟩, rfl⟩
      fin_cases i
      · simp [y, hMkR3_0]; norm_num
      · simpa [y, hMkR3_1] using hu₁_abs
      · simpa [y, hMkR3_2] using hu₂_abs
    rw [← hImg_Tm, ← hImg_TKm_Tm] at hy_Sm
    obtain ⟨z, ⟨w, hw_m, rfl⟩, hz_g1⟩ := hy_Sm
    have hΘx_eq : Θ_T3 (torus3Proj x) = torus3Proj y := by
      rw [hΘ_proj]; unfold torus3Proj
      simp [y, hx0, hMkR3_0, hMkR3_1, hMkR3_2, hu₁_mk, hu₂_mk]
    have hz_X1 : ι_K' w ∈ X₁ := by
      have : ι_K' w ∈ ι_K' '' T_K'_m := ⟨w, hw_m, rfl⟩
      rw [hImg_TKm_Tm] at this
      have : ι_K' w ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_left this
      rw [← hX1_inter_M1] at this; exact this.1
    have hg2_val : ι_K' w = g₂_skel_inv (torus3Proj x) := by
      rw [hg2_on_P1 _ hq_P1]; dsimp [g₂_P1_inv]
      rw [hΘx_eq, ← hz_g1, hg1_left _ hz_X1]
    have hpair := (hg1_on_TKm w hw_m).trans (hz_g1.trans (hΘx_eq.symm.trans (hΘ_proj x)))
    exact ⟨w, hw_m, hg2_val, (Prod.mk.inj (Prod.mk.inj hpair).2).1, (Prod.mk.inj (Prod.mk.inj hpair).2).2⟩

  have hEval_bdry_p : ∀ x ∈ closedCube3 (1 / 2), x 0 = (1 / 8 : ℝ) →
      ∃ w ∈ T_K'_p, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
        ψ' w = QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)) ∧
        y₂' w = QuotientAddGroup.mk (s₂ * x 2) := by
    intro x hc hx0
    have hq_P1 : torus3Proj x ∈ P₁ := ⟨x, ⟨hc, by rw [hx0]; norm_num⟩, rfl⟩
    obtain ⟨u₁, hu₁_abs, hu₁_mk⟩ := hWrapHalf (cut2cSigma1 c₁ δ (x 1))
    obtain ⟨u₂, hu₂_abs, hu₂_mk⟩ := hWrapHalf (s₂ * x 2)
    let y : R3 := BraidClosure.mkR3 (1 / 8 : ℝ) u₁ u₂
    have hy_Sp : torus3Proj y ∈ torus3Proj '' {z : R3 | z ∈ closedCube3 (1 / 2) ∧ z 0 = (1 / 8 : ℝ)} := by
      refine ⟨y, ⟨fun i => ?_, hMkR3_0 _ _ _⟩, rfl⟩
      fin_cases i
      · simp [y, hMkR3_0]; norm_num
      · simpa [y, hMkR3_1] using hu₁_abs
      · simpa [y, hMkR3_2] using hu₂_abs
    rw [← hImg_Tp, ← hImg_TKp_Tp] at hy_Sp
    obtain ⟨z, ⟨w, hw_p, rfl⟩, hz_g1⟩ := hy_Sp
    have hΘx_eq : Θ_T3 (torus3Proj x) = torus3Proj y := by
      rw [hΘ_proj]; unfold torus3Proj
      simp [y, hx0, hMkR3_0, hMkR3_1, hMkR3_2, hu₁_mk, hu₂_mk]
    have hz_X1 : ι_K' w ∈ X₁ := by
      have : ι_K' w ∈ ι_K' '' T_K'_p := ⟨w, hw_p, rfl⟩
      rw [hImg_TKp_Tp] at this
      have : ι_K' w ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := Set.image_mono Set.subset_union_right this
      rw [← hX1_inter_M1] at this; exact this.1
    have hg2_val : ι_K' w = g₂_skel_inv (torus3Proj x) := by
      rw [hg2_on_P1 _ hq_P1]; dsimp [g₂_P1_inv]
      rw [hΘx_eq, ← hz_g1, hg1_left _ hz_X1]
    have hpair := (hg1_on_TKp w hw_p).trans (hz_g1.trans (hΘx_eq.symm.trans (hΘ_proj x)))
    exact ⟨w, hw_p, hg2_val, (Prod.mk.inj (Prod.mk.inj hpair).2).1, (Prod.mk.inj (Prod.mk.inj hpair).2).2⟩

  have hEval_lid_lo : ∀ x ∈ closedCube3 (1 / 2), |x 0| ≤ 1 / 8 → x 1 = (1 / 8 : ℝ) →
      ∃ w ∈ K'.carrier, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
        ψ' w = QuotientAddGroup.mk (c₁ - δ) := by
    intro x hc hx0 hx1
    have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, ⟨hc, hx0, by rw [hx1]; norm_num⟩, rfl⟩
    have hz_Alo : g₂_skel_inv (torus3Proj x) ∈ A_lo := by
      rw [hg2_on_PA2 _ hq_PA2, ← hImg_g2A2_lo]
      exact ⟨torus3Proj x, ⟨x, ⟨hc, hx0, hx1⟩, rfl⟩, rfl⟩
    obtain ⟨t, ht, hne, w, hw_simp, hw_sum, hw_ι⟩ := hz_Alo
    refine ⟨w, ⟨t, ht, hw_simp⟩, hw_ι, ?_⟩
    rw [(hActiveTetProps t ht hne).2.2.2.1 w hw_simp, hw_sum]; simp

  have hEval_lid_hi : ∀ x ∈ closedCube3 (1 / 2), |x 0| ≤ 1 / 8 → x 1 = -(1 / 8 : ℝ) →
      ∃ w ∈ K'.carrier, ι_K' w = g₂_skel_inv (torus3Proj x) ∧
        ψ' w = QuotientAddGroup.mk (c₁ + δ) := by
    intro x hc hx0 hx1
    have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, ⟨hc, hx0, by rw [hx1]; norm_num⟩, rfl⟩
    have hz_Ahi : g₂_skel_inv (torus3Proj x) ∈ A_hi := by
      rw [hg2_on_PA2 _ hq_PA2, ← hImg_g2A2_hi]
      exact ⟨torus3Proj x, ⟨x, ⟨hc, hx0, hx1⟩, rfl⟩, rfl⟩
    obtain ⟨t, ht, hne, w, hw_simp, hw_sum, hw_ι⟩ := hz_Ahi
    refine ⟨w, ⟨t, ht, hw_simp⟩, hw_ι, ?_⟩
    rw [(hActiveTetProps t ht hne).2.2.2.1 w hw_simp, hw_sum]; simp

  
  have hImg_Tmer_inv : g₂_skel_inv '' wtCutTmerModel = ι₂_ext '' T_mer := by
    rw [hTmer_decomp]
    ext z; constructor
    · rintro ⟨_, ⟨x, ⟨hc, hmax⟩, rfl⟩, rfl⟩
      have hx0_le : |x 0| ≤ 1 / 8 := le_trans (le_max_left _ _) (le_of_eq hmax)
      have hx1_le : |x 1| ≤ 1 / 8 := le_trans (le_max_right _ _) (le_of_eq hmax)
      rcases max_choice (|x 0|) (|x 1|) with hm0 | hm1
      · 
        have hx0_eq : |x 0| = 1 / 8 := hm0 ▸ hmax
        right
        have hNotIoo : QuotientAddGroup.mk (cut2cSigma1 c₁ δ (x 1)) ∉
            (QuotientAddGroup.mk '' Set.Ioo (c₁ - δ) (c₁ + δ) : Set (AddCircle (1 : ℝ))) := by
          rintro ⟨u', ⟨hu'1, hu'2⟩, heq⟩
          rcases abs_le.mp hx1_le with ⟨h1a, h1b⟩
          rw [hEq_σ_Icc ⟨by linarith [h1a], by linarith [h1b]⟩] at heq; dsimp only [σ₀] at heq
          simp only [h1b, ↓reduceIte] at heq
          obtain ⟨k, hk⟩ := (hAddCircleDiff u' _).mp heq
          have hm_lo : -(1 / 2 - δ) ≤ 4 * (1 - 2 * δ) * x 1 := by
            have hnn : 0 ≤ 4 * (1 - 2 * δ) * (x 1 + 1 / 8) :=
              mul_nonneg (by linarith) (by linarith [h1a])
            linarith [show 4 * (1 - 2 * δ) * (x 1 + 1 / 8) = 4 * (1 - 2 * δ) * x 1 + (1 / 2 - δ) by ring]
          have hm_hi : 4 * (1 - 2 * δ) * x 1 ≤ 1 / 2 - δ := by
            have hnn : 0 ≤ 4 * (1 - 2 * δ) * (1 / 8 - x 1) :=
              mul_nonneg (by linarith) (by linarith [h1b])
            linarith [show 4 * (1 - 2 * δ) * (1 / 8 - x 1) = (1 / 2 - δ) - 4 * (1 - 2 * δ) * x 1 by ring]
          have hlo : (0 : ℝ) < (k : ℝ) := by linarith
          have hhi : (k : ℝ) < (1 : ℝ) := by linarith
          have hzlo : (0 : ℤ) < k := by exact_mod_cast hlo
          have hzhi : k < (1 : ℤ) := by exact_mod_cast hhi
          omega
        rcases le_or_gt 0 (x 0) with hnn | hneg
        · have hx0_p : x 0 = 1 / 8 := by rwa [abs_of_nonneg hnn] at hx0_eq
          obtain ⟨w, hw_p, hzw, hψw, _⟩ := hEval_bdry_p x hc hx0_p
          exact ⟨w, ⟨Or.inr hw_p, hψw ▸ hNotIoo⟩, hzw⟩
        · have hx0_m : x 0 = -(1 / 8 : ℝ) := by rw [abs_of_neg hneg] at hx0_eq; linarith
          obtain ⟨w, hw_m, hzw, hψw, _⟩ := hEval_bdry_m x hc hx0_m
          exact ⟨w, ⟨Or.inl hw_m, hψw ▸ hNotIoo⟩, hzw⟩
      · 
        have hx1_eq : |x 1| = 1 / 8 := hm1 ▸ hmax
        left
        rcases le_or_gt 0 (x 1) with hnn | hneg
        · have hx1_p : x 1 = 1 / 8 := by rwa [abs_of_nonneg hnn] at hx1_eq
          have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, ⟨hc, hx0_le, by rw [hx1_p]; norm_num⟩, rfl⟩
          left; change g₂_skel_inv (torus3Proj x) ∈ A_lo
          rw [hg2_on_PA2 _ hq_PA2, ← hImg_g2A2_lo]
          exact ⟨torus3Proj x, ⟨x, ⟨hc, hx0_le, hx1_p⟩, rfl⟩, rfl⟩
        · have hx1_m : x 1 = -(1 / 8 : ℝ) := by rw [abs_of_neg hneg] at hx1_eq; linarith
          have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, ⟨hc, hx0_le, by rw [hx1_m]; norm_num⟩, rfl⟩
          right; change g₂_skel_inv (torus3Proj x) ∈ A_hi
          rw [hg2_on_PA2 _ hq_PA2, ← hImg_g2A2_hi]
          exact ⟨torus3Proj x, ⟨x, ⟨hc, hx0_le, hx1_m⟩, rfl⟩, rfl⟩
    · rintro ((hz_lo | hz_hi) | ⟨w, ⟨hw_TK, hw_notIoo⟩, rfl⟩)
      · change z ∈ A_lo at hz_lo; rw [← hImg_g2A2_lo] at hz_lo
        obtain ⟨_, ⟨x, ⟨hc, hx0, hx1⟩, rfl⟩, rfl⟩ := hz_lo
        have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, ⟨hc, hx0, by rw [hx1]; norm_num⟩, rfl⟩
        refine ⟨torus3Proj x, ⟨x, ⟨hc, ?_⟩, rfl⟩, hg2_on_PA2 _ hq_PA2⟩
        rw [hx1, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right hx0]
      · change z ∈ A_hi at hz_hi; rw [← hImg_g2A2_hi] at hz_hi
        obtain ⟨_, ⟨x, ⟨hc, hx0, hx1⟩, rfl⟩, rfl⟩ := hz_hi
        have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, ⟨hc, hx0, by rw [hx1]; norm_num⟩, rfl⟩
        refine ⟨torus3Proj x, ⟨x, ⟨hc, ?_⟩, rfl⟩, hg2_on_PA2 _ hq_PA2⟩
        rw [hx1, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num, max_eq_right hx0]
      · 
        obtain ⟨u_raw, hu_mk⟩ := QuotientAddGroup.mk_surjective (ψ' w)
        let m : ℤ := -Int.floor (u_raw - (c₁ - 1 + δ))
        let u₀ : ℝ := u_raw + (m : ℝ)
        have hu₀_lo : c₁ - 1 + δ ≤ u₀ := by dsimp [u₀, m]; push_cast; linarith [Int.floor_le (u_raw - (c₁ - 1 + δ))]
        have hu₀_hi : u₀ < c₁ + δ := by dsimp [u₀, m]; push_cast; linarith [Int.lt_floor_add_one (u_raw - (c₁ - 1 + δ))]
        have hu₀_mk : (QuotientAddGroup.mk u₀ : AddCircle (1 : ℝ)) = ψ' w := by
          rw [← hu_mk, hAddCircleDiff]; exact ⟨m, by dsimp [u₀]; ring⟩
        have hu₀_le : u₀ ≤ c₁ - δ := by
          by_contra hgt
          exact hw_notIoo ⟨u₀, ⟨lt_of_not_ge hgt, hu₀_hi⟩, hu₀_mk⟩
        let t₁ : ℝ := σ_inv u₀
        have ht₁_abs : |t₁| ≤ 1 / 8 := by
          dsimp [t₁]; rw [hInv_Icc ⟨hu₀_lo, by linarith⟩]; dsimp [σ₀_inv]
          simp only [hu₀_le, ↓reduceIte]
          exact abs_le.mpr
            ⟨by rw [le_div_iff₀ (by linarith)]; nlinarith,
             by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
        obtain ⟨v_raw, hv_mk⟩ := QuotientAddGroup.mk_surjective (y₂' w)
        obtain ⟨v₀, hv₀_abs, hv₀_mk⟩ := hWrapHalf v_raw
        let x₂ : ℝ := s₂ * v₀
        have hx₂_abs : |x₂| ≤ 1 / 2 := by rcases hs2_pm with rfl | rfl <;> simpa [x₂] using hv₀_abs
        have hx₂_s2_mk : (QuotientAddGroup.mk (s₂ * x₂) : AddCircle (1 : ℝ)) = y₂' w := by
          have : s₂ * (s₂ * v₀) = v₀ := by rcases hs2_pm with rfl | rfl <;> ring
          dsimp [x₂]; rw [this, hv₀_mk, hv_mk]
        let x₀_val : ℝ := if w ∈ T_K'_m then -(1 / 8 : ℝ) else (1 / 8 : ℝ)
        have hx₀_abs : |x₀_val| = 1 / 8 := by dsimp [x₀_val]; split_ifs <;> norm_num
        let x : R3 := BraidClosure.mkR3 x₀_val t₁ x₂
        have hc : x ∈ closedCube3 (1 / 2) := by
          intro i; fin_cases i
          · simp [x, hMkR3_0, hx₀_abs]; norm_num
          · simp [x, hMkR3_1]; exact le_trans ht₁_abs (by norm_num)
          · simpa [x, hMkR3_2] using hx₂_abs
        have hq_Tmer : torus3Proj x ∈ wtCutTmerModel := by
          refine ⟨x, ⟨hc, ?_⟩, rfl⟩
          simp only [x, hMkR3_0, hMkR3_1, hx₀_abs, max_eq_left ht₁_abs]
        have hq_P1 : torus3Proj x ∈ P₁ := ⟨x, ⟨hc, by simp [x, hMkR3_0, hx₀_abs]⟩, rfl⟩
        refine ⟨torus3Proj x, hq_Tmer, ?_⟩
        rw [hg2_on_P1 _ hq_P1]; dsimp [g₂_P1_inv]
        have hΘx : Θ_T3 (torus3Proj x) = g'₁_slab (ι_K' w) := by
          rw [hΘ_proj]; simp only [x, hMkR3_0, hMkR3_1, hMkR3_2]
          have hsig_t₁ : QuotientAddGroup.mk (cut2cSigma1 c₁ δ t₁) = ψ' w := by
            dsimp [t₁]; rw [hSigRight, hu₀_mk]
          rw [hsig_t₁, hx₂_s2_mk]
          rcases hw_TK with hwm | hwp
          · simp only [x₀_val, hwm, ↓reduceIte]; exact hg1_on_TKm w hwm
          · have hnotm : w ∉ T_K'_m := Set.disjoint_right.mp _hDisj_TK hwp
            simp only [x₀_val, hnotm, ↓reduceIte]; exact hg1_on_TKp w hwp
        have hz_X1 : ι_K' w ∈ X₁ := by
          have : ι_K' w ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := by
            rw [Set.image_union, ← hImg_TKm_Tm, ← hImg_TKp_Tp]
            rcases hw_TK with hm | hp
            · exact Or.inl ⟨w, hm, rfl⟩
            · exact Or.inr ⟨w, hp, rfl⟩
          rw [← hX1_inter_M1] at this; exact this.1
        rw [hΘx, hg1_left _ hz_X1]

  have hTmer_sub_P12 : wtCutTmerModel ⊆ wtCutP12 := by
    rintro _ ⟨x, ⟨hc, hmax⟩, rfl⟩; exact ⟨x, ⟨hc, le_of_eq hmax.symm⟩, rfl⟩

  have hImg_Tmer : g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel := by
    rw [← hImg_Tmer_inv]
    ext q; constructor
    · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, rfl⟩
      rw [hg2_right q₀ (hTmer_sub_P12 hq₀)]; exact hq₀
    · intro hq
      exact ⟨g₂_skel_inv q, ⟨q, hq, rfl⟩, hg2_right q (hTmer_sub_P12 hq)⟩

  
  have hPA_congr : ∀ {D : Set R3} {φ ψ : R3 → (Fin W₁₁.n → ℝ)},
      IsZHChartPAOn D φ → Set.EqOn ψ φ D → IsZHChartPAOn D ψ := by
    rintro D φ ψ ⟨hCont_φ, cells, hPart, hAff_φ⟩ hEq
    refine ⟨hCont_φ.congr hEq, cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff_φ H hH
    exact ⟨A, (hEq.mono (fun x hx => by rw [hPart.2.2]; exact ⟨H, hH, hx⟩)).trans hA⟩

  have hBStdCol_sub : cut2cBStdCol ⊆ cut2cBStd := by
    intro x hx i
    have h := hx i
    fin_cases i <;>
      simp only [cut2cBStdCol, cut2cBStd, closedBox3,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hMkR3_0, hMkR3_1, hMkR3_2] at h ⊢ <;>
      exact ⟨by linarith [h.1], by linarith [h.2]⟩

  have hSlabSeam_half : ∀ x₀ x₂ : ℝ,
      (g'₁_slab_inv ∘ torus3Proj) (BraidClosure.mkR3 x₀ (-1 / 2) x₂) =
        (g'₁_slab_inv ∘ torus3Proj) (BraidClosure.mkR3 x₀ (1 / 2) x₂) := by
    intro x₀ x₂
    have hproj : torus3Proj (BraidClosure.mkR3 x₀ (-1 / 2) x₂) =
        torus3Proj (BraidClosure.mkR3 x₀ (1 / 2) x₂) := by
      unfold torus3Proj; simp only [hMkR3_0, hMkR3_1, hMkR3_2]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [hAddCircleDiff]; exact ⟨-1, by push_cast; norm_num⟩
    simp [Function.comp, hproj]

  obtain ⟨⟨G_0, hPA_G0, hG0_spec⟩, ⟨G_1, hPA_G1, hG1_spec⟩, hPA_box2, hPA_box3⟩ :=
    cut2c_collar_boxes_pa_charts c₁ δ s₂
      (g'₁_slab_inv ∘ torus3Proj) (g'₁_slab_inv ∘ torus3Proj)
      (F_std false) (F_std true) (tets_std false) (tets_std true)
      hc1_lo hc1_hi hδ_pos hδ_hi hs2_pm hPA_Bneg hPA_Bpos
      (fun x₀ _ x₂ _ => hSlabSeam_half x₀ x₂) (fun x₀ _ x₂ _ => hSlabSeam_half x₀ x₂)
      ((hTetsStdProps false).1.mono hBStdCol_sub) (hTetsStdProps false).2.1 (hTetsStdProps false).2.2.1
      (fun u hu => (hTetsStdProps false).2.2.2.1 u (hBStdCol_sub hu))
      (fun T hT => let ⟨A, hA⟩ := (hTetsStdProps false).2.2.2.2 T hT;
        ⟨A, hA.mono (Set.inter_subset_inter_left _ hBStdCol_sub)⟩)
      ((hTetsStdProps true).1.mono hBStdCol_sub) (hTetsStdProps true).2.1 (hTetsStdProps true).2.2.1
      (fun u hu => (hTetsStdProps true).2.2.2.1 u (hBStdCol_sub hu))
      (fun T hT => let ⟨A, hA⟩ := (hTetsStdProps true).2.2.2.2 T hT;
        ⟨A, hA.mono (Set.inter_subset_inter_left _ hBStdCol_sub)⟩)

  have hPA_wtColBox : ∀ k : Fin 4, IsZHChartPAOn (wtColBox k) (g₂_skel_inv ∘ torus3Proj) := by
    intro k; fin_cases k
    · refine hPA_congr hPA_G0 (fun x hx => ?_)
      obtain ⟨y, _, hy_proj, hy_G0⟩ := hG0_spec x hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [wtColBox, Fin.val_zero, hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      have hq_P1 : torus3Proj x ∈ P₁ := by
        refine ⟨x, ⟨fun i => ?_, le_trans h0.1 (le_abs_self _)⟩, rfl⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      change g₂_skel_inv (torus3Proj x) = G_0 x
      rw [hg2_on_P1 _ hq_P1, hy_G0]; dsimp [g₂_P1_inv]
      rw [hΘ_proj, ← hy_proj]
    · refine hPA_congr hPA_G1 (fun x hx => ?_)
      obtain ⟨y, _, hy_proj, hy_G1⟩ := hG1_spec x hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      simp only [wtColBox, Fin.val_one, hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      have hq_P1 : torus3Proj x ∈ P₁ := by
        refine ⟨x, ⟨fun i => ?_, le_trans (by linarith : (1 / 8 : ℝ) ≤ -(x 0)) (neg_le_abs _)⟩, rfl⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      change g₂_skel_inv (torus3Proj x) = G_1 x
      rw [hg2_on_P1 _ hq_P1, hy_G1]; dsimp [g₂_P1_inv]
      rw [hΘ_proj, ← hy_proj]
    · refine hPA_congr hPA_box2 (fun x hx => ?_)
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      change (BraidClosure.mkR3 (-1 / 8) (1 / 8) (-1 / 2)) 0 ≤ x 0 ∧ _ at h0
      change (BraidClosure.mkR3 (-1 / 8) (1 / 8) (-1 / 2)) 1 ≤ x 1 ∧ _ at h1
      change (BraidClosure.mkR3 (-1 / 8) (1 / 8) (-1 / 2)) 2 ≤ x 2 ∧ _ at h2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      have hx_pos : x ∈ B_A2_pos := by
        intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inr hx_pos
      have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, hx_S, rfl⟩
      change g₂_skel_inv (torus3Proj x) = F_std false (cut2cAffColPos x)
      rw [hg2_on_PA2 _ hq_PA2, hg2_A2_proj x hx_S, hGtildeA2_pos x hx_pos]
    · refine hPA_congr hPA_box3 (fun x hx => ?_)
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      change (BraidClosure.mkR3 (-1 / 8) (-1 / 4) (-1 / 2)) 0 ≤ x 0 ∧ _ at h0
      change (BraidClosure.mkR3 (-1 / 8) (-1 / 4) (-1 / 2)) 1 ≤ x 1 ∧ _ at h1
      change (BraidClosure.mkR3 (-1 / 8) (-1 / 4) (-1 / 2)) 2 ≤ x 2 ∧ _ at h2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      have hx_neg : x ∈ B_A2_neg := by
        intro i; fin_cases i <;> simp [hMkR3_0, hMkR3_1, hMkR3_2] <;> constructor <;> linarith
      have hx_S : x ∈ S_A2 := by rw [hS_A2_eq]; exact Or.inl hx_neg
      have hq_PA2 : torus3Proj x ∈ P_A2 := ⟨x, hx_S, rfl⟩
      change g₂_skel_inv (torus3Proj x) = F_std true (cut2cAffColNeg x)
      rw [hg2_on_PA2 _ hq_PA2, hg2_A2_proj x hx_S, hGtildeA2_neg x hx_neg]

  
  obtain ⟨γ_mer, hPreconnM2, hNA2_incomp, hCont_γmer, hLoop_γmer, hMaps_γmer,
    hEss_γmer, hNull_φ1⟩ :=
    cut2c_preconn_incompress_and_meridian W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext
      X₁ X₂ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab g₂_skel g₂_skel_inv φ₁
      r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
      hInj_ι1 hCont_φ1 hExc (by change X₁ ∪ N_col = X₁ ∪ N_A2; rw [hNA2_eq_Ncol])
      hNA2_eq_Ncol hX2_inter_M2
      hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hg2_left hg2_right hImg_Tmer
      hEval_bdry_m hEval_bdry_p hEval_lid_lo hEval_lid_hi

  have hCompact_X2 : IsCompact X₂ := by
    rw [show X₂ = X₁ ∪ N_A2 by change X₁ ∪ N_col = X₁ ∪ N_A2; rw [hNA2_eq_Ncol]]
    exact hComp_X1.union (hCompact_PA2.image_of_continuousOn
      (hCont_g2inv.mono (by rw [hwtCutP12_eq]; exact Set.subset_union_right)))

  have hDisj_X2_r3 : Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) :=
    hDisj_X1_r3.union_left hDisj_Ncol_r3

  have hW11_union : X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = W₁₁.carrier := by
    have hM1_sub_W11 : ι₁_ext '' M₁_ext.carrier ⊆ W₁₁.carrier := by
      rw [hM1_exc]; exact Set.diff_subset
    have hClosedHom_sub_std : wtClosedHomTet r₂ ⊆ stdTetSet3 := by
      rintro _ ⟨v, ⟨hv0, hv1, hv2, hvsum⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0, hMkR3_1, hMkR3_2] <;>
        nlinarith
    have hStdEmbed_sub_W11 : zhStdTetEmbed W₁₁.n t₀ '' stdTetSet3 ⊆ W₁₁.carrier := by
      rintro _ ⟨u, ⟨hu0, hu1, hu2, husum⟩, rfl⟩
      refine ⟨t₀, ht₀_in, ?_⟩
      let lam : Fin 4 → ℝ := ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      have hlam_nn : ∀ j : Fin 4, 0 ≤ lam j := by intro j; fin_cases j <;> dsimp [lam] <;> linarith
      have hlam_sum : ∑ j : Fin 4, lam j = 1 := by rw [Fin.sum_univ_four]; dsimp [lam]; ring
      have hVertIn : ∀ v ∈ zhTetFinset t₀, Pi.single v (1 : ℝ) ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
        intro v hv
        refine ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp, fun i hi => ?_⟩
        have hne : i ≠ v := fun h => hi (h ▸ hv)
        simp [hne]
      have hSimpEq : zhStdTetEmbed W₁₁.n t₀ u =
          ∑ j : Fin 4, lam j • Pi.single (![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] j) (1 : ℝ) := by
        rw [Fin.sum_univ_four]; simp [zhStdTetEmbed, zhTetBaryComb, lam, add_assoc]
      rw [hSimpEq]
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (hlam_nn j) (by simp only [Pi.single_apply]; split_ifs <;> norm_num)
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have h1 : ∀ j : Fin 4,
            (∑ i : Fin W₁₁.n, lam j * (Pi.single (![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] j) (1 : ℝ) : Fin W₁₁.n → ℝ) i) = lam j := by
          intro j; rw [← Finset.mul_sum]; simp
        simp_rw [h1]; exact hlam_sum
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj_in : (![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] j) ∈ zhTetFinset t₀ := by
          fin_cases j <;> simp [zhTetFinset]
        have hne : i ≠ (![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2] j) := fun h => hi (h ▸ hj_in)
        simp [hne]
    apply Set.Subset.antisymm
    · refine Set.union_subset (Set.union_subset ?_ (hM2_sub_M1.trans hM1_sub_W11))
        ((Set.image_mono hClosedHom_sub_std).trans hStdEmbed_sub_W11)
      exact Set.union_subset hX1_sub_W11 (hNcol_sub_M1.trans hM1_sub_W11)
    · intro z hz
      by_cases hz_X1 : z ∈ X₁
      · exact Or.inl (Or.inl (Or.inl hz_X1))
      · by_cases hz_open : z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂
        · right
          refine Set.image_mono (fun u hu => ?_) hz_open
          obtain ⟨v, ⟨h0, h1, h2, hs⟩, rfl⟩ := hu
          exact ⟨v, ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, le_of_lt hs⟩, rfl⟩
        · have hz_M1 : z ∈ ι₁_ext '' M₁_ext.carrier := by
            rw [hM1_exc]; exact ⟨hz, fun hbad => hbad.elim (fun h => hz_X1 h.1) hz_open⟩
          rw [hM1_eq_M2_Ncol] at hz_M1
          rcases hz_M1 with hz_M2 | hz_Ncol
          · exact Or.inl (Or.inr hz_M2)
          · exact Or.inl (Or.inl (Or.inr hz_Ncol))

  exact ⟨X₂, g₂_skel, g₂_skel_inv, γ_mer,
    hPreconnM2, hCompact_X2, hDisj_X2_r3, hW11_union, hX2_inter_M2,
    (by change X₁ ∪ N_col = X₁ ∪ N_A2; rw [hNA2_eq_Ncol]),
    (by change N_A2 ⊆ _; rw [hNA2_eq_Ncol]; exact hNcol_sub_M1),
    (by change _ = _ ∪ N_A2; rw [hNA2_eq_Ncol]; exact hM1_eq_M2_Ncol),
    hCont_g2, hCont_g2inv, hMaps_g2, hMaps_g2inv, hg2_left, hg2_right,
    hImg_Tmer, hPA_wtColBox, hNA2_incomp,
    hCont_γmer, hLoop_γmer, hMaps_γmer, hEss_γmer, hNull_φ1⟩


theorem cut2_annulus_excision_and_collar_charts_maps_to : CombDisk2SquareParamProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ((∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
        IsPolyCellPartition X cells_X → X ⊆ Y → IsPiecewiseAffineMapOn Y F → IsPiecewiseAffineMapOn X F) ∧
     (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
        (∀ x : R3, A_inv (A x) = x) → (∀ y : R3, A (A_inv y) = y) →
        IsPiecewiseAffineMapOn X (F ∘ A) → IsPiecewiseAffineMapOn (A '' X) F)) →
    ∀ (W₁₁ M₁_ext K : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
      X₁ ⊆ W₁₁.carrier →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      Disjoint T'_minus T'_plus →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      IsZHChartPAOn B_slab_neg (g'₁_slab_inv ∘ torus3Proj) →
      IsZHChartPAOn B_slab_pos (g'₁_slab_inv ∘ torus3Proj) →
      ContinuousOn φ₁ M₁_ext.carrier →
      (∀ w ∈ M₁_ext.carrier,
        ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → φ₁ w = (0, 0)) →
      (∀ t ∈ M₁_ext.tets,
        ∃ A_t : R3 →ᵃ[ℝ] R3,
          (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_t u - A_t v‖ < 1 / 16) ∧
          ∀ u ∈ stdTetSet3,
            let y := A_t u
            φ₁ (zhStdTetEmbed M₁_ext.n t u) =
              (y 0, (QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2)))) →
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      cut2CompMeasure K X₀ = 0 →
      ∃ (M₂_ext : ZHCombMan3)
        (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (X₂ : Set (Fin W₁₁.n → ℝ))
        (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
        (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
        (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
        (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
        (δ : ℝ)
        (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
        (m_sph : ℕ)
        (e_sph : Fin m_sph → R3 → (Fin M₂_ext.n → ℝ))
        (γ_mer : ℝ → (Fin M₂_ext.n → ℝ)),
        let N_A2 := g₂_skel_inv '' (torus3Proj ''
          {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|})
        0 < δ ∧
        δ < 1 / 32 ∧
        IsFC1CombMan3 M₂_ext ∧
        IsPreconnected M₂_ext.carrier ∧
        Set.InjOn ι₂_ext M₂_ext.carrier ∧
        IsCompact X₂ ∧
        Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
        Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) ∧
        X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = W₁₁.carrier ∧
        X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer ∧
        X₂ = X₁ ∪ N_A2 ∧
        (ι₂_ext '' M₂_ext.carrier) ⊆ (ι₁_ext '' M₁_ext.carrier) ∧
        N_A2 ⊆ (ι₁_ext '' M₁_ext.carrier) ∧
        (ι₁_ext '' M₁_ext.carrier) = (ι₂_ext '' M₂_ext.carrier) ∪ N_A2 ∧
        IsClosed T_mer ∧
        IsClosed S_mid₂ ∧
        Disjoint T_mer S_mid₂ ∧
        M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ ∧
        wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ ∧
        ContinuousOn g₂_skel X₂ ∧
        ContinuousOn g₂_skel_inv wtCutP12 ∧
        Set.MapsTo g₂_skel X₂ wtCutP12 ∧
        Set.MapsTo g₂_skel_inv wtCutP12 X₂ ∧
        (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) ∧
        (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) ∧
        g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel ∧
        (∀ k : Fin 4, IsZHChartPAOn (wtColBox k) (g₂_skel_inv ∘ torus3Proj)) ∧
        (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) N_A2 →
          IsZHNullhomotopicLoopIn (ι₁_ext '' M₁_ext.carrier) γ →
          IsZHNullhomotopicLoopIn N_A2 γ) ∧
        ContinuousOn ψ_ext M₂_ext.carrier ∧
        (∃ G_ext : ℝ × (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ),
          ContinuousOn G_ext (Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier) ∧
          (∀ w ∈ M₂_ext.carrier, ∀ w₁ ∈ M₁_ext.carrier,
            ι₂_ext w = ι₁_ext w₁ → G_ext (0, w) = (φ₁ w₁).2.1) ∧
          (∀ w ∈ M₂_ext.carrier, G_ext (1, w) = ψ_ext w)) ∧
        (∀ w ∈ S_mid₂, ψ_ext w = 0) ∧
        ContinuousOn γ_mer (Set.Icc (0 : ℝ) 1) ∧
        γ_mer 0 = γ_mer 1 ∧
        Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) T_mer ∧
        ¬ IsZHNullhomotopicLoopIn T_mer γ_mer ∧
        (∀ w₁ : ℝ → (Fin M₁_ext.n → ℝ),
          ContinuousOn w₁ (Set.Icc (0 : ℝ) 1) →
          Set.MapsTo w₁ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁ t) = ι₂_ext (γ_mer t)) →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (w₁ t)).2)) ∧
        (∀ j : Fin m_sph,
          ContinuousOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
          Set.InjOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
          Set.MapsTo (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))
            (M₂_ext.carrier \ M₂_ext.bdryCarrier) ∧
          Disjoint (ι₂_ext '' (e_sph j '' (closedCube3 (5 / 4) \ openCube3 (3 / 4))))
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
          (∃ O_j : Set (Fin W₁₁.n → ℝ),
            IsOpen O_j ∧
            O_j ∩ W₁₁.carrier =
              ι₂_ext '' (e_sph j '' (openCube3 (5 / 4) \ closedCube3 (3 / 4)))) ∧
          (∀ x ∈ closedCube3 (3 / 4) \ openCube3 (3 / 4),
            ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ - δ)) ∧
          (∀ x ∈ closedCube3 1 \ openCube3 1,
            ψ_ext (e_sph j x) = QuotientAddGroup.mk c₁) ∧
          (∀ x ∈ closedCube3 (5 / 4) \ openCube3 (5 / 4),
            ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ + δ))) ∧
        (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
          Disjoint (e_sph j₁ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))
                   (e_sph j₂ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))) ∧
        (∀ w ∈ M₂_ext.carrier, ψ_ext w = QuotientAddGroup.mk c₁ →
          ∃ j : Fin m_sph, ∃ x ∈ closedCube3 1 \ openCube3 1, e_sph j x = w) :=
by
  intro hDiskParam hEquiv _hArr hPoly
    W₁₁ M₁_ext K t₀ ι₁_ext ι_K X₁ T'_minus T'_plus T_K_m T_K_p S_mid_K
    g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ v_r2_K v_r3_K X₀ ψ_K y₂_K
    P₁ B_slab_neg B_slab_pos
    hMan_W11 hBdry_W11 ht0 hMan_M1 hInj_ι1 hComp_X1 hX1_sub
    hImg_M1 hDisj_M1_r2 hInter_X1_M1 hDisj_T'm_T'p
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_T'm hImg_T'p hPA_neg hPA_pos
    hCont_φ1 hφ1_r3 hφ1_aff
    hSlice_K hMeas0

  have hSphParam : ∀ S : PBTCCombSurf2, IsPBTCComb2Sphere S →
      ∃ (β : R3 → (Fin S.n → ℝ)) (β_inv : (Fin S.n → ℝ) → R3),
        ContinuousOn β (closedCube3 1 \ openCube3 1) ∧
        ContinuousOn β_inv S.carrier ∧
        Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier ∧
        Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) ∧
        (∀ w ∈ S.carrier, β (β_inv w) = w) := by
    intro S hS
    obtain ⟨β, β_inv, h1, h2, h3, h4, h5, h6, _, _⟩ :=
      f2_acyclic_comb_2sphere_pl_bicollar_and_cap.1 S hS
    exact ⟨β, β_inv, h1, h2, h3, h4, h5, h6⟩

  obtain ⟨K₁, ι_K₁, T_K1_m, T_K1_p, S_mid_1, v_r2_1, v_r3_1,
      X₀_1, ψ_1, y₂_1, h_1, s₂, C_ann, tris_ann, cyc_m, cyc_p,
      z_m, z_p, m_sph, S_sph, ι_sph, hPrep⟩ :=
    cut2e_terminal_comps_and_local_sd_rel hEquiv
      pecs_surf2_euler_le_two_and_essential_loop.1
      W₁₁ M₁_ext K t₀ ι₁_ext ι_K X₁ T'_minus T'_plus T_K_m T_K_p S_mid_K
      g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ v_r2_K v_r3_K X₀ ψ_K y₂_K
      hMan_W11 ht0 hMan_M1 hInj_ι1 hComp_X1 hInter_X1_M1 hDisj_T'm_T'p
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_T'm hImg_T'p hCont_φ1 hφ1_r3 hφ1_aff hSlice_K hMeas0

  have ⟨_, _, _, _, hOriAnn, _, _, _, _, hzm_per, hzp_per, hzm_spec, hzp_spec, _⟩ := hPrep

  obtain ⟨N₂, tris₂, cyc₂_m, cyc₂_p, ι_surf, pFund, sh₁, sh₂, hRef, hStrip⟩ :=
    cut2e_annulus_periodic_strip_triangulation hDiskParam
      C_ann.card tris_ann cyc_m cyc_p z_m z_p
      hOriAnn hzm_per hzp_per
      (fun i => (hzm_spec i).1)
      (fun i => (hzp_spec i).1)

  obtain ⟨δ, K', ι_K', T_K'_m, T_K'_p, h', ψ', y₂', vMap,
      M₂_ext, ι₂_ext, T_mer, S_mid₂, v_r2₂, v_r3₂, ψ_ext, e_sph,
      hExc, he_sph_props, he_sph_disj, he_sph_cov⟩ :=
    cut2e_pushforward_method2a_cut_and_sphere_bicollars hDiskParam hSphParam
      W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
      g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund sh₁ sh₂
      hMan_W11 hBdry_W11 ht0 hMan_M1 hInj_ι1 hComp_X1 hX1_sub
      hImg_M1 hDisj_M1_r2 hInter_X1_M1
      hPrep hRef hStrip

  obtain ⟨X₂, g₂_skel, g₂_skel_inv, γ_mer,
      hPre_M2, hComp_X2, hDisj_X2_r3, hUnion_W11, hInter_X2_M2,
      hX2_eq, hNA2_sub_M1, hM1_eq_union,
      hCont_g2, hCont_g2inv, hMaps_g2, hMaps_g2inv, hLeft_g2, hRight_g2,
      hImg_Tmer, hPA_colBox, hIncomp_NA2,
      hCont_γmer, hClosed_γmer, hMaps_γmer, hNotNull_γmer, hγmer_φ1_null⟩ :=
    cut2e_periodic_dual_cup_collar_charts_and_meridian hDiskParam hPoly
      W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁ T'_minus T'_plus
      T_K'_m T_K'_p T_mer S_mid₂ g'₁_slab g'₁_slab_inv φ₁
      r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext
      N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
      ht0 hInj_ι1 hComp_X1 hX1_sub hImg_M1 hInter_X1_M1 hDisj_T'm_T'p
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_T'm hImg_T'p hPA_neg hPA_pos hCont_φ1 hExc

  have ⟨_, _, _, _, _, hδ_pos, hδ_lt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hFC1_M2, hInj_ι2, _, _, hDisj_M2_r2, hM2_sub_M1, _, _,
      hCl_Tmer, hCl_Smid2, hDisj_Tmer_Smid2, hBdry_M2, hShell_M2,
      _, _, _, _, _, hCont_ψext, hG_ext, hψext_Smid2⟩ := hExc

  exact ⟨M₂_ext, ι₂_ext, X₂, T_mer, S_mid₂, v_r2₂, v_r3₂, g₂_skel, g₂_skel_inv,
    δ, ψ_ext, m_sph, e_sph, γ_mer,
    hδ_pos, hδ_lt, hFC1_M2, hPre_M2, hInj_ι2, hComp_X2, hDisj_X2_r3, hDisj_M2_r2,
    hUnion_W11, hInter_X2_M2, hX2_eq, hM2_sub_M1, hNA2_sub_M1, hM1_eq_union,
    hCl_Tmer, hCl_Smid2, hDisj_Tmer_Smid2, hBdry_M2, hShell_M2,
    hCont_g2, hCont_g2inv, hMaps_g2, hMaps_g2inv, hLeft_g2, hRight_g2,
    hImg_Tmer, hPA_colBox, hIncomp_NA2,
    hCont_ψext, hG_ext, hψext_Smid2,
    hCont_γmer, hClosed_γmer, hMaps_γmer, hNotNull_γmer, hγmer_φ1_null,
    he_sph_props, he_sph_disj, he_sph_cov⟩

