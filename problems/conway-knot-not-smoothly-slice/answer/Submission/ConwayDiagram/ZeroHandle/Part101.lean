import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part099
import Submission.ConwayDiagram.ZeroHandle.Part100

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1s_slab_sweep_nullhomotopy : fc1sOutermostDiskProp →
    ∀ (W₁₁ M₀ M₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (β_inv : Torus3 → ℝ × wtTorus2),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      Set.InjOn ι₀ M₀.carrier →
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      (∀ γ : ℝ → (Fin M₀.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₀.carrier →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
        IsZHNullhomotopicLoopIn M₀.carrier γ) →
      Set.InjOn ι₁ M₁.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
      Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) = W₁₁.carrier →
      B_in₁ ⊆ M₁.carrier →
      ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) →
      ContinuousOn g₁_slab X₁ →
      ContinuousOn g₁_slab_inv P₁ →
      Set.MapsTo g₁_slab X₁ P₁ →
      Set.MapsTo g₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) →
      (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) →
      ContinuousOn β_inv P₁ →
      Set.MapsTo fc1sSlabBeta fc1sSlabDom P₁ →
      Set.MapsTo β_inv P₁ fc1sSlabDom →
      (∀ uq ∈ fc1sSlabDom, β_inv (fc1sSlabBeta uq) = uq) →
      (∀ p ∈ P₁, fc1sSlabBeta (β_inv p) = p) →
      fc1sSlabBeta '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) = g₁_slab '' (ι₁ '' T_plus) →
      fc1sSlabBeta '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) = g₁_slab '' (ι₁ '' T_minus) →
      (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X₁ →
        IsZHNullhomotopicLoopIn W₁₁.carrier γ →
        IsZHNullhomotopicLoopIn X₁ γ) →
      ∀ γ : ℝ → (Fin M₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁.carrier →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₁ ∘ γ) →
        IsZHNullhomotopicLoopIn M₁.carrier γ :=
by
  classical
  intro hOutermost W₁₁ M₀ M₁ t₀ ι₀ ι₁ X₁ T_minus T_plus B_in₁
    g₁_slab g₁_slab_inv β_inv P₁
    hInj_ι0 hImg_M0 hLoopPush0
    hInj_ι1 hComp_X1 hDisj_X1 hDisj_M1 hUnion_M1
    hBin1_sub hImg_Bin1 hInter_X1M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hCont_βinv hMaps_β hMaps_βinv hLeft_β hRight_β hBeta_18 hBeta_78
    hX1_incomp
    γ hCont_γ hLoop_γ hMaps_γ hNull_W

  
  
  
  have hComp_simplex : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hComp_cube : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl_nonneg : IsClosed {w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} := by
      have hEq : {w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} =
          ⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have hCl_sum : IsClosed {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
    have hCl_supp : IsClosed {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0} := by
      have hEq : {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0} =
          ⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0} := by
        ext w; simp
      rw [hEq]
      refine isClosed_iInter (fun i => ?_)
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    have hCl : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          ({w : Fin n → ℝ | ∀ i : Fin n, 0 ≤ w i} ∩
            {w : Fin n → ℝ | ∑ i : Fin n, w i = 1}) ∩
          {w : Fin n → ℝ | ∀ i : Fin n, i ∉ s → w i = 0} := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      exact (hCl_nonneg.inter hCl_sum).inter hCl_supp
    refine IsCompact.of_isClosed_subset hComp_cube hCl ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hComp_carrier : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hList : ∀ L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        IsCompact {w : Fin K.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
      intro L
      induction L with
      | nil =>
        have hEq :
            {w : Fin K.n → ℝ | ∃ t ∈ ([] : List _), w ∈ zhSimplexCarrier K.n (zhTetFinset t)} =
              ∅ := by
          ext w; simp
        rw [hEq]; exact isCompact_empty
      | cons t_hd ts ih =>
        have hEq :
            {w : Fin K.n → ℝ | ∃ t ∈ t_hd :: ts, w ∈ zhSimplexCarrier K.n (zhTetFinset t)} =
              zhSimplexCarrier K.n (zhTetFinset t_hd) ∪
              {w : Fin K.n → ℝ | ∃ t ∈ ts, w ∈ zhSimplexCarrier K.n (zhTetFinset t)} := by
          ext w
          constructor
          · rintro ⟨t, ht, hw⟩
            rcases List.mem_cons.mp ht with rfl | ht_tl
            · exact Or.inl hw
            · exact Or.inr ⟨t, ht_tl, hw⟩
          · rintro (hw | ⟨t, ht_tl, hw⟩)
            · exact ⟨t_hd, List.mem_cons.mpr (Or.inl rfl), hw⟩
            · exact ⟨t, List.mem_cons.mpr (Or.inr ht_tl), hw⟩
        rw [hEq]
        exact (hComp_simplex K.n (zhTetFinset t_hd)).union ih
    exact hList K.tets

  have hLinLeftInv : ∀ (K : ZHCombMan3) (ι : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ)),
      Set.InjOn ι K.carrier →
      Continuous ι ∧
      IsClosed (ι '' K.carrier) ∧
      ∃ ι_inv : (Fin W₁₁.n → ℝ) → (Fin K.n → ℝ),
        ContinuousOn ι_inv (ι '' K.carrier) ∧
        Set.MapsTo ι_inv (ι '' K.carrier) K.carrier ∧
        (∀ x ∈ K.carrier, ι_inv (ι x) = x) ∧
        (∀ w ∈ ι '' K.carrier, ι (ι_inv w) = w) := by
    intro K ι hInj
    have hCont : Continuous ι := LinearMap.continuous_of_finiteDimensional ι
    have hComp_K : IsCompact K.carrier := hComp_carrier K
    have hClosed_img : IsClosed (ι '' K.carrier) := (hComp_K.image hCont).isClosed
    haveI : CompactSpace ↥K.carrier := isCompact_iff_compactSpace.mp hComp_K
    let f_sub : ↥K.carrier → ↥(ι '' K.carrier) := fun x => ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
    have hCont_fsub : Continuous f_sub :=
      (hCont.comp continuous_subtype_val).subtype_mk (fun x => ⟨x.1, x.2, rfl⟩)
    have hBij_fsub : Function.Bijective f_sub := by
      refine ⟨?_, ?_⟩
      · intro x₁ x₂ hEq
        exact Subtype.ext (hInj x₁.2 x₂.2 (congrArg Subtype.val hEq))
      · rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    let e : ↥K.carrier ≃ ↥(ι '' K.carrier) := Equiv.ofBijective f_sub hBij_fsub
    have hCont_e : Continuous e := hCont_fsub
    have hCont_esymm : Continuous e.symm :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 hCont_e
    let ι_inv : (Fin W₁₁.n → ℝ) → (Fin K.n → ℝ) := fun w =>
      if hw : w ∈ ι '' K.carrier then (e.symm ⟨w, hw⟩).1 else 0
    have hContOn_inv : ContinuousOn ι_inv (ι '' K.carrier) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp hCont_esymm).congr (fun y => ?_)
      change (e.symm y).1 = (if hw : y.1 ∈ ι '' K.carrier then (e.symm ⟨y.1, hw⟩).1 else 0)
      rw [dif_pos y.2]
    refine ⟨hCont, hClosed_img, ι_inv, hContOn_inv, ?_, ?_, ?_⟩
    · intro w hw
      dsimp only [ι_inv]
      rw [dif_pos hw]
      exact (e.symm ⟨w, hw⟩).2
    · intro x hx
      have hx_img : ι x ∈ ι '' K.carrier := ⟨x, hx, rfl⟩
      dsimp only [ι_inv]
      rw [dif_pos hx_img]
      have he_eq : e ⟨x, hx⟩ = ⟨ι x, hx_img⟩ := rfl
      rw [← he_eq, e.symm_apply_apply]
    · intro w hw
      dsimp only [ι_inv]
      rw [dif_pos hw]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)

  obtain ⟨hCont_ι0, _, ι₀_inv, hCont_ι0inv, hMaps_ι0inv, _, hRight_ι0inv⟩ :=
    hLinLeftInv M₀ ι₀ hInj_ι0
  obtain ⟨hCont_ι1, hClosed_A, ι₁_inv, hCont_ι1inv, hMaps_ι1inv, hLeft_ι1inv, _⟩ :=
    hLinLeftInv M₁ ι₁ hInj_ι1

  let A : Set (Fin W₁₁.n → ℝ) := ι₁ '' M₁.carrier
  have hAX_sub_W : A ∪ X₁ ⊆ W₁₁.carrier := by
    intro w hw
    rw [← hUnion_M1]
    rcases hw with hwA | hwX
    · exact Or.inl (Or.inr hwA)
    · exact Or.inl (Or.inl hwX)

  have hHomTet_sub : wtOpenHomTet (1 / 4) ⊆ wtClosedHomTet (3 / 8) := by
    rintro u ⟨v, hv, rfl⟩
    rcases hv with ⟨hv0, hv1, hv2, hv_sum⟩
    let v' : R3 := (1 / 3 : ℝ) • wtBary3 + (2 / 3 : ℝ) • v
    have hb : wtBary3 0 = 1 / 4 ∧ wtBary3 1 = 1 / 4 ∧ wtBary3 2 = 1 / 4 := by
      simp [wtBary3, BraidClosure.mkR3]
    have hv'0 : v' 0 = (1 / 3 : ℝ) * (1 / 4) + (2 / 3 : ℝ) * v 0 := by
      simp [v', hb.1]
    have hv'1 : v' 1 = (1 / 3 : ℝ) * (1 / 4) + (2 / 3 : ℝ) * v 1 := by
      simp [v', hb.2.1]
    have hv'2 : v' 2 = (1 / 3 : ℝ) * (1 / 4) + (2 / 3 : ℝ) * v 2 := by
      simp [v', hb.2.2]
    refine ⟨v', ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i
    · simp [v', hb.1]; ring
    · simp [v', hb.2.1]; ring
    · simp [v', hb.2.2]; ring

  have hShell_eq : ι₀ '' M₀.carrier = A ∪ X₁ := by
    have hDisj_X1_open : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) :=
      hDisj_X1.mono_right (Set.image_mono hHomTet_sub)
    ext w
    constructor
    · intro hw
      rw [hImg_M0] at hw
      rcases hw with ⟨hwW, hwnot⟩
      rw [← hUnion_M1] at hwW
      rcases hwW with (hwX | hwA) | ⟨u, hu_cl, rfl⟩
      · exact Or.inr hwX
      · exact Or.inl hwA
      · left
        have hu_not_op : u ∉ wtOpenHomTet (1 / 4) := fun hu_op => hwnot ⟨u, hu_op, rfl⟩
        have hu_bdry : u ∈ wtBdryHomTet (1 / 4) := ⟨hu_cl, hu_not_op⟩
        have hw_bdry : zhStdTetEmbed W₁₁.n t₀ u ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) :=
          ⟨u, hu_bdry, rfl⟩
        rw [← hImg_Bin1] at hw_bdry
        exact Set.image_mono hBin1_sub hw_bdry
    · intro hw
      rw [hImg_M0]
      refine ⟨hAX_sub_W hw, ?_⟩
      rcases hw with hwA | hwX
      · exact Set.disjoint_left.mp hDisj_M1 hwA
      · exact Set.disjoint_left.mp hDisj_X1_open hwX

  have hNull_AX : IsZHNullhomotopicLoopIn (A ∪ X₁) (ι₁ ∘ γ) := by
    let γ₀ : ℝ → (Fin M₀.n → ℝ) := fun t => ι₀_inv (ι₁ (γ t))
    have hMaps_ι1γ_M0 : Set.MapsTo (fun t => ι₁ (γ t)) (Set.Icc (0 : ℝ) 1) (ι₀ '' M₀.carrier) := by
      intro t ht
      rw [hShell_eq]
      exact Or.inl ⟨γ t, hMaps_γ ht, rfl⟩
    have hCont_γ0 : ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) :=
      hCont_ι0inv.comp (hCont_ι1.comp_continuousOn hCont_γ) hMaps_ι1γ_M0
    have hLoop_γ0 : γ₀ 0 = γ₀ 1 := by
      dsimp only [γ₀]
      rw [hLoop_γ]
    have hMaps_γ0 : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) M₀.carrier :=
      hMaps_ι0inv.comp hMaps_ι1γ_M0
    have hNull_W0 : IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ₀) := by
      obtain ⟨H_W, p_W, hp_W, hCont_HW, hMaps_HW, hPer_HW, hEnds_HW⟩ := hNull_W
      refine ⟨H_W, p_W, hp_W, hCont_HW, hMaps_HW, hPer_HW, ?_⟩
      intro t ht
      obtain ⟨h0, h1⟩ := hEnds_HW t ht
      refine ⟨?_, h1⟩
      rw [h0]
      change ι₁ (γ t) = ι₀ (ι₀_inv (ι₁ (γ t)))
      exact (hRight_ι0inv (ι₁ (γ t)) (hMaps_ι1γ_M0 ht)).symm
    obtain ⟨H₀, z₀, hz₀, hCont_H0, hMaps_H0, hPer_H0, hEnds_H0⟩ :=
      hLoopPush0 γ₀ hCont_γ0 hLoop_γ0 hMaps_γ0 hNull_W0
    refine ⟨fun st => ι₀ (H₀ st), ι₀ z₀, ?_, hCont_ι0.comp_continuousOn hCont_H0, ?_, ?_, ?_⟩
    · rw [← hShell_eq]; exact ⟨z₀, hz₀, rfl⟩
    · intro s hs t ht
      rw [← hShell_eq]
      exact ⟨H₀ (s, t), hMaps_H0 s hs t ht, rfl⟩
    · intro s hs
      dsimp only
      rw [hPer_H0 s hs]
    · intro t ht
      obtain ⟨h0, h1⟩ := hEnds_H0 t ht
      refine ⟨?_, ?_⟩
      · dsimp only [Function.comp]
        rw [h0]
        exact hRight_ι0inv (ι₁ (γ t)) (hMaps_ι1γ_M0 ht)
      · dsimp only
        rw [h1]

  
  
  
  let rim3 : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 3 / 4 then (-1, 5 - 8 * t) else (-7 + 8 * t, -1)
  let rim2 : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 1 / 2 then (3 - 8 * t, 1) else rim3 t
  let rim : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 1 / 4 then (1, -1 + 8 * t) else rim2 t
  let Rim : Set (ℝ × ℝ) := {p ∈ closedSquare2 1 | max (|p.1|) (|p.2|) = 1}
  let I₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let φ : ℝ × ℝ → ℝ × ℝ := fun st => (1 - st.1) • rim st.2

  have hCont_rim3 : Continuous rim3 := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn
      (fun t ht => ?_)
    have ht' : t = 3 / 4 := ht
    rw [ht']; ext <;> norm_num

  have hCont_rim2 : Continuous rim2 := by
    refine continuous_if_le continuous_id continuous_const
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn
      hCont_rim3.continuousOn
      (fun t ht => ?_)
    have ht' : t = 1 / 2 := ht
    dsimp only [rim3]
    rw [ht', if_pos (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    ext <;> norm_num

  have hCont_rim : Continuous rim := by
    refine continuous_if_le continuous_id continuous_const
      (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      hCont_rim2.continuousOn
      (fun t ht => ?_)
    have ht' : t = 1 / 4 := ht
    dsimp only [rim2]
    rw [ht', if_pos (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    ext <;> norm_num

  have hRim_01 : rim 0 = rim 1 := by
    dsimp only [rim, rim2, rim3]
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 4),
      if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 4)),
      if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)),
      if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 3 / 4))]
    ext <;> norm_num

  have hRim_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, rim t ∈ Rim := by
    rintro t ⟨ht0, ht1⟩
    by_cases h1 : t ≤ 1 / 4
    · have hEq : rim t = (1, -1 + 8 * t) := by dsimp only [rim]; rw [if_pos h1]
      rw [hEq]
      have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨by norm_num, habs⟩, ?_⟩
      dsimp only
      rw [show |(1 : ℝ)| = 1 by norm_num]
      exact max_eq_left habs
    · by_cases h2 : t ≤ 1 / 2
      · have hEq : rim t = (3 - 8 * t, 1) := by
          dsimp only [rim, rim2]; rw [if_neg h1, if_pos h2]
        rw [hEq]
        have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine ⟨⟨habs, by norm_num⟩, ?_⟩
        dsimp only
        rw [show |(1 : ℝ)| = 1 by norm_num]
        exact max_eq_right habs
      · by_cases h3 : t ≤ 3 / 4
        · have hEq : rim t = (-1, 5 - 8 * t) := by
            dsimp only [rim, rim2, rim3]; rw [if_neg h1, if_neg h2, if_pos h3]
          rw [hEq]
          have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨⟨by norm_num, habs⟩, ?_⟩
          dsimp only
          rw [show |(-1 : ℝ)| = 1 by norm_num]
          exact max_eq_left habs
        · have hEq : rim t = (-7 + 8 * t, -1) := by
            dsimp only [rim, rim2, rim3]; rw [if_neg h1, if_neg h2, if_neg h3]
          rw [hEq]
          have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨⟨habs, by norm_num⟩, ?_⟩
          dsimp only
          rw [show |(-1 : ℝ)| = 1 by norm_num]
          exact max_eq_right habs

  have hφ_norm : ∀ u ∈ I₂, φ u ∈ closedSquare2 1 ∧ max (|(φ u).1|) (|(φ u).2|) = 1 - u.1 := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    obtain ⟨⟨hq1, hq2⟩, hq_max⟩ := hRim_in t ht
    have h1s : 0 ≤ 1 - s := by linarith
    have habs1 : |((1 - s) • rim t).1| = (1 - s) * |(rim t).1| := by
      change |(1 - s) * (rim t).1| = (1 - s) * |(rim t).1|
      rw [abs_mul, abs_of_nonneg h1s]
    have habs2 : |((1 - s) • rim t).2| = (1 - s) * |(rim t).2| := by
      change |(1 - s) * (rim t).2| = (1 - s) * |(rim t).2|
      rw [abs_mul, abs_of_nonneg h1s]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [φ]
      rw [habs1]
      calc (1 - s) * |(rim t).1| ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hq1 h1s
        _ ≤ 1 := by linarith
    · dsimp only [φ]
      rw [habs2]
      calc (1 - s) * |(rim t).2| ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hq2 h1s
        _ ≤ 1 := by linarith
    · dsimp only [φ]
      rw [habs1, habs2, ← mul_max_of_nonneg |(rim t).1| |(rim t).2| h1s, hq_max, mul_one]

  let t_of : ℝ × ℝ → ℝ := fun p =>
    let r := max (|p.1|) (|p.2|)
    if r = 0 then 0
    else if p.1 = r then (r + p.2) / (8 * r)
    else if p.2 = r then (3 * r - p.1) / (8 * r)
    else if p.1 = -r then (5 * r - p.2) / (8 * r)
    else (7 * r + p.1) / (8 * r)
  let u_of : ℝ × ℝ → ℝ × ℝ := fun p => (1 - max (|p.1|) (|p.2|), t_of p)

  have hu_of : ∀ p ∈ closedSquare2 1, u_of p ∈ I₂ ∧ φ (u_of p) = p := by
    intro p hp
    let r : ℝ := max (|p.1|) (|p.2|)
    have hr0 : 0 ≤ r := le_trans (abs_nonneg p.1) (le_max_left _ _)
    have hr1 : r ≤ 1 := max_le hp.1 hp.2
    rcases abs_le.mp (le_max_left (|p.1|) (|p.2|)) with ⟨hp1_lo, hp1_hi⟩
    rcases abs_le.mp (le_max_right (|p.1|) (|p.2|)) with ⟨hp2_lo, hp2_hi⟩
    have hs_mem : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    by_cases h0 : r = 0
    · have hp1_0 : p.1 = 0 := by linarith
      have hp2_0 : p.2 = 0 := by linarith
      have ht_eq : t_of p = 0 := by dsimp only [t_of]; rw [if_pos h0]
      refine ⟨⟨hs_mem, ?_⟩, ?_⟩
      · change t_of p ∈ Set.Icc (0 : ℝ) 1
        rw [ht_eq]; exact ⟨by norm_num, by norm_num⟩
      · dsimp only [φ, u_of]
        change (1 - (1 - r)) • rim (t_of p) = p
        rw [show 1 - (1 - r) = r by ring, h0, zero_smul]
        ext
        · exact hp1_0.symm
        · exact hp2_0.symm
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
      have h8r_pos : 0 < 8 * r := by linarith
      by_cases hp1_r : p.1 = r
      · have ht_eq : t_of p = (r + p.2) / (8 * r) := by
          dsimp only [t_of]; rw [if_neg h0, if_pos hp1_r]
        have ht0 : 0 ≤ (r + p.2) / (8 * r) := div_nonneg (by linarith) (le_of_lt h8r_pos)
        have ht_14 : (r + p.2) / (8 * r) ≤ 1 / 4 := by
          have hsub : 0 ≤ (2 * r - (r + p.2)) / (8 * r) :=
            div_nonneg (by linarith) (le_of_lt h8r_pos)
          have h28 : (2 * r) / (8 * r) = 1 / 4 := by field_simp [h0]; ring
          rw [sub_div, h28] at hsub
          linarith
        refine ⟨⟨hs_mem, ?_⟩, ?_⟩
        · change t_of p ∈ Set.Icc (0 : ℝ) 1
          rw [ht_eq]; exact ⟨ht0, by linarith⟩
        · change (1 - (1 - r)) • rim (t_of p) = p
          rw [show 1 - (1 - r) = r by ring, ht_eq]
          dsimp only [rim]
          rw [if_pos ht_14]
          ext
          · change r * 1 = p.1; linarith
          · change r * (-1 + 8 * ((r + p.2) / (8 * r))) = p.2
            field_simp [h0]; ring
      · by_cases hp2_r : p.2 = r
        · have hp1_lt : p.1 < r := lt_of_le_of_ne hp1_hi hp1_r
          have ht_eq : t_of p = (3 * r - p.1) / (8 * r) := by
            dsimp only [t_of]; rw [if_neg h0, if_neg hp1_r, if_pos hp2_r]
          have ht_gt14 : 1 / 4 < (3 * r - p.1) / (8 * r) := by
            have hsub : 0 < ((3 * r - p.1) - 2 * r) / (8 * r) :=
              div_pos (by linarith) h8r_pos
            have h28 : (2 * r) / (8 * r) = 1 / 4 := by field_simp [h0]; ring
            rw [sub_div, h28] at hsub
            linarith
          have ht_le12 : (3 * r - p.1) / (8 * r) ≤ 1 / 2 := by
            have hsub : 0 ≤ (4 * r - (3 * r - p.1)) / (8 * r) :=
              div_nonneg (by linarith) (le_of_lt h8r_pos)
            have h48 : (4 * r) / (8 * r) = 1 / 2 := by field_simp [h0]; ring
            rw [sub_div, h48] at hsub
            linarith
          refine ⟨⟨hs_mem, ?_⟩, ?_⟩
          · change t_of p ∈ Set.Icc (0 : ℝ) 1
            rw [ht_eq]; exact ⟨by linarith, by linarith⟩
          · change (1 - (1 - r)) • rim (t_of p) = p
            rw [show 1 - (1 - r) = r by ring, ht_eq]
            dsimp only [rim, rim2]
            rw [if_neg (not_le.mpr ht_gt14), if_pos ht_le12]
            ext
            · change r * (3 - 8 * ((3 * r - p.1) / (8 * r))) = p.1
              field_simp [h0]; ring
            · change r * 1 = p.2; linarith
        · by_cases hp1_nr : p.1 = -r
          · have hp2_lt : p.2 < r := lt_of_le_of_ne hp2_hi hp2_r
            have ht_eq : t_of p = (5 * r - p.2) / (8 * r) := by
              dsimp only [t_of]; rw [if_neg h0, if_neg hp1_r, if_neg hp2_r, if_pos hp1_nr]
            have ht_gt12 : 1 / 2 < (5 * r - p.2) / (8 * r) := by
              have hsub : 0 < ((5 * r - p.2) - 4 * r) / (8 * r) :=
                div_pos (by linarith) h8r_pos
              have h48 : (4 * r) / (8 * r) = 1 / 2 := by field_simp [h0]; ring
              rw [sub_div, h48] at hsub
              linarith
            have ht_le34 : (5 * r - p.2) / (8 * r) ≤ 3 / 4 := by
              have hsub : 0 ≤ (6 * r - (5 * r - p.2)) / (8 * r) :=
                div_nonneg (by linarith) (le_of_lt h8r_pos)
              have h68 : (6 * r) / (8 * r) = 3 / 4 := by field_simp [h0]; ring
              rw [sub_div, h68] at hsub
              linarith
            refine ⟨⟨hs_mem, ?_⟩, ?_⟩
            · change t_of p ∈ Set.Icc (0 : ℝ) 1
              rw [ht_eq]; exact ⟨by linarith, by linarith⟩
            · change (1 - (1 - r)) • rim (t_of p) = p
              rw [show 1 - (1 - r) = r by ring, ht_eq]
              dsimp only [rim, rim2, rim3]
              rw [if_neg (by linarith : ¬ ((5 * r - p.2) / (8 * r) ≤ 1 / 4)),
                if_neg (not_le.mpr ht_gt12), if_pos ht_le34]
              ext
              · change r * (-1) = p.1; linarith
              · change r * (5 - 8 * ((5 * r - p.2) / (8 * r))) = p.2
                field_simp [h0]; ring
          · have hp2_nr : p.2 = -r := by
              rcases max_choice (|p.1|) (|p.2|) with hmax1 | hmax2
              · exfalso
                have habs1 : |p.1| = r := hmax1.symm
                rcases le_or_gt 0 p.1 with hnn | hneg
                · exact hp1_r (by rw [← habs1, abs_of_nonneg hnn])
                · exact hp1_nr (by rw [← habs1, abs_of_neg hneg]; ring)
              · have habs2 : |p.2| = r := hmax2.symm
                rcases le_or_gt 0 p.2 with hnn | hneg
                · exfalso; exact hp2_r (by rw [← habs2, abs_of_nonneg hnn])
                · rw [← habs2, abs_of_neg hneg]; ring
            have hp1_gt : -r < p.1 := lt_of_le_of_ne hp1_lo (Ne.symm hp1_nr)
            have hp1_lt : p.1 < r := lt_of_le_of_ne hp1_hi hp1_r
            have ht_eq : t_of p = (7 * r + p.1) / (8 * r) := by
              dsimp only [t_of]
              rw [if_neg h0, if_neg hp1_r, if_neg hp2_r, if_neg hp1_nr]
            have ht_gt34 : 3 / 4 < (7 * r + p.1) / (8 * r) := by
              have hsub : 0 < ((7 * r + p.1) - 6 * r) / (8 * r) :=
                div_pos (by linarith) h8r_pos
              have h68 : (6 * r) / (8 * r) = 3 / 4 := by field_simp [h0]; ring
              rw [sub_div, h68] at hsub
              linarith
            have ht_lt1 : (7 * r + p.1) / (8 * r) < 1 := by
              have hsub : 0 < (8 * r - (7 * r + p.1)) / (8 * r) :=
                div_pos (by linarith) h8r_pos
              have h88 : (8 * r) / (8 * r) = 1 := div_self (ne_of_gt h8r_pos)
              rw [sub_div, h88] at hsub
              linarith
            refine ⟨⟨hs_mem, ?_⟩, ?_⟩
            · change t_of p ∈ Set.Icc (0 : ℝ) 1
              rw [ht_eq]; exact ⟨by linarith, by linarith⟩
            · change (1 - (1 - r)) • rim (t_of p) = p
              rw [show 1 - (1 - r) = r by ring, ht_eq]
              dsimp only [rim, rim2, rim3]
              rw [if_neg (by linarith : ¬ ((7 * r + p.1) / (8 * r) ≤ 1 / 4)),
                if_neg (by linarith : ¬ ((7 * r + p.1) / (8 * r) ≤ 1 / 2)),
                if_neg (not_le.mpr ht_gt34)]
              ext
              · change r * (-7 + 8 * ((7 * r + p.1) / (8 * r))) = p.1
                field_simp [h0]; ring
              · change r * (-1) = p.2; linarith

  have hRim_img : rim '' Set.Icc (0 : ℝ) 1 = Rim := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hRim_in t ht
    · intro hp
      obtain ⟨hu_mem, hφ_eq⟩ := hu_of p hp.1
      refine ⟨t_of p, hu_mem.2, ?_⟩
      have hs0 : (u_of p).1 = 0 := by
        change 1 - max (|p.1|) (|p.2|) = 0
        rw [hp.2]; ring
      calc rim (t_of p) = (1 - (u_of p).1) • rim (t_of p) := by rw [hs0, sub_zero, one_smul]
        _ = φ (u_of p) := rfl
        _ = p := hφ_eq

  have ht_of_rim : ∀ t ∈ Set.Ico (0 : ℝ) 1, t_of (rim t) = t := by
    rintro t ⟨ht0, ht1⟩
    have hmax1 : max (|(rim t).1|) (|(rim t).2|) = 1 := (hRim_in t ⟨ht0, le_of_lt ht1⟩).2
    by_cases h1 : t ≤ 1 / 4
    · have hEq : rim t = (1, -1 + 8 * t) := by dsimp only [rim]; rw [if_pos h1]
      dsimp only [t_of]
      rw [hmax1, if_neg one_ne_zero, hEq]
      dsimp only
      rw [if_pos rfl]
      ring
    · by_cases h2 : t ≤ 1 / 2
      · have hEq : rim t = (3 - 8 * t, 1) := by
          dsimp only [rim, rim2]; rw [if_neg h1, if_pos h2]
        dsimp only [t_of]
        rw [hmax1, if_neg one_ne_zero, hEq]
        dsimp only
        rw [if_neg (by linarith : ¬ (3 - 8 * t = 1)), if_pos rfl]
        ring
      · by_cases h3 : t ≤ 3 / 4
        · have hEq : rim t = (-1, 5 - 8 * t) := by
            dsimp only [rim, rim2, rim3]; rw [if_neg h1, if_neg h2, if_pos h3]
          dsimp only [t_of]
          rw [hmax1, if_neg one_ne_zero, hEq]
          dsimp only
          rw [if_neg (by norm_num : ¬ ((-1 : ℝ) = 1)),
            if_neg (by linarith : ¬ (5 - 8 * t = 1)),
            if_pos (by norm_num : (-1 : ℝ) = -(1 : ℝ))]
          ring
        · have hEq : rim t = (-7 + 8 * t, -1) := by
            dsimp only [rim, rim2, rim3]; rw [if_neg h1, if_neg h2, if_neg h3]
          dsimp only [t_of]
          rw [hmax1, if_neg one_ne_zero, hEq]
          dsimp only
          rw [if_neg (by linarith : ¬ (-7 + 8 * t = 1)),
            if_neg (by norm_num : ¬ ((-1 : ℝ) = 1)),
            if_neg (by linarith : ¬ (-7 + 8 * t = -(1 : ℝ)))]
          ring

  have hComp_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc

  have hSqPolar : ∀ (N : ℕ) (S : Set (Fin N → ℝ)) (α : ℝ → (Fin N → ℝ)),
      IsZHNullhomotopicLoopIn S α →
      ∃ G : ℝ × ℝ → (Fin N → ℝ),
        ContinuousOn G (closedSquare2 1) ∧
        Set.MapsTo G (closedSquare2 1) S ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, G (rim t) = α t) := by
    intro N S α ⟨H, p₀, _, hCont_H, hMaps_H, hPer_H, hEnds_H⟩
    let G : ℝ × ℝ → (Fin N → ℝ) := fun p => H (u_of p)
    have hG_φ : ∀ u ∈ I₂, G (φ u) = H u := by
      rintro ⟨s, t⟩ hu
      have hφ_in : φ (s, t) ∈ closedSquare2 1 := (hφ_norm (s, t) hu).1
      obtain ⟨hu'_mem, hφ_u'⟩ := hu_of (φ (s, t)) hφ_in
      have hs_eq : (u_of (φ (s, t))).1 = s := by
        have h1 : max (|(φ (u_of (φ (s, t)))).1|) (|(φ (u_of (φ (s, t)))).2|) =
            1 - (u_of (φ (s, t))).1 := (hφ_norm _ hu'_mem).2
        have h2 : max (|(φ (s, t)).1|) (|(φ (s, t)).2|) = 1 - s := (hφ_norm (s, t) hu).2
        rw [hφ_u'] at h1
        linarith
      have hu'_pair : u_of (φ (s, t)) = (s, t_of (φ (s, t))) := by
        ext
        · exact hs_eq
        · rfl
      dsimp only [G]
      rw [hu'_pair]
      rcases hu with ⟨hs, ht⟩
      have ht' : t_of (φ (s, t)) ∈ Set.Icc (0 : ℝ) 1 := hu'_mem.2
      rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
      · have h1s_ne : 1 - s ≠ 0 := by linarith
        have hrim_eq : rim (t_of (φ (s, t))) = rim t := by
          have hsmul : (1 - s) • rim (t_of (φ (s, t))) = (1 - s) • rim t := by
            calc (1 - s) • rim (t_of (φ (s, t))) = φ (s, t_of (φ (s, t))) := rfl
              _ = φ (u_of (φ (s, t))) := by rw [← hu'_pair]
              _ = φ (s, t) := hφ_u'
              _ = (1 - s) • rim t := rfl
          calc rim (t_of (φ (s, t))) =
                (1 - s)⁻¹ • ((1 - s) • rim (t_of (φ (s, t)))) := by
                  rw [smul_smul, inv_mul_cancel₀ h1s_ne, one_smul]
            _ = (1 - s)⁻¹ • ((1 - s) • rim t) := by rw [hsmul]
            _ = rim t := by rw [smul_smul, inv_mul_cancel₀ h1s_ne, one_smul]
        rcases lt_or_eq_of_le ht'.2 with ht'_lt | ht'_eq1
        · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
          · have ht_same : t_of (φ (s, t)) = t := by
              calc t_of (φ (s, t)) = t_of (rim (t_of (φ (s, t)))) :=
                    (ht_of_rim _ ⟨ht'.1, ht'_lt⟩).symm
                _ = t_of (rim t) := by rw [hrim_eq]
                _ = t := ht_of_rim t ⟨ht.1, ht_lt⟩
            rw [ht_same]
          · have ht'_zero : t_of (φ (s, 1)) = 0 := by
              calc t_of (φ (s, 1)) = t_of (rim (t_of (φ (s, 1)))) :=
                    (ht_of_rim _ ⟨ht'.1, ht'_lt⟩).symm
                _ = t_of (rim 1) := by rw [hrim_eq]
                _ = t_of (rim 0) := by rw [← hRim_01]
                _ = 0 := ht_of_rim 0 ⟨by norm_num, by norm_num⟩
            rw [ht'_zero, hPer_H s hs]
        · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
          · have ht_zero : t = 0 := by
              calc t = t_of (rim t) := (ht_of_rim t ⟨ht.1, ht_lt⟩).symm
                _ = t_of (rim (t_of (φ (s, t)))) := by rw [← hrim_eq]
                _ = t_of (rim 1) := by rw [ht'_eq1]
                _ = t_of (rim 0) := by rw [← hRim_01]
                _ = 0 := ht_of_rim 0 ⟨by norm_num, by norm_num⟩
            rw [ht'_eq1, ht_zero, ← hPer_H s hs]
          · rw [ht'_eq1]
      · rw [(hEnds_H _ ht').2, (hEnds_H t ht).2]
    have hCont_G : ContinuousOn G (closedSquare2 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hCont_φ : Continuous φ :=
        (continuous_const.sub continuous_fst).smul (hCont_rim.comp continuous_snd)
      let φ_sub : ↥I₂ → ↥(closedSquare2 1) := fun u => ⟨φ u.1, (hφ_norm u.1 u.2).1⟩
      have hCont_φsub : Continuous φ_sub :=
        (hCont_φ.comp continuous_subtype_val).subtype_mk (fun u => (hφ_norm u.1 u.2).1)
      have hSurj_φsub : Function.Surjective φ_sub := fun p =>
        ⟨⟨u_of p.1, (hu_of p.1 p.2).1⟩, Subtype.ext (hu_of p.1 p.2).2⟩
      have hCont_Hsub : Continuous (fun u : ↥I₂ => H u.1) :=
        (continuousOn_iff_continuous_domRestrict.mp hCont_H).congr (fun _ => rfl)
      haveI : CompactSpace ↥I₂ :=
        isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
      let G_sub : ↥(closedSquare2 1) → (Fin N → ℝ) := fun p => G p.1
      have hComp_sub : G_sub ∘ φ_sub = (fun u : ↥I₂ => H u.1) := by
        funext u
        exact hG_φ u.1 u.2
      have hCont_Gsub : Continuous G_sub := by
        rw [continuous_iff_isClosed]
        intro C hC
        have hPre_eq : G_sub ⁻¹' C = φ_sub '' ((fun u : ↥I₂ => H u.1) ⁻¹' C) := by
          calc G_sub ⁻¹' C = φ_sub '' (φ_sub ⁻¹' (G_sub ⁻¹' C)) :=
                (hSurj_φsub.image_preimage (G_sub ⁻¹' C)).symm
            _ = φ_sub '' ((G_sub ∘ φ_sub) ⁻¹' C) := rfl
            _ = φ_sub '' ((fun u : ↥I₂ => H u.1) ⁻¹' C) := by rw [hComp_sub]
        rw [hPre_eq]
        exact ((hC.preimage hCont_Hsub).isCompact.image hCont_φsub).isClosed
      exact hCont_Gsub.congr (fun _ => rfl)
    refine ⟨G, hCont_G, ?_, ?_⟩
    · intro p hp
      obtain ⟨hu_mem, _⟩ := hu_of p hp
      exact hMaps_H (u_of p).1 hu_mem.1 (u_of p).2 hu_mem.2
    · intro t ht
      have h0t : ((0 : ℝ), t) ∈ I₂ := ⟨⟨by norm_num, by norm_num⟩, ht⟩
      calc G (rim t) = G (φ (0, t)) := by dsimp only [φ]; rw [sub_zero, one_smul]
        _ = H (0, t) := hG_φ (0, t) h0t
        _ = α t := (hEnds_H t ht).1

  obtain ⟨G, hCont_G, hMaps_G, hG_rim⟩ := hSqPolar W₁₁.n (A ∪ X₁) (ι₁ ∘ γ) hNull_AX

  
  
  
  have hClosed_X1 : IsClosed X₁ := hComp_X1.isClosed
  let slabCoord : (Fin W₁₁.n → ℝ) → ℝ × wtTorus2 := fun w => β_inv (g₁_slab w)
  let slabInv : ℝ × wtTorus2 → (Fin W₁₁.n → ℝ) := fun uq => g₁_slab_inv (fc1sSlabBeta uq)

  have hCont_β : Continuous fc1sSlabBeta :=
    ((continuous_quot_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))).comp
      continuous_fst).prodMk continuous_snd
  have hCont_coord : ContinuousOn slabCoord X₁ := hCont_βinv.comp hCont_g1 hMaps_g1
  have hMaps_coord : Set.MapsTo slabCoord X₁ fc1sSlabDom := hMaps_βinv.comp hMaps_g1
  have hCont_inv : ContinuousOn slabInv fc1sSlabDom :=
    hCont_g1inv.comp hCont_β.continuousOn hMaps_β
  have hMaps_inv : Set.MapsTo slabInv fc1sSlabDom X₁ := hMaps_g1inv.comp hMaps_β

  have hLeft_slab : ∀ w ∈ X₁, slabInv (slabCoord w) = w := by
    intro w hw
    dsimp only [slabInv, slabCoord]
    rw [hRight_β (g₁_slab w) (hMaps_g1 hw), hLeft_g1 w hw]

  have hRight_slab : ∀ uq ∈ fc1sSlabDom, slabCoord (slabInv uq) = uq := by
    intro uq huq
    dsimp only [slabInv, slabCoord]
    rw [hRight_g1 (fc1sSlabBeta uq) (hMaps_β huq), hLeft_β uq huq]

  have hCollar_u0 : ∀ w ∈ X₁ ∩ A, (slabCoord w).1 = 1 / 8 ∨ (slabCoord w).1 = 7 / 8 := by
    intro w hw
    have hw_union : w ∈ (ι₁ '' T_minus) ∪ (ι₁ '' T_plus) := by
      rw [← Set.image_union, ← hInter_X1M1]
      exact hw
    rcases hw_union with hw_m | hw_p
    · right
      have hg : g₁_slab w ∈ g₁_slab '' (ι₁ '' T_minus) := ⟨w, hw_m, rfl⟩
      rw [← hBeta_78] at hg
      rcases hg with ⟨⟨u, q⟩, ⟨hu, _⟩, hEq_b⟩
      have hu_eq : u = 7 / 8 := hu
      have huq_dom : (u, q) ∈ fc1sSlabDom := by
        rw [hu_eq]; exact ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ q⟩
      have hcoord : slabCoord w = (u, q) := by
        dsimp only [slabCoord]
        rw [← hEq_b, hLeft_β (u, q) huq_dom]
      rw [hcoord, hu_eq]
    · left
      have hg : g₁_slab w ∈ g₁_slab '' (ι₁ '' T_plus) := ⟨w, hw_p, rfl⟩
      rw [← hBeta_18] at hg
      rcases hg with ⟨⟨u, q⟩, ⟨hu, _⟩, hEq_b⟩
      have hu_eq : u = 1 / 8 := hu
      have huq_dom : (u, q) ∈ fc1sSlabDom := by
        rw [hu_eq]; exact ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ q⟩
      have hcoord : slabCoord w = (u, q) := by
        dsimp only [slabCoord]
        rw [← hEq_b, hLeft_β (u, q) huq_dom]
      rw [hcoord, hu_eq]

  have hInv_18_in_A : ∀ q : wtTorus2, slabInv (1 / 8, q) ∈ A := by
    intro q
    have hb : fc1sSlabBeta (1 / 8, q) ∈ fc1sSlabBeta '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) :=
      ⟨(1 / 8, q), ⟨rfl, Set.mem_univ q⟩, rfl⟩
    rw [hBeta_18] at hb
    rcases hb with ⟨w', hw'_Tp, hgw'⟩
    have hw'_inter : w' ∈ X₁ ∩ A := by
      change w' ∈ X₁ ∩ (ι₁ '' M₁.carrier)
      rw [hInter_X1M1, Set.image_union]
      exact Or.inr hw'_Tp
    dsimp only [slabInv]
    rw [← hgw', hLeft_g1 w' hw'_inter.1]
    exact hw'_inter.2

  have hInv_78_in_A : ∀ q : wtTorus2, slabInv (7 / 8, q) ∈ A := by
    intro q
    have hb : fc1sSlabBeta (7 / 8, q) ∈ fc1sSlabBeta '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) :=
      ⟨(7 / 8, q), ⟨rfl, Set.mem_univ q⟩, rfl⟩
    rw [hBeta_78] at hb
    rcases hb with ⟨w', hw'_Tm, hgw'⟩
    have hw'_inter : w' ∈ X₁ ∩ A := by
      change w' ∈ X₁ ∩ (ι₁ '' M₁.carrier)
      rw [hInter_X1M1, Set.image_union]
      exact Or.inl hw'_Tm
    dsimp only [slabInv]
    rw [← hgw', hLeft_g1 w' hw'_inter.1]
    exact hw'_inter.2

  let S_core : Set (Fin W₁₁.n → ℝ) := {w ∈ X₁ | (slabCoord w).1 = 1 / 2}
  let Y : Set (Fin W₁₁.n → ℝ) := (A ∪ X₁) \ S_core

  have hA_sub_Y : A ⊆ Y := by
    intro w hwA
    refine ⟨Or.inl hwA, ?_⟩
    rintro ⟨hwX, hu_half⟩
    rcases hCollar_u0 w ⟨hwX, hwA⟩ with h18 | h78 <;> linarith

  let δ_core : (Fin W₁₁.n → ℝ) → ℝ := fun w =>
    if w ∈ X₁ then (3 / 8 : ℝ) - |(slabCoord w).1 - 1 / 2| else 0

  have hδ_on_A : ∀ w ∈ A, δ_core w = 0 := by
    intro w hwA
    dsimp only [δ_core]
    by_cases hwX : w ∈ X₁
    · rw [if_pos hwX]
      rcases hCollar_u0 w ⟨hwX, hwA⟩ with h18 | h78
      · rw [h18]; norm_num
      · rw [h78]; norm_num
    · rw [if_neg hwX]

  have hCont_δ : ContinuousOn δ_core (A ∪ X₁) := by
    have hCont_δA : ContinuousOn δ_core A :=
      continuousOn_const.congr (fun w hw => hδ_on_A w hw)
    have hCont_δX : ContinuousOn δ_core X₁ := by
      have hCont_expr : ContinuousOn (fun w => (3 / 8 : ℝ) - |(slabCoord w).1 - 1 / 2|) X₁ :=
        continuousOn_const.sub ((continuous_fst.comp_continuousOn hCont_coord).sub continuousOn_const).abs
      exact hCont_expr.congr (fun w hw => by dsimp only [δ_core]; rw [if_pos hw])
    exact hCont_δA.union_of_isClosed hCont_δX hClosed_A hClosed_X1

  have hδ_lt_in_Y : ∀ w ∈ A ∪ X₁, δ_core w < 1 / 4 → w ∈ Y := by
    intro w hw hlt
    refine ⟨hw, ?_⟩
    rintro ⟨hwX, hu_half⟩
    have hval : δ_core w = 3 / 8 := by
      dsimp only [δ_core]
      rw [if_pos hwX, hu_half]
      norm_num
    linarith

  let clamp_lo : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w =>
    slabInv (min ((slabCoord w).1) (3 / 8), (slabCoord w).2)
  let clamp_hi : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w =>
    slabInv (max ((slabCoord w).1) (5 / 8), (slabCoord w).2)

  have hClamp_lo : ContinuousOn clamp_lo X₁ ∧ Set.MapsTo clamp_lo X₁ Y := by
    have hMaps_dom : Set.MapsTo (fun w => (min ((slabCoord w).1) (3 / 8), (slabCoord w).2))
        X₁ fc1sSlabDom := by
      intro w hw
      have hdom := hMaps_coord hw
      exact ⟨⟨le_min hdom.1.1 (by norm_num), le_trans (min_le_right _ _) (by norm_num)⟩, hdom.2⟩
    have hCont_pair : ContinuousOn (fun w => (min ((slabCoord w).1) (3 / 8), (slabCoord w).2)) X₁ :=
      ((continuous_id.min continuous_const).comp_continuousOn
        (continuous_fst.comp_continuousOn hCont_coord)).prodMk
        (continuous_snd.comp_continuousOn hCont_coord)
    refine ⟨hCont_inv.comp hCont_pair hMaps_dom, ?_⟩
    intro w hw
    have hw_X : clamp_lo w ∈ X₁ := hMaps_inv (hMaps_dom hw)
    refine ⟨Or.inr hw_X, ?_⟩
    rintro ⟨_, hu_half⟩
    dsimp only [clamp_lo] at hu_half
    rw [hRight_slab _ (hMaps_dom hw)] at hu_half
    have hle : min ((slabCoord w).1) (3 / 8) ≤ 3 / 8 := min_le_right _ _
    dsimp only at hu_half
    linarith

  have hClamp_hi : ContinuousOn clamp_hi X₁ ∧ Set.MapsTo clamp_hi X₁ Y := by
    have hMaps_dom : Set.MapsTo (fun w => (max ((slabCoord w).1) (5 / 8), (slabCoord w).2))
        X₁ fc1sSlabDom := by
      intro w hw
      have hdom := hMaps_coord hw
      exact ⟨⟨le_trans (by norm_num) (le_max_right _ _), max_le hdom.1.2 (by norm_num)⟩, hdom.2⟩
    have hCont_pair : ContinuousOn (fun w => (max ((slabCoord w).1) (5 / 8), (slabCoord w).2)) X₁ :=
      ((continuous_id.max continuous_const).comp_continuousOn
        (continuous_fst.comp_continuousOn hCont_coord)).prodMk
        (continuous_snd.comp_continuousOn hCont_coord)
    refine ⟨hCont_inv.comp hCont_pair hMaps_dom, ?_⟩
    intro w hw
    have hw_X : clamp_hi w ∈ X₁ := hMaps_inv (hMaps_dom hw)
    refine ⟨Or.inr hw_X, ?_⟩
    rintro ⟨_, hu_half⟩
    dsimp only [clamp_hi] at hu_half
    rw [hRight_slab _ (hMaps_dom hw)] at hu_half
    have hge : (5 / 8 : ℝ) ≤ max ((slabCoord w).1) (5 / 8) := le_max_right _ _
    dsimp only at hu_half
    linarith

  have hPre_Rim : IsPreconnected Rim := by
    rw [← hRim_img]
    exact (convex_Icc (0 : ℝ) 1).isPreconnected.image rim hCont_rim.continuousOn

  have hRim_dichotomy : ∀ h : ℝ × ℝ → (Fin W₁₁.n → ℝ),
      ContinuousOn h Rim →
      (∀ q ∈ Rim, 1 / 8 < δ_core (h q) ∧ δ_core (h q) < 1 / 4) →
      (∀ q ∈ Rim, h q ∈ X₁) ∧
      ((∀ q ∈ Rim, clamp_lo (h q) = h q) ∨ (∀ q ∈ Rim, clamp_hi (h q) = h q)) := by
    intro h hCont_h hBounds
    have hIn_X1 : ∀ q ∈ Rim, h q ∈ X₁ := by
      intro q hq
      by_contra hnotX
      have h0 : δ_core (h q) = 0 := by dsimp only [δ_core]; rw [if_neg hnotX]
      linarith [(hBounds q hq).1]
    refine ⟨hIn_X1, ?_⟩
    let u0_fn : ℝ × ℝ → ℝ := fun q => (slabCoord (h q)).1
    have hCont_u0 : ContinuousOn u0_fn Rim :=
      continuous_fst.comp_continuousOn (hCont_coord.comp hCont_h hIn_X1)
    have hPre_img : IsPreconnected (u0_fn '' Rim) := hPre_Rim.image u0_fn hCont_u0
    have hSub_open : u0_fn '' Rim ⊆ Set.Iio (3 / 8 : ℝ) ∪ Set.Ioi (5 / 8 : ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      have hlt : δ_core (h q) < 1 / 4 := (hBounds q hq).2
      dsimp only [δ_core] at hlt
      rw [if_pos (hIn_X1 q hq)] at hlt
      have habs : (1 / 8 : ℝ) < |(slabCoord (h q)).1 - 1 / 2| := by linarith
      rcases lt_or_ge ((slabCoord (h q)).1) (1 / 2) with hlo | hhi
      · rw [abs_of_neg (by linarith)] at habs
        exact Or.inl (show u0_fn q < 3 / 8 by dsimp only [u0_fn]; linarith)
      · rw [abs_of_nonneg (by linarith)] at habs
        exact Or.inr (show 5 / 8 < u0_fn q by dsimp only [u0_fn]; linarith)
    have hDisj_open : Disjoint (Set.Iio (3 / 8 : ℝ)) (Set.Ioi (5 / 8 : ℝ)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      change x < 3 / 8 at hx1
      change 5 / 8 < x at hx2
      linarith
    rcases IsPreconnected.subset_or_subset isOpen_Iio isOpen_Ioi hDisj_open hSub_open hPre_img with
      hAll_lo | hAll_hi
    · left
      intro q hq
      have hlt : (slabCoord (h q)).1 < 3 / 8 := hAll_lo ⟨q, hq, rfl⟩
      dsimp only [clamp_lo]
      rw [min_eq_left (le_of_lt hlt)]
      exact hLeft_slab (h q) (hIn_X1 q hq)
    · right
      intro q hq
      have hgt : 5 / 8 < (slabCoord (h q)).1 := hAll_hi ⟨q, hq, rfl⟩
      dsimp only [clamp_hi]
      rw [max_eq_left (le_of_lt hgt)]
      exact hLeft_slab (h q) (hIn_X1 q hq)

  let r_A : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w =>
    if w ∈ X₁ then
      if (slabCoord w).1 ≤ 1 / 2 then slabInv (1 / 8, (slabCoord w).2)
      else slabInv (7 / 8, (slabCoord w).2)
    else w

  have hrA_id : ∀ w ∈ A, r_A w = w := by
    intro w hwA
    dsimp only [r_A]
    by_cases hwX : w ∈ X₁
    · rw [if_pos hwX]
      rcases hCollar_u0 w ⟨hwX, hwA⟩ with h18 | h78
      · rw [if_pos (by linarith : (slabCoord w).1 ≤ 1 / 2)]
        calc slabInv (1 / 8, (slabCoord w).2) = slabInv (slabCoord w) := by
              rw [← h18, Prod.mk.eta]
          _ = w := hLeft_slab w hwX
      · rw [if_neg (by linarith : ¬ ((slabCoord w).1 ≤ 1 / 2))]
        calc slabInv (7 / 8, (slabCoord w).2) = slabInv (slabCoord w) := by
              rw [← h78, Prod.mk.eta]
          _ = w := hLeft_slab w hwX
    · rw [if_neg hwX]

  have hMaps_rA : Set.MapsTo r_A Y A := by
    intro w hwY
    dsimp only [r_A]
    by_cases hwX : w ∈ X₁
    · rw [if_pos hwX]
      by_cases hle : (slabCoord w).1 ≤ 1 / 2
      · rw [if_pos hle]; exact hInv_18_in_A (slabCoord w).2
      · rw [if_neg hle]; exact hInv_78_in_A (slabCoord w).2
    · rw [if_neg hwX]
      rcases hwY.1 with hwA | hwX'
      · exact hwA
      · exact absurd hwX' hwX

  have hCont_rA : ContinuousOn r_A Y := by
    let X_plus : Set (Fin W₁₁.n → ℝ) :=
      slabInv '' (Set.Icc (1 / 8 : ℝ) (1 / 2) ×ˢ (Set.univ : Set wtTorus2))
    let X_minus : Set (Fin W₁₁.n → ℝ) :=
      slabInv '' (Set.Icc (1 / 2 : ℝ) (7 / 8) ×ˢ (Set.univ : Set wtTorus2))
    have hSub_plus : (Set.Icc (1 / 8 : ℝ) (1 / 2) ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom :=
      fun uq huq => ⟨⟨huq.1.1, le_trans huq.1.2 (by norm_num)⟩, huq.2⟩
    have hSub_minus : (Set.Icc (1 / 2 : ℝ) (7 / 8) ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom :=
      fun uq huq => ⟨⟨le_trans (by norm_num) huq.1.1, huq.1.2⟩, huq.2⟩
    have hCl_Xplus : IsClosed X_plus :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (hCont_inv.mono hSub_plus)).isClosed
    have hCl_Xminus : IsClosed X_minus :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (hCont_inv.mono hSub_minus)).isClosed
    rw [continuousOn_iff_continuous_domRestrict]
    let rA_sub : ↥Y → (Fin W₁₁.n → ℝ) := fun y => r_A y.1
    let S₁ : Set ↥Y := {y : ↥Y | y.1 ∈ A}
    let S₂ : Set ↥Y := {y : ↥Y | y.1 ∈ X_plus}
    let S₃ : Set ↥Y := {y : ↥Y | y.1 ∈ X_minus}
    have hCl_S1 : IsClosed S₁ := hClosed_A.preimage continuous_subtype_val
    have hCl_S2 : IsClosed S₂ := hCl_Xplus.preimage continuous_subtype_val
    have hCl_S3 : IsClosed S₃ := hCl_Xminus.preimage continuous_subtype_val
    have hCover_Y : (S₁ ∪ S₂) ∪ S₃ = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases y.2.1 with hyA | hyX
      · exact Or.inl (Or.inl hyA)
      · have hdom := hMaps_coord hyX
        rcases le_total ((slabCoord y.1).1) (1 / 2) with hle | hge
        · left; right
          exact ⟨slabCoord y.1, ⟨⟨hdom.1.1, hle⟩, Set.mem_univ _⟩, hLeft_slab y.1 hyX⟩
        · right
          exact ⟨slabCoord y.1, ⟨⟨hge, hdom.1.2⟩, Set.mem_univ _⟩, hLeft_slab y.1 hyX⟩
    have hCont_S1 : ContinuousOn rA_sub S₁ :=
      continuous_subtype_val.continuousOn.congr (fun y hy => hrA_id y.1 hy)
    have hCont_S2 : ContinuousOn rA_sub S₂ := by
      have hMaps_S2_X : Set.MapsTo Subtype.val S₂ X₁ := by
        rintro y ⟨uq, huq, hEq⟩
        rw [← hEq]
        exact hMaps_inv (hSub_plus huq)
      have hMaps_18 : Set.MapsTo (fun y : ↥Y => ((1 / 8 : ℝ), (slabCoord y.1).2)) S₂ fc1sSlabDom :=
        fun _ _ => ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
      have hCont_branch : ContinuousOn (fun y : ↥Y => slabInv (1 / 8, (slabCoord y.1).2)) S₂ :=
        hCont_inv.comp
          (continuousOn_const.prodMk
            (continuous_snd.comp_continuousOn
              (hCont_coord.comp continuous_subtype_val.continuousOn hMaps_S2_X)))
          hMaps_18
      refine hCont_branch.congr (fun y hy => ?_)
      rcases hy with ⟨uq, huq, hEq⟩
      have hyX : y.1 ∈ X₁ := by rw [← hEq]; exact hMaps_inv (hSub_plus huq)
      have hcoord_eq : slabCoord y.1 = uq := by
        rw [← hEq]; exact hRight_slab uq (hSub_plus huq)
      dsimp only [rA_sub, r_A]
      rw [if_pos hyX, if_pos (by rw [hcoord_eq]; exact huq.1.2)]
    have hCont_S3 : ContinuousOn rA_sub S₃ := by
      have hMaps_S3_X : Set.MapsTo Subtype.val S₃ X₁ := by
        rintro y ⟨uq, huq, hEq⟩
        rw [← hEq]
        exact hMaps_inv (hSub_minus huq)
      have hMaps_78 : Set.MapsTo (fun y : ↥Y => ((7 / 8 : ℝ), (slabCoord y.1).2)) S₃ fc1sSlabDom :=
        fun _ _ => ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
      have hCont_branch : ContinuousOn (fun y : ↥Y => slabInv (7 / 8, (slabCoord y.1).2)) S₃ :=
        hCont_inv.comp
          (continuousOn_const.prodMk
            (continuous_snd.comp_continuousOn
              (hCont_coord.comp continuous_subtype_val.continuousOn hMaps_S3_X)))
          hMaps_78
      refine hCont_branch.congr (fun y hy => ?_)
      rcases hy with ⟨uq, huq, hEq⟩
      have hyX : y.1 ∈ X₁ := by rw [← hEq]; exact hMaps_inv (hSub_minus huq)
      have hcoord_eq : slabCoord y.1 = uq := by
        rw [← hEq]; exact hRight_slab uq (hSub_minus huq)
      have hne_half : (slabCoord y.1).1 ≠ 1 / 2 := fun hhalf => y.2.2 ⟨hyX, hhalf⟩
      have hnot_le : ¬ ((slabCoord y.1).1 ≤ 1 / 2) := by
        intro hle
        apply hne_half
        rw [hcoord_eq] at hle ⊢
        linarith [huq.1.1]
      dsimp only [rA_sub, r_A]
      rw [if_pos hyX, if_neg hnot_le]
    have hCont_all : ContinuousOn rA_sub Set.univ := by
      rw [← hCover_Y]
      exact (hCont_S1.union_of_isClosed hCont_S2 hCl_S1 hCl_S2).union_of_isClosed
        hCont_S3 (hCl_S1.union hCl_S2) hCl_S3
    exact (continuousOn_univ.mp hCont_all).congr (fun _ => rfl)

  
  
  
  have hδG_rim : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → δ_core (G p) = 0 := by
    intro p hp hmax
    have hp_rim : p ∈ rim '' Set.Icc (0 : ℝ) 1 := by
      rw [hRim_img]; exact ⟨hp, hmax⟩
    rcases hp_rim with ⟨t, ht, rfl⟩
    rw [hG_rim t ht]
    exact hδ_on_A (ι₁ (γ t)) ⟨γ t, hMaps_γ ht, rfl⟩

  obtain ⟨E_ext, disks, hClosed_E, hE_sub_sq, hRim_sub_E, hδ_lt_E, hDisj_disks, hd_props, hCover_sq⟩ :=
    hOutermost (fun p => δ_core (G p)) (hCont_δ.comp hCont_G hMaps_G) hδG_rim

  let Φ_fn : Fin disks.length → (ℝ × ℝ → ℝ × ℝ) := fun k => (disks[k.val]'k.isLt).1
  let Ψ_fn : Fin disks.length → (ℝ × ℝ → ℝ × ℝ) := fun k => (disks[k.val]'k.isLt).2
  let D_set : Fin disks.length → Set (ℝ × ℝ) := fun k => Φ_fn k '' closedSquare2 1

  have hClosed_D : ∀ k : Fin disks.length, IsClosed (D_set k) := by
    intro k
    have hk_mem : disks[k.val]'k.isLt ∈ disks := List.getElem_mem _
    exact (hComp_sq.image_of_continuousOn (hd_props _ hk_mem).1).isClosed

  have hExists_rep : ∀ k : Fin disks.length,
      ∃ Ĝ : ℝ × ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn Ĝ (closedSquare2 1) ∧
        Set.MapsTo Ĝ (closedSquare2 1) Y ∧
        (∀ q ∈ Rim, Ĝ q = G (Φ_fn k q)) := by
    intro k
    have hk_mem : disks[k.val]'k.isLt ∈ disks := List.getElem_mem _
    obtain ⟨hCont_Φk, _, _, _, hΦk_sub, _, hΦk_rim_δ⟩ := hd_props _ hk_mem
    have hMaps_Φk : Set.MapsTo (Φ_fn k) (closedSquare2 1) (closedSquare2 1) :=
      fun q hq => hΦk_sub ⟨q, hq, rfl⟩
    have hCont_GΦ_sq : ContinuousOn (fun q => G (Φ_fn k q)) (closedSquare2 1) :=
      hCont_G.comp hCont_Φk hMaps_Φk
    have hRim_sub_sq : Rim ⊆ closedSquare2 1 := fun _ hq => hq.1
    obtain ⟨hGΦ_in_X1, hClamp_branch⟩ :=
      hRim_dichotomy (fun q => G (Φ_fn k q)) (hCont_GΦ_sq.mono hRim_sub_sq)
        (fun q hq => hΦk_rim_δ q hq.1 hq.2)
    let β_k : ℝ → (Fin W₁₁.n → ℝ) := fun t => G (Φ_fn k (rim t))
    have hCont_βk : ContinuousOn β_k (Set.Icc (0 : ℝ) 1) :=
      (hCont_GΦ_sq.mono hRim_sub_sq).comp hCont_rim.continuousOn hRim_in
    have hLoop_βk : β_k 0 = β_k 1 := by
      dsimp only [β_k]; rw [hRim_01]
    have hMaps_βk : Set.MapsTo β_k (Set.Icc (0 : ℝ) 1) X₁ :=
      fun t ht => hGΦ_in_X1 (rim t) (hRim_in t ht)
    have hNull_βk_W : IsZHNullhomotopicLoopIn W₁₁.carrier β_k := by
      have h00_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := ⟨by norm_num, by norm_num⟩
      have hCont_φ : Continuous φ :=
        (continuous_const.sub continuous_fst).smul (hCont_rim.comp continuous_snd)
      refine ⟨fun st => G (Φ_fn k (φ st)), G (Φ_fn k (0, 0)),
        hAX_sub_W (hMaps_G (hMaps_Φk h00_sq)),
        hCont_GΦ_sq.comp hCont_φ.continuousOn (fun st hst => (hφ_norm st hst).1),
        ?_, ?_, ?_⟩
      · intro s hs t ht
        exact hAX_sub_W (hMaps_G (hMaps_Φk (hφ_norm (s, t) ⟨hs, ht⟩).1))
      · intro s _
        dsimp only [φ]
        rw [hRim_01]
      · intro t _
        refine ⟨?_, ?_⟩
        · dsimp only [φ, β_k]
          rw [sub_zero, one_smul]
        · dsimp only [φ]
          rw [sub_self, zero_smul]
          rfl
    have hNull_βk_X1 : IsZHNullhomotopicLoopIn X₁ β_k :=
      hX1_incomp β_k hCont_βk hLoop_βk hMaps_βk hNull_βk_W
    obtain ⟨G_k, hCont_Gk, hMaps_Gk, hGk_rim⟩ := hSqPolar W₁₁.n X₁ β_k hNull_βk_X1
    have hGk_on_Rim : ∀ q ∈ Rim, G_k q = G (Φ_fn k q) := by
      intro q hq
      have hq_img : q ∈ rim '' Set.Icc (0 : ℝ) 1 := by rwa [hRim_img]
      rcases hq_img with ⟨t, ht, rfl⟩
      exact hGk_rim t ht
    rcases hClamp_branch with hFix_lo | hFix_hi
    · refine ⟨fun q => clamp_lo (G_k q), hClamp_lo.1.comp hCont_Gk hMaps_Gk,
        hClamp_lo.2.comp hMaps_Gk, ?_⟩
      intro q hq
      dsimp only
      rw [hGk_on_Rim q hq, hFix_lo q hq]
    · refine ⟨fun q => clamp_hi (G_k q), hClamp_hi.1.comp hCont_Gk hMaps_Gk,
        hClamp_hi.2.comp hMaps_Gk, ?_⟩
      intro q hq
      dsimp only
      rw [hGk_on_Rim q hq, hFix_hi q hq]

  let Ĝ_fn : Fin disks.length → ℝ × ℝ → (Fin W₁₁.n → ℝ) :=
    fun k => Classical.choose (hExists_rep k)
  have hĜ_spec : ∀ k : Fin disks.length,
      ContinuousOn (Ĝ_fn k) (closedSquare2 1) ∧
      Set.MapsTo (Ĝ_fn k) (closedSquare2 1) Y ∧
      (∀ q ∈ Rim, Ĝ_fn k q = G (Φ_fn k q)) :=
    fun k => Classical.choose_spec (hExists_rep k)

  let f_fn : Fin disks.length → ℝ × ℝ → (Fin W₁₁.n → ℝ) :=
    fun k p => Ĝ_fn k (Ψ_fn k p)

  have hf_spec : ∀ k : Fin disks.length,
      ContinuousOn (f_fn k) (D_set k) ∧
      Set.MapsTo (f_fn k) (D_set k) Y ∧
      (∀ p ∈ D_set k ∩ E_ext, f_fn k p = G p) := by
    intro k
    have hk_mem : disks[k.val]'k.isLt ∈ disks := List.getElem_mem _
    obtain ⟨_, hCont_Ψk, hLeft_dk, _, _, hInter_dk, _⟩ := hd_props _ hk_mem
    obtain ⟨hCont_Ĝk, hMaps_Ĝk, hĜk_rim⟩ := hĜ_spec k
    have hMaps_Ψk : Set.MapsTo (Ψ_fn k) (D_set k) (closedSquare2 1) := by
      rintro _ ⟨q, hq, rfl⟩
      change (disks[k.val]'k.isLt).2 ((disks[k.val]'k.isLt).1 q) ∈ closedSquare2 1
      rw [hLeft_dk q hq]
      exact hq
    refine ⟨hCont_Ĝk.comp hCont_Ψk hMaps_Ψk, hMaps_Ĝk.comp hMaps_Ψk, ?_⟩
    intro p hp
    change p ∈ (disks[k.val]'k.isLt).1 '' closedSquare2 1 ∩ E_ext at hp
    rw [hInter_dk] at hp
    rcases hp with ⟨q, hq_rim, rfl⟩
    dsimp only [f_fn, Φ_fn, Ψ_fn]
    rw [hLeft_dk q hq_rim.1, hĜk_rim q hq_rim]

  let pasteStep : ℕ → (ℝ × ℝ → (Fin W₁₁.n → ℝ)) → (ℝ × ℝ → (Fin W₁₁.n → ℝ)) :=
    fun m prev p =>
      if hm : m < disks.length then
        if p ∈ D_set ⟨m, hm⟩ then f_fn ⟨m, hm⟩ p else prev p
      else
        prev p
  let pasteAux : ℕ → ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun m => Nat.rec G pasteStep m
  let K_set : ℕ → Set (ℝ × ℝ) := fun m =>
    E_ext ∪ {p : ℝ × ℝ | ∃ i : Fin disks.length, i.val < m ∧ p ∈ D_set i}

  have hPaste_ind : ∀ m : ℕ, m ≤ disks.length →
      IsClosed (K_set m) ∧
      ContinuousOn (pasteAux m) (K_set m) ∧
      Set.MapsTo (pasteAux m) (K_set m) Y ∧
      (∀ p ∈ E_ext, pasteAux m p = G p) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hK0 : K_set 0 = E_ext := by
        ext p
        simp [K_set]
      rw [hK0]
      refine ⟨hClosed_E, hCont_G.mono hE_sub_sq, ?_, fun _ _ => rfl⟩
      intro p hpE
      exact hδ_lt_in_Y (G p) (hMaps_G (hE_sub_sq hpE)) (hδ_lt_E p hpE)
    | succ m ih =>
      intro hm_succ
      have hm : m < disks.length := hm_succ
      let k : Fin disks.length := ⟨m, hm⟩
      obtain ⟨hCl_Km, hCont_m, hMaps_m, hOnE_m⟩ := ih (Nat.le_of_lt hm)
      obtain ⟨hCont_fk, hMaps_fk, hfk_inter⟩ := hf_spec k
      have hK_succ : K_set (m + 1) = K_set m ∪ D_set k := by
        ext p
        constructor
        · rintro (hpE | ⟨i, hi_lt, hpDi⟩)
          · exact Or.inl (Or.inl hpE)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hi_m | hi_eq
            · exact Or.inl (Or.inr ⟨i, hi_m, hpDi⟩)
            · have hik : i = k := Fin.ext hi_eq
              rw [hik] at hpDi
              exact Or.inr hpDi
        · rintro ((hpE | ⟨i, hi_m, hpDi⟩) | hpDk)
          · exact Or.inl hpE
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi_m, hpDi⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self m, hpDk⟩
      have hEqOn_Dk : Set.EqOn (pasteAux (m + 1)) (f_fn k) (D_set k) := by
        intro p hpDk
        change pasteStep m (pasteAux m) p = f_fn k p
        dsimp only [pasteStep]
        rw [dif_pos hm, if_pos hpDk]
      have hEqOn_Km : Set.EqOn (pasteAux (m + 1)) (pasteAux m) (K_set m) := by
        intro p hpKm
        change pasteStep m (pasteAux m) p = pasteAux m p
        dsimp only [pasteStep]
        rw [dif_pos hm]
        by_cases hpDk : p ∈ D_set k
        · rw [if_pos hpDk]
          rcases hpKm with hpE | ⟨i, hi_m, hpDi⟩
          · rw [hfk_inter p ⟨hpDk, hpE⟩, hOnE_m p hpE]
          · exfalso
            have hne : i ≠ k := fun hEq => Nat.ne_of_lt hi_m (congrArg Fin.val hEq)
            exact Set.disjoint_left.mp (hDisj_disks i k hne) hpDi hpDk
        · rw [if_neg hpDk]
      rw [hK_succ]
      refine ⟨hCl_Km.union (hClosed_D k),
        (hCont_m.congr hEqOn_Km).union_of_isClosed (hCont_fk.congr hEqOn_Dk) hCl_Km (hClosed_D k),
        ?_, ?_⟩
      · rintro p (hpKm | hpDk)
        · rw [hEqOn_Km hpKm]; exact hMaps_m hpKm
        · rw [hEqOn_Dk hpDk]; exact hMaps_fk hpDk
      · intro p hpE
        rw [hEqOn_Km (Or.inl hpE), hOnE_m p hpE]

  obtain ⟨_, hCont_clean_K, hMaps_clean_K, hClean_on_E⟩ :=
    hPaste_ind disks.length le_rfl

  have hK_all : K_set disks.length = closedSquare2 1 := by
    rw [hCover_sq]
    ext p
    simp only [K_set, Set.mem_union, Set.mem_setOf_eq]
    refine or_congr_right ?_
    constructor
    · rintro ⟨i, _, hpDi⟩
      exact ⟨disks[i.val]'i.isLt, List.getElem_mem _, hpDi⟩
    · rintro ⟨d, hd, hp_d⟩
      rcases List.mem_iff_getElem.mp hd with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, hidx, hp_d⟩

  let G_clean : ℝ × ℝ → (Fin W₁₁.n → ℝ) := pasteAux disks.length
  have hCont_Gclean : ContinuousOn G_clean (closedSquare2 1) := by
    rw [← hK_all]; exact hCont_clean_K
  have hMaps_Gclean : Set.MapsTo G_clean (closedSquare2 1) Y := by
    rw [← hK_all]; exact hMaps_clean_K
  have hGclean_rim : ∀ t ∈ Set.Icc (0 : ℝ) 1, G_clean (rim t) = ι₁ (γ t) := by
    intro t ht
    dsimp only [G_clean]
    rw [hClean_on_E (rim t) (hRim_sub_E (hRim_in t ht)), hG_rim t ht]
    rfl

  
  let H_final : ℝ × ℝ → (Fin M₁.n → ℝ) := fun st => ι₁_inv (r_A (G_clean (φ st)))
  have h00_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := ⟨by norm_num, by norm_num⟩
  let z_base : Fin M₁.n → ℝ := ι₁_inv (r_A (G_clean (0, 0)))
  have hz_base : z_base ∈ M₁.carrier :=
    hMaps_ι1inv (hMaps_rA (hMaps_Gclean h00_sq))

  have hCont_φ : Continuous φ :=
    (continuous_const.sub continuous_fst).smul (hCont_rim.comp continuous_snd)
  have hMaps_φ_I2 : Set.MapsTo φ I₂ (closedSquare2 1) :=
    fun st hst => (hφ_norm st hst).1
  have hCont_Hfinal : ContinuousOn H_final I₂ :=
    hCont_ι1inv.comp
      (hCont_rA.comp
        (hCont_Gclean.comp hCont_φ.continuousOn hMaps_φ_I2)
        (hMaps_Gclean.comp hMaps_φ_I2))
      (hMaps_rA.comp (hMaps_Gclean.comp hMaps_φ_I2))

  refine ⟨H_final, z_base, hz_base, hCont_Hfinal, ?_, ?_, ?_⟩
  · intro s hs t ht
    exact hMaps_ι1inv (hMaps_rA (hMaps_Gclean (hMaps_φ_I2 ⟨hs, ht⟩)))
  · intro s _
    dsimp only [H_final, φ]
    rw [hRim_01]
  · intro t ht
    refine ⟨?_, ?_⟩
    · dsimp only [H_final, φ]
      rw [sub_zero, one_smul, hGclean_rim t ht,
        hrA_id (ι₁ (γ t)) ⟨γ t, hMaps_γ ht, rfl⟩,
        hLeft_ι1inv (γ t) (hMaps_γ ht)]
    · dsimp only [H_final, φ, z_base]
      rw [sub_self, zero_smul]
      rfl


theorem fc1_gl3z_summand_and_zcover_reflection : ∀ (W₁₁ M₀ M₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₀ M₀.carrier →
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      (∀ γ : ℝ → (Fin M₀.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₀.carrier →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
        IsZHNullhomotopicLoopIn M₀.carrier γ) →
      IsZHOrientablePLMan3 M₁ →
      IsPreconnected M₁.carrier →
      Set.InjOn ι₁ M₁.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) →
      Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) = W₁₁.carrier →
      IsClosed T_minus →
      IsClosed T_plus →
      IsClosed B_in₁ →
      Disjoint T_minus T_plus →
      Disjoint T_minus B_in₁ →
      Disjoint T_plus B_in₁ →
      M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ →
      B_in₁ ⊆ M₁.carrier →
      ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) →
      ContinuousOn g₁_slab X₁ →
      ContinuousOn g₁_slab_inv P₁ →
      Set.MapsTo g₁_slab X₁ P₁ →
      Set.MapsTo g₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) →
      (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) →
      g₁_slab '' (ι₁ '' T_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g₁_slab '' (ι₁ '' T_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X₁ →
        IsZHNullhomotopicLoopIn W₁₁.carrier γ →
        IsZHNullhomotopicLoopIn X₁ γ) →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      ∃ (L_inv L_fwd : Torus3 → Torus3)
        (Φ_hat₁ : (Fin M₁.n → ℝ) → ℝ × wtTorus2),
        Continuous L_inv ∧
        Continuous L_fwd ∧
        (∀ p : Torus3, L_fwd (L_inv p) = p) ∧
        (∀ q : Torus3, L_inv (L_fwd q) = q) ∧
        L_inv 0 = 0 ∧
        ContinuousOn Φ_hat₁ M₁.carrier ∧
        (∀ w ∈ M₁.carrier, (QuotientAddGroup.mk (Φ_hat₁ w).1, (Φ_hat₁ w).2) = L_inv (Φ₁₁ (ι₁ w))) ∧
        (∀ γ : ℝ → (Fin M₁.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁.carrier →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₁ (γ t)).2) →
          IsZHNullhomotopicLoopIn M₁.carrier γ) :=
by
  classical
  intro W₁₁ M₀ M₁ t₀ ι₀ ι₁ X₁ T_minus T_plus B_in₁ g₁_slab g₁_slab_inv Φ₁₁ Φ₁₁_inv P₁
    _hMan_W11 _hBdry_W11 _hPre_W11 _ht0
    hInj_ι0 hImg_M0 hLoopPush0
    _hMan_M1 hPre_M1 hInj_ι1 hComp_X1 hDisj_X1 hDisj_M1 hUnion_M1
    _hCl_Tm _hCl_Tp _hCl_Bin1 _hDisj_TmTp _hDisj_TmBin _hDisj_TpBin
    _hBdry_M1 hBin1_sub hImg_Bin1 hInter_X1M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_Tm hImg_Tp hX1_incomp
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
  have hDiskParam : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  let ψ₀ : ℝ × wtTorus2 → Torus3 := fun uq => Φ₁₁ (g₁_slab_inv (fc1sSlabBeta uq))
  obtain ⟨_hX1_sub, hM1_sub,
      ⟨β_inv, hCont_βinv, hMaps_β, hMaps_βinv, hLeft_β, hRight_β, hBeta_18, hBeta_78⟩,
      hCont_ψ0, hInj_ψ0, hOpen_ψ0, hPre_compl0, hDisj_core, hPi1_ψ0⟩ :=
    fc1s_torus_slab_bridge W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁
      g₁_slab g₁_slab_inv Φ₁₁ Φ₁₁_inv
      hPre_M1 hComp_X1 hDisj_X1 hUnion_M1 hBin1_sub hImg_Bin1 hInter_X1M1
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_Tm hImg_Tp hX1_incomp
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
  obtain ⟨hEndo, v₁, v₂, P₀, d₁, g₃, w₀,
      hDet_P0, hd1_pos, hg3_pos, hP0_v1, hP0_v2, hDescend⟩ :=
    fc1s_slab_period_lattice_and_sl3z_reduction ψ₀ hCont_ψ0 hPi1_ψ0

  have hIoo_sub : (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom := by
    rintro ⟨u, q⟩ ⟨hu, hq⟩
    exact ⟨⟨le_of_lt hu.1, le_of_lt hu.2⟩, hq⟩
  have hHalf_sub : ({(1 / 2 : ℝ)} ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom := by
    rintro ⟨u, q⟩ ⟨hu, hq⟩
    dsimp at hu
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨⟨by norm_num, by norm_num⟩, hq⟩

  have hTransport : ∀ (A : Matrix (Fin 3) (Fin 3) ℤ) (d g : ℕ)
      (ψ_hat : ℝ × wtTorus2 → ℝ × wtTorus2),
      A.det = 1 →
      (∀ uq ∈ fc1sSlabDom, fc1sCovProj d g (ψ_hat uq) = fc1sTorusEndo A (ψ₀ uq)) →
      Set.InjOn (fc1sCovProj d g ∘ ψ_hat) fc1sSlabDom ∧
      IsOpen ((fc1sCovProj d g ∘ ψ_hat) '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)) ∧
      IsPreconnected ((Set.univ : Set Torus3) \
        ((fc1sCovProj d g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) := by
    intro A d g ψ_hat hDet_A hEq_A
    obtain ⟨hCont_A, hCont_Ainv, hLeft_A, hRight_A, _⟩ := hEndo A hDet_A
    refine ⟨?_, ?_, ?_⟩
    · intro uq₁ huq₁ uq₂ huq₂ hEq_proj
      change fc1sCovProj d g (ψ_hat uq₁) = fc1sCovProj d g (ψ_hat uq₂) at hEq_proj
      rw [hEq_A uq₁ huq₁, hEq_A uq₂ huq₂] at hEq_proj
      have hψ_eq : ψ₀ uq₁ = ψ₀ uq₂ := by
        calc ψ₀ uq₁ = fc1sTorusEndo A.adjugate (fc1sTorusEndo A (ψ₀ uq₁)) := (hLeft_A _).symm
          _ = fc1sTorusEndo A.adjugate (fc1sTorusEndo A (ψ₀ uq₂)) := by rw [hEq_proj]
          _ = ψ₀ uq₂ := hLeft_A _
      exact hInj_ψ0 huq₁ huq₂ hψ_eq
    · have hImg_eq : (fc1sCovProj d g ∘ ψ_hat) '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ) =
          (fc1sTorusEndo A.adjugate) ⁻¹' (ψ₀ '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)) := by
        ext p
        constructor
        · rintro ⟨uq, huq, rfl⟩
          show fc1sTorusEndo A.adjugate (fc1sCovProj d g (ψ_hat uq)) ∈
            ψ₀ '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)
          rw [hEq_A uq (hIoo_sub huq), hLeft_A]
          exact ⟨uq, huq, rfl⟩
        · intro hp
          rcases hp with ⟨uq, huq, hEq_p⟩
          refine ⟨uq, huq, ?_⟩
          change fc1sCovProj d g (ψ_hat uq) = p
          rw [hEq_A uq (hIoo_sub huq), hEq_p, hRight_A]
      rw [hImg_eq]
      exact hOpen_ψ0.preimage hCont_Ainv
    · have hCompl_eq : (Set.univ : Set Torus3) \
          ((fc1sCovProj d g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)) =
          fc1sTorusEndo A '' ((Set.univ : Set Torus3) \ (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) := by
        ext q
        constructor
        · intro hq
          refine ⟨fc1sTorusEndo A.adjugate q, ⟨Set.mem_univ _, ?_⟩, hRight_A q⟩
          rintro ⟨uq, huq, hEq_u⟩
          apply hq.2
          refine ⟨uq, huq, ?_⟩
          change fc1sCovProj d g (ψ_hat uq) = q
          rw [hEq_A uq (hHalf_sub huq), hEq_u, hRight_A]
        · rintro ⟨p, hp, rfl⟩
          refine ⟨Set.mem_univ _, ?_⟩
          rintro ⟨uq, huq, hEq_u⟩
          apply hp.2
          refine ⟨uq, huq, ?_⟩
          change fc1sCovProj d g (ψ_hat uq) = fc1sTorusEndo A p at hEq_u
          rw [hEq_A uq (hHalf_sub huq)] at hEq_u
          calc ψ₀ uq = fc1sTorusEndo A.adjugate (fc1sTorusEndo A (ψ₀ uq)) := (hLeft_A _).symm
            _ = fc1sTorusEndo A.adjugate (fc1sTorusEndo A p) := by rw [hEq_u]
            _ = p := hLeft_A _
      rw [hCompl_eq]
      exact hPre_compl0.image _ hCont_A.continuousOn

  obtain ⟨ψ_hat₀, hCont_hat0, hEq_hat0⟩ :=
    hDescend P₀ 1 g₃ Nat.zero_lt_one hg3_pos
      (by rw [hP0_v1]; rfl)
      (by simp)
      (by rw [hP0_v1]; exact dvd_zero _)
      (by rw [hP0_v2]; rfl)
      (by simp)
      (by rw [hP0_v2]; exact dvd_refl _)
  obtain ⟨hInj_hat0, hOpen_hat0, hPre_hat0⟩ := hTransport P₀ 1 g₃ ψ_hat₀ hDet_P0 hEq_hat0
  have hg3_eq : g₃ = 1 :=
    (fc1s_covering_separation_and_fund_domain 1 g₃ ψ_hat₀ Nat.zero_lt_one hg3_pos
      hCont_hat0 hInj_hat0 hOpen_hat0 hPre_hat0).1.2

  let U₄ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, -w₀; 0, 0, 1]
  have hDet_U4 : U₄.det = 1 := by
    simp [U₄, Matrix.det_fin_three]
  let P : Matrix (Fin 3) (Fin 3) ℤ := U₄ * P₀
  have hDet_P : P.det = 1 := by
    dsimp [P]
    rw [Matrix.det_mul, hDet_U4, hDet_P0, mul_one]
  have hP_v1 : P.mulVec v₁ = ![0, (d₁ : ℤ), 0] := by
    dsimp [P]
    rw [← Matrix.mulVec_mulVec, hP0_v1]
    ext i
    fin_cases i <;> simp [U₄, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hP_v2 : P.mulVec v₂ = ![0, 0, 1] := by
    dsimp [P]
    rw [← Matrix.mulVec_mulVec, hP0_v2, hg3_eq, Nat.cast_one]
    ext i
    fin_cases i <;> simp [U₄, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

  obtain ⟨ψ_hat, hCont_hat, hEq_hat⟩ :=
    hDescend P d₁ 1 hd1_pos Nat.zero_lt_one
      (by rw [hP_v1]; rfl)
      (by rw [hP_v1]; exact dvd_refl _)
      (by simp)
      (by rw [hP_v2]; rfl)
      (by rw [hP_v2]; exact dvd_zero _)
      (by simp)
  obtain ⟨hInj_hat, hOpen_hat, hPre_hat⟩ := hTransport P d₁ 1 ψ_hat hDet_P hEq_hat
  obtain ⟨_, s_Ω₀, hCont_sΩ, hsΩ_proj⟩ :=
    fc1s_covering_separation_and_fund_domain d₁ 1 ψ_hat hd1_pos Nat.zero_lt_one
      hCont_hat hInj_hat hOpen_hat hPre_hat

  let L_inv : Torus3 → Torus3 := fc1sTorusEndo P
  let L_fwd : Torus3 → Torus3 := fc1sTorusEndo P.adjugate
  obtain ⟨hCont_Linv, hCont_Lfwd, hL_left, hL_right, hLinv_0⟩ := hEndo P hDet_P
  let Φ_hat₁ : (Fin M₁.n → ℝ) → ℝ × wtTorus2 := fun w => s_Ω₀ (L_inv (Φ₁₁ (ι₁ w)))

  have hCont_ι1 : Continuous ι₁ := LinearMap.continuous_of_finiteDimensional ι₁
  have hMaps_ι1 : Set.MapsTo ι₁ M₁.carrier W₁₁.carrier :=
    fun w hw => hM1_sub ⟨w, hw, rfl⟩
  let S_core_T : Set Torus3 := (fc1sCovProj d₁ 1 ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)
  have hMaps_to_compl : Set.MapsTo (fun w => L_inv (Φ₁₁ (ι₁ w))) M₁.carrier
      ((Set.univ : Set Torus3) \ S_core_T) := by
    intro w hw
    refine ⟨Set.mem_univ _, ?_⟩
    rintro ⟨uq, huq, hEq_u⟩
    apply hDisj_core w hw
    refine ⟨uq, huq, ?_⟩
    change fc1sCovProj d₁ 1 (ψ_hat uq) = L_inv (Φ₁₁ (ι₁ w)) at hEq_u
    rw [hEq_hat uq (hHalf_sub huq)] at hEq_u
    dsimp [L_inv, L_fwd] at hEq_u ⊢
    calc ψ₀ uq = fc1sTorusEndo P.adjugate (fc1sTorusEndo P (ψ₀ uq)) := (hL_left _).symm
      _ = fc1sTorusEndo P.adjugate (fc1sTorusEndo P (Φ₁₁ (ι₁ w))) := by rw [hEq_u]
      _ = Φ₁₁ (ι₁ w) := hL_left _

  have hCont_LΦι : ContinuousOn (fun w => L_inv (Φ₁₁ (ι₁ w))) M₁.carrier :=
    hCont_Linv.comp_continuousOn (hCont_Φ11.comp hCont_ι1.continuousOn hMaps_ι1)
  have hCont_Φhat1 : ContinuousOn Φ_hat₁ M₁.carrier :=
    hCont_sΩ.comp hCont_LΦι hMaps_to_compl
  have hProj_Φhat1 : ∀ w ∈ M₁.carrier,
      (QuotientAddGroup.mk (Φ_hat₁ w).1, (Φ_hat₁ w).2) = L_inv (Φ₁₁ (ι₁ w)) :=
    fun w hw => hsΩ_proj (L_inv (Φ₁₁ (ι₁ w))) (hMaps_to_compl hw)

  refine ⟨L_inv, L_fwd, Φ_hat₁,
    hCont_Linv, hCont_Lfwd, hL_left, hL_right, hLinv_0,
    hCont_Φhat1, hProj_Φhat1, ?_⟩
  intro γ hCont_γ hLoop_γ hMaps_γ hNull2
  obtain ⟨H₂, q₀, _, hCont_H2, _, hPer_H2, hEnds_H2⟩ := hNull2
  let I₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let H_W : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun st =>
    Φ₁₁_inv (L_fwd (QuotientAddGroup.mk ((1 - st.1) * (Φ_hat₁ (γ st.2)).1), H₂ st))
  let w_base : Fin W₁₁.n → ℝ := Φ₁₁_inv (L_fwd (0, q₀))
  have hNull_W : IsZHNullhomotopicLoopIn W₁₁.carrier (ι₁ ∘ γ) := by
    refine ⟨H_W, w_base, hMaps_Φ11inv (Set.mem_univ _), ?_, ?_, ?_, ?_⟩
    · have hCont_γ_snd : ContinuousOn (fun st : ℝ × ℝ => γ st.2) I₂ :=
        hCont_γ.comp continuous_snd.continuousOn (fun _ hst => hst.2)
      have hMaps_γ_snd : Set.MapsTo (fun st : ℝ × ℝ => γ st.2) I₂ M₁.carrier :=
        fun _ hst => hMaps_γ hst.2
      have hCont_hat_snd : ContinuousOn (fun st : ℝ × ℝ => Φ_hat₁ (γ st.2)) I₂ :=
        hCont_Φhat1.comp hCont_γ_snd hMaps_γ_snd
      have hCont_r_part : ContinuousOn (fun st : ℝ × ℝ =>
          (1 - st.1) * (Φ_hat₁ (γ st.2)).1) I₂ :=
        (continuousOn_const.sub continuous_fst.continuousOn).mul
          (continuous_fst.comp_continuousOn hCont_hat_snd)
      have hCont_q_part : ContinuousOn (fun st : ℝ × ℝ =>
          (QuotientAddGroup.mk ((1 - st.1) * (Φ_hat₁ (γ st.2)).1) : AddCircle (1 : ℝ))) I₂ :=
        (continuous_quot_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))).comp_continuousOn
          hCont_r_part
      have hCont_pair : ContinuousOn (fun st : ℝ × ℝ =>
          ((QuotientAddGroup.mk ((1 - st.1) * (Φ_hat₁ (γ st.2)).1) : AddCircle (1 : ℝ)),
           H₂ st)) I₂ :=
        hCont_q_part.prodMk hCont_H2
      exact (hCont_Φ11inv.comp hCont_Lfwd).comp_continuousOn hCont_pair
    · intro s _ t _
      exact hMaps_Φ11inv (Set.mem_univ _)
    · intro s hs
      dsimp [H_W]
      rw [hLoop_γ, hPer_H2 s hs]
    · intro t ht
      obtain ⟨hH2_0, hH2_1⟩ := hEnds_H2 t ht
      constructor
      · dsimp [H_W, Function.comp]
        rw [sub_zero, one_mul, hH2_0, hProj_Φhat1 (γ t) (hMaps_γ ht)]
        dsimp [L_fwd, L_inv]
        rw [hL_left, hLeft_Φ11 (ι₁ (γ t)) (hMaps_ι1 (hMaps_γ ht))]
      · dsimp [H_W, w_base]
        rw [sub_self, zero_mul, QuotientAddGroup.mk_zero, hH2_1]
  exact fc1s_slab_sweep_nullhomotopy (fc1s_brickwork_outermost_disks hDiskParam)
    W₁₁ M₀ M₁ t₀ ι₀ ι₁ X₁ T_minus T_plus B_in₁ g₁_slab g₁_slab_inv β_inv
    hInj_ι0 hImg_M0 hLoopPush0
    hInj_ι1 hComp_X1 hDisj_X1 hDisj_M1 hUnion_M1
    hBin1_sub hImg_Bin1 hInter_X1M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hCont_βinv hMaps_β hMaps_βinv hLeft_β hRight_β hBeta_18 hBeta_78
    hX1_incomp γ hCont_γ hLoop_γ hMaps_γ hNull_W


theorem comb_torus3_first_cut_slab_box_charts : ∀ (W₁₁ M₀ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₀ : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₀ : Finset (Fin M₀.n))
      (Φ₁₁ : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₀ : (Fin W₁₁.n → ℝ) → Torus3)
      (H₀ : ℝ × (Fin W₁₁.n → ℝ) → Torus3),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₀ →
      IsPreconnected M₀.carrier →
      Set.InjOn ι₀ M₀.carrier →
      ι₀ '' M₀.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      ι₀ '' M₀.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      M₀.isBdryFace f_minus₀ →
      zhSimplexCarrier M₀.n f_minus₀ ⊆ M₀.bdryCarrier →
      ι₀ '' zhSimplexCarrier M₀.n f_minus₀ =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} →
      (∃ A_m : R3 →ᵃ[ℝ] (Fin M₀.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m u ∈ zhSimplexCarrier M₀.n f_minus₀ ∧
          ι₀ (A_m u) = zhStdTetEmbed W₁₁.n t₀ u) →
      (∀ γ : ℝ → (Fin M₀.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₀.carrier →
        IsZHNullhomotopicLoopIn W₁₁.carrier (ι₀ ∘ γ) →
        IsZHNullhomotopicLoopIn M₀.carrier γ) →
      ContinuousOn Φ₁₁ W₁₁.carrier →
      Continuous Φ₁₁_inv →
      Set.MapsTo Φ₁₁_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁_inv (Φ₁₁ w) = w) →
      (∀ p : Torus3, Φ₁₁ (Φ₁₁_inv p) = p) →
      Φ₁₁ (zhTetBaryComb W₁₁.n t₀ (fun _ => 1 / 4)) = 0 →
      ContinuousOn φ₀ W₁₁.carrier →
      ContinuousOn H₀ (Set.Icc (0 : ℝ) 1 ×ˢ W₁₁.carrier) →
      (∀ w ∈ W₁₁.carrier, H₀ (0, w) = Φ₁₁ w ∧ H₀ (1, w) = φ₀ w) →
      (∀ u ∈ wtClosedHomTet (1 / 2), φ₀ (zhStdTetEmbed W₁₁.n t₀ u) = 0) →
      BrownSchoenflies3DProp →
      ZHCombLoopDiskProp →
      ∃ (L_inv L_fwd : Torus3 → Torus3)
        (M₁ : ZHCombMan3)
        (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (X₁ : Set (Fin W₁₁.n → ℝ))
        (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
        (f_minus₁ : Finset (Fin M₁.n))
        (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
        (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
        (Φ_hat₁ : (Fin M₁.n → ℝ) → ℝ × wtTorus2),
        let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
        let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
          (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
        let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
          (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
        Continuous L_inv ∧
        Continuous L_fwd ∧
        (∀ p : Torus3, L_fwd (L_inv p) = p) ∧
        (∀ q : Torus3, L_inv (L_fwd q) = q) ∧
        L_inv 0 = 0 ∧
        IsZHOrientablePLMan3 M₁ ∧
        IsPreconnected M₁.carrier ∧
        Set.InjOn ι₁ M₁.carrier ∧
        IsCompact X₁ ∧
        Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
        X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) = W₁₁.carrier ∧
        IsClosed T_minus ∧
        IsClosed T_plus ∧
        IsClosed B_in₁ ∧
        Disjoint T_minus T_plus ∧
        Disjoint T_minus B_in₁ ∧
        Disjoint T_plus B_in₁ ∧
        M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ ∧
        ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        M₁.isBdryFace f_minus₁ ∧
        zhSimplexCarrier M₁.n f_minus₁ ⊆ B_in₁ ∧
        ι₁ '' zhSimplexCarrier M₁.n f_minus₁ =
          zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
            {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
        (∃ A_m₁ : R3 →ᵃ[ℝ] (Fin M₁.n → ℝ),
          ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
            A_m₁ u ∈ zhSimplexCarrier M₁.n f_minus₁ ∧
            ι₁ (A_m₁ u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
        X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) ∧
        ContinuousOn g₁_slab X₁ ∧
        ContinuousOn g₁_slab_inv P₁ ∧
        Set.MapsTo g₁_slab X₁ P₁ ∧
        Set.MapsTo g₁_slab_inv P₁ X₁ ∧
        (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) ∧
        (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) ∧
        g₁_slab '' (ι₁ '' T_minus) =
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} ∧
        g₁_slab '' (ι₁ '' T_plus) =
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} ∧
        IsZHChartPAOn B_slab_neg (g₁_slab_inv ∘ torus3Proj) ∧
        IsZHChartPAOn B_slab_pos (g₁_slab_inv ∘ torus3Proj) ∧
        ContinuousOn Φ_hat₁ M₁.carrier ∧
        (∀ w ∈ M₁.carrier, (QuotientAddGroup.mk (Φ_hat₁ w).1, (Φ_hat₁ w).2) = L_inv (Φ₁₁ (ι₁ w))) ∧
        (∀ γ : ℝ → (Fin M₁.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁.carrier →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₁ (γ t)).2) →
          IsZHNullhomotopicLoopIn M₁.carrier γ) :=
by
  classical
  intro W₁₁ M₀ t₀ ι₀ f_minus₀ Φ₁₁ Φ₁₁_inv φ₀ H₀
    hMan_W11 hBdry_W11 hPre_W11 ht0
    hMan_M0 hPre_M0 hInj_ι0 hImg_M0 hBdry_M0
    hf_minus0_bdry hf_minus0_sub hf_minus0_img hAm0 hLoopPush0
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11 hΦ11_bary
    hCont_φ0 hCont_H0 hH0_ends hφ0_zero
    _hBrown hLoop
  have hDiskParam : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  have hArr : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid :=
    arrangement_face_poset_barycenters_and_carrier_bij
  have hEquiv : ∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K :=
    fc1_comb_links_iff_orientable_pl_man3 hDiskParam
  have hFC1_M0 : IsFC1CombMan3 M₀ := (hEquiv M₀).mp hMan_M0
  obtain ⟨K₀, ι_K₀, f_minus_K₀, X₀_init, σ_init, W_init, hState_init⟩ :=
    fc1_refine_and_extract_initial_slice W₁₁ M₀ t₀ ι₀ f_minus₀ Φ₁₁ Φ₁₁_inv φ₀ H₀
      hMan_W11 hBdry_W11 hPre_W11 ht0
      hFC1_M0 hPre_M0 hInj_ι0 hImg_M0 hBdry_M0
      hf_minus0_bdry hf_minus0_sub hf_minus0_img hAm0
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11 hΦ11_bary
      hCont_φ0 hCont_H0 hH0_ends hφ0_zero
  have hDescent : ∀ (m : ℕ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      fc1GenusSqSum K X₀ = m →
      ∃ (K_t : ZHCombMan3)
        (ι_t : (Fin K_t.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_t : Finset (Fin K_t.n))
        (X₀_t : Finset (Fin K_t.n))
        (σ_t : Fin K_t.n → ℤ)
        (W_t : List (Fin K_t.n)),
        IsFC1SliceState W₁₁ t₀ K_t ι_t f_minus_t X₀_t σ_t W_t ∧
        ¬ HasFC1CompressibleComp W₁₁ K_t ι_t X₀_t := by
    intro m
    refine Nat.strongRecOn m (fun m ih K ι_K f_minus_K X₀ σ_side W_loop hState hm => ?_)
    by_cases hComp : HasFC1CompressibleComp W₁₁ K ι_K X₀
    · obtain ⟨K', ι_K', f_minus_K', X₀', σ_side', W_loop', hState', hLt⟩ :=
        fc1_single_compression_step hLoop hEquiv hArr W₁₁ M₀ t₀ ι₀
          hMan_W11 hBdry_W11 ht0 hInj_ι0 hImg_M0 hLoopPush0
          K ι_K f_minus_K X₀ σ_side W_loop hState hComp
      have hLt_m : fc1GenusSqSum K' X₀' < m := hm ▸ hLt
      exact ih (fc1GenusSqSum K' X₀') hLt_m K' ι_K' f_minus_K' X₀' σ_side' W_loop' hState' rfl
    · exact ⟨K, ι_K, f_minus_K, X₀, σ_side, W_loop, hState, hComp⟩
  obtain ⟨K_t, ι_t, f_minus_t, X₀_t, σ_t, W_t, hState_t, hIncomp_t⟩ :=
    hDescent (fc1GenusSqSum K₀ X₀_init) K₀ ι_K₀ f_minus_K₀ X₀_init σ_init W_init hState_init rfl
  obtain ⟨M₁, ι₁, X₁, T_minus, T_plus, B_in₁, f_minus₁, g₁_slab, g₁_slab_inv,
      hFC1_M1, hPre_M1, hInj_ι1, hComp_X1, hDisj_X1, hDisj_M1, hUnion_M1,
      hCl_Tm, hCl_Tp, hCl_Bin1, hDisj_TmTp, hDisj_TmBin, hDisj_TpBin, hBdry_M1,
      hImg_Bin1, hf_minus1_bdry, hf_minus1_sub, hf_minus1_img, hAm1, hInter_X1M1,
      hCont_g1, hCont_g1inv, hMaps_g1, hMaps_g1inv, hLeft_g1, hRight_g1,
      hImg_Tm, hImg_Tp, hPA_slab_neg, hPA_slab_pos, hX1_incomp⟩ :=
    fc1_terminal_torus_cut_and_slab_charts hDiskParam W₁₁ t₀ Φ₁₁ Φ₁₁_inv
      hMan_W11 hBdry_W11 hPre_W11 ht0
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      K_t ι_t f_minus_t X₀_t σ_t W_t hState_t hIncomp_t
  have hMan_M1 : IsZHOrientablePLMan3 M₁ := (hEquiv M₁).mpr hFC1_M1
  have hBin1_sub : B_in₁ ⊆ M₁.carrier := by
    intro w hw
    have hw_bdry : w ∈ M₁.bdryCarrier := by
      rw [hBdry_M1]
      exact Or.inr hw
    rcases hw_bdry with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩
  obtain ⟨L_inv, L_fwd, Φ_hat₁,
      hCont_Linv, hCont_Lfwd, hL_left, hL_right, hLinv_0,
      hCont_Φhat1, hΦhat1_eq, hLoopRefl1⟩ :=
    fc1_gl3z_summand_and_zcover_reflection W₁₁ M₀ M₁ t₀ ι₀ ι₁ X₁ T_minus T_plus B_in₁
      g₁_slab g₁_slab_inv Φ₁₁ Φ₁₁_inv
      hMan_W11 hBdry_W11 hPre_W11 ht0
      hInj_ι0 hImg_M0 hLoopPush0
      hMan_M1 hPre_M1 hInj_ι1 hComp_X1 hDisj_X1 hDisj_M1 hUnion_M1
      hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin
      hBdry_M1 hBin1_sub hImg_Bin1 hInter_X1M1
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_Tm hImg_Tp hX1_incomp
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
  exact ⟨L_inv, L_fwd, M₁, ι₁, X₁, T_minus, T_plus, B_in₁, f_minus₁, g₁_slab, g₁_slab_inv, Φ_hat₁,
    hCont_Linv, hCont_Lfwd, hL_left, hL_right, hLinv_0,
    hMan_M1, hPre_M1, hInj_ι1, hComp_X1, hDisj_X1, hDisj_M1, hUnion_M1,
    hCl_Tm, hCl_Tp, hCl_Bin1, hDisj_TmTp, hDisj_TmBin, hDisj_TpBin, hBdry_M1,
    hImg_Bin1, hf_minus1_bdry, hf_minus1_sub, hf_minus1_img, hAm1, hInter_X1M1,
    hCont_g1, hCont_g1inv, hMaps_g1, hMaps_g1inv, hLeft_g1, hRight_g1,
    hImg_Tm, hImg_Tp, hPA_slab_neg, hPA_slab_pos,
    hCont_Φhat1, hΦhat1_eq, hLoopRefl1⟩


theorem torus3_bicollared_slab_gl2z_winding : ∀ (e_slab : Torus3 → Torus3) (K_comp : Set Torus3),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let P_minus := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)}
      let P_plus := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)}
      ContinuousOn e_slab P₁ →
      Set.InjOn e_slab P₁ →
      IsCompact K_comp →
      IsPreconnected K_comp →
      (e_slab '' P₁) ∪ K_comp = Set.univ →
      (e_slab '' P₁) ∩ K_comp = e_slab '' (P_minus ∪ P_plus) →
      (∃ h_minus : Torus3 → ℝ,
        ContinuousOn h_minus (e_slab '' P_minus) ∧
        ∀ q ∈ e_slab '' P_minus, QuotientAddGroup.mk (h_minus q) = q.1) →
      ∃ (b₁₁ b₁₂ b₂₁ b₂₂ : ℤ) (F_tilde : ℝ × ℝ × ℝ → R3),
        |b₁₁ * b₂₂ - b₁₂ * b₂₁| = 1 ∧
        ContinuousOn F_tilde (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ) ∧
        (∀ s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), ∀ u₁ u₂ : ℝ,
          torus3Proj (F_tilde (s, u₁, u₂)) =
            e_slab (QuotientAddGroup.mk s, QuotientAddGroup.mk u₁, QuotientAddGroup.mk u₂)) ∧
        (∀ s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), ∀ u₁ u₂ : ℝ, ∀ m₁ m₂ : ℤ,
          F_tilde (s, u₁ + (m₁ : ℝ), u₂ + (m₂ : ℝ)) =
            F_tilde (s, u₁, u₂) +
              BraidClosure.mkR3 0 ((b₁₁ * m₁ + b₁₂ * m₂ : ℤ) : ℝ) ((b₂₁ * m₁ + b₂₂ * m₂ : ℤ) : ℝ)) :=
by
  classical
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  intro e_slab K_comp P₁ P_minus P_plus
    hCont_eslab hInj_eslab hComp_K hPre_K hUnion_K hInter_K
    ⟨h_minus, hCont_hm, hLift_hm⟩

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_q1 : Continuous q1 := continuous_quot_mk

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hq1_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a
    change (a : AddCircle (1 : ℝ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    simp only [zsmul_one]

  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 :=
    fun k => (hq1_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩

  have hq1_add_int : ∀ (u : ℝ) (k : ℤ), q1 (u + (k : ℝ)) = q1 u := by
    intro u k
    change QuotientAddGroup.mk (u + (k : ℝ)) = QuotientAddGroup.mk u
    rw [QuotientAddGroup.mk_add]
    change q1 u + q1 (k : ℝ) = q1 u
    rw [hq1_int k, add_zero]

  have hq1_eq_iff : ∀ a b : ℝ, q1 a = q1 b ↔ ∃ k : ℤ, a - b = (k : ℝ) := by
    intro a b
    rw [← sub_eq_zero]
    change QuotientAddGroup.mk a - QuotientAddGroup.mk b = 0 ↔ _
    rw [← QuotientAddGroup.mk_sub]
    exact ⟨fun h => by obtain ⟨k, hk⟩ := (hq1_zero_iff _).mp h; exact ⟨k, hk.symm⟩,
           fun ⟨k, hk⟩ => (hq1_zero_iff _).mpr ⟨k, hk.symm⟩⟩

  have hCircleRep : ∀ y : AddCircle (1 : ℝ), ∃ r : ℝ, |r| ≤ 1 / 2 ∧ q1 r = y := by
    intro y
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
    let k : ℤ := ⌊u + 1 / 2⌋
    have hk_le : (k : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
    have hk_lt : u + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
    refine ⟨u - (k : ℝ), abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    have hEq : u - (k : ℝ) = u + ((-k : ℤ) : ℝ) := by push_cast; ring
    rw [hEq]
    exact hq1_add_int u (-k)

  have hLiftAlongHomotopy : ∀ (A : Type) [TopologicalSpace A]
      (φ : A → AddCircle (1 : ℝ)) (r_hom : ↑unitInterval × A → A) (c₀ : ℝ),
      Continuous φ → Continuous r_hom →
      (∀ a : A, φ (r_hom (0, a)) = q1 c₀) →
      (∀ a : A, r_hom (1, a) = a) →
      ∃ f : A → ℝ, Continuous f ∧ ∀ a : A, q1 (f a) = φ a := by
    intro A _ φ r_hom c₀ hφ hr h0 h1
    let H_map : C(↑unitInterval × A, AddCircle (1 : ℝ)) := ⟨fun ta => φ (r_hom ta), hφ.comp hr⟩
    let f_init : C(A, ℝ) := ContinuousMap.const A c₀
    have hH0 : ∀ a : A, H_map (0, a) = q1 (f_init a) := fun a => h0 a
    let H_til := hc1.liftHomotopy H_map f_init hH0
    refine ⟨fun a => H_til (1, a), H_til.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
    intro a
    have hlifts := congrFun (hc1.liftHomotopy_lifts H_map f_init hH0) (1, a)
    change q1 (H_til (1, a)) = φ (r_hom (1, a)) at hlifts
    rw [hlifts, h1 a]

  have hConstIntOn : ∀ {α : Type} [TopologicalSpace α] {S : Set α} {f : α → ℝ},
      IsPreconnected S → ContinuousOn f S → ∀ x₀ ∈ S, (∀ x ∈ S, q1 (f x) = 0) →
      ∃ k : ℤ, ∀ x ∈ S, f x = (k : ℝ) := by
    intro α _ S f hPre hf x₀ hx₀ hzero
    have : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.mp hPre
    obtain ⟨k, hk⟩ := (hq1_zero_iff (f x₀)).mp (hzero x₀ hx₀)
    have hEqSub : (fun z : ↥S => f z.1) = (fun _ : ↥S => (k : ℝ)) := by
      refine hc1.eq_of_comp_eq (hf.comp_continuous continuous_subtype_val Subtype.prop)
        continuous_const ?_ ⟨x₀, hx₀⟩ hk.symm
      ext z
      change q1 (f z.1) = q1 (k : ℝ)
      rw [hzero z.1 z.2, hq1_int k]
    exact ⟨k, fun x hx => congrFun hEqSub ⟨x, hx⟩⟩

  
  
  
  have hBeta_dom : fc1sSlabBeta '' fc1sSlabDom = P₁ := by
    ext p
    constructor
    · rintro ⟨⟨s, y₁, y₂⟩, ⟨⟨hs_lo, hs_hi⟩, _⟩, rfl⟩
      change 1 / 8 ≤ s at hs_lo
      change s ≤ 7 / 8 at hs_hi
      obtain ⟨r₁, hr₁, hy₁⟩ := hCircleRep y₁
      obtain ⟨r₂, hr₂, hy₂⟩ := hCircleRep y₂
      let x₀ : ℝ := if s ≤ 1 / 2 then s else s - 1
      have hx₀_le : |x₀| ≤ 1 / 2 := by
        dsimp [x₀]; split_ifs with h
        · exact abs_le.mpr ⟨by linarith, h⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hx₀_ge : 1 / 8 ≤ |x₀| := by
        dsimp [x₀]; split_ifs with h
        · exact le_trans hs_lo (le_abs_self s)
        · exact le_trans (by linarith : (1 / 8 : ℝ) ≤ -(s - 1)) (neg_le_abs (s - 1))
      have hx₀_q1 : q1 x₀ = q1 s := by
        dsimp [x₀]; split_ifs with h
        · rfl
        · have hEq : s - 1 = s + ((-1 : ℤ) : ℝ) := by push_cast; ring
          rw [hEq, hq1_add_int]
      refine ⟨BraidClosure.mkR3 x₀ r₁ r₂, ⟨?_, ?_⟩, ?_⟩
      · intro i; fin_cases i
        · simpa [hmk0] using hx₀_le
        · simpa [hmk1] using hr₁
        · simpa [hmk2] using hr₂
      · simpa [hmk0] using hx₀_ge
      · dsimp [torus3Proj, fc1sSlabBeta]
        rw [hmk0, hmk1, hmk2]
        exact Prod.ext hx₀_q1 (Prod.ext hy₁ hy₂)
    · rintro ⟨x, ⟨hx_cube, hx_ge⟩, rfl⟩
      have hx0_cube : |x 0| ≤ 1 / 2 := hx_cube 0
      rcases abs_le.mp hx0_cube with ⟨hx0_lo, hx0_hi⟩
      let s : ℝ := if 0 ≤ x 0 then x 0 else x 0 + 1
      have hs_mem : s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
        dsimp [s]; split_ifs with h
        · have hge : 1 / 8 ≤ x 0 := by rwa [abs_of_nonneg h] at hx_ge
          exact ⟨hge, by linarith⟩
        · have hneg : x 0 < 0 := lt_of_not_ge h
          have hge : 1 / 8 ≤ -x 0 := by rwa [abs_of_neg hneg] at hx_ge
          exact ⟨by linarith, by linarith⟩
      have hs_q1 : q1 s = q1 (x 0) := by
        dsimp [s]; split_ifs with h
        · rfl
        · simpa using hq1_add_int (x 0) 1
      refine ⟨(s, (q1 (x 1), q1 (x 2))), ⟨hs_mem, trivial⟩, ?_⟩
      dsimp [fc1sSlabBeta, torus3Proj]
      exact Prod.ext hs_q1 rfl

  have hBeta_plus : fc1sSlabBeta '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) = P_plus := by
    ext p
    constructor
    · rintro ⟨⟨s, y₁, y₂⟩, ⟨hs, _⟩, rfl⟩
      have hs' : s = 1 / 8 := Set.mem_singleton_iff.mp hs
      subst hs'
      obtain ⟨r₁, hr₁, hy₁⟩ := hCircleRep y₁
      obtain ⟨r₂, hr₂, hy₂⟩ := hCircleRep y₂
      refine ⟨BraidClosure.mkR3 (1 / 8) r₁ r₂, ⟨?_, rfl⟩, ?_⟩
      · intro i; fin_cases i
        · simp [hmk0]; norm_num
        · simpa [hmk1] using hr₁
        · simpa [hmk2] using hr₂
      · dsimp [torus3Proj, fc1sSlabBeta]
        rw [hmk0, hmk1, hmk2]
        exact Prod.ext rfl (Prod.ext hy₁ hy₂)
    · rintro ⟨x, ⟨hx_cube, hx0⟩, rfl⟩
      refine ⟨(1 / 8, (q1 (x 1), q1 (x 2))), ⟨rfl, trivial⟩, ?_⟩
      dsimp [fc1sSlabBeta, torus3Proj]
      rw [hx0]

  have hBeta_minus : fc1sSlabBeta '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) = P_minus := by
    have h78_eq : q1 (7 / 8 : ℝ) = q1 (-(1 / 8 : ℝ)) := by
      have hEq : (7 / 8 : ℝ) = -(1 / 8 : ℝ) + ((1 : ℤ) : ℝ) := by norm_num
      rw [hEq, hq1_add_int]
    ext p
    constructor
    · rintro ⟨⟨s, y₁, y₂⟩, ⟨hs, _⟩, rfl⟩
      have hs' : s = 7 / 8 := Set.mem_singleton_iff.mp hs
      subst hs'
      obtain ⟨r₁, hr₁, hy₁⟩ := hCircleRep y₁
      obtain ⟨r₂, hr₂, hy₂⟩ := hCircleRep y₂
      refine ⟨BraidClosure.mkR3 (-(1 / 8)) r₁ r₂, ⟨?_, rfl⟩, ?_⟩
      · intro i; fin_cases i
        · simp [hmk0]; norm_num
        · simpa [hmk1] using hr₁
        · simpa [hmk2] using hr₂
      · dsimp [torus3Proj, fc1sSlabBeta]
        rw [hmk0, hmk1, hmk2]
        exact Prod.ext h78_eq.symm (Prod.ext hy₁ hy₂)
    · rintro ⟨x, ⟨hx_cube, hx0⟩, rfl⟩
      refine ⟨(7 / 8, (q1 (x 1), q1 (x 2))), ⟨rfl, trivial⟩, ?_⟩
      dsimp [fc1sSlabBeta, torus3Proj]
      rw [hx0]
      exact Prod.ext h78_eq rfl

  let clampSlab : ℝ → ℝ := fun s => max (1 / 8) (min (7 / 8) s)
  have hCont_clamp : Continuous clampSlab :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClamp_mem : ∀ s : ℝ, clampSlab s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) :=
    fun s => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hClamp_id : ∀ {s : ℝ}, s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) → clampSlab s = s := by
    rintro s ⟨h1, h2⟩
    dsimp [clampSlab]
    rw [min_eq_right h2, max_eq_right h1]

  let g_clamp : ℝ × ℝ × ℝ → Torus3 :=
    fun su => fc1sSlabBeta (clampSlab su.1, (q1 su.2.1, q1 su.2.2))
  have hCont_gclamp : Continuous g_clamp :=
    (hCont_q1.comp (hCont_clamp.comp continuous_fst)).prodMk
      ((hCont_q1.comp (continuous_fst.comp continuous_snd)).prodMk
        (hCont_q1.comp (continuous_snd.comp continuous_snd)))
  have hMaps_gclamp : ∀ su : ℝ × ℝ × ℝ, g_clamp su ∈ P₁ := by
    intro su
    rw [← hBeta_dom]
    exact ⟨(clampSlab su.1, (q1 su.2.1, q1 su.2.2)), ⟨hClamp_mem su.1, trivial⟩, rfl⟩

  let ψ_ext : ℝ × ℝ × ℝ → Torus3 := e_slab ∘ g_clamp
  have hCont_ψext : Continuous ψ_ext := hCont_eslab.comp_continuous hCont_gclamp hMaps_gclamp

  let x_base : ℝ × ℝ × ℝ := (1 / 2, 0, 0)
  let H_lin : ↑unitInterval × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ :=
    fun tx => ((1 - (tx.1 : ℝ)) * (1 / 2) + (tx.1 : ℝ) * tx.2.1,
               ((tx.1 : ℝ) * tx.2.2.1, (tx.1 : ℝ) * tx.2.2.2))
  have hCont_t : Continuous (fun tx : ↑unitInterval × (ℝ × ℝ × ℝ) => (tx.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hCont_Hlin : Continuous H_lin :=
    (((continuous_const.sub hCont_t).mul continuous_const).add
      (hCont_t.mul (continuous_fst.comp continuous_snd))).prodMk
      ((hCont_t.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (hCont_t.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hHlin_0 : ∀ x : ℝ × ℝ × ℝ, H_lin (0, x) = x_base := by
    intro x; ext <;> simp [H_lin, x_base]
  have hHlin_1 : ∀ x : ℝ × ℝ × ℝ, H_lin (1, x) = x := by
    intro x; rcases x with ⟨s, u₁, u₂⟩; ext <;> simp [H_lin]

  obtain ⟨c₀_v, hc₀_v⟩ := QuotientAddGroup.mk_surjective (ψ_ext x_base).1
  obtain ⟨c₁_v, hc₁_v⟩ := QuotientAddGroup.mk_surjective (ψ_ext x_base).2.1
  obtain ⟨c₂_v, hc₂_v⟩ := QuotientAddGroup.mk_surjective (ψ_ext x_base).2.2

  have hHlin0_f0 : ∀ x : ℝ × ℝ × ℝ, (ψ_ext (H_lin (0, x))).1 = q1 c₀_v := by
    intro x; rw [hHlin_0]; exact hc₀_v.symm
  have hHlin0_f1 : ∀ x : ℝ × ℝ × ℝ, (ψ_ext (H_lin (0, x))).2.1 = q1 c₁_v := by
    intro x; rw [hHlin_0]; exact hc₁_v.symm
  have hHlin0_f2 : ∀ x : ℝ × ℝ × ℝ, (ψ_ext (H_lin (0, x))).2.2 = q1 c₂_v := by
    intro x; rw [hHlin_0]; exact hc₂_v.symm

  obtain ⟨f_0, hCont_f0, hf0_lift⟩ :=
    hLiftAlongHomotopy (ℝ × ℝ × ℝ) (fun x => (ψ_ext x).1) H_lin c₀_v
      (continuous_fst.comp hCont_ψext) hCont_Hlin hHlin0_f0 hHlin_1
  obtain ⟨f_1, hCont_f1, hf1_lift⟩ :=
    hLiftAlongHomotopy (ℝ × ℝ × ℝ) (fun x => (ψ_ext x).2.1) H_lin c₁_v
      (continuous_fst.comp (continuous_snd.comp hCont_ψext)) hCont_Hlin hHlin0_f1 hHlin_1
  obtain ⟨f_2, hCont_f2, hf2_lift⟩ :=
    hLiftAlongHomotopy (ℝ × ℝ × ℝ) (fun x => (ψ_ext x).2.2) H_lin c₂_v
      (continuous_snd.comp (continuous_snd.comp hCont_ψext)) hCont_Hlin hHlin0_f2 hHlin_1

  let F_tilde : ℝ × ℝ × ℝ → R3 := fun x => BraidClosure.mkR3 (f_0 x) (f_1 x) (f_2 x)
  have hCont_F : Continuous F_tilde := by
    change Continuous ((WithLp.toLp 2) ∘ fun (x : ℝ × ℝ × ℝ) (i : Fin 3) =>
      if i.val = 0 then f_0 x else if i.val = 1 then f_1 x else f_2 x)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hCont_f0
    · exact hCont_f1
    · exact hCont_f2

  have hProj_F_all : ∀ x : ℝ × ℝ × ℝ, torus3Proj (F_tilde x) = ψ_ext x := by
    intro x
    simp only [torus3Proj, F_tilde, hmk0, hmk1, hmk2]
    exact Prod.ext (hf0_lift x) (Prod.ext (hf1_lift x) (hf2_lift x))

  have hProj_F : ∀ s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), ∀ u₁ u₂ : ℝ,
      torus3Proj (F_tilde (s, u₁, u₂)) = e_slab (q1 s, q1 u₁, q1 u₂) := by
    intro s hs u₁ u₂
    rw [hProj_F_all]
    dsimp [ψ_ext, g_clamp, fc1sSlabBeta]
    rw [hClamp_id hs]

  have hψext_per1 : ∀ x : ℝ × ℝ × ℝ, ψ_ext (x.1, x.2.1 + 1, x.2.2) = ψ_ext x := by
    intro x
    dsimp [ψ_ext, g_clamp, fc1sSlabBeta]
    have h1 : q1 (x.2.1 + 1) = q1 x.2.1 := by simpa using hq1_add_int x.2.1 1
    rw [h1]

  have hψext_per2 : ∀ x : ℝ × ℝ × ℝ, ψ_ext (x.1, x.2.1, x.2.2 + 1) = ψ_ext x := by
    intro x
    dsimp [ψ_ext, g_clamp, fc1sSlabBeta]
    have h2 : q1 (x.2.2 + 1) = q1 x.2.2 := by simpa using hq1_add_int x.2.2 1
    rw [h2]

  have hShift1_coord : ∀ i : Fin 3, ∃ k : ℤ, ∀ x : ℝ × ℝ × ℝ,
      F_tilde (x.1, x.2.1 + 1, x.2.2) i - F_tilde x i = (k : ℝ) := by
    intro i
    let sh1 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, (x.2.1 + 1, x.2.2))
    have hCont_sh1 : Continuous sh1 :=
      continuous_fst.prodMk
        (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
          (continuous_snd.comp continuous_snd))
    obtain ⟨k, hk⟩ := hConstIntOn isPreconnected_univ
      (((hCont_coord i).comp (hCont_F.comp hCont_sh1)).sub ((hCont_coord i).comp hCont_F)).continuousOn
      x_base (Set.mem_univ _) (by
        intro x _
        have hEqProj := (hProj_F_all (sh1 x)).trans ((hψext_per1 x).trans (hProj_F_all x).symm)
        change QuotientAddGroup.mk (F_tilde (sh1 x) i - F_tilde x i) = 0
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]
        fin_cases i
        · exact congrArg Prod.fst hEqProj
        · exact congrArg (fun p : Torus3 => p.2.1) hEqProj
        · exact congrArg (fun p : Torus3 => p.2.2) hEqProj)
    exact ⟨k, fun x => hk x (Set.mem_univ x)⟩

  have hShift2_coord : ∀ i : Fin 3, ∃ k : ℤ, ∀ x : ℝ × ℝ × ℝ,
      F_tilde (x.1, x.2.1, x.2.2 + 1) i - F_tilde x i = (k : ℝ) := by
    intro i
    let sh2 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, (x.2.1, x.2.2 + 1))
    have hCont_sh2 : Continuous sh2 :=
      continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).add continuous_const))
    obtain ⟨k, hk⟩ := hConstIntOn isPreconnected_univ
      (((hCont_coord i).comp (hCont_F.comp hCont_sh2)).sub ((hCont_coord i).comp hCont_F)).continuousOn
      x_base (Set.mem_univ _) (by
        intro x _
        have hEqProj := (hProj_F_all (sh2 x)).trans ((hψext_per2 x).trans (hProj_F_all x).symm)
        change QuotientAddGroup.mk (F_tilde (sh2 x) i - F_tilde x i) = 0
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]
        fin_cases i
        · exact congrArg Prod.fst hEqProj
        · exact congrArg (fun p : Torus3 => p.2.1) hEqProj
        · exact congrArg (fun p : Torus3 => p.2.2) hEqProj)
    exact ⟨k, fun x => hk x (Set.mem_univ x)⟩

  obtain ⟨v1_0, hv1_0⟩ := hShift1_coord 0
  obtain ⟨b₁₁, hb₁₁⟩ := hShift1_coord 1
  obtain ⟨b₂₁, hb₂₁⟩ := hShift1_coord 2
  obtain ⟨v2_0, hv2_0⟩ := hShift2_coord 0
  obtain ⟨b₁₂, hb₁₂⟩ := hShift2_coord 1
  obtain ⟨b₂₂, hb₂₂⟩ := hShift2_coord 2

  have hv0_zero : v1_0 = 0 ∧ v2_0 = 0 := by
    have h78_mem : (7 / 8 : ℝ) ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := ⟨by norm_num, by norm_num⟩
    have hPm_sub_P1 : P_minus ⊆ P₁ := by
      rintro _ ⟨x, ⟨hx_c, hx0⟩, rfl⟩
      exact ⟨x, ⟨hx_c, by rw [hx0]; norm_num⟩, rfl⟩
    let β_pm : ℝ × ℝ → Torus3 := fun u => fc1sSlabBeta (7 / 8, (q1 u.1, q1 u.2))
    have hCont_βpm : Continuous β_pm :=
      (hCont_q1.comp continuous_const).prodMk
        ((hCont_q1.comp continuous_fst).prodMk (hCont_q1.comp continuous_snd))
    have hβpm_mem : ∀ u : ℝ × ℝ, β_pm u ∈ P_minus := by
      intro u
      rw [← hBeta_minus]
      exact ⟨(7 / 8, (q1 u.1, q1 u.2)), ⟨rfl, trivial⟩, rfl⟩
    let q_pm : ℝ × ℝ → Torus3 := e_slab ∘ β_pm
    have hCont_qpm : Continuous q_pm :=
      hCont_eslab.comp_continuous hCont_βpm (fun u => hPm_sub_P1 (hβpm_mem u))
    have hCont_hm_qpm : Continuous (fun u : ℝ × ℝ => h_minus (q_pm u)) :=
      hCont_hm.comp_continuous hCont_qpm (fun u => ⟨β_pm u, hβpm_mem u, rfl⟩)
    let in78 : ℝ × ℝ → ℝ × ℝ × ℝ := fun u => (7 / 8, u)
    have hCont_in78 : Continuous in78 := continuous_const.prodMk continuous_id
    obtain ⟨c_off, hc_off⟩ := hConstIntOn isPreconnected_univ
      (((hCont_coord 0).comp (hCont_F.comp hCont_in78)).sub hCont_hm_qpm).continuousOn
      ((0 : ℝ), (0 : ℝ)) (Set.mem_univ _) (by
        intro u _
        change QuotientAddGroup.mk (F_tilde (7 / 8, u.1, u.2) 0 - h_minus (q_pm u)) = 0
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]
        have h1 := congrArg Prod.fst (hProj_F (7 / 8) h78_mem u.1 u.2)
        have h2 := hLift_hm (q_pm u) ⟨β_pm u, hβpm_mem u, rfl⟩
        exact h1.trans h2.symm)
    have hqpm_10 : q_pm (1, 0) = q_pm (0, 0) := by
      dsimp [q_pm, β_pm, fc1sSlabBeta]
      have h1 : q1 (0 + ((1 : ℤ) : ℝ)) = q1 0 := hq1_add_int 0 1
      norm_num at h1
      rw [h1]
    have hqpm_01 : q_pm (0, 1) = q_pm (0, 0) := by
      dsimp [q_pm, β_pm, fc1sSlabBeta]
      have h1 : q1 (0 + ((1 : ℤ) : ℝ)) = q1 0 := hq1_add_int 0 1
      norm_num at h1
      rw [h1]
    have hv1_real : (v1_0 : ℝ) = 0 := by
      have hA := hv1_0 (7 / 8, 0, 0)
      have hB : F_tilde (7 / 8, 1, 0) 0 - h_minus (q_pm (1, 0)) = (c_off : ℝ) :=
        hc_off (1, 0) (Set.mem_univ _)
      have hC : F_tilde (7 / 8, 0, 0) 0 - h_minus (q_pm (0, 0)) = (c_off : ℝ) :=
        hc_off (0, 0) (Set.mem_univ _)
      dsimp at hA
      rw [hqpm_10] at hB
      linarith
    have hv2_real : (v2_0 : ℝ) = 0 := by
      have hA := hv2_0 (7 / 8, 0, 0)
      have hB : F_tilde (7 / 8, 0, 1) 0 - h_minus (q_pm (0, 1)) = (c_off : ℝ) :=
        hc_off (0, 1) (Set.mem_univ _)
      have hC : F_tilde (7 / 8, 0, 0) 0 - h_minus (q_pm (0, 0)) = (c_off : ℝ) :=
        hc_off (0, 0) (Set.mem_univ _)
      dsimp at hA
      rw [hqpm_01] at hB
      linarith
    exact ⟨Int.cast_eq_zero.mp hv1_real, Int.cast_eq_zero.mp hv2_real⟩

  have hStep1_vec : ∀ s u₁ u₂ : ℝ,
      F_tilde (s, u₁ + 1, u₂) =
        F_tilde (s, u₁, u₂) + BraidClosure.mkR3 0 (b₁₁ : ℝ) (b₂₁ : ℝ) := by
    intro s u₁ u₂
    ext i; fin_cases i
    · change F_tilde (s, u₁ + 1, u₂) 0 = F_tilde (s, u₁, u₂) 0 + (BraidClosure.mkR3 0 (b₁₁ : ℝ) (b₂₁ : ℝ)) 0
      have h := hv1_0 (s, u₁, u₂); rw [hv0_zero.1, Int.cast_zero] at h
      rw [hmk0 0 (b₁₁ : ℝ) (b₂₁ : ℝ)]; dsimp at h; linarith
    · change F_tilde (s, u₁ + 1, u₂) 1 = F_tilde (s, u₁, u₂) 1 + (BraidClosure.mkR3 0 (b₁₁ : ℝ) (b₂₁ : ℝ)) 1
      have h := hb₁₁ (s, u₁, u₂)
      rw [hmk1 0 (b₁₁ : ℝ) (b₂₁ : ℝ)]; dsimp at h; linarith
    · change F_tilde (s, u₁ + 1, u₂) 2 = F_tilde (s, u₁, u₂) 2 + (BraidClosure.mkR3 0 (b₁₁ : ℝ) (b₂₁ : ℝ)) 2
      have h := hb₂₁ (s, u₁, u₂)
      rw [hmk2 0 (b₁₁ : ℝ) (b₂₁ : ℝ)]; dsimp at h; linarith

  have hStep2_vec : ∀ s u₁ u₂ : ℝ,
      F_tilde (s, u₁, u₂ + 1) =
        F_tilde (s, u₁, u₂) + BraidClosure.mkR3 0 (b₁₂ : ℝ) (b₂₂ : ℝ) := by
    intro s u₁ u₂
    ext i; fin_cases i
    · change F_tilde (s, u₁, u₂ + 1) 0 = F_tilde (s, u₁, u₂) 0 + (BraidClosure.mkR3 0 (b₁₂ : ℝ) (b₂₂ : ℝ)) 0
      have h := hv2_0 (s, u₁, u₂); rw [hv0_zero.2, Int.cast_zero] at h
      rw [hmk0 0 (b₁₂ : ℝ) (b₂₂ : ℝ)]; dsimp at h; linarith
    · change F_tilde (s, u₁, u₂ + 1) 1 = F_tilde (s, u₁, u₂) 1 + (BraidClosure.mkR3 0 (b₁₂ : ℝ) (b₂₂ : ℝ)) 1
      have h := hb₁₂ (s, u₁, u₂)
      rw [hmk1 0 (b₁₂ : ℝ) (b₂₂ : ℝ)]; dsimp at h; linarith
    · change F_tilde (s, u₁, u₂ + 1) 2 = F_tilde (s, u₁, u₂) 2 + (BraidClosure.mkR3 0 (b₁₂ : ℝ) (b₂₂ : ℝ)) 2
      have h := hb₂₂ (s, u₁, u₂)
      rw [hmk2 0 (b₁₂ : ℝ) (b₂₂ : ℝ)]; dsimp at h; linarith

  have hPer1_F : ∀ (m₁ : ℤ) (s u₁ u₂ : ℝ),
      F_tilde (s, u₁ + (m₁ : ℝ), u₂) =
        F_tilde (s, u₁, u₂) +
          BraidClosure.mkR3 0 ((b₁₁ * m₁ : ℤ) : ℝ) ((b₂₁ * m₁ : ℤ) : ℝ) := by
    intro m₁
    refine Int.induction_on m₁ ?_ ?_ ?_
    · intro s u₁ u₂
      ext i; fin_cases i <;> simp [hmk0, hmk1, hmk2]
    · intro k ih s u₁ u₂
      have harg : u₁ + (((k : ℤ) + 1 : ℤ) : ℝ) = (u₁ + ((k : ℤ) : ℝ)) + 1 := by
        rw [Int.cast_add, Int.cast_one]; ring
      rw [harg, hStep1_vec, ih]
      ext i; fin_cases i <;> simp [PiLp.add_apply, hmk0, hmk1, hmk2] <;> ring
    · intro k ih s u₁ u₂
      have harg : (u₁ + Int.cast (-(k : ℤ) - 1)) + 1 = u₁ + Int.cast (-(k : ℤ)) := by
        rw [Int.cast_sub, Int.cast_one]; ring
      have hst := hStep1_vec s (u₁ + Int.cast (-(k : ℤ) - 1)) u₂
      rw [harg, ih] at hst
      rw [eq_sub_of_add_eq hst.symm]
      ext i; fin_cases i <;> simp [hmk0, hmk1, hmk2] <;> ring

  have hPer2_F : ∀ (m₂ : ℤ) (s u₁ u₂ : ℝ),
      F_tilde (s, u₁, u₂ + (m₂ : ℝ)) =
        F_tilde (s, u₁, u₂) +
          BraidClosure.mkR3 0 ((b₁₂ * m₂ : ℤ) : ℝ) ((b₂₂ * m₂ : ℤ) : ℝ) := by
    intro m₂
    refine Int.induction_on m₂ ?_ ?_ ?_
    · intro s u₁ u₂
      ext i; fin_cases i <;> simp [hmk0, hmk1, hmk2]
    · intro k ih s u₁ u₂
      have harg : u₂ + (((k : ℤ) + 1 : ℤ) : ℝ) = (u₂ + ((k : ℤ) : ℝ)) + 1 := by
        rw [Int.cast_add, Int.cast_one]; ring
      rw [harg, hStep2_vec, ih]
      ext i; fin_cases i <;> simp [PiLp.add_apply, hmk0, hmk1, hmk2] <;> ring
    · intro k ih s u₁ u₂
      have harg : (u₂ + Int.cast (-(k : ℤ) - 1)) + 1 = u₂ + Int.cast (-(k : ℤ)) := by
        rw [Int.cast_sub, Int.cast_one]; ring
      have hst := hStep2_vec s u₁ (u₂ + Int.cast (-(k : ℤ) - 1))
      rw [harg, ih] at hst
      rw [eq_sub_of_add_eq hst.symm]
      ext i; fin_cases i <;> simp [hmk0, hmk1, hmk2] <;> ring

  have hPer_F : ∀ s u₁ u₂ : ℝ, ∀ m₁ m₂ : ℤ,
      F_tilde (s, u₁ + (m₁ : ℝ), u₂ + (m₂ : ℝ)) =
        F_tilde (s, u₁, u₂) +
          BraidClosure.mkR3 0 ((b₁₁ * m₁ + b₁₂ * m₂ : ℤ) : ℝ) ((b₂₁ * m₁ + b₂₂ * m₂ : ℤ) : ℝ) := by
    intro s u₁ u₂ m₁ m₂
    rw [hPer1_F m₁ s u₁ (u₂ + (m₂ : ℝ)), hPer2_F m₂ s u₁ u₂]
    ext i; fin_cases i <;> simp [PiLp.add_apply, hmk0, hmk1, hmk2] <;> ring

  
  
  
  let ψ₀ : ℝ × wtTorus2 → Torus3 := fun uq => e_slab (fc1sSlabBeta uq)
  have hCont_beta : Continuous fc1sSlabBeta :=
    (hCont_q1.comp continuous_fst).prodMk continuous_snd

  have hInj_beta : Set.InjOn fc1sSlabBeta fc1sSlabDom := by
    rintro ⟨s₁, y₁⟩ ⟨⟨h1_lo, h1_hi⟩, _⟩ ⟨s₂, y₂⟩ ⟨⟨h2_lo, h2_hi⟩, _⟩ hEq
    dsimp at h1_lo h1_hi h2_lo h2_hi
    have hy : y₁ = y₂ := congrArg Prod.snd hEq
    have hq : q1 s₁ = q1 s₂ := congrArg Prod.fst hEq
    obtain ⟨k, hk⟩ := (hq1_eq_iff s₁ s₂).mp hq
    have hk_gt : ((-1 : ℤ) : ℝ) < (k : ℝ) := by norm_num; linarith
    have hk_lt : (k : ℝ) < ((1 : ℤ) : ℝ) := by norm_num; linarith
    have hk_lo : (-1 : ℤ) < k := Int.cast_lt.mp hk_gt
    have hk_hi : k < 1 := Int.cast_lt.mp hk_lt
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk
    exact Prod.ext (by linarith) hy

  have hMaps_beta : Set.MapsTo fc1sSlabBeta fc1sSlabDom P₁ := by
    intro u hu; rw [← hBeta_dom]; exact Set.mem_image_of_mem _ hu

  have hCont_ψ0 : ContinuousOn ψ₀ fc1sSlabDom :=
    hCont_eslab.comp hCont_beta.continuousOn hMaps_beta

  have hInj_ψ0 : Set.InjOn ψ₀ fc1sSlabDom :=
    hInj_eslab.comp hInj_beta hMaps_beta

  have hψ0_dom : ψ₀ '' fc1sSlabDom = e_slab '' P₁ := by
    change (e_slab ∘ fc1sSlabBeta) '' fc1sSlabDom = _
    rw [Set.image_comp, hBeta_dom]

  have hψ0_plus : ψ₀ '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) = e_slab '' P_plus := by
    change (e_slab ∘ fc1sSlabBeta) '' _ = _
    rw [Set.image_comp, hBeta_plus]

  have hψ0_minus : ψ₀ '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) = e_slab '' P_minus := by
    change (e_slab ∘ fc1sSlabBeta) '' _ = _
    rw [Set.image_comp, hBeta_minus]

  have hPlus_sub_K : ψ₀ '' ({(1 / 8 : ℝ)} ×ˢ Set.univ) ⊆ K_comp := by
    rw [hψ0_plus]
    intro q hq
    have hmem : q ∈ e_slab '' (P_minus ∪ P_plus) := Set.image_mono Set.subset_union_right hq
    rw [← hInter_K] at hmem
    exact hmem.2

  have hMinus_sub_K : ψ₀ '' ({(7 / 8 : ℝ)} ×ˢ Set.univ) ⊆ K_comp := by
    rw [hψ0_minus]
    intro q hq
    have hmem : q ∈ e_slab '' (P_minus ∪ P_plus) := Set.image_mono Set.subset_union_left hq
    rw [← hInter_K] at hmem
    exact hmem.2

  have hOpen_ψ0 : IsOpen (ψ₀ '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)) := by
    have hEqCompl : ψ₀ '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ) = K_compᶜ := by
      ext q
      constructor
      · rintro ⟨⟨s, y⟩, ⟨⟨hs_lo, hs_hi⟩, _⟩, rfl⟩ hqK
        change 1 / 8 < s at hs_lo
        change s < 7 / 8 at hs_hi
        have hs_dom : (s, y) ∈ fc1sSlabDom := ⟨⟨le_of_lt hs_lo, le_of_lt hs_hi⟩, trivial⟩
        have hq_inter : ψ₀ (s, y) ∈ (e_slab '' P₁) ∩ K_comp :=
          ⟨hψ0_dom ▸ Set.mem_image_of_mem ψ₀ hs_dom, hqK⟩
        rw [hInter_K, Set.image_union, ← hψ0_minus, ← hψ0_plus] at hq_inter
        rcases hq_inter with ⟨⟨s', y'⟩, ⟨hs', _⟩, hEq⟩ | ⟨⟨s', y'⟩, ⟨hs', _⟩, hEq⟩
        · have hs'' : s' = 7 / 8 := Set.mem_singleton_iff.mp hs'; subst hs''
          have hEq' := congrArg Prod.fst (hInj_ψ0 ⟨⟨by norm_num, by norm_num⟩, trivial⟩ hs_dom hEq)
          linarith
        · have hs'' : s' = 1 / 8 := Set.mem_singleton_iff.mp hs'; subst hs''
          have hEq' := congrArg Prod.fst (hInj_ψ0 ⟨⟨by norm_num, by norm_num⟩, trivial⟩ hs_dom hEq)
          linarith
      · intro hq_notK
        have hq_univ : q ∈ (e_slab '' P₁) ∪ K_comp := hUnion_K.symm ▸ Set.mem_univ q
        rcases hq_univ with hqP | hqK
        · rw [← hψ0_dom] at hqP
          rcases hqP with ⟨⟨s, y⟩, ⟨⟨hs_lo, hs_hi⟩, _⟩, rfl⟩
          change 1 / 8 ≤ s at hs_lo
          change s ≤ 7 / 8 at hs_hi
          have hs_ne18 : s ≠ 1 / 8 := by
            intro h; rw [h] at hq_notK
            exact hq_notK (hPlus_sub_K ⟨(1 / 8, y), ⟨rfl, trivial⟩, rfl⟩)
          have hs_ne78 : s ≠ 7 / 8 := by
            intro h; rw [h] at hq_notK
            exact hq_notK (hMinus_sub_K ⟨(7 / 8, y), ⟨rfl, trivial⟩, rfl⟩)
          exact ⟨(s, y), ⟨⟨lt_of_le_of_ne hs_lo hs_ne18.symm, lt_of_le_of_ne hs_hi hs_ne78⟩, trivial⟩, rfl⟩
        · exact False.elim (hq_notK hqK)
    rw [hEqCompl]
    exact isOpen_compl_iff.mpr hComp_K.isClosed

  have hPre_ψ0 : IsPreconnected ((Set.univ : Set Torus3) \ (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) := by
    let L_half : Set Torus3 := ψ₀ '' (Set.Ico (1 / 8 : ℝ) (1 / 2) ×ˢ Set.univ)
    let R_half : Set Torus3 := ψ₀ '' (Set.Ioc (1 / 2 : ℝ) (7 / 8) ×ˢ Set.univ)
    have hEqUnion : (Set.univ : Set Torus3) \ (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)) =
        (K_comp ∪ L_half) ∪ R_half := by
      ext q
      constructor
      · rintro ⟨_, hq_not_mid⟩
        have hq_univ : q ∈ (e_slab '' P₁) ∪ K_comp := hUnion_K.symm ▸ Set.mem_univ q
        rcases hq_univ with hqP | hqK
        · rw [← hψ0_dom] at hqP
          rcases hqP with ⟨⟨s, y⟩, ⟨⟨hs_lo, hs_hi⟩, _⟩, rfl⟩
          have hs_ne : s ≠ 1 / 2 := fun h => hq_not_mid ⟨(1 / 2, y), ⟨rfl, trivial⟩, by rw [h]⟩
          rcases lt_or_gt_of_ne hs_ne with hslt | hsgt
          · exact Or.inl (Or.inr ⟨(s, y), ⟨⟨hs_lo, hslt⟩, trivial⟩, rfl⟩)
          · exact Or.inr ⟨(s, y), ⟨⟨hsgt, hs_hi⟩, trivial⟩, rfl⟩
        · exact Or.inl (Or.inl hqK)
      · intro hq
        refine ⟨Set.mem_univ q, ?_⟩
        rintro ⟨⟨s₀, y₀⟩, ⟨hs₀, _⟩, rfl⟩
        have hs₀' : s₀ = 1 / 2 := Set.mem_singleton_iff.mp hs₀
        subst hs₀'
        have hmid_dom : ((1 / 2 : ℝ), y₀) ∈ fc1sSlabDom := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
        rcases hq with (hqK | ⟨⟨s, y⟩, ⟨⟨hs_lo, hs_lt⟩, _⟩, hEq⟩) | ⟨⟨s, y⟩, ⟨⟨hs_gt, hs_hi⟩, _⟩, hEq⟩
        · have hq_inter : ψ₀ (1 / 2, y₀) ∈ (e_slab '' P₁) ∩ K_comp :=
            ⟨hψ0_dom ▸ Set.mem_image_of_mem ψ₀ hmid_dom, hqK⟩
          rw [hInter_K, Set.image_union, ← hψ0_minus, ← hψ0_plus] at hq_inter
          rcases hq_inter with ⟨⟨s', y'⟩, ⟨hs', _⟩, hEq⟩ | ⟨⟨s', y'⟩, ⟨hs', _⟩, hEq⟩
          · have hs'' : s' = 7 / 8 := Set.mem_singleton_iff.mp hs'; subst hs''
            have hEq' := congrArg Prod.fst (hInj_ψ0 ⟨⟨by norm_num, by norm_num⟩, trivial⟩ hmid_dom hEq)
            norm_num at hEq'
          · have hs'' : s' = 1 / 8 := Set.mem_singleton_iff.mp hs'; subst hs''
            have hEq' := congrArg Prod.fst (hInj_ψ0 ⟨⟨by norm_num, by norm_num⟩, trivial⟩ hmid_dom hEq)
            norm_num at hEq'
        · change 1 / 8 ≤ s at hs_lo; change s < 1 / 2 at hs_lt
          have hEq' := congrArg Prod.fst
            (hInj_ψ0 ⟨⟨hs_lo, by linarith⟩, trivial⟩ hmid_dom hEq)
          dsimp at hEq'; linarith
        · change 1 / 2 < s at hs_gt; change s ≤ 7 / 8 at hs_hi
          have hEq' := congrArg Prod.fst
            (hInj_ψ0 ⟨⟨by linarith, hs_hi⟩, trivial⟩ hmid_dom hEq)
          dsimp at hEq'; linarith
    have hPre_L : IsPreconnected L_half :=
      (isPreconnected_Ico.prod isPreconnected_univ).image ψ₀
        (hCont_ψ0.mono fun p hp => ⟨⟨hp.1.1, le_trans (le_of_lt hp.1.2) (by norm_num)⟩, trivial⟩)
    have hPre_R : IsPreconnected R_half :=
      (isPreconnected_Ioc.prod isPreconnected_univ).image ψ₀
        (hCont_ψ0.mono fun p hp => ⟨⟨le_trans (by norm_num) (le_of_lt hp.1.1), hp.1.2⟩, trivial⟩)
    have hPre_KL : IsPreconnected (K_comp ∪ L_half) := by
      refine hPre_K.union (ψ₀ (1 / 8, 0)) ?_ ?_ hPre_L
      · exact hPlus_sub_K ⟨(1 / 8, 0), ⟨rfl, trivial⟩, rfl⟩
      · exact ⟨(1 / 8, 0), ⟨⟨by norm_num, by norm_num⟩, trivial⟩, rfl⟩
    rw [hEqUnion]
    refine hPre_KL.union (ψ₀ (7 / 8, 0)) ?_ ?_ hPre_R
    · exact Or.inl (hMinus_sub_K ⟨(7 / 8, 0), ⟨rfl, trivial⟩, rfl⟩)
    · exact ⟨(7 / 8, 0), ⟨⟨by norm_num, by norm_num⟩, trivial⟩, rfl⟩

  
  
  
  have hPinCovG : ∀ (g : ℕ) (ψ_hat : ℝ × wtTorus2 → ℝ × wtTorus2),
      0 < g →
      ContinuousOn ψ_hat fc1sSlabDom →
      Set.InjOn (fc1sCovProj 1 g ∘ ψ_hat) fc1sSlabDom →
      IsOpen ((fc1sCovProj 1 g ∘ ψ_hat) '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)) →
      IsPreconnected ((Set.univ : Set Torus3) \
        ((fc1sCovProj 1 g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) →
      g = 1 := by
    intro g ψ_hat hg hCont_hat hInj_comp hOpen_int hPre_core
    let E := ℝ × wtTorus2
    let π_g : E → Torus3 := fc1sCovProj 1 g
    have hg_int_pos : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg
    have hg_real_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg)

    have hCont_πg : Continuous π_g :=
      (hCont_q1.comp continuous_fst).prodMk
        (((continuous_nsmul 1).comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_nsmul g).comp (continuous_snd.comp continuous_snd)))

    have hOpenMap_πg : IsOpenMap π_g := by
      let ℓ_g : ℝ × ℝ × ℝ → E := fun x => (x.1, (q1 x.2.1, q1 (x.2.2 / (g : ℝ))))
      let π₃ : ℝ × ℝ × ℝ → Torus3 := Prod.map q1 (Prod.map q1 q1)
      have hCont_ℓ : Continuous ℓ_g :=
        continuous_fst.prodMk
          ((hCont_q1.comp (continuous_fst.comp continuous_snd)).prodMk
            (hCont_q1.comp ((continuous_snd.comp continuous_snd).div_const (g : ℝ))))
      have hSurj_ℓ : Function.Surjective ℓ_g := by
        rintro ⟨r, y₁, y₂⟩
        obtain ⟨u₁, rfl⟩ := QuotientAddGroup.mk_surjective y₁
        obtain ⟨u₂, rfl⟩ := QuotientAddGroup.mk_surjective y₂
        refine ⟨(r, (u₁, (g : ℝ) * u₂)), ?_⟩
        dsimp [ℓ_g]
        rw [mul_div_cancel_left₀ u₂ hg_real_ne]
      have hOpen_π3 : IsOpenMap π₃ :=
        hc1.isOpenMap.prodMap (hc1.isOpenMap.prodMap hc1.isOpenMap)
      have hComp_π : π_g ∘ ℓ_g = π₃ := by
        funext ⟨x₀, x₁, x₂⟩
        dsimp [π_g, fc1sCovProj, ℓ_g, π₃, Prod.map, q1]
        rw [one_smul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ x₂ hg_real_ne]
      intro U hU
      have hEqImg : π_g '' U = π₃ '' (ℓ_g ⁻¹' U) := by
        rw [← hComp_π, Set.image_comp, Set.image_preimage_eq U hSurj_ℓ]
      rw [hEqImg]
      exact hOpen_π3 _ (hU.preimage hCont_ℓ)

    let act : ℤ × ℤ → E → E :=
      fun km x => (x.1 + (km.1 : ℝ), (x.2.1, x.2.2 + q1 ((km.2 : ℝ) / (g : ℝ))))
    have hCont_act : ∀ km : ℤ × ℤ, Continuous (act km) := fun km =>
      (continuous_fst.add continuous_const).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).add continuous_const))
    have hAct_zero : ∀ x : E, act (0, 0) x = x := by
      rintro ⟨r, y₁, y₂⟩
      dsimp [act]
      rw [Int.cast_zero, add_zero, zero_div]
      change (r, y₁, y₂ + QuotientAddGroup.mk 0) = _
      rw [QuotientAddGroup.mk_zero, add_zero]
    have hAct_add : ∀ (a b : ℤ × ℤ) (x : E),
        act (a.1 + b.1, a.2 + b.2) x = act a (act b x) := by
      rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ ⟨r, y₁, y₂⟩
      dsimp [act]
      refine Prod.ext (by push_cast; ring) (Prod.ext rfl ?_)
      have hdiv : ((m₁ + m₂ : ℤ) : ℝ) / (g : ℝ) = (m₂ : ℝ) / (g : ℝ) + (m₁ : ℝ) / (g : ℝ) := by
        push_cast; ring
      rw [hdiv]
      change y₂ + QuotientAddGroup.mk _ = _
      rw [QuotientAddGroup.mk_add]
      change y₂ + (q1 ((m₂ : ℝ) / (g : ℝ)) + q1 ((m₁ : ℝ) / (g : ℝ))) =
        y₂ + q1 ((m₂ : ℝ) / (g : ℝ)) + q1 ((m₁ : ℝ) / (g : ℝ))
      rw [add_assoc]
    let homeoAct : ℤ × ℤ → E ≃ₜ E := fun km => {
      toFun := act km
      invFun := act (-km.1, -km.2)
      left_inv := fun x => by
        rw [← hAct_add, neg_add_cancel, neg_add_cancel, hAct_zero]
      right_inv := fun x => by
        rw [← hAct_add, add_neg_cancel, add_neg_cancel, hAct_zero]
      continuous_toFun := hCont_act km
      continuous_invFun := hCont_act (-km.1, -km.2)
    }

    have hπg_act : ∀ (km : ℤ × ℤ) (x : E), π_g (act km x) = π_g x := by
      rintro ⟨k, m⟩ ⟨r, y₁, y₂⟩
      dsimp [π_g, fc1sCovProj, act]
      ext
      · exact hq1_add_int r k
      · rfl
      · rw [nsmul_add]
        have hgm : g • q1 ((m : ℝ) / (g : ℝ)) = 0 := by
          change g • QuotientAddGroup.mk ((m : ℝ) / (g : ℝ)) = 0
          rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hg_real_ne]
          exact hq1_int m
        rw [hgm, add_zero]

    have hFiber_πg : ∀ x y : E, π_g x = π_g y →
        ∃ km : ℤ × ℤ, 0 ≤ km.2 ∧ km.2 < (g : ℤ) ∧ y = act km x := by
      rintro ⟨r₁, y₁₁, y₁₂⟩ ⟨r₂, y₂₁, y₂₂⟩ hEq
      have hr : q1 r₁ = q1 r₂ := congrArg Prod.fst hEq
      have hy1 : (1 : ℕ) • y₁₁ = (1 : ℕ) • y₂₁ := congrArg (fun p : Torus3 => p.2.1) hEq
      have hy2 : g • y₁₂ = g • y₂₂ := congrArg (fun p : Torus3 => p.2.2) hEq
      rw [one_smul, one_smul] at hy1
      obtain ⟨k, hk⟩ := (hq1_eq_iff r₂ r₁).mp hr.symm
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y₁₂
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y₂₂
      rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hy2
      obtain ⟨n, hn⟩ := (hq1_eq_iff ((g : ℝ) * b) ((g : ℝ) * a)).mp hy2.symm
      let m : ℤ := n % (g : ℤ)
      let q : ℤ := n / (g : ℤ)
      have hmod : m + (g : ℤ) * q = n := Int.emod_add_mul_ediv n (g : ℤ)
      have hm0 : 0 ≤ m := Int.emod_nonneg n (ne_of_gt hg_int_pos)
      have hmg : m < (g : ℤ) := Int.emod_lt_of_pos n hg_int_pos
      refine ⟨(k, m), hm0, hmg, ?_⟩
      dsimp [act]
      refine Prod.ext (by linarith) (Prod.ext hy1.symm ?_)
      have hb_eq : b = (a + (m : ℝ) / (g : ℝ)) + (q : ℝ) := by
        have hmod_r : (n : ℝ) = (m : ℝ) + (g : ℝ) * (q : ℝ) := by exact_mod_cast hmod.symm
        have hba : (g : ℝ) * (b - a) = (n : ℝ) := by linarith
        rw [hmod_r] at hba
        field_simp [hg_real_ne]
        linarith
      change q1 b = q1 a + q1 ((m : ℝ) / (g : ℝ))
      rw [hb_eq, hq1_add_int]
      change QuotientAddGroup.mk (a + (m : ℝ) / (g : ℝ)) = _
      rw [QuotientAddGroup.mk_add]

    have hFree_act : ∀ (km : ℤ × ℤ) (x : E),
        0 ≤ km.2 → km.2 < (g : ℤ) → act km x = x → km = (0, 0) := by
      rintro ⟨k, m⟩ ⟨r, y₁, y₂⟩ hm0 hmg hEq
      have hk_r : r + (k : ℝ) = r := congrArg Prod.fst hEq
      have hk0_r : (k : ℝ) = 0 := by linarith
      have hk0 : k = 0 := Int.cast_eq_zero.mp hk0_r
      have hm_eq : y₂ + q1 ((m : ℝ) / (g : ℝ)) = y₂ := congrArg (fun p : E => p.2.2) hEq
      have hq0 : q1 ((m : ℝ) / (g : ℝ)) = 0 := add_left_cancel (hm_eq.trans (add_zero y₂).symm)
      obtain ⟨q, hq⟩ := (hq1_zero_iff _).mp hq0
      have hmq_r : (m : ℝ) = (q : ℝ) * (g : ℝ) := by
        field_simp [hg_real_ne] at hq
        linarith
      have hmq : m = q * (g : ℤ) := by exact_mod_cast hmq_r
      have hq_zero : q = 0 := by nlinarith
      rw [hq_zero, zero_mul] at hmq
      exact Prod.ext hk0 hmq

    have hIter_act0 : ∀ (m : ℤ) (n : ℕ) (x : E),
        (((homeoAct (0, m) : E → E)^[n]) x) = act (0, (n : ℤ) * m) x := by
      intro m n
      induction n with
      | zero =>
          intro x; simp [hAct_zero]
      | succ n ih =>
          intro x
          rw [Function.iterate_succ_apply', ih x]
          change act (0, m) (act (0, (n : ℤ) * m) x) = _
          rw [← hAct_add]
          congr 1
          refine Prod.ext (by ring) (by push_cast; ring)

    have hIter_act0_g : ∀ (m : ℤ) (x : E),
        (((homeoAct (0, m) : E → E)^[g]) x) = x := by
      intro m x
      rw [hIter_act0 m g x]
      rcases x with ⟨r, y₁, y₂⟩
      dsimp [act]
      have hgm : q1 ((((g : ℤ) * m : ℤ) : ℝ) / (g : ℝ)) = 0 := by
        have h1 : (((g : ℤ) * m : ℤ) : ℝ) / (g : ℝ) = (m : ℝ) := by
          push_cast; exact mul_div_cancel_left₀ (m : ℝ) hg_real_ne
        rw [h1]
        exact hq1_int m
      rw [Int.cast_zero, add_zero, hgm, add_zero]

    
    have hComp_dom : IsCompact fc1sSlabDom := isCompact_Icc.prod isCompact_univ
    let K_hat₀ : Set E := ψ_hat '' fc1sSlabDom
    have hComp_K0 : IsCompact K_hat₀ := hComp_dom.image_of_continuousOn hCont_hat
    have hCl_K0 : IsClosed K_hat₀ := hComp_K0.isClosed
    have hInj_hat : Set.InjOn ψ_hat fc1sSlabDom :=
      fun u₁ hu₁ u₂ hu₂ hEq => hInj_comp hu₁ hu₂ (congrArg π_g hEq)

    have : CompactSpace ↥fc1sSlabDom := isCompact_iff_compactSpace.mp hComp_dom
    let e_K0 : ↥fc1sSlabDom ≃ ↥K_hat₀ :=
      Equiv.ofBijective
        (fun u => ⟨ψ_hat u.1, Set.mem_image_of_mem ψ_hat u.2⟩)
        ⟨fun u₁ u₂ h => Subtype.ext (hInj_hat u₁.2 u₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨_, u, hu, hxu⟩ => ⟨⟨u, hu⟩, Subtype.ext hxu⟩⟩
    have hCont_eK0 : Continuous ⇑e_K0 :=
      (hCont_hat.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
    have hCont_eK0_symm : Continuous ⇑e_K0.symm :=
      hCont_eK0.continuous_symm_of_equiv_compact_to_t2

    let φ_hat : E → ℝ × wtTorus2 := fun x =>
      if hx : x ∈ K_hat₀ then (e_K0.symm ⟨x, hx⟩).1 else (0, 0)
    have hCont_φhat : ContinuousOn φ_hat K_hat₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : K_hat₀.domRestrict φ_hat = fun x : ↥K_hat₀ => (e_K0.symm x).1 := by
        funext ⟨x, hx⟩; dsimp [φ_hat]; split_ifs
        rfl
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_eK0_symm
    have hLeft_φhat : ∀ u ∈ fc1sSlabDom, φ_hat (ψ_hat u) = u := by
      intro u hu
      have hx : ψ_hat u ∈ K_hat₀ := Set.mem_image_of_mem ψ_hat hu
      dsimp [φ_hat]; split_ifs with h
      · exact congrArg Subtype.val (e_K0.symm_apply_apply ⟨u, hu⟩)
      · exact False.elim (h hx)
    have hRight_φhat : ∀ x ∈ K_hat₀, φ_hat x ∈ fc1sSlabDom ∧ ψ_hat (φ_hat x) = x := by
      intro x hx
      dsimp [φ_hat]; split_ifs
      exact ⟨(e_K0.symm ⟨x, hx⟩).2, congrArg Subtype.val (e_K0.apply_symm_apply ⟨x, hx⟩)⟩

    have hK0_ne : K_hat₀.Nonempty :=
      ⟨ψ_hat (1 / 2, 0), Set.mem_image_of_mem ψ_hat ⟨⟨by norm_num, by norm_num⟩, trivial⟩⟩
    obtain ⟨x_rmax, _, hx_rmax⟩ :=
      hComp_K0.exists_isMaxOn hK0_ne (continuous_abs.comp continuous_fst).continuousOn
    have hx_rmax' : ∀ x ∈ K_hat₀, |x.1| ≤ |x_rmax.1| := isMaxOn_iff.mp hx_rmax
    let R : ℝ := |x_rmax.1| + 1
    have hR_pos : 0 < R := by dsimp [R]; linarith [abs_nonneg x_rmax.1]
    have hK0_bound : ∀ x ∈ K_hat₀, |x.1| ≤ R := by
      intro x hx; dsimp [R]; linarith [hx_rmax' x hx]

    have hDisj_K0_act : ∀ km : ℤ × ℤ, 0 ≤ km.2 → km.2 < (g : ℤ) → km ≠ (0, 0) →
        Disjoint K_hat₀ (act km '' K_hat₀) := by
      intro km hm0 hmg hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, hEq⟩
      have hπEq : (π_g ∘ ψ_hat) u₂ = (π_g ∘ ψ_hat) u₁ := by
        change π_g (ψ_hat u₂) = π_g (ψ_hat u₁)
        rw [← hEq, hπg_act]
      have hu_eq : u₂ = u₁ := hInj_comp hu₂ hu₁ hπEq
      rw [hu_eq] at hEq
      exact hne (hFree_act km (ψ_hat u₁) hm0 hmg hEq)

    let U₁ : Set E := ψ_hat '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)
    have hOpen_U1 : IsOpen U₁ := by
      let U_T : Set Torus3 := (π_g ∘ ψ_hat) '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)
      let B_R : Set E := {y : E | |y.1| < R + 1}
      let N_b : ℤ := Int.ceil (2 * R + 1)
      let F_fin : Finset (ℤ × ℤ) :=
        (Finset.Icc (-N_b) N_b ×ˢ Finset.Ico (0 : ℤ) (g : ℤ)).erase (0, 0)
      have hEqU1 : U₁ = (B_R ∩ (π_g ⁻¹' U_T)) \ (⋃ km ∈ F_fin, act km '' K_hat₀) := by
        ext y
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hu_dom : u ∈ fc1sSlabDom := ⟨⟨le_of_lt hu.1.1, le_of_lt hu.1.2⟩, trivial⟩
          have hy_K0 : ψ_hat u ∈ K_hat₀ := Set.mem_image_of_mem ψ_hat hu_dom
          refine ⟨⟨?_, Set.mem_image_of_mem (π_g ∘ ψ_hat) hu⟩, ?_⟩
          · change |(ψ_hat u).1| < R + 1
            linarith [hK0_bound (ψ_hat u) hy_K0]
          · simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
            intro km hkm hmem
            rcases Finset.mem_erase.mp hkm with ⟨hne, hprod⟩
            rcases Finset.mem_product.mp hprod with ⟨_, hIco⟩
            rcases Finset.mem_Ico.mp hIco with ⟨hm0, hmg⟩
            exact Set.disjoint_left.mp (hDisj_K0_act km hm0 hmg hne) hy_K0 hmem
        · rintro ⟨⟨hy_BR, ⟨u, hu, hπEq⟩⟩, hy_not_bad⟩
          have hu_dom : u ∈ fc1sSlabDom := ⟨⟨le_of_lt hu.1.1, le_of_lt hu.1.2⟩, trivial⟩
          have hz_K0 : ψ_hat u ∈ K_hat₀ := Set.mem_image_of_mem ψ_hat hu_dom
          obtain ⟨km, hm0, hmg, hy_eq⟩ := hFiber_πg (ψ_hat u) y hπEq
          by_cases hkm0 : km = (0, 0)
          · rw [hy_eq, hkm0, hAct_zero]
            exact Set.mem_image_of_mem ψ_hat hu
          · exfalso
            have hy_lt : |y.1| < R + 1 := hy_BR
            have hz_le : |(ψ_hat u).1| ≤ R := hK0_bound (ψ_hat u) hz_K0
            have hk_eq : (km.1 : ℝ) = y.1 - (ψ_hat u).1 := by
              have h1 := congrArg Prod.fst hy_eq; dsimp [act] at h1; linarith
            have hk_abs : |(km.1 : ℝ)| < (N_b : ℝ) := by
              have htri : |y.1 - (ψ_hat u).1| ≤ |y.1| + |(ψ_hat u).1| := abs_sub _ _
              have hceil : 2 * R + 1 ≤ (N_b : ℝ) := Int.le_ceil _
              rw [hk_eq]; linarith
            rcases abs_lt.mp hk_abs with ⟨hk_lo, hk_hi⟩
            have hk_Icc : km.1 ∈ Finset.Icc (-N_b) N_b := by
              rw [Finset.mem_Icc]
              have h1 : -N_b < km.1 := Int.cast_lt.mp (by push_cast; exact hk_lo)
              have h2 : km.1 < N_b := Int.cast_lt.mp hk_hi
              omega
            have hkm_mem : km ∈ F_fin :=
              Finset.mem_erase.mpr ⟨hkm0, Finset.mem_product.mpr ⟨hk_Icc, Finset.mem_Ico.mpr ⟨hm0, hmg⟩⟩⟩
            exact hy_not_bad (Set.mem_iUnion₂.mpr ⟨km, hkm_mem, hy_eq ▸ Set.mem_image_of_mem _ hz_K0⟩)
      rw [hEqU1]
      have hOpen_BR : IsOpen B_R := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have hCl_bad : IsClosed (⋃ km ∈ F_fin, act km '' K_hat₀) :=
        isClosed_biUnion_finset fun km _ => (hComp_K0.image (hCont_act km)).isClosed
      exact (hOpen_BR.inter (hOpen_int.preimage hCont_πg)).sdiff hCl_bad

    
    let θ : E → AddCircle (1 : ℝ) :=
      fun x => if x ∈ K_hat₀ then q1 ((4 / 3 : ℝ) * ((φ_hat x).1 - 1 / 8)) else 0
    have hCont_θ : Continuous θ := by
      rw [← continuousOn_univ]
      have hUniv : (Set.univ : Set E) = K_hat₀ ∪ U₁ᶜ := by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
        by_cases hx : x ∈ K_hat₀
        · exact Or.inl hx
        · refine Or.inr fun hxU => hx ?_
          rcases hxU with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨⟨le_of_lt hu.1.1, le_of_lt hu.1.2⟩, trivial⟩, rfl⟩
      have hCont_θ_K0 : ContinuousOn (fun x : E => q1 ((4 / 3 : ℝ) * ((φ_hat x).1 - 1 / 8))) K_hat₀ :=
        hCont_q1.comp_continuousOn
          (continuousOn_const.mul ((continuous_fst.comp_continuousOn hCont_φhat).sub continuousOn_const))
      have hCont_θ_compl : ContinuousOn (fun _ : E => (0 : AddCircle (1 : ℝ))) U₁ᶜ :=
        continuousOn_const
      rw [hUniv]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_K0 hOpen_U1.isClosed_compl
      · refine hCont_θ_K0.congr ?_
        intro x hx; dsimp [θ]; split_ifs; rfl
      · refine hCont_θ_compl.congr ?_
        intro x hx; dsimp [θ]
        split_ifs with hxK
        · obtain ⟨hu_dom, hψφ⟩ := hRight_φhat x hxK
          have hnot_Ioo : ¬ (1 / 8 < (φ_hat x).1 ∧ (φ_hat x).1 < 7 / 8) := by
            intro hIoo
            exact hx ⟨φ_hat x, ⟨hIoo, trivial⟩, hψφ⟩
          have h18_or_78 : (φ_hat x).1 = 1 / 8 ∨ (φ_hat x).1 = 7 / 8 := by
            rcases hu_dom.1 with ⟨hlo, hhi⟩
            by_cases h1 : (φ_hat x).1 = 1 / 8
            · exact Or.inl h1
            · right
              have hgt : 1 / 8 < (φ_hat x).1 := lt_of_le_of_ne hlo (Ne.symm h1)
              have hge : 7 / 8 ≤ (φ_hat x).1 := not_lt.mp (fun hlt => hnot_Ioo ⟨hgt, hlt⟩)
              linarith
          rcases h18_or_78 with h1 | h2
          · rw [h1]; norm_num; simpa using hq1_int 0
          · rw [h2]
            have h1int : (4 / 3 : ℝ) * (7 / 8 - 1 / 8) = ((1 : ℤ) : ℝ) := by norm_num
            rw [h1int]; exact hq1_int 1
        · rfl

    let H_ret : ↑unitInterval × E → E :=
      fun tx => ((1 - (tx.1 : ℝ)) * (-R - 1) + (tx.1 : ℝ) * tx.2.1, tx.2.2)
    have hCont_tE : Continuous (fun tx : ↑unitInterval × E => (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hCont_Hret : Continuous H_ret :=
      (((continuous_const.sub hCont_tE).mul continuous_const).add
        (hCont_tE.mul (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
    have hHret_0 : ∀ x : E, θ (H_ret (0, x)) = q1 0 := by
      intro x
      have hH0_eq : H_ret (0, x) = (-R - 1, x.2) := by
        refine Prod.ext ?_ rfl
        change (1 - (0 : ℝ)) * (-R - 1) + (0 : ℝ) * x.1 = -R - 1
        ring
      have hnotK : H_ret (0, x) ∉ K_hat₀ := by
        intro hmem
        have hb := hK0_bound _ hmem
        rw [hH0_eq] at hb
        dsimp at hb
        have hneg : |-R - 1| = R + 1 := by
          rw [show -R - 1 = -(R + 1) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
      dsimp [θ]
      split_ifs
      simpa using (hq1_int 0).symm
    have hHret_1 : ∀ x : E, H_ret (1, x) = x := by
      rintro ⟨r, y⟩; ext <;> simp [H_ret]

    obtain ⟨θ_til, hCont_θtil, hθtil_lift⟩ :=
      hLiftAlongHomotopy E θ H_ret 0 hCont_θ hCont_Hret hHret_0 hHret_1

    have hPre_dom : IsPreconnected fc1sSlabDom := isPreconnected_Icc.prod isPreconnected_univ
    obtain ⟨m₀, hm₀_raw⟩ := hConstIntOn hPre_dom
      ((hCont_θtil.comp_continuousOn hCont_hat).sub
        (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const)))
      ((1 / 2 : ℝ), (0 : wtTorus2)) ⟨⟨by norm_num, by norm_num⟩, trivial⟩ (by
        intro u hu
        have hxK : ψ_hat u ∈ K_hat₀ := Set.mem_image_of_mem ψ_hat hu
        change QuotientAddGroup.mk (θ_til (ψ_hat u) - (4 / 3 : ℝ) * (u.1 - 1 / 8)) = 0
        rw [QuotientAddGroup.mk_sub, sub_eq_zero]
        have hl := hθtil_lift (ψ_hat u)
        dsimp [θ] at hl
        split_ifs at hl with h
        · rw [hLeft_φhat u hu] at hl; exact hl
        · exact False.elim (h hxK))
    have hm₀ : ∀ u ∈ fc1sSlabDom, θ_til (ψ_hat u) - (4 / 3 : ℝ) * (u.1 - 1 / 8) = (m₀ : ℝ) :=
      fun u hu => hm₀_raw u hu

    let E_minus : Set E := Set.Iio (-R) ×ˢ Set.univ
    let E_plus : Set E := Set.Ioi R ×ˢ Set.univ
    obtain ⟨k_minus, hk_minus⟩ := hConstIntOn (isPreconnected_Iio.prod isPreconnected_univ)
      hCont_θtil.continuousOn (-R - 1, (0 : wtTorus2)) ⟨show -R - 1 < -R by linarith, trivial⟩ (by
        intro x hx
        have hnotK : x ∉ K_hat₀ := fun hK => by
          have hb := hK0_bound x hK
          have hlt : x.1 < -R := hx.1
          linarith [(abs_le.mp hb).1]
        have hl := hθtil_lift x; dsimp [θ] at hl
        split_ifs at hl with h
        · exact False.elim (hnotK h)
        · exact hl)
    obtain ⟨k_plus, hk_plus⟩ := hConstIntOn (isPreconnected_Ioi.prod isPreconnected_univ)
      hCont_θtil.continuousOn (R + 1, (0 : wtTorus2)) ⟨show R < R + 1 by linarith, trivial⟩ (by
        intro x hx
        have hnotK : x ∉ K_hat₀ := fun hK => by
          have hb := hK0_bound x hK
          have hgt : R < x.1 := hx.1
          linarith [(abs_le.mp hb).2]
        have hl := hθtil_lift x; dsimp [θ] at hl
        split_ifs at hl with h
        · exact False.elim (hnotK h)
        · exact hl)

    let S_hat₀ : Set E := ψ_hat '' ({(1 / 2 : ℝ)} ×ˢ Set.univ)
    let α₀ : ℝ := (m₀ : ℝ) + 1 / 2
    have hInt_ne_α0 : ∀ n : ℤ, (n : ℝ) ≠ α₀ := by
      intro n hEq
      have h2 : ((2 * n : ℤ) : ℝ) = ((2 * m₀ + 1 : ℤ) : ℝ) := by
        push_cast; dsimp [α₀] at hEq; linarith
      have h2z : 2 * n = 2 * m₀ + 1 := Int.cast_injective h2
      omega

    have hS0_iff : ∀ x : E, x ∈ S_hat₀ ↔ θ_til x = α₀ := by
      intro x
      constructor
      · rintro ⟨⟨s, y⟩, ⟨hs, _⟩, rfl⟩
        have hs' : s = 1 / 2 := Set.mem_singleton_iff.mp hs
        subst hs'
        have h := hm₀ (1 / 2, y) ⟨⟨by norm_num, by norm_num⟩, trivial⟩
        dsimp [α₀]; linarith
      · intro hEq
        by_cases hxK : x ∈ K_hat₀
        · obtain ⟨hu_dom, hψφ⟩ := hRight_φhat x hxK
          have h := hm₀ (φ_hat x) hu_dom
          rw [hψφ, hEq] at h
          have hu1 : (φ_hat x).1 = 1 / 2 := by dsimp [α₀] at h; linarith
          exact ⟨φ_hat x, ⟨hu1, trivial⟩, hψφ⟩
        · exfalso
          have hl := hθtil_lift x; dsimp [θ] at hl
          split_ifs at hl
          obtain ⟨n, hn⟩ := (hq1_zero_iff _).mp hl
          exact hInt_ne_α0 n (hn.trans hEq)

    let W_minus : Set E := {x : E | θ_til x < α₀}
    let W_plus : Set E := {x : E | α₀ < θ_til x}
    have hOpen_Wm : IsOpen W_minus := isOpen_lt hCont_θtil continuous_const
    have hOpen_Wp : IsOpen W_plus := isOpen_lt continuous_const hCont_θtil
    have hDisj_WmWp : Disjoint W_minus W_plus :=
      Set.disjoint_left.mpr fun _ h1 h2 => lt_irrefl α₀ (lt_trans h2 h1)
    have hDisj_WmS0 : Disjoint W_minus S_hat₀ :=
      Set.disjoint_left.mpr fun x h1 h2 => ne_of_lt h1 ((hS0_iff x).mp h2)
    have hDisj_WpS0 : Disjoint W_plus S_hat₀ :=
      Set.disjoint_left.mpr fun x h1 h2 => ne_of_gt h1 ((hS0_iff x).mp h2)
    have hCompl_S0 : (Set.univ : Set E) \ S_hat₀ = W_minus ∪ W_plus := by
      ext x
      change (True ∧ x ∉ S_hat₀) ↔ (θ_til x < α₀ ∨ α₀ < θ_til x)
      rw [true_and, hS0_iff]
      exact ne_iff_lt_or_gt

    have h14_Wm : ψ_hat (1 / 4, 0) ∈ W_minus := by
      change θ_til (ψ_hat (1 / 4, 0)) < α₀
      have h := hm₀ (1 / 4, 0) ⟨⟨by norm_num, by norm_num⟩, trivial⟩
      dsimp [α₀]; linarith
    have h34_Wp : ψ_hat (3 / 4, 0) ∈ W_plus := by
      change α₀ < θ_til (ψ_hat (3 / 4, 0))
      have h := hm₀ (3 / 4, 0) ⟨⟨by norm_num, by norm_num⟩, trivial⟩
      dsimp [α₀]; linarith

    have hPre_S0 : IsPreconnected S_hat₀ :=
      (isPreconnected_singleton.prod isPreconnected_univ).image ψ_hat
        (hCont_hat.mono fun _ hp => ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1]; norm_num,
          by rw [Set.mem_singleton_iff.mp hp.1]; norm_num⟩, trivial⟩)
    let s₀_pt : E := ψ_hat (1 / 2, 0)
    have hs0_mem : s₀_pt ∈ S_hat₀ := ⟨(1 / 2, 0), ⟨rfl, trivial⟩, rfl⟩

    
    have hDichotomy : ∀ (B U : Set E) (τ : E ≃ₜ E),
        IsOpen B → IsOpen U → Disjoint B U → Disjoint B S_hat₀ → Disjoint U S_hat₀ →
        (Set.univ : Set E) \ S_hat₀ = B ∪ U →
        Disjoint S_hat₀ (τ '' S_hat₀) →
        (∃ x_far : E, x_far ∈ U ∧ x_far ∈ τ '' U) →
        Disjoint (B ∪ S_hat₀) (τ '' (B ∪ S_hat₀)) ∨
          (B ∪ S_hat₀ ⊆ τ '' B) ∨ (τ '' (B ∪ S_hat₀) ⊆ B) := by
      intro B U τ hOB hOU hDBU hDBS hDUS hPart hDisjS ⟨x_far, hxfU, hxfτU⟩
      have hA_compl : B ∪ S_hat₀ = Uᶜ := by
        ext x; constructor
        · rintro (hxB | hxS) hxU
          · exact Set.disjoint_left.mp hDBU hxB hxU
          · exact Set.disjoint_left.mp hDUS hxU hxS
        · intro hx_notU
          by_cases hxS : x ∈ S_hat₀
          · exact Or.inr hxS
          · have hxBU : x ∈ B ∪ U := hPart ▸ ⟨Set.mem_univ x, hxS⟩
            rcases hxBU with hxB | hxU
            · exact Or.inl hxB
            · exact False.elim (hx_notU hxU)
      have hB_compl : U ∪ S_hat₀ = Bᶜ := by
        ext x; constructor
        · rintro (hxU | hxS) hxB
          · exact Set.disjoint_left.mp hDBU hxB hxU
          · exact Set.disjoint_left.mp hDBS hxB hxS
        · intro hx_notB
          by_cases hxS : x ∈ S_hat₀
          · exact Or.inr hxS
          · have hxBU : x ∈ B ∪ U := hPart ▸ ⟨Set.mem_univ x, hxS⟩
            rcases hxBU with hxB | hxU
            · exact False.elim (hx_notB hxB)
            · exact Or.inl hxU
      have hCl_A : IsClosed (B ∪ S_hat₀) := by rw [hA_compl]; exact hOU.isClosed_compl
      have hτS_sub : τ '' S_hat₀ ⊆ B ∪ U := by
        rw [← hPart]
        intro z hz
        exact ⟨Set.mem_univ z, fun hzS => Set.disjoint_left.mp hDisjS hzS hz⟩
      have hS_sub_τ : S_hat₀ ⊆ (τ '' B) ∪ (τ '' U) := by
        rw [← Set.image_union, ← hPart]
        intro z hzS
        refine ⟨τ.symm z, ⟨Set.mem_univ _, ?_⟩, τ.apply_symm_apply z⟩
        intro hsymm
        exact Set.disjoint_left.mp hDisjS hzS ⟨τ.symm z, hsymm, τ.apply_symm_apply z⟩
      have hCase1 : τ '' S_hat₀ ⊆ B ∨ τ '' S_hat₀ ⊆ U :=
        (hPre_S0.image τ τ.continuous.continuousOn).subset_or_subset hOB hOU hDBU hτS_sub
      have hCase2 : S_hat₀ ⊆ τ '' B ∨ S_hat₀ ⊆ τ '' U :=
        hPre_S0.subset_or_subset (τ.isOpenMap B hOB) (τ.isOpenMap U hOU)
          (Set.disjoint_image_of_injective τ.injective hDBU) hS_sub_τ
      rcases hCase1 with hτSB | hτSU <;> rcases hCase2 with hSτB | hSτU
      · exfalso
        let C : Set E := U ∩ (τ '' U)
        have hOpen_C : IsOpen C := hOU.inter (τ.isOpenMap U hOU)
        have hEq_C : C = Bᶜ ∩ (τ '' B)ᶜ := by
          have hτB_compl : (τ '' B)ᶜ = (τ '' U) ∪ (τ '' S_hat₀) := by
            ext z; constructor
            · intro hz
              have h1 : τ.symm z ∈ Bᶜ := fun hb => hz ⟨τ.symm z, hb, τ.apply_symm_apply z⟩
              rw [← hB_compl] at h1
              rcases h1 with hu | hs
              · exact Or.inl ⟨τ.symm z, hu, τ.apply_symm_apply z⟩
              · exact Or.inr ⟨τ.symm z, hs, τ.apply_symm_apply z⟩
            · rintro (⟨y, hyU, rfl⟩ | ⟨y, hyS, rfl⟩) ⟨w, hwB, hwEq⟩
              · exact Set.disjoint_left.mp hDBU hwB (τ.injective hwEq ▸ hyU)
              · exact Set.disjoint_left.mp hDBS hwB (τ.injective hwEq ▸ hyS)
          rw [← hB_compl, hτB_compl]
          ext z; constructor
          · rintro ⟨hzU, hzτU⟩; exact ⟨Or.inl hzU, Or.inl hzτU⟩
          · rintro ⟨hz1, hz2⟩
            have hzU : z ∈ U := by
              rcases hz1 with hu | hs
              · exact hu
              · exfalso
                have hzτB : z ∈ τ '' B := hSτB hs
                rw [← hτB_compl] at hz2
                exact hz2 hzτB
            have hzτU : z ∈ τ '' U := by
              rcases hz2 with hτu | hτs
              · exact hτu
              · exfalso
                have hzB : z ∈ B := hτSB hτs
                exact Set.disjoint_left.mp hDBU hzB hzU
            exact ⟨hzU, hzτU⟩
        have hCl_C : IsClosed C := by
          rw [hEq_C]
          exact hOB.isClosed_compl.inter (τ.isOpenMap B hOB).isClosed_compl
        rcases isClopen_iff.mp ⟨hCl_C, hOpen_C⟩ with hEmpty | hUniv
        · exact (hEmpty ▸ ⟨hxfU, hxfτU⟩ : x_far ∈ (∅ : Set E))
        · have hs0_C : s₀_pt ∈ C := hUniv ▸ Set.mem_univ s₀_pt
          exact Set.disjoint_left.mp hDUS hs0_C.1 hs0_mem
      · right; right
        let D' : Set E := (τ '' (B ∪ S_hat₀)) ∩ Bᶜ
        have hCl_D' : IsClosed D' :=
          (τ.isClosedMap _ hCl_A).inter hOB.isClosed_compl
        have hEq_D' : D' = (τ '' B) ∩ U := by
          ext z; constructor
          · rintro ⟨⟨w, hwA, rfl⟩, hz_notB⟩
            have hwB : w ∈ B := by
              rcases hwA with hb | hs
              · exact hb
              · exact False.elim (hz_notB (hτSB ⟨w, hs, rfl⟩))
            rw [← hB_compl] at hz_notB
            have hzU : τ w ∈ U := by
              rcases hz_notB with hu | hs
              · exact hu
              · exfalso
                rcases hSτU hs with ⟨y, hyU, hyEq⟩
                exact Set.disjoint_left.mp hDBU hwB (τ.injective hyEq ▸ hyU)
            exact ⟨⟨w, hwB, rfl⟩, hzU⟩
          · rintro ⟨⟨w, hwB, rfl⟩, hzU⟩
            refine ⟨⟨w, Or.inl hwB, rfl⟩, ?_⟩
            rw [← hB_compl]; exact Or.inl hzU
        have hOpen_D' : IsOpen D' := by
          rw [hEq_D']; exact (τ.isOpenMap B hOB).inter hOU
        rcases isClopen_iff.mp ⟨hCl_D', hOpen_D'⟩ with hEmpty | hUniv
        · intro z hz
          by_contra hz_notB
          exact (hEmpty ▸ ⟨hz, hz_notB⟩ : z ∈ (∅ : Set E))
        · exfalso
          have hxf_D' : x_far ∈ D' := hUniv ▸ Set.mem_univ x_far
          rcases hxf_D'.1 with ⟨w, hwA, hwEq⟩
          rcases hxfτU with ⟨w', hw'U, hw'Eq⟩
          have hw_eq : w = w' := τ.injective (hwEq.trans hw'Eq.symm)
          rw [hw_eq, hA_compl] at hwA
          exact hwA hw'U
      · right; left
        let D : Set E := (B ∪ S_hat₀) ∩ (τ '' B)ᶜ
        have hCl_D : IsClosed D := hCl_A.inter (τ.isOpenMap B hOB).isClosed_compl
        have hEq_D : D = B ∩ (τ '' U) := by
          ext z; constructor
          · rintro ⟨hzA, hz_notτB⟩
            have hzB : z ∈ B := by
              rcases hzA with hb | hs
              · exact hb
              · exact False.elim (hz_notτB (hSτB hs))
            have hsymm_notB : τ.symm z ∈ Bᶜ :=
              fun hb => hz_notτB ⟨τ.symm z, hb, τ.apply_symm_apply z⟩
            rw [← hB_compl] at hsymm_notB
            rcases hsymm_notB with hu | hs
            · exact ⟨hzB, ⟨τ.symm z, hu, τ.apply_symm_apply z⟩⟩
            · exfalso
              have hzU : z ∈ U := hτSU ⟨τ.symm z, hs, τ.apply_symm_apply z⟩
              exact Set.disjoint_left.mp hDBU hzB hzU
          · rintro ⟨hzB, ⟨w, hwU, rfl⟩⟩
            refine ⟨Or.inl hzB, ?_⟩
            rintro ⟨w', hw'B, hwEq⟩
            exact Set.disjoint_left.mp hDBU hw'B (τ.injective hwEq ▸ hwU)
        have hOpen_D : IsOpen D := by
          rw [hEq_D]; exact hOB.inter (τ.isOpenMap U hOU)
        rcases isClopen_iff.mp ⟨hCl_D, hOpen_D⟩ with hEmpty | hUniv
        · intro z hz
          by_contra hz_notτB
          exact (hEmpty ▸ ⟨hz, hz_notτB⟩ : z ∈ (∅ : Set E))
        · exfalso
          have hxf_D : x_far ∈ D := hUniv ▸ Set.mem_univ x_far
          have hxf_A := hxf_D.1
          rw [hA_compl] at hxf_A
          exact hxf_A hxfU
      · left
        let K : Set E := (B ∪ S_hat₀) ∩ (τ '' (B ∪ S_hat₀))
        have hCl_K : IsClosed K := hCl_A.inter (τ.isClosedMap _ hCl_A)
        have hEq_K : K = B ∩ (τ '' B) := by
          ext z; constructor
          · rintro ⟨hzA, ⟨w, hwA, rfl⟩⟩
            have hzB : τ w ∈ B := by
              rcases hzA with hb | hs
              · exact hb
              · exfalso
                rcases hSτU hs with ⟨y, hyU, hyEq⟩
                have hwU : w ∈ U := τ.injective hyEq ▸ hyU
                rw [hA_compl] at hwA; exact hwA hwU
            have hwB : w ∈ B := by
              rcases hwA with hb | hs
              · exact hb
              · exfalso
                have hzU : τ w ∈ U := hτSU ⟨w, hs, rfl⟩
                exact Set.disjoint_left.mp hDBU hzB hzU
            exact ⟨hzB, ⟨w, hwB, rfl⟩⟩
          · rintro ⟨hzB, ⟨w, hwB, rfl⟩⟩
            exact ⟨Or.inl hzB, ⟨w, Or.inl hwB, rfl⟩⟩
        have hOpen_K : IsOpen K := by
          rw [hEq_K]; exact hOB.inter (τ.isOpenMap B hOB)
        rcases isClopen_iff.mp ⟨hCl_K, hOpen_K⟩ with hEmpty | hUniv
        · exact Set.disjoint_iff_inter_eq_empty.mpr hEmpty
        · exfalso
          have hxf_K : x_far ∈ K := hUniv ▸ Set.mem_univ x_far
          have hxf_A := hxf_K.1
          rw [hA_compl] at hxf_A
          exact hxf_A hxfU

    have hKillFiniteShrink : ∀ (B : Set E) (m : ℤ),
        Disjoint B S_hat₀ →
        (((B ∪ S_hat₀) ⊆ (homeoAct (0, m) : E → E) '' B) ∨
         ((homeoAct (0, m) : E → E) '' (B ∪ S_hat₀) ⊆ B)) → False := by
      intro B m hDBS hOr
      let f : E → E := homeoAct (0, m)
      have hfg : ∀ x : E, (f^[g]) x = x := hIter_act0_g m
      have hg_pred : (g - 1) + 1 = g := Nat.sub_add_cancel hg
      rcases hOr with hIn | hOut
      · have hIter : ∀ n : ℕ, B ∪ S_hat₀ ⊆ (f^[n + 1]) '' B := by
          intro n
          induction n with
          | zero => simpa using hIn
          | succ n ih =>
              intro x hx
              have hx1 : x ∈ f '' B := hIn hx
              have hx2 : x ∈ f '' (B ∪ S_hat₀) := Set.image_mono Set.subset_union_left hx1
              have hx3 : x ∈ f '' ((f^[n + 1]) '' B) := Set.image_mono ih hx2
              rw [← Set.image_comp, ← Function.iterate_succ'] at hx3
              exact hx3
        have hSubB : B ∪ S_hat₀ ⊆ B := by
          intro x hx
          have hx_g := hIter (g - 1) hx
          rw [hg_pred] at hx_g
          rcases hx_g with ⟨w, hwB, hwEq⟩
          rw [hfg w] at hwEq
          exact hwEq ▸ hwB
        exact Set.disjoint_left.mp hDBS (hSubB (Or.inr hs0_mem)) hs0_mem
      · have hIter : ∀ n : ℕ, (f^[n + 1]) '' (B ∪ S_hat₀) ⊆ B := by
          intro n
          induction n with
          | zero => simpa using hOut
          | succ n ih =>
              intro x hx
              rw [Function.iterate_succ, Set.image_comp] at hx
              exact ih (Set.image_mono (hOut.trans Set.subset_union_left) hx)
        have hSubB : B ∪ S_hat₀ ⊆ B := by
          intro x hx
          have hmem : (f^[g]) x ∈ (f^[g]) '' (B ∪ S_hat₀) := Set.mem_image_of_mem _ hx
          rw [← hg_pred] at hmem
          have hb := hIter (g - 1) hmem
          rwa [hg_pred, hfg x] at hb
        exact Set.disjoint_left.mp hDBS (hSubB (Or.inr hs0_mem)) hs0_mem

    
    have hNotSameSide : ∀ (B U : Set E),
        IsOpen B → IsOpen U → Disjoint B U → Disjoint B S_hat₀ → Disjoint U S_hat₀ →
        (Set.univ : Set E) \ S_hat₀ = B ∪ U →
        (∃ s_B : ℝ, (s_B = 1 / 4 ∨ s_B = 3 / 4) ∧ ψ_hat (s_B, 0) ∈ B) →
        E_minus ⊆ U → E_plus ⊆ U → False := by
      intro B U hOB hOU hDBU hDBS hDUS hPart ⟨s_B, hs_B, hy_inB⟩ hEmU hEpU
      let A₁ : Set E := B ∪ S_hat₀
      have hA1_compl : A₁ = Uᶜ := by
        ext x; constructor
        · rintro (hxB | hxS) hxU
          · exact Set.disjoint_left.mp hDBU hxB hxU
          · exact Set.disjoint_left.mp hDUS hxU hxS
        · intro hnotU
          by_cases hxS : x ∈ S_hat₀
          · exact Or.inr hxS
          · rcases (hPart ▸ ⟨Set.mem_univ x, hxS⟩ : x ∈ B ∪ U) with hxB | hxU
            · exact Or.inl hxB
            · exact False.elim (hnotU hxU)
      have hCl_A1 : IsClosed A₁ := by rw [hA1_compl]; exact hOU.isClosed_compl
      have hSub_A1 : A₁ ⊆ Set.Icc (-R) R ×ˢ Set.univ := by
        intro x hx
        rw [hA1_compl] at hx
        refine ⟨⟨?_, ?_⟩, trivial⟩
        · by_contra hlt; exact hx (hEmU ⟨lt_of_not_ge hlt, trivial⟩)
        · by_contra hgt; exact hx (hEpU ⟨lt_of_not_ge hgt, trivial⟩)
      have hComp_A1 : IsCompact A₁ :=
        (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hCl_A1 hSub_A1
      have hA1_ne : A₁.Nonempty := ⟨s₀_pt, Or.inr hs0_mem⟩
      obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
        hComp_A1.exists_isMinOn hA1_ne continuous_fst.continuousOn
      obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
        hComp_A1.exists_isMaxOn hA1_ne continuous_fst.continuousOn
      have hx_min' : ∀ x ∈ A₁, x_min.1 ≤ x.1 := isMinOn_iff.mp hx_min
      have hx_max' : ∀ x ∈ A₁, x.1 ≤ x_max.1 := isMaxOn_iff.mp hx_max

      have hDisj_A1_act : ∀ km : ℤ × ℤ, 0 ≤ km.2 → km.2 < (g : ℤ) → km ≠ (0, 0) →
          Disjoint A₁ (act km '' A₁) := by
        intro km hm0 hmg hne
        let τ := homeoAct km
        have hDisj_S0_τ : Disjoint S_hat₀ (τ '' S_hat₀) := by
          refine (hDisj_K0_act km hm0 hmg hne).mono ?_ ?_
          · exact Set.image_mono fun _ hp =>
              ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1]; norm_num,
                by rw [Set.mem_singleton_iff.mp hp.1]; norm_num⟩, trivial⟩
          · exact Set.image_mono (Set.image_mono fun _ hp =>
              ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1]; norm_num,
                by rw [Set.mem_singleton_iff.mp hp.1]; norm_num⟩, trivial⟩)
        let x_far : E := (R + |(km.1 : ℝ)| + 1, 0)
        have hxf_U : x_far ∈ U :=
          hEpU ⟨show R < R + |(km.1 : ℝ)| + 1 by linarith [abs_nonneg (km.1 : ℝ)], trivial⟩
        have hxf_τU : x_far ∈ τ '' U := by
          refine ⟨τ.symm x_far, hEpU ⟨?_, trivial⟩, τ.apply_symm_apply x_far⟩
          change R < x_far.1 + ((-km.1 : ℤ) : ℝ)
          dsimp [x_far]
          push_cast
          linarith [le_abs_self (km.1 : ℝ)]
        rcases hDichotomy B U τ hOB hOU hDBU hDBS hDUS hPart hDisj_S0_τ ⟨x_far, hxf_U, hxf_τU⟩ with
          hDisj | hIn | hOut
        · exact hDisj
        · exfalso
          have hSubA : A₁ ⊆ τ '' A₁ := hIn.trans (Set.image_mono Set.subset_union_left)
          rcases hSubA hx_min_mem with ⟨z₁, hz₁, hz₁_eq⟩
          rcases hSubA hx_max_mem with ⟨z₂, hz₂, hz₂_eq⟩
          have h1 : x_min.1 = z₁.1 + (km.1 : ℝ) := (congrArg Prod.fst hz₁_eq).symm
          have h2 : x_max.1 = z₂.1 + (km.1 : ℝ) := (congrArg Prod.fst hz₂_eq).symm
          have hk0_r : (km.1 : ℝ) = 0 := by
            linarith [hx_min' z₁ hz₁, hx_max' z₂ hz₂]
          have hk0 : km.1 = 0 := Int.cast_eq_zero.mp hk0_r
          have hkm_eq : km = (0, km.2) := Prod.ext hk0 rfl
          dsimp [τ] at hIn
          rw [hkm_eq] at hIn
          exact hKillFiniteShrink B km.2 hDBS (Or.inl hIn)
        · exfalso
          have hSubA : τ '' A₁ ⊆ A₁ := hOut.trans Set.subset_union_left
          have hmin_in : τ x_min ∈ A₁ := hSubA (Set.mem_image_of_mem _ hx_min_mem)
          have hmax_in : τ x_max ∈ A₁ := hSubA (Set.mem_image_of_mem _ hx_max_mem)
          have h1 : (τ x_min).1 = x_min.1 + (km.1 : ℝ) := rfl
          have h2 : (τ x_max).1 = x_max.1 + (km.1 : ℝ) := rfl
          have hk0_r : (km.1 : ℝ) = 0 := by
            linarith [hx_min' (τ x_min) hmin_in, hx_max' (τ x_max) hmax_in]
          have hk0 : km.1 = 0 := Int.cast_eq_zero.mp hk0_r
          have hkm_eq : km = (0, km.2) := Prod.ext hk0 rfl
          dsimp [τ] at hOut
          rw [hkm_eq] at hOut
          exact hKillFiniteShrink B km.2 hDBS (Or.inr hOut)

      have hEx_out : ∃ p_out : Torus3, p_out ∉ π_g '' A₁ := by
        by_contra hAll
        have hAll' : ∀ p_out : Torus3, p_out ∈ π_g '' A₁ :=
          fun p => Classical.not_not.mp (fun hp => hAll ⟨p, hp⟩)
        let A₂ : Set E :=
          {y : E | ∃ km : ℤ × ℤ, 0 ≤ km.2 ∧ km.2 < (g : ℤ) ∧ km ≠ (0, 0) ∧ y ∈ act km '' A₁}
        have hDisj_A12 : Disjoint A₁ A₂ := by
          refine Set.disjoint_left.mpr ?_
          rintro x hx1 ⟨km, hm0, hmg, hne, hx2⟩
          exact Set.disjoint_left.mp (hDisj_A1_act km hm0 hmg hne) hx1 hx2
        have hUnion_A12 : A₁ ∪ A₂ = Set.univ := by
          ext y; simp only [Set.mem_union, Set.mem_univ, iff_true]
          rcases hAll' (π_g y) with ⟨z, hzA1, hπEq⟩
          obtain ⟨km, hm0, hmg, hy_eq⟩ := hFiber_πg z y hπEq
          by_cases hkm0 : km = (0, 0)
          · rw [hy_eq, hkm0, hAct_zero]; exact Or.inl hzA1
          · exact Or.inr ⟨km, hm0, hmg, hkm0, hy_eq ▸ Set.mem_image_of_mem _ hzA1⟩
        have hA2_compl : A₂ᶜ = A₁ := by
          ext x; constructor
          · intro hx_not2
            rcases (hUnion_A12.symm ▸ Set.mem_univ x : x ∈ A₁ ∪ A₂) with hx1 | hx2
            · exact hx1
            · exact False.elim (hx_not2 hx2)
          · intro hx1 hx2
            exact Set.disjoint_left.mp hDisj_A12 hx1 hx2
        have hOpen_A1 : IsOpen A₁ := by
          rw [← hA2_compl, isOpen_iff_forall_mem_open]
          intro x hx_not2
          let V_x : Set E := {y : E | |y.1 - x.1| < 1}
          let M_x : ℤ := Int.ceil (|x.1| + R + 1)
          let S_x : Finset (ℤ × ℤ) :=
            (Finset.Icc (-M_x) M_x ×ˢ Finset.Ico (0 : ℤ) (g : ℤ)).erase (0, 0)
          let F_x : Set E := ⋃ km ∈ S_x, act km '' A₁
          have hOpen_Vx : IsOpen V_x :=
            isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
          have hCl_Fx : IsClosed F_x :=
            isClosed_biUnion_finset fun km _ => (hComp_A1.image (hCont_act km)).isClosed
          refine ⟨V_x \ F_x, ?_, hOpen_Vx.sdiff hCl_Fx, ⟨by simp [V_x], ?_⟩⟩
          · intro y ⟨hyV, hy_notF⟩ ⟨km, hm0, hmg, hne, z, hzA1, hy_eq⟩
            have hy_diff : |y.1 - x.1| < 1 := hyV
            have hz_le : |z.1| ≤ R := abs_le.mpr (hSub_A1 hzA1).1
            have hk_eq : (km.1 : ℝ) = y.1 - z.1 := by
              have h1 := congrArg Prod.fst hy_eq; dsimp [act] at h1; linarith
            have hk_abs : |(km.1 : ℝ)| < (M_x : ℝ) := by
              have htri1 : |y.1 - z.1| ≤ |y.1 - x.1| + |x.1 - z.1| := abs_sub_le _ _ _
              have htri2 : |x.1 - z.1| ≤ |x.1| + |z.1| := abs_sub _ _
              have hceil : |x.1| + R + 1 ≤ (M_x : ℝ) := Int.le_ceil _
              rw [hk_eq]; linarith
            rcases abs_lt.mp hk_abs with ⟨hk_lo, hk_hi⟩
            have hk_Icc : km.1 ∈ Finset.Icc (-M_x) M_x := by
              rw [Finset.mem_Icc]
              have h1 : -M_x < km.1 := Int.cast_lt.mp (by push_cast; exact hk_lo)
              have h2 : km.1 < M_x := Int.cast_lt.mp hk_hi
              omega
            have hkm_S : km ∈ S_x :=
              Finset.mem_erase.mpr ⟨hne, Finset.mem_product.mpr ⟨hk_Icc, Finset.mem_Ico.mpr ⟨hm0, hmg⟩⟩⟩
            exact hy_notF (Set.mem_iUnion₂.mpr ⟨km, hkm_S, z, hzA1, hy_eq⟩)
          · intro hxF
            rcases Set.mem_iUnion₂.mp hxF with ⟨km, hkmS, hx_act⟩
            rcases Finset.mem_erase.mp hkmS with ⟨hne, hprod⟩
            rcases Finset.mem_product.mp hprod with ⟨_, hIco⟩
            rcases Finset.mem_Ico.mp hIco with ⟨hm0, hmg⟩
            exact hx_not2 ⟨km, hm0, hmg, hne, hx_act⟩
        rcases isClopen_iff.mp ⟨hCl_A1, hOpen_A1⟩ with hEmpty | hUniv
        · exact (hEmpty ▸ Or.inr hs0_mem : s₀_pt ∈ (∅ : Set E))
        · have hx_out_U : (R + 1, (0 : wtTorus2)) ∈ U :=
            hEpU ⟨show R < R + 1 by linarith, trivial⟩
          have hx_in_A1 : (R + 1, (0 : wtTorus2)) ∈ A₁ := hUniv ▸ Set.mem_univ _
          rw [hA1_compl] at hx_in_A1
          exact hx_in_A1 hx_out_U

      obtain ⟨p_out, hp_out⟩ := hEx_out
      let T' : Set Torus3 := (Set.univ : Set Torus3) \ (π_g '' S_hat₀)
      have hPre_T' : IsPreconnected T' := by
        have hEqImg : (π_g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ) = π_g '' S_hat₀ :=
          Set.image_comp π_g ψ_hat _
        dsimp [T']
        rwa [← hEqImg]
      let O₁ : Set Torus3 := π_g '' B
      let O₂ : Set Torus3 := (π_g '' A₁)ᶜ
      have hOpen_O1 : IsOpen O₁ := hOpenMap_πg B hOB
      have hOpen_O2 : IsOpen O₂ := (hComp_A1.image hCont_πg).isClosed.isOpen_compl
      have hDisj_O12 : Disjoint O₁ O₂ :=
        Set.disjoint_left.mpr fun _ hp1 hp2 => hp2 (Set.image_mono Set.subset_union_left hp1)
      have hSub_T' : T' ⊆ O₁ ∪ O₂ := by
        rintro p ⟨_, hp_notS⟩
        by_cases hpA : p ∈ π_g '' A₁
        · rw [Set.image_union] at hpA
          rcases hpA with hpB | hpS
          · exact Or.inl hpB
          · exact False.elim (hp_notS hpS)
        · exact Or.inr hpA
      have hp_in_T' : π_g (ψ_hat (s_B, 0)) ∈ T' := by
        refine ⟨Set.mem_univ _, ?_⟩
        rintro ⟨_, ⟨⟨s', y'⟩, ⟨hs', _⟩, rfl⟩, hEq⟩
        have hs'' : s' = 1 / 2 := Set.mem_singleton_iff.mp hs'
        subst hs''
        have hsB_dom : (s_B, (0 : wtTorus2)) ∈ fc1sSlabDom := by
          rcases hs_B with rfl | rfl <;> exact ⟨⟨by norm_num, by norm_num⟩, trivial⟩
        have hEq' := congrArg Prod.fst
          (hInj_comp ⟨⟨by norm_num, by norm_num⟩, trivial⟩ hsB_dom hEq)
        rcases hs_B with rfl | rfl <;> norm_num at hEq'
      have hp_out_T' : p_out ∈ T' :=
        ⟨Set.mem_univ _, fun hpS => hp_out (Set.image_mono Set.subset_union_right hpS)⟩
      rcases hPre_T'.subset_or_subset hOpen_O1 hOpen_O2 hDisj_O12 hSub_T' with hSub1 | hSub2
      · exact Set.disjoint_left.mp hDisj_O12 (hSub1 hp_out_T') hp_out
      · exact Set.disjoint_left.mp hDisj_O12 (Set.mem_image_of_mem π_g hy_inB) (hSub2 hp_in_T')

    have hEm_side : E_minus ⊆ W_minus ∨ E_minus ⊆ W_plus := by
      rcases lt_or_gt_of_ne (hInt_ne_α0 k_minus) with hlt | hgt
      · left; intro x hx; change θ_til x < α₀; rw [hk_minus x hx]; exact hlt
      · right; intro x hx; change α₀ < θ_til x; rw [hk_minus x hx]; exact hgt

    have hEp_side : E_plus ⊆ W_minus ∨ E_plus ⊆ W_plus := by
      rcases lt_or_gt_of_ne (hInt_ne_α0 k_plus) with hlt | hgt
      · left; intro x hx; change θ_til x < α₀; rw [hk_plus x hx]; exact hlt
      · right; intro x hx; change α₀ < θ_til x; rw [hk_plus x hx]; exact hgt

    have hOppEnds : ∃ U_m U_p : Set E,
        IsOpen U_m ∧ IsOpen U_p ∧ Disjoint U_m U_p ∧
        Disjoint U_m S_hat₀ ∧ Disjoint U_p S_hat₀ ∧
        (Set.univ : Set E) \ S_hat₀ = U_m ∪ U_p ∧
        E_minus ⊆ U_m ∧ E_plus ⊆ U_p := by
      rcases hEm_side with hEm_m | hEm_p <;> rcases hEp_side with hEp_m | hEp_p
      · exfalso
        exact hNotSameSide W_plus W_minus hOpen_Wp hOpen_Wm hDisj_WmWp.symm
          hDisj_WpS0 hDisj_WmS0 (by rw [hCompl_S0, Set.union_comm])
          ⟨3 / 4, Or.inr rfl, h34_Wp⟩ hEm_m hEp_m
      · exact ⟨W_minus, W_plus, hOpen_Wm, hOpen_Wp, hDisj_WmWp,
          hDisj_WmS0, hDisj_WpS0, hCompl_S0, hEm_m, hEp_p⟩
      · exact ⟨W_plus, W_minus, hOpen_Wp, hOpen_Wm, hDisj_WmWp.symm,
          hDisj_WpS0, hDisj_WmS0, by rw [hCompl_S0, Set.union_comm], hEm_p, hEp_m⟩
      · exfalso
        exact hNotSameSide W_minus W_plus hOpen_Wm hOpen_Wp hDisj_WmWp
          hDisj_WmS0 hDisj_WpS0 hCompl_S0
          ⟨1 / 4, Or.inl rfl, h14_Wm⟩ hEm_p hEp_p

    obtain ⟨U_m, U_p, hOUm, hOUp, hDUmp, hDUmS, hDUpS, hPartU, hEm_Um, hEp_Up⟩ := hOppEnds

    
    by_contra hg_ne1
    have hg_gt1 : 1 < g := by omega
    have hg_int_gt1 : (1 : ℤ) < (g : ℤ) := by exact_mod_cast hg_gt1
    let τ₁ := homeoAct (0, 1)
    have hDisj_S0_τ1 : Disjoint S_hat₀ (τ₁ '' S_hat₀) := by
      refine (hDisj_K0_act (0, 1) (by norm_num) hg_int_gt1 (by decide)).mono ?_ ?_
      · exact Set.image_mono fun _ hp =>
          ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1]; norm_num,
            by rw [Set.mem_singleton_iff.mp hp.1]; norm_num⟩, trivial⟩
      · exact Set.image_mono (Set.image_mono fun _ hp =>
          ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1]; norm_num,
            by rw [Set.mem_singleton_iff.mp hp.1]; norm_num⟩, trivial⟩)
    let x_pos : E := (R + 1, 0)
    have hxp_Up : x_pos ∈ U_p := hEp_Up ⟨show R < R + 1 by linarith, trivial⟩
    have hxp_τ1Up : x_pos ∈ τ₁ '' U_p := by
      refine ⟨τ₁.symm x_pos, hEp_Up ⟨?_, trivial⟩, τ₁.apply_symm_apply x_pos⟩
      change R < x_pos.1 + ((0 : ℤ) : ℝ)
      dsimp [x_pos]; norm_num
    let x_neg : E := (-R - 1, 0)
    have hxn_Um : x_neg ∈ U_m := hEm_Um ⟨show -R - 1 < -R by linarith, trivial⟩
    have hxn_τ1Um : x_neg ∈ τ₁ '' U_m := by
      refine ⟨τ₁.symm x_neg, hEm_Um ⟨?_, trivial⟩, τ₁.apply_symm_apply x_neg⟩
      change x_neg.1 + ((0 : ℤ) : ℝ) < -R
      dsimp [x_neg]; norm_num
    rcases hDichotomy U_m U_p τ₁ hOUm hOUp hDUmp hDUmS hDUpS hPartU hDisj_S0_τ1
        ⟨x_pos, hxp_Up, hxp_τ1Up⟩ with hDisj | hIn | hOut
    · exact Set.disjoint_left.mp hDisj (Or.inl hxn_Um)
        (Set.image_mono Set.subset_union_left hxn_τ1Um)
    · exact hKillFiniteShrink U_m 1 hDUmS (Or.inl hIn)
    · exact hKillFiniteShrink U_m 1 hDUmS (Or.inr hOut)

  
  
  
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![b₁₁, b₁₂; b₂₁, b₂₂]

  let autTorus : Matrix (Fin 2) (Fin 2) ℤ → Torus3 → Torus3 :=
    fun M p => (p.1, (M 0 0 • p.2.1 + M 0 1 • p.2.2, M 1 0 • p.2.1 + M 1 1 • p.2.2))

  have hCont_aut : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, Continuous (autTorus M) := fun M =>
    continuous_fst.prodMk
      ((((continuous_zsmul (M 0 0)).comp (continuous_fst.comp continuous_snd)).add
        ((continuous_zsmul (M 0 1)).comp (continuous_snd.comp continuous_snd))).prodMk
       (((continuous_zsmul (M 1 0)).comp (continuous_fst.comp continuous_snd)).add
        ((continuous_zsmul (M 1 1)).comp (continuous_snd.comp continuous_snd))))

  have hAut_mul : ∀ (N M : Matrix (Fin 2) (Fin 2) ℤ) (p : Torus3),
      autTorus N (autTorus M p) = autTorus (N * M) p := by
    intro N M p
    rcases p with ⟨p₀, p₁, p₂⟩
    dsimp [autTorus]
    ext
    · rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, smul_add, add_smul, mul_smul]
      abel
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, smul_add, add_smul, mul_smul]
      abel

  have hAut_one : ∀ p : Torus3, autTorus 1 p = p := by
    rintro ⟨p₀, p₁, p₂⟩
    simp [autTorus]

  let homeoAut : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 → (Torus3 ≃ₜ Torus3) :=
    fun M hdet => {
      toFun := autTorus M
      invFun := autTorus M.adjugate
      left_inv := fun p => by
        rw [hAut_mul, Matrix.adjugate_mul, hdet, one_smul, hAut_one]
      right_inv := fun p => by
        rw [hAut_mul, Matrix.mul_adjugate, hdet, one_smul, hAut_one]
      continuous_toFun := hCont_aut M
      continuous_invFun := hCont_aut M.adjugate
    }

  have hDesc1G : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (g : ℕ),
      0 < g →
      (g : ℤ) ∣ (M * B) 1 0 →
      (g : ℤ) ∣ (M * B) 1 1 →
      ∃ ψ_hat : ℝ × wtTorus2 → ℝ × wtTorus2,
        ContinuousOn ψ_hat fc1sSlabDom ∧
        ∀ uq ∈ fc1sSlabDom, fc1sCovProj 1 g (ψ_hat uq) = autTorus M (ψ₀ uq) := by
    intro M g hg ⟨k₁₀, hk₁₀⟩ ⟨k₁₁, hk₁₁⟩
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg)
    let realAut : R3 → R3 := fun x =>
      BraidClosure.mkR3 (x 0)
        ((M 0 0 : ℝ) * x 1 + (M 0 1 : ℝ) * x 2)
        ((M 1 0 : ℝ) * x 1 + (M 1 1 : ℝ) * x 2)
    have hCont_realAut : Continuous realAut := by
      change Continuous ((WithLp.toLp 2) ∘ fun (x : R3) (i : Fin 3) =>
        if i.val = 0 then x 0
        else if i.val = 1 then (M 0 0 : ℝ) * x 1 + (M 0 1 : ℝ) * x 2
        else (M 1 0 : ℝ) * x 1 + (M 1 1 : ℝ) * x 2)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hCont_coord 0
      · exact (continuous_const.mul (hCont_coord 1)).add (continuous_const.mul (hCont_coord 2))
      · exact (continuous_const.mul (hCont_coord 1)).add (continuous_const.mul (hCont_coord 2))
    have hProj_realAut : ∀ x : R3, torus3Proj (realAut x) = autTorus M (torus3Proj x) := by
      intro x
      have h0 : q1 (realAut x 0) = q1 (x 0) := by dsimp [realAut]; rw [hmk0]
      have h1 : q1 (realAut x 1) = M 0 0 • q1 (x 1) + M 0 1 • q1 (x 2) := by
        change QuotientAddGroup.mk (realAut x 1) = _
        rw [show realAut x 1 = (M 0 0 : ℝ) * x 1 + (M 0 1 : ℝ) * x 2 from hmk1 _ _ _]
        rw [QuotientAddGroup.mk_add, ← zsmul_eq_mul, ← zsmul_eq_mul,
          QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul]
      have h2 : q1 (realAut x 2) = M 1 0 • q1 (x 1) + M 1 1 • q1 (x 2) := by
        change QuotientAddGroup.mk (realAut x 2) = _
        rw [show realAut x 2 = (M 1 0 : ℝ) * x 1 + (M 1 1 : ℝ) * x 2 from hmk2 _ _ _]
        rw [QuotientAddGroup.mk_add, ← zsmul_eq_mul, ← zsmul_eq_mul,
          QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul]
      exact Prod.ext h0 (Prod.ext h1 h2)
    have hCovProj_lift : ∀ y : R3, fc1sCovProj 1 g (fc1sCovLift 1 g y) = torus3Proj y := by
      intro y
      dsimp [fc1sCovProj, fc1sCovLift, torus3Proj]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp; rw [one_smul, Nat.cast_one, div_one]
      · dsimp; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hg_ne]
    let G : ℝ × ℝ × ℝ → ℝ × wtTorus2 := fun su => fc1sCovLift 1 g (realAut (F_tilde su))
    have hCont_G : Continuous G := by
      have hCont_lift : Continuous (fc1sCovLift 1 g) :=
        (hCont_coord 0).prodMk
          ((hCont_q1.comp ((hCont_coord 1).div_const _)).prodMk
            (hCont_q1.comp ((hCont_coord 2).div_const _)))
      exact hCont_lift.comp (hCont_realAut.comp hCont_F)
    have hMB00 : (M * B) 0 0 = M 0 0 * b₁₁ + M 0 1 * b₂₁ := by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hMB01 : (M * B) 0 1 = M 0 0 * b₁₂ + M 0 1 * b₂₂ := by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hMB10 : (M * B) 1 0 = M 1 0 * b₁₁ + M 1 1 * b₂₁ := by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hMB11 : (M * B) 1 1 = M 1 0 * b₁₂ + M 1 1 * b₂₂ := by
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hPer_G : ∀ (s u₁ u₂ : ℝ) (m₁ m₂ : ℤ),
        G (s, u₁ + (m₁ : ℝ), u₂ + (m₂ : ℝ)) = G (s, u₁, u₂) := by
      intro s u₁ u₂ m₁ m₂
      dsimp [G, fc1sCovLift, realAut]
      rw [hPer_F s u₁ u₂ m₁ m₂]
      simp only [PiLp.add_apply, hmk0, hmk1, hmk2, add_zero, Nat.cast_one, div_one]
      ext
      · rfl
      · have h1 : (M 0 0 : ℝ) * (F_tilde (s, u₁, u₂) 1 + ((b₁₁ * m₁ + b₁₂ * m₂ : ℤ) : ℝ)) +
            (M 0 1 : ℝ) * (F_tilde (s, u₁, u₂) 2 + ((b₂₁ * m₁ + b₂₂ * m₂ : ℤ) : ℝ)) =
            ((M 0 0 : ℝ) * F_tilde (s, u₁, u₂) 1 + (M 0 1 : ℝ) * F_tilde (s, u₁, u₂) 2) +
            (((M * B) 0 0 * m₁ + (M * B) 0 1 * m₂ : ℤ) : ℝ) := by
          rw [hMB00, hMB01]; push_cast; ring
        rw [h1]
        exact hq1_add_int _ _
      · have h2_num : (M 1 0 : ℝ) * (F_tilde (s, u₁, u₂) 1 + ((b₁₁ * m₁ + b₁₂ * m₂ : ℤ) : ℝ)) +
            (M 1 1 : ℝ) * (F_tilde (s, u₁, u₂) 2 + ((b₂₁ * m₁ + b₂₂ * m₂ : ℤ) : ℝ)) =
            ((M 1 0 : ℝ) * F_tilde (s, u₁, u₂) 1 + (M 1 1 : ℝ) * F_tilde (s, u₁, u₂) 2) +
            (g : ℝ) * ((k₁₀ * m₁ + k₁₁ * m₂ : ℤ) : ℝ) := by
          have h10_r : (M 1 0 : ℝ) * (b₁₁ : ℝ) + (M 1 1 : ℝ) * (b₂₁ : ℝ) = (g : ℝ) * (k₁₀ : ℝ) := by
            have hz := hMB10.symm.trans hk₁₀; exact_mod_cast hz
          have h11_r : (M 1 0 : ℝ) * (b₁₂ : ℝ) + (M 1 1 : ℝ) * (b₂₂ : ℝ) = (g : ℝ) * (k₁₁ : ℝ) := by
            have hz := hMB11.symm.trans hk₁₁; exact_mod_cast hz
          push_cast
          linear_combination (m₁ : ℝ) * h10_r + (m₂ : ℝ) * h11_r
        have h2_div : (((M 1 0 : ℝ) * F_tilde (s, u₁, u₂) 1 + (M 1 1 : ℝ) * F_tilde (s, u₁, u₂) 2) +
            (g : ℝ) * ((k₁₀ * m₁ + k₁₁ * m₂ : ℤ) : ℝ)) / (g : ℝ) =
            ((M 1 0 : ℝ) * F_tilde (s, u₁, u₂) 1 + (M 1 1 : ℝ) * F_tilde (s, u₁, u₂) 2) / (g : ℝ) +
            ((k₁₀ * m₁ + k₁₁ * m₂ : ℤ) : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ hg_ne]
        rw [h2_num, h2_div]
        exact hq1_add_int _ _
    let s_R : AddCircle (1 : ℝ) → ℝ := fun y => Classical.choose (QuotientAddGroup.mk_surjective y)
    have hs_R : ∀ y : AddCircle (1 : ℝ), q1 (s_R y) = y :=
      fun y => Classical.choose_spec (QuotientAddGroup.mk_surjective y)
    let ψ_hat : ℝ × wtTorus2 → ℝ × wtTorus2 := fun uq => G (uq.1, s_R uq.2.1, s_R uq.2.2)
    let π_all : ℝ × ℝ × ℝ → ℝ × wtTorus2 := Prod.map id (Prod.map q1 q1)
    have hOpen_πall : IsOpenMap π_all :=
      IsOpenMap.id.prodMap (hc1.isOpenMap.prodMap hc1.isOpenMap)
    have hSurj_πall : Function.Surjective π_all := by
      rintro ⟨s, y₁, y₂⟩
      exact ⟨(s, s_R y₁, s_R y₂), by simp [π_all, Prod.map, hs_R]⟩
    have hComp_G : ψ_hat ∘ π_all = G := by
      funext ⟨s, u₁, u₂⟩
      dsimp [ψ_hat, π_all, Prod.map]
      obtain ⟨n₁, hn₁⟩ := (hq1_eq_iff (s_R (q1 u₁)) u₁).mp (hs_R (q1 u₁))
      obtain ⟨n₂, hn₂⟩ := (hq1_eq_iff (s_R (q1 u₂)) u₂).mp (hs_R (q1 u₂))
      have heq1 : s_R (q1 u₁) = u₁ + (n₁ : ℝ) := by linarith
      have heq2 : s_R (q1 u₂) = u₂ + (n₂ : ℝ) := by linarith
      rw [heq1, heq2, hPer_G]
    have hCont_ψhat : Continuous ψ_hat := by
      rw [continuous_def]
      intro W hW
      have hEqPre : ψ_hat ⁻¹' W = π_all '' (G ⁻¹' W) := by
        rw [← hComp_G, Set.preimage_comp, Set.image_preimage_eq _ hSurj_πall]
      rw [hEqPre]
      exact hOpen_πall _ (hW.preimage hCont_G)
    refine ⟨ψ_hat, hCont_ψhat.continuousOn, ?_⟩
    rintro ⟨s, y₁, y₂⟩ ⟨hs, _⟩
    dsimp [ψ_hat, G, ψ₀, fc1sSlabBeta]
    rw [hCovProj_lift, hProj_realAut, hProj_F s hs (s_R y₁) (s_R y₂), hs_R, hs_R]

  have hPinRow1 : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (g : ℕ),
      M.det = 1 → 0 < g → (g : ℤ) ∣ (M * B) 1 0 → (g : ℤ) ∣ (M * B) 1 1 → g = 1 := by
    intro M g hdet hg hd0 hd1
    let hM := homeoAut M hdet
    obtain ⟨ψ_hat, hCont_ψhat, hEq_ψhat⟩ := hDesc1G M g hg hd0 hd1
    have hEqOn : Set.EqOn (fc1sCovProj 1 g ∘ ψ_hat) (hM ∘ ψ₀) fc1sSlabDom :=
      fun uq huq => hEq_ψhat uq huq
    have hSub_Ioo : (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom :=
      fun _ hp => ⟨⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩, trivial⟩
    have hSub_mid : ({(1 / 2 : ℝ)} ×ˢ (Set.univ : Set wtTorus2)) ⊆ fc1sSlabDom :=
      fun _ hp => ⟨⟨by rw [Set.mem_singleton_iff.mp hp.1]; norm_num,
                    by rw [Set.mem_singleton_iff.mp hp.1]; norm_num⟩, trivial⟩
    have hInj_c : Set.InjOn (fc1sCovProj 1 g ∘ ψ_hat) fc1sSlabDom :=
      (hM.injective.comp_injOn hInj_ψ0).congr hEqOn.symm
    have hOpen_c : IsOpen ((fc1sCovProj 1 g ∘ ψ_hat) '' (Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ)) := by
      rw [Set.image_congr (hEqOn.mono hSub_Ioo), Set.image_comp]
      exact hM.isOpenMap _ hOpen_ψ0
    have hPre_c : IsPreconnected ((Set.univ : Set Torus3) \
        ((fc1sCovProj 1 g ∘ ψ_hat) '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) := by
      rw [Set.image_congr (hEqOn.mono hSub_mid), Set.image_comp]
      have hUnivM : (Set.univ : Set Torus3) = hM '' Set.univ :=
        (Set.image_univ_of_surjective hM.surjective).symm
      have hDiffEq : (Set.univ : Set Torus3) \ (hM '' (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) =
          hM '' ((Set.univ : Set Torus3) \ (ψ₀ '' ({(1 / 2 : ℝ)} ×ˢ Set.univ))) := by
        nth_rw 1 [hUnivM]
        exact (Set.image_sdiff hM.injective _ _).symm
      rw [hDiffEq]
      exact hPre_ψ0.image hM hM.continuous.continuousOn
    exact hPinCovG g ψ_hat hg hCont_ψhat hInj_c hOpen_c hPre_c

  
  let g₁ : ℕ := b₁₁.gcd b₂₁
  have hBezout : ∃ (L₁ : Matrix (Fin 2) (Fin 2) ℤ) (w c : ℤ),
      L₁.det = 1 ∧ L₁ * B = !![(g₁ : ℤ), w; 0, c] := by
    by_cases hg0 : g₁ = 0
    · obtain ⟨hb11, hb21⟩ := Int.gcd_eq_zero_iff.mp hg0
      refine ⟨1, b₁₂, b₂₂, Matrix.det_one, ?_⟩
      rw [one_mul, hg0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, hb11, hb21]
    · have hg_ne : (g₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
      let x' : ℤ := b₁₁ / (g₁ : ℤ)
      let y' : ℤ := b₂₁ / (g₁ : ℤ)
      let u : ℤ := b₁₁.gcdA b₂₁
      let v : ℤ := b₁₁.gcdB b₂₁
      have hx' : x' * (g₁ : ℤ) = b₁₁ := Int.ediv_mul_cancel (Int.gcd_dvd_left b₁₁ b₂₁)
      have hy' : y' * (g₁ : ℤ) = b₂₁ := Int.ediv_mul_cancel (Int.gcd_dvd_right b₁₁ b₂₁)
      have hab : (g₁ : ℤ) = b₁₁ * u + b₂₁ * v := Int.gcd_eq_gcd_ab b₁₁ b₂₁
      let L₁ : Matrix (Fin 2) (Fin 2) ℤ := !![u, v; -y', x']
      refine ⟨L₁, u * b₁₂ + v * b₂₂, -y' * b₁₂ + x' * b₂₂, ?_, ?_⟩
      · apply mul_right_cancel₀ hg_ne
        rw [Matrix.det_fin_two]
        dsimp [L₁]
        calc (u * x' - v * -y') * (g₁ : ℤ)
            = (x' * (g₁ : ℤ)) * u + (y' * (g₁ : ℤ)) * v := by ring
          _ = b₁₁ * u + b₂₁ * v := by rw [hx', hy']
          _ = 1 * (g₁ : ℤ) := by linarith
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [L₁, B, Matrix.mul_apply, Fin.sum_univ_two]
        · linarith
        · calc -(y' * b₁₁) + x' * b₂₁
              = -(y' * (x' * (g₁ : ℤ))) + x' * (y' * (g₁ : ℤ)) := by rw [← hx', ← hy']
            _ = 0 := by ring

  obtain ⟨L₁, w, c, hDet_L1, hL1_B⟩ := hBezout

  
  let g_c : ℕ := if c = 0 then 2 else c.natAbs
  have hgc_pos : 0 < g_c := by
    dsimp [g_c]; split_ifs with hc
    · norm_num
    · exact Int.natAbs_pos.mpr hc
  have hgc_eq1 : g_c = 1 := by
    refine hPinRow1 L₁ g_c hDet_L1 hgc_pos ?_ ?_
    · rw [hL1_B]; simp
    · rw [hL1_B]
      change (g_c : ℤ) ∣ c
      dsimp [g_c]; split_ifs with hc
      · rw [hc]; exact dvd_zero _
      · exact Int.natAbs_dvd_self
  have hc_ne0 : c ≠ 0 := by
    intro hc; dsimp [g_c] at hgc_eq1; split_ifs at hgc_eq1; omega
  have hc_natAbs : c.natAbs = 1 := by
    dsimp [g_c] at hgc_eq1; split_ifs at hgc_eq1 with hc
    · exact False.elim (hc_ne0 hc)
    · exact hgc_eq1
  have hc_pm : c = 1 ∨ c = -1 := by
    simpa using Int.natAbs_eq_iff.mp hc_natAbs
  have hc_sq : c * c = 1 := by rcases hc_pm with rfl | rfl <;> norm_num
  have hc_abs : |c| = 1 := by rcases hc_pm with rfl | rfl <;> norm_num

  
  let N₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -c * w]
  have hDet_N2L1 : (N₂ * L₁).det = 1 := by
    rw [Matrix.det_mul, hDet_L1, Matrix.det_fin_two]
    simp [N₂]
  have hN2L1_B : (N₂ * L₁) * B = !![(0 : ℤ), -c; (g₁ : ℤ), 0] := by
    rw [Matrix.mul_assoc, hL1_B]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N₂, Matrix.mul_apply, Fin.sum_univ_two]
    calc w + -(c * w * c) = w - (c * c) * w := by ring
      _ = w - 1 * w := by rw [hc_sq]
      _ = 0 := by ring

  let g_1 : ℕ := if g₁ = 0 then 2 else g₁
  have hg1_pos : 0 < g_1 := by dsimp [g_1]; split_ifs <;> omega
  have hg1_eq1 : g_1 = 1 := by
    refine hPinRow1 (N₂ * L₁) g_1 hDet_N2L1 hg1_pos ?_ ?_
    · rw [hN2L1_B]
      change (g_1 : ℤ) ∣ (g₁ : ℤ)
      dsimp [g_1]; split_ifs with h
      · rw [h]; exact dvd_zero _
      · exact dvd_refl _
    · rw [hN2L1_B]; simp
  have hg₁_one : g₁ = 1 := by
    dsimp [g_1] at hg1_eq1; split_ifs at hg1_eq1 <;> omega

  have hDet_B : |b₁₁ * b₂₂ - b₁₂ * b₂₁| = 1 := by
    have hEqDet : b₁₁ * b₂₂ - b₁₂ * b₂₁ = c := by
      have h1 : B.det = b₁₁ * b₂₂ - b₁₂ * b₂₁ := by simp [B, Matrix.det_fin_two]
      have h2 : (L₁ * B).det = B.det := by rw [Matrix.det_mul, hDet_L1, one_mul]
      have h3 : (L₁ * B).det = c := by
        rw [hL1_B, hg₁_one, Matrix.det_fin_two]
        simp
      linarith
    rw [hEqDet, hc_abs]

  exact ⟨b₁₁, b₁₂, b₂₁, b₂₂, F_tilde, hDet_B, hCont_F.continuousOn, hProj_F,
    fun s _ u₁ u₂ m₁ m₂ => hPer_F s u₁ u₂ m₁ m₂⟩


theorem slab_gl2z_box_slicing_and_bdry_planes : ∀ (W₁₁ M₁ : ZHCombMan3)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ_hat₁ : (Fin M₁.n → ℝ) → ℝ × wtTorus2)
      (b₁₁ b₁₂ b₂₁ b₂₂ : ℤ)
      (F_tilde : ℝ × ℝ × ℝ → R3),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      IsZHOrientablePLMan3 M₁ →
      Set.InjOn ι₁ M₁.carrier →
      IsCompact X₁ →
      X₁ ⊆ W₁₁.carrier →
      ι₁ '' M₁.carrier ⊆ W₁₁.carrier →
      IsClosed T_minus →
      IsClosed T_plus →
      IsClosed B_in₁ →
      Disjoint T_minus T_plus →
      Disjoint T_minus B_in₁ →
      Disjoint T_plus B_in₁ →
      M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ →
      X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) →
      ContinuousOn g₁_slab X₁ →
      ContinuousOn g₁_slab_inv P₁ →
      Set.MapsTo g₁_slab X₁ P₁ →
      Set.MapsTo g₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g₁_slab_inv (g₁_slab w) = w) →
      (∀ q ∈ P₁, g₁_slab (g₁_slab_inv q) = q) →
      g₁_slab '' (ι₁ '' T_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g₁_slab '' (ι₁ '' T_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      IsZHChartPAOn B_slab_neg (g₁_slab_inv ∘ torus3Proj) →
      IsZHChartPAOn B_slab_pos (g₁_slab_inv ∘ torus3Proj) →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      ContinuousOn Φ_hat₁ M₁.carrier →
      (∀ w ∈ M₁.carrier, (QuotientAddGroup.mk (Φ_hat₁ w).1, (Φ_hat₁ w).2) = Φ₁₁' (ι₁ w)) →
      |b₁₁ * b₂₂ - b₁₂ * b₂₁| = 1 →
      ContinuousOn F_tilde (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.univ) →
      (∀ s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), ∀ u₁ u₂ : ℝ,
        torus3Proj (F_tilde (s, u₁, u₂)) =
          Φ₁₁' (g₁_slab_inv (QuotientAddGroup.mk s, QuotientAddGroup.mk u₁, QuotientAddGroup.mk u₂))) →
      (∀ s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), ∀ u₁ u₂ : ℝ, ∀ m₁ m₂ : ℤ,
        F_tilde (s, u₁ + (m₁ : ℝ), u₂ + (m₂ : ℝ)) =
          F_tilde (s, u₁, u₂) +
            BraidClosure.mkR3 0 ((b₁₁ * m₁ + b₁₂ * m₂ : ℤ) : ℝ) ((b₂₁ * m₁ + b₂₂ * m₂ : ℤ) : ℝ)) →
      ∃ (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
        (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
        (Δ_minus Δ_plus : (Fin W₁₁.n → ℝ) → ℝ × ℝ)
        (bdryCellPlanes : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → List (R3 × ℝ)),
        ContinuousOn g'₁_slab X₁ ∧
        ContinuousOn g'₁_slab_inv P₁ ∧
        Set.MapsTo g'₁_slab X₁ P₁ ∧
        Set.MapsTo g'₁_slab_inv P₁ X₁ ∧
        (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) ∧
        (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) ∧
        g'₁_slab '' (ι₁ '' T_minus) =
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} ∧
        g'₁_slab '' (ι₁ '' T_plus) =
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} ∧
        IsZHChartPAOn B_slab_neg (g'₁_slab_inv ∘ torus3Proj) ∧
        IsZHChartPAOn B_slab_pos (g'₁_slab_inv ∘ torus3Proj) ∧
        ContinuousOn Δ_minus (ι₁ '' T_minus) ∧
        (∀ w ∈ T_minus,
          (Φ_hat₁ w).2 + (QuotientAddGroup.mk (Δ_minus (ι₁ w)).1, QuotientAddGroup.mk (Δ_minus (ι₁ w)).2) =
            (g'₁_slab (ι₁ w)).2) ∧
        ContinuousOn Δ_plus (ι₁ '' T_plus) ∧
        (∀ w ∈ T_plus,
          (Φ_hat₁ w).2 + (QuotientAddGroup.mk (Δ_plus (ι₁ w)).1, QuotientAddGroup.mk (Δ_plus (ι₁ w)).2) =
            (g'₁_slab (ι₁ w)).2) ∧
        IsSBGBdryCellPlaneSpec M₁ ι₁ T_minus T_plus g'₁_slab bdryCellPlanes :=
by
  classical
  intro W₁₁ M₁ ι₁ X₁ T_minus T_plus B_in₁ g₁_slab g₁_slab_inv Φ₁₁' Φ_hat₁
    b₁₁ b₁₂ b₂₁ b₂₂ F_tilde
    P₁ B_slab_neg B_slab_pos
    _hMan_M1 _hInj_ι1 _hComp_X1 _hX1_sub _hM1_sub
    _hCl_Tm _hCl_Tp _hCl_Bin _hDisj_TmTp _hDisj_TmBin _hDisj_TpBin
    hBdry_M1 hInter_X1M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_Tm hImg_Tp hPA_neg hPA_pos
    _hCont_Φ11' _hCont_Φhat1 hΦhat1_eq
    hDet_B hCont_Ftil hProj_Ftil hPer_Ftil

  
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_torus3Proj : Continuous torus3Proj := by
    unfold torus3Proj
    exact (continuous_quotient_mk'.comp (hCont_coord 0)).prodMk
      ((continuous_quotient_mk'.comp (hCont_coord 1)).prodMk
        (continuous_quotient_mk'.comp (hCont_coord 2)))
  have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hNorm_R3 : ∀ x : R3, ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    intro x
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [← Real.sqrt_sq (norm_nonneg x), hsq]
  have hNorm_e0 : ‖BraidClosure.mkR3 1 0 0‖ = 1 := by simp [hNorm_R3, BraidClosure.mkR3]
  have hNorm_e1 : ‖BraidClosure.mkR3 0 1 0‖ = 1 := by simp [hNorm_R3, BraidClosure.mkR3]
  have hNorm_e2 : ‖BraidClosure.mkR3 0 0 1‖ = 1 := by simp [hNorm_R3, BraidClosure.mkR3]

  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := fun k =>
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩)
  have hq1_zsmul : ∀ (m : ℤ) (r : ℝ), q1 ((m : ℝ) * r) = m • q1 r := by
    intro m r
    have h1 : (m : ℝ) * r = m • r := (zsmul_eq_mul r m).symm
    rw [h1]
    exact QuotientAddGroup.mk_zsmul _ r m
  have hq1_zero_iff : ∀ r : ℝ, q1 r = 0 ↔ ∃ m : ℤ, (m : ℝ) = r := by
    intro r
    constructor
    · intro h
      rcases AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h) with ⟨m, hm⟩
      exact ⟨m, by simpa using hm⟩
    · rintro ⟨m, rfl⟩
      exact hq1_int m
  have hq1_add : ∀ a b : ℝ, q1 (a + b) = q1 a + q1 b := QuotientAddGroup.mk_add _
  have hq1_sub : ∀ a b : ℝ, q1 (a - b) = q1 a - q1 b := QuotientAddGroup.mk_sub _

  
  let δ_det : ℤ := b₁₁ * b₂₂ - b₁₂ * b₂₁
  have hδ_cases : δ_det = 1 ∨ δ_det = -1 := by
    have habs : |δ_det| = 1 := hDet_B
    rcases le_total 0 δ_det with hnn | hnp
    · left; have := abs_of_nonneg hnn; omega
    · right; have := abs_of_nonpos hnp; omega
  have hδ_sq : δ_det * δ_det = 1 := by
    rcases hδ_cases with h | h <;> rw [h] <;> norm_num
  let a₁₁ : ℤ := δ_det * b₂₂
  let a₁₂ : ℤ := -δ_det * b₁₂
  let a₂₁ : ℤ := -δ_det * b₂₁
  let a₂₂ : ℤ := δ_det * b₁₁

  have hAB11 : a₁₁ * b₁₁ + a₁₂ * b₂₁ = 1 := by
    calc a₁₁ * b₁₁ + a₁₂ * b₂₁ = δ_det * δ_det := by dsimp [a₁₁, a₁₂, δ_det]; ring
      _ = 1 := hδ_sq
  have hAB12 : a₁₁ * b₁₂ + a₁₂ * b₂₂ = 0 := by dsimp [a₁₁, a₁₂]; ring
  have hAB21 : a₂₁ * b₁₁ + a₂₂ * b₂₁ = 0 := by dsimp [a₂₁, a₂₂]; ring
  have hAB22 : a₂₁ * b₁₂ + a₂₂ * b₂₂ = 1 := by
    calc a₂₁ * b₁₂ + a₂₂ * b₂₂ = δ_det * δ_det := by dsimp [a₂₁, a₂₂, δ_det]; ring
      _ = 1 := hδ_sq
  have hBA11 : b₁₁ * a₁₁ + b₁₂ * a₂₁ = 1 := by
    calc b₁₁ * a₁₁ + b₁₂ * a₂₁ = δ_det * δ_det := by dsimp [a₁₁, a₂₁, δ_det]; ring
      _ = 1 := hδ_sq
  have hBA12 : b₁₁ * a₁₂ + b₁₂ * a₂₂ = 0 := by dsimp [a₁₂, a₂₂]; ring
  have hBA21 : b₂₁ * a₁₁ + b₂₂ * a₂₁ = 0 := by dsimp [a₁₁, a₂₁]; ring
  have hBA22 : b₂₁ * a₁₂ + b₂₂ * a₂₂ = 1 := by
    calc b₂₁ * a₁₂ + b₂₂ * a₂₂ = δ_det * δ_det := by dsimp [a₁₂, a₂₂, δ_det]; ring
      _ = 1 := hδ_sq

  have hBdry_sub_M1 : M₁.bdryCarrier ⊆ M₁.carrier := by
    rintro w ⟨f, hf_bdry, hwf⟩
    have hlen : (M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 := hf_bdry.2
    have hex_t : ∃ t ∈ M₁.tets, f ⊆ zhTetFinset t := by
      cases hL : M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
      | nil => rw [hL] at hlen; simp at hlen
      | cons t _ =>
        have ht_mem : t ∈ M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hL]; simp
        exact ⟨t, (List.mem_filter.mp ht_mem).1, of_decide_eq_true (List.mem_filter.mp ht_mem).2⟩
    rcases hex_t with ⟨t, ht_in, hsub⟩
    exact ⟨t, ht_in, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hsub hif))⟩

  have hTm_sub_M1 : T_minus ⊆ M₁.carrier := by
    intro w hw
    apply hBdry_sub_M1
    rw [hBdry_M1]
    exact Or.inl (Or.inl hw)
  have hTp_sub_M1 : T_plus ⊆ M₁.carrier := by
    intro w hw
    apply hBdry_sub_M1
    rw [hBdry_M1]
    exact Or.inl (Or.inr hw)
  have hTm_sub_X1 : ι₁ '' T_minus ⊆ X₁ := by
    intro z hz
    have hz_u : z ∈ ι₁ '' (T_minus ∪ T_plus) := Set.image_mono Set.subset_union_left hz
    rw [← hInter_X1M1] at hz_u
    exact hz_u.1
  have hTp_sub_X1 : ι₁ '' T_plus ⊆ X₁ := by
    intro z hz
    have hz_u : z ∈ ι₁ '' (T_minus ∪ T_plus) := Set.image_mono Set.subset_union_right hz
    rw [← hInter_X1M1] at hz_u
    exact hz_u.1

  
  let torusEndo2 : ℤ → ℤ → ℤ → ℤ → Torus3 → Torus3 :=
    fun m₁₁ m₁₂ m₂₁ m₂₂ q =>
      (q.1, (m₁₁ • q.2.1 + m₁₂ • q.2.2, m₂₁ • q.2.1 + m₂₂ • q.2.2))
  let α_B : Torus3 → Torus3 := torusEndo2 b₁₁ b₁₂ b₂₁ b₂₂
  let α_A : Torus3 → Torus3 := torusEndo2 a₁₁ a₁₂ a₂₁ a₂₂

  have hCont_endo : ∀ m₁₁ m₁₂ m₂₁ m₂₂ : ℤ, Continuous (torusEndo2 m₁₁ m₁₂ m₂₁ m₂₂) := by
    intro m₁₁ m₁₂ m₂₁ m₂₂
    have hy1 : Continuous (fun q : Torus3 => q.2.1) := continuous_fst.comp continuous_snd
    have hy2 : Continuous (fun q : Torus3 => q.2.2) := continuous_snd.comp continuous_snd
    exact continuous_fst.prodMk
      ((((continuous_zsmul m₁₁).comp hy1).add ((continuous_zsmul m₁₂).comp hy2)).prodMk
       (((continuous_zsmul m₂₁).comp hy1).add ((continuous_zsmul m₂₂).comp hy2)))
  have hCont_αB : Continuous α_B := hCont_endo b₁₁ b₁₂ b₂₁ b₂₂
  have hCont_αA : Continuous α_A := hCont_endo a₁₁ a₁₂ a₂₁ a₂₂

  have hEndo_lin : ∀ (p₁ p₂ m₁₁ m₁₂ m₂₁ m₂₂ : ℤ) (y₁ y₂ : AddCircle (1 : ℝ)),
      p₁ • (m₁₁ • y₁ + m₁₂ • y₂) + p₂ • (m₂₁ • y₁ + m₂₂ • y₂) =
        (p₁ * m₁₁ + p₂ * m₂₁) • y₁ + (p₁ * m₁₂ + p₂ * m₂₂) • y₂ := by
    intro p₁ p₂ m₁₁ m₁₂ m₂₁ m₂₂ y₁ y₂
    rw [zsmul_add, zsmul_add, add_zsmul, add_zsmul,
      mul_zsmul, mul_zsmul, mul_zsmul, mul_zsmul]
    abel

  have hα_AB : ∀ q : Torus3, α_A (α_B q) = q := by
    rintro ⟨q₀, y₁, y₂⟩
    dsimp [α_A, α_B, torusEndo2]
    rw [hEndo_lin, hEndo_lin, hAB11, hAB12, hAB21, hAB22]
    simp
  have hα_BA : ∀ q : Torus3, α_B (α_A q) = q := by
    rintro ⟨q₀, y₁, y₂⟩
    dsimp [α_A, α_B, torusEndo2]
    rw [hEndo_lin, hEndo_lin, hBA11, hBA12, hBA21, hBA22]
    simp

  have hEndo_proj : ∀ (m₁₁ m₁₂ m₂₁ m₂₂ k ℓ : ℤ) (x : R3),
      torusEndo2 m₁₁ m₁₂ m₂₁ m₂₂ (torus3Proj x) =
        torus3Proj (BraidClosure.mkR3 (x 0)
          ((m₁₁ : ℝ) * x 1 + (m₁₂ : ℝ) * x 2 - (k : ℝ))
          ((m₂₁ : ℝ) * x 1 + (m₂₂ : ℝ) * x 2 - (ℓ : ℝ))) := by
    intro m₁₁ m₁₂ m₂₁ m₂₂ k ℓ x
    unfold torus3Proj torusEndo2
    change (q1 (x 0), (m₁₁ • q1 (x 1) + m₁₂ • q1 (x 2), m₂₁ • q1 (x 1) + m₂₂ • q1 (x 2))) =
      (q1 ((BraidClosure.mkR3 (x 0) _ _) 0),
       (q1 ((BraidClosure.mkR3 (x 0) _ _) 1), q1 ((BraidClosure.mkR3 (x 0) _ _) 2)))
    rw [hmk0, hmk1, hmk2, hq1_sub, hq1_sub, hq1_add, hq1_add,
      hq1_zsmul, hq1_zsmul, hq1_zsmul, hq1_zsmul, hq1_int, hq1_int, sub_zero, sub_zero]

  have hCenter_abs : ∀ r : ℝ, |r - (Int.floor (r + 1 / 2) : ℝ)| ≤ 1 / 2 := by
    intro r
    have h1 := Int.floor_le (r + 1 / 2)
    have h2 := Int.lt_floor_add_one (r + 1 / 2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hEndo_cube_pres : ∀ (m₁₁ m₁₂ m₂₁ m₂₂ : ℤ) (Q : ℝ → Prop),
      Set.MapsTo (torusEndo2 m₁₁ m₁₂ m₂₁ m₂₂)
        (torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ Q (x 0)})
        (torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ Q (x 0)}) := by
    rintro m₁₁ m₁₂ m₂₁ m₂₂ Q _ ⟨x, ⟨hx_cube, hxQ⟩, rfl⟩
    let r₁ : ℝ := (m₁₁ : ℝ) * x 1 + (m₁₂ : ℝ) * x 2
    let r₂ : ℝ := (m₂₁ : ℝ) * x 1 + (m₂₂ : ℝ) * x 2
    let k : ℤ := Int.floor (r₁ + 1 / 2)
    let ℓ : ℤ := Int.floor (r₂ + 1 / 2)
    let x' : R3 := BraidClosure.mkR3 (x 0) (r₁ - (k : ℝ)) (r₂ - (ℓ : ℝ))
    refine ⟨x', ⟨?_, ?_⟩, (hEndo_proj m₁₁ m₁₂ m₂₁ m₂₂ k ℓ x).symm⟩
    · refine hFin3 ?_ ?_ ?_
      · simpa [x', hmk0] using hx_cube 0
      · simpa [x', k, hmk1] using hCenter_abs r₁
      · simpa [x', ℓ, hmk2] using hCenter_abs r₂
    · simpa [x', hmk0] using hxQ

  have hMaps_αB_P1 : Set.MapsTo α_B P₁ P₁ :=
    hEndo_cube_pres b₁₁ b₁₂ b₂₁ b₂₂ (fun t => 1 / 8 ≤ |t|)
  have hMaps_αA_P1 : Set.MapsTo α_A P₁ P₁ :=
    hEndo_cube_pres a₁₁ a₁₂ a₂₁ a₂₂ (fun t => 1 / 8 ≤ |t|)

  let P_minus : Set Torus3 := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)}
  let P_plus : Set Torus3 := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)}

  have hαB_Pm : α_B '' P_minus = P_minus := by
    apply Set.Subset.antisymm
    · exact (hEndo_cube_pres b₁₁ b₁₂ b₂₁ b₂₂ (fun t => t = -(1 / 8 : ℝ))).image_subset
    · intro q hq
      exact ⟨α_A q, hEndo_cube_pres a₁₁ a₁₂ a₂₁ a₂₂ (fun t => t = -(1 / 8 : ℝ)) hq, hα_BA q⟩
  have hαB_Pp : α_B '' P_plus = P_plus := by
    apply Set.Subset.antisymm
    · exact (hEndo_cube_pres b₁₁ b₁₂ b₂₁ b₂₂ (fun t => t = (1 / 8 : ℝ))).image_subset
    · intro q hq
      exact ⟨α_A q, hEndo_cube_pres a₁₁ a₁₂ a₂₁ a₂₂ (fun t => t = (1 / 8 : ℝ)) hq, hα_BA q⟩

  let g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3 := α_B ∘ g₁_slab
  let g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ) := g₁_slab_inv ∘ α_A

  have hCont_g'1 : ContinuousOn g'₁_slab X₁ := hCont_αB.comp_continuousOn hCont_g1
  have hCont_g'1inv : ContinuousOn g'₁_slab_inv P₁ :=
    hCont_g1inv.comp hCont_αA.continuousOn hMaps_αA_P1
  have hMaps_g'1 : Set.MapsTo g'₁_slab X₁ P₁ := hMaps_αB_P1.comp hMaps_g1
  have hMaps_g'1inv : Set.MapsTo g'₁_slab_inv P₁ X₁ := hMaps_g1inv.comp hMaps_αA_P1
  have hLeft_g'1 : ∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w := by
    intro w hw
    dsimp [g'₁_slab, g'₁_slab_inv]
    rw [hα_AB, hLeft_g1 w hw]
  have hRight_g'1 : ∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q := by
    intro q hq
    dsimp [g'₁_slab, g'₁_slab_inv]
    rw [hRight_g1 (α_A q) (hMaps_αA_P1 hq), hα_BA]
  have hImg_g'1_Tm : g'₁_slab '' (ι₁ '' T_minus) = P_minus := by
    dsimp [g'₁_slab]
    rw [Set.image_comp, hImg_Tm, hαB_Pm]
  have hImg_g'1_Tp : g'₁_slab '' (ι₁ '' T_plus) = P_plus := by
    dsimp [g'₁_slab]
    rw [Set.image_comp, hImg_Tp, hαB_Pp]

  
  let π₂ : ℝ × ℝ → wtTorus2 := Prod.map q1 q1
  have hQuot_π2 : Topology.IsQuotientMap π₂ := by
    have hOpen : IsOpenMap q1 := QuotientAddGroup.isOpenMap_coe
    have hCont : Continuous q1 := continuous_quotient_mk'
    have hSurj : Function.Surjective q1 := QuotientAddGroup.mk_surjective
    exact (hOpen.prodMap hOpen).isQuotientMap (hCont.prodMap hCont) (hSurj.prodMap hSurj)

  have hBuildShift : ∀ s₀ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
      ∃ δ_torus : wtTorus2 → ℝ × ℝ,
        Continuous δ_torus ∧
        ∀ v₁ v₂ : ℝ,
          let G := F_tilde (s₀, (a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂, (a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂)
          let d := δ_torus (q1 v₁, q1 v₂)
          ((q1 (G 1), q1 (G 2)) : wtTorus2) + (q1 d.1, q1 d.2) = (q1 v₁, q1 v₂) := by
    intro s₀ hs₀
    let embedA : ℝ × ℝ → ℝ × ℝ × ℝ :=
      fun p => (s₀, ((a₁₁ : ℝ) * p.1 + (a₁₂ : ℝ) * p.2, (a₂₁ : ℝ) * p.1 + (a₂₂ : ℝ) * p.2))
    have hCont_embedA : Continuous embedA :=
      continuous_const.prodMk
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).prodMk
         ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
    have hCont_G : Continuous (fun p : ℝ × ℝ => F_tilde (embedA p)) :=
      hCont_Ftil.comp_continuous hCont_embedA (fun _ => ⟨hs₀, trivial⟩)
    let Ψ : ℝ × ℝ → ℝ × ℝ :=
      fun p => (p.1 - (F_tilde (embedA p)) 1, p.2 - (F_tilde (embedA p)) 2)
    have hCont_Ψ : Continuous Ψ :=
      (continuous_fst.sub ((hCont_coord 1).comp hCont_G)).prodMk
        (continuous_snd.sub ((hCont_coord 2).comp hCont_G))
    have hPer_Ψ : ∀ (v₁ v₂ : ℝ) (n₁ n₂ : ℤ),
        Ψ (v₁ + (n₁ : ℝ), v₂ + (n₂ : ℝ)) = Ψ (v₁, v₂) := by
      intro v₁ v₂ n₁ n₂
      let m₁ : ℤ := a₁₁ * n₁ + a₁₂ * n₂
      let m₂ : ℤ := a₂₁ * n₁ + a₂₂ * n₂
      have hm_arg1 : (a₁₁ : ℝ) * (v₁ + (n₁ : ℝ)) + (a₁₂ : ℝ) * (v₂ + (n₂ : ℝ)) =
          ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂) + (m₁ : ℝ) := by
        dsimp [m₁]; push_cast; ring
      have hm_arg2 : (a₂₁ : ℝ) * (v₁ + (n₁ : ℝ)) + (a₂₂ : ℝ) * (v₂ + (n₂ : ℝ)) =
          ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂) + (m₂ : ℝ) := by
        dsimp [m₂]; push_cast; ring
      have hbm1 : b₁₁ * m₁ + b₁₂ * m₂ = n₁ := by
        calc b₁₁ * m₁ + b₁₂ * m₂
            = (b₁₁ * a₁₁ + b₁₂ * a₂₁) * n₁ + (b₁₁ * a₁₂ + b₁₂ * a₂₂) * n₂ := by
                dsimp [m₁, m₂]; ring
          _ = 1 * n₁ + 0 * n₂ := by rw [hBA11, hBA12]
          _ = n₁ := by ring
      have hbm2 : b₂₁ * m₁ + b₂₂ * m₂ = n₂ := by
        calc b₂₁ * m₁ + b₂₂ * m₂
            = (b₂₁ * a₁₁ + b₂₂ * a₂₁) * n₁ + (b₂₁ * a₁₂ + b₂₂ * a₂₂) * n₂ := by
                dsimp [m₁, m₂]; ring
          _ = 0 * n₁ + 1 * n₂ := by rw [hBA21, hBA22]
          _ = n₂ := by ring
      have hShift := hPer_Ftil s₀ hs₀
        ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂) ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂) m₁ m₂
      rw [hbm1, hbm2] at hShift
      have hEmb_eq : embedA (v₁ + (n₁ : ℝ), v₂ + (n₂ : ℝ)) =
          (s₀, ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂ + (m₁ : ℝ),
                (a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂ + (m₂ : ℝ))) := by
        dsimp [embedA]; rw [hm_arg1, hm_arg2]
      dsimp only [Ψ]
      rw [hEmb_eq, hShift]
      dsimp only [embedA]
      ext <;> simp only [PiLp.add_apply, hmk1, hmk2] <;> ring
    let δ_torus : wtTorus2 → ℝ × ℝ := fun y =>
      Ψ (Classical.choose (QuotientAddGroup.mk_surjective y.1),
         Classical.choose (QuotientAddGroup.mk_surjective y.2))
    have hComp_eq : δ_torus ∘ π₂ = Ψ := by
      funext ⟨v₁, v₂⟩
      dsimp [δ_torus, π₂, Prod.map]
      let r₁ := Classical.choose (QuotientAddGroup.mk_surjective (q1 v₁))
      let r₂ := Classical.choose (QuotientAddGroup.mk_surjective (q1 v₂))
      have hr₁ : q1 r₁ = q1 v₁ := Classical.choose_spec (QuotientAddGroup.mk_surjective (q1 v₁))
      have hr₂ : q1 r₂ = q1 v₂ := Classical.choose_spec (QuotientAddGroup.mk_surjective (q1 v₂))
      have h0₁ : q1 (r₁ - v₁) = 0 := by rw [hq1_sub, hr₁, sub_self]
      have h0₂ : q1 (r₂ - v₂) = 0 := by rw [hq1_sub, hr₂, sub_self]
      rcases (hq1_zero_iff (r₁ - v₁)).mp h0₁ with ⟨n₁, hn₁⟩
      rcases (hq1_zero_iff (r₂ - v₂)).mp h0₂ with ⟨n₂, hn₂⟩
      have hrv₁ : r₁ = v₁ + (n₁ : ℝ) := by linarith
      have hrv₂ : r₂ = v₂ + (n₂ : ℝ) := by linarith
      change Ψ (r₁, r₂) = Ψ (v₁, v₂)
      rw [hrv₁, hrv₂]
      exact hPer_Ψ v₁ v₂ n₁ n₂
    have hCont_δ : Continuous δ_torus := hQuot_π2.continuous_iff.mpr (by rw [hComp_eq]; exact hCont_Ψ)
    refine ⟨δ_torus, hCont_δ, ?_⟩
    intro v₁ v₂
    have hEval : δ_torus (q1 v₁, q1 v₂) = Ψ (v₁, v₂) := congrFun hComp_eq (v₁, v₂)
    dsimp only
    rw [hEval]
    dsimp only [Ψ, embedA]
    ext
    · change q1 _ + q1 _ = q1 v₁
      rw [← hq1_add]; ring_nf
    · change q1 _ + q1 _ = q1 v₂
      rw [← hq1_add]; ring_nf

  obtain ⟨δ_minus_torus, hCont_δm, hEq_δm⟩ :=
    hBuildShift (7 / 8) ⟨by norm_num, by norm_num⟩
  obtain ⟨δ_plus_torus, hCont_δp, hEq_δp⟩ :=
    hBuildShift (1 / 8) ⟨by norm_num, by norm_num⟩

  let Δ_minus : (Fin W₁₁.n → ℝ) → ℝ × ℝ := fun z => δ_minus_torus (g'₁_slab z).2
  let Δ_plus : (Fin W₁₁.n → ℝ) → ℝ × ℝ := fun z => δ_plus_torus (g'₁_slab z).2

  have hCont_Δm : ContinuousOn Δ_minus (ι₁ '' T_minus) :=
    (hCont_δm.comp continuous_snd).comp_continuousOn (hCont_g'1.mono hTm_sub_X1)
  have hCont_Δp : ContinuousOn Δ_plus (ι₁ '' T_plus) :=
    (hCont_δp.comp continuous_snd).comp_continuousOn (hCont_g'1.mono hTp_sub_X1)

  have hΔm_align : ∀ w ∈ T_minus,
      (Φ_hat₁ w).2 + (QuotientAddGroup.mk (Δ_minus (ι₁ w)).1, QuotientAddGroup.mk (Δ_minus (ι₁ w)).2) =
        (g'₁_slab (ι₁ w)).2 := by
    intro w hw
    have hw_M1 : w ∈ M₁.carrier := hTm_sub_M1 hw
    have hιw_X1 : ι₁ w ∈ X₁ := hTm_sub_X1 (Set.mem_image_of_mem ι₁ hw)
    have hg_mem : g'₁_slab (ι₁ w) ∈ P_minus := by
      rw [← hImg_g'1_Tm]
      exact Set.mem_image_of_mem g'₁_slab (Set.mem_image_of_mem ι₁ hw)
    rcases hg_mem with ⟨x, ⟨_, hx0⟩, hqx⟩
    let v₁ : ℝ := x 1
    let v₂ : ℝ := x 2
    have hq1_78 : q1 (-(1 / 8 : ℝ)) = q1 (7 / 8 : ℝ) := by
      have hdiff : q1 ((7 / 8 : ℝ) - (-(1 / 8 : ℝ))) = 0 := by
        have h1 : (7 / 8 : ℝ) - (-(1 / 8 : ℝ)) = ((1 : ℤ) : ℝ) := by norm_num
        rw [h1]; exact hq1_int 1
      rw [hq1_sub] at hdiff
      exact (sub_eq_zero.mp hdiff).symm
    have hg_eq : g'₁_slab (ι₁ w) = (q1 (7 / 8 : ℝ), (q1 v₁, q1 v₂)) := by
      rw [← hqx]
      unfold torus3Proj
      change (q1 (x 0), (q1 v₁, q1 v₂)) = (q1 (7 / 8 : ℝ), (q1 v₁, q1 v₂))
      rw [hx0, hq1_78]
    have hαA_eq : α_A (q1 (7 / 8 : ℝ), (q1 v₁, q1 v₂)) =
        (q1 (7 / 8 : ℝ),
         (q1 ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂), q1 ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂))) := by
      dsimp [α_A, torusEndo2]
      rw [hq1_add, hq1_add, hq1_zsmul, hq1_zsmul, hq1_zsmul, hq1_zsmul]
    have hιw_eq : ι₁ w = g₁_slab_inv (q1 (7 / 8 : ℝ),
        (q1 ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂), q1 ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂))) := by
      calc ι₁ w = g'₁_slab_inv (g'₁_slab (ι₁ w)) := (hLeft_g'1 (ι₁ w) hιw_X1).symm
        _ = g₁_slab_inv (α_A (q1 (7 / 8 : ℝ), (q1 v₁, q1 v₂))) := by
            rw [hg_eq]; rfl
        _ = _ := by rw [hαA_eq]
    let G := F_tilde ((7 / 8 : ℝ), (a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂, (a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂)
    have hΦ_eq : (q1 (Φ_hat₁ w).1, (Φ_hat₁ w).2) = torus3Proj G := by
      calc (q1 (Φ_hat₁ w).1, (Φ_hat₁ w).2) = Φ₁₁' (ι₁ w) := hΦhat1_eq w hw_M1
        _ = torus3Proj G := by
            rw [hιw_eq]
            exact (hProj_Ftil (7 / 8) ⟨by norm_num, by norm_num⟩
              ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂) ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂)).symm
    have hΦ2_eq : (Φ_hat₁ w).2 = (q1 (G 1), q1 (G 2)) := congrArg Prod.snd hΦ_eq
    have hg2_eq : (g'₁_slab (ι₁ w)).2 = (q1 v₁, q1 v₂) := congrArg Prod.snd hg_eq
    change (Φ_hat₁ w).2 + (q1 (δ_minus_torus (g'₁_slab (ι₁ w)).2).1,
                           q1 (δ_minus_torus (g'₁_slab (ι₁ w)).2).2) = (g'₁_slab (ι₁ w)).2
    rw [hΦ2_eq, hg2_eq]
    exact hEq_δm v₁ v₂

  have hΔp_align : ∀ w ∈ T_plus,
      (Φ_hat₁ w).2 + (QuotientAddGroup.mk (Δ_plus (ι₁ w)).1, QuotientAddGroup.mk (Δ_plus (ι₁ w)).2) =
        (g'₁_slab (ι₁ w)).2 := by
    intro w hw
    have hw_M1 : w ∈ M₁.carrier := hTp_sub_M1 hw
    have hιw_X1 : ι₁ w ∈ X₁ := hTp_sub_X1 (Set.mem_image_of_mem ι₁ hw)
    have hg_mem : g'₁_slab (ι₁ w) ∈ P_plus := by
      rw [← hImg_g'1_Tp]
      exact Set.mem_image_of_mem g'₁_slab (Set.mem_image_of_mem ι₁ hw)
    rcases hg_mem with ⟨x, ⟨_, hx0⟩, hqx⟩
    let v₁ : ℝ := x 1
    let v₂ : ℝ := x 2
    have hg_eq : g'₁_slab (ι₁ w) = (q1 (1 / 8 : ℝ), (q1 v₁, q1 v₂)) := by
      rw [← hqx]
      unfold torus3Proj
      change (q1 (x 0), (q1 v₁, q1 v₂)) = (q1 (1 / 8 : ℝ), (q1 v₁, q1 v₂))
      rw [hx0]
    have hαA_eq : α_A (q1 (1 / 8 : ℝ), (q1 v₁, q1 v₂)) =
        (q1 (1 / 8 : ℝ),
         (q1 ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂), q1 ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂))) := by
      dsimp [α_A, torusEndo2]
      rw [hq1_add, hq1_add, hq1_zsmul, hq1_zsmul, hq1_zsmul, hq1_zsmul]
    have hιw_eq : ι₁ w = g₁_slab_inv (q1 (1 / 8 : ℝ),
        (q1 ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂), q1 ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂))) := by
      calc ι₁ w = g'₁_slab_inv (g'₁_slab (ι₁ w)) := (hLeft_g'1 (ι₁ w) hιw_X1).symm
        _ = g₁_slab_inv (α_A (q1 (1 / 8 : ℝ), (q1 v₁, q1 v₂))) := by
            rw [hg_eq]; rfl
        _ = _ := by rw [hαA_eq]
    let G := F_tilde ((1 / 8 : ℝ), (a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂, (a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂)
    have hΦ_eq : (q1 (Φ_hat₁ w).1, (Φ_hat₁ w).2) = torus3Proj G := by
      calc (q1 (Φ_hat₁ w).1, (Φ_hat₁ w).2) = Φ₁₁' (ι₁ w) := hΦhat1_eq w hw_M1
        _ = torus3Proj G := by
            rw [hιw_eq]
            exact (hProj_Ftil (1 / 8) ⟨by norm_num, by norm_num⟩
              ((a₁₁ : ℝ) * v₁ + (a₁₂ : ℝ) * v₂) ((a₂₁ : ℝ) * v₁ + (a₂₂ : ℝ) * v₂)).symm
    have hΦ2_eq : (Φ_hat₁ w).2 = (q1 (G 1), q1 (G 2)) := congrArg Prod.snd hΦ_eq
    have hg2_eq : (g'₁_slab (ι₁ w)).2 = (q1 v₁, q1 v₂) := congrArg Prod.snd hg_eq
    change (Φ_hat₁ w).2 + (q1 (δ_plus_torus (g'₁_slab (ι₁ w)).2).1,
                           q1 (δ_plus_torus (g'₁_slab (ι₁ w)).2).2) = (g'₁_slab (ι₁ w)).2
    rw [hΦ2_eq, hg2_eq]
    exact hEq_δp v₁ v₂

  
  have hClosed_polyCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hClosed_unionCells : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      convert isClosed_empty
      ext x; simp
    | cons H tl ih =>
      have hEq : {x : R3 | ∃ H' ∈ H :: tl, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ tl, x ∈ polyCellSet H'} := by
        ext x; simp
      rw [hEq]
      exact (hClosed_polyCell H).union ih

  have hNowhereDense_unionCells : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
        interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L hEmp
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]
      exact ⟨isClosed_empty, interior_empty⟩
    | cons H tl ih =>
      have hIH := ih (fun H' hH' => hEmp H' (List.mem_cons_of_mem H hH'))
      have hEmpH : interior (polyCellSet H) = ∅ := hEmp H List.mem_cons_self
      let A := polyCellSet H
      let B := {x : R3 | ∃ H' ∈ tl, x ∈ polyCellSet H'}
      have hEq : {x : R3 | ∃ H' ∈ H :: tl, x ∈ polyCellSet H'} = A ∪ B := by
        ext x; simp [A, B]
      rw [hEq]
      refine ⟨(hClosed_polyCell H).union hIH.1, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro x hx
      have hSub_A : interior (A ∪ B) \ B ⊆ interior A := by
        refine interior_maximal ?_ (isOpen_interior.sdiff hIH.1)
        intro y hy
        rcases interior_subset hy.1 with hyA | hyB
        · exact hyA
        · exact False.elim (hy.2 hyB)
      rw [hEmpH] at hSub_A
      have hSub_B : interior (A ∪ B) ⊆ interior B := by
        refine interior_maximal ?_ isOpen_interior
        intro y hy
        by_contra hyB
        exact hSub_A ⟨hy, hyB⟩
      rw [hIH.2] at hSub_B
      exact hSub_B hx

  have hPullbackPlane_iff : ∀ (M : R3 →ᵃ[ℝ] R3) (h : R3 × ℝ) (x : R3),
      inner ℝ (pullbackPlane3 M h).1 x ≤ (pullbackPlane3 M h).2 ↔
        inner ℝ h.1 (M x) ≤ h.2 := by
    intro M h x
    unfold pullbackPlane3
    have hMx : M x = M.linear x + M 0 := by simpa [vadd_eq_add] using M.map_vadd 0 x
    have hAdj : inner ℝ (LinearMap.adjoint M.linear h.1) x = inner ℝ h.1 (M.linear x) :=
      LinearMap.adjoint_inner_left M.linear x h.1
    have hIn : inner ℝ h.1 (M x) = inner ℝ h.1 (M.linear x) + inner ℝ h.1 (M 0) := by
      rw [hMx, inner_add_right]
    dsimp only
    rw [hAdj, hIn]
    constructor <;> intro hle <;> linarith

  have hPullbackCell_eq : ∀ (M : R3 →ᵃ[ℝ] R3) (H : PolyCell3),
      polyCellSet (H.map (pullbackPlane3 M)) = M ⁻¹' polyCellSet H := by
    intro M H
    ext x
    simp only [polyCellSet, List.mem_map, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hx p hp
      exact (hPullbackPlane_iff M p x).mp (hx (pullbackPlane3 M p) ⟨p, hp, rfl⟩)
    · rintro hx _ ⟨p, hp, rfl⟩
      exact (hPullbackPlane_iff M p x).mpr (hx p hp)

  have hAppendCell_eq : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    simp only [polyCellSet, List.mem_append, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

  have hBoxCell_eq : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInner3, hmk0, hmk1, hmk2, closedBox3, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb0, ha0, hb1, ha1, hb2, ha2⟩
      refine hFin3 ?_ ?_ ?_ <;> exact ⟨by linarith, by linarith⟩
    · intro hx
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

  have hOpenBox_isOpen : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, {x : R3 | a i < x i ∧ x i < b i} := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)

  have hBox_int_eq : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b := by
    intro a b _hab
    apply Set.Subset.antisymm
    · intro x hx
      rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball_int⟩
      have hball : Metric.ball x ε ⊆ closedBox3 a b := hball_int.trans interior_subset
      have hε2_pos : 0 < ε / 2 := by linarith
      have hStep : ∀ (e : R3), ‖e‖ = 1 → x + (ε / 2) • e ∈ closedBox3 a b ∧
          x - (ε / 2) • e ∈ closedBox3 a b := by
        intro e he
        have hd1 : dist (x + (ε / 2) • e) x < ε := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε2_pos.le, he]
          linarith
        have hd2 : dist (x - (ε / 2) • e) x < ε := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hε2_pos.le, he]
          linarith
        exact ⟨hball (Metric.mem_ball.mpr hd1), hball (Metric.mem_ball.mpr hd2)⟩
      rcases hStep (BraidClosure.mkR3 1 0 0) hNorm_e0 with ⟨hp0, hm0⟩
      rcases hStep (BraidClosure.mkR3 0 1 0) hNorm_e1 with ⟨hp1, hm1⟩
      rcases hStep (BraidClosure.mkR3 0 0 1) hNorm_e2 with ⟨hp2, hm2⟩
      refine hFin3 ?_ ?_ ?_
      · have h_hi := (hp0 0).2; have h_lo := (hm0 0).1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmk0] at h_hi h_lo
        exact ⟨by linarith, by linarith⟩
      · have h_hi := (hp1 1).2; have h_lo := (hm1 1).1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmk1] at h_hi h_lo
        exact ⟨by linarith, by linarith⟩
      · have h_hi := (hp2 2).2; have h_lo := (hm2 2).1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmk2] at h_hi h_lo
        exact ⟨by linarith, by linarith⟩
    · refine interior_maximal ?_ (hOpenBox_isOpen a b)
      intro x hx i
      exact ⟨(hx i).1.le, (hx i).2.le⟩

  have hBox_sub_closure : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      closedBox3 a b ⊆ closure (openBox3 a b) := by
    intro a b hab x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c : R3 := (1 / 2 : ℝ) • (a + b)
    have hc_open : c ∈ openBox3 a b := by
      intro i
      have hi := hab i
      simp only [c, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      exact ⟨by linarith, by linarith⟩
    let D : ℝ := 2 * (‖x - c‖ + 1)
    have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg (x - c)]
    let t : ℝ := min (1 / 2) (ε / D)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hD_pos)
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_div : t ≤ ε / D := min_le_right _ _
    have h1t_pos : 0 < 1 - t := by linarith
    let y : R3 := (1 - t) • x + t • c
    refine ⟨y, ?_, ?_⟩
    · intro i
      rcases hx i with ⟨hx_lo, hx_hi⟩
      rcases hc_open i with ⟨hc_lo, hc_hi⟩
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · have hmul1 : (1 - t) * a i ≤ (1 - t) * x i := mul_le_mul_of_nonneg_left hx_lo h1t_pos.le
        have hmul2 : t * a i < t * c i := mul_lt_mul_of_pos_left hc_lo ht_pos
        linarith
      · have hmul1 : (1 - t) * x i ≤ (1 - t) * b i := mul_le_mul_of_nonneg_left hx_hi h1t_pos.le
        have hmul2 : t * c i < t * b i := mul_lt_mul_of_pos_left hc_hi ht_pos
        linarith
    · have hxy : x - y = t • (x - c) := by
        ext i; simp only [y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [dist_eq_norm, hxy, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hle1 : t * ‖x - c‖ ≤ (ε / D) * ‖x - c‖ :=
        mul_le_mul_of_nonneg_right ht_div (norm_nonneg _)
      have hlt2 : (ε / D) * ‖x - c‖ < (ε / D) * D := by
        apply mul_lt_mul_of_pos_left _ (div_pos hε hD_pos)
        dsimp [D]; linarith [norm_nonneg (x - c)]
      have hcancel : (ε / D) * D = ε := div_mul_cancel₀ ε (ne_of_gt hD_pos)
      linarith

  
  let L_A : R3 →ₗ[ℝ] R3 := stdUnfold_mkLin3 1 0 0 0 (a₁₁ : ℝ) (a₁₂ : ℝ) 0 (a₂₁ : ℝ) (a₂₂ : ℝ)
  let L_B : R3 →ₗ[ℝ] R3 := stdUnfold_mkLin3 1 0 0 0 (b₁₁ : ℝ) (b₁₂ : ℝ) 0 (b₂₁ : ℝ) (b₂₂ : ℝ)
  have hAB11_R : (a₁₁ : ℝ) * (b₁₁ : ℝ) + (a₁₂ : ℝ) * (b₂₁ : ℝ) = 1 := by exact_mod_cast hAB11
  have hAB12_R : (a₁₁ : ℝ) * (b₁₂ : ℝ) + (a₁₂ : ℝ) * (b₂₂ : ℝ) = 0 := by exact_mod_cast hAB12
  have hAB21_R : (a₂₁ : ℝ) * (b₁₁ : ℝ) + (a₂₂ : ℝ) * (b₂₁ : ℝ) = 0 := by exact_mod_cast hAB21
  have hAB22_R : (a₂₁ : ℝ) * (b₁₂ : ℝ) + (a₂₂ : ℝ) * (b₂₂ : ℝ) = 1 := by exact_mod_cast hAB22
  have hBA11_R : (b₁₁ : ℝ) * (a₁₁ : ℝ) + (b₁₂ : ℝ) * (a₂₁ : ℝ) = 1 := by exact_mod_cast hBA11
  have hBA12_R : (b₁₁ : ℝ) * (a₁₂ : ℝ) + (b₁₂ : ℝ) * (a₂₂ : ℝ) = 0 := by exact_mod_cast hBA12
  have hBA21_R : (b₂₁ : ℝ) * (a₁₁ : ℝ) + (b₂₂ : ℝ) * (a₂₁ : ℝ) = 0 := by exact_mod_cast hBA21
  have hBA22_R : (b₂₁ : ℝ) * (a₁₂ : ℝ) + (b₂₂ : ℝ) * (a₂₂ : ℝ) = 1 := by exact_mod_cast hBA22

  have hLB_LA : ∀ x : R3, L_B (L_A x) = x := by
    intro x
    ext i; fin_cases i
    · simp [L_A, L_B, stdUnfold_mkLin3, BraidClosure.mkR3]
    · simp only [L_A, L_B, stdUnfold_mkLin3]
      calc 0 * (1 * x 0 + 0 * x 1 + 0 * x 2) +
          (b₁₁ : ℝ) * (0 * x 0 + (a₁₁ : ℝ) * x 1 + (a₁₂ : ℝ) * x 2) +
          (b₁₂ : ℝ) * (0 * x 0 + (a₂₁ : ℝ) * x 1 + (a₂₂ : ℝ) * x 2)
          = ((b₁₁ : ℝ) * (a₁₁ : ℝ) + (b₁₂ : ℝ) * (a₂₁ : ℝ)) * x 1 +
            ((b₁₁ : ℝ) * (a₁₂ : ℝ) + (b₁₂ : ℝ) * (a₂₂ : ℝ)) * x 2 := by ring
        _ = x 1 := by rw [hBA11_R, hBA12_R]; ring
    · simp only [L_A, L_B, stdUnfold_mkLin3]
      calc 0 * (1 * x 0 + 0 * x 1 + 0 * x 2) +
          (b₂₁ : ℝ) * (0 * x 0 + (a₁₁ : ℝ) * x 1 + (a₁₂ : ℝ) * x 2) +
          (b₂₂ : ℝ) * (0 * x 0 + (a₂₁ : ℝ) * x 1 + (a₂₂ : ℝ) * x 2)
          = ((b₂₁ : ℝ) * (a₁₁ : ℝ) + (b₂₂ : ℝ) * (a₂₁ : ℝ)) * x 1 +
            ((b₂₁ : ℝ) * (a₁₂ : ℝ) + (b₂₂ : ℝ) * (a₂₂ : ℝ)) * x 2 := by ring
        _ = x 2 := by rw [hBA21_R, hBA22_R]; ring

  have hLA_LB : ∀ y : R3, L_A (L_B y) = y := by
    intro y
    ext i; fin_cases i
    · simp [L_A, L_B, stdUnfold_mkLin3, BraidClosure.mkR3]
    · simp only [L_A, L_B, stdUnfold_mkLin3]
      calc 0 * (1 * y 0 + 0 * y 1 + 0 * y 2) +
          (a₁₁ : ℝ) * (0 * y 0 + (b₁₁ : ℝ) * y 1 + (b₁₂ : ℝ) * y 2) +
          (a₁₂ : ℝ) * (0 * y 0 + (b₂₁ : ℝ) * y 1 + (b₂₂ : ℝ) * y 2)
          = ((a₁₁ : ℝ) * (b₁₁ : ℝ) + (a₁₂ : ℝ) * (b₂₁ : ℝ)) * y 1 +
            ((a₁₁ : ℝ) * (b₁₂ : ℝ) + (a₁₂ : ℝ) * (b₂₂ : ℝ)) * y 2 := by ring
        _ = y 1 := by rw [hAB11_R, hAB12_R]; ring
    · simp only [L_A, L_B, stdUnfold_mkLin3]
      calc 0 * (1 * y 0 + 0 * y 1 + 0 * y 2) +
          (a₂₁ : ℝ) * (0 * y 0 + (b₁₁ : ℝ) * y 1 + (b₁₂ : ℝ) * y 2) +
          (a₂₂ : ℝ) * (0 * y 0 + (b₂₁ : ℝ) * y 1 + (b₂₂ : ℝ) * y 2)
          = ((a₂₁ : ℝ) * (b₁₁ : ℝ) + (a₂₂ : ℝ) * (b₂₁ : ℝ)) * y 1 +
            ((a₂₁ : ℝ) * (b₁₂ : ℝ) + (a₂₂ : ℝ) * (b₂₂ : ℝ)) * y 2 := by ring
        _ = y 2 := by rw [hAB21_R, hAB22_R]; ring

  let S_aff : ℤ → ℤ → (R3 →ᵃ[ℝ] R3) := fun k ℓ =>
    L_A.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 0 (-(k : ℝ)) (-(ℓ : ℝ)))
  let S_inv : ℤ → ℤ → (R3 →ᵃ[ℝ] R3) := fun k ℓ =>
    L_B.toAffineMap + AffineMap.const ℝ R3 (L_B (BraidClosure.mkR3 0 (k : ℝ) (ℓ : ℝ)))

  have hS_eval : ∀ (k ℓ : ℤ) (x : R3),
      S_aff k ℓ x = BraidClosure.mkR3 (x 0)
        ((a₁₁ : ℝ) * x 1 + (a₁₂ : ℝ) * x 2 - (k : ℝ))
        ((a₂₁ : ℝ) * x 1 + (a₂₂ : ℝ) * x 2 - (ℓ : ℝ)) := by
    intro k ℓ x
    ext i; fin_cases i <;>
      simp [S_aff, L_A, stdUnfold_mkLin3, BraidClosure.mkR3, PiLp.add_apply] <;> ring

  let hS_homeo : ∀ k ℓ : ℤ, R3 ≃ₜ R3 := fun k ℓ =>
    { toFun := S_aff k ℓ
      invFun := S_inv k ℓ
      left_inv := fun x => by
        change L_B (L_A x + BraidClosure.mkR3 0 (-(k : ℝ)) (-(ℓ : ℝ))) +
          L_B (BraidClosure.mkR3 0 (k : ℝ) (ℓ : ℝ)) = x
        rw [map_add, hLB_LA, add_assoc, ← map_add]
        have hzero : BraidClosure.mkR3 0 (-(k : ℝ)) (-(ℓ : ℝ)) +
            BraidClosure.mkR3 0 (k : ℝ) (ℓ : ℝ) = 0 := by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
        rw [hzero, map_zero, add_zero]
      right_inv := fun y => by
        change L_A (L_B y + L_B (BraidClosure.mkR3 0 (k : ℝ) (ℓ : ℝ))) +
          BraidClosure.mkR3 0 (-(k : ℝ)) (-(ℓ : ℝ)) = y
        rw [map_add, hLA_LB, hLA_LB, add_assoc]
        have hzero : BraidClosure.mkR3 0 (k : ℝ) (ℓ : ℝ) +
            BraidClosure.mkR3 0 (-(k : ℝ)) (-(ℓ : ℝ)) = 0 := by
          ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
        rw [hzero, add_zero]
      continuous_toFun := (S_aff k ℓ).continuous_of_finiteDimensional
      continuous_invFun := (S_inv k ℓ).continuous_of_finiteDimensional }

  have hChart_S : ∀ (k ℓ : ℤ) (x : R3),
      (g'₁_slab_inv ∘ torus3Proj) x = (g₁_slab_inv ∘ torus3Proj) (S_aff k ℓ x) := by
    intro k ℓ x
    dsimp [g'₁_slab_inv, α_A]
    rw [hEndo_proj a₁₁ a₁₂ a₂₁ a₂₂ k ℓ x, hS_eval]

  have hSliceBox : ∀ (s_lo s_hi : ℝ),
      s_lo < s_hi →
      let B_box := closedBox3 (BraidClosure.mkR3 s_lo (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 s_hi (1 / 2) (1 / 2))
      IsZHChartPAOn B_box (g₁_slab_inv ∘ torus3Proj) →
      ContinuousOn (g'₁_slab_inv ∘ torus3Proj) B_box →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition B_box cells' ∧
        (∀ H' ∈ cells', ∃ A' : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ),
          Set.EqOn (g'₁_slab_inv ∘ torus3Proj) A' (polyCellSet H')) ∧
        (∀ H' ∈ cells', ∃ q₁ q₂ : Bool,
          polyCellSet H' ⊆ closedBox3
            (BraidClosure.mkR3 s_lo (if q₁ then 0 else -(1 / 2 : ℝ)) (if q₂ then 0 else -(1 / 2 : ℝ)))
            (BraidClosure.mkR3 s_hi (if q₁ then (1 / 2 : ℝ) else 0) (if q₂ then (1 / 2 : ℝ) else 0))) := by
    intro s_lo s_hi hs_lt B_box hPA_old _hCont_new
    rcases hPA_old with ⟨_, cells, hPart, hAff⟩
    let quadList : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
    have hNodup_quad : quadList.Nodup := by decide
    have hMem_quad : ∀ q : Bool × Bool, q ∈ quadList := by
      rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [quadList]
    let qLo : Bool × Bool → R3 := fun q =>
      BraidClosure.mkR3 s_lo (if q.1 then 0 else -(1 / 2 : ℝ)) (if q.2 then 0 else -(1 / 2 : ℝ))
    let qHi : Bool × Bool → R3 := fun q =>
      BraidClosure.mkR3 s_hi (if q.1 then (1 / 2 : ℝ) else 0) (if q.2 then (1 / 2 : ℝ) else 0)
    have hq_lt : ∀ q : Bool × Bool, ∀ i : Fin 3, (qLo q) i < (qHi q) i := by
      rintro ⟨b₁, b₂⟩
      refine hFin3 ?_ ?_ ?_
      · simpa [qLo, qHi, hmk0] using hs_lt
      · cases b₁ <;> simp [qLo, qHi, hmk1]
      · cases b₂ <;> simp [qLo, qHi, hmk2]
    have hBox_lt : ∀ i : Fin 3,
        (BraidClosure.mkR3 s_lo (-1 / 2) (-1 / 2)) i <
        (BraidClosure.mkR3 s_hi (1 / 2) (1 / 2)) i := by
      refine hFin3 ?_ ?_ ?_
      · simpa [hmk0] using hs_lt
      · simp [hmk1]; norm_num
      · simp [hmk2]; norm_num
    have hInt_Bbox : interior B_box = openBox3
        (BraidClosure.mkR3 s_lo (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 s_hi (1 / 2) (1 / 2)) := hBox_int_eq _ _ hBox_lt
    have hQuad_sub_Bbox : ∀ q : Bool × Bool, closedBox3 (qLo q) (qHi q) ⊆ B_box := by
      rintro ⟨b₁, b₂⟩ x hx
      refine hFin3 ?_ ?_ ?_
      · have hxi := hx 0; simpa [qLo, qHi, hmk0] using hxi
      · have hxi := hx 1
        cases b₁ <;> simp only [qLo, qHi, hmk1, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;>
          exact ⟨by linarith, by linarith⟩
      · have hxi := hx 2
        cases b₂ <;> simp only [qLo, qHi, hmk2, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;>
          exact ⟨by linarith, by linarith⟩
    have hBbox_sub_quads : ∀ x ∈ B_box,
        ∃ q ∈ quadList, x ∈ closedBox3 (qLo q) (qHi q) := by
      intro x hx
      let q : Bool × Bool := (decide (0 ≤ x 1), decide (0 ≤ x 2))
      refine ⟨q, hMem_quad q, ?_⟩
      refine hFin3 ?_ ?_ ?_
      · have hxi := hx 0; simpa [qLo, qHi, hmk0] using hxi
      · have hxi := hx 1
        simp only [hmk1] at hxi
        simp only [q, qLo, qHi, hmk1, decide_eq_true_eq]
        by_cases h1 : (0 : ℝ) ≤ x 1
        · simp only [h1, ↓reduceIte]; exact ⟨trivial, hxi.2⟩
        · simp only [h1, ↓reduceIte]; exact ⟨by linarith [hxi.1], by linarith⟩
      · have hxi := hx 2
        simp only [hmk2] at hxi
        simp only [q, qLo, qHi, hmk2, decide_eq_true_eq]
        by_cases h2 : (0 : ℝ) ≤ x 2
        · simp only [h2, ↓reduceIte]; exact ⟨trivial, hxi.2⟩
        · simp only [h2, ↓reduceIte]; exact ⟨by linarith [hxi.1], by linarith⟩

    let M_Z : ℤ := |a₁₁| + |a₁₂| + |a₂₁| + |a₂₂| + 1
    have hMZ_nn : 0 ≤ M_Z := by dsimp [M_Z]; positivity
    let M_A : ℕ := M_Z.toNat
    have hMA_int : (M_A : ℤ) = M_Z := Int.toNat_of_nonneg hMZ_nn
    have hMA_real : (M_A : ℝ) = |(a₁₁ : ℝ)| + |(a₁₂ : ℝ)| + |(a₂₁ : ℝ)| + |(a₂₂ : ℝ)| + 1 := by
      have hcast : ((M_A : ℤ) : ℝ) = (M_Z : ℝ) := congrArg Int.cast hMA_int
      simpa [M_Z] using hcast

    let zRange : List ℤ := (List.range (2 * M_A + 1)).map (fun m : ℕ => (m : ℤ) - (M_A : ℤ))
    have hNodup_zRange : zRange.Nodup :=
      List.nodup_range.map (fun m₁ m₂ h => by omega)
    have hMem_zRange : ∀ k : ℤ, -(M_A : ℤ) ≤ k → k ≤ (M_A : ℤ) → k ∈ zRange := by
      intro k hk_lo hk_hi
      refine List.mem_map.mpr ⟨(k + (M_A : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩

    let Idx := (Bool × Bool) × (ℤ × ℤ) × Fin cells.length
    let allIndices : List Idx :=
      quadList.flatMap (fun q =>
        zRange.flatMap (fun k =>
          zRange.flatMap (fun ℓ =>
            (List.finRange cells.length).map (fun i_H => (q, (k, ℓ), i_H)))))

    have hNodup_all : allIndices.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun q _ => ?_, hNodup_quad.imp fun {q₁ q₂} hne x hx1 hx2 => ?_⟩
      · refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, hNodup_zRange.imp fun {k₁ k₂} hne x hx1 hx2 => ?_⟩
        · refine List.nodup_flatMap.mpr ⟨fun ℓ _ => ?_, hNodup_zRange.imp fun {ℓ₁ ℓ₂} hne x hx1 hx2 => ?_⟩
          · exact (List.nodup_finRange cells.length).map (fun i₁ i₂ h => by injection h with _ h2; injection h2)
          · rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hx2 with ⟨_, _, hEq⟩
            injection hEq with _ h2; injection h2 with h21 _; injection h21 with _ hℓ
            exact hne hℓ.symm
        · rcases List.mem_flatMap.mp hx1 with ⟨_, _, hx1'⟩
          rcases List.mem_map.mp hx1' with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2'⟩
          rcases List.mem_map.mp hx2' with ⟨_, _, hEq⟩
          injection hEq with _ h2; injection h2 with h21 _; injection h21 with hk _
          exact hne hk.symm
      · rcases List.mem_flatMap.mp hx1 with ⟨_, _, hx1a⟩
        rcases List.mem_flatMap.mp hx1a with ⟨_, _, hx1b⟩
        rcases List.mem_map.mp hx1b with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hx2 with ⟨_, _, hx2a⟩
        rcases List.mem_flatMap.mp hx2a with ⟨_, _, hx2b⟩
        rcases List.mem_map.mp hx2b with ⟨_, _, hEq⟩
        injection hEq with hq _
        exact hne hq.symm

    let candCell : Idx → PolyCell3 := fun idx =>
      boxPolyCell (qLo idx.1) (qHi idx.1) ++
        (cells[idx.2.2.val]'idx.2.2.isLt).map (pullbackPlane3 (S_aff idx.2.1.1 idx.2.1.2))

    have hCandSet_eq : ∀ idx : Idx,
        polyCellSet (candCell idx) =
          closedBox3 (qLo idx.1) (qHi idx.1) ∩
            (S_aff idx.2.1.1 idx.2.1.2) ⁻¹' polyCellSet (cells[idx.2.2.val]'idx.2.2.isLt) := by
      intro idx
      dsimp only [candCell]
      rw [hAppendCell_eq, hBoxCell_eq, hPullbackCell_eq]

    have hCandInt_eq : ∀ idx : Idx,
        interior (polyCellSet (candCell idx)) =
          openBox3 (qLo idx.1) (qHi idx.1) ∩
            (S_aff idx.2.1.1 idx.2.1.2) ⁻¹' interior (polyCellSet (cells[idx.2.2.val]'idx.2.2.isLt)) := by
      intro idx
      rw [hCandSet_eq, interior_inter, hBox_int_eq _ _ (hq_lt idx.1)]
      congr 1
      exact ((hS_homeo idx.2.1.1 idx.2.1.2).preimage_interior
        (polyCellSet (cells[idx.2.2.val]'idx.2.2.isLt))).symm

    have hCell_sub_Bbox : ∀ i_H : Fin cells.length,
        polyCellSet (cells[i_H.val]'i_H.isLt) ⊆ B_box := by
      intro i_H y hy
      rw [hPart.2.2]
      exact ⟨cells[i_H.val]'i_H.isLt, List.getElem_mem _, hy⟩

    have hDisj_cand : ∀ idx₁ idx₂ : Idx, idx₁ ≠ idx₂ →
        Disjoint (interior (polyCellSet (candCell idx₁)))
                 (interior (polyCellSet (candCell idx₂))) := by
      rintro ⟨q₁, ⟨k₁, ℓ₁⟩, i₁⟩ ⟨q₂, ⟨k₂, ℓ₂⟩, i₂⟩ hne
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [hCandInt_eq] at hx1 hx2
      have hq_eq : q₁ = q₂ := by
        rcases q₁ with ⟨b₁₁', b₁₂'⟩; rcases q₂ with ⟨b₂₁', b₂₂'⟩
        have hb1 : b₁₁' = b₂₁' := by
          have h1a := hx1.1 1; have h1b := hx2.1 1
          cases b₁₁' <;> cases b₂₁'
          · rfl
          · simp only [qLo, qHi, hmk1, Bool.false_eq_true, ↓reduceIte] at h1a h1b; linarith
          · simp only [qLo, qHi, hmk1, Bool.false_eq_true, ↓reduceIte] at h1a h1b; linarith
          · rfl
        have hb2 : b₁₂' = b₂₂' := by
          have h2a := hx1.1 2; have h2b := hx2.1 2
          cases b₁₂' <;> cases b₂₂'
          · rfl
          · simp only [qLo, qHi, hmk2, Bool.false_eq_true, ↓reduceIte] at h2a h2b; linarith
          · simp only [qLo, qHi, hmk2, Bool.false_eq_true, ↓reduceIte] at h2a h2b; linarith
          · rfl
        rw [hb1, hb2]
      have hS1_open : S_aff k₁ ℓ₁ x ∈ openBox3
          (BraidClosure.mkR3 s_lo (-1 / 2) (-1 / 2))
          (BraidClosure.mkR3 s_hi (1 / 2) (1 / 2)) := by
        rw [← hInt_Bbox]
        exact interior_mono (hCell_sub_Bbox i₁) hx1.2
      have hS2_open : S_aff k₂ ℓ₂ x ∈ openBox3
          (BraidClosure.mkR3 s_lo (-1 / 2) (-1 / 2))
          (BraidClosure.mkR3 s_hi (1 / 2) (1 / 2)) := by
        rw [← hInt_Bbox]
        exact interior_mono (hCell_sub_Bbox i₂) hx2.2
      have hk_eq : k₁ = k₂ := by
        have hc1 := hS1_open 1; have hc2 := hS2_open 1
        rw [hS_eval] at hc1 hc2
        simp only [hmk1] at hc1 hc2
        have hlo : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; linarith
        have hhi : ((k₁ - k₂ : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
        have hlo' : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast hlo
        have hhi' : k₁ - k₂ < (1 : ℤ) := by exact_mod_cast hhi
        omega
      have hℓ_eq : ℓ₁ = ℓ₂ := by
        have hc1 := hS1_open 2; have hc2 := hS2_open 2
        rw [hS_eval] at hc1 hc2
        simp only [hmk2] at hc1 hc2
        have hlo : (-1 : ℝ) < ((ℓ₁ - ℓ₂ : ℤ) : ℝ) := by push_cast; linarith
        have hhi : ((ℓ₁ - ℓ₂ : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith
        have hlo' : (-1 : ℤ) < ℓ₁ - ℓ₂ := by exact_mod_cast hlo
        have hhi' : ℓ₁ - ℓ₂ < (1 : ℤ) := by exact_mod_cast hhi
        omega
      subst hq_eq; subst hk_eq; subst hℓ_eq
      have hi_ne : i₁ ≠ i₂ := fun hi => hne (by rw [hi])
      exact Set.disjoint_left.mp (hPart.2.1 i₁ i₂ hi_ne) hx1.2 hx2.2

    let isAct : Idx → Bool := fun idx =>
      @decide (interior (polyCellSet (candCell idx))).Nonempty (Classical.propDecidable _)
    let activeIndices : List Idx := allIndices.filter isAct
    let badIndices : List Idx := allIndices.filter (fun idx => !isAct idx)
    let cells' : List PolyCell3 := activeIndices.map candCell

    have hNodup_act : activeIndices.Nodup := hNodup_all.filter isAct

    refine ⟨cells', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨idx, hidx, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hidx).2
    · intro i j hij
      have hi_lt : i.val < activeIndices.length := by simpa [cells'] using i.isLt
      have hj_lt : j.val < activeIndices.length := by simpa [cells'] using j.isLt
      have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
      have hne_idx : activeIndices[i.val]'hi_lt ≠ activeIndices[j.val]'hj_lt := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hNodup_act i.val j.val hi_lt hj_lt hlt
        · exact Ne.symm (List.pairwise_iff_getElem.mp hNodup_act j.val i.val hj_lt hi_lt hgt)
      have hget_i : cells'[i] = candCell (activeIndices[i.val]'hi_lt) := by simp [cells']
      have hget_j : cells'[j] = candCell (activeIndices[j.val]'hj_lt) := by simp [cells']
      change Disjoint (interior (polyCellSet cells'[i])) (interior (polyCellSet cells'[j]))
      rw [hget_i, hget_j]
      exact hDisj_cand _ _ hne_idx
    · let G : Set R3 := {x : R3 | ∃ H' ∈ cells', x ∈ polyCellSet H'}
      let E : Set R3 := {x : R3 | ∃ H' ∈ badIndices.map candCell, x ∈ polyCellSet H'}
      have hCl_G : IsClosed G := hClosed_unionCells cells'
      have hBad_emp : ∀ H' ∈ badIndices.map candCell, interior (polyCellSet H') = ∅ := by
        intro H' hH'
        rcases List.mem_map.mp hH' with ⟨idx, hidx, rfl⟩
        have hb : (!isAct idx) = true := (List.mem_filter.mp hidx).2
        have hnot : ¬ (interior (polyCellSet (candCell idx))).Nonempty := by
          intro hne
          have ht : isAct idx = true := decide_eq_true hne
          rw [ht] at hb; simp at hb
        exact Set.not_nonempty_iff_eq_empty.mp hnot
      have hInt_E : interior E = ∅ := (hNowhereDense_unionCells _ hBad_emp).2
      apply Set.Subset.antisymm
      · intro x hx
        rcases hBbox_sub_quads x hx with ⟨q, hq_mem, hxq⟩
        have hOpen_sub_GE : openBox3 (qLo q) (qHi q) ⊆ G ∪ E := by
          intro y hy
          have hyB : y ∈ B_box :=
            hQuad_sub_Bbox q (fun i => ⟨(hy i).1.le, (hy i).2.le⟩)
          have hy1_abs : |y 1| ≤ 1 / 2 := by
            have h1 := hyB 1; simp only [hmk1] at h1; exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hy2_abs : |y 2| ≤ 1 / 2 := by
            have h2 := hyB 2; simp only [hmk2] at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
          let r₁ : ℝ := (a₁₁ : ℝ) * y 1 + (a₁₂ : ℝ) * y 2
          let r₂ : ℝ := (a₂₁ : ℝ) * y 1 + (a₂₂ : ℝ) * y 2
          have hr₁_abs : |r₁| ≤ (M_A : ℝ) - 1 := by
            have htri : |r₁| ≤ |(a₁₁ : ℝ)| * |y 1| + |(a₁₂ : ℝ)| * |y 2| := by
              dsimp [r₁]
              exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            nlinarith [abs_nonneg (a₁₁ : ℝ), abs_nonneg (a₁₂ : ℝ),
              abs_nonneg (a₂₁ : ℝ), abs_nonneg (a₂₂ : ℝ), hMA_real]
          have hr₂_abs : |r₂| ≤ (M_A : ℝ) - 1 := by
            have htri : |r₂| ≤ |(a₂₁ : ℝ)| * |y 1| + |(a₂₂ : ℝ)| * |y 2| := by
              dsimp [r₂]
              exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            nlinarith [abs_nonneg (a₁₁ : ℝ), abs_nonneg (a₁₂ : ℝ),
              abs_nonneg (a₂₁ : ℝ), abs_nonneg (a₂₂ : ℝ), hMA_real]
          let k : ℤ := Int.floor (r₁ + 1 / 2)
          let ℓ : ℤ := Int.floor (r₂ + 1 / 2)
          have hk_mem : k ∈ zRange := by
            have h1 := Int.floor_le (r₁ + 1 / 2)
            have h2 := Int.lt_floor_add_one (r₁ + 1 / 2)
            rcases abs_le.mp hr₁_abs with ⟨hr_lo, hr_hi⟩
            have hk_lo_R : (-(M_A : ℤ) - 1 : ℝ) < (k : ℝ) := by push_cast; linarith
            have hk_hi_R : (k : ℝ) < ((M_A : ℤ) + 1 : ℝ) := by push_cast; linarith
            have hk_lo_Z : -(M_A : ℤ) - 1 < k := by exact_mod_cast hk_lo_R
            have hk_hi_Z : k < (M_A : ℤ) + 1 := by exact_mod_cast hk_hi_R
            exact hMem_zRange k (by omega) (by omega)
          have hℓ_mem : ℓ ∈ zRange := by
            have h1 := Int.floor_le (r₂ + 1 / 2)
            have h2 := Int.lt_floor_add_one (r₂ + 1 / 2)
            rcases abs_le.mp hr₂_abs with ⟨hr_lo, hr_hi⟩
            have hℓ_lo_R : (-(M_A : ℤ) - 1 : ℝ) < (ℓ : ℝ) := by push_cast; linarith
            have hℓ_hi_R : (ℓ : ℝ) < ((M_A : ℤ) + 1 : ℝ) := by push_cast; linarith
            have hℓ_lo_Z : -(M_A : ℤ) - 1 < ℓ := by exact_mod_cast hℓ_lo_R
            have hℓ_hi_Z : ℓ < (M_A : ℤ) + 1 := by exact_mod_cast hℓ_hi_R
            exact hMem_zRange ℓ (by omega) (by omega)
          have hSy_Bbox : S_aff k ℓ y ∈ B_box := by
            refine hFin3 ?_ ?_ ?_
            · rw [hS_eval]; simpa [hmk0] using hyB 0
            · rw [hS_eval]; simp only [hmk1]
              rcases abs_le.mp (hCenter_abs r₁) with ⟨hlo, hhi⟩
              exact ⟨by linarith, by linarith⟩
            · rw [hS_eval]; simp only [hmk2]
              rcases abs_le.mp (hCenter_abs r₂) with ⟨hlo, hhi⟩
              exact ⟨by linarith, by linarith⟩
          have hSy_ex : ∃ H ∈ cells, S_aff k ℓ y ∈ polyCellSet H := by
            rw [hPart.2.2] at hSy_Bbox; exact hSy_Bbox
          rcases hSy_ex with ⟨H, hH_mem, hSy_H⟩
          rcases List.mem_iff_getElem.mp hH_mem with ⟨m_idx, hm_lt, rfl⟩
          let i_H : Fin cells.length := ⟨m_idx, hm_lt⟩
          let idx : Idx := (q, (k, ℓ), i_H)
          have hidx_all : idx ∈ allIndices :=
            List.mem_flatMap.mpr ⟨q, hq_mem, List.mem_flatMap.mpr ⟨k, hk_mem,
              List.mem_flatMap.mpr ⟨ℓ, hℓ_mem,
                List.mem_map.mpr ⟨i_H, List.mem_finRange i_H, rfl⟩⟩⟩⟩
          have hy_cand : y ∈ polyCellSet (candCell idx) := by
            rw [hCandSet_eq]
            exact ⟨fun i => ⟨(hy i).1.le, (hy i).2.le⟩, hSy_H⟩
          cases hact : isAct idx
          · right
            exact ⟨candCell idx, List.mem_map.mpr
              ⟨idx, List.mem_filter.mpr ⟨hidx_all, by simp [hact]⟩, rfl⟩, hy_cand⟩
          · left
            exact ⟨candCell idx, List.mem_map.mpr
              ⟨idx, List.mem_filter.mpr ⟨hidx_all, hact⟩, rfl⟩, hy_cand⟩
        have hOpen_sub_G : openBox3 (qLo q) (qHi q) ⊆ G := by
          intro y hy
          by_contra hyG
          have hSub_E : openBox3 (qLo q) (qHi q) \ G ⊆ interior E := by
            refine interior_maximal ?_ ((hOpenBox_isOpen _ _).sdiff hCl_G)
            intro z hz
            rcases hOpen_sub_GE hz.1 with hzG | hzE
            · exact False.elim (hz.2 hzG)
            · exact hzE
          rw [hInt_E] at hSub_E
          exact hSub_E ⟨hy, hyG⟩
        exact closure_minimal hOpen_sub_G hCl_G (hBox_sub_closure _ _ (hq_lt q) hxq)
      · rintro x ⟨H', hH', hxH'⟩
        rcases List.mem_map.mp hH' with ⟨idx, _, rfl⟩
        rw [hCandSet_eq] at hxH'
        exact hQuad_sub_Bbox idx.1 hxH'.1
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨idx, _, rfl⟩
      obtain ⟨A_H, hA_H⟩ := hAff (cells[idx.2.2.val]'idx.2.2.isLt) (List.getElem_mem _)
      refine ⟨A_H.comp (S_aff idx.2.1.1 idx.2.1.2), ?_⟩
      intro x hx
      rw [hCandSet_eq] at hx
      rw [hChart_S idx.2.1.1 idx.2.1.2 x]
      exact hA_H hx.2
    · intro H' hH'
      rcases List.mem_map.mp hH' with ⟨idx, _, rfl⟩
      refine ⟨idx.1.1, idx.1.2, ?_⟩
      intro x hx
      rw [hCandSet_eq] at hx
      exact hx.1

  have hSub_Bneg_cube : B_slab_neg ⊆ {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|} := by
    intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [hmk0, hmk1, hmk2] at h0 h1 h2
    refine ⟨hFin3 ?_ ?_ ?_, ?_⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hSub_Bpos_cube : B_slab_pos ⊆ {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|} := by
    intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [hmk0, hmk1, hmk2] at h0 h1 h2
    refine ⟨hFin3 ?_ ?_ ?_, ?_⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (by linarith)]; linarith

  have hMaps_proj_Bneg : Set.MapsTo torus3Proj B_slab_neg P₁ :=
    fun x hx => Set.mem_image_of_mem torus3Proj (hSub_Bneg_cube hx)
  have hMaps_proj_Bpos : Set.MapsTo torus3Proj B_slab_pos P₁ :=
    fun x hx => Set.mem_image_of_mem torus3Proj (hSub_Bpos_cube hx)

  have hCont_chart_neg : ContinuousOn (g'₁_slab_inv ∘ torus3Proj) B_slab_neg :=
    hCont_g'1inv.comp hCont_torus3Proj.continuousOn hMaps_proj_Bneg
  have hCont_chart_pos : ContinuousOn (g'₁_slab_inv ∘ torus3Proj) B_slab_pos :=
    hCont_g'1inv.comp hCont_torus3Proj.continuousOn hMaps_proj_Bpos

  obtain ⟨cells'_neg, hPart_neg, hAff_neg, hQuad_neg⟩ :=
    hSliceBox (-1 / 2) (-1 / 8) (by norm_num) hPA_neg hCont_chart_neg
  obtain ⟨cells'_pos, hPart_pos, hAff_pos, hQuad_pos⟩ :=
    hSliceBox (1 / 8) (1 / 2) (by norm_num) hPA_pos hCont_chart_pos

  have hPA'_neg : IsZHChartPAOn B_slab_neg (g'₁_slab_inv ∘ torus3Proj) :=
    ⟨hCont_chart_neg, cells'_neg, hPart_neg, hAff_neg⟩
  have hPA'_pos : IsZHChartPAOn B_slab_pos (g'₁_slab_inv ∘ torus3Proj) :=
    ⟨hCont_chart_pos, cells'_pos, hPart_pos, hAff_pos⟩

  
  let affFuncToPlane : (R3 →ᵃ[ℝ] ℝ) → R3 × ℝ := fun φ =>
    (BraidClosure.mkR3
      (φ.linear (BraidClosure.mkR3 1 0 0))
      (φ.linear (BraidClosure.mkR3 0 1 0))
      (φ.linear (BraidClosure.mkR3 0 0 1)),
     -(φ 0))
  have hAffToPlane_iff : ∀ (φ : R3 →ᵃ[ℝ] ℝ) (v : R3),
      inner ℝ (affFuncToPlane φ).1 v ≤ (affFuncToPlane φ).2 ↔ φ v ≤ 0 := by
    intro φ v
    have hv_basis : v = v 0 • BraidClosure.mkR3 1 0 0 +
        v 1 • BraidClosure.mkR3 0 1 0 + v 2 • BraidClosure.mkR3 0 0 1 := by
      ext i; fin_cases i <;>
        simp [BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
    have hφ_v : φ v = φ.linear v + φ 0 := by simpa [vadd_eq_add] using φ.map_vadd 0 v
    have hlin_v : φ.linear v = inner ℝ (affFuncToPlane φ).1 v := by
      conv_lhs => rw [hv_basis]
      rw [map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [affFuncToPlane]
      rw [hInner3, hmk0, hmk1, hmk2]
      ring
    dsimp only [affFuncToPlane]
    rw [hφ_v, hlin_v]
    constructor <;> intro hle <;> linarith

  let E_lin : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → (R3 →ₗ[ℝ] (Fin W₁₁.n → ℝ)) :=
    fun t_M =>
      let p₀ := ι₁ (Pi.single t_M.1 1)
      let p₁ := ι₁ (Pi.single t_M.2.1 1)
      let p₂ := ι₁ (Pi.single t_M.2.2.1 1)
      let p₃ := ι₁ (Pi.single t_M.2.2.2 1)
      { toFun := fun u => u 0 • (p₁ - p₀) + u 1 • (p₂ - p₀) + u 2 • (p₃ - p₀)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun r x => by
          ext i; simp only [PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
  let E_aff : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → (R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ)) :=
    fun t_M => (E_lin t_M).toAffineMap + AffineMap.const ℝ R3 (ι₁ (Pi.single t_M.1 1))
  have hE_aff_eq : ∀ (t_M : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) (u : R3),
      E_aff t_M u = ι₁ (zhStdTetEmbed M₁.n t_M u) := by
    intro t_M u
    change E_lin t_M u + ι₁ (Pi.single t_M.1 1) = ι₁ (zhStdTetEmbed M₁.n t_M u)
    unfold zhStdTetEmbed zhTetBaryComb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_smul]
    ext i
    simp only [E_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

  have hSideData : ∀ (s_lo s_hi s₀ : ℝ) (T_side : Set (Fin M₁.n → ℝ)) (cells'_side : List PolyCell3),
      let B_side := closedBox3 (BraidClosure.mkR3 s_lo (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 s_hi (1 / 2) (1 / 2))
      s_hi - s_lo < 1 →
      s_lo ≤ s₀ →
      s₀ ≤ s_hi →
      B_side ⊆ {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|} →
      ι₁ '' T_side ⊆ X₁ →
      g'₁_slab '' (ι₁ '' T_side) = torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = s₀} →
      IsPolyCellPartition B_side cells'_side →
      (∀ H' ∈ cells'_side, ∃ A' : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ),
        Set.EqOn (g'₁_slab_inv ∘ torus3Proj) A' (polyCellSet H')) →
      (∀ H' ∈ cells'_side, ∃ q₁ q₂ : Bool,
        polyCellSet H' ⊆ closedBox3
          (BraidClosure.mkR3 s_lo (if q₁ then 0 else -(1 / 2 : ℝ)) (if q₂ then 0 else -(1 / 2 : ℝ)))
          (BraidClosure.mkR3 s_hi (if q₁ then (1 / 2 : ℝ) else 0) (if q₂ then (1 / 2 : ℝ) else 0))) →
      ∃ (M_cell : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → PolyCell3 → PolyCell3)
        (B'_of : PolyCell3 → ((Fin W₁₁.n → ℝ) →ᵃ[ℝ] R3)),
        (∀ (t_M : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) (v : R3),
          E_aff t_M v ∈ ι₁ '' T_side →
          ∃ H' ∈ cells'_side, v ∈ polyCellSet (M_cell t_M H')) ∧
        (∀ (t_M : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) (H' : PolyCell3),
          H' ∈ cells'_side →
          ∀ v : R3, v ∈ polyCellSet (M_cell t_M H') →
            let x := B'_of H' (E_aff t_M v)
            torus3Proj x ∈ P₁ ∧ x 0 = s₀ ∧ g'₁_slab_inv (torus3Proj x) = E_aff t_M v) := by
    intro s_lo s_hi s₀ T_side cells'_side B_side hs_wid hs0_lo hs0_hi
      hBside_sub hTside_X1 hImg_side hPart_side hAff_side hQuad_side
    have hEx_AB : ∀ H' ∈ cells'_side,
        ∃ (A' : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ)) (B' : (Fin W₁₁.n → ℝ) →ᵃ[ℝ] R3),
          Set.EqOn (g'₁_slab_inv ∘ torus3Proj) A' (polyCellSet H') ∧
          (∀ x : R3, B' (A' x) = x) := by
      intro H' hH'
      obtain ⟨A', hA'_eq⟩ := hAff_side H' hH'
      obtain ⟨q₁, q₂, hH'_quad⟩ := hQuad_side H' hH'
      have hQuad_sub : closedBox3
          (BraidClosure.mkR3 s_lo (if q₁ then 0 else -(1 / 2 : ℝ)) (if q₂ then 0 else -(1 / 2 : ℝ)))
          (BraidClosure.mkR3 s_hi (if q₁ then (1 / 2 : ℝ) else 0) (if q₂ then (1 / 2 : ℝ) else 0)) ⊆
          B_side := by
        intro x hx
        refine hFin3 ?_ ?_ ?_
        · have hxi := hx 0; simpa [hmk0] using hxi
        · have hxi := hx 1
          cases q₁ <;> simp only [hmk1, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;> exact ⟨by linarith, by linarith⟩
        · have hxi := hx 2
          cases q₂ <;> simp only [hmk2, Bool.false_eq_true, ↓reduceIte] at hxi ⊢ <;> exact ⟨by linarith, by linarith⟩
      have hInj_A'_cell : Set.InjOn A' (polyCellSet H') := by
        intro x hx y hy hEqA
        have hx_P1 : torus3Proj x ∈ P₁ :=
          Set.mem_image_of_mem torus3Proj (hBside_sub (hQuad_sub (hH'_quad hx)))
        have hy_P1 : torus3Proj y ∈ P₁ :=
          Set.mem_image_of_mem torus3Proj (hBside_sub (hQuad_sub (hH'_quad hy)))
        have hEq_inv : g'₁_slab_inv (torus3Proj x) = g'₁_slab_inv (torus3Proj y) := by
          calc g'₁_slab_inv (torus3Proj x) = A' x := hA'_eq hx
            _ = A' y := hEqA
            _ = g'₁_slab_inv (torus3Proj y) := (hA'_eq hy).symm
        have hEq_proj : torus3Proj x = torus3Proj y := by
          calc torus3Proj x = g'₁_slab (g'₁_slab_inv (torus3Proj x)) := (hRight_g'1 _ hx_P1).symm
            _ = g'₁_slab (g'₁_slab_inv (torus3Proj y)) := by rw [hEq_inv]
            _ = torus3Proj y := hRight_g'1 _ hy_P1
        have hx_q := hH'_quad hx
        have hy_q := hH'_quad hy
        have hdiff_lt1 : ∀ i : Fin 3, |x i - y i| < 1 := by
          refine hFin3 ?_ ?_ ?_
          · have hxi := hx_q 0; have hyi := hy_q 0
            simp only [hmk0] at hxi hyi
            exact abs_lt.mpr ⟨by linarith, by linarith⟩
          · have hxi := hx_q 1; have hyi := hy_q 1
            cases q₁ <;> simp only [hmk1, Bool.false_eq_true, ↓reduceIte] at hxi hyi <;>
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
          · have hxi := hx_q 2; have hyi := hy_q 2
            cases q₂ <;> simp only [hmk2, Bool.false_eq_true, ↓reduceIte] at hxi hyi <;>
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hqi_eq : ∀ i : Fin 3, q1 (x i) = q1 (y i) := by
          refine hFin3 ?_ ?_ ?_
          · exact congrArg Prod.fst hEq_proj
          · exact congrArg (fun p : Torus3 => p.2.1) hEq_proj
          · exact congrArg (fun p : Torus3 => p.2.2) hEq_proj
        ext i
        have hq_zero : q1 (x i - y i) = 0 := by rw [hq1_sub, hqi_eq i, sub_self]
        rcases (hq1_zero_iff (x i - y i)).mp hq_zero with ⟨k, hk⟩
        have hlt_i := hdiff_lt1 i
        rw [← hk] at hlt_i
        rcases abs_lt.mp hlt_i with ⟨hk_lo, hk_hi⟩
        have hk_lo' : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using hk_lo)
        have hk_hi' : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using hk_hi)
        have hk0 : k = 0 := by omega
        rw [hk0, Int.cast_zero] at hk
        linarith
      obtain ⟨x₀, hx₀⟩ := hPart_side.1 H' hH'
      rcases Metric.isOpen_iff.mp isOpen_interior x₀ hx₀ with ⟨ε, hε, hball_int⟩
      have hball : Metric.ball x₀ ε ⊆ polyCellSet H' := hball_int.trans interior_subset
      have hInj_lin : Function.Injective A'.linear := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        have hv_lin : A'.linear v = 0 := hv
        by_contra hv_ne
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let t : ℝ := ε / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hε (mul_pos (by norm_num) hv_pos)
        have hx₀_mem : x₀ ∈ polyCellSet H' := hball (Metric.mem_ball_self hε)
        have hx₁_mem : x₀ + t • v ∈ polyCellSet H' := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          have hhalf : t * ‖v‖ = ε / 2 := by
            dsimp [t]; field_simp [ne_of_gt hv_pos]
          linarith
        have hA'_same : A' (x₀ + t • v) = A' x₀ := by
          have hmap := A'.map_vadd x₀ (t • v)
          simpa [vadd_eq_add, add_comm, hv_lin] using hmap
        have hEq_pts := hInj_A'_cell hx₁_mem hx₀_mem hA'_same
        have htv0 : t • v = 0 := by
          have hsub := congrArg (fun p => p - x₀) hEq_pts
          simpa using hsub
        rcases smul_eq_zero.mp htv0 with ht0 | hv0
        · linarith
        · exact hv_ne hv0
      obtain ⟨L_inv, hL_inv⟩ := A'.linear.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr hInj_lin)
      let B' : (Fin W₁₁.n → ℝ) →ᵃ[ℝ] R3 :=
        L_inv.toAffineMap + AffineMap.const ℝ (Fin W₁₁.n → ℝ) (- L_inv (A' 0))
      refine ⟨A', B', hA'_eq, fun x => ?_⟩
      change L_inv (A' x) + (- L_inv (A' 0)) = x
      have hAx : A' x = A'.linear x + A' 0 := by simpa [vadd_eq_add] using A'.map_vadd 0 x
      have hx_id : L_inv (A'.linear x) = x := LinearMap.congr_fun hL_inv x
      rw [hAx, map_add, hx_id]
      abel

    let A'_of : PolyCell3 → (R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ)) := fun H' =>
      if h : H' ∈ cells'_side then Classical.choose (hEx_AB H' h) else 0
    let B'_of : PolyCell3 → ((Fin W₁₁.n → ℝ) →ᵃ[ℝ] R3) := fun H' =>
      if h : H' ∈ cells'_side then
        Classical.choose (Classical.choose_spec (hEx_AB H' h))
      else 0
    have hAB_spec : ∀ H' (h : H' ∈ cells'_side),
        Set.EqOn (g'₁_slab_inv ∘ torus3Proj) (A'_of H') (polyCellSet H') ∧
        (∀ x : R3, B'_of H' (A'_of H' x) = x) := by
      intro H' h
      simp only [A'_of, B'_of, h, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hEx_AB H' h))

    let s0Planes : PolyCell3 :=
      [(BraidClosure.mkR3 1 0 0, s₀), (BraidClosure.mkR3 (-1) 0 0, -s₀)]
    let M_cell : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → PolyCell3 → PolyCell3 :=
      fun t_M H' =>
        let Z := E_aff t_M
        let Y := (B'_of H').comp Z
        let A' := A'_of H'
        ((H' ++ s0Planes).map (pullbackPlane3 Y)) ++
          ((List.finRange W₁₁.n).flatMap (fun i =>
            let φ_pos : R3 →ᵃ[ℝ] ℝ :=
              (LinearMap.proj i).toAffineMap.comp (A'.comp Y) +
              (- LinearMap.proj i).toAffineMap.comp Z
            let φ_neg : R3 →ᵃ[ℝ] ℝ :=
              (- LinearMap.proj i).toAffineMap.comp (A'.comp Y) +
              (LinearMap.proj i).toAffineMap.comp Z
            [affFuncToPlane φ_pos, affFuncToPlane φ_neg]))

    have hM_cell_iff : ∀ t_M H' (v : R3),
        v ∈ polyCellSet (M_cell t_M H') ↔
          (B'_of H' (E_aff t_M v) ∈ polyCellSet H' ∧
           (B'_of H' (E_aff t_M v)) 0 = s₀ ∧
           A'_of H' (B'_of H' (E_aff t_M v)) = E_aff t_M v) := by
      intro t_M H' v
      dsimp only [M_cell]
      rw [hAppendCell_eq, Set.mem_inter_iff, hPullbackCell_eq, Set.mem_preimage, hAppendCell_eq,
        Set.mem_inter_iff]
      have hs0_iff : B'_of H' (E_aff t_M v) ∈ polyCellSet s0Planes ↔
          (B'_of H' (E_aff t_M v)) 0 = s₀ := by
        simp only [s0Planes, polyCellSet, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hInner3, hmk0, hmk1, hmk2, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩; linarith
        · intro h; exact ⟨by linarith, by linarith⟩
      have hRange_iff : v ∈ polyCellSet ((List.finRange W₁₁.n).flatMap (fun i =>
          let φ_pos : R3 →ᵃ[ℝ] ℝ :=
            (LinearMap.proj i).toAffineMap.comp ((A'_of H').comp ((B'_of H').comp (E_aff t_M))) +
            (- LinearMap.proj i).toAffineMap.comp (E_aff t_M)
          let φ_neg : R3 →ᵃ[ℝ] ℝ :=
            (- LinearMap.proj i).toAffineMap.comp ((A'_of H').comp ((B'_of H').comp (E_aff t_M))) +
            (LinearMap.proj i).toAffineMap.comp (E_aff t_M)
          [affFuncToPlane φ_pos, affFuncToPlane φ_neg])) ↔
          A'_of H' (B'_of H' (E_aff t_M v)) = E_aff t_M v := by
        simp only [polyCellSet, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
        constructor
        · intro h
          ext i
          have hpos := (hAffToPlane_iff _ v).mp (h _ ⟨i, Or.inl rfl⟩)
          have hneg := (hAffToPlane_iff _ v).mp (h _ ⟨i, Or.inr rfl⟩)
          change (A'_of H' (B'_of H' (E_aff t_M v))) i + (- (E_aff t_M v i)) ≤ 0 at hpos
          change (- (A'_of H' (B'_of H' (E_aff t_M v)) i)) + (E_aff t_M v) i ≤ 0 at hneg
          linarith
        · rintro hEq p ⟨i, hp | hp⟩ <;> subst hp <;> rw [hAffToPlane_iff]
          · change (A'_of H' (B'_of H' (E_aff t_M v))) i + (- (E_aff t_M v i)) ≤ 0
            rw [hEq]; linarith
          · change (- (A'_of H' (B'_of H' (E_aff t_M v)) i)) + (E_aff t_M v) i ≤ 0
            rw [hEq]; linarith
      change (B'_of H' (E_aff t_M v) ∈ polyCellSet H' ∧
        B'_of H' (E_aff t_M v) ∈ polyCellSet s0Planes) ∧ _ ↔ _
      rw [hs0_iff, hRange_iff, and_assoc]

    refine ⟨M_cell, B'_of, ?_, ?_⟩
    · intro t_M v hv_mem
      have hv_X1 : E_aff t_M v ∈ X₁ := hTside_X1 hv_mem
      have hg_mem : g'₁_slab (E_aff t_M v) ∈
          torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = s₀} := by
        rw [← hImg_side]
        exact Set.mem_image_of_mem g'₁_slab hv_mem
      rcases hg_mem with ⟨x, ⟨hx_cube, hx0⟩, hqx⟩
      have hx_Bside : x ∈ B_side := by
        refine hFin3 ?_ ?_ ?_
        · simp only [hmk0, hx0]; exact ⟨hs0_lo, hs0_hi⟩
        · simp only [hmk1]; rcases abs_le.mp (hx_cube 1) with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
        · simp only [hmk2]; rcases abs_le.mp (hx_cube 2) with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
      have hx_ex : ∃ H' ∈ cells'_side, x ∈ polyCellSet H' := by
        rw [hPart_side.2.2] at hx_Bside; exact hx_Bside
      rcases hx_ex with ⟨H', hH', hxH'⟩
      rcases hAB_spec H' hH' with ⟨hEq_A', hLeft_B'⟩
      have hAx_eq : A'_of H' x = E_aff t_M v := by
        calc A'_of H' x = g'₁_slab_inv (torus3Proj x) := (hEq_A' hxH').symm
          _ = g'₁_slab_inv (g'₁_slab (E_aff t_M v)) := by rw [hqx]
          _ = E_aff t_M v := hLeft_g'1 _ hv_X1
      have hBx_eq : B'_of H' (E_aff t_M v) = x := by
        rw [← hAx_eq, hLeft_B' x]
      refine ⟨H', hH', (hM_cell_iff t_M H' v).mpr ?_⟩
      rw [hBx_eq]
      exact ⟨hxH', hx0, hAx_eq⟩
    · intro t_M H' hH' v hv_M
      rcases (hM_cell_iff t_M H' v).mp hv_M with ⟨hxH', hx0, hAx_eq⟩
      rcases hAB_spec H' hH' with ⟨hEq_A', _⟩
      have hx_Bside : B'_of H' (E_aff t_M v) ∈ B_side := by
        rw [hPart_side.2.2]
        exact ⟨H', hH', hxH'⟩
      refine ⟨Set.mem_image_of_mem torus3Proj (hBside_sub hx_Bside), hx0, ?_⟩
      calc g'₁_slab_inv (torus3Proj (B'_of H' (E_aff t_M v)))
          = A'_of H' (B'_of H' (E_aff t_M v)) := hEq_A' hxH'
        _ = E_aff t_M v := hAx_eq

  obtain ⟨M_cell_neg, B'_neg, hCover_neg, hSound_neg⟩ :=
    hSideData (-1 / 2) (-1 / 8) (-(1 / 8 : ℝ)) T_minus cells'_neg
      (by norm_num) (by norm_num) (by norm_num) hSub_Bneg_cube hTm_sub_X1
      hImg_g'1_Tm hPart_neg hAff_neg hQuad_neg
  obtain ⟨M_cell_pos, B'_pos, hCover_pos, hSound_pos⟩ :=
    hSideData (1 / 8) (1 / 2) (1 / 8 : ℝ) T_plus cells'_pos
      (by norm_num) (by norm_num) (by norm_num) hSub_Bpos_cube hTp_sub_X1
      hImg_g'1_Tp hPart_pos hAff_pos hQuad_pos

  let bdryCellPlanes : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → List (R3 × ℝ) :=
    fun t_M => cells'_neg.flatMap (M_cell_neg t_M) ++ cells'_pos.flatMap (M_cell_pos t_M)

  
  have hVert_in_std : ∀ j : Fin 4, sbgStdTetVert4 j ∈ stdTetSet3 := by
    intro j; fin_cases j <;> simp [sbgStdTetVert4, stdTetSet3, BraidClosure.mkR3]
  have hConv_std : Convex ℝ stdTetSet3 := by
    intro x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0, hx1, hx2, hxs⟩
    rcases hy with ⟨hy0, hy1, hy2, hys⟩
    simp only [stdTetSet3, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

  let proj12Lin : R3 →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 1, y 2)
      map_add' := fun x y => by ext <;> simp [PiLp.add_apply]
      map_smul' := fun r x => by ext <;> simp [PiLp.smul_apply] }

  have hBaryProp : ∀ (t_M : Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n)
      (A_sub : R3 →ᵃ[ℝ] R3)
      (hSignDef : ∀ p ∈ bdryCellPlanes t_M,
        (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
        (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u)))
      (a b c : Fin 4) (s₀ : ℝ) (T_side : Set (Fin M₁.n → ℝ))
      (cells'_side : List PolyCell3)
      (M_cell_side : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → PolyCell3 → PolyCell3)
      (B'_side : PolyCell3 → ((Fin W₁₁.n → ℝ) →ᵃ[ℝ] R3)),
      (∀ H' ∈ cells'_side, ∀ p ∈ M_cell_side t_M H', p ∈ bdryCellPlanes t_M) →
      (∀ v : R3, E_aff t_M v ∈ ι₁ '' T_side →
        ∃ H' ∈ cells'_side, v ∈ polyCellSet (M_cell_side t_M H')) →
      (∀ H' ∈ cells'_side, ∀ v : R3, v ∈ polyCellSet (M_cell_side t_M H') →
        let x := B'_side H' (E_aff t_M v)
        torus3Proj x ∈ P₁ ∧ x 0 = s₀ ∧ g'₁_slab_inv (torus3Proj x) = E_aff t_M v) →
      let F_sub : Set R3 := convexHull ℝ {sbgStdTetVert4 a, sbgStdTetVert4 b, sbgStdTetVert4 c}
      (∀ u ∈ F_sub, ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)) ∈ ι₁ '' T_side) →
      ∃ L_F : R3 →ᵃ[ℝ] (ℝ × ℝ),
        ∀ u ∈ F_sub,
          (QuotientAddGroup.mk s₀,
            (QuotientAddGroup.mk (L_F u).1, QuotientAddGroup.mk (L_F u).2)) =
            g'₁_slab (ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u))) := by
    intro t_M A_sub hSignDef a b c s₀ T_side cells'_side M_cell_side B'_side
      hPlanes_sub hCover_side hSound_side F_sub hF_in_side
    let v_a := sbgStdTetVert4 a
    let v_b := sbgStdTetVert4 b
    let v_c := sbgStdTetVert4 c
    have hv_a_F : v_a ∈ F_sub := subset_convexHull ℝ _ (by simp [v_a])
    have hv_b_F : v_b ∈ F_sub := subset_convexHull ℝ _ (by simp [v_b])
    have hv_c_F : v_c ∈ F_sub := subset_convexHull ℝ _ (by simp [v_c])
    have hF_sub_std : F_sub ⊆ stdTetSet3 := by
      refine convexHull_min ?_ hConv_std
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact hVert_in_std a
      · exact hVert_in_std b
      · exact hVert_in_std c
    let m_bc : R3 := (1 / 2 : ℝ) • v_b + (1 / 2 : ℝ) • v_c
    have hm_bc_F : m_bc ∈ F_sub :=
      (convex_convexHull ℝ _) hv_b_F hv_c_F (by norm_num) (by norm_num) (by norm_num)
    let u_star : R3 := (1 / 3 : ℝ) • v_a + (2 / 3 : ℝ) • m_bc
    have hu_star_F : u_star ∈ F_sub :=
      (convex_convexHull ℝ _) hv_a_F hm_bc_F (by norm_num) (by norm_num) (by norm_num)
    have hZ_star : E_aff t_M (A_sub u_star) ∈ ι₁ '' T_side := by
      rw [hE_aff_eq]
      exact hF_in_side u_star hu_star_F
    obtain ⟨H'_star, hH'_star, hStar_in_M⟩ := hCover_side (A_sub u_star) hZ_star
    have hAsub_decomp : ∀ u : R3, A_sub u = A_sub.linear u + A_sub 0 :=
      fun u => by simpa [vadd_eq_add] using A_sub.map_vadd 0 u
    have hAsub_bary : A_sub u_star =
        (1 / 3 : ℝ) • A_sub v_a + (1 / 3 : ℝ) • A_sub v_b + (1 / 3 : ℝ) • A_sub v_c := by
      have hu_eq : u_star = (1 / 3 : ℝ) • v_a + (1 / 3 : ℝ) • v_b + (1 / 3 : ℝ) • v_c := by
        ext i; simp only [u_star, m_bc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hAsub_decomp u_star, hu_eq, map_add, map_add, map_smul, map_smul, map_smul,
        hAsub_decomp v_a, hAsub_decomp v_b, hAsub_decomp v_c]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hAll_F_in_M : ∀ u ∈ F_sub, A_sub u ∈ polyCellSet (M_cell_side t_M H'_star) := by
      intro u hu p hp
      have hp_bdry : p ∈ bdryCellPlanes t_M := hPlanes_sub H'_star hH'_star p hp
      have hp_star : inner ℝ p.1 (A_sub u_star) ≤ p.2 := hStar_in_M p hp
      rcases hSignDef p hp_bdry with hLe | hGe
      · exact hLe u (hF_sub_std hu)
      · have hga : p.2 ≤ inner ℝ p.1 (A_sub v_a) := hGe v_a (hVert_in_std a)
        have hgb : p.2 ≤ inner ℝ p.1 (A_sub v_b) := hGe v_b (hVert_in_std b)
        have hgc : p.2 ≤ inner ℝ p.1 (A_sub v_c) := hGe v_c (hVert_in_std c)
        have hbary_in : inner ℝ p.1 (A_sub u_star) =
            (1 / 3 : ℝ) * inner ℝ p.1 (A_sub v_a) +
            (1 / 3 : ℝ) * inner ℝ p.1 (A_sub v_b) +
            (1 / 3 : ℝ) * inner ℝ p.1 (A_sub v_c) := by
          rw [hAsub_bary]
          simp only [hInner3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hva_le : inner ℝ p.1 (A_sub v_a) ≤ p.2 := by linarith
        have hvb_le : inner ℝ p.1 (A_sub v_b) ≤ p.2 := by linarith
        have hvc_le : inner ℝ p.1 (A_sub v_c) ≤ p.2 := by linarith
        have hConv_sub : Convex ℝ {w : R3 | inner ℝ p.1 (A_sub w) ≤ p.2} := by
          intro x hx y hy α β hα hβ hαβ
          have hx' : inner ℝ p.1 (A_sub x) ≤ p.2 := hx
          have hy' : inner ℝ p.1 (A_sub y) ≤ p.2 := hy
          have hAff_comb : A_sub (α • x + β • y) = α • A_sub x + β • A_sub y := by
            rw [hAsub_decomp (α • x + β • y), map_add, map_smul, map_smul,
              hAsub_decomp x, hAsub_decomp y]
            have h0 : A_sub 0 = (α + β) • A_sub 0 := by rw [hαβ, one_smul]
            conv_lhs => rw [h0]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          change inner ℝ p.1 (A_sub (α • x + β • y)) ≤ p.2
          have hIn_comb : inner ℝ p.1 (A_sub (α • x + β • y)) =
              α * inner ℝ p.1 (A_sub x) + β * inner ℝ p.1 (A_sub y) := by
            rw [hAff_comb]
            simp only [hInner3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hIn_comb]
          have h1 : α * inner ℝ p.1 (A_sub x) ≤ α * p.2 := mul_le_mul_of_nonneg_left hx' hα
          have h2 : β * inner ℝ p.1 (A_sub y) ≤ β * p.2 := mul_le_mul_of_nonneg_left hy' hβ
          have h3 : α * p.2 + β * p.2 = p.2 := by rw [← add_mul, hαβ, one_mul]
          linarith
        refine convexHull_min ?_ hConv_sub hu
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact hva_le
        · exact hvb_le
        · exact hvc_le
    let X_aff : R3 →ᵃ[ℝ] R3 := (B'_side H'_star).comp ((E_aff t_M).comp A_sub)
    let L_F : R3 →ᵃ[ℝ] (ℝ × ℝ) := proj12Lin.toAffineMap.comp X_aff
    refine ⟨L_F, fun u hu => ?_⟩
    rcases hSound_side H'_star hH'_star (A_sub u) (hAll_F_in_M u hu) with ⟨hProj_P1, hx0_eq, hInv_eq⟩
    have hSlab_eq : torus3Proj (X_aff u) = g'₁_slab (ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u))) := by
      calc torus3Proj (X_aff u)
          = g'₁_slab (g'₁_slab_inv (torus3Proj (X_aff u))) := (hRight_g'1 _ hProj_P1).symm
        _ = g'₁_slab (ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u))) := by
            change g'₁_slab (g'₁_slab_inv (torus3Proj (B'_side H'_star (E_aff t_M (A_sub u))))) = _
            rw [hInv_eq, hE_aff_eq]
    rw [← hSlab_eq]
    unfold torus3Proj
    change (q1 s₀, (q1 ((X_aff u) 1), q1 ((X_aff u) 2))) =
      (q1 ((X_aff u) 0), (q1 ((X_aff u) 1), q1 ((X_aff u) 2)))
    have hx0_X : (X_aff u) 0 = s₀ := hx0_eq
    rw [hx0_X]

  have hBdrySpec : IsSBGBdryCellPlaneSpec M₁ ι₁ T_minus T_plus g'₁_slab bdryCellPlanes := by
    intro t_M _ht_M A_sub _hInj_Asub _hSub_Asub hSignDef a b c _hab _hbc
    exact ⟨hBaryProp t_M A_sub hSignDef a b c (-(1 / 8 : ℝ)) T_minus
        cells'_neg M_cell_neg B'_neg
        (fun H' hH' p hp => List.mem_append_left _ (List.mem_flatMap.mpr ⟨H', hH', hp⟩))
        (hCover_neg t_M) (hSound_neg t_M),
      hBaryProp t_M A_sub hSignDef a b c (1 / 8 : ℝ) T_plus
        cells'_pos M_cell_pos B'_pos
        (fun H' hH' p hp => List.mem_append_right _ (List.mem_flatMap.mpr ⟨H', hH', hp⟩))
        (hCover_pos t_M) (hSound_pos t_M)⟩

  exact ⟨g'₁_slab, g'₁_slab_inv, Δ_minus, Δ_plus, bdryCellPlanes,
    hCont_g'1, hCont_g'1inv, hMaps_g'1, hMaps_g'1inv, hLeft_g'1, hRight_g'1,
    hImg_g'1_Tm, hImg_g'1_Tp, hPA'_neg, hPA'_pos,
    hCont_Δm, hΔm_align, hCont_Δp, hΔp_align, hBdrySpec⟩

