import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part111

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2sh_sd1_pullback_and_collar_retract : ∀ (K K_sd : ZHCombMan3)
      (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (X₀ : Finset (Fin K.n))
      (X₀_sd : Finset (Fin K_sd.n))
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n)),
      (∃ (C₀ : Finset (Fin K.n)) (γ_init : ℝ → (Fin K.n → ℝ)),
        C₀ ∈ fc1SurfComps K X₀ ∧
        0 < cut2CompWeight K X₀ C₀ ∧
        ContinuousOn γ_init (Set.Icc (0 : ℝ) 1) ∧
        γ_init 0 = γ_init 1 ∧
        Set.MapsTo γ_init (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀)))) ∧
        IsZHNullhomotopicLoopIn K.carrier γ_init ∧
        ¬ IsZHNullhomotopicLoopIn
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀))))
            γ_init) →
      (∀ (C' : Finset (Fin K.n)) (γ : ℝ → (Fin K.n → ℝ)),
        C' ∈ fc1SurfComps K X₀ →
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C')))) →
        IsZHNullhomotopicLoopIn K.carrier γ →
        ¬ IsZHNullhomotopicLoopIn
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C'))))
            γ →
        0 < cut2CompWeight K X₀ C') →
      Set.InjOn π_sd K_sd.carrier →
      π_sd '' K_sd.carrier = K.carrier →
      (∀ w_sd ∈ K_sd.carrier,
        fc1sMu K_sd X₀_sd w_sd ≤ 1 ∧
        (fc1sMu K_sd X₀_sd w_sd = 1 ↔
          w_sd ∈ surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)) ∧
        (w_sd ∈ surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd) ↔
          π_sd w_sd ∈ surf2Carrier K.n (fc1SurfTris K X₀))) →
      (∀ C ∈ fc1SurfComps K X₀,
        C_sd_of C ∈ fc1SurfComps K_sd X₀_sd ∧
        C_sd_of C ⊆ X₀_sd ∧
        π_sd '' surf2Carrier K_sd.n
          ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C))) =
          surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C)))) →
      (∀ C_sd ∈ fc1SurfComps K_sd X₀_sd, ∃ C ∈ fc1SurfComps K X₀, C_sd = C_sd_of C) →
      let S_sd_all := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
      ∃ (γ_sd : ℝ → (Fin K_sd.n → ℝ))
        (ρ_X_sd : (Fin K_sd.n → ℝ) → (Fin K_sd.n → ℝ)),
        ContinuousOn γ_sd (Set.Icc (0 : ℝ) 1) ∧
        γ_sd 0 = γ_sd 1 ∧
        Set.MapsTo γ_sd (Set.Icc (0 : ℝ) 1) S_sd_all ∧
        IsZHNullhomotopicLoopIn K_sd.carrier γ_sd ∧
        ¬ IsZHNullhomotopicLoopIn S_sd_all γ_sd ∧
        (∀ w_sd ∈ S_sd_all, fc1sMu K_sd X₀_sd w_sd = 1 ∧ ρ_X_sd w_sd = w_sd) ∧
        ContinuousOn ρ_X_sd {w_sd ∈ K_sd.carrier | 0 < fc1sMu K_sd X₀_sd w_sd} ∧
        Set.MapsTo ρ_X_sd {w_sd ∈ K_sd.carrier | 0 < fc1sMu K_sd X₀_sd w_sd} S_sd_all ∧
        (∀ w_sd : Fin K_sd.n → ℝ, ∀ i : Fin K_sd.n,
          ρ_X_sd w_sd i = if i ∈ X₀_sd then w_sd i / fc1sMu K_sd X₀_sd w_sd else 0) ∧
        (∀ (C_sd : Finset (Fin K_sd.n)) (β : ℝ → (Fin K_sd.n → ℝ)),
          C_sd ∈ fc1SurfComps K_sd X₀_sd →
          ContinuousOn β (Set.Icc (0 : ℝ) 1) →
          β 0 = β 1 →
          Set.MapsTo β (Set.Icc (0 : ℝ) 1)
            (surf2Carrier K_sd.n ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd)))) →
          IsZHNullhomotopicLoopIn K_sd.carrier β →
          ¬ IsZHNullhomotopicLoopIn S_sd_all β →
          ∃ C_star ∈ fc1SurfComps K X₀,
            C_sd = C_sd_of C_star ∧ 0 < cut2CompWeight K X₀ C_star) :=
by
  intro K K_sd π_sd X₀ X₀_sd C_sd_of
    hInitLoop hWeightPos hInj_πsd hImg_πsd hMu_sd hCsd_of hCsd_surj S_sd_all
  have hSimp_mono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → simplexCarrier n s₁ ⊆ simplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his₁ => hi (hsub his₁))⟩
  have hSurf_filter_sub : ∀ {n : ℕ} (tris : List (Finset (Fin n)))
      (p : Finset (Fin n) → Bool),
      surf2Carrier n (tris.filter p) ⊆ surf2Carrier n tris := by
    rintro n tris p w ⟨f, hf, hw⟩
    exact ⟨f, List.mem_of_mem_filter hf, hw⟩
  have hSurfTri_props : ∀ (M : ZHCombMan3) (Y₀ : Finset (Fin M.n)) {f : Finset (Fin M.n)},
      f ∈ fc1SurfTris M Y₀ →
      f ⊆ Y₀ ∧ f.card = 3 ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
    intro M Y₀ f hf
    unfold fc1SurfTris at hf
    rcases List.mem_filter.mp hf with ⟨hf_list, hf_dec⟩
    rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_list) with ⟨hf_sub, hf_card⟩
    exact ⟨hf_sub, hf_card, of_decide_eq_true hf_dec⟩
  have hSurf_sub_carr : ∀ (M : ZHCombMan3) (Y₀ : Finset (Fin M.n)),
      surf2Carrier M.n (fc1SurfTris M Y₀) ⊆ M.carrier := by
    rintro M Y₀ w ⟨f, hf, hw⟩
    obtain ⟨_, _, t, ht, hf_tet⟩ := hSurfTri_props M Y₀ hf
    exact ⟨t, ht, hSimp_mono hf_tet hw⟩
  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (simplexCarrier n s) := by
    intro n s
    let K_box : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl_simp : IsClosed (simplexCarrier n s) := by
      have hEq : simplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hComp_surf : ∀ (n : ℕ) (tris : List (Finset (Fin n))),
      IsCompact (surf2Carrier n tris) := by
    intro n tris
    have hEq : surf2Carrier n tris = ⋃ f ∈ tris.toFinset, simplexCarrier n f := by
      ext w
      constructor
      · rintro ⟨f, hf, hw⟩
        exact Set.mem_iUnion₂.mpr ⟨f, List.mem_toFinset.mpr hf, hw⟩
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨f, hf, hwf⟩
        exact ⟨f, List.mem_toFinset.mp hf, hwf⟩
    rw [hEq]
    exact tris.toFinset.isCompact_biUnion (fun f _ => hComp_simp n f)
  have hComp_carr : ∀ (M : ZHCombMan3), IsCompact M.carrier := by
    intro M
    have hEq : M.carrier = ⋃ t ∈ M.tets.toFinset, simplexCarrier M.n (zhTetFinset t) := by
      ext w
      constructor
      · rintro ⟨t, ht, hw⟩
        exact Set.mem_iUnion₂.mpr ⟨t, List.mem_toFinset.mpr ht, hw⟩
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨t, ht, hwt⟩
        exact ⟨t, List.mem_toFinset.mp ht, hwt⟩
    rw [hEq]
    exact M.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp M.n (zhTetFinset t))

  have hCont_πsd : Continuous π_sd := π_sd.continuous_of_finiteDimensional
  let π_sd_inv : (Fin K.n → ℝ) → (Fin K_sd.n → ℝ) := fun y =>
    @dite _ (y ∈ π_sd '' K_sd.carrier) (Classical.propDecidable _)
      (fun hy => Classical.choose hy) (fun _ => 0)
  have hInv_spec : ∀ y ∈ K.carrier,
      π_sd_inv y ∈ K_sd.carrier ∧ π_sd (π_sd_inv y) = y := by
    intro y hy_K
    have hy : y ∈ π_sd '' K_sd.carrier := hImg_πsd.symm ▸ hy_K
    have hEq : π_sd_inv y = Classical.choose hy := by
      dsimp only [π_sd_inv]
      simp only [hy, ↓reduceDIte]
    rw [hEq]
    exact Classical.choose_spec hy
  have hInv_maps : Set.MapsTo π_sd_inv K.carrier K_sd.carrier :=
    fun y hy => (hInv_spec y hy).1
  have hRight_inv : ∀ y ∈ K.carrier, π_sd (π_sd_inv y) = y :=
    fun y hy => (hInv_spec y hy).2
  have hπsd_maps : Set.MapsTo π_sd K_sd.carrier K.carrier := by
    intro w_sd hw_sd
    rw [← hImg_πsd]
    exact ⟨w_sd, hw_sd, rfl⟩
  have hLeft_inv : ∀ w_sd ∈ K_sd.carrier, π_sd_inv (π_sd w_sd) = w_sd := by
    intro w_sd hw_sd
    have hK : π_sd w_sd ∈ K.carrier := hπsd_maps hw_sd
    exact hInj_πsd (hInv_maps hK) hw_sd (hRight_inv (π_sd w_sd) hK)
  have hInv_cont : ContinuousOn π_sd_inv K.carrier := by
    rw [continuousOn_iff_isClosed]
    intro F hClosed_F
    refine ⟨π_sd '' (K_sd.carrier ∩ F),
      (((hComp_carr K_sd).inter_right hClosed_F).image hCont_πsd).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy_pre, hy_K⟩
      exact ⟨⟨π_sd_inv y, ⟨hInv_maps hy_K, hy_pre⟩, hRight_inv y hy_K⟩, hy_K⟩
    · rintro ⟨⟨w_sd, ⟨hw_Ksd, hw_F⟩, rfl⟩, hy_K⟩
      refine ⟨?_, hy_K⟩
      change π_sd_inv (π_sd w_sd) ∈ F
      rw [hLeft_inv w_sd hw_Ksd]
      exact hw_F

  let tris_sd := fc1SurfTris K_sd X₀_sd
  let S_sd : Finset (Fin K_sd.n) → Set (Fin K_sd.n → ℝ) := fun C_sd =>
    surf2Carrier K_sd.n (tris_sd.filter (fun f => decide (f ⊆ C_sd)))
  let S_K : Finset (Fin K.n) → Set (Fin K.n → ℝ) := fun C =>
    surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C)))
  have hMem_comp : ∀ (v u : Fin K_sd.n),
      u ∈ fc1CompVerts K_sd X₀_sd v ↔
        u ∈ X₀_sd ∧ Relation.ReflTransGen (fc1SurfAdj tris_sd) v u :=
    fun v u => @Finset.mem_filter _ _ (Classical.decPred _) X₀_sd u
  have hAdj_symm : ∀ {a b : Fin K_sd.n},
      fc1SurfAdj tris_sd a b → fc1SurfAdj tris_sd b a := by
    rintro a b ⟨f, hf, ha, hb⟩
    exact ⟨f, hf, hb, ha⟩
  have hRel_symm : ∀ {u v : Fin K_sd.n},
      Relation.ReflTransGen (fc1SurfAdj tris_sd) u v →
      Relation.ReflTransGen (fc1SurfAdj tris_sd) v u := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact (Relation.ReflTransGen.single (hAdj_symm hab)).trans ih
  have hComps_disj : ∀ {C₁ C₂ : Finset (Fin K_sd.n)},
      C₁ ∈ fc1SurfComps K_sd X₀_sd →
      C₂ ∈ fc1SurfComps K_sd X₀_sd →
      C₁ ≠ C₂ →
      Disjoint C₁ C₂ := by
    intro C₁ C₂ hC₁ hC₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
    have hv₁x : Relation.ReflTransGen (fc1SurfAdj tris_sd) v₁ x :=
      ((hMem_comp v₁ x).mp hx₁).2
    have hv₂x : Relation.ReflTransGen (fc1SurfAdj tris_sd) v₂ x :=
      ((hMem_comp v₂ x).mp hx₂).2
    have hv₁₂ : Relation.ReflTransGen (fc1SurfAdj tris_sd) v₁ v₂ :=
      hv₁x.trans (hRel_symm hv₂x)
    have hv₂₁ : Relation.ReflTransGen (fc1SurfAdj tris_sd) v₂ v₁ :=
      hv₂x.trans (hRel_symm hv₁x)
    ext u
    rw [hMem_comp, hMem_comp]
    exact ⟨fun ⟨hu, h1u⟩ => ⟨hu, hv₂₁.trans h1u⟩,
           fun ⟨hu, h2u⟩ => ⟨hu, hv₁₂.trans h2u⟩⟩
  have hCarrier_disj : ∀ {C₁ C₂ : Finset (Fin K_sd.n)},
      C₁ ∈ fc1SurfComps K_sd X₀_sd →
      C₂ ∈ fc1SurfComps K_sd X₀_sd →
      C₁ ≠ C₂ →
      Disjoint (S_sd C₁) (S_sd C₂) := by
    intro C₁ C₂ hC₁ hC₂ hne
    have hV_disj : Disjoint C₁ C₂ := hComps_disj hC₁ hC₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨f₁, hf₁, hw₁⟩ ⟨f₂, hf₂, hw₂⟩
    have hf₁_sub : f₁ ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hf₂_sub : f₂ ⊆ C₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    have hw_zero : ∀ i : Fin K_sd.n, w i = 0 := by
      intro i
      by_cases hi : i ∈ f₁
      · have hi₂ : i ∉ f₂ := fun hif₂ =>
          Finset.disjoint_left.mp hV_disj (hf₁_sub hi) (hf₂_sub hif₂)
        exact hw₂.2.2 i hi₂
      · exact hw₁.2.2 i hi
    have hsum : (∑ i : Fin K_sd.n, w i) = 0 :=
      Finset.sum_eq_zero (fun i _ => hw_zero i)
    linarith [hw₁.2.1]
  have hSsd_cover : ∀ w ∈ S_sd_all,
      ∃ C_f ∈ fc1SurfComps K_sd X₀_sd, w ∈ S_sd C_f := by
    rintro w ⟨f, hf, hw⟩
    obtain ⟨hf_X₀, hf_card, _⟩ := hSurfTri_props K_sd X₀_sd hf
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hf_ne
    let C_f := fc1CompVerts K_sd X₀_sd v₀
    have hCf_mem : C_f ∈ fc1SurfComps K_sd X₀_sd :=
      Finset.mem_image_of_mem _ (hf_X₀ hv₀)
    have hf_sub_Cf : f ⊆ C_f := by
      intro u hu
      exact (hMem_comp v₀ u).mpr ⟨hf_X₀ hu, Relation.ReflTransGen.single ⟨f, hf, hv₀, hu⟩⟩
    exact ⟨C_f, hCf_mem, f, List.mem_filter.mpr ⟨hf, decide_eq_true hf_sub_Cf⟩, hw⟩

  obtain ⟨C₀, γ_init, hC₀, _, hγ_cont, hγ_01, hγ_maps, hγ_null, hγ_ess⟩ := hInitLoop
  let γ_sd : ℝ → (Fin K_sd.n → ℝ) := fun t => π_sd_inv (γ_init t)
  have hSK_sub_K : ∀ C : Finset (Fin K.n), S_K C ⊆ K.carrier :=
    fun C => (hSurf_filter_sub _ _).trans (hSurf_sub_carr K X₀)
  have hSsd_sub_all : ∀ C_sd : Finset (Fin K_sd.n), S_sd C_sd ⊆ S_sd_all :=
    fun _ => hSurf_filter_sub _ _
  have hSsd_all_sub_Ksd : S_sd_all ⊆ K_sd.carrier := hSurf_sub_carr K_sd X₀_sd
  have hγ_K : Set.MapsTo γ_init (Set.Icc (0 : ℝ) 1) K.carrier :=
    hγ_maps.mono_right (hSK_sub_K C₀)
  have hγsd_cont : ContinuousOn γ_sd (Set.Icc (0 : ℝ) 1) :=
    hInv_cont.comp hγ_cont hγ_K
  have hγsd_01 : γ_sd 0 = γ_sd 1 := congrArg π_sd_inv hγ_01
  have hγsd_C0 : Set.MapsTo γ_sd (Set.Icc (0 : ℝ) 1) (S_sd (C_sd_of C₀)) := by
    intro t ht
    have hgt : γ_init t ∈ S_K C₀ := hγ_maps ht
    dsimp only [S_K] at hgt
    rw [← (hCsd_of C₀ hC₀).2.2] at hgt
    rcases hgt with ⟨w_sd, hw_sd, hw_eq⟩
    dsimp only [γ_sd]
    rw [← hw_eq, hLeft_inv w_sd (hSsd_all_sub_Ksd (hSsd_sub_all _ hw_sd))]
    exact hw_sd
  have hγsd_maps : Set.MapsTo γ_sd (Set.Icc (0 : ℝ) 1) S_sd_all :=
    hγsd_C0.mono_right (hSsd_sub_all _)
  have hγsd_null : IsZHNullhomotopicLoopIn K_sd.carrier γ_sd := by
    obtain ⟨H_init, p_init, hp_init, hHi_cont, hHi_maps, hHi_per, hHi_end⟩ := hγ_null
    refine ⟨fun q => π_sd_inv (H_init q), π_sd_inv p_init, hInv_maps hp_init,
      hInv_cont.comp hHi_cont (fun q hq => hHi_maps q.1 hq.1 q.2 hq.2),
      fun s hs t ht => hInv_maps (hHi_maps s hs t ht),
      fun s hs => congrArg π_sd_inv (hHi_per s hs), ?_⟩
    intro t ht
    exact ⟨congrArg π_sd_inv (hHi_end t ht).1, congrArg π_sd_inv (hHi_end t ht).2⟩
  have hγsd_ess_C0 : ¬ IsZHNullhomotopicLoopIn (S_sd (C_sd_of C₀)) γ_sd := by
    rintro ⟨H_sd, p_sd, hp_sd, hHs_cont, hHs_maps, hHs_per, hHs_end⟩
    apply hγ_ess
    have hto_SK : ∀ w_sd ∈ S_sd (C_sd_of C₀), π_sd w_sd ∈ S_K C₀ := by
      intro w_sd hw_sd
      dsimp only [S_K]
      rw [← (hCsd_of C₀ hC₀).2.2]
      exact ⟨w_sd, hw_sd, rfl⟩
    refine ⟨fun q => π_sd (H_sd q), π_sd p_sd, hto_SK p_sd hp_sd,
      hCont_πsd.comp_continuousOn hHs_cont,
      fun s hs t ht => hto_SK _ (hHs_maps s hs t ht),
      fun s hs => congrArg π_sd (hHs_per s hs), ?_⟩
    intro t ht
    refine ⟨?_, congrArg π_sd (hHs_end t ht).2⟩
    calc π_sd (H_sd (0, t)) = π_sd (γ_sd t) := congrArg π_sd (hHs_end t ht).1
      _ = γ_init t := hRight_inv (γ_init t) (hγ_K ht)
  have hγsd_ess : ¬ IsZHNullhomotopicLoopIn S_sd_all γ_sd := by
    rintro ⟨H_all, p_all, _, hHa_cont, hHa_maps, hHa_per, hHa_end⟩
    let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let C_sd_0 := C_sd_of C₀
    have hCsd0_mem : C_sd_0 ∈ fc1SurfComps K_sd X₀_sd := (hCsd_of C₀ hC₀).1
    let A : Set (Fin K_sd.n → ℝ) := S_sd C_sd_0
    let B : Set (Fin K_sd.n → ℝ) :=
      ⋃ C_sd ∈ (fc1SurfComps K_sd X₀_sd).erase C_sd_0, S_sd C_sd
    have hCl_A : IsClosed A := (hComp_surf _ _).isClosed
    have hCl_B : IsClosed B :=
      (((fc1SurfComps K_sd X₀_sd).erase C_sd_0).isCompact_biUnion
        (fun _ _ => hComp_surf _ _)).isClosed
    have hAB_disj : ∀ w, ¬ (w ∈ A ∧ w ∈ B) := by
      rintro w ⟨hwA, hwB⟩
      rcases Set.mem_iUnion₂.mp hwB with ⟨C_sd, hCsd_er, hwC⟩
      have hne : C_sd ≠ C_sd_0 := Finset.ne_of_mem_erase hCsd_er
      have hmem : C_sd ∈ fc1SurfComps K_sd X₀_sd := Finset.mem_of_mem_erase hCsd_er
      exact Set.disjoint_left.mp (hCarrier_disj hCsd0_mem hmem hne.symm) hwA hwC
    have hPre_HQ : IsPreconnected (H_all '' Q) :=
      ((convex_Icc (0 : ℝ) 1).isPreconnected.prod
        (convex_Icc (0 : ℝ) 1).isPreconnected).image H_all hHa_cont
    have hSub_AB : H_all '' Q ⊆ A ∪ B := by
      rintro _ ⟨q, hq, rfl⟩
      have hmem_all : H_all q ∈ S_sd_all := hHa_maps q.1 hq.1 q.2 hq.2
      obtain ⟨C_f, hCf_mem, hCf_w⟩ := hSsd_cover (H_all q) hmem_all
      by_cases hEq : C_f = C_sd_0
      · left
        dsimp only [A]
        rwa [← hEq]
      · right; exact Set.mem_iUnion₂.mpr ⟨C_f, Finset.mem_erase.mpr ⟨hEq, hCf_mem⟩, hCf_w⟩
    have hInter_empty : (H_all '' Q) ∩ (A ∩ B) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro w ⟨_, hwAB⟩
      exact hAB_disj w hwAB
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hHQ_sub_A : H_all '' Q ⊆ A := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp
          hPre_HQ A B hCl_A hCl_B hSub_AB hInter_empty with hA | hB
      · exact hA
      · exfalso
        have h00_B : H_all (0, 0) ∈ B := hB ⟨(0, 0), ⟨h0_Icc, h0_Icc⟩, rfl⟩
        have h00_A : H_all (0, 0) ∈ A := by
          rw [(hHa_end 0 h0_Icc).1]
          exact hγsd_C0 h0_Icc
        exact hAB_disj (H_all (0, 0)) ⟨h00_A, h00_B⟩
    have hp_A : p_all ∈ A := by
      rw [← (hHa_end 0 h0_Icc).2]
      exact hHQ_sub_A ⟨(1, 0), ⟨h1_Icc, h0_Icc⟩, rfl⟩
    exact hγsd_ess_C0 ⟨H_all, p_all, hp_A, hHa_cont,
      fun s hs t ht => hHQ_sub_A ⟨(s, t), ⟨hs, ht⟩, rfl⟩, hHa_per, hHa_end⟩

  let ρ_X_sd : (Fin K_sd.n → ℝ) → (Fin K_sd.n → ℝ) := fun w_sd i =>
    if i ∈ X₀_sd then w_sd i / fc1sMu K_sd X₀_sd w_sd else 0
  have hρ_id : ∀ w_sd ∈ S_sd_all, fc1sMu K_sd X₀_sd w_sd = 1 ∧ ρ_X_sd w_sd = w_sd := by
    intro w_sd hw_Ssd
    have hw_Ksd : w_sd ∈ K_sd.carrier := hSsd_all_sub_Ksd hw_Ssd
    have hmu1 : fc1sMu K_sd X₀_sd w_sd = 1 := (hMu_sd w_sd hw_Ksd).2.1.mpr hw_Ssd
    refine ⟨hmu1, ?_⟩
    rcases hw_Ssd with ⟨f, hf, hw_f⟩
    obtain ⟨hf_X₀, _, _⟩ := hSurfTri_props K_sd X₀_sd hf
    funext i
    dsimp only [ρ_X_sd]
    by_cases hi : i ∈ X₀_sd
    · simp only [hi, ↓reduceIte, hmu1, div_one]
    · simp only [hi, ↓reduceIte]
      exact (hw_f.2.2 i (fun hif => hi (hf_X₀ hif))).symm
  have hρ_cont : ContinuousOn ρ_X_sd {w_sd ∈ K_sd.carrier | 0 < fc1sMu K_sd X₀_sd w_sd} := by
    rw [continuousOn_pi]
    intro i
    dsimp only [ρ_X_sd]
    by_cases hi : i ∈ X₀_sd
    · simp only [hi, ↓reduceIte]
      exact ContinuousOn.div (continuous_apply i).continuousOn
        (continuous_finsetSum X₀_sd (fun x _ => continuous_apply x)).continuousOn
        (fun _ hw => ne_of_gt hw.2)
    · simp only [hi, ↓reduceIte]
      exact continuousOn_const
  have hρ_maps : Set.MapsTo ρ_X_sd
      {w_sd ∈ K_sd.carrier | 0 < fc1sMu K_sd X₀_sd w_sd} S_sd_all := by
    rintro w_sd ⟨⟨t_sd, ht_sd, hw_tet⟩, hmu_pos⟩
    have hmu_ne : fc1sMu K_sd X₀_sd w_sd ≠ 0 := ne_of_gt hmu_pos
    have hρ_tet : ρ_X_sd w_sd ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        dsimp only [ρ_X_sd]
        by_cases hi : i ∈ X₀_sd
        · simp only [hi, ↓reduceIte]
          exact div_nonneg (hw_tet.1 i) hmu_pos.le
        · simp only [hi, ↓reduceIte, le_rfl]
      · dsimp only [ρ_X_sd]
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
        exact div_self hmu_ne
      · intro i hi_tet
        dsimp only [ρ_X_sd]
        by_cases hi : i ∈ X₀_sd
        · simp only [hi, ↓reduceIte, hw_tet.2.2 i hi_tet, zero_div]
        · simp only [hi, ↓reduceIte]
    have hρ_Ksd : ρ_X_sd w_sd ∈ K_sd.carrier := ⟨t_sd, ht_sd, hρ_tet⟩
    have hρ_mu1 : fc1sMu K_sd X₀_sd (ρ_X_sd w_sd) = 1 := by
      change (∑ x ∈ X₀_sd, if x ∈ X₀_sd then w_sd x / fc1sMu K_sd X₀_sd w_sd else 0) = 1
      have hcongr : ∀ x ∈ X₀_sd,
          (if x ∈ X₀_sd then w_sd x / fc1sMu K_sd X₀_sd w_sd else 0) =
            w_sd x / fc1sMu K_sd X₀_sd w_sd := by
        intro x hx
        simp only [hx, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]
      exact div_self hmu_ne
    exact (hMu_sd (ρ_X_sd w_sd) hρ_Ksd).2.1.mp hρ_mu1

  have hWeightBack : ∀ (C_sd : Finset (Fin K_sd.n)) (β : ℝ → (Fin K_sd.n → ℝ)),
      C_sd ∈ fc1SurfComps K_sd X₀_sd →
      ContinuousOn β (Set.Icc (0 : ℝ) 1) →
      β 0 = β 1 →
      Set.MapsTo β (Set.Icc (0 : ℝ) 1) (S_sd C_sd) →
      IsZHNullhomotopicLoopIn K_sd.carrier β →
      ¬ IsZHNullhomotopicLoopIn S_sd_all β →
      ∃ C_star ∈ fc1SurfComps K X₀,
        C_sd = C_sd_of C_star ∧ 0 < cut2CompWeight K X₀ C_star := by
    intro C_sd β hCsd hβ_cont hβ_01 hβ_maps hβ_null hβ_ess
    obtain ⟨C_star, hCstar_mem, hCsd_eq⟩ := hCsd_surj C_sd hCsd
    have hβ_Cstar : Set.MapsTo β (Set.Icc (0 : ℝ) 1) (S_sd (C_sd_of C_star)) := by
      rwa [← hCsd_eq]
    let γ_K : ℝ → (Fin K.n → ℝ) := fun t => π_sd (β t)
    have hγK_cont : ContinuousOn γ_K (Set.Icc (0 : ℝ) 1) :=
      hCont_πsd.comp_continuousOn hβ_cont
    have hγK_01 : γ_K 0 = γ_K 1 := congrArg π_sd hβ_01
    have hγK_maps : Set.MapsTo γ_K (Set.Icc (0 : ℝ) 1) (S_K C_star) := by
      intro t ht
      dsimp only [S_K]
      rw [← (hCsd_of C_star hCstar_mem).2.2]
      exact ⟨β t, hβ_Cstar ht, rfl⟩
    have hγK_null : IsZHNullhomotopicLoopIn K.carrier γ_K := by
      obtain ⟨H_β, p_β, hp_β, hHβ_cont, hHβ_maps, hHβ_per, hHβ_end⟩ := hβ_null
      refine ⟨fun q => π_sd (H_β q), π_sd p_β, hπsd_maps hp_β,
        hCont_πsd.comp_continuousOn hHβ_cont,
        fun s hs t ht => hπsd_maps (hHβ_maps s hs t ht),
        fun s hs => congrArg π_sd (hHβ_per s hs), ?_⟩
      intro t ht
      exact ⟨congrArg π_sd (hHβ_end t ht).1, congrArg π_sd (hHβ_end t ht).2⟩
    have hγK_ess : ¬ IsZHNullhomotopicLoopIn (S_K C_star) γ_K := by
      rintro ⟨H_bad, p_bad, hp_bad, hHb_cont, hHb_maps, hHb_per, hHb_end⟩
      apply hβ_ess
      have hInv_to_Ssd : ∀ y ∈ S_K C_star, π_sd_inv y ∈ S_sd_all := by
        intro y hy
        have hy_all : y ∈ surf2Carrier K.n (fc1SurfTris K X₀) := hSurf_filter_sub _ _ hy
        have hy_K : y ∈ K.carrier := hSurf_sub_carr K X₀ hy_all
        refine (hMu_sd (π_sd_inv y) (hInv_maps hy_K)).2.2.mpr ?_
        rw [hRight_inv y hy_K]
        exact hy_all
      refine ⟨fun q => π_sd_inv (H_bad q), π_sd_inv p_bad, hInv_to_Ssd p_bad hp_bad,
        hInv_cont.comp hHb_cont (fun q hq => hSK_sub_K C_star (hHb_maps q.1 hq.1 q.2 hq.2)),
        fun s hs t ht => hInv_to_Ssd _ (hHb_maps s hs t ht),
        fun s hs => congrArg π_sd_inv (hHb_per s hs), ?_⟩
      intro t ht
      refine ⟨?_, congrArg π_sd_inv (hHb_end t ht).2⟩
      calc π_sd_inv (H_bad (0, t)) = π_sd_inv (π_sd (β t)) :=
            congrArg π_sd_inv (hHb_end t ht).1
        _ = β t := hLeft_inv (β t) (hSsd_all_sub_Ksd (hSsd_sub_all _ (hβ_Cstar ht)))
    exact ⟨C_star, hCstar_mem, hCsd_eq,
      hWeightPos C_star γ_K hCstar_mem hγK_cont hγK_01 hγK_maps hγK_null hγK_ess⟩
  exact ⟨γ_sd, ρ_X_sd, hγsd_cont, hγsd_01, hγsd_maps, hγsd_null, hγsd_ess,
    hρ_id, hρ_cont, hρ_maps, fun _ _ => rfl, hWeightBack⟩


theorem cut2sh_split_unified_retract_and_vfan_push : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀ : Finset (Fin K.n))
      (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (K_sd : ZHCombMan3)
      (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card))),
      Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
        K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let π_split := fc1s1SplitPi K_sd X₀_sd
      let emb_neg := fc1s1EmbNeg K_sd X₀_sd
      let emb_pos := fc1s1EmbPos K_sd X₀_sd
      let S_sd_all := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
      let S_side_all : ℤ → Set (Fin M_split.n → ℝ) := fun ε =>
        surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map
          (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
      let S_comp_side_sd : Finset (Fin K_sd.n) → ℤ → Set (Fin M_split.n → ℝ) := fun C_sd ε =>
        surf2Carrier M_split.n (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
          (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
      ∃ (π_inv_low : (Fin K_sd.n → ℝ) → (Fin M_split.n → ℝ))
        (σ_side_lift : ℤ → (Fin K_sd.n → ℝ) → (Fin M_split.n → ℝ))
        (interp_split : ℝ → (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ)),
        ContinuousOn π_inv_low {w_sd ∈ K_sd.carrier | fc1sMu K_sd X₀_sd w_sd ≤ 5 / 8} ∧
        Set.MapsTo π_inv_low {w_sd ∈ K_sd.carrier | fc1sMu K_sd X₀_sd w_sd ≤ 5 / 8} M_split.carrier ∧
        (∀ w_sd ∈ K_sd.carrier, fc1sMu K_sd X₀_sd w_sd ≤ 5 / 8 →
          π_split (π_inv_low w_sd) = w_sd) ∧
        (∀ z : Fin M_split.n → ℝ, interp_split 0 z = z) ∧
        ContinuousOn (fun p : ℝ × (Fin M_split.n → ℝ) => interp_split p.1 p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K_sd X₀_sd (π_split z)}) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ M_split.carrier,
          0 < fc1sMu K_sd X₀_sd (π_split z) → interp_split lam z ∈ M_split.carrier) ∧
        (∀ z ∈ M_split.carrier, 0 < fc1sMu K_sd X₀_sd (π_split z) →
          interp_split 1 z ∈ S_side_all (-1) ∪ S_side_all 1 ∧
          ∀ i : Fin K_sd.n,
            π_split (interp_split 1 z) i =
              if i ∈ X₀_sd then (π_split z) i / fc1sMu K_sd X₀_sd (π_split z) else 0) ∧
        (∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
          ContinuousOn (σ_side_lift ε) S_sd_all ∧
          Set.MapsTo (σ_side_lift ε) S_sd_all (S_side_all ε) ∧
          S_side_all ε ⊆ M_split.carrier ∧
          ∀ z ∈ S_side_all ε, σ_side_lift ε (π_split z) = z) ∧
        (∀ (N : ℕ) (B : Set (Fin N → ℝ)) (g : (Fin N → ℝ) → (Fin M_split.n → ℝ)),
          B.Nonempty →
          IsPreconnected B →
          ContinuousOn g B →
          Set.MapsTo g B (S_side_all (-1) ∪ S_side_all 1) →
          ∃ C_sd ∈ fc1SurfComps K_sd X₀_sd, ∃ ε : ℤ,
            (ε = -1 ∨ ε = 1) ∧
            Set.MapsTo g B (S_comp_side_sd C_sd ε) ∧
            S_comp_side_sd C_sd ε ⊆ S_side_all ε ∧
            ∀ z ∈ S_comp_side_sd C_sd ε,
              π_split z ∈ surf2Carrier K_sd.n
                ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd)))) ∧
        (∀ (C_star : Finset (Fin K.n)) (ε_star : ℤ) (γ₀_raw : ℝ → (Fin M_split.n → ℝ)),
          C_star ∈ fc1SurfComps K X₀ →
          (ε_star = -1 ∨ ε_star = 1) →
          ContinuousOn γ₀_raw (Set.Icc (0 : ℝ) 1) →
          γ₀_raw 0 = γ₀_raw 1 →
          Set.MapsTo γ₀_raw (Set.Icc (0 : ℝ) 1) (S_comp_side_sd (C_sd_of C_star) ε_star) →
          IsZHNullhomotopicLoopIn M_split.carrier γ₀_raw →
          ¬ IsZHNullhomotopicLoopIn S_sd_all (fun t => π_split (γ₀_raw t)) →
          let emb_side := if ε_star = 1 then emb_pos else emb_neg
          let O_B := {z : Fin M_split.n → ℝ |
            1 / 2 < (∑ u ∈ (C_sd_of C_star).image emb_side, z u) ∧
            (∑ u ∈ V_bdry_split, z u) < 1 / 4}
          ∃ γ₀ : ℝ → (Fin M_split.n → ℝ),
            ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
            γ₀ 0 = γ₀ 1 ∧
            Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M_split.bdryCarrier) ∧
            IsZHNullhomotopicLoopIn M_split.carrier γ₀ ∧
            ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_split.bdryCarrier) γ₀) :=
by
  intro W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
    hSplitRetr M_split π_split emb_neg emb_pos S_sd_all S_side_all S_comp_side_sd
  rcases hSplitRetr with
    ⟨_hSafe, _hFC1_Ksd, _hInj_πsd, _hImg_πsd, _hImg_bdry_sd,
     _hTet_sd, _hNoSub_sd, _hEdge_sd, _hTri_sd,
     hMu_sd, _hCsd_of, _hCsd_surj, _hhK,
     _hFC1_M, hInj_neg, hInj_pos, hDisj_X, _hPi_single,
     hMu_split, hImg_M, _hImg_Mbdry, hImg_neg, hImg_pos,
     hInj_Sneg, hInj_Spos, hInj_int, hImg_int,
     _hTet_M, hBdry_tris, _hBdry_iff, _hBdry_z, _hSide_z, _hVbdry_eq,
     hVFan⟩
  have hSimpComp : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (simplexCarrier m s) := by
    intro m s
    let B : Set (Fin m → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hCompB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (simplexCarrier m s) := by
      have hEq : simplexCarrier m s =
          ((⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩
            {w : Fin m → ℝ | ∑ i : Fin m, w i = 1}) ∩
          (⋂ i : Fin m, {w : Fin m → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin m → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin m → ℝ | i ∉ s → w i = 0} = {w : Fin m → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine hCompB.of_isClosed_subset hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin m, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hSurfComp : ∀ (m : ℕ) (ts : List (Finset (Fin m))), IsCompact (surf2Carrier m ts) := by
    intro m ts
    have hEq : surf2Carrier m ts = ⋃ f ∈ ts.toFinset, simplexCarrier m f := by
      ext w
      simp [surf2Carrier]
    rw [hEq]
    exact ts.toFinset.isCompact_biUnion (fun f _ => hSimpComp m f)
  have hManComp : ∀ (M : ZHCombMan3), IsCompact M.carrier := by
    intro M
    have hEq : M.carrier = ⋃ t ∈ M.tets.toFinset, simplexCarrier M.n (zhTetFinset t) := by
      ext w
      constructor
      · rintro ⟨t, ht, hw⟩
        exact Set.mem_biUnion (List.mem_toFinset.mpr ht) hw
      · intro hw
        rcases Set.mem_iUnion.mp hw with ⟨t, hw'⟩
        rcases Set.mem_iUnion.mp hw' with ⟨ht, hwt⟩
        exact ⟨t, List.mem_toFinset.mp ht, hwt⟩
    rw [hEq]
    exact M.tets.toFinset.isCompact_biUnion (fun t _ => hSimpComp M.n (zhTetFinset t))
  have hQuotCont : ∀ {X Z E : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
      [TopologicalSpace E] (Q : Set X) (q : X → Z) (h : X → E) (g : Z → E),
      IsCompact Q → IsClosed Q → ContinuousOn q Q → ContinuousOn h Q →
      (∀ x ∈ Q, g (q x) = h x) → ContinuousOn g (q '' Q) := by
    intro X Z E _ _ _ _ Q q h g hCompQ hClosedQ hCont_q hCont_h hAgree
    rw [continuousOn_iff_isClosed]
    intro C hClosedC
    let K_C : Set X := Q ∩ h ⁻¹' C
    have hClosedKC : IsClosed K_C :=
      hCont_h.preimage_isClosed_of_isClosed hClosedQ hClosedC
    have hCompKC : IsCompact K_C :=
      hCompQ.of_isClosed_subset hClosedKC Set.inter_subset_left
    have hCompU : IsCompact (q '' K_C) :=
      hCompKC.image_of_continuousOn (hCont_q.mono Set.inter_subset_left)
    refine ⟨q '' K_C, hCompU.isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hgz, x, hxQ, rfl⟩
      have hxC : h x ∈ C := by
        rw [← hAgree x hxQ]
        exact hgz
      exact ⟨⟨x, ⟨hxQ, hxC⟩, rfl⟩, ⟨x, hxQ, rfl⟩⟩
    · rintro ⟨⟨x₁, ⟨hx₁Q, hx₁C⟩, rfl⟩, hqQ⟩
      refine ⟨?_, hqQ⟩
      change g (q x₁) ∈ C
      rw [hAgree x₁ hx₁Q]
      exact hx₁C
  have hProj_neg : ∀ x : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (emb_neg x) = x := by
    intro x
    simp [fc1s1ProjVert, emb_neg, fc1s1EmbNeg]
  have hProj_pos : ∀ x : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (emb_pos x) = x := by
    intro x
    dsimp [fc1s1ProjVert, emb_pos, fc1s1EmbPos]
    by_cases hx : x ∈ X₀_sd
    · simp [hx]
    · simp [hx]
  have hPi_coord : ∀ (z : Fin (K_sd.n + X₀_sd.card) → ℝ) (i : Fin K_sd.n),
      π_split z i =
        if i ∈ X₀_sd then z (emb_neg i) + z (emb_pos i)
        else z (emb_neg i) := by
    intro z i
    change (∑ u : Fin (K_sd.n + X₀_sd.card),
      z u • (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ)) i = _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add]
    have hLeft : (∑ a : Fin K_sd.n,
        z (Fin.castAdd X₀_sd.card a) *
          (Pi.single (fc1s1ProjVert K_sd X₀_sd (Fin.castAdd X₀_sd.card a)) (1 : ℝ) :
            Fin K_sd.n → ℝ) i) =
        z (emb_neg i) := by
      have h1 : ∀ a : Fin K_sd.n,
          z (Fin.castAdd X₀_sd.card a) *
            (Pi.single (fc1s1ProjVert K_sd X₀_sd (Fin.castAdd X₀_sd.card a)) (1 : ℝ) :
              Fin K_sd.n → ℝ) i =
            if i = a then z (emb_neg a) else 0 := by
        intro a
        change z (emb_neg a) *
          (Pi.single (fc1s1ProjVert K_sd X₀_sd (emb_neg a)) (1 : ℝ) : Fin K_sd.n → ℝ) i = _
        rw [hProj_neg a, Pi.single_apply]
        split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_ite_eq]
      simp
    rw [hLeft]
    by_cases hi : i ∈ X₀_sd
    · simp only [hi, ↓reduceIte]
      let j₀ : Fin X₀_sd.card := X₀_sd.equivFin ⟨i, hi⟩
      have hEmbPos_eq : emb_pos i = Fin.natAdd K_sd.n j₀ := by
        simp [emb_pos, fc1s1EmbPos, hi, j₀]
      have hRight : (∑ j : Fin X₀_sd.card,
          z (Fin.natAdd K_sd.n j) *
            (Pi.single (fc1s1ProjVert K_sd X₀_sd (Fin.natAdd K_sd.n j)) (1 : ℝ) :
              Fin K_sd.n → ℝ) i) =
          z (emb_pos i) := by
        have h2 : ∀ j : Fin X₀_sd.card,
            z (Fin.natAdd K_sd.n j) *
              (Pi.single (fc1s1ProjVert K_sd X₀_sd (Fin.natAdd K_sd.n j)) (1 : ℝ) :
                Fin K_sd.n → ℝ) i =
              if j₀ = j then z (Fin.natAdd K_sd.n j) else 0 := by
          intro j
          dsimp [fc1s1ProjVert]
          rw [Fin.addCases_right, Pi.single_apply]
          have hj_iff : (i = (X₀_sd.equivFin.symm j).1) ↔ (j₀ = j) := by
            constructor
            · intro hEq
              dsimp [j₀]
              have hsub : (⟨i, hi⟩ : ↥X₀_sd) = X₀_sd.equivFin.symm j := Subtype.ext hEq
              rw [hsub, Equiv.apply_symm_apply]
            · rintro rfl
              dsimp [j₀]
              rw [Equiv.symm_apply_apply]
          by_cases hj : j₀ = j
          · have hij : i = (X₀_sd.equivFin.symm j).1 := hj_iff.mpr hj
            simp only [hij, hj, ↓reduceIte, mul_one]
          · have hij : ¬ (i = (X₀_sd.equivFin.symm j).1) := mt hj_iff.mp hj
            simp only [hij, hj, ↓reduceIte, mul_zero]
        simp_rw [h2]
        rw [Finset.sum_ite_eq]
        simp [hEmbPos_eq]
      rw [hRight]
    · simp only [hi, ↓reduceIte]
      have hRight0 : (∑ j : Fin X₀_sd.card,
          z (Fin.natAdd K_sd.n j) *
            (Pi.single (fc1s1ProjVert K_sd X₀_sd (Fin.natAdd K_sd.n j)) (1 : ℝ) :
              Fin K_sd.n → ℝ) i) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        dsimp [fc1s1ProjVert]
        rw [Fin.addCases_right, Pi.single_eq_of_ne]
        · ring
        · intro hEq
          exact hi (hEq ▸ (X₀_sd.equivFin.symm j).2)
      rw [hRight0, add_zero]
  let X_neg : Finset (Fin M_split.n) := X₀_sd.image emb_neg
  let X_pos : Finset (Fin M_split.n) := X₀_sd.image emb_pos
  let X_both : Finset (Fin M_split.n) := X_neg ∪ X_pos
  have hEmbNeg_not_both : ∀ i : Fin K_sd.n, i ∉ X₀_sd → emb_neg i ∉ X_both := by
    intro i hi hmem
    rcases Finset.mem_union.mp hmem with hneg | hpos
    · rcases Finset.mem_image.mp hneg with ⟨x, hx, hEq⟩
      have hxi : x = i := by
        have := congrArg (fc1s1ProjVert K_sd X₀_sd) hEq
        rwa [hProj_neg, hProj_neg] at this
      exact hi (hxi ▸ hx)
    · rcases Finset.mem_image.mp hpos with ⟨x, hx, hEq⟩
      have hval := congrArg Fin.val hEq
      simp only [emb_pos, fc1s1EmbPos, emb_neg, fc1s1EmbNeg, hx, ↓reduceDIte,
        Fin.val_natAdd, Fin.val_castAdd] at hval
      have hi_lt := i.isLt
      omega
  have hProj_simplex : ∀ (s : Finset (Fin K_sd.n))
      (φ : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)),
      (∀ x : Fin K_sd.n, fc1s1ProjVert K_sd X₀_sd (φ x) = x) →
      ∀ z ∈ simplexCarrier (K_sd.n + X₀_sd.card) (s.image φ),
        π_split z ∈ simplexCarrier K_sd.n s := by
    intro s φ hφ z hz
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change 0 ≤ (∑ u : Fin (K_sd.n + X₀_sd.card),
        z u • (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ)) i
      rw [Finset.sum_apply]
      apply Finset.sum_nonneg
      intro u _
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs
      · exact mul_nonneg (hz.1 u) zero_le_one
      · simp
    · have hSum : (∑ i : Fin K_sd.n, π_split z i) =
          ∑ i : Fin K_sd.n, ∑ u : Fin (K_sd.n + X₀_sd.card),
            z u * (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (∑ u : Fin (K_sd.n + X₀_sd.card),
          z u • (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ)) i = _
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
      rw [hSum, Finset.sum_comm]
      have hInner : ∀ u : Fin (K_sd.n + X₀_sd.card),
          (∑ i : Fin K_sd.n,
            z u * (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ) i) = z u := by
        intro u
        rw [← Finset.mul_sum]
        have h1 : (∑ i : Fin K_sd.n,
            (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ) i) = 1 := by
          simp_rw [Pi.single_apply]
          rw [Finset.sum_ite_eq']
          simp
        rw [h1, mul_one]
      simp_rw [hInner]
      exact hz.2.1
    · intro i hi
      change (∑ u : Fin (K_sd.n + X₀_sd.card),
        z u • (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ)) i = 0
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro u _
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hu : u ∈ s.image φ
      · rcases Finset.mem_image.mp hu with ⟨x, hxs, rfl⟩
        rw [hφ x, Pi.single_eq_of_ne]
        · ring
        · intro hEq
          exact hi (hEq ▸ hxs)
      · rw [hz.2.2 u hu, zero_mul]
  have hSurfTri_sub : ∀ f ∈ fc1SurfTris K_sd X₀_sd, f ⊆ X₀_sd ∧ f.card = 3 := by
    intro f hf
    unfold fc1SurfTris at hf
    exact Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)
  have hMu_Ssd : ∀ w_sd ∈ S_sd_all, fc1sMu K_sd X₀_sd w_sd = 1 := by
    rintro w_sd ⟨f, hf, hw_f⟩
    have hf_sub : f ⊆ X₀_sd := (hSurfTri_sub f hf).1
    change ∑ x ∈ X₀_sd, w_sd x = 1
    rw [Finset.sum_subset (Finset.subset_univ X₀_sd)
      (fun x _ hx => hw_f.2.2 x (fun hxf => hx (hf_sub hxf)))]
    exact hw_f.2.1
  let S_neg_all := surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg))
  let S_pos_all := surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos))
  have hSide_neg_eq : S_side_all (-1) = S_neg_all := by
    dsimp [S_side_all, S_neg_all]
  have hSide_pos_eq : S_side_all 1 = S_pos_all := by
    dsimp [S_side_all, S_pos_all]
  have hCont_π : Continuous π_split := LinearMap.continuous_of_finiteDimensional π_split
  have hCont_μ : Continuous (fc1sMu K_sd X₀_sd) :=
    continuous_finsetSum X₀_sd (fun x _ => continuous_apply x)
  let Z_low : Set (Fin M_split.n → ℝ) :=
    {z ∈ M_split.carrier | fc1sMu K_sd X₀_sd (π_split z) ≤ 5 / 8}
  let W_low : Set (Fin K_sd.n → ℝ) :=
    {w_sd ∈ K_sd.carrier | fc1sMu K_sd X₀_sd w_sd ≤ 5 / 8}
  have hClosed_Zlow : IsClosed Z_low :=
    (hManComp M_split).isClosed.inter (isClosed_le (hCont_μ.comp hCont_π) continuous_const)
  have hComp_Zlow : IsCompact Z_low :=
    (hManComp M_split).of_isClosed_subset hClosed_Zlow Set.inter_subset_left
  have hZlow_int : Z_low ⊆ M_split.carrier \ (S_neg_all ∪ S_pos_all) := by
    rintro z ⟨hzM, hzle⟩
    refine ⟨hzM, fun hzS => ?_⟩
    have hπS : π_split z ∈ S_sd_all := by
      rcases hzS with hz_n | hz_p
      · exact hImg_neg.subset ⟨z, hz_n, rfl⟩
      · exact hImg_pos.subset ⟨z, hz_p, rfl⟩
    have h1 := hMu_Ssd (π_split z) hπS
    linarith
  have hInj_Zlow : Set.InjOn π_split Z_low := hInj_int.mono hZlow_int
  have hImg_Zlow : π_split '' Z_low = W_low := by
    ext w_sd
    constructor
    · rintro ⟨z, ⟨hzM, hzle⟩, rfl⟩
      refine ⟨?_, hzle⟩
      rw [← hImg_M]
      exact ⟨z, hzM, rfl⟩
    · rintro ⟨hwK, hwle⟩
      rw [← hImg_M] at hwK
      rcases hwK with ⟨z, hzM, rfl⟩
      exact ⟨z, ⟨hzM, hwle⟩, rfl⟩
  let π_inv_low : (Fin K_sd.n → ℝ) → (Fin M_split.n → ℝ) := fun w_sd =>
    @dite _ (w_sd ∈ π_split '' Z_low) (Classical.propDecidable _)
      (fun hw => Classical.choose hw) (fun _ => 0)
  have hLow_left : ∀ z ∈ Z_low, π_inv_low (π_split z) = z := by
    intro z hz
    have hw : π_split z ∈ π_split '' Z_low := ⟨z, hz, rfl⟩
    have hEq : π_inv_low (π_split z) = Classical.choose hw := by
      let _ : Decidable (π_split z ∈ π_split '' Z_low) := Classical.propDecidable _
      exact dite_eq_iff.mpr (Or.inl ⟨hw, rfl⟩)
    rw [hEq]
    exact hInj_Zlow (Classical.choose_spec hw).1 hz (Classical.choose_spec hw).2
  have hLow_cont : ContinuousOn π_inv_low W_low := by
    rw [← hImg_Zlow]
    exact hQuotCont Z_low π_split id π_inv_low hComp_Zlow hClosed_Zlow
      hCont_π.continuousOn continuousOn_id hLow_left
  have hLow_maps : Set.MapsTo π_inv_low W_low M_split.carrier := by
    intro w_sd hw
    have hw' : w_sd ∈ π_split '' Z_low := hImg_Zlow.symm ▸ hw
    have hEq : π_inv_low w_sd = Classical.choose hw' := by
      let _ : Decidable (w_sd ∈ π_split '' Z_low) := Classical.propDecidable _
      exact dite_eq_iff.mpr (Or.inl ⟨hw', rfl⟩)
    rw [hEq]
    exact (Classical.choose_spec hw').1.1
  have hLow_inv : ∀ w_sd ∈ K_sd.carrier, fc1sMu K_sd X₀_sd w_sd ≤ 5 / 8 →
      π_split (π_inv_low w_sd) = w_sd := by
    intro w_sd hwK hwle
    have hw' : w_sd ∈ π_split '' Z_low := hImg_Zlow.symm ▸ ⟨hwK, hwle⟩
    have hEq : π_inv_low w_sd = Classical.choose hw' := by
      let _ : Decidable (w_sd ∈ π_split '' Z_low) := Classical.propDecidable _
      exact dite_eq_iff.mpr (Or.inl ⟨hw', rfl⟩)
    rw [hEq]
    exact (Classical.choose_spec hw').2
  let σ_side_lift : ℤ → (Fin K_sd.n → ℝ) → (Fin M_split.n → ℝ) := fun ε w_sd =>
    @dite _ (w_sd ∈ π_split '' S_side_all ε) (Classical.propDecidable _)
      (fun hw => Classical.choose hw) (fun _ => 0)
  have hSideLift : ∀ ε : ℤ, (ε = -1 ∨ ε = 1) →
      ContinuousOn (σ_side_lift ε) S_sd_all ∧
      Set.MapsTo (σ_side_lift ε) S_sd_all (S_side_all ε) ∧
      S_side_all ε ⊆ M_split.carrier ∧
      ∀ z ∈ S_side_all ε, σ_side_lift ε (π_split z) = z := by
    intro ε hε
    have hSubM : S_side_all ε ⊆ M_split.carrier := by
      rintro z ⟨f', hf', hz⟩
      have hf'_or : f' ∈ (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg) ∨
          f' ∈ (fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos) := by
        rcases hε with rfl | rfl
        · exact Or.inl hf'
        · exact Or.inr hf'
      have hBdry : M_split.isBdryFace f' := hBdry_tris f' hf'_or
      have hLen : (M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t'))).length = 1 :=
        hBdry.2
      cases hL : M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) with
      | nil => rw [hL] at hLen; cases hLen
      | cons t' _ =>
        have ht'_filt : t' ∈ M_split.tets.filter (fun t' => decide (f' ⊆ zhTetFinset t')) := by
          rw [hL]; simp
        have ht'_mem : t' ∈ M_split.tets := (List.mem_filter.mp ht'_filt).1
        have hf'_sub : f' ⊆ zhTetFinset t' := of_decide_eq_true (List.mem_filter.mp ht'_filt).2
        exact ⟨t', ht'_mem, hz.1, hz.2.1, fun k hk => hz.2.2 k (fun hkf => hk (hf'_sub hkf))⟩
    have hImg_ε : π_split '' S_side_all ε = S_sd_all := by
      rcases hε with rfl | rfl
      · rw [hSide_neg_eq]; exact hImg_neg
      · rw [hSide_pos_eq]; exact hImg_pos
    have hInj_ε : Set.InjOn π_split (S_side_all ε) := by
      rcases hε with rfl | rfl
      · rw [hSide_neg_eq]; exact hInj_Sneg
      · rw [hSide_pos_eq]; exact hInj_Spos
    have hLeft_ε : ∀ z ∈ S_side_all ε, σ_side_lift ε (π_split z) = z := by
      intro z hz
      have hw : π_split z ∈ π_split '' S_side_all ε := ⟨z, hz, rfl⟩
      have hEq : σ_side_lift ε (π_split z) = Classical.choose hw := by
        let _ : Decidable (π_split z ∈ π_split '' S_side_all ε) := Classical.propDecidable _
        exact dite_eq_iff.mpr (Or.inl ⟨hw, rfl⟩)
      rw [hEq]
      exact hInj_ε (Classical.choose_spec hw).1 hz (Classical.choose_spec hw).2
    have hComp_ε : IsCompact (S_side_all ε) := hSurfComp _ _
    have hCont_ε : ContinuousOn (σ_side_lift ε) S_sd_all := by
      rw [← hImg_ε]
      exact hQuotCont (S_side_all ε) π_split id (σ_side_lift ε) hComp_ε hComp_ε.isClosed
        hCont_π.continuousOn continuousOn_id hLeft_ε
    have hMaps_ε : Set.MapsTo (σ_side_lift ε) S_sd_all (S_side_all ε) := by
      intro w_sd hw
      have hw' : w_sd ∈ π_split '' S_side_all ε := hImg_ε.symm ▸ hw
      have hEq : σ_side_lift ε w_sd = Classical.choose hw' := by
        let _ : Decidable (w_sd ∈ π_split '' S_side_all ε) := Classical.propDecidable _
        exact dite_eq_iff.mpr (Or.inl ⟨hw', rfl⟩)
      rw [hEq]
      exact (Classical.choose_spec hw').1
    exact ⟨hCont_ε, hMaps_ε, hSubM, hLeft_ε⟩
  let ρ_tilde : (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ) := fun z k =>
    if k ∈ X_both then z k / fc1sMu K_sd X₀_sd (π_split z) else 0
  let interp_split : ℝ → (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ) := fun lam z =>
    (1 - lam) • z + lam • ρ_tilde z
  have hMu_sum_both : ∀ z : Fin M_split.n → ℝ,
      (∑ k ∈ X_both, z k) = fc1sMu K_sd X₀_sd (π_split z) := by
    intro z
    let z' : Fin (K_sd.n + X₀_sd.card) → ℝ := z
    have h1 : (∑ k ∈ X₀_sd.image (fc1s1EmbNeg K_sd X₀_sd) ∪ X₀_sd.image (fc1s1EmbPos K_sd X₀_sd), z' k) =
        (∑ k ∈ X₀_sd.image (fc1s1EmbNeg K_sd X₀_sd), z' k) +
          (∑ k ∈ X₀_sd.image (fc1s1EmbPos K_sd X₀_sd), z' k) :=
      Finset.sum_union hDisj_X
    have h2 : (∑ k ∈ X₀_sd.image (fc1s1EmbNeg K_sd X₀_sd), z' k) =
        ∑ x ∈ X₀_sd, z' (fc1s1EmbNeg K_sd X₀_sd x) :=
      Finset.sum_image (fun a _ b _ h => hInj_neg h)
    have h3 : (∑ k ∈ X₀_sd.image (fc1s1EmbPos K_sd X₀_sd), z' k) =
        ∑ x ∈ X₀_sd, z' (fc1s1EmbPos K_sd X₀_sd x) :=
      Finset.sum_image (fun a _ b _ h => hInj_pos h)
    exact (h1.trans (congrArg₂ (· + ·) h2 h3)).trans (hMu_split z).symm
  have hInt_0 : ∀ z : Fin M_split.n → ℝ, interp_split 0 z = z := by
    intro z
    dsimp [interp_split]
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have hInt_cont : ContinuousOn (fun p : ℝ × (Fin M_split.n → ℝ) => interp_split p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K_sd X₀_sd (π_split z)}) := by
    rw [continuousOn_pi]
    intro k
    change ContinuousOn
      (fun p : ℝ × (Fin M_split.n → ℝ) => (1 - p.1) * p.2 k + p.1 * ρ_tilde p.2 k) _
    have h1 : ContinuousOn (fun p : ℝ × (Fin M_split.n → ℝ) => (1 - p.1) * p.2 k)
        (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K_sd X₀_sd (π_split z)}) :=
      (continuousOn_const.sub continuous_fst.continuousOn).mul
        ((continuous_apply k).comp continuous_snd).continuousOn
    have hρk : ContinuousOn (fun p : ℝ × (Fin M_split.n → ℝ) => ρ_tilde p.2 k)
        (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K_sd X₀_sd (π_split z)}) := by
      dsimp [ρ_tilde]
      by_cases hk : k ∈ X_both
      · simp only [hk, ↓reduceIte]
        exact ContinuousOn.div
          ((continuous_apply k).comp continuous_snd).continuousOn
          (hCont_μ.comp (hCont_π.comp continuous_snd)).continuousOn
          (fun p hp => ne_of_gt hp.2.2)
      · simp only [hk, ↓reduceIte]
        exact continuousOn_const
    exact h1.add (continuous_fst.continuousOn.mul hρk)
  have hInt_maps : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ M_split.carrier,
      0 < fc1sMu K_sd X₀_sd (π_split z) → interp_split lam z ∈ M_split.carrier := by
    rintro lam ⟨hlam0, hlam1⟩ z ⟨t', ht', hz_t⟩ hμ_pos
    have hρ_simp : ρ_tilde z ∈ zhSimplexCarrier M_split.n (zhTetFinset t') := by
      refine ⟨?_, ?_, ?_⟩
      · intro k
        dsimp [ρ_tilde]
        by_cases hk : k ∈ X_both
        · simp only [hk, ↓reduceIte]
          exact div_nonneg (hz_t.1 k) hμ_pos.le
        · simp only [hk, ↓reduceIte, le_refl]
      · dsimp [ρ_tilde]
        rw [Finset.sum_ite_mem_eq X_both (fun k => z k / fc1sMu K_sd X₀_sd (π_split z)),
          ← Finset.sum_div, hMu_sum_both z]
        exact div_self hμ_pos.ne'
      · intro k hk
        dsimp [ρ_tilde]
        rw [hz_t.2.2 k hk, zero_div, ite_self]
    refine ⟨t', ht', ?_, ?_, ?_⟩
    · intro k
      change 0 ≤ (1 - lam) * z k + lam * ρ_tilde z k
      exact add_nonneg (mul_nonneg (by linarith) (hz_t.1 k)) (mul_nonneg hlam0 (hρ_simp.1 k))
    · have hSum : (∑ k : Fin M_split.n, interp_split lam z k) =
          (1 - lam) * (∑ k : Fin M_split.n, z k) + lam * (∑ k : Fin M_split.n, ρ_tilde z k) := by
        dsimp [interp_split]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hSum, hz_t.2.1, hρ_simp.2.1]
      ring
    · intro k hk
      change (1 - lam) * z k + lam * ρ_tilde z k = 0
      rw [hz_t.2.2 k hk, hρ_simp.2.2 k hk]
      ring
  have hInt_1 : ∀ z ∈ M_split.carrier, 0 < fc1sMu K_sd X₀_sd (π_split z) →
      interp_split 1 z ∈ S_side_all (-1) ∪ S_side_all 1 ∧
      ∀ i : Fin K_sd.n,
        π_split (interp_split 1 z) i =
          if i ∈ X₀_sd then (π_split z) i / fc1sMu K_sd X₀_sd (π_split z) else 0 := by
    intro z hzM hμ_pos
    have hEq1 : interp_split 1 z = ρ_tilde z := by
      dsimp [interp_split]
      rw [sub_self, zero_smul, one_smul, zero_add]
    have hCoord : ∀ i : Fin K_sd.n,
        π_split (interp_split 1 z) i =
          if i ∈ X₀_sd then (π_split z) i / fc1sMu K_sd X₀_sd (π_split z) else 0 := by
      intro i
      rw [hEq1, hPi_coord (ρ_tilde z) i]
      let u_neg : Fin M_split.n := emb_neg i
      let u_pos : Fin M_split.n := emb_pos i
      by_cases hi : i ∈ X₀_sd
      · simp only [hi, ↓reduceIte]
        have hneg_in : u_neg ∈ X_both :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
        have hpos_in : u_pos ∈ X_both :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
        have h1 : ρ_tilde z u_neg = z u_neg / fc1sMu K_sd X₀_sd (π_split z) :=
          ite_eq_iff.mpr (Or.inl ⟨hneg_in, rfl⟩)
        have h2 : ρ_tilde z u_pos = z u_pos / fc1sMu K_sd X₀_sd (π_split z) :=
          ite_eq_iff.mpr (Or.inl ⟨hpos_in, rfl⟩)
        have h3 : (π_split z) i = z u_neg + z u_pos :=
          (hPi_coord z i).trans (ite_eq_iff.mpr (Or.inl ⟨hi, rfl⟩))
        exact ((congrArg₂ (· + ·) h1 h2).trans (add_div _ _ _).symm).trans
          (congrArg (· / fc1sMu K_sd X₀_sd (π_split z)) h3.symm)
      · simp only [hi, ↓reduceIte]
        have hnot_in : u_neg ∉ X_both := hEmbNeg_not_both i hi
        exact (ite_eq_iff.mpr (Or.inr ⟨hnot_in, rfl⟩) : ρ_tilde z u_neg = 0)
    refine ⟨?_, hCoord⟩
    have hρM : interp_split 1 z ∈ M_split.carrier :=
      hInt_maps 1 ⟨zero_le_one, le_rfl⟩ z hzM hμ_pos
    have hπK : π_split (interp_split 1 z) ∈ K_sd.carrier := by
      rw [← hImg_M]
      exact ⟨interp_split 1 z, hρM, rfl⟩
    have hMu1 : fc1sMu K_sd X₀_sd (π_split (interp_split 1 z)) = 1 := by
      change (∑ i ∈ X₀_sd, π_split (interp_split 1 z) i) = 1
      have hCongr : (∑ i ∈ X₀_sd, π_split (interp_split 1 z) i) =
          ∑ i ∈ X₀_sd, (π_split z i / fc1sMu K_sd X₀_sd (π_split z)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hCoord i]
        simp only [hi, ↓reduceIte]
      rw [hCongr, ← Finset.sum_div]
      exact div_self hμ_pos.ne'
    have hπS : π_split (interp_split 1 z) ∈ S_sd_all :=
      (hMu_sd (π_split (interp_split 1 z)) hπK).2.1.mp hMu1
    by_contra hnot
    have hnot' : interp_split 1 z ∉ S_neg_all ∪ S_pos_all := by
      rwa [← hSide_neg_eq, ← hSide_pos_eq]
    have hInDiff : π_split (interp_split 1 z) ∈ K_sd.carrier \ S_sd_all := by
      rw [← hImg_int]
      exact ⟨interp_split 1 z, ⟨hρM, hnot'⟩, rfl⟩
    exact hInDiff.2 hπS
  have hDisj_sides : Disjoint (S_side_all (-1)) (S_side_all 1) := by
    rw [Set.disjoint_left]
    rintro z ⟨f₁', hf₁', hz₁⟩ ⟨f₂', hf₂', hz₂⟩
    have hne : ((-1 : ℤ) = 1) = False := by decide
    simp only [hne, List.mem_map] at hf₁'
    simp only [List.mem_map] at hf₂'
    rcases hf₁' with ⟨f₁, hf₁, rfl⟩
    rcases hf₂' with ⟨f₂, hf₂, rfl⟩
    have hf₁_sub : f₁ ⊆ X₀_sd := (hSurfTri_sub f₁ hf₁).1
    have hf₂_sub : f₂ ⊆ X₀_sd := (hSurfTri_sub f₂ hf₂).1
    have hAll0 : ∀ k : Fin M_split.n, z k = 0 := by
      intro k
      by_cases hk : k ∈ f₁.image emb_neg
      · have hk_neg : k ∈ X_neg := Finset.image_subset_image hf₁_sub hk
        have hk_not_pos : k ∉ X_pos := Finset.disjoint_left.mp hDisj_X hk_neg
        exact hz₂.2.2 k (fun hk₂ => hk_not_pos (Finset.image_subset_image hf₂_sub hk₂))
      · exact hz₁.2.2 k hk
    have hSum0 : (∑ k : Fin M_split.n, z k) = 0 :=
      Finset.sum_eq_zero (fun k _ => hAll0 k)
    linarith [hz₁.2.1]
  have hReflTrans_symm : ∀ {u v : Fin K_sd.n},
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) u v →
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      rcases hab with ⟨f, hf, ha, hb⟩
      exact (Relation.ReflTransGen.single ⟨f, hf, hb, ha⟩).trans ih
  have hCompDisj : ∀ C₁ ∈ fc1SurfComps K_sd X₀_sd, ∀ C₂ ∈ fc1SurfComps K_sd X₀_sd,
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hNe
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exfalso
    apply hNe
    rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
    have hu₁' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu₁
    have hu₂' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu₂
    have hv₁₂ : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) v₁ v₂ :=
      hu₁'.2.trans (hReflTrans_symm hu₂'.2)
    have hv₂₁ : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) v₂ v₁ :=
      hu₂'.2.trans (hReflTrans_symm hu₁'.2)
    ext w
    simp only [fc1CompVerts, @Finset.mem_filter _ _ (Classical.decPred _)]
    exact ⟨fun ⟨hwX, h₁w⟩ => ⟨hwX, hv₂₁.trans h₁w⟩,
           fun ⟨hwX, h₂w⟩ => ⟨hwX, hv₁₂.trans h₂w⟩⟩
  have hDisj_comp : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      ∀ C₁ ∈ fc1SurfComps K_sd X₀_sd, ∀ C₂ ∈ fc1SurfComps K_sd X₀_sd,
      C₁ ≠ C₂ → Disjoint (S_comp_side_sd C₁ ε) (S_comp_side_sd C₂ ε) := by
    intro ε _hε C₁ hC₁ C₂ hC₂ hNe
    let emb_ε := if ε = 1 then emb_pos else emb_neg
    have hInj_ε : Function.Injective emb_ε := by
      dsimp [emb_ε]; split_ifs; exact hInj_pos; exact hInj_neg
    have hDisjC : Disjoint C₁ C₂ := hCompDisj C₁ hC₁ C₂ hC₂ hNe
    rw [Set.disjoint_left]
    rintro z ⟨f₁', hf₁', hz₁⟩ ⟨f₂', hf₂', hz₂⟩
    rcases List.mem_map.mp hf₁' with ⟨f₁, hf₁_filt, rfl⟩
    rcases List.mem_map.mp hf₂' with ⟨f₂, hf₂_filt, rfl⟩
    have hf₁_C : f₁ ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf₁_filt).2
    have hf₂_C : f₂ ⊆ C₂ := of_decide_eq_true (List.mem_filter.mp hf₂_filt).2
    have hAll0 : ∀ k : Fin M_split.n, z k = 0 := by
      intro k
      by_cases hk : k ∈ f₁.image emb_ε
      · rcases Finset.mem_image.mp hk with ⟨x₁, hx₁, rfl⟩
        apply hz₂.2.2
        intro hk₂
        rcases Finset.mem_image.mp hk₂ with ⟨x₂, hx₂, hEq⟩
        have hx12 : x₁ = x₂ := hInj_ε hEq.symm
        exact Finset.disjoint_left.mp hDisjC (hf₁_C hx₁) (hx12 ▸ hf₂_C hx₂)
      · exact hz₁.2.2 k hk
    have hSum0 : (∑ k : Fin M_split.n, z k) = 0 :=
      Finset.sum_eq_zero (fun k _ => hAll0 k)
    linarith [hz₁.2.1]
  have hPointComp : ∀ (ε : ℤ) (z : Fin M_split.n → ℝ),
      z ∈ S_side_all ε → ∃ C_sd ∈ fc1SurfComps K_sd X₀_sd, z ∈ S_comp_side_sd C_sd ε := by
    rintro ε z ⟨f', hf', hz⟩
    rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
    obtain ⟨hf_sub, hf_card⟩ := hSurfTri_sub f hf
    have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
    rcases hf_ne with ⟨v₀, hv₀⟩
    let C_sd := fc1CompVerts K_sd X₀_sd v₀
    have hCsd_mem : C_sd ∈ fc1SurfComps K_sd X₀_sd :=
      Finset.mem_image_of_mem _ (hf_sub hv₀)
    have hf_Csd : f ⊆ C_sd := by
      intro u hu
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hf_sub hu, Relation.ReflTransGen.single ⟨f, hf, hv₀, hu⟩⟩
    refine ⟨C_sd, hCsd_mem, f.image (if ε = 1 then emb_pos else emb_neg), ?_, hz⟩
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hf_Csd⟩, rfl⟩
  have hClassifyRim : ∀ (N : ℕ) (B : Set (Fin N → ℝ))
      (g : (Fin N → ℝ) → (Fin M_split.n → ℝ)),
      B.Nonempty → IsPreconnected B → ContinuousOn g B →
      Set.MapsTo g B (S_side_all (-1) ∪ S_side_all 1) →
      ∃ C_sd ∈ fc1SurfComps K_sd X₀_sd, ∃ ε : ℤ,
        (ε = -1 ∨ ε = 1) ∧
        Set.MapsTo g B (S_comp_side_sd C_sd ε) ∧
        S_comp_side_sd C_sd ε ⊆ S_side_all ε ∧
        ∀ z ∈ S_comp_side_sd C_sd ε,
          π_split z ∈ surf2Carrier K_sd.n
            ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))) := by
    intro N B g ⟨b₀, hb₀⟩ hPreB hCont_g hMaps_g
    have hPreImg : IsPreconnected (g '' B) := hPreB.image g hCont_g
    have hImgSub : g '' B ⊆ S_side_all (-1) ∪ S_side_all 1 := by
      rintro _ ⟨b, hb, rfl⟩
      exact hMaps_g hb
    have hInterSides : (g '' B) ∩ (S_side_all (-1) ∩ S_side_all 1) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hDisj_sides, Set.inter_empty]
    have hSideOr : g '' B ⊆ S_side_all (-1) ∨ g '' B ⊆ S_side_all 1 :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp hPreImg)
        (S_side_all (-1)) (S_side_all 1)
        (hSurfComp _ _).isClosed (hSurfComp _ _).isClosed hImgSub hInterSides
    obtain ⟨ε, hε, hImg_ε⟩ : ∃ ε : ℤ, (ε = -1 ∨ ε = 1) ∧ g '' B ⊆ S_side_all ε := by
      rcases hSideOr with hneg | hpos
      · exact ⟨-1, Or.inl rfl, hneg⟩
      · exact ⟨1, Or.inr rfl, hpos⟩
    obtain ⟨C_sd, hCsd_mem, hgb₀_C⟩ := hPointComp ε (g b₀) (hImg_ε ⟨b₀, hb₀, rfl⟩)
    let U₁ : Set (Fin M_split.n → ℝ) := S_comp_side_sd C_sd ε
    let U₂ : Set (Fin M_split.n → ℝ) :=
      ⋃ C' ∈ (fc1SurfComps K_sd X₀_sd).erase C_sd, S_comp_side_sd C' ε
    have hClosedU₁ : IsClosed U₁ := (hSurfComp _ _).isClosed
    have hClosedU₂ : IsClosed U₂ :=
      isClosed_biUnion_finset (fun C' _ => (hSurfComp _ _).isClosed)
    have hSubU12 : g '' B ⊆ U₁ ∪ U₂ := by
      intro z hz
      obtain ⟨C', hC'_mem, hz_C'⟩ := hPointComp ε z (hImg_ε hz)
      by_cases hEq : C' = C_sd
      · left; dsimp [U₁]; rwa [← hEq]
      · right; exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hEq, hC'_mem⟩) hz_C'
    have hDisjU12 : U₁ ∩ U₂ = ∅ := by
      ext z
      simp only [U₁, U₂, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz₁, C', hC'_er, hz₂⟩
      obtain ⟨hNe, hC'_mem⟩ := Finset.mem_erase.mp hC'_er
      exact Set.disjoint_left.mp (hDisj_comp ε hε C_sd hCsd_mem C' hC'_mem (Ne.symm hNe)) hz₁ hz₂
    have hInterU12 : (g '' B) ∩ (U₁ ∩ U₂) = ∅ := by
      rw [hDisjU12, Set.inter_empty]
    have hUOr : g '' B ⊆ U₁ ∨ g '' B ⊆ U₂ :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp hPreImg)
        U₁ U₂ hClosedU₁ hClosedU₂ hSubU12 hInterU12
    have hImgU₁ : g '' B ⊆ U₁ := by
      rcases hUOr with h1 | h2
      · exact h1
      · exfalso
        have hgb₀_both : g b₀ ∈ U₁ ∩ U₂ := ⟨hgb₀_C, h2 ⟨b₀, hb₀, rfl⟩⟩
        rw [hDisjU12] at hgb₀_both
        exact hgb₀_both
    have hSubSide : S_comp_side_sd C_sd ε ⊆ S_side_all ε := by
      rintro z ⟨f', hf', hz⟩
      rcases List.mem_map.mp hf' with ⟨f, hf_filt, rfl⟩
      exact ⟨_, List.mem_map.mpr ⟨f, (List.mem_filter.mp hf_filt).1, rfl⟩, hz⟩
    have hProjComp : ∀ z ∈ S_comp_side_sd C_sd ε,
        π_split z ∈ surf2Carrier K_sd.n
          ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))) := by
      rintro z ⟨f', hf', hz⟩
      rcases List.mem_map.mp hf' with ⟨f, hf_filt, rfl⟩
      refine ⟨f, hf_filt, hProj_simplex f (if ε = 1 then emb_pos else emb_neg) ?_ z hz⟩
      intro x
      split_ifs
      · exact hProj_pos x
      · exact hProj_neg x
    exact ⟨C_sd, hCsd_mem, ε, hε, fun b hb => hImgU₁ ⟨b, hb, rfl⟩, hSubSide, hProjComp⟩
  have hVFanPush : ∀ (C_star : Finset (Fin K.n)) (ε_star : ℤ)
      (γ₀_raw : ℝ → (Fin M_split.n → ℝ)),
      C_star ∈ fc1SurfComps K X₀ →
      (ε_star = -1 ∨ ε_star = 1) →
      ContinuousOn γ₀_raw (Set.Icc (0 : ℝ) 1) →
      γ₀_raw 0 = γ₀_raw 1 →
      Set.MapsTo γ₀_raw (Set.Icc (0 : ℝ) 1) (S_comp_side_sd (C_sd_of C_star) ε_star) →
      IsZHNullhomotopicLoopIn M_split.carrier γ₀_raw →
      ¬ IsZHNullhomotopicLoopIn S_sd_all (fun t => π_split (γ₀_raw t)) →
      let emb_side := if ε_star = 1 then emb_pos else emb_neg
      let O_B := {z : Fin M_split.n → ℝ |
        1 / 2 < (∑ u ∈ (C_sd_of C_star).image emb_side, z u) ∧
        (∑ u ∈ V_bdry_split, z u) < 1 / 4}
      ∃ γ₀ : ℝ → (Fin M_split.n → ℝ),
        ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
        γ₀ 0 = γ₀ 1 ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M_split.bdryCarrier) ∧
        IsZHNullhomotopicLoopIn M_split.carrier γ₀ ∧
        ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_split.bdryCarrier) γ₀ := by
    intro C_star ε_star γ₀_raw hC_star hε_star hCont_raw hClosed_raw hMaps_raw
      hNull_raw hEss_raw_sd emb_side O_B
    obtain ⟨_hOpen_OB, hOB_eq, R, hR_cont, hR_maps, hR_01, _hR_lt⟩ :=
      hVFan C_star hC_star ε_star hε_star
    let S_C_side := S_comp_side_sd (C_sd_of C_star) ε_star
    have hSC_sub_side : S_C_side ⊆ S_side_all ε_star := by
      rintro z ⟨f', hf', hz⟩
      rcases List.mem_map.mp hf' with ⟨f, hf_filt, rfl⟩
      exact ⟨_, List.mem_map.mpr ⟨f, (List.mem_filter.mp hf_filt).1, rfl⟩, hz⟩
    have hSC_sub_M : S_C_side ⊆ M_split.carrier :=
      hSC_sub_side.trans (hSideLift ε_star hε_star).2.2.1
    have hSC_proj_Ssd : ∀ z ∈ S_C_side, π_split z ∈ S_sd_all := by
      intro z hz
      have hz_side := hSC_sub_side hz
      rcases hε_star with rfl | rfl
      · have hz_n : z ∈ S_neg_all := hz_side
        exact hImg_neg.subset ⟨z, hz_n, rfl⟩
      · have hz_p : z ∈ S_pos_all := hz_side
        exact hImg_pos.subset ⟨z, hz_p, rfl⟩
    let γ₀ : ℝ → (Fin M_split.n → ℝ) := fun t => R (1, γ₀_raw t)
    have hγ₀_cont : ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) :=
      hR_cont.comp (continuousOn_const.prodMk hCont_raw)
        (fun t ht => ⟨⟨zero_le_one, le_rfl⟩, hMaps_raw ht⟩)
    have hγ₀_closed : γ₀ 0 = γ₀ 1 := by
      dsimp [γ₀]
      rw [hClosed_raw]
    have hγ₀_maps : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M_split.bdryCarrier) := by
      intro t ht
      rw [hOB_eq]
      exact ⟨hR_maps 1 ⟨zero_le_one, le_rfl⟩ (γ₀_raw t) (hMaps_raw ht),
        (hR_01 (γ₀_raw t) (hMaps_raw ht)).2⟩
    let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let Q₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let Q₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hQ_eq : Q = Q₁ ∪ Q₂ := by
      ext ⟨s, t⟩
      simp only [Q, Q₁, Q₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_total s (1 / 2) with h | h
        · exact Or.inl ⟨⟨hs0, h⟩, ht⟩
        · exact Or.inr ⟨⟨h, hs1⟩, ht⟩
      · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
    have hClosed_Q₁ : IsClosed Q₁ := isClosed_Icc.prod isClosed_Icc
    have hClosed_Q₂ : IsClosed Q₂ := isClosed_Icc.prod isClosed_Icc
    have hArith_mid1 : (1 - 2 * (1 / 2 : ℝ)) = 0 := by ring
    have hArith_mid2 : (2 * (1 / 2 : ℝ) - 1) = 0 := by ring
    have hArith_mid3 : (2 * (1 / 2 : ℝ)) = 1 := by ring
    have hArith_end0 : (1 - 2 * (0 : ℝ)) = 1 := by ring
    have hArith_end1 : (2 * (1 : ℝ) - 1) = 1 := by ring
    have hArith_dbl0 : (2 * (0 : ℝ)) = 0 := by ring
    have hγ₀_null : IsZHNullhomotopicLoopIn M_split.carrier γ₀ := by
      obtain ⟨H_raw, z₀, hz₀, hHr_cont, hHr_maps, hHr_per, hHr_end⟩ := hNull_raw
      let H₀ : ℝ × ℝ → (Fin M_split.n → ℝ) := fun p =>
        @ite _ (p.1 ≤ 1 / 2) (Classical.propDecidable _)
          (R (1 - 2 * p.1, γ₀_raw p.2))
          (H_raw (2 * p.1 - 1, p.2))
      have hH₀_Q₁ : ContinuousOn H₀ Q₁ := by
        have hf₁ : ContinuousOn (fun p : ℝ × ℝ => R (1 - 2 * p.1, γ₀_raw p.2)) Q₁ :=
          hR_cont.comp
            ((continuousOn_const.sub
              (continuousOn_const.mul continuous_fst.continuousOn)).prodMk
              (hCont_raw.comp continuous_snd.continuousOn (fun p hp => hp.2)))
            (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hMaps_raw hp.2⟩)
        refine hf₁.congr ?_
        intro p hp
        exact ite_eq_iff.mpr (Or.inl ⟨hp.1.2, rfl⟩)
      have hH₀_Q₂ : ContinuousOn H₀ Q₂ := by
        have hf₂ : ContinuousOn (fun p : ℝ × ℝ => H_raw (2 * p.1 - 1, p.2)) Q₂ :=
          hHr_cont.comp
            (((continuousOn_const.mul continuous_fst.continuousOn).sub
              continuousOn_const).prodMk continuous_snd.continuousOn)
            (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
        refine hf₂.congr ?_
        intro p hp
        by_cases hle : p.1 ≤ 1 / 2
        · have hp1 : p.1 = 1 / 2 := le_antisymm hle hp.1.1
          have hEq : H₀ p = R (1 - 2 * p.1, γ₀_raw p.2) :=
            ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩)
          dsimp only
          rw [hEq, hp1, hArith_mid1, hArith_mid2]
          exact ((hR_01 (γ₀_raw p.2) (hMaps_raw hp.2)).1).trans ((hHr_end p.2 hp.2).1).symm
        · exact ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩)
      have hH₀_cont : ContinuousOn H₀ Q := by
        rw [hQ_eq]
        exact hH₀_Q₁.union_of_isClosed hH₀_Q₂ hClosed_Q₁ hClosed_Q₂
      refine ⟨H₀, z₀, hz₀, hH₀_cont, ?_, ?_, ?_⟩
      · intro s hs t ht
        by_cases hle : s ≤ 1 / 2
        · rw [show H₀ (s, t) = R (1 - 2 * s, γ₀_raw t) from ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩)]
          exact hSC_sub_M (hR_maps (1 - 2 * s) ⟨by linarith, by linarith [hs.1]⟩
            (γ₀_raw t) (hMaps_raw ht))
        · rw [show H₀ (s, t) = H_raw (2 * s - 1, t) from ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩)]
          exact hHr_maps (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
      · intro s hs
        by_cases hle : s ≤ 1 / 2
        · rw [show H₀ (s, 0) = R (1 - 2 * s, γ₀_raw 0) from ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩),
              show H₀ (s, 1) = R (1 - 2 * s, γ₀_raw 1) from ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩),
              hClosed_raw]
        · rw [show H₀ (s, 0) = H_raw (2 * s - 1, 0) from ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩),
              show H₀ (s, 1) = H_raw (2 * s - 1, 1) from ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩)]
          exact hHr_per (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      · intro t ht
        constructor
        · rw [show H₀ (0, t) = R (1 - 2 * (0 : ℝ), γ₀_raw t) from
            ite_eq_iff.mpr (Or.inl ⟨by norm_num, rfl⟩), hArith_end0]
        · rw [show H₀ (1, t) = H_raw (2 * (1 : ℝ) - 1, t) from
            ite_eq_iff.mpr (Or.inr ⟨by norm_num, rfl⟩), hArith_end1]
          exact (hHr_end t ht).2
    have hγ₀_ess : ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_split.bdryCarrier) γ₀ := by
      rintro ⟨H_bad, z_bad, hz_bad, hHb_cont, hHb_maps, hHb_per, hHb_end⟩
      have hOB_sub_SC : O_B ∩ M_split.bdryCarrier ⊆ S_C_side := by
        rw [hOB_eq]
        exact fun z hz => hz.1
      let H_comb : ℝ × ℝ → (Fin M_split.n → ℝ) := fun p =>
        @ite _ (p.1 ≤ 1 / 2) (Classical.propDecidable _)
          (R (2 * p.1, γ₀_raw p.2))
          (H_bad (2 * p.1 - 1, p.2))
      have hHc_Q₁ : ContinuousOn H_comb Q₁ := by
        have hg₁ : ContinuousOn (fun p : ℝ × ℝ => R (2 * p.1, γ₀_raw p.2)) Q₁ :=
          hR_cont.comp
            ((continuousOn_const.mul continuous_fst.continuousOn).prodMk
              (hCont_raw.comp continuous_snd.continuousOn (fun p hp => hp.2)))
            (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hMaps_raw hp.2⟩)
        refine hg₁.congr ?_
        intro p hp
        exact ite_eq_iff.mpr (Or.inl ⟨hp.1.2, rfl⟩)
      have hHc_Q₂ : ContinuousOn H_comb Q₂ := by
        have hg₂ : ContinuousOn (fun p : ℝ × ℝ => H_bad (2 * p.1 - 1, p.2)) Q₂ :=
          hHb_cont.comp
            (((continuousOn_const.mul continuous_fst.continuousOn).sub
              continuousOn_const).prodMk continuous_snd.continuousOn)
            (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
        refine hg₂.congr ?_
        intro p hp
        by_cases hle : p.1 ≤ 1 / 2
        · have hp1 : p.1 = 1 / 2 := le_antisymm hle hp.1.1
          have hEq : H_comb p = R (2 * p.1, γ₀_raw p.2) :=
            ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩)
          dsimp only
          rw [hEq, hp1, hArith_mid2, hArith_mid3]
          exact ((hHb_end p.2 hp.2).1).symm
        · exact ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩)
      have hHc_cont : ContinuousOn H_comb Q := by
        rw [hQ_eq]
        exact hHc_Q₁.union_of_isClosed hHc_Q₂ hClosed_Q₁ hClosed_Q₂
      have hHc_maps : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          H_comb (s, t) ∈ S_C_side := by
        intro s hs t ht
        by_cases hle : s ≤ 1 / 2
        · rw [show H_comb (s, t) = R (2 * s, γ₀_raw t) from ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩)]
          exact hR_maps (2 * s) ⟨by linarith [hs.1], by linarith⟩ (γ₀_raw t) (hMaps_raw ht)
        · rw [show H_comb (s, t) = H_bad (2 * s - 1, t) from ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩)]
          exact hOB_sub_SC (hHb_maps (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht)
      apply hEss_raw_sd
      refine ⟨fun p => π_split (H_comb p), π_split z_bad,
        hSC_proj_Ssd z_bad (hOB_sub_SC hz_bad),
        hCont_π.comp_continuousOn hHc_cont,
        fun s hs t ht => hSC_proj_Ssd _ (hHc_maps s hs t ht), ?_, ?_⟩
      · intro s hs
        apply congrArg π_split
        by_cases hle : s ≤ 1 / 2
        · rw [show H_comb (s, 0) = R (2 * s, γ₀_raw 0) from ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩),
              show H_comb (s, 1) = R (2 * s, γ₀_raw 1) from ite_eq_iff.mpr (Or.inl ⟨hle, rfl⟩),
              hClosed_raw]
        · rw [show H_comb (s, 0) = H_bad (2 * s - 1, 0) from ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩),
              show H_comb (s, 1) = H_bad (2 * s - 1, 1) from ite_eq_iff.mpr (Or.inr ⟨hle, rfl⟩)]
          exact hHb_per (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      · intro t ht
        constructor
        · apply congrArg π_split
          rw [show H_comb (0, t) = R (2 * (0 : ℝ), γ₀_raw t) from
            ite_eq_iff.mpr (Or.inl ⟨by norm_num, rfl⟩), hArith_dbl0]
          exact (hR_01 (γ₀_raw t) (hMaps_raw ht)).1
        · apply congrArg π_split
          rw [show H_comb (1, t) = H_bad (2 * (1 : ℝ) - 1, t) from
            ite_eq_iff.mpr (Or.inr ⟨by norm_num, rfl⟩), hArith_end1]
          exact (hHb_end t ht).2
    exact ⟨γ₀, hγ₀_cont, hγ₀_closed, hγ₀_maps, hγ₀_null, hγ₀_ess⟩
  exact ⟨π_inv_low, σ_side_lift, interp_split, hLow_cont, hLow_maps, hLow_inv,
    hInt_0, hInt_cont, hInt_maps, hInt_1, hSideLift, hClassifyRim, hVFanPush⟩


theorem cut2sh_extract_vfan_pushed_split_loop : CombDisk2SquareParamProp →
    (∀ (m : ℕ) (Deep : Finset (GridVert m)),
      2 ≤ m →
      (∀ u ∈ Deep, ¬ isGridBdryVert m u) →
      ∃ (N_D : ℕ)
        (geom_D : (Fin N_D → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (tris_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (cyc_of : Finset (GridVert m) → List (Fin N_D))
        (comps : List (Finset (GridVert m)))
        (filled_of : Finset (GridVert m) → Finset (GridVert m))
        (holes_of : Finset (GridVert m) → List (Finset (GridVert m)))
        (tris_int_of tris_col_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (lam_bdry : Finset (GridVert m) → (Fin N_D → ℝ) → ℝ),
        FC1SCKuhnSd1LaminarSpec m Deep N_D geom_D tris_of cyc_of
          comps filled_of holes_of tris_int_of tris_col_of lam_bdry) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀ : Finset (Fin K.n))
      (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
      (∃ (C₀ : Finset (Fin K.n)) (γ_init : ℝ → (Fin K.n → ℝ)),
        C₀ ∈ fc1SurfComps K X₀ ∧
        0 < cut2CompWeight K X₀ C₀ ∧
        ContinuousOn γ_init (Set.Icc (0 : ℝ) 1) ∧
        γ_init 0 = γ_init 1 ∧
        Set.MapsTo γ_init (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀)))) ∧
        IsZHNullhomotopicLoopIn K.carrier γ_init ∧
        ¬ IsZHNullhomotopicLoopIn
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀))))
            γ_init) →
      (∀ (C' : Finset (Fin K.n)) (γ : ℝ → (Fin K.n → ℝ)),
        C' ∈ fc1SurfComps K X₀ →
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C')))) →
        IsZHNullhomotopicLoopIn K.carrier γ →
        ¬ IsZHNullhomotopicLoopIn
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C'))))
            γ →
        0 < cut2CompWeight K X₀ C') →
      ∀ (K_sd : ZHCombMan3)
        (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (X₀_sd : Finset (Fin K_sd.n))
        (σ_sd : Fin K_sd.n → ℤ)
        (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
        (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card))),
        Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
          K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
        ∃ (C_star : Finset (Fin K.n))
          (ε_star : ℤ)
          (γ₀ : ℝ → (Fin (K_sd.n + X₀_sd.card) → ℝ)),
          let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
          let emb_side := if ε_star = 1 then fc1s1EmbPos K_sd X₀_sd else fc1s1EmbNeg K_sd X₀_sd
          let O_B := {z : Fin M_split.n → ℝ |
            1 / 2 < (∑ u ∈ (C_sd_of C_star).image emb_side, z u) ∧
            (∑ u ∈ V_bdry_split, z u) < 1 / 4}
          C_star ∈ fc1SurfComps K X₀ ∧
          0 < cut2CompWeight K X₀ C_star ∧
          (ε_star = -1 ∨ ε_star = 1) ∧
          ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) ∧
          γ₀ 0 = γ₀ 1 ∧
          Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M_split.bdryCarrier) ∧
          IsZHNullhomotopicLoopIn M_split.carrier γ₀ ∧
          ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_split.bdryCarrier) γ₀ :=
by
  intro hDiskParam hKuhn W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K hInitLoop hWeightPos
    K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split hSplitRetr
  let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
  let π_split := fc1s1SplitPi K_sd X₀_sd
  let emb_neg := fc1s1EmbNeg K_sd X₀_sd
  let emb_pos := fc1s1EmbPos K_sd X₀_sd
  let S_sd_all := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
  let S_side_all : ℤ → Set (Fin M_split.n → ℝ) := fun ε =>
    surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map
      (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
  let S_comp_side_sd : Finset (Fin K_sd.n) → ℤ → Set (Fin M_split.n → ℝ) := fun C_sd ε =>
    surf2Carrier M_split.n (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
      (fun f => f.image (if ε = 1 then emb_pos else emb_neg)))
  obtain ⟨⟨hPerimSurj, hPerimMem, hSqCap, hSqGeomContr⟩, hDiskCap, hPaste⟩ :=
    cut2sh_square_cone_cap_and_carrier_paste hDiskParam
  have ⟨_, _, hInj_πsd, hImg_πsd, _, _, _, _, _, hMu_sd, hCsd_of, hCsd_surj,
    _, _, _, _, _, _, _, hImg_πsplit, _⟩ := hSplitRetr
  obtain ⟨γ_sd, ρ_X_sd, hγsd_cont, hγsd_01, hγsd_maps, hγsd_null, hγsd_ess,
    hρ_id, hρ_cont, hρ_maps, hρ_eq, hWeightBack⟩ :=
    cut2sh_sd1_pullback_and_collar_retract K K_sd π_sd X₀ X₀_sd C_sd_of
      hInitLoop hWeightPos hInj_πsd hImg_πsd hMu_sd hCsd_of hCsd_surj
  obtain ⟨π_inv_low, σ_side_lift, interp_split, hLow_cont, hLow_maps, hLow_inv,
    hInt_0, hInt_cont, hInt_maps, hInt_1, hSideLift, hClassifyRim, hVFanPush⟩ :=
    cut2sh_split_unified_retract_and_vfan_push W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split hSplitRetr
  
  obtain ⟨G₀, hG₀_cont, hG₀_maps, hG₀_perim⟩ := hSqCap K_sd.n K_sd.carrier γ_sd hγsd_null
  let f_μ : ℝ × ℝ → ℝ := fun p => fc1sMu K_sd X₀_sd (G₀ p)
  have hMu_cont_fn : Continuous (fc1sMu K_sd X₀_sd) :=
    continuous_finset_sum X₀_sd (fun x _ => continuous_apply x)
  have hf_μ_cont : ContinuousOn f_μ (closedSquare2 1) :=
    hMu_cont_fn.comp_continuousOn hG₀_cont
  have hSq_eq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hSq_comp : IsCompact (closedSquare2 1) := by
    rw [hSq_eq]
    exact isCompact_Icc.prod isCompact_Icc
  have hf_μ_uc : UniformContinuousOn f_μ (closedSquare2 1) :=
    hSq_comp.uniformContinuousOn_of_continuous hf_μ_cont
  obtain ⟨δ_uc, hδ_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hf_μ_uc (1 / 8 : ℝ) (by norm_num)
  let m : ℕ := max 2 (⌈2 / δ_uc⌉₊ + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm_inv_lt : 1 / (m : ℝ) < δ_uc := by
    have hlt_m : (⌈2 / δ_uc⌉₊ : ℝ) < (m : ℝ) := by
      have h1 : ⌈2 / δ_uc⌉₊ < m :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 2 _)
      exact_mod_cast h1
    have h2 : 2 / δ_uc < (m : ℝ) := (Nat.le_ceil (2 / δ_uc)).trans_lt hlt_m
    have h3 : 2 < (m : ℝ) * δ_uc := (div_lt_iff₀ hδ_pos).mp h2
    rw [div_lt_iff₀ hm_pos]
    linarith
  have hOsc : ∀ p ∈ closedSquare2 1, ∀ p' ∈ closedSquare2 1,
      |p.1 - p'.1| ≤ 1 / (m : ℝ) → |p.2 - p'.2| ≤ 1 / (m : ℝ) →
      |f_μ p - f_μ p'| < 1 / 8 := by
    intro p hp p' hp' hx hy
    have hdist : dist p p' < δ_uc := by
      rw [Prod.dist_eq]
      simp only [Real.dist_eq]
      exact (max_le hx hy).trans_lt hm_inv_lt
    have h := hδ_uc p hp p' hp' hdist
    rwa [Real.dist_eq] at h
  
  have hGrid_in_sq : ∀ u : GridVert m, gridVertNom2D m u ∈ closedSquare2 1 := by
    intro u
    have hu1 : (u.1.val : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ u.1.isLt
    have hu2 : (u.2.val : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ u.2.isLt
    have h01 : 0 ≤ (u.1.val : ℝ) / (m : ℝ) ∧ (u.1.val : ℝ) / (m : ℝ) ≤ 2 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_le_iff₀ hm_pos).mpr hu1⟩
    have h02 : 0 ≤ (u.2.val : ℝ) / (m : ℝ) ∧ (u.2.val : ℝ) / (m : ℝ) ≤ 2 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_le_iff₀ hm_pos).mpr hu2⟩
    simp only [closedSquare2, Set.mem_setOf_eq, gridVertNom2D, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let Deep : Finset (GridVert m) :=
    @Finset.filter _ (fun u : GridVert m => f_μ (gridVertNom2D m u) ≤ 1 / 2)
      (Classical.decPred _) Finset.univ
  have hDeep_mem : ∀ u : GridVert m, u ∈ Deep ↔ f_μ (gridVertNom2D m u) ≤ 1 / 2 := by
    intro u
    simp [Deep]
  have hDeep_int : ∀ u ∈ Deep, ¬ isGridBdryVert m u := by
    intro u hu hbdry
    have hu_le : f_μ (gridVertNom2D m u) ≤ 1 / 2 := (hDeep_mem u).mp hu
    have hu_sq : gridVertNom2D m u ∈ closedSquare2 1 := hGrid_in_sq u
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hu_max : max (|(gridVertNom2D m u).1|) (|(gridVertNom2D m u).2|) = 1 := by
      have hsq' : |(gridVertNom2D m u).1| ≤ 1 ∧ |(gridVertNom2D m u).2| ≤ 1 := hu_sq
      apply le_antisymm (max_le hsq'.1 hsq'.2)
      rcases hbdry with h1 | h1 | h2 | h2
      · apply le_trans _ (le_max_left _ _)
        simp [gridVertNom2D, h1]
      · apply le_trans _ (le_max_left _ _)
        have hval : (u.1.val : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h1
        have hdiv : (u.1.val : ℝ) / (m : ℝ) = 2 := by rw [hval, mul_div_cancel_right₀ 2 hm_ne]
        simp [gridVertNom2D, hdiv]
        norm_num
      · apply le_trans _ (le_max_right _ _)
        simp [gridVertNom2D, h2]
      · apply le_trans _ (le_max_right _ _)
        have hval : (u.2.val : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h2
        have hdiv : (u.2.val : ℝ) / (m : ℝ) = 2 := by rw [hval, mul_div_cancel_right₀ 2 hm_ne]
        simp [gridVertNom2D, hdiv]
        norm_num
    obtain ⟨t_u, ht_u, hper_u⟩ := hPerimSurj (gridVertNom2D m u) hu_sq hu_max
    have hG_eq : G₀ (gridVertNom2D m u) = γ_sd t_u := by
      rw [← hper_u]
      exact hG₀_perim t_u ht_u
    have hf_eq1 : f_μ (gridVertNom2D m u) = 1 := by
      dsimp [f_μ]
      rw [hG_eq]
      exact (hρ_id (γ_sd t_u) (hγsd_maps ht_u)).1
    linarith
  obtain ⟨N_D, geom_D, tris_of, cyc_of, comps, filled_of, holes_of,
    tris_int_of, tris_col_of, lam_bdry, hLam⟩ := hKuhn m Deep hm2 hDeep_int
  let S_sq := surf2Carrier N_D (tris_of Finset.univ)
  obtain ⟨hInj_geom, hImg_geom, hImg_bdry_sq, hGrid_A, _, _, hComps_prop,
    hTop_spec, hComp_spec⟩ := hLam
  have hgeom_cont : Continuous geom_D := geom_D.continuous_of_finiteDimensional
  have hgeom_maps_sq : ∀ w ∈ S_sq, geom_D w ∈ closedSquare2 1 := by
    intro w hw
    rw [← hImg_geom]
    exact ⟨w, hw, rfl⟩
  let g_col : (Fin N_D → ℝ) → (Fin K_sd.n → ℝ) := fun w => ρ_X_sd (G₀ (geom_D w))
  have hg_col_on : ∀ A : Finset (GridVert m), Disjoint A Deep →
      ContinuousOn g_col (surf2Carrier N_D (tris_of A)) ∧
      Set.MapsTo g_col (surf2Carrier N_D (tris_of A)) S_sd_all ∧
      ∀ w ∈ surf2Carrier N_D (tris_of A), 3 / 8 < f_μ (geom_D w) := by
    intro A hDisjA
    have hSub_sq : surf2Carrier N_D (tris_of A) ⊆ S_sq := (hGrid_A A).2.1
    have hPosA : ∀ w ∈ surf2Carrier N_D (tris_of A), 3 / 8 < f_μ (geom_D w) := by
      intro w hw
      obtain ⟨u, huA, hx, hy⟩ := (hGrid_A A).2.2 w hw
      have hu_not : u ∉ Deep := Finset.disjoint_left.mp hDisjA huA
      have hu_gt : 1 / 2 < f_μ (gridVertNom2D m u) :=
        lt_of_not_ge ((hDeep_mem u).not.mp hu_not)
      have hosc := hOsc (geom_D w) (hgeom_maps_sq w (hSub_sq hw))
        (gridVertNom2D m u) (hGrid_in_sq u) hx hy
      linarith [abs_lt.mp hosc]
    have hGgeom_cont : ContinuousOn (fun w => G₀ (geom_D w)) (surf2Carrier N_D (tris_of A)) :=
      hG₀_cont.comp hgeom_cont.continuousOn (fun w hw => hgeom_maps_sq w (hSub_sq hw))
    have hGgeom_maps : Set.MapsTo (fun w => G₀ (geom_D w)) (surf2Carrier N_D (tris_of A))
        {w_sd ∈ K_sd.carrier | 0 < fc1sMu K_sd X₀_sd w_sd} := by
      intro w hw
      refine ⟨hG₀_maps (hgeom_maps_sq w (hSub_sq hw)), ?_⟩
      have h38 := hPosA w hw
      dsimp [f_μ] at h38
      linarith
    exact ⟨hρ_cont.comp hGgeom_cont hGgeom_maps, hρ_maps.comp hGgeom_maps, hPosA⟩
  
  let ω_U : Finset (GridVert m) → ℝ → (Fin N_D → ℝ) := fun U =>
    @dite _ (U ∈ comps) (Classical.propDecidable _)
      (fun hU => Classical.choose
        (hDiskCap N_D (tris_of (filled_of U)) (cyc_of (filled_of U))
          (hComp_spec U hU).1 (hComp_spec U hU).2.1))
      (fun _ => 0)
  have hω_U_spec : ∀ U (hU : U ∈ comps),
      ContinuousOn (ω_U U) (Set.Icc (0 : ℝ) 1) ∧
      ω_U U 0 = ω_U U 1 ∧
      ω_U U '' Set.Icc (0 : ℝ) 1 = surf2BdryCarrier N_D (tris_of (filled_of U)) ∧
      surf2BdryCarrier N_D (tris_of (filled_of U)) ⊆
        surf2Carrier N_D (tris_of (filled_of U)) ∧
      (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (f : (Fin N_D → ℝ) → (Fin n_t → ℝ)),
        IsZHNullhomotopicLoopIn Y (fun t => f (ω_U U t)) →
        ∃ G : (Fin N_D → ℝ) → (Fin n_t → ℝ),
          ContinuousOn G (surf2Carrier N_D (tris_of (filled_of U))) ∧
          Set.MapsTo G (surf2Carrier N_D (tris_of (filled_of U))) Y ∧
          ∀ w ∈ surf2BdryCarrier N_D (tris_of (filled_of U)), G w = f w) ∧
      (∀ (n_t : ℕ) (Y : Set (Fin n_t → ℝ)) (G : (Fin N_D → ℝ) → (Fin n_t → ℝ)),
        ContinuousOn G (surf2Carrier N_D (tris_of (filled_of U))) →
        Set.MapsTo G (surf2Carrier N_D (tris_of (filled_of U))) Y →
        IsZHNullhomotopicLoopIn Y (fun t => G (ω_U U t))) := by
    intro U hU
    have hEq : ω_U U = Classical.choose
        (hDiskCap N_D (tris_of (filled_of U)) (cyc_of (filled_of U))
          (hComp_spec U hU).1 (hComp_spec U hU).2.1) := dif_pos hU
    rw [hEq]
    exact Classical.choose_spec
      (hDiskCap N_D (tris_of (filled_of U)) (cyc_of (filled_of U))
        (hComp_spec U hU).1 (hComp_spec U hU).2.1)
  let β_U : Finset (GridVert m) → ℝ → (Fin K_sd.n → ℝ) := fun U t => g_col (ω_U U t)
  let E_comps : Finset (Finset (GridVert m)) :=
    @Finset.filter _ (fun U => ¬ IsZHNullhomotopicLoopIn S_sd_all (β_U U))
      (Classical.decPred _) comps.toFinset
  have hE_mem : ∀ U, U ∈ E_comps ↔ U ∈ comps ∧ ¬ IsZHNullhomotopicLoopIn S_sd_all (β_U U) := by
    intro U
    simp [E_comps]
  have hE_ne : E_comps.Nonempty := by
    by_contra hE_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
    have hAll_null : ∀ U ∈ comps, IsZHNullhomotopicLoopIn S_sd_all (β_U U) := by
      intro U hU
      by_contra hnot
      have hmem : U ∈ E_comps := (hE_mem U).mpr ⟨hU, hnot⟩
      rw [hE_empty] at hmem
      exact Finset.notMem_empty U hmem
    let M_top := comps.filter
      (fun U => decide (∀ U' ∈ comps, U' ≠ U → ¬ (U ⊆ filled_of U')))
    let W_ext := Finset.univ \ (M_top.foldr (fun U acc => filled_of U ∪ acc) ∅)
    obtain ⟨hWext_disj, hMtop_disj, hMtop_inter, hBdry_sub_Wext, hSsq_union⟩ := hTop_spec
    have hCap_top : ∀ i : Fin M_top.length,
        ∃ G : (Fin N_D → ℝ) → (Fin K_sd.n → ℝ),
          ContinuousOn G (surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt)))) ∧
          Set.MapsTo G (surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt)))) S_sd_all ∧
          ∀ w ∈ surf2Carrier N_D (tris_of W_ext) ∩
              surf2Carrier N_D (tris_of (filled_of (M_top[i.val]'i.isLt))),
            G w = g_col w := by
      intro i
      have hUi_top : M_top[i.val]'i.isLt ∈ M_top := List.getElem_mem i.isLt
      have hUi_comps : M_top[i.val]'i.isLt ∈ comps := List.mem_of_mem_filter hUi_top
      obtain ⟨G, hGc, hGm, hGeq⟩ :=
        (hω_U_spec _ hUi_comps).2.2.2.2.1 K_sd.n S_sd_all g_col (hAll_null _ hUi_comps)
      refine ⟨G, hGc, hGm, ?_⟩
      intro w hw
      apply hGeq
      rw [← hMtop_inter _ hUi_top]
      exact ⟨hw.2, hw.1⟩
    obtain ⟨F_sq, hFsq_cont, hFsq_maps, hFsq_Wext⟩ :=
      hPaste N_D K_sd.n (Finset (GridVert m)) (tris_of Finset.univ) (tris_of W_ext)
        M_top (fun U => tris_of (filled_of U)) S_sd_all g_col
        (fun i => Classical.choose (hCap_top i))
        hSsq_union hMtop_disj (hg_col_on W_ext hWext_disj).1 (hg_col_on W_ext hWext_disj).2.1
        (fun i => Classical.choose_spec (hCap_top i))
    obtain ⟨D_sq, _, _, hDsq_eq, hDsq_null⟩ :=
      hSqGeomContr N_D K_sd.n S_sq geom_D S_sd_all F_sq
        (hGrid_A Finset.univ).1 hInj_geom hImg_geom hFsq_cont hFsq_maps
    have hDsq_perim : ∀ t ∈ Set.Icc (0 : ℝ) 1, D_sq (sqPerimParam 1 (8 * t)) = γ_sd t := by
      intro t ht
      have hmem_p : sqPerimParam 1 (8 * t) ∈
          {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} :=
        hPerimMem t ht
      rw [← hImg_bdry_sq] at hmem_p
      obtain ⟨w_t, hw_bdry, hw_eq⟩ := hmem_p
      have hw_Wext : w_t ∈ surf2Carrier N_D (tris_of W_ext) := hBdry_sub_Wext hw_bdry
      have hw_Ssq : w_t ∈ S_sq := (hGrid_A W_ext).2.1 hw_Wext
      calc
        D_sq (sqPerimParam 1 (8 * t)) = D_sq (geom_D w_t) := by rw [hw_eq]
        _ = F_sq w_t := hDsq_eq w_t hw_Ssq
        _ = g_col w_t := hFsq_Wext w_t hw_Wext
        _ = ρ_X_sd (G₀ (sqPerimParam 1 (8 * t))) := by dsimp [g_col]; rw [hw_eq]
        _ = ρ_X_sd (γ_sd t) := by rw [hG₀_perim t ht]
        _ = γ_sd t := (hρ_id (γ_sd t) (hγsd_maps ht)).2
    obtain ⟨H_sq, p₀, hp₀, hH_cont, hH_maps, hH_per, hH_end⟩ := hDsq_null
    apply hγsd_ess
    refine ⟨H_sq, p₀, hp₀, hH_cont, hH_maps, hH_per, ?_⟩
    intro t ht
    exact ⟨(hH_end t ht).1.trans (hDsq_perim t ht), (hH_end t ht).2⟩
  obtain ⟨U_star, hU_star_E, hU_star_min⟩ :=
    Finset.exists_min_image E_comps (fun U => (filled_of U).card) hE_ne
  obtain ⟨hU_star_comps, hU_star_ess⟩ := (hE_mem U_star).mp hU_star_E
  
  obtain ⟨_, hU_star_sub_Deep, _, _⟩ := hComps_prop U_star hU_star_comps
  obtain ⟨hDisk_Ustar, hWalk_Ustar, hBdry_Ustar_sub, _, hHoles_disj, hFill_union,
    hHole_spec, hComp_int, hComp_col, hU_int_col, hLam_cont, hLam_Icc,
    hLam_int0, hLam_fill1, hLam_hole1, hCol_out⟩ := hComp_spec U_star hU_star_comps
  have hU_star_low : ∀ w ∈ surf2Carrier N_D (tris_of U_star),
      fc1sMu K_sd X₀_sd (G₀ (geom_D w)) ≤ 5 / 8 := by
    intro w hw
    have hw_sq : w ∈ S_sq := (hGrid_A U_star).2.1 hw
    obtain ⟨u, huU, hx, hy⟩ := (hGrid_A U_star).2.2 w hw
    have hu_le : f_μ (gridVertNom2D m u) ≤ 1 / 2 :=
      (hDeep_mem u).mp (hU_star_sub_Deep huU)
    have hosc := hOsc (geom_D w) (hgeom_maps_sq w hw_sq)
      (gridVertNom2D m u) (hGrid_in_sq u) hx hy
    have hlt : f_μ (geom_D w) < 5 / 8 := by linarith [abs_lt.mp hosc]
    exact hlt.le
  let G_tilde_0 : (Fin N_D → ℝ) → (Fin M_split.n → ℝ) := fun w => π_inv_low (G₀ (geom_D w))
  have hG0_to_low : Set.MapsTo (fun w => G₀ (geom_D w)) (surf2Carrier N_D (tris_of U_star))
      {w_sd ∈ K_sd.carrier | fc1sMu K_sd X₀_sd w_sd ≤ 5 / 8} := by
    intro w hw
    exact ⟨hG₀_maps (hgeom_maps_sq w ((hGrid_A U_star).2.1 hw)), hU_star_low w hw⟩
  have hG0_tilde_cont : ContinuousOn G_tilde_0 (surf2Carrier N_D (tris_of U_star)) :=
    hLow_cont.comp
      (hG₀_cont.comp hgeom_cont.continuousOn
        (fun w hw => hgeom_maps_sq w ((hGrid_A U_star).2.1 hw)))
      hG0_to_low
  have hG0_tilde_maps : Set.MapsTo G_tilde_0 (surf2Carrier N_D (tris_of U_star)) M_split.carrier :=
    hLow_maps.comp hG0_to_low
  have hG0_tilde_proj : ∀ w ∈ surf2Carrier N_D (tris_of U_star),
      π_split (G_tilde_0 w) = G₀ (geom_D w) := by
    intro w hw
    exact hLow_inv (G₀ (geom_D w))
      (hG₀_maps (hgeom_maps_sq w ((hGrid_A U_star).2.1 hw))) (hU_star_low w hw)
  let G_tilde_1 : (Fin N_D → ℝ) → (Fin M_split.n → ℝ) :=
    fun w => interp_split (lam_bdry U_star w) (G_tilde_0 w)
  have hSub_int_U : surf2Carrier N_D (tris_int_of U_star) ⊆ surf2Carrier N_D (tris_of U_star) := by
    rw [hU_int_col]
    exact Set.subset_union_left
  have hSub_col_U : surf2Carrier N_D (tris_col_of U_star) ⊆ surf2Carrier N_D (tris_of U_star) := by
    rw [hU_int_col]
    exact Set.subset_union_right
  have hG1_cont_int : ContinuousOn G_tilde_1 (surf2Carrier N_D (tris_int_of U_star)) := by
    refine (hG0_tilde_cont.mono hSub_int_U).congr ?_
    intro w hw
    dsimp [G_tilde_1]
    rw [hLam_int0 w hw, hInt_0]
  have hCol_mu_pos : ∀ w ∈ surf2Carrier N_D (tris_col_of U_star),
      0 < fc1sMu K_sd X₀_sd (π_split (G_tilde_0 w)) := by
    intro w hw
    obtain ⟨u₀, hu₀_not, hx, hy⟩ := hCol_out w hw
    have hu₀_gt : 1 / 2 < f_μ (gridVertNom2D m u₀) :=
      lt_of_not_ge ((hDeep_mem u₀).not.mp hu₀_not)
    have hw_sq : w ∈ S_sq := (hGrid_A U_star).2.1 (hSub_col_U hw)
    have hosc := hOsc (geom_D w) (hgeom_maps_sq w hw_sq)
      (gridVertNom2D m u₀) (hGrid_in_sq u₀) hx hy
    have h38 : 3 / 8 < f_μ (geom_D w) := by linarith [abs_lt.mp hosc]
    rw [hG0_tilde_proj w (hSub_col_U hw)]
    dsimp [f_μ] at h38
    linarith
  have hG1_cont_col : ContinuousOn G_tilde_1 (surf2Carrier N_D (tris_col_of U_star)) := by
    have hPair_cont : ContinuousOn (fun w => (lam_bdry U_star w, G_tilde_0 w))
        (surf2Carrier N_D (tris_col_of U_star)) :=
      (hLam_cont.mono hSub_col_U).prodMk (hG0_tilde_cont.mono hSub_col_U)
    have hPair_maps : Set.MapsTo (fun w => (lam_bdry U_star w, G_tilde_0 w))
        (surf2Carrier N_D (tris_col_of U_star))
        (Set.Icc (0 : ℝ) 1 ×ˢ {z ∈ M_split.carrier | 0 < fc1sMu K_sd X₀_sd (π_split z)}) := by
      intro w hw
      exact ⟨hLam_Icc w (hSub_col_U hw), hG0_tilde_maps (hSub_col_U hw), hCol_mu_pos w hw⟩
    exact hInt_cont.comp hPair_cont hPair_maps
  have hG1_cont : ContinuousOn G_tilde_1 (surf2Carrier N_D (tris_of U_star)) := by
    rw [hU_int_col]
    exact hG1_cont_int.union_of_isClosed hG1_cont_col hComp_int.isClosed hComp_col.isClosed
  have hG1_maps : Set.MapsTo G_tilde_1 (surf2Carrier N_D (tris_of U_star)) M_split.carrier := by
    intro w hw
    rw [hU_int_col] at hw
    rcases hw with hw_int | hw_col
    · dsimp [G_tilde_1]
      rw [hLam_int0 w hw_int, hInt_0]
      exact hG0_tilde_maps (hSub_int_U hw_int)
    · exact hInt_maps (lam_bdry U_star w) (hLam_Icc w (hSub_col_U hw_col))
        (G_tilde_0 w) (hG0_tilde_maps (hSub_col_U hw_col)) (hCol_mu_pos w hw_col)
  have hG1_rim : ∀ w ∈ surf2Carrier N_D (tris_of U_star),
      lam_bdry U_star w = 1 →
      0 < f_μ (geom_D w) →
      G_tilde_1 w ∈ S_side_all (-1) ∪ S_side_all 1 ∧ π_split (G_tilde_1 w) = g_col w := by
    intro w hw_U hlam1 hpos_f
    have hpos_mu : 0 < fc1sMu K_sd X₀_sd (π_split (G_tilde_0 w)) := by
      rw [hG0_tilde_proj w hw_U]
      exact hpos_f
    obtain ⟨hmem_side, hcoord⟩ := hInt_1 (G_tilde_0 w) (hG0_tilde_maps hw_U) hpos_mu
    have hG1_eq : G_tilde_1 w = interp_split 1 (G_tilde_0 w) := by
      dsimp [G_tilde_1]
      rw [hlam1]
    refine ⟨hG1_eq ▸ hmem_side, ?_⟩
    ext i
    rw [hG1_eq, hcoord i, hG0_tilde_proj w hw_U]
    exact (hρ_eq (G₀ (geom_D w)) i).symm
  
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hIcc_pre : IsPreconnected (Set.Icc (0 : ℝ) 1) := (convex_Icc 0 1).isPreconnected
  let hs := holes_of U_star
  have hCap_holes : ∀ idx : Fin hs.length,
      let H := hs[idx.val]'idx.isLt
      ∃ F_tilde_H : (Fin N_D → ℝ) → (Fin M_split.n → ℝ),
        ContinuousOn F_tilde_H (surf2Carrier N_D (tris_of H)) ∧
        Set.MapsTo F_tilde_H (surf2Carrier N_D (tris_of H)) M_split.carrier ∧
        ∀ w ∈ surf2Carrier N_D (tris_of U_star) ∩ surf2Carrier N_D (tris_of H),
          F_tilde_H w = G_tilde_1 w := by
    intro idx
    let H := hs[idx.val]'idx.isLt
    have hH_mem : H ∈ hs := List.getElem_mem idx.isLt
    let M_H := comps.filter (fun U' =>
      decide (U' ⊆ H ∧ ∀ U'' ∈ comps, U'' ⊆ H → U'' ≠ U' → ¬ (U' ⊆ filled_of U'')))
    let W_H := H \ (M_H.foldr (fun U' acc => filled_of U' ∪ acc) ∅)
    obtain ⟨hDisk_H, hWalk_H, hInter_UH, _, hMH_card, hWH_disj, hMH_disj,
      hMH_inter, hBdryH_sub_WH, hH_union⟩ := hHole_spec H hH_mem
    have hCap_MH : ∀ j : Fin M_H.length,
        ∃ G : (Fin N_D → ℝ) → (Fin K_sd.n → ℝ),
          ContinuousOn G (surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt)))) ∧
          Set.MapsTo G (surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt)))) S_sd_all ∧
          ∀ w ∈ surf2Carrier N_D (tris_of W_H) ∩
              surf2Carrier N_D (tris_of (filled_of (M_H[j.val]'j.isLt))),
            G w = g_col w := by
      intro j
      have hUj_MH : M_H[j.val]'j.isLt ∈ M_H := List.getElem_mem j.isLt
      have hUj_comps : M_H[j.val]'j.isLt ∈ comps := List.mem_of_mem_filter hUj_MH
      have hcard_lt : (filled_of (M_H[j.val]'j.isLt)).card < (filled_of U_star).card :=
        hMH_card _ hUj_MH
      have hUj_null : IsZHNullhomotopicLoopIn S_sd_all (β_U (M_H[j.val]'j.isLt)) := by
        by_contra hnot
        have hUj_E : M_H[j.val]'j.isLt ∈ E_comps := (hE_mem _).mpr ⟨hUj_comps, hnot⟩
        exact Nat.not_le_of_gt hcard_lt (hU_star_min _ hUj_E)
      obtain ⟨G, hGc, hGm, hGeq⟩ :=
        (hω_U_spec _ hUj_comps).2.2.2.2.1 K_sd.n S_sd_all g_col hUj_null
      refine ⟨G, hGc, hGm, ?_⟩
      intro w hw
      apply hGeq
      rw [← hMH_inter _ hUj_MH]
      exact ⟨hw.2, hw.1⟩
    obtain ⟨F_H, hFH_cont, hFH_maps, hFH_WH⟩ :=
      hPaste N_D K_sd.n (Finset (GridVert m)) (tris_of H) (tris_of W_H)
        M_H (fun U' => tris_of (filled_of U')) S_sd_all g_col
        (fun j => Classical.choose (hCap_MH j))
        hH_union hMH_disj (hg_col_on W_H hWH_disj).1 (hg_col_on W_H hWH_disj).2.1
        (fun j => Classical.choose_spec (hCap_MH j))
    obtain ⟨ω_H, hωH_cont, _, hωH_img, _, _, _⟩ :=
      hDiskCap N_D (tris_of H) (cyc_of H) hDisk_H hWalk_H
    let B_H := surf2BdryCarrier N_D (tris_of H)
    have hBH_ne : B_H.Nonempty := by
      dsimp [B_H]
      rw [← hωH_img]
      exact hIcc_ne.image ω_H
    have hBH_pre : IsPreconnected B_H := by
      dsimp [B_H]
      rw [← hωH_img]
      exact hIcc_pre.image ω_H hωH_cont
    have hBH_sub_U : B_H ⊆ surf2Carrier N_D (tris_of U_star) := by
      dsimp [B_H]
      rw [← hInter_UH]
      exact Set.inter_subset_left
    have hBH_rim : ∀ w ∈ B_H,
        G_tilde_1 w ∈ S_side_all (-1) ∪ S_side_all 1 ∧ π_split (G_tilde_1 w) = F_H w := by
      intro w hw
      have hw_WH : w ∈ surf2Carrier N_D (tris_of W_H) := hBdryH_sub_WH hw
      have hpos : 0 < f_μ (geom_D w) := by
        linarith [(hg_col_on W_H hWH_disj).2.2 w hw_WH]
      obtain ⟨hside, hproj⟩ := hG1_rim w (hBH_sub_U hw) (hLam_hole1 H hH_mem w hw) hpos
      exact ⟨hside, hproj.trans (hFH_WH w hw_WH).symm⟩
    obtain ⟨C_sd_H, _, ε_H, hEps_H, hMaps_BH_Csd, hSub_side_H, _⟩ :=
      hClassifyRim N_D B_H G_tilde_1 hBH_ne hBH_pre (hG1_cont.mono hBH_sub_U)
        (fun w hw => (hBH_rim w hw).1)
    obtain ⟨hLift_cont, hLift_maps, hSide_sub_M, hLift_inv⟩ := hSideLift ε_H hEps_H
    refine ⟨fun w => σ_side_lift ε_H (F_H w), hLift_cont.comp hFH_cont hFH_maps,
      (Set.MapsTo.mono_right hLift_maps hSide_sub_M).comp hFH_maps, ?_⟩
    intro w hw
    have hw_BH : w ∈ B_H := by
      dsimp [B_H]
      rwa [← hInter_UH]
    have hG1_side : G_tilde_1 w ∈ S_side_all ε_H := hSub_side_H (hMaps_BH_Csd hw_BH)
    dsimp only
    rw [← (hBH_rim w hw_BH).2]
    exact hLift_inv (G_tilde_1 w) hG1_side
  obtain ⟨F_hat, hFhat_cont, hFhat_maps, hFhat_U⟩ :=
    hPaste N_D M_split.n (Finset (GridVert m)) (tris_of (filled_of U_star)) (tris_of U_star)
      hs tris_of M_split.carrier G_tilde_1
      (fun idx => Classical.choose (hCap_holes idx))
      hFill_union hHoles_disj hG1_cont hG1_maps
      (fun idx => Classical.choose_spec (hCap_holes idx))
  
  obtain ⟨hω_cont, hω_01, hω_img, hBdry_sub_fill, _, hω_contr⟩ :=
    hω_U_spec U_star hU_star_comps
  let B_star := surf2BdryCarrier N_D (tris_of (filled_of U_star))
  have hBstar_ne : B_star.Nonempty := by
    dsimp [B_star]
    rw [← hω_img]
    exact hIcc_ne.image (ω_U U_star)
  have hBstar_pre : IsPreconnected B_star := by
    dsimp [B_star]
    rw [← hω_img]
    exact hIcc_pre.image (ω_U U_star) hω_cont
  have hBstar_sub_U : B_star ⊆ surf2Carrier N_D (tris_of U_star) := fun w hw =>
    (hBdry_Ustar_sub hw).1
  have hDisj_sdiff : Disjoint (Finset.univ \ Deep) Deep :=
    Finset.disjoint_left.mpr (fun _ hu hD => (Finset.mem_sdiff.mp hu).2 hD)
  have hBstar_rim : ∀ w ∈ B_star,
      G_tilde_1 w ∈ S_side_all (-1) ∪ S_side_all 1 ∧ π_split (G_tilde_1 w) = g_col w := by
    intro w hw
    have hw_out : w ∈ surf2Carrier N_D (tris_of (Finset.univ \ Deep)) :=
      (hBdry_Ustar_sub hw).2
    have hpos : 0 < f_μ (geom_D w) := by
      linarith [(hg_col_on (Finset.univ \ Deep) hDisj_sdiff).2.2 w hw_out]
    exact hG1_rim w (hBstar_sub_U hw) (hLam_fill1 w hw) hpos
  obtain ⟨C_sd_star, hCsd_star_mem, ε_star, hEps_star, hMaps_Bstar_Csd, _, hProj_Csd⟩ :=
    hClassifyRim N_D B_star G_tilde_1 hBstar_ne hBstar_pre (hG1_cont.mono hBstar_sub_U)
      (fun w hw => (hBstar_rim w hw).1)
  let γ₀_raw : ℝ → (Fin M_split.n → ℝ) := fun t => F_hat (ω_U U_star t)
  have hω_to_Bstar : Set.MapsTo (ω_U U_star) (Set.Icc (0 : ℝ) 1) B_star := by
    intro t ht
    dsimp [B_star]
    rw [← hω_img]
    exact ⟨t, ht, rfl⟩
  have hγ0_raw_eq_G1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₀_raw t = G_tilde_1 (ω_U U_star t) := by
    intro t ht
    exact hFhat_U (ω_U U_star t) (hBstar_sub_U (hω_to_Bstar ht))
  have hγ0_raw_cont : ContinuousOn γ₀_raw (Set.Icc (0 : ℝ) 1) :=
    hFhat_cont.comp hω_cont (hω_to_Bstar.mono_right hBdry_sub_fill)
  have hγ0_raw_01 : γ₀_raw 0 = γ₀_raw 1 := congrArg F_hat hω_01
  have hγ0_raw_maps : Set.MapsTo γ₀_raw (Set.Icc (0 : ℝ) 1) (S_comp_side_sd C_sd_star ε_star) := by
    intro t ht
    rw [hγ0_raw_eq_G1 t ht]
    exact hMaps_Bstar_Csd (hω_to_Bstar ht)
  have hγ0_raw_null : IsZHNullhomotopicLoopIn M_split.carrier γ₀_raw :=
    hω_contr M_split.n M_split.carrier F_hat hFhat_cont hFhat_maps
  have hγ0_raw_proj_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, π_split (γ₀_raw t) = β_U U_star t := by
    intro t ht
    rw [hγ0_raw_eq_G1 t ht]
    exact (hBstar_rim (ω_U U_star t) (hω_to_Bstar ht)).2
  have hγ0_raw_ess_sd : ¬ IsZHNullhomotopicLoopIn S_sd_all (fun t => π_split (γ₀_raw t)) := by
    rintro ⟨H_bad, p_bad, hp_bad, hHb_cont, hHb_maps, hHb_per, hHb_end⟩
    apply hU_star_ess
    refine ⟨H_bad, p_bad, hp_bad, hHb_cont, hHb_maps, hHb_per, ?_⟩
    intro t ht
    exact ⟨(hHb_end t ht).1.trans (hγ0_raw_proj_eq t ht), (hHb_end t ht).2⟩
  have hπsplit_cont : Continuous π_split := π_split.continuous_of_finiteDimensional
  have hProj_null_sd : IsZHNullhomotopicLoopIn K_sd.carrier (fun t => π_split (γ₀_raw t)) := by
    obtain ⟨H_raw, z₀, hz₀, hHr_cont, hHr_maps, hHr_per, hHr_end⟩ := hγ0_raw_null
    have hto_Ksd : ∀ z ∈ M_split.carrier, π_split z ∈ K_sd.carrier := by
      intro z hz
      rw [← hImg_πsplit]
      exact ⟨z, hz, rfl⟩
    refine ⟨fun p => π_split (H_raw p), π_split z₀, hto_Ksd z₀ hz₀,
      hπsplit_cont.comp_continuousOn hHr_cont,
      fun s hs t ht => hto_Ksd _ (hHr_maps s hs t ht),
      fun s hs => congrArg π_split (hHr_per s hs), ?_⟩
    intro t ht
    exact ⟨congrArg π_split (hHr_end t ht).1, congrArg π_split (hHr_end t ht).2⟩
  obtain ⟨C_star, hCstar_mem, hCsd_eq, hWeight_pos⟩ :=
    hWeightBack C_sd_star (fun t => π_split (γ₀_raw t)) hCsd_star_mem
      (hπsplit_cont.comp_continuousOn hγ0_raw_cont)
      (congrArg π_split hγ0_raw_01)
      (fun t ht => hProj_Csd (γ₀_raw t) (hγ0_raw_maps ht))
      hProj_null_sd hγ0_raw_ess_sd
  have hγ0_raw_maps_Cstar : Set.MapsTo γ₀_raw (Set.Icc (0 : ℝ) 1)
      (S_comp_side_sd (C_sd_of C_star) ε_star) := by
    rwa [← hCsd_eq]
  obtain ⟨γ₀, hγ0_cont, hγ0_01, hγ0_maps, hγ0_null, hγ0_ess⟩ :=
    hVFanPush C_star ε_star γ₀_raw hCstar_mem hEps_star hγ0_raw_cont hγ0_raw_01
      hγ0_raw_maps_Cstar hγ0_raw_null hγ0_raw_ess_sd
  exact ⟨C_star, ε_star, γ₀, hCstar_mem, hWeight_pos, hEps_star,
    hγ0_cont, hγ0_01, hγ0_maps, hγ0_null, hγ0_ess⟩


theorem cut2sh_stallings_disk_and_prefix_shell_push_top : ZHCombLoopDiskProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (α₁ α₂ : ℝ), 3 / 8 < α₁ → α₁ < α₂ → α₂ < 1 / 2 → FC1SCPushShellGeomSpec α₁ α₂) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        ∀ (K_sd : ZHCombMan3)
          (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (X₀_sd : Finset (Fin K_sd.n))
          (σ_sd : Fin K_sd.n → ℤ)
          (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
          (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
          (C_star : Finset (Fin K.n))
          (ε_star : ℤ)
          (γ₀ : ℝ → (Fin (K_sd.n + X₀_sd.card) → ℝ)),
          Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
            K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
          C_star ∈ fc1SurfComps K X₀ →
          (ε_star = -1 ∨ ε_star = 1) →
          let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
          let π_split := fc1s1SplitPi K_sd X₀_sd
          let emb_neg := fc1s1EmbNeg K_sd X₀_sd
          let emb_pos := fc1s1EmbPos K_sd X₀_sd
          let emb_side := if ε_star = 1 then emb_pos else emb_neg
          let emb_opp := if ε_star = 1 then emb_neg else emb_pos
          let S_all := surf2Carrier K.n (fc1SurfTris K X₀)
          let S_Cstar := surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C_star)))
          let S_C_side := surf2Carrier M_split.n
            (((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C_star))).map
              (fun f => f.image emb_side))
          let S_neg_all := surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg))
          let S_pos_all := surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos))
          let O_B := {z : Fin M_split.n → ℝ |
            1 / 2 < (∑ u ∈ (C_sd_of C_star).image emb_side, z u) ∧
            (∑ u ∈ V_bdry_split, z u) < 1 / 4}
          ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
          γ₀ 0 = γ₀ 1 →
          Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (O_B ∩ M_split.bdryCarrier) →
          IsZHNullhomotopicLoopIn M_split.carrier γ₀ →
          ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_split.bdryCarrier) γ₀ →
          ∃ (α_mid α₂ η_col : ℝ)
            (E_Δ E_plus : R3 → (Fin (K_sd.n + X₀_sd.card) → ℝ)),
            let E_safe_K : R3 → (Fin K.n → ℝ) := fun x => π_sd (π_split (E_plus x))
            r₃ < α_mid ∧ α_mid < α₂ ∧ α₂ < 1 / 2 ∧
            η_col ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
            Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
            (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
              Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
                (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid)) ∧
            (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
              ∀ w_sd ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd),
                fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) < (1 - α₂) / 4) ∧
            IsZHChartPAOn (closedCube3 1) E_Δ ∧
            E_Δ '' closedCube3 1 ⊆ M_split.carrier ∧
            (∀ x ∈ closedCube3 1,
              let y := ι_K (π_sd (π_split (E_Δ x)))
              (fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 → E_plus x = E_Δ x) ∧
              ((1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
                E_plus x ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) ∧
                ι_K (E_safe_K x) =
                  zhStdTetEmbed W₁₁.n t₀ (fc1scPrefixShellPush α_mid α₂ (fc1scTetReadout t₀ y)) ∧
                (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (E_safe_K x)))) ∧
            ContinuousOn E_plus (closedCube3 1) ∧
            Set.InjOn E_plus (closedCube3 1) ∧
            E_plus '' closedCube3 1 ⊆ M_split.carrier ∧
            (∀ x ∈ closedCube3 1, E_plus x ∈ M_split.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) ∧
            (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
              E_plus x ∈ S_C_side ∧ (∑ u ∈ V_bdry_split, E_plus x u) < 1 / 4) ∧
            (∀ x ∈ closedCube3 1, (∑ a ∈ X₀_sd, E_plus x (emb_opp a)) ≤ 1 - 4 * η_col) ∧
            (∀ x ∈ closedCube3 1, 1 - 2 * η_col ≤ fc1sMu K_sd X₀_sd (π_split (E_plus x)) →
              0 < ∑ a ∈ X₀_sd, E_plus x (emb_side a)) ∧
            Set.InjOn E_safe_K (closedCube3 1) ∧
            E_safe_K '' closedCube3 1 ⊆ K.carrier \ K.bdryCarrier ∧
            Disjoint (ι_K '' (E_safe_K '' closedCube3 1))
              (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) ∧
            (∀ x ∈ closedCube3 1, E_safe_K x ∈ S_all ↔ max (|x 0|) (|x 1|) = 1) ∧
            (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_safe_K x ∈ S_Cstar) ∧
            ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe_K (zhSqRim s)) :=
by
  intro hLoop hEquiv hPushGeomFn
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    hMan_W11 ht0 hImg_M1 hDisj_M1_r2 hInter_X1_M1
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
    K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split C_star ε_star γ₀
    hSplitRetr hCstar hEps
    M_split π_split emb_neg emb_pos emb_side emb_opp
    S_all S_Cstar S_C_side S_neg_all S_pos_all O_B
    hγ0_cont hγ0_closed hγ0_maps hγ0_null hγ0_ess

  
  rcases hSlice with ⟨hr2_lo, hr2_r3, _hr3_hi, _hc1_lo, _hc1_hi, _hFC1_K, _hPre_K,
    hInj_ιK, hImg_ιK, _, _, _, _, _, _, hBdry_K, hImg_TKm, hImg_TKp, hShell_K, _⟩

  let S_sd_all : Set (Fin K_sd.n → ℝ) := surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)

  rcases hSplitRetr with ⟨⟨α_safe, hr3_safe, hsafe_half, hDisj_X1_safe, hDisj_K_safe, hDisj_Ksd_safe⟩,
    _hFC1_Ksd, hInj_πsd, hImg_πsd, hImg_πsd_bdry, _, _, _, _,
    hMu_Ksd, hComps_sd, _, _,
    hFC1_Msplit, hInj_emb_neg, hInj_emb_pos, hDisj_Xneg_Xpos, hPi_emb, hMu_split,
    hImg_πsplit, _hImg_πsplit_bdry, hImg_Sneg, hImg_Spos,
    hInj_Sneg, hInj_Spos, hInj_πsplit_int, _hImg_πsplit_int,
    _hTet_πsplit, _hTris_isBdry, _hIsBdry_tris, hBdry_iff_split, _hSheetSign,
    hV_eq, hRetrFn⟩

  have hV_mem : ∀ u : Fin (K_sd.n + X₀_sd.card), u ∈ V_bdry_split ↔
      ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd u ∈ f_b := by
    intro u
    letI := Classical.propDecidable
    have hfilt : V_bdry_split = Finset.univ.filter (fun v : Fin (K_sd.n + X₀_sd.card) =>
        ∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧ fc1s1ProjVert K_sd X₀_sd v ∈ f_b) := by
      rw [hV_eq]
      congr 1
    rw [hfilt, Finset.mem_filter]
    simp

  have hSub_Sneg : ∀ z ∈ S_neg_all, π_split z ∈ S_sd_all := by
    intro z hz
    change (fc1s1SplitPi K_sd X₀_sd) z ∈ surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
    rw [← hImg_Sneg]
    exact ⟨z, hz, rfl⟩

  have hSub_Spos : ∀ z ∈ S_pos_all, π_split z ∈ S_sd_all := by
    intro z hz
    change (fc1s1SplitPi K_sd X₀_sd) z ∈ surf2Carrier K_sd.n (fc1SurfTris K_sd X₀_sd)
    rw [← hImg_Spos]
    exact ⟨z, hz, rfl⟩

  obtain ⟨hOpen_OB, hOB_eq, R, hR_cont, hR_maps, hR_01, hR_inv⟩ :=
    hRetrFn C_star hCstar ε_star hEps

  
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have hCont_coord3 : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hVecExpand : ∀ {N : ℕ} (w : Fin N → ℝ),
      w = ∑ i : Fin N, w i • Pi.single i (1 : ℝ) := by
    intro N w
    ext j
    simp [Pi.single_apply]

  have hCompactSimplex : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (zhSimplexCarrier N s) := by
    intro N s
    have hBox : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_s : IsClosed (zhSimplexCarrier N s) := by
      have hEq_s : zhSimplexCarrier N s =
          (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
          {w : Fin N → ℝ | (∑ i : Fin N, w i) = 1} ∩
          (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq_s]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hEq_i : {w : Fin N → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hEq_i]
        exact isClosed_univ
      · have hEq_i : {w : Fin N → ℝ | i ∉ s → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hEq_i]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine hBox.of_isClosed_subset hClosed_s ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin N, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCompactCarrier : ∀ (M : ZHCombMan3), IsCompact M.carrier := by
    intro M
    have hEq : M.carrier =
        ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact M.tets.toFinset.isCompact_biUnion (fun t _ => hCompactSimplex M.n (zhTetFinset t))

  have hCompactSurf2 : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCompact (surf2Carrier N tris) := by
    intro N tris
    have hEq : surf2Carrier N tris =
        ⋃ f ∈ tris.toFinset, zhSimplexCarrier N f := by
      ext w
      change (∃ f ∈ tris, w ∈ simplexCarrier N f) ↔ w ∈ ⋃ f ∈ tris.toFinset, zhSimplexCarrier N f
      simp only [Set.mem_iUnion, List.mem_toFinset, exists_prop]
      rfl
    rw [hEq]
    exact tris.toFinset.isCompact_biUnion (fun f _ => hCompactSimplex N f)

  have hBdrySubCarrier : ∀ (M : ZHCombMan3), M.bdryCarrier ⊆ M.carrier := by
    intro M w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hCompactBijInv : ∀ {n₁ n₂ : ℕ} (X : Set (Fin n₁ → ℝ)) (Y : Set (Fin n₂ → ℝ))
      (f : (Fin n₁ → ℝ) → (Fin n₂ → ℝ)),
      IsCompact X → Continuous f → Set.InjOn f X → f '' X = Y →
      ∃ g : (Fin n₂ → ℝ) → (Fin n₁ → ℝ),
        ContinuousOn g Y ∧
        Set.MapsTo g Y X ∧
        (∀ x ∈ X, g (f x) = x) ∧
        (∀ y ∈ Y, f (g y) = y) := by
    intro n₁ n₂ X Y f hCompX hCont_f hInj_f hImg_f
    letI := Classical.propDecidable
    haveI : CompactSpace ↥X := isCompact_iff_compactSpace.mp hCompX
    let e : ↥X ≃ ↥Y :=
      Equiv.ofBijective
        (fun x => ⟨f x.1, hImg_f ▸ ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInj_f x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨y, hy⟩ => by
           rw [← hImg_f] at hy
           rcases hy with ⟨x, hx, rfl⟩
           exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hCont_e : Continuous ⇑e :=
      (hCont_f.comp continuous_subtype_val).subtype_mk (fun x => hImg_f ▸ ⟨x.1, x.2, rfl⟩)
    have hCont_esymm : Continuous ⇑e.symm :=
      hCont_e.continuous_symm_of_equiv_compact_to_t2
    let g : (Fin n₂ → ℝ) → (Fin n₁ → ℝ) := fun y =>
      if hy : y ∈ Y then (e.symm ⟨y, hy⟩).1 else 0
    have hMaps_g : Set.MapsTo g Y X := by
      intro y hy
      dsimp only [g]
      rw [dif_pos hy]
      exact (e.symm ⟨y, hy⟩).2
    have hRight_g : ∀ y ∈ Y, f (g y) = y := by
      intro y hy
      dsimp only [g]
      rw [dif_pos hy]
      exact Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)
    have hLeft_g : ∀ x ∈ X, g (f x) = x := by
      intro x hx
      have hy : f x ∈ Y := hImg_f ▸ ⟨x, hx, rfl⟩
      exact hInj_f (hMaps_g hy) hx (hRight_g (f x) hy)
    have hCont_g : ContinuousOn g Y := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : Y.domRestrict g = fun y : ↥Y => (e.symm y).1 := by
        funext ⟨y, hy⟩
        change (if hy' : y ∈ Y then (e.symm ⟨y, hy'⟩).1 else 0) = (e.symm ⟨y, hy⟩).1
        exact dif_pos hy
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_esymm
    exact ⟨g, hCont_g, hMaps_g, hLeft_g, hRight_g⟩

  have hCont_ιK : Continuous ι_K := LinearMap.continuous_of_finiteDimensional ι_K
  have hCont_πsd : Continuous π_sd := LinearMap.continuous_of_finiteDimensional π_sd
  have hCont_πsplit : Continuous π_split := LinearMap.continuous_of_finiteDimensional π_split

  
  
  
  have hMan_Msplit : IsZHOrientablePLMan3 M_split := (hEquiv M_split).mpr hFC1_Msplit
  obtain ⟨E_Δ, hPA_EΔ, hInj_EΔ, hSub_EΔ, hBdry_EΔ, hRim_OB_EΔ, hEss_OB_EΔ⟩ :=
    hLoop M_split O_B γ₀ hMan_Msplit hOpen_OB hγ0_cont hγ0_closed hγ0_maps hγ0_null hγ0_ess
  have hCont_EΔ : ContinuousOn E_Δ (closedCube3 1) := hPA_EΔ.1

  have hRim_SC_EΔ : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      E_Δ x ∈ S_C_side ∧ (∑ u ∈ V_bdry_split, E_Δ x u) < 1 / 4 := by
    intro x hx hmax
    have hmem : E_Δ x ∈ O_B ∩ M_split.bdryCarrier := hRim_OB_EΔ x hx hmax
    rw [hOB_eq] at hmem
    exact hmem

  have hSqRim : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      zhSqRim s ∈ closedCube3 1 ∧ max (|(zhSqRim s) 0|) (|(zhSqRim s) 1|) = 1 := by
    rintro s ⟨hs0, hs1⟩
    unfold zhSqRim
    by_cases h14 : s ≤ 1 / 4
    · simp only [h14, ↓reduceIte]
      have habs : |-1 + 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · change |(BraidClosure.mkR3 1 (-1 + 8 * s) 0) 0| ≤ 1; rw [hmk0]; norm_num
        · change |(BraidClosure.mkR3 1 (-1 + 8 * s) 0) 1| ≤ 1; rw [hmk1]; exact habs
        · change |(BraidClosure.mkR3 1 (-1 + 8 * s) 0) 2| ≤ 1; rw [hmk2]; norm_num
      · rw [hmk0, hmk1, abs_of_pos (by norm_num : (0 : ℝ) < 1)]
        exact max_eq_left habs
    · by_cases h12 : s ≤ 1 / 2
      · simp only [h14, h12, ↓reduceIte]
        have habs : |3 - 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i
          · change |(BraidClosure.mkR3 (3 - 8 * s) 1 0) 0| ≤ 1; rw [hmk0]; exact habs
          · change |(BraidClosure.mkR3 (3 - 8 * s) 1 0) 1| ≤ 1; rw [hmk1]; norm_num
          · change |(BraidClosure.mkR3 (3 - 8 * s) 1 0) 2| ≤ 1; rw [hmk2]; norm_num
        · rw [hmk0, hmk1, abs_of_pos (by norm_num : (0 : ℝ) < 1)]
          exact max_eq_right habs
      · by_cases h34 : s ≤ 3 / 4
        · simp only [h14, h12, h34, ↓reduceIte]
          have habs : |5 - 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨fun i => ?_, ?_⟩
          · fin_cases i
            · change |(BraidClosure.mkR3 (-1) (5 - 8 * s) 0) 0| ≤ 1; rw [hmk0]; norm_num
            · change |(BraidClosure.mkR3 (-1) (5 - 8 * s) 0) 1| ≤ 1; rw [hmk1]; exact habs
            · change |(BraidClosure.mkR3 (-1) (5 - 8 * s) 0) 2| ≤ 1; rw [hmk2]; norm_num
          · rw [hmk0, hmk1]
            have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [hneg1]
            exact max_eq_left habs
        · simp only [h14, h12, h34, ↓reduceIte]
          have habs : |-7 + 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          refine ⟨fun i => ?_, ?_⟩
          · fin_cases i
            · change |(BraidClosure.mkR3 (-7 + 8 * s) (-1) 0) 0| ≤ 1; rw [hmk0]; exact habs
            · change |(BraidClosure.mkR3 (-7 + 8 * s) (-1) 0) 1| ≤ 1; rw [hmk1]; norm_num
            · change |(BraidClosure.mkR3 (-7 + 8 * s) (-1) 0) 2| ≤ 1; rw [hmk2]; norm_num
          · rw [hmk0, hmk1]
            have hneg1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [hneg1]
            exact max_eq_right habs

  
  have hEss_SCside : ¬ IsZHNullhomotopicLoopIn S_C_side (fun t => E_Δ (zhSqRim t)) := by
    rintro ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndsH⟩
    let γ_rim : ℝ → (Fin M_split.n → ℝ) := fun t => E_Δ (zhSqRim t)
    have hγrim_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ_rim t ∈ S_C_side ∧ (∑ u ∈ V_bdry_split, γ_rim t u) < 1 / 4 := by
      intro t ht
      obtain ⟨hc, hm⟩ := hSqRim t ht
      exact hRim_SC_EΔ (zhSqRim t) hc hm
    have hCont_γrim : ContinuousOn γ_rim (Set.Icc (0 : ℝ) 1) := by
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hCont0 : ContinuousOn (fun t : ℝ => H (0, t)) (Set.Icc (0 : ℝ) 1) :=
        hContH.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨h0_mem, ht⟩)
      exact hCont0.congr (fun t ht => ((hEndsH t ht).1).symm)
    have hPer_γrim : γ_rim 0 = γ_rim 1 := by
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      calc γ_rim 0 = H (0, 0) := ((hEndsH 0 h0).1).symm
        _ = H (0, 1) := hPerH 0 h0
        _ = γ_rim 1 := (hEndsH 1 h1).1
    letI := Classical.propDecidable
    let H_comb : ℝ × ℝ → (Fin M_split.n → ℝ) := fun p =>
      if p.1 ≤ 1 / 2 then R (2 * p.1, γ_rim p.2) else R (1, H (2 * p.1 - 1, p.2))
    let p₀' : Fin M_split.n → ℝ := R (1, p₀)
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hp₀'_mem : p₀' ∈ O_B ∩ M_split.bdryCarrier := by
      rw [hOB_eq]
      exact ⟨hR_maps 1 h1_mem p₀ hp₀, (hR_01 p₀ hp₀).2⟩
    let Q_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let Q_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hUnion_Q : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = Q_lo ∪ Q_hi := by
      ext p
      simp only [Q_lo, Q_hi, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht0, ht1⟩
        rcases le_total p.1 (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨hs0, hle⟩, ht0, ht1⟩
        · exact Or.inr ⟨⟨hge, hs1⟩, ht0, ht1⟩
      · rintro (⟨⟨hs0, hle⟩, ht0, ht1⟩ | ⟨⟨hge, hs1⟩, ht0, ht1⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht0, ht1⟩
        · exact ⟨⟨by linarith, hs1⟩, ht0, ht1⟩
    have hCont_lo : ContinuousOn H_comb Q_lo := by
      have hArg : ContinuousOn (fun p : ℝ × ℝ => (2 * p.1, γ_rim p.2)) Q_lo :=
        ((continuous_const.mul continuous_fst).continuousOn).prodMk
          (hCont_γrim.comp continuous_snd.continuousOn (fun _ hp => hp.2))
      have hMapsArg : Set.MapsTo (fun p : ℝ × ℝ => (2 * p.1, γ_rim p.2)) Q_lo
          (Set.Icc (0 : ℝ) 1 ×ˢ S_C_side) := by
        rintro p ⟨⟨hp0, hp1⟩, hp2⟩
        exact ⟨⟨by linarith, by linarith⟩, (hγrim_props p.2 hp2).1⟩
      exact (hR_cont.comp hArg hMapsArg).congr (fun p hp => if_pos hp.1.2)
    have hCont_hi : ContinuousOn H_comb Q_hi := by
      have hSubArg : ContinuousOn (fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) Q_hi :=
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          continuous_snd).continuousOn
      have hMapsSub : Set.MapsTo (fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) Q_hi
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro p ⟨⟨hp0, hp1⟩, hp2⟩
        exact ⟨⟨by linarith, by linarith⟩, hp2⟩
      have hArg : ContinuousOn (fun p : ℝ × ℝ => ((1 : ℝ), H (2 * p.1 - 1, p.2))) Q_hi :=
        continuousOn_const.prodMk (hContH.comp hSubArg hMapsSub)
      have hMapsArg : Set.MapsTo (fun p : ℝ × ℝ => ((1 : ℝ), H (2 * p.1 - 1, p.2))) Q_hi
          (Set.Icc (0 : ℝ) 1 ×ˢ S_C_side) := by
        rintro p ⟨⟨hp0, hp1⟩, hp2⟩
        exact ⟨h1_mem, hMapsH (2 * p.1 - 1) ⟨by linarith, by linarith⟩ p.2 hp2⟩
      refine (hR_cont.comp hArg hMapsArg).congr (fun p hp => ?_)
      dsimp only [H_comb, Function.comp_apply]
      by_cases hle : p.1 ≤ 1 / 2
      · rw [if_pos hle]
        have heq : p.1 = 1 / 2 := le_antisymm hle hp.1.1
        have h21 : 2 * p.1 = 1 := by linarith
        have h20 : 2 * p.1 - 1 = 0 := by linarith
        rw [h20, h21, (hEndsH p.2 hp.2).1]
      · exact if_neg hle
    have hCont_Hcomb : ContinuousOn H_comb (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [hUnion_Q]
      exact hCont_lo.union_of_isClosed hCont_hi
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    have hNull_OB : IsZHNullhomotopicLoopIn (O_B ∩ M_split.bdryCarrier) γ_rim := by
      refine ⟨H_comb, p₀', hp₀'_mem, hCont_Hcomb, ?_, ?_, ?_⟩
      · intro s hs t ht
        rw [hOB_eq]
        dsimp only [H_comb]
        by_cases hle : s ≤ 1 / 2
        · rw [if_pos hle]
          have h2s : 2 * s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          obtain ⟨hSC, hlt⟩ := hγrim_props t ht
          exact ⟨hR_maps (2 * s) h2s (γ_rim t) hSC,
            hR_inv (2 * s) h2s (γ_rim t) hSC hlt⟩
        · rw [if_neg hle]
          have h2s1 : 2 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
          have hH_SC : H (2 * s - 1, t) ∈ S_C_side := hMapsH (2 * s - 1) h2s1 t ht
          exact ⟨hR_maps 1 h1_mem _ hH_SC, (hR_01 _ hH_SC).2⟩
      · intro s hs
        dsimp only [H_comb]
        by_cases hle : s ≤ 1 / 2
        · rw [if_pos hle, if_pos hle, hPer_γrim]
        · rw [if_neg hle, if_neg hle]
          have h2s1 : 2 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
          rw [hPerH (2 * s - 1) h2s1]
      · intro t ht
        refine ⟨?_, ?_⟩
        · dsimp only [H_comb]
          rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          simpa using (hR_01 (γ_rim t) (hγrim_props t ht).1).1
        · dsimp only [H_comb, p₀']
          rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          have h11 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
          rw [h11, (hEndsH t ht).2]
    exact hEss_OB_EΔ hNull_OB

  
  have hInj_side : Function.Injective emb_side := by
    dsimp only [emb_side]
    rcases hEps with rfl | rfl
    · simpa using hInj_emb_neg
    · simpa using hInj_emb_pos

  have hPi_side : ∀ a ∈ X₀_sd, π_split (Pi.single (emb_side a) 1) = Pi.single a 1 := by
    intro a ha
    dsimp only [emb_side]
    rcases hEps with rfl | rfl
    · simpa using (hPi_emb a ha).1
    · simpa using (hPi_emb a ha).2

  let tris_C_sd : List (Finset (Fin K_sd.n)) :=
    (fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd_of C_star))
  let S_C_sd : Set (Fin K_sd.n → ℝ) := surf2Carrier K_sd.n tris_C_sd

  have hImg_SCsd : π_sd '' S_C_sd = S_Cstar := (hComps_sd C_star hCstar).2.2

  have hSurfTri_props : ∀ f ∈ fc1SurfTris K_sd X₀_sd,
      f ⊆ X₀_sd ∧ ∃ t_sd ∈ K_sd.tets, f ⊆ zhTetFinset t_sd := by
    intro f hf
    unfold fc1SurfTris at hf
    obtain ⟨hf_pow, hf_tet⟩ := List.mem_filter.mp hf
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)).1,
      of_decide_eq_true hf_tet⟩

  have hSCsd_sub : S_C_sd ⊆ K_sd.carrier := by
    rintro w ⟨f, hf, hw_f⟩
    obtain ⟨_, t_sd, ht_sd, hf_sub⟩ := hSurfTri_props f (List.mem_of_mem_filter hf)
    exact ⟨t_sd, ht_sd, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hSimp_img_side_raw : ∀ f : Finset (Fin K_sd.n), f ⊆ X₀_sd →
      π_split '' simplexCarrier (K_sd.n + X₀_sd.card) (f.image emb_side) =
        simplexCarrier K_sd.n f := by
    intro f hf_sub
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz_sum_sub : z = ∑ u ∈ f.image emb_side,
          z u • (Pi.single u (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) := by
        conv_lhs => rw [hVecExpand z]
        exact (Finset.sum_subset (Finset.subset_univ _)
          (fun u _ hu => by rw [hz.2.2 u hu, zero_smul])).symm
      have hz_img : z = ∑ a ∈ f,
          z (emb_side a) • (Pi.single (emb_side a) (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) := by
        conv_lhs => rw [hz_sum_sub]
        exact Finset.sum_image (fun a _ b _ hab => hInj_side hab)
      have hπz_eq : π_split z = ∑ a ∈ f,
          z (emb_side a) • (Pi.single a (1 : ℝ) : Fin K_sd.n → ℝ) := by
        conv_lhs => rw [hz_img]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [map_smul, hPi_side a (hf_sub ha)]
      have hπz_eval : ∀ i : Fin K_sd.n,
          π_split z i = ∑ a ∈ f, if i = a then z (emb_side a) else 0 := by
        intro i
        rw [hπz_eq, Finset.sum_apply]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp [Pi.single_apply]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hπz_eval i]
        exact Finset.sum_nonneg (fun a _ => by split_ifs; exacts [hz.1 _, le_rfl])
      · calc ∑ i : Fin K_sd.n, π_split z i
            = ∑ i ∈ f, π_split z i := by
              refine (Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => ?_)).symm
              rw [hπz_eval i]
              exact Finset.sum_eq_zero (fun a ha => if_neg (fun hia : i = a => hi (hia ▸ ha)))
          _ = ∑ a ∈ f, z (emb_side a) := by
              refine Finset.sum_congr rfl (fun a ha => ?_)
              rw [hπz_eval a, Finset.sum_ite_eq f a (fun x => z (emb_side x)), if_pos ha]
          _ = ∑ u ∈ f.image emb_side, z u :=
              (Finset.sum_image (fun a _ b _ hab => hInj_side hab)).symm
          _ = ∑ u : Fin (K_sd.n + X₀_sd.card), z u :=
              Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hz.2.2 u hu)
          _ = 1 := hz.2.1
      · intro i hi
        rw [hπz_eval i]
        exact Finset.sum_eq_zero (fun a ha => if_neg (fun hia : i = a => hi (hia ▸ ha)))
    · intro hw
      let z : Fin (K_sd.n + X₀_sd.card) → ℝ := ∑ a ∈ f,
        w a • (Pi.single (emb_side a) (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ)
      have hz_eval : ∀ u : Fin (K_sd.n + X₀_sd.card),
          z u = ∑ a ∈ f, if u = emb_side a then w a else 0 := by
        intro u
        dsimp only [z]
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp [Pi.single_apply]
      have hz_mem : z ∈ simplexCarrier (K_sd.n + X₀_sd.card) (f.image emb_side) := by
        refine ⟨?_, ?_, ?_⟩
        · intro u
          rw [hz_eval u]
          exact Finset.sum_nonneg (fun a _ => by split_ifs; exacts [hw.1 a, le_rfl])
        · calc ∑ u : Fin (K_sd.n + X₀_sd.card), z u
              = ∑ u : Fin (K_sd.n + X₀_sd.card), ∑ a ∈ f,
                  w a * (Pi.single (emb_side a) (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) u := by
                refine Finset.sum_congr rfl (fun u _ => ?_)
                dsimp only [z]
                rw [Finset.sum_apply]
                simp [Pi.smul_apply, smul_eq_mul]
            _ = ∑ a ∈ f, ∑ u : Fin (K_sd.n + X₀_sd.card),
                  w a * (Pi.single (emb_side a) (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) u :=
                Finset.sum_comm
            _ = ∑ a ∈ f, w a := by
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [← Finset.mul_sum]
                have h1 : (∑ u : Fin (K_sd.n + X₀_sd.card),
                    (Pi.single (emb_side a) (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ) u) = 1 := by
                  simp [Pi.single_apply]
                rw [h1, mul_one]
            _ = ∑ a : Fin K_sd.n, w a :=
                Finset.sum_subset (Finset.subset_univ f) (fun a _ ha => hw.2.2 a ha)
            _ = 1 := hw.2.1
        · intro u hu
          rw [hz_eval u]
          refine Finset.sum_eq_zero (fun a ha => if_neg ?_)
          rintro rfl
          exact hu (Finset.mem_image_of_mem emb_side ha)
      refine ⟨z, hz_mem, ?_⟩
      dsimp only [z]
      rw [map_sum]
      calc ∑ a ∈ f, π_split (w a • (Pi.single (emb_side a) (1 : ℝ) : Fin (K_sd.n + X₀_sd.card) → ℝ))
          = ∑ a ∈ f, w a • (Pi.single a (1 : ℝ) : Fin K_sd.n → ℝ) := by
            refine Finset.sum_congr rfl (fun a ha => ?_)
            rw [map_smul, hPi_side a (hf_sub ha)]
        _ = ∑ a : Fin K_sd.n, w a • (Pi.single a (1 : ℝ) : Fin K_sd.n → ℝ) :=
            Finset.sum_subset (Finset.subset_univ f)
              (fun a _ ha => by rw [hw.2.2 a ha, zero_smul])
        _ = w := (hVecExpand w).symm

  have hSimp_img_side : ∀ f : Finset (Fin K_sd.n), f ⊆ X₀_sd →
      π_split '' simplexCarrier M_split.n (f.image emb_side) = simplexCarrier K_sd.n f :=
    hSimp_img_side_raw

  have hImg_SCside : π_split '' S_C_side = S_C_sd := by
    ext w
    simp only [S_C_side, S_C_sd, tris_C_sd, surf2Carrier, Set.mem_image, Set.mem_setOf_eq,
      List.mem_map]
    constructor
    · rintro ⟨z, ⟨_, ⟨f, hf, rfl⟩, hz_f⟩, rfl⟩
      refine ⟨f, hf, ?_⟩
      rw [← hSimp_img_side f (hSurfTri_props f (List.mem_of_mem_filter hf)).1]
      exact ⟨z, hz_f, rfl⟩
    · rintro ⟨f, hf, hw_f⟩
      rw [← hSimp_img_side f (hSurfTri_props f (List.mem_of_mem_filter hf)).1] at hw_f
      rcases hw_f with ⟨z, hz_f, rfl⟩
      exact ⟨z, ⟨f.image emb_side, ⟨f, hf, rfl⟩, hz_f⟩, rfl⟩

  have hInj_πsplit_SCside : Set.InjOn π_split S_C_side := by
    rcases hEps with rfl | rfl
    · refine hInj_Sneg.mono ?_
      rintro z ⟨f', hf'_map, hz_f⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'_map
      have hemb : emb_side = emb_neg := if_neg (by decide)
      rw [hemb] at hz_f
      exact ⟨f.image emb_neg, List.mem_map.mpr ⟨f, List.mem_of_mem_filter hf, rfl⟩, hz_f⟩
    · refine hInj_Spos.mono ?_
      rintro z ⟨f', hf'_map, hz_f⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'_map
      have hemb : emb_side = emb_pos := if_pos rfl
      rw [hemb] at hz_f
      exact ⟨f.image emb_pos, List.mem_map.mpr ⟨f, List.mem_of_mem_filter hf, rfl⟩, hz_f⟩

  have hInj_rimProj : Set.InjOn (fun z => π_sd (π_split z)) S_C_side :=
    hInj_πsd.comp hInj_πsplit_SCside (fun z hz => hSCsd_sub (hImg_SCside ▸ ⟨z, hz, rfl⟩))

  have hImg_rimProj : (fun z => π_sd (π_split z)) '' S_C_side = S_Cstar := by
    rw [← hImg_SCsd, ← hImg_SCside]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨π_split z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩

  have hRim_SCstar_EΔ : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      π_sd (π_split (E_Δ x)) ∈ S_Cstar := by
    intro x hx hmax
    rw [← hImg_rimProj]
    exact ⟨E_Δ x, (hRim_SC_EΔ x hx hmax).1, rfl⟩

  obtain ⟨Φ_rim_inv, hCont_Φrim_inv, hMaps_Φrim_inv, hLeft_Φrim_inv, _⟩ :=
    hCompactBijInv S_C_side S_Cstar (fun z => π_sd (π_split z))
      (hCompactSurf2 M_split.n _) (hCont_πsd.comp hCont_πsplit) hInj_rimProj hImg_rimProj

  have hEss_SCstar_EΔ :
      ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => π_sd (π_split (E_Δ (zhSqRim s)))) := by
    rintro ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndsH⟩
    refine hEss_SCside ⟨fun p => Φ_rim_inv (H p), Φ_rim_inv p₀, hMaps_Φrim_inv hp₀, ?_, ?_, ?_, ?_⟩
    · exact hCont_Φrim_inv.comp hContH (fun p hp => hMapsH p.1 hp.1 p.2 hp.2)
    · intro s hs t ht
      exact hMaps_Φrim_inv (hMapsH s hs t ht)
    · intro s hs
      exact congrArg Φ_rim_inv (hPerH s hs)
    · intro t ht
      obtain ⟨h0, h1⟩ := hEndsH t ht
      obtain ⟨hc, hm⟩ := hSqRim t ht
      refine ⟨?_, congrArg Φ_rim_inv h1⟩
      dsimp only
      rw [h0]
      exact hLeft_Φrim_inv (E_Δ (zhSqRim t)) (hRim_SC_EΔ (zhSqRim t) hc hm).1

  
  have hBdrySumOne : ∀ z ∈ M_split.carrier, π_split z ∈ K_sd.bdryCarrier →
      (∑ u ∈ V_bdry_split, z u) = 1 := by
    rintro z ⟨t', _ht', hz_t'⟩ ⟨f_b, hf_b_bdry, hπz_fb⟩
    have hZero_outside : ∀ u₀ : Fin M_split.n, u₀ ∉ V_bdry_split → z u₀ = 0 := by
      intro u₀ hu₀
      have hv₀_not : fc1s1ProjVert K_sd X₀_sd u₀ ∉ f_b := by
        intro hv₀_in
        exact hu₀ ((hV_mem u₀).mpr ⟨f_b, hf_b_bdry, hv₀_in⟩)
      have hπ_zero : π_split z (fc1s1ProjVert K_sd X₀_sd u₀) = 0 :=
        hπz_fb.2.2 _ hv₀_not
      have hπ_expand : π_split z (fc1s1ProjVert K_sd X₀_sd u₀) =
          ∑ u : Fin M_split.n, z u *
            (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ)
              (fc1s1ProjVert K_sd X₀_sd u₀) := by
        change (∑ u : Fin M_split.n,
          z u • (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ))
            (fc1s1ProjVert K_sd X₀_sd u₀) = _
        rw [Finset.sum_apply]
        simp [Pi.smul_apply, smul_eq_mul]
      have hTerm_nonneg : ∀ u : Fin M_split.n,
          0 ≤ z u * (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ)
            (fc1s1ProjVert K_sd X₀_sd u₀) := by
        intro u
        refine mul_nonneg (hz_t'.1 u) ?_
        by_cases hEq : fc1s1ProjVert K_sd X₀_sd u₀ = fc1s1ProjVert K_sd X₀_sd u
        · rw [hEq, Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne hEq]
      have hle : z u₀ ≤ π_split z (fc1s1ProjVert K_sd X₀_sd u₀) := by
        rw [hπ_expand]
        calc z u₀ = z u₀ * (Pi.single (fc1s1ProjVert K_sd X₀_sd u₀) (1 : ℝ) : Fin K_sd.n → ℝ)
              (fc1s1ProjVert K_sd X₀_sd u₀) := by rw [Pi.single_eq_same, mul_one]
          _ ≤ ∑ u : Fin M_split.n, z u *
              (Pi.single (fc1s1ProjVert K_sd X₀_sd u) (1 : ℝ) : Fin K_sd.n → ℝ)
                (fc1s1ProjVert K_sd X₀_sd u₀) :=
            Finset.single_le_sum (fun u _ => hTerm_nonneg u) (Finset.mem_univ u₀)
      exact le_antisymm (hπ_zero ▸ hle) (hz_t'.1 u₀)
    calc ∑ u ∈ V_bdry_split, z u
        = ∑ u : Fin M_split.n, z u :=
          Finset.sum_subset (Finset.subset_univ V_bdry_split) (fun u _ hu => hZero_outside u hu)
      _ = 1 := hz_t'.2.1

  have hNoBdry_EΔ : ∀ x ∈ closedCube3 1,
      π_split (E_Δ x) ∈ K_sd.carrier ∧ π_split (E_Δ x) ∉ K_sd.bdryCarrier := by
    intro x hx
    have hz_mem : E_Δ x ∈ M_split.carrier := hSub_EΔ ⟨x, hx, rfl⟩
    have hπ_carr : π_split (E_Δ x) ∈ K_sd.carrier := by
      rw [← hImg_πsplit]
      exact ⟨E_Δ x, hz_mem, rfl⟩
    refine ⟨hπ_carr, ?_⟩
    by_cases hmax : max (|x 0|) (|x 1|) = 1
    · intro hbdry
      have h1 : (∑ u ∈ V_bdry_split, E_Δ x u) = 1 := hBdrySumOne (E_Δ x) hz_mem hbdry
      have hlt : (∑ u ∈ V_bdry_split, E_Δ x u) < 1 / 4 := (hRim_SC_EΔ x hx hmax).2
      linarith
    · intro hbdry
      have hz_bdry : E_Δ x ∈ M_split.bdryCarrier :=
        (hBdry_iff_split (E_Δ x) hz_mem).mpr (Or.inl hbdry)
      exact hmax ((hBdry_EΔ x hx).mp hz_bdry)

  have hInt_not_Ssd : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) ≠ 1 →
      π_split (E_Δ x) ∉ S_sd_all := by
    intro x hx hne hSsd
    have hz_mem : E_Δ x ∈ M_split.carrier := hSub_EΔ ⟨x, hx, rfl⟩
    have hz_bdry : E_Δ x ∈ M_split.bdryCarrier :=
      (hBdry_iff_split (E_Δ x) hz_mem).mpr (Or.inr hSsd)
    exact hne ((hBdry_EΔ x hx).mp hz_bdry)

  
  
  
  let α_mid : ℝ := (2 * r₃ + α_safe) / 3
  let α₂ : ℝ := (r₃ + 2 * α_safe) / 3
  have hα_mid : r₃ < α_mid := by dsimp [α_mid]; linarith
  have hα_mid_α2 : α_mid < α₂ := by dsimp [α_mid, α₂]; linarith
  have hα2_safe : α₂ < α_safe := by dsimp [α₂]; linarith
  have hα2_half : α₂ < 1 / 2 := by linarith
  have hα_mid_lo : 3 / 8 < α_mid := by linarith

  have hGeom : FC1SCPushShellGeomSpec α_mid α₂ :=
    hPushGeomFn α_mid α₂ hα_mid_lo hα_mid_α2 hα2_half
  let ψ : R3 → R3 := fc1scPrefixShellPush α_mid α₂
  have hGeom_tetIff := hGeom.1
  have hGeom_gauge := hGeom.2.1
  have hCont_ψ : Continuous ψ := hGeom.2.2.1
  have hMaps_ψ : Set.MapsTo ψ (stdTetSet3 \ wtOpenHomTet (1 / 4))
      (stdTetSet3 \ wtOpenHomTet α_mid) := hGeom.2.2.2.1
  have hInj_ψ : Set.InjOn ψ (stdTetSet3 \ wtOpenHomTet (1 / 4)) := hGeom.2.2.2.2.1
  have hAvoid_ψ : ∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
      u ∉ wtBdryHomTet (1 / 4) → ψ u ∉ wtClosedHomTet α_mid := hGeom.2.2.2.2.2.1
  have hFix_ψ : ∀ u : R3, α₂ ≤ wtTetGauge u → ψ u = u := hGeom.2.2.2.2.2.2.1
  have hLe_ψ : ∀ u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4),
      wtTetGauge u ≤ α₂ → wtTetGauge (ψ u) ≤ α₂ := hGeom.2.2.2.2.2.2.2.1

  
  have hCard_t0 : (zhTetFinset t₀).card = 4 := hMan_W11.2.2.1 t₀ ht0
  have ht0_dist :
      t₀.1 ≠ t₀.2.1 ∧ t₀.1 ≠ t₀.2.2.1 ∧ t₀.1 ≠ t₀.2.2.2 ∧
      t₀.2.1 ≠ t₀.2.2.1 ∧ t₀.2.1 ≠ t₀.2.2.2 ∧ t₀.2.2.1 ≠ t₀.2.2.2 := by
    have hc3 : ({t₀.2.2.1, t₀.2.2.2} : Finset (Fin W₁₁.n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le t₀.2.2.1 {t₀.2.2.2}) (by simp)
    have hc2 : ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset (Fin W₁₁.n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le t₀.2.1 {t₀.2.2.1, t₀.2.2.2}) (by omega)
    have hnot0 : t₀.1 ∉ ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset (Fin W₁₁.n)) := by
      intro hmem
      have heq : zhTetFinset t₀ = {t₀.2.1, t₀.2.2.1, t₀.2.2.2} :=
        Finset.insert_eq_of_mem hmem
      rw [heq] at hCard_t0
      omega
    have hcard3 : ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset (Fin W₁₁.n)).card = 3 := by
      have h4 : (insert t₀.1 ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset (Fin W₁₁.n))).card = 4 :=
        hCard_t0
      rw [Finset.card_insert_of_notMem hnot0] at h4
      omega
    have hnot1 : t₀.2.1 ∉ ({t₀.2.2.1, t₀.2.2.2} : Finset (Fin W₁₁.n)) := by
      intro hmem
      rw [Finset.insert_eq_of_mem hmem] at hcard3
      omega
    have hcard2 : ({t₀.2.2.1, t₀.2.2.2} : Finset (Fin W₁₁.n)).card = 2 := by
      rw [Finset.card_insert_of_notMem hnot1] at hcard3
      omega
    have hnot2 : t₀.2.2.1 ≠ t₀.2.2.2 := by
      intro heq
      rw [heq] at hcard2
      simp at hcard2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot0 hnot1
    exact ⟨hnot0.1, hnot0.2.1, hnot0.2.2, hnot1.1, hnot1.2, hnot2⟩

  rcases ht0_dist with ⟨ht0_01, ht0_02, ht0_03, ht0_12, ht0_13, ht0_23⟩

  have hEmb_coords : ∀ u : R3,
      zhStdTetEmbed W₁₁.n t₀ u t₀.1 = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed W₁₁.n t₀ u t₀.2.1 = u 0 ∧
      zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.1 = u 1 ∧
      zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.2 = u 2 ∧
      (∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ → zhStdTetEmbed W₁₁.n t₀ u i = 0) := by
    intro u
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, ht0_01, ht0_02, ht0_03]
    · simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        Ne.symm ht0_01, ht0_12, ht0_13]
    · simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        Ne.symm ht0_02, Ne.symm ht0_12, ht0_23]
    · simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        Ne.symm ht0_03, Ne.symm ht0_13, Ne.symm ht0_23]
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hi0, hi1, hi2, hi3⟩
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, hi0, hi1, hi2, hi3]

  have hSum_t0 : ∀ g : Fin W₁₁.n → ℝ,
      (∑ i ∈ zhTetFinset t₀, g i) = g t₀.1 + g t₀.2.1 + g t₀.2.2.1 + g t₀.2.2.2 := by
    intro g
    unfold zhTetFinset
    rw [Finset.sum_insert (by simp [ht0_01, ht0_02, ht0_03]),
      Finset.sum_insert (by simp [ht0_12, ht0_13]),
      Finset.sum_insert (by simp [ht0_23]),
      Finset.sum_singleton]
    ring

  have hReadout_emb : ∀ u : R3, fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    obtain ⟨_, h1, h2, h3, _⟩ := hEmb_coords u
    ext k
    fin_cases k
    · change (BraidClosure.mkR3 _ _ _) 0 = u 0
      rw [hmk0, h1]
    · change (BraidClosure.mkR3 _ _ _) 1 = u 1
      rw [hmk1, h2]
    · change (BraidClosure.mkR3 _ _ _) 2 = u 2
      rw [hmk2, h3]

  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) :=
    Function.LeftInverse.injective hReadout_emb

  have hGauge_eq_min : ∀ u : R3,
      wtTetGauge u = 1 - 4 * fc1scTetMinCoord t₀ (zhStdTetEmbed W₁₁.n t₀ u) := by
    intro u
    obtain ⟨h0, h1, h2, h3, _⟩ := hEmb_coords u
    rw [hGeom_gauge u]
    unfold fc1scTetMinCoord
    rw [h0, h1, h2, h3]

  have hEmb_mem_simp : ∀ u ∈ stdTetSet3,
      zhStdTetEmbed W₁₁.n t₀ u ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro u ⟨hu0, hu1, hu2, hus⟩
    obtain ⟨h0, h1, h2, h3, hout⟩ := hEmb_coords u
    refine ⟨?_, ?_, hout⟩
    · intro i
      by_cases hi : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [h0]; linarith
        · rw [h1]; exact hu0
        · rw [h2]; exact hu1
        · rw [h3]; exact hu2
      · rw [hout i hi]
    · rw [← Finset.sum_subset (Finset.subset_univ (zhTetFinset t₀))
        (fun i _ hi => hout i hi), hSum_t0, h0, h1, h2, h3]
      ring

  have hEmb_mem_W11 : ∀ u ∈ stdTetSet3, zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier :=
    fun u hu => ⟨t₀, ht0, hEmb_mem_simp u hu⟩

  have hReadout_on_simp : ∀ y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      fc1scTetReadout t₀ y ∈ stdTetSet3 ∧ zhStdTetEmbed W₁₁.n t₀ (fc1scTetReadout t₀ y) = y := by
    intro y hy
    have hsum4 : y t₀.1 + y t₀.2.1 + y t₀.2.2.1 + y t₀.2.2.2 = 1 := by
      rw [← hSum_t0 y,
        Finset.sum_subset (Finset.subset_univ (zhTetFinset t₀)) (fun i _ hi => hy.2.2 i hi)]
      exact hy.2.1
    let u : R3 := fc1scTetReadout t₀ y
    have hu0 : u 0 = y t₀.2.1 := hmk0 _ _ _
    have hu1 : u 1 = y t₀.2.2.1 := hmk1 _ _ _
    have hu2 : u 2 = y t₀.2.2.2 := hmk2 _ _ _
    have hy0 : y t₀.1 ≥ 0 := hy.1 t₀.1
    have hu_std : u ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hu0]; exact hy.1 t₀.2.1
      · rw [hu1]; exact hy.1 t₀.2.2.1
      · rw [hu2]; exact hy.1 t₀.2.2.2
      · rw [hu0, hu1, hu2]; linarith
    refine ⟨hu_std, ?_⟩
    obtain ⟨h0, h1, h2, h3, hout⟩ := hEmb_coords u
    ext i
    by_cases hi : i ∈ zhTetFinset t₀
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [h0, hu0, hu1, hu2]; linarith
      · rw [h1, hu0]
      · rw [h2, hu1]
      · rw [h3, hu2]
    · rw [hout i hi, hy.2.2 i hi]

  have hPosMinInT0 : ∀ y ∈ W₁₁.carrier, 0 < fc1scTetMinCoord t₀ y →
      y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro y ⟨t, ht, hy_t⟩ hpos
    unfold fc1scTetMinCoord at hpos
    have hm1 : 0 < min (y t₀.1) (y t₀.2.1) := lt_of_lt_of_le hpos (min_le_left _ _)
    have hm2 : 0 < min (y t₀.2.2.1) (y t₀.2.2.2) := lt_of_lt_of_le hpos (min_le_right _ _)
    have hy0 : 0 < y t₀.1 := lt_of_lt_of_le hm1 (min_le_left _ _)
    have hy1 : 0 < y t₀.2.1 := lt_of_lt_of_le hm1 (min_le_right _ _)
    have hy2 : 0 < y t₀.2.2.1 := lt_of_lt_of_le hm2 (min_le_left _ _)
    have hy3 : 0 < y t₀.2.2.2 := lt_of_lt_of_le hm2 (min_le_right _ _)
    have hSub : zhTetFinset t₀ ⊆ zhTetFinset t := by
      intro v hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      by_contra hnot
      have hz0 : y v = 0 := hy_t.2.2 v hnot
      rcases hv with rfl | rfl | rfl | rfl <;> linarith
    have hCard_t : (zhTetFinset t).card = 4 := hMan_W11.2.2.1 t ht
    have hEq_tet : zhTetFinset t₀ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le hSub (by omega)
    rwa [hEq_tet]

  have hShellClosedIff : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ W₁₁.carrier,
      y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α ↔
        (1 - α) / 4 ≤ fc1scTetMinCoord t₀ y := by
    intro α hα y hy
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' := (hGeom_tetIff α hα u).1.mp hu
      have hg := hGauge_eq_min u
      linarith [hu'.2]
    · intro hle
      have hpos : 0 < fc1scTetMinCoord t₀ y := by linarith [hα.2]
      obtain ⟨hu_std, hy_eq⟩ := hReadout_on_simp y (hPosMinInT0 y hy hpos)
      refine ⟨fc1scTetReadout t₀ y, (hGeom_tetIff α hα _).1.mpr ⟨hu_std, ?_⟩, hy_eq⟩
      have hg := hGauge_eq_min (fc1scTetReadout t₀ y)
      rw [hy_eq] at hg
      linarith

  have hShellOpenIff : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ W₁₁.carrier,
      y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α ↔
        (1 - α) / 4 < fc1scTetMinCoord t₀ y := by
    intro α hα y hy
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' := (hGeom_tetIff α hα u).2.1.mp hu
      have hg := hGauge_eq_min u
      linarith [hu'.2]
    · intro hlt
      have hpos : 0 < fc1scTetMinCoord t₀ y := by linarith [hα.2]
      obtain ⟨hu_std, hy_eq⟩ := hReadout_on_simp y (hPosMinInT0 y hy hpos)
      refine ⟨fc1scTetReadout t₀ y, (hGeom_tetIff α hα _).2.1.mpr ⟨hu_std, ?_⟩, hy_eq⟩
      have hg := hGauge_eq_min (fc1scTetReadout t₀ y)
      rw [hy_eq] at hg
      linarith

  have hSub_mid_safe : wtClosedHomTet α_mid ⊆ wtClosedHomTet α_safe := by
    intro u hu
    have hu' := (hGeom_tetIff α_mid ⟨by linarith, by linarith⟩ u).1.mp hu
    exact (hGeom_tetIff α_safe ⟨by linarith, by linarith⟩ u).1.mpr ⟨hu'.1, by linarith [hu'.2]⟩

  have hDisj_X1_mid : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) :=
    hDisj_X1_safe.mono_right (Set.image_mono hSub_mid_safe)

  have hDisj_K_mid : ∀ t ∈ K.tets, (zhTetFinset t ∩ X₀).Nonempty →
      Disjoint (ι_K '' zhSimplexCarrier K.n (zhTetFinset t))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) :=
    fun t ht hne => (hDisj_K_safe t ht hne).mono_right (Set.image_mono hSub_mid_safe)

  let Y_K : Set (Fin W₁₁.n → ℝ) := ι_K '' K.carrier
  have hYK_eq_M1 : Y_K = ι₁_ext '' M₁_ext.carrier := hImg_ιK
  have hYK_sub_W11 : Y_K ⊆ W₁₁.carrier := by
    rw [hYK_eq_M1, hImg_M1]
    exact Set.sdiff_subset

  have hMinCoord_Ksd : ∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
      ∀ w_sd ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd),
        fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) < (1 - α₂) / 4 := by
    intro t_sd ht_sd hne w_sd hw_sd
    have hw_carr : w_sd ∈ K_sd.carrier := ⟨t_sd, ht_sd, hw_sd⟩
    have hπ_carr : π_sd w_sd ∈ K.carrier := hImg_πsd ▸ ⟨w_sd, hw_carr, rfl⟩
    have hy_W11 : ι_K (π_sd w_sd) ∈ W₁₁.carrier := hYK_sub_W11 ⟨π_sd w_sd, hπ_carr, rfl⟩
    have hy_not_safe : ι_K (π_sd w_sd) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe := by
      have hmem_img : ι_K (π_sd w_sd) ∈
          ι_K '' (π_sd '' zhSimplexCarrier K_sd.n (zhTetFinset t_sd)) :=
        ⟨π_sd w_sd, ⟨w_sd, hw_sd, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hDisj_Ksd_safe t_sd ht_sd hne) hmem_img
    have hlt_safe : fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) < (1 - α_safe) / 4 := by
      by_contra hge
      exact hy_not_safe ((hShellClosedIff α_safe ⟨by linarith, by linarith⟩ _ hy_W11).mpr
        (not_lt.mp hge))
    linarith

  have hMuZero_of_shell : ∀ w_sd ∈ K_sd.carrier,
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) →
      fc1sMu K_sd X₀_sd w_sd = 0 := by
    rintro w_sd ⟨t_sd, ht_sd, hw_t⟩ hge
    have hEmpty : zhTetFinset t_sd ∩ X₀_sd = ∅ := by
      by_contra hne
      have hlt := hMinCoord_Ksd t_sd ht_sd (Finset.nonempty_iff_ne_empty.mpr hne) w_sd hw_t
      linarith
    unfold fc1sMu
    refine Finset.sum_eq_zero (fun a ha => hw_t.2.2 a (fun hat => ?_))
    have hmem : a ∈ zhTetFinset t_sd ∩ X₀_sd := Finset.mem_inter.mpr ⟨hat, ha⟩
    rw [hEmpty] at hmem
    exact Finset.notMem_empty a hmem

  
  have hSmid_minCoord : ∀ w_b ∈ S_mid_K,
      (1 - r₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K w_b) := by
    have hr2_vert_mem : ∀ j : Fin 4, wtHomTetVert r₂ j ∈ wtClosedHomTet r₂ := by
      intro j
      refine ⟨![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
        BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j, ?_, rfl⟩
      fin_cases j <;> simp [stdTetSet3, BraidClosure.mkR3]
    have hr2_vert_min : ∀ j : Fin 4,
        (1 - r₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (Pi.single (v_r2_K j) 1)) := by
      intro j
      rw [hShell_K.2.2.2.1 j]
      have hu_mem := hr2_vert_mem j
      have hu_std : wtHomTetVert r₂ j ∈ stdTetSet3 :=
        ((hGeom_tetIff r₂ ⟨by linarith, by linarith⟩ _).1.mp hu_mem).1
      exact (hShellClosedIff r₂ ⟨by linarith, by linarith⟩ _
        (hEmb_mem_W11 _ hu_std)).mp ⟨wtHomTetVert r₂ j, hu_mem, rfl⟩
    intro w_b hw_b
    rw [hShell_K.2.2.2.2.2.1] at hw_b
    rw [Set.mem_iUnion] at hw_b
    rcases hw_b with ⟨i_face, hw_face⟩
    let F_i : Finset (Fin K.n) := (Finset.univ.erase i_face).image v_r2_K
    have hw_sum : w_b = ∑ u ∈ F_i, w_b u • Pi.single u (1 : ℝ) := by
      conv_lhs => rw [hVecExpand w_b]
      exact (Finset.sum_subset (Finset.subset_univ F_i)
        (fun u _ hu => by rw [hw_face.2.2 u hu, zero_smul])).symm
    have hCoord_ge : ∀ v_t : Fin W₁₁.n,
        (∀ j : Fin 4, (1 - r₂) / 4 ≤ ι_K (Pi.single (v_r2_K j) 1) v_t) →
        (1 - r₂) / 4 ≤ (ι_K w_b) v_t := by
      intro v_t hv_t
      have hExpand : (ι_K w_b) v_t = ∑ u ∈ F_i, w_b u * (ι_K (Pi.single u 1) v_t) := by
        conv_lhs => rw [hw_sum, map_sum, Finset.sum_apply]
        simp [Pi.smul_apply, smul_eq_mul]
      rw [hExpand]
      have hSum1 : (∑ u ∈ F_i, w_b u) = 1 := by
        calc ∑ u ∈ F_i, w_b u = ∑ u : Fin K.n, w_b u :=
            Finset.sum_subset (Finset.subset_univ F_i) (fun u _ hu => hw_face.2.2 u hu)
          _ = 1 := hw_face.2.1
      calc (1 - r₂) / 4 = (∑ u ∈ F_i, w_b u) * ((1 - r₂) / 4) := by rw [hSum1, one_mul]
        _ = ∑ u ∈ F_i, w_b u * ((1 - r₂) / 4) := Finset.sum_mul _ _ _
        _ ≤ ∑ u ∈ F_i, w_b u * (ι_K (Pi.single u 1) v_t) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
          exact mul_le_mul_of_nonneg_left (hv_t j) (hw_face.1 _)
    have hvt_all : ∀ j : Fin 4,
        (1 - r₂) / 4 ≤ ι_K (Pi.single (v_r2_K j) 1) t₀.1 ∧
        (1 - r₂) / 4 ≤ ι_K (Pi.single (v_r2_K j) 1) t₀.2.1 ∧
        (1 - r₂) / 4 ≤ ι_K (Pi.single (v_r2_K j) 1) t₀.2.2.1 ∧
        (1 - r₂) / 4 ≤ ι_K (Pi.single (v_r2_K j) 1) t₀.2.2.2 := by
      intro j
      have hm := hr2_vert_min j
      unfold fc1scTetMinCoord at hm
      have hm1 := le_trans hm (min_le_left _ _)
      have hm2 := le_trans hm (min_le_right _ _)
      exact ⟨le_trans hm1 (min_le_left _ _), le_trans hm1 (min_le_right _ _),
        le_trans hm2 (min_le_left _ _), le_trans hm2 (min_le_right _ _)⟩
    unfold fc1scTetMinCoord
    exact le_min
      (le_min (hCoord_ge t₀.1 fun j => (hvt_all j).1)
              (hCoord_ge t₀.2.1 fun j => (hvt_all j).2.1))
      (le_min (hCoord_ge t₀.2.2.1 fun j => (hvt_all j).2.2.1)
              (hCoord_ge t₀.2.2.2 fun j => (hvt_all j).2.2.2))

  
  have hCont_minCoord : Continuous (fc1scTetMinCoord t₀) := by
    unfold fc1scTetMinCoord
    exact ((continuous_apply t₀.1).min (continuous_apply t₀.2.1)).min
      ((continuous_apply t₀.2.2.1).min (continuous_apply t₀.2.2.2))

  have hCont_readout : Continuous (fc1scTetReadout t₀) :=
    LinearMap.continuous_of_finiteDimensional (fc1scTetReadout t₀)

  have hCont_tetEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq_emb : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      funext u
      simp [zhStdTetEmbed, zhTetBaryComb]
    rw [hEq_emb]
    exact (((((continuous_const.sub (hCont_coord3 0)).sub (hCont_coord3 1)).sub
      (hCont_coord3 2)).smul continuous_const).add
      ((hCont_coord3 0).smul continuous_const)).add
      ((hCont_coord3 1).smul continuous_const) |>.add
      ((hCont_coord3 2).smul continuous_const)

  let G_W : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) :=
    letI := Classical.propDecidable
    fun y => if (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y then
      zhStdTetEmbed W₁₁.n t₀ (ψ (fc1scTetReadout t₀ y))
    else y

  have hGW_lo : ∀ y ∈ W₁₁.carrier, fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 → G_W y = y := by
    intro y hy hle
    dsimp only [G_W]
    letI := Classical.propDecidable
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y
    · rw [if_pos hge]
      have heq_mc : fc1scTetMinCoord t₀ y = (1 - α₂) / 4 := le_antisymm hle hge
      have hpos : 0 < fc1scTetMinCoord t₀ y := by linarith
      obtain ⟨_, hy_eq⟩ := hReadout_on_simp y (hPosMinInT0 y hy hpos)
      have hg : wtTetGauge (fc1scTetReadout t₀ y) = α₂ := by
        have hg0 := hGauge_eq_min (fc1scTetReadout t₀ y)
        rw [hy_eq, heq_mc] at hg0
        linarith
      rw [hFix_ψ _ (le_of_eq hg.symm), hy_eq]
    · exact if_neg hge

  have hGW_hi_apply : ∀ y : Fin W₁₁.n → ℝ, (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
      G_W y = zhStdTetEmbed W₁₁.n t₀ (ψ (fc1scTetReadout t₀ y)) := by
    intro y hge
    dsimp only [G_W]
    exact if_pos hge

  have hCont_GW : ContinuousOn G_W W₁₁.carrier := by
    have hCl_W11 : IsClosed W₁₁.carrier := (hCompactCarrier W₁₁).isClosed
    let W_lo : Set (Fin W₁₁.n → ℝ) :=
      {y ∈ W₁₁.carrier | fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4}
    let W_hi : Set (Fin W₁₁.n → ℝ) :=
      {y ∈ W₁₁.carrier | (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y}
    have hUnion_W : W₁₁.carrier = W_lo ∪ W_hi := by
      ext y
      simp only [W_lo, W_hi, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · intro hy
        rcases le_total (fc1scTetMinCoord t₀ y) ((1 - α₂) / 4) with hle | hge
        · exact Or.inl ⟨hy, hle⟩
        · exact Or.inr ⟨hy, hge⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hCl_lo : IsClosed W_lo :=
      hCl_W11.inter (isClosed_le hCont_minCoord continuous_const)
    have hCl_hi : IsClosed W_hi :=
      hCl_W11.inter (isClosed_le continuous_const hCont_minCoord)
    have hCont_Wlo : ContinuousOn G_W W_lo :=
      continuousOn_id.congr (fun y hy => hGW_lo y hy.1 hy.2)
    have hCont_Whi : ContinuousOn G_W W_hi :=
      (hCont_tetEmb.comp (hCont_ψ.comp hCont_readout)).continuousOn.congr
        (fun y hy => hGW_hi_apply y hy.2)
    rw [hUnion_W]
    exact hCont_Wlo.union_of_isClosed hCont_Whi hCl_lo hCl_hi

  have hGW_pushed_props : ∀ y ∈ Y_K, (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
      fc1scTetReadout t₀ y ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) ∧
      zhStdTetEmbed W₁₁.n t₀ (fc1scTetReadout t₀ y) = y ∧
      G_W y ∈ Y_K ∧
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (G_W y) ∧
      fc1scTetMinCoord t₀ (G_W y) < (1 - α_mid) / 4 ∧
      G_W y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid ∧
      G_W y ∉ ι_K '' K.bdryCarrier := by
    intro y hy hge
    have hy_W11 : y ∈ W₁₁.carrier := hYK_sub_W11 hy
    have hpos : 0 < fc1scTetMinCoord t₀ y := by linarith
    obtain ⟨hu_std, hy_eq⟩ := hReadout_on_simp y (hPosMinInT0 y hy_W11 hpos)
    let u : R3 := fc1scTetReadout t₀ y
    have hgu_eq : wtTetGauge u = 1 - 4 * fc1scTetMinCoord t₀ y := by
      have hg0 := hGauge_eq_min u
      rwa [hy_eq] at hg0
    have hgu_le_α2 : wtTetGauge u ≤ α₂ := by linarith
    have hy_not_r2 : y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ := by
      have hy_M1 : y ∈ ι₁_ext '' M₁_ext.carrier := hYK_eq_M1 ▸ hy
      exact Set.disjoint_left.mp hDisj_M1_r2 hy_M1
    have hmc_le_r2 : fc1scTetMinCoord t₀ y ≤ (1 - r₂) / 4 := by
      by_contra hgt
      exact hy_not_r2 ((hShellOpenIff r₂ ⟨by linarith, by linarith⟩ y hy_W11).mpr
        (not_le.mp hgt))
    have hr2_le_gu : r₂ ≤ wtTetGauge u := by linarith
    have h14_lt_gu : 1 / 4 < wtTetGauge u := by linarith
    have hu_not_open14 : u ∉ wtOpenHomTet (1 / 4) := by
      intro hmem
      have hlt := ((hGeom_tetIff (1 / 4) (by norm_num) u).2.1.mp hmem).2
      linarith
    have hu_not_bdry14 : u ∉ wtBdryHomTet (1 / 4) := by
      intro hmem
      have heq := ((hGeom_tetIff (1 / 4) (by norm_num) u).2.2.mp hmem).2
      linarith
    have hu_dom : u ∈ stdTetSet3 \ wtOpenHomTet (1 / 4) := ⟨hu_std, hu_not_open14⟩
    have hψu_std : ψ u ∈ stdTetSet3 := (hMaps_ψ hu_dom).1
    have hψu_not_mid : ψ u ∉ wtClosedHomTet α_mid := hAvoid_ψ u hu_dom hu_not_bdry14
    have hαmid_lt_gψ : α_mid < wtTetGauge (ψ u) := by
      by_contra hle
      exact hψu_not_mid ((hGeom_tetIff α_mid ⟨by linarith, by linarith⟩ (ψ u)).1.mpr
        ⟨hψu_std, not_lt.mp hle⟩)
    have hgψ_le_α2 : wtTetGauge (ψ u) ≤ α₂ := hLe_ψ u hu_dom hgu_le_α2
    have hGW_eq : G_W y = zhStdTetEmbed W₁₁.n t₀ (ψ u) := hGW_hi_apply y hge
    have hy'_W11 : G_W y ∈ W₁₁.carrier := hGW_eq ▸ hEmb_mem_W11 (ψ u) hψu_std
    have hgψ_eq : wtTetGauge (ψ u) = 1 - 4 * fc1scTetMinCoord t₀ (G_W y) := by
      rw [hGW_eq]
      exact hGauge_eq_min (ψ u)
    have hmc_ge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (G_W y) := by linarith
    have hmc_lt_mid : fc1scTetMinCoord t₀ (G_W y) < (1 - α_mid) / 4 := by linarith
    have hy'_not_mid : G_W y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid := by
      intro hmem
      have hle := (hShellClosedIff α_mid ⟨by linarith, by linarith⟩ _ hy'_W11).mp hmem
      linarith
    have hy'_in_safe : G_W y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe := by
      rw [hGW_eq]
      refine ⟨ψ u, (hGeom_tetIff α_safe ⟨by linarith, by linarith⟩ (ψ u)).1.mpr
        ⟨hψu_std, by linarith⟩, rfl⟩
    have hy'_not_X1 : G_W y ∉ X₁ :=
      fun hx1 => Set.disjoint_left.mp hDisj_X1_safe hx1 hy'_in_safe
    have hy'_not_r2 : G_W y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ := by
      intro hmem
      have hgt := (hShellOpenIff r₂ ⟨by linarith, by linarith⟩ _ hy'_W11).mp hmem
      linarith
    have hy'_YK : G_W y ∈ Y_K := by
      rw [hYK_eq_M1, hImg_M1]
      exact ⟨hy'_W11, fun hbad => hbad.elim (fun hx1 => hy'_not_X1 hx1.1) hy'_not_r2⟩
    have hy'_not_bdryK : G_W y ∉ ι_K '' K.bdryCarrier := by
      rintro ⟨w_b, hw_b, hw_eq⟩
      rw [hBdry_K] at hw_b
      rcases hw_b with (hTm | hTp) | hSmid
      · have hmem_Tp : G_W y ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := by
          rw [Set.image_union, ← hImg_TKm, ← hImg_TKp]
          exact Or.inl ⟨w_b, hTm, hw_eq⟩
        rw [← hInter_X1_M1] at hmem_Tp
        exact hy'_not_X1 hmem_Tp.1
      · have hmem_Tp : G_W y ∈ ι₁_ext '' (T'_minus ∪ T'_plus) := by
          rw [Set.image_union, ← hImg_TKm, ← hImg_TKp]
          exact Or.inr ⟨w_b, hTp, hw_eq⟩
        rw [← hInter_X1_M1] at hmem_Tp
        exact hy'_not_X1 hmem_Tp.1
      · have hge_r2 : (1 - r₂) / 4 ≤ fc1scTetMinCoord t₀ (G_W y) := by
          rw [← hw_eq]
          exact hSmid_minCoord w_b hSmid
        linarith
    exact ⟨hu_dom, hy_eq, hy'_YK, hmc_ge, hmc_lt_mid, hy'_not_mid, hy'_not_bdryK⟩

  have hMaps_GW : Set.MapsTo G_W Y_K Y_K := by
    intro y hy
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y
    · exact (hGW_pushed_props y hy hge).2.2.1
    · rw [hGW_lo y (hYK_sub_W11 hy) (le_of_not_ge hge)]
      exact hy

  have hInj_GW : Set.InjOn G_W Y_K := by
    intro y₁ hy₁ y₂ hy₂ hEq
    by_cases hge₁ : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y₁
    · obtain ⟨hu₁_dom, hy₁_eq, _, hmc₁_ge, _, _, _⟩ := hGW_pushed_props y₁ hy₁ hge₁
      have hge₂ : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y₂ := by
        by_contra hlt₂
        have hlt₂' : fc1scTetMinCoord t₀ y₂ < (1 - α₂) / 4 := not_le.mp hlt₂
        have hGW₂ : G_W y₂ = y₂ := hGW_lo y₂ (hYK_sub_W11 hy₂) (le_of_lt hlt₂')
        rw [hEq, hGW₂] at hmc₁_ge
        linarith
      obtain ⟨hu₂_dom, hy₂_eq, _, _, _, _, _⟩ := hGW_pushed_props y₂ hy₂ hge₂
      rw [hGW_hi_apply y₁ hge₁, hGW_hi_apply y₂ hge₂] at hEq
      have hψ_eq : ψ (fc1scTetReadout t₀ y₁) = ψ (fc1scTetReadout t₀ y₂) := hInj_tetEmb hEq
      have hu_eq : fc1scTetReadout t₀ y₁ = fc1scTetReadout t₀ y₂ :=
        hInj_ψ hu₁_dom hu₂_dom hψ_eq
      calc y₁ = zhStdTetEmbed W₁₁.n t₀ (fc1scTetReadout t₀ y₁) := hy₁_eq.symm
        _ = zhStdTetEmbed W₁₁.n t₀ (fc1scTetReadout t₀ y₂) := by rw [hu_eq]
        _ = y₂ := hy₂_eq
    · have hlt₁ : fc1scTetMinCoord t₀ y₁ < (1 - α₂) / 4 := not_le.mp hge₁
      have hGW₁ : G_W y₁ = y₁ := hGW_lo y₁ (hYK_sub_W11 hy₁) (le_of_lt hlt₁)
      have hlt₂ : fc1scTetMinCoord t₀ y₂ < (1 - α₂) / 4 := by
        by_contra hge₂
        obtain ⟨_, _, _, hmc₂_ge, _, _, _⟩ := hGW_pushed_props y₂ hy₂ (not_lt.mp hge₂)
        rw [← hEq, hGW₁] at hmc₂_ge
        linarith
      have hGW₂ : G_W y₂ = y₂ := hGW_lo y₂ (hYK_sub_W11 hy₂) (le_of_lt hlt₂)
      rw [← hGW₁, ← hGW₂, hEq]

  have hInj_ιK_πsd : Set.InjOn (fun w_sd => ι_K (π_sd w_sd)) K_sd.carrier :=
    hInj_ιK.comp hInj_πsd (fun w_sd hw => hImg_πsd ▸ ⟨w_sd, hw, rfl⟩)

  have hImg_ιK_πsd : (fun w_sd => ι_K (π_sd w_sd)) '' K_sd.carrier = Y_K := by
    rw [show (fun w_sd => ι_K (π_sd w_sd)) = ι_K ∘ π_sd from rfl,
      Set.image_comp, hImg_πsd]

  obtain ⟨pi_sd_inv, hCont_pi_sd_inv, hMaps_pi_sd_inv, hLeft_pi_sd_inv, hRight_pi_sd_inv⟩ :=
    hCompactBijInv K_sd.carrier Y_K (fun w_sd => ι_K (π_sd w_sd))
      (hCompactCarrier K_sd) (hCont_ιK.comp hCont_πsd) hInj_ιK_πsd hImg_ιK_πsd

  let Ψ_push_sd : (Fin K_sd.n → ℝ) → (Fin K_sd.n → ℝ) :=
    fun w_sd => pi_sd_inv (G_W (ι_K (π_sd w_sd)))

  have hCont_Ψsd : ContinuousOn Ψ_push_sd K_sd.carrier := by
    have hMaps1 : Set.MapsTo (fun w_sd => ι_K (π_sd w_sd)) K_sd.carrier Y_K :=
      fun w_sd hw => hImg_ιK_πsd ▸ ⟨w_sd, hw, rfl⟩
    exact hCont_pi_sd_inv.comp
      ((hCont_GW.mono hYK_sub_W11).comp (hCont_ιK.comp hCont_πsd).continuousOn hMaps1)
      (hMaps_GW.comp hMaps1)

  have hMaps_Ψsd : Set.MapsTo Ψ_push_sd K_sd.carrier K_sd.carrier := by
    intro w_sd hw_sd
    exact hMaps_pi_sd_inv (hMaps_GW (hImg_ιK_πsd ▸ ⟨w_sd, hw_sd, rfl⟩))

  have hEval_Ψsd : ∀ w_sd ∈ K_sd.carrier,
      ι_K (π_sd (Ψ_push_sd w_sd)) = G_W (ι_K (π_sd w_sd)) := by
    intro w_sd hw_sd
    exact hRight_pi_sd_inv _ (hMaps_GW (hImg_ιK_πsd ▸ ⟨w_sd, hw_sd, rfl⟩))

  have hInj_Ψsd : Set.InjOn Ψ_push_sd K_sd.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hGW_eq : G_W (ι_K (π_sd w₁)) = G_W (ι_K (π_sd w₂)) := by
      rw [← hEval_Ψsd w₁ hw₁, ← hEval_Ψsd w₂ hw₂, hEq]
    have hy_eq : ι_K (π_sd w₁) = ι_K (π_sd w₂) :=
      hInj_GW (hImg_ιK_πsd ▸ ⟨w₁, hw₁, rfl⟩) (hImg_ιK_πsd ▸ ⟨w₂, hw₂, rfl⟩) hGW_eq
    exact hInj_ιK_πsd hw₁ hw₂ hy_eq

  have hΨsd_lo : ∀ w_sd ∈ K_sd.carrier,
      fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) ≤ (1 - α₂) / 4 → Ψ_push_sd w_sd = w_sd := by
    intro w_sd hw_sd hle
    have hy_YK : ι_K (π_sd w_sd) ∈ Y_K := hImg_ιK_πsd ▸ ⟨w_sd, hw_sd, rfl⟩
    dsimp only [Ψ_push_sd]
    rw [hGW_lo _ (hYK_sub_W11 hy_YK) hle]
    exact hLeft_pi_sd_inv w_sd hw_sd

  have hΨsd_hi : ∀ w_sd ∈ K_sd.carrier,
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) →
      ι_K (π_sd (Ψ_push_sd w_sd)) =
        zhStdTetEmbed W₁₁.n t₀ (ψ (fc1scTetReadout t₀ (ι_K (π_sd w_sd)))) ∧
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (Ψ_push_sd w_sd))) ∧
      fc1sMu K_sd X₀_sd w_sd = 0 ∧
      fc1sMu K_sd X₀_sd (Ψ_push_sd w_sd) = 0 := by
    intro w_sd hw_sd hge
    have hy_YK : ι_K (π_sd w_sd) ∈ Y_K := hImg_ιK_πsd ▸ ⟨w_sd, hw_sd, rfl⟩
    obtain ⟨_, _, _, hmc_ge, _, _, _⟩ := hGW_pushed_props _ hy_YK hge
    have hEval := hEval_Ψsd w_sd hw_sd
    have hmc_ge' : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (Ψ_push_sd w_sd))) := by
      rwa [hEval]
    exact ⟨hEval.trans (hGW_hi_apply _ hge), hmc_ge',
      hMuZero_of_shell w_sd hw_sd hge,
      hMuZero_of_shell (Ψ_push_sd w_sd) (hMaps_Ψsd hw_sd) hmc_ge'⟩

  have hΨsd_nonBdry : ∀ w_sd ∈ K_sd.carrier, w_sd ∉ K_sd.bdryCarrier →
      Ψ_push_sd w_sd ∉ K_sd.bdryCarrier ∧
      π_sd (Ψ_push_sd w_sd) ∈ K.carrier \ K.bdryCarrier ∧
      ι_K (π_sd (Ψ_push_sd w_sd)) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid := by
    intro w_sd hw_sd hnot_bdry
    have hy_YK : ι_K (π_sd w_sd) ∈ Y_K := hImg_ιK_πsd ▸ ⟨w_sd, hw_sd, rfl⟩
    have hy_not_imgBdry : ι_K (π_sd w_sd) ∉ ι_K '' K.bdryCarrier := by
      rintro ⟨w_b, hw_b, hw_eq⟩
      have hπ_carr : π_sd w_sd ∈ K.carrier := hImg_πsd ▸ ⟨w_sd, hw_sd, rfl⟩
      have hwb_carr : w_b ∈ K.carrier := hBdrySubCarrier K hw_b
      have hπ_eq : π_sd w_sd = w_b := hInj_ιK hπ_carr hwb_carr hw_eq.symm
      have hπ_in_bdry : π_sd w_sd ∈ π_sd '' K_sd.bdryCarrier := by
        rw [hImg_πsd_bdry, hπ_eq]
        exact hw_b
      rcases hπ_in_bdry with ⟨w_sd', hw_sd'_bdry, hπ_eq'⟩
      have hw_eq' : w_sd = w_sd' :=
        hInj_πsd hw_sd (hBdrySubCarrier K_sd hw_sd'_bdry) hπ_eq'.symm
      exact hnot_bdry (hw_eq' ▸ hw_sd'_bdry)
    have hGW_not_bdry : G_W (ι_K (π_sd w_sd)) ∉ ι_K '' K.bdryCarrier ∧
        G_W (ι_K (π_sd w_sd)) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid := by
      by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd w_sd))
      · obtain ⟨_, _, _, _, _, hnot_mid, hnot_bd⟩ := hGW_pushed_props _ hy_YK hge
        exact ⟨hnot_bd, hnot_mid⟩
      · have hlt : fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) < (1 - α₂) / 4 := not_le.mp hge
        rw [hGW_lo _ (hYK_sub_W11 hy_YK) (le_of_lt hlt)]
        refine ⟨hy_not_imgBdry, fun hmem => ?_⟩
        have hle_mid := (hShellClosedIff α_mid ⟨by linarith, by linarith⟩ _
          (hYK_sub_W11 hy_YK)).mp hmem
        linarith
    have hEval := hEval_Ψsd w_sd hw_sd
    have hπΨ_carr : π_sd (Ψ_push_sd w_sd) ∈ K.carrier :=
      hImg_πsd ▸ ⟨Ψ_push_sd w_sd, hMaps_Ψsd hw_sd, rfl⟩
    have hπΨ_not_bdry : π_sd (Ψ_push_sd w_sd) ∉ K.bdryCarrier := by
      intro hbdry
      exact hGW_not_bdry.1 (hEval ▸ ⟨π_sd (Ψ_push_sd w_sd), hbdry, rfl⟩)
    have hΨ_not_bdry : Ψ_push_sd w_sd ∉ K_sd.bdryCarrier := by
      intro hbdry
      exact hπΨ_not_bdry (hImg_πsd_bdry ▸ ⟨Ψ_push_sd w_sd, hbdry, rfl⟩)
    exact ⟨hΨ_not_bdry, ⟨hπΨ_carr, hπΨ_not_bdry⟩, hEval ▸ hGW_not_bdry.2⟩

  
  
  
  have hCont_mu : Continuous (fc1sMu K_sd X₀_sd) :=
    continuous_finsetSum X₀_sd (fun a _ => continuous_apply a)

  let Z_low : Set (Fin M_split.n → ℝ) :=
    {z ∈ M_split.carrier | fc1sMu K_sd X₀_sd (π_split z) ≤ 1 / 2}
  let K_sd_low : Set (Fin K_sd.n → ℝ) :=
    {w_sd ∈ K_sd.carrier | fc1sMu K_sd X₀_sd w_sd ≤ 1 / 2}

  have hComp_Zlow : IsCompact Z_low := by
    refine (hCompactCarrier M_split).of_isClosed_subset ?_ (fun _ hz => hz.1)
    exact (hCompactCarrier M_split).isClosed.inter
      (isClosed_le (hCont_mu.comp hCont_πsplit) continuous_const)

  have hZlow_sub : Z_low ⊆ M_split.carrier \ (S_neg_all ∪ S_pos_all) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hπ_carr : π_split z ∈ K_sd.carrier := hImg_πsplit ▸ ⟨z, hz.1, rfl⟩
    have hnot_Ssd : π_split z ∉ S_sd_all := by
      intro hmem
      have h1 : fc1sMu K_sd X₀_sd (π_split z) = 1 := (hMu_Ksd _ hπ_carr).2.1.mpr hmem
      linarith [hz.2]
    rintro (hneg | hpos)
    · exact hnot_Ssd (hSub_Sneg z hneg)
    · exact hnot_Ssd (hSub_Spos z hpos)

  have hInj_πsplit_Zlow : Set.InjOn π_split Z_low := hInj_πsplit_int.mono hZlow_sub

  have hImg_πsplit_Zlow : π_split '' Z_low = K_sd_low := by
    ext w_sd
    simp only [Z_low, K_sd_low, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, ⟨hz_carr, hz_mu⟩, rfl⟩
      exact ⟨hImg_πsplit ▸ ⟨z, hz_carr, rfl⟩, hz_mu⟩
    · rintro ⟨hw_carr, hw_mu⟩
      rw [← hImg_πsplit] at hw_carr
      rcases hw_carr with ⟨z, hz_carr, rfl⟩
      exact ⟨z, ⟨hz_carr, hw_mu⟩, rfl⟩

  obtain ⟨π_low_inv, hCont_πlow_inv, hMaps_πlow_inv, hLeft_πlow_inv, hRight_πlow_inv⟩ :=
    hCompactBijInv Z_low K_sd_low π_split hComp_Zlow hCont_πsplit
      hInj_πsplit_Zlow hImg_πsplit_Zlow

  let Ψ_split : (Fin M_split.n → ℝ) → (Fin M_split.n → ℝ) :=
    letI := Classical.propDecidable
    fun z => if (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z))) then
      π_low_inv (Ψ_push_sd (π_split z))
    else z

  have hΨsplit_hi_apply : ∀ z : Fin M_split.n → ℝ,
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z))) →
      Ψ_split z = π_low_inv (Ψ_push_sd (π_split z)) := by
    intro z hge
    dsimp only [Ψ_split]
    exact if_pos hge

  have hΨsplit_lo : ∀ z ∈ M_split.carrier,
      fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z))) ≤ (1 - α₂) / 4 → Ψ_split z = z := by
    intro z hz hle
    dsimp only [Ψ_split]
    letI := Classical.propDecidable
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z)))
    · rw [if_pos hge]
      have hπ_carr : π_split z ∈ K_sd.carrier := hImg_πsplit ▸ ⟨z, hz, rfl⟩
      rw [hΨsd_lo (π_split z) hπ_carr hle]
      have hmu0 : fc1sMu K_sd X₀_sd (π_split z) = 0 := hMuZero_of_shell (π_split z) hπ_carr hge
      exact hLeft_πlow_inv z ⟨hz, by linarith⟩
    · exact if_neg hge

  have hCont_Ψsplit : ContinuousOn Ψ_split M_split.carrier := by
    have hCl_M : IsClosed M_split.carrier := (hCompactCarrier M_split).isClosed
    have hCont_fn : Continuous (fun z : Fin M_split.n → ℝ => fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z)))) :=
      hCont_minCoord.comp (hCont_ιK.comp (hCont_πsd.comp hCont_πsplit))
    let M_lo : Set (Fin M_split.n → ℝ) :=
      {z ∈ M_split.carrier | fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z))) ≤ (1 - α₂) / 4}
    let M_hi : Set (Fin M_split.n → ℝ) :=
      {z ∈ M_split.carrier | (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z)))}
    have hUnion_M : M_split.carrier = M_lo ∪ M_hi := by
      ext z
      simp only [M_lo, M_hi, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · intro hz
        rcases le_total (fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z)))) ((1 - α₂) / 4) with hle | hge
        · exact Or.inl ⟨hz, hle⟩
        · exact Or.inr ⟨hz, hge⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hCl_lo : IsClosed M_lo := hCl_M.inter (isClosed_le hCont_fn continuous_const)
    have hCl_hi : IsClosed M_hi := hCl_M.inter (isClosed_le continuous_const hCont_fn)
    have hCont_Mlo : ContinuousOn Ψ_split M_lo :=
      continuousOn_id.congr (fun z hz => hΨsplit_lo z hz.1 hz.2)
    have hMaps_Mhi_Ksd : Set.MapsTo π_split M_hi K_sd.carrier :=
      fun z hz => hImg_πsplit ▸ ⟨z, hz.1, rfl⟩
    have hMaps_Mhi_low : Set.MapsTo (fun z => Ψ_push_sd (π_split z)) M_hi K_sd_low := by
      intro z hz
      have hπ_carr : π_split z ∈ K_sd.carrier := hMaps_Mhi_Ksd hz
      have hmu0 := (hΨsd_hi (π_split z) hπ_carr hz.2).2.2.2
      exact ⟨hMaps_Ψsd hπ_carr, by linarith⟩
    have hCont_Mhi : ContinuousOn Ψ_split M_hi :=
      (hCont_πlow_inv.comp (hCont_Ψsd.comp hCont_πsplit.continuousOn hMaps_Mhi_Ksd)
        hMaps_Mhi_low).congr (fun z hz => hΨsplit_hi_apply z hz.2)
    rw [hUnion_M]
    exact hCont_Mlo.union_of_isClosed hCont_Mhi hCl_lo hCl_hi

  have hMaps_Ψsplit : Set.MapsTo Ψ_split M_split.carrier M_split.carrier := by
    intro z hz
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z)))
    · rw [hΨsplit_hi_apply z hge]
      have hπ_carr : π_split z ∈ K_sd.carrier := hImg_πsplit ▸ ⟨z, hz, rfl⟩
      have hmu0 := (hΨsd_hi (π_split z) hπ_carr hge).2.2.2
      exact (hMaps_πlow_inv ⟨hMaps_Ψsd hπ_carr, by linarith⟩).1
    · rw [hΨsplit_lo z hz (le_of_not_ge hge)]
      exact hz

  have hEquiv_Ψsplit : ∀ z ∈ M_split.carrier,
      π_split (Ψ_split z) = Ψ_push_sd (π_split z) := by
    intro z hz
    have hπ_carr : π_split z ∈ K_sd.carrier := hImg_πsplit ▸ ⟨z, hz, rfl⟩
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z)))
    · rw [hΨsplit_hi_apply z hge]
      have hmu0 := (hΨsd_hi (π_split z) hπ_carr hge).2.2.2
      exact hRight_πlow_inv _ ⟨hMaps_Ψsd hπ_carr, by linarith⟩
    · have hle : fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z))) ≤ (1 - α₂) / 4 := le_of_not_ge hge
      rw [hΨsplit_lo z hz hle, hΨsd_lo (π_split z) hπ_carr hle]

  have hInj_Ψsplit : Set.InjOn Ψ_split M_split.carrier := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hπ₁ : π_split z₁ ∈ K_sd.carrier := hImg_πsplit ▸ ⟨z₁, hz₁, rfl⟩
    have hπ₂ : π_split z₂ ∈ K_sd.carrier := hImg_πsplit ▸ ⟨z₂, hz₂, rfl⟩
    have hΨsd_eq : Ψ_push_sd (π_split z₁) = Ψ_push_sd (π_split z₂) := by
      rw [← hEquiv_Ψsplit z₁ hz₁, ← hEquiv_Ψsplit z₂ hz₂, hEq]
    have hπ_eq : π_split z₁ = π_split z₂ := hInj_Ψsd hπ₁ hπ₂ hΨsd_eq
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z₁)))
    · have hge₂ : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z₂))) := by
        rwa [← hπ_eq]
      have hmu₁ : fc1sMu K_sd X₀_sd (π_split z₁) = 0 := hMuZero_of_shell _ hπ₁ hge
      have hmu₂ : fc1sMu K_sd X₀_sd (π_split z₂) = 0 := hMuZero_of_shell _ hπ₂ hge₂
      exact hInj_πsplit_Zlow ⟨hz₁, by linarith⟩ ⟨hz₂, by linarith⟩ hπ_eq
    · have hle₁ : fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z₁))) ≤ (1 - α₂) / 4 := le_of_not_ge hge
      have hle₂ : fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z₂))) ≤ (1 - α₂) / 4 := by
        rwa [← hπ_eq]
      rw [← hΨsplit_lo z₁ hz₁ hle₁, ← hΨsplit_lo z₂ hz₂ hle₂, hEq]

  
  let E_plus : R3 → (Fin M_split.n → ℝ) := fun x => Ψ_split (E_Δ x)
  let E_safe_K : R3 → (Fin K.n → ℝ) := fun x => π_sd (π_split (E_plus x))

  have hMaps_EΔ : Set.MapsTo E_Δ (closedCube3 1) M_split.carrier :=
    fun x hx => hSub_EΔ ⟨x, hx, rfl⟩

  have hCont_Eplus : ContinuousOn E_plus (closedCube3 1) :=
    hCont_Ψsplit.comp hCont_EΔ hMaps_EΔ

  have hInj_Eplus : Set.InjOn E_plus (closedCube3 1) :=
    hInj_Ψsplit.comp hInj_EΔ hMaps_EΔ

  have hSub_Eplus : E_plus '' closedCube3 1 ⊆ M_split.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    exact hMaps_Ψsplit (hMaps_EΔ hx)

  have hπ_Eplus_eq : ∀ x ∈ closedCube3 1,
      π_split (E_plus x) = Ψ_push_sd (π_split (E_Δ x)) :=
    fun x hx => hEquiv_Ψsplit (E_Δ x) (hMaps_EΔ hx)

  have hEplus_branches : ∀ x ∈ closedCube3 1,
      let y := ι_K (π_sd (π_split (E_Δ x)))
      (fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 → E_plus x = E_Δ x) ∧
      ((1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
        E_plus x ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) ∧
        ι_K (E_safe_K x) =
          zhStdTetEmbed W₁₁.n t₀ (fc1scPrefixShellPush α_mid α₂ (fc1scTetReadout t₀ y)) ∧
        (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (E_safe_K x))) := by
    intro x hx
    have hz_mem : E_Δ x ∈ M_split.carrier := hMaps_EΔ hx
    have hπ_carr : π_split (E_Δ x) ∈ K_sd.carrier := (hNoBdry_EΔ x hx).1
    refine ⟨fun hle => hΨsplit_lo (E_Δ x) hz_mem hle, fun hge => ?_⟩
    obtain ⟨hEmb_eq, hmc_ge, _, hmu_Ψ0⟩ := hΨsd_hi (π_split (E_Δ x)) hπ_carr hge
    have hEplus_Zlow : E_plus x ∈ Z_low := by
      dsimp only [E_plus]
      rw [hΨsplit_hi_apply (E_Δ x) hge]
      exact hMaps_πlow_inv ⟨hMaps_Ψsd hπ_carr, by linarith⟩
    have hEsafe_eq : E_safe_K x = π_sd (Ψ_push_sd (π_split (E_Δ x))) := by
      dsimp only [E_safe_K]
      rw [hπ_Eplus_eq x hx]
    refine ⟨hZlow_sub hEplus_Zlow, ?_, ?_⟩
    · rw [hEsafe_eq]; exact hEmb_eq
    · rw [hEsafe_eq]; exact hmc_ge

  have hSub_Esafe : E_safe_K '' closedCube3 1 ⊆ K.carrier \ K.bdryCarrier := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hπ_carr, hπ_nb⟩ := hNoBdry_EΔ x hx
    dsimp only [E_safe_K]
    rw [hπ_Eplus_eq x hx]
    exact (hΨsd_nonBdry _ hπ_carr hπ_nb).2.1

  have hDisj_Esafe_mid : Disjoint (ι_K '' (E_safe_K '' closedCube3 1))
      (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hπ_carr, hπ_nb⟩ := hNoBdry_EΔ x hx
    dsimp only [E_safe_K]
    rw [hπ_Eplus_eq x hx]
    exact (hΨsd_nonBdry _ hπ_carr hπ_nb).2.2

  
  have hRim_fix_Eplus : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 → E_plus x = E_Δ x := by
    intro x hx hmax
    have hSCstar : π_sd (π_split (E_Δ x)) ∈ S_Cstar := hRim_SCstar_EΔ x hx hmax
    have hSall : π_sd (π_split (E_Δ x)) ∈ S_all := by
      rcases hSCstar with ⟨f, hf, hwf⟩
      exact ⟨f, List.mem_of_mem_filter hf, hwf⟩
    have hπ_carr : π_split (E_Δ x) ∈ K_sd.carrier := (hNoBdry_EΔ x hx).1
    have hSsd : π_split (E_Δ x) ∈ S_sd_all := (hMu_Ksd _ hπ_carr).2.2.mpr hSall
    have hmu1 : fc1sMu K_sd X₀_sd (π_split (E_Δ x)) = 1 :=
      (hMu_Ksd _ hπ_carr).2.1.mpr hSsd
    have hmc_lt : fc1scTetMinCoord t₀ (ι_K (π_sd (π_split (E_Δ x)))) < (1 - α₂) / 4 := by
      by_contra hge
      have hmu0 := hMuZero_of_shell _ hπ_carr (not_lt.mp hge)
      linarith
    exact (hEplus_branches x hx).1 (le_of_lt hmc_lt)

  have hRim_Eplus : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      E_plus x ∈ S_C_side ∧ (∑ u ∈ V_bdry_split, E_plus x u) < 1 / 4 := by
    intro x hx hmax
    rw [hRim_fix_Eplus x hx hmax]
    exact hRim_SC_EΔ x hx hmax

  have hRim_Esafe : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      E_safe_K x ∈ S_Cstar := by
    intro x hx hmax
    dsimp only [E_safe_K]
    rw [hRim_fix_Eplus x hx hmax]
    exact hRim_SCstar_EΔ x hx hmax

  have hEss_Esafe : ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe_K (zhSqRim s)) := by
    rintro ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, hEndsH⟩
    refine hEss_SCstar_EΔ ⟨H, p₀, hp₀, hContH, hMapsH, hPerH, fun t ht => ?_⟩
    obtain ⟨h0, h1⟩ := hEndsH t ht
    obtain ⟨hc, hm⟩ := hSqRim t ht
    refine ⟨?_, h1⟩
    rw [h0]
    dsimp only [E_safe_K]
    rw [hRim_fix_Eplus (zhSqRim t) hc hm]

  have hInt_not_Ssd_Eplus : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) ≠ 1 →
      π_split (E_plus x) ∉ K_sd.bdryCarrier ∧ π_split (E_plus x) ∉ S_sd_all := by
    intro x hx hne
    obtain ⟨hπ_carr, hπ_nb⟩ := hNoBdry_EΔ x hx
    have hnot_Ssd_Δ : π_split (E_Δ x) ∉ S_sd_all := hInt_not_Ssd x hx hne
    rw [hπ_Eplus_eq x hx]
    refine ⟨(hΨsd_nonBdry _ hπ_carr hπ_nb).1, ?_⟩
    by_cases hge : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split (E_Δ x))))
    · intro hmem
      have hmu0 := (hΨsd_hi _ hπ_carr hge).2.2.2
      have hmu1 := (hMu_Ksd _ (hMaps_Ψsd hπ_carr)).2.1.mpr hmem
      linarith
    · rw [hΨsd_lo _ hπ_carr (le_of_not_ge hge)]
      exact hnot_Ssd_Δ

  have hBdry_Eplus : ∀ x ∈ closedCube3 1,
      E_plus x ∈ M_split.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    constructor
    · intro hbdry
      by_contra hne
      obtain ⟨hnb, hnS⟩ := hInt_not_Ssd_Eplus x hx hne
      have h_or := (hBdry_iff_split (E_plus x) (hSub_Eplus ⟨x, hx, rfl⟩)).mp hbdry
      exact h_or.elim hnb hnS
    · intro hmax
      rw [hRim_fix_Eplus x hx hmax]
      exact (hBdry_EΔ x hx).mpr hmax

  have hSall_Esafe : ∀ x ∈ closedCube3 1,
      E_safe_K x ∈ S_all ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    constructor
    · intro hSall
      by_contra hne
      obtain ⟨_, hnS⟩ := hInt_not_Ssd_Eplus x hx hne
      have hπ_carr : π_split (E_plus x) ∈ K_sd.carrier :=
        hImg_πsplit ▸ ⟨E_plus x, hSub_Eplus ⟨x, hx, rfl⟩, rfl⟩
      exact hnS ((hMu_Ksd _ hπ_carr).2.2.mpr hSall)
    · intro hmax
      rcases hRim_Esafe x hx hmax with ⟨f, hf, hwf⟩
      exact ⟨f, List.mem_of_mem_filter hf, hwf⟩

  have hInj_Esafe : Set.InjOn E_safe_K (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hz₁ : E_plus x₁ ∈ M_split.carrier := hSub_Eplus ⟨x₁, hx₁, rfl⟩
    have hz₂ : E_plus x₂ ∈ M_split.carrier := hSub_Eplus ⟨x₂, hx₂, rfl⟩
    have hπ₁ : π_split (E_plus x₁) ∈ K_sd.carrier := hImg_πsplit ▸ ⟨E_plus x₁, hz₁, rfl⟩
    have hπ₂ : π_split (E_plus x₂) ∈ K_sd.carrier := hImg_πsplit ▸ ⟨E_plus x₂, hz₂, rfl⟩
    have hπ_eq : π_split (E_plus x₁) = π_split (E_plus x₂) := hInj_πsd hπ₁ hπ₂ hEq
    by_cases hS₁ : E_safe_K x₁ ∈ S_all
    · have hS₂ : E_safe_K x₂ ∈ S_all := hEq ▸ hS₁
      have hm₁ : max (|x₁ 0|) (|x₁ 1|) = 1 := (hSall_Esafe x₁ hx₁).mp hS₁
      have hm₂ : max (|x₂ 0|) (|x₂ 1|) = 1 := (hSall_Esafe x₂ hx₂).mp hS₂
      have hEplus_eq : E_plus x₁ = E_plus x₂ :=
        hInj_πsplit_SCside (hRim_Eplus x₁ hx₁ hm₁).1 (hRim_Eplus x₂ hx₂ hm₂).1 hπ_eq
      exact hInj_Eplus hx₁ hx₂ hEplus_eq
    · have hS₂ : E_safe_K x₂ ∉ S_all := fun h => hS₁ (hEq.symm ▸ h)
      have hm₁ : max (|x₁ 0|) (|x₁ 1|) ≠ 1 := fun hm => hS₁ ((hSall_Esafe x₁ hx₁).mpr hm)
      have hm₂ : max (|x₂ 0|) (|x₂ 1|) ≠ 1 := fun hm => hS₂ ((hSall_Esafe x₂ hx₂).mpr hm)
      have hnS₁ : π_split (E_plus x₁) ∉ S_sd_all := (hInt_not_Ssd_Eplus x₁ hx₁ hm₁).2
      have hnS₂ : π_split (E_plus x₂) ∉ S_sd_all := (hInt_not_Ssd_Eplus x₂ hx₂ hm₂).2
      have hint₁ : E_plus x₁ ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) := by
        refine ⟨hz₁, ?_⟩
        rintro (hneg | hpos)
        · exact hnS₁ (hSub_Sneg (E_plus x₁) hneg)
        · exact hnS₁ (hSub_Spos (E_plus x₁) hpos)
      have hint₂ : E_plus x₂ ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) := by
        refine ⟨hz₂, ?_⟩
        rintro (hneg | hpos)
        · exact hnS₂ (hSub_Sneg (E_plus x₂) hneg)
        · exact hnS₂ (hSub_Spos (E_plus x₂) hpos)
      exact hInj_Eplus hx₁ hx₂ (hInj_πsplit_int hint₁ hint₂ hπ_eq)

  
  have hComp_Cube1 : IsCompact (closedCube3 1) := by
    let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    have hImg : e '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) = closedCube3 1 := by
      ext x
      simp only [closedCube3, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_Icc, Set.mem_ofPred_eq, abs_le]
      refine ⟨?_, fun hx => ⟨e.symm x, fun i => by simpa [e] using hx i, e.apply_symm_apply x⟩⟩
      rintro ⟨y, hy, rfl⟩ i
      simpa [e] using hy i
    rw [← hImg]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image e.continuous

  have h0_Cube1 : (0 : R3) ∈ closedCube3 1 := by
    intro i; simp [PiLp.zero_apply]

  let g_opp : R3 → ℝ := fun x => ∑ a ∈ X₀_sd, E_plus x (emb_opp a)
  let g_side : R3 → ℝ := fun x => ∑ a ∈ X₀_sd, E_plus x (emb_side a)

  have hCont_gopp : ContinuousOn g_opp (closedCube3 1) :=
    continuousOn_finsetSum X₀_sd (fun a _ => (continuous_apply (emb_opp a)).comp_continuousOn hCont_Eplus)

  have hMu_opp_side : ∀ x : R3,
      fc1sMu K_sd X₀_sd (π_split (E_plus x)) = g_opp x + g_side x := by
    intro x
    rw [hMu_split (E_plus x)]
    dsimp only [g_opp, g_side, emb_opp, emb_side, emb_neg, emb_pos]
    rcases hEps with rfl | rfl
    · simp [add_comm]
    · simp

  have hDisj_side_opp : Disjoint (X₀_sd.image emb_side) (X₀_sd.image emb_opp) := by
    dsimp only [emb_side, emb_opp]
    rcases hEps with rfl | rfl
    · simpa using hDisj_Xneg_Xpos
    · simpa using hDisj_Xneg_Xpos.symm

  have hgopp_lt_one : ∀ x ∈ closedCube3 1, g_opp x < 1 := by
    intro x hx
    rcases hSub_Eplus ⟨x, hx, rfl⟩ with ⟨t', _ht', hz_t'⟩
    have hπ_carr : π_split (E_plus x) ∈ K_sd.carrier :=
      hImg_πsplit ▸ ⟨E_plus x, hSub_Eplus ⟨x, hx, rfl⟩, rfl⟩
    have hgside_nn : 0 ≤ g_side x := Finset.sum_nonneg (fun a _ => hz_t'.1 (emb_side a))
    have hmu_le : fc1sMu K_sd X₀_sd (π_split (E_plus x)) ≤ 1 := (hMu_Ksd _ hπ_carr).1
    have hgopp_le : g_opp x ≤ 1 := by linarith [hMu_opp_side x]
    refine lt_of_le_of_ne hgopp_le ?_
    intro hg1
    have hmu1 : fc1sMu K_sd X₀_sd (π_split (E_plus x)) = 1 := by
      linarith [hMu_opp_side x]
    have hSsd : π_split (E_plus x) ∈ S_sd_all := (hMu_Ksd _ hπ_carr).2.1.mp hmu1
    have hSall : E_safe_K x ∈ S_all := (hMu_Ksd _ hπ_carr).2.2.mp hSsd
    have hmax : max (|x 0|) (|x 1|) = 1 := (hSall_Esafe x hx).mp hSall
    have hSC : E_plus x ∈ S_C_side := (hRim_Eplus x hx hmax).1
    rcases hSC with ⟨f', hf'_map, hz_f⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'_map
    have hf_sub : f ⊆ X₀_sd := (hSurfTri_props f (List.mem_of_mem_filter hf)).1
    have hg0 : g_opp x = 0 := by
      refine Finset.sum_eq_zero (fun a ha => hz_f.2.2 (emb_opp a) (fun hmem => ?_))
      have h_in_side : emb_opp a ∈ X₀_sd.image emb_side := Finset.image_subset_image hf_sub hmem
      have h_in_opp : emb_opp a ∈ X₀_sd.image emb_opp := Finset.mem_image_of_mem emb_opp ha
      exact Finset.disjoint_left.mp hDisj_side_opp h_in_side h_in_opp
    linarith

  obtain ⟨x_max, hx_max, hMax⟩ := hComp_Cube1.exists_isMaxOn ⟨0, h0_Cube1⟩ hCont_gopp
  let M_opp : ℝ := g_opp x_max
  have hMopp_lt : M_opp < 1 := hgopp_lt_one x_max hx_max
  have hMopp_ge : ∀ x ∈ closedCube3 1, g_opp x ≤ M_opp := isMaxOn_iff.mp hMax

  let η_col : ℝ := min (1 / 8) ((1 - M_opp) / 4)
  have hη_pos : 0 < η_col := lt_min (by norm_num) (by linarith)
  have hη_lt : η_col < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_col : η_col ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hη_pos, hη_lt⟩
  have hη_le_M : η_col ≤ (1 - M_opp) / 4 := min_le_right _ _

  have hOpp_Eplus : ∀ x ∈ closedCube3 1, (∑ a ∈ X₀_sd, E_plus x (emb_opp a)) ≤ 1 - 4 * η_col := by
    intro x hx
    have hle : g_opp x ≤ M_opp := hMopp_ge x hx
    change g_opp x ≤ 1 - 4 * η_col
    linarith

  have hSide_Eplus : ∀ x ∈ closedCube3 1,
      1 - 2 * η_col ≤ fc1sMu K_sd X₀_sd (π_split (E_plus x)) →
      0 < ∑ a ∈ X₀_sd, E_plus x (emb_side a) := by
    intro x hx hmu_ge
    have h_opp : g_opp x ≤ 1 - 4 * η_col := hOpp_Eplus x hx
    have h_sum := hMu_opp_side x
    change 0 < g_side x
    linarith

  exact ⟨α_mid, α₂, η_col, E_Δ, E_plus,
    hα_mid, hα_mid_α2, hα2_half, hη_col,
    hDisj_X1_mid, hDisj_K_mid, hMinCoord_Ksd,
    hPA_EΔ, hSub_EΔ, hEplus_branches,
    hCont_Eplus, hInj_Eplus, hSub_Eplus,
    hBdry_Eplus, hRim_Eplus, hOpp_Eplus, hSide_Eplus,
    hInj_Esafe, hSub_Esafe, hDisj_Esafe_mid,
    hSall_Esafe, hRim_Esafe, hEss_Esafe⟩


theorem cut2sh_cramer_lifts_and_pushed_cells_core : ∀ (W₁₁ K K_sd : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (α_mid α₂ : ℝ)
      (E_Δ E_plus : R3 → (Fin (K_sd.n + X₀_sd.card) → ℝ)),
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let π_split := fc1s1SplitPi K_sd X₀_sd
      let emb_neg := fc1s1EmbNeg K_sd X₀_sd
      let emb_pos := fc1s1EmbPos K_sd X₀_sd
      let X_neg := X₀_sd.image emb_neg
      let X_pos := X₀_sd.image emb_pos
      let S_neg_all := surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_neg))
      let S_pos_all := surf2Carrier M_split.n ((fc1SurfTris K_sd X₀_sd).map (fun f => f.image emb_pos))
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      α₂ < 1 / 2 →
      FC1SCPushShellGeomSpec α_mid α₂ →
      Set.InjOn ι_K K.carrier →
      ι_K '' K.carrier ⊆ W₁₁.carrier →
      Set.InjOn π_sd K_sd.carrier →
      π_sd '' K_sd.carrier = K.carrier →
      (∀ t_sd ∈ K_sd.tets, (zhTetFinset t_sd ∩ X₀_sd).Nonempty →
        ∀ w_sd ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd),
          fc1scTetMinCoord t₀ (ι_K (π_sd w_sd)) < (1 - α₂) / 4) →
      IsFC1CombMan3 M_split →
      π_split '' M_split.carrier = K_sd.carrier →
      Set.InjOn π_split (M_split.carrier \ (S_neg_all ∪ S_pos_all)) →
      (∀ t' ∈ M_split.tets, ∃ t_sd ∈ K_sd.tets,
        π_split '' zhSimplexCarrier M_split.n (zhTetFinset t') =
          zhSimplexCarrier K_sd.n (zhTetFinset t_sd) ∧
        (zhTetFinset t' ∩ X_neg = ∅ ∨
         zhTetFinset t' ∩ X_neg = (zhTetFinset t_sd ∩ X₀_sd).image emb_neg) ∧
        (zhTetFinset t' ∩ X_pos = ∅ ∨
         zhTetFinset t' ∩ X_pos = (zhTetFinset t_sd ∩ X₀_sd).image emb_pos)) →
      IsZHChartPAOn (closedCube3 1) E_Δ →
      E_Δ '' closedCube3 1 ⊆ M_split.carrier →
      E_plus '' closedCube3 1 ⊆ M_split.carrier →
      (∀ x ∈ closedCube3 1,
        let y := ι_K (π_sd (π_split (E_Δ x)))
        (fc1scTetMinCoord t₀ y ≤ (1 - α₂) / 4 → E_plus x = E_Δ x) ∧
        ((1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
          E_plus x ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) ∧
          ι_K (π_sd (π_split (E_plus x))) =
            zhStdTetEmbed W₁₁.n t₀ (fc1scPrefixShellPush α_mid α₂ (fc1scTetReadout t₀ y)) ∧
          (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split (E_plus x)))))) →
      ∃ cells_core : List PolyCell3,
        IsPolyCellPartition (closedCube3 1) cells_core ∧
        ∀ H ∈ cells_core,
          (∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H)) ∧
          (∃ t'_H ∈ M_split.tets,
            E_plus '' polyCellSet H ⊆ zhSimplexCarrier M_split.n (zhTetFinset t'_H)) :=
by
  intro W₁₁ K K_sd t₀ ι_K π_sd X₀_sd σ_sd α_mid α₂ E_Δ E_plus
    M_split π_split emb_neg emb_pos X_neg X_pos S_neg_all S_pos_all
    hMan_W11 ht0 hα2_lt hGeom
    hInj_ιK hSub_ιK hInj_πsd hImg_πsd hMinCoord_Ksd
    hFC1_Msplit hImg_πsplit hInj_πsplit_int hTet_πsplit
    hPA_EΔ hSub_EΔ hSub_Eplus hBranches

  let Pi_lin : (Fin M_split.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) :=
    ι_K.comp (π_sd.comp π_split)

  let eR3₀ : R3 := BraidClosure.mkR3 1 0 0
  let eR3₁ : R3 := BraidClosure.mkR3 0 1 0
  let eR3₂ : R3 := BraidClosure.mkR3 0 0 1
  have hMkR3_eta : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u; ext i; fin_cases i <;> rfl
  have hR3_decomp : ∀ u : R3, u = u 0 • eR3₀ + u 1 • eR3₁ + u 2 • eR3₂ := by
    intro u; ext i; fin_cases i <;> simp [eR3₀, eR3₁, eR3₂, BraidClosure.mkR3]
  have hInnerR3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]
    ring

  have hSplitMany := hGeom.2.2.2.2.2.2.2.2.1
  have hShellSubdiv := hGeom.2.2.2.2.2.2.2.2.2.1
  have hTetCramer := hGeom.2.2.2.2.2.2.2.2.2.2

  
  have hBallLineMap : ∀ (H : PolyCell3) (q₀ q : R3),
      q₀ ∈ interior (polyCellSet H) →
      ∃ (q_minus : R3) (β : ℝ),
        q_minus ∈ polyCellSet H ∧ 0 < β ∧ β < 1 ∧
        AffineMap.lineMap q_minus q β = q₀ := by
    intro H q₀ q hq₀
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior q₀ hq₀
    have hden_pos : 0 < 2 * (‖q - q₀‖ + 1) := by linarith [norm_nonneg (q - q₀)]
    let δ : ℝ := r / (2 * (‖q - q₀‖ + 1))
    have hδ_pos : 0 < δ := div_pos hr_pos hden_pos
    let q_minus : R3 := q₀ - δ • (q - q₀)
    have hqm_ball : q_minus ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q_minus - q₀ = -(δ • (q - q₀)) := by dsimp [q_minus]; abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith [norm_nonneg (q - q₀)]
    have hqm_mem : q_minus ∈ polyCellSet H := interior_subset (hr_ball hqm_ball)
    let β : ℝ := δ / (1 + δ)
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hβ_pos : 0 < β := div_pos hδ_pos h1δ_pos
    have hβ_lt : β < 1 := (div_lt_one h1δ_pos).mpr (by linarith)
    refine ⟨q_minus, β, hqm_mem, hβ_pos, hβ_lt, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    have h1β : 1 - β = 1 / (1 + δ) := by dsimp [β]; field_simp; ring
    have hmul : (1 - β) * δ = β := by rw [h1β]; dsimp [β]; ring
    ext i
    simp only [q_minus, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(q i - q₀ i)) * hmul

  have hSingletonPart : ∀ H : PolyCell3,
      (interior (polyCellSet H)).Nonempty → IsPolyCellPartition (polyCellSet H) [H] := by
    intro H hInt
    refine ⟨?_, ?_, ?_⟩
    · intro H' hH'
      simp only [List.mem_singleton] at hH'
      rwa [hH']
    · intro i j hij
      exfalso
      have hi1 : i.val < 1 := i.isLt
      have hj1 : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      simp

  have hRefinePart : ∀ (X : Set R3) (cells : List PolyCell3) (P : PolyCell3 → Prop),
      IsPolyCellPartition X cells →
      (∀ H ∈ cells, ∃ sub : List PolyCell3,
        IsPolyCellPartition (polyCellSet H) sub ∧ ∀ H' ∈ sub, P H') →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
        (∀ H' ∈ cells', P H') := by
    intro X cells P
    induction cells generalizing X with
    | nil =>
      intro hPart _
      refine ⟨[], ⟨?_, ?_, hPart.2.2⟩, ?_, ?_⟩
      · intro H' h; cases h
      · intro i; exact Fin.elim0 i
      · intro H' h; cases h
      · intro H' h; cases h
    | cons H₀ rest ih =>
      intro hPart hSub
      obtain ⟨sub₀, hPart₀, hP₀⟩ := hSub H₀ List.mem_cons_self
      have hSubSet₀ : ∀ H' ∈ sub₀, polyCellSet H' ⊆ polyCellSet H₀ := by
        intro H' hH' x hx
        rw [hPart₀.2.2]
        exact ⟨H', hH', hx⟩
      let X_rest : Set R3 := {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H}
      have hPart_rest : IsPolyCellPartition X_rest rest := by
        refine ⟨fun H hH => hPart.1 H (List.mem_cons_of_mem H₀ hH), ?_, rfl⟩
        intro i j hij
        have hij' : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (H₀ :: rest).length) ≠
            ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
          intro hEq
          exact hij (Fin.ext (Nat.succ.inj (Fin.ext_iff.mp hEq)))
        simpa using hPart.2.1 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hij'
      obtain ⟨rest', hPart_rest', hParent_rest', hP_rest'⟩ :=
        ih X_rest hPart_rest (fun H hH => hSub H (List.mem_cons_of_mem H₀ hH))
      refine ⟨sub₀ ++ rest', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h0 | hr
        · exact hPart₀.1 H' h0
        · exact hPart_rest'.1 H' hr
      · intro i j hij
        have hi_bound : i.val < sub₀.length + rest'.length := by
          simpa only [List.length_append] using i.isLt
        have hj_bound : j.val < sub₀.length + rest'.length := by
          simpa only [List.length_append] using j.isLt
        change Disjoint (interior (polyCellSet (sub₀ ++ rest')[i.val]))
          (interior (polyCellSet (sub₀ ++ rest')[j.val]))
        rw [List.getElem_append i.isLt, List.getElem_append j.isLt]
        by_cases hi : i.val < sub₀.length
        · by_cases hj : j.val < sub₀.length
          · rw [dite_eq_left hi, dite_eq_left hj]
            have hij0 : (⟨i.val, hi⟩ : Fin sub₀.length) ≠ ⟨j.val, hj⟩ := by
              intro hEq
              have hval : i.val = j.val := congrArg (Fin.val (n := sub₀.length)) hEq
              exact hij (Fin.ext hval)
            exact hPart₀.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij0
          · rw [dite_eq_left hi, dite_eq_right hj]
            have hj_sub : j.val - sub₀.length < rest'.length := by omega
            have hMem0 : sub₀[i.val] ∈ sub₀ := List.getElem_mem hi
            have hMemR : rest'[j.val - sub₀.length] ∈ rest' := List.getElem_mem hj_sub
            obtain ⟨H_r, hHr_mem, hHr_sub⟩ := hParent_rest' _ hMemR
            obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hHr_mem
            have h0_ne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (H₀ :: rest).length) ≠
                ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ := by
              intro hEq; exact Nat.succ_ne_zero k (Fin.ext_iff.mp hEq).symm
            have hDisj_parent := hPart.2.1 ⟨0, Nat.zero_lt_succ _⟩
              ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ h0_ne
            exact Disjoint.mono (interior_mono (hSubSet₀ _ hMem0))
              (interior_mono hHr_sub) (by simpa using hDisj_parent)
        · by_cases hj : j.val < sub₀.length
          · rw [dite_eq_right hi, dite_eq_left hj]
            have hi_sub : i.val - sub₀.length < rest'.length := by omega
            have hMemR : rest'[i.val - sub₀.length] ∈ rest' := List.getElem_mem hi_sub
            have hMem0 : sub₀[j.val] ∈ sub₀ := List.getElem_mem hj
            obtain ⟨H_r, hHr_mem, hHr_sub⟩ := hParent_rest' _ hMemR
            obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hHr_mem
            have h0_ne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (H₀ :: rest).length) ≠
                ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ := by
              intro hEq; exact Nat.succ_ne_zero k (Fin.ext_iff.mp hEq).symm
            have hDisj_parent := hPart.2.1 ⟨0, Nat.zero_lt_succ _⟩
              ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ h0_ne
            exact (Disjoint.mono (interior_mono (hSubSet₀ _ hMem0))
              (interior_mono hHr_sub) (by simpa using hDisj_parent)).symm
          · rw [dite_eq_right hi, dite_eq_right hj]
            have hi_sub : i.val - sub₀.length < rest'.length := by omega
            have hj_sub : j.val - sub₀.length < rest'.length := by omega
            have hijR : (⟨i.val - sub₀.length, hi_sub⟩ : Fin rest'.length) ≠
                ⟨j.val - sub₀.length, hj_sub⟩ := by
              intro hEq
              have hval : i.val - sub₀.length = j.val - sub₀.length := Fin.ext_iff.mp hEq
              exact hij (Fin.ext (by omega))
            exact hPart_rest'.2.1 ⟨i.val - sub₀.length, hi_sub⟩ ⟨j.val - sub₀.length, hj_sub⟩ hijR
      · rw [hPart.2.2]
        ext x
        change (∃ H ∈ H₀ :: rest, x ∈ polyCellSet H) ↔ (∃ H ∈ sub₀ ++ rest', x ∈ polyCellSet H)
        simp only [List.mem_cons, List.mem_append]
        constructor
        · rintro ⟨H, rfl | hH_rest, hx⟩
          · rw [hPart₀.2.2] at hx
            rcases hx with ⟨H', hH', hx'⟩
            exact ⟨H', Or.inl hH', hx'⟩
          · have hx_rest : x ∈ X_rest := ⟨H, hH_rest, hx⟩
            rw [hPart_rest'.2.2] at hx_rest
            rcases hx_rest with ⟨H', hH', hx'⟩
            exact ⟨H', Or.inr hH', hx'⟩
        · rintro ⟨H', hH'0 | hH'r, hx'⟩
          · exact ⟨H₀, Or.inl rfl, hSubSet₀ H' hH'0 hx'⟩
          · obtain ⟨H_r, hHr_mem, hHr_sub⟩ := hParent_rest' H' hH'r
            exact ⟨H_r, Or.inr hHr_mem, hHr_sub hx'⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h0 | hr
        · exact ⟨H₀, List.mem_cons_self, hSubSet₀ H' h0⟩
        · obtain ⟨H_r, hHr_mem, hHr_sub⟩ := hParent_rest' H' hr
          exact ⟨H_r, List.mem_cons_of_mem H₀ hHr_mem, hHr_sub⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h0 | hr
        · exact hP₀ H' h0
        · exact hP_rest' H' hr

  
  have hCard3_le : ∀ {n : ℕ} (a b c : Fin n), ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
    intro n a b c
    calc ({a, b, c} : Finset (Fin n)).card
        ≤ ({b, c} : Finset (Fin n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by rw [Finset.card_singleton]

  have hDist4 : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro n t hcard
    have hsub_bad : ∀ {a b c : Fin n}, zhTetFinset t ⊆ {a, b, c} → False := by
      intro a b c hsub
      have hle := Finset.card_le_card hsub
      have h3 := hCard3_le a b c
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hsub_bad (a := t.2.1) (b := t.2.2.1) (c := t.2.2.2) (by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx)
    · intro h; exact hsub_bad (a := t.2.1) (b := t.2.2.1) (c := t.2.2.2) (by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto)
    · intro h; exact hsub_bad (a := t.2.1) (b := t.2.2.1) (c := t.2.2.2) (by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto)
    · intro h; exact hsub_bad (a := t.1) (b := t.2.2.1) (c := t.2.2.2) (by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto)
    · intro h; exact hsub_bad (a := t.1) (b := t.2.2.1) (c := t.2.2.2) (by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto)
    · intro h; exact hsub_bad (a := t.1) (b := t.2.1) (c := t.2.2.2) (by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto)

  have hSingleSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {u : Fin n},
      u ∈ s → (Pi.single u (1 : ℝ) : Fin n → ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = u <;> simp [h]
    · exact Fintype.sum_pi_single' u (1 : ℝ)
    · intro i hi
      have hne : i ≠ u := fun h => hi (h ▸ hu)
      simp [hne]

  have hMidSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {w₁ w₂ : Fin n → ℝ},
      w₁ ∈ zhSimplexCarrier n s → w₂ ∈ zhSimplexCarrier n s →
      (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ zhSimplexCarrier n s := by
    intro n s w₁ w₂ hw₁ hw₂
    refine ⟨?_, ?_, ?_⟩
    · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hw₁.1 i, hw₂.1 i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hw₁.2.1, hw₂.2.1]; ring
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi]
      ring

  have hBaryCombSimp : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (b : Fin 4 → ℝ),
      (∀ j : Fin 4, 0 ≤ b j) → b 0 + b 1 + b 2 + b 3 = 1 →
      zhTetBaryComb n t b ∈ zhSimplexCarrier n (zhTetFinset t) := by
    intro n t b hb0 hbsum
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [zhTetBaryComb]
      have h0 : 0 ≤ (Pi.single t.1 (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = t.1 <;> simp [h]
      have h1 : 0 ≤ (Pi.single t.2.1 (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = t.2.1 <;> simp [h]
      have h2 : 0 ≤ (Pi.single t.2.2.1 (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = t.2.2.1 <;> simp [h]
      have h3 : 0 ≤ (Pi.single t.2.2.2 (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = t.2.2.2 <;> simp [h]
      nlinarith [hb0 0, hb0 1, hb0 2, hb0 3]
    · dsimp [zhTetBaryComb]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
      linarith
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0, h1, h2, h3⟩
      simp [zhTetBaryComb, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1,
        Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]

  have hBaryCombEval : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (b : Fin 4 → ℝ),
      (zhTetFinset t).card = 4 →
      zhTetBaryComb n t b t.1 = b 0 ∧
      zhTetBaryComb n t b t.2.1 = b 1 ∧
      zhTetBaryComb n t b t.2.2.1 = b 2 ∧
      zhTetBaryComb n t b t.2.2.2 = b 3 := by
    intro n t b hcard
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDist4 t hcard
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne h01,
        Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h03]
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h01),
        Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h02),
        Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_of_ne h23]
    · simp [zhTetBaryComb, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h03),
        Pi.single_eq_of_ne (Ne.symm h13), Pi.single_eq_of_ne (Ne.symm h23)]

  have hBaryCombRecon : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (w : Fin n → ℝ),
      (zhTetFinset t).card = 4 →
      w ∈ zhSimplexCarrier n (zhTetFinset t) →
      (w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1) ∧
      zhTetBaryComb n t ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2] = w := by
    intro n t w hcard hw
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDist4 t hcard
    have hsum_tet : ∑ i ∈ zhTetFinset t, w i = 1 := by
      rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have h0_not : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      simp [h01, h02, h03]
    have h1_not : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      simp [h12, h13]
    have h2_not : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin n)) := by
      simp [h23]
    have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      dsimp [zhTetFinset] at hsum_tet
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not,
        Finset.sum_insert h2_not, Finset.sum_singleton] at hsum_tet
      linarith
    refine ⟨hsum4, ?_⟩
    obtain ⟨he0, he1, he2, he3⟩ := hBaryCombEval t ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2] hcard
    ext i
    by_cases hi : i ∈ zhTetFinset t
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
      · exact he3
    · have hout := (hBaryCombSimp t ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2]
        (fun j => by fin_cases j <;> exact hw.1 _) hsum4).2.2 i hi
      rw [hout, hw.2.2 i hi]

  have hCard_t0 : (zhTetFinset t₀).card = 4 := hMan_W11.2.2.1 t₀ ht0

  have hReadoutEmbed : ∀ u : R3, fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    obtain ⟨_, he1, he2, he3⟩ :=
      hBaryCombEval t₀ ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] hCard_t0
    change BraidClosure.mkR3 (zhStdTetEmbed W₁₁.n t₀ u t₀.2.1)
      (zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.1) (zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.2) = u
    dsimp [zhStdTetEmbed]
    rw [he1, he2, he3]
    exact hMkR3_eta u

  have hEmbedReadout : ∀ y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      zhStdTetEmbed W₁₁.n t₀ (fc1scTetReadout t₀ y) = y := by
    intro y hy
    obtain ⟨hsum4, hrec⟩ := hBaryCombRecon t₀ y hCard_t0 hy
    let u := fc1scTetReadout t₀ y
    have hu0 : u 0 = y t₀.2.1 := rfl
    have hu1 : u 1 = y t₀.2.2.1 := rfl
    have hu2 : u 2 = y t₀.2.2.2 := rfl
    have hvec : (![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] : Fin 4 → ℝ) =
        ![y t₀.1, y t₀.2.1, y t₀.2.2.1, y t₀.2.2.2] := by
      ext j
      fin_cases j
      · simp [hu0, hu1, hu2]; linarith
      · simp [hu0]
      · simp [hu1]
      · simp [hu2]
    change zhTetBaryComb W₁₁.n t₀ ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] = y
    rw [hvec]
    exact hrec

  have hBary4Eq : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (a b c d : ℝ),
      zhTetBaryComb n t ![a, b, c, d] =
        a • Pi.single t.1 (1 : ℝ) + b • Pi.single t.2.1 (1 : ℝ) +
        c • Pi.single t.2.2.1 (1 : ℝ) + d • Pi.single t.2.2.2 (1 : ℝ) :=
    fun _ _ _ _ _ => rfl

  have hStdEq : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u =
      (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
      u 0 • Pi.single t₀.2.1 (1 : ℝ) +
      u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
      u 2 • Pi.single t₀.2.2.2 (1 : ℝ) :=
    fun _ => rfl

  have hEmbedAff4 : ∀ (b : Fin 4 → ℝ) (P₀ P₁ P₂ P₃ : R3),
      b 0 + b 1 + b 2 + b 3 = 1 →
      zhStdTetEmbed W₁₁.n t₀ (b 0 • P₀ + b 1 • P₁ + b 2 • P₂ + b 3 • P₃) =
        b 0 • zhStdTetEmbed W₁₁.n t₀ P₀ + b 1 • zhStdTetEmbed W₁₁.n t₀ P₁ +
        b 2 • zhStdTetEmbed W₁₁.n t₀ P₂ + b 3 • zhStdTetEmbed W₁₁.n t₀ P₃ := by
    intro b P₀ P₁ P₂ P₃ hbsum
    rw [hStdEq, hStdEq, hStdEq, hStdEq, hStdEq]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    linear_combination (-(Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) i) * hbsum

  have hPosMinCoord_t0 : ∀ y ∈ W₁₁.carrier,
      0 < fc1scTetMinCoord t₀ y → y ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro y ⟨t_y, ht_y, hy_simp⟩ hpos
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t_y := by
      intro v hv
      have hv_pos : 0 < y v := by
        dsimp [fc1scTetMinCoord] at hpos
        have h01 := lt_min_iff.mp (lt_min_iff.mp hpos).1
        have h23 := lt_min_iff.mp (lt_min_iff.mp hpos).2
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact h01.1
        · exact h01.2
        · exact h23.1
        · exact h23.2
      by_contra hv_not
      have hzero := hy_simp.2.2 v hv_not
      linarith
    have hcard_ty : (zhTetFinset t_y).card = 4 := hMan_W11.2.2.1 t_y ht_y
    have hEq_tet : zhTetFinset t₀ = zhTetFinset t_y :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rwa [hEq_tet]

  
  have hKsd_to_W11 : ∀ w_sd ∈ K_sd.carrier, ι_K (π_sd w_sd) ∈ W₁₁.carrier := by
    intro w_sd hw_sd
    apply hSub_ιK
    refine Set.mem_image_of_mem ι_K ?_
    rw [← hImg_πsd]
    exact Set.mem_image_of_mem π_sd hw_sd

  have hTowerInj : ∀ {z₁ z₂ : Fin M_split.n → ℝ},
      z₁ ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) →
      z₂ ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) →
      Pi_lin z₁ = Pi_lin z₂ → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂ hEq
    have hw₁ : π_split z₁ ∈ K_sd.carrier := by
      rw [← hImg_πsplit]; exact Set.mem_image_of_mem π_split hz₁.1
    have hw₂ : π_split z₂ ∈ K_sd.carrier := by
      rw [← hImg_πsplit]; exact Set.mem_image_of_mem π_split hz₂.1
    have hk₁ : π_sd (π_split z₁) ∈ K.carrier := by
      rw [← hImg_πsd]; exact Set.mem_image_of_mem π_sd hw₁
    have hk₂ : π_sd (π_split z₂) ∈ K.carrier := by
      rw [← hImg_πsd]; exact Set.mem_image_of_mem π_sd hw₂
    have hEq_K : π_sd (π_split z₁) = π_sd (π_split z₂) := hInj_ιK hk₁ hk₂ hEq
    have hEq_sd : π_split z₁ = π_split z₂ := hInj_πsd hw₁ hw₂ hEq_K
    exact hInj_πsplit_int hz₁ hz₂ hEq_sd

  
  have hDisjSurf : ∀ {s : Finset (Fin M_split.n)} {z : Fin M_split.n → ℝ},
      Disjoint s (X_neg ∪ X_pos) →
      z ∈ zhSimplexCarrier M_split.n s →
      z ∉ S_neg_all ∪ S_pos_all := by
    intro s z hDisj hz hInSurf
    have hex_u : ∃ u : Fin M_split.n, z u ≠ 0 := by
      by_contra hAllZero
      have hAllZero' : ∀ u : Fin M_split.n, z u = 0 :=
        fun u => Classical.not_not.mp (fun h => hAllZero ⟨u, h⟩)
      have hsum0 : ∑ u : Fin M_split.n, z u = 0 :=
        Finset.sum_eq_zero (fun u _ => hAllZero' u)
      linarith [hz.2.1]
    obtain ⟨u, hu_nz⟩ := hex_u
    have hu_s : u ∈ s := by
      by_contra hu_not
      exact hu_nz (hz.2.2 u hu_not)
    have hu_X : u ∈ X_neg ∪ X_pos := by
      rcases hInSurf with hNeg | hPos
      · rcases hNeg with ⟨f', hf'_mem, hz_f'⟩
        rcases List.mem_map.mp hf'_mem with ⟨f, hf_tris, rfl⟩
        have hf_sub : f ⊆ X₀_sd :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_tris).1)).1
        have hu_f' : u ∈ f.image emb_neg := by
          by_contra hu_not
          exact hu_nz (hz_f'.2.2 u hu_not)
        exact Finset.mem_union_left _ (Finset.image_subset_image hf_sub hu_f')
      · rcases hPos with ⟨f', hf'_mem, hz_f'⟩
        rcases List.mem_map.mp hf'_mem with ⟨f, hf_tris, rfl⟩
        have hf_sub : f ⊆ X₀_sd :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_tris).1)).1
        have hu_f' : u ∈ f.image emb_pos := by
          by_contra hu_not
          exact hu_nz (hz_f'.2.2 u hu_not)
        exact Finset.mem_union_right _ (Finset.image_subset_image hf_sub hu_f')
    exact Finset.disjoint_left.mp hDisj hu_s hu_X

  
  let Elig (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) : Prop :=
    Disjoint (zhTetFinset t') (X_neg ∪ X_pos) ∧
    ∀ u ∈ zhTetFinset t', Pi_lin (Pi.single u 1) ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀)

  have hLinComb2 : ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      (f : V →ₗ[ℝ] W) (a b : ℝ) (v₁ v₂ : V),
      f (a • v₁ + b • v₂) = a • f v₁ + b • f v₂ := by
    intro V W _ _ _ _ f a b v₁ v₂
    rw [map_add, map_smul, map_smul]

  have hElig_of_pushed : ∀ (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n)
      (z : Fin M_split.n → ℝ),
      t' ∈ M_split.tets →
      z ∈ zhSimplexCarrier M_split.n (zhTetFinset t') →
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (Pi_lin z) →
      Elig t' := by
    intro t' z ht' hz hMin_z
    obtain ⟨t_sd, ht_sd, hImg_t', hInter_neg, hInter_pos⟩ := hTet_πsplit t' ht'
    have hw_z : π_split z ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) := by
      rw [← hImg_t']; exact Set.mem_image_of_mem π_split hz
    have hInter_sd_empty : zhTetFinset t_sd ∩ X₀_sd = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      intro hne
      have hlt := hMinCoord_Ksd t_sd ht_sd hne (π_split z) hw_z
      have hMin_z' : (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (ι_K (π_sd (π_split z))) := hMin_z
      linarith [hMin_z']
    have hDisj_both : Disjoint (zhTetFinset t') (X_neg ∪ X_pos) := by
      refine Finset.disjoint_left.mpr (fun u hu_t hu_union => ?_)
      rcases Finset.mem_union.mp hu_union with hu_neg | hu_pos
      · have hmem : u ∈ zhTetFinset t' ∩ X_neg := Finset.mem_inter.mpr ⟨hu_t, hu_neg⟩
        rcases hInter_neg with hEmpty | hImgEq
        · exact Finset.notMem_empty u (Eq.mp (congrArg (u ∈ ·) hEmpty) hmem)
        · have hImgEmpty : (zhTetFinset t_sd ∩ X₀_sd).image emb_neg = ∅ := by
            rw [hInter_sd_empty, Finset.image_empty]
          exact Finset.notMem_empty u (Eq.mp (congrArg (u ∈ ·) (hImgEq.trans hImgEmpty)) hmem)
      · have hmem : u ∈ zhTetFinset t' ∩ X_pos := Finset.mem_inter.mpr ⟨hu_t, hu_pos⟩
        rcases hInter_pos with hEmpty | hImgEq
        · exact Finset.notMem_empty u (Eq.mp (congrArg (u ∈ ·) hEmpty) hmem)
        · have hImgEmpty : (zhTetFinset t_sd ∩ X₀_sd).image emb_pos = ∅ := by
            rw [hInter_sd_empty, Finset.image_empty]
          exact Finset.notMem_empty u (Eq.mp (congrArg (u ∈ ·) (hImgEq.trans hImgEmpty)) hmem)
    refine ⟨hDisj_both, ?_⟩
    intro u hu
    have he_u : (Pi.single u (1 : ℝ) : Fin M_split.n → ℝ) ∈
        zhSimplexCarrier M_split.n (zhTetFinset t') := hSingleSimp hu
    have hw_u : π_split (Pi.single u (1 : ℝ)) ∈
        zhSimplexCarrier K_sd.n (zhTetFinset t_sd) := by
      rw [← hImg_t']; exact Set.mem_image_of_mem π_split he_u
    let m_sd := (1 / 2 : ℝ) • π_split z + (1 / 2 : ℝ) • π_split (Pi.single u (1 : ℝ))
    have hm_simp : m_sd ∈ zhSimplexCarrier K_sd.n (zhTetFinset t_sd) := hMidSimp hw_z hw_u
    have hy_u_W11 : Pi_lin (Pi.single u 1) ∈ W₁₁.carrier :=
      hKsd_to_W11 _ ⟨t_sd, ht_sd, hw_u⟩
    have hy_m_W11 : ι_K (π_sd m_sd) ∈ W₁₁.carrier :=
      hKsd_to_W11 _ ⟨t_sd, ht_sd, hm_simp⟩
    have hy_m_eq : ι_K (π_sd m_sd) = (1 / 2 : ℝ) • Pi_lin z + (1 / 2 : ℝ) • Pi_lin (Pi.single u 1) :=
      hLinComb2 (ι_K.comp π_sd) (1 / 2) (1 / 2) (π_split z) (π_split (Pi.single u (1 : ℝ)))
    rcases hy_u_W11 with ⟨t_yu, _, hy_u_simp⟩
    have hMin_m_pos : 0 < fc1scTetMinCoord t₀ (ι_K (π_sd m_sd)) := by
      have hthr_pos : 0 < (1 - α₂) / 4 := by linarith
      dsimp [fc1scTetMinCoord] at hMin_z ⊢
      have hz0 : (1 - α₂) / 4 ≤ Pi_lin z t₀.1 :=
        le_trans hMin_z (le_trans (min_le_left _ _) (min_le_left _ _))
      have hz1 : (1 - α₂) / 4 ≤ Pi_lin z t₀.2.1 :=
        le_trans hMin_z (le_trans (min_le_left _ _) (min_le_right _ _))
      have hz2 : (1 - α₂) / 4 ≤ Pi_lin z t₀.2.2.1 :=
        le_trans hMin_z (le_trans (min_le_right _ _) (min_le_left _ _))
      have hz3 : (1 - α₂) / 4 ≤ Pi_lin z t₀.2.2.2 :=
        le_trans hMin_z (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [hy_m_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
      · linarith [hy_u_simp.1 t₀.1]
      · linarith [hy_u_simp.1 t₀.2.1]
      · linarith [hy_u_simp.1 t₀.2.2.1]
      · linarith [hy_u_simp.1 t₀.2.2.2]
    have hy_m_t0 : ι_K (π_sd m_sd) ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) :=
      hPosMinCoord_t0 _ hy_m_W11 hMin_m_pos
    have hy_z_W11 : Pi_lin z ∈ W₁₁.carrier := hKsd_to_W11 _ ⟨t_sd, ht_sd, hw_z⟩
    rcases hy_z_W11 with ⟨t_yz, _, hy_z_simp⟩
    refine ⟨hy_u_simp.1, hy_u_simp.2.1, ?_⟩
    intro i hi
    have hm_zero := hy_m_t0.2.2 i hi
    rw [hy_m_eq] at hm_zero
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm_zero
    linarith [hy_z_simp.1 i, hy_u_simp.1 i]

  let P_read (u : Fin M_split.n) : R3 := fc1scTetReadout t₀ (Pi_lin (Pi.single u 1))
  let T_rawOf (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) : Tet3 :=
    (P_read t'.1, P_read t'.2.1, P_read t'.2.2.1, P_read t'.2.2.2)
  let T_posOf (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) : Tet3 :=
    let T := T_rawOf t'
    if 0 < tetDet T then T else (T.1, T.2.1, T.2.2.2, T.2.2.1)
  let t_posOf (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) :
      Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n :=
    if 0 < tetDet (T_rawOf t') then t' else (t'.1, t'.2.1, t'.2.2.2, t'.2.2.1)

  let L_linOf (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) :
      R3 →ₗ[ℝ] (Fin M_split.n → ℝ) :=
    let T_pos := T_posOf t'
    let tp := t_posOf t'
    { toFun := fun x =>
        (inner ℝ (tetNormal1 T_pos) x / tetDet T_pos) •
          (Pi.single tp.2.1 (1 : ℝ) - Pi.single tp.1 (1 : ℝ)) +
        (inner ℝ (tetNormal2 T_pos) x / tetDet T_pos) •
          (Pi.single tp.2.2.1 (1 : ℝ) - Pi.single tp.1 (1 : ℝ)) +
        (inner ℝ (tetNormal3 T_pos) x / tetDet T_pos) •
          (Pi.single tp.2.2.2 (1 : ℝ) - Pi.single tp.1 (1 : ℝ))
      map_add' := fun x y => by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add] }

  let L_affOf (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) :
      R3 →ᵃ[ℝ] (Fin M_split.n → ℝ) :=
    (L_linOf t').toAffineMap +
      AffineMap.const ℝ R3 (Pi.single (t_posOf t').1 (1 : ℝ) - L_linOf t' (T_posOf t').1)

  have hL_aff_eq : ∀ (t' : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n) (x : R3),
      L_affOf t' x = zhTetBaryComb M_split.n (t_posOf t')
        ![tetBary0 (T_posOf t') x, tetBary1 (T_posOf t') x,
          tetBary2 (T_posOf t') x, tetBary3 (T_posOf t') x] := by
    intro t' x
    rw [hBary4Eq]
    change L_linOf t' x + (Pi.single (t_posOf t').1 (1 : ℝ) - L_linOf t' (T_posOf t').1) = _
    ext i
    dsimp [L_linOf, tetBary0, tetBary1, tetBary2, tetBary3]
    simp only [inner_sub_right, sub_div]
    ring

  have hPi_baryComb : ∀ (q : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n)
      (b : Fin 4 → ℝ),
      (∀ u ∈ zhTetFinset q, Pi_lin (Pi.single u 1) ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀)) →
      b 0 + b 1 + b 2 + b 3 = 1 →
      Pi_lin (zhTetBaryComb M_split.n q b) =
        zhStdTetEmbed W₁₁.n t₀
          (b 0 • P_read q.1 + b 1 • P_read q.2.1 + b 2 • P_read q.2.2.1 + b 3 • P_read q.2.2.2) := by
    intro q b hVerts hbsum
    have h0 : zhStdTetEmbed W₁₁.n t₀ (P_read q.1) = Pi_lin (Pi.single q.1 1) :=
      hEmbedReadout _ (hVerts q.1 (by simp [zhTetFinset]))
    have h1 : zhStdTetEmbed W₁₁.n t₀ (P_read q.2.1) = Pi_lin (Pi.single q.2.1 1) :=
      hEmbedReadout _ (hVerts q.2.1 (by simp [zhTetFinset]))
    have h2 : zhStdTetEmbed W₁₁.n t₀ (P_read q.2.2.1) = Pi_lin (Pi.single q.2.2.1 1) :=
      hEmbedReadout _ (hVerts q.2.2.1 (by simp [zhTetFinset]))
    have h3 : zhStdTetEmbed W₁₁.n t₀ (P_read q.2.2.2) = Pi_lin (Pi.single q.2.2.2 1) :=
      hEmbedReadout _ (hVerts q.2.2.2 (by simp [zhTetFinset]))
    rw [hEmbedAff4 b (P_read q.1) (P_read q.2.1) (P_read q.2.2.1) (P_read q.2.2.2) hbsum,
      h0, h1, h2, h3]
    dsimp [zhTetBaryComb]
    simp only [map_add, map_smul]

  have hEligCramer : ∀ t' ∈ M_split.tets, Elig t' →
      (∀ z ∈ zhSimplexCarrier M_split.n (zhTetFinset t'),
        fc1scTetReadout t₀ (Pi_lin z) ∈ polyCellSet (tetCell (T_posOf t'))) ∧
      (∀ u' ∈ polyCellSet (tetCell (T_posOf t')),
        L_affOf t' u' ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) ∧
        Pi_lin (L_affOf t' u') = zhStdTetEmbed W₁₁.n t₀ u') := by
    intro t' ht' hElig
    have hCard_t' : (zhTetFinset t').card = 4 := hFC1_Msplit.2.2.1 t' ht'
    have hInjBary : Set.InjOn
        (fun b : Fin 4 → ℝ =>
          b 0 • (T_rawOf t').1 + b 1 • (T_rawOf t').2.1 +
          b 2 • (T_rawOf t').2.2.1 + b 3 • (T_rawOf t').2.2.2)
        {b : Fin 4 → ℝ | (∀ j : Fin 4, 0 ≤ b j) ∧ ∑ j : Fin 4, b j = 1} := by
      intro b₁ hb₁ b₂ hb₂ hEqR3
      have hb₁_sum : b₁ 0 + b₁ 1 + b₁ 2 + b₁ 3 = 1 := by
        simpa only [Fin.sum_univ_four] using hb₁.2
      have hb₂_sum : b₂ 0 + b₂ 1 + b₂ 2 + b₂ 3 = 1 := by
        simpa only [Fin.sum_univ_four] using hb₂.2
      have hEqW : Pi_lin (zhTetBaryComb M_split.n t' b₁) =
          Pi_lin (zhTetBaryComb M_split.n t' b₂) := by
        rw [hPi_baryComb t' b₁ hElig.2 hb₁_sum, hPi_baryComb t' b₂ hElig.2 hb₂_sum]
        exact congrArg (zhStdTetEmbed W₁₁.n t₀) hEqR3
      have hz₁_simp := hBaryCombSimp t' b₁ hb₁.1 hb₁_sum
      have hz₂_simp := hBaryCombSimp t' b₂ hb₂.1 hb₂_sum
      have hz₁_int : zhTetBaryComb M_split.n t' b₁ ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) :=
        ⟨⟨t', ht', hz₁_simp⟩, hDisjSurf hElig.1 hz₁_simp⟩
      have hz₂_int : zhTetBaryComb M_split.n t' b₂ ∈ M_split.carrier \ (S_neg_all ∪ S_pos_all) :=
        ⟨⟨t', ht', hz₂_simp⟩, hDisjSurf hElig.1 hz₂_simp⟩
      have hz_eq : zhTetBaryComb M_split.n t' b₁ = zhTetBaryComb M_split.n t' b₂ :=
        hTowerInj hz₁_int hz₂_int hEqW
      obtain ⟨he10, he11, he12, he13⟩ := hBaryCombEval t' b₁ hCard_t'
      obtain ⟨he20, he21, he22, he23⟩ := hBaryCombEval t' b₂ hCard_t'
      ext j
      fin_cases j
      · change b₁ 0 = b₂ 0; rw [← he10, ← he20, hz_eq]
      · change b₁ 1 = b₂ 1; rw [← he11, ← he21, hz_eq]
      · change b₁ 2 = b₂ 2; rw [← he12, ← he22, hz_eq]
      · change b₁ 3 = b₂ 3; rw [← he13, ← he23, hz_eq]
    obtain ⟨_, _, hFwd, hBwd⟩ := hTetCramer (T_rawOf t') hInjBary
    have hTetFinset_pos : zhTetFinset (t_posOf t') = zhTetFinset t' := by
      dsimp [t_posOf]
      split_ifs
      · rfl
      · ext v; simp [zhTetFinset]; tauto
    have hTpos_slots : T_posOf t' =
        (P_read (t_posOf t').1, P_read (t_posOf t').2.1,
         P_read (t_posOf t').2.2.1, P_read (t_posOf t').2.2.2) := by
      dsimp [T_posOf, t_posOf, T_rawOf]
      split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hsum4, hrec⟩ := hBaryCombRecon t' z hCard_t' hz
      let b : Fin 4 → ℝ := ![z t'.1, z t'.2.1, z t'.2.2.1, z t'.2.2.2]
      have hb0 : ∀ j : Fin 4, 0 ≤ b j := fun j => by fin_cases j <;> exact hz.1 _
      have hbsum : ∑ j : Fin 4, b j = 1 := by
        rw [Fin.sum_univ_four]; exact hsum4
      have hPiz : Pi_lin z = zhStdTetEmbed W₁₁.n t₀
          (b 0 • (T_rawOf t').1 + b 1 • (T_rawOf t').2.1 +
           b 2 • (T_rawOf t').2.2.1 + b 3 • (T_rawOf t').2.2.2) := by
        conv_lhs => rw [← hrec]
        exact hPi_baryComb t' b hElig.2 hsum4
      rw [hPiz, hReadoutEmbed]
      exact hFwd b hb0 hbsum
    · intro u' hu'
      obtain ⟨hb0, hb1, hb2, hb3, hbsum, hu'_eq⟩ := hBwd u' hu'
      let b_u : Fin 4 → ℝ :=
        ![tetBary0 (T_posOf t') u', tetBary1 (T_posOf t') u',
          tetBary2 (T_posOf t') u', tetBary3 (T_posOf t') u']
      have hb_u_nonneg : ∀ j : Fin 4, 0 ≤ b_u j := by
        intro j; fin_cases j <;> assumption
      have hL_simp : L_affOf t' u' ∈ zhSimplexCarrier M_split.n (zhTetFinset t') := by
        rw [hL_aff_eq, ← hTetFinset_pos]
        exact hBaryCombSimp (t_posOf t') b_u hb_u_nonneg hbsum
      refine ⟨⟨⟨t', ht', hL_simp⟩, hDisjSurf hElig.1 hL_simp⟩, ?_⟩
      have hVerts_pos : ∀ u ∈ zhTetFinset (t_posOf t'),
          Pi_lin (Pi.single u 1) ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
        rw [hTetFinset_pos]; exact hElig.2
      rw [hL_aff_eq, hPi_baryComb (t_posOf t') b_u hVerts_pos hbsum]
      congr 1
      have hu'_slots : b_u 0 • P_read (t_posOf t').1 + b_u 1 • P_read (t_posOf t').2.1 +
          b_u 2 • P_read (t_posOf t').2.2.1 + b_u 3 • P_read (t_posOf t').2.2.2 = u' := by
        have h1 : P_read (t_posOf t').1 = (T_posOf t').1 := congrArg Prod.fst hTpos_slots.symm
        have h2 : P_read (t_posOf t').2.1 = (T_posOf t').2.1 :=
          congrArg (fun p => p.2.1) hTpos_slots.symm
        have h3 : P_read (t_posOf t').2.2.1 = (T_posOf t').2.2.1 :=
          congrArg (fun p => p.2.2.1) hTpos_slots.symm
        have h4 : P_read (t_posOf t').2.2.2 = (T_posOf t').2.2.2 :=
          congrArg (fun p => p.2.2.2) hTpos_slots.symm
        dsimp [b_u]
        rw [h1, h2, h3, h4]
        exact hu'_eq.symm
      exact hu'_slots

  let targets : List (PolyCell3 × (R3 →ᵃ[ℝ] (Fin M_split.n → ℝ))) :=
    M_split.tets.filterMap (fun t' =>
      @dite _ (Elig t') (Classical.propDecidable _)
        (fun _ => some (tetCell (T_posOf t'), L_affOf t'))
        (fun _ => none))

  have hTargetsPushed : ∀ x ∈ closedCube3 1,
      let y := Pi_lin (E_Δ x)
      let u' := fc1scPrefixShellPush α_mid α₂ (fc1scTetReadout t₀ y)
      (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ y →
      (∃ CL ∈ targets, u' ∈ polyCellSet CL.1) ∧
      (∀ CL ∈ targets, u' ∈ polyCellSet CL.1 → E_plus x = CL.2 u') := by
    intro x hx y u' hMin_y
    obtain ⟨hEplus_int, hPi_Eplus, hMin_Eplus⟩ := (hBranches x hx).2 hMin_y
    rcases hEplus_int.1 with ⟨t'₀, ht'₀, hz₀_simp⟩
    have hElig₀ : Elig t'₀ := hElig_of_pushed t'₀ (E_plus x) ht'₀ hz₀_simp hMin_Eplus
    have hInCell₀ : fc1scTetReadout t₀ (Pi_lin (E_plus x)) ∈
        polyCellSet (tetCell (T_posOf t'₀)) :=
      (hEligCramer t'₀ ht'₀ hElig₀).1 (E_plus x) hz₀_simp
    have hRead_u' : fc1scTetReadout t₀ (ι_K (π_sd (π_split (E_plus x)))) = u' := by
      rw [hPi_Eplus, hReadoutEmbed]
      rfl
    have hInCell_u' : u' ∈ polyCellSet (tetCell (T_posOf t'₀)) :=
      Eq.mp (congrArg (· ∈ polyCellSet (tetCell (T_posOf t'₀))) hRead_u') hInCell₀
    refine ⟨⟨(tetCell (T_posOf t'₀), L_affOf t'₀),
      List.mem_filterMap.mpr ⟨t'₀, ht'₀, dite_eq_left hElig₀⟩, hInCell_u'⟩, ?_⟩
    intro CL hCL hu'_CL
    rcases List.mem_filterMap.mp hCL with ⟨t', ht', hOpt⟩
    by_cases hElig : Elig t'
    · rw [dite_eq_left hElig] at hOpt
      injection hOpt with hCL_eq
      rw [← hCL_eq] at hu'_CL ⊢
      obtain ⟨hL_int, hPi_L⟩ := (hEligCramer t' ht' hElig).2 u' hu'_CL
      exact hTowerInj hEplus_int hL_int (hPi_Eplus.trans hPi_L.symm)
    · rw [dite_eq_right hElig] at hOpt
      cases hOpt

  
  obtain ⟨_, cells_Δ, hPart_Δ, hAff_Δ⟩ := hPA_EΔ
  have hSub_cellsΔ : ∀ H₀ ∈ cells_Δ, polyCellSet H₀ ⊆ closedCube3 1 := by
    intro H₀ hH₀ x hx
    rw [hPart_Δ.2.2]
    exact ⟨H₀, hH₀, hx⟩

  have hStageSubdiv : ∀ H₀ ∈ cells_Δ,
      ∃ sub : List PolyCell3,
        IsPolyCellPartition (polyCellSet H₀) sub ∧
        ∀ H ∈ sub, ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H) := by
    intro H₀ hH₀
    obtain ⟨A₀, hEq_A₀⟩ := hAff_Δ H₀ hH₀
    let Y₀ : R3 →ᵃ[ℝ] (Fin W₁₁.n → ℝ) := Pi_lin.toAffineMap.comp A₀
    have hY₀_eq : ∀ q ∈ polyCellSet H₀, Y₀ q = Pi_lin (E_Δ q) := by
      intro q hq
      change Pi_lin (A₀ q) = Pi_lin (E_Δ q)
      rw [hEq_A₀ hq]
    let planeOfV (v : Fin W₁₁.n) : R3 × ℝ :=
      (BraidClosure.mkR3 (Y₀.linear eR3₀ v) (Y₀.linear eR3₁ v) (Y₀.linear eR3₂ v),
       (1 - α₂) / 4 - Y₀ 0 v)
    have hPlaneEval : ∀ (v : Fin W₁₁.n) (q : R3),
        inner ℝ (planeOfV v).1 q = Y₀ q v - Y₀ 0 v := by
      intro v q
      have hYvadd : Y₀ q = Y₀.linear q + Y₀ 0 := by simpa using Y₀.map_vadd 0 q
      have hYlin : Y₀.linear q v =
          q 0 * Y₀.linear eR3₀ v + q 1 * Y₀.linear eR3₁ v + q 2 * Y₀.linear eR3₂ v := by
        conv_lhs => rw [hR3_decomp q]
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hInnerR3]
      dsimp [planeOfV, BraidClosure.mkR3]
      have hqv : Y₀ q v = Y₀.linear q v + Y₀ 0 v := congrFun hYvadd v
      linarith
    let verts4 : List (Fin W₁₁.n) := [t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]
    let stageAPlanes : List (R3 × ℝ) := verts4.map planeOfV
    have hSing_H₀ : IsPolyCellPartition (polyCellSet H₀) [H₀] :=
      hSingletonPart H₀ (hPart_Δ.1 H₀ hH₀)
    obtain ⟨hPart_A, hParent_A, hDich_A⟩ :=
      hSplitMany (polyCellSet H₀) [H₀] stageAPlanes hSing_H₀
    let cells_A := ocSplitPolyCellsMany stageAPlanes [H₀]
    refine hRefinePart (polyCellSet H₀) cells_A
      (fun H => ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H))
      hPart_A ?_ |>.imp (fun sub h => ⟨h.1, h.2.2⟩)
    intro H₂ hH₂
    have hH₂_sub_H₀ : polyCellSet H₂ ⊆ polyCellSet H₀ := by
      obtain ⟨H_p, hHp, hSub⟩ := hParent_A H₂ hH₂
      simp only [List.mem_singleton] at hHp
      rwa [hHp] at hSub
    by_cases hOut : ∃ v ∈ verts4, ∀ q ∈ polyCellSet H₂, Y₀ q v ≤ (1 - α₂) / 4
    · refine ⟨[H₂], hSingletonPart H₂ (hPart_A.1 H₂ hH₂), ?_⟩
      intro H' hH'
      simp only [List.mem_singleton] at hH'
      subst hH'
      obtain ⟨v, hv_mem, hv_le⟩ := hOut
      refine ⟨A₀, fun q hq => ?_⟩
      have hq_H₀ := hH₂_sub_H₀ hq
      have hq_cube := hSub_cellsΔ H₀ hH₀ hq_H₀
      have hMin_le : fc1scTetMinCoord t₀ (Pi_lin (E_Δ q)) ≤ (1 - α₂) / 4 := by
        rw [← hY₀_eq q hq_H₀]
        have hqv := hv_le q hq
        dsimp [fc1scTetMinCoord]
        simp only [verts4, List.mem_cons, List.not_mem_nil, or_false] at hv_mem
        rcases hv_mem with rfl | rfl | rfl | rfl
        · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hqv
        · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) hqv
        · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) hqv
        · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hqv
      rw [(hBranches q hq_cube).1 hMin_le]
      exact hEq_A₀ hq_H₀
    · have hAllGe : ∀ v ∈ verts4, ∀ q ∈ polyCellSet H₂, (1 - α₂) / 4 ≤ Y₀ q v := by
        intro v hv q hq
        have hp_mem : planeOfV v ∈ stageAPlanes := List.mem_map.mpr ⟨v, hv, rfl⟩
        rcases hDich_A H₂ hH₂ (planeOfV v) hp_mem with hLe | hGe
        · exfalso
          apply hOut
          refine ⟨v, hv, fun q' hq' => ?_⟩
          have h1 := hLe q' hq'
          rw [hPlaneEval v q'] at h1
          dsimp [planeOfV] at h1
          linarith
        · have h2 := hGe q hq
          rw [hPlaneEval v q] at h2
          dsimp [planeOfV] at h2
          linarith
      have hPushed_H₂ : ∀ q ∈ polyCellSet H₂,
          (1 - α₂) / 4 ≤ fc1scTetMinCoord t₀ (Pi_lin (E_Δ q)) := by
        intro q hq
        rw [← hY₀_eq q (hH₂_sub_H₀ hq)]
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
        · exact hAllGe t₀.1 (by simp [verts4]) q hq
        · exact hAllGe t₀.2.1 (by simp [verts4]) q hq
        · exact hAllGe t₀.2.2.1 (by simp [verts4]) q hq
        · exact hAllGe t₀.2.2.2 (by simp [verts4]) q hq
      let F_read : R3 → R3 := fun q => fc1scTetReadout t₀ (Y₀ q)
      let U_read : R3 →ᵃ[ℝ] R3 := (fc1scTetReadout t₀).toAffineMap.comp Y₀
      have hSing_H₂ : IsPolyCellPartition (polyCellSet H₂) [H₂] :=
        hSingletonPart H₂ (hPart_A.1 H₂ hH₂)
      obtain ⟨cells_sh, hPart_sh, hParent_sh, hAff_sh⟩ :=
        hShellSubdiv (polyCellSet H₂) [H₂] F_read hSing_H₂ (fun H' hH' => by
          simp only [List.mem_singleton] at hH'
          subst hH'
          exact ⟨U_read, fun _ _ => rfl⟩)
      refine hRefinePart (polyCellSet H₂) cells_sh
        (fun H => ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H))
        hPart_sh ?_ |>.imp (fun sub h => ⟨h.1, h.2.2⟩)
      intro H₃ hH₃
      have hH₃_sub_H₂ : polyCellSet H₃ ⊆ polyCellSet H₂ := by
        obtain ⟨H_p, hHp, hSub⟩ := hParent_sh H₃ hH₃
        simp only [List.mem_singleton] at hHp
        rwa [hHp] at hSub
      obtain ⟨V, hEq_V⟩ := hAff_sh H₃ hH₃
      let pbPlaneOf (p : R3 × ℝ) : R3 × ℝ :=
        (BraidClosure.mkR3 (inner ℝ p.1 (V.linear eR3₀))
              (inner ℝ p.1 (V.linear eR3₁))
              (inner ℝ p.1 (V.linear eR3₂)),
         p.2 - inner ℝ p.1 (V 0))
      have hPbEval : ∀ (p : R3 × ℝ) (q : R3),
          inner ℝ (pbPlaneOf p).1 q = inner ℝ p.1 (V q) - inner ℝ p.1 (V 0) := by
        intro p q
        have hVvadd : V q = V.linear q + V 0 := by simpa using V.map_vadd 0 q
        have hVlin : inner ℝ p.1 (V.linear q) =
            q 0 * inner ℝ p.1 (V.linear eR3₀) +
            q 1 * inner ℝ p.1 (V.linear eR3₁) +
            q 2 * inner ℝ p.1 (V.linear eR3₂) := by
          conv_lhs => rw [hR3_decomp q]
          simp only [map_add, map_smul, inner_add_right, inner_smul_right]
        rw [hInnerR3]
        dsimp [pbPlaneOf, BraidClosure.mkR3]
        rw [hVvadd, inner_add_right, hVlin]
        ring
      let stageBPlanes : List (R3 × ℝ) := (targets.flatMap Prod.fst).map pbPlaneOf
      have hSing_H₃ : IsPolyCellPartition (polyCellSet H₃) [H₃] :=
        hSingletonPart H₃ (hPart_sh.1 H₃ hH₃)
      obtain ⟨hPart_B, hParent_B, hDich_B⟩ :=
        hSplitMany (polyCellSet H₃) [H₃] stageBPlanes hSing_H₃
      let cells_B := ocSplitPolyCellsMany stageBPlanes [H₃]
      refine ⟨cells_B, hPart_B, ?_⟩
      intro H₄ hH₄
      have hH₄_sub_H₃ : polyCellSet H₄ ⊆ polyCellSet H₃ := by
        obtain ⟨H_p, hHp, hSub⟩ := hParent_B H₄ hH₄
        simp only [List.mem_singleton] at hHp
        rwa [hHp] at hSub
      obtain ⟨q₀, hq₀_int⟩ := hPart_B.1 H₄ hH₄
      have hq₀_H₄ : q₀ ∈ polyCellSet H₄ := interior_subset hq₀_int
      have hq₀_H₃ : q₀ ∈ polyCellSet H₃ := hH₄_sub_H₃ hq₀_H₄
      have hq₀_H₂ : q₀ ∈ polyCellSet H₂ := hH₃_sub_H₂ hq₀_H₃
      have hq₀_H₀ : q₀ ∈ polyCellSet H₀ := hH₂_sub_H₀ hq₀_H₂
      have hq₀_cube : q₀ ∈ closedCube3 1 := hSub_cellsΔ H₀ hH₀ hq₀_H₀
      have hVq_eq : ∀ q ∈ polyCellSet H₃,
          V q = fc1scPrefixShellPush α_mid α₂ (fc1scTetReadout t₀ (Pi_lin (E_Δ q))) := by
        intro q hq
        have h1 := (hEq_V hq).symm
        dsimp [F_read] at h1
        rw [h1, hY₀_eq q (hH₂_sub_H₀ (hH₃_sub_H₂ hq))]
      obtain ⟨⟨CL_star, hCL_star, hVq₀_in⟩, _⟩ :=
        hTargetsPushed q₀ hq₀_cube (hPushed_H₂ q₀ hq₀_H₂)
      rw [← hVq_eq q₀ hq₀_H₃] at hVq₀_in
      have hVq_all_in : ∀ q ∈ polyCellSet H₄, V q ∈ polyCellSet CL_star.1 := by
        intro q hq p hp
        have hp_flat : p ∈ targets.flatMap Prod.fst :=
          List.mem_flatMap.mpr ⟨CL_star, hCL_star, hp⟩
        have hpb_mem : pbPlaneOf p ∈ stageBPlanes :=
          List.mem_map.mpr ⟨p, hp_flat, rfl⟩
        rcases hDich_B H₄ hH₄ (pbPlaneOf p) hpb_mem with hLe | hGe
        · have h1 := hLe q hq
          rw [hPbEval p q] at h1
          dsimp [pbPlaneOf] at h1
          linarith
        · obtain ⟨q_minus, β, hqm_H₄, hβ_pos, hβ_lt, hLine⟩ :=
            hBallLineMap H₄ q₀ q hq₀_int
          have hqm_ge : p.2 ≤ inner ℝ p.1 (V q_minus) := by
            have h1 := hGe q_minus hqm_H₄
            rw [hPbEval p q_minus] at h1
            dsimp [pbPlaneOf] at h1
            linarith
          have hq_ge : p.2 ≤ inner ℝ p.1 (V q) := by
            have h1 := hGe q hq
            rw [hPbEval p q] at h1
            dsimp [pbPlaneOf] at h1
            linarith
          have hq₀_le : inner ℝ p.1 (V q₀) ≤ p.2 := hVq₀_in p hp
          have hVline : V q₀ = (1 - β) • V q_minus + β • V q := by
            rw [← hLine, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
          have hInnerLine : inner ℝ p.1 (V q₀) =
              (1 - β) * inner ℝ p.1 (V q_minus) + β * inner ℝ p.1 (V q) := by
            rw [hVline, inner_add_right, inner_smul_right, inner_smul_right]
          nlinarith
      refine ⟨CL_star.2.comp V, fun q hq => ?_⟩
      have hq_H₃ := hH₄_sub_H₃ hq
      have hq_H₂ := hH₃_sub_H₂ hq_H₃
      have hq_cube := hSub_cellsΔ H₀ hH₀ (hH₂_sub_H₀ hq_H₂)
      have hMatch := (hTargetsPushed q hq_cube (hPushed_H₂ q hq_H₂)).2 CL_star hCL_star
      rw [← hVq_eq q hq_H₃] at hMatch
      exact hMatch (hVq_all_in q hq)

  obtain ⟨cells_core, hPart_core, _, hAff_core⟩ :=
    hRefinePart (closedCube3 1) cells_Δ
      (fun H => ∃ A'_H : R3 →ᵃ[ℝ] (Fin M_split.n → ℝ), Set.EqOn E_plus A'_H (polyCellSet H))
      hPart_Δ hStageSubdiv

  
  refine ⟨cells_core, hPart_core, fun H hH => ⟨hAff_core H hH, ?_⟩⟩
  obtain ⟨A'_H, hEq_A'⟩ := hAff_core H hH
  have hSub_H_cube : polyCellSet H ⊆ closedCube3 1 := by
    intro q hq
    rw [hPart_core.2.2]
    exact ⟨H, hH, hq⟩
  have hA'_in_carr : ∀ q ∈ polyCellSet H, A'_H q ∈ M_split.carrier := by
    intro q hq
    rw [← hEq_A' hq]
    exact hSub_Eplus (Set.mem_image_of_mem E_plus (hSub_H_cube hq))
  obtain ⟨q₀, hq₀_int⟩ := hPart_core.1 H hH
  have hq₀_H : q₀ ∈ polyCellSet H := interior_subset hq₀_int
  obtain ⟨t'_H, ht'_H, hq₀_simp⟩ := hA'_in_carr q₀ hq₀_H
  refine ⟨t'_H, ht'_H, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [hEq_A' hq]
  obtain ⟨_, _, hq_simp⟩ := hA'_in_carr q hq
  refine ⟨hq_simp.1, hq_simp.2.1, ?_⟩
  intro i hi
  obtain ⟨q_minus, β, hqm_H, hβ_pos, hβ_lt, hLine⟩ := hBallLineMap H q₀ q hq₀_int
  obtain ⟨_, _, hqm_simp⟩ := hA'_in_carr q_minus hqm_H
  have hq₀_zero : A'_H q₀ i = 0 := hq₀_simp.2.2 i hi
  have hA'_line : A'_H q₀ i = (1 - β) * A'_H q_minus i + β * A'_H q i := by
    rw [← hLine, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hq_simp.1 i, hqm_simp.1 i]


theorem cut2sh_innermost_split_loop_and_pushed_core : ZHCombLoopDiskProp →
    CombDisk2SquareParamProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (m : ℕ) (Deep : Finset (GridVert m)),
      2 ≤ m →
      (∀ u ∈ Deep, ¬ isGridBdryVert m u) →
      ∃ (N_D : ℕ)
        (geom_D : (Fin N_D → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (tris_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (cyc_of : Finset (GridVert m) → List (Fin N_D))
        (comps : List (Finset (GridVert m)))
        (filled_of : Finset (GridVert m) → Finset (GridVert m))
        (holes_of : Finset (GridVert m) → List (Finset (GridVert m)))
        (tris_int_of tris_col_of : Finset (GridVert m) → List (Finset (Fin N_D)))
        (lam_bdry : Finset (GridVert m) → (Fin N_D → ℝ) → ℝ),
        FC1SCKuhnSd1LaminarSpec m Deep N_D geom_D tris_of cyc_of
          comps filled_of holes_of tris_int_of tris_col_of lam_bdry) →
    (∀ (α₁ α₂ : ℝ), 3 / 8 < α₁ → α₁ < α₂ → α₂ < 1 / 2 → FC1SCPushShellGeomSpec α₁ α₂) →
    ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        (∃ (C₀ : Finset (Fin K.n)) (γ_init : ℝ → (Fin K.n → ℝ)),
          C₀ ∈ fc1SurfComps K X₀ ∧
          0 < cut2CompWeight K X₀ C₀ ∧
          ContinuousOn γ_init (Set.Icc (0 : ℝ) 1) ∧
          γ_init 0 = γ_init 1 ∧
          Set.MapsTo γ_init (Set.Icc (0 : ℝ) 1)
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀)))) ∧
          IsZHNullhomotopicLoopIn K.carrier γ_init ∧
          ¬ IsZHNullhomotopicLoopIn
              (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀))))
              γ_init) →
        (∀ (C' : Finset (Fin K.n)) (γ : ℝ → (Fin K.n → ℝ)),
          C' ∈ fc1SurfComps K X₀ →
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
            (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C')))) →
          IsZHNullhomotopicLoopIn K.carrier γ →
          ¬ IsZHNullhomotopicLoopIn
              (surf2Carrier K.n ((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C'))))
              γ →
          0 < cut2CompWeight K X₀ C') →
        ∀ (K_sd : ZHCombMan3)
          (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
          (X₀_sd : Finset (Fin K_sd.n))
          (σ_sd : Fin K_sd.n → ℤ)
          (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
          (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card))),
          Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
            K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
          ∃ (C_star : Finset (Fin K.n))
            (ε_star : ℤ)
            (α_mid α₂ η_col : ℝ)
            (E_plus : R3 → (Fin (K_sd.n + X₀_sd.card) → ℝ))
            (cells_core : List PolyCell3),
            Cut2SHPushedCoreSpec W₁₁ t₀ X₁ r₃ K ι_K X₀
              K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split
              C_star ε_star α_mid α₂ η_col E_plus cells_core :=
by
  intro hLoop hDiskParam hEquiv hKuhn hPushGeomFn
    W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
    hMan_W11 _hBdry_W11 ht0 _hInj_ι1 hImg_M1 hDisj_M1_r2 hInter_X1_M1
    K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K
    hSlice hInitLoop hWeightPos
    K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split hSplitRetr
  obtain ⟨C_star, ε_star, γ₀, hCstar, hWeight_Cstar, hEps,
      hγ0_cont, hγ0_closed, hγ0_maps, hγ0_null, hγ0_ess⟩ :=
    cut2sh_extract_vfan_pushed_split_loop hDiskParam hKuhn
      W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K hInitLoop hWeightPos
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split hSplitRetr
  obtain ⟨α_mid, α₂, η_col, E_Δ, E_plus,
      hα_mid, hα_mid_α2, hα2_half, hη_col,
      hDisj_X1_mid, hDisj_K_mid, hMinCoord_Ksd,
      hPA_EΔ, hSub_EΔ, hEplus_branches,
      hCont_Eplus, hInj_Eplus, hSub_Eplus,
      hBdry_Eplus, hRim_Eplus, hOpp_Eplus, hSide_Eplus,
      hInj_Esafe, hSub_Esafe, hDisj_Esafe_mid,
      hSall_Esafe, hRim_Esafe, hEss_Esafe⟩ :=
    cut2sh_stallings_disk_and_prefix_shell_push_top
      hLoop hEquiv hPushGeomFn
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
      hMan_W11 ht0 hImg_M1 hDisj_M1_r2 hInter_X1_M1
      K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice
      K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split C_star ε_star γ₀
      hSplitRetr hCstar hEps
      hγ0_cont hγ0_closed hγ0_maps hγ0_null hγ0_ess
  have hα_mid_lo : 3 / 8 < α_mid := by
    linarith [hSlice.1, hSlice.2.1, hα_mid]
  have hGeom : FC1SCPushShellGeomSpec α_mid α₂ :=
    hPushGeomFn α_mid α₂ hα_mid_lo hα_mid_α2 hα2_half
  have hInj_ιK : Set.InjOn ι_K K.carrier := hSlice.2.2.2.2.2.2.2.1
  have hSub_ιK : ι_K '' K.carrier ⊆ W₁₁.carrier := by
    rw [hSlice.2.2.2.2.2.2.2.2.1, hImg_M1]
    exact Set.sdiff_subset
  rcases hSplitRetr with ⟨_, _, hInj_πsd, hImg_πsd, _, _, _, _, _, _, _, _, _,
    hFC1_Msplit, _, _, _, _, _, hImg_πsplit, _, _, _, _, _, hInj_πsplit_int, _,
    hTet_πsplit, _⟩
  obtain ⟨cells_core, hPart_core, hCells_core⟩ :=
    cut2sh_cramer_lifts_and_pushed_cells_core
      W₁₁ K K_sd t₀ ι_K π_sd X₀_sd σ_sd α_mid α₂ E_Δ E_plus
      hMan_W11 ht0 hα2_half hGeom
      hInj_ιK hSub_ιK hInj_πsd hImg_πsd hMinCoord_Ksd
      hFC1_Msplit hImg_πsplit hInj_πsplit_int hTet_πsplit
      hPA_EΔ hSub_EΔ hSub_Eplus hEplus_branches
  exact ⟨C_star, ε_star, α_mid, α₂, η_col, E_plus, cells_core,
    hCstar, hWeight_Cstar, hEps,
    hα_mid, hα_mid_α2, hα2_half, hη_col,
    hDisj_X1_mid, hDisj_K_mid,
    hCont_Eplus, hInj_Eplus, hSub_Eplus,
    hBdry_Eplus, hRim_Eplus, hOpp_Eplus, hSide_Eplus,
    hInj_Esafe, hSub_Esafe, hDisj_Esafe_mid,
    hSall_Esafe, hRim_Esafe, hEss_Esafe,
    hPart_core, hCells_core⟩


theorem cut2sh_split_opp_surf_and_chordless_link : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (r₃ c₁ : ℝ)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀ : Finset (Fin K.n))
      (ψ_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (K_sd : ZHCombMan3)
      (π_sd : (Fin K_sd.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (X₀_sd : Finset (Fin K_sd.n))
      (σ_sd : Fin K_sd.n → ℤ)
      (C_sd_of : Finset (Fin K.n) → Finset (Fin K_sd.n))
      (V_bdry_split : Finset (Fin (K_sd.n + X₀_sd.card)))
      (C_star : Finset (Fin K.n))
      (ε_star : ℤ),
      Cut2SHSplitAndRetractSpec W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
        K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split →
      C_star ∈ fc1SurfComps K X₀ →
      (ε_star = -1 ∨ ε_star = 1) →
      let C_sd := C_sd_of C_star
      let M_split := fc1s1BuildSplitMan K_sd X₀_sd σ_sd
      let emb_neg := fc1s1EmbNeg K_sd X₀_sd
      let emb_pos := fc1s1EmbPos K_sd X₀_sd
      let emb_side := if ε_star = 1 then emb_pos else emb_neg
      let emb_opp := if ε_star = 1 then emb_neg else emb_pos
      let X_opp := X₀_sd.image emb_opp
      let X_side := X₀_sd.image emb_side
      let C_opp := C_sd.image emb_opp
      let tris_C_opp := ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).map
        (fun f => f.image emb_opp)
      let S_C_opp := surf2Carrier M_split.n tris_C_opp
      let V_act := (C_opp \ V_bdry_split).filter (fun u => decide (∃ f' ∈ tris_C_opp, u ∈ f'))
      C_sd ⊆ X₀_sd ∧
      Function.Injective emb_opp ∧
      Disjoint X_opp X_side ∧
      tris_C_opp.Nodup ∧
      (M_split.tets.map zhTetFinset).Nodup ∧
      (∀ t' ∈ M_split.tets,
        (zhTetFinset t').card = 4 ∧
        ¬ (zhTetFinset t' ⊆ X_opp) ∧
        ((zhTetFinset t' ∩ X_opp).Nonempty → Disjoint (zhTetFinset t') X_side)) ∧
      (∀ f' ∈ tris_C_opp, f'.card = 3 ∧ f' ⊆ C_opp ∧
        ∃! t_f : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n,
          t_f ∈ M_split.tets ∧ f' ⊆ zhTetFinset t_f) ∧
      (∀ z_top ∈ S_C_opp, (∑ v ∈ V_bdry_split, z_top v) < 1 / 4 →
        ∃ u ∈ V_act, ∀ v ∈ C_opp, z_top v ≤ z_top u) ∧
      (∀ u ∈ V_act, ∀ z_top ∈ S_C_opp, (∀ v ∈ C_opp, z_top v ≤ z_top u) →
        ∃ u₁ u₂ : Fin M_split.n,
          u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
          ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp ∧
          z_top ∈ simplexCarrier M_split.n {u, u₁, u₂} ∧
          z_top u₂ ≤ z_top u₁ ∧ z_top u₁ ≤ z_top u) ∧
      (∀ u ∈ V_act,
        u ∈ X_opp ∧
        (∃ f'_0 ∈ tris_C_opp, u ∈ f'_0) ∧
        let L_u := fc1s1LkTris M_split u
        IsCombDisk2 M_split.n L_u ∧
        (∀ g ∈ L_u, ¬ (g ⊆ X_opp)) ∧
        (∀ e₀ : Finset (Fin M_split.n),
          e₀ ∈ surf2BdryEdges M_split.n L_u ↔
            (e₀.card = 2 ∧ u ∉ e₀ ∧ insert u e₀ ∈ tris_C_opp)) ∧
        (∀ e₀ ∈ surf2Edges M_split.n L_u,
          e₀ ∈ surf2BdryEdges M_split.n L_u ↔ e₀ ⊆ X_opp) ∧
        (∀ v ∈ surf2Verts M_split.n L_u,
          (∃ e₀ ∈ surf2BdryEdges M_split.n L_u, v ∈ e₀) ↔ v ∈ X_opp)) :=
by
  intro W₁₁ t₀ X₁ r₃ c₁ K ι_K X₀ ψ_K
    K_sd π_sd X₀_sd σ_sd C_sd_of V_bdry_split C_star ε_star
    hSplit hCstar _hε
    C_sd M_split emb_neg emb_pos emb_side emb_opp
    X_opp X_side C_opp tris_C_opp S_C_opp V_act

  obtain ⟨_h1, _h2, _h3, _h4, _h5, _h6,
      hNoAll_sd, hEdgeFull, hTriFull, _h10, hCompMap, _h12, _h13,
      hMan_split, hInj_neg, hInj_pos, _h17, _h18, _h19, _h20,
      _h21, _h22, _h23, _h24, _h25, _h26, _h27, _h28,
      hTris_isBdry_raw, hBdry_tri_raw, _h31, _h32, hVbdry_eq, _h34⟩ := hSplit

  have hCsd_comp : C_sd ∈ fc1SurfComps K_sd X₀_sd := (hCompMap C_star hCstar).1
  have hCsd_sub : C_sd ⊆ X₀_sd := (hCompMap C_star hCstar).2.1
  have hTets_nodup : (M_split.tets.map zhTetFinset).Nodup := hMan_split.2.1
  have hTet_card4 : ∀ t' ∈ M_split.tets, (zhTetFinset t').card = 4 := hMan_split.2.2.1

  have hImgAlign : ∀ (inst : DecidableEq (Fin (K_sd.n + X₀_sd.card)))
      (g : Fin K_sd.n → Fin (K_sd.n + X₀_sd.card)) (s : Finset (Fin K_sd.n)),
      @Finset.image _ _ inst g s = s.image g := by
    intro inst g s
    ext z
    simp only [Finset.mem_image]

  have hTris_isBdry : ∀ f ∈ fc1SurfTris K_sd X₀_sd,
      M_split.isBdryFace (f.image emb_opp) := by
    intro f hf
    apply hTris_isBdry_raw
    by_cases hε1 : ε_star = 1
    · left
      have hEmb : emb_opp = emb_neg := if_pos hε1
      rw [hEmb]
      refine List.mem_map.mpr ⟨f, hf, ?_⟩
      exact hImgAlign _ emb_neg f
    · right
      have hEmb : emb_opp = emb_pos := if_neg hε1
      rw [hEmb]
      refine List.mem_map.mpr ⟨f, hf, ?_⟩
      exact hImgAlign _ emb_pos f

  have hBdry_tri : ∀ g' : Finset (Fin M_split.n),
      M_split.isBdryFace g' →
        (∃ f ∈ fc1SurfTris K_sd X₀_sd, g' = f.image emb_opp) ∨
        (∃ f ∈ fc1SurfTris K_sd X₀_sd, g' = f.image emb_side) ∨
        (∃ f_b : Finset (Fin K_sd.n), K_sd.isBdryFace f_b ∧
          (g' = f_b.image emb_neg ∨ g' = f_b.image emb_pos)) := by
    intro g' hg'
    rcases hBdry_tri_raw g' hg' with hNeg | hPos | ⟨f_b, hfb, hfb_img⟩
    · rcases List.mem_map.mp hNeg with ⟨f, hf, hg'_eq⟩
      have hg'_neg : g' = f.image emb_neg := hg'_eq.symm.trans (hImgAlign _ emb_neg f)
      by_cases hε1 : ε_star = 1
      · left; exact ⟨f, hf, hg'_neg.trans (congrArg f.image (if_pos hε1).symm)⟩
      · right; left; exact ⟨f, hf, hg'_neg.trans (congrArg f.image (if_neg hε1).symm)⟩
    · rcases List.mem_map.mp hPos with ⟨f, hf, hg'_eq⟩
      have hg'_pos : g' = f.image emb_pos := hg'_eq.symm.trans (hImgAlign _ emb_pos f)
      by_cases hε1 : ε_star = 1
      · right; left; exact ⟨f, hf, hg'_pos.trans (congrArg f.image (if_pos hε1).symm)⟩
      · left; exact ⟨f, hf, hg'_pos.trans (congrArg f.image (if_neg hε1).symm)⟩
    · right; right
      refine ⟨f_b, hfb, ?_⟩
      rcases hfb_img with hL | hR
      · left; exact hL.trans (hImgAlign _ emb_neg f_b)
      · right; exact hR.trans (hImgAlign _ emb_pos f_b)

  have hFiltMem : ∀ {α : Type} [Fintype α] {p : α → Prop} (inst : DecidablePred p) {a : α},
      p a → a ∈ @Finset.filter α p inst Finset.univ := by
    intro α _ p inst a hp
    exact (@Finset.mem_filter α p inst Finset.univ a).mpr ⟨Finset.mem_univ a, hp⟩

  have hVbdry_mem : ∀ (u : Fin (K_sd.n + X₀_sd.card)) (f_b : Finset (Fin K_sd.n)),
      K_sd.isBdryFace f_b → fc1s1ProjVert K_sd X₀_sd u ∈ f_b → u ∈ V_bdry_split := by
    intro u f_b hfb hproj
    refine (Finset.ext_iff.mp hVbdry_eq u).mpr ?_
    exact hFiltMem _ ⟨f_b, hfb, hproj⟩

  let π_v : Fin M_split.n → Fin K_sd.n := fc1s1ProjVert K_sd X₀_sd

  have hProj_neg : ∀ w : Fin K_sd.n, π_v (emb_neg w) = w := by
    intro w
    change Fin.addCases id (fun j => (X₀_sd.equivFin.symm j).1) (Fin.castAdd X₀_sd.card w) = w
    exact Fin.addCases_left w

  have hProj_pos : ∀ w : Fin K_sd.n, π_v (emb_pos w) = w := by
    intro w
    change Fin.addCases id (fun j => (X₀_sd.equivFin.symm j).1) (fc1s1EmbPos K_sd X₀_sd w) = w
    unfold fc1s1EmbPos
    by_cases hw : w ∈ X₀_sd
    · rw [dif_pos hw, Fin.addCases_right]
      simp only [Equiv.symm_apply_apply]
    · rw [dif_neg hw]
      exact Fin.addCases_left w

  have hVal_neg : ∀ w : Fin K_sd.n, (emb_neg w).val < K_sd.n := by
    intro w
    change (Fin.castAdd X₀_sd.card w).val < K_sd.n
    rw [Fin.val_castAdd]
    exact w.isLt

  have hVal_pos_mem : ∀ {x : Fin K_sd.n}, x ∈ X₀_sd → K_sd.n ≤ (emb_pos x).val := by
    intro x hx
    change K_sd.n ≤ (fc1s1EmbPos K_sd X₀_sd x).val
    unfold fc1s1EmbPos
    rw [dif_pos hx, Fin.val_natAdd]
    exact Nat.le_add_right K_sd.n _

  have hNeg_not_Xpos : ∀ w : Fin K_sd.n, emb_neg w ∉ X₀_sd.image emb_pos := by
    intro w hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
    have h1 : K_sd.n ≤ (emb_pos x).val := hVal_pos_mem hx
    have h2 : (emb_neg w).val < K_sd.n := hVal_neg w
    have hValEq : (emb_pos x).val = (emb_neg w).val := congrArg Fin.val hEq
    omega

  have hPos_not_Xneg : ∀ w : Fin K_sd.n, emb_pos w ∉ X₀_sd.image emb_neg := by
    intro w hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hEq⟩
    have hwx : x = w := by
      calc x = π_v (emb_neg x) := (hProj_neg x).symm
        _ = π_v (emb_pos w) := by rw [hEq]
        _ = w := hProj_pos w
    have hw : w ∈ X₀_sd := hwx ▸ hx
    have h1 : K_sd.n ≤ (emb_pos w).val := hVal_pos_mem hw
    have h2 : (emb_neg x).val < K_sd.n := hVal_neg x
    have hValEq : (emb_neg x).val = (emb_pos w).val := congrArg Fin.val hEq
    omega

  have hEmbOpp_inj : Function.Injective emb_opp := by
    by_cases hε1 : ε_star = 1
    · rw [show emb_opp = emb_neg from if_pos hε1]; exact hInj_neg
    · rw [show emb_opp = emb_pos from if_neg hε1]; exact hInj_pos

  have hProj_opp : ∀ w : Fin K_sd.n, π_v (emb_opp w) = w := by
    intro w
    by_cases hε1 : ε_star = 1
    · rw [show emb_opp = emb_neg from if_pos hε1]; exact hProj_neg w
    · rw [show emb_opp = emb_pos from if_neg hε1]; exact hProj_pos w

  have hProj_side : ∀ w : Fin K_sd.n, π_v (emb_side w) = w := by
    intro w
    by_cases hε1 : ε_star = 1
    · rw [show emb_side = emb_pos from if_pos hε1]; exact hProj_pos w
    · rw [show emb_side = emb_neg from if_neg hε1]; exact hProj_neg w

  have hOpp_not_Xside : ∀ w : Fin K_sd.n, emb_opp w ∉ X_side := by
    intro w
    by_cases hε1 : ε_star = 1
    · change (if ε_star = 1 then emb_neg else emb_pos) w ∉
        X₀_sd.image (if ε_star = 1 then emb_pos else emb_neg)
      simp only [hε1, ↓reduceIte]
      exact hNeg_not_Xpos w
    · change (if ε_star = 1 then emb_neg else emb_pos) w ∉
        X₀_sd.image (if ε_star = 1 then emb_pos else emb_neg)
      simp only [hε1, ↓reduceIte]
      exact hPos_not_Xneg w

  have hSide_not_Xopp : ∀ w : Fin K_sd.n, emb_side w ∉ X_opp := by
    intro w
    by_cases hε1 : ε_star = 1
    · change (if ε_star = 1 then emb_pos else emb_neg) w ∉
        X₀_sd.image (if ε_star = 1 then emb_neg else emb_pos)
      simp only [hε1, ↓reduceIte]
      exact hPos_not_Xneg w
    · change (if ε_star = 1 then emb_pos else emb_neg) w ∉
        X₀_sd.image (if ε_star = 1 then emb_neg else emb_pos)
      simp only [hε1, ↓reduceIte]
      exact hNeg_not_Xpos w

  have hDisj_opp_side : Disjoint X_opp X_side := by
    rw [Finset.disjoint_left]
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact hOpp_not_Xside x

  have hProj_mem_X0 : ∀ {z : Fin M_split.n}, z ∈ X_opp → π_v z ∈ X₀_sd := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rwa [hProj_opp x]

  have hSurfTris_basic : ∀ f ∈ fc1SurfTris K_sd X₀_sd, f ⊆ X₀_sd ∧ f.card = 3 := by
    intro f hf
    unfold fc1SurfTris at hf
    have hf_pow : f ∈ X₀_sd.powersetCard 3 := Finset.mem_toList.mp (List.mem_filter.mp hf).1
    exact Finset.mem_powersetCard.mp hf_pow

  have hTris_nodup : tris_C_opp.Nodup := by
    have hNodup0 : (fc1SurfTris K_sd X₀_sd).Nodup := by
      unfold fc1SurfTris
      exact List.Nodup.filter _ (Finset.nodup_toList _)
    have hNodup1 : ((fc1SurfTris K_sd X₀_sd).filter (fun f => decide (f ⊆ C_sd))).Nodup :=
      List.Nodup.filter _ hNodup0
    exact List.Nodup.map (Finset.image_injective hEmbOpp_inj) hNodup1

  have hMapTetFinset : ∀ (g : Fin K_sd.n → Fin M_split.n)
      (t_sd : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n),
      zhTetFinset (fc1iMapTet4 g t_sd) = (zhTetFinset t_sd).image g := by
    intro g t_sd
    simp only [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]

  have hTet_dich : ∀ t' ∈ M_split.tets, ∃ t_sd ∈ K_sd.tets,
      zhTetFinset t' = (zhTetFinset t_sd).image emb_opp ∨
      zhTetFinset t' = (zhTetFinset t_sd).image emb_side := by
    intro t' ht'
    change t' ∈ K_sd.tets.map (fc1s1SplitTet K_sd X₀_sd σ_sd) at ht'
    rcases List.mem_map.mp ht' with ⟨t_sd, ht_sd, rfl⟩
    refine ⟨t_sd, ht_sd, ?_⟩
    unfold fc1s1SplitTet
    split_ifs with _hCond
    · by_cases hε1 : ε_star = 1
      · right
        rw [show emb_side = emb_pos from if_pos hε1]
        exact hMapTetFinset emb_pos t_sd
      · left
        rw [show emb_opp = emb_pos from if_neg hε1]
        exact hMapTetFinset emb_pos t_sd
    · by_cases hε1 : ε_star = 1
      · left
        rw [show emb_opp = emb_neg from if_pos hε1]
        exact hMapTetFinset emb_neg t_sd
      · right
        rw [show emb_side = emb_neg from if_neg hε1]
        exact hMapTetFinset emb_neg t_sd

  have hTet_opp_img : ∀ t' ∈ M_split.tets,
      (zhTetFinset t' ∩ X_opp).Nonempty →
        ∃ t_sd ∈ K_sd.tets, zhTetFinset t' = (zhTetFinset t_sd).image emb_opp := by
    intro t' ht' ⟨z, hz⟩
    rcases Finset.mem_inter.mp hz with ⟨hz_t', hz_Xopp⟩
    rcases hTet_dich t' ht' with ⟨t_sd, ht_sd, hOpp | hSide⟩
    · exact ⟨t_sd, ht_sd, hOpp⟩
    · exfalso
      rw [hSide] at hz_t'
      rcases Finset.mem_image.mp hz_t' with ⟨w, _, rfl⟩
      exact hSide_not_Xopp w hz_Xopp

  have hTet_props : ∀ t' ∈ M_split.tets,
      (zhTetFinset t').card = 4 ∧
      ¬ (zhTetFinset t' ⊆ X_opp) ∧
      ((zhTetFinset t' ∩ X_opp).Nonempty → Disjoint (zhTetFinset t') X_side) := by
    intro t' ht'
    refine ⟨hTet_card4 t' ht', ?_, ?_⟩
    · intro hSub
      rcases hTet_dich t' ht' with ⟨t_sd, ht_sd, hOpp | hSide⟩
      · apply hNoAll_sd t_sd ht_sd
        intro w hw
        have hmem : emb_opp w ∈ X_opp :=
          hSub (hOpp ▸ Finset.mem_image_of_mem emb_opp hw)
        simpa only [hProj_opp w] using hProj_mem_X0 hmem
      · apply hNoAll_sd t_sd ht_sd
        intro w hw
        have hmem : emb_side w ∈ X_opp :=
          hSub (hSide ▸ Finset.mem_image_of_mem emb_side hw)
        simpa only [hProj_side w] using hProj_mem_X0 hmem
    · intro hNe
      rcases hTet_opp_img t' ht' hNe with ⟨t_sd, _, hOpp⟩
      refine Finset.disjoint_left.mpr fun z hz => ?_
      have hz' : z ∈ (zhTetFinset t_sd).image emb_opp := (Finset.ext_iff.mp hOpp z).mp hz
      rcases Finset.mem_image.mp hz' with ⟨w, _, rfl⟩
      exact hOpp_not_Xside w

  have hTris_props : ∀ f' ∈ tris_C_opp,
      f'.card = 3 ∧ f' ⊆ C_opp ∧
      ∃! t_f : Fin M_split.n × Fin M_split.n × Fin M_split.n × Fin M_split.n,
        t_f ∈ M_split.tets ∧ f' ⊆ zhTetFinset t_f := by
    intro f' hf'
    rcases List.mem_map.mp hf' with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hf_sub_b⟩
    have hf_sub : f ⊆ C_sd := of_decide_eq_true hf_sub_b
    have hf_card : f.card = 3 := (hSurfTris_basic f hf_mem).2
    have hf'_card : (f.image emb_opp).card = 3 := by
      rw [Finset.card_image_of_injective f hEmbOpp_inj, hf_card]
    have hf'_sub : f.image emb_opp ⊆ C_opp := Finset.image_subset_image hf_sub
    have hBdry : M_split.isBdryFace (f.image emb_opp) := hTris_isBdry f hf_mem
    let f'_M : Finset (Fin M_split.n) := f.image emb_opp
    have hLen1 : (M_split.tets.filter (fun t => decide (f'_M ⊆ zhTetFinset t))).length = 1 :=
      hBdry.2
    obtain ⟨t_f, hSing⟩ := List.length_eq_one_iff.mp hLen1
    refine ⟨hf'_card, hf'_sub, t_f, ?_, ?_⟩
    · have ht_in : t_f ∈ M_split.tets.filter (fun t => decide (f'_M ⊆ zhTetFinset t)) := by
        rw [hSing]; exact List.mem_singleton_self t_f
      rcases List.mem_filter.mp ht_in with ⟨ht_mem, ht_sub_b⟩
      exact ⟨ht_mem, of_decide_eq_true ht_sub_b⟩
    · rintro t' ⟨ht'_mem, ht'_sub⟩
      have ht'_in : t' ∈ M_split.tets.filter (fun t => decide (f'_M ⊆ zhTetFinset t)) :=
        List.mem_filter.mpr ⟨ht'_mem, decide_eq_true ht'_sub⟩
      rw [hSing] at ht'_in
      exact List.mem_singleton.mp ht'_in

  have hBary_max_helper : ∀ {z_top : Fin M_split.n → ℝ} {f' : Finset (Fin M_split.n)}
      {u : Fin M_split.n},
      f' ∈ tris_C_opp →
      z_top ∈ simplexCarrier M_split.n f' →
      (∀ v ∈ C_opp, z_top v ≤ z_top u) →
      (1 / 3 : ℝ) ≤ z_top u ∧ u ∈ f' := by
    intro z_top f' u hf' hz_f' hMax
    rcases hz_f' with ⟨_hz_nonneg, hz_sum, hz_supp⟩
    obtain ⟨hf'_card, hf'_sub, _⟩ := hTris_props f' hf'
    have hSum_f' : ∑ v ∈ f', z_top v = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ f') (fun i _ hi => hz_supp i hi)]
      exact hz_sum
    have hSum_le : ∑ v ∈ f', z_top v ≤ 3 * z_top u := by
      calc ∑ v ∈ f', z_top v
          ≤ ∑ _v ∈ f', z_top u := Finset.sum_le_sum (fun v hv => hMax v (hf'_sub hv))
        _ = (f'.card : ℝ) * z_top u := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ = 3 * z_top u := by rw [hf'_card]; norm_num
    have h13 : (1 / 3 : ℝ) ≤ z_top u := by linarith
    refine ⟨h13, ?_⟩
    by_contra hu_not
    have h0 : z_top u = 0 := hz_supp u hu_not
    linarith

  have hMax_act : ∀ z_top ∈ S_C_opp, (∑ v ∈ V_bdry_split, z_top v) < 1 / 4 →
      ∃ u ∈ V_act, ∀ v ∈ C_opp, z_top v ≤ z_top u := by
    intro z_top hz_S hBdry_lt
    rcases hz_S with ⟨f', hf', hz_f'⟩
    obtain ⟨hf'_card, hf'_sub, _⟩ := hTris_props f' hf'
    have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
    have hCopp_ne : (C_opp : Finset (Fin M_split.n)).Nonempty := hf'_ne.mono hf'_sub
    obtain ⟨u, hu_Copp, hMax⟩ :=
      Finset.exists_max_image (C_opp : Finset (Fin M_split.n)) z_top hCopp_ne
    obtain ⟨h13, hu_f'⟩ := hBary_max_helper hf' hz_f' hMax
    have hu_not_bdry : u ∉ (V_bdry_split : Finset (Fin M_split.n)) := by
      intro hu_bdry
      have hu_bdry' : (u : Fin (K_sd.n + X₀_sd.card)) ∈ V_bdry_split := hu_bdry
      have hz_le : z_top u ≤ ∑ v ∈ V_bdry_split, z_top v :=
        Finset.single_le_sum (fun (v : Fin (K_sd.n + X₀_sd.card)) _ => hz_f'.1 v) hu_bdry'
      linarith
    have hu_act : u ∈ V_act := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_Copp, hu_not_bdry⟩, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨f', hf', hu_f'⟩
    exact ⟨u, hu_act, hMax⟩

  have hSector_sort : ∀ u ∈ V_act, ∀ z_top ∈ S_C_opp, (∀ v ∈ C_opp, z_top v ≤ z_top u) →
      ∃ u₁ u₂ : Fin M_split.n,
        u₁ ≠ u ∧ u₂ ≠ u ∧ u₁ ≠ u₂ ∧
        ({u, u₁, u₂} : Finset (Fin M_split.n)) ∈ tris_C_opp ∧
        z_top ∈ simplexCarrier M_split.n {u, u₁, u₂} ∧
        z_top u₂ ≤ z_top u₁ ∧ z_top u₁ ≤ z_top u := by
    intro u _hu z_top hz_S hMax
    rcases hz_S with ⟨f', hf', hz_f'⟩
    obtain ⟨_, hu_f'⟩ := hBary_max_helper hf' hz_f' hMax
    obtain ⟨hf'_card, hf'_sub, _⟩ := hTris_props f' hf'
    have hCardErase : (f'.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem hu_f', hf'_card]
    obtain ⟨a, b, hab, hErase⟩ := Finset.card_eq_two.mp hCardErase
    have ha_er : a ∈ f'.erase u := by rw [hErase]; exact Finset.mem_insert_self a {b}
    have hb_er : b ∈ f'.erase u := by
      rw [hErase]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    obtain ⟨ha_ne, ha_f'⟩ := Finset.mem_erase.mp ha_er
    obtain ⟨hb_ne, hb_f'⟩ := Finset.mem_erase.mp hb_er
    have hf'_uab : ({u, a, b} : Finset (Fin M_split.n)) = f' := by
      change insert u {a, b} = f'
      rw [← hErase, Finset.insert_erase hu_f']
    have hf'_uba : ({u, b, a} : Finset (Fin M_split.n)) = f' := by
      change insert u {b, a} = f'
      rw [Finset.pair_comm b a]
      exact hf'_uab
    by_cases hba : z_top b ≤ z_top a
    · refine ⟨a, b, ha_ne, hb_ne, hab, ?_, ?_, hba, hMax a (hf'_sub ha_f')⟩
      · rwa [hf'_uab]
      · rwa [hf'_uab]
    · have hab_le : z_top a ≤ z_top b := by linarith
      refine ⟨b, a, hb_ne, ha_ne, hab.symm, ?_, ?_, hab_le, hMax b (hf'_sub hb_f')⟩
      · rwa [hf'_uba]
      · rwa [hf'_uba]

  have hCopp_sub_Xopp : C_opp ⊆ X_opp := Finset.image_subset_image hCsd_sub

  have hPreimage_helper : ∀ {t_sd : Fin K_sd.n × Fin K_sd.n × Fin K_sd.n × Fin K_sd.n}
      {S_sub : Finset (Fin (K_sd.n + X₀_sd.card))},
      S_sub ⊆ (zhTetFinset t_sd).image emb_opp →
      S_sub ⊆ X_opp →
      ∃ P : Finset (Fin K_sd.n),
        P ⊆ zhTetFinset t_sd ∧
        P ⊆ X₀_sd ∧
        P.image emb_opp = S_sub ∧
        P.card = S_sub.card := by
    intro t_sd S_sub hSub_tet hSub_Xopp
    let P : Finset (Fin K_sd.n) := (zhTetFinset t_sd).filter (fun x => emb_opp x ∈ S_sub)
    have hP_tet : P ⊆ zhTetFinset t_sd := Finset.filter_subset _ _
    have hP_X0 : P ⊆ X₀_sd := by
      intro x hx
      have hx_opp : emb_opp x ∈ X_opp := hSub_Xopp (Finset.mem_filter.mp hx).2
      rcases Finset.mem_image.mp hx_opp with ⟨y, hy, hEq⟩
      exact (hEmbOpp_inj hEq) ▸ hy
    have hP_img : P.image emb_opp = S_sub := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      · intro hz
        rcases Finset.mem_image.mp (hSub_tet hz) with ⟨x, hx_tet, rfl⟩
        exact Finset.mem_image_of_mem emb_opp (Finset.mem_filter.mpr ⟨hx_tet, hz⟩)
    have hP_card : P.card = S_sub.card := by
      rw [← hP_img, Finset.card_image_of_injective P hEmbOpp_inj]
    exact ⟨P, hP_tet, hP_X0, hP_img, hP_card⟩

  have hComp_closed : ∀ {a : Fin K_sd.n} {f : Finset (Fin K_sd.n)},
      a ∈ C_sd → f ∈ fc1SurfTris K_sd X₀_sd → a ∈ f → f ⊆ C_sd := by
    intro a f ha_C hf_mem ha_f b hb_f
    rcases Finset.mem_image.mp hCsd_comp with ⟨v₀, _hv₀, hCsd_eq⟩
    have ha_comp : a ∈ fc1CompVerts K_sd X₀_sd v₀ := hCsd_eq ▸ ha_C
    unfold fc1CompVerts at ha_comp
    have ha_reach : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) v₀ a :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha_comp |>.2
    have hb_X0 : b ∈ X₀_sd := (hSurfTris_basic f hf_mem).1 hb_f
    have hb_reach : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_sd X₀_sd)) v₀ b :=
      ha_reach.tail ⟨f, hf_mem, ha_f, hb_f⟩
    have hb_comp : b ∈ fc1CompVerts K_sd X₀_sd v₀ := by
      unfold fc1CompVerts
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hb_X0, hb_reach⟩
    exact hCsd_eq ▸ hb_comp

  have hLkPkg : ∀ u ∈ V_act,
      u ∈ X_opp ∧
      (∃ f'_0 ∈ tris_C_opp, u ∈ f'_0) ∧
      let L_u := fc1s1LkTris M_split u
      IsCombDisk2 M_split.n L_u ∧
      (∀ g ∈ L_u, ¬ (g ⊆ X_opp)) ∧
      (∀ e₀ : Finset (Fin M_split.n),
        e₀ ∈ surf2BdryEdges M_split.n L_u ↔
          (e₀.card = 2 ∧ u ∉ e₀ ∧ insert u e₀ ∈ tris_C_opp)) ∧
      (∀ e₀ ∈ surf2Edges M_split.n L_u,
        e₀ ∈ surf2BdryEdges M_split.n L_u ↔ e₀ ⊆ X_opp) ∧
      (∀ v ∈ surf2Verts M_split.n L_u,
        (∃ e₀ ∈ surf2BdryEdges M_split.n L_u, v ∈ e₀) ↔ v ∈ X_opp) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_sdiff, hu_inc_b⟩
    rcases Finset.mem_sdiff.mp hu_sdiff with ⟨hu_Copp, hu_not_bdry⟩
    have hex_f0 : ∃ f'_0 ∈ tris_C_opp, u ∈ f'_0 := of_decide_eq_true hu_inc_b
    obtain ⟨f'_0, hf'_0_mem, hu_f'_0⟩ := hex_f0
    have hu_Xopp : u ∈ X_opp := hCopp_sub_Xopp hu_Copp
    rcases Finset.mem_image.mp hu_Copp with ⟨a, ha_C, ha_eq⟩

    have hBdryFace_at_u : ∀ g' : Finset (Fin M_split.n),
        u ∈ g' → (M_split.isBdryFace g' ↔ g' ∈ tris_C_opp) := by
      intro g' hu_g'
      constructor
      · intro hg'_bdry
        rcases hBdry_tri g' hg'_bdry with
          ⟨f, hf_mem, rfl⟩ | ⟨f, _hf_mem, hg'_side⟩ | ⟨f_b, hfb_bdry, hfb_img⟩
        · have ha_f : a ∈ f := by
            rcases Finset.mem_image.mp (ha_eq ▸ hu_g') with ⟨x, hx_f, hx_eq⟩
            exact (hEmbOpp_inj hx_eq) ▸ hx_f
          have hf_sub : f ⊆ C_sd := hComp_closed ha_C hf_mem ha_f
          exact List.mem_map.mpr
            ⟨f, List.mem_filter.mpr ⟨hf_mem, decide_eq_true hf_sub⟩, rfl⟩
        · exfalso
          rw [hg'_side] at hu_g'
          rcases Finset.mem_image.mp hu_g' with ⟨b, _, rfl⟩
          exact hSide_not_Xopp b hu_Xopp
        · exfalso
          apply hu_not_bdry
          refine hVbdry_mem u f_b hfb_bdry ?_
          rcases hfb_img with rfl | rfl
          · rcases Finset.mem_image.mp hu_g' with ⟨b, hb_fb, rfl⟩
            rwa [show fc1s1ProjVert K_sd X₀_sd (emb_neg b) = b from hProj_neg b]
          · rcases Finset.mem_image.mp hu_g' with ⟨b, hb_fb, rfl⟩
            rwa [show fc1s1ProjVert K_sd X₀_sd (emb_pos b) = b from hProj_pos b]
      · intro hg'_mem
        rcases List.mem_map.mp hg'_mem with ⟨f, hf_filt, rfl⟩
        exact hTris_isBdry f (List.mem_filter.mp hf_filt).1

    have hf'_0_bdry : M_split.isBdryFace f'_0 :=
      (hBdryFace_at_u f'_0 hu_f'_0).mpr hf'_0_mem
    let L_u := fc1s1LkTris M_split u
    obtain ⟨hDisk_Lu, hBdryLk_raw, _⟩ :=
      (hMan_split.2.2.2.2.2.2 u).2 ⟨f'_0, hf'_0_bdry, hu_f'_0⟩

    have hNoAll_Lu : ∀ g ∈ L_u, ¬ (g ⊆ X_opp) := by
      intro g hg hg_sub
      unfold L_u fc1s1LkTris at hg
      rcases List.mem_map.mp hg with ⟨t', ht'_filt, rfl⟩
      rcases List.mem_filter.mp ht'_filt with ⟨ht'_mem, hu_t'_b⟩
      have hu_t' : u ∈ zhTetFinset t' := of_decide_eq_true hu_t'_b
      apply (hTet_props t' ht'_mem).2.1
      intro z hz
      by_cases hzu : z = u
      · exact hzu ▸ hu_Xopp
      · exact hg_sub (Finset.mem_sdiff.mpr ⟨hz, fun h => hzu (Finset.mem_singleton.mp h)⟩)

    have hBdryLk_iff : ∀ e₀ : Finset (Fin M_split.n),
        e₀ ∈ surf2BdryEdges M_split.n L_u ↔
          (e₀.card = 2 ∧ u ∉ e₀ ∧ insert u e₀ ∈ tris_C_opp) := by
      intro e₀
      exact (hBdryLk_raw e₀).trans (and_congr_right fun _ =>
        and_congr_right fun _ => hBdryFace_at_u (insert u e₀) (Finset.mem_insert_self u e₀))

    have hEdge_chordless : ∀ e₀ ∈ surf2Edges M_split.n L_u,
        e₀ ∈ surf2BdryEdges M_split.n L_u ↔ e₀ ⊆ X_opp := by
      intro e₀ he₀_edges
      rcases (Finset.mem_filter.mp he₀_edges).2 with ⟨he₀_card, g, hg_Lu, he₀_sub_g⟩
      constructor
      · intro he₀_bdry
        have hIns_mem : insert u e₀ ∈ tris_C_opp := (hBdryLk_iff e₀).mp he₀_bdry |>.2.2
        have hIns_sub : insert u e₀ ⊆ C_opp := (hTris_props (insert u e₀) hIns_mem).2.1
        exact Finset.Subset.trans (Finset.subset_insert u e₀)
          (Finset.Subset.trans hIns_sub hCopp_sub_Xopp)
      · intro he₀_Xopp
        unfold L_u fc1s1LkTris at hg_Lu
        rcases List.mem_map.mp hg_Lu with ⟨t', ht'_filt, rfl⟩
        rcases List.mem_filter.mp ht'_filt with ⟨ht'_mem, hu_t'_b⟩
        have hu_t' : u ∈ zhTetFinset t' := of_decide_eq_true hu_t'_b
        have hu_not_e₀ : u ∉ e₀ := fun hu_e₀ =>
          (Finset.mem_sdiff.mp (he₀_sub_g hu_e₀)).2 (Finset.mem_singleton_self u)
        have hIns_card : (insert u e₀).card = 3 := by
          rw [Finset.card_insert_of_notMem hu_not_e₀, he₀_card]
        have hIns_sub_t' : insert u e₀ ⊆ zhTetFinset t' := by
          refine Finset.insert_subset_iff.mpr ⟨hu_t', ?_⟩
          exact Finset.Subset.trans he₀_sub_g Finset.sdiff_subset
        have hNe_inter : (zhTetFinset t' ∩ X_opp).Nonempty :=
          ⟨u, Finset.mem_inter.mpr ⟨hu_t', hu_Xopp⟩⟩
        obtain ⟨t_sd, ht_sd, ht'_img⟩ := hTet_opp_img t' ht'_mem hNe_inter
        have hIns_sub_img : (insert u e₀ : Finset (Fin (K_sd.n + X₀_sd.card))) ⊆
            (zhTetFinset t_sd).image emb_opp :=
          fun z hz => (Finset.ext_iff.mp ht'_img z).mp (hIns_sub_t' hz)
        obtain ⟨f_sd, hf_sd_tet, hf_sd_X0, hf_sd_img, hf_sd_card⟩ :=
          hPreimage_helper hIns_sub_img (Finset.insert_subset_iff.mpr ⟨hu_Xopp, he₀_Xopp⟩)
        have hf_sd_card3 : f_sd.card = 3 := hf_sd_card.trans hIns_card
        have hf_sd_surf : f_sd ∈ fc1SurfTris K_sd X₀_sd :=
          hTriFull f_sd hf_sd_card3 hf_sd_X0 ⟨t_sd, ht_sd, hf_sd_tet⟩
        have hIns_bdry : M_split.isBdryFace (insert u e₀) :=
          (iff_of_eq (congrArg M_split.isBdryFace hf_sd_img)).mp (hTris_isBdry f_sd hf_sd_surf)
        exact (hBdryLk_raw e₀).mpr ⟨he₀_card, hu_not_e₀, hIns_bdry⟩

    have hVert_chordless : ∀ v ∈ surf2Verts M_split.n L_u,
        (∃ e₀ ∈ surf2BdryEdges M_split.n L_u, v ∈ e₀) ↔ v ∈ X_opp := by
      intro v hv_verts
      rcases (Finset.mem_filter.mp hv_verts).2 with ⟨g, hg_Lu, hv_g⟩
      constructor
      · rintro ⟨e₀, he₀_bdry, hv_e₀⟩
        have he₀_edges : e₀ ∈ surf2Edges M_split.n L_u :=
          (Finset.mem_filter.mp he₀_bdry).1
        exact (hEdge_chordless e₀ he₀_edges).mp he₀_bdry hv_e₀
      · intro hv_Xopp
        unfold L_u fc1s1LkTris at hg_Lu
        rcases List.mem_map.mp hg_Lu with ⟨t', ht'_filt, rfl⟩
        rcases List.mem_filter.mp ht'_filt with ⟨ht'_mem, hu_t'_b⟩
        have hu_t' : u ∈ zhTetFinset t' := of_decide_eq_true hu_t'_b
        rcases Finset.mem_sdiff.mp hv_g with ⟨hv_t', hv_ne_s⟩
        have hvu : v ≠ u := fun h => hv_ne_s (Finset.mem_singleton.mpr h)
        have hPair_card : ({u, v} : Finset (Fin M_split.n)).card = 2 :=
          Finset.card_pair hvu.symm
        have hPair_sub_t' : ({u, v} : Finset (Fin M_split.n)) ⊆ zhTetFinset t' :=
          Finset.insert_subset_iff.mpr ⟨hu_t', Finset.singleton_subset_iff.mpr hv_t'⟩
        have hPair_Xopp : ({u, v} : Finset (Fin M_split.n)) ⊆ X_opp :=
          Finset.insert_subset_iff.mpr ⟨hu_Xopp, Finset.singleton_subset_iff.mpr hv_Xopp⟩
        have hNe_inter : (zhTetFinset t' ∩ X_opp).Nonempty :=
          ⟨u, Finset.mem_inter.mpr ⟨hu_t', hu_Xopp⟩⟩
        obtain ⟨t_sd, ht_sd, ht'_img⟩ := hTet_opp_img t' ht'_mem hNe_inter
        have hPair_sub_img : (({u, v} : Finset (Fin M_split.n)) :
            Finset (Fin (K_sd.n + X₀_sd.card))) ⊆ (zhTetFinset t_sd).image emb_opp :=
          fun z hz => (Finset.ext_iff.mp ht'_img z).mp (hPair_sub_t' hz)
        obtain ⟨e_sd, he_sd_tet, he_sd_X0, he_sd_img, he_sd_card⟩ :=
          hPreimage_helper hPair_sub_img hPair_Xopp
        have he_sd_card2 : e_sd.card = 2 := he_sd_card.trans hPair_card
        have he_sd_edges : e_sd ∈ surf2Edges K_sd.n (fc1SurfTris K_sd X₀_sd) :=
          hEdgeFull e_sd he_sd_card2 he_sd_X0 ⟨t_sd, ht_sd, he_sd_tet⟩
        rcases (Finset.mem_filter.mp he_sd_edges).2 with ⟨_, f_sd, hf_sd_mem, he_sub_f⟩
        let g' : Finset (Fin M_split.n) := f_sd.image emb_opp
        have hPair_sub_g' : ({u, v} : Finset (Fin M_split.n)) ⊆ g' :=
          fun z hz => Finset.image_subset_image he_sub_f ((Finset.ext_iff.mp he_sd_img z).mpr hz)
        have hu_g' : u ∈ g' := hPair_sub_g' (Finset.mem_insert_self u {v})
        have hv_g' : v ∈ g' :=
          hPair_sub_g' (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have hg'_card : g'.card = 3 :=
          (Finset.card_image_of_injective f_sd hEmbOpp_inj).trans
            (hSurfTris_basic f_sd hf_sd_mem).2
        have hg'_bdry : M_split.isBdryFace g' := hTris_isBdry f_sd hf_sd_mem
        let e₀ : Finset (Fin M_split.n) := g'.erase u
        have he₀_card : e₀.card = 2 :=
          (Finset.card_erase_of_mem hu_g').trans (congrArg (· - 1) hg'_card)
        have hu_not_e₀ : u ∉ e₀ := Finset.notMem_erase u g'
        have hIns_e₀ : insert u e₀ = g' := Finset.insert_erase hu_g'
        have he₀_bdry : e₀ ∈ surf2BdryEdges M_split.n L_u :=
          (hBdryLk_raw e₀).mpr
            ⟨he₀_card, hu_not_e₀, (iff_of_eq (congrArg M_split.isBdryFace hIns_e₀)).mpr hg'_bdry⟩
        exact ⟨e₀, he₀_bdry, Finset.mem_erase.mpr ⟨hvu, hv_g'⟩⟩

    exact ⟨hu_Xopp, ⟨f'_0, hf'_0_mem, hu_f'_0⟩,
      hDisk_Lu, hNoAll_Lu, hBdryLk_iff, hEdge_chordless, hVert_chordless⟩

  exact ⟨hCsd_sub, hEmbOpp_inj, hDisj_opp_side, hTris_nodup, hTets_nodup,
    hTet_props, hTris_props, hMax_act, hSector_sort, hLkPkg⟩

