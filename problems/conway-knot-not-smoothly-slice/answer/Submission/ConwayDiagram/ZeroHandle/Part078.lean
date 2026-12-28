import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06
import Submission.ConwayDiagram.ZeroHandle.Part077

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1spg_eq_mode1_post_step : FC1SPGStellarShellSpec →
    FC1SPGEqSurf2PatchSpec →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K X₀' : Finset (Fin K.n))
      (σ_side' : Fin K.n → ℤ)
      (W_loop' : List (Fin K.n))
      (ι_ref : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (X₀_ref C_star_ref : Finset (Fin K.n)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' W_loop' →
      (∀ w : Fin K.n → ℝ, ι_K w = ι₁ (ι_ref w)) →
      FC1SPGDecompWithWitness K₁ X₀₁ C_star K X₀' ι_ref X₀_ref C_star_ref →
      ∃ (K_plus : ZHCombMan3)
        (ι_K_plus : (Fin K_plus.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K_plus X₀'_plus : Finset (Fin K_plus.n))
        (σ_side'_plus : Fin K_plus.n → ℤ)
        (W_loop'_plus : List (Fin K_plus.n))
        (ι_ref_plus : (Fin K_plus.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref_plus C_star_ref_plus : Finset (Fin K_plus.n)),
        IsFC1SliceState W₁₁ t₀ K_plus ι_K_plus f_minus_K_plus X₀'_plus σ_side'_plus W_loop'_plus ∧
        (∀ w : Fin K_plus.n → ℝ, ι_K_plus w = ι₁ (ι_ref_plus w)) ∧
        FC1SPGDecompWithWitness K₁ X₀₁ C_star K_plus X₀'_plus ι_ref_plus X₀_ref_plus C_star_ref_plus ∧
        X₀'_plus.card = X₀'.card + 1 ∧
        X₀_ref_plus.card = X₀_ref.card :=
by
  intro hShellSpec hPatchSpec
    W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K ι_K f_minus_K X₀' σ_side' W_loop' ι_ref X₀_ref C_star_ref
    _hState₁ hState hFac hDecomp
  rcases hState with
    ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
     hClosed_X₀', hVerts_X₀', hNoFullTet_X₀', hNoChord_X₀', hDisjBdry_X₀',
     hSigZero, hSigPM, hSigNoMix, hTwoSided, hWalkLen, hWalkEdges, hWalkCross⟩
  have hShell : IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K :=
    ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
  rcases hDecomp with
    ⟨hC_star, hInj_ref, hImg_ref, hC_star_ref,
     tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
     R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
     hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9, hD10, hD11, hD12, hD13, hD14⟩
  let byst : Finset (Finset (Fin K.n)) := (fc1SurfComps K X₀_ref).erase C_star_ref
  let postComps : Finset (Finset (Fin K.n)) :=
    (fc1SurfComps K X₀').filter (fun C' => C' ∉ byst)
  let tris_pre : List (Finset (Fin K.n)) :=
    (fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
  let tris_post : List (Finset (Fin K.n)) :=
    (fc1SurfTris K X₀').filter (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
  rcases hD14 with
    ⟨hRem_ne, hPatch_Dneg, hPatch_Dpos, hPatch_AL, hPatch_AR,
     hPerm_pre, hPerm_post, hDisj_D,
     hRneg_ne, hRpos_ne, hDisj_R, hCard_Rneg, hCard_Rpos, hDisj_Rverts,
     hInterV_A, hInterV_D, hInterE_A, hInterE_D, hSub_Rneg, hSub_Rpos,
     hI1_ne, hI2_ne, hDisj_I, hDisj_Iverts, hCard_I1, hCard_I2,
     hInterV_ALR, hInterE_ALR, hDisj_ALR_tris,
     hCont_gneg, hEnds_gneg, hMaps_gneg, hEss_gneg,
     hCont_gpos, hEnds_gpos, hMaps_gpos, hEss_gpos,
     hRetr_neg, hRetr_pos⟩
  obtain ⟨f_post, hf_post_Dneg, hf_post_iso⟩ := hD12
  have hf_post_in_post : f_post ∈ tris_post :=
    hPerm_post.mem_iff.mpr
      (List.mem_append_right _ (List.mem_append_left _ hf_post_Dneg))
  have hf_post_surf : f_post ∈ fc1SurfTris K X₀' :=
    (List.mem_filter.mp hf_post_in_post).1
  have hf_post_unpack :
      f_post ⊆ X₀' ∧ f_post.card = 3 ∧ ∃ t ∈ K.tets, f_post ⊆ zhTetFinset t := by
    rcases List.mem_filter.mp hf_post_surf with ⟨hmem_pow, hdec⟩
    rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hmem_pow) with ⟨hsub, hcard⟩
    exact ⟨hsub, hcard, of_decide_eq_true hdec⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hf_post_unpack.2.1
  have hca : c ≠ a := hac.symm
  let f₀ : Finset (Fin K.n) := {a, b, c}
  have hf₀_sub_X₀' : f₀ ⊆ X₀' := hf_post_unpack.1
  have hf₀_card : f₀.card = 3 := hf_post_unpack.2.1
  have hf₀_tet : ∃ t ∈ K.tets, f₀ ⊆ zhTetFinset t := hf_post_unpack.2.2
  have ha_in_f₀ : a ∈ f₀ := by simp [f₀]
  have hb_in_f₀ : b ∈ f₀ := by simp [f₀]
  have hc_in_f₀ : c ∈ f₀ := by simp [f₀]
  have hf₀_no_bdry :
      ∀ t ∈ K.tets, f₀ ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
    intro t ht hsub
    have hne : (zhTetFinset t ∩ X₀').Nonempty :=
      ⟨a, Finset.mem_inter.mpr ⟨hsub ha_in_f₀, hf₀_sub_X₀' ha_in_f₀⟩⟩
    exact (hDisjBdry_X₀' t ht hne).2
  have hf₀_disj_ref :
      ∀ t ∈ K.tets, f₀ ⊆ zhTetFinset t → Disjoint (zhTetFinset t) X₀_ref := by
    intro t ht hsub
    have hne : (zhTetFinset t ∩ f₀).Nonempty :=
      ⟨a, Finset.mem_inter.mpr ⟨hsub ha_in_f₀, ha_in_f₀⟩⟩
    have hD := hf_post_iso t ht hne
    exact Disjoint.mono_right
      (Finset.subset_union_left.trans Finset.subset_union_left) hD
  have ha_not_X₀_ref : a ∉ X₀_ref := by
    rcases hf₀_tet with ⟨t, ht, hsub⟩
    exact Finset.disjoint_left.mp (hf₀_disj_ref t ht hsub) (hsub ha_in_f₀)
  
  let K_plus : ZHCombMan3 := { n := K.n + 1, tets := (fc1spgStellarTri K a b c).tets }
  let π_step : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1spgPiStep a b c
  let σ_step : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ) := fc1spgSigmaStep a b c
  let v_last : Fin (K.n + 1) := Fin.last K.n
  let imgE : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
  have hInjCast : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
    Fin.castSucc_injective K.n
  have hInjImgE : Function.Injective imgE := Finset.image_injective hInjCast
  let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
  let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
  let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
  let X₀'_plus : Finset (Fin (K.n + 1)) := insert v_last (imgE X₀')
  let f_minus_K_plus : Finset (Fin (K.n + 1)) := imgE f_minus_K
  let σ_side'_plus : Fin (K.n + 1) → ℤ := @Fin.snoc K.n (fun _ => ℤ) σ_side' 0
  have hSigLast : σ_side'_plus v_last = 0 :=
    @Fin.snoc_last K.n (fun _ => ℤ) 0 σ_side'
  have hSigCast : ∀ v : Fin K.n, σ_side'_plus (Fin.castSucc v) = σ_side' v :=
    fun v => @Fin.snoc_castSucc K.n (fun _ => ℤ) 0 σ_side' v
  let W_loop'_plus : List (Fin (K.n + 1)) := W_loop'.map Fin.castSucc
  let ι_K_plus : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K.comp π_step
  let ι_ref_plus : (Fin (K.n + 1) → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := ι_ref.comp π_step
  let X₀_ref_plus : Finset (Fin (K.n + 1)) := imgE X₀_ref
  let C_star_ref_plus : Finset (Fin (K.n + 1)) := imgE C_star_ref
  obtain ⟨hS1, hS2_raw, hS3_raw, hS4_raw, hS5_raw, _hS6, _hS7, hS8a, _hS8b, hS9,
          hS10a_raw, hS10b_raw, hS10c_raw, hS11_raw, _hS12, _hS13a, _hS13b⟩ :=
    hShellSpec W₁₁ t₀ K ι_K f_minus_K a b c hShell hab hbc hca hf₀_tet hf₀_no_bdry
  have hS2 : ∀ s_plus : Finset (Fin (K.n + 1)),
      (∃ t_plus ∈ K_plus.tets, zhTetFinset t_plus = s_plus) ↔
        ((∃ t ∈ K.tets, ¬ (f₀ ⊆ zhTetFinset t) ∧ s_plus = imgE (zhTetFinset t)) ∨
         (∃ t ∈ K.tets, f₀ ⊆ zhTetFinset t ∧
            (s_plus = insert v_last (imgE (zhTetFinset t \ {a})) ∨
             s_plus = insert v_last (imgE (zhTetFinset t \ {b})) ∨
             s_plus = insert v_last (imgE (zhTetFinset t \ {c}))))) := hS2_raw
  have hS3 : IsFC1iManifoldShell W₁₁ t₀ K_plus ι_K_plus f_minus_K_plus := hS3_raw
  have hS4 : ∀ f_plus : Finset (Fin (K.n + 1)),
      K_plus.isBdryFace f_plus ↔ ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = imgE f :=
    hS4_raw
  have hS5 : ∀ e : Finset (Fin K.n), e.card ≤ 2 → (∃ t ∈ K.tets, e ⊆ zhTetFinset t) →
      ∃ t_plus ∈ K_plus.tets, imgE e ⊆ zhTetFinset t_plus := hS5_raw
  have hS10a : Set.MapsTo π_step K_plus.carrier K.carrier := hS10a_raw
  have hS10b : Set.MapsTo σ_step K.carrier K_plus.carrier := hS10b_raw
  have hS10c : ∀ w ∈ K_plus.carrier, σ_step (π_step w) = w := hS10c_raw
  have hS11 : ∀ t_plus ∈ K_plus.tets, ∃ t ∈ K.tets,
      ((f₀ ⊆ zhTetFinset t ∧ v_last ∈ zhTetFinset t_plus) ∨
       (¬ (f₀ ⊆ zhTetFinset t) ∧ zhTetFinset t_plus = imgE (zhTetFinset t))) ∧
      π_step '' zhSimplexCarrier (K.n + 1) (zhTetFinset t_plus) ⊆
        zhSimplexCarrier K.n (zhTetFinset t) := hS11_raw
  obtain ⟨t₁, ht₁_mem, t₂, ht₂_mem, u₁, u₂, _ht12_ne, _hu12_ne,
          hu₁_not_f₀, hu₂_not_f₀, ht₁_eq, ht₂_eq, hStarTets⟩ := hS1
  have hu_not_X₀' : ∀ {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n} {u : Fin K.n},
      t ∈ K.tets → zhTetFinset t = insert u f₀ → u ∉ X₀' := by
    intro t u ht hteq hu_in
    apply hNoFullTet_X₀' t ht
    rw [hteq]
    exact Finset.insert_subset_iff.mpr ⟨hu_in, hf₀_sub_X₀'⟩
  have hu₁_not_X₀' : u₁ ∉ X₀' := hu_not_X₀' ht₁_mem ht₁_eq
  have hu₂_not_X₀' : u₂ ∉ X₀' := hu_not_X₀' ht₂_mem ht₂_eq
  have hv_last_not_imgE : ∀ s : Finset (Fin K.n), v_last ∉ imgE s := by
    intro s hmem
    rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  have hCast_mem_imgE : ∀ {x : Fin K.n} {s : Finset (Fin K.n)},
      Fin.castSucc x ∈ imgE s ↔ x ∈ s := by
    intro x s
    simp only [imgE, Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
  have hCast_mem_X₀'p : ∀ x : Fin K.n, Fin.castSucc x ∈ X₀'_plus ↔ x ∈ X₀' := by
    intro x
    simp only [X₀'_plus, v_last, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
      hCast_mem_imgE]
  
  have hCard_X₀'_plus : X₀'_plus.card = X₀'.card + 1 := by
    dsimp only [X₀'_plus]
    rw [Finset.card_insert_of_notMem (hv_last_not_imgE X₀'),
        Finset.card_image_of_injective X₀' hInjCast]
  have hCard_X₀_ref_plus : X₀_ref_plus.card = X₀_ref.card :=
    Finset.card_image_of_injective X₀_ref hInjCast
  
  have hSubTet_c : ∀ {u : Fin K.n}, u ∉ f₀ →
      insert v_last (imgE (insert u f₀ \ {c})) = insert (Fin.castSucc u) f₁ := by
    intro u hu
    have huc : u ≠ c := fun h => hu (by simp [f₀, h])
    ext w
    simp only [imgE, f₀, f₁, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨y, ⟨rfl | rfl | rfl | rfl, hyc⟩, rfl⟩)
      · right; left; rfl
      · left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
      · exact False.elim (hyc rfl)
    · rintro (rfl | rfl | rfl | rfl)
      · right; exact ⟨u, ⟨Or.inl rfl, huc⟩, rfl⟩
      · left; rfl
      · right; exact ⟨a, ⟨Or.inr (Or.inl rfl), hac⟩, rfl⟩
      · right; exact ⟨b, ⟨Or.inr (Or.inr (Or.inl rfl)), hbc⟩, rfl⟩
  have hSubTet_a : ∀ {u : Fin K.n}, u ∉ f₀ →
      insert v_last (imgE (insert u f₀ \ {a})) = insert (Fin.castSucc u) f₂ := by
    intro u hu
    have hua : u ≠ a := fun h => hu (by simp [f₀, h])
    ext w
    simp only [imgE, f₀, f₂, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨y, ⟨rfl | rfl | rfl | rfl, hya⟩, rfl⟩)
      · right; left; rfl
      · left; rfl
      · exact False.elim (hya rfl)
      · right; right; left; rfl
      · right; right; right; rfl
    · rintro (rfl | rfl | rfl | rfl)
      · right; exact ⟨u, ⟨Or.inl rfl, hua⟩, rfl⟩
      · left; rfl
      · right; exact ⟨b, ⟨Or.inr (Or.inr (Or.inl rfl)), hab.symm⟩, rfl⟩
      · right; exact ⟨c, ⟨Or.inr (Or.inr (Or.inr rfl)), hca⟩, rfl⟩
  have hSubTet_b : ∀ {u : Fin K.n}, u ∉ f₀ →
      insert v_last (imgE (insert u f₀ \ {b})) = insert (Fin.castSucc u) f₃ := by
    intro u hu
    have hub : u ≠ b := fun h => hu (by simp [f₀, h])
    ext w
    simp only [imgE, f₀, f₃, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro (rfl | ⟨y, ⟨rfl | rfl | rfl | rfl, hyb⟩, rfl⟩)
      · right; left; rfl
      · left; rfl
      · right; right; right; rfl
      · exact False.elim (hyb rfl)
      · right; right; left; rfl
    · rintro (rfl | rfl | rfl | rfl)
      · right; exact ⟨u, ⟨Or.inl rfl, hub⟩, rfl⟩
      · left; rfl
      · right; exact ⟨c, ⟨Or.inr (Or.inr (Or.inr rfl)), hbc.symm⟩, rfl⟩
      · right; exact ⟨a, ⟨Or.inr (Or.inl rfl), hab⟩, rfl⟩
  have hf₁_card : f₁.card = 3 := by
    dsimp only [f₁]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.castSucc_inj, hab]
    · simp [v_last, (Fin.castSucc_ne_last _).symm]
  have hf₂_card : f₂.card = 3 := by
    dsimp only [f₂]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.castSucc_inj, hbc]
    · simp [v_last, (Fin.castSucc_ne_last _).symm]
  have hf₃_card : f₃.card = 3 := by
    dsimp only [f₃]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.castSucc_inj, hca]
    · simp [v_last, (Fin.castSucc_ne_last _).symm]
  have hf₁_sub_X₀'p : f₁ ⊆ X₀'_plus := by
    intro w hw
    simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact (hCast_mem_X₀'p a).mpr (hf₀_sub_X₀' ha_in_f₀)
    · exact (hCast_mem_X₀'p b).mpr (hf₀_sub_X₀' hb_in_f₀)
  have hf₂_sub_X₀'p : f₂ ⊆ X₀'_plus := by
    intro w hw
    simp only [f₂, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact (hCast_mem_X₀'p b).mpr (hf₀_sub_X₀' hb_in_f₀)
    · exact (hCast_mem_X₀'p c).mpr (hf₀_sub_X₀' hc_in_f₀)
  have hf₃_sub_X₀'p : f₃ ⊆ X₀'_plus := by
    intro w hw
    simp only [f₃, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact (hCast_mem_X₀'p c).mpr (hf₀_sub_X₀' hc_in_f₀)
    · exact (hCast_mem_X₀'p a).mpr (hf₀_sub_X₀' ha_in_f₀)
  have hf123_nodup : ([f₁, f₂, f₃] : List (Finset (Fin (K.n + 1)))).Nodup := by
    have h12 : f₁ ≠ f₂ := by
      intro h
      have hm : Fin.castSucc a ∈ f₂ := h ▸ (by simp [f₁])
      simp [f₂, v_last, Fin.castSucc_ne_last, Fin.castSucc_inj, hab, hac] at hm
    have h13 : f₁ ≠ f₃ := by
      intro h
      have hm : Fin.castSucc b ∈ f₃ := h ▸ (by simp [f₁])
      simp [f₃, v_last, Fin.castSucc_ne_last, Fin.castSucc_inj, hbc, hab.symm] at hm
    have h23 : f₂ ≠ f₃ := by
      intro h
      have hm : Fin.castSucc b ∈ f₃ := h ▸ (by simp [f₂])
      simp [f₃, v_last, Fin.castSucc_ne_last, Fin.castSucc_inj, hbc, hab.symm] at hm
    simp [h12, h13, h23]
  
  have hSingleMem : ∀ {m : ℕ} {s : Finset (Fin m)} {v : Fin m},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin m → ℝ) ∈ zhSimplexCarrier m s := by
    intro m s v hvs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro j _ hj; simp [hj]
      · intro hv; exact False.elim (hv (Finset.mem_univ v))
    · have hne : i ≠ v := fun h => hi (h ▸ hvs)
      simp [hne]
  have hPullVert : ∀ {s_plus : Finset (Fin (K.n + 1))} {s : Finset (Fin K.n)} {v : Fin K.n},
      π_step '' zhSimplexCarrier (K.n + 1) s_plus ⊆ zhSimplexCarrier K.n s →
      Fin.castSucc v ∈ s_plus → v ∈ s := by
    intro s_plus s v hSub hv_in
    have h1 : π_step (Pi.single (Fin.castSucc v) 1) ∈ zhSimplexCarrier K.n s :=
      hSub ⟨Pi.single (Fin.castSucc v) 1, hSingleMem hv_in, rfl⟩
    rw [hS8a v] at h1
    by_contra hnv
    have h0 : (Pi.single v (1 : ℝ) : Fin K.n → ℝ) v = 0 := h1.2.2 v hnv
    simp at h0
  
  have hNodup_surf_K : (fc1SurfTris K X₀').Nodup :=
    (Finset.nodup_toList _).filter _
  have hNodup_surf_Kp : (fc1SurfTris K_plus X₀'_plus).Nodup :=
    (Finset.nodup_toList _).filter _
  have hPerm_post_all :
      List.Perm (fc1SurfTris K_plus X₀'_plus)
        ((((fc1SurfTris K X₀').erase f₀).map imgE) ++ [f₁, f₂, f₃]) := by
    have hNodup_rhs : ((((fc1SurfTris K X₀').erase f₀).map imgE) ++ [f₁, f₂, f₃]).Nodup := by
      rw [List.nodup_append]
      refine ⟨(hNodup_surf_K.erase f₀).map hInjImgE, hf123_nodup, ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨g, _, rfl⟩
      have hv_in : v_last ∈ y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp [f₁, f₂, f₃]
      exact hv_last_not_imgE g (hxy ▸ hv_in)
    rw [List.perm_ext_iff_of_nodup hNodup_surf_Kp hNodup_rhs]
    intro s_p
    constructor
    · intro hs_p
      rcases List.mem_filter.mp hs_p with ⟨hmem_pow, hdec_tet⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hmem_pow) with ⟨hs_sub, hs_card⟩
      rcases of_decide_eq_true hdec_tet with ⟨t_p, ht_p, hs_sub_tp⟩
      have hTetCases := (hS2 (zhTetFinset t_p)).mp ⟨t_p, ht_p, rfl⟩
      rcases hTetCases with ⟨t, ht, hnot_f₀, htp_eq⟩ | ⟨t, ht, hf₀_sub_t, htp_cases⟩
      · 
        rw [htp_eq] at hs_sub_tp
        rcases Finset.subset_image_iff.mp hs_sub_tp with ⟨g, hg_sub_t, rfl⟩
        have hvl_not : v_last ∉ imgE g := hv_last_not_imgE g
        have hg_sub_imgX : imgE g ⊆ imgE X₀' := by
          intro w hw
          rcases Finset.mem_insert.mp (hs_sub hw) with rfl | hw'
          · exact False.elim (hvl_not hw)
          · exact hw'
        have hg_sub_X : g ⊆ X₀' := (Finset.image_subset_image_iff hInjCast).mp hg_sub_imgX
        have hg_card : g.card = 3 := by
          simpa only [imgE, Finset.card_image_of_injective g hInjCast] using hs_card
        have hg_surf : g ∈ fc1SurfTris K X₀' := by
          unfold fc1SurfTris
          rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
          exact ⟨⟨hg_sub_X, hg_card⟩, decide_eq_true ⟨t, ht, hg_sub_t⟩⟩
        have hg_ne : g ≠ f₀ := fun h => hnot_f₀ (h ▸ hg_sub_t)
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨g, (hNodup_surf_K.mem_erase_iff).mpr ⟨hg_ne, hg_surf⟩, rfl⟩)
      · 
        have ht12 : (t = t₁ ∨ t = t₂) := (hStarTets t ht).mp hf₀_sub_t
        have hExU : ∃ u : Fin K.n, u ∉ f₀ ∧ u ∉ X₀' ∧ zhTetFinset t = insert u f₀ := by
          rcases ht12 with rfl | rfl
          · exact ⟨u₁, hu₁_not_f₀, hu₁_not_X₀', ht₁_eq⟩
          · exact ⟨u₂, hu₂_not_f₀, hu₂_not_X₀', ht₂_eq⟩
        rcases hExU with ⟨u, hu_nf₀, hu_nX, ht_eq_u⟩
        have hu_nXp : Fin.castSucc u ∉ X₀'_plus := fun hm => hu_nX ((hCast_mem_X₀'p u).mp hm)
        apply List.mem_append_right
        rcases htp_cases with h_a | h_b | h_c
        · rw [ht_eq_u, hSubTet_a hu_nf₀] at h_a
          rw [h_a] at hs_sub_tp
          have hs_sub_f₂ : s_p ⊆ f₂ := by
            intro w hw
            rcases Finset.mem_insert.mp (hs_sub_tp hw) with rfl | hwf₂
            · exact False.elim (hu_nXp (hs_sub hw))
            · exact hwf₂
          have heq : s_p = f₂ := Finset.eq_of_subset_of_card_le hs_sub_f₂ (by omega)
          simp [heq]
        · rw [ht_eq_u, hSubTet_b hu_nf₀] at h_b
          rw [h_b] at hs_sub_tp
          have hs_sub_f₃ : s_p ⊆ f₃ := by
            intro w hw
            rcases Finset.mem_insert.mp (hs_sub_tp hw) with rfl | hwf₃
            · exact False.elim (hu_nXp (hs_sub hw))
            · exact hwf₃
          have heq : s_p = f₃ := Finset.eq_of_subset_of_card_le hs_sub_f₃ (by omega)
          simp [heq]
        · rw [ht_eq_u, hSubTet_c hu_nf₀] at h_c
          rw [h_c] at hs_sub_tp
          have hs_sub_f₁ : s_p ⊆ f₁ := by
            intro w hw
            rcases Finset.mem_insert.mp (hs_sub_tp hw) with rfl | hwf₁
            · exact False.elim (hu_nXp (hs_sub hw))
            · exact hwf₁
          have heq : s_p = f₁ := Finset.eq_of_subset_of_card_le hs_sub_f₁ (by omega)
          simp [heq]
    · intro hrhs
      rcases List.mem_append.mp hrhs with hmap | hf123
      · rcases List.mem_map.mp hmap with ⟨g, hg_er, rfl⟩
        rcases (hNodup_surf_K.mem_erase_iff).mp hg_er with ⟨hg_ne, hg_surf⟩
        rcases List.mem_filter.mp hg_surf with ⟨hg_pow, hg_dec⟩
        rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hg_pow) with ⟨hg_sub_X, hg_card⟩
        rcases of_decide_eq_true hg_dec with ⟨t, ht, hg_sub_t⟩
        have hnot_f₀ : ¬ (f₀ ⊆ zhTetFinset t) := by
          intro hf₀_t
          rcases (hStarTets t ht).mp hf₀_t with rfl | rfl
          · have hg_f₀ : g ⊆ f₀ := by
              intro x hx
              have hxt := hg_sub_t hx
              rw [ht₁_eq] at hxt
              rcases Finset.mem_insert.mp hxt with rfl | hxf₀
              · exact False.elim (hu₁_not_X₀' (hg_sub_X hx))
              · exact hxf₀
            exact hg_ne (Finset.eq_of_subset_of_card_le hg_f₀ (by omega))
          · have hg_f₀ : g ⊆ f₀ := by
              intro x hx
              have hxt := hg_sub_t hx
              rw [ht₂_eq] at hxt
              rcases Finset.mem_insert.mp hxt with rfl | hxf₀
              · exact False.elim (hu₂_not_X₀' (hg_sub_X hx))
              · exact hxf₀
            exact hg_ne (Finset.eq_of_subset_of_card_le hg_f₀ (by omega))
        obtain ⟨t_p, ht_p, htp_eq⟩ :=
          (hS2 (imgE (zhTetFinset t))).mpr (Or.inl ⟨t, ht, hnot_f₀, rfl⟩)
        unfold fc1SurfTris
        rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
        refine ⟨⟨?_, Finset.card_image_of_injective g hInjCast ▸ hg_card⟩,
          decide_eq_true ⟨t_p, ht_p, htp_eq ▸ Finset.image_subset_image hg_sub_t⟩⟩
        exact (Finset.image_subset_image hg_sub_X).trans (Finset.subset_insert _ _)
      · have hf₀_t₁ : f₀ ⊆ zhTetFinset t₁ := by rw [ht₁_eq]; exact Finset.subset_insert _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf123
        rcases hf123 with rfl | rfl | rfl
        · obtain ⟨t_p, ht_p, htp_eq⟩ :=
            (hS2 (insert v_last (imgE (zhTetFinset t₁ \ {c})))).mpr
              (Or.inr ⟨t₁, ht₁_mem, hf₀_t₁, Or.inr (Or.inr rfl)⟩)
          rw [ht₁_eq, hSubTet_c hu₁_not_f₀] at htp_eq
          unfold fc1SurfTris
          rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
          exact ⟨⟨hf₁_sub_X₀'p, hf₁_card⟩,
            decide_eq_true ⟨t_p, ht_p, htp_eq ▸ Finset.subset_insert _ _⟩⟩
        · obtain ⟨t_p, ht_p, htp_eq⟩ :=
            (hS2 (insert v_last (imgE (zhTetFinset t₁ \ {a})))).mpr
              (Or.inr ⟨t₁, ht₁_mem, hf₀_t₁, Or.inl rfl⟩)
          rw [ht₁_eq, hSubTet_a hu₁_not_f₀] at htp_eq
          unfold fc1SurfTris
          rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
          exact ⟨⟨hf₂_sub_X₀'p, hf₂_card⟩,
            decide_eq_true ⟨t_p, ht_p, htp_eq ▸ Finset.subset_insert _ _⟩⟩
        · obtain ⟨t_p, ht_p, htp_eq⟩ :=
            (hS2 (insert v_last (imgE (zhTetFinset t₁ \ {b})))).mpr
              (Or.inr ⟨t₁, ht₁_mem, hf₀_t₁, Or.inr (Or.inl rfl)⟩)
          rw [ht₁_eq, hSubTet_b hu₁_not_f₀] at htp_eq
          unfold fc1SurfTris
          rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
          exact ⟨⟨hf₃_sub_X₀'p, hf₃_card⟩,
            decide_eq_true ⟨t_p, ht_p, htp_eq ▸ Finset.subset_insert _ _⟩⟩
  
  have hSurf2_post :=
    hPatchSpec.2.1 K.n a b c (fc1SurfTris K X₀') (fc1SurfTris K_plus X₀'_plus)
      hab hbc hca hf_post_surf hNodup_surf_K hPerm_post_all
  have hClosed_X₀'p : IsClosedCombSurf2 K_plus.n (fc1SurfTris K_plus X₀'_plus) :=
    hSurf2_post.2.2.2.1 hClosed_X₀'
  have hVerts_X₀'p : surf2Verts K_plus.n (fc1SurfTris K_plus X₀'_plus) = X₀'_plus := by
    change surf2Verts (K.n + 1) (fc1SurfTris K_plus X₀'_plus) = X₀'_plus
    rw [hSurf2_post.1, hVerts_X₀']
  
  have hNoFullTet_X₀'p : ∀ t_p ∈ K_plus.tets, ¬ (zhTetFinset t_p ⊆ X₀'_plus) := by
    intro t_p ht_p hsub
    rcases (hS2 (zhTetFinset t_p)).mp ⟨t_p, ht_p, rfl⟩ with
      ⟨t, ht, _, htp_eq⟩ | ⟨t, ht, hf₀_t, htp_cases⟩
    · rw [htp_eq] at hsub
      apply hNoFullTet_X₀' t ht
      intro v hv
      exact (hCast_mem_X₀'p v).mp (hsub (Finset.mem_image_of_mem _ hv))
    · rcases (hStarTets t ht).mp hf₀_t with rfl | rfl
      · rcases htp_cases with h_a | h_b | h_c
        · rw [ht₁_eq, hSubTet_a hu₁_not_f₀] at h_a
          exact hu₁_not_X₀' ((hCast_mem_X₀'p u₁).mp (hsub (h_a ▸ Finset.mem_insert_self _ _)))
        · rw [ht₁_eq, hSubTet_b hu₁_not_f₀] at h_b
          exact hu₁_not_X₀' ((hCast_mem_X₀'p u₁).mp (hsub (h_b ▸ Finset.mem_insert_self _ _)))
        · rw [ht₁_eq, hSubTet_c hu₁_not_f₀] at h_c
          exact hu₁_not_X₀' ((hCast_mem_X₀'p u₁).mp (hsub (h_c ▸ Finset.mem_insert_self _ _)))
      · rcases htp_cases with h_a | h_b | h_c
        · rw [ht₂_eq, hSubTet_a hu₂_not_f₀] at h_a
          exact hu₂_not_X₀' ((hCast_mem_X₀'p u₂).mp (hsub (h_a ▸ Finset.mem_insert_self _ _)))
        · rw [ht₂_eq, hSubTet_b hu₂_not_f₀] at h_b
          exact hu₂_not_X₀' ((hCast_mem_X₀'p u₂).mp (hsub (h_b ▸ Finset.mem_insert_self _ _)))
        · rw [ht₂_eq, hSubTet_c hu₂_not_f₀] at h_c
          exact hu₂_not_X₀' ((hCast_mem_X₀'p u₂).mp (hsub (h_c ▸ Finset.mem_insert_self _ _)))
  
  have hTetPull_X₀' : ∀ t_p ∈ K_plus.tets,
      (zhTetFinset t_p ∩ X₀'_plus).Nonempty →
      ∃ t ∈ K.tets, (zhTetFinset t ∩ X₀').Nonempty ∧
        π_step '' zhSimplexCarrier (K.n + 1) (zhTetFinset t_p) ⊆
          zhSimplexCarrier K.n (zhTetFinset t) ∧
        (∀ v : Fin K.n, Fin.castSucc v ∈ zhTetFinset t_p → v ∈ zhTetFinset t) := by
    intro t_p ht_p hne_p
    obtain ⟨t, ht, hBr, hCarrSub⟩ := hS11 t_p ht_p
    refine ⟨t, ht, ?_, hCarrSub, fun v hv => hPullVert hCarrSub hv⟩
    rcases hBr with ⟨hf₀_t, _⟩ | ⟨_, htp_eq⟩
    · exact ⟨a, Finset.mem_inter.mpr ⟨hf₀_t ha_in_f₀, hf₀_sub_X₀' ha_in_f₀⟩⟩
    · rcases hne_p with ⟨w, hw⟩
      rcases Finset.mem_inter.mp hw with ⟨hw_t, hw_X⟩
      rw [htp_eq] at hw_t
      rcases Finset.mem_image.mp hw_t with ⟨v, hv_t, rfl⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hv_t, (hCast_mem_X₀'p v).mp hw_X⟩⟩
  have hNoChord_X₀'p :
      ∀ e_p : Finset (Fin K_plus.n), e_p.card = 2 → e_p ⊆ X₀'_plus →
        (∃ t_p ∈ K_plus.tets, e_p ⊆ zhTetFinset t_p) →
        e_p ∈ surf2Edges K_plus.n (fc1SurfTris K_plus X₀'_plus) := by
    intro e_p he_card he_sub ⟨t_p, ht_p, he_tp⟩
    change e_p ∈ surf2Edges (K.n + 1) (fc1SurfTris K_plus X₀'_plus)
    rw [hSurf2_post.2.1]
    by_cases hvl : v_last ∈ e_p
    · rcases (hS2 (zhTetFinset t_p)).mp ⟨t_p, ht_p, rfl⟩ with
        ⟨t, _, _, htp_eq⟩ | ⟨t, ht, hf₀_t, htp_cases⟩
      · exact False.elim (hv_last_not_imgE (zhTetFinset t) (htp_eq ▸ he_tp hvl))
      · have he_sub_abc : e_p ⊆ insert v_last (imgE f₀) := by
          have hExU : ∃ u : Fin K.n, u ∉ f₀ ∧ u ∉ X₀' ∧ zhTetFinset t = insert u f₀ := by
            rcases (hStarTets t ht).mp hf₀_t with rfl | rfl
            · exact ⟨u₁, hu₁_not_f₀, hu₁_not_X₀', ht₁_eq⟩
            · exact ⟨u₂, hu₂_not_f₀, hu₂_not_X₀', ht₂_eq⟩
          rcases hExU with ⟨u, hu_nf₀, hu_nX, ht_eq_u⟩
          have hu_nXp : Fin.castSucc u ∉ X₀'_plus :=
            fun hm => hu_nX ((hCast_mem_X₀'p u).mp hm)
          intro w hw
          have hwt := he_tp hw
          have hwX := he_sub hw
          rcases htp_cases with h_a | h_b | h_c
          · rw [ht_eq_u, hSubTet_a hu_nf₀] at h_a
            rw [h_a] at hwt
            rcases Finset.mem_insert.mp hwt with rfl | hwf₂
            · exact False.elim (hu_nXp hwX)
            · simp only [f₂, Finset.mem_insert, Finset.mem_singleton] at hwf₂
              rcases hwf₂ with rfl | rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb_in_f₀)
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc_in_f₀)
          · rw [ht_eq_u, hSubTet_b hu_nf₀] at h_b
            rw [h_b] at hwt
            rcases Finset.mem_insert.mp hwt with rfl | hwf₃
            · exact False.elim (hu_nXp hwX)
            · simp only [f₃, Finset.mem_insert, Finset.mem_singleton] at hwf₃
              rcases hwf₃ with rfl | rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc_in_f₀)
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha_in_f₀)
          · rw [ht_eq_u, hSubTet_c hu_nf₀] at h_c
            rw [h_c] at hwt
            rcases Finset.mem_insert.mp hwt with rfl | hwf₁
            · exact False.elim (hu_nXp hwX)
            · simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hwf₁
              rcases hwf₁ with rfl | rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha_in_f₀)
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb_in_f₀)
        rcases Finset.card_eq_two.mp he_card with ⟨x, y, hxy, rfl⟩
        have hspoke : ∀ z : Fin (K.n + 1), z ≠ v_last → z ∈ insert v_last (imgE f₀) →
            ({v_last, z} : Finset (Fin (K.n + 1))) ∈
              ({{v_last, Fin.castSucc a}, {v_last, Fin.castSucc b},
                {v_last, Fin.castSucc c}} : Finset (Finset (Fin (K.n + 1)))) := by
          intro z hzne hzmem
          rcases Finset.mem_insert.mp hzmem with rfl | hzimg
          · exact False.elim (hzne rfl)
          · rcases Finset.mem_image.mp hzimg with ⟨q, hqf₀, rfl⟩
            simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hqf₀
            rcases hqf₀ with rfl | rfl | rfl <;> simp
        apply Finset.mem_union_right
        rcases Finset.mem_insert.mp hvl with hx_eq | hy_mem
        · have hx : x = v_last := hx_eq.symm
          subst hx
          exact hspoke y hxy.symm (he_sub_abc (by simp))
        · have hy : y = v_last := (Finset.mem_singleton.mp hy_mem).symm
          subst hy
          rw [Finset.pair_comm x v_last]
          exact hspoke x hxy (he_sub_abc (by simp))
    · have he_sub_img : e_p ⊆ imgE X₀' := by
        intro w hw
        rcases Finset.mem_insert.mp (he_sub hw) with rfl | hw'
        · exact False.elim (hvl hw)
        · exact hw'
      rcases Finset.subset_image_iff.mp he_sub_img with ⟨e, he_X, rfl⟩
      have he_c2 : e.card = 2 := by
        simpa only [imgE, Finset.card_image_of_injective e hInjCast] using he_card
      obtain ⟨t, ht, _, hCarrSub⟩ := hS11 t_p ht_p
      have he_sub_t : e ⊆ zhTetFinset t := fun v hv =>
        hPullVert hCarrSub (he_tp (Finset.mem_image_of_mem _ hv))
      have he_mem := hNoChord_X₀' e he_c2 he_X ⟨t, ht, he_sub_t⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem imgE he_mem)
  have hDisjBdry_X₀'p :
      ∀ t_p ∈ K_plus.tets, (zhTetFinset t_p ∩ X₀'_plus).Nonempty →
        Disjoint (ι_K_plus '' zhSimplexCarrier K_plus.n (zhTetFinset t_p))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        ∀ v_p ∈ zhTetFinset t_p, ∀ f_bp : Finset (Fin K_plus.n),
          K_plus.isBdryFace f_bp → v_p ∉ f_bp := by
    intro t_p ht_p hne_p
    obtain ⟨t, ht, hne_t, hCarrSub, hVPull⟩ := hTetPull_X₀' t_p ht_p hne_p
    obtain ⟨hDisj_t, hBdry_t⟩ := hDisjBdry_X₀' t ht hne_t
    refine ⟨?_, ?_⟩
    · have hImgSub :
          ι_K_plus '' zhSimplexCarrier K_plus.n (zhTetFinset t_p) ⊆
            ι_K '' zhSimplexCarrier K.n (zhTetFinset t) := by
        rintro y ⟨w, hw, rfl⟩
        exact ⟨π_step w, hCarrSub ⟨w, hw, rfl⟩, rfl⟩
      exact Disjoint.mono_left hImgSub hDisj_t
    · intro v_p hvp_t f_bp hfbp hvp_fbp
      rcases (hS4 f_bp).mp hfbp with ⟨f_b, hfb, rfl⟩
      rcases Finset.mem_image.mp hvp_fbp with ⟨v, hv_fb, rfl⟩
      exact hBdry_t v (hVPull v hvp_t) f_b hfb hv_fb
  have hSigZero_p : ∀ v_p : Fin K_plus.n, σ_side'_plus v_p = 0 ↔ v_p ∈ X₀'_plus := by
    intro v_p
    refine Fin.lastCases ?_ (fun v => ?_) v_p
    · change σ_side'_plus v_last = 0 ↔ v_last ∈ X₀'_plus
      rw [hSigLast]
      simp [X₀'_plus]
    · rw [hSigCast v, hSigZero v, hCast_mem_X₀'p v]
  have hSigPM_p :
      ∀ t_p ∈ K_plus.tets, (zhTetFinset t_p ∩ X₀'_plus).Nonempty →
        ∀ v_p ∈ zhTetFinset t_p, v_p ∉ X₀'_plus →
          (σ_side'_plus v_p = -1 ∨ σ_side'_plus v_p = 1) := by
    intro t_p ht_p hne_p v_p
    obtain ⟨t, ht, hne_t, _, hVPull⟩ := hTetPull_X₀' t_p ht_p hne_p
    refine Fin.lastCases ?_ (fun v => ?_) v_p
    · intro _ hlast_nX
      exact False.elim (hlast_nX (Finset.mem_insert_self _ _))
    · intro hv_tp hv_nXp
      rw [hSigCast v]
      exact hSigPM t ht hne_t v (hVPull v hv_tp)
        (fun hvX => hv_nXp ((hCast_mem_X₀'p v).mpr hvX))
  have hSigNoMix_p :
      ∀ t_p ∈ K_plus.tets, (zhTetFinset t_p ∩ X₀'_plus).Nonempty →
        ¬ ((∃ u_p ∈ zhTetFinset t_p, σ_side'_plus u_p = -1) ∧
           (∃ w_p ∈ zhTetFinset t_p, σ_side'_plus w_p = 1)) := by
    rintro t_p ht_p hne_p ⟨⟨u_p, hup_t, hup_neg⟩, ⟨w_p, hwp_t, hwp_pos⟩⟩
    obtain ⟨t, ht, hne_t, _, hVPull⟩ := hTetPull_X₀' t_p ht_p hne_p
    have hPullSign : ∀ (z_p : Fin (K.n + 1)) (s : ℤ),
        s ≠ 0 → z_p ∈ zhTetFinset t_p → σ_side'_plus z_p = s →
        ∃ z ∈ zhTetFinset t, σ_side' z = s := by
      intro z_p s hs_ne
      refine Fin.lastCases ?_ (fun z hz_tp hz_s => ?_) z_p
      · intro _ hlast_s
        change σ_side'_plus v_last = s at hlast_s
        rw [hSigLast] at hlast_s
        exact False.elim (hs_ne hlast_s.symm)
      · rw [hSigCast z] at hz_s
        exact ⟨z, hVPull z hz_tp, hz_s⟩
    obtain ⟨u, hu_t, hu_neg⟩ := hPullSign u_p (-1) (by omega) hup_t hup_neg
    obtain ⟨w, hw_t, hw_pos⟩ := hPullSign w_p 1 (by omega) hwp_t hwp_pos
    exact hSigNoMix t ht hne_t ⟨⟨u, hu_t, hu_neg⟩, ⟨w, hw_t, hw_pos⟩⟩
  have hTwoSided_p :
      ∀ f_p ∈ fc1SurfTris K_plus X₀'_plus,
        (∃ t_neg_p ∈ K_plus.tets, f_p ⊆ zhTetFinset t_neg_p ∧
          ∀ u_p ∈ zhTetFinset t_neg_p \ f_p, σ_side'_plus u_p = -1) ∧
        (∃ t_pos_p ∈ K_plus.tets, f_p ⊆ zhTetFinset t_pos_p ∧
          ∀ u_p ∈ zhTetFinset t_pos_p \ f_p, σ_side'_plus u_p = 1) := by
    intro f_p hfp
    have hfp_rhs := hPerm_post_all.mem_iff.mp hfp
    rcases List.mem_append.mp hfp_rhs with hmap | hf123
    · rcases List.mem_map.mp hmap with ⟨g, hg_er, rfl⟩
      rcases (hNodup_surf_K.mem_erase_iff).mp hg_er with ⟨hg_ne, hg_surf⟩
      have hg_sub_X : g ⊆ X₀' :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hg_surf).1)).1
      have hg_card : g.card = 3 :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hg_surf).1)).2
      have hLiftSide : ∀ (sgn : ℤ),
          (∃ t_s ∈ K.tets, g ⊆ zhTetFinset t_s ∧ ∀ u ∈ zhTetFinset t_s \ g, σ_side' u = sgn) →
          ∃ t_sp ∈ K_plus.tets, imgE g ⊆ zhTetFinset t_sp ∧
            ∀ u_p ∈ zhTetFinset t_sp \ imgE g, σ_side'_plus u_p = sgn := by
        rintro sgn ⟨t_s, hts, hg_ts, hts_sgn⟩
        have hnot_f₀ : ¬ (f₀ ⊆ zhTetFinset t_s) := by
          intro hf₀_ts
          rcases (hStarTets t_s hts).mp hf₀_ts with rfl | rfl
          · have hg_f₀ : g ⊆ f₀ := by
              intro x hx
              have hxt := hg_ts hx
              rw [ht₁_eq] at hxt
              rcases Finset.mem_insert.mp hxt with rfl | hxf₀
              · exact False.elim (hu₁_not_X₀' (hg_sub_X hx))
              · exact hxf₀
            exact hg_ne (Finset.eq_of_subset_of_card_le hg_f₀ (by omega))
          · have hg_f₀ : g ⊆ f₀ := by
              intro x hx
              have hxt := hg_ts hx
              rw [ht₂_eq] at hxt
              rcases Finset.mem_insert.mp hxt with rfl | hxf₀
              · exact False.elim (hu₂_not_X₀' (hg_sub_X hx))
              · exact hxf₀
            exact hg_ne (Finset.eq_of_subset_of_card_le hg_f₀ (by omega))
        obtain ⟨t_sp, htsp, htsp_eq⟩ :=
          (hS2 (imgE (zhTetFinset t_s))).mpr (Or.inl ⟨t_s, hts, hnot_f₀, rfl⟩)
        refine ⟨t_sp, htsp, htsp_eq ▸ Finset.image_subset_image hg_ts, ?_⟩
        intro u_p hup
        rw [htsp_eq, ← Finset.image_sdiff _ _ hInjCast] at hup
        rcases Finset.mem_image.mp hup with ⟨u, hu_diff, rfl⟩
        rw [hSigCast u]
        exact hts_sgn u hu_diff
      obtain ⟨hNeg, hPos⟩ := hTwoSided g hg_surf
      exact ⟨hLiftSide (-1) hNeg, hLiftSide 1 hPos⟩
    · obtain ⟨hNeg₀, hPos₀⟩ := hTwoSided f₀ hf_post_surf
      have hSubSide : ∀ (sgn : ℤ),
          (∃ t_s ∈ K.tets, f₀ ⊆ zhTetFinset t_s ∧ ∀ u ∈ zhTetFinset t_s \ f₀, σ_side' u = sgn) →
          (∃ t_sp ∈ K_plus.tets, f_p ⊆ zhTetFinset t_sp ∧
            ∀ u_p ∈ zhTetFinset t_sp \ f_p, σ_side'_plus u_p = sgn) := by
        rintro sgn ⟨t_s, hts, hf₀_ts, hts_sgn⟩
        have hExU : ∃ u : Fin K.n, u ∉ f₀ ∧ zhTetFinset t_s = insert u f₀ := by
          rcases (hStarTets t_s hts).mp hf₀_ts with rfl | rfl
          · exact ⟨u₁, hu₁_not_f₀, ht₁_eq⟩
          · exact ⟨u₂, hu₂_not_f₀, ht₂_eq⟩
        rcases hExU with ⟨u, hu_nf₀, hts_eq_u⟩
        have hu_sgn : σ_side' u = sgn :=
          hts_sgn u (hts_eq_u ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hu_nf₀⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf123
        rcases hf123 with rfl | rfl | rfl
        · obtain ⟨t_sp, htsp, htsp_eq⟩ :=
            (hS2 (insert v_last (imgE (zhTetFinset t_s \ {c})))).mpr
              (Or.inr ⟨t_s, hts, hf₀_ts, Or.inr (Or.inr rfl)⟩)
          rw [hts_eq_u, hSubTet_c hu_nf₀] at htsp_eq
          refine ⟨t_sp, htsp, htsp_eq ▸ Finset.subset_insert _ _, ?_⟩
          intro u_p hup
          rw [htsp_eq] at hup
          rcases Finset.mem_sdiff.mp hup with ⟨hup_ins, hup_nf₁⟩
          rcases Finset.mem_insert.mp hup_ins with rfl | hup_f₁
          · rw [hSigCast u]; exact hu_sgn
          · exact False.elim (hup_nf₁ hup_f₁)
        · obtain ⟨t_sp, htsp, htsp_eq⟩ :=
            (hS2 (insert v_last (imgE (zhTetFinset t_s \ {a})))).mpr
              (Or.inr ⟨t_s, hts, hf₀_ts, Or.inl rfl⟩)
          rw [hts_eq_u, hSubTet_a hu_nf₀] at htsp_eq
          refine ⟨t_sp, htsp, htsp_eq ▸ Finset.subset_insert _ _, ?_⟩
          intro u_p hup
          rw [htsp_eq] at hup
          rcases Finset.mem_sdiff.mp hup with ⟨hup_ins, hup_nf₂⟩
          rcases Finset.mem_insert.mp hup_ins with rfl | hup_f₂
          · rw [hSigCast u]; exact hu_sgn
          · exact False.elim (hup_nf₂ hup_f₂)
        · obtain ⟨t_sp, htsp, htsp_eq⟩ :=
            (hS2 (insert v_last (imgE (zhTetFinset t_s \ {b})))).mpr
              (Or.inr ⟨t_s, hts, hf₀_ts, Or.inr (Or.inl rfl)⟩)
          rw [hts_eq_u, hSubTet_b hu_nf₀] at htsp_eq
          refine ⟨t_sp, htsp, htsp_eq ▸ Finset.subset_insert _ _, ?_⟩
          intro u_p hup
          rw [htsp_eq] at hup
          rcases Finset.mem_sdiff.mp hup with ⟨hup_ins, hup_nf₃⟩
          rcases Finset.mem_insert.mp hup_ins with rfl | hup_f₃
          · rw [hSigCast u]; exact hu_sgn
          · exact False.elim (hup_nf₃ hup_f₃)
      exact ⟨hSubSide (-1) hNeg₀, hSubSide 1 hPos₀⟩
  have hWalkLen_p : 3 ≤ W_loop'_plus.length := by
    dsimp only [W_loop'_plus]
    rw [List.length_map]
    exact hWalkLen
  have hGetMapEq : ∀ (i j : ℕ) (hi : i < W_loop'_plus.length) (hj : j < W_loop'.length),
      i = j → W_loop'_plus[i]'hi = Fin.castSucc (W_loop'[j]'hj) := by
    intro i j hi hj hij
    subst hij
    dsimp only [W_loop'_plus]
    exact List.getElem_map Fin.castSucc
  have hWalkEdges_p :
      ∀ k : Fin W_loop'_plus.length,
        let u := W_loop'_plus[k.val]'k.isLt
        let v := W_loop'_plus[(k.val + 1) % W_loop'_plus.length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (∃ t_p ∈ K_plus.tets, ({u, v} : Finset (Fin K_plus.n)) ⊆ zhTetFinset t_p) ∧
        ¬ (u ∈ X₀'_plus ∧ v ∈ X₀'_plus) := by
    intro k
    have hLen : W_loop'_plus.length = W_loop'.length := List.length_map _
    have hk_old : k.val < W_loop'.length := hLen ▸ k.isLt
    let k₀ : Fin W_loop'.length := ⟨k.val, hk_old⟩
    obtain ⟨hEdge₀, hNoGraze₀⟩ := hWalkEdges k₀
    have hu_eq : W_loop'_plus[k.val]'k.isLt = Fin.castSucc (W_loop'[k.val]'hk_old) :=
      hGetMapEq _ _ _ _ rfl
    have hv_eq :
        W_loop'_plus[(k.val + 1) % W_loop'_plus.length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
        Fin.castSucc (W_loop'[(k.val + 1) % W_loop'.length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hk_old))) :=
      hGetMapEq _ _ _ _ (congrArg (fun m => (k.val + 1) % m) hLen)
    dsimp only
    rw [hu_eq, hv_eq]
    let u₀ := W_loop'[k.val]'hk_old
    let v₀ := W_loop'[(k.val + 1) % W_loop'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_old))
    have hPairImg :
        ({Fin.castSucc u₀, Fin.castSucc v₀} : Finset (Fin (K.n + 1))) =
          ({u₀, v₀} : Finset (Fin K.n)).image Fin.castSucc := by
      simp [Finset.image_insert, Finset.image_singleton]
    have hCardLe2 : ({u₀, v₀} : Finset (Fin K.n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    refine ⟨?_, ?_⟩
    · rw [hPairImg]
      exact hS5 {u₀, v₀} hCardLe2 hEdge₀
    · rintro ⟨hu_in, hv_in⟩
      exact hNoGraze₀ ⟨(hCast_mem_X₀'p u₀).mp hu_in, (hCast_mem_X₀'p v₀).mp hv_in⟩
  have hWalkCross_p : fc1WalkCrossMod2 X₀'_plus σ_side'_plus W_loop'_plus = 1 := by
    let walkPred : ∀ {m : ℕ}, Finset (Fin m) → (Fin m → ℤ) → List (Fin m) → ℕ → Bool :=
      fun {m} X s U i =>
        if hi : i < U.length then
          let prev := U[(i + U.length - 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
          let cur  := U[i]'hi
          let next := U[(i + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
          decide (cur ∈ X ∧ s prev * s next = -1)
        else false
    have hRew : ∀ {m : ℕ} (X : Finset (Fin m)) (s : Fin m → ℤ) (U : List (Fin m)),
        ((List.finRange U.length).filter (fun k =>
          let prev := U[(k.val + U.length - 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          let cur  := U[k.val]'k.isLt
          let next := U[(k.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          decide (cur ∈ X ∧ s prev * s next = -1))).length =
        (((List.finRange U.length).map Fin.val).filter (walkPred X s U)).length := by
      intro m X s U
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro k _
      dsimp only [Function.comp_apply, walkPred]
      simp only [k.isLt, ↓reduceDIte]
    have hEqCross :
        fc1WalkCrossMod2 X₀'_plus σ_side'_plus W_loop'_plus =
          fc1WalkCrossMod2 X₀' σ_side' W_loop' := by
      unfold fc1WalkCrossMod2
      dsimp only
      rw [hRew X₀'_plus σ_side'_plus W_loop'_plus, hRew X₀' σ_side' W_loop']
      have hLen : W_loop'_plus.length = W_loop'.length := List.length_map _
      have hIdxEq :
          (List.finRange W_loop'_plus.length).map Fin.val =
            (List.finRange W_loop'.length).map Fin.val := by
        rw [hLen]
      rw [hIdxEq]
      have hFiltEq :
          List.filter (walkPred X₀'_plus σ_side'_plus W_loop'_plus)
              ((List.finRange W_loop'.length).map Fin.val) =
          List.filter (walkPred X₀' σ_side' W_loop')
              ((List.finRange W_loop'.length).map Fin.val) := by
        apply List.filter_congr
        intro i hi_mem
        rcases List.mem_map.mp hi_mem with ⟨k, _, rfl⟩
        have hk : k.val < W_loop'.length := k.isLt
        have hk_p : k.val < W_loop'_plus.length := by rw [hLen]; exact hk
        dsimp only [walkPred]
        simp only [hk_p, hk, ↓reduceDIte]
        have hCur : W_loop'_plus[k.val]'hk_p = Fin.castSucc (W_loop'[k.val]'hk) :=
          hGetMapEq _ _ _ _ rfl
        have hPrev :
            W_loop'_plus[(k.val + W_loop'_plus.length - 1) % W_loop'_plus.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk_p)) =
            Fin.castSucc (W_loop'[(k.val + W_loop'.length - 1) % W_loop'.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) :=
          hGetMapEq _ _ _ _ (by rw [hLen])
        have hNext :
            W_loop'_plus[(k.val + 1) % W_loop'_plus.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk_p)) =
            Fin.castSucc (W_loop'[(k.val + 1) % W_loop'.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) :=
          hGetMapEq _ _ _ _ (by rw [hLen])
        rw [hCur, hPrev, hNext]
        simp only [hSigCast, hCast_mem_X₀'p]
      rw [hFiltEq]
    rw [hEqCross, hWalkCross]
  rcases hS3 with ⟨hs1_p, hs2_p, hs3_p, hs4_p, hs5_p, hs6_p, hs7_p, hs8_p, hs9_p⟩
  have hState_plus :
      IsFC1SliceState W₁₁ t₀ K_plus ι_K_plus f_minus_K_plus X₀'_plus σ_side'_plus W_loop'_plus :=
    ⟨hs1_p, hs2_p, hs3_p, hs4_p, hs5_p, hs6_p, hs7_p, hs8_p, hs9_p,
     hClosed_X₀'p, hVerts_X₀'p, hNoFullTet_X₀'p, hNoChord_X₀'p, hDisjBdry_X₀'p,
     hSigZero_p, hSigPM_p, hSigNoMix_p, hTwoSided_p,
     hWalkLen_p, hWalkEdges_p, hWalkCross_p⟩
  have hFac_plus : ∀ w : Fin K_plus.n → ℝ, ι_K_plus w = ι₁ (ι_ref_plus w) :=
    fun w => hFac (π_step w)
  
  
  
  have hf₀_not_ref : f₀ ∉ fc1SurfTris K X₀_ref := by
    intro hm
    have hsub : f₀ ⊆ X₀_ref :=
      (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hm).1)).1
    exact ha_not_X₀_ref (hsub ha_in_f₀)
  have hPerm_ref :
      List.Perm (fc1SurfTris K_plus X₀_ref_plus) ((fc1SurfTris K X₀_ref).map imgE) := by
    have hNodup_lhs : (fc1SurfTris K_plus X₀_ref_plus).Nodup :=
      (Finset.nodup_toList _).filter _
    have hNodup_rhs : ((fc1SurfTris K X₀_ref).map imgE).Nodup :=
      ((Finset.nodup_toList _).filter _).map hInjImgE
    rw [List.perm_ext_iff_of_nodup hNodup_lhs hNodup_rhs]
    intro s_p
    constructor
    · intro hs_p
      rcases List.mem_filter.mp hs_p with ⟨hmem_pow, hdec_tet⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hmem_pow) with ⟨hs_sub, hs_card⟩
      rcases of_decide_eq_true hdec_tet with ⟨t_p, ht_p, hs_tp⟩
      rcases Finset.subset_image_iff.mp hs_sub with ⟨g, hg_sub_ref, rfl⟩
      have hg_card : g.card = 3 := by
        simpa only [imgE, Finset.card_image_of_injective g hInjCast] using hs_card
      obtain ⟨t, ht, _, hCarrSub⟩ := hS11 t_p ht_p
      have hg_sub_t : g ⊆ zhTetFinset t :=
        fun v hv => hPullVert hCarrSub (hs_tp (Finset.mem_image_of_mem _ hv))
      refine List.mem_map.mpr ⟨g, ?_, rfl⟩
      unfold fc1SurfTris
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
      exact ⟨⟨hg_sub_ref, hg_card⟩, decide_eq_true ⟨t, ht, hg_sub_t⟩⟩
    · intro hrhs
      rcases List.mem_map.mp hrhs with ⟨g, hg_ref, rfl⟩
      rcases List.mem_filter.mp hg_ref with ⟨hg_pow, hg_dec⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hg_pow) with ⟨hg_sub_ref, hg_card⟩
      rcases of_decide_eq_true hg_dec with ⟨t, ht, hg_sub_t⟩
      rcases Finset.card_pos.mp (show 0 < g.card by omega) with ⟨x₀, hx₀⟩
      have hnot_f₀ : ¬ (f₀ ⊆ zhTetFinset t) := fun hf₀_t =>
        Finset.disjoint_left.mp (hf₀_disj_ref t ht hf₀_t) (hg_sub_t hx₀) (hg_sub_ref hx₀)
      obtain ⟨t_p, ht_p, htp_eq⟩ :=
        (hS2 (imgE (zhTetFinset t))).mpr (Or.inl ⟨t, ht, hnot_f₀, rfl⟩)
      unfold fc1SurfTris
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard]
      exact ⟨⟨Finset.image_subset_image hg_sub_ref,
              Finset.card_image_of_injective g hInjCast ▸ hg_card⟩,
             decide_eq_true ⟨t_p, ht_p, htp_eq ▸ Finset.image_subset_image hg_sub_t⟩⟩
  have hSurf2_ref :=
    hPatchSpec.1 K.n a b c (fc1SurfTris K X₀_ref) (fc1SurfTris K_plus X₀_ref_plus)
      hab hbc hca hf₀_not_ref hPerm_ref
  have hPart3A_raw := (hPatchSpec.2.2.1 K a b c X₀_ref).1 hPerm_ref
  have hPart3A_comps :
      fc1SurfComps K_plus X₀_ref_plus = (fc1SurfComps K X₀_ref).image imgE :=
    hPart3A_raw.1
  have hPart3A_tris : ∀ C : Finset (Fin K.n),
      List.Perm
        ((fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ imgE C)))
        (((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C))).map imgE) :=
    hPart3A_raw.2
  
  have hPiZero : ∀ (w : Fin (K.n + 1) → ℝ), w v_last = 0 →
      ∀ u : Fin K.n, π_step w u = w (Fin.castSucc u) := by
    intro w hw0 u
    dsimp only [π_step, fc1spgPiStep, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Pi.add_apply, Pi.smul_apply, show w (Fin.last K.n) = 0 from hw0, zero_smul, add_zero]
    simp [Finset.sum_apply, Pi.single_apply]
  have hPiCarr : ∀ s : Finset (Fin K.n),
      π_step '' zhSimplexCarrier (K.n + 1) (imgE s) = zhSimplexCarrier K.n s := by
    intro s
    ext z
    constructor
    · rintro ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
      have hw0 : w v_last = 0 := hw_supp v_last (hv_last_not_imgE s)
      have hEq : ∀ u : Fin K.n, π_step w u = w (Fin.castSucc u) := hPiZero w hw0
      refine ⟨fun u => hEq u ▸ hw_nn (Fin.castSucc u), ?_, ?_⟩
      · have hsum_split : ∑ i : Fin (K.n + 1), w i =
            (∑ u : Fin K.n, w (Fin.castSucc u)) + w v_last :=
          Fin.sum_univ_castSucc w
        rw [hw_sum, hw0, add_zero] at hsum_split
        calc ∑ u : Fin K.n, π_step w u
            = ∑ u : Fin K.n, w (Fin.castSucc u) := Finset.sum_congr rfl (fun u _ => hEq u)
          _ = 1 := hsum_split.symm
      · intro u hu_ns
        rw [hEq u]
        exact hw_supp (Fin.castSucc u) (fun hm => hu_ns (hCast_mem_imgE.mp hm))
    · rintro ⟨hz_nn, hz_sum, hz_supp⟩
      let w : Fin (K.n + 1) → ℝ := @Fin.snoc K.n (fun _ => ℝ) z 0
      have hw0 : w v_last = 0 := @Fin.snoc_last K.n (fun _ => ℝ) 0 z
      have hw_cast : ∀ u : Fin K.n, w (Fin.castSucc u) = z u :=
        fun u => @Fin.snoc_castSucc K.n (fun _ => ℝ) 0 z u
      refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun u => ?_) i
        · exact le_of_eq hw0.symm
        · rw [hw_cast u]; exact hz_nn u
      · rw [Fin.sum_univ_castSucc w, Finset.sum_congr rfl (fun u _ => hw_cast u),
            hz_sum, show w (Fin.last K.n) = 0 from hw0, add_zero]
      · intro i
        refine Fin.lastCases ?_ (fun u hu_n => ?_) i
        · intro _; exact hw0
        · rw [hw_cast u]
          exact hz_supp u (fun hus => hu_n (Finset.mem_image_of_mem _ hus))
      · ext u
        rw [hPiZero w hw0 u, hw_cast u]
  have hRefCarr : ∀ s : Finset (Fin K.n),
      ι_ref_plus '' zhSimplexCarrier K_plus.n (imgE s) = ι_ref '' zhSimplexCarrier K.n s := by
    intro s
    dsimp only [ι_ref_plus]
    rw [LinearMap.coe_comp, Set.image_comp, hPiCarr s]
  have hRefSingle : ∀ v : Fin K.n,
      ι_ref_plus (Pi.single (Fin.castSucc v) 1) = ι_ref (Pi.single v 1) := by
    intro v
    change ι_ref (π_step (Pi.single (Fin.castSucc v) 1)) = ι_ref (Pi.single v 1)
    rw [hS8a v]
  have hInj_ref_p : Set.InjOn ι_ref_plus K_plus.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hpEq : π_step w₁ = π_step w₂ := hInj_ref (hS10a hw₁) (hS10a hw₂) hEq
    calc w₁ = σ_step (π_step w₁) := (hS10c w₁ hw₁).symm
      _ = σ_step (π_step w₂) := by rw [hpEq]
      _ = w₂ := hS10c w₂ hw₂
  have hImg_ref_p : ι_ref_plus '' K_plus.carrier = K₁.carrier := by
    have hPiCarrier : π_step '' K_plus.carrier = K.carrier := by
      apply Set.Subset.antisymm hS10a.image_subset
      intro z hz
      exact ⟨σ_step z, hS10b hz, hS9 z⟩
    dsimp only [ι_ref_plus]
    rw [LinearMap.coe_comp, Set.image_comp, hPiCarrier, hImg_ref]
  have hC_star_ref_p : C_star_ref_plus ∈ fc1SurfComps K_plus X₀_ref_plus := by
    rw [hPart3A_comps]
    exact Finset.mem_image_of_mem imgE hC_star_ref
  have hD1_p : IsClosedCombSurf2 K_plus.n (fc1SurfTris K_plus X₀_ref_plus) :=
    hSurf2_ref.2.2.2.1 hD1
  have hD2_p : surf2Verts K_plus.n (fc1SurfTris K_plus X₀_ref_plus) = X₀_ref_plus := by
    change surf2Verts (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus) = X₀_ref_plus
    rw [hSurf2_ref.1, hD2]
  have hD3_p : ∀ t_p ∈ K_plus.tets, ¬ (zhTetFinset t_p ⊆ X₀_ref_plus) := by
    intro t_p ht_p hsub
    obtain ⟨t, ht, hBr, _⟩ := hS11 t_p ht_p
    rcases hBr with ⟨_, hvl_in⟩ | ⟨_, htp_eq⟩
    · exact hv_last_not_imgE X₀_ref (hsub hvl_in)
    · rw [htp_eq] at hsub
      exact hD3 t ht ((Finset.image_subset_image_iff hInjCast).mp hsub)
  have hD4_p : ∀ v_old ∈ X₀₁,
      ∃! v_new_p ∈ X₀_ref_plus, ι_ref_plus (Pi.single v_new_p 1) = Pi.single v_old 1 := by
    intro v_old hv_old
    rcases hD4 v_old hv_old with ⟨v_new, ⟨hv_ref, hv_eq⟩, huniq⟩
    refine ⟨Fin.castSucc v_new, ⟨Finset.mem_image_of_mem _ hv_ref, ?_⟩, ?_⟩
    · rw [hRefSingle v_new, hv_eq]
    · rintro w ⟨hw_ref, hw_eq⟩
      rcases Finset.mem_image.mp hw_ref with ⟨u, hu_ref, rfl⟩
      rw [hRefSingle u] at hw_eq
      exact congrArg Fin.castSucc (huniq u ⟨hu_ref, hw_eq⟩)
  have hD5_p : ∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
      let E_sub_p := @Finset.filter _
        (fun e' => ι_ref_plus '' zhSimplexCarrier K_plus.n e' ⊆ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _)
        (surf2Edges K_plus.n (fc1SurfTris K_plus X₀_ref_plus))
      let V_sub_p := @Finset.filter _
        (fun v' => ι_ref_plus (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _)
        X₀_ref_plus
      E_sub_p.Nonempty ∧ V_sub_p.card = E_sub_p.card + 1 := by
    classical
    intro e_old he_old
    obtain ⟨hE_ne, hVE_card⟩ := hD5 e_old he_old
    let E_sub := (surf2Edges K.n (fc1SurfTris K X₀_ref)).filter
      (fun e' => ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n e_old)
    let V_sub := X₀_ref.filter
      (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
    have hE_eq :
        (surf2Edges K_plus.n (fc1SurfTris K_plus X₀_ref_plus)).filter
          (fun e' => ι_ref_plus '' zhSimplexCarrier K_plus.n e' ⊆ zhSimplexCarrier K₁.n e_old) =
        E_sub.image imgE := by
      dsimp only [E_sub]
      rw [hSurf2_ref.2.1, Finset.filter_image]
      congr 1
      ext e'
      simp only [Finset.mem_filter]
      rw [hRefCarr e']
    have hV_eq :
        X₀_ref_plus.filter
          (fun v' => ι_ref_plus (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old) =
        V_sub.image Fin.castSucc := by
      dsimp only [X₀_ref_plus, imgE, V_sub]
      rw [Finset.filter_image]
      congr 1
      ext v'
      simp only [Finset.mem_filter]
      rw [hRefSingle v']
    dsimp only
    rw [hE_eq, hV_eq]
    refine ⟨hE_ne.image imgE, ?_⟩
    rw [Finset.card_image_of_injective _ hInjCast,
        Finset.card_image_of_injective _ hInjImgE]
    exact hVE_card
  have hD6_p : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
      let tris_f_p := (fc1SurfTris K_plus X₀_ref_plus).filter
        (fun f' => @decide (ι_ref_plus '' zhSimplexCarrier K_plus.n f' ⊆
          zhSimplexCarrier K₁.n f_old) (Classical.propDecidable _))
      IsFC1SContractiblePatch K_plus.n tris_f_p ∧
      surf2Verts K_plus.n tris_f_p = @Finset.filter _
        (fun v' => ι_ref_plus (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)
        (Classical.decPred _) X₀_ref_plus ∧
      surf2Edges K_plus.n tris_f_p = @Finset.filter _
        (fun e' => ι_ref_plus '' zhSimplexCarrier K_plus.n e' ⊆
          zhSimplexCarrier K₁.n f_old)
        (Classical.decPred _)
        (surf2Edges K_plus.n (fc1SurfTris K_plus X₀_ref_plus)) := by
    classical
    intro f_old hf_old
    obtain ⟨hPatch_f, hVerts_f, hEdges_f⟩ := hD6 f_old hf_old
    let tris_f := (fc1SurfTris K X₀_ref).filter
      (fun f' => decide (ι_ref '' zhSimplexCarrier K.n f' ⊆ zhSimplexCarrier K₁.n f_old))
    let tris_f_p := (fc1SurfTris K_plus X₀_ref_plus).filter
      (fun f' => decide (ι_ref_plus '' zhSimplexCarrier K_plus.n f' ⊆
        zhSimplexCarrier K₁.n f_old))
    have hf₀_not_tf : f₀ ∉ tris_f :=
      fun hm => hf₀_not_ref (List.mem_filter.mp hm).1
    have hPerm_tf : List.Perm tris_f_p (tris_f.map imgE) := by
      have h1 := hPerm_ref.filter
        (fun f' => decide (ι_ref_plus '' zhSimplexCarrier K_plus.n f' ⊆
          zhSimplexCarrier K₁.n f_old))
      rw [List.filter_map] at h1
      have hCongr :
          (fc1SurfTris K X₀_ref).filter
            ((fun f' => decide (ι_ref_plus '' zhSimplexCarrier K_plus.n f' ⊆
              zhSimplexCarrier K₁.n f_old)) ∘ imgE) = tris_f := by
        apply List.filter_congr
        intro g _
        dsimp only [Function.comp_apply]
        rw [hRefCarr g]
      rw [hCongr] at h1
      exact h1
    have hSurf2_tf :=
      hPatchSpec.1 K.n a b c tris_f tris_f_p hab hbc hca hf₀_not_tf hPerm_tf
    refine ⟨hSurf2_tf.2.2.2.2 hPatch_f, ?_, ?_⟩
    · rw [hSurf2_tf.1, hVerts_f]
      dsimp only [X₀_ref_plus, imgE]
      rw [Finset.filter_image]
      congr 1
      ext v'
      simp only [Finset.mem_filter]
      rw [hRefSingle v']
    · rw [hSurf2_tf.2.1, hEdges_f, hSurf2_ref.2.1, Finset.filter_image]
      congr 1
      ext e'
      simp only [Finset.mem_filter]
      rw [hRefCarr e']
  have hD7_p : ∀ f'_p ∈ fc1SurfTris K_plus X₀_ref_plus,
      ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref_plus '' zhSimplexCarrier K_plus.n f'_p ⊆ zhSimplexCarrier K₁.n f_old := by
    intro f'_p hf'_p
    rcases List.mem_map.mp (hPerm_ref.mem_iff.mp hf'_p) with ⟨f', hf', rfl⟩
    simp only [hRefCarr f']
    exact hD7 f' hf'
  have hD8_p : ∀ e'_p ∈ surf2Edges K_plus.n (fc1SurfTris K_plus X₀_ref_plus),
      (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref_plus '' zhSimplexCarrier K_plus.n e'_p ⊆ zhSimplexCarrier K₁.n e_old) ∨
      ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
          ι_ref_plus '' zhSimplexCarrier K_plus.n e'_p ⊆ zhSimplexCarrier K₁.n e_old) ∧
        ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
          ι_ref_plus '' zhSimplexCarrier K_plus.n e'_p ⊆ zhSimplexCarrier K₁.n f_old) := by
    intro e'_p he'_p
    change e'_p ∈ surf2Edges (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus) at he'_p
    rw [hSurf2_ref.2.1] at he'_p
    rcases Finset.mem_image.mp he'_p with ⟨e', he', rfl⟩
    have hEqE : e'.image Fin.castSucc = imgE e' := rfl
    simp only [hEqE, hRefCarr e']
    exact hD8 e' he'
  have hD9_p : ∀ v'_p ∈ X₀_ref_plus,
      (∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref_plus (Pi.single v'_p 1) ∈ zhSimplexCarrier K₁.n e_old) ∨
      (∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref_plus (Pi.single v'_p 1) ∈ zhSimplexCarrier K₁.n f_old) := by
    intro v'_p hv'_p
    rcases Finset.mem_image.mp hv'_p with ⟨v', hv', rfl⟩
    simp only [hRefSingle v']
    exact hD9 v' hv'
  have hD10_p :
      ι_ref_plus '' surf2Carrier K_plus.n
          ((fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ C_star_ref_plus))) =
        surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) := by
    let tris_pre_p :=
      (fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ C_star_ref_plus))
    have hPerm_pre_p : List.Perm tris_pre_p (tris_pre.map imgE) := hPart3A_tris C_star_ref
    have hf₀_not_pre : f₀ ∉ tris_pre :=
      fun hm => hf₀_not_ref (List.mem_filter.mp hm).1
    have hCard_pre : ∀ f ∈ tris_pre, f.card = 3 := fun f hf =>
      hD1.2.2.1 f (List.mem_filter.mp hf).1
    have hSurf2_pre :=
      hPatchSpec.1 K.n a b c tris_pre tris_pre_p hab hbc hca hf₀_not_pre hPerm_pre_p
    have hCarr_pre_eq :
        surf2Carrier K_plus.n tris_pre_p = σ_step '' surf2Carrier K.n tris_pre :=
      ((hSurf2_pre.2.2.1 hCard_pre).1).symm
    dsimp only [ι_ref_plus]
    rw [hCarr_pre_eq, LinearMap.coe_comp, Set.image_comp, ← Set.image_comp (⇑π_step) σ_step]
    have hPiSig : (⇑π_step ∘ σ_step) = id := funext hS9
    rw [hPiSig, Set.image_id]
    exact hD10
  
  
  
  have hPart3B_raw :=
    (hPatchSpec.2.2.1 K a b c X₀').2 hab hbc hca hf_post_surf hPerm_post_all
  let C₀ : Finset (Fin K.n) := fc1CompVerts K X₀' a
  let C₀_plus : Finset (Fin (K.n + 1)) := insert v_last (imgE C₀)
  have hC₀_mem : C₀ ∈ fc1SurfComps K X₀' := hPart3B_raw.1
  have hf₀_sub_C₀ : f₀ ⊆ C₀ := hPart3B_raw.2.1
  have hComps_post_eq :
      fc1SurfComps K_plus X₀'_plus =
        insert C₀_plus (((fc1SurfComps K X₀').erase C₀).image imgE) :=
    hPart3B_raw.2.2.2.1
  have hTris_other : ∀ C ∈ (fc1SurfComps K X₀').erase C₀,
      List.Perm
        ((fc1SurfTris K_plus X₀'_plus).filter (fun f => decide (f ⊆ imgE C)))
        (((fc1SurfTris K X₀').filter (fun f => decide (f ⊆ C))).map imgE) :=
    hPart3B_raw.2.2.2.2.2.2
  have hRefCompSub : ∀ C_r ∈ fc1SurfComps K X₀_ref, C_r ⊆ X₀_ref := by
    classical
    intro C_r hCr
    rcases Finset.mem_image.mp hCr with ⟨v, _, rfl⟩
    unfold fc1CompVerts
    exact Finset.filter_subset _ _
  have hRefCompNeC₀ : ∀ C_r ∈ fc1SurfComps K X₀_ref, C_r ≠ C₀ := by
    intro C_r hCr hEq
    exact ha_not_X₀_ref (hRefCompSub C_r hCr (hEq ▸ hf₀_sub_C₀ ha_in_f₀))
  have hC₀_in_postComps : C₀ ∈ postComps := by
    dsimp only [postComps, byst]
    rw [Finset.mem_filter]
    refine ⟨hC₀_mem, fun hm => ?_⟩
    exact hRefCompNeC₀ C₀ (Finset.mem_of_mem_erase hm) rfl
  have hD11_p : ∀ C_rp ∈ fc1SurfComps K_plus X₀_ref_plus, C_rp ≠ C_star_ref_plus →
      C_rp ∈ fc1SurfComps K_plus X₀'_plus ∧
      List.Perm
        ((fc1SurfTris K_plus X₀'_plus).filter (fun f => decide (f ⊆ C_rp)))
        ((fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ C_rp))) := by
    intro C_rp hCrp hCrp_ne
    rw [hPart3A_comps] at hCrp
    rcases Finset.mem_image.mp hCrp with ⟨C_r, hCr, rfl⟩
    have hCr_ne_star : C_r ≠ C_star_ref := fun h => hCrp_ne (congrArg imgE h)
    have hCr_ne_C₀ : C_r ≠ C₀ := hRefCompNeC₀ C_r hCr
    obtain ⟨hCr_post, hPerm_Cr⟩ := hD11 C_r hCr hCr_ne_star
    have hCr_er : C_r ∈ (fc1SurfComps K X₀').erase C₀ :=
      Finset.mem_erase.mpr ⟨hCr_ne_C₀, hCr_post⟩
    refine ⟨?_, ?_⟩
    · rw [hComps_post_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem imgE hCr_er)
    · exact (hTris_other C_r hCr_er).trans
        ((hPerm_Cr.map imgE).trans (hPart3A_tris C_r).symm)
  
  let tris_rem_p : List (Finset (Fin (K.n + 1))) := tris_rem.map imgE
  let tris_A_left_p : List (Finset (Fin (K.n + 1))) := tris_A_left.map imgE
  let tris_A_right_p : List (Finset (Fin (K.n + 1))) := tris_A_right.map imgE
  let tris_D_neg_p : List (Finset (Fin (K.n + 1))) :=
    ((tris_D_neg.erase f₀).map imgE) ++ [f₁, f₂, f₃]
  let tris_D_pos_p : List (Finset (Fin (K.n + 1))) := tris_D_pos.map imgE
  let R_neg_p : Finset (Finset (Fin (K.n + 1))) := R_neg.image imgE
  let R_pos_p : Finset (Finset (Fin (K.n + 1))) := R_pos.image imgE
  let I₁_p : Finset (Finset (Fin (K.n + 1))) := I₁.image imgE
  let I₂_p : Finset (Finset (Fin (K.n + 1))) := I₂.image imgE
  let γ_neg_p : ℝ → (Fin (K.n + 1) → ℝ) := σ_step ∘ γ_neg
  let γ_pos_p : ℝ → (Fin (K.n + 1) → ℝ) := σ_step ∘ γ_pos
  
  have hSurfVertsMapSub : ∀ (L : List (Finset (Fin K.n))),
      surf2Verts (K.n + 1) (L.map imgE) ⊆ imgE (surf2Verts K.n L) := by
    intro L w hw
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at hw
    rcases hw with ⟨_, ⟨f, hfL, rfl⟩, hwf⟩
    rcases Finset.mem_image.mp hwf with ⟨v, hvf, rfl⟩
    refine Finset.mem_image_of_mem _ ?_
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨f, hfL, hvf⟩
  have hD12_p :
      ∃ f_post_p ∈ tris_D_neg_p,
        ∀ t_p ∈ K_plus.tets, (zhTetFinset t_p ∩ f_post_p).Nonempty →
          Disjoint (zhTetFinset t_p)
            (X₀_ref_plus ∪ surf2Verts K_plus.n tris_rem_p ∪
              surf2Verts K_plus.n tris_D_pos_p) := by
    refine ⟨f₁, List.mem_append_right _ (by simp), ?_⟩
    intro t_p ht_p hne_p
    obtain ⟨t, ht, hBr, hCarrSub⟩ := hS11 t_p ht_p
    have hne_t : (zhTetFinset t ∩ f₀).Nonempty := by
      rcases hBr with ⟨hf₀_t, _⟩ | ⟨_, htp_eq⟩
      · exact ⟨a, Finset.mem_inter.mpr ⟨hf₀_t ha_in_f₀, ha_in_f₀⟩⟩
      · rcases hne_p with ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hw_tp, hw_f₁⟩
        rw [htp_eq] at hw_tp
        simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hw_f₁
        rcases hw_f₁ with h1 | h2 | h3
        · subst h1; exact False.elim (hv_last_not_imgE _ hw_tp)
        · subst h2; exact ⟨a, Finset.mem_inter.mpr ⟨hCast_mem_imgE.mp hw_tp, ha_in_f₀⟩⟩
        · subst h3; exact ⟨b, Finset.mem_inter.mpr ⟨hCast_mem_imgE.mp hw_tp, hb_in_f₀⟩⟩
    have hDisj_t := hf_post_iso t ht hne_t
    rw [Finset.disjoint_left]
    intro w hw_tp hw_rhs
    have hw_in_img :
        w ∈ imgE (X₀_ref ∪ surf2Verts K.n tris_rem ∪ surf2Verts K.n tris_D_pos) := by
      have hSubRhs :
          X₀_ref_plus ∪ surf2Verts (K.n + 1) tris_rem_p ∪ surf2Verts (K.n + 1) tris_D_pos_p ⊆
            imgE (X₀_ref ∪ surf2Verts K.n tris_rem ∪ surf2Verts K.n tris_D_pos) := by
        dsimp only [imgE, X₀_ref_plus, tris_rem_p, tris_D_pos_p]
        rw [Finset.image_union, Finset.image_union]
        exact Finset.union_subset_union
          (Finset.union_subset_union Finset.Subset.rfl (hSurfVertsMapSub tris_rem))
          (hSurfVertsMapSub tris_D_pos)
      exact hSubRhs hw_rhs
    rcases Finset.mem_image.mp hw_in_img with ⟨v, hv_union, rfl⟩
    exact Finset.disjoint_left.mp hDisj_t (hPullVert hCarrSub hw_tp) hv_union
  have hD13_p :
      ∃ f_pre_p ∈ tris_A_left_p,
        ∀ t_p ∈ K_plus.tets, (zhTetFinset t_p ∩ f_pre_p).Nonempty →
          Disjoint (zhTetFinset t_p)
            (X₀'_plus ∪ (X₀_ref_plus \ C_star_ref_plus) ∪
              surf2Verts K_plus.n tris_rem_p ∪
              surf2Verts K_plus.n tris_A_right_p) ∧
          (∀ v_p ∈ zhTetFinset t_p, ∀ f_bp : Finset (Fin K_plus.n),
            K_plus.isBdryFace f_bp → v_p ∉ f_bp) := by
    obtain ⟨f_pre, hf_pre_mem, hf_pre_iso⟩ := hD13
    refine ⟨imgE f_pre, List.mem_map_of_mem hf_pre_mem, ?_⟩
    intro t_p ht_p hne_p
    obtain ⟨t, ht, hBr, hCarrSub⟩ := hS11 t_p ht_p
    have hne_t : (zhTetFinset t ∩ f_pre).Nonempty := by
      rcases hne_p with ⟨w, hw⟩
      rcases Finset.mem_inter.mp hw with ⟨hw_tp, hw_fp⟩
      rcases Finset.mem_image.mp hw_fp with ⟨x, hx_fp, rfl⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hPullVert hCarrSub hw_tp, hx_fp⟩⟩
    obtain ⟨hDisj_t, hBdry_t⟩ := hf_pre_iso t ht hne_t
    have hDisj_t_X₀' : Disjoint (zhTetFinset t) X₀' :=
      Disjoint.mono_right
        ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
        hDisj_t
    have hnot_f₀ : ¬ (f₀ ⊆ zhTetFinset t) := fun hf₀_t =>
      Finset.disjoint_left.mp hDisj_t_X₀' (hf₀_t ha_in_f₀) (hf₀_sub_X₀' ha_in_f₀)
    have htp_eq : zhTetFinset t_p = imgE (zhTetFinset t) := by
      rcases hBr with ⟨hf₀_t, _⟩ | ⟨_, heq⟩
      · exact False.elim (hnot_f₀ hf₀_t)
      · exact heq
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hw_tp hw_rhs
      rw [htp_eq] at hw_tp
      rcases Finset.mem_image.mp hw_tp with ⟨v, hv_t, rfl⟩
      have hv_union :
          v ∈ X₀' ∪ (X₀_ref \ C_star_ref) ∪ surf2Verts K.n tris_rem ∪
            surf2Verts K.n tris_A_right := by
        rcases Finset.mem_union.mp hw_rhs with hw123 | hw4
        · rcases Finset.mem_union.mp hw123 with hw12 | hw3
          · rcases Finset.mem_union.mp hw12 with hw1 | hw2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ ((hCast_mem_X₀'p v).mp hw1)))
            · dsimp only [X₀_ref_plus, C_star_ref_plus] at hw2
              rw [← Finset.image_sdiff _ _ hInjCast] at hw2
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (hCast_mem_imgE.mp hw2)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (hCast_mem_imgE.mp (hSurfVertsMapSub tris_rem hw3)))
        · exact Finset.mem_union_right _
            (hCast_mem_imgE.mp (hSurfVertsMapSub tris_A_right hw4))
      exact Finset.disjoint_left.mp hDisj_t hv_t hv_union
    · intro v_p hvp_tp f_bp hfbp hvp_fbp
      rcases (hS4 f_bp).mp hfbp with ⟨f_b, hfb, rfl⟩
      rcases Finset.mem_image.mp hvp_fbp with ⟨v, hv_fb, rfl⟩
      exact hBdry_t v (hPullVert hCarrSub hvp_tp) f_b hfb hv_fb
  
  have hNodup_tris_post : tris_post.Nodup := hNodup_surf_K.filter _
  have hNodup_split_post : (tris_rem ++ (tris_D_neg ++ tris_D_pos)).Nodup :=
    hPerm_post.nodup_iff.mp hNodup_tris_post
  obtain ⟨_, hNodup_D_both, hDisj_rem_D⟩ := List.nodup_append.mp hNodup_split_post
  obtain ⟨hNodup_Dneg, _, hDisj_Dneg_Dpos⟩ := List.nodup_append.mp hNodup_D_both
  have hf₀_not_rem : f₀ ∉ tris_rem := fun hm =>
    hDisj_rem_D f₀ hm f₀ (List.mem_append_left _ hf_post_Dneg) rfl
  have hf₀_not_Dpos : f₀ ∉ tris_D_pos := fun hm =>
    hDisj_Dneg_Dpos f₀ hf_post_Dneg f₀ hm rfl
  have hf₀_not_pre_all : f₀ ∉ tris_pre :=
    fun hm => hf₀_not_ref (List.mem_filter.mp hm).1
  have hf₀_not_ALR : f₀ ∉ tris_A_left ++ tris_A_right := fun hm =>
    hf₀_not_pre_all (hPerm_pre.mem_iff.mpr (List.mem_append_right _ hm))
  have hf₀_not_AL : f₀ ∉ tris_A_left :=
    fun hm => hf₀_not_ALR (List.mem_append_left _ hm)
  have hf₀_not_AR : f₀ ∉ tris_A_right :=
    fun hm => hf₀_not_ALR (List.mem_append_right _ hm)
  have hCard3_rem : ∀ f ∈ tris_rem, f.card = 3 := by
    intro f hf
    have hf_post_m : f ∈ tris_post :=
      hPerm_post.mem_iff.mpr (List.mem_append_left _ hf)
    exact hClosed_X₀'.2.2.1 f (List.mem_filter.mp hf_post_m).1
  have hCard3_Dneg : ∀ f ∈ tris_D_neg, f.card = 3 := hPatch_Dneg.2.2.1
  have hCard3_Dpos : ∀ f ∈ tris_D_pos, f.card = 3 := hPatch_Dpos.2.2.1
  
  have hS_rem := hPatchSpec.1 K.n a b c tris_rem tris_rem_p
    hab hbc hca hf₀_not_rem (List.Perm.refl _)
  have hS_Dpos := hPatchSpec.1 K.n a b c tris_D_pos tris_D_pos_p
    hab hbc hca hf₀_not_Dpos (List.Perm.refl _)
  have hS_AL := hPatchSpec.1 K.n a b c tris_A_left tris_A_left_p
    hab hbc hca hf₀_not_AL (List.Perm.refl _)
  have hS_AR := hPatchSpec.1 K.n a b c tris_A_right tris_A_right_p
    hab hbc hca hf₀_not_AR (List.Perm.refl _)
  have hPerm_ALR_map :
      List.Perm (tris_A_left_p ++ tris_A_right_p) ((tris_A_left ++ tris_A_right).map imgE) := by
    dsimp only [tris_A_left_p, tris_A_right_p]
    rw [← List.map_append]
  have hS_ALR := hPatchSpec.1 K.n a b c (tris_A_left ++ tris_A_right)
    (tris_A_left_p ++ tris_A_right_p) hab hbc hca hf₀_not_ALR hPerm_ALR_map
  have hS_Dneg := hPatchSpec.2.1 K.n a b c tris_D_neg tris_D_neg_p
    hab hbc hca hf_post_Dneg hNodup_Dneg (List.Perm.refl _)
  have hPerm_Dboth_p :
      List.Perm (tris_D_neg_p ++ tris_D_pos_p)
        ((((tris_D_neg ++ tris_D_pos).erase f₀).map imgE) ++ [f₁, f₂, f₃]) := by
    rw [List.erase_append_left _ hf_post_Dneg, List.map_append]
    dsimp only [tris_D_neg_p, tris_D_pos_p]
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append (List.Perm.refl _) List.perm_append_comm
  have hS_Dboth := hPatchSpec.2.1 K.n a b c (tris_D_neg ++ tris_D_pos)
    (tris_D_neg_p ++ tris_D_pos_p) hab hbc hca
    (List.mem_append_left _ hf_post_Dneg) hNodup_D_both hPerm_Dboth_p
  
  let byst_p : Finset (Finset (Fin K_plus.n)) :=
    (fc1SurfComps K_plus X₀_ref_plus).erase C_star_ref_plus
  let postComps_p : Finset (Finset (Fin K_plus.n)) :=
    (fc1SurfComps K_plus X₀'_plus).filter (fun C' => C' ∉ byst_p)
  let tris_pre_p : List (Finset (Fin K_plus.n)) :=
    (fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ C_star_ref_plus))
  let tris_post_p : List (Finset (Fin K_plus.n)) :=
    (fc1SurfTris K_plus X₀'_plus).filter (fun f => decide (∃ C' ∈ postComps_p, f ⊆ C'))
  have hPerm_pre_p :
      List.Perm tris_pre_p (tris_rem_p ++ (tris_A_left_p ++ tris_A_right_p)) := by
    have h1 := (hPart3A_tris C_star_ref).trans (hPerm_pre.map imgE)
    rw [List.map_append, List.map_append] at h1
    exact h1
  have hByst_p_eq : byst_p = byst.image imgE := by
    dsimp only [byst_p, byst, C_star_ref_plus]
    rw [hPart3A_comps, ← Finset.image_erase hInjImgE]
  have hC₀p_in_postComps_p : C₀_plus ∈ postComps_p := by
    dsimp only [postComps_p]
    rw [Finset.mem_filter, hComps_post_eq, hByst_p_eq]
    refine ⟨Finset.mem_insert_self _ _, fun hm => ?_⟩
    rcases Finset.mem_image.mp hm with ⟨B, _, hB_eq⟩
    exact hv_last_not_imgE B (hB_eq ▸ Finset.mem_insert_self _ _)
  have hPerm_post_p :
      List.Perm tris_post_p (tris_rem_p ++ (tris_D_neg_p ++ tris_D_pos_p)) := by
    let pred_p : Finset (Fin (K.n + 1)) → Bool :=
      fun f => decide (∃ C' ∈ postComps_p, f ⊆ C')
    let pred_K : Finset (Fin K.n) → Bool :=
      fun g => decide (∃ C' ∈ postComps, g ⊆ C')
    have hStep1 :
        List.Perm tris_post_p
          (((((fc1SurfTris K X₀').erase f₀).map imgE) ++ [f₁, f₂, f₃]).filter pred_p) :=
      hPerm_post_all.filter pred_p
    rw [List.filter_append, List.filter_map] at hStep1
    have hf123_keep : ([f₁, f₂, f₃] : List (Finset (Fin (K.n + 1)))).filter pred_p =
        [f₁, f₂, f₃] := by
      have hf₁_C₀p : f₁ ⊆ C₀_plus := by
        intro w hw
        simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf₀_sub_C₀ ha_in_f₀))
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf₀_sub_C₀ hb_in_f₀))
      have hf₂_C₀p : f₂ ⊆ C₀_plus := by
        intro w hw
        simp only [f₂, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf₀_sub_C₀ hb_in_f₀))
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf₀_sub_C₀ hc_in_f₀))
      have hf₃_C₀p : f₃ ⊆ C₀_plus := by
        intro w hw
        simp only [f₃, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf₀_sub_C₀ hc_in_f₀))
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hf₀_sub_C₀ ha_in_f₀))
      have hp1 : pred_p f₁ = true := decide_eq_true ⟨C₀_plus, hC₀p_in_postComps_p, hf₁_C₀p⟩
      have hp2 : pred_p f₂ = true := decide_eq_true ⟨C₀_plus, hC₀p_in_postComps_p, hf₂_C₀p⟩
      have hp3 : pred_p f₃ = true := decide_eq_true ⟨C₀_plus, hC₀p_in_postComps_p, hf₃_C₀p⟩
      simp [List.filter, hp1, hp2, hp3]
    rw [hf123_keep] at hStep1
    have hPredEq : ∀ g ∈ (fc1SurfTris K X₀').erase f₀,
        (pred_p ∘ imgE) g = pred_K g := by
      intro g _
      dsimp only [Function.comp_apply, pred_p, pred_K]
      rw [decide_eq_decide]
      constructor
      · rintro ⟨C_p, hCp_mem, hg_sub_Cp⟩
        dsimp only [postComps_p] at hCp_mem
        rcases Finset.mem_filter.mp hCp_mem with ⟨hCp_comp, hCp_nbyst⟩
        rw [hComps_post_eq] at hCp_comp
        rcases Finset.mem_insert.mp hCp_comp with rfl | hCp_img
        · have hg_imgC₀ : imgE g ⊆ imgE C₀ := by
            intro w hw
            rcases Finset.mem_insert.mp (hg_sub_Cp hw) with rfl | hw'
            · exact False.elim (hv_last_not_imgE g hw)
            · exact hw'
          exact ⟨C₀, hC₀_in_postComps, (Finset.image_subset_image_iff hInjCast).mp hg_imgC₀⟩
        · rcases Finset.mem_image.mp hCp_img with ⟨C', hC'_er, rfl⟩
          have hC'_nbyst : C' ∉ byst := fun hm =>
            hCp_nbyst (hByst_p_eq ▸ Finset.mem_image_of_mem imgE hm)
          exact ⟨C', Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hC'_er, hC'_nbyst⟩,
            (Finset.image_subset_image_iff hInjCast).mp hg_sub_Cp⟩
      · rintro ⟨C', hC'_post, hg_sub_C'⟩
        by_cases hEqC₀ : C' = C₀
        · subst hEqC₀
          exact ⟨C₀_plus, hC₀p_in_postComps_p,
            (Finset.image_subset_image hg_sub_C').trans (Finset.subset_insert _ _)⟩
        · rcases Finset.mem_filter.mp hC'_post with ⟨hC'_comp, hC'_nbyst⟩
          have hC'_er : C' ∈ (fc1SurfComps K X₀').erase C₀ :=
            Finset.mem_erase.mpr ⟨hEqC₀, hC'_comp⟩
          have hImg_in_post : imgE C' ∈ postComps_p := by
            dsimp only [postComps_p]
            rw [Finset.mem_filter, hComps_post_eq, hByst_p_eq]
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem imgE hC'_er), ?_⟩
            intro hm
            rcases Finset.mem_image.mp hm with ⟨B, hB, hBeq⟩
            exact hC'_nbyst (hInjImgE hBeq ▸ hB)
          exact ⟨imgE C', hImg_in_post, Finset.image_subset_image hg_sub_C'⟩
    rw [List.filter_congr hPredEq] at hStep1
    have hCommEraseFilter :
        List.Perm (((fc1SurfTris K X₀').erase f₀).filter pred_K)
          (tris_post.erase f₀) := by
      rw [List.perm_ext_iff_of_nodup
        ((hNodup_surf_K.erase f₀).filter _) (hNodup_tris_post.erase f₀)]
      intro g
      rw [List.mem_filter, hNodup_surf_K.mem_erase_iff, hNodup_tris_post.mem_erase_iff]
      dsimp only [tris_post, pred_K]
      rw [List.mem_filter]
      exact and_assoc
    have hEraseSplit :
        List.Perm (tris_post.erase f₀)
          (tris_rem ++ ((tris_D_neg.erase f₀) ++ tris_D_pos)) := by
      have h1 := hPerm_post.erase f₀
      rw [List.erase_append_right _ hf₀_not_rem,
          List.erase_append_left _ hf_post_Dneg] at h1
      exact h1
    have hMapSplit :
        List.Perm ((((fc1SurfTris K X₀').erase f₀).filter pred_K).map imgE ++ [f₁, f₂, f₃])
          (tris_rem_p ++ (tris_D_neg_p ++ tris_D_pos_p)) := by
      have hM := (hCommEraseFilter.trans hEraseSplit).map imgE
      rw [List.map_append, List.map_append] at hM
      refine (List.Perm.append hM (List.Perm.refl [f₁, f₂, f₃])).trans ?_
      dsimp only [tris_rem_p, tris_D_neg_p, tris_D_pos_p]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      exact List.Perm.append (List.Perm.refl _)
        (List.Perm.append (List.Perm.refl _) List.perm_append_comm)
    exact hStep1.trans hMapSplit
  
  have hBiUnionImg : ∀ S : Finset (Finset (Fin K.n)),
      Finset.biUnion (S.image imgE) id = imgE (Finset.biUnion S id) := by
    intro S
    ext w
    simp only [imgE, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨s_p, hs_p, hws⟩
      rcases Finset.mem_image.mp hs_p with ⟨s, hsS, rfl⟩
      rcases Finset.mem_image.mp hws with ⟨v, hvs, rfl⟩
      exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr ⟨s, hsS, hvs⟩, rfl⟩
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨v, hvU, rfl⟩
      rcases Finset.mem_biUnion.mp hvU with ⟨s, hsS, hvs⟩
      exact ⟨s.image Fin.castSucc, Finset.mem_image_of_mem _ hsS, Finset.mem_image_of_mem _ hvs⟩
  have hRem_ne_p : tris_rem_p ≠ [] := by
    dsimp only [tris_rem_p]
    rw [ne_eq, List.map_eq_nil_iff]
    exact hRem_ne
  have hDisj_D_p :
      Disjoint (surf2Verts K_plus.n tris_D_neg_p) (surf2Verts K_plus.n tris_D_pos_p) := by
    change Disjoint (surf2Verts (K.n + 1) tris_D_neg_p) (surf2Verts (K.n + 1) tris_D_pos_p)
    rw [hS_Dneg.1, hS_Dpos.1, Finset.disjoint_insert_left]
    exact ⟨hv_last_not_imgE _, (Finset.disjoint_image hInjCast).mpr hDisj_D⟩
  have hInterV_A_p :
      surf2Verts K_plus.n tris_rem_p ∩ surf2Verts K_plus.n (tris_A_left_p ++ tris_A_right_p) =
        Finset.biUnion (R_neg_p ∪ R_pos_p) id := by
    change surf2Verts (K.n + 1) tris_rem_p ∩
      surf2Verts (K.n + 1) (tris_A_left_p ++ tris_A_right_p) = _
    rw [hS_rem.1, hS_ALR.1]
    change imgE (surf2Verts K.n tris_rem) ∩
      imgE (surf2Verts K.n (tris_A_left ++ tris_A_right)) = _
    rw [← Finset.image_inter _ _ hInjCast, hInterV_A]
    dsimp only [R_neg_p, R_pos_p]
    rw [← Finset.image_union, hBiUnionImg]
  have hInterV_D_p :
      surf2Verts K_plus.n tris_rem_p ∩ surf2Verts K_plus.n (tris_D_neg_p ++ tris_D_pos_p) =
        Finset.biUnion (R_neg_p ∪ R_pos_p) id := by
    change surf2Verts (K.n + 1) tris_rem_p ∩
      surf2Verts (K.n + 1) (tris_D_neg_p ++ tris_D_pos_p) = _
    rw [hS_rem.1, hS_Dboth.1]
    have hDropLast :
        imgE (surf2Verts K.n tris_rem) ∩
          insert v_last (imgE (surf2Verts K.n (tris_D_neg ++ tris_D_pos))) =
        imgE (surf2Verts K.n tris_rem) ∩
          imgE (surf2Verts K.n (tris_D_neg ++ tris_D_pos)) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hw1, rfl | hw2⟩
        · exact False.elim (hv_last_not_imgE _ hw1)
        · exact ⟨hw1, hw2⟩
      · rintro ⟨hw1, hw2⟩
        exact ⟨hw1, Or.inr hw2⟩
    rw [hDropLast, ← Finset.image_inter _ _ hInjCast, hInterV_D]
    dsimp only [R_neg_p, R_pos_p]
    rw [← Finset.image_union, hBiUnionImg]
  have hInterE_A_p :
      surf2Edges K_plus.n tris_rem_p ∩ surf2Edges K_plus.n (tris_A_left_p ++ tris_A_right_p) =
        R_neg_p ∪ R_pos_p := by
    change surf2Edges (K.n + 1) tris_rem_p ∩
      surf2Edges (K.n + 1) (tris_A_left_p ++ tris_A_right_p) = _
    rw [hS_rem.2.1, hS_ALR.2.1, ← Finset.image_inter _ _ hInjImgE, hInterE_A, Finset.image_union]
  have hInterE_D_p :
      surf2Edges K_plus.n tris_rem_p ∩ surf2Edges K_plus.n (tris_D_neg_p ++ tris_D_pos_p) =
        R_neg_p ∪ R_pos_p := by
    change surf2Edges (K.n + 1) tris_rem_p ∩
      surf2Edges (K.n + 1) (tris_D_neg_p ++ tris_D_pos_p) = _
    rw [hS_rem.2.1, hS_Dboth.2.1]
    have hDropSpokes :
        (surf2Edges K.n tris_rem).image imgE ∩
          ((surf2Edges K.n (tris_D_neg ++ tris_D_pos)).image imgE ∪
            {{v_last, Fin.castSucc a}, {v_last, Fin.castSucc b}, {v_last, Fin.castSucc c}}) =
        (surf2Edges K.n tris_rem).image imgE ∩
          (surf2Edges K.n (tris_D_neg ++ tris_D_pos)).image imgE := by
      ext e_p
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨he1, he2 | hsp⟩
        · exact ⟨he1, he2⟩
        · rcases Finset.mem_image.mp he1 with ⟨e, _, rfl⟩
          have hvl : v_last ∈ imgE e := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
            rcases hsp with h1 | h2 | h3 <;> [rw [h1]; rw [h2]; rw [h3]] <;> simp
          exact False.elim (hv_last_not_imgE e hvl)
      · rintro ⟨he1, he2⟩
        exact ⟨he1, Or.inl he2⟩
    rw [hDropSpokes, ← Finset.image_inter _ _ hInjImgE, hInterE_D, Finset.image_union]
  have hSub_Rneg_p : ∀ e_p ∈ R_neg_p, e_p ∈ surf2Edges K_plus.n tris_D_neg_p := by
    intro e_p hep
    change e_p ∈ surf2Edges (K.n + 1) tris_D_neg_p
    rw [hS_Dneg.2.1]
    rcases Finset.mem_image.mp hep with ⟨e, he, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem imgE (hSub_Rneg e he))
  have hSub_Rpos_p : ∀ e_p ∈ R_pos_p, e_p ∈ surf2Edges K_plus.n tris_D_pos_p := by
    intro e_p hep
    change e_p ∈ surf2Edges (K.n + 1) tris_D_pos_p
    rw [hS_Dpos.2.1]
    rcases Finset.mem_image.mp hep with ⟨e, he, rfl⟩
    exact Finset.mem_image_of_mem imgE (hSub_Rpos e he)
  have hInterV_ALR_p :
      surf2Verts K_plus.n tris_A_left_p ∩ surf2Verts K_plus.n tris_A_right_p =
        Finset.biUnion (I₁_p ∪ I₂_p) id := by
    change surf2Verts (K.n + 1) tris_A_left_p ∩ surf2Verts (K.n + 1) tris_A_right_p = _
    rw [hS_AL.1, hS_AR.1]
    change imgE (surf2Verts K.n tris_A_left) ∩ imgE (surf2Verts K.n tris_A_right) = _
    rw [← Finset.image_inter _ _ hInjCast, hInterV_ALR]
    dsimp only [I₁_p, I₂_p]
    rw [← Finset.image_union, hBiUnionImg]
  have hInterE_ALR_p :
      surf2Edges K_plus.n tris_A_left_p ∩ surf2Edges K_plus.n tris_A_right_p =
        I₁_p ∪ I₂_p := by
    change surf2Edges (K.n + 1) tris_A_left_p ∩ surf2Edges (K.n + 1) tris_A_right_p = _
    rw [hS_AL.2.1, hS_AR.2.1, ← Finset.image_inter _ _ hInjImgE, hInterE_ALR, Finset.image_union]
  have hDisj_ALR_tris_p : Disjoint tris_A_left_p.toFinset tris_A_right_p.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [List.mem_toFinset] at hxL hxR
    rcases List.mem_map.mp hxL with ⟨fL, hfL, rfl⟩
    rcases List.mem_map.mp hxR with ⟨fR, hfR, hEq⟩
    have hfEq : fL = fR := hInjImgE hEq.symm
    subst hfEq
    exact Finset.disjoint_left.mp hDisj_ALR_tris
      (List.mem_toFinset.mpr hfL) (List.mem_toFinset.mpr hfR)
  
  have hPart4_neg := hPatchSpec.2.2.2 K.n a b c
    (surf2Carrier K.n tris_rem) (surf2Carrier K.n tris_D_neg)
    (surf2Carrier (K.n + 1) tris_rem_p) (surf2Carrier (K.n + 1) tris_D_neg_p)
    hab hbc hca
    (hS_rem.2.2.1 hCard3_rem) (hS_Dneg.2.2.1 hCard3_Dneg)
  obtain ⟨hCont_gneg_p, hEnds_gneg_p, hMaps_gneg_p, hEss_gneg_p⟩ :=
    hPart4_neg.1 γ_neg hCont_gneg hEnds_gneg hMaps_gneg hEss_gneg
  have hRetr_neg_p := hPart4_neg.2 hRetr_neg
  have hPart4_pos := hPatchSpec.2.2.2 K.n a b c
    (surf2Carrier K.n tris_rem) (surf2Carrier K.n tris_D_pos)
    (surf2Carrier (K.n + 1) tris_rem_p) (surf2Carrier (K.n + 1) tris_D_pos_p)
    hab hbc hca
    (hS_rem.2.2.1 hCard3_rem) (hS_Dpos.2.2.1 hCard3_Dpos)
  obtain ⟨hCont_gpos_p, hEnds_gpos_p, hMaps_gpos_p, hEss_gpos_p⟩ :=
    hPart4_pos.1 γ_pos hCont_gpos hEnds_gpos hMaps_gpos hEss_gpos
  have hRetr_pos_p := hPart4_pos.2 hRetr_pos
  have hD14_p :
      let postComps := (fc1SurfComps K_plus X₀'_plus).filter
        (fun C' => C' ∉ (fc1SurfComps K_plus X₀_ref_plus).erase C_star_ref_plus)
      let tris_pre := (fc1SurfTris K_plus X₀_ref_plus).filter
        (fun f => decide (f ⊆ C_star_ref_plus))
      let tris_post := (fc1SurfTris K_plus X₀'_plus).filter
        (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
      tris_rem_p ≠ [] ∧
      IsFC1SContractiblePatch K_plus.n tris_D_neg_p ∧
      IsFC1SContractiblePatch K_plus.n tris_D_pos_p ∧
      IsFC1SContractiblePatch K_plus.n tris_A_left_p ∧
      IsFC1SContractiblePatch K_plus.n tris_A_right_p ∧
      List.Perm tris_pre (tris_rem_p ++ (tris_A_left_p ++ tris_A_right_p)) ∧
      List.Perm tris_post (tris_rem_p ++ (tris_D_neg_p ++ tris_D_pos_p)) ∧
      Disjoint (surf2Verts K_plus.n tris_D_neg_p) (surf2Verts K_plus.n tris_D_pos_p) ∧
      R_neg_p.Nonempty ∧ R_pos_p.Nonempty ∧ Disjoint R_neg_p R_pos_p ∧
      (Finset.biUnion R_neg_p id).card = R_neg_p.card ∧
      (Finset.biUnion R_pos_p id).card = R_pos_p.card ∧
      Disjoint (Finset.biUnion R_neg_p id) (Finset.biUnion R_pos_p id) ∧
      surf2Verts K_plus.n tris_rem_p ∩ surf2Verts K_plus.n (tris_A_left_p ++ tris_A_right_p) =
        Finset.biUnion (R_neg_p ∪ R_pos_p) id ∧
      surf2Verts K_plus.n tris_rem_p ∩ surf2Verts K_plus.n (tris_D_neg_p ++ tris_D_pos_p) =
        Finset.biUnion (R_neg_p ∪ R_pos_p) id ∧
      surf2Edges K_plus.n tris_rem_p ∩ surf2Edges K_plus.n (tris_A_left_p ++ tris_A_right_p) =
        R_neg_p ∪ R_pos_p ∧
      surf2Edges K_plus.n tris_rem_p ∩ surf2Edges K_plus.n (tris_D_neg_p ++ tris_D_pos_p) =
        R_neg_p ∪ R_pos_p ∧
      (∀ e ∈ R_neg_p, e ∈ surf2Edges K_plus.n tris_D_neg_p) ∧
      (∀ e ∈ R_pos_p, e ∈ surf2Edges K_plus.n tris_D_pos_p) ∧
      I₁_p.Nonempty ∧ I₂_p.Nonempty ∧ Disjoint I₁_p I₂_p ∧
      Disjoint (Finset.biUnion I₁_p id) (Finset.biUnion I₂_p id) ∧
      (Finset.biUnion I₁_p id).card = I₁_p.card + 1 ∧
      (Finset.biUnion I₂_p id).card = I₂_p.card + 1 ∧
      surf2Verts K_plus.n tris_A_left_p ∩ surf2Verts K_plus.n tris_A_right_p =
        Finset.biUnion (I₁_p ∪ I₂_p) id ∧
      surf2Edges K_plus.n tris_A_left_p ∩ surf2Edges K_plus.n tris_A_right_p = I₁_p ∪ I₂_p ∧
      Disjoint tris_A_left_p.toFinset tris_A_right_p.toFinset ∧
      ContinuousOn γ_neg_p (Set.Icc (0 : ℝ) 1) ∧ γ_neg_p 0 = γ_neg_p 1 ∧
      Set.MapsTo γ_neg_p (Set.Icc (0 : ℝ) 1)
        (surf2Carrier K_plus.n tris_rem_p ∩ surf2Carrier K_plus.n tris_D_neg_p) ∧
      ¬ IsZHNullhomotopicLoopIn (surf2Carrier K_plus.n tris_rem_p) γ_neg_p ∧
      ContinuousOn γ_pos_p (Set.Icc (0 : ℝ) 1) ∧ γ_pos_p 0 = γ_pos_p 1 ∧
      Set.MapsTo γ_pos_p (Set.Icc (0 : ℝ) 1)
        (surf2Carrier K_plus.n tris_rem_p ∩ surf2Carrier K_plus.n tris_D_pos_p) ∧
      ¬ IsZHNullhomotopicLoopIn (surf2Carrier K_plus.n tris_rem_p) γ_pos_p ∧
      (∃ p_neg ∈ surf2Carrier K_plus.n tris_D_neg_p \ surf2Carrier K_plus.n tris_rem_p,
        ∃ r_neg : (Fin K_plus.n → ℝ) → (Fin K_plus.n → ℝ),
          ContinuousOn r_neg (surf2Carrier K_plus.n tris_D_neg_p \ {p_neg}) ∧
          Set.MapsTo r_neg (surf2Carrier K_plus.n tris_D_neg_p \ {p_neg})
            (surf2Carrier K_plus.n tris_rem_p ∩ surf2Carrier K_plus.n tris_D_neg_p) ∧
          (∀ w ∈ surf2Carrier K_plus.n tris_rem_p ∩ surf2Carrier K_plus.n tris_D_neg_p,
            r_neg w = w)) ∧
      (∃ p_pos ∈ surf2Carrier K_plus.n tris_D_pos_p \ surf2Carrier K_plus.n tris_rem_p,
        ∃ r_pos : (Fin K_plus.n → ℝ) → (Fin K_plus.n → ℝ),
          ContinuousOn r_pos (surf2Carrier K_plus.n tris_D_pos_p \ {p_pos}) ∧
          Set.MapsTo r_pos (surf2Carrier K_plus.n tris_D_pos_p \ {p_pos})
            (surf2Carrier K_plus.n tris_rem_p ∩ surf2Carrier K_plus.n tris_D_pos_p) ∧
          (∀ w ∈ surf2Carrier K_plus.n tris_rem_p ∩ surf2Carrier K_plus.n tris_D_pos_p,
            r_pos w = w)) := by
    dsimp only [tris_pre_p, tris_post_p, postComps_p, byst_p] at hPerm_pre_p hPerm_post_p
    dsimp only
    refine ⟨hRem_ne_p,
      hS_Dneg.2.2.2.2 hPatch_Dneg,
      hS_Dpos.2.2.2.2 hPatch_Dpos,
      hS_AL.2.2.2.2 hPatch_AL,
      hS_AR.2.2.2.2 hPatch_AR,
      hPerm_pre_p, hPerm_post_p, hDisj_D_p,
      hRneg_ne.image imgE, hRpos_ne.image imgE, (Finset.disjoint_image hInjImgE).mpr hDisj_R,
      ?_, ?_, ?_,
      hInterV_A_p, hInterV_D_p, hInterE_A_p, hInterE_D_p, hSub_Rneg_p, hSub_Rpos_p,
      hI1_ne.image imgE, hI2_ne.image imgE, (Finset.disjoint_image hInjImgE).mpr hDisj_I,
      ?_, ?_, ?_,
      hInterV_ALR_p, hInterE_ALR_p, hDisj_ALR_tris_p,
      hCont_gneg_p, hEnds_gneg_p, hMaps_gneg_p, hEss_gneg_p,
      hCont_gpos_p, hEnds_gpos_p, hMaps_gpos_p, hEss_gpos_p,
      hRetr_neg_p, hRetr_pos_p⟩
    · dsimp only [R_neg_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hInjCast,
          Finset.card_image_of_injective _ hInjImgE, hCard_Rneg]
    · dsimp only [R_pos_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hInjCast,
          Finset.card_image_of_injective _ hInjImgE, hCard_Rpos]
    · dsimp only [R_neg_p, R_pos_p]
      rw [hBiUnionImg, hBiUnionImg]
      exact (Finset.disjoint_image hInjCast).mpr hDisj_Rverts
    · dsimp only [I₁_p, I₂_p]
      rw [hBiUnionImg, hBiUnionImg]
      exact (Finset.disjoint_image hInjCast).mpr hDisj_Iverts
    · dsimp only [I₁_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hInjCast,
          Finset.card_image_of_injective _ hInjImgE, hCard_I1]
    · dsimp only [I₂_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hInjCast,
          Finset.card_image_of_injective _ hInjImgE, hCard_I2]
  have hDecomp_plus :
      FC1SPGDecompWithWitness K₁ X₀₁ C_star K_plus X₀'_plus ι_ref_plus
        X₀_ref_plus C_star_ref_plus :=
    ⟨hC_star, hInj_ref_p, hImg_ref_p, hC_star_ref_p,
     tris_rem_p, tris_A_left_p, tris_A_right_p, tris_D_neg_p, tris_D_pos_p,
     R_neg_p, R_pos_p, I₁_p, I₂_p, γ_neg_p, γ_pos_p,
     hD1_p, hD2_p, hD3_p, hD4_p, hD5_p, hD6_p, hD7_p, hD8_p, hD9_p, hD10_p,
     hD11_p, hD12_p, hD13_p, hD14_p⟩
  exact ⟨K_plus, ι_K_plus, f_minus_K_plus, X₀'_plus, σ_side'_plus, W_loop'_plus,
    ι_ref_plus, X₀_ref_plus, C_star_ref_plus,
    hState_plus, hFac_plus, hDecomp_plus, hCard_X₀'_plus, hCard_X₀_ref_plus⟩


theorem fc1spg_eq_mode2_pre_step : FC1SPGStellarShellSpec →
    FC1SPGEqSurf2PatchSpec →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K X₀' : Finset (Fin K.n))
      (σ_side' : Fin K.n → ℤ)
      (W_loop' : List (Fin K.n))
      (ι_ref : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (X₀_ref C_star_ref : Finset (Fin K.n)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' W_loop' →
      (∀ w : Fin K.n → ℝ, ι_K w = ι₁ (ι_ref w)) →
      FC1SPGDecompWithWitness K₁ X₀₁ C_star K X₀' ι_ref X₀_ref C_star_ref →
      ∃ (K_plus : ZHCombMan3)
        (ι_K_plus : (Fin K_plus.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K_plus X₀'_plus : Finset (Fin K_plus.n))
        (σ_side'_plus : Fin K_plus.n → ℤ)
        (W_loop'_plus : List (Fin K_plus.n))
        (ι_ref_plus : (Fin K_plus.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref_plus C_star_ref_plus : Finset (Fin K_plus.n)),
        IsFC1SliceState W₁₁ t₀ K_plus ι_K_plus f_minus_K_plus X₀'_plus σ_side'_plus W_loop'_plus ∧
        (∀ w : Fin K_plus.n → ℝ, ι_K_plus w = ι₁ (ι_ref_plus w)) ∧
        FC1SPGDecompWithWitness K₁ X₀₁ C_star K_plus X₀'_plus ι_ref_plus X₀_ref_plus C_star_ref_plus ∧
        X₀'_plus.card = X₀'.card ∧
        X₀_ref_plus.card = X₀_ref.card + 1 :=
by
  have hBary :
      ∀ (N M : ℕ) (a b c : Fin N)
        (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ))
        (f_star : Finset (Fin M)),
        a ≠ b → b ≠ c → c ≠ a →
        let f₀ : Finset (Fin N) := {a, b, c}
        let π_step := fc1spgPiStep a b c
        let L_plus := L.comp π_step
        let v_last : Fin (N + 1) := Fin.last N
        Set.InjOn L (zhSimplexCarrier N f₀) →
        L '' zhSimplexCarrier N f₀ ⊆ zhSimplexCarrier M f_star →
        (∀ v : Fin N, L_plus (Pi.single (Fin.castSucc v) 1) = L (Pi.single v 1)) ∧
        (∀ s : Finset (Fin N),
          L_plus '' zhSimplexCarrier (N + 1) (s.image Fin.castSucc) =
            L '' zhSimplexCarrier N s) ∧
        (∀ s_old : Finset (Fin M),
          L_plus (Pi.single v_last 1) ∈ zhSimplexCarrier M s_old ↔
            L '' zhSimplexCarrier N f₀ ⊆ zhSimplexCarrier M s_old) ∧
        (∀ (s_plus : Finset (Fin (N + 1))) (s_old : Finset (Fin M)),
          v_last ∈ s_plus →
          s_plus ⊆ insert v_last (f₀.image Fin.castSucc) →
          (L_plus '' zhSimplexCarrier (N + 1) s_plus ⊆ zhSimplexCarrier M s_old ↔
            L '' zhSimplexCarrier N f₀ ⊆ zhSimplexCarrier M s_old)) ∧
        (∀ s_old : Finset (Fin M),
          s_old.card ≤ 2 →
          L_plus (Pi.single v_last 1) ∉ zhSimplexCarrier M s_old) := by
    intro N M a b c L f_star hab hbc hca f₀ π_step L_plus v_last hInj hStar
    have hSingleMem : ∀ {K : ℕ} (s : Finset (Fin K)) (u : Fin K),
        u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier K s := by
      intro K s u hu
      refine ⟨fun i => ?_, Fintype.sum_pi_single' u (1 : ℝ), fun i hi => ?_⟩
      · by_cases h : i = u
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · have hne : i ≠ u := fun h => hi (h ▸ hu)
        exact Pi.single_eq_of_ne hne _
    have hHullCrit : ∀ {N' M' : ℕ} (L' : (Fin N' → ℝ) →ₗ[ℝ] (Fin M' → ℝ))
        (s : Finset (Fin N')) (s_old : Finset (Fin M')),
        L' '' zhSimplexCarrier N' s ⊆ zhSimplexCarrier M' s_old ↔
          ∀ u ∈ s, L' (Pi.single u 1) ∈ zhSimplexCarrier M' s_old := by
      intro N' M' L' s s_old
      constructor
      · intro hSub u hu
        exact hSub ⟨Pi.single u 1, hSingleMem s u hu, rfl⟩
      · rintro hVerts _ ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
        have hw_decomp : w = ∑ u ∈ s, w u • Pi.single u (1 : ℝ) := by
          ext i
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul]
          by_cases hi : i ∈ s
          · rw [Finset.sum_eq_single i]
            · simp
            · intro u _ hui; simp [Pi.single_eq_of_ne (Ne.symm hui)]
            · intro hi'; exact False.elim (hi' hi)
          · rw [hw_supp i hi]
            symm
            refine Finset.sum_eq_zero fun u hu => ?_
            have hui : i ≠ u := fun h => hi (h ▸ hu)
            simp [Pi.single_eq_of_ne hui]
        have hLw : L' w = ∑ u ∈ s, w u • L' (Pi.single u 1) := by
          conv_lhs => rw [hw_decomp]
          rw [map_sum]
          exact Finset.sum_congr rfl fun u _ => map_smul L' (w u) _
        have hws_sum : ∑ u ∈ s, w u = 1 := by
          rw [← hw_sum]
          exact Finset.sum_subset (Finset.subset_univ s) fun u _ hu => hw_supp u hu
        rw [hLw]
        refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
        · rw [Finset.sum_apply]
          refine Finset.sum_nonneg fun u hu => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (hw_nn u) ((hVerts u hu).1 j)
        · simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          have h1 : ∀ u ∈ s, ∑ x : Fin M', w u * L' (Pi.single u 1) x = w u := by
            intro u hu
            rw [← Finset.mul_sum, (hVerts u hu).2.1, mul_one]
          rw [Finset.sum_congr rfl h1, hws_sum]
        · rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun u hu => ?_
          simp only [Pi.smul_apply, smul_eq_mul, (hVerts u hu).2.2 j hj, mul_zero]
    have hPiEval : ∀ (w : Fin (N + 1) → ℝ) (u : Fin N),
        π_step w u = w (Fin.castSucc u) +
          w v_last * ((1 / 3 : ℝ) *
            ((Pi.single a (1 : ℝ) : Fin N → ℝ) u +
             (Pi.single b (1 : ℝ) : Fin N → ℝ) u +
             (Pi.single c (1 : ℝ) : Fin N → ℝ) u)) := by
      intro w u
      dsimp [π_step, fc1spgPiStep, v_last]
      rw [Finset.sum_apply]
      have hsum : ∑ v : Fin N, (w (Fin.castSucc v) • (Pi.single v (1 : ℝ) : Fin N → ℝ)) u =
          w (Fin.castSucc u) := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [Pi.single_eq_of_ne (Ne.symm hvu)]
        · intro hu'; exact False.elim (hu' (Finset.mem_univ u))
      rw [hsum]
    have hPiCast : ∀ v : Fin N, π_step (Pi.single (Fin.castSucc v) 1) = Pi.single v 1 := by
      intro v
      ext u
      rw [hPiEval]
      have hlast : (Pi.single (Fin.castSucc v) (1 : ℝ) : Fin (N + 1) → ℝ) v_last = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_ne_last v).symm _
      have hcs : (Pi.single (Fin.castSucc v) (1 : ℝ) : Fin (N + 1) → ℝ) (Fin.castSucc u) =
          (Pi.single v (1 : ℝ) : Fin N → ℝ) u := by
        by_cases huv : u = v
        · subst huv; simp
        · rw [Pi.single_eq_of_ne (fun h => huv (Fin.castSucc_injective N h)),
              Pi.single_eq_of_ne huv]
      rw [hlast, hcs]; ring
    have hPiLast : π_step (Pi.single v_last 1) =
        (1 / 3 : ℝ) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) := by
      ext u
      rw [hPiEval]
      have hcs : (Pi.single v_last (1 : ℝ) : Fin (N + 1) → ℝ) (Fin.castSucc u) = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_ne_last u) _
      have hlast : (Pi.single v_last (1 : ℝ) : Fin (N + 1) → ℝ) v_last = 1 :=
        Pi.single_eq_same _ _
      rw [hcs, hlast]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hClause1 : ∀ v : Fin N, L_plus (Pi.single (Fin.castSucc v) 1) = L (Pi.single v 1) := by
      intro v
      change L (π_step (Pi.single (Fin.castSucc v) 1)) = L (Pi.single v 1)
      rw [hPiCast]
    have hClause2 : ∀ s : Finset (Fin N),
        L_plus '' zhSimplexCarrier (N + 1) (s.image Fin.castSucc) = L '' zhSimplexCarrier N s := by
      intro s
      have hPiImg : π_step '' zhSimplexCarrier (N + 1) (s.image Fin.castSucc) =
          zhSimplexCarrier N s := by
        ext z
        constructor
        · rintro ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
          have hv_not : v_last ∉ s.image Fin.castSucc := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro x _; exact Fin.castSucc_ne_last x
          have hw_last : w v_last = 0 := hw_supp v_last hv_not
          have hπw : ∀ u : Fin N, π_step w u = w (Fin.castSucc u) := by
            intro u; rw [hPiEval, hw_last]; ring
          refine ⟨fun u => by rw [hπw]; exact hw_nn _, ?_, fun u hu => ?_⟩
          · simp_rw [hπw]
            have h1 := Fin.sum_univ_castSucc w
            change ∑ i : Fin (N + 1), w i = (∑ i : Fin N, w i.castSucc) + w v_last at h1
            linarith
          · rw [hπw]
            apply hw_supp (Fin.castSucc u)
            simp only [Finset.mem_image, not_exists, not_and]
            intro x hx hEq
            exact hu (Fin.castSucc_injective N hEq ▸ hx)
        · rintro ⟨hz_nn, hz_sum, hz_supp⟩
          let w : Fin (N + 1) → ℝ := Fin.snoc z 0
          refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro j
            refine Fin.lastCases ?_ ?_ j
            · dsimp [w]; rw [Fin.snoc_last]
            · intro u; dsimp [w]; rw [Fin.snoc_castSucc]; exact hz_nn u
          · rw [Fin.sum_univ_castSucc]
            simp only [w, Fin.snoc_castSucc, Fin.snoc_last, hz_sum, add_zero]
          · intro j
            refine Fin.lastCases ?_ ?_ j
            · intro _; dsimp [w]; rw [Fin.snoc_last]
            · intro u hj
              dsimp [w]; rw [Fin.snoc_castSucc]
              exact hz_supp u (fun hu => hj (Finset.mem_image_of_mem Fin.castSucc hu))
          · ext u
            rw [hPiEval]
            dsimp [w, v_last]
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            ring
      change (L ∘ π_step) '' _ = _
      rw [Set.image_comp, hPiImg]
    have ha_f0 : a ∈ f₀ := by simp [f₀]
    have hb_f0 : b ∈ f₀ := by simp [f₀]
    have hc_f0 : c ∈ f₀ := by simp [f₀]
    have hwa_star : L (Pi.single a 1) ∈ zhSimplexCarrier M f_star :=
      (hHullCrit L f₀ f_star).mp hStar a ha_f0
    have hwb_star : L (Pi.single b 1) ∈ zhSimplexCarrier M f_star :=
      (hHullCrit L f₀ f_star).mp hStar b hb_f0
    have hwc_star : L (Pi.single c 1) ∈ zhSimplexCarrier M f_star :=
      (hHullCrit L f₀ f_star).mp hStar c hc_f0
    have hbary_mem : π_step (Pi.single v_last 1) ∈ zhSimplexCarrier N f₀ := by
      rw [hPiLast]
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        have h0 : ∀ x : Fin N, 0 ≤ (Pi.single x (1 : ℝ) : Fin N → ℝ) i := fun x => by
          by_cases hx : i = x
          · subst hx; simp
          · simp [Pi.single_eq_of_ne hx]
        have := h0 a; have := h0 b; have := h0 c; linarith
      · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib, Fintype.sum_pi_single']
        norm_num
      · simp only [f₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2.1, Pi.single_eq_of_ne hi.2.2]
        ring
    have hClause3 : ∀ s_old : Finset (Fin M),
        L_plus (Pi.single v_last 1) ∈ zhSimplexCarrier M s_old ↔
          L '' zhSimplexCarrier N f₀ ⊆ zhSimplexCarrier M s_old := by
      intro s_old
      constructor
      · intro hLast
        rw [hHullCrit]
        have hLlast : L_plus (Pi.single v_last 1) =
            (1 / 3 : ℝ) • (L (Pi.single a 1) + L (Pi.single b 1) + L (Pi.single c 1)) := by
          change L (π_step (Pi.single v_last 1)) = _
          rw [hPiLast, map_smul, map_add, map_add]
        have hSupp3 : ∀ j : Fin M, j ∉ s_old →
            L (Pi.single a 1) j = 0 ∧ L (Pi.single b 1) j = 0 ∧ L (Pi.single c 1) j = 0 := by
          intro j hj
          have h0 := hLast.2.2 j hj
          rw [hLlast] at h0
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0
          have ha0 := hwa_star.1 j
          have hb0 := hwb_star.1 j
          have hc0 := hwc_star.1 j
          exact ⟨by linarith, by linarith, by linarith⟩
        intro u hu
        simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨hwa_star.1, hwa_star.2.1, fun j hj => (hSupp3 j hj).1⟩
        · exact ⟨hwb_star.1, hwb_star.2.1, fun j hj => (hSupp3 j hj).2.1⟩
        · exact ⟨hwc_star.1, hwc_star.2.1, fun j hj => (hSupp3 j hj).2.2⟩
      · intro hSub
        exact hSub ⟨π_step (Pi.single v_last 1), hbary_mem, rfl⟩
    have hClause4 : ∀ (s_plus : Finset (Fin (N + 1))) (s_old : Finset (Fin M)),
        v_last ∈ s_plus →
        s_plus ⊆ insert v_last (f₀.image Fin.castSucc) →
        (L_plus '' zhSimplexCarrier (N + 1) s_plus ⊆ zhSimplexCarrier M s_old ↔
          L '' zhSimplexCarrier N f₀ ⊆ zhSimplexCarrier M s_old) := by
      intro s_plus s_old hv_in hs_sub
      rw [hHullCrit]
      constructor
      · intro hAll
        exact (hClause3 s_old).mp (hAll v_last hv_in)
      · intro hSub u_p hu_p
        have hmem := hs_sub hu_p
        simp only [Finset.mem_insert, Finset.mem_image] at hmem
        rcases hmem with rfl | ⟨u, hu, rfl⟩
        · exact (hClause3 s_old).mpr hSub
        · rw [hClause1 u]
          exact (hHullCrit L f₀ s_old).mp hSub u hu
    have hClause5 : ∀ s_old : Finset (Fin M),
        s_old.card ≤ 2 →
        L_plus (Pi.single v_last 1) ∉ zhSimplexCarrier M s_old := by
      intro s_old hcard hIn
      have hSub : L '' zhSimplexCarrier N f₀ ⊆ zhSimplexCarrier M s_old :=
        (hClause3 s_old).mp hIn
      have hVerts : ∀ v ∈ f₀, L (Pi.single v 1) ∈ zhSimplexCarrier M s_old :=
        (hHullCrit L f₀ s_old).mp hSub
      rcases s_old.eq_empty_or_nonempty with rfl | hne
      · have hwa := hVerts a ha_f0
        have hsum0 : ∑ j : Fin M, L (Pi.single a 1) j = 0 :=
          Finset.sum_eq_zero fun j _ => hwa.2.2 j (Finset.notMem_empty j)
        linarith [hwa.2.1]
      · have h12 : s_old.card ≤ 1 ∨ s_old.card = 2 := by omega
        rcases h12 with hle1 | heq2
        · obtain ⟨p, hp⟩ := hne
          have hSingleOld : ∀ u : Fin M → ℝ, u ∈ zhSimplexCarrier M s_old → u = Pi.single p 1 := by
            intro u ⟨_, hu_sum, hu_supp⟩
            have hunot : ∀ j : Fin M, j ≠ p → u j = 0 := by
              intro j hjp
              apply hu_supp j
              intro hjs
              exact hjp (Finset.card_le_one_iff.mp hle1 hjs hp)
            have hup : u p = 1 := by
              rw [← hu_sum, Finset.sum_eq_single p]
              · intro j _ hjp; exact hunot j hjp
              · intro hp'; exact False.elim (hp' (Finset.mem_univ p))
            ext j
            by_cases hjp : j = p
            · subst hjp; simp [hup]
            · rw [hunot j hjp, Pi.single_eq_of_ne hjp]
          have hLa : L (Pi.single a 1) = Pi.single p 1 := hSingleOld _ (hVerts a ha_f0)
          have hLb : L (Pi.single b 1) = Pi.single p 1 := hSingleOld _ (hVerts b hb_f0)
          have hab_eq : (Pi.single a (1 : ℝ) : Fin N → ℝ) = Pi.single b (1 : ℝ) :=
            hInj (hSingleMem f₀ a ha_f0) (hSingleMem f₀ b hb_f0) (hLa.trans hLb.symm)
          have hval := congrFun hab_eq a
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab] at hval
          norm_num at hval
        · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp heq2
          have hPairOld : ∀ u : Fin M → ℝ, u ∈ zhSimplexCarrier M {p, q} →
              u = (1 - u q) • Pi.single p 1 + u q • Pi.single q 1 := by
            intro u ⟨_, hu_sum, hu_supp⟩
            have hunot : ∀ j : Fin M, j ≠ p → j ≠ q → u j = 0 := by
              intro j hjp hjq
              apply hu_supp j
              simp [hjp, hjq]
            have hsum_pq : u p + u q = 1 := by
              rw [← hu_sum]
              have hsub : ∑ j ∈ ({p, q} : Finset (Fin M)), u j = ∑ j : Fin M, u j :=
                Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                  exact hunot j hj.1 hj.2
              rw [← hsub, Finset.sum_pair hpq]
            ext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hjp : j = p
            · subst hjp
              rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq]; linarith
            · by_cases hjq : j = q
              · subst hjq
                rw [Pi.single_eq_of_ne hpq.symm, Pi.single_eq_same]; ring
              · rw [hunot j hjp hjq, Pi.single_eq_of_ne hjp, Pi.single_eq_of_ne hjq]; ring
          let t : Fin N → ℝ := fun v => L (Pi.single v 1) q
          have hMed : ∀ x y z : Fin N, x ∈ f₀ → y ∈ f₀ → z ∈ f₀ →
              y ≠ x → y ≠ z → t x ≤ t y → t y ≤ t z → False := by
            intro x y z hx hy hz hyx hyz hxy hyz_le
            let θ : ℝ := if t x = t z then 0 else (t y - t x) / (t z - t x)
            have hθ0 : 0 ≤ θ := by
              dsimp [θ]
              split_ifs with hxz
              · norm_num
              · have hpos : 0 < t z - t x := by contrapose! hxz; linarith
                exact div_nonneg (by linarith) (le_of_lt hpos)
            have hθ1 : θ ≤ 1 := by
              dsimp [θ]
              split_ifs with hxz
              · norm_num
              · have hpos : 0 < t z - t x := by contrapose! hxz; linarith
                exact (div_le_one hpos).mpr (by linarith)
            have hθ_eq : (1 - θ) * t x + θ * t z = t y := by
              dsimp [θ]
              split_ifs with hxz
              · linarith
              · have hne_sub : t z - t x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
                calc (1 - (t y - t x) / (t z - t x)) * t x + ((t y - t x) / (t z - t x)) * t z
                    = t x + ((t y - t x) / (t z - t x)) * (t z - t x) := by ring
                  _ = t x + (t y - t x) := by rw [div_mul_cancel₀ _ hne_sub]
                  _ = t y := by ring
            let w_comb : Fin N → ℝ := (1 - θ) • Pi.single x 1 + θ • Pi.single z 1
            have hw_comb_mem : w_comb ∈ zhSimplexCarrier N f₀ := by
              refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
              · simp only [w_comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                have h1 : 0 ≤ (Pi.single x (1 : ℝ) : Fin N → ℝ) i := by
                  by_cases h : i = x; · subst h; simp
                  · simp [Pi.single_eq_of_ne h]
                have h2 : 0 ≤ (Pi.single z (1 : ℝ) : Fin N → ℝ) i := by
                  by_cases h : i = z; · subst h; simp
                  · simp [Pi.single_eq_of_ne h]
                nlinarith
              · simp only [w_comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
                ring
              · have hix : i ≠ x := fun h => hi (h ▸ hx)
                have hiz : i ≠ z := fun h => hi (h ▸ hz)
                simp [w_comb, Pi.single_eq_of_ne hix, Pi.single_eq_of_ne hiz]
            have hLx := hPairOld _ (hVerts x hx)
            have hLy := hPairOld _ (hVerts y hy)
            have hLz := hPairOld _ (hVerts z hz)
            have hL_eq : L w_comb = L (Pi.single y 1) := by
              dsimp [w_comb]
              rw [map_add, map_smul, map_smul, hLx, hLy, hLz]
              ext j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              change ((1 - θ) * ((1 - t x) * (Pi.single p (1 : ℝ) : Fin M → ℝ) j +
                        t x * (Pi.single q (1 : ℝ) : Fin M → ℝ) j) +
                      θ * ((1 - t z) * (Pi.single p (1 : ℝ) : Fin M → ℝ) j +
                        t z * (Pi.single q (1 : ℝ) : Fin M → ℝ) j)) =
                     (1 - t y) * (Pi.single p (1 : ℝ) : Fin M → ℝ) j +
                     t y * (Pi.single q (1 : ℝ) : Fin M → ℝ) j
              have h1p : (1 - θ) * (1 - t x) + θ * (1 - t z) = 1 - t y := by linarith
              calc (1 - θ) * ((1 - t x) * (Pi.single p (1 : ℝ) : Fin M → ℝ) j +
                       t x * (Pi.single q (1 : ℝ) : Fin M → ℝ) j) +
                     θ * ((1 - t z) * (Pi.single p (1 : ℝ) : Fin M → ℝ) j +
                       t z * (Pi.single q (1 : ℝ) : Fin M → ℝ) j)
                  = ((1 - θ) * (1 - t x) + θ * (1 - t z)) * (Pi.single p (1 : ℝ) : Fin M → ℝ) j +
                    ((1 - θ) * t x + θ * t z) * (Pi.single q (1 : ℝ) : Fin M → ℝ) j := by ring
                _ = (1 - t y) * (Pi.single p (1 : ℝ) : Fin M → ℝ) j +
                    t y * (Pi.single q (1 : ℝ) : Fin M → ℝ) j := by rw [h1p, hθ_eq]
            have hcomb_eq : w_comb = Pi.single y 1 :=
              hInj hw_comb_mem (hSingleMem f₀ y hy) hL_eq
            have hval := congrFun hcomb_eq y
            simp only [w_comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne hyx, Pi.single_eq_of_ne hyz, Pi.single_eq_same] at hval
            linarith
          rcases le_total (t a) (t b) with hab_t | hba_t
          · rcases le_total (t b) (t c) with hbc_t | hcb_t
            · exact hMed a b c ha_f0 hb_f0 hc_f0 hab.symm hbc hab_t hbc_t
            · rcases le_total (t a) (t c) with hac_t | hca_t
              · exact hMed a c b ha_f0 hc_f0 hb_f0 hca hbc.symm hac_t hcb_t
              · exact hMed c a b hc_f0 ha_f0 hb_f0 hca.symm hab hca_t hab_t
          · rcases le_total (t a) (t c) with hac_t | hca_t
            · exact hMed b a c hb_f0 ha_f0 hc_f0 hab hca.symm hba_t hac_t
            · rcases le_total (t b) (t c) with hbc_t | hcb_t
              · exact hMed b c a hb_f0 hc_f0 ha_f0 hbc.symm hca hbc_t hca_t
              · exact hMed c b a hc_f0 hb_f0 ha_f0 hbc hab.symm hcb_t hba_t
    exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5⟩
  
  have hStageA_lem :
      ∀ (hShellSpec : FC1SPGStellarShellSpec) (hPatchSpec : FC1SPGEqSurf2PatchSpec)
        (W₁₁ : ZHCombMan3) (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (K : ZHCombMan3) (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K X₀' X₀_ref : Finset (Fin K.n))
        (σ_side' : Fin K.n → ℤ) (W_loop' : List (Fin K.n))
        (a b c : Fin K.n),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' W_loop' →
        a ≠ b → b ≠ c → c ≠ a →
        ({a, b, c} : Finset (Fin K.n)) ∈ fc1SurfTris K X₀_ref →
        (∀ t' ∈ K.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) →
        (∀ t' ∈ K.tets, (zhTetFinset t' ∩ ({a, b, c} : Finset (Fin K.n))).Nonempty →
          Disjoint (zhTetFinset t') X₀' ∧
          (∀ v ∈ zhTetFinset t', ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b)) →
        let K_plus := fc1spgStellarTri K a b c
        let π_step := fc1spgPiStep a b c
        let σ_step := fc1spgSigmaStep a b c
        let v_last : Fin (K.n + 1) := Fin.last K.n
        let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
        let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
        let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
        let X₀'_plus := X₀'.image Fin.castSucc
        let X₀_ref_plus := insert v_last (X₀_ref.image Fin.castSucc)
        List.Perm (fc1SurfTris K_plus X₀'_plus)
          ((fc1SurfTris K X₀').map (fun f => f.image Fin.castSucc)) ∧
        List.Perm (fc1SurfTris K_plus X₀_ref_plus)
          ((((fc1SurfTris K X₀_ref).erase {a, b, c}).map (fun f => f.image Fin.castSucc)) ++
            [f₁, f₂, f₃]) ∧
        (∀ t_plus : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
          t_plus ∈ K_plus.tets → ¬ (zhTetFinset t_plus ⊆ X₀_ref_plus)) ∧
        IsFC1SliceState W₁₁ t₀ K_plus (ι_K.comp π_step) (f_minus_K.image Fin.castSucc)
          X₀'_plus (Fin.snoc σ_side' 1) (W_loop'.map Fin.castSucc) ∧
        X₀'_plus.card = X₀'.card ∧
        X₀_ref_plus.card = X₀_ref.card + 1 ∧
        ({a, b, c} : Finset (Fin K.n)) ∉ fc1SurfTris K X₀' ∧
        (∀ s_plus : Finset (Fin (K.n + 1)),
          (∃ t_plus ∈ K_plus.tets, zhTetFinset t_plus = s_plus) ↔
            ((∃ t ∈ K.tets, ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
                s_plus = (zhTetFinset t).image Fin.castSucc) ∨
             (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧
                (s_plus = insert v_last ((zhTetFinset t \ {a}).image Fin.castSucc) ∨
                 s_plus = insert v_last ((zhTetFinset t \ {b}).image Fin.castSucc) ∨
                 s_plus = insert v_last ((zhTetFinset t \ {c}).image Fin.castSucc))))) ∧
        (∀ f_plus : Finset (Fin (K.n + 1)),
          K_plus.isBdryFace f_plus ↔
            ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc) ∧
        (∀ t_plus : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
          t_plus ∈ K_plus.tets → (zhTetFinset t_plus ∩ X₀'_plus).Nonempty →
          ∃ t ∈ K.tets, zhTetFinset t_plus = (zhTetFinset t).image Fin.castSucc) ∧
        (∀ z : Fin K.n → ℝ, π_step (σ_step z) = z) ∧
        Set.MapsTo π_step K_plus.carrier K.carrier ∧
        Set.MapsTo σ_step K.carrier K_plus.carrier ∧
        (∀ w ∈ K_plus.carrier, σ_step (π_step w) = w) := by
    clear hBary
    intro hShellSpec hPatchSpec W₁₁ t₀ K ι_K f_minus_K X₀' X₀_ref σ_side' W_loop'
      a b c hState hab hbc hca hf₀_tris hNoTetRef hIsol
    dsimp only
    let K_plus : ZHCombMan3 := fc1spgStellarTri K a b c
    let π_step := fc1spgPiStep a b c
    let v_last : Fin (K.n + 1) := Fin.last K.n
    let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
    let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
    let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
    let X₀'_plus : Finset (Fin (K.n + 1)) := X₀'.image Fin.castSucc
    let X₀_ref_plus : Finset (Fin (K.n + 1)) := insert v_last (X₀_ref.image Fin.castSucc)
    let f₀ : Finset (Fin K.n) := {a, b, c}
    let F : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
    have hCast_inj : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    have hF_inj : Function.Injective F := Finset.image_injective hCast_inj
    have hv_not_img : ∀ S : Finset (Fin K.n), v_last ∉ S.image Fin.castSucc := by
      intro S hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hEq⟩
      exact Fin.castSucc_ne_last x hEq
    rcases hState with ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9,
      hSurfPost, hVertsPost, hNoTetPost, hChordPost, hTetIsolPost,
      hSigZero, hSigNonzero, hSigNoMix, hTwoSidedPost, hWalkLen, hWalkStep, hWalkCross⟩
    have hShellK : IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K :=
      ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9⟩
    have hf₀_unfold := hf₀_tris
    simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
      Finset.mem_powersetCard, decide_eq_true_eq] at hf₀_unfold
    rcases hf₀_unfold with ⟨⟨hf₀_sub_ref, hf₀_card⟩, hex_tet_f₀⟩
    have hNoBdry_f₀ : ∀ t ∈ K.tets, f₀ ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
      intro t ht hsub
      have ha_in : a ∈ zhTetFinset t ∩ f₀ :=
        Finset.mem_inter.mpr ⟨hsub (by simp [f₀]), by simp [f₀]⟩
      exact (hIsol t ht ⟨a, ha_in⟩).2
    obtain ⟨⟨t₁, ht₁, t₂, ht₂, u₁, u₂, ht12_ne, hu12_ne, hu₁_not_f₀, hu₂_not_f₀,
        ht₁_eq, ht₂_eq, ht_iff⟩,
      hS2, hShellPlus, hS4, hS5, _, _, hPiCast, _,
      hPiSigma, hMapsPi, hMapsSig, hSigPi, hS11, _, _, _⟩ :=
      hShellSpec W₁₁ t₀ K ι_K f_minus_K a b c hShellK hab hbc hca hex_tet_f₀ hNoBdry_f₀
    have hTetMeetPost : ∀ t_plus : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
        t_plus ∈ K_plus.tets →
        (zhTetFinset t_plus ∩ X₀'_plus).Nonempty →
        ∃ t ∈ K.tets, ¬ (f₀ ⊆ zhTetFinset t) ∧
          zhTetFinset t_plus = F (zhTetFinset t) ∧
          (zhTetFinset t ∩ X₀').Nonempty ∧
          π_step '' zhSimplexCarrier (K.n + 1) (zhTetFinset t_plus) ⊆
            zhSimplexCarrier K.n (zhTetFinset t) := by
      intro t_plus ht_plus ⟨w, hw⟩
      obtain ⟨t, ht, hCases, hSubCar⟩ := hS11 t_plus ht_plus
      rcases Finset.mem_inter.mp hw with ⟨hw_tet, hw_X⟩
      rcases Finset.mem_image.mp hw_X with ⟨x, hx_X, rfl⟩
      have hw_single : Pi.single (Fin.castSucc x) (1 : ℝ) ∈
          zhSimplexCarrier (K.n + 1) (zhTetFinset t_plus) := by
        refine ⟨fun i => ?_, Fintype.sum_pi_single' _ _, fun i hi => ?_⟩
        · by_cases h : i = Fin.castSucc x
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        · have hne : i ≠ Fin.castSucc x := fun h => hi (h ▸ hw_tet)
          exact Pi.single_eq_of_ne hne _
      have hx_car : Pi.single x (1 : ℝ) ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
        rw [← hPiCast x]
        exact hSubCar ⟨_, hw_single, rfl⟩
      have hx_tet : x ∈ zhTetFinset t := by
        by_contra hnx
        have h0 := hx_car.2.2 x hnx
        simp at h0
      rcases hCases with ⟨hf₀_sub, _⟩ | ⟨hnot_f₀, hEqTet⟩
      · exfalso
        have ha_in : a ∈ zhTetFinset t ∩ f₀ :=
          Finset.mem_inter.mpr ⟨hf₀_sub (by simp), by simp [f₀]⟩
        exact Finset.disjoint_left.mp (hIsol t ht ⟨a, ha_in⟩).1 hx_tet hx_X
      · exact ⟨t, ht, hnot_f₀, hEqTet, ⟨x, Finset.mem_inter.mpr ⟨hx_tet, hx_X⟩⟩, hSubCar⟩
    have hMemSurfGen : ∀ (M : ZHCombMan3) (X g : Finset (Fin M.n)),
        g ∈ fc1SurfTris M X ↔
          (g ⊆ X ∧ g.card = 3) ∧ ∃ t ∈ M.tets, g ⊆ zhTetFinset t := by
      intro M X g
      simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
        Finset.mem_powersetCard, decide_eq_true_eq]
    have hMemSurfPlus : ∀ (X_p : Finset (Fin (K.n + 1))) (g_p : Finset (Fin (K.n + 1))),
        @Membership.mem (Finset (Fin (K.n + 1))) (List (Finset (Fin (K.n + 1))))
          List.instMembership (fc1SurfTris K_plus X_p) g_p ↔
          (g_p ⊆ X_p ∧ g_p.card = 3) ∧
          ∃ s_p : Finset (Fin (K.n + 1)),
            (∃ t_p ∈ (fc1spgStellarTri K a b c).tets, zhTetFinset t_p = s_p) ∧ g_p ⊆ s_p := by
      intro X_p g_p
      refine (hMemSurfGen K_plus X_p g_p).trans (and_congr_right fun _ => ?_)
      constructor
      · rintro ⟨t_p, ht_p, hsub⟩
        exact ⟨zhTetFinset t_p, ⟨t_p, ht_p, rfl⟩, hsub⟩
      · rintro ⟨s_p, ⟨t_p, ht_p, rfl⟩, hsub⟩
        exact ⟨t_p, ht_p, hsub⟩
    have hPermPost : @List.Perm (Finset (Fin (K.n + 1)))
        (fc1SurfTris K_plus X₀'_plus) ((fc1SurfTris K X₀').map F) := by
      have hNodupL : @List.Nodup (Finset (Fin (K.n + 1))) (fc1SurfTris K_plus X₀'_plus) :=
        (Finset.nodup_toList _).filter _
      have hNodupR : ((fc1SurfTris K X₀').map F).Nodup :=
        ((Finset.nodup_toList _).filter _).map hF_inj
      refine (List.perm_ext_iff_of_nodup hNodupL hNodupR).mpr ?_
      intro g_p
      rw [hMemSurfPlus X₀'_plus g_p, List.mem_map]
      constructor
      · rintro ⟨⟨hg_sub, hg_card⟩, s_p, hs_p, hg_tet⟩
        obtain ⟨w, hw_g⟩ := Finset.card_pos.mp (by omega : 0 < g_p.card)
        obtain ⟨g, hg_sub_X, rfl⟩ := Finset.subset_image_iff.mp hg_sub
        have hg_card' : g.card = 3 := by
          rwa [Finset.card_image_of_injective g hCast_inj] at hg_card
        rcases (hS2 s_p).mp hs_p with ⟨t, ht, _, rfl⟩ | ⟨t, ht, hf₀_sub, h3⟩
        · have hg_sub_t : g ⊆ zhTetFinset t :=
            (Finset.image_subset_image_iff hCast_inj).mp hg_tet
          refine ⟨g, ?_, rfl⟩
          simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
            Finset.mem_powersetCard, decide_eq_true_eq]
          exact ⟨⟨hg_sub_X, hg_card'⟩, t, ht, hg_sub_t⟩
        · exfalso
          rcases Finset.mem_image.mp hw_g with ⟨x, hx_g, rfl⟩
          have hx_in_sp : Fin.castSucc x ∈ s_p := hg_tet hw_g
          have hx_t : x ∈ zhTetFinset t := by
            rcases h3 with rfl | rfl | rfl <;> {
              rcases Finset.mem_insert.mp hx_in_sp with hlast | himg
              · exact False.elim (Fin.castSucc_ne_last x hlast)
              · rcases Finset.mem_image.mp himg with ⟨y, hy, hEq⟩
                exact Finset.sdiff_subset (hCast_inj hEq ▸ hy) }
          have ha_in : a ∈ zhTetFinset t ∩ f₀ :=
            Finset.mem_inter.mpr ⟨hf₀_sub (by simp), by simp [f₀]⟩
          exact Finset.disjoint_left.mp (hIsol t ht ⟨a, ha_in⟩).1 hx_t (hg_sub_X hx_g)
      · rintro ⟨g, hg_mem, rfl⟩
        simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
          Finset.mem_powersetCard, decide_eq_true_eq] at hg_mem
        rcases hg_mem with ⟨⟨hg_sub, hg_card⟩, t, ht, hg_tet⟩
        obtain ⟨x, hx_g⟩ := Finset.card_pos.mp (by omega : 0 < g.card)
        have hnot_f₀ : ¬ (f₀ ⊆ zhTetFinset t) := by
          intro hf₀_sub
          have ha_in : a ∈ zhTetFinset t ∩ f₀ :=
            Finset.mem_inter.mpr ⟨hf₀_sub (by simp [f₀]), by simp [f₀]⟩
          exact Finset.disjoint_left.mp (hIsol t ht ⟨a, ha_in⟩).1 (hg_tet hx_g) (hg_sub hx_g)
        exact ⟨⟨Finset.image_subset_image hg_sub,
          by rw [Finset.card_image_of_injective g hCast_inj, hg_card]⟩,
          F (zhTetFinset t), (hS2 (F (zhTetFinset t))).mpr (Or.inl ⟨t, ht, hnot_f₀, rfl⟩),
          Finset.image_subset_image hg_tet⟩
    have hu_not_ref : ∀ t ∈ K.tets, ∀ u : Fin K.n,
        zhTetFinset t = insert u f₀ → u ∉ X₀_ref := by
      intro t ht u hEq hu_in
      apply hNoTetRef t ht
      rw [hEq]
      exact Finset.insert_subset_iff.mpr ⟨hu_in, hf₀_sub_ref⟩
    have hu₁_not_ref : u₁ ∉ X₀_ref := hu_not_ref t₁ ht₁ u₁ ht₁_eq
    have hu₂_not_ref : u₂ ∉ X₀_ref := hu_not_ref t₂ ht₂ u₂ ht₂_eq
    have hf_card_aux : ∀ x y : Fin K.n, x ≠ y →
        ({v_last, Fin.castSucc x, Fin.castSucc y} : Finset (Fin (K.n + 1))).card = 3 := by
      intro x y hxy
      have h1 : v_last ∉ ({Fin.castSucc x, Fin.castSucc y} : Finset (Fin (K.n + 1))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Fin.castSucc_ne_last x).symm, (Fin.castSucc_ne_last y).symm⟩
      have h2 : Fin.castSucc x ≠ Fin.castSucc y := fun h => hxy (hCast_inj h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
    have hf₁_card : f₁.card = 3 := hf_card_aux a b hab
    have hf₂_card : f₂.card = 3 := hf_card_aux b c hbc
    have hf₃_card : f₃.card = 3 := hf_card_aux c a hca
    have hSubTetInter : ∀ (u : Fin K.n), u ∉ f₀ → u ∉ X₀_ref →
        insert v_last (((insert u f₀) \ {a}).image Fin.castSucc) ∩ X₀_ref_plus = f₂ ∧
        insert v_last (((insert u f₀) \ {b}).image Fin.castSucc) ∩ X₀_ref_plus = f₃ ∧
        insert v_last (((insert u f₀) \ {c}).image Fin.castSucc) ∩ X₀_ref_plus = f₁ := by
      intro u hu_f₀ hu_ref
      have ha_ref : a ∈ X₀_ref := hf₀_sub_ref (by simp)
      have hb_ref : b ∈ X₀_ref := hf₀_sub_ref (by simp)
      have hc_ref : c ∈ X₀_ref := hf₀_sub_ref (by simp)
      have hAux : ∀ x y z : Fin K.n, f₀ = {x, y, z} → x ≠ y → x ≠ z → y ∈ X₀_ref → z ∈ X₀_ref →
          insert v_last (((insert u f₀) \ {x}).image Fin.castSucc) ∩ X₀_ref_plus =
            {v_last, Fin.castSucc y, Fin.castSucc z} := by
        intro x y z hf_eq hxy hxz hy_in hz_in
        ext w
        simp only [X₀_ref_plus, hf_eq, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨rfl | ⟨q, ⟨rfl | rfl | rfl | rfl, hqx⟩, rfl⟩, hw_ref⟩
          · exact Or.inl rfl
          · exfalso
            rcases hw_ref with hlast | ⟨q', hq'_ref, hEq⟩
            · exact Fin.castSucc_ne_last q hlast
            · exact hu_ref (hCast_inj hEq ▸ hq'_ref)
          · exact False.elim (hqx rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr ⟨y, ⟨Or.inr (Or.inr (Or.inl rfl)), hxy.symm⟩, rfl⟩,
              Or.inr ⟨y, hy_in, rfl⟩⟩
          · exact ⟨Or.inr ⟨z, ⟨Or.inr (Or.inr (Or.inr rfl)), hxz.symm⟩, rfl⟩,
              Or.inr ⟨z, hz_in, rfl⟩⟩
      refine ⟨hAux a b c rfl hab hca.symm hb_ref hc_ref,
              hAux b c a (by ext w; simp [f₀]; tauto) hbc hab.symm hc_ref ha_ref,
              hAux c a b (by ext w; simp [f₀]; tauto) hca hbc.symm ha_ref hb_ref⟩
    have hNoTetRefPlus : ∀ t_plus : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
        t_plus ∈ K_plus.tets → ¬ (zhTetFinset t_plus ⊆ X₀_ref_plus) := by
      intro t_plus ht_plus hSub
      rcases (hS2 (zhTetFinset t_plus)).mp ⟨t_plus, ht_plus, rfl⟩ with
        ⟨t, ht, _, hEq⟩ | ⟨t, ht, hf₀_sub, h3⟩
      · apply hNoTetRef t ht
        intro v hv
        have hv_p : Fin.castSucc v ∈ X₀_ref_plus := by
          apply hSub
          rw [hEq]
          exact Finset.mem_image_of_mem _ hv
        rcases Finset.mem_insert.mp hv_p with hlast | hv_img
        · exact False.elim (Fin.castSucc_ne_last v hlast)
        · rcases Finset.mem_image.mp hv_img with ⟨v', hv', hEq'⟩
          exact hCast_inj hEq' ▸ hv'
      · have h_u : ∃ u : Fin K.n, u ∉ f₀ ∧ u ∉ X₀_ref ∧ zhTetFinset t = insert u f₀ := by
          rcases (ht_iff t ht).mp hf₀_sub with rfl | rfl
          · exact ⟨u₁, hu₁_not_f₀, hu₁_not_ref, ht₁_eq⟩
          · exact ⟨u₂, hu₂_not_f₀, hu₂_not_ref, ht₂_eq⟩
        obtain ⟨u, hu_f₀, hu_ref, ht_u⟩ := h_u
        have hu_in_p : Fin.castSucc u ∈ zhTetFinset t_plus := by
          rcases h3 with hEq | hEq | hEq <;> rw [hEq, ht_u]
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                Finset.notMem_singleton.mpr (fun h => hu_f₀ (h ▸ by simp [f₀]))⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                Finset.notMem_singleton.mpr (fun h => hu_f₀ (h ▸ by simp [f₀]))⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                Finset.notMem_singleton.mpr (fun h => hu_f₀ (h ▸ by simp [f₀]))⟩))
        rcases Finset.mem_insert.mp (hSub hu_in_p) with hlast | hu_img
        · exact Fin.castSucc_ne_last u hlast
        · rcases Finset.mem_image.mp hu_img with ⟨u', hu', hEq'⟩
          exact hu_ref (hCast_inj hEq' ▸ hu')
    have hPermRef : @List.Perm (Finset (Fin (K.n + 1))) (fc1SurfTris K_plus X₀_ref_plus)
        ((((fc1SurfTris K X₀_ref).erase f₀).map F) ++ [f₁, f₂, f₃]) := by
      have hNodupRef : (fc1SurfTris K X₀_ref).Nodup := (Finset.nodup_toList _).filter _
      have hNodupL : @List.Nodup (Finset (Fin (K.n + 1))) (fc1SurfTris K_plus X₀_ref_plus) :=
        (Finset.nodup_toList _).filter _
      have hNodupNew : ([f₁, f₂, f₃] : List (Finset (Fin (K.n + 1)))).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun h12 => ?_, fun h13 => ?_⟩
          · have hc_in : Fin.castSucc c ∈ f₂ := by simp [f₂]
            rw [← h12] at hc_in
            simp only [f₁, Finset.mem_insert, Finset.mem_singleton, hCast_inj.eq_iff] at hc_in
            rcases hc_in with hlast | rfl | hcb
            · exact Fin.castSucc_ne_last c hlast
            · exact hca rfl
            · exact hbc hcb.symm
          · have hb_in : Fin.castSucc b ∈ f₁ := by simp [f₁]
            rw [h13] at hb_in
            simp only [f₃, Finset.mem_insert, Finset.mem_singleton, hCast_inj.eq_iff] at hb_in
            rcases hb_in with hlast | rfl | hba
            · exact Fin.castSucc_ne_last b hlast
            · exact hbc rfl
            · exact hab hba.symm
        · simp only [List.mem_singleton]
          intro h23
          have ha_in : Fin.castSucc a ∈ f₃ := by simp [f₃]
          rw [← h23] at ha_in
          simp only [f₂, Finset.mem_insert, Finset.mem_singleton, hCast_inj.eq_iff] at ha_in
          rcases ha_in with hlast | rfl | hac
          · exact Fin.castSucc_ne_last a hlast
          · exact hab rfl
          · exact hca hac.symm
      have hNodupR : ((((fc1SurfTris K X₀_ref).erase f₀).map F) ++ [f₁, f₂, f₃]).Nodup := by
        refine List.nodup_append.mpr ⟨(hNodupRef.erase _).map hF_inj, hNodupNew, ?_⟩
        intro g_p hg_map _ hg_new hEq
        subst hEq
        rcases List.mem_map.mp hg_map with ⟨g, _, rfl⟩
        have hv_not : v_last ∉ F g := hv_not_img g
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
        rcases hg_new with h | h | h <;> (rw [h] at hv_not; simp [f₁, f₂, f₃] at hv_not)
      refine (List.perm_ext_iff_of_nodup hNodupL hNodupR).mpr ?_
      intro g_p
      rw [hMemSurfPlus X₀_ref_plus g_p, List.mem_append, List.mem_map]
      constructor
      · rintro ⟨⟨hg_sub, hg_card⟩, s_p, hs_p, hg_tet⟩
        rcases (hS2 s_p).mp hs_p with
          ⟨t, ht, hnot_f₀, rfl⟩ | ⟨t, ht, hf₀_sub, h3⟩
        · left
          obtain ⟨g, hg_sub_t, rfl⟩ := Finset.subset_image_iff.mp hg_tet
          have hg_card' : g.card = 3 := by
            rwa [Finset.card_image_of_injective g hCast_inj] at hg_card
          have hg_sub_ref : g ⊆ X₀_ref := by
            intro v hv
            rcases Finset.mem_insert.mp (hg_sub (Finset.mem_image_of_mem _ hv)) with hlast | hv_img
            · exact False.elim (Fin.castSucc_ne_last v hlast)
            · rcases Finset.mem_image.mp hv_img with ⟨v', hv', hEq'⟩
              exact hCast_inj hEq' ▸ hv'
          have hg_ne_f₀ : g ≠ f₀ := fun h => hnot_f₀ (by rw [h] at hg_sub_t; exact hg_sub_t)
          refine ⟨g, ?_, rfl⟩
          rw [hNodupRef.mem_erase_iff]
          refine ⟨hg_ne_f₀, ?_⟩
          simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
            Finset.mem_powersetCard, decide_eq_true_eq]
          exact ⟨⟨hg_sub_ref, hg_card'⟩, t, ht, hg_sub_t⟩
        · right
          have h_u : ∃ u : Fin K.n, u ∉ f₀ ∧ u ∉ X₀_ref ∧ zhTetFinset t = insert u f₀ := by
            rcases (ht_iff t ht).mp hf₀_sub with rfl | rfl
            · exact ⟨u₁, hu₁_not_f₀, hu₁_not_ref, ht₁_eq⟩
            · exact ⟨u₂, hu₂_not_f₀, hu₂_not_ref, ht₂_eq⟩
          obtain ⟨u, hu_f₀, hu_ref, ht_u⟩ := h_u
          obtain ⟨hI_a, hI_b, hI_c⟩ := hSubTetInter u hu_f₀ hu_ref
          have hg_inter : g_p ⊆ s_p ∩ X₀_ref_plus :=
            Finset.subset_inter hg_tet hg_sub
          rcases h3 with rfl | rfl | rfl
          · rw [ht_u, hI_a] at hg_inter
            have : g_p = f₂ := Finset.eq_of_subset_of_card_le hg_inter (by omega)
            simp [this]
          · rw [ht_u, hI_b] at hg_inter
            have : g_p = f₃ := Finset.eq_of_subset_of_card_le hg_inter (by omega)
            simp [this]
          · rw [ht_u, hI_c] at hg_inter
            have : g_p = f₁ := Finset.eq_of_subset_of_card_le hg_inter (by omega)
            simp [this]
      · rintro (⟨g, hg_er, rfl⟩ | hg_new)
        · rw [hNodupRef.mem_erase_iff] at hg_er
          rcases hg_er with ⟨hg_ne_f₀, hg_mem⟩
          simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
            Finset.mem_powersetCard, decide_eq_true_eq] at hg_mem
          rcases hg_mem with ⟨⟨hg_sub, hg_card⟩, t, ht, hg_tet⟩
          have hnot_f₀ : ¬ (f₀ ⊆ zhTetFinset t) := by
            intro hf₀_sub
            have h_u : ∃ u : Fin K.n, u ∉ X₀_ref ∧ zhTetFinset t = insert u f₀ := by
              rcases (ht_iff t ht).mp hf₀_sub with rfl | rfl
              · exact ⟨u₁, hu₁_not_ref, ht₁_eq⟩
              · exact ⟨u₂, hu₂_not_ref, ht₂_eq⟩
            obtain ⟨u, hu_ref, ht_u⟩ := h_u
            have hg_sub_f₀ : g ⊆ f₀ := by
              intro v hv
              have hvt := hg_tet hv
              rw [ht_u] at hvt
              rcases Finset.mem_insert.mp hvt with rfl | hvf
              · exact False.elim (hu_ref (hg_sub hv))
              · exact hvf
            exact hg_ne_f₀ (Finset.eq_of_subset_of_card_le hg_sub_f₀ (by dsimp only [f₀]; omega))
          exact ⟨⟨le_trans (Finset.image_subset_image hg_sub) (Finset.subset_insert _ _),
            by rw [Finset.card_image_of_injective g hCast_inj, hg_card]⟩,
            F (zhTetFinset t),
            (hS2 (F (zhTetFinset t))).mpr (Or.inl ⟨t, ht, hnot_f₀, rfl⟩),
            Finset.image_subset_image hg_tet⟩
        · obtain ⟨hI_a, hI_b, hI_c⟩ := hSubTetInter u₁ hu₁_not_f₀ hu₁_not_ref
          have hf₀_t₁ : f₀ ⊆ zhTetFinset t₁ := by rw [ht₁_eq]; exact Finset.subset_insert _ _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
          rcases hg_new with rfl | rfl | rfl
          · let s_p := insert v_last ((zhTetFinset t₁ \ {c}).image Fin.castSucc)
            have hsub_both : f₁ ⊆ s_p ∩ X₀_ref_plus := by
              dsimp only [s_p]; rw [ht₁_eq, hI_c]
            exact ⟨⟨(Finset.subset_inter_iff.mp hsub_both).2, hf₁_card⟩,
              s_p, (hS2 s_p).mpr (Or.inr ⟨t₁, ht₁, hf₀_t₁, Or.inr (Or.inr rfl)⟩),
              (Finset.subset_inter_iff.mp hsub_both).1⟩
          · let s_p := insert v_last ((zhTetFinset t₁ \ {a}).image Fin.castSucc)
            have hsub_both : f₂ ⊆ s_p ∩ X₀_ref_plus := by
              dsimp only [s_p]; rw [ht₁_eq, hI_a]
            exact ⟨⟨(Finset.subset_inter_iff.mp hsub_both).2, hf₂_card⟩,
              s_p, (hS2 s_p).mpr (Or.inr ⟨t₁, ht₁, hf₀_t₁, Or.inl rfl⟩),
              (Finset.subset_inter_iff.mp hsub_both).1⟩
          · let s_p := insert v_last ((zhTetFinset t₁ \ {b}).image Fin.castSucc)
            have hsub_both : f₃ ⊆ s_p ∩ X₀_ref_plus := by
              dsimp only [s_p]; rw [ht₁_eq, hI_b]
            exact ⟨⟨(Finset.subset_inter_iff.mp hsub_both).2, hf₃_card⟩,
              s_p, (hS2 s_p).mpr (Or.inr ⟨t₁, ht₁, hf₀_t₁, Or.inr (Or.inl rfl)⟩),
              (Finset.subset_inter_iff.mp hsub_both).1⟩
    have hf₀_not_post : f₀ ∉ fc1SurfTris K X₀' := by
      intro hf₀_in
      simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
        Finset.mem_powersetCard, decide_eq_true_eq] at hf₀_in
      have ha_X : a ∈ X₀' := hf₀_in.1.1 (by simp [f₀])
      have ha_t₁ : a ∈ zhTetFinset t₁ := by rw [ht₁_eq]; simp
      exact Finset.disjoint_left.mp
        (hIsol t₁ ht₁ ⟨a, Finset.mem_inter.mpr ⟨ha_t₁, by simp⟩⟩).1 ha_t₁ ha_X
    obtain ⟨hVertsPostPlus_raw, hEdgesPostPlus, _, hClosedPostPlus_fn, _⟩ :=
      hPatchSpec.1 K.n a b c (fc1SurfTris K X₀') (fc1SurfTris K_plus X₀'_plus)
        hab hbc hca hf₀_not_post hPermPost
    have hClosedPostPlus : IsClosedCombSurf2 (K.n + 1) (fc1SurfTris K_plus X₀'_plus) :=
      hClosedPostPlus_fn hSurfPost
    have hVertsPostPlus : surf2Verts (K.n + 1) (fc1SurfTris K_plus X₀'_plus) = X₀'_plus := by
      rw [hVertsPostPlus_raw, hVertsPost]
    have hNoTetPostPlus : ∀ t_plus : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
        t_plus ∈ K_plus.tets → ¬ (zhTetFinset t_plus ⊆ X₀'_plus) := by
      intro t_plus ht_plus hSub
      have hCard4 : (zhTetFinset t_plus).card = 4 := hShellPlus.1.2.2.1 t_plus ht_plus
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_plus).card)
      obtain ⟨t, ht, _, hEqTet, _, _⟩ :=
        hTetMeetPost t_plus ht_plus ⟨w, Finset.mem_inter.mpr ⟨hw, hSub hw⟩⟩
      rw [hEqTet] at hSub
      exact hNoTetPost t ht ((Finset.image_subset_image_iff hCast_inj).mp hSub)
    have hChordPostPlus : ∀ e_p : Finset (Fin (K.n + 1)), e_p.card = 2 → e_p ⊆ X₀'_plus →
        (∃ t_p ∈ K_plus.tets, e_p ⊆ zhTetFinset t_p) →
        e_p ∈ surf2Edges (K.n + 1) (fc1SurfTris K_plus X₀'_plus) := by
      intro e_p he_card he_sub ⟨t_p, ht_p, he_tet⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < e_p.card)
      obtain ⟨t, ht, _, hEqTet, _, _⟩ :=
        hTetMeetPost t_p ht_p ⟨w, Finset.mem_inter.mpr ⟨he_tet hw, he_sub hw⟩⟩
      obtain ⟨e, he_sub_X, rfl⟩ := Finset.subset_image_iff.mp he_sub
      have he_card' : e.card = 2 := by
        rwa [Finset.card_image_of_injective e hCast_inj] at he_card
      have he_sub_t : e ⊆ zhTetFinset t := by
        change F e ⊆ @zhTetFinset (K.n + 1) t_p at he_tet
        rw [hEqTet] at he_tet
        exact (Finset.image_subset_image_iff hCast_inj).mp he_tet
      have he_mem := hChordPost e he_card' he_sub_X ⟨t, ht, he_sub_t⟩
      rw [hEdgesPostPlus]
      exact Finset.mem_image_of_mem F he_mem
    have hTetIsolPostPlus : ∀ t_p : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
        t_p ∈ K_plus.tets → (zhTetFinset t_p ∩ X₀'_plus).Nonempty →
        Disjoint ((ι_K.comp π_step) '' zhSimplexCarrier (K.n + 1) (zhTetFinset t_p))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        ∀ v_p ∈ zhTetFinset t_p, ∀ f_b_p : Finset (Fin (K.n + 1)),
          K_plus.isBdryFace f_b_p → v_p ∉ f_b_p := by
      intro t_p ht_p hne
      obtain ⟨t, ht, _, hEqTet, ht_ne, hSubCar⟩ := hTetMeetPost t_p ht_p hne
      obtain ⟨hDisj_t, hNoBdry_t⟩ := hTetIsolPost t ht ht_ne
      refine ⟨?_, ?_⟩
      · refine Disjoint.mono_left ?_ hDisj_t
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨π_step w, hSubCar ⟨w, hw, rfl⟩, rfl⟩
      · intro v_p hv_p f_b_p hfb_p hv_in
        rw [hEqTet] at hv_p
        rcases Finset.mem_image.mp hv_p with ⟨v, hv_t, rfl⟩
        rcases (hS4 f_b_p).mp hfb_p with ⟨f_b, hfb, rfl⟩
        rcases Finset.mem_image.mp hv_in with ⟨v', hv'_fb, hEq'⟩
        exact hNoBdry_t v hv_t f_b hfb (hCast_inj hEq' ▸ hv'_fb)
    let σ_p : Fin (K.n + 1) → ℤ := Fin.snoc σ_side' 1
    have hSigZeroPlus : ∀ v_p : Fin (K.n + 1), σ_p v_p = 0 ↔ v_p ∈ X₀'_plus := by
      intro v_p
      refine Fin.lastCases ?_ ?_ v_p
      · dsimp [σ_p]
        rw [Fin.snoc_last]
        exact ⟨fun h => absurd h one_ne_zero, fun h => False.elim (hv_not_img X₀' h)⟩
      · intro v
        dsimp [σ_p, X₀'_plus]
        rw [Fin.snoc_castSucc, hSigZero v]
        simp only [Finset.mem_image, hCast_inj.eq_iff, exists_eq_right]
    have hSigNonzeroPlus : ∀ t_p : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
        t_p ∈ K_plus.tets → (zhTetFinset t_p ∩ X₀'_plus).Nonempty →
        ∀ v_p ∈ zhTetFinset t_p, v_p ∉ X₀'_plus → (σ_p v_p = -1 ∨ σ_p v_p = 1) := by
      intro t_p ht_p hne v_p hv_p hv_not
      obtain ⟨t, ht, _, hEqTet, ht_ne, _⟩ := hTetMeetPost t_p ht_p hne
      rw [hEqTet] at hv_p
      rcases Finset.mem_image.mp hv_p with ⟨v, hv_t, rfl⟩
      have hv_not_X : v ∉ X₀' := fun hv_X => hv_not (Finset.mem_image_of_mem _ hv_X)
      dsimp [σ_p]; rw [Fin.snoc_castSucc]
      exact hSigNonzero t ht ht_ne v hv_t hv_not_X
    have hSigNoMixPlus : ∀ t_p : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
        t_p ∈ K_plus.tets → (zhTetFinset t_p ∩ X₀'_plus).Nonempty →
        ¬ ((∃ u_p ∈ zhTetFinset t_p, σ_p u_p = -1) ∧
           (∃ w_p ∈ zhTetFinset t_p, σ_p w_p = 1)) := by
      intro t_p ht_p hne ⟨⟨u_p, hu_p, hu_s⟩, ⟨w_p, hw_p, hw_s⟩⟩
      obtain ⟨t, ht, _, hEqTet, ht_ne, _⟩ := hTetMeetPost t_p ht_p hne
      rw [hEqTet] at hu_p hw_p
      rcases Finset.mem_image.mp hu_p with ⟨u, hu_t, rfl⟩
      rcases Finset.mem_image.mp hw_p with ⟨w, hw_t, rfl⟩
      dsimp [σ_p] at hu_s hw_s
      rw [Fin.snoc_castSucc] at hu_s hw_s
      exact hSigNoMix t ht ht_ne ⟨⟨u, hu_t, hu_s⟩, ⟨w, hw_t, hw_s⟩⟩
    have hTwoSidedPostPlus : ∀ f_p ∈ fc1SurfTris K_plus X₀'_plus,
        (∃ t_neg_p ∈ K_plus.tets, f_p ⊆ zhTetFinset t_neg_p ∧
          ∀ u_p ∈ zhTetFinset t_neg_p \ f_p, σ_p u_p = -1) ∧
        (∃ t_pos_p ∈ K_plus.tets, f_p ⊆ zhTetFinset t_pos_p ∧
          ∀ u_p ∈ zhTetFinset t_pos_p \ f_p, σ_p u_p = 1) := by
      intro f_p hf_p
      have hf_map := hPermPost.mem_iff.mp hf_p
      rcases List.mem_map.mp hf_map with ⟨f, hf_mem, rfl⟩
      have hf_unfold := hf_mem
      simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
        Finset.mem_powersetCard, decide_eq_true_eq] at hf_unfold
      rcases hf_unfold with ⟨⟨hf_sub_X, hf_card⟩, _⟩
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
      obtain ⟨⟨t_neg, ht_neg, hf_neg, hsig_neg⟩, ⟨t_pos, ht_pos, hf_pos, hsig_pos⟩⟩ :=
        hTwoSidedPost f hf_mem
      have hLiftSide : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (sgn : ℤ),
          t ∈ K.tets → f ⊆ zhTetFinset t → (∀ u ∈ zhTetFinset t \ f, σ_side' u = sgn) →
          ∃ t_p : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
            t_p ∈ K_plus.tets ∧ F f ⊆ zhTetFinset t_p ∧
            ∀ u_p ∈ zhTetFinset t_p \ F f, σ_p u_p = sgn := by
        intro t sgn ht hf_t hsig
        have hnot_f₀ : ¬ (f₀ ⊆ zhTetFinset t) := by
          intro hf₀_sub
          have ha_in : a ∈ zhTetFinset t ∩ f₀ :=
            Finset.mem_inter.mpr ⟨hf₀_sub (by simp [f₀]), by simp [f₀]⟩
          exact Finset.disjoint_left.mp (hIsol t ht ⟨a, ha_in⟩).1 (hf_t hx₀) (hf_sub_X hx₀)
        obtain ⟨t_p, ht_p, hEqTet⟩ :=
          (hS2 (F (zhTetFinset t))).mpr (Or.inl ⟨t, ht, hnot_f₀, rfl⟩)
        let t_p' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) := t_p
        have hEqTet' : zhTetFinset t_p' = F (zhTetFinset t) := hEqTet
        refine ⟨t_p', ht_p, ?_, ?_⟩
        · rw [hEqTet']
          exact Finset.image_subset_image hf_t
        · intro u_p hu_p
          rw [hEqTet', ← Finset.image_sdiff _ _ hCast_inj] at hu_p
          rcases Finset.mem_image.mp hu_p with ⟨u, hu_diff, rfl⟩
          dsimp [σ_p]; rw [Fin.snoc_castSucc]
          exact hsig u hu_diff
      exact ⟨hLiftSide t_neg (-1) ht_neg hf_neg hsig_neg,
             hLiftSide t_pos 1 ht_pos hf_pos hsig_pos⟩
    let W_p : List (Fin (K.n + 1)) := W_loop'.map Fin.castSucc
    have hL_Wp : W_p.length = W_loop'.length := List.length_map _
    have hGetWp : ∀ (m n : ℕ) (hm : m < W_p.length) (hn : n < W_loop'.length),
        m = n → W_p[m]'hm = Fin.castSucc (W_loop'[n]'hn) := by
      rintro m _ hm _ rfl
      dsimp [W_p]
      exact List.getElem_map _
    have hWalkLenPlus : 3 ≤ W_p.length := by
      rw [hL_Wp]; exact hWalkLen
    have hWalkStepPlus : ∀ k : Fin W_p.length,
        let u_p := W_p[k.val]'k.isLt
        let v_p := W_p[(k.val + 1) % W_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (∃ t_p ∈ K_plus.tets, ({u_p, v_p} : Finset (Fin (K.n + 1))) ⊆ zhTetFinset t_p) ∧
        ¬ (u_p ∈ X₀'_plus ∧ v_p ∈ X₀'_plus) := by
      intro k
      let k' : Fin W_loop'.length := ⟨k.val, hL_Wp ▸ k.isLt⟩
      obtain ⟨⟨t, ht, hstep_t⟩, hno_graze⟩ := hWalkStep k'
      have hk_pos : 0 < W_loop'.length := Nat.zero_lt_of_lt k'.isLt
      let u : Fin K.n := W_loop'[k'.val]'k'.isLt
      let v : Fin K.n := W_loop'[(k'.val + 1) % W_loop'.length]'(Nat.mod_lt _ hk_pos)
      have hu_eq : W_p[k.val]'k.isLt = Fin.castSucc u :=
        hGetWp k.val k'.val k.isLt k'.isLt rfl
      have hv_eq : W_p[(k.val + 1) % W_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Fin.castSucc v :=
        hGetWp ((k.val + 1) % W_p.length) ((k'.val + 1) % W_loop'.length) _ _
          (congrArg (fun n => (k.val + 1) % n) hL_Wp)
      dsimp only
      rw [hu_eq, hv_eq]
      have hcard_le2 : ({u, v} : Finset (Fin K.n)).card ≤ 2 :=
        le_trans (Finset.card_insert_le u {v}) (by simp)
      obtain ⟨t_p, ht_p, hsub_p⟩ := hS5 {u, v} hcard_le2 ⟨t, ht, hstep_t⟩
      have himg_uv : ({u, v} : Finset (Fin K.n)).image Fin.castSucc =
          ({Fin.castSucc u, Fin.castSucc v} : Finset (Fin (K.n + 1))) := by
        simp
      refine ⟨⟨t_p, ht_p, himg_uv ▸ hsub_p⟩, ?_⟩
      rintro ⟨hu_in, hv_in⟩
      rcases Finset.mem_image.mp hu_in with ⟨u', hu'_X, hu'_eq⟩
      rcases Finset.mem_image.mp hv_in with ⟨v', hv'_X, hv'_eq⟩
      have hu_in' : u ∈ X₀' := hCast_inj hu'_eq ▸ hu'_X
      have hv_in' : v ∈ X₀' := hCast_inj hv'_eq ▸ hv'_X
      exact hno_graze ⟨hu_in', hv_in'⟩
    have hWalkCrossPlus : fc1WalkCrossMod2 X₀'_plus σ_p W_p = 1 := by
      rw [← hWalkCross]
      unfold fc1WalkCrossMod2
      dsimp only
      have hFinFilterLen : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂)
          (p₁ : Fin n₁ → Bool) (p₂ : Fin n₂ → Bool),
          (∀ k : Fin n₁, p₁ k = p₂ ⟨k.val, h ▸ k.isLt⟩) →
          ((List.finRange n₁).filter p₁).length = ((List.finRange n₂).filter p₂).length := by
        rintro n₁ _ rfl p₁ p₂ hp
        have hfun : p₁ = p₂ := funext hp
        rw [hfun]
      congr 1
      refine hFinFilterLen W_p.length W_loop'.length hL_Wp _ _ (fun k => ?_)
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      let k' : Fin W_loop'.length := ⟨k.val, hL_Wp ▸ k.isLt⟩
      have hk_pos : 0 < W_loop'.length := Nat.zero_lt_of_lt k'.isLt
      have hcur : W_p[k.val]'k.isLt = Fin.castSucc (W_loop'[k'.val]'k'.isLt) :=
        hGetWp k.val k'.val _ _ rfl
      have hprev : W_p[(k.val + W_p.length - 1) % W_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Fin.castSucc (W_loop'[(k'.val + W_loop'.length - 1) % W_loop'.length]'(Nat.mod_lt _ hk_pos)) :=
        hGetWp _ _ _ _ (congrArg (fun n => (k.val + n - 1) % n) hL_Wp)
      have hnext : W_p[(k.val + 1) % W_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Fin.castSucc (W_loop'[(k'.val + 1) % W_loop'.length]'(Nat.mod_lt _ hk_pos)) :=
        hGetWp _ _ _ _ (congrArg (fun n => (k.val + 1) % n) hL_Wp)
      rw [hcur, hprev, hnext]
      dsimp only [σ_p, X₀'_plus, k']
      simp only [Fin.snoc_castSucc, Finset.mem_image, hCast_inj.eq_iff, exists_eq_right]
    have hStatePlus : IsFC1SliceState W₁₁ t₀ K_plus (ι_K.comp π_step)
        (f_minus_K.image Fin.castSucc) X₀'_plus σ_p W_p := by
      rcases hShellPlus with ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9⟩
      exact ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9,
        hClosedPostPlus, hVertsPostPlus, hNoTetPostPlus, hChordPostPlus, hTetIsolPostPlus,
        hSigZeroPlus, hSigNonzeroPlus, hSigNoMixPlus, hTwoSidedPostPlus,
        hWalkLenPlus, hWalkStepPlus, hWalkCrossPlus⟩
    have hCardPost : X₀'_plus.card = X₀'.card :=
      Finset.card_image_of_injective X₀' hCast_inj
    have hCardRef : X₀_ref_plus.card = X₀_ref.card + 1 := by
      rw [Finset.card_insert_of_notMem (hv_not_img X₀_ref),
          Finset.card_image_of_injective X₀_ref hCast_inj]
    exact ⟨hPermPost, hPermRef, hNoTetRefPlus, hStatePlus, hCardPost, hCardRef,
      hf₀_not_post, hS2, hS4,
      fun t_plus ht_plus hne =>
        let ⟨t, ht, _, hEqTet, _, _⟩ := hTetMeetPost t_plus ht_plus hne
        ⟨t, ht, hEqTet⟩,
      hPiSigma, hMapsPi, hMapsSig, hSigPi⟩
  
  have hStageB_lem :
      ∀ (hPatchSpec : FC1SPGEqSurf2PatchSpec)
        (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
        (K : ZHCombMan3) (X₀' : Finset (Fin K.n))
        (ι_ref : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref C_star_ref : Finset (Fin K.n)),
        C_star ∈ fc1SurfComps K₁ X₀₁ →
        Set.InjOn ι_ref K.carrier →
        ι_ref '' K.carrier = K₁.carrier →
        C_star_ref ∈ fc1SurfComps K X₀_ref →
        ∀ (tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K.n)))
          (R_neg R_pos I₁ I₂ : Finset (Finset (Fin K.n)))
          (γ_neg γ_pos : ℝ → (Fin K.n → ℝ)),
        IsClosedCombSurf2 K.n (fc1SurfTris K X₀_ref) →
        surf2Verts K.n (fc1SurfTris K X₀_ref) = X₀_ref →
        (∀ v_old ∈ X₀₁,
          ∃! v_new ∈ X₀_ref, ι_ref (Pi.single v_new 1) = Pi.single v_old 1) →
        (∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
          let E_sub := @Finset.filter _
            (fun e' => ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n e_old)
            (Classical.decPred _) (surf2Edges K.n (fc1SurfTris K X₀_ref))
          let V_sub := @Finset.filter _
            (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
            (Classical.decPred _) X₀_ref
          E_sub.Nonempty ∧ V_sub.card = E_sub.card + 1) →
        (∀ f_old ∈ fc1SurfTris K₁ X₀₁,
          let tris_f := (fc1SurfTris K X₀_ref).filter
            (fun f' => @decide (ι_ref '' zhSimplexCarrier K.n f' ⊆ zhSimplexCarrier K₁.n f_old)
              (Classical.propDecidable _))
          IsFC1SContractiblePatch K.n tris_f ∧
          surf2Verts K.n tris_f = @Finset.filter _
            (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)
            (Classical.decPred _) X₀_ref ∧
          surf2Edges K.n tris_f = @Finset.filter _
            (fun e' => ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n f_old)
            (Classical.decPred _) (surf2Edges K.n (fc1SurfTris K X₀_ref))) →
        (∀ f' ∈ fc1SurfTris K X₀_ref,
          ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
            ι_ref '' zhSimplexCarrier K.n f' ⊆ zhSimplexCarrier K₁.n f_old) →
        (∀ e' ∈ surf2Edges K.n (fc1SurfTris K X₀_ref),
          (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
            ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∨
          ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
              ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∧
            ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
              ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n f_old)) →
        (∀ v' ∈ X₀_ref,
          (∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
            ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old) ∨
          (∃! f_old ∈ fc1SurfTris K₁ X₀₁,
            ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)) →
        ι_ref '' surf2Carrier K.n
            ((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))) =
          surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) →
        (∀ C_r ∈ fc1SurfComps K X₀_ref, C_r ≠ C_star_ref →
          C_r ∈ fc1SurfComps K X₀' ∧
          List.Perm
            ((fc1SurfTris K X₀').filter (fun f => decide (f ⊆ C_r)))
            ((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_r)))) →
        (∃ f_post ∈ tris_D_neg,
          ∀ t' ∈ K.tets, (zhTetFinset t' ∩ f_post).Nonempty →
            Disjoint (zhTetFinset t')
              (X₀_ref ∪ surf2Verts K.n tris_rem ∪ surf2Verts K.n tris_D_pos)) →
        ∀ (a b c : Fin K.n),
        a ≠ b → b ≠ c → c ≠ a →
        ({a, b, c} : Finset (Fin K.n)) ∈ tris_A_left →
        (∀ t' ∈ K.tets, (zhTetFinset t' ∩ ({a, b, c} : Finset (Fin K.n))).Nonempty →
          Disjoint (zhTetFinset t')
            (X₀' ∪ (X₀_ref \ C_star_ref) ∪ surf2Verts K.n tris_rem ∪
              surf2Verts K.n tris_A_right) ∧
          (∀ v ∈ zhTetFinset t', ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b)) →
        (let postComps := (fc1SurfComps K X₀').filter
           (fun C' => C' ∉ (fc1SurfComps K X₀_ref).erase C_star_ref)
         let tris_pre := (fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
         let tris_post := (fc1SurfTris K X₀').filter
           (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
         tris_rem ≠ [] ∧
         IsFC1SContractiblePatch K.n tris_D_neg ∧
         IsFC1SContractiblePatch K.n tris_D_pos ∧
         IsFC1SContractiblePatch K.n tris_A_left ∧
         IsFC1SContractiblePatch K.n tris_A_right ∧
         List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) ∧
         List.Perm tris_post (tris_rem ++ (tris_D_neg ++ tris_D_pos)) ∧
         Disjoint (surf2Verts K.n tris_D_neg) (surf2Verts K.n tris_D_pos) ∧
         R_neg.Nonempty ∧ R_pos.Nonempty ∧ Disjoint R_neg R_pos ∧
         (Finset.biUnion R_neg id).card = R_neg.card ∧
         (Finset.biUnion R_pos id).card = R_pos.card ∧
         Disjoint (Finset.biUnion R_neg id) (Finset.biUnion R_pos id) ∧
         surf2Verts K.n tris_rem ∩ surf2Verts K.n (tris_A_left ++ tris_A_right) =
           Finset.biUnion (R_neg ∪ R_pos) id ∧
         surf2Verts K.n tris_rem ∩ surf2Verts K.n (tris_D_neg ++ tris_D_pos) =
           Finset.biUnion (R_neg ∪ R_pos) id ∧
         surf2Edges K.n tris_rem ∩ surf2Edges K.n (tris_A_left ++ tris_A_right) =
           R_neg ∪ R_pos ∧
         surf2Edges K.n tris_rem ∩ surf2Edges K.n (tris_D_neg ++ tris_D_pos) =
           R_neg ∪ R_pos ∧
         (∀ e ∈ R_neg, e ∈ surf2Edges K.n tris_D_neg) ∧
         (∀ e ∈ R_pos, e ∈ surf2Edges K.n tris_D_pos) ∧
         I₁.Nonempty ∧ I₂.Nonempty ∧ Disjoint I₁ I₂ ∧
         Disjoint (Finset.biUnion I₁ id) (Finset.biUnion I₂ id) ∧
         (Finset.biUnion I₁ id).card = I₁.card + 1 ∧
         (Finset.biUnion I₂ id).card = I₂.card + 1 ∧
         surf2Verts K.n tris_A_left ∩ surf2Verts K.n tris_A_right =
           Finset.biUnion (I₁ ∪ I₂) id ∧
         surf2Edges K.n tris_A_left ∩ surf2Edges K.n tris_A_right = I₁ ∪ I₂ ∧
         Disjoint tris_A_left.toFinset tris_A_right.toFinset ∧
         ContinuousOn γ_neg (Set.Icc (0 : ℝ) 1) ∧ γ_neg 0 = γ_neg 1 ∧
         Set.MapsTo γ_neg (Set.Icc (0 : ℝ) 1)
           (surf2Carrier K.n tris_rem ∩ surf2Carrier K.n tris_D_neg) ∧
         ¬ IsZHNullhomotopicLoopIn (surf2Carrier K.n tris_rem) γ_neg ∧
         ContinuousOn γ_pos (Set.Icc (0 : ℝ) 1) ∧ γ_pos 0 = γ_pos 1 ∧
         Set.MapsTo γ_pos (Set.Icc (0 : ℝ) 1)
           (surf2Carrier K.n tris_rem ∩ surf2Carrier K.n tris_D_pos) ∧
         ¬ IsZHNullhomotopicLoopIn (surf2Carrier K.n tris_rem) γ_pos ∧
         (∃ p_neg ∈ surf2Carrier K.n tris_D_neg \ surf2Carrier K.n tris_rem,
           ∃ r_neg : (Fin K.n → ℝ) → (Fin K.n → ℝ),
             ContinuousOn r_neg (surf2Carrier K.n tris_D_neg \ {p_neg}) ∧
             Set.MapsTo r_neg (surf2Carrier K.n tris_D_neg \ {p_neg})
               (surf2Carrier K.n tris_rem ∩ surf2Carrier K.n tris_D_neg) ∧
             (∀ w ∈ surf2Carrier K.n tris_rem ∩ surf2Carrier K.n tris_D_neg, r_neg w = w)) ∧
         (∃ p_pos ∈ surf2Carrier K.n tris_D_pos \ surf2Carrier K.n tris_rem,
           ∃ r_pos : (Fin K.n → ℝ) → (Fin K.n → ℝ),
             ContinuousOn r_pos (surf2Carrier K.n tris_D_pos \ {p_pos}) ∧
             Set.MapsTo r_pos (surf2Carrier K.n tris_D_pos \ {p_pos})
               (surf2Carrier K.n tris_rem ∩ surf2Carrier K.n tris_D_pos) ∧
             (∀ w ∈ surf2Carrier K.n tris_rem ∩ surf2Carrier K.n tris_D_pos, r_pos w = w))) →
        ({a, b, c} : Finset (Fin K.n)) ∈ fc1SurfTris K X₀_ref →
        ({a, b, c} : Finset (Fin K.n)) ⊆ C_star_ref →
        ({a, b, c} : Finset (Fin K.n)) ∉ fc1SurfTris K X₀' →
        (∀ s_plus : Finset (Fin (K.n + 1)),
          (∃ t_plus ∈ (fc1spgStellarTri K a b c).tets, zhTetFinset t_plus = s_plus) ↔
            ((∃ t ∈ K.tets, ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
                s_plus = (zhTetFinset t).image Fin.castSucc) ∨
             (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧
                (s_plus = insert (Fin.last K.n) ((zhTetFinset t \ {a}).image Fin.castSucc) ∨
                 s_plus = insert (Fin.last K.n) ((zhTetFinset t \ {b}).image Fin.castSucc) ∨
                 s_plus = insert (Fin.last K.n) ((zhTetFinset t \ {c}).image Fin.castSucc))))) →
        (∀ f_plus : Finset (Fin (K.n + 1)),
          (fc1spgStellarTri K a b c).isBdryFace f_plus ↔
            ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc) →
        (∀ t_plus : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
          t_plus ∈ (fc1spgStellarTri K a b c).tets →
          (zhTetFinset t_plus ∩ X₀'.image Fin.castSucc).Nonempty →
          ∃ t ∈ K.tets, zhTetFinset t_plus = (zhTetFinset t).image Fin.castSucc) →
        (∀ z : Fin K.n → ℝ, fc1spgPiStep a b c (fc1spgSigmaStep a b c z) = z) →
        Set.MapsTo (fc1spgPiStep a b c) (fc1spgStellarTri K a b c).carrier K.carrier →
        Set.MapsTo (fc1spgSigmaStep a b c) K.carrier (fc1spgStellarTri K a b c).carrier →
        (∀ w ∈ (fc1spgStellarTri K a b c).carrier,
          fc1spgSigmaStep a b c (fc1spgPiStep a b c w) = w) →
        List.Perm (fc1SurfTris (fc1spgStellarTri K a b c) (X₀'.image Fin.castSucc))
          ((fc1SurfTris K X₀').map (fun f => f.image Fin.castSucc)) →
        List.Perm
          (fc1SurfTris (fc1spgStellarTri K a b c)
            (insert (Fin.last K.n) (X₀_ref.image Fin.castSucc)))
          ((((fc1SurfTris K X₀_ref).erase {a, b, c}).map (fun f => f.image Fin.castSucc)) ++
            [{Fin.last K.n, Fin.castSucc a, Fin.castSucc b},
             {Fin.last K.n, Fin.castSucc b, Fin.castSucc c},
             {Fin.last K.n, Fin.castSucc c, Fin.castSucc a}]) →
        (∀ t_plus : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
          t_plus ∈ (fc1spgStellarTri K a b c).tets →
          ¬ (zhTetFinset t_plus ⊆ insert (Fin.last K.n) (X₀_ref.image Fin.castSucc))) →
        FC1SPGDecompWithWitness K₁ X₀₁ C_star
          (fc1spgStellarTri K a b c)
          (X₀'.image Fin.castSucc)
          (ι_ref.comp (fc1spgPiStep a b c))
          (insert (Fin.last K.n) (X₀_ref.image Fin.castSucc))
          (insert (Fin.last K.n) (C_star_ref.image Fin.castSucc)) := by
    clear hStageA_lem
    intro hPatchSpec K₁ X₀₁ C_star K X₀' ι_ref X₀_ref C_star_ref
      hC_star hInj_ref hImg_ref hC_star_ref
      tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
      R_neg R_pos I₁ I₂ γ_neg γ_pos
      hD1 hD2 hD4 hD5 hD6 hD7 hD8 hD9 hD10 hD11 hD12
      a b c hab hbc hca hf₀_left hf₀_isol hD14
      hf₀_tris hf₀_sub_Cstar hf₀_not_post
      hS2 hS4 hTetMeetPost hPiSigma hMapsPi hMapsSig hSigPi
      hPermPost hPermRef hNoTetRefPlus
    let K_plus : ZHCombMan3 := fc1spgStellarTri K a b c
    let π_step := fc1spgPiStep a b c
    let σ_step := fc1spgSigmaStep a b c
    let v_last : Fin (K.n + 1) := Fin.last K.n
    let f₀ : Finset (Fin K.n) := {a, b, c}
    let F : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
    let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
    let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
    let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
    let X₀'_plus : Finset (Fin (K.n + 1)) := X₀'.image Fin.castSucc
    let X₀_ref_plus : Finset (Fin (K.n + 1)) := insert v_last (X₀_ref.image Fin.castSucc)
    let C_star_ref_plus : Finset (Fin (K.n + 1)) := insert v_last (C_star_ref.image Fin.castSucc)
    let ι_ref_plus := ι_ref.comp π_step
    have hCast_inj : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    have hF_inj : Function.Injective F := Finset.image_injective hCast_inj
    have hv_not_img : ∀ S : Finset (Fin K.n), v_last ∉ S.image Fin.castSucc := by
      intro S hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hEq⟩
      exact Fin.castSucc_ne_last x hEq
    have hInj_pi : Set.InjOn π_step K_plus.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = σ_step (π_step w₁) := (hSigPi w₁ hw₁).symm
        _ = σ_step (π_step w₂) := by rw [hEq]
        _ = w₂ := hSigPi w₂ hw₂
    have hInj_ref_plus : Set.InjOn ι_ref_plus K_plus.carrier := by
      change Set.InjOn (ι_ref ∘ π_step) K_plus.carrier
      exact Set.InjOn.comp hInj_ref hInj_pi hMapsPi
    have hImg_pi : π_step '' K_plus.carrier = K.carrier := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hMapsPi hw
      · intro hz; exact ⟨σ_step z, hMapsSig hz, hPiSigma z⟩
    have hImg_ref_plus : ι_ref_plus '' K_plus.carrier = K₁.carrier := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [← hImg_ref]
        exact ⟨π_step w, hMapsPi hw, rfl⟩
      · intro hy
        rw [← hImg_ref] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨σ_step z, hMapsSig hz, congrArg ι_ref (hPiSigma z)⟩
    obtain ⟨hCompsPost, hFilterPost⟩ := (hPatchSpec.2.2.1 K a b c X₀').1 hPermPost
    obtain ⟨hC0_mem, hf0_sub_C0, hC0_uniq, hCompsRef_raw, hC0_not_rest_raw,
        hPermPrePlus_raw, hFilterRefRest_raw⟩ :=
      (hPatchSpec.2.2.1 K a b c X₀_ref).2 hab hbc hca hf₀_tris hPermRef
    have hC_star_eq_C0 : C_star_ref = fc1CompVerts K X₀_ref a := by
      refine hC0_uniq C_star_ref hC_star_ref ⟨a, Finset.mem_inter.mpr ⟨by simp, ?_⟩⟩
      exact hf₀_sub_Cstar (by simp)
    have hCompsRef : fc1SurfComps K_plus X₀_ref_plus =
        insert C_star_ref_plus (((fc1SurfComps K X₀_ref).erase C_star_ref).image F) := by
      simpa only [← hC_star_eq_C0] using hCompsRef_raw
    have hCstar_not_rest :
        C_star_ref_plus ∉ ((fc1SurfComps K X₀_ref).erase C_star_ref).image F := by
      simpa only [← hC_star_eq_C0] using hC0_not_rest_raw
    have hPermPrePlus : List.Perm
        ((fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ C_star_ref_plus)))
        (((((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))).erase f₀).map F) ++
          [f₁, f₂, f₃]) := by
      simpa only [← hC_star_eq_C0] using hPermPrePlus_raw
    have hFilterRefRest : ∀ C ∈ (fc1SurfComps K X₀_ref).erase C_star_ref,
        List.Perm
          ((fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ F C)))
          (((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C))).map F) := by
      simpa only [← hC_star_eq_C0] using hFilterRefRest_raw
    have hC_star_ref_plus : C_star_ref_plus ∈ fc1SurfComps K_plus X₀_ref_plus := by
      rw [hCompsRef]; exact Finset.mem_insert_self _ _
    have hNodupRef : (fc1SurfTris K X₀_ref).Nodup := (Finset.nodup_toList _).filter _
    obtain ⟨hVertsRefPlus_raw, hEdgesRefPlus, _, hClosedRefPlus_fn, _⟩ :=
      hPatchSpec.2.1 K.n a b c (fc1SurfTris K X₀_ref) (fc1SurfTris K_plus X₀_ref_plus)
        hab hbc hca hf₀_tris hNodupRef hPermRef
    have hD1_plus : IsClosedCombSurf2 (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus) :=
      hClosedRefPlus_fn hD1
    have hD2_plus : surf2Verts (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus) = X₀_ref_plus := by
      rw [hVertsRefPlus_raw, hD2]
    obtain ⟨f_old_star, ⟨hf_star_mem, hf_star_sub⟩, hf_star_uniq⟩ := hD7 f₀ hf₀_tris
    have hInj_f₀ : Set.InjOn ι_ref (zhSimplexCarrier K.n f₀) := by
      have hf₀_unfold := hf₀_tris
      simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
        Finset.mem_powersetCard, decide_eq_true_eq] at hf₀_unfold
      obtain ⟨t, ht, hf₀_t⟩ := hf₀_unfold.2
      refine hInj_ref.mono ?_
      rintro w ⟨hw1, hw2, hw3⟩
      exact ⟨t, ht, hw1, hw2, fun i hi => hw3 i (fun hif => hi (hf₀_t hif))⟩
    obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ :=
      hBary K.n K₁.n a b c ι_ref f_old_star hab hbc hca hInj_f₀ hf_star_sub
    let spokes : Finset (Finset (Fin (K.n + 1))) :=
      {{v_last, Fin.castSucc a}, {v_last, Fin.castSucc b}, {v_last, Fin.castSucc c}}
    have hSpokeProps : ∀ e_sp ∈ spokes,
        v_last ∈ e_sp ∧ e_sp ⊆ insert v_last (F f₀) := by
      intro e_sp he_sp
      simp only [spokes, Finset.mem_insert, Finset.mem_singleton] at he_sp
      rcases he_sp with rfl | rfl | rfl <;>
        refine ⟨by simp, fun x hx => ?_⟩ <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton] at hx;
         rcases hx with rfl | rfl <;> simp [F, f₀])
    have hNewTriProps : ∀ g_p ∈ ([f₁, f₂, f₃] : List (Finset (Fin (K.n + 1)))),
        v_last ∈ g_p ∧ g_p ⊆ insert v_last (F f₀) := by
      intro g_p hg_p
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_p
      rcases hg_p with rfl | rfl | rfl <;>
        refine ⟨by simp [f₁, f₂, f₃], fun x hx => ?_⟩ <;>
        (simp only [f₁, f₂, f₃, Finset.mem_insert, Finset.mem_singleton] at hx;
         rcases hx with rfl | rfl | rfl <;> simp [F, f₀])
    have hv_last_single_mem : ∀ s_p : Finset (Fin (K.n + 1)), v_last ∈ s_p →
        Pi.single v_last (1 : ℝ) ∈ zhSimplexCarrier (K.n + 1) s_p := by
      intro s_p hvp
      refine ⟨fun i => ?_, Fintype.sum_pi_single' v_last (1 : ℝ), fun i hi => ?_⟩
      · by_cases h : i = v_last; · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · have hne : i ≠ v_last := fun h => hi (h ▸ hvp)
        exact Pi.single_eq_of_ne hne _
    have hOldEdgeCard : ∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁), e_old.card ≤ 2 := by
      intro e_old he_old
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_old
      omega
    have hv_last_not_edge : ∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref_plus (Pi.single v_last 1) ∉ zhSimplexCarrier K₁.n e_old :=
      fun e_old he_old => hB5 e_old (hOldEdgeCard e_old he_old)
    have hSpoke_not_edge : ∀ e_sp ∈ spokes, ∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ¬ (ι_ref_plus '' zhSimplexCarrier (K.n + 1) e_sp ⊆ zhSimplexCarrier K₁.n e_old) := by
      intro e_sp he_sp e_old he_old hSub
      exact hv_last_not_edge e_old he_old
        (hSub ⟨Pi.single v_last 1, hv_last_single_mem e_sp (hSpokeProps e_sp he_sp).1, rfl⟩)
    have hv_last_face_iff : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref_plus (Pi.single v_last 1) ∈ zhSimplexCarrier K₁.n f_old ↔ f_old = f_old_star := by
      intro f_old hf_old
      rw [hB3 f_old]
      exact ⟨fun h => hf_star_uniq f_old ⟨hf_old, h⟩, fun h => h ▸ hf_star_sub⟩
    have hNewSimp_face_iff : ∀ s_p : Finset (Fin (K.n + 1)),
        v_last ∈ s_p → s_p ⊆ insert v_last (F f₀) →
        ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
          ι_ref_plus '' zhSimplexCarrier (K.n + 1) s_p ⊆ zhSimplexCarrier K₁.n f_old ↔
            f_old = f_old_star := by
      intro s_p hvp hsub f_old hf_old
      rw [hB4 s_p f_old hvp hsub]
      exact ⟨fun h => hf_star_uniq f_old ⟨hf_old, h⟩, fun h => h ▸ hf_star_sub⟩
    have hD4_plus : ∀ v_old ∈ X₀₁,
        ∃! v_new ∈ X₀_ref_plus, ι_ref_plus (Pi.single v_new 1) = Pi.single v_old 1 := by
      intro v_old hv_old
      obtain ⟨v_new, ⟨hv_mem, hv_eq⟩, hv_uniq⟩ := hD4 v_old hv_old
      refine ⟨Fin.castSucc v_new, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv_mem), ?_⟩, ?_⟩
      · rw [hB1 v_new, hv_eq]
      · rintro u_p ⟨hu_mem, hu_eq⟩
        rcases Finset.mem_insert.mp hu_mem with rfl | hu_img
        · exfalso
          have hmem1 : Pi.single v_old (1 : ℝ) ∈ zhSimplexCarrier K₁.n {v_old} := by
            refine ⟨fun i => ?_, Fintype.sum_pi_single' v_old (1 : ℝ), fun i hi => ?_⟩
            · by_cases h : i = v_old; · subst h; simp
              · simp [Pi.single_eq_of_ne h]
            · exact Pi.single_eq_of_ne (Finset.notMem_singleton.mp hi) _
          exact hB5 {v_old} (by simp) (hu_eq ▸ hmem1)
        · rcases Finset.mem_image.mp hu_img with ⟨u, hu_ref, rfl⟩
          rw [hB1 u] at hu_eq
          exact congrArg Fin.castSucc (hv_uniq u ⟨hu_ref, hu_eq⟩)
    have hD5_plus : ∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        let E_sub_p := @Finset.filter _
          (fun e' => ι_ref_plus '' zhSimplexCarrier (K.n + 1) e' ⊆ zhSimplexCarrier K₁.n e_old)
          (Classical.decPred _) (surf2Edges (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus))
        let V_sub_p := @Finset.filter _
          (fun v' => ι_ref_plus (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
          (Classical.decPred _) X₀_ref_plus
        E_sub_p.Nonempty ∧ V_sub_p.card = E_sub_p.card + 1 := by
      intro e_old he_old
      obtain ⟨hE_ne, hVE_card⟩ := hD5 e_old he_old
      let E_sub := @Finset.filter _
        (fun e' => ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) (surf2Edges K.n (fc1SurfTris K X₀_ref))
      let V_sub := @Finset.filter _
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) X₀_ref
      have hE_eq : @Finset.filter _
          (fun e' => ι_ref_plus '' zhSimplexCarrier (K.n + 1) e' ⊆ zhSimplexCarrier K₁.n e_old)
          (Classical.decPred _) (surf2Edges (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus)) =
          E_sub.image F := by
        ext e_p
        simp only [Finset.mem_filter, hEdgesRefPlus, Finset.mem_union, Finset.mem_image, E_sub]
        constructor
        · rintro ⟨⟨e, he_in, rfl⟩ | he_sp, hSub⟩
          · rw [hB2 e] at hSub
            exact ⟨e, ⟨he_in, hSub⟩, rfl⟩
          · exact False.elim (hSpoke_not_edge e_p he_sp e_old he_old hSub)
        · rintro ⟨e, ⟨he_in, hSub⟩, rfl⟩
          rw [hB2 e]
          exact ⟨Or.inl ⟨e, he_in, rfl⟩, hSub⟩
      have hV_eq : @Finset.filter _
          (fun v' => ι_ref_plus (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
          (Classical.decPred _) X₀_ref_plus =
          V_sub.image Fin.castSucc := by
        ext v_p
        simp only [Finset.mem_filter, X₀_ref_plus, Finset.mem_insert, Finset.mem_image, V_sub]
        constructor
        · rintro ⟨rfl | ⟨v, hv_in, rfl⟩, hIn⟩
          · exact False.elim (hv_last_not_edge e_old he_old hIn)
          · rw [hB1 v] at hIn
            exact ⟨v, ⟨hv_in, hIn⟩, rfl⟩
        · rintro ⟨v, ⟨hv_in, hIn⟩, rfl⟩
          rw [hB1 v]
          exact ⟨Or.inr ⟨v, hv_in, rfl⟩, hIn⟩
      dsimp only
      rw [hE_eq, hV_eq, Finset.card_image_of_injective _ hCast_inj,
          Finset.card_image_of_injective _ hF_inj]
      exact ⟨hE_ne.image F, hVE_card⟩
    have hD6_plus : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
        let tris_f_p := (fc1SurfTris K_plus X₀_ref_plus).filter
          (fun f' => @decide (ι_ref_plus '' zhSimplexCarrier (K.n + 1) f' ⊆ zhSimplexCarrier K₁.n f_old)
            (Classical.propDecidable _))
        IsFC1SContractiblePatch (K.n + 1) tris_f_p ∧
        surf2Verts (K.n + 1) tris_f_p = @Finset.filter _
          (fun v' => ι_ref_plus (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)
          (Classical.decPred _) X₀_ref_plus ∧
        surf2Edges (K.n + 1) tris_f_p = @Finset.filter _
          (fun e' => ι_ref_plus '' zhSimplexCarrier (K.n + 1) e' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.decPred _) (surf2Edges (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus)) := by
      intro f_old hf_old
      obtain ⟨hPatch_f, hVerts_f, hEdges_f⟩ := hD6 f_old hf_old
      let P : Finset (Fin K.n) → Bool := fun f' =>
        @decide (ι_ref '' zhSimplexCarrier K.n f' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _)
      let P_p : Finset (Fin (K.n + 1)) → Bool := fun f'_p =>
        @decide (ι_ref_plus '' zhSimplexCarrier (K.n + 1) f'_p ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _)
      let tris_f := (fc1SurfTris K X₀_ref).filter P
      let tris_f_p := (fc1SurfTris K_plus X₀_ref_plus).filter P_p
      have hPF : P_p ∘ F = P := by
        funext g
        dsimp [P_p, P]
        rw [Bool.eq_iff_iff,
            @decide_eq_true_eq _ (Classical.propDecidable _),
            @decide_eq_true_eq _ (Classical.propDecidable _), hB2 g]
      have hPerm_step1 : List.Perm tris_f_p
          (((((fc1SurfTris K X₀_ref).erase f₀).filter P).map F) ++ ([f₁, f₂, f₃].filter P_p)) := by
        have h1 : List.Perm tris_f_p
            ((((fc1SurfTris K X₀_ref).erase f₀).map F ++ [f₁, f₂, f₃]).filter P_p) :=
          hPermRef.filter P_p
        rw [List.filter_append, List.filter_map, hPF] at h1
        exact h1
      have hPerm_er : List.Perm (((fc1SurfTris K X₀_ref).erase f₀).filter P) (tris_f.erase f₀) := by
        have hnd1 : (((fc1SurfTris K X₀_ref).erase f₀).filter P).Nodup :=
          (hNodupRef.erase f₀).filter P
        have hnd2 : (tris_f.erase f₀).Nodup := (hNodupRef.filter P).erase f₀
        refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun g => ?_)
        rw [List.mem_filter, (hNodupRef.filter P).mem_erase_iff,
            hNodupRef.mem_erase_iff, List.mem_filter]
        tauto
      by_cases hEq : f_old = f_old_star
      · subst hEq
        have hf₀_in_tf : f₀ ∈ tris_f := by
          dsimp [tris_f, P]
          rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact ⟨hf₀_tris, hf_star_sub⟩
        have hNewPass : ∀ g_p ∈ ([f₁, f₂, f₃] : List (Finset (Fin (K.n + 1)))), P_p g_p = true := by
          intro g_p hg_p
          dsimp [P_p]
          rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
          exact (hNewSimp_face_iff g_p (hNewTriProps g_p hg_p).1
            (hNewTriProps g_p hg_p).2 f_old hf_old).mpr rfl
        have hFilterNew : [f₁, f₂, f₃].filter P_p = [f₁, f₂, f₃] := by
          simp [hNewPass f₁ (by simp), hNewPass f₂ (by simp), hNewPass f₃ (by simp)]
        have hPerm_tf : List.Perm tris_f_p (((tris_f.erase f₀).map F) ++ [f₁, f₂, f₃]) := by
          refine hPerm_step1.trans ?_
          rw [hFilterNew]
          exact (hPerm_er.map F).append_right _
        obtain ⟨hV_tf, hE_tf, _, _, hPatch_tf_fn⟩ :=
          hPatchSpec.2.1 K.n a b c tris_f tris_f_p hab hbc hca hf₀_in_tf
            (hNodupRef.filter P) hPerm_tf
        refine ⟨hPatch_tf_fn hPatch_f, ?_, ?_⟩
        · change surf2Verts (K.n + 1) tris_f_p = _
          rw [hV_tf, hVerts_f]
          ext v_p
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, X₀_ref_plus]
          constructor
          · rintro (rfl | ⟨v, ⟨hv_ref, hv_in⟩, rfl⟩)
            · exact ⟨Or.inl rfl, (hv_last_face_iff f_old hf_old).mpr rfl⟩
            · rw [hB1 v]
              exact ⟨Or.inr ⟨v, hv_ref, rfl⟩, hv_in⟩
          · rintro ⟨rfl | ⟨v, hv_ref, rfl⟩, hv_in⟩
            · exact Or.inl rfl
            · rw [hB1 v] at hv_in
              exact Or.inr ⟨v, ⟨hv_ref, hv_in⟩, rfl⟩
        · change surf2Edges (K.n + 1) tris_f_p = _
          rw [hE_tf, hEdges_f]
          ext e_p
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, hEdgesRefPlus]
          constructor
          · rintro (⟨e, ⟨he_ref, he_in⟩, rfl⟩ | he_sp)
            · rw [hB2 e]
              exact ⟨Or.inl ⟨e, he_ref, rfl⟩, he_in⟩
            · exact ⟨Or.inr he_sp, (hNewSimp_face_iff e_p
                (hSpokeProps e_p he_sp).1 (hSpokeProps e_p he_sp).2 f_old hf_old).mpr rfl⟩
          · rintro ⟨⟨e, he_ref, rfl⟩ | he_sp, he_in⟩
            · rw [hB2 e] at he_in
              exact Or.inl ⟨e, ⟨he_ref, he_in⟩, rfl⟩
            · exact Or.inr he_sp
      · have hf₀_not_tf : f₀ ∉ tris_f := by
          dsimp [tris_f, P]
          rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
          rintro ⟨_, hSub⟩
          exact hEq (hf_star_uniq f_old ⟨hf_old, hSub⟩)
        have hNewFail : ∀ g_p ∈ ([f₁, f₂, f₃] : List (Finset (Fin (K.n + 1)))), P_p g_p = false := by
          intro g_p hg_p
          dsimp [P_p]
          rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
          intro hSub
          exact hEq ((hNewSimp_face_iff g_p (hNewTriProps g_p hg_p).1
            (hNewTriProps g_p hg_p).2 f_old hf_old).mp hSub)
        have hFilterNew : [f₁, f₂, f₃].filter P_p = [] := by
          simp [hNewFail f₁ (by simp), hNewFail f₂ (by simp), hNewFail f₃ (by simp)]
        have hPerm_tf : List.Perm tris_f_p (tris_f.map F) := by
          refine hPerm_step1.trans ?_
          rw [hFilterNew, List.append_nil]
          have her_eq : tris_f.erase f₀ = tris_f := List.erase_of_not_mem hf₀_not_tf
          simpa [her_eq] using hPerm_er.map F
        obtain ⟨hV_tf, hE_tf, _, _, hPatch_tf_fn⟩ :=
          hPatchSpec.1 K.n a b c tris_f tris_f_p hab hbc hca hf₀_not_tf hPerm_tf
        refine ⟨hPatch_tf_fn hPatch_f, ?_, ?_⟩
        · change surf2Verts (K.n + 1) tris_f_p = _
          rw [hV_tf, hVerts_f]
          ext v_p
          simp only [Finset.mem_image, Finset.mem_filter, X₀_ref_plus, Finset.mem_insert]
          constructor
          · rintro ⟨v, ⟨hv_ref, hv_in⟩, rfl⟩
            rw [hB1 v]
            exact ⟨Or.inr ⟨v, hv_ref, rfl⟩, hv_in⟩
          · rintro ⟨rfl | ⟨v, hv_ref, rfl⟩, hv_in⟩
            · exact False.elim (hEq ((hv_last_face_iff f_old hf_old).mp hv_in))
            · rw [hB1 v] at hv_in
              exact ⟨v, ⟨hv_ref, hv_in⟩, rfl⟩
        · change surf2Edges (K.n + 1) tris_f_p = _
          rw [hE_tf, hEdges_f]
          ext e_p
          simp only [Finset.mem_image, Finset.mem_filter, hEdgesRefPlus, Finset.mem_union]
          constructor
          · rintro ⟨e, ⟨he_ref, he_in⟩, rfl⟩
            rw [hB2 e]
            exact ⟨Or.inl ⟨e, he_ref, rfl⟩, he_in⟩
          · rintro ⟨⟨e, he_ref, rfl⟩ | he_sp, he_in⟩
            · rw [hB2 e] at he_in
              exact ⟨e, ⟨he_ref, he_in⟩, rfl⟩
            · exact False.elim (hEq ((hNewSimp_face_iff e_p
                (hSpokeProps e_p he_sp).1 (hSpokeProps e_p he_sp).2 f_old hf_old).mp he_in))
    have hD7_plus : ∀ f'_p ∈ fc1SurfTris K_plus X₀_ref_plus,
        ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
          ι_ref_plus '' zhSimplexCarrier (K.n + 1) f'_p ⊆ zhSimplexCarrier K₁.n f_old := by
      intro f'_p hf'_p
      have hmem : f'_p ∈ (((fc1SurfTris K X₀_ref).erase f₀).map F) ++ [f₁, f₂, f₃] :=
        hPermRef.mem_iff.mp hf'_p
      rcases List.mem_append.mp hmem with hf_map | hf_new
      · rcases List.mem_map.mp hf_map with ⟨f', hf'_er, rfl⟩
        dsimp only [ι_ref_plus, π_step, F]
        simp_rw [hB2 f']
        exact hD7 f' (List.mem_of_mem_erase hf'_er)
      · refine ⟨f_old_star, ⟨hf_star_mem, ?_⟩, ?_⟩
        · exact (hNewSimp_face_iff f'_p (hNewTriProps f'_p hf_new).1
            (hNewTriProps f'_p hf_new).2 f_old_star hf_star_mem).mpr rfl
        · rintro f_old ⟨hf_old, hSub⟩
          exact (hNewSimp_face_iff f'_p (hNewTriProps f'_p hf_new).1
            (hNewTriProps f'_p hf_new).2 f_old hf_old).mp hSub
    have hD8_plus : ∀ e'_p ∈ surf2Edges (K.n + 1) (fc1SurfTris K_plus X₀_ref_plus),
        (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
          ι_ref_plus '' zhSimplexCarrier (K.n + 1) e'_p ⊆ zhSimplexCarrier K₁.n e_old) ∨
        ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
            ι_ref_plus '' zhSimplexCarrier (K.n + 1) e'_p ⊆ zhSimplexCarrier K₁.n e_old) ∧
          ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
            ι_ref_plus '' zhSimplexCarrier (K.n + 1) e'_p ⊆ zhSimplexCarrier K₁.n f_old) := by
      intro e'_p he'_p
      rw [hEdgesRefPlus] at he'_p
      rcases Finset.mem_union.mp he'_p with he_img | he_sp
      · rcases Finset.mem_image.mp he_img with ⟨e', he', rfl⟩
        dsimp only [ι_ref_plus, π_step]
        simp_rw [hB2 e']
        exact hD8 e' he'
      · right
        refine ⟨?_, f_old_star, ⟨hf_star_mem, ?_⟩, ?_⟩
        · rintro ⟨e_old, he_old, hSub⟩
          exact hSpoke_not_edge e'_p he_sp e_old he_old hSub
        · exact (hNewSimp_face_iff e'_p (hSpokeProps e'_p he_sp).1
            (hSpokeProps e'_p he_sp).2 f_old_star hf_star_mem).mpr rfl
        · rintro f_old ⟨hf_old, hSub⟩
          exact (hNewSimp_face_iff e'_p (hSpokeProps e'_p he_sp).1
            (hSpokeProps e'_p he_sp).2 f_old hf_old).mp hSub
    have hD9_plus : ∀ v'_p ∈ X₀_ref_plus,
        (∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
          ι_ref_plus (Pi.single v'_p 1) ∈ zhSimplexCarrier K₁.n e_old) ∨
        (∃! f_old ∈ fc1SurfTris K₁ X₀₁,
          ι_ref_plus (Pi.single v'_p 1) ∈ zhSimplexCarrier K₁.n f_old) := by
      intro v'_p hv'_p
      rcases Finset.mem_insert.mp hv'_p with rfl | hv_img
      · right
        refine ⟨f_old_star, ⟨hf_star_mem, (hv_last_face_iff f_old_star hf_star_mem).mpr rfl⟩, ?_⟩
        rintro f_old ⟨hf_old, hIn⟩
        exact (hv_last_face_iff f_old hf_old).mp hIn
      · rcases Finset.mem_image.mp hv_img with ⟨v', hv', rfl⟩
        dsimp only [ι_ref_plus, π_step]
        simp_rw [hB1 v']
        exact hD9 v' hv'
    let tris_pre := (fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
    let tris_pre_plus := (fc1SurfTris K_plus X₀_ref_plus).filter
      (fun f => decide (f ⊆ C_star_ref_plus))
    have hf₀_in_pre : f₀ ∈ tris_pre := by
      dsimp [tris_pre]
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hf₀_tris, hf₀_sub_Cstar⟩
    have hPreCard3 : ∀ f ∈ tris_pre, f.card = 3 := by
      intro f hf
      have hf_ref := (List.mem_filter.mp hf).1
      simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList,
        Finset.mem_powersetCard] at hf_ref
      exact hf_ref.1.2
    obtain ⟨_, _, hCarPre_fn, _, _⟩ :=
      hPatchSpec.2.1 K.n a b c tris_pre tris_pre_plus hab hbc hca hf₀_in_pre
        (hNodupRef.filter _) hPermPrePlus
    obtain ⟨hSigCarPre, _⟩ := hCarPre_fn hPreCard3
    have hD10_plus : ι_ref_plus '' surf2Carrier (K.n + 1) tris_pre_plus =
        surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) := by
      rw [← hSigCarPre, ← hD10]
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, (congrArg ι_ref (hPiSigma z)).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨σ_step z, ⟨z, hz, rfl⟩, congrArg ι_ref (hPiSigma z)⟩
    have hD11_plus : ∀ C_r_p ∈ fc1SurfComps K_plus X₀_ref_plus, C_r_p ≠ C_star_ref_plus →
        C_r_p ∈ fc1SurfComps K_plus X₀'_plus ∧
        List.Perm
          ((fc1SurfTris K_plus X₀'_plus).filter (fun f => decide (f ⊆ C_r_p)))
          ((fc1SurfTris K_plus X₀_ref_plus).filter (fun f => decide (f ⊆ C_r_p))) := by
      intro C_r_p hCr_mem hCr_ne
      rw [hCompsRef] at hCr_mem
      rcases Finset.mem_insert.mp hCr_mem with rfl | hCr_img
      · exact False.elim (hCr_ne rfl)
      · rcases Finset.mem_image.mp hCr_img with ⟨C_r, hCr_er, rfl⟩
        have hCr_ne_old : C_r ≠ C_star_ref := (Finset.mem_erase.mp hCr_er).1
        have hCr_mem_old : C_r ∈ fc1SurfComps K X₀_ref := (Finset.mem_erase.mp hCr_er).2
        obtain ⟨hCr_post, hPerm_Cr⟩ := hD11 C_r hCr_mem_old hCr_ne_old
        refine ⟨by rw [hCompsPost]; exact Finset.mem_image_of_mem _ hCr_post, ?_⟩
        exact (hFilterPost C_r).trans
          ((hPerm_Cr.map F).trans (hFilterRefRest C_r hCr_er).symm)
    rcases hD14 with ⟨hRemNe, hPatchDneg, hPatchDpos, hPatchAleft, hPatchAright,
      hPermPre, hPermPostDecomp, hDisjD,
      hRneg_ne, hRpos_ne, hDisjR, hRneg_card, hRpos_card, hDisjRV,
      hRimVA, hRimVD, hRimEA, hRimED, hRneg_sub, hRpos_sub,
      hI1_ne, hI2_ne, hDisjI, hDisjIV, hI1_card, hI2_card,
      hSeamV, hSeamE, hDisjALR,
      hCont_gneg, hEnd_gneg, hMaps_gneg, hEss_gneg,
      hCont_gpos, hEnd_gpos, hMaps_gpos, hEss_gpos,
      hRetr_neg, hRetr_pos⟩
    have hNodupPreDecomp : (tris_rem ++ (tris_A_left ++ tris_A_right)).Nodup :=
      hPermPre.nodup_iff.mp (hNodupRef.filter _)
    obtain ⟨hNodupRem, hNodupALR, hDisjRemALR⟩ := List.nodup_append.mp hNodupPreDecomp
    obtain ⟨hNodupAL, hNodupAR, hDisjAL_AR⟩ := List.nodup_append.mp hNodupALR
    have hf₀_not_rem : f₀ ∉ tris_rem := fun h =>
      hDisjRemALR f₀ h f₀ (List.mem_append_left _ hf₀_left) rfl
    have hf₀_not_AR : f₀ ∉ tris_A_right := fun h =>
      hDisjAL_AR f₀ hf₀_left f₀ h rfl
    have hSubPostTris : ∀ g ∈ tris_rem ++ (tris_D_neg ++ tris_D_pos),
        g ∈ fc1SurfTris K X₀' := fun g hg =>
      (List.mem_filter.mp (hPermPostDecomp.symm.mem_iff.mp hg)).1
    have hf₀_not_Dneg : f₀ ∉ tris_D_neg := fun h =>
      hf₀_not_post (hSubPostTris f₀ (List.mem_append_right _ (List.mem_append_left _ h)))
    have hf₀_not_Dpos : f₀ ∉ tris_D_pos := fun h =>
      hf₀_not_post (hSubPostTris f₀ (List.mem_append_right _ (List.mem_append_right _ h)))
    have hf₀_not_Dboth : f₀ ∉ tris_D_neg ++ tris_D_pos := by
      rw [List.mem_append, not_or]; exact ⟨hf₀_not_Dneg, hf₀_not_Dpos⟩
    have hCard3_rem : ∀ g ∈ tris_rem, g.card = 3 := fun g hg => by
      have := hSubPostTris g (List.mem_append_left _ hg)
      simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard] at this
      exact this.1.2
    have hCard3_Dneg : ∀ g ∈ tris_D_neg, g.card = 3 := hPatchDneg.2.2.1
    have hCard3_Dpos : ∀ g ∈ tris_D_pos, g.card = 3 := hPatchDpos.2.2.1
    let tris_rem_p := tris_rem.map F
    let tris_A_left_p := ((tris_A_left.erase f₀).map F) ++ [f₁, f₂, f₃]
    let tris_A_right_p := tris_A_right.map F
    let tris_D_neg_p := tris_D_neg.map F
    let tris_D_pos_p := tris_D_pos.map F
    let R_neg_p := R_neg.image F
    let R_pos_p := R_pos.image F
    let I₁_p := I₁.image F
    let I₂_p := I₂.image F
    let γ_neg_p := σ_step ∘ γ_neg
    let γ_pos_p := σ_step ∘ γ_pos
    obtain ⟨hV_rem, hE_rem, hCar_rem_fn, _, _⟩ :=
      hPatchSpec.1 K.n a b c tris_rem tris_rem_p hab hbc hca hf₀_not_rem (List.Perm.refl _)
    obtain ⟨hV_AR, hE_AR, _, _, hPatchAR_fn⟩ :=
      hPatchSpec.1 K.n a b c tris_A_right tris_A_right_p hab hbc hca hf₀_not_AR (List.Perm.refl _)
    obtain ⟨hV_Dneg, hE_Dneg, hCar_Dneg_fn, _, hPatchDneg_fn⟩ :=
      hPatchSpec.1 K.n a b c tris_D_neg tris_D_neg_p hab hbc hca hf₀_not_Dneg (List.Perm.refl _)
    obtain ⟨hV_Dpos, hE_Dpos, hCar_Dpos_fn, _, hPatchDpos_fn⟩ :=
      hPatchSpec.1 K.n a b c tris_D_pos tris_D_pos_p hab hbc hca hf₀_not_Dpos (List.Perm.refl _)
    obtain ⟨hV_Dboth, hE_Dboth, _, _, _⟩ :=
      hPatchSpec.1 K.n a b c (tris_D_neg ++ tris_D_pos) (tris_D_neg_p ++ tris_D_pos_p)
        hab hbc hca hf₀_not_Dboth (by rw [← List.map_append])
    obtain ⟨hV_AL, hE_AL, _, _, hPatchAL_fn⟩ :=
      hPatchSpec.2.1 K.n a b c tris_A_left tris_A_left_p hab hbc hca hf₀_left
        hNodupAL (List.Perm.refl _)
    have hPerm_ALR_p : List.Perm (tris_A_left_p ++ tris_A_right_p)
        ((((tris_A_left ++ tris_A_right).erase f₀).map F) ++ [f₁, f₂, f₃]) := by
      rw [List.erase_append_left tris_A_right hf₀_left, List.map_append]
      dsimp [tris_A_left_p, tris_A_right_p]
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    obtain ⟨hV_ALR, hE_ALR, _, _, _⟩ :=
      hPatchSpec.2.1 K.n a b c (tris_A_left ++ tris_A_right) (tris_A_left_p ++ tris_A_right_p)
        hab hbc hca (List.mem_append_left _ hf₀_left) hNodupALR hPerm_ALR_p
    have hD12_plus : ∃ f_post_p ∈ tris_D_neg_p,
        ∀ t_p : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
          t_p ∈ K_plus.tets → (zhTetFinset t_p ∩ f_post_p).Nonempty →
          Disjoint (zhTetFinset t_p)
            (X₀_ref_plus ∪ surf2Verts (K.n + 1) tris_rem_p ∪
              surf2Verts (K.n + 1) tris_D_pos_p) := by
      obtain ⟨f_post, hf_post_mem, hf_post_isol⟩ := hD12
      have hf_post_X : f_post ⊆ X₀' := by
        have hm := hSubPostTris f_post (List.mem_append_right _ (List.mem_append_left _ hf_post_mem))
        simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard] at hm
        exact hm.1.1
      refine ⟨F f_post, List.mem_map_of_mem hf_post_mem, fun t_p ht_p hne => ?_⟩
      have hne_X : (zhTetFinset t_p ∩ X₀'_plus).Nonempty := by
        rcases hne with ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hw_t, hw_f⟩
        exact ⟨w, Finset.mem_inter.mpr ⟨hw_t, Finset.image_subset_image hf_post_X hw_f⟩⟩
      obtain ⟨t, ht, hEqTet⟩ := hTetMeetPost t_p ht_p hne_X
      rw [hEqTet, hV_rem, hV_Dpos]
      have hne_old : (zhTetFinset t ∩ f_post).Nonempty := by
        rw [hEqTet, ← Finset.image_inter _ _ hCast_inj] at hne
        exact Finset.Nonempty.of_image hne
      have hDisj_old := hf_post_isol t ht hne_old
      rw [Finset.disjoint_left]
      intro w hw_t hw_forb
      rcases Finset.mem_image.mp hw_t with ⟨v, hv_t, rfl⟩
      dsimp only [X₀_ref_plus, v_last] at hw_forb
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Fin.castSucc_ne_last, false_or, hCast_inj.eq_iff, exists_eq_right] at hw_forb
      have hv_forb : v ∈ X₀_ref ∪ surf2Verts K.n tris_rem ∪ surf2Verts K.n tris_D_pos := by
        simp only [Finset.mem_union]; exact hw_forb
      exact Finset.disjoint_left.mp hDisj_old hv_t hv_forb
    have hD13_plus : ∃ f_pre_p ∈ tris_A_left_p,
        ∀ t_p : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1),
          t_p ∈ K_plus.tets → (zhTetFinset t_p ∩ f_pre_p).Nonempty →
          Disjoint (zhTetFinset t_p)
            (X₀'_plus ∪ (X₀_ref_plus \ C_star_ref_plus) ∪
              surf2Verts (K.n + 1) tris_rem_p ∪
              surf2Verts (K.n + 1) tris_A_right_p) ∧
          (∀ v_p ∈ zhTetFinset t_p, ∀ f_b_p : Finset (Fin (K.n + 1)),
            K_plus.isBdryFace f_b_p → v_p ∉ f_b_p) := by
      refine ⟨f₁, List.mem_append_right _ (by simp), fun t_p ht_p hne => ?_⟩
      have hParent : ∃ t ∈ K.tets, (zhTetFinset t ∩ f₀).Nonempty ∧
          zhTetFinset t_p ⊆ insert v_last (F (zhTetFinset t)) := by
        rcases (hS2 (zhTetFinset t_p)).mp ⟨t_p, ht_p, rfl⟩ with
          ⟨t, ht, _, hEq⟩ | ⟨t, ht, hf₀_sub, h3⟩
        · refine ⟨t, ht, ?_, by rw [hEq]; exact Finset.subset_insert _ _⟩
          rcases hne with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hw_t, hw_f1⟩
          rw [hEq] at hw_t
          rcases Finset.mem_image.mp hw_t with ⟨v, hv_t, rfl⟩
          dsimp only [f₁, v_last] at hw_f1
          simp only [Finset.mem_insert, Finset.mem_singleton,
            Fin.castSucc_ne_last, false_or, hCast_inj.eq_iff] at hw_f1
          rcases hw_f1 with hv_eq | hv_eq
          · exact ⟨v, Finset.mem_inter.mpr ⟨hv_t, by rw [hv_eq]; simp [f₀]⟩⟩
          · exact ⟨v, Finset.mem_inter.mpr ⟨hv_t, by rw [hv_eq]; simp [f₀]⟩⟩
        · refine ⟨t, ht, ⟨a, Finset.mem_inter.mpr ⟨hf₀_sub (by simp), by simp [f₀]⟩⟩, ?_⟩
          rcases h3 with hEq | hEq | hEq <;> rw [hEq] <;>
            exact Finset.insert_subset_insert _
              (Finset.image_subset_image Finset.sdiff_subset)
      obtain ⟨t, ht, hne_f₀, hSub_tp⟩ := hParent
      obtain ⟨hDisj_t, hNoBdry_t⟩ := hf₀_isol t ht hne_f₀
      have hSdiffEq : X₀_ref_plus \ C_star_ref_plus = F (X₀_ref \ C_star_ref) := by
        ext w
        simp only [X₀_ref_plus, C_star_ref_plus, F, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨rfl | ⟨v, hv_ref, rfl⟩, hnot⟩
          · exact False.elim (hnot (Or.inl rfl))
          · refine ⟨v, ⟨hv_ref, fun hv_c => hnot (Or.inr ⟨v, hv_c, rfl⟩)⟩, rfl⟩
        · rintro ⟨v, ⟨hv_ref, hv_not_c⟩, rfl⟩
          refine ⟨Or.inr ⟨v, hv_ref, rfl⟩, ?_⟩
          rintro (hlast | ⟨v', hv'_c, hEq⟩)
          · exact Fin.castSucc_ne_last v hlast
          · exact hv_not_c (hCast_inj hEq ▸ hv'_c)
      refine ⟨?_, ?_⟩
      · rw [hSdiffEq, hV_rem, hV_AR]
        refine Disjoint.mono_left hSub_tp ?_
        rw [Finset.disjoint_left]
        intro w hw_ins hw_forb
        simp only [X₀'_plus, F, Finset.mem_union, Finset.mem_image] at hw_forb
        have hw_img : w ∈ (X₀' ∪ (X₀_ref \ C_star_ref) ∪ surf2Verts K.n tris_rem ∪
            surf2Verts K.n tris_A_right).image Fin.castSucc := by
          simp only [Finset.mem_image, Finset.mem_union]
          rcases hw_forb with ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
          · exact ⟨x, Or.inl (Or.inl (Or.inl hx)), rfl⟩
          · exact ⟨x, Or.inl (Or.inl (Or.inr hx)), rfl⟩
          · exact ⟨x, Or.inl (Or.inr hx), rfl⟩
          · exact ⟨x, Or.inr hx, rfl⟩
        rcases Finset.mem_image.mp hw_img with ⟨v, hv_forb, rfl⟩
        dsimp only [v_last, F] at hw_ins
        simp only [Finset.mem_insert, Finset.mem_image, Fin.castSucc_ne_last,
          false_or, hCast_inj.eq_iff, exists_eq_right] at hw_ins
        exact Finset.disjoint_left.mp hDisj_t hw_ins hv_forb
      · intro v_p hv_p f_b_p hfb_p hv_in
        rcases (hS4 f_b_p).mp hfb_p with ⟨f_b, hfb, rfl⟩
        rcases Finset.mem_image.mp hv_in with ⟨v, hv_fb, rfl⟩
        have hmem := hSub_tp hv_p
        dsimp only [v_last, F] at hmem
        simp only [Finset.mem_insert, Finset.mem_image, Fin.castSucc_ne_last,
          false_or, hCast_inj.eq_iff, exists_eq_right] at hmem
        exact hNoBdry_t v hmem f_b hfb hv_fb
    have hBiUnionImg : ∀ S : Finset (Finset (Fin K.n)),
        Finset.biUnion (S.image F) id = (Finset.biUnion S id).image Fin.castSucc := by
      intro S
      ext w
      simp only [F, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨e_p, ⟨e, he_S, rfl⟩, hw_ep⟩
        rcases Finset.mem_image.mp hw_ep with ⟨x, hx_e, rfl⟩
        exact ⟨x, ⟨e, he_S, hx_e⟩, rfl⟩
      · rintro ⟨x, ⟨e, he_S, hx_e⟩, rfl⟩
        exact ⟨e.image Fin.castSucc, ⟨e, he_S, rfl⟩, Finset.mem_image_of_mem _ hx_e⟩
    have hInterVertInsert : ∀ A B : Finset (Fin K.n),
        A.image Fin.castSucc ∩ insert v_last (B.image Fin.castSucc) =
          (A ∩ B).image Fin.castSucc := by
      intro A B
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hxA, rfl⟩, hlast | ⟨y, hyB, hxy⟩⟩
        · exact False.elim (Fin.castSucc_ne_last x hlast)
        · exact ⟨x, ⟨hxA, hCast_inj hxy ▸ hyB⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
        exact ⟨⟨x, hxA, rfl⟩, Or.inr ⟨x, hxB, rfl⟩⟩
    have hInterVertInsertL : ∀ A B : Finset (Fin K.n),
        insert v_last (A.image Fin.castSucc) ∩ B.image Fin.castSucc =
          (A ∩ B).image Fin.castSucc := by
      intro A B
      rw [Finset.inter_comm, hInterVertInsert B A, Finset.inter_comm]
    have hInterEdgeSpokes : ∀ E₁ E₂ : Finset (Finset (Fin K.n)),
        E₁.image F ∩ (E₂.image F ∪ spokes) = (E₁ ∩ E₂).image F := by
      intro E₁ E₂
      ext e_p
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, heq⟩ | he_sp⟩
        · exact ⟨e₁, ⟨he₁, hF_inj heq ▸ he₂⟩, rfl⟩
        · exact False.elim (hv_not_img e₁ (hSpokeProps _ he_sp).1)
      · rintro ⟨e, ⟨he₁, he₂⟩, rfl⟩
        exact ⟨⟨e, he₁, rfl⟩, Or.inl ⟨e, he₂, rfl⟩⟩
    have hInterEdgeSpokesL : ∀ E₁ E₂ : Finset (Finset (Fin K.n)),
        (E₁.image F ∪ spokes) ∩ E₂.image F = (E₁ ∩ E₂).image F := by
      intro E₁ E₂
      rw [Finset.inter_comm, hInterEdgeSpokes E₂ E₁, Finset.inter_comm]
    have hPermPre_p : List.Perm tris_pre_plus
        (tris_rem_p ++ (tris_A_left_p ++ tris_A_right_p)) := by
      refine hPermPrePlus.trans ?_
      have hEr1 : List.Perm (tris_pre.erase f₀)
          ((tris_rem ++ (tris_A_left ++ tris_A_right)).erase f₀) :=
        hPermPre.erase f₀
      rw [List.erase_append_right _ hf₀_not_rem,
          List.erase_append_left _ hf₀_left] at hEr1
      have hMap1 : List.Perm (((tris_pre.erase f₀).map F) ++ [f₁, f₂, f₃])
          (((tris_rem ++ ((tris_A_left.erase f₀) ++ tris_A_right)).map F) ++ [f₁, f₂, f₃]) :=
        (hEr1.map F).append_right _
      refine hMap1.trans ?_
      simp only [List.map_append]
      dsimp [tris_rem_p, tris_A_left_p, tris_A_right_p]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      exact List.Perm.append_left tris_rem_p
        (List.Perm.append_left ((tris_A_left.erase f₀).map F) List.perm_append_comm)
    let postComps := (fc1SurfComps K X₀').filter
      (fun C' => C' ∉ (fc1SurfComps K X₀_ref).erase C_star_ref)
    let postComps_p := (fc1SurfComps K_plus X₀'_plus).filter
      (fun C' => C' ∉ (fc1SurfComps K_plus X₀_ref_plus).erase C_star_ref_plus)
    let Q_post : Finset (Fin K.n) → Bool := fun f =>
      decide (∃ C' ∈ postComps, f ⊆ C')
    let Q_post_p : Finset (Fin K_plus.n) → Bool := fun f_p =>
      decide (∃ C'_p ∈ postComps_p, f_p ⊆ C'_p)
    have hQPostGen : ∀ (M : ZHCombMan3) (X₁ X₂ C₀ f : Finset (Fin M.n)),
        decide (∃ C' ∈ (fc1SurfComps M X₁).filter
          (fun C' => C' ∉ (fc1SurfComps M X₂).erase C₀), f ⊆ C') = true ↔
        ∃ C' : Finset (Fin M.n),
          (C' ∈ fc1SurfComps M X₁ ∧ ¬ (C' ≠ C₀ ∧ C' ∈ fc1SurfComps M X₂)) ∧ f ⊆ C' := by
      intro M X₁ X₂ C₀ f
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_erase]
    have hQ_post_F : Q_post_p ∘ F = Q_post := by
      funext g
      apply Bool.eq_iff_iff.mpr
      refine (hQPostGen K_plus X₀'_plus X₀_ref_plus C_star_ref_plus (F g)).trans
        (Iff.trans ?_ (hQPostGen K X₀' X₀_ref C_star_ref g).symm)
      constructor
      · rintro ⟨C'_p, ⟨h1, hnot⟩, hSub⟩
        have h1' : (C'_p : Finset (Fin (K.n + 1))) ∈ (fc1SurfComps K X₀').image F :=
          hCompsPost ▸ h1
        rcases Finset.mem_image.mp h1' with ⟨C', hC'_in, hEqC⟩
        have hSub' : g ⊆ C' := by
          have h0 : F g ⊆ (C'_p : Finset (Fin (K.n + 1))) := hSub
          rw [← hEqC] at h0
          exact (Finset.image_subset_image_iff hCast_inj).mp h0
        refine ⟨C', ⟨hC'_in, fun ⟨hne, hC'_ref⟩ => hnot ⟨?_, ?_⟩⟩, hSub'⟩
        · intro hEqStar
          have hv_in : v_last ∈ F C' := by
            rw [hEqC]; exact hEqStar ▸ Finset.mem_insert_self _ _
          exact hv_not_img C' hv_in
        · have h2' : (C'_p : Finset (Fin (K.n + 1))) ∈
              insert C_star_ref_plus (((fc1SurfComps K X₀_ref).erase C_star_ref).image F) := by
            rw [← hEqC]
            exact Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem F (Finset.mem_erase.mpr ⟨hne, hC'_ref⟩))
          exact hCompsRef.symm ▸ h2'
      · rintro ⟨C', ⟨hC'_in, hnot⟩, hSub⟩
        refine ⟨F C', ⟨hCompsPost.symm ▸ Finset.mem_image_of_mem F hC'_in, ?_⟩,
          Finset.image_subset_image hSub⟩
        rintro ⟨hneStar, hRef_p⟩
        have hRef' : F C' ∈
            insert C_star_ref_plus (((fc1SurfComps K X₀_ref).erase C_star_ref).image F) :=
          hCompsRef ▸ hRef_p
        rcases Finset.mem_insert.mp hRef' with hEqStar | hImg
        · exact hneStar hEqStar
        · rcases Finset.mem_image.mp hImg with ⟨C'', hC''_er, hEq''⟩
          exact hnot (Finset.mem_erase.mp (hF_inj hEq'' ▸ hC''_er))
    have hPermPost_p : List.Perm ((fc1SurfTris K_plus X₀'_plus).filter Q_post_p)
        (tris_rem_p ++ (tris_D_neg_p ++ tris_D_pos_p)) := by
      have h1 : @List.Perm (Finset (Fin (K.n + 1)))
          ((fc1SurfTris K_plus X₀'_plus).filter Q_post_p)
          (((fc1SurfTris K X₀').map F).filter Q_post_p) :=
        hPermPost.filter Q_post_p
      dsimp only [K_plus, fc1spgStellarTri] at Q_post_p hQ_post_F h1 ⊢
      rw [List.filter_map, hQ_post_F] at h1
      refine h1.trans ?_
      simpa only [List.map_append] using hPermPostDecomp.map F
    have hDisjALR_p : Disjoint tris_A_left_p.toFinset tris_A_right_p.toFinset := by
      rw [Finset.disjoint_left]
      intro g_p hg_L hg_R
      rw [List.mem_toFinset] at hg_L hg_R
      rcases List.mem_map.mp hg_R with ⟨h, hh_R, rfl⟩
      rcases List.mem_append.mp hg_L with hg_map | hg_new
      · rcases List.mem_map.mp hg_map with ⟨g, hg_er, hFg⟩
        have hgh : g = h := hF_inj hFg
        subst hgh
        exact Finset.disjoint_left.mp hDisjALR
          (List.mem_toFinset.mpr (List.mem_of_mem_erase hg_er))
          (List.mem_toFinset.mpr hh_R)
      · exact hv_not_img h (hNewTriProps _ hg_new).1
    obtain ⟨hLoopNeg_fn, hRetrNeg_fn⟩ := hPatchSpec.2.2.2 K.n a b c
      (surf2Carrier K.n tris_rem) (surf2Carrier K.n tris_D_neg)
      (surf2Carrier (K.n + 1) tris_rem_p) (surf2Carrier (K.n + 1) tris_D_neg_p)
      hab hbc hca (hCar_rem_fn hCard3_rem) (hCar_Dneg_fn hCard3_Dneg)
    obtain ⟨hCont_gn_p, hEnd_gn_p, hMaps_gn_p, hEss_gn_p⟩ :=
      hLoopNeg_fn γ_neg hCont_gneg hEnd_gneg hMaps_gneg hEss_gneg
    have hRetr_neg_p := hRetrNeg_fn hRetr_neg
    obtain ⟨hLoopPos_fn, hRetrPos_fn⟩ := hPatchSpec.2.2.2 K.n a b c
      (surf2Carrier K.n tris_rem) (surf2Carrier K.n tris_D_pos)
      (surf2Carrier (K.n + 1) tris_rem_p) (surf2Carrier (K.n + 1) tris_D_pos_p)
      hab hbc hca (hCar_rem_fn hCard3_rem) (hCar_Dpos_fn hCard3_Dpos)
    obtain ⟨hCont_gp_p, hEnd_gp_p, hMaps_gp_p, hEss_gp_p⟩ :=
      hLoopPos_fn γ_pos hCont_gpos hEnd_gpos hMaps_gpos hEss_gpos
    have hRetr_pos_p := hRetrPos_fn hRetr_pos
    have hDisjD_p : Disjoint (surf2Verts (K.n + 1) tris_D_neg_p)
        (surf2Verts (K.n + 1) tris_D_pos_p) := by
      rw [hV_Dneg, hV_Dpos]; exact (Finset.disjoint_image hCast_inj).mpr hDisjD
    have hRneg_card_p : (Finset.biUnion R_neg_p id).card = R_neg_p.card := by
      dsimp [R_neg_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hCast_inj,
          Finset.card_image_of_injective _ hF_inj, hRneg_card]
    have hRpos_card_p : (Finset.biUnion R_pos_p id).card = R_pos_p.card := by
      dsimp [R_pos_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hCast_inj,
          Finset.card_image_of_injective _ hF_inj, hRpos_card]
    have hDisjRV_p : Disjoint (Finset.biUnion R_neg_p id) (Finset.biUnion R_pos_p id) := by
      dsimp [R_neg_p, R_pos_p]
      rw [hBiUnionImg, hBiUnionImg]
      exact (Finset.disjoint_image hCast_inj).mpr hDisjRV
    have hRimVA_p : surf2Verts (K.n + 1) tris_rem_p ∩
        surf2Verts (K.n + 1) (tris_A_left_p ++ tris_A_right_p) =
        Finset.biUnion (R_neg_p ∪ R_pos_p) id := by
      dsimp [R_neg_p, R_pos_p]
      rw [hV_rem, hV_ALR, hInterVertInsert, hRimVA, ← Finset.image_union, hBiUnionImg]
    have hRimVD_p : surf2Verts (K.n + 1) tris_rem_p ∩
        surf2Verts (K.n + 1) (tris_D_neg_p ++ tris_D_pos_p) =
        Finset.biUnion (R_neg_p ∪ R_pos_p) id := by
      dsimp [R_neg_p, R_pos_p]
      rw [hV_rem, hV_Dboth, ← Finset.image_inter _ _ hCast_inj, hRimVD,
          ← Finset.image_union, hBiUnionImg]
    have hRimEA_p : surf2Edges (K.n + 1) tris_rem_p ∩
        surf2Edges (K.n + 1) (tris_A_left_p ++ tris_A_right_p) =
        R_neg_p ∪ R_pos_p := by
      dsimp [R_neg_p, R_pos_p]
      rw [hE_rem, hE_ALR, hInterEdgeSpokes, hRimEA, Finset.image_union]
    have hRimED_p : surf2Edges (K.n + 1) tris_rem_p ∩
        surf2Edges (K.n + 1) (tris_D_neg_p ++ tris_D_pos_p) =
        R_neg_p ∪ R_pos_p := by
      dsimp [R_neg_p, R_pos_p]
      rw [hE_rem, hE_Dboth, ← Finset.image_inter _ _ hF_inj, hRimED, Finset.image_union]
    have hRneg_sub_p : ∀ e_p ∈ R_neg_p, e_p ∈ surf2Edges (K.n + 1) tris_D_neg_p := by
      intro e_p hep
      rcases Finset.mem_image.mp hep with ⟨e, he, rfl⟩
      rw [hE_Dneg]; exact Finset.mem_image_of_mem F (hRneg_sub e he)
    have hRpos_sub_p : ∀ e_p ∈ R_pos_p, e_p ∈ surf2Edges (K.n + 1) tris_D_pos_p := by
      intro e_p hep
      rcases Finset.mem_image.mp hep with ⟨e, he, rfl⟩
      rw [hE_Dpos]; exact Finset.mem_image_of_mem F (hRpos_sub e he)
    have hDisjIV_p : Disjoint (Finset.biUnion I₁_p id) (Finset.biUnion I₂_p id) := by
      dsimp [I₁_p, I₂_p]
      rw [hBiUnionImg, hBiUnionImg]
      exact (Finset.disjoint_image hCast_inj).mpr hDisjIV
    have hI1_card_p : (Finset.biUnion I₁_p id).card = I₁_p.card + 1 := by
      dsimp [I₁_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hCast_inj,
          Finset.card_image_of_injective _ hF_inj, hI1_card]
    have hI2_card_p : (Finset.biUnion I₂_p id).card = I₂_p.card + 1 := by
      dsimp [I₂_p]
      rw [hBiUnionImg, Finset.card_image_of_injective _ hCast_inj,
          Finset.card_image_of_injective _ hF_inj, hI2_card]
    have hSeamV_p : surf2Verts (K.n + 1) tris_A_left_p ∩
        surf2Verts (K.n + 1) tris_A_right_p =
        Finset.biUnion (I₁_p ∪ I₂_p) id := by
      dsimp [I₁_p, I₂_p]
      rw [hV_AL, hV_AR, hInterVertInsertL, hSeamV, ← Finset.image_union, hBiUnionImg]
    have hSeamE_p : surf2Edges (K.n + 1) tris_A_left_p ∩
        surf2Edges (K.n + 1) tris_A_right_p =
        I₁_p ∪ I₂_p := by
      dsimp [I₁_p, I₂_p]
      rw [hE_AL, hE_AR, hInterEdgeSpokesL, hSeamE, Finset.image_union]
    have hRemNe_p : tris_rem_p ≠ [] := by
      intro hnil
      exact hRemNe (List.map_eq_nil_iff.mp hnil)
    refine ⟨hC_star, hInj_ref_plus, hImg_ref_plus, hC_star_ref_plus,
      tris_rem_p, tris_A_left_p, tris_A_right_p, tris_D_neg_p, tris_D_pos_p,
      R_neg_p, R_pos_p, I₁_p, I₂_p, γ_neg_p, γ_pos_p,
      hD1_plus, hD2_plus, hNoTetRefPlus, hD4_plus, hD5_plus, hD6_plus,
      hD7_plus, hD8_plus, hD9_plus, hD10_plus, hD11_plus, hD12_plus, hD13_plus, ?_⟩
    exact ⟨hRemNe_p,
      hPatchDneg_fn hPatchDneg, hPatchDpos_fn hPatchDpos,
      hPatchAL_fn hPatchAleft, hPatchAR_fn hPatchAright,
      hPermPre_p, hPermPost_p,
      hDisjD_p,
      hRneg_ne.image F, hRpos_ne.image F,
      (Finset.disjoint_image hF_inj).mpr hDisjR,
      hRneg_card_p, hRpos_card_p, hDisjRV_p,
      hRimVA_p, hRimVD_p, hRimEA_p, hRimED_p,
      hRneg_sub_p, hRpos_sub_p,
      hI1_ne.image F, hI2_ne.image F,
      (Finset.disjoint_image hF_inj).mpr hDisjI,
      hDisjIV_p, hI1_card_p, hI2_card_p,
      hSeamV_p, hSeamE_p,
      hDisjALR_p,
      hCont_gn_p, hEnd_gn_p, hMaps_gn_p, hEss_gn_p,
      hCont_gp_p, hEnd_gp_p, hMaps_gp_p, hEss_gp_p,
      hRetr_neg_p, hRetr_pos_p⟩
  
  intro hShellSpec hPatchSpec W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K ι_K f_minus_K X₀' σ_side' W_loop' ι_ref X₀_ref C_star_ref
    _hState₁ hState hFac hDec
  rcases hDec with ⟨hC_star, hInj_ref, hImg_ref, hC_star_ref,
    tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
    R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
    hD1, hD2, hNoTetRef, hD4, hD5, hD6, hD7, hD8, hD9, hD10, hD11, hD12, hD13, hD14⟩
  obtain ⟨f_pre, hf_pre_left, hf_pre_isol⟩ := hD13
  have hf_pre_in_pre : f_pre ∈ (fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref)) :=
    hD14.2.2.2.2.2.1.symm.mem_iff.mp
      (List.mem_append_right _ (List.mem_append_left _ hf_pre_left))
  have hf_pre_tris : f_pre ∈ fc1SurfTris K X₀_ref := (List.mem_filter.mp hf_pre_in_pre).1
  have hf_pre_sub_Cstar : f_pre ⊆ C_star_ref :=
    decide_eq_true_eq.mp (List.mem_filter.mp hf_pre_in_pre).2
  have hf_pre_card3 : f_pre.card = 3 := by
    have h := hf_pre_tris
    simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard] at h
    exact h.1.2
  have hex_abc : ∃ a b c : Fin K.n, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ f_pre = {a, b, c} := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < f_pre.card)
    have hcard2 : (f_pre.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, c, hbc, hEq2⟩ := Finset.card_eq_two.mp hcard2
    have hab : a ≠ b := fun h => by
      have hb_er : b ∈ f_pre.erase a := by rw [hEq2]; simp
      exact (Finset.mem_erase.mp hb_er).1 h.symm
    have hca : c ≠ a := fun h => by
      have hc_er : c ∈ f_pre.erase a := by rw [hEq2]; simp
      exact (Finset.mem_erase.mp hc_er).1 h
    refine ⟨a, b, c, hab, hbc, hca, ?_⟩
    rw [← Finset.insert_erase ha, hEq2]
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := hex_abc
  have hIsol : ∀ t' ∈ K.tets, (zhTetFinset t' ∩ ({a, b, c} : Finset (Fin K.n))).Nonempty →
      Disjoint (zhTetFinset t') X₀' ∧
      (∀ v ∈ zhTetFinset t', ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) := by
    intro t' ht' hne
    obtain ⟨hDisj, hNoBdry⟩ := hf_pre_isol t' ht' hne
    refine ⟨Disjoint.mono_right (fun x hx => ?_) hDisj, hNoBdry⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  obtain ⟨hPermPost, hPermRef, hNoTetRefPlus, hStatePlus, hCardPost, hCardRef,
      hf₀_not_post, hS2, hS4, hTetMeetPost, hPiSigma, hMapsPi, hMapsSig, hSigPi⟩ :=
    hStageA_lem hShellSpec hPatchSpec W₁₁ t₀ K ι_K f_minus_K X₀' X₀_ref σ_side' W_loop'
      a b c hState hab hbc hca hf_pre_tris hNoTetRef hIsol
  have hDecPlus := hStageB_lem hPatchSpec K₁ X₀₁ C_star K X₀' ι_ref X₀_ref C_star_ref
    hC_star hInj_ref hImg_ref hC_star_ref
    tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
    R_neg R_pos I₁ I₂ γ_neg γ_pos
    hD1 hD2 hD4 hD5 hD6 hD7 hD8 hD9 hD10 hD11 hD12
    a b c hab hbc hca hf_pre_left hf_pre_isol hD14
    hf_pre_tris hf_pre_sub_Cstar hf₀_not_post
    hS2 hS4 hTetMeetPost hPiSigma hMapsPi hMapsSig hSigPi
    hPermPost hPermRef hNoTetRefPlus
  have hFacPlus : ∀ w : Fin (fc1spgStellarTri K a b c).n → ℝ,
      (ι_K.comp (fc1spgPiStep a b c)) w = ι₁ ((ι_ref.comp (fc1spgPiStep a b c)) w) :=
    fun w => hFac (fc1spgPiStep a b c w)
  exact ⟨fc1spgStellarTri K a b c,
    ι_K.comp (fc1spgPiStep a b c),
    f_minus_K.image Fin.castSucc,
    X₀'.image Fin.castSucc,
    Fin.snoc σ_side' 1,
    W_loop'.map Fin.castSucc,
    ι_ref.comp (fc1spgPiStep a b c),
    insert (Fin.last K.n) (X₀_ref.image Fin.castSucc),
    insert (Fin.last K.n) (C_star_ref.image Fin.castSucc),
    hStatePlus, hFacPlus, hDecPlus, hCardPost, hCardRef⟩


theorem fc1spg_equalize_surface_cardinalities : FC1SPGStellarShellSpec →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' X₀' : Finset (Fin K'.n))
      (σ_side' : Fin K'.n → ℤ)
      (W_loop' : List (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      IsFC1SliceState W₁₁ t₀ K' ι_K' f_minus_K' X₀' σ_side' W_loop' →
      (∀ w : Fin K'.n → ℝ, ι_K' w = ι₁ (ι_ref w)) →
      FC1SASurgeredDecompPermSpec K₁ X₀₁ C_star K' X₀' ι_ref →
      ∃ (K₁' : ZHCombMan3)
        (ι_K₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K₁' X₀₁' : Finset (Fin K₁'.n))
        (σ_side₁' : Fin K₁'.n → ℤ)
        (W_loop₁' : List (Fin K₁'.n))
        (ι_ref₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref₁' C_star_ref₁' : Finset (Fin K₁'.n)),
        IsFC1SliceState W₁₁ t₀ K₁' ι_K₁' f_minus_K₁' X₀₁' σ_side₁' W_loop₁' ∧
        (∀ w : Fin K₁'.n → ℝ, ι_K₁' w = ι₁ (ι_ref₁' w)) ∧
        FC1SPGDecompWithWitness K₁ X₀₁ C_star K₁' X₀₁' ι_ref₁' X₀_ref₁' C_star_ref₁' ∧
        X₀₁'.card = X₀_ref₁'.card :=
by
  intro hShellSpec W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K' ι_K' f_minus_K' X₀' σ_side' W_loop' ι_ref
    hState₁ hState' hFac' hPermSpec
  have hPatchSpec : FC1SPGEqSurf2PatchSpec := fc1spg_eq_surf2_stellar_and_castsucc_spec
  rcases hPermSpec with ⟨hC_star, hInj_ref, hImg_ref,
    X₀_ref, tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
    R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
    hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9,
    C_star_ref, hC_star_ref, hRest⟩
  have hDec₀ : FC1SPGDecompWithWitness K₁ X₀₁ C_star K' X₀' ι_ref X₀_ref C_star_ref :=
    ⟨hC_star, hInj_ref, hImg_ref, hC_star_ref,
     tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
     R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
     hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9, hRest⟩
  have hIter1 : ∀ k : ℕ,
      ∃ (K₁' : ZHCombMan3)
        (ι_K₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K₁' X₀₁' : Finset (Fin K₁'.n))
        (σ_side₁' : Fin K₁'.n → ℤ)
        (W_loop₁' : List (Fin K₁'.n))
        (ι_ref₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref₁' C_star_ref₁' : Finset (Fin K₁'.n)),
        IsFC1SliceState W₁₁ t₀ K₁' ι_K₁' f_minus_K₁' X₀₁' σ_side₁' W_loop₁' ∧
        (∀ w : Fin K₁'.n → ℝ, ι_K₁' w = ι₁ (ι_ref₁' w)) ∧
        FC1SPGDecompWithWitness K₁ X₀₁ C_star K₁' X₀₁' ι_ref₁' X₀_ref₁' C_star_ref₁' ∧
        X₀₁'.card = X₀'.card + k ∧
        X₀_ref₁'.card = X₀_ref.card := by
    intro k
    induction k with
    | zero =>
      exact ⟨K', ι_K', f_minus_K', X₀', σ_side', W_loop', ι_ref, X₀_ref, C_star_ref,
        hState', hFac', hDec₀, by omega, rfl⟩
    | succ k ih =>
      rcases ih with ⟨K_k, ι_K_k, f_minus_k, X₀'_k, σ_k, W_k, ι_ref_k, X₀_ref_k, C_star_ref_k,
        hSt_k, hFac_k, hDec_k, hCard1_k, hCard2_k⟩
      obtain ⟨K_p, ι_K_p, f_minus_p, X₀'_p, σ_p, W_p, ι_ref_p, X₀_ref_p, C_star_ref_p,
        hSt_p, hFac_p, hDec_p, hCard1_p, hCard2_p⟩ :=
        fc1spg_eq_mode1_post_step hShellSpec hPatchSpec
          W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
          K_k ι_K_k f_minus_k X₀'_k σ_k W_k ι_ref_k X₀_ref_k C_star_ref_k
          hState₁ hSt_k hFac_k hDec_k
      exact ⟨K_p, ι_K_p, f_minus_p, X₀'_p, σ_p, W_p, ι_ref_p, X₀_ref_p, C_star_ref_p,
        hSt_p, hFac_p, hDec_p, by omega, hCard2_p.trans hCard2_k⟩
  have hIter2 : ∀ k : ℕ,
      ∃ (K₁' : ZHCombMan3)
        (ι_K₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K₁' X₀₁' : Finset (Fin K₁'.n))
        (σ_side₁' : Fin K₁'.n → ℤ)
        (W_loop₁' : List (Fin K₁'.n))
        (ι_ref₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref₁' C_star_ref₁' : Finset (Fin K₁'.n)),
        IsFC1SliceState W₁₁ t₀ K₁' ι_K₁' f_minus_K₁' X₀₁' σ_side₁' W_loop₁' ∧
        (∀ w : Fin K₁'.n → ℝ, ι_K₁' w = ι₁ (ι_ref₁' w)) ∧
        FC1SPGDecompWithWitness K₁ X₀₁ C_star K₁' X₀₁' ι_ref₁' X₀_ref₁' C_star_ref₁' ∧
        X₀₁'.card = X₀'.card ∧
        X₀_ref₁'.card = X₀_ref.card + k := by
    intro k
    induction k with
    | zero =>
      exact ⟨K', ι_K', f_minus_K', X₀', σ_side', W_loop', ι_ref, X₀_ref, C_star_ref,
        hState', hFac', hDec₀, rfl, by omega⟩
    | succ k ih =>
      rcases ih with ⟨K_k, ι_K_k, f_minus_k, X₀'_k, σ_k, W_k, ι_ref_k, X₀_ref_k, C_star_ref_k,
        hSt_k, hFac_k, hDec_k, hCard1_k, hCard2_k⟩
      obtain ⟨K_p, ι_K_p, f_minus_p, X₀'_p, σ_p, W_p, ι_ref_p, X₀_ref_p, C_star_ref_p,
        hSt_p, hFac_p, hDec_p, hCard1_p, hCard2_p⟩ :=
        fc1spg_eq_mode2_pre_step hShellSpec hPatchSpec
          W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
          K_k ι_K_k f_minus_k X₀'_k σ_k W_k ι_ref_k X₀_ref_k C_star_ref_k
          hState₁ hSt_k hFac_k hDec_k
      exact ⟨K_p, ι_K_p, f_minus_p, X₀'_p, σ_p, W_p, ι_ref_p, X₀_ref_p, C_star_ref_p,
        hSt_p, hFac_p, hDec_p, hCard1_p.trans hCard1_k, by omega⟩
  rcases le_or_gt X₀'.card X₀_ref.card with hLe | hGt
  · obtain ⟨K₁', ι_K₁', f_minus_K₁', X₀₁', σ_side₁', W_loop₁', ι_ref₁', X₀_ref₁', C_star_ref₁',
      hSt₁', hFac₁', hDec₁', hC1, hC2⟩ := hIter1 (X₀_ref.card - X₀'.card)
    exact ⟨K₁', ι_K₁', f_minus_K₁', X₀₁', σ_side₁', W_loop₁', ι_ref₁', X₀_ref₁', C_star_ref₁',
      hSt₁', hFac₁', hDec₁', by omega⟩
  · obtain ⟨K₁', ι_K₁', f_minus_K₁', X₀₁', σ_side₁', W_loop₁', ι_ref₁', X₀_ref₁', C_star_ref₁',
      hSt₁', hFac₁', hDec₁', hC1, hC2⟩ := hIter2 (X₀'.card - X₀_ref.card)
    exact ⟨K₁', ι_K₁', f_minus_K₁', X₀₁', σ_side₁', W_loop₁', ι_ref₁', X₀_ref₁', C_star_ref₁',
      hSt₁', hFac₁', hDec₁', by omega⟩


theorem fc1spg_nonsurface_vertex_padding : FC1SPGStellarShellSpec →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (K₁' : ZHCombMan3)
      (ι_K₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K₁' X₀₁' : Finset (Fin K₁'.n))
      (σ_side₁' : Fin K₁'.n → ℤ)
      (W_loop₁' : List (Fin K₁'.n))
      (ι_ref₁' : (Fin K₁'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (X₀_ref₁' C_star_ref₁' : Finset (Fin K₁'.n))
      (M : ℕ),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      IsFC1SliceState W₁₁ t₀ K₁' ι_K₁' f_minus_K₁' X₀₁' σ_side₁' W_loop₁' →
      (∀ w : Fin K₁'.n → ℝ, ι_K₁' w = ι₁ (ι_ref₁' w)) →
      FC1SPGDecompWithWitness K₁ X₀₁ C_star K₁' X₀₁' ι_ref₁' X₀_ref₁' C_star_ref₁' →
      ∃ (K₂ : ZHCombMan3)
        (ι_K₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K₂ X₀₂ : Finset (Fin K₂.n))
        (σ_side₂ : Fin K₂.n → ℤ)
        (W_loop₂ : List (Fin K₂.n))
        (ι_ref₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref₂ C_star_ref₂ : Finset (Fin K₂.n)),
        IsFC1SliceState W₁₁ t₀ K₂ ι_K₂ f_minus_K₂ X₀₂ σ_side₂ W_loop₂ ∧
        (∀ w : Fin K₂.n → ℝ, ι_K₂ w = ι₁ (ι_ref₂ w)) ∧
        FC1SPGDecompWithWitness K₁ X₀₁ C_star K₂ X₀₂ ι_ref₂ X₀_ref₂ C_star_ref₂ ∧
        X₀₂.card = X₀₁'.card ∧
        X₀_ref₂.card = X₀_ref₁'.card ∧
        (X₀₂ \ X₀_ref₂).card = (X₀₁' \ X₀_ref₁').card ∧
        (Finset.biUnion ((fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂) id).card =
          (Finset.biUnion ((fc1SurfComps K₁' X₀_ref₁').erase C_star_ref₁') id).card ∧
        M ≤ (Finset.univ \ (X₀₂ ∪ X₀_ref₂)).card :=
by
  have hS1 : ∀ n : ℕ, FC1SPGPCastSuccSurfLaw n := by
    intro n
    have hInjCS : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) :=
      Fin.castSucc_injective n
    let F : Finset (Fin n) → Finset (Fin (n + 1)) := fun s => s.image Fin.castSucc
    have hInjF : Function.Injective F := Finset.image_injective hInjCS
    have hProjEmbed : ∀ z : Fin n → ℝ, fc1spgpProjCS n (fc1spgpEmbedCS n z) = z := by
      intro z; ext i
      simp [fc1spgpProjCS, fc1spgpEmbedCS, Fin.snoc_castSucc]
    have hSingle : ∀ v : Fin n, fc1spgpEmbedCS n (Pi.single v 1) = Pi.single (Fin.castSucc v) 1 := by
      intro v; ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [fc1spgpEmbedCS, Fin.snoc_last]
      · simp only [fc1spgpEmbedCS, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
        by_cases h : i = v
        · subst h; simp
        · rw [Pi.single_eq_of_ne (M := fun _ => ℝ) h,
            Pi.single_eq_of_ne (M := fun _ => ℝ) (hInjCS.ne h)]
    have hSimp : ∀ s : Finset (Fin n),
        fc1spgpEmbedCS n '' zhSimplexCarrier n s = zhSimplexCarrier (n + 1) (F s) ∧
        ∀ w ∈ zhSimplexCarrier (n + 1) (F s), fc1spgpEmbedCS n (fc1spgpProjCS n w) = w := by
      intro s
      have hLastNotMem : Fin.last n ∉ F s := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      have hRetr : ∀ w ∈ zhSimplexCarrier (n + 1) (F s),
          fc1spgpEmbedCS n (fc1spgpProjCS n w) = w := by
        intro w hw
        have hw_last : w (Fin.last n) = 0 := hw.2.2 (Fin.last n) hLastNotMem
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [fc1spgpEmbedCS, Fin.snoc_last, hw_last]
        · simp [fc1spgpEmbedCS, fc1spgpProjCS, Fin.snoc_castSucc]
      refine ⟨?_, hRetr⟩
      ext w
      constructor
      · rintro ⟨z, ⟨hz_nn, hz_sum, hz_supp⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [fc1spgpEmbedCS, Fin.snoc_last]
          · simp only [fc1spgpEmbedCS, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
            exact hz_nn i
        · simp only [fc1spgpEmbedCS, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, hz_sum]
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · intro _; simp [fc1spgpEmbedCS, Fin.snoc_last]
          · intro hj
            simp only [fc1spgpEmbedCS, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
            exact hz_supp i (fun hi => hj (Finset.mem_image_of_mem Fin.castSucc hi))
      · intro hw
        refine ⟨fc1spgpProjCS n w, ⟨?_, ?_, ?_⟩, hRetr w hw⟩
        · intro i; exact hw.1 (Fin.castSucc i)
        · have hsum := hw.2.1
          rw [Fin.sum_univ_castSucc, hw.2.2 (Fin.last n) hLastNotMem, add_zero] at hsum
          exact hsum
        · intro i hi
          refine hw.2.2 (Fin.castSucc i) (fun hm => ?_)
          rcases Finset.mem_image.mp hm with ⟨x, hx, hEq⟩
          exact hi (hInjCS hEq ▸ hx)
    refine ⟨hProjEmbed, hSingle, hSimp, ?_⟩
    intro tris tris' hPerm
    have hMem : ∀ f', f' ∈ tris' ↔ ∃ f ∈ tris, F f = f' := by
      intro f'; rw [hPerm.mem_iff, List.mem_map]
    have hVerts : surf2Verts (n + 1) tris' = F (surf2Verts n tris) := by
      ext j
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_image]
      constructor
      · rintro ⟨f', hf', hj⟩
        rcases (hMem f').mp hf' with ⟨f, hf, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨f, hf, hi⟩, rfl⟩
      · rintro ⟨i, ⟨f, hf, hi⟩, rfl⟩
        exact ⟨F f, (hMem (F f)).mpr ⟨f, hf, rfl⟩, Finset.mem_image_of_mem _ hi⟩
    have hEdges : surf2Edges (n + 1) tris' = (surf2Edges n tris).image F := by
      ext e'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hcard, f', hf', hsub⟩
        rcases (hMem f').mp hf' with ⟨f, hf, rfl⟩
        rcases Finset.subset_image_iff.mp hsub with ⟨e, he_sub, rfl⟩
        rw [Finset.card_image_of_injective e hInjCS] at hcard
        exact ⟨e, ⟨hcard, f, hf, he_sub⟩, rfl⟩
      · rintro ⟨e, ⟨he_card, f, hf, he_sub⟩, rfl⟩
        refine ⟨(Finset.card_image_of_injective e hInjCS).trans he_card, F f,
          (hMem (F f)).mpr ⟨f, hf, rfl⟩, Finset.image_subset_image he_sub⟩
    have hCarr : surf2Carrier (n + 1) tris' = fc1spgpEmbedCS n '' surf2Carrier n tris := by
      ext w
      simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨f', hf', hw⟩
        rcases (hMem f').mp hf' with ⟨f, hf, rfl⟩
        have hw' : w ∈ fc1spgpEmbedCS n '' zhSimplexCarrier n f := by
          rw [(hSimp f).1]; exact hw
        rcases hw' with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨f, hf, hz⟩, rfl⟩
      · rintro ⟨z, ⟨f, hf, hz⟩, rfl⟩
        have hw' : fc1spgpEmbedCS n z ∈ zhSimplexCarrier (n + 1) (F f) := by
          rw [← (hSimp f).1]; exact ⟨z, hz, rfl⟩
        exact ⟨F f, (hMem (F f)).mpr ⟨f, hf, rfl⟩, hw'⟩
    have hCarrRetr : ∀ w ∈ surf2Carrier (n + 1) tris',
        fc1spgpEmbedCS n (fc1spgpProjCS n w) = w := by
      rintro w ⟨f', hf', hw⟩
      rcases (hMem f').mp hf' with ⟨f, _, rfl⟩
      exact (hSimp f).2 w hw
    have hFiltLen : ∀ (L : List (Finset (Fin n))) (L' : List (Finset (Fin (n + 1)))),
        List.Perm L' (L.map F) → ∀ s : Finset (Fin n),
        (L'.filter (fun c' => decide (F s ⊆ c'))).length =
          (L.filter (fun c => decide (s ⊆ c))).length := by
      intro L L' hP s
      rw [(hP.filter _).length_eq, List.filter_map, List.length_map]
      refine congrArg (fun g => (L.filter g).length) (funext fun c => ?_)
      simp [Function.comp, F, Finset.image_subset_image_iff hInjCS]
    have hGraphConn : ∀ (V : Finset (Fin n)) (L : List (Finset (Fin n)))
        (L' : List (Finset (Fin (n + 1)))),
        List.Perm L' (L.map F) → IsSimpleGraphConn V L →
        IsSimpleGraphConn (F V) L' := by
      intro V L L' hP ⟨hVne, hConn⟩
      refine ⟨hVne.image _, fun u' hu' v' hv' => ?_⟩
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      have hRel := hConn u hu v hv
      clear hu' hv' hu hv hConn
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hstep ih =>
        rcases hstep with ⟨c, hc, ha, hb⟩
        have hc' : F c ∈ L' := hP.mem_iff.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
        exact Relation.ReflTransGen.tail ih
          ⟨F c, hc', Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
    refine ⟨hVerts, hEdges, hCarr, hCarrRetr, ?_, ?_⟩
    · rintro ⟨hNe, hNodup, hCard3, hEdge2, hLk⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro hNil
        have hPermNil : List.Perm [] (tris.map F) := hNil ▸ hPerm
        exact hNe (List.map_eq_nil_iff.mp hPermNil.nil_eq.symm)
      · exact hPerm.nodup_iff.mpr (hNodup.map hInjF)
      · intro f' hf'
        rcases (hMem f').mp hf' with ⟨f, hf, rfl⟩
        exact (Finset.card_image_of_injective f hInjCS).trans (hCard3 f hf)
      · intro e' he'
        rw [hEdges] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hFiltLen tris tris' hPerm e]
        exact hEdge2 e he
      · intro v' hv'
        rw [hVerts] at hv'
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        obtain ⟨hLkConn, hLkDeg⟩ := hLk v hv
        let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        let lkEdges' := (tris'.filter (fun f' => decide (Fin.castSucc v ∈ f'))).map
          (fun f' => f' \ {Fin.castSucc v})
        let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
        have hPermFilt : List.Perm (tris'.filter (fun f' => decide (Fin.castSucc v ∈ f')))
            ((tris.filter (fun f => decide (v ∈ f))).map F) := by
          refine (hPerm.filter _).trans ?_
          rw [List.filter_map]
          have hEqPred : ((fun f' : Finset (Fin (n + 1)) => decide (Fin.castSucc v ∈ f')) ∘ F) =
              (fun f : Finset (Fin n) => decide (v ∈ f)) := by
            funext f
            simp [Function.comp, F, hInjCS.eq_iff]
          rw [hEqPred]
        have hPermLk : List.Perm lkEdges' (lkEdges.map F) := by
          refine (hPermFilt.map (fun f' => f' \ {Fin.castSucc v})).trans ?_
          rw [List.map_map]
          have hEqMap : ((fun f' : Finset (Fin (n + 1)) => f' \ {Fin.castSucc v}) ∘ F) =
              (F ∘ fun f : Finset (Fin n) => f \ {v}) := by
            funext f
            simp only [Function.comp, F]
            have hSing : ({Fin.castSucc v} : Finset (Fin (n + 1))) =
                ({v} : Finset (Fin n)).image Fin.castSucc :=
              (Finset.image_singleton Fin.castSucc v).symm
            rw [hSing, ← Finset.image_sdiff f {v} hInjCS]
          rw [hEqMap, ← List.map_map]
        have hLkVertsEq : lkVerts' = F lkVerts := by
          ext u'
          simp only [lkVerts', lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_image]
          constructor
          · rintro ⟨s', hs', hu'⟩
            have hs'' : s' ∈ lkEdges.map F := hPermLk.mem_iff.mp hs'
            rcases List.mem_map.mp hs'' with ⟨s, hs, rfl⟩
            rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
            exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
          · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
            exact ⟨F s, hPermLk.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩),
              Finset.mem_image_of_mem _ hu⟩
        change IsSimpleGraphConn lkVerts' lkEdges' ∧
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2
        rw [hLkVertsEq]
        refine ⟨hGraphConn lkVerts lkEdges lkEdges' hPermLk hLkConn, ?_⟩
        intro u' hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        have hMemSub1 : (fun s' : Finset (Fin (n + 1)) => decide (Fin.castSucc u ∈ s')) =
            (fun s' => decide (F {u} ⊆ s')) := by
          funext s'
          simp [F]
        have hMemSub0 : (fun s : Finset (Fin n) => decide ({u} ⊆ s)) =
            (fun s => decide (u ∈ s)) := by
          funext s
          simp
        rw [hMemSub1, hFiltLen lkEdges lkEdges' hPermLk {u}, hMemSub0]
        exact hLkDeg u hu
    · rintro ⟨hNe, hNodup, hCard3, hEdge12, hBdryNe, hConn, hDualConn, φ, ψ,
        hφ_cont, hψ_cont, hφ_maps, hψ_maps, hψφ, hφψ⟩
      have hBdryEq : surf2BdryEdges (n + 1) tris' = (surf2BdryEdges n tris).image F := by
        ext e'
        simp only [surf2BdryEdges, Finset.mem_filter, hEdges, Finset.mem_image]
        constructor
        · rintro ⟨⟨e, he, rfl⟩, hlen⟩
          rw [hFiltLen tris tris' hPerm e] at hlen
          exact ⟨e, ⟨he, hlen⟩, rfl⟩
        · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
          refine ⟨⟨e, he, rfl⟩, ?_⟩
          rw [hFiltLen tris tris' hPerm e]
          exact hlen
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hNil
        have hPermNil : List.Perm [] (tris.map F) := hNil ▸ hPerm
        exact hNe (List.map_eq_nil_iff.mp hPermNil.nil_eq.symm)
      · exact hPerm.nodup_iff.mpr (hNodup.map hInjF)
      · intro f' hf'
        rcases (hMem f').mp hf' with ⟨f, hf, rfl⟩
        exact (Finset.card_image_of_injective f hInjCS).trans (hCard3 f hf)
      · intro e' he'
        rw [hEdges] at he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hFiltLen tris tris' hPerm e]
        exact hEdge12 e he
      · rw [hBdryEq]; exact hBdryNe.image F
      · rw [hVerts]; exact hGraphConn (surf2Verts n tris) tris tris' hPerm hConn
      · intro f₁' hf₁' f₂' hf₂'
        rcases (hMem f₁').mp hf₁' with ⟨f₁, hf₁, rfl⟩
        rcases (hMem f₂').mp hf₂' with ⟨f₂, hf₂, rfl⟩
        have hRel := hDualConn f₁ hf₁ f₂ hf₂
        clear hf₁' hf₂' hf₁ hf₂ hDualConn
        induction hRel with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hstep ih =>
          rcases hstep with ⟨ha, hb, hcard⟩
          refine Relation.ReflTransGen.tail ih ⟨(hMem _).mpr ⟨_, ha, rfl⟩,
            (hMem _).mpr ⟨_, hb, rfl⟩, ?_⟩
          change (a.image Fin.castSucc ∩ b.image Fin.castSucc).card = 2
          rw [← Finset.image_inter a b hInjCS, Finset.card_image_of_injective _ hInjCS]
          exact hcard
      · let φ' : (Fin (n + 1) → ℝ) → ℝ × ℝ := fun w => φ (fc1spgpProjCS n w)
        let ψ' : ℝ × ℝ → (Fin (n + 1) → ℝ) := fun p => fc1spgpEmbedCS n (ψ p)
        have hContProj : Continuous (fc1spgpProjCS n) :=
          LinearMap.continuous_of_finiteDimensional (fc1spgpProjCS n)
        have hContEmbed : Continuous (fc1spgpEmbedCS n) :=
          LinearMap.continuous_of_finiteDimensional (fc1spgpEmbedCS n)
        have hMapsProj : Set.MapsTo (fc1spgpProjCS n)
            (surf2Carrier (n + 1) tris') (surf2Carrier n tris) := by
          intro w hw
          rw [hCarr] at hw
          rcases hw with ⟨z, hz, rfl⟩
          rw [hProjEmbed z]
          exact hz
        have hMapsEmbed : Set.MapsTo (fc1spgpEmbedCS n)
            (surf2Carrier n tris) (surf2Carrier (n + 1) tris') := by
          intro z hz
          rw [hCarr]
          exact ⟨z, hz, rfl⟩
        refine ⟨φ', ψ',
          hφ_cont.comp hContProj.continuousOn hMapsProj,
          hContEmbed.comp_continuousOn hψ_cont,
          hφ_maps.comp hMapsProj,
          hMapsEmbed.comp hψ_maps,
          ?_, ?_⟩
        · intro w hw
          dsimp only [φ', ψ']
          rw [hψφ (fc1spgpProjCS n w) (hMapsProj hw), hCarrRetr w hw]
        · intro p hp
          dsimp only [φ', ψ']
          rw [hProjEmbed (ψ p), hφψ p hp]
  have hS2 : FC1SPGStellarShellSpec →
      ∀ (W₁₁ : ZHCombMan3)
        (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K X₀' : Finset (Fin K.n))
        (σ_side' : Fin K.n → ℤ)
        (a₀ b₀ u_neg : Fin K.n)
        (X₀_ref C_star_ref : Finset (Fin K.n)),
        IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
        (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀').Nonempty →
          ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
        FC1SPGPPadAnchor K X₀' σ_side' a₀ b₀ u_neg →
        u_neg ∉ X₀_ref →
        (∀ t' ∈ K.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) →
        let K_plus := fc1spgStellarTri K a₀ b₀ u_neg
        let π_step := fc1spgPiStep a₀ b₀ u_neg
        IsFC1iManifoldShell W₁₁ t₀ K_plus (ι_K.comp π_step) (f_minus_K.image Fin.castSucc) ∧
        (Set.InjOn π_step K_plus.carrier ∧ π_step '' K_plus.carrier = K.carrier) ∧
        (∀ z : Fin K.n → ℝ, π_step (fc1spgpEmbedCS K.n z) = z) ∧
        (∀ s : Finset (Fin K.n), u_neg ∉ s →
          ((∃ t_plus ∈ K_plus.tets, s.image Fin.castSucc ⊆ zhTetFinset t_plus) ↔
           (∃ t ∈ K.tets, s ⊆ zhTetFinset t))) ∧
        (∀ t_plus ∈ K_plus.tets, ¬ (zhTetFinset t_plus ⊆ X₀_ref.image Fin.castSucc)) ∧
        List.Perm (fc1SurfTris K_plus (X₀'.image Fin.castSucc))
          ((fc1SurfTris K X₀').map (fun f => f.image Fin.castSucc)) ∧
        List.Perm (fc1SurfTris K_plus (X₀_ref.image Fin.castSucc))
          ((fc1SurfTris K X₀_ref).map (fun f => f.image Fin.castSucc)) ∧
        fc1SurfComps K_plus (X₀'.image Fin.castSucc) =
          (fc1SurfComps K X₀').image (fun C => C.image Fin.castSucc) ∧
        fc1SurfComps K_plus (X₀_ref.image Fin.castSucc) =
          (fc1SurfComps K X₀_ref).image (fun C => C.image Fin.castSucc) ∧
        (X₀'.image Fin.castSucc).card = X₀'.card ∧
        (X₀_ref.image Fin.castSucc).card = X₀_ref.card ∧
        ((X₀'.image Fin.castSucc) \ (X₀_ref.image Fin.castSucc)).card = (X₀' \ X₀_ref).card ∧
        (Finset.biUnion ((fc1SurfComps K_plus (X₀_ref.image Fin.castSucc)).erase
          (C_star_ref.image Fin.castSucc)) id).card =
          (Finset.biUnion ((fc1SurfComps K X₀_ref).erase C_star_ref) id).card ∧
        (Finset.univ \ ((X₀'.image Fin.castSucc) ∪ (X₀_ref.image Fin.castSucc))).card =
          (Finset.univ \ (X₀' ∪ X₀_ref)).card + 1 := by
    clear hS1
    intro hShellSpec W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' a₀ b₀ u_neg X₀_ref C_star_ref
      hShell hBdryDisj hAnc hu_ref hNoTetRef
    dsimp only
    rcases hAnc with ⟨ha₀b₀, ha₀X, hb₀X, hu_notX, _, t_base, ht_base, hSubBase⟩
    have hb₀u : b₀ ≠ u_neg := fun h => hu_notX (h ▸ hb₀X)
    have hua₀ : u_neg ≠ a₀ := fun h => hu_notX (h ▸ ha₀X)
    have hPadNoBdry : ∀ t ∈ K.tets, ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
      intro t ht hSub
      exact hBdryDisj t ht ⟨a₀, Finset.mem_inter.mpr ⟨hSub (by simp), ha₀X⟩⟩
    obtain ⟨_, hTetChar, hShellPlus, _, _, _, _, hPiSingle, _, hPiSigma,
        hMapsPi, hMapsSigma, hSigmaPi, hParentTet, _, _, _⟩ :=
      hShellSpec W₁₁ t₀ K ι_K f_minus_K a₀ b₀ u_neg hShell ha₀b₀ hb₀u hua₀
        ⟨t_base, ht_base, hSubBase⟩ hPadNoBdry
    dsimp only [fc1spgStellarTri] at hTetChar hShellPlus hMapsPi hMapsSigma hSigmaPi hParentTet ⊢
    let K_plus : ZHCombMan3 :=
      { n := K.n + 1
        tets := K.tets.flatMap (fun t =>
          if ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t then
            [zhRefMapTet4 (fc1spgSubstVert a₀) t,
             zhRefMapTet4 (fc1spgSubstVert b₀) t,
             zhRefMapTet4 (fc1spgSubstVert u_neg) t]
          else
            [zhRefMapTet4 Fin.castSucc t]) }
    let π_step := fc1spgPiStep a₀ b₀ u_neg
    let v_last : Fin (K.n + 1) := Fin.last K.n
    have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    let F : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
    have hInjF : Function.Injective F := Finset.image_injective hInjCS
    have hCardF : ∀ s : Finset (Fin K.n), (F s).card = s.card :=
      fun s => Finset.card_image_of_injective s hInjCS
    have hSingleCarrier : ∀ {m : ℕ} (u : Fin m) (s : Finset (Fin m)),
        Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m s ↔ u ∈ s := by
      intro m u s
      constructor
      · intro hMem
        by_contra hnu
        have h0 := hMem.2.2 u hnu
        simp at h0
      · intro hu
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases h : i = u
          · subst h; simp
          · rw [Pi.single_eq_of_ne (M := fun _ => ℝ) h]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hbu; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hbu 1
          · intro hu_univ; exact absurd (Finset.mem_univ u) hu_univ
        · intro i hi
          exact Pi.single_eq_of_ne (M := fun _ => ℝ) (fun h => by subst h; exact hi hu) 1
    have hInjPi : Set.InjOn π_step K_plus.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      calc w₁ = fc1spgSigmaStep a₀ b₀ u_neg (π_step w₁) := (hSigmaPi w₁ hw₁).symm
        _ = fc1spgSigmaStep a₀ b₀ u_neg (π_step w₂) := by rw [hEq]
        _ = w₂ := hSigmaPi w₂ hw₂
    have hImgPi : π_step '' K_plus.carrier = K.carrier := by
      refine Set.Subset.antisymm hMapsPi.image_subset ?_
      intro z hz
      exact ⟨fc1spgSigmaStep a₀ b₀ u_neg z, hMapsSigma hz, hPiSigma z⟩
    have hPiEmbed : ∀ z : Fin K.n → ℝ, π_step (fc1spgpEmbedCS K.n z) = z := by
      intro z; ext i
      simp only [π_step, fc1spgPiStep, fc1spgpEmbedCS, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hvi; rw [Pi.single_eq_of_ne (M := fun _ => ℝ) hvi.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hSimpEq : ∀ s : Finset (Fin K.n), u_neg ∉ s →
        ((∃ t_plus ∈ K_plus.tets, F s ⊆ zhTetFinset t_plus) ↔
         (∃ t ∈ K.tets, s ⊆ zhTetFinset t)) := by
      intro s hu_s
      constructor
      · rintro ⟨t_plus, ht_plus, hSub⟩
        obtain ⟨t, ht, _, hCarrSub⟩ := hParentTet t_plus ht_plus
        refine ⟨t, ht, fun v hv => ?_⟩
        have hv_plus : Fin.castSucc v ∈ zhTetFinset t_plus :=
          hSub (Finset.mem_image_of_mem _ hv)
        have hMemPlus : Pi.single (Fin.castSucc v) (1 : ℝ) ∈
            zhSimplexCarrier K_plus.n (zhTetFinset t_plus) :=
          (hSingleCarrier (Fin.castSucc v) _).mpr hv_plus
        have hMemParent : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
          rw [← hPiSingle v]
          exact hCarrSub ⟨_, hMemPlus, rfl⟩
        exact (hSingleCarrier v _).mp hMemParent
      · rintro ⟨t, ht, hSub⟩
        by_cases hPad : ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t
        · obtain ⟨t_plus, ht_plus, hEq⟩ :=
            (hTetChar (insert v_last ((zhTetFinset t \ {u_neg}).image Fin.castSucc))).mpr
              (Or.inr ⟨t, ht, hPad, Or.inr (Or.inr rfl)⟩)
          refine ⟨t_plus, ht_plus, ?_⟩
          have hEq' : zhTetFinset t_plus = insert v_last (F (zhTetFinset t \ {u_neg})) := hEq
          rw [hEq']
          refine Finset.Subset.trans ?_ (Finset.subset_insert _ _)
          refine Finset.image_subset_image (fun x hx => Finset.mem_sdiff.mpr ⟨hSub hx, ?_⟩)
          simp [show x ≠ u_neg from fun h => hu_s (h ▸ hx)]
        · obtain ⟨t_plus, ht_plus, hEq⟩ :=
            (hTetChar ((zhTetFinset t).image Fin.castSucc)).mpr
              (Or.inl ⟨t, ht, hPad, rfl⟩)
          have hEq' : zhTetFinset t_plus = F (zhTetFinset t) := hEq
          exact ⟨t_plus, ht_plus, hEq' ▸ Finset.image_subset_image hSub⟩
    have hNoTetRefPlus : ∀ t_plus ∈ K_plus.tets, ¬ (zhTetFinset t_plus ⊆ F X₀_ref) := by
      intro t_plus ht_plus hSub
      obtain ⟨t, ht, hCases, _⟩ := hParentTet t_plus ht_plus
      rcases hCases with ⟨_, hv_last⟩ | ⟨_, hEq⟩
      · have hm := hSub hv_last
        rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      · have hEq' : zhTetFinset t_plus = F (zhTetFinset t) := hEq
        rw [hEq'] at hSub
        exact hNoTetRef t ht ((Finset.image_subset_image_iff hInjCS).mp hSub)
    have hSurfGen : ∀ (S : Finset (Fin K.n)), u_neg ∉ S →
        List.Perm (fc1SurfTris K_plus (F S)) ((fc1SurfTris K S).map F) ∧
        fc1SurfComps K_plus (F S) = (fc1SurfComps K S).image F := by
      intro S huS
      have hNodupPlus : (fc1SurfTris K_plus (F S)).Nodup :=
        (Finset.nodup_toList _).filter _
      have hNodupMap : ((fc1SurfTris K S).map F).Nodup :=
        ((Finset.nodup_toList _).filter _).map hInjF
      have hPermS : List.Perm (fc1SurfTris K_plus (F S)) ((fc1SurfTris K S).map F) := by
        rw [List.perm_ext_iff_of_nodup hNodupPlus hNodupMap]
        intro f'
        simp only [fc1SurfTris, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard,
          decide_eq_true_eq, List.mem_map]
        constructor
        · rintro ⟨⟨hf'_sub, hf'_card⟩, hex⟩
          rcases Finset.subset_image_iff.mp hf'_sub with ⟨f, hf_sub, rfl⟩
          rw [Finset.card_image_of_injective f hInjCS] at hf'_card
          have hu_f : u_neg ∉ f := fun h => huS (hf_sub h)
          exact ⟨f, ⟨⟨hf_sub, hf'_card⟩, (hSimpEq f hu_f).mp hex⟩, rfl⟩
        · rintro ⟨f, ⟨⟨hf_sub, hf_card⟩, hex⟩, rfl⟩
          have hu_f : u_neg ∉ f := fun h => huS (hf_sub h)
          exact ⟨⟨Finset.image_subset_image hf_sub,
            (Finset.card_image_of_injective f hInjCS).trans hf_card⟩,
            (hSimpEq f hu_f).mpr hex⟩
      have hMemTrisPlus : ∀ f', f' ∈ fc1SurfTris K_plus (F S) ↔ ∃ f ∈ fc1SurfTris K S, F f = f' := by
        intro f'; rw [hPermS.mem_iff, List.mem_map]
      have hCompEq : ∀ v ∈ S,
          fc1CompVerts K_plus (F S) (Fin.castSucc v) = F (fc1CompVerts K S v) := by
        intro v hv
        have hFwd : ∀ u : Fin K.n,
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K S)) v u →
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_plus (F S)))
              (Fin.castSucc v) (Fin.castSucc u) := by
          intro u hRel
          induction hRel with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b _ hstep ih =>
            rcases hstep with ⟨f, hf, ha, hb⟩
            exact Relation.ReflTransGen.tail ih
              ⟨F f, (hMemTrisPlus (F f)).mpr ⟨f, hf, rfl⟩,
                Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
        have hBwd : ∀ x' : Fin K_plus.n,
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K_plus (F S))) (Fin.castSucc v) x' →
            ∃ u ∈ S, x' = Fin.castSucc u ∧
              Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K S)) v u := by
          intro x' hRel
          induction hRel with
          | refl => exact ⟨v, hv, rfl, Relation.ReflTransGen.refl⟩
          | @tail y' z' _ hstep ih =>
            rcases ih with ⟨b, hbS, hy', hRel_vb⟩
            subst hy'
            rcases hstep with ⟨f', hf', hbf', hzf'⟩
            rcases (hMemTrisPlus f').mp hf' with ⟨f, hf, rfl⟩
            have hf_sub : f ⊆ S := by
              have hm := (List.mem_filter.mp hf).1
              exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hm)).1
            rcases Finset.mem_image.mp hbf' with ⟨b₀, hb₀, hbEq⟩
            have hbf : b ∈ f := hInjCS hbEq ▸ hb₀
            rcases Finset.mem_image.mp hzf' with ⟨c, hcf, rfl⟩
            exact ⟨c, hf_sub hcf, rfl, Relation.ReflTransGen.tail hRel_vb ⟨f, hf, hbf, hcf⟩⟩
        ext x'
        change x' ∈ @Finset.filter _ _ (Classical.decPred _) (S.image Fin.castSucc) ↔
          x' ∈ (@Finset.filter _ _ (Classical.decPred _) S).image Fin.castSucc
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨_, hRel⟩
          rcases hBwd x' hRel with ⟨u, huS_mem, rfl, hRel_vu⟩
          exact ⟨u, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨huS_mem, hRel_vu⟩, rfl⟩
        · rintro ⟨u, hu_filt, rfl⟩
          rcases (@Finset.mem_filter _ _ (Classical.decPred _)).mp hu_filt with ⟨huS_mem, hRel_vu⟩
          exact ⟨⟨u, huS_mem, rfl⟩, hFwd u hRel_vu⟩
      have hCompsEq : fc1SurfComps K_plus (F S) = (fc1SurfComps K S).image F := by
        ext C'
        unfold fc1SurfComps
        rw [Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨v', hv', rfl⟩
          rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
          exact ⟨fc1CompVerts K S v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, (hCompEq v hv).symm⟩
        · rintro ⟨C, hC, rfl⟩
          rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
          exact ⟨Fin.castSucc v, Finset.mem_image_of_mem _ hv, hCompEq v hv⟩
      exact ⟨hPermS, hCompsEq⟩
    obtain ⟨hPermX0', hCompsX0'⟩ := hSurfGen X₀' hu_notX
    obtain ⟨hPermRef, hCompsRef⟩ := hSurfGen X₀_ref hu_ref
    have hBystCard :
        (Finset.biUnion ((fc1SurfComps K_plus (F X₀_ref)).erase (F C_star_ref)) id).card =
          (Finset.biUnion ((fc1SurfComps K X₀_ref).erase C_star_ref) id).card := by
      rw [hCompsRef, ← Finset.image_erase hInjF]
      have hBiUnion : Finset.biUnion (((fc1SurfComps K X₀_ref).erase C_star_ref).image F) id =
          F (Finset.biUnion ((fc1SurfComps K X₀_ref).erase C_star_ref) id) := by
        ext x'
        simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, F]
        constructor
        · rintro ⟨_, ⟨C, hC, rfl⟩, hxa⟩
          rcases Finset.mem_image.mp hxa with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨C, hC, hx⟩, rfl⟩
        · rintro ⟨x, ⟨C, hC, hx⟩, rfl⟩
          exact ⟨C.image Fin.castSucc, ⟨C, hC, rfl⟩, Finset.mem_image_of_mem _ hx⟩
      rw [hBiUnion, hCardF]
    have hFreeCard :
        (Finset.univ \ (F X₀' ∪ F X₀_ref)).card = (Finset.univ \ (X₀' ∪ X₀_ref)).card + 1 := by
      let U := X₀' ∪ X₀_ref
      have hUnion : F X₀' ∪ F X₀_ref = F U := (Finset.image_union X₀' X₀_ref).symm
      have hSetEq : (Finset.univ : Finset (Fin (K.n + 1))) \ F U =
          insert v_last (F (Finset.univ \ U)) := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, F, Finset.mem_image,
            Finset.mem_insert, v_last, true_or, iff_true]
          rintro ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, F, Finset.mem_image,
            Finset.mem_insert, v_last, Fin.castSucc_ne_last, false_or, hInjCS.eq_iff, exists_eq_right]
      have hLastNotIn : v_last ∉ F (Finset.univ \ U) := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      change (Finset.univ \ (F X₀' ∪ F X₀_ref)).card = (Finset.univ \ U).card + 1
      rw [hUnion, hSetEq, Finset.card_insert_of_notMem hLastNotIn, hCardF]
    refine ⟨hShellPlus, ⟨hInjPi, hImgPi⟩, hPiEmbed, hSimpEq, hNoTetRefPlus,
      hPermX0', hPermRef, hCompsX0', hCompsRef,
      hCardF X₀', hCardF X₀_ref, ?_, hBystCard, hFreeCard⟩
    change (F X₀' \ F X₀_ref).card = (X₀' \ X₀_ref).card
    rw [← Finset.image_sdiff X₀' X₀_ref hInjCS]
    exact hCardF (X₀' \ X₀_ref)
  have hS3 : FC1SPGStellarShellSpec →
      ∀ (W₁₁ : ZHCombMan3)
        (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K X₀' : Finset (Fin K.n))
        (σ_side' : Fin K.n → ℤ)
        (W_loop' : List (Fin K.n))
        (a₀ b₀ u_neg : Fin K.n),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' W_loop' →
        FC1SPGPPadAnchor K X₀' σ_side' a₀ b₀ u_neg →
        let K_plus := fc1spgStellarTri K a₀ b₀ u_neg
        let π_step := fc1spgPiStep a₀ b₀ u_neg
        IsFC1iManifoldShell W₁₁ t₀ K_plus (ι_K.comp π_step) (f_minus_K.image Fin.castSucc) →
        IsClosedCombSurf2 K_plus.n (fc1SurfTris K_plus (X₀'.image Fin.castSucc)) →
        surf2Verts K_plus.n (fc1SurfTris K_plus (X₀'.image Fin.castSucc)) = X₀'.image Fin.castSucc →
        (∀ s : Finset (Fin K.n), u_neg ∉ s →
          ((∃ t_plus ∈ K_plus.tets, s.image Fin.castSucc ⊆ zhTetFinset t_plus) ↔
           (∃ t ∈ K.tets, s ⊆ zhTetFinset t))) →
        List.Perm (fc1SurfTris K_plus (X₀'.image Fin.castSucc))
          ((fc1SurfTris K X₀').map (fun f => f.image Fin.castSucc)) →
        IsFC1SliceState W₁₁ t₀ K_plus (ι_K.comp π_step) (f_minus_K.image Fin.castSucc)
          (X₀'.image Fin.castSucc) (Fin.snoc σ_side' (-1)) (W_loop'.map Fin.castSucc) ∧
        FC1SPGPPadAnchor K_plus (X₀'.image Fin.castSucc) (Fin.snoc σ_side' (-1))
          (Fin.castSucc a₀) (Fin.castSucc b₀) (Fin.last K.n) := by
    clear hS1 hS2
    intro hShellSpec W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' W_loop' a₀ b₀ u_neg
      hSt hAnc
    dsimp only [fc1spgStellarTri]
    let K_plus : ZHCombMan3 :=
      { n := K.n + 1
        tets := K.tets.flatMap (fun t =>
          if ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t then
            [zhRefMapTet4 (fc1spgSubstVert a₀) t,
             zhRefMapTet4 (fc1spgSubstVert b₀) t,
             zhRefMapTet4 (fc1spgSubstVert u_neg) t]
          else
            [zhRefMapTet4 Fin.castSucc t]) }
    intro hShellPlus hClosedPlus hVertsPlus hSimpEq hPermX0'
    rcases hSt with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
      _, _, hNoTetX0, hEdgeComp, hIsoBdry, hSigZero, hSigPM, hSigNoMix,
      hTwoSide, hLenW, hEdgesW, hCrossW⟩
    rcases hAnc with ⟨ha₀b₀, ha₀X, hb₀X, hu_notX, hSigU, t_base, ht_base, hSubBase⟩
    have hShell : IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K :=
      ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
    have hb₀u : b₀ ≠ u_neg := fun h => hu_notX (h ▸ hb₀X)
    have hua₀ : u_neg ≠ a₀ := fun h => hu_notX (h ▸ ha₀X)
    have hPadNoBdry : ∀ t ∈ K.tets, ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
      intro t ht hSub
      exact (hIsoBdry t ht ⟨a₀, Finset.mem_inter.mpr ⟨hSub (by simp), ha₀X⟩⟩).2
    obtain ⟨_, hTetChar, _, hBdryChar, hSkel1, _, _, hPiSingle, _, _,
        _, _, _, hParentTet, _, _, _⟩ :=
      hShellSpec W₁₁ t₀ K ι_K f_minus_K a₀ b₀ u_neg hShell ha₀b₀ hb₀u hua₀
        ⟨t_base, ht_base, hSubBase⟩ hPadNoBdry
    dsimp only [fc1spgStellarTri] at hTetChar hBdryChar hSkel1 hParentTet
    let π_step := fc1spgPiStep a₀ b₀ u_neg
    let v_last : Fin (K.n + 1) := Fin.last K.n
    let σ_plus : Fin (K.n + 1) → ℤ := Fin.snoc σ_side' (-1)
    have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    let F : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
    have hSingleCarrier : ∀ {m : ℕ} (u : Fin m) (s : Finset (Fin m)),
        Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m s ↔ u ∈ s := by
      intro m u s
      constructor
      · intro hMem
        by_contra hnu
        have h0 := hMem.2.2 u hnu
        simp at h0
      · intro hu
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases h : i = u
          · subst h; simp
          · rw [Pi.single_eq_of_ne (M := fun _ => ℝ) h]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hbu; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hbu 1
          · intro hu_univ; exact absurd (Finset.mem_univ u) hu_univ
        · intro i hi
          exact Pi.single_eq_of_ne (M := fun _ => ℝ) (fun h => by subst h; exact hi hu) 1
    rcases hShellPlus with ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩
    have hNoTetX0Plus : ∀ t_plus ∈ K_plus.tets, ¬ (zhTetFinset t_plus ⊆ F X₀') := by
      intro t_plus ht_plus hSub
      obtain ⟨t, ht, hCases, _⟩ := hParentTet t_plus ht_plus
      rcases hCases with ⟨_, hv_last⟩ | ⟨_, hEq⟩
      · rcases Finset.mem_image.mp (hSub hv_last) with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      · have hEq' : zhTetFinset t_plus = F (zhTetFinset t) := hEq
        rw [hEq'] at hSub
        exact hNoTetX0 t ht ((Finset.image_subset_image_iff hInjCS).mp hSub)
    have hEdgeCompPlus : ∀ e' : Finset (Fin K_plus.n), e'.card = 2 → e' ⊆ F X₀' →
        (∃ t_plus ∈ K_plus.tets, e' ⊆ zhTetFinset t_plus) →
        e' ∈ surf2Edges K_plus.n (fc1SurfTris K_plus (F X₀')) := by
      intro e' he'_card he'_sub hex_plus
      rcases Finset.subset_image_iff.mp he'_sub with ⟨e, he_sub, rfl⟩
      have he_card : e.card = 2 := (Finset.card_image_of_injective e hInjCS).symm.trans he'_card
      have hu_e : u_neg ∉ e := fun h => hu_notX (he_sub h)
      have hex : ∃ t ∈ K.tets, e ⊆ zhTetFinset t := (hSimpEq e hu_e).mp hex_plus
      have he_surf := hEdgeComp e he_card he_sub hex
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_surf ⊢
      rcases he_surf with ⟨_, f, hf, hef⟩
      refine ⟨he'_card, F f, hPermX0'.mem_iff.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩),
        Finset.image_subset_image hef⟩
    have hIsoBdryPlus : ∀ t_plus ∈ K_plus.tets, (zhTetFinset t_plus ∩ F X₀').Nonempty →
        Disjoint ((ι_K.comp π_step) '' zhSimplexCarrier K_plus.n (zhTetFinset t_plus))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        ∀ v' ∈ zhTetFinset t_plus, ∀ f_b' : Finset (Fin K_plus.n),
          K_plus.isBdryFace f_b' → v' ∉ f_b' := by
      intro t_plus ht_plus hNe
      obtain ⟨t, ht, hCases, hCarrSub⟩ := hParentTet t_plus ht_plus
      have hNeParent : (zhTetFinset t ∩ X₀').Nonempty := by
        rcases hCases with ⟨hSubPad, _⟩ | ⟨_, hEq⟩
        · exact ⟨a₀, Finset.mem_inter.mpr ⟨hSubPad (by simp), ha₀X⟩⟩
        · have hEq' : zhTetFinset t_plus = F (zhTetFinset t) := hEq
          rcases hNe with ⟨x', hx'⟩
          rcases Finset.mem_inter.mp hx' with ⟨hx'1, hx'2⟩
          rw [hEq'] at hx'1
          rcases Finset.mem_image.mp hx'1 with ⟨x, hx_t, rfl⟩
          rcases Finset.mem_image.mp hx'2 with ⟨x₂, hx_X, hxEq⟩
          exact ⟨x, Finset.mem_inter.mpr ⟨hx_t, hInjCS hxEq ▸ hx_X⟩⟩
      obtain ⟨hDisjT, hNoBdryT⟩ := hIsoBdry t ht hNeParent
      refine ⟨?_, ?_⟩
      · refine Disjoint.mono_left ?_ hDisjT
        rintro y ⟨w, hw, rfl⟩
        exact ⟨π_step w, hCarrSub ⟨w, hw, rfl⟩, rfl⟩
      · intro v' hv' f_b' hfb' hv'_fb
        rcases (hBdryChar f_b').mp hfb' with ⟨f_b, hfb, hfbEq⟩
        have hfbEq' : f_b' = F f_b := hfbEq
        rw [hfbEq'] at hv'_fb
        rcases Finset.mem_image.mp hv'_fb with ⟨v, hv_fb, rfl⟩
        have hMemPlus : Pi.single (Fin.castSucc v) (1 : ℝ) ∈
            zhSimplexCarrier K_plus.n (zhTetFinset t_plus) :=
          (hSingleCarrier (Fin.castSucc v) _).mpr hv'
        have hMemT : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
          rw [← hPiSingle v]
          exact hCarrSub ⟨_, hMemPlus, rfl⟩
        exact hNoBdryT v ((hSingleCarrier v _).mp hMemT) f_b hfb hv_fb
    have hSigZeroPlus : ∀ v' : Fin K_plus.n, σ_plus v' = 0 ↔ v' ∈ F X₀' := by
      intro v'
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · simp only [σ_plus, Fin.snoc_last, F, Finset.mem_image]
        constructor
        · intro h; omega
        · rintro ⟨x, _, hx⟩; exact absurd hx (Fin.castSucc_ne_last x)
      · simp only [σ_plus, Fin.snoc_castSucc, hSigZero v, F, Finset.mem_image,
          hInjCS.eq_iff, exists_eq_right]
    have hSubTetSigns : ∀ t_plus ∈ K_plus.tets, (zhTetFinset t_plus ∩ F X₀').Nonempty →
        (∀ v' ∈ zhTetFinset t_plus, v' ∉ F X₀' → (σ_plus v' = -1 ∨ σ_plus v' = 1)) ∧
        ¬ ((∃ u' ∈ zhTetFinset t_plus, σ_plus u' = -1) ∧
           (∃ w' ∈ zhTetFinset t_plus, σ_plus w' = 1)) := by
      intro t_plus ht_plus hNe
      have hChar := (hTetChar (zhTetFinset t_plus)).mp ⟨t_plus, ht_plus, rfl⟩
      rcases hChar with ⟨t, ht, _, hEq⟩ | ⟨t, ht, hSubPad, hThree⟩
      · have hEq' : zhTetFinset t_plus = F (zhTetFinset t) := hEq
        have hNeT : (zhTetFinset t ∩ X₀').Nonempty := by
          rcases hNe with ⟨x', hx'⟩
          rcases Finset.mem_inter.mp hx' with ⟨hx'1, hx'2⟩
          rw [hEq'] at hx'1
          rcases Finset.mem_image.mp hx'1 with ⟨x, hx_t, rfl⟩
          rcases Finset.mem_image.mp hx'2 with ⟨x₂, hx_X, hxEq⟩
          exact ⟨x, Finset.mem_inter.mpr ⟨hx_t, hInjCS hxEq ▸ hx_X⟩⟩
        refine ⟨?_, ?_⟩
        · intro v' hv' hv'_notX
          rw [hEq'] at hv'
          rcases Finset.mem_image.mp hv' with ⟨v, hv_t, rfl⟩
          have hv_notX : v ∉ X₀' := fun hvX => hv'_notX (Finset.mem_image_of_mem _ hvX)
          simpa [σ_plus, Fin.snoc_castSucc] using hSigPM t ht hNeT v hv_t hv_notX
        · rintro ⟨⟨u', hu', hu's⟩, ⟨w', hw', hw's⟩⟩
          rw [hEq'] at hu' hw'
          rcases Finset.mem_image.mp hu' with ⟨u, hu_t, rfl⟩
          rcases Finset.mem_image.mp hw' with ⟨w, hw_t, rfl⟩
          simp only [σ_plus, Fin.snoc_castSucc] at hu's hw's
          exact hSigNoMix t ht hNeT ⟨⟨u, hu_t, hu's⟩, ⟨w, hw_t, hw's⟩⟩
      · have hNeT : (zhTetFinset t ∩ X₀').Nonempty :=
          ⟨a₀, Finset.mem_inter.mpr ⟨hSubPad (by simp), ha₀X⟩⟩
        have hu_in_t : u_neg ∈ zhTetFinset t := hSubPad (by simp)
        have hNoPosT : ∀ w ∈ zhTetFinset t, σ_side' w ≠ 1 := by
          intro w hw hws
          exact hSigNoMix t ht hNeT ⟨⟨u_neg, hu_in_t, hSigU⟩, ⟨w, hw, hws⟩⟩
        have hMemSub : ∀ v' ∈ zhTetFinset t_plus,
            v' = v_last ∨ ∃ v ∈ zhTetFinset t, v' = Fin.castSucc v := by
          intro v' hv'
          rcases hThree with hE | hE | hE
          · have hE' : zhTetFinset t_plus = insert v_last (F (zhTetFinset t \ {a₀})) := hE
            rw [hE'] at hv'
            rcases Finset.mem_insert.mp hv' with rfl | hm
            · exact Or.inl rfl
            · rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
              exact Or.inr ⟨v, (Finset.mem_sdiff.mp hv).1, rfl⟩
          · have hE' : zhTetFinset t_plus = insert v_last (F (zhTetFinset t \ {b₀})) := hE
            rw [hE'] at hv'
            rcases Finset.mem_insert.mp hv' with rfl | hm
            · exact Or.inl rfl
            · rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
              exact Or.inr ⟨v, (Finset.mem_sdiff.mp hv).1, rfl⟩
          · have hE' : zhTetFinset t_plus = insert v_last (F (zhTetFinset t \ {u_neg})) := hE
            rw [hE'] at hv'
            rcases Finset.mem_insert.mp hv' with rfl | hm
            · exact Or.inl rfl
            · rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
              exact Or.inr ⟨v, (Finset.mem_sdiff.mp hv).1, rfl⟩
        refine ⟨?_, ?_⟩
        · intro v' hv' hv'_notX
          rcases hMemSub v' hv' with rfl | ⟨v, hv_t, rfl⟩
          · left; simp [σ_plus, v_last, Fin.snoc_last]
          · have hv_notX : v ∉ X₀' := fun hvX => hv'_notX (Finset.mem_image_of_mem _ hvX)
            rcases hSigPM t ht hNeT v hv_t hv_notX with hneg | hpos
            · left; simpa [σ_plus, Fin.snoc_castSucc] using hneg
            · exact absurd hpos (hNoPosT v hv_t)
        · rintro ⟨_, w', hw', hw's⟩
          rcases hMemSub w' hw' with rfl | ⟨w, hw_t, rfl⟩
          · simp [σ_plus, v_last, Fin.snoc_last] at hw's
          · simp only [σ_plus, Fin.snoc_castSucc] at hw's
            exact hNoPosT w hw_t hw's
    have hTwoSidePlus : ∀ f' ∈ fc1SurfTris K_plus (F X₀'),
        (∃ t_neg' ∈ K_plus.tets, f' ⊆ zhTetFinset t_neg' ∧
          ∀ u' ∈ zhTetFinset t_neg' \ f', σ_plus u' = -1) ∧
        (∃ t_pos' ∈ K_plus.tets, f' ⊆ zhTetFinset t_pos' ∧
          ∀ u' ∈ zhTetFinset t_pos' \ f', σ_plus u' = 1) := by
      intro f' hf'
      have hf'_map : f' ∈ (fc1SurfTris K X₀').map F := hPermX0'.mem_iff.mp hf'
      rcases List.mem_map.mp hf'_map with ⟨f, hf, rfl⟩
      have hf_subX : f ⊆ X₀' :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf).1)).1
      have hu_not_f : u_neg ∉ f := fun h => hu_notX (hf_subX h)
      obtain ⟨⟨t_neg, ht_neg, hf_tneg, h_tneg_sig⟩, ⟨t_pos, ht_pos, hf_tpos, h_tpos_sig⟩⟩ :=
        hTwoSide f hf
      refine ⟨?_, ?_⟩
      · by_cases hPad : ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t_neg
        · obtain ⟨t_neg', ht_neg', hEq⟩ :=
            (hTetChar (insert v_last ((zhTetFinset t_neg \ {u_neg}).image Fin.castSucc))).mpr
              (Or.inr ⟨t_neg, ht_neg, hPad, Or.inr (Or.inr rfl)⟩)
          have hEq' : zhTetFinset t_neg' = insert v_last (F (zhTetFinset t_neg \ {u_neg})) := hEq
          refine ⟨t_neg', ht_neg', ?_, ?_⟩
          · rw [hEq']
            refine Finset.Subset.trans ?_ (Finset.subset_insert _ _)
            refine Finset.image_subset_image (fun x hx => Finset.mem_sdiff.mpr ⟨hf_tneg hx, ?_⟩)
            simp [show x ≠ u_neg from fun h => hu_not_f (h ▸ hx)]
          · intro u' hu'
            rcases Finset.mem_sdiff.mp hu' with ⟨hu'_in, hu'_not_f⟩
            rw [hEq'] at hu'_in
            rcases Finset.mem_insert.mp hu'_in with rfl | hm
            · simp [σ_plus, v_last, Fin.snoc_last]
            · rcases Finset.mem_image.mp hm with ⟨u, hu_sdiff, rfl⟩
              have hu_not_f : u ∉ f := fun huf => hu'_not_f (Finset.mem_image_of_mem _ huf)
              have hu_in : u ∈ zhTetFinset t_neg \ f :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu_sdiff).1, hu_not_f⟩
              simpa [σ_plus, Fin.snoc_castSucc] using h_tneg_sig u hu_in
        · obtain ⟨t_neg', ht_neg', hEq⟩ :=
            (hTetChar ((zhTetFinset t_neg).image Fin.castSucc)).mpr
              (Or.inl ⟨t_neg, ht_neg, hPad, rfl⟩)
          have hEq' : zhTetFinset t_neg' = F (zhTetFinset t_neg) := hEq
          refine ⟨t_neg', ht_neg', hEq' ▸ Finset.image_subset_image hf_tneg, ?_⟩
          intro u' hu'
          rcases Finset.mem_sdiff.mp hu' with ⟨hu'_in, hu'_not_f⟩
          rw [hEq'] at hu'_in
          rcases Finset.mem_image.mp hu'_in with ⟨u, hu_t, rfl⟩
          have hu_not_f : u ∉ f := fun huf => hu'_not_f (Finset.mem_image_of_mem _ huf)
          simpa [σ_plus, Fin.snoc_castSucc] using
            h_tneg_sig u (Finset.mem_sdiff.mpr ⟨hu_t, hu_not_f⟩)
      · have hNotPadPos : ¬ (({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t_pos) := by
          intro hPad
          have hu_pos : u_neg ∈ zhTetFinset t_pos \ f :=
            Finset.mem_sdiff.mpr ⟨hPad (by simp), hu_not_f⟩
          have h1 := h_tpos_sig u_neg hu_pos
          omega
        obtain ⟨t_pos', ht_pos', hEq⟩ :=
          (hTetChar ((zhTetFinset t_pos).image Fin.castSucc)).mpr
            (Or.inl ⟨t_pos, ht_pos, hNotPadPos, rfl⟩)
        have hEq' : zhTetFinset t_pos' = F (zhTetFinset t_pos) := hEq
        refine ⟨t_pos', ht_pos', hEq' ▸ Finset.image_subset_image hf_tpos, ?_⟩
        intro u' hu'
        rcases Finset.mem_sdiff.mp hu' with ⟨hu'_in, hu'_not_f⟩
        rw [hEq'] at hu'_in
        rcases Finset.mem_image.mp hu'_in with ⟨u, hu_t, rfl⟩
        have hu_not_f : u ∉ f := fun huf => hu'_not_f (Finset.mem_image_of_mem _ huf)
        simpa [σ_plus, Fin.snoc_castSucc] using
          h_tpos_sig u (Finset.mem_sdiff.mpr ⟨hu_t, hu_not_f⟩)
    let W_plus : List (Fin K_plus.n) := W_loop'.map Fin.castSucc
    have hLenPlus : W_plus.length = W_loop'.length := List.length_map _
    have hGetEq : ∀ {i j : ℕ} (hi : i < W_loop'.length) (hj : j < W_loop'.length),
        i = j → W_loop'[i]'hi = W_loop'[j]'hj := by
      intro i j hi hj h; subst h; rfl
    have hEdgesWPlus : ∀ k : Fin W_plus.length,
        let u' := W_plus[k.val]'k.isLt
        let v' := W_plus[(k.val + 1) % W_plus.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        (∃ t_plus ∈ K_plus.tets, ({u', v'} : Finset (Fin K_plus.n)) ⊆ zhTetFinset t_plus) ∧
        ¬ (u' ∈ F X₀' ∧ v' ∈ F X₀') := by
      intro k
      let k₀ : Fin W_loop'.length := ⟨k.val, hLenPlus ▸ k.isLt⟩
      obtain ⟨hex_uv, hNotBoth⟩ := hEdgesW k₀
      let u := W_loop'[k₀.val]'k₀.isLt
      let v := W_loop'[(k₀.val + 1) % W_loop'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))
      have hu' : W_plus[k.val]'k.isLt = Fin.castSucc u := by
        dsimp only [W_plus, u, k₀]
        exact List.getElem_map _
      have hv' : W_plus[(k.val + 1) % W_plus.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          Fin.castSucc v := by
        have hIdx : (k.val + 1) % W_plus.length = (k₀.val + 1) % W_loop'.length := by
          simp [k₀, hLenPlus]
        dsimp only [W_plus, v]
        rw [List.getElem_map]
        exact congrArg Fin.castSucc (hGetEq _ _ hIdx)
      dsimp only
      rw [hu', hv']
      have hPairImg : ({Fin.castSucc u, Fin.castSucc v} : Finset (Fin (K.n + 1))) = F {u, v} := by
        ext x'; simp [F]
      refine ⟨?_, ?_⟩
      · rw [hPairImg]
        have hCardLe2 : ({u, v} : Finset (Fin K.n)).card ≤ 2 :=
          le_trans (Finset.card_insert_le u {v}) (by simp)
        exact hSkel1 {u, v} hCardLe2 hex_uv
      · rintro ⟨huX', hvX'⟩
        rcases Finset.mem_image.mp huX' with ⟨u₁, hu₁, huEq⟩
        rcases Finset.mem_image.mp hvX' with ⟨v₁, hv₁, hvEq⟩
        have hu_in : u ∈ X₀' := by have := hInjCS huEq; subst this; exact hu₁
        have hv_in : v ∈ X₀' := by have := hInjCS hvEq; subst this; exact hv₁
        exact hNotBoth ⟨hu_in, hv_in⟩
    have hCrossWPlus : fc1WalkCrossMod2 (F X₀') σ_plus W_plus = 1 := by
      rw [← hCrossW]
      unfold fc1WalkCrossMod2
      dsimp only
      let castIdx : Fin W_loop'.length → Fin W_plus.length := Fin.cast hLenPlus.symm
      have hFinRange : List.finRange W_plus.length = (List.finRange W_loop'.length).map castIdx := by
        refine List.ext_getElem (by simp [hLenPlus]) (fun i hi₁ hi₂ => ?_)
        ext
        simp [castIdx]
      rw [hFinRange, List.filter_map, List.length_map]
      refine congrArg (fun g => (((List.finRange W_loop'.length).filter g).length : ZMod 2))
        (funext fun k => ?_)
      simp only [Function.comp]
      have hPrev : W_plus[((castIdx k).val + W_plus.length - 1) % W_plus.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt (castIdx k).isLt)) =
          Fin.castSucc (W_loop'[(k.val + W_loop'.length - 1) % W_loop'.length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt k.isLt))) := by
        have hIdx : ((castIdx k).val + W_plus.length - 1) % W_plus.length =
            (k.val + W_loop'.length - 1) % W_loop'.length := by
          simp [castIdx, hLenPlus]
        dsimp only [W_plus]
        rw [List.getElem_map]
        exact congrArg Fin.castSucc (hGetEq _ _ hIdx)
      have hCur : W_plus[(castIdx k).val]'(castIdx k).isLt =
          Fin.castSucc (W_loop'[k.val]'k.isLt) := by
        dsimp only [W_plus, castIdx]
        exact List.getElem_map _
      have hNext : W_plus[((castIdx k).val + 1) % W_plus.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt (castIdx k).isLt)) =
          Fin.castSucc (W_loop'[(k.val + 1) % W_loop'.length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt k.isLt))) := by
        have hIdx : ((castIdx k).val + 1) % W_plus.length =
            (k.val + 1) % W_loop'.length := by
          simp [castIdx, hLenPlus]
        dsimp only [W_plus]
        rw [List.getElem_map]
        exact congrArg Fin.castSucc (hGetEq _ _ hIdx)
      rw [hPrev, hCur, hNext]
      simp [σ_plus, Fin.snoc_castSucc, F, hInjCS.eq_iff]
    have hAncPlus : FC1SPGPPadAnchor K_plus (F X₀') σ_plus
        (Fin.castSucc a₀) (Fin.castSucc b₀) v_last := by
      obtain ⟨t_base', ht_base', hEqBase⟩ :=
        (hTetChar (insert v_last ((zhTetFinset t_base \ {u_neg}).image Fin.castSucc))).mpr
          (Or.inr ⟨t_base, ht_base, hSubBase, Or.inr (Or.inr rfl)⟩)
      have hEqBase' : zhTetFinset t_base' = insert v_last (F (zhTetFinset t_base \ {u_neg})) := hEqBase
      refine ⟨hInjCS.ne ha₀b₀,
        Finset.mem_image_of_mem _ ha₀X,
        Finset.mem_image_of_mem _ hb₀X,
        ?_, ?_, t_base', ht_base', ?_⟩
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
        exact Fin.castSucc_ne_last x hx
      · simp [σ_plus, v_last, Fin.snoc_last]
      · rw [hEqBase']
        intro x' hx'
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩))
          · exact hSubBase (by simp)
          · simp [hua₀.symm]
        · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩))
          · exact hSubBase (by simp)
          · simp [hb₀u]
        · exact Finset.mem_insert_self _ _
    exact ⟨⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9,
      hClosedPlus, hVertsPlus, hNoTetX0Plus, hEdgeCompPlus, hIsoBdryPlus,
      hSigZeroPlus,
      fun t_plus ht hNe => (hSubTetSigns t_plus ht hNe).1,
      fun t_plus ht hNe => (hSubTetSigns t_plus ht hNe).2,
      hTwoSidePlus, hLenPlus ▸ hLenW, hEdgesWPlus, hCrossWPlus⟩, hAncPlus⟩
  have hS4 : ∀ (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
        (K : ZHCombMan3) (ι_ref : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref C_star_ref : Finset (Fin K.n)) (a₀ b₀ u_neg : Fin K.n),
        FC1SPGPRefSubdivPart K₁ X₀₁ C_star K ι_ref X₀_ref C_star_ref →
        FC1SPGPCastSuccSurfLaw K.n →
        let K_plus := fc1spgStellarTri K a₀ b₀ u_neg
        let π_step := fc1spgPiStep a₀ b₀ u_neg
        (Set.InjOn π_step K_plus.carrier ∧ π_step '' K_plus.carrier = K.carrier) →
        (∀ z : Fin K.n → ℝ, π_step (fc1spgpEmbedCS K.n z) = z) →
        (∀ t_plus ∈ K_plus.tets, ¬ (zhTetFinset t_plus ⊆ X₀_ref.image Fin.castSucc)) →
        List.Perm (fc1SurfTris K_plus (X₀_ref.image Fin.castSucc))
          ((fc1SurfTris K X₀_ref).map (fun f => f.image Fin.castSucc)) →
        fc1SurfComps K_plus (X₀_ref.image Fin.castSucc) =
          (fc1SurfComps K X₀_ref).image (fun C => C.image Fin.castSucc) →
        FC1SPGPRefSubdivPart K₁ X₀₁ C_star K_plus (ι_ref.comp π_step)
          (X₀_ref.image Fin.castSucc) (C_star_ref.image Fin.castSucc) := by
    clear hS1 hS2 hS3
    intro K₁ X₀₁ C_star K ι_ref X₀_ref C_star_ref a₀ b₀ u_neg
      hRef hSurfLaw
    dsimp only [fc1spgStellarTri]
    let K_plus : ZHCombMan3 :=
      { n := K.n + 1
        tets := K.tets.flatMap (fun t =>
          if ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t then
            [zhRefMapTet4 (fc1spgSubstVert a₀) t,
             zhRefMapTet4 (fc1spgSubstVert b₀) t,
             zhRefMapTet4 (fc1spgSubstVert u_neg) t]
          else
            [zhRefMapTet4 Fin.castSucc t]) }
    rintro ⟨hInjPi, hImgPi⟩ hPiEmbed hNoTetRefPlus hPermRef hCompsRef
    rcases hRef with ⟨hr1, hr2, hr3, hr4, hr5, hr6, _, hr8, hr9, hr10, hr11, hr12, hr13, hr14⟩
    let π_step := fc1spgPiStep a₀ b₀ u_neg
    let ι_plus := ι_ref.comp π_step
    have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    let F : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
    have hInjF : Function.Injective F := Finset.image_injective hInjCS
    have hCardF : ∀ s : Finset (Fin K.n), (F s).card = s.card :=
      fun s => Finset.card_image_of_injective s hInjCS
    have hIotaEmbed : ∀ z : Fin K.n → ℝ, ι_plus (fc1spgpEmbedCS K.n z) = ι_ref z := by
      intro z
      change ι_ref (π_step (fc1spgpEmbedCS K.n z)) = ι_ref z
      rw [hPiEmbed z]
    have hIotaSingle : ∀ v : Fin K.n,
        ι_plus (Pi.single (Fin.castSucc v) 1) = ι_ref (Pi.single v 1) := by
      intro v
      rw [← hSurfLaw.2.1 v, hIotaEmbed]
    have hIotaSimp : ∀ s : Finset (Fin K.n),
        ι_plus '' zhSimplexCarrier (K.n + 1) (F s) = ι_ref '' zhSimplexCarrier K.n s := by
      intro s
      dsimp only [F]
      rw [← (hSurfLaw.2.2.1 s).1, ← Set.image_comp]
      have hComp : (⇑ι_plus ∘ ⇑(fc1spgpEmbedCS K.n)) = ⇑ι_ref := by
        funext z; exact hIotaEmbed z
      rw [hComp]
    obtain ⟨hVertsRef, hEdgesRef, _, _, hClosedImp, _⟩ := hSurfLaw.2.2.2 _ _ hPermRef
    have hMemTrisRefPlus : ∀ f', f' ∈ fc1SurfTris K_plus (F X₀_ref) ↔
        ∃ f ∈ fc1SurfTris K X₀_ref, F f = f' := by
      intro f'; rw [hPermRef.mem_iff, List.mem_map]
    refine ⟨hr1, ?_, ?_, ?_, hClosedImp hr5, ?_, hNoTetRefPlus, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hz₁ : π_step w₁ ∈ K.carrier := hImgPi ▸ Set.mem_image_of_mem _ hw₁
      have hz₂ : π_step w₂ ∈ K.carrier := hImgPi ▸ Set.mem_image_of_mem _ hw₂
      exact hInjPi hw₁ hw₂ (hr2 hz₁ hz₂ hEq)
    · rw [LinearMap.coe_comp, Set.image_comp, hImgPi, hr3]
    · rw [hCompsRef]; exact Finset.mem_image_of_mem _ hr4
    · change surf2Verts (K.n + 1) (fc1SurfTris K_plus (F X₀_ref)) = F X₀_ref
      rw [hVertsRef, hr6]
    · intro v_old hv_old
      obtain ⟨v_new, ⟨hv_mem, hv_eq⟩, hv_uniq⟩ := hr8 v_old hv_old
      refine ⟨Fin.castSucc v_new, ⟨Finset.mem_image_of_mem _ hv_mem, ?_⟩, ?_⟩
      · change ι_plus (Pi.single (Fin.castSucc v_new) 1) = Pi.single v_old 1
        rw [hIotaSingle v_new, hv_eq]
      · rintro v_new' ⟨hv'_mem, hv'_eq⟩
        rcases Finset.mem_image.mp hv'_mem with ⟨w, hw_mem, rfl⟩
        change ι_plus (Pi.single (Fin.castSucc w) 1) = Pi.single v_old 1 at hv'_eq
        rw [hIotaSingle w] at hv'_eq
        exact congrArg Fin.castSucc (hv_uniq w ⟨hw_mem, hv'_eq⟩)
    · intro e_old he_old
      obtain ⟨hEne, hVcard⟩ := hr9 e_old he_old
      let E_sub := @Finset.filter _
        (fun e' => ι_ref '' zhSimplexCarrier K.n e' ⊆ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) (surf2Edges K.n (fc1SurfTris K X₀_ref))
      let V_sub := @Finset.filter _
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) X₀_ref
      let E_sub_plus := @Finset.filter _
        (fun e' => ι_plus '' zhSimplexCarrier K_plus.n e' ⊆ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) (surf2Edges K_plus.n (fc1SurfTris K_plus (F X₀_ref)))
      let V_sub_plus := @Finset.filter _
        (fun v' => ι_plus (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) (F X₀_ref)
      have hEsubEq : E_sub_plus = E_sub.image F := by
        ext e'
        dsimp only [E_sub_plus, E_sub]
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_image]
        change (e' ∈ surf2Edges (K.n + 1) (fc1SurfTris K_plus (F X₀_ref)) ∧
            ι_plus '' zhSimplexCarrier (K.n + 1) e' ⊆ zhSimplexCarrier K₁.n e_old) ↔ _
        rw [hEdgesRef, Finset.mem_image]
        constructor
        · rintro ⟨⟨e, he, rfl⟩, hsub⟩
          change ι_plus '' zhSimplexCarrier (K.n + 1) (F e) ⊆ _ at hsub
          rw [hIotaSimp e] at hsub
          exact ⟨e, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨he, hsub⟩, rfl⟩
        · rintro ⟨e, he_filt, rfl⟩
          rcases (@Finset.mem_filter _ _ (Classical.decPred _)).mp he_filt with ⟨he, hsub⟩
          refine ⟨⟨e, he, rfl⟩, ?_⟩
          rw [hIotaSimp e]; exact hsub
      have hVsubEq : V_sub_plus = F V_sub := by
        ext v'
        dsimp only [V_sub_plus, V_sub, F]
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hmem⟩
          rw [hIotaSingle v] at hmem
          exact ⟨v, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨hv, hmem⟩, rfl⟩
        · rintro ⟨v, hv_filt, rfl⟩
          rcases (@Finset.mem_filter _ _ (Classical.decPred _)).mp hv_filt with ⟨hv, hmem⟩
          refine ⟨⟨v, hv, rfl⟩, ?_⟩
          rw [hIotaSingle v]; exact hmem
      change E_sub_plus.Nonempty ∧ V_sub_plus.card = E_sub_plus.card + 1
      rw [hEsubEq, hVsubEq]
      refine ⟨hEne.image F, ?_⟩
      rw [hCardF, Finset.card_image_of_injective _ hInjF]
      exact hVcard
    · intro f_old hf_old
      obtain ⟨hPatchF, hVertsF, hEdgesF⟩ := hr10 f_old hf_old
      let tris_f := (fc1SurfTris K X₀_ref).filter
        (fun f' => @decide (ι_ref '' zhSimplexCarrier K.n f' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _))
      let tris_f_plus := (fc1SurfTris K_plus (F X₀_ref)).filter
        (fun f' => @decide (ι_plus '' zhSimplexCarrier K_plus.n f' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _))
      have hPermTf : List.Perm tris_f_plus (tris_f.map F) := by
        have hp := hPermRef.filter
          (fun f' => @decide (ι_plus '' zhSimplexCarrier K_plus.n f' ⊆ zhSimplexCarrier K₁.n f_old)
            (Classical.propDecidable _))
        have hPred : ((fun f' : Finset (Fin K_plus.n) =>
            @decide (ι_plus '' zhSimplexCarrier K_plus.n f' ⊆ zhSimplexCarrier K₁.n f_old)
              (Classical.propDecidable _)) ∘ F) =
            (fun f : Finset (Fin K.n) =>
              @decide (ι_ref '' zhSimplexCarrier K.n f ⊆ zhSimplexCarrier K₁.n f_old)
                (Classical.propDecidable _)) := by
          funext f
          simp only [Function.comp]
          change @decide (ι_plus '' zhSimplexCarrier (K.n + 1) (F f) ⊆ zhSimplexCarrier K₁.n f_old)
              (Classical.propDecidable _) = _
          rw [hIotaSimp f]
        rw [List.filter_map, hPred] at hp
        exact hp
      obtain ⟨hVfPlus, hEfPlus, _, _, _, hPatchImp⟩ := hSurfLaw.2.2.2 tris_f tris_f_plus hPermTf
      refine ⟨hPatchImp hPatchF, ?_, ?_⟩
      · change surf2Verts (K.n + 1) tris_f_plus =
          @Finset.filter _ _ (Classical.decPred _) (F X₀_ref)
        rw [hVfPlus, hVertsF]
        ext v'
        dsimp only [F]
        rw [Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_image]
        constructor
        · rintro ⟨v, hv_filt, rfl⟩
          rcases (@Finset.mem_filter _ _ (Classical.decPred _)).mp hv_filt with ⟨hv, hmem⟩
          exact ⟨⟨v, hv, rfl⟩, by rwa [hIotaSingle v]⟩
        · rintro ⟨⟨v, hv, rfl⟩, hmem⟩
          exact ⟨v, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨hv, by rwa [← hIotaSingle v]⟩, rfl⟩
      · change surf2Edges (K.n + 1) tris_f_plus =
          @Finset.filter _ _ (Classical.decPred _)
            (surf2Edges (K.n + 1) (fc1SurfTris K_plus (F X₀_ref)))
        rw [hEfPlus, hEdgesF, hEdgesRef]
        ext e'
        rw [Finset.mem_image, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_image]
        constructor
        · rintro ⟨e, he_filt, rfl⟩
          rcases (@Finset.mem_filter _ _ (Classical.decPred _)).mp he_filt with ⟨he, hsub⟩
          exact ⟨⟨e, he, rfl⟩, by change ι_plus '' zhSimplexCarrier (K.n + 1) (F e) ⊆ _; rwa [hIotaSimp e]⟩
        · rintro ⟨⟨e, he, rfl⟩, hsub⟩
          change ι_plus '' zhSimplexCarrier (K.n + 1) (F e) ⊆ _ at hsub
          exact ⟨e, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨he, by rwa [← hIotaSimp e]⟩, rfl⟩
    · intro f' hf'
      rcases (hMemTrisRefPlus f').mp hf' with ⟨f, hf, rfl⟩
      change ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_plus '' zhSimplexCarrier (K.n + 1) (F f) ⊆ zhSimplexCarrier K₁.n f_old
      rw [hIotaSimp f]
      exact hr11 f hf
    · intro e' he'
      change e' ∈ surf2Edges (K.n + 1) (fc1SurfTris K_plus (F X₀_ref)) at he'
      rw [hEdgesRef] at he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      change (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
          ι_plus '' zhSimplexCarrier (K.n + 1) (F e) ⊆ zhSimplexCarrier K₁.n e_old) ∨
        ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
            ι_plus '' zhSimplexCarrier (K.n + 1) (F e) ⊆ zhSimplexCarrier K₁.n e_old) ∧
          ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
            ι_plus '' zhSimplexCarrier (K.n + 1) (F e) ⊆ zhSimplexCarrier K₁.n f_old)
      rw [hIotaSimp e]
      exact hr12 e he
    · intro v' hv'
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      rw [hIotaSingle v]
      exact hr13 v hv
    · have hPermCstar : List.Perm
          ((fc1SurfTris K_plus (F X₀_ref)).filter (fun f' => decide (f' ⊆ F C_star_ref)))
          (((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))).map F) := by
        have hp := hPermRef.filter (fun f' => decide (f' ⊆ F C_star_ref))
        have hPred : ((fun f' : Finset (Fin K_plus.n) => decide (f' ⊆ F C_star_ref)) ∘ F) =
            (fun f : Finset (Fin K.n) => decide (f ⊆ C_star_ref)) := by
          funext f
          simp only [Function.comp, decide_eq_decide]
          exact Finset.image_subset_image_iff hInjCS
        rw [List.filter_map, hPred] at hp
        exact hp
      have hCarrCstar := (hSurfLaw.2.2.2 _ _ hPermCstar).2.2.1
      change ι_plus '' surf2Carrier (K.n + 1)
          ((fc1SurfTris K_plus (F X₀_ref)).filter (fun f' => decide (f' ⊆ F C_star_ref))) = _
      rw [hCarrCstar, ← Set.image_comp]
      have hComp : (⇑ι_plus ∘ ⇑(fc1spgpEmbedCS K.n)) = ⇑ι_ref := by
        funext z; exact hIotaEmbed z
      rw [hComp, hr14]
  have hS5 : FC1SPGStellarShellSpec →
      ∀ (W₁₁ : ZHCombMan3)
        (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
        (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K X₀' : Finset (Fin K.n))
        (σ_side' : Fin K.n → ℤ)
        (X₀_ref C_star_ref : Finset (Fin K.n))
        (a₀ b₀ u_neg : Fin K.n),
        IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
        (∀ t ∈ K.tets, (zhTetFinset t ∩ X₀').Nonempty →
          ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
        FC1SPGPPadAnchor K X₀' σ_side' a₀ b₀ u_neg →
        FC1SPGPAnchoredPatchPart K X₀' X₀_ref C_star_ref a₀ b₀ →
        FC1SPGPCastSuccSurfLaw K.n →
        let K_plus := fc1spgStellarTri K a₀ b₀ u_neg
        List.Perm (fc1SurfTris K_plus (X₀'.image Fin.castSucc))
          ((fc1SurfTris K X₀').map (fun f => f.image Fin.castSucc)) →
        List.Perm (fc1SurfTris K_plus (X₀_ref.image Fin.castSucc))
          ((fc1SurfTris K X₀_ref).map (fun f => f.image Fin.castSucc)) →
        fc1SurfComps K_plus (X₀'.image Fin.castSucc) =
          (fc1SurfComps K X₀').image (fun C => C.image Fin.castSucc) →
        fc1SurfComps K_plus (X₀_ref.image Fin.castSucc) =
          (fc1SurfComps K X₀_ref).image (fun C => C.image Fin.castSucc) →
        FC1SPGPAnchoredPatchPart K_plus (X₀'.image Fin.castSucc)
          (X₀_ref.image Fin.castSucc) (C_star_ref.image Fin.castSucc)
          (Fin.castSucc a₀) (Fin.castSucc b₀) := by
    clear hS1 hS2 hS3 hS4
    intro hShellSpec W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' X₀_ref C_star_ref a₀ b₀ u_neg
      hShell hBdryDisj hAnc hPatchPart hSurfLaw
    dsimp only [fc1spgStellarTri]
    let K_plus : ZHCombMan3 :=
      { n := K.n + 1
        tets := K.tets.flatMap (fun t =>
          if ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t then
            [zhRefMapTet4 (fc1spgSubstVert a₀) t,
             zhRefMapTet4 (fc1spgSubstVert b₀) t,
             zhRefMapTet4 (fc1spgSubstVert u_neg) t]
          else
            [zhRefMapTet4 Fin.castSucc t]) }
    intro hPermX0' hPermRef hCompsX0' hCompsRef
    rcases hAnc with ⟨ha₀b₀, ha₀X, hb₀X, hu_notX, _, t_base, ht_base, hSubBase⟩
    have hb₀u : b₀ ≠ u_neg := fun h => hu_notX (h ▸ hb₀X)
    have hua₀ : u_neg ≠ a₀ := fun h => hu_notX (h ▸ ha₀X)
    have hPadNoBdry : ∀ t ∈ K.tets, ({a₀, b₀, u_neg} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
      intro t ht hSub
      exact hBdryDisj t ht ⟨a₀, Finset.mem_inter.mpr ⟨hSub (by simp), ha₀X⟩⟩
    obtain ⟨_, _, _, hBdryChar, _, _, _, hPiSingle, _, _, _, _, _, hParentTet, _, _, _⟩ :=
      hShellSpec W₁₁ t₀ K ι_K f_minus_K a₀ b₀ u_neg hShell ha₀b₀ hb₀u hua₀
        ⟨t_base, ht_base, hSubBase⟩ hPadNoBdry
    dsimp only [fc1spgStellarTri] at hBdryChar hParentTet
    have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
      Fin.castSucc_injective K.n
    let F : Finset (Fin K.n) → Finset (Fin (K.n + 1)) := fun s => s.image Fin.castSucc
    have hInjF : Function.Injective F := Finset.image_injective hInjCS
    have hCardF : ∀ s : Finset (Fin K.n), (F s).card = s.card :=
      fun s => Finset.card_image_of_injective s hInjCS
    have hInterF : ∀ A B : Finset (Fin K.n), F A ∩ F B = F (A ∩ B) :=
      fun A B => (Finset.image_inter A B hInjCS).symm
    have hDisjImgCS : ∀ (A B : Finset (Fin K.n)), Disjoint A B → Disjoint (F A) (F B) := by
      intro A B hAB
      rw [Finset.disjoint_left] at hAB ⊢
      intro x' hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨b, hb, hEq⟩
      exact hAB ha (hInjCS hEq ▸ hb)
    have hDisjImgF : ∀ (A B : Finset (Finset (Fin K.n))),
        Disjoint A B → Disjoint (A.image F) (B.image F) := by
      intro A B hAB
      rw [Finset.disjoint_left] at hAB ⊢
      intro x' hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨b, hb, hEq⟩
      exact hAB ha (hInjF hEq ▸ hb)
    have hSingleCarrier : ∀ {m : ℕ} (u : Fin m) (s : Finset (Fin m)),
        Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m s ↔ u ∈ s := by
      intro m u s
      constructor
      · intro hMem
        by_contra hnu
        have h0 := hMem.2.2 u hnu
        simp at h0
      · intro hu
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases h : i = u
          · subst h; simp
          · rw [Pi.single_eq_of_ne (M := fun _ => ℝ) h]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro b _ hbu; exact Pi.single_eq_of_ne (M := fun _ => ℝ) hbu 1
          · intro hu_univ; exact absurd (Finset.mem_univ u) hu_univ
        · intro i hi
          exact Pi.single_eq_of_ne (M := fun _ => ℝ) (fun h => by subst h; exact hi hu) 1
    have hVertInParent : ∀ {t_plus : Fin K_plus.n × Fin K_plus.n × Fin K_plus.n × Fin K_plus.n}
        {t : Fin K.n × Fin K.n × Fin K.n × Fin K.n} {v : Fin K.n},
        fc1spgPiStep a₀ b₀ u_neg '' zhSimplexCarrier K_plus.n (zhTetFinset t_plus) ⊆
          zhSimplexCarrier K.n (zhTetFinset t) →
        Fin.castSucc v ∈ zhTetFinset t_plus → v ∈ zhTetFinset t := by
      intro t_plus t v hCarrSub hv_plus
      have hMemPlus : Pi.single (Fin.castSucc v) (1 : ℝ) ∈
          zhSimplexCarrier K_plus.n (zhTetFinset t_plus) :=
        (hSingleCarrier (Fin.castSucc v) _).mpr hv_plus
      have hMemT : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K.n (zhTetFinset t) := by
        rw [← hPiSingle v]
        exact hCarrSub ⟨_, hMemPlus, rfl⟩
      exact (hSingleCarrier v _).mp hMemT
    have hSurfVertsMap : ∀ L : List (Finset (Fin K.n)),
        surf2Verts K_plus.n (L.map F) = F (surf2Verts K.n L) :=
      fun L => (hSurfLaw.2.2.2 L (L.map F) List.Perm.rfl).1
    have hSurfEdgesMap : ∀ L : List (Finset (Fin K.n)),
        surf2Edges K_plus.n (L.map F) = (surf2Edges K.n L).image F :=
      fun L => (hSurfLaw.2.2.2 L (L.map F) List.Perm.rfl).2.1
    have hSurfCarrMap : ∀ L : List (Finset (Fin K.n)),
        surf2Carrier K_plus.n (L.map F) = fc1spgpEmbedCS K.n '' surf2Carrier K.n L :=
      fun L => (hSurfLaw.2.2.2 L (L.map F) List.Perm.rfl).2.2.1
    have hSurfRetrMap : ∀ (L : List (Finset (Fin K.n))),
        ∀ w ∈ surf2Carrier K_plus.n (L.map F),
          fc1spgpEmbedCS K.n (fc1spgpProjCS K.n w) = w :=
      fun L => (hSurfLaw.2.2.2 L (L.map F) List.Perm.rfl).2.2.2.1
    have hSurfPatchMap : ∀ L : List (Finset (Fin K.n)),
        IsFC1SContractiblePatch K.n L → IsFC1SContractiblePatch K_plus.n (L.map F) :=
      fun L => (hSurfLaw.2.2.2 L (L.map F) List.Perm.rfl).2.2.2.2.2
    have hBiUnionImg : ∀ T : Finset (Finset (Fin K.n)),
        Finset.biUnion (T.image F) id = F (Finset.biUnion T id) := by
      intro T; ext x'
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, F]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hxa⟩
        rcases Finset.mem_image.mp hxa with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨s, hs, hx⟩, rfl⟩
      · rintro ⟨x, ⟨s, hs, hx⟩, rfl⟩
        exact ⟨s.image Fin.castSucc, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hx⟩
    rcases hPatchPart with ⟨hByst, tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
      R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
      ⟨f_post, hf_post_mem, ha₀_post, hb₀_post, hf_post_iso⟩,
      ⟨f_pre, hf_pre_mem, hf_pre_iso⟩,
      hRest⟩
    have hBystPlus : ∀ C_r' ∈ fc1SurfComps K_plus (F X₀_ref), C_r' ≠ F C_star_ref →
        C_r' ∈ fc1SurfComps K_plus (F X₀') ∧
        List.Perm
          ((fc1SurfTris K_plus (F X₀')).filter (fun f' => decide (f' ⊆ C_r')))
          ((fc1SurfTris K_plus (F X₀_ref)).filter (fun f' => decide (f' ⊆ C_r'))) := by
      intro C_r' hCr' hNeCr'
      rw [hCompsRef] at hCr'
      rcases Finset.mem_image.mp hCr' with ⟨C_r, hCr, rfl⟩
      have hNeCr : C_r ≠ C_star_ref := fun h => hNeCr' (congrArg F h)
      obtain ⟨hCrX0', hPermCr⟩ := hByst C_r hCr hNeCr
      refine ⟨hCompsX0' ▸ Finset.mem_image_of_mem _ hCrX0', ?_⟩
      have hPred : ((fun f' : Finset (Fin K_plus.n) => decide (f' ⊆ F C_r)) ∘ F) =
          (fun f : Finset (Fin K.n) => decide (f ⊆ C_r)) := by
        funext f
        simp only [Function.comp, decide_eq_decide]
        exact Finset.image_subset_image_iff hInjCS
      have hLHS : List.Perm
          ((fc1SurfTris K_plus (F X₀')).filter (fun f' => decide (f' ⊆ F C_r)))
          (((fc1SurfTris K X₀').filter (fun f => decide (f ⊆ C_r))).map F) := by
        have hp := hPermX0'.filter (fun f' => decide (f' ⊆ F C_r))
        rw [List.filter_map, hPred] at hp
        exact hp
      have hRHS : List.Perm
          ((fc1SurfTris K_plus (F X₀_ref)).filter (fun f' => decide (f' ⊆ F C_r)))
          (((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_r))).map F) := by
        have hp := hPermRef.filter (fun f' => decide (f' ⊆ F C_r))
        rw [List.filter_map, hPred] at hp
        exact hp
      exact hLHS.trans ((hPermCr.map F).trans hRHS.symm)
    refine ⟨hBystPlus,
      tris_rem.map F, tris_A_left.map F, tris_A_right.map F,
      tris_D_neg.map F, tris_D_pos.map F,
      R_neg.image F, R_pos.image F, I₁.image F, I₂.image F,
      fc1spgpEmbedCS K.n ∘ γ_neg, fc1spgpEmbedCS K.n ∘ γ_pos,
      ?_, ?_, ?_⟩
    · refine ⟨F f_post, List.mem_map.mpr ⟨f_post, hf_post_mem, rfl⟩,
        Finset.mem_image_of_mem _ ha₀_post, Finset.mem_image_of_mem _ hb₀_post, ?_⟩
      intro t_plus ht_plus hNe
      obtain ⟨t, ht, hCases, hCarrSub⟩ := hParentTet t_plus ht_plus
      have hNeParent : (zhTetFinset t ∩ f_post).Nonempty := by
        rcases hCases with ⟨hSubPad, _⟩ | ⟨_, hEq⟩
        · exact ⟨a₀, Finset.mem_inter.mpr ⟨hSubPad (by simp), ha₀_post⟩⟩
        · have hEq' : zhTetFinset t_plus = F (zhTetFinset t) := hEq
          rcases hNe with ⟨x', hx'⟩
          rcases Finset.mem_inter.mp hx' with ⟨hx'1, hx'2⟩
          rw [hEq'] at hx'1
          rcases Finset.mem_image.mp hx'1 with ⟨x, hx_t, rfl⟩
          rcases Finset.mem_image.mp hx'2 with ⟨x₂, hx_f, hxEq⟩
          exact ⟨x, Finset.mem_inter.mpr ⟨hx_t, hInjCS hxEq ▸ hx_f⟩⟩
      have hDisjT := hf_post_iso t ht hNeParent
      rw [hSurfVertsMap, hSurfVertsMap, ← Finset.image_union, ← Finset.image_union]
      rw [Finset.disjoint_left] at hDisjT ⊢
      intro z' hz'_t hz'_S
      rcases Finset.mem_image.mp hz'_S with ⟨z, hz_S, rfl⟩
      exact hDisjT (hVertInParent hCarrSub hz'_t) hz_S
    · refine ⟨F f_pre, List.mem_map.mpr ⟨f_pre, hf_pre_mem, rfl⟩, ?_⟩
      intro t_plus ht_plus hNe
      obtain ⟨t, ht, _, hCarrSub⟩ := hParentTet t_plus ht_plus
      have hNeParent : (zhTetFinset t ∩ f_pre).Nonempty := by
        rcases hNe with ⟨x', hx'⟩
        rcases Finset.mem_inter.mp hx' with ⟨hx'1, hx'2⟩
        rcases Finset.mem_image.mp hx'2 with ⟨x, hx_f, rfl⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨hVertInParent hCarrSub hx'1, hx_f⟩⟩
      obtain ⟨hDisjT, hNoBdryT⟩ := hf_pre_iso t ht hNeParent
      refine ⟨?_, ?_⟩
      · rw [← Finset.image_sdiff X₀_ref C_star_ref hInjCS, hSurfVertsMap, hSurfVertsMap,
          ← Finset.image_union, ← Finset.image_union, ← Finset.image_union]
        rw [Finset.disjoint_left] at hDisjT ⊢
        intro z' hz'_t hz'_S
        rcases Finset.mem_image.mp hz'_S with ⟨z, hz_S, rfl⟩
        exact hDisjT (hVertInParent hCarrSub hz'_t) hz_S
      · intro v' hv' f_b' hfb' hv'_fb
        rcases (hBdryChar f_b').mp hfb' with ⟨f_b, hfb, hfbEq⟩
        have hfbEq' : f_b' = F f_b := hfbEq
        rw [hfbEq'] at hv'_fb
        rcases Finset.mem_image.mp hv'_fb with ⟨v, hv_fb, rfl⟩
        exact hNoBdryT v (hVertInParent hCarrSub hv') f_b hfb hv_fb
    · dsimp only at hRest ⊢
      rcases hRest with ⟨hRemNe, hPDneg, hPDpos, hPAleft, hPAright,
        hPermPre, hPermPost, hDisjDVerts,
        hRnegNe, hRposNe, hDisjR, hCardRneg, hCardRpos, hDisjBiR,
        hVRemA, hVRemD, hERemA, hERemD, hRnegIn, hRposIn,
        hI1Ne, hI2Ne, hDisjI, hDisjBiI, hCardI1, hCardI2,
        hVALR, hEALR, hDisjALR,
        hContGneg, hGneg01, hMapsGneg, hEssGneg,
        hContGpos, hGpos01, hMapsGpos, hEssGpos,
        hPuncNeg, hPuncPos⟩
      let postComps := (fc1SurfComps K X₀').filter
        (fun C' => C' ∉ (fc1SurfComps K X₀_ref).erase C_star_ref)
      let postComps_plus := (fc1SurfComps K_plus (F X₀')).filter
        (fun C' => C' ∉ (fc1SurfComps K_plus (F X₀_ref)).erase (F C_star_ref))
      have hPostCompsEq : postComps_plus = postComps.image F := by
        ext C''
        dsimp only [postComps_plus, postComps]
        rw [Finset.mem_filter, Finset.mem_image, hCompsX0', hCompsRef,
          ← Finset.image_erase hInjF, Finset.mem_image]
        constructor
        · rintro ⟨⟨C, hC, rfl⟩, hNotIn⟩
          refine ⟨C, Finset.mem_filter.mpr ⟨hC, fun hIn => hNotIn ?_⟩, rfl⟩
          exact Finset.mem_image_of_mem F hIn
        · rintro ⟨C, hC_filt, rfl⟩
          rcases Finset.mem_filter.mp hC_filt with ⟨hC, hNotIn⟩
          refine ⟨⟨C, hC, rfl⟩, ?_⟩
          intro hIn
          rcases Finset.mem_image.mp hIn with ⟨C₂, hIn₂, hEq⟩
          exact hNotIn (hInjF hEq ▸ hIn₂)
      have hPermPrePlus : List.Perm
          ((fc1SurfTris K_plus (F X₀_ref)).filter (fun f' => decide (f' ⊆ F C_star_ref)))
          (tris_rem.map F ++ (tris_A_left.map F ++ tris_A_right.map F)) := by
        have h1 : List.Perm
            ((fc1SurfTris K_plus (F X₀_ref)).filter (fun f' => decide (f' ⊆ F C_star_ref)))
            (((fc1SurfTris K X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))).map F) := by
          have hp := hPermRef.filter (fun f' => decide (f' ⊆ F C_star_ref))
          have hPred : ((fun f' : Finset (Fin K_plus.n) => decide (f' ⊆ F C_star_ref)) ∘ F) =
              (fun f : Finset (Fin K.n) => decide (f ⊆ C_star_ref)) := by
            funext f
            simp only [Function.comp, decide_eq_decide]
            exact Finset.image_subset_image_iff hInjCS
          rw [List.filter_map, hPred] at hp
          exact hp
        rw [← List.map_append, ← List.map_append]
        exact h1.trans (hPermPre.map F)
      have hPermPostPlus : List.Perm
          ((fc1SurfTris K_plus (F X₀')).filter
            (fun f' => decide (∃ C' ∈ postComps_plus, f' ⊆ C')))
          (tris_rem.map F ++ (tris_D_neg.map F ++ tris_D_pos.map F)) := by
        have h1 : List.Perm
            ((fc1SurfTris K_plus (F X₀')).filter
              (fun f' => decide (∃ C' ∈ postComps_plus, f' ⊆ C')))
            (((fc1SurfTris K X₀').filter
              (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))).map F) := by
          have hp := hPermX0'.filter (fun f' => decide (∃ C' ∈ postComps_plus, f' ⊆ C'))
          have hPred : ((fun f' : Finset (Fin K_plus.n) =>
              decide (∃ C' ∈ postComps_plus, f' ⊆ C')) ∘ F) =
              (fun f : Finset (Fin K.n) => decide (∃ C' ∈ postComps, f ⊆ C')) := by
            funext f
            simp only [Function.comp, decide_eq_decide]
            rw [hPostCompsEq]
            constructor
            · rintro ⟨C'', hC'', hsub⟩
              rcases Finset.mem_image.mp hC'' with ⟨C, hC, rfl⟩
              exact ⟨C, hC, (Finset.image_subset_image_iff hInjCS).mp hsub⟩
            · rintro ⟨C, hC, hsub⟩
              exact ⟨F C, Finset.mem_image_of_mem F hC, Finset.image_subset_image hsub⟩
          rw [List.filter_map, hPred] at hp
          exact hp
        rw [← List.map_append, ← List.map_append]
        exact h1.trans (hPermPost.map F)
      have hContEmbed : Continuous (fc1spgpEmbedCS K.n) :=
        LinearMap.continuous_of_finiteDimensional (fc1spgpEmbedCS K.n)
      have hContProj : Continuous (fc1spgpProjCS K.n) :=
        LinearMap.continuous_of_finiteDimensional (fc1spgpProjCS K.n)
      have hInjEmbed : Function.Injective (fc1spgpEmbedCS K.n) :=
        Function.LeftInverse.injective hSurfLaw.1
      have hLoopLift : ∀ (L_D : List (Finset (Fin K.n))) (γ : ℝ → (Fin K.n → ℝ)),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (surf2Carrier K.n tris_rem ∩ surf2Carrier K.n L_D) →
          ¬ IsZHNullhomotopicLoopIn (surf2Carrier K.n tris_rem) γ →
          ContinuousOn (fc1spgpEmbedCS K.n ∘ γ) (Set.Icc (0 : ℝ) 1) ∧
          (fc1spgpEmbedCS K.n ∘ γ) 0 = (fc1spgpEmbedCS K.n ∘ γ) 1 ∧
          Set.MapsTo (fc1spgpEmbedCS K.n ∘ γ) (Set.Icc (0 : ℝ) 1)
            (surf2Carrier K_plus.n (tris_rem.map F) ∩ surf2Carrier K_plus.n (L_D.map F)) ∧
          ¬ IsZHNullhomotopicLoopIn (surf2Carrier K_plus.n (tris_rem.map F))
            (fc1spgpEmbedCS K.n ∘ γ) := by
        intro L_D γ hC h01 hM hNotNull
        refine ⟨hContEmbed.comp_continuousOn hC, congrArg (fc1spgpEmbedCS K.n) h01, ?_, ?_⟩
        · intro t ht
          rcases hM ht with ⟨h1, h2⟩
          rw [Set.mem_inter_iff, hSurfCarrMap, hSurfCarrMap]
          exact ⟨⟨γ t, h1, rfl⟩, ⟨γ t, h2, rfl⟩⟩
        · rintro ⟨H', p₀', hp₀', hH'_cont, hH'_mem, hH'_per, hH'_ends⟩
          have hProjRem : ∀ w ∈ surf2Carrier K_plus.n (tris_rem.map F),
              fc1spgpProjCS K.n w ∈ surf2Carrier K.n tris_rem := by
            intro w hw
            rw [hSurfCarrMap] at hw
            rcases hw with ⟨z, hz, rfl⟩
            rw [hSurfLaw.1 z]
            exact hz
          refine hNotNull ⟨fc1spgpProjCS K.n ∘ H', fc1spgpProjCS K.n p₀',
            hProjRem p₀' hp₀', hContProj.comp_continuousOn hH'_cont,
            fun s hs t ht => hProjRem _ (hH'_mem s hs t ht),
            fun s hs => congrArg (fc1spgpProjCS K.n) (hH'_per s hs), ?_⟩
          intro t ht
          obtain ⟨he0, he1⟩ := hH'_ends t ht
          refine ⟨?_, congrArg (fc1spgpProjCS K.n) he1⟩
          simp only [Function.comp_apply, he0, hSurfLaw.1]
      have hPuncLift : ∀ (L_D : List (Finset (Fin K.n))),
          (∃ p₀ ∈ surf2Carrier K.n L_D \ surf2Carrier K.n tris_rem,
            ∃ r₀ : (Fin K.n → ℝ) → (Fin K.n → ℝ),
              ContinuousOn r₀ (surf2Carrier K.n L_D \ {p₀}) ∧
              Set.MapsTo r₀ (surf2Carrier K.n L_D \ {p₀})
                (surf2Carrier K.n tris_rem ∩ surf2Carrier K.n L_D) ∧
              (∀ w ∈ surf2Carrier K.n tris_rem ∩ surf2Carrier K.n L_D, r₀ w = w)) →
          ∃ p₀' ∈ surf2Carrier K_plus.n (L_D.map F) \ surf2Carrier K_plus.n (tris_rem.map F),
            ∃ r₀' : (Fin K_plus.n → ℝ) → (Fin K_plus.n → ℝ),
              ContinuousOn r₀' (surf2Carrier K_plus.n (L_D.map F) \ {p₀'}) ∧
              Set.MapsTo r₀' (surf2Carrier K_plus.n (L_D.map F) \ {p₀'})
                (surf2Carrier K_plus.n (tris_rem.map F) ∩ surf2Carrier K_plus.n (L_D.map F)) ∧
              (∀ w ∈ surf2Carrier K_plus.n (tris_rem.map F) ∩ surf2Carrier K_plus.n (L_D.map F),
                r₀' w = w) := by
        rintro L_D ⟨p₀, ⟨hp₀_D, hp₀_not_rem⟩, r₀, hr₀_cont, hr₀_maps, hr₀_id⟩
        let p₀' : Fin K_plus.n → ℝ := fc1spgpEmbedCS K.n p₀
        let r₀' : (Fin K_plus.n → ℝ) → (Fin K_plus.n → ℝ) :=
          fun w => fc1spgpEmbedCS K.n (r₀ (fc1spgpProjCS K.n w))
        have hp₀'_mem : p₀' ∈ surf2Carrier K_plus.n (L_D.map F) \
            surf2Carrier K_plus.n (tris_rem.map F) := by
          rw [Set.mem_sdiff, hSurfCarrMap, hSurfCarrMap]
          refine ⟨⟨p₀, hp₀_D, rfl⟩, ?_⟩
          rintro ⟨z, hz, hEq⟩
          exact hp₀_not_rem (hInjEmbed hEq ▸ hz)
        have hMapsProjPunc : Set.MapsTo (fc1spgpProjCS K.n)
            (surf2Carrier K_plus.n (L_D.map F) \ {p₀'})
            (surf2Carrier K.n L_D \ {p₀}) := by
          rintro w ⟨hw_D, hw_ne⟩
          have hw_retr : fc1spgpEmbedCS K.n (fc1spgpProjCS K.n w) = w :=
            hSurfRetrMap L_D w hw_D
          rw [hSurfCarrMap] at hw_D
          rcases hw_D with ⟨z, hz, hEq⟩
          have hProj_z : fc1spgpProjCS K.n w = z := by
            rw [← hEq, hSurfLaw.1 z]
          refine ⟨hProj_z ▸ hz, ?_⟩
          intro hEqP
          apply hw_ne
          rw [Set.mem_singleton_iff, ← hw_retr, hEqP]
        refine ⟨p₀', hp₀'_mem, r₀',
          hContEmbed.comp_continuousOn (hr₀_cont.comp hContProj.continuousOn hMapsProjPunc),
          ?_, ?_⟩
        · intro w hw
          rcases hr₀_maps (hMapsProjPunc hw) with ⟨h1, h2⟩
          rw [Set.mem_inter_iff, hSurfCarrMap, hSurfCarrMap]
          exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
        · rintro w ⟨hw_rem, hw_D⟩
          have hw_retr := hSurfRetrMap L_D w hw_D
          rw [hSurfCarrMap] at hw_rem hw_D
          rcases hw_rem with ⟨z₁, hz₁, hEq₁⟩
          rcases hw_D with ⟨z₂, hz₂, hEq₂⟩
          have hz₁' : fc1spgpProjCS K.n w ∈ surf2Carrier K.n tris_rem := by
            rw [← hEq₁, hSurfLaw.1]; exact hz₁
          have hz₂' : fc1spgpProjCS K.n w ∈ surf2Carrier K.n L_D := by
            rw [← hEq₂, hSurfLaw.1]; exact hz₂
          dsimp only [r₀']
          rw [hr₀_id _ ⟨hz₁', hz₂'⟩, hw_retr]
      obtain ⟨hLneg1, hLneg2, hLneg3, hLneg4⟩ :=
        hLoopLift tris_D_neg γ_neg hContGneg hGneg01 hMapsGneg hEssGneg
      obtain ⟨hLpos1, hLpos2, hLpos3, hLpos4⟩ :=
        hLoopLift tris_D_pos γ_pos hContGpos hGpos01 hMapsGpos hEssGpos
      refine ⟨fun h => hRemNe (List.map_eq_nil_iff.mp h),
        hSurfPatchMap tris_D_neg hPDneg,
        hSurfPatchMap tris_D_pos hPDpos,
        hSurfPatchMap tris_A_left hPAleft,
        hSurfPatchMap tris_A_right hPAright,
        hPermPrePlus, hPermPostPlus,
        ?_,
        hRnegNe.image F, hRposNe.image F, hDisjImgF R_neg R_pos hDisjR,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hI1Ne.image F, hI2Ne.image F, hDisjImgF I₁ I₂ hDisjI,
        ?_, ?_, ?_, ?_, ?_, ?_,
        hLneg1, hLneg2, hLneg3, hLneg4,
        hLpos1, hLpos2, hLpos3, hLpos4,
        hPuncLift tris_D_neg hPuncNeg,
        hPuncLift tris_D_pos hPuncPos⟩
      · rw [hSurfVertsMap, hSurfVertsMap]
        exact hDisjImgCS _ _ hDisjDVerts
      · rw [hBiUnionImg, hCardF, Finset.card_image_of_injective _ hInjF, hCardRneg]
      · rw [hBiUnionImg, hCardF, Finset.card_image_of_injective _ hInjF, hCardRpos]
      · rw [hBiUnionImg, hBiUnionImg]
        exact hDisjImgCS _ _ hDisjBiR
      · rw [← List.map_append, hSurfVertsMap, hSurfVertsMap,
          hInterF, hVRemA, ← Finset.image_union, hBiUnionImg]
      · rw [← List.map_append, hSurfVertsMap, hSurfVertsMap,
          hInterF, hVRemD, ← Finset.image_union, hBiUnionImg]
      · rw [← List.map_append, hSurfEdgesMap, hSurfEdgesMap,
          ← Finset.image_inter _ _ hInjF, hERemA, Finset.image_union]
      · rw [← List.map_append, hSurfEdgesMap, hSurfEdgesMap,
          ← Finset.image_inter _ _ hInjF, hERemD, Finset.image_union]
      · intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hSurfEdgesMap]
        exact Finset.mem_image_of_mem _ (hRnegIn e he)
      · intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [hSurfEdgesMap]
        exact Finset.mem_image_of_mem _ (hRposIn e he)
      · rw [hBiUnionImg, hBiUnionImg]
        exact hDisjImgCS _ _ hDisjBiI
      · rw [hBiUnionImg, hCardF, Finset.card_image_of_injective _ hInjF, hCardI1]
      · rw [hBiUnionImg, hCardF, Finset.card_image_of_injective _ hInjF, hCardI2]
      · rw [hSurfVertsMap, hSurfVertsMap, hInterF,
          hVALR, ← Finset.image_union, hBiUnionImg]
      · rw [hSurfEdgesMap, hSurfEdgesMap, ← Finset.image_inter _ _ hInjF,
          hEALR, Finset.image_union]
      · have hToFin : ∀ L : List (Finset (Fin K.n)), (L.map F).toFinset = L.toFinset.image F := by
          intro L; ext s'
          rw [List.mem_toFinset, Finset.mem_image]
          simp [List.mem_toFinset]
        rw [hToFin, hToFin]
        exact hDisjImgF _ _ hDisjALR
  intro hShellSpec W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K₁' ι_K₁' f_minus_K₁' X₀₁' σ_side₁' W_loop₁' ι_ref₁' X₀_ref₁' C_star_ref₁' M
    _hState₁ hSt₁' hFac₁' hDec₁'
  rcases hDec₁' with ⟨hd1, hd2, hd3, hd4,
    tris_rem₀, tris_A_left₀, tris_A_right₀, tris_D_neg₀, tris_D_pos₀,
    R_neg₀, R_pos₀, I₁₀, I₂₀, γ_neg₀, γ_pos₀,
    hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10,
    hByst₀, ⟨f_post₀, hf_post_Dneg, hf_post_iso₀⟩, hFpre₀, hRest₀⟩
  have hRef₁' : FC1SPGPRefSubdivPart K₁ X₀₁ C_star K₁' ι_ref₁' X₀_ref₁' C_star_ref₁' :=
    ⟨hd1, hd2, hd3, hd4, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10⟩
  have hf_post_mem_tris : f_post₀ ∈ fc1SurfTris K₁' X₀₁' := by
    have hPermPost₀ := hRest₀.2.2.2.2.2.2.1
    have hInRhs : f_post₀ ∈ tris_rem₀ ++ (tris_D_neg₀ ++ tris_D_pos₀) :=
      List.mem_append_right _ (List.mem_append_left _ hf_post_Dneg)
    exact (List.mem_filter.mp (hPermPost₀.mem_iff.mpr hInRhs)).1
  obtain ⟨hf_post_sub, hf_post_card⟩ :=
    Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_post_mem_tris).1)
  obtain ⟨a₀, b₀, _, ha₀b₀, _, _, hf_post_eq⟩ := Finset.card_eq_three.mp hf_post_card
  have ha₀_post : a₀ ∈ f_post₀ := by rw [hf_post_eq]; simp
  have hb₀_post : b₀ ∈ f_post₀ := by rw [hf_post_eq]; simp
  have ha₀X : a₀ ∈ X₀₁' := hf_post_sub ha₀_post
  have hb₀X : b₀ ∈ X₀₁' := hf_post_sub hb₀_post
  rcases hSt₁' with ⟨hs1_init, hs2_init, hs3_init, hs4_init, hs5_init, hs6_init,
    hs7_init, hs8_init, hs9_init, hs10_init, hs11_init, hs12_init, hs13_init,
    hs14_init, hSigZero_init, hs16_init, hs17_init, hTwoSide_init,
    hs19_init, hs20_init, hs21_init⟩
  have hSt₁'_full : IsFC1SliceState W₁₁ t₀ K₁' ι_K₁' f_minus_K₁' X₀₁' σ_side₁' W_loop₁' :=
    ⟨hs1_init, hs2_init, hs3_init, hs4_init, hs5_init, hs6_init,
     hs7_init, hs8_init, hs9_init, hs10_init, hs11_init, hs12_init, hs13_init,
     hs14_init, hSigZero_init, hs16_init, hs17_init, hTwoSide_init,
     hs19_init, hs20_init, hs21_init⟩
  obtain ⟨t_neg₀, ht_neg₀, hf_tneg₀, h_tneg_sig₀⟩ := (hTwoSide_init f_post₀ hf_post_mem_tris).1
  have ht_card4 : (zhTetFinset t_neg₀).card = 4 := hs1_init.2.2.1 t_neg₀ ht_neg₀
  have hDiffCard1 : (zhTetFinset t_neg₀ \ f_post₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset hf_tneg₀, ht_card4, hf_post_card]
  obtain ⟨u_neg₀, hu_eq⟩ := Finset.card_eq_one.mp hDiffCard1
  have hu_mem_diff : u_neg₀ ∈ zhTetFinset t_neg₀ \ f_post₀ := by rw [hu_eq]; simp
  have hu_in_t : u_neg₀ ∈ zhTetFinset t_neg₀ := (Finset.mem_sdiff.mp hu_mem_diff).1
  have hSigU₀ : σ_side₁' u_neg₀ = -1 := h_tneg_sig₀ u_neg₀ hu_mem_diff
  have hu_notX₀ : u_neg₀ ∉ X₀₁' := by
    intro hIn
    have h0 := (hSigZero_init u_neg₀).mpr hIn
    omega
  have hSubBase₀ : ({a₀, b₀, u_neg₀} : Finset (Fin K₁'.n)) ⊆ zhTetFinset t_neg₀ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hf_tneg₀ ha₀_post
    · exact hf_tneg₀ hb₀_post
    · exact hu_in_t
  have hAnc₀ : FC1SPGPPadAnchor K₁' X₀₁' σ_side₁' a₀ b₀ u_neg₀ :=
    ⟨ha₀b₀, ha₀X, hb₀X, hu_notX₀, hSigU₀, t_neg₀, ht_neg₀, hSubBase₀⟩
  have hPatch₀ : FC1SPGPAnchoredPatchPart K₁' X₀₁' X₀_ref₁' C_star_ref₁' a₀ b₀ :=
    ⟨hByst₀, tris_rem₀, tris_A_left₀, tris_A_right₀, tris_D_neg₀, tris_D_pos₀,
      R_neg₀, R_pos₀, I₁₀, I₂₀, γ_neg₀, γ_pos₀,
      ⟨f_post₀, hf_post_Dneg, ha₀_post, hb₀_post, hf_post_iso₀⟩,
      hFpre₀, hRest₀⟩
  have hInd : ∀ m : ℕ,
      ∃ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K X₀' : Finset (Fin K.n))
        (σ_side' : Fin K.n → ℤ)
        (W_loop' : List (Fin K.n))
        (ι_ref : (Fin K.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
        (X₀_ref C_star_ref : Finset (Fin K.n))
        (a b u_n : Fin K.n),
        IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' W_loop' ∧
        (∀ w : Fin K.n → ℝ, ι_K w = ι₁ (ι_ref w)) ∧
        FC1SPGPPadAnchor K X₀' σ_side' a b u_n ∧
        FC1SPGPRefSubdivPart K₁ X₀₁ C_star K ι_ref X₀_ref C_star_ref ∧
        FC1SPGPAnchoredPatchPart K X₀' X₀_ref C_star_ref a b ∧
        X₀'.card = X₀₁'.card ∧
        X₀_ref.card = X₀_ref₁'.card ∧
        (X₀' \ X₀_ref).card = (X₀₁' \ X₀_ref₁').card ∧
        (Finset.biUnion ((fc1SurfComps K X₀_ref).erase C_star_ref) id).card =
          (Finset.biUnion ((fc1SurfComps K₁' X₀_ref₁').erase C_star_ref₁') id).card ∧
        m ≤ (Finset.univ \ (X₀' ∪ X₀_ref)).card := by
    intro m
    induction m with
    | zero =>
      exact ⟨K₁', ι_K₁', f_minus_K₁', X₀₁', σ_side₁', W_loop₁', ι_ref₁',
        X₀_ref₁', C_star_ref₁', a₀, b₀, u_neg₀,
        hSt₁'_full, hFac₁', hAnc₀, hRef₁', hPatch₀,
        rfl, rfl, rfl, rfl, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨K, ι_K, f_minus_K, X₀', σ_side', W_loop', ι_ref, X₀_ref, C_star_ref,
        a, b, u_n, hSt, hFac, hAnc, hRef, hPatch,
        hC1, hC2, hC3, hC4, hLe⟩ := ih
      have hu_ref : u_n ∉ X₀_ref := by
        obtain ⟨_, _, _, _, _, t_b, ht_b, hSub_b⟩ := hAnc
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
          ⟨f_p, _, ha_p, _, hf_p_iso⟩, _, _⟩ := hPatch
        have hNe_b : (zhTetFinset t_b ∩ f_p).Nonempty :=
          ⟨a, Finset.mem_inter.mpr ⟨hSub_b (by simp), ha_p⟩⟩
        have hDisj_b := hf_p_iso t_b ht_b hNe_b
        intro hu_in_ref
        exact Finset.disjoint_left.mp hDisj_b (hSub_b (by simp))
          (Finset.mem_union_left _ (Finset.mem_union_left _ hu_in_ref))
      have hShell : IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K := by
        rcases hSt with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, _⟩
        exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
      have hBdryDisj : ∀ t ∈ K.tets, (zhTetFinset t ∩ X₀').Nonempty →
          ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
        intro t ht hNe
        exact (hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht hNe).2
      have hNoTetRef : ∀ t' ∈ K.tets, ¬ (zhTetFinset t' ⊆ X₀_ref) :=
        hRef.2.2.2.2.2.2.1
      have hSurfLaw := hS1 K.n
      obtain ⟨hShellPlus, hInjImgPi, hPiEmbed, hSimpEq, hNoTetRefPlus,
          hPermX0', hPermRef, hCompsX0', hCompsRef,
          hCard1, hCard2, hCard3, hCard4, hCardFree⟩ :=
        hS2 hShellSpec W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' a b u_n X₀_ref C_star_ref
          hShell hBdryDisj hAnc hu_ref hNoTetRef
      obtain ⟨hVertsX0', _, _, _, hClosedImpX0', _⟩ :=
        hSurfLaw.2.2.2 _ _ hPermX0'
      have hClosedX0'Plus :
          IsClosedCombSurf2 (fc1spgStellarTri K a b u_n).n
            (fc1SurfTris (fc1spgStellarTri K a b u_n) (X₀'.image Fin.castSucc)) :=
        hClosedImpX0' hSt.2.2.2.2.2.2.2.2.2.1
      have hVertsX0'Plus :
          surf2Verts (fc1spgStellarTri K a b u_n).n
            (fc1SurfTris (fc1spgStellarTri K a b u_n) (X₀'.image Fin.castSucc)) =
            X₀'.image Fin.castSucc := by
        change surf2Verts (K.n + 1) _ = _
        rw [hVertsX0', hSt.2.2.2.2.2.2.2.2.2.2.1]
      obtain ⟨hStPlus, hAncPlus⟩ :=
        hS3 hShellSpec W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' W_loop' a b u_n
          hSt hAnc hShellPlus hClosedX0'Plus hVertsX0'Plus hSimpEq hPermX0'
      have hRefPlus :=
        hS4 K₁ X₀₁ C_star K ι_ref X₀_ref C_star_ref a b u_n
          hRef hSurfLaw hInjImgPi hPiEmbed hNoTetRefPlus hPermRef hCompsRef
      have hPatchPlus :=
        hS5 hShellSpec W₁₁ t₀ K ι_K f_minus_K X₀' σ_side' X₀_ref C_star_ref a b u_n
          hShell hBdryDisj hAnc hPatch hSurfLaw hPermX0' hPermRef hCompsX0' hCompsRef
      refine ⟨fc1spgStellarTri K a b u_n,
        ι_K.comp (fc1spgPiStep a b u_n),
        f_minus_K.image Fin.castSucc,
        X₀'.image Fin.castSucc,
        Fin.snoc σ_side' (-1),
        W_loop'.map Fin.castSucc,
        ι_ref.comp (fc1spgPiStep a b u_n),
        X₀_ref.image Fin.castSucc,
        C_star_ref.image Fin.castSucc,
        Fin.castSucc a, Fin.castSucc b, Fin.last K.n,
        hStPlus,
        fun w => hFac (fc1spgPiStep a b u_n w),
        hAncPlus, hRefPlus, hPatchPlus,
        hCard1.trans hC1,
        hCard2.trans hC2,
        hCard3.trans hC3,
        hCard4.trans hC4,
        by
          change m + 1 ≤ (Finset.univ \ (X₀'.image Fin.castSucc ∪ X₀_ref.image Fin.castSucc)).card
          rw [hCardFree]
          exact Nat.succ_le_succ hLe⟩
  obtain ⟨K₂, ι_K₂, f_minus_K₂, X₀₂, σ_side₂, W_loop₂, ι_ref₂, X₀_ref₂, C_star_ref₂,
    _, _, _, hSt₂, hFac₂, _, hRef₂, hPatch₂, hC1, hC2, hC3, hC4, hLeM⟩ := hInd M
  rcases hRef₂ with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
  rcases hPatch₂ with ⟨hByst₂, tris_rem₂, tris_A_left₂, tris_A_right₂, tris_D_neg₂, tris_D_pos₂,
    R_neg₂, R_pos₂, I₁₂, I₂₂, γ_neg₂, γ_pos₂,
    ⟨f_post₂, hf_post₂_mem, _, _, hf_post₂_iso⟩, hFpre₂, hRest₂⟩
  exact ⟨K₂, ι_K₂, f_minus_K₂, X₀₂, σ_side₂, W_loop₂, ι_ref₂, X₀_ref₂, C_star_ref₂,
    hSt₂, hFac₂,
    ⟨r1, r2, r3, r4,
      tris_rem₂, tris_A_left₂, tris_A_right₂, tris_D_neg₂, tris_D_pos₂,
      R_neg₂, R_pos₂, I₁₂, I₂₂, γ_neg₂, γ_pos₂,
      r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      hByst₂, ⟨f_post₂, hf_post₂_mem, hf_post₂_iso⟩, hFpre₂, hRest₂⟩,
    hC1, hC2, hC3, hC4, hLeM⟩

