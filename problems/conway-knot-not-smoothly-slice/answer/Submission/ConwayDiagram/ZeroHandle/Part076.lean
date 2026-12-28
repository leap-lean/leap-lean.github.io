import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1sp_square_homeo_patch_and_bdry_links : FC1SPSquarePatchToolkit :=
by
  classical
  have hRect : ∀ (a₁ b₁ a₂ b₂ : ℝ) (F : Finset (ℝ × ℝ)),
      a₁ < b₁ → a₂ < b₂ →
      let R := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
      (R \ (F : Set (ℝ × ℝ))).Nonempty ∧
      IsPreconnected (R \ (F : Set (ℝ × ℝ))) := by
    let ψ1d : ℝ → ℝ → ℝ → ℝ := fun a b t => (a + b) / 2 + (b - a) / 2 * (t / (1 + |t|))
    have hDenomPos : ∀ t : ℝ, 0 < 1 + |t| := fun t => by linarith [abs_nonneg t]
    have hCont1d : ∀ a b : ℝ, Continuous (ψ1d a b) := fun a b =>
      continuous_const.add (continuous_const.mul
        (continuous_id.div (continuous_const.add continuous_abs) (fun t => ne_of_gt (hDenomPos t))))
    have hMem1d : ∀ a b : ℝ, a < b → ∀ t : ℝ, ψ1d a b t ∈ Set.Ioo a b := by
      intro a b hab t
      have hlo : -1 < t / (1 + |t|) :=
        (lt_div_iff₀ (hDenomPos t)).mpr (by linarith [neg_abs_le t])
      have hhi : t / (1 + |t|) < 1 :=
        (div_lt_iff₀ (hDenomPos t)).mpr (by linarith [le_abs_self t])
      have hpos : 0 < (b - a) / 2 := by linarith
      dsimp [ψ1d]
      exact ⟨by nlinarith, by nlinarith⟩
    have hInj1d : ∀ a b : ℝ, a < b → Function.Injective (ψ1d a b) := by
      intro a b hab t₁ t₂ hEq
      dsimp [ψ1d] at hEq
      have hba : (b - a) / 2 ≠ 0 := by linarith
      have hdiv : t₁ / (1 + |t₁|) = t₂ / (1 + |t₂|) :=
        mul_left_cancel₀ hba (by linarith)
      have habs : |t₁| / (1 + |t₁|) = |t₂| / (1 + |t₂|) := by
        simpa [abs_div, abs_of_pos (hDenomPos _)] using congrArg abs hdiv
      rw [div_eq_div_iff (ne_of_gt (hDenomPos t₁)) (ne_of_gt (hDenomPos t₂))] at habs
      have habs_eq : |t₁| = |t₂| := by nlinarith
      rw [habs_eq, div_left_inj' (ne_of_gt (hDenomPos t₂))] at hdiv
      exact hdiv
    have hSurj1d : ∀ a b : ℝ, a < b → ∀ x ∈ Set.Ioo a b, ∃ t : ℝ, ψ1d a b t = x := by
      intro a b hab x ⟨hax, hxb⟩
      have hba_pos : 0 < b - a := by linarith
      let u : ℝ := (2 * x - (a + b)) / (b - a)
      have hu_lo : -1 < u := (lt_div_iff₀ hba_pos).mpr (by linarith)
      have hu_hi : u < 1 := (div_lt_iff₀ hba_pos).mpr (by linarith)
      have hu_abs : |u| < 1 := abs_lt.mpr ⟨hu_lo, hu_hi⟩
      have h1u_pos : 0 < 1 - |u| := by linarith
      let t : ℝ := u / (1 - |u|)
      have ht_abs : |t| = |u| / (1 - |u|) := by
        dsimp [t]; rw [abs_div, abs_of_pos h1u_pos]
      have h1t : 1 + |t| = 1 / (1 - |u|) := by
        rw [ht_abs]; field_simp [ne_of_gt h1u_pos]; ring
      have hquo : t / (1 + |t|) = u := by
        dsimp [t]; rw [h1t]; field_simp [ne_of_gt h1u_pos]
      refine ⟨t, ?_⟩
      dsimp [ψ1d]
      rw [hquo]
      dsimp [u]
      field_simp [ne_of_gt hba_pos]
      ring
    intro a₁ b₁ a₂ b₂ F ha₁ ha₂
    let R : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    let U₀ : Set (ℝ × ℝ) := Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂
    let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (ψ1d a₁ b₁ q.1, ψ1d a₂ b₂ q.2)
    have hCont_Ψ : Continuous Ψ :=
      ((hCont1d a₁ b₁).comp continuous_fst).prodMk ((hCont1d a₂ b₂).comp continuous_snd)
    have hInj_Ψ : Function.Injective Ψ := fun q₁ q₂ h =>
      Prod.ext (hInj1d a₁ b₁ ha₁ (congrArg Prod.fst h))
               (hInj1d a₂ b₂ ha₂ (congrArg Prod.snd h))
    have hRange_Ψ : Set.range Ψ = U₀ := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨hMem1d a₁ b₁ ha₁ q.1, hMem1d a₂ b₂ ha₂ q.2⟩
      · rintro ⟨hp1, hp2⟩
        obtain ⟨t₁, ht₁⟩ := hSurj1d a₁ b₁ ha₁ p.1 hp1
        obtain ⟨t₂, ht₂⟩ := hSurj1d a₂ b₂ ha₂ p.2 hp2
        exact ⟨(t₁, t₂), Prod.ext ht₁ ht₂⟩
    have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have hrk : (1 : Cardinal) < Module.rank ℝ (ℝ × ℝ) := by
      rw [← Module.finrank_eq_rank, hfr]
      norm_num
    have hCount : (Ψ ⁻¹' (F : Set (ℝ × ℝ))).Countable :=
      F.countable_toSet.preimage hInj_Ψ
    have hConn_pre : IsConnected (Ψ ⁻¹' (F : Set (ℝ × ℝ)))ᶜ :=
      hCount.isConnected_compl_of_one_lt_rank hrk
    have hImg_eq : Ψ '' (Ψ ⁻¹' (F : Set (ℝ × ℝ)))ᶜ = U₀ \ (F : Set (ℝ × ℝ)) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [← hRange_Ψ]
        exact ⟨⟨q, rfl⟩, hq⟩
      · rintro ⟨hpU, hpF⟩
        rw [← hRange_Ψ] at hpU
        rcases hpU with ⟨q, rfl⟩
        exact ⟨q, hpF, rfl⟩
    have hConn_U0 : IsConnected (U₀ \ (F : Set (ℝ × ℝ))) := by
      rw [← hImg_eq]
      exact hConn_pre.image Ψ hCont_Ψ.continuousOn
    have hSub_UR : U₀ \ (F : Set (ℝ × ℝ)) ⊆ R \ (F : Set (ℝ × ℝ)) :=
      fun p ⟨⟨hp1, hp2⟩, hpF⟩ =>
        ⟨⟨Set.Ioo_subset_Icc_self hp1, Set.Ioo_subset_Icc_self hp2⟩, hpF⟩
    have hCl_U0 : closure U₀ = R := by
      dsimp [U₀, R]
      rw [closure_prod_eq, closure_Ioo (ne_of_lt ha₁), closure_Ioo (ne_of_lt ha₂)]
    have hOpen_Fc : IsOpen ((F : Set (ℝ × ℝ))ᶜ) := F.finite_toSet.isClosed.isOpen_compl
    have hSub_cl : R \ (F : Set (ℝ × ℝ)) ⊆ closure (U₀ \ (F : Set (ℝ × ℝ))) := by
      change R ∩ (F : Set (ℝ × ℝ))ᶜ ⊆ closure (U₀ ∩ (F : Set (ℝ × ℝ))ᶜ)
      rw [← hCl_U0]
      exact hOpen_Fc.closure_inter
    exact ⟨hConn_U0.nonempty.mono hSub_UR,
      hConn_U0.isPreconnected.subset_closure hSub_UR hSub_cl⟩

  have hNonEmbed : ∀ (N : ℕ) (f : Finset (Fin N)), f.card = 3 →
      (∀ g : (Fin N → ℝ) → ℝ,
        ContinuousOn g (zhSimplexCarrier N f) → ¬ Set.InjOn g (zhSimplexCarrier N f)) ∧
      (∀ g : (Fin N → ℝ) → ℝ × ℝ,
        ContinuousOn g (zhSimplexCarrier N f) →
        Set.MapsTo g (zhSimplexCarrier N f) {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} →
        ¬ Set.InjOn g (zhSimplexCarrier N f)) := by
    let R_half : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)
    have h0half : (0 : ℝ) < 1 / 2 := by norm_num
    have hNoInjReal : ∀ (F₀ : Finset (ℝ × ℝ)) (h : ℝ × ℝ → ℝ),
        ContinuousOn h (R_half \ (F₀ : Set (ℝ × ℝ))) →
        ¬ Set.InjOn h (R_half \ (F₀ : Set (ℝ × ℝ))) := by
      intro F₀ h hCont hInj
      let S : Set (ℝ × ℝ) := R_half \ (F₀ : Set (ℝ × ℝ))
      obtain ⟨z₁, hz₁⟩ := (hRect 0 (1 / 2) 0 (1 / 2) F₀ h0half h0half).1
      obtain ⟨z₂, hz₂_raw⟩ := (hRect 0 (1 / 2) 0 (1 / 2) (insert z₁ F₀) h0half h0half).1
      obtain ⟨z₃, hz₃_raw⟩ :=
        (hRect 0 (1 / 2) 0 (1 / 2) (insert z₂ (insert z₁ F₀)) h0half h0half).1
      have hz₁_S : z₁ ∈ S := hz₁
      have hz₂_S : z₂ ∈ S :=
        ⟨hz₂_raw.1, fun hmem => hz₂_raw.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmem))⟩
      have hz₂_ne1 : z₂ ≠ z₁ := fun hEq => hz₂_raw.2 (by simp [hEq])
      have hz₃_S : z₃ ∈ S :=
        ⟨hz₃_raw.1, fun hmem => hz₃_raw.2
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)))⟩
      have hz₃_ne2 : z₃ ≠ z₂ := fun hEq => hz₃_raw.2 (by simp [hEq])
      have hz₃_ne1 : z₃ ≠ z₁ := fun hEq => hz₃_raw.2 (by simp [hEq])
      have h_ord12 : ∃ a ∈ S, ∃ b ∈ S, h a < h b ∧ z₃ ≠ a ∧ z₃ ≠ b := by
        rcases lt_trichotomy (h z₁) (h z₂) with hlt | heq | hgt
        · exact ⟨z₁, hz₁_S, z₂, hz₂_S, hlt, hz₃_ne1, hz₃_ne2⟩
        · exact absurd (hInj hz₁_S hz₂_S heq) hz₂_ne1.symm
        · exact ⟨z₂, hz₂_S, z₁, hz₁_S, hgt, hz₃_ne2, hz₃_ne1⟩
      obtain ⟨a, ha_S, b, hb_S, hab_lt, hz₃_nea, hz₃_neb⟩ := h_ord12
      have h_ord3 : ∃ q_lo ∈ S, ∃ q_mid ∈ S, ∃ q_hi ∈ S,
          h q_lo < h q_mid ∧ h q_mid < h q_hi := by
        rcases lt_trichotomy (h z₃) (h a) with hza | hza_eq | haz
        · exact ⟨z₃, hz₃_S, a, ha_S, b, hb_S, hza, hab_lt⟩
        · exact absurd (hInj hz₃_S ha_S hza_eq) hz₃_nea
        · rcases lt_trichotomy (h z₃) (h b) with hzb | hzb_eq | hbz
          · exact ⟨a, ha_S, z₃, hz₃_S, b, hb_S, haz, hzb⟩
          · exact absurd (hInj hz₃_S hb_S hzb_eq) hz₃_neb
          · exact ⟨a, ha_S, b, hb_S, z₃, hz₃_S, hab_lt, hbz⟩
      obtain ⟨q_lo, hq_lo, q_mid, hq_mid, q_hi, hq_hi, hlt1, hlt2⟩ := h_ord3
      have hlo_ne : q_lo ≠ q_mid := fun hEq => by rw [hEq] at hlt1; linarith
      have hhi_ne : q_hi ≠ q_mid := fun hEq => by rw [hEq] at hlt2; linarith
      have hSetEq : R_half \ ((insert q_mid F₀ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = S \ {q_mid} := by
        ext z
        simp only [S, Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      have hPre_punc : IsPreconnected (S \ {q_mid}) := by
        rw [← hSetEq]
        exact (hRect 0 (1 / 2) 0 (1 / 2) (insert q_mid F₀) h0half h0half).2
      have hPre_img : IsPreconnected (h '' (S \ {q_mid})) :=
        hPre_punc.image h (hCont.mono Set.sdiff_subset)
      have hMem_Icc : h q_mid ∈ Set.Icc (h q_lo) (h q_hi) := ⟨le_of_lt hlt1, le_of_lt hlt2⟩
      have hSub_Icc : Set.Icc (h q_lo) (h q_hi) ⊆ h '' (S \ {q_mid}) :=
        hPre_img.Icc_subset
          (Set.mem_image_of_mem h ⟨hq_lo, hlo_ne⟩)
          (Set.mem_image_of_mem h ⟨hq_hi, hhi_ne⟩)
      rcases hSub_Icc hMem_Icc with ⟨w, ⟨hw_S, hw_ne⟩, hw_eq⟩
      exact hw_ne (hInj hw_S hq_mid hw_eq)
    intro N f hf
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hf
    let stdE : Fin N → (Fin N → ℝ) := fun k => Pi.single k (1 : ℝ)
    have hStdE_nn : ∀ k i : Fin N, 0 ≤ stdE k i := by
      intro k i; dsimp [stdE]; by_cases h : i = k <;> simp [h]
    have hStdE_sum : ∀ k : Fin N, ∑ i : Fin N, stdE k i = 1 := by
      intro k
      dsimp [stdE]
      rw [Finset.sum_eq_single k (fun i _ hi => Pi.single_eq_of_ne hi 1)
        (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
    let ι : ℝ × ℝ → (Fin N → ℝ) := fun p =>
      (1 - p.1 - p.2) • stdE a + p.1 • stdE b + p.2 • stdE c
    have hCont_ι : Continuous ι := by
      have hc1 : Continuous (fun p : ℝ × ℝ => 1 - p.1 - p.2) :=
        (continuous_const.sub continuous_fst).sub continuous_snd
      have hc2 : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
      have hc3 : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
      exact ((hc1.smul (continuous_const (y := stdE a))).add
        (hc2.smul (continuous_const (y := stdE b)))).add
        (hc3.smul (continuous_const (y := stdE c)))
    have hInj_ι : Function.Injective ι := by
      intro p₁ p₂ hEq
      have hb_eq : ι p₁ b = ι p₂ b := congrFun hEq b
      have hc_eq : ι p₁ c = ι p₂ c := congrFun hEq c
      simp only [ι, stdE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hab.symm, hac.symm, hbc, hbc.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hb_eq hc_eq
      exact Prod.ext hb_eq hc_eq
    have hMaps_ι : Set.MapsTo ι R_half (zhSimplexCarrier N {a, b, c}) := by
      rintro p ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [ι, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (add_nonneg (mul_nonneg (by linarith) (hStdE_nn a i)) (mul_nonneg hp1_lo (hStdE_nn b i)))
          (mul_nonneg hp2_lo (hStdE_nn c i))
      · simp only [ι, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hStdE_sum]
        ring
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [ι, stdE, hi.1, hi.2.1, hi.2.2]
    refine ⟨?_, ?_⟩
    · intro g hCont_g hInj_g
      have hCont_comp : ContinuousOn (g ∘ ι) (R_half \ ((∅ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) :=
        (hCont_g.comp hCont_ι.continuousOn hMaps_ι).mono Set.sdiff_subset
      have hInj_comp : Set.InjOn (g ∘ ι) (R_half \ ((∅ : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) :=
        fun p₁ hp₁ p₂ hp₂ hEq => hInj_ι (hInj_g (hMaps_ι hp₁.1) (hMaps_ι hp₂.1) hEq)
      exact hNoInjReal ∅ (g ∘ ι) hCont_comp hInj_comp
    · intro g hCont_g hMaps_g hInj_g
      let h : ℝ × ℝ → ℝ × ℝ := g ∘ ι
      have hCont_h : ContinuousOn h R_half := hCont_g.comp hCont_ι.continuousOn hMaps_ι
      have hInj_h : Set.InjOn h R_half :=
        fun p₁ hp₁ p₂ hp₂ hEq => hInj_ι (hInj_g (hMaps_ι hp₁) (hMaps_ι hp₂) hEq)
      let C₄ : Finset (ℝ × ℝ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}
      let F₄ : Finset (ℝ × ℝ) := C₄.biUnion (fun q =>
        if hq : ∃ p ∈ R_half, h p = q then {Classical.choose hq} else ∅)
      let S' : Set (ℝ × ℝ) := R_half \ (F₄ : Set (ℝ × ℝ))
      obtain ⟨⟨p₀, hp₀⟩, hPre_S'⟩ := hRect 0 (1 / 2) 0 (1 / 2) F₄ h0half h0half
      have hp₀_S' : p₀ ∈ S' := hp₀
      have hSignConst : ∀ k : ℝ × ℝ → ℝ,
          ContinuousOn k S' → (∀ p ∈ S', k p ≠ 0) →
          ∀ p₁ ∈ S', ∀ p₂ ∈ S', ¬ (k p₁ < 0 ∧ 0 < k p₂) := by
        intro k hCk hNe0 p₁ hp₁ p₂ hp₂ ⟨hneg, hpos⟩
        have hPre_k : IsPreconnected (k '' S') := hPre_S'.image k hCk
        have h0_mem : (0 : ℝ) ∈ k '' S' :=
          hPre_k.Icc_subset (Set.mem_image_of_mem k hp₁) (Set.mem_image_of_mem k hp₂)
            ⟨le_of_lt hneg, le_of_lt hpos⟩
        rcases h0_mem with ⟨z, hz, hkz⟩
        exact hNe0 z hz hkz
      have hMax1 : ∀ p ∈ S', max (|(h p).1|) (|(h p).2|) = 1 :=
        fun p hp => hMaps_g (hMaps_ι hp.1)
      have hNotC4 : ∀ p ∈ S', h p ∉ C₄ := by
        intro p hp hmemC
        have hex : ∃ p' ∈ R_half, h p' = h p := ⟨p, hp.1, rfl⟩
        have hspec := Classical.choose_spec hex
        have hp_eq : p = Classical.choose hex := hInj_h hp.1 hspec.1 hspec.2.symm
        apply hp.2
        rw [Finset.mem_coe, Finset.mem_biUnion]
        refine ⟨h p, hmemC, ?_⟩
        simp only [hex, ↓reduceDIte]
        exact Finset.mem_singleton.mpr hp_eq
      have hDiffNe0 : ∀ p ∈ S', |(h p).1| - |(h p).2| ≠ 0 := by
        intro p hp hsub
        have habs_eq : |(h p).1| = |(h p).2| := sub_eq_zero.mp hsub
        have hm1 : max (|(h p).1|) (|(h p).2|) = 1 := hMax1 p hp
        rw [habs_eq, max_self] at hm1
        have h1_abs : |(h p).1| = 1 := habs_eq.trans hm1
        have h1_cases : (h p).1 = 1 ∨ (h p).1 = -1 := abs_eq (by norm_num) |>.mp h1_abs
        have h2_cases : (h p).2 = 1 ∨ (h p).2 = -1 := abs_eq (by norm_num) |>.mp hm1
        apply hNotC4 p hp
        rcases h1_cases with hx | hx <;> rcases h2_cases with hy | hy <;>
          simp [C₄, Prod.ext_iff, hx, hy]
      let δ_fn : ℝ × ℝ → ℝ := fun p => |(h p).1| - |(h p).2|
      have hCont_h_S' : ContinuousOn h S' := hCont_h.mono Set.sdiff_subset
      have hCont_δ : ContinuousOn δ_fn S' :=
        (continuous_abs.comp_continuousOn (continuous_fst.comp_continuousOn hCont_h_S')).sub
          (continuous_abs.comp_continuousOn (continuous_snd.comp_continuousOn hCont_h_S'))
      rcases lt_or_gt_of_ne (hDiffNe0 p₀ hp₀_S') with hδ_neg | hδ_pos
      · have hAllNeg : ∀ p ∈ S', δ_fn p < 0 := by
          intro p hp
          rcases lt_or_gt_of_ne (hDiffNe0 p hp) with hlt | hgt
          · exact hlt
          · exfalso; exact hSignConst δ_fn hCont_δ hDiffNe0 p₀ hp₀_S' p hp ⟨hδ_neg, hgt⟩
        have hAbs2_eq1 : ∀ p ∈ S', |(h p).2| = 1 := by
          intro p hp
          have hlt : |(h p).1| < |(h p).2| := sub_lt_zero.mp (hAllNeg p hp)
          have hm := hMax1 p hp
          rwa [max_eq_right (le_of_lt hlt)] at hm
        have h2_ne0 : ∀ p ∈ S', (h p).2 ≠ 0 := by
          intro p hp h0; have := hAbs2_eq1 p hp; rw [h0, abs_zero] at this; norm_num at this
        have h2_const : ∀ p ∈ S', (h p).2 = (h p₀).2 := by
          intro p hp
          have h1 := abs_eq (by norm_num) |>.mp (hAbs2_eq1 p hp)
          have h0 := abs_eq (by norm_num) |>.mp (hAbs2_eq1 p₀ hp₀_S')
          rcases h1 with hp_pos | hp_neg <;> rcases h0 with h0_pos | h0_neg
          · rw [hp_pos, h0_pos]
          · exfalso
            exact hSignConst (fun z => (h z).2) (continuous_snd.comp_continuousOn hCont_h_S')
              h2_ne0 p₀ hp₀_S' p hp ⟨by linarith, by linarith⟩
          · exfalso
            exact hSignConst (fun z => (h z).2) (continuous_snd.comp_continuousOn hCont_h_S')
              h2_ne0 p hp p₀ hp₀_S' ⟨by linarith, by linarith⟩
          · rw [hp_neg, h0_neg]
        refine hNoInjReal F₄ (fun p => (h p).1) (continuous_fst.comp_continuousOn hCont_h_S') ?_
        intro p₁ hp₁ p₂ hp₂ hEq1
        exact hInj_h hp₁.1 hp₂.1 (Prod.ext hEq1 ((h2_const p₁ hp₁).trans (h2_const p₂ hp₂).symm))
      · have hAllPos : ∀ p ∈ S', 0 < δ_fn p := by
          intro p hp
          rcases lt_or_gt_of_ne (hDiffNe0 p hp) with hlt | hgt
          · exfalso; exact hSignConst δ_fn hCont_δ hDiffNe0 p hp p₀ hp₀_S' ⟨hlt, hδ_pos⟩
          · exact hgt
        have hAbs1_eq1 : ∀ p ∈ S', |(h p).1| = 1 := by
          intro p hp
          have hlt : |(h p).2| < |(h p).1| := sub_pos.mp (hAllPos p hp)
          have hm := hMax1 p hp
          rwa [max_eq_left (le_of_lt hlt)] at hm
        have h1_ne0 : ∀ p ∈ S', (h p).1 ≠ 0 := by
          intro p hp h0; have := hAbs1_eq1 p hp; rw [h0, abs_zero] at this; norm_num at this
        have h1_const : ∀ p ∈ S', (h p).1 = (h p₀).1 := by
          intro p hp
          have h1 := abs_eq (by norm_num) |>.mp (hAbs1_eq1 p hp)
          have h0 := abs_eq (by norm_num) |>.mp (hAbs1_eq1 p₀ hp₀_S')
          rcases h1 with hp_pos | hp_neg <;> rcases h0 with h0_pos | h0_neg
          · rw [hp_pos, h0_pos]
          · exfalso
            exact hSignConst (fun z => (h z).1) (continuous_fst.comp_continuousOn hCont_h_S')
              h1_ne0 p₀ hp₀_S' p hp ⟨by linarith, by linarith⟩
          · exfalso
            exact hSignConst (fun z => (h z).1) (continuous_fst.comp_continuousOn hCont_h_S')
              h1_ne0 p hp p₀ hp₀_S' ⟨by linarith, by linarith⟩
          · rw [hp_neg, h0_neg]
        refine hNoInjReal F₄ (fun p => (h p).2) (continuous_snd.comp_continuousOn hCont_h_S') ?_
        intro p₁ hp₁ p₂ hp₂ hEq2
        exact hInj_h hp₁.1 hp₂.1 (Prod.ext ((h1_const p₁ hp₁).trans (h1_const p₂ hp₂).symm) hEq2)

  have hPatchMain : ∀ (N : ℕ) (tris_amb tris : List (Finset (Fin N)))
      (φ : (Fin N → ℝ) → ℝ × ℝ) (ψ : ℝ × ℝ → (Fin N → ℝ)),
      IsClosedCombSurf2 N tris_amb →
      tris.Nodup →
      (∀ f ∈ tris, f ∈ tris_amb) →
      (surf2BdryEdges N tris).Nonempty →
      ContinuousOn φ (surf2Carrier N tris) →
      ContinuousOn ψ (closedSquare2 1) →
      Set.MapsTo φ (surf2Carrier N tris) (closedSquare2 1) →
      Set.MapsTo ψ (closedSquare2 1) (surf2Carrier N tris) →
      (∀ w ∈ surf2Carrier N tris, ψ (φ w) = w) →
      (∀ p ∈ closedSquare2 1, φ (ψ p) = p) →
      IsFC1SContractiblePatch N tris ∧
      (∀ v ∈ surf2Verts N tris,
        let lkSub := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkSubV := Finset.univ.filter (fun u => ∃ s ∈ lkSub, u ∈ s)
        IsSimpleGraphConn lkSubV lkSub) ∧
      (∀ v ∈ Finset.biUnion (surf2BdryEdges N tris) id,
        ((surf2BdryEdges N tris).filter (fun e => v ∈ e)).card = 2) ∧
      (Finset.biUnion (surf2BdryEdges N tris) id).card = (surf2BdryEdges N tris).card := by
    intro N tris_amb tris φ ψ hClosedAmb hNodup hSubAmb hBdryNe
      hCont_φ hCont_ψ hMaps_φ hMaps_ψ hLeft hRight
    obtain ⟨_, hAmb_nodup, hAmb_card3, hAmb_edge2, hAmb_lk⟩ := hClosedAmb
    have hCard3 : ∀ f ∈ tris, f.card = 3 := fun f hf => hAmb_card3 f (hSubAmb f hf)
    let stdE : Fin N → (Fin N → ℝ) := fun k => Pi.single k (1 : ℝ)
    have hStdE_nn : ∀ k i : Fin N, 0 ≤ stdE k i := by
      intro k i; dsimp [stdE]; by_cases h : i = k <;> simp [h]
    have hStdE_sum : ∀ k : Fin N, ∑ i : Fin N, stdE k i = 1 := by
      intro k
      dsimp [stdE]
      rw [Finset.sum_eq_single k (fun i _ hi => Pi.single_eq_of_ne hi 1)
        (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same]

    have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
        (∀ x y, R x y → R y x) → ∀ {x y}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro α R hSym x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hSym _ _ hbc) ih

    have hClosed_simp : ∀ s : Finset (Fin N), IsClosed (simplexCarrier N s) := by
      intro s
      have hEq : simplexCarrier N s =
          ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
           {w : Fin N → ℝ | ∑ i : Fin N, w i = 1}) ∩
          (⋂ i : Fin N, if i ∈ s then Set.univ else {w : Fin N → ℝ | w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h2⟩, fun i => ?_⟩
          by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, h3 i hi]
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, h2, fun i hi => ?_⟩
          have h3i := h3 i
          simp [hi] at h3i
          exact h3i
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simp [hi]; exact isClosed_eq (continuous_apply i) continuous_const

    have hClosed_surf : ∀ L : List (Finset (Fin N)), IsClosed (surf2Carrier N L) := by
      intro L
      induction L with
      | nil =>
        have hEmpty : surf2Carrier N [] = ∅ := by ext w; simp [surf2Carrier]
        rw [hEmpty]; exact isClosed_empty
      | cons f tl ih =>
        have hCons : surf2Carrier N (f :: tl) = simplexCarrier N f ∪ surf2Carrier N tl := by
          ext w; simp [surf2Carrier]
        rw [hCons]; exact (hClosed_simp f).union ih

    have hSq_eq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext p
      change (|p.1| ≤ 1 ∧ |p.2| ≤ 1) ↔ (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1)
      simp only [abs_le]
    have hPre_sq : IsPreconnected (closedSquare2 1) := by
      rw [hSq_eq]
      exact ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
    have hImg_ψ : ψ '' closedSquare2 1 = surf2Carrier N tris := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hMaps_ψ hp
      · intro hw; exact ⟨φ w, hMaps_φ hw, hLeft w hw⟩
    have hPre_carr : IsPreconnected (surf2Carrier N tris) := by
      rw [← hImg_ψ]
      exact hPre_sq.image ψ hCont_ψ

    have hSingle_mem : ∀ (v : Fin N) (s : Finset (Fin N)),
        v ∈ s → stdE v ∈ simplexCarrier N s := by
      intro v s hv
      refine ⟨fun i => hStdE_nn v i, hStdE_sum v,
        fun i hi => Pi.single_eq_of_ne (fun h => hi (by rwa [h])) 1⟩

    have hSingle_vert : ∀ v ∈ surf2Verts N tris, stdE v ∈ surf2Carrier N tris := by
      intro v hv
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨f, hf, hvf⟩
      exact ⟨f, hf, hSingle_mem v f hvf⟩

    have hTris_ne : tris ≠ [] := by
      intro hNil
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by simp [closedSquare2]
      have hw := hMaps_ψ h00
      simp [surf2Carrier, hNil] at hw

    have hEdge_len : ∀ e ∈ surf2Edges N tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2 := by
      intro e he
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨he2, f₀, hf₀, hef₀⟩
      let P : Finset (Fin N) → Bool := fun f => decide (e ⊆ f)
      have hmem0 : f₀ ∈ tris.filter P := List.mem_filter.mpr ⟨hf₀, decide_eq_true hef₀⟩
      have hge1 : 1 ≤ (tris.filter P).length := List.length_pos_of_mem hmem0
      have he_amb : e ∈ surf2Edges N tris_amb := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨he2, f₀, hSubAmb f₀ hf₀, hef₀⟩
      have hamb2 : (tris_amb.filter P).length = 2 := hAmb_edge2 e he_amb
      have hle2 : (tris.filter P).length ≤ (tris_amb.filter P).length := by
        rw [← List.toFinset_card_of_nodup (hNodup.filter P),
            ← List.toFinset_card_of_nodup (hAmb_nodup.filter P)]
        refine Finset.card_le_card (fun g hg => ?_)
        rw [List.mem_toFinset, List.mem_filter] at hg ⊢
        exact ⟨hSubAmb g hg.1, hg.2⟩
      dsimp only [P] at hge1 hamb2 hle2
      omega

    have hVertConn : IsSimpleGraphConn (surf2Verts N tris) tris := by
      obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil tris hTris_ne
      have hf₀_ne : f₀.Nonempty := Finset.card_pos.mp (by rw [hCard3 f₀ hf₀]; omega)
      obtain ⟨u₀, hu₀⟩ := hf₀_ne
      have hu₀_V : u₀ ∈ surf2Verts N tris := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f₀, hf₀, hu₀⟩
      let R_v : Fin N → Fin N → Prop := fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c
      have hR_sym : ∀ a b, R_v a b → R_v b a := fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩
      have hAllReach : ∀ v ∈ surf2Verts N tris, Relation.ReflTransGen R_v u₀ v := by
        let P_v : Finset (Fin N) → Bool :=
          fun f => decide (∀ x ∈ f, Relation.ReflTransGen R_v u₀ x)
        let L₀ := tris.filter (fun f => P_v f)
        let L₁ := tris.filter (fun f => !P_v f)
        have hSub_union : surf2Carrier N tris ⊆ surf2Carrier N L₀ ∪ surf2Carrier N L₁ := by
          rintro w ⟨f, hf, hwf⟩
          by_cases hP : P_v f = true
          · exact Or.inl ⟨f, List.mem_filter.mpr ⟨hf, hP⟩, hwf⟩
          · exact Or.inr ⟨f, List.mem_filter.mpr ⟨hf, by simp [hP]⟩, hwf⟩
        have hDisj_L : surf2Carrier N tris ∩ (surf2Carrier N L₀ ∩ surf2Carrier N L₁) = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro _ ⟨f_a, hfa, hwa⟩ ⟨f_b, hfb, hwb⟩
          obtain ⟨hfa_tris, hfa_P⟩ := List.mem_filter.mp hfa
          obtain ⟨hfb_tris, hfb_nP⟩ := List.mem_filter.mp hfb
          have hAll_fa : ∀ x ∈ f_a, Relation.ReflTransGen R_v u₀ x := of_decide_eq_true hfa_P
          have hNotAll_fb : ¬ (∀ x ∈ f_b, Relation.ReflTransGen R_v u₀ x) := by
            intro hall; dsimp only [P_v] at hfb_nP; rw [decide_eq_true hall] at hfb_nP; contradiction
          have hex_nz : ∃ i : Fin N, w i ≠ 0 := by
            by_contra hAll0
            have hZero : ∀ i : Fin N, w i = 0 :=
              fun i => Classical.not_not.mp fun h => hAll0 ⟨i, h⟩
            have hsum := hwa.2.1
            simp [hZero] at hsum
          rcases hex_nz with ⟨i, hwi⟩
          have hi_a : i ∈ f_a := by by_contra hni; exact hwi (hwa.2.2 i hni)
          have hi_b : i ∈ f_b := by by_contra hni; exact hwi (hwb.2.2 i hni)
          have hReach_i : Relation.ReflTransGen R_v u₀ i := hAll_fa i hi_a
          exact hNotAll_fb (fun y hy => Relation.ReflTransGen.tail hReach_i ⟨f_b, hfb_tris, hi_b, hy⟩)
        have hf₀_L0 : f₀ ∈ L₀ := by
          refine List.mem_filter.mpr ⟨hf₀, decide_eq_true (fun x hx => ?_)⟩
          exact Relation.ReflTransGen.single ⟨f₀, hf₀, hu₀, hx⟩
        have hu₀_L0 : stdE u₀ ∈ surf2Carrier N L₀ := ⟨f₀, hf₀_L0, hSingle_mem u₀ f₀ hu₀⟩
        have hu₀_carr : stdE u₀ ∈ surf2Carrier N tris := hSingle_vert u₀ hu₀_V
        have hOr := (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_carr)
          (surf2Carrier N L₀) (surf2Carrier N L₁) (hClosed_surf L₀) (hClosed_surf L₁)
          hSub_union hDisj_L
        have hSub_L0 : surf2Carrier N tris ⊆ surf2Carrier N L₀ := by
          rcases hOr with hL0 | hL1
          · exact hL0
          · exfalso
            have hmem : stdE u₀ ∈
                surf2Carrier N tris ∩ (surf2Carrier N L₀ ∩ surf2Carrier N L₁) :=
              ⟨hu₀_carr, hu₀_L0, hL1 hu₀_carr⟩
            rw [hDisj_L] at hmem
            exact hmem
        intro v hv
        rcases hSub_L0 (hSingle_vert v hv) with ⟨f_a, hfa, hv_fa⟩
        have hv_in_fa : v ∈ f_a := by
          by_contra hni
          have h0 := hv_fa.2.2 v hni
          simp [stdE] at h0
        exact (of_decide_eq_true (List.mem_filter.mp hfa).2) v hv_in_fa
      exact ⟨⟨u₀, hu₀_V⟩, fun u hu v hv =>
        Relation.ReflTransGen.trans (hSymmRTG hR_sym (hAllReach u hu)) (hAllReach v hv)⟩

    have hDualConn : ∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
        Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₁ f₂ := by
      let DualStep : Finset (Fin N) → Finset (Fin N) → Prop :=
        fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2
      let V_pts : Set (Fin N → ℝ) := {w | ∃ v : Fin N, w = stdE v}
      let F_sq : Finset (ℝ × ℝ) := (surf2Verts N tris).image (fun v => φ (stdE v))
      let S_punc : Set (Fin N → ℝ) := surf2Carrier N tris \ V_pts
      have hImg_punc : ψ '' (closedSquare2 1 \ (F_sq : Set (ℝ × ℝ))) = S_punc := by
        ext w
        constructor
        · rintro ⟨p, ⟨hp_sq, hp_notF⟩, rfl⟩
          refine ⟨hMaps_ψ hp_sq, ?_⟩
          rintro ⟨v, hEq⟩
          rcases hMaps_ψ hp_sq with ⟨f, hf, hwf⟩
          have hv_f : v ∈ f := by
            by_contra hni
            have h0 := hwf.2.2 v hni
            rw [hEq] at h0
            simp [stdE] at h0
          have hv_V : v ∈ surf2Verts N tris := by
            simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f, hf, hv_f⟩
          apply hp_notF
          rw [Finset.mem_coe]
          have hp_eq : φ (stdE v) = p := by rw [← hEq, hRight p hp_sq]
          rw [← hp_eq]
          exact Finset.mem_image_of_mem _ hv_V
        · rintro ⟨hw_carr, hw_notV⟩
          refine ⟨φ w, ⟨hMaps_φ hw_carr, ?_⟩, hLeft w hw_carr⟩
          intro hmem
          rw [Finset.mem_coe, Finset.mem_image] at hmem
          rcases hmem with ⟨v, hv_V, hφ_eq⟩
          apply hw_notV
          refine ⟨v, ?_⟩
          calc w = ψ (φ w) := (hLeft w hw_carr).symm
            _ = ψ (φ (stdE v)) := by rw [hφ_eq]
            _ = stdE v := hLeft _ (hSingle_vert v hv_V)
      have hPre_punc : IsPreconnected S_punc := by
        rw [← hImg_punc]
        have hPre_sq_punc : IsPreconnected (closedSquare2 1 \ (F_sq : Set (ℝ × ℝ))) := by
          rw [hSq_eq]
          exact (hRect (-1) 1 (-1) 1 F_sq (by norm_num) (by norm_num)).2
        exact hPre_sq_punc.image ψ (hCont_ψ.mono Set.sdiff_subset)
      have hBaryMem : ∀ g ∈ tris, ∃ b_g : Fin N → ℝ, b_g ∈ simplexCarrier N g ∧ b_g ∈ S_punc := by
        intro g hg
        obtain ⟨a, b, c, hab, hac, hbc, hEqg⟩ := Finset.card_eq_three.mp (hCard3 g hg)
        let b_g : Fin N → ℝ :=
          (1 / 3 : ℝ) • stdE a + (1 / 3 : ℝ) • stdE b + (1 / 3 : ℝ) • stdE c
        have hb_simp : b_g ∈ simplexCarrier N g := by
          rw [hEqg]
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · simp only [b_g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg
              (add_nonneg (mul_nonneg (by norm_num) (hStdE_nn a i))
                (mul_nonneg (by norm_num) (hStdE_nn b i)))
              (mul_nonneg (by norm_num) (hStdE_nn c i))
          · simp only [b_g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hStdE_sum]
            norm_num
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [b_g, stdE, hi.1, hi.2.1, hi.2.2]
        have hb_notV : b_g ∉ V_pts := by
          rintro ⟨v, hv_eq⟩
          have hv1 : b_g v = 1 := by rw [hv_eq]; simp [stdE]
          have hv_le : b_g v ≤ 1 / 3 := by
            simp only [b_g, stdE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            by_cases hva : v = a
            · subst hva; simp [hab, hac]
            · by_cases hvb : v = b
              · subst hvb; simp [hva, hbc]
              · by_cases hvc : v = c
                · subst hvc; simp [hva, hvb]
                · simp [hva, hvb, hvc]
          linarith
        exact ⟨b_g, hb_simp, ⟨g, hg, hb_simp⟩, hb_notV⟩
      intro f₁ hf₁ f₂ hf₂
      let P_d : Finset (Fin N) → Bool := fun g => decide (Relation.ReflTransGen DualStep f₁ g)
      let D₀ := tris.filter (fun g => P_d g)
      let D₁ := tris.filter (fun g => !P_d g)
      have hSub_D : S_punc ⊆ surf2Carrier N D₀ ∪ surf2Carrier N D₁ := by
        rintro w ⟨⟨g, hg, hwg⟩, _⟩
        by_cases hP : P_d g = true
        · exact Or.inl ⟨g, List.mem_filter.mpr ⟨hg, hP⟩, hwg⟩
        · exact Or.inr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hP]⟩, hwg⟩
      have hDisj_D : S_punc ∩ (surf2Carrier N D₀ ∩ surf2Carrier N D₁) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, hw_notV⟩ ⟨g₀, hg₀, hwg₀⟩ ⟨g₁, hg₁, hwg₁⟩
        obtain ⟨hg₀_tris, hg₀_P⟩ := List.mem_filter.mp hg₀
        obtain ⟨hg₁_tris, hg₁_nP⟩ := List.mem_filter.mp hg₁
        have hReach_g0 : Relation.ReflTransGen DualStep f₁ g₀ := of_decide_eq_true hg₀_P
        have hNotReach_g1 : ¬ Relation.ReflTransGen DualStep f₁ g₁ := by
          intro hr; dsimp only [P_d] at hg₁_nP; rw [decide_eq_true hr] at hg₁_nP; contradiction
        let supp : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => 0 < w i)
        have hsupp_sub : supp ⊆ g₀ ∩ g₁ := by
          intro i hi
          have hpos : 0 < w i := (Finset.mem_filter.mp hi).2
          have hne : w i ≠ 0 := ne_of_gt hpos
          exact Finset.mem_inter.mpr
            ⟨by by_contra hni; exact hne (hwg₀.2.2 i hni),
             by by_contra hni; exact hne (hwg₁.2.2 i hni)⟩
        have hsum_supp : ∑ i ∈ supp, w i = 1 := by
          calc ∑ i ∈ supp, w i
              = ∑ i : Fin N, w i := by
                  refine Finset.sum_subset (Finset.subset_univ supp) (fun i _ hi_not => ?_)
                  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
                  exact le_antisymm hi_not (hwg₀.1 i)
            _ = 1 := hwg₀.2.1
        have hsupp_ne : supp.Nonempty := by
          by_contra hEmp
          rw [Finset.not_nonempty_iff_eq_empty] at hEmp
          rw [hEmp, Finset.sum_empty] at hsum_supp
          norm_num at hsum_supp
        have hsupp_ge2 : 2 ≤ supp.card := by
          have hpos_card : 1 ≤ supp.card := Finset.card_pos.mpr hsupp_ne
          by_contra hlt2
          have hcard1 : supp.card = 1 := by omega
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
          have hw_v1 : w v = 1 := by simpa [hv_eq] using hsum_supp
          have hw_eq_single : w = stdE v := by
            funext i
            by_cases hiv : i = v
            · subst hiv; simp [stdE, hw_v1]
            · have hi_not : i ∉ supp := by simp [hv_eq, hiv]
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
              simpa [stdE, hiv] using le_antisymm hi_not (hwg₀.1 i)
          exact hw_notV ⟨v, hw_eq_single⟩
        have hinter_ge2 : 2 ≤ (g₀ ∩ g₁).card := le_trans hsupp_ge2 (Finset.card_le_card hsupp_sub)
        have hinter_le3 : (g₀ ∩ g₁).card ≤ 3 := by
          calc (g₀ ∩ g₁).card ≤ g₀.card := Finset.card_le_card Finset.inter_subset_left
            _ = 3 := hCard3 g₀ hg₀_tris
        rcases (show (g₀ ∩ g₁).card = 2 ∨ (g₀ ∩ g₁).card = 3 by omega) with hc2 | hc3
        · exact hNotReach_g1 (Relation.ReflTransGen.tail hReach_g0 ⟨hg₀_tris, hg₁_tris, hc2⟩)
        · have heq0 : g₀ ∩ g₁ = g₀ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (by rw [hc3, hCard3 g₀ hg₀_tris])
          have heq1 : g₀ ∩ g₁ = g₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [hc3, hCard3 g₁ hg₁_tris])
          have hg01 : g₀ = g₁ := heq0.symm.trans heq1
          exact hNotReach_g1 (hg01 ▸ hReach_g0)
      obtain ⟨b₁, hb₁_simp, hb₁_punc⟩ := hBaryMem f₁ hf₁
      have hf₁_D0 : f₁ ∈ D₀ := List.mem_filter.mpr ⟨hf₁, decide_eq_true .refl⟩
      have hOr := (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_punc)
        (surf2Carrier N D₀) (surf2Carrier N D₁) (hClosed_surf D₀) (hClosed_surf D₁)
        hSub_D hDisj_D
      have hSub_D0 : S_punc ⊆ surf2Carrier N D₀ := by
        rcases hOr with h0 | h1
        · exact h0
        · exfalso
          have hmem : b₁ ∈ S_punc ∩ (surf2Carrier N D₀ ∩ surf2Carrier N D₁) :=
            ⟨hb₁_punc, ⟨f₁, hf₁_D0, hb₁_simp⟩, h1 hb₁_punc⟩
          rw [hDisj_D] at hmem
          exact hmem
      change Relation.ReflTransGen DualStep f₁ f₂
      by_contra hNot2
      obtain ⟨b₂, hb₂_simp, hb₂_punc⟩ := hBaryMem f₂ hf₂
      have hf₂_D1 : f₂ ∈ D₁ := List.mem_filter.mpr ⟨hf₂, by simp [P_d, hNot2]⟩
      have hmem2 : b₂ ∈ S_punc ∩ (surf2Carrier N D₀ ∩ surf2Carrier N D₁) :=
        ⟨hb₂_punc, hSub_D0 hb₂_punc, ⟨f₂, hf₂_D1, hb₂_simp⟩⟩
      rw [hDisj_D] at hmem2
      exact hmem2

    have hPatch : IsFC1SContractiblePatch N tris :=
      ⟨hTris_ne, hNodup, hCard3, hEdge_len, hBdryNe, hVertConn, hDualConn,
       φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft, hRight⟩

    have hLinkConn : ∀ v ∈ surf2Verts N tris,
        let lkSub := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkSubV := Finset.univ.filter (fun u => ∃ s ∈ lkSub, u ∈ s)
        IsSimpleGraphConn lkSubV lkSub := by
      intro v hv
      have hv_ex : ∃ f₀ ∈ tris, v ∈ f₀ := by
        simpa [surf2Verts] using hv
      rcases hv_ex with ⟨f₀, hf₀, hvf₀⟩
      let tris_v := tris.filter (fun f => decide (v ∈ f))
      let lkSub := tris_v.map (fun f => f \ {v})
      let lkSubV := Finset.univ.filter (fun u => ∃ s ∈ lkSub, u ∈ s)
      have hSdiff2 : ∀ f ∈ tris_v, (f \ {v}).card = 2 := by
        intro f hf
        obtain ⟨hf_tris, hvf_dec⟩ := List.mem_filter.mp hf
        have hvf : v ∈ f := of_decide_eq_true hvf_dec
        rw [← Finset.erase_eq, Finset.card_erase_of_mem hvf, hCard3 f hf_tris]
      have hf₀_v : f₀ ∈ tris_v := List.mem_filter.mpr ⟨hf₀, decide_eq_true hvf₀⟩
      have hf₀_ne : (f₀ \ {v}).Nonempty := Finset.card_pos.mp (by rw [hSdiff2 f₀ hf₀_v]; omega)
      obtain ⟨u₀, hu₀_f0⟩ := hf₀_ne
      have hu₀_lkV : u₀ ∈ lkSubV := by
        simp only [lkSubV, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f₀ \ {v}, List.mem_map.mpr ⟨f₀, hf₀_v, rfl⟩, hu₀_f0⟩
      let R_lk : Fin N → Fin N → Prop := fun a b => ∃ s ∈ lkSub, a ∈ s ∧ b ∈ s
      have hRlk_sym : ∀ a b, R_lk a b → R_lk b a := fun a b ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
      let P_lk : Finset (Fin N) → Bool :=
        fun f => decide (∀ x ∈ f \ {v}, Relation.ReflTransGen R_lk u₀ x)
      let T₀ := tris_v.filter (fun f => P_lk f)
      let T₁ := tris_v.filter (fun f => !P_lk f)
      let e_v : Fin N → ℝ := stdE v
      have he_v_carr : e_v ∈ surf2Carrier N tris := hSingle_vert v hv
      let U_v : Set (Fin N → ℝ) := {w ∈ surf2Carrier N tris | 0 < w v}
      let K₀ : Set (Fin N → ℝ) := surf2Carrier N T₀
      let K₁ : Set (Fin N → ℝ) := surf2Carrier N T₁
      have hUv_sub : U_v ⊆ K₀ ∪ K₁ := by
        rintro w ⟨⟨f, hf, hwf⟩, hwv_pos⟩
        have hvf : v ∈ f := by
          by_contra hni; linarith [hwf.2.2 v hni]
        have hf_v : f ∈ tris_v := List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩
        by_cases hP : P_lk f = true
        · exact Or.inl ⟨f, List.mem_filter.mpr ⟨hf_v, hP⟩, hwf⟩
        · exact Or.inr ⟨f, List.mem_filter.mpr ⟨hf_v, by simp [hP]⟩, hwf⟩
      have hDisj_Uv : (U_v \ {e_v}) ∩ (K₀ ∩ K₁) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, hw_ne⟩ ⟨g₀, hg₀, hwg₀⟩ ⟨g₁, hg₁, hwg₁⟩
        obtain ⟨hg₀_v, hg₀_P⟩ := List.mem_filter.mp hg₀
        obtain ⟨hg₁_v, hg₁_nP⟩ := List.mem_filter.mp hg₁
        have hAll0 : ∀ x ∈ g₀ \ {v}, Relation.ReflTransGen R_lk u₀ x := of_decide_eq_true hg₀_P
        have hNotAll1 : ¬ (∀ x ∈ g₁ \ {v}, Relation.ReflTransGen R_lk u₀ x) := by
          intro hall; dsimp only [P_lk] at hg₁_nP; rw [decide_eq_true hall] at hg₁_nP; contradiction
        have hex_other : ∃ i : Fin N, i ≠ v ∧ w i ≠ 0 := by
          by_contra hAllZero
          have hZero : ∀ i : Fin N, i ≠ v → w i = 0 :=
            fun i hiv => Classical.not_not.mp fun h => hAllZero ⟨i, hiv, h⟩
          have hwv1 : w v = 1 := by
            have hsum := hwg₀.2.1
            rw [Finset.sum_eq_single v (fun i _ hi => hZero i hi)
              (fun hnv => absurd (Finset.mem_univ v) hnv)] at hsum
            exact hsum
          apply hw_ne
          funext i
          by_cases hiv : i = v
          · subst hiv; simp [e_v, stdE, hwv1]
          · simp [e_v, stdE, hiv, hZero i hiv]
        rcases hex_other with ⟨i, hiv, hwi⟩
        have hi_0 : i ∈ g₀ \ {v} := Finset.mem_sdiff.mpr
          ⟨by by_contra hni; exact hwi (hwg₀.2.2 i hni), Finset.notMem_singleton.mpr hiv⟩
        have hi_1 : i ∈ g₁ \ {v} := Finset.mem_sdiff.mpr
          ⟨by by_contra hni; exact hwi (hwg₁.2.2 i hni), Finset.notMem_singleton.mpr hiv⟩
        have hReach_i : Relation.ReflTransGen R_lk u₀ i := hAll0 i hi_0
        have hs1_mem : g₁ \ {v} ∈ lkSub := List.mem_map.mpr ⟨g₁, hg₁_v, rfl⟩
        exact hNotAll1 (fun y hy => Relation.ReflTransGen.tail hReach_i ⟨g₁ \ {v}, hs1_mem, hi_1, hy⟩)
      let p₀ : ℝ × ℝ := φ e_v
      have hp₀_sq : p₀ ∈ closedSquare2 1 := hMaps_φ he_v_carr
      have hψp₀ : ψ p₀ = e_v := hLeft e_v he_v_carr
      have hCont_ψv : ContinuousOn (fun p : ℝ × ℝ => (ψ p) v) (closedSquare2 1) :=
        (continuous_apply v).comp_continuousOn hCont_ψ
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.continuousOn_iff.mp hCont_ψv p₀ hp₀_sq (1 / 2) (by norm_num)
      let r : ℝ := min (δ / 2) (1 / 2)
      have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
      have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      rcases abs_le.mp hp₀_sq.1 with ⟨hp0_1a, hp0_1b⟩
      rcases abs_le.mp hp₀_sq.2 with ⟨hp0_2a, hp0_2b⟩
      let a₁ : ℝ := max (-1) (p₀.1 - r)
      let b₁ : ℝ := min 1 (p₀.1 + r)
      let a₂ : ℝ := max (-1) (p₀.2 - r)
      let b₂ : ℝ := min 1 (p₀.2 + r)
      have ha₁b₁ : a₁ < b₁ :=
        max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
      have ha₂b₂ : a₂ < b₂ :=
        max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
      let R₀ : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
      let W : Set (Fin N → ℝ) := ψ '' (R₀ \ (({p₀} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))
      have hR₀_sub_sq : R₀ ⊆ closedSquare2 1 := by
        rintro p ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        exact ⟨abs_le.mpr ⟨le_trans (le_max_left _ _) h1a, le_trans h1b (min_le_left _ _)⟩,
               abs_le.mpr ⟨le_trans (le_max_left _ _) h2a, le_trans h2b (min_le_left _ _)⟩⟩
      have hW_sub_Uv : W ⊆ U_v \ {e_v} := by
        rintro w ⟨p, ⟨hp_R0, hp_ne⟩, rfl⟩
        have hp_sq : p ∈ closedSquare2 1 := hR₀_sub_sq hp_R0
        have hdist_le : dist p p₀ ≤ r := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          rcases hp_R0 with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
          exact max_le
            (abs_le.mpr ⟨by linarith [le_max_right (-1) (p₀.1 - r)],
                         by linarith [min_le_right 1 (p₀.1 + r)]⟩)
            (abs_le.mpr ⟨by linarith [le_max_right (-1) (p₀.2 - r)],
                         by linarith [min_le_right 1 (p₀.2 + r)]⟩)
        have hclose : dist ((ψ p) v) ((ψ p₀) v) < 1 / 2 :=
          hδ_ball p hp_sq (lt_of_le_of_lt hdist_le hr_lt_δ)
        rw [hψp₀, Real.dist_eq] at hclose
        have hev1 : e_v v = 1 := by simp [e_v, stdE]
        rw [hev1] at hclose
        have hwv_pos : 0 < (ψ p) v := by linarith [(abs_lt.mp hclose).1]
        refine ⟨⟨hMaps_ψ hp_sq, hwv_pos⟩, ?_⟩
        intro hEq
        apply hp_ne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        calc p = φ (ψ p) := (hRight p hp_sq).symm
          _ = φ e_v := by rw [hEq]
          _ = p₀ := rfl
      have hPre_W : IsPreconnected W :=
        ((hRect a₁ b₁ a₂ b₂ {p₀} ha₁b₁ ha₂b₂).2).image ψ
          (hCont_ψ.mono (Set.sdiff_subset.trans hR₀_sub_sq))
      have hRayHit : ∀ f ∈ tris_v, (W ∩ simplexCarrier N f).Nonempty := by
        intro f hf_v
        obtain ⟨hf_tris, hvf_dec⟩ := List.mem_filter.mp hf_v
        have hvf : v ∈ f := of_decide_eq_true hvf_dec
        obtain ⟨x, hx_sdiff⟩ := Finset.card_pos.mp (by rw [hSdiff2 f hf_v]; omega)
        obtain ⟨hxf, hxv_s⟩ := Finset.mem_sdiff.mp hx_sdiff
        have hxv : x ≠ v := Finset.notMem_singleton.mp hxv_s
        let γ : ℝ → (Fin N → ℝ) := fun t => (1 - t) • e_v + t • stdE x
        have hCont_γ : Continuous γ := by
          have hc1 : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
          have hc2 : Continuous (fun t : ℝ => t) := continuous_id
          exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
        have hγ_simp : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ simplexCarrier N f := by
          rintro t ⟨ht0, ht1⟩
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg
              (mul_nonneg (by linarith) (hStdE_nn v i))
              (mul_nonneg ht0 (hStdE_nn x i))
          · simp only [γ, e_v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hStdE_sum]
            ring
          · have hiv : i ≠ v := fun h => hi (by rwa [h])
            have hix : i ≠ x := fun h => hi (by rwa [h])
            simp [γ, e_v, stdE, hiv, hix]
        have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (surf2Carrier N tris) :=
          fun t ht => ⟨f, hf_tris, hγ_simp t ht⟩
        have hCont_φγ : ContinuousOn (φ ∘ γ) (Set.Icc (0 : ℝ) 1) :=
          hCont_φ.comp hCont_γ.continuousOn hMaps_γ
        have hγ0 : γ 0 = e_v := by funext i; simp [γ]
        obtain ⟨η, hη_pos, hη_ball⟩ :=
          Metric.continuousOn_iff.mp hCont_φγ 0 ⟨le_rfl, zero_le_one⟩ r hr_pos
        let t₁ : ℝ := min (η / 2) (1 / 2)
        have ht₁_pos : 0 < t₁ := lt_min (by linarith) (by norm_num)
        have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt ht₁_pos, le_trans (min_le_right _ _) (by norm_num)⟩
        have ht₁_dist : dist t₁ 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hp_close : dist (φ (γ t₁)) p₀ < r := by
          simpa [Function.comp, hγ0, p₀] using hη_ball t₁ ht₁_mem ht₁_dist
        let p_f := φ (γ t₁)
        have hp_sq : p_f ∈ closedSquare2 1 := hMaps_φ (hMaps_γ ht₁_mem)
        rcases abs_le.mp hp_sq.1 with ⟨hpf1a, hpf1b⟩
        rcases abs_le.mp hp_sq.2 with ⟨hpf2a, hpf2b⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp_close
        rcases abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hp_close) with ⟨hd1a, hd1b⟩
        rcases abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hp_close) with ⟨hd2a, hd2b⟩
        have hp_R0 : p_f ∈ R₀ :=
          ⟨⟨max_le hpf1a (by linarith), le_min hpf1b (by linarith)⟩,
           ⟨max_le hpf2a (by linarith), le_min hpf2b (by linarith)⟩⟩
        have hγt_ne : γ t₁ ≠ e_v := by
          intro hEq
          have hx_val : γ t₁ x = e_v x := congrFun hEq x
          simp [γ, e_v, stdE, hxv] at hx_val
          linarith
        have hp_ne : p_f ∉ (({p₀} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff]
          intro hEq
          apply hγt_ne
          calc γ t₁ = ψ p_f := (hLeft (γ t₁) (hMaps_γ ht₁_mem)).symm
            _ = ψ p₀ := by rw [hEq]
            _ = e_v := hψp₀
        exact ⟨γ t₁, ⟨p_f, ⟨hp_R0, hp_ne⟩, hLeft (γ t₁) (hMaps_γ ht₁_mem)⟩, hγ_simp t₁ ht₁_mem⟩
      have hf₀_T0 : f₀ ∈ T₀ := by
        refine List.mem_filter.mpr ⟨hf₀_v, decide_eq_true (fun x hx => ?_)⟩
        exact Relation.ReflTransGen.single ⟨f₀ \ {v}, List.mem_map.mpr ⟨f₀, hf₀_v, rfl⟩, hu₀_f0, hx⟩
      have hW_sub_K : W ⊆ K₀ ∪ K₁ := fun w hw => hUv_sub (hW_sub_Uv hw).1
      have hDisj_W : W ∩ (K₀ ∩ K₁) = ∅ :=
        Set.eq_empty_of_subset_empty ((Set.inter_subset_inter_left _ hW_sub_Uv).trans hDisj_Uv.subset)
      have hOr_W := (isPreconnected_iff_subset_of_disjoint_closed.mp hPre_W)
        K₀ K₁ (hClosed_surf T₀) (hClosed_surf T₁) hW_sub_K hDisj_W
      have hW_sub_K0 : W ⊆ K₀ := by
        rcases hOr_W with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨w₀, hw₀_W, hw₀_f0⟩ := hRayHit f₀ hf₀_v
          have hmem : w₀ ∈ W ∩ (K₀ ∩ K₁) := ⟨hw₀_W, ⟨f₀, hf₀_T0, hw₀_f0⟩, h1 hw₀_W⟩
          rw [hDisj_W] at hmem
          exact hmem
      have hAllLk : ∀ u ∈ lkSubV, Relation.ReflTransGen R_lk u₀ u := by
        intro u hu
        simp only [lkSubV, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨s, hs_lk, hus⟩
        rcases List.mem_map.mp hs_lk with ⟨f, hf_v, rfl⟩
        by_cases hP : P_lk f = true
        · exact (of_decide_eq_true hP) u hus
        · exfalso
          have hf_T1 : f ∈ T₁ := List.mem_filter.mpr ⟨hf_v, by simp [hP]⟩
          obtain ⟨w₁, hw₁_W, hw₁_f⟩ := hRayHit f hf_v
          have hmem : w₁ ∈ W ∩ (K₀ ∩ K₁) := ⟨hw₁_W, hW_sub_K0 hw₁_W, ⟨f, hf_T1, hw₁_f⟩⟩
          rw [hDisj_W] at hmem
          exact hmem
      exact ⟨⟨u₀, hu₀_lkV⟩, fun x hx y hy =>
        Relation.ReflTransGen.trans (hSymmRTG hRlk_sym (hAllLk x hx)) (hAllLk y hy)⟩

    have hSpanTree : ∀ (V : Finset (Fin N)) (S : Finset (Finset (Fin N))),
        V.Nonempty →
        (∀ s ∈ S, s.card = 2 ∧ s ⊆ V) →
        (∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen (fun a b => ∃ s ∈ S, a ∈ s ∧ b ∈ s) x y) →
        V.card ≤ S.card + 1 := by
      intro V S ⟨x₀, hx₀⟩ hS_edges hConnS
      have hStepAux : ∀ (k : ℕ) (A : Finset (Fin N)) (T : Finset (Finset (Fin N))),
          (V \ A).card = k → A ⊆ V → x₀ ∈ A → T ⊆ S → (∀ s ∈ T, s ⊆ A) →
          A.card ≤ T.card + 1 → V.card ≤ S.card + 1 := by
        intro k
        induction k with
        | zero =>
          intro A T hk hAV _ hTS _ hAT
          have hVA_emp : V \ A = ∅ := Finset.card_eq_zero.mp hk
          have hV_sub_A : V ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hVA_emp
          have hVEqA : V = A := Finset.Subset.antisymm hV_sub_A hAV
          have hTS_card : T.card ≤ S.card := Finset.card_le_card hTS
          rw [hVEqA]
          omega
        | succ k ih =>
          intro A T hk hAV hx₀A hTS hTA hAT
          obtain ⟨y, hy_diff⟩ := Finset.card_pos.mp (by rw [hk]; omega)
          obtain ⟨hyV, hy_notA⟩ := Finset.mem_sdiff.mp hy_diff
          have hCross : ∀ {z : Fin N},
              Relation.ReflTransGen (fun a b => ∃ s ∈ S, a ∈ s ∧ b ∈ s) x₀ z →
              z ∉ A → ∃ a ∈ A, ∃ b, b ∉ A ∧ ∃ s₀ ∈ S, a ∈ s₀ ∧ b ∈ s₀ := by
            intro z hxz
            induction hxz with
            | refl => intro hnot; exact absurd hx₀A hnot
            | @tail b_mid z_end _ hstep ihp =>
              intro hz_notA
              rcases hstep with ⟨s₀, hs₀, hc_s, hz_s⟩
              by_cases hcA : b_mid ∈ A
              · exact ⟨b_mid, hcA, z_end, hz_notA, s₀, hs₀, hc_s, hz_s⟩
              · exact ihp hcA
          obtain ⟨a, haA, b, hb_notA, s₀, hs₀S, ha_s₀, hb_s₀⟩ :=
            hCross (hConnS x₀ hx₀ y hyV) hy_notA
          obtain ⟨hs₀_card2, hs₀_subV⟩ := hS_edges s₀ hs₀S
          have hbV : b ∈ V := hs₀_subV hb_s₀
          have hab_ne : a ≠ b := fun hEq => hb_notA (hEq ▸ haA)
          have hs₀_eq : s₀ = {a, b} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact ha_s₀
              · exact (Finset.mem_singleton.mp hz') ▸ hb_s₀
            · rw [hs₀_card2, Finset.card_pair hab_ne]
          have hs₀_notT : s₀ ∉ T := fun hsT => hb_notA (hTA s₀ hsT hb_s₀)
          let A' : Finset (Fin N) := insert b A
          let T' : Finset (Finset (Fin N)) := insert s₀ T
          have hDiffEq : V \ A' = (V \ A).erase b := by
            ext z; simp only [A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          have hb_diff : b ∈ V \ A := Finset.mem_sdiff.mpr ⟨hbV, hb_notA⟩
          have hk' : (V \ A').card = k := by
            rw [hDiffEq, Finset.card_erase_of_mem hb_diff, hk]; omega
          refine ih A' T' hk'
            (Finset.insert_subset_iff.mpr ⟨hbV, hAV⟩)
            (Finset.mem_insert_of_mem hx₀A)
            (Finset.insert_subset_iff.mpr ⟨hs₀S, hTS⟩)
            ?_ ?_
          · intro s hs
            rcases Finset.mem_insert.mp hs with rfl | hsT
            · rw [hs₀_eq]
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_insert_of_mem haA
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_self b A
            · exact (hTA s hsT).trans (Finset.subset_insert b A)
          · rw [Finset.card_insert_of_notMem hb_notA, Finset.card_insert_of_notMem hs₀_notT]
            omega
      exact hStepAux (V \ {x₀}).card {x₀} ∅ rfl
        (Finset.singleton_subset_iff.mpr hx₀) (Finset.mem_singleton_self x₀)
        (Finset.empty_subset S) (by simp) (by simp)

    let B : Finset (Finset (Fin N)) := surf2BdryEdges N tris
    let V_bdry : Finset (Fin N) := Finset.biUnion B id
    have hBdryDeg2 : ∀ v ∈ V_bdry, (B.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv_bdry
      obtain ⟨e₀, he₀_B, hve₀⟩ := Finset.mem_biUnion.mp hv_bdry
      have he₀_E : e₀ ∈ surf2Edges N tris := (Finset.mem_filter.mp he₀_B).1
      have hv_V : v ∈ surf2Verts N tris := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₀_E
        rcases he₀_E with ⟨_, f₀, hf₀, he₀f₀⟩
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f₀, hf₀, he₀f₀ hve₀⟩
      have hv_Vamb : v ∈ surf2Verts N tris_amb := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_V ⊢
        rcases hv_V with ⟨f₀, hf₀, hvf₀⟩
        exact ⟨f₀, hSubAmb f₀ hf₀, hvf₀⟩
      let tris_v := tris.filter (fun f => decide (v ∈ f))
      let lkSub := tris_v.map (fun f => f \ {v})
      let lkSubV := Finset.univ.filter (fun u => ∃ s ∈ lkSub, u ∈ s)
      let tris_amb_v := tris_amb.filter (fun f => decide (v ∈ f))
      let lkAmb := tris_amb_v.map (fun f => f \ {v})
      let lkAmbV := Finset.univ.filter (fun u => ∃ s ∈ lkAmb, u ∈ s)
      have hInjSdiff : ∀ {L : List (Finset (Fin N))},
          (∀ f ∈ L, v ∈ f) → ∀ f₁ ∈ L, ∀ f₂ ∈ L, f₁ \ {v} = f₂ \ {v} → f₁ = f₂ := by
        intro L hMemV f₁ hf₁ f₂ hf₂ hEq
        have hins : ∀ f : Finset (Fin N), v ∈ f → insert v (f \ {v}) = f := by
          intro f hvf; ext x; by_cases hx : x = v <;> simp [hx, hvf]
        rw [← hins f₁ (hMemV f₁ hf₁), ← hins f₂ (hMemV f₂ hf₂), hEq]
      have hNodup_lkSub : lkSub.Nodup :=
        (hNodup.filter _).map_on (hInjSdiff (fun f hf => of_decide_eq_true (List.mem_filter.mp hf).2))
      let S : Finset (Finset (Fin N)) := lkSub.toFinset
      have hS_edges : ∀ s ∈ S, s.card = 2 ∧ s ⊆ lkSubV := by
        intro s hs
        rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨f, hf_v, rfl⟩
        obtain ⟨hf_tris, hvf_dec⟩ := List.mem_filter.mp hf_v
        have hvf : v ∈ f := of_decide_eq_true hvf_dec
        refine ⟨?_, ?_⟩
        · rw [← Finset.erase_eq, Finset.card_erase_of_mem hvf, hCard3 f hf_tris]
        · intro u hu
          simp only [lkSubV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f \ {v}, List.mem_map.mpr ⟨f, hf_v, rfl⟩, hu⟩
      obtain ⟨hLkNe, hLkPaths⟩ := hLinkConn v hv_V
      have hTreeBound : lkSubV.card ≤ S.card + 1 := by
        refine hSpanTree lkSubV S hLkNe hS_edges (fun x hx y hy => ?_)
        have hxy := hLkPaths x hx y hy
        clear hy
        induction hxy with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, ha, hb⟩
          exact Relation.ReflTransGen.tail ih ⟨s, List.mem_toFinset.mpr hs, ha, hb⟩
      have hFilterLenEq : ∀ (L : List (Finset (Fin N))) (u : Fin N), u ≠ v →
          (((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
            (fun s => decide (u ∈ s))).length =
          (L.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
        intro L u huv
        rw [List.filter_map, List.length_map, List.filter_filter]
        refine congrArg List.length (List.filter_congr fun f _ => ?_)
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
            decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨hu_sdiff, hvf⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf
          · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_sdiff.mp hu_sdiff).1
        · intro hsub
          exact ⟨Finset.mem_sdiff.mpr
            ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
             Finset.notMem_singleton.mpr huv⟩,
            hsub (Finset.mem_insert_self v {u})⟩
      have hDegEqLen : ∀ u : Fin N, u ≠ v →
          (S.filter (fun s => u ∈ s)).card =
            (tris.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
        intro u huv
        have hFinEq : S.filter (fun s => u ∈ s) =
            (lkSub.filter (fun s => decide (u ∈ s))).toFinset := by
          ext s; simp [S]
        rw [hFinEq, List.toFinset_card_of_nodup (hNodup_lkSub.filter _)]
        exact hFilterLenEq tris u huv
      have hLkSubNotV : ∀ u ∈ lkSubV, u ≠ v := by
        intro u hu
        simp only [lkSubV, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨s, hs_lk, hus⟩
        rcases List.mem_map.mp hs_lk with ⟨f, _, rfl⟩
        exact Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hus).2
      have hDeg12 : ∀ u ∈ lkSubV,
          (S.filter (fun s => u ∈ s)).card = 1 ∨ (S.filter (fun s => u ∈ s)).card = 2 := by
        intro u hu
        have huv : u ≠ v := hLkSubNotV u hu
        have hu_ex : ∃ s ∈ lkSub, u ∈ s := (Finset.mem_filter.mp hu).2
        rcases hu_ex with ⟨s₀, hs₀, hus₀⟩
        have hge1 : 1 ≤ (S.filter (fun s => u ∈ s)).card :=
          Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs₀, hus₀⟩⟩
        have hu_ambV : u ∈ lkAmbV := by
          rcases List.mem_map.mp hs₀ with ⟨f, hf_v, rfl⟩
          obtain ⟨hf_tris, hvf_dec⟩ := List.mem_filter.mp hf_v
          have hf_amb_v : f ∈ tris_amb_v := List.mem_filter.mpr ⟨hSubAmb f hf_tris, hvf_dec⟩
          simp only [lkAmbV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f \ {v}, List.mem_map.mpr ⟨f, hf_amb_v, rfl⟩, hus₀⟩
        have hamb2 : (lkAmb.filter (fun s => decide (u ∈ s))).length = 2 :=
          (hAmb_lk v hv_Vamb).2 u hu_ambV
        rw [hFilterLenEq tris_amb u huv] at hamb2
        have hle2 : (S.filter (fun s => u ∈ s)).card ≤ 2 := by
          rw [hDegEqLen u huv, ← hamb2]
          let Q : Finset (Fin N) → Bool := fun f => decide (({v, u} : Finset (Fin N)) ⊆ f)
          rw [← List.toFinset_card_of_nodup (hNodup.filter Q),
              ← List.toFinset_card_of_nodup (hAmb_nodup.filter Q)]
          refine Finset.card_le_card (fun g hg => ?_)
          rw [List.mem_toFinset, List.mem_filter] at hg ⊢
          exact ⟨hSubAmb g hg.1, hg.2⟩
        omega
      let D₁ := lkSubV.filter (fun u => (S.filter (fun s => u ∈ s)).card = 1)
      let D₂ := lkSubV.filter (fun u => (S.filter (fun s => u ∈ s)).card = 2)
      have hDisj_D12 : Disjoint D₁ D₂ :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
      have hUnion_D12 : D₁ ∪ D₂ = lkSubV := by
        ext u
        simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hu
          rcases hDeg12 u hu with h1 | h2
          · exact Or.inl ⟨hu, h1⟩
          · exact Or.inr ⟨hu, h2⟩
      have hCard_lkV : lkSubV.card = D₁.card + D₂.card := by
        rw [← hUnion_D12, Finset.card_union_of_disjoint hDisj_D12]
      have hHandshake : 2 * S.card = D₁.card + 2 * D₂.card := by
        have hLHS : (∑ s ∈ S, ∑ u ∈ lkSubV, if u ∈ s then (1 : ℕ) else 0) = 2 * S.card := by
          have hEach : ∀ s ∈ S, (∑ u ∈ lkSubV, if u ∈ s then (1 : ℕ) else 0) = 2 := by
            intro s hs
            obtain ⟨hscard, hssub⟩ := hS_edges s hs
            rw [← Finset.card_filter]
            have hfeq : lkSubV.filter (fun u => u ∈ s) = s := by
              ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hus => hssub hus
            rw [hfeq, hscard]
          rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
        have hRHS : (∑ u ∈ lkSubV, ∑ s ∈ S, if u ∈ s then (1 : ℕ) else 0) =
            D₁.card + 2 * D₂.card := by
          have hEachU : ∀ u ∈ lkSubV,
              (∑ s ∈ S, if u ∈ s then (1 : ℕ) else 0) = (S.filter (fun s => u ∈ s)).card :=
            fun u _ => (Finset.card_filter _ _).symm
          rw [Finset.sum_congr rfl hEachU, ← hUnion_D12, Finset.sum_union hDisj_D12]
          have hSum1 : (∑ u ∈ D₁, (S.filter (fun s => u ∈ s)).card) = D₁.card := by
            rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2), Finset.sum_const,
              smul_eq_mul, mul_one]
          have hSum2 : (∑ u ∈ D₂, (S.filter (fun s => u ∈ s)).card) = 2 * D₂.card := by
            rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2), Finset.sum_const,
              smul_eq_mul, mul_comm]
          rw [hSum1, hSum2]
        rw [← hLHS, Finset.sum_comm, hRHS]
      let pairV : Fin N → Finset (Fin N) := fun u => {v, u}
      have hInj_pairV : Function.Injective pairV := by
        intro u₁ u₂ hEq
        dsimp only [pairV] at hEq
        by_cases h1 : u₁ = v
        · subst h1
          have hmem2 : u₂ ∈ ({u₁, u₁} : Finset (Fin N)) := by
            rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
          have hmem_s : u₂ ∈ ({u₁} : Finset (Fin N)) := by simpa using hmem2
          exact (Finset.mem_singleton.mp hmem_s).symm
        · have hmem1 : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by
            rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hmem1 with rfl | hsingleton
          · exact absurd rfl h1
          · exact Finset.mem_singleton.mp hsingleton
      have hImg_D1 : D₁.image pairV = B.filter (fun e => v ∈ e) := by
        ext e
        simp only [D₁, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨hu_lkV, hdeg1⟩, rfl⟩
          have huv : u ≠ v := hLkSubNotV u hu_lkV
          rw [hDegEqLen u huv] at hdeg1
          rcases (Finset.mem_filter.mp hu_lkV).2 with ⟨s, hs_lk, hus⟩
          rcases List.mem_map.mp hs_lk with ⟨f, hf_v, rfl⟩
          obtain ⟨hf_tris, hvf_dec⟩ := List.mem_filter.mp hf_v
          have hvf : v ∈ f := of_decide_eq_true hvf_dec
          have huf : u ∈ f := (Finset.mem_sdiff.mp hus).1
          have hsub_f : ({v, u} : Finset (Fin N)) ⊆ f := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvf
            · exact (Finset.mem_singleton.mp hz') ▸ huf
          have he_E : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨Finset.card_pair huv.symm, f, hf_tris, hsub_f⟩
          exact ⟨Finset.mem_filter.mpr ⟨he_E, hdeg1⟩, Finset.mem_insert_self v {u}⟩
        · rintro ⟨he_B, hve⟩
          obtain ⟨he_E, hlen1⟩ := Finset.mem_filter.mp he_B
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_E
          rcases he_E with ⟨he_card2, f, hf_tris, hef⟩
          have hsdiff1 : (e \ {v}).card = 1 := by
            rw [← Finset.erase_eq, Finset.card_erase_of_mem hve, he_card2]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff1
          have hu_sdiff : u ∈ e \ {v} := by rw [hu_eq]; exact Finset.mem_singleton_self u
          have hue : u ∈ e := (Finset.mem_sdiff.mp hu_sdiff).1
          have huv : u ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu_sdiff).2
          have he_pair : pairV u = e := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hve
              · exact (Finset.mem_singleton.mp hz') ▸ hue
            · rw [he_card2]; dsimp [pairV]; rw [Finset.card_pair huv.symm]
          have hf_v : f ∈ tris_v := List.mem_filter.mpr ⟨hf_tris, decide_eq_true (hef hve)⟩
          have hu_lkV : u ∈ lkSubV := by
            simp only [lkSubV, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f \ {v}, List.mem_map.mpr ⟨f, hf_v, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hef hue, Finset.notMem_singleton.mpr huv⟩⟩
          have hdeg1 : (S.filter (fun s => u ∈ s)).card = 1 := by
            rw [hDegEqLen u huv]
            have he_vu : ({v, u} : Finset (Fin N)) = e := he_pair
            rwa [he_vu]
          exact ⟨u, ⟨hu_lkV, hdeg1⟩, he_pair⟩
      have hCard_Bv : (B.filter (fun e => v ∈ e)).card = D₁.card := by
        rw [← hImg_D1, Finset.card_image_of_injective D₁ hInj_pairV]
      have hD1_ge1 : 1 ≤ D₁.card := by
        rw [← hCard_Bv]
        exact Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀_B, hve₀⟩⟩
      rw [hCard_Bv]
      omega

    have hCardVE : V_bdry.card = B.card := by
      have hLHS : (∑ v ∈ V_bdry, ∑ e ∈ B, if v ∈ e then (1 : ℕ) else 0) = 2 * V_bdry.card := by
        have hEachV : ∀ v ∈ V_bdry, (∑ e ∈ B, if v ∈ e then (1 : ℕ) else 0) = 2 := by
          intro v hv
          rw [← Finset.card_filter]
          exact hBdryDeg2 v hv
        rw [Finset.sum_congr rfl hEachV, Finset.sum_const, smul_eq_mul, mul_comm]
      have hRHS : (∑ e ∈ B, ∑ v ∈ V_bdry, if v ∈ e then (1 : ℕ) else 0) = 2 * B.card := by
        have hEachE : ∀ e ∈ B, (∑ v ∈ V_bdry, if v ∈ e then (1 : ℕ) else 0) = 2 := by
          intro e he
          rw [← Finset.card_filter]
          have hfeq : V_bdry.filter (fun v => v ∈ e) = e := by
            ext v
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hve => Finset.mem_biUnion.mpr ⟨e, he, hve⟩
          have he_E : e ∈ surf2Edges N tris := (Finset.mem_filter.mp he).1
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_E
          rw [hfeq, he_E.1]
        rw [Finset.sum_congr rfl hEachE, Finset.sum_const, smul_eq_mul, mul_comm]
      have hEq2 : 2 * V_bdry.card = 2 * B.card := by
        rw [← hLHS, Finset.sum_comm, hRHS]
      omega

    exact ⟨hPatch, hLinkConn, hBdryDeg2, hCardVE⟩

  have hSimplexSq : ∀ (N : ℕ) (f_old : Finset (Fin N)), f_old.card = 3 →
      ∃ (φ_f : (Fin N → ℝ) → ℝ × ℝ) (ψ_f : ℝ × ℝ → (Fin N → ℝ)),
        ContinuousOn φ_f (zhSimplexCarrier N f_old) ∧
        ContinuousOn ψ_f (closedSquare2 1) ∧
        Set.MapsTo φ_f (zhSimplexCarrier N f_old) (closedSquare2 1) ∧
        Set.MapsTo ψ_f (closedSquare2 1) (zhSimplexCarrier N f_old) ∧
        (∀ w ∈ zhSimplexCarrier N f_old, ψ_f (φ_f w) = w) ∧
        (∀ p ∈ closedSquare2 1, φ_f (ψ_f p) = p) := by
    let F_st : ℝ × ℝ → ℝ × ℝ := fun st =>
      ((max st.1 st.2 + st.1 - st.2) / 2, (max st.1 st.2 - st.1 + st.2) / 2)
    let G_uv : ℝ × ℝ → ℝ × ℝ := fun uv =>
      (min (uv.1 + uv.2) (2 * uv.1), min (uv.1 + uv.2) (2 * uv.2))
    have hCont_F : Continuous F_st :=
      ((((continuous_fst.max continuous_snd).add continuous_fst).sub continuous_snd).div_const 2).prodMk
        ((((continuous_fst.max continuous_snd).sub continuous_fst).add continuous_snd).div_const 2)
    have hCont_G : Continuous G_uv :=
      ((continuous_fst.add continuous_snd).min (continuous_const.mul continuous_fst)).prodMk
        ((continuous_fst.add continuous_snd).min (continuous_const.mul continuous_snd))
    have hGF : ∀ st : ℝ × ℝ, G_uv (F_st st) = st := by
      rintro ⟨s, t⟩
      dsimp [F_st, G_uv]
      rcases le_total t s with hts | hst
      · rw [max_eq_left hts]
        ext <;> dsimp
        · rw [min_eq_left (by linarith)]; ring
        · rw [min_eq_right (by linarith)]; ring
      · rw [max_eq_right hst]
        ext <;> dsimp
        · rw [min_eq_right (by linarith)]; ring
        · rw [min_eq_left (by linarith)]; ring
    have hFG : ∀ uv : ℝ × ℝ, F_st (G_uv uv) = uv := by
      rintro ⟨u, v⟩
      dsimp [F_st, G_uv]
      rcases le_total v u with hvu | huv
      · have h1 : min (u + v) (2 * u) = u + v := min_eq_left (by linarith)
        have h2 : min (u + v) (2 * v) = 2 * v := min_eq_right (by linarith)
        rw [h1, h2, max_eq_left (by linarith)]
        ext <;> dsimp <;> ring
      · have h1 : min (u + v) (2 * u) = 2 * u := min_eq_right (by linarith)
        have h2 : min (u + v) (2 * v) = u + v := min_eq_left (by linarith)
        rw [h1, h2, max_eq_right (by linarith)]
        ext <;> dsimp <;> ring
    intro N f_old hf_old
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hf_old
    let stdE : Fin N → (Fin N → ℝ) := fun k => Pi.single k (1 : ℝ)
    have hStdE_nn : ∀ k i : Fin N, 0 ≤ stdE k i := by
      intro k i; dsimp [stdE]; by_cases h : i = k <;> simp [h]
    have hStdE_sum : ∀ k : Fin N, ∑ i : Fin N, stdE k i = 1 := by
      intro k
      dsimp [stdE]
      rw [Finset.sum_eq_single k (fun i _ hi => Pi.single_eq_of_ne hi 1)
        (fun hk => absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
    let sqToUv : ℝ × ℝ → ℝ × ℝ := fun p => F_st ((p.1 + 1) / 2, (p.2 + 1) / 2)
    let uvToSq : ℝ × ℝ → ℝ × ℝ := fun uv =>
      let st := G_uv uv
      (2 * st.1 - 1, 2 * st.2 - 1)
    let φ_f : (Fin N → ℝ) → ℝ × ℝ := fun w => uvToSq (w b, w c)
    let ψ_f : ℝ × ℝ → (Fin N → ℝ) := fun p =>
      let uv := sqToUv p
      (1 - uv.1 - uv.2) • stdE a + uv.1 • stdE b + uv.2 • stdE c
    have hCont_sqToUv : Continuous sqToUv :=
      hCont_F.comp (((continuous_fst.add continuous_const).div_const 2).prodMk
        ((continuous_snd.add continuous_const).div_const 2))
    have hCont_uvToSq : Continuous uvToSq :=
      ((continuous_const.mul (continuous_fst.comp hCont_G)).sub continuous_const).prodMk
        ((continuous_const.mul (continuous_snd.comp hCont_G)).sub continuous_const)
    have hCont_φf : Continuous φ_f :=
      hCont_uvToSq.comp ((continuous_apply b).prodMk (continuous_apply c))
    have hCont_ψf : Continuous ψ_f := by
      have hc1 : Continuous (fun p : ℝ × ℝ => 1 - (sqToUv p).1 - (sqToUv p).2) :=
        (continuous_const.sub (continuous_fst.comp hCont_sqToUv)).sub
          (continuous_snd.comp hCont_sqToUv)
      have hc2 : Continuous (fun p : ℝ × ℝ => (sqToUv p).1) := continuous_fst.comp hCont_sqToUv
      have hc3 : Continuous (fun p : ℝ × ℝ => (sqToUv p).2) := continuous_snd.comp hCont_sqToUv
      exact ((hc1.smul (continuous_const (y := stdE a))).add
        (hc2.smul (continuous_const (y := stdE b)))).add
        (hc3.smul (continuous_const (y := stdE c)))
    refine ⟨φ_f, ψ_f, hCont_φf.continuousOn, hCont_ψf.continuousOn, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have hwb0 : 0 ≤ w b := hw.1 b
      have hwc0 : 0 ≤ w c := hw.1 c
      have hwa0 : 0 ≤ w a := hw.1 a
      have hsum_abc : w a + w b + w c = 1 := by
        have hsub : ({a, b, c} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_eq : ∑ i ∈ ({a, b, c} : Finset (Fin N)), w i = ∑ i : Fin N, w i :=
          Finset.sum_subset hsub (fun i _ hi => hw.2.2 i hi)
        rw [hw.2.1] at hsum_eq
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum_eq
        linarith
      have hbc_le1 : w b + w c ≤ 1 := by linarith
      have hs0 : 0 ≤ min (w b + w c) (2 * w b) := le_min (by linarith) (by linarith)
      have hs1 : min (w b + w c) (2 * w b) ≤ 1 := le_trans (min_le_left _ _) hbc_le1
      have ht0 : 0 ≤ min (w b + w c) (2 * w c) := le_min (by linarith) (by linarith)
      have ht1 : min (w b + w c) (2 * w c) ≤ 1 := le_trans (min_le_left _ _) hbc_le1
      dsimp [φ_f, uvToSq, G_uv, closedSquare2]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · intro p hp
      rcases abs_le.mp hp.1 with ⟨hp1a, hp1b⟩
      rcases abs_le.mp hp.2 with ⟨hp2a, hp2b⟩
      let s := (p.1 + 1) / 2
      let t := (p.2 + 1) / 2
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by dsimp [s]; linarith
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have huv_bounds : 0 ≤ (sqToUv p).1 ∧ 0 ≤ (sqToUv p).2 ∧ (sqToUv p).1 + (sqToUv p).2 ≤ 1 := by
        change 0 ≤ (F_st (s, t)).1 ∧ 0 ≤ (F_st (s, t)).2 ∧ (F_st (s, t)).1 + (F_st (s, t)).2 ≤ 1
        dsimp [F_st]
        rcases le_total t s with hts | hst
        · rw [max_eq_left hts]; exact ⟨by linarith, by linarith, by linarith⟩
        · rw [max_eq_right hst]; exact ⟨by linarith, by linarith, by linarith⟩
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · simp only [ψ_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg
          (add_nonneg (mul_nonneg (by linarith) (hStdE_nn a i))
            (mul_nonneg huv_bounds.1 (hStdE_nn b i)))
          (mul_nonneg huv_bounds.2.1 (hStdE_nn c i))
      · simp only [ψ_f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hStdE_sum]
        ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [ψ_f, stdE, hi.1, hi.2.1, hi.2.2]
    · intro w hw
      have hsum_abc : w a + w b + w c = 1 := by
        have hsum_eq : ∑ i ∈ ({a, b, c} : Finset (Fin N)), w i = ∑ i : Fin N, w i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
        rw [hw.2.1, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum_eq
        linarith
      have h_uv : sqToUv (φ_f w) = (w b, w c) := by
        dsimp [sqToUv, φ_f, uvToSq]
        have h1 : (2 * (G_uv (w b, w c)).1 - 1 + 1) / 2 = (G_uv (w b, w c)).1 := by ring
        have h2 : (2 * (G_uv (w b, w c)).2 - 1 + 1) / 2 = (G_uv (w b, w c)).2 := by ring
        rw [h1, h2]
        exact hFG (w b, w c)
      dsimp [ψ_f]
      rw [h_uv]
      funext i
      by_cases hia : i = a
      · subst hia
        simp only [stdE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          hab, hac, ↓reduceIte, mul_one, mul_zero, add_zero]
        linarith
      · by_cases hib : i = b
        · subst hib
          simp [stdE, hia, hbc]
        · by_cases hic : i = c
          · subst hic
            simp [stdE, hia, hib]
          · have hi_not : i ∉ ({a, b, c} : Finset (Fin N)) := by simp [hia, hib, hic]
            rw [hw.2.2 i hi_not]
            simp [stdE, hia, hib, hic]
    · intro p _
      have hb_eval : ψ_f p b = (sqToUv p).1 := by
        simp [ψ_f, stdE, hab.symm, hbc]
      have hc_eval : ψ_f p c = (sqToUv p).2 := by
        simp [ψ_f, stdE, hac.symm, hbc.symm]
      dsimp [φ_f]
      rw [hb_eval, hc_eval]
      dsimp [uvToSq, sqToUv]
      rw [hGF ((p.1 + 1) / 2, (p.2 + 1) / 2)]
      exact Prod.ext (by ring) (by ring)

  have hCArc : ContinuousOn fc1spALeftPhi fc1spALeftDomSet ∧
      ContinuousOn fc1spALeftPsi (closedSquare2 1) ∧
      Set.MapsTo fc1spALeftPhi fc1spALeftDomSet (closedSquare2 1) ∧
      Set.MapsTo fc1spALeftPsi (closedSquare2 1) fc1spALeftDomSet ∧
      (∀ q ∈ fc1spALeftDomSet, fc1spALeftPsi (fc1spALeftPhi q) = q) ∧
      (∀ p ∈ closedSquare2 1, fc1spALeftPhi (fc1spALeftPsi p) = p) ∧
      ContinuousOn fc1spARightPhi fc1spARightDomSet ∧
      ContinuousOn fc1spARightPsi (closedSquare2 1) ∧
      Set.MapsTo fc1spARightPhi fc1spARightDomSet (closedSquare2 1) ∧
      Set.MapsTo fc1spARightPsi (closedSquare2 1) fc1spARightDomSet ∧
      (∀ q ∈ fc1spARightDomSet, fc1spARightPsi (fc1spARightPhi q) = q) ∧
      (∀ p ∈ closedSquare2 1, fc1spARightPhi (fc1spARightPsi p) = p) := by
    have hCLeft_closedForm : ∀ u : ℝ,
        fc1spCLeft u = (max (-1) (3 * |u| - 3), max (-1) (min 1 ((3 / 2 : ℝ) * u))) := by
      intro u
      unfold fc1spCLeft
      by_cases h1 : u ≤ -(2 / 3 : ℝ)
      · simp only [h1, ↓reduceIte]
        have hu_neg : u < 0 := by linarith
        rw [abs_of_neg hu_neg, max_eq_right (by linarith),
            min_eq_right (by linarith), max_eq_left (by linarith)]
        exact Prod.ext (by ring) rfl
      · by_cases h2 : u ≤ (2 / 3 : ℝ)
        · simp only [h1, h2, ↓reduceIte]
          have habs : |u| ≤ 2 / 3 := abs_le.mpr ⟨by linarith, h2⟩
          rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]
        · simp only [h1, h2, ↓reduceIte]
          have hu_pos : 0 < u := by linarith
          rw [abs_of_pos hu_pos, max_eq_right (by linarith),
              min_eq_left (by linarith), max_eq_right (by norm_num)]
    have hCont_CLeft : Continuous fc1spCLeft := by
      have hEq : fc1spCLeft = fun u : ℝ =>
          (max (-1) (3 * |u| - 3), max (-1) (min 1 ((3 / 2 : ℝ) * u))) :=
        funext hCLeft_closedForm
      rw [hEq]
      exact (continuous_const.max ((continuous_const.mul continuous_abs).sub continuous_const)).prodMk
        (continuous_const.max (continuous_const.min (continuous_const.mul continuous_id)))
    have hCont_mkR3 : ∀ (f₀ f₁ f₂ : ℝ × ℝ → ℝ),
        Continuous f₀ → Continuous f₁ → Continuous f₂ →
        Continuous (fun p : ℝ × ℝ => BraidClosure.mkR3 (f₀ p) (f₁ p) (f₂ p)) := by
      intro f₀ f₁ f₂ hc0 hc1 hc2
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hCont_PsiL_glob : Continuous fc1spALeftPsi :=
      hCont_mkR3 (fun p => (fc1spCLeft p.1).1) (fun p => (fc1spCLeft p.1).2)
        (fun p => (1 / 2 : ℝ) * p.2)
        (continuous_fst.comp (hCont_CLeft.comp continuous_fst))
        (continuous_snd.comp (hCont_CLeft.comp continuous_fst))
        (continuous_const.mul continuous_snd)
    have hMapsPsiL_and_RT : ∀ p ∈ closedSquare2 1,
        fc1spALeftPsi p ∈ fc1spALeftDomSet ∧ fc1spALeftPhi (fc1spALeftPsi p) = p := by
      rintro ⟨u, v⟩ ⟨hu_abs, hv_abs⟩
      rcases abs_le.mp hu_abs with ⟨hu_lo, hu_hi⟩
      rcases abs_le.mp hv_abs with ⟨hv_lo, hv_hi⟩
      have hv_half : |(1 / 2 : ℝ) * v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hC_prop : |(fc1spCLeft u).1| ≤ 1 ∧ |(fc1spCLeft u).2| ≤ 1 ∧
          max (|(fc1spCLeft u).1|) (|(fc1spCLeft u).2|) = 1 ∧
          (fc1spCLeft u).1 ≤ 0 ∧
          fc1spCLeftInv (fc1spCLeft u).1 (fc1spCLeft u).2 = u := by
        have hneg1_abs : |(-1 : ℝ)| = 1 := by norm_num
        unfold fc1spCLeft fc1spCLeftInv
        by_cases h1 : u ≤ -(2 / 3 : ℝ)
        · simp only [h1, ↓reduceIte]
          rcases lt_or_eq_of_le h1 with hlt | rfl
          · have hx_gt : -1 < -(3 * u + 3) := by linarith
            have hx_abs : |-(3 * u + 3)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            refine ⟨hx_abs, by norm_num, ?_, by linarith, ?_⟩
            · rw [hneg1_abs, max_eq_right hx_abs]
            · simp only [true_and, hx_gt, ↓reduceIte]; ring
          · norm_num
        · by_cases h2 : u ≤ (2 / 3 : ℝ)
          · simp only [h1, h2, ↓reduceIte]
            have hy_abs : |(3 / 2 : ℝ) * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            refine ⟨by norm_num, hy_abs, ?_, by norm_num, ?_⟩
            · rw [hneg1_abs, max_eq_left hy_abs]
            · have hfalse : ¬ ((3 / 2 : ℝ) * u = -1 ∧ (-1 : ℝ) < -1) := by norm_num
              simp only [hfalse, ↓reduceIte]; ring
          · simp only [h1, h2, ↓reduceIte]
            have hx_abs : |3 * u - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hx_ne : 3 * u - 3 ≠ -1 := by linarith
            refine ⟨hx_abs, by norm_num, ?_, by linarith, ?_⟩
            · rw [abs_one, max_eq_right hx_abs]
            · have hfalse1 : ¬ ((1 : ℝ) = -1 ∧ -1 < 3 * u - 3) := by norm_num
              simp only [hfalse1, hx_ne, ↓reduceIte]; ring
      obtain ⟨hc1_abs, hc2_abs, hc_max, hc1_le0, hc_inv⟩ := hC_prop
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        fin_cases i
        · exact hc1_abs
        · exact hc2_abs
        · exact le_trans hv_half (by norm_num)
      · exact hc_max
      · exact hv_half
      · exact hc1_le0
      · dsimp [fc1spALeftPhi, fc1spALeftPsi]
        change (fc1spCLeftInv (fc1spCLeft u).1 (fc1spCLeft u).2, 2 * ((1 / 2 : ℝ) * v)) = (u, v)
        rw [hc_inv]
        exact Prod.ext rfl (by ring)
    have hMapsPhiL_and_RT : ∀ q ∈ fc1spALeftDomSet,
        fc1spALeftPhi q ∈ closedSquare2 1 ∧ fc1spALeftPsi (fc1spALeftPhi q) = q := by
      intro q ⟨hq_cube, hq_max, hq_z, hq_x0⟩
      let x := q 0; let y := q 1; let z := q 2
      have hx_abs : |x| ≤ 1 := hq_cube 0
      have hy_abs : |y| ≤ 1 := hq_cube 1
      rcases abs_le.mp hx_abs with ⟨hx_lo, _⟩
      rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
      rcases abs_le.mp hq_z with ⟨hz_lo, hz_hi⟩
      have h2z : |2 * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hCInv_prop : |fc1spCLeftInv x y| ≤ 1 ∧ fc1spCLeft (fc1spCLeftInv x y) = (x, y) := by
        rcases eq_or_lt_of_le hx_lo with hx_eq | hx_gt
        · dsimp only [x] at hx_eq ⊢
          rw [← hx_eq]
          have hinv_eq : fc1spCLeftInv (-1) y = (2 / 3 : ℝ) * y := by
            unfold fc1spCLeftInv; simp
          rw [hinv_eq]
          refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
          rcases eq_or_lt_of_le hy_lo with hy_eq | hy_gt
          · rw [← hy_eq]
            unfold fc1spCLeft
            norm_num
          · unfold fc1spCLeft
            have hn1 : ¬ ((2 / 3 : ℝ) * y ≤ -(2 / 3 : ℝ)) := by linarith
            have hle2 : (2 / 3 : ℝ) * y ≤ (2 / 3 : ℝ) := by linarith
            simp only [hn1, hle2, ↓reduceIte]
            exact Prod.ext rfl (by ring)
        · have hx_lt1 : |x| < 1 := abs_lt.mpr ⟨hx_gt, by linarith⟩
          have hy_abs1 : |y| = 1 := by
            have hm : max (|x|) (|y|) = 1 := hq_max
            rcases le_total (|x|) (|y|) with hxy | hyx
            · rwa [max_eq_right hxy] at hm
            · rw [max_eq_left hyx] at hm; linarith
          rcases abs_eq (by norm_num) |>.mp hy_abs1 with hy1 | hy_neg1
          · have hinv_eq : fc1spCLeftInv x y = 1 + x / 3 := by
              unfold fc1spCLeftInv
              have hf1 : ¬ (y = -1 ∧ -1 < x) := by rw [hy1]; norm_num
              have hf2 : x ≠ -1 := by linarith
              simp [hf1, hf2]
            rw [hinv_eq]
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
            unfold fc1spCLeft
            have hn1 : ¬ (1 + x / 3 ≤ -(2 / 3 : ℝ)) := by linarith
            have hn2 : ¬ (1 + x / 3 ≤ (2 / 3 : ℝ)) := by linarith
            simp only [hn1, hn2, ↓reduceIte, hy1]
            exact Prod.ext (by ring) rfl
          · have hinv_eq : fc1spCLeftInv x y = -1 - x / 3 := by
              unfold fc1spCLeftInv; simp [hy_neg1, hx_gt]
            rw [hinv_eq]
            refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
            unfold fc1spCLeft
            have hle1 : -1 - x / 3 ≤ -(2 / 3 : ℝ) := by linarith
            simp only [hle1, ↓reduceIte, hy_neg1]
            exact Prod.ext (by ring) rfl
      refine ⟨⟨hCInv_prop.1, h2z⟩, ?_⟩
      dsimp [fc1spALeftPsi, fc1spALeftPhi]
      rw [hCInv_prop.2]
      ext i
      fin_cases i
      · exact rfl
      · exact rfl
      · change (1 / 2 : ℝ) * (2 * q 2) = q 2; ring
    have hMapsPsiL : Set.MapsTo fc1spALeftPsi (closedSquare2 1) fc1spALeftDomSet :=
      fun p hp => (hMapsPsiL_and_RT p hp).1
    have hRTPsiL : ∀ p ∈ closedSquare2 1, fc1spALeftPhi (fc1spALeftPsi p) = p :=
      fun p hp => (hMapsPsiL_and_RT p hp).2
    have hMapsPhiL : Set.MapsTo fc1spALeftPhi fc1spALeftDomSet (closedSquare2 1) :=
      fun q hq => (hMapsPhiL_and_RT q hq).1
    have hRTPhiL : ∀ q ∈ fc1spALeftDomSet, fc1spALeftPsi (fc1spALeftPhi q) = q :=
      fun q hq => (hMapsPhiL_and_RT q hq).2
    have hCompactSq : IsCompact (closedSquare2 1) := by
      have hSq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
        ext p
        change (|p.1| ≤ 1 ∧ |p.2| ≤ 1) ↔ (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1)
        simp only [abs_le]
      rw [hSq]
      exact isCompact_Icc.prod isCompact_Icc
    have _ : CompactSpace ↥(closedSquare2 1) := isCompact_iff_compactSpace.mp hCompactSq
    let eL : ↥(closedSquare2 1) ≃ ↥fc1spALeftDomSet :=
      { toFun := fun p => ⟨fc1spALeftPsi p.1, hMapsPsiL p.2⟩
        invFun := fun q => ⟨fc1spALeftPhi q.1, hMapsPhiL q.2⟩
        left_inv := fun p => Subtype.ext (hRTPsiL p.1 p.2)
        right_inv := fun q => Subtype.ext (hRTPhiL q.1 q.2) }
    have hCont_eL : Continuous ⇑eL :=
      (hCont_PsiL_glob.comp continuous_subtype_val).subtype_mk _
    have hCont_eL_symm : Continuous ⇑eL.symm :=
      hCont_eL.continuous_symm_of_equiv_compact_to_t2
    have hCont_PhiL : ContinuousOn fc1spALeftPhi fc1spALeftDomSet := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_subtype_val.comp hCont_eL_symm

    let negX : R3 → R3 := fun q => BraidClosure.mkR3 (-q 0) (q 1) (q 2)
    have hCont_coord3 : ∀ i : Fin 3, Continuous (fun q : R3 => q i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_negX : Continuous negX := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (hCont_coord3 0).neg
      · exact hCont_coord3 1
      · exact hCont_coord3 2
    have hNegX_inv : ∀ q : R3, negX (negX q) = q := by
      intro q
      ext i
      fin_cases i
      · change -(-q 0) = q 0; ring
      · rfl
      · rfl
    have hMaps_negX_LR : Set.MapsTo negX fc1spALeftDomSet fc1spARightDomSet := by
      intro q ⟨hq_c, hq_m, hq_z, hq_x⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · change |-q 0| ≤ 1; simpa only [abs_neg] using hq_c 0
        · exact hq_c 1
        · exact hq_c 2
      · change max (|-q 0|) (|q 1|) = 1; simpa only [abs_neg] using hq_m
      · exact hq_z
      · change 0 ≤ -q 0; linarith
    have hMaps_negX_RL : Set.MapsTo negX fc1spARightDomSet fc1spALeftDomSet := by
      intro q ⟨hq_c, hq_m, hq_z, hq_x⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · change |-q 0| ≤ 1; simpa only [abs_neg] using hq_c 0
        · exact hq_c 1
        · exact hq_c 2
      · change max (|-q 0|) (|q 1|) = 1; simpa only [abs_neg] using hq_m
      · exact hq_z
      · change -q 0 ≤ 0; linarith
    have hPsiR_eq : fc1spARightPsi = negX ∘ fc1spALeftPsi := by
      funext p; ext i; fin_cases i <;> rfl
    have hPhiR_eq : fc1spARightPhi = fc1spALeftPhi ∘ negX := by
      funext q; rfl
    have hCont_PhiR : ContinuousOn fc1spARightPhi fc1spARightDomSet := by
      rw [hPhiR_eq]
      exact hCont_PhiL.comp hCont_negX.continuousOn hMaps_negX_RL
    have hCont_PsiR : ContinuousOn fc1spARightPsi (closedSquare2 1) := by
      rw [hPsiR_eq]
      exact (hCont_negX.comp hCont_PsiL_glob).continuousOn
    have hMapsPhiR : Set.MapsTo fc1spARightPhi fc1spARightDomSet (closedSquare2 1) := by
      rw [hPhiR_eq]; exact hMapsPhiL.comp hMaps_negX_RL
    have hMapsPsiR : Set.MapsTo fc1spARightPsi (closedSquare2 1) fc1spARightDomSet := by
      rw [hPsiR_eq]; exact hMaps_negX_LR.comp hMapsPsiL
    have hRTPhiR : ∀ q ∈ fc1spARightDomSet, fc1spARightPsi (fc1spARightPhi q) = q := by
      intro q hq
      rw [hPsiR_eq, hPhiR_eq, Function.comp_apply, Function.comp_apply,
          hRTPhiL (negX q) (hMaps_negX_RL hq), hNegX_inv q]
    have hRTPsiR : ∀ p ∈ closedSquare2 1, fc1spARightPhi (fc1spARightPsi p) = p := by
      intro p hp
      rw [hPsiR_eq, hPhiR_eq, Function.comp_apply, Function.comp_apply,
          hNegX_inv (fc1spALeftPsi p), hRTPsiL p hp]
    exact ⟨hCont_PhiL, hCont_PsiL_glob.continuousOn, hMapsPhiL, hMapsPsiL, hRTPhiL, hRTPsiL,
           hCont_PhiR, hCont_PsiR, hMapsPhiR, hMapsPsiR, hRTPhiR, hRTPsiR⟩

  exact ⟨hRect, hNonEmbed, hPatchMain, hSimplexSq, hCArc⟩


theorem fc1spperm_fine_scale_and_isolated_tris : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      0 < δ_surg →
      ∃ δ_fine : ℝ,
        0 < δ_fine ∧
        δ_fine ≤ δ_surg ∧
        ∀ (M_grid : ℕ)
          (ℒ : List (Fin K₁.n → ℝ))
          (K' : ZHCombMan3)
          (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_minus_K' : Finset (Fin K'.n))
          (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
          (C_star_ref : Finset (Fin K'.n))
          (tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos : List (Finset (Fin K'.n))),
          FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_fine
            (fc1saHandleFuncs E_safe cells_E t_of_cell)
            M_grid ℒ K' ι_K' f_minus_K' ι_ref →
          (∀ f ∈ tris_D_neg, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
          E_safe (BraidClosure.mkR3 0 0 (-(1 / 2 : ℝ))) ∈
            ι_ref '' surf2Carrier K'.n tris_D_neg →
          ι_ref '' surf2Carrier K'.n tris_rem ⊆
            surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) \
              E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2} →
          ι_ref '' surf2Carrier K'.n tris_D_pos ⊆
            E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)} →
          (∀ f ∈ tris_A_left, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
          E_safe (BraidClosure.mkR3 (-1) 0 0) ∈
            ι_ref '' surf2Carrier K'.n tris_A_left →
          (∀ v ∈ fc1saX0Ref K₁ X₀₁ K' ι_ref \ C_star_ref,
            ι_ref (Pi.single v 1) ∈
              surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (¬ (f ⊆ C_star))))) →
          ι_ref '' surf2Carrier K'.n tris_A_right ⊆ E_safe '' fc1spARightDomSet →
          (∃ f_post ∈ tris_D_neg,
            ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_post).Nonempty →
              Disjoint (zhTetFinset t')
                (fc1saX0Ref K₁ X₀₁ K' ι_ref ∪
                  surf2Verts K'.n tris_rem ∪
                  surf2Verts K'.n tris_D_pos)) ∧
          (∃ f_pre ∈ tris_A_left,
            ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_pre).Nonempty →
              Disjoint (zhTetFinset t')
                (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref ∪
                  (fc1saX0Ref K₁ X₀₁ K' ι_ref \ C_star_ref) ∪
                  surf2Verts K'.n tris_rem ∪
                  surf2Verts K'.n tris_A_right) ∧
              (∀ v ∈ zhTetFinset t', ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → v ∉ f_b)) :=
by
  classical
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg hState₁ hSafe hδ_surg
  have hBdryImg : ι₁ '' K₁.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) :=
    hState₁.2.2.2.2.1
  rcases id hSafe with ⟨hCstar_mem, _, hα1_lo, _, _, hδ_sep, hCont_Esafe, hInj_Esafe, _,
    hDisj_Esafe_hom, _, _, hEsafe_Sall, hEsafe_SCstar, _, _, hNeck_sep⟩
  have hHom_mono : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → 0 < β →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    rintro α β hα0 hαβ hβ u ⟨v, hv, rfl⟩
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    let c₁ : ℝ := (β - α) / β
    let c₂ : ℝ := α / β
    have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) (le_of_lt hβ)
    have hc₂ : 0 ≤ c₂ := div_nonneg hα0 (le_of_lt hβ)
    have hc_sum : c₁ + c₂ = 1 := by
      dsimp only [c₁, c₂]
      rw [← add_div, sub_add_cancel, div_self hβ_ne]
    let v' : R3 := c₁ • wtBary3 + c₂ • v
    have hb0 : wtBary3 0 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
    have hb1 : wtBary3 1 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
    have hb2 : wtBary3 2 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
    have hv'_mem : v' ∈ stdTetSet3 := by
      rcases hv with ⟨hv0, hv1, hv2, hvsum⟩
      have h0 : v' 0 = c₁ * (1 / 4) + c₂ * v 0 := by
        simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0]
      have h1 : v' 1 = c₁ * (1 / 4) + c₂ * v 1 := by
        simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1]
      have h2 : v' 2 = c₁ * (1 / 4) + c₂ * v 2 := by
        simp only [v', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb2]
      refine ⟨by rw [h0]; nlinarith, by rw [h1]; nlinarith, by rw [h2]; nlinarith, ?_⟩
      rw [h0, h1, h2]
      nlinarith
    refine ⟨v', hv'_mem, ?_⟩
    dsimp only [v']
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have h1 : 1 - β + β * c₁ = 1 - α := by
      dsimp only [c₁]
      rw [mul_div_cancel₀ _ hβ_ne]
      ring
    have h2 : β * c₂ = α := by
      dsimp only [c₂]
      exact mul_div_cancel₀ _ hβ_ne
    rw [h1, h2]
  have hSub_bdry14_1132 : wtBdryHomTet (1 / 4) ⊆ wtClosedHomTet (11 / 32) :=
    fun _ hu => hHom_mono (by norm_num) (by norm_num) (by norm_num) hu.1
  have hSub_1132_α1 : wtClosedHomTet (11 / 32) ⊆ wtClosedHomTet α₁ :=
    hHom_mono (by norm_num) (by linarith) (by linarith)
  have hComp_simp : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (zhSimplexCarrier N s) := by
    intro N s
    have hBox : IsCompact (Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hEq : zhSimplexCarrier N s =
        (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
        ({w : Fin N → ℝ | (∑ i : Fin N, w i) = 1} ∩
         ⋂ i : Fin N, {w : Fin N → ℝ | (if i ∈ s then (0 : ℝ) else w i) = 0}) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i => ?_⟩,
              fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => ?_⟩⟩
      · by_cases hi : i ∈ s
        · simp [hi]
        · simp [hi, h3 i hi]
      · have h3i := h3 i
        simp only [hi, ↓reduceIte] at h3i
        exact h3i
    have hCl : IsClosed (zhSimplexCarrier N s) := by
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const).inter
          (isClosed_iInter fun i => ?_))
      refine isClosed_eq ?_ continuous_const
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte]
        exact continuous_const
      · simp only [hi, ↓reduceIte]
        exact continuous_apply i
    refine IsCompact.of_isClosed_subset hBox hCl ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin N, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hComp_list : ∀ (N : ℕ) (L : List (Finset (Fin N))),
      IsCompact {w : Fin N → ℝ | ∃ s ∈ L, w ∈ zhSimplexCarrier N s} := by
    intro N L
    induction L with
    | nil =>
      have hEmpty : {w : Fin N → ℝ | ∃ s ∈ ([] : List (Finset (Fin N))), w ∈ zhSimplexCarrier N s} = ∅ := by
        ext w; simp
      rw [hEmpty]
      exact isCompact_empty
    | cons hd tl ih =>
      have hUnion : {w : Fin N → ℝ | ∃ s ∈ hd :: tl, w ∈ zhSimplexCarrier N s} =
          zhSimplexCarrier N hd ∪ {w : Fin N → ℝ | ∃ s ∈ tl, w ∈ zhSimplexCarrier N s} := by
        ext w
        simp [List.mem_cons, or_and_right, exists_or]
      rw [hUnion]
      exact (hComp_simp N hd).union ih
  let S_all : Set (Fin K₁.n → ℝ) := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let S_Cstar : Set (Fin K₁.n → ℝ) :=
    surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
  let S_other : Set (Fin K₁.n → ℝ) :=
    surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (¬ (f ⊆ C_star))))
  have hComp_K1 : IsCompact K₁.carrier := by
    have hEq : K₁.carrier =
        {w : Fin K₁.n → ℝ | ∃ s ∈ K₁.tets.map zhTetFinset, w ∈ zhSimplexCarrier K₁.n s} := by
      ext w
      simp [ZHCombMan3.carrier, List.mem_map]
    rw [hEq]
    exact hComp_list K₁.n (K₁.tets.map zhTetFinset)
  have hComp_Sall : IsCompact S_all := hComp_list K₁.n (fc1SurfTris K₁ X₀₁)
  have hComp_Sother : IsCompact S_other :=
    hComp_list K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (¬ (f ⊆ C_star))))
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_cube1 ?_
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
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hEq : stdTetSet3 =
        {u : R3 | 0 ≤ u 0} ∩ ({u : R3 | 0 ≤ u 1} ∩
          ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1})) := by
      ext u
      simp only [stdTetSet3, Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hCl : IsClosed stdTetSet3 := by
      rw [hEq]
      exact (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine IsCompact.of_isClosed_subset hComp_cube1 hCl ?_
    intro u ⟨hu0, hu1, hu2, husum⟩ i
    fin_cases i
    · change |u 0| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · change |u 1| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · change |u 2| ≤ 1; rw [abs_le]; exact ⟨by linarith, by linarith⟩
  let H_1132 : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32)
  have hCont_embed : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      funext u
      rfl
    rw [hEq]
    exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const)).add
      ((hCont_coord 2).smul continuous_const)
  have hComp_H1132 : IsCompact H_1132 := by
    let g_hom : R3 → (Fin W₁₁.n → ℝ) := fun v =>
      zhStdTetEmbed W₁₁.n t₀ ((1 - (11 / 32 : ℝ)) • wtBary3 + (11 / 32 : ℝ) • v)
    have hEq : H_1132 = g_hom '' stdTetSet3 := by
      ext w
      simp only [H_1132, g_hom, wtClosedHomTet, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [hEq]
    exact hComp_stdTet.image
      (hCont_embed.comp (continuous_const.add (continuous_id.const_smul (11 / 32 : ℝ))))
  let C_hom1132 : Set (Fin K₁.n → ℝ) := K₁.carrier ∩ (ι₁ ⁻¹' H_1132)
  have hComp_Chom : IsCompact C_hom1132 :=
    IsCompact.of_isClosed_subset hComp_K1
      (hComp_K1.isClosed.inter (hComp_H1132.isClosed.preimage ι₁.continuous_of_finiteDimensional))
      Set.inter_subset_left
  let Q_pos : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let D_pos : Set (Fin K₁.n → ℝ) := E_safe '' Q_pos
  have hComp_Qpos : IsCompact Q_pos :=
    IsCompact.of_isClosed_subset hComp_cube1
      (hClosed_cube1.inter (isClosed_eq (hCont_coord 2) continuous_const))
      (fun _ hq => hq.1)
  have hComp_Dpos : IsCompact D_pos :=
    hComp_Qpos.image_of_continuousOn (hCont_Esafe.mono (fun _ hq => hq.1))
  let Q_bad : Set R3 := {q : R3 | q ∈ closedCube3 1 ∧ (1 / 2 ≤ |q 2| ∨ 0 ≤ q 0)}
  have hComp_Qbad : IsCompact Q_bad :=
    IsCompact.of_isClosed_subset hComp_cube1
      (hClosed_cube1.inter
        ((isClosed_le continuous_const (hCont_coord 2).abs).union
          (isClosed_le continuous_const (hCont_coord 0))))
      (fun _ hq => hq.1)
  have hComp_Ebad : IsCompact (E_safe '' Q_bad) :=
    hComp_Qbad.image_of_continuousOn (hCont_Esafe.mono (fun _ hq => hq.1))
  let K_avoid_cap : Set (Fin K₁.n → ℝ) := (S_all ∪ D_pos) ∪ C_hom1132
  let K_avoid_belt0 : Set (Fin K₁.n → ℝ) := ((E_safe '' Q_bad) ∪ C_hom1132) ∪ S_other
  have hComp_avoid_cap : IsCompact K_avoid_cap :=
    (hComp_Sall.union hComp_Dpos).union hComp_Chom
  have hComp_avoid_belt0 : IsCompact K_avoid_belt0 :=
    (hComp_Ebad.union hComp_Chom).union hComp_Sother
  have hEsafe_not_H1132 : ∀ q ∈ closedCube3 1, ι₁ (E_safe q) ∉ H_1132 := by
    intro q hq hInH
    exact Set.disjoint_left.mp hDisj_Esafe_hom
      (Set.mem_image_of_mem ι₁ (Set.mem_image_of_mem E_safe hq))
      (Set.image_mono hSub_1132_α1 hInH)
  let q_cap : R3 := BraidClosure.mkR3 0 0 (-(1 / 2 : ℝ))
  let p_cap : Fin K₁.n → ℝ := E_safe q_cap
  have hq_cap : q_cap ∈ closedCube3 1 := by
    intro i; fin_cases i <;> simp [q_cap, BraidClosure.mkR3]; norm_num
  have hNe_cap : K_avoid_cap.Nonempty := by
    refine ⟨E_safe (BraidClosure.mkR3 0 0 (1 / 2 : ℝ)), Or.inl (Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩)⟩
    · intro i; fin_cases i <;> simp [BraidClosure.mkR3]; norm_num
    · simp [BraidClosure.mkR3]
  have hp_cap_out : p_cap ∉ K_avoid_cap := by
    rintro ((hS | ⟨q, ⟨hq_c, hq2⟩, hEq⟩) | ⟨_, hHom⟩)
    · have hm : max (|q_cap 0|) (|q_cap 1|) = 1 := (hEsafe_Sall q_cap hq_cap).mp hS
      simp [q_cap, BraidClosure.mkR3] at hm
    · have hqq : q = q_cap := hInj_Esafe hq_c hq_cap hEq
      rw [hqq] at hq2
      simp [q_cap, BraidClosure.mkR3] at hq2
      norm_num at hq2
    · exact hEsafe_not_H1132 q_cap hq_cap hHom
  obtain ⟨z_cap, hz_cap_mem, hz_cap_min⟩ :=
    hComp_avoid_cap.exists_isMinOn hNe_cap (continuous_const.dist continuous_id).continuousOn
  let δ_cap : ℝ := dist p_cap z_cap
  have hδ_cap_pos : 0 < δ_cap :=
    dist_pos.mpr (fun hEq => hp_cap_out (hEq ▸ hz_cap_mem))
  have hSep_cap : ∀ z ∈ K_avoid_cap, δ_cap ≤ dist p_cap z :=
    isMinOn_iff.mp hz_cap_min
  let q_belt : R3 := BraidClosure.mkR3 (-1) 0 0
  let p_belt : Fin K₁.n → ℝ := E_safe q_belt
  have hq_belt : q_belt ∈ closedCube3 1 := by
    intro i; fin_cases i <;> simp [q_belt, BraidClosure.mkR3]
  have hNe_belt0 : K_avoid_belt0.Nonempty := by
    refine ⟨E_safe (BraidClosure.mkR3 0 0 0), Or.inl (Or.inl ⟨_, ⟨?_, Or.inr ?_⟩, rfl⟩)⟩
    · intro i; fin_cases i <;> simp [BraidClosure.mkR3]
    · simp [BraidClosure.mkR3]
  have hp_belt_out : p_belt ∉ K_avoid_belt0 := by
    rintro ((⟨q, ⟨hq_c, hbad⟩, hEq⟩ | ⟨_, hHom⟩) | hOther)
    · have hqq : q = q_belt := hInj_Esafe hq_c hq_belt hEq
      rw [hqq] at hbad
      simp [q_belt, BraidClosure.mkR3] at hbad
      norm_num at hbad
    · exact hEsafe_not_H1132 q_belt hq_belt hHom
    · obtain ⟨x_star, _, hx_star⟩ := Finset.mem_image.mp hCstar_mem
      have hm_belt : max (|q_belt 0|) (|q_belt 1|) = 1 := by
        simp [q_belt, BraidClosure.mkR3]
      have hp_Cstar : p_belt ∈ S_Cstar := hEsafe_SCstar q_belt hq_belt hm_belt
      rcases hp_Cstar with ⟨f₁, hf₁_flt, hp₁⟩
      have hf₁_sub : f₁ ⊆ C_star := of_decide_eq_true (List.mem_filter.mp hf₁_flt).2
      rcases hOther with ⟨f₂, hf₂_flt, hp₂⟩
      obtain ⟨hf₂_mem, hf₂_dec⟩ := List.mem_filter.mp hf₂_flt
      have hf₂_not : ¬ (f₂ ⊆ C_star) := of_decide_eq_true hf₂_dec
      have hf₂_X0 : f₂ ⊆ X₀₁ :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf₂_mem).1)).1
      have hEx_pos : ∃ i₀ : Fin K₁.n, 0 < p_belt i₀ := by
        by_contra hNo
        have hZero : ∀ i : Fin K₁.n, p_belt i = 0 :=
          fun i => le_antisymm (not_lt.mp (fun hlt => hNo ⟨i, hlt⟩)) (hp₁.1 i)
        have hSum0 : ∑ i : Fin K₁.n, p_belt i = 0 :=
          Finset.sum_eq_zero (fun i _ => hZero i)
        linarith [hp₁.2.1]
      obtain ⟨i₀, hi₀_pos⟩ := hEx_pos
      have hi₀_ne : p_belt i₀ ≠ 0 := ne_of_gt hi₀_pos
      have hi₀_f1 : i₀ ∈ f₁ := by
        by_contra hni; exact hi₀_ne (hp₁.2.2 i₀ hni)
      have hi₀_f2 : i₀ ∈ f₂ := by
        by_contra hni; exact hi₀_ne (hp₂.2.2 i₀ hni)
      have hi₀_comp : i₀ ∈ fc1CompVerts K₁ X₀₁ x_star := by
        rw [hx_star]; exact hf₁_sub hi₀_f1
      simp only [fc1CompVerts, Finset.mem_filter] at hi₀_comp
      apply hf₂_not
      intro u hu
      rw [← hx_star]
      simp only [fc1CompVerts, Finset.mem_filter]
      exact ⟨hf₂_X0 hu, Relation.ReflTransGen.tail hi₀_comp.2 ⟨f₂, hf₂_mem, hi₀_f2, hu⟩⟩
  obtain ⟨z_belt, hz_belt_mem, hz_belt_min⟩ :=
    hComp_avoid_belt0.exists_isMinOn hNe_belt0 (continuous_const.dist continuous_id).continuousOn
  let δ_belt0 : ℝ := dist p_belt z_belt
  have hδ_belt0_pos : 0 < δ_belt0 :=
    dist_pos.mpr (fun hEq => hp_belt_out (hEq ▸ hz_belt_mem))
  have hSep_belt0 : ∀ z ∈ K_avoid_belt0, δ_belt0 ≤ dist p_belt z :=
    isMinOn_iff.mp hz_belt_min
  let δ_min : ℝ := min δ_cap (min δ_sep δ_belt0)
  have hδ_min_pos : 0 < δ_min :=
    lt_min hδ_cap_pos (lt_min hδ_sep hδ_belt0_pos)
  let δ_fine : ℝ := min δ_surg ((1 / 3 : ℝ) * δ_min)
  have hδ_fine_pos : 0 < δ_fine :=
    lt_min hδ_surg (by linarith)
  have hδ_fine_le_min3 : δ_fine ≤ (1 / 3 : ℝ) * δ_min := min_le_right _ _
  have hmin_le_cap : δ_min ≤ δ_cap := min_le_left _ _
  have hmin_le_sep : δ_min ≤ δ_sep := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmin_le_belt0 : δ_min ≤ δ_belt0 := le_trans (min_le_right _ _) (min_le_right _ _)
  have h2δ_cap : 2 * δ_fine < δ_cap := by linarith
  have h2δ_sep : 2 * δ_fine < δ_sep := by linarith
  have h2δ_belt0 : 2 * δ_fine < δ_belt0 := by linarith
  refine ⟨δ_fine, hδ_fine_pos, min_le_left _ _, ?_⟩
  intro M_grid ℒ K' ι_K' f_minus_K' ι_ref C_star_ref
    tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
    hArrFine hTet_Dneg hPcap_mem hRem_sub hDpos_sub hTet_AL hPbelt_mem hSep_other hAR_sub
  rcases id hArrFine with ⟨_, _, _, _, hIota_comp, _, hCarr_ref, hBdry_ref, _, _, _, _,
    hMesh_nonHom, _⟩
  have hSingle_mem : ∀ {N : ℕ} {s : Finset (Fin N)} {v : Fin N},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N s := by
    intro N s v hv
    refine ⟨fun i => ?_, Fintype.sum_pi_single' v (1 : ℝ), fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · have hne : i ≠ v := fun h => hi (by rw [h]; exact hv)
      rw [Pi.single_eq_of_ne hne]
  have hVert_in_surf : ∀ {tris : List (Finset (Fin K'.n))} {v : Fin K'.n},
      v ∈ surf2Verts K'.n tris → Pi.single v (1 : ℝ) ∈ surf2Carrier K'.n tris := by
    intro tris v hv
    obtain ⟨_, f, hf, hvf⟩ := Finset.mem_filter.mp hv
    exact ⟨f, hf, hSingle_mem hvf⟩
  have hTetVert_in_K1 : ∀ {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t' ∈ K'.tets → ∀ {v : Fin K'.n}, v ∈ zhTetFinset t' →
        ι_ref (Pi.single v 1) ∈ K₁.carrier := by
    intro t' ht' v hv
    rw [← hCarr_ref]
    exact Set.mem_image_of_mem ι_ref ⟨t', ht', hSingle_mem hv⟩
  have two_hop_dist_lt : ∀ (p_star : Fin K₁.n → ℝ) (K_avoid : Set (Fin K₁.n → ℝ))
      (δ_star : ℝ) (f_star : Finset (Fin K'.n))
      (t'₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (z₀ : Fin K'.n → ℝ),
      ι₁ p_star ∉ H_1132 →
      C_hom1132 ⊆ K_avoid →
      2 * δ_fine < δ_star →
      (∀ z ∈ K_avoid, δ_star ≤ dist p_star z) →
      t'₀ ∈ K'.tets →
      f_star ⊆ zhTetFinset t'₀ →
      z₀ ∈ zhSimplexCarrier K'.n f_star →
      ι_ref z₀ = p_star →
      ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ f_star).Nonempty →
      ∀ v ∈ zhTetFinset t',
        dist p_star (ι_ref (Pi.single v 1)) < 2 * δ_fine ∧
        ι_ref (Pi.single v 1) ∉ K_avoid := by
    intro p_star K_avoid δ_star f_star t'₀ z₀
      hp_not_H hChom_sub h2δ hSep ht'₀ hf_sub hz₀ hz₀_eq
      t' ht' hNonemp v hv
    have hz₀_t0 : z₀ ∈ zhSimplexCarrier K'.n (zhTetFinset t'₀) :=
      ⟨hz₀.1, hz₀.2.1, fun i hi => hz₀.2.2 i (fun hf => hi (hf_sub hf))⟩
    have hNotSub₀ : ¬ (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'₀) ⊆ H_1132) := by
      intro hSub
      have hIn : ι_K' z₀ ∈ H_1132 := hSub (Set.mem_image_of_mem ι_K' hz₀_t0)
      rw [hIota_comp z₀, hz₀_eq] at hIn
      exact hp_not_H hIn
    have hMesh₀ := (hMesh_nonHom t'₀ ht'₀ hNotSub₀).1
    obtain ⟨u₀, hu₀_inter⟩ := hNonemp
    obtain ⟨hu₀_t', hu₀_f⟩ := Finset.mem_inter.mp hu₀_inter
    have hz₀_exp : z₀ = ∑ w ∈ f_star, z₀ w • Pi.single w (1 : ℝ) := by
      ext i
      rw [Finset.sum_apply]
      have hTerm : ∀ w : Fin K'.n, (z₀ w • Pi.single w (1 : ℝ)) i = Pi.single w (z₀ w) i := by
        intro w
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      simp_rw [hTerm, Finset.sum_pi_single]
      by_cases hi : i ∈ f_star
      · simp [hi]
      · simp [hi, hz₀.2.2 i hi]
    have hSum1 : ∑ w ∈ f_star, z₀ w = 1 :=
      (Finset.sum_subset (Finset.subset_univ f_star) (fun w _ hw => hz₀.2.2 w hw)).trans hz₀.2.1
    have hp_exp : p_star = ∑ w ∈ f_star, z₀ w • ι_ref (Pi.single w 1) := by
      rw [← hz₀_eq]
      conv_lhs => rw [hz₀_exp]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun w _ => map_smul ι_ref (z₀ w) (Pi.single w 1))
    have hu₀_exp : ι_ref (Pi.single u₀ 1) = ∑ w ∈ f_star, z₀ w • ι_ref (Pi.single u₀ 1) := by
      rw [← Finset.sum_smul, hSum1, one_smul]
    have hHop1 : dist p_star (ι_ref (Pi.single u₀ 1)) ≤ δ_fine := by
      rw [dist_eq_norm, show p_star - ι_ref (Pi.single u₀ 1) =
        ∑ w ∈ f_star, z₀ w • (ι_ref (Pi.single w 1) - ι_ref (Pi.single u₀ 1)) by
          conv_lhs => rw [hp_exp, hu₀_exp]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun w _ => (smul_sub _ _ _).symm)]
      calc ‖∑ w ∈ f_star, z₀ w • (ι_ref (Pi.single w 1) - ι_ref (Pi.single u₀ 1))‖
          ≤ ∑ w ∈ f_star, z₀ w * δ_fine := by
            refine norm_sum_le_of_le f_star (fun w hw => ?_)
            rw [norm_smul, Real.norm_of_nonneg (hz₀.1 w), ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left
              (le_of_lt (hMesh₀ w (hf_sub hw) u₀ (hf_sub hu₀_f))) (hz₀.1 w)
        _ = δ_fine := by rw [← Finset.sum_mul, hSum1, one_mul]
    have hu₀_not_avoid : ι_ref (Pi.single u₀ 1) ∉ K_avoid := by
      intro hIn
      have := hSep _ hIn
      linarith
    have hu₀_not_Chom : ι_ref (Pi.single u₀ 1) ∉ C_hom1132 :=
      fun hIn => hu₀_not_avoid (hChom_sub hIn)
    have hNotSub_t' : ¬ (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ H_1132) := by
      intro hSub
      have hInH : ι_K' (Pi.single u₀ 1) ∈ H_1132 :=
        hSub (Set.mem_image_of_mem ι_K' (hSingle_mem hu₀_t'))
      rw [hIota_comp] at hInH
      exact hu₀_not_Chom ⟨hTetVert_in_K1 ht' hu₀_t', hInH⟩
    have hHop2 : dist (ι_ref (Pi.single u₀ 1)) (ι_ref (Pi.single v 1)) < δ_fine :=
      (hMesh_nonHom t' ht' hNotSub_t').1 u₀ hu₀_t' v hv
    have hDist2 : dist p_star (ι_ref (Pi.single v 1)) < 2 * δ_fine := by
      linarith [dist_triangle p_star (ι_ref (Pi.single u₀ 1)) (ι_ref (Pi.single v 1))]
    refine ⟨hDist2, fun hIn => ?_⟩
    have := hSep _ hIn
    linarith
  let A_open : Set (Fin K₁.n → ℝ) :=
    E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  refine ⟨?_, ?_⟩
  · rcases hPcap_mem with ⟨z₀, ⟨f_post, hf_post, hz₀⟩, hz₀_eq⟩
    obtain ⟨t'₀, ht'₀, hf_post_sub⟩ := hTet_Dneg f_post hf_post
    refine ⟨f_post, hf_post, fun t' ht' hNonemp => Finset.disjoint_left.mpr fun v hv hv_bad => ?_⟩
    have hv_not : ι_ref (Pi.single v 1) ∉ K_avoid_cap :=
      (two_hop_dist_lt p_cap K_avoid_cap δ_cap f_post t'₀ z₀
        (hEsafe_not_H1132 q_cap hq_cap) Set.subset_union_right h2δ_cap hSep_cap
        ht'₀ hf_post_sub hz₀ hz₀_eq t' ht' hNonemp v hv).2
    rcases Finset.mem_union.mp hv_bad with hv_12 | hv_Dpos
    · rcases Finset.mem_union.mp hv_12 with hv_ref | hv_rem
      · exact hv_not (Or.inl (Or.inl (Finset.mem_filter.mp hv_ref).2))
      · have hw_rem := hRem_sub (Set.mem_image_of_mem ι_ref (hVert_in_surf hv_rem))
        exact hv_not (Or.inl (Or.inl hw_rem.1))
    · have hw_Dpos := hDpos_sub (Set.mem_image_of_mem ι_ref (hVert_in_surf hv_Dpos))
      exact hv_not (Or.inl (Or.inr hw_Dpos))
  · rcases hPbelt_mem with ⟨z₀, ⟨f_pre, hf_pre, hz₀⟩, hz₀_eq⟩
    obtain ⟨t'₀, ht'₀, hf_pre_sub⟩ := hTet_AL f_pre hf_pre
    refine ⟨f_pre, hf_pre, fun t' ht' hNonemp => ?_⟩
    have hV_props : ∀ v ∈ zhTetFinset t',
        dist p_belt (ι_ref (Pi.single v 1)) < 2 * δ_fine ∧
        ι_ref (Pi.single v 1) ∉ K_avoid_belt0 ∧
        ι_ref (Pi.single v 1) ∉ S_all \ A_open := by
      intro v hv
      obtain ⟨hDist_v, hw_not⟩ :=
        two_hop_dist_lt p_belt K_avoid_belt0 δ_belt0 f_pre t'₀ z₀
          (hEsafe_not_H1132 q_belt hq_belt)
          (Set.subset_union_right.trans Set.subset_union_left)
          h2δ_belt0 hSep_belt0 ht'₀ hf_pre_sub hz₀ hz₀_eq t' ht' hNonemp v hv
      refine ⟨hDist_v, hw_not, ?_⟩
      rintro ⟨hw_Sall, hw_not_A⟩
      have hp_neck : p_belt ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ |q 2| ≤ 1 / 2} := by
        refine ⟨q_belt, ⟨hq_belt, ?_⟩, rfl⟩
        simp [q_belt, BraidClosure.mkR3]
      have hDist_sep : dist (ι_ref (Pi.single v 1)) p_belt < δ_sep := by
        rw [dist_comm]
        linarith
      rcases hNeck_sep p_belt hp_neck (ι_ref (Pi.single v 1)) (hTetVert_in_K1 ht' hv) hDist_sep with
        ⟨q, ⟨hq_c, _⟩, hEq_q⟩ | ⟨hw_not_Sall, _⟩
      · have hq_Sall : E_safe q ∈ S_all := hEq_q ▸ hw_Sall
        have hq_max : max (|q 0|) (|q 1|) = 1 := (hEsafe_Sall q hq_c).mp hq_Sall
        have hq2_ge : 1 / 2 ≤ |q 2| := by
          by_contra hlt
          exact hw_not_A ⟨q, ⟨hq_c, hq_max, not_le.mp hlt⟩, hEq_q⟩
        exact hw_not (Or.inl (Or.inl ⟨q, ⟨hq_c, Or.inl hq2_ge⟩, hEq_q⟩))
      · exact hw_not_Sall hw_Sall
    refine ⟨Finset.disjoint_left.mpr fun v hv hv_bad => ?_, fun v hv f_b hf_b hv_fb => ?_⟩
    · obtain ⟨_, hw_not, hw_not_rem⟩ := hV_props v hv
      rcases Finset.mem_union.mp hv_bad with hv_123 | hv_AR
      · rcases Finset.mem_union.mp hv_123 with hv_12 | hv_rem
        · rcases Finset.mem_union.mp hv_12 with hv_prime | hv_other
          · rcases (Finset.mem_filter.mp hv_prime).2 with hRemCase | ⟨q, ⟨hq_c, hq2⟩, hEq_q⟩
            · exact hw_not_rem hRemCase
            · have hq2_ge : 1 / 2 ≤ |q 2| := by
                rcases hq2 with h | h <;> rw [h] <;> norm_num
              exact hw_not (Or.inl (Or.inl ⟨q, ⟨hq_c, Or.inl hq2_ge⟩, hEq_q⟩))
          · exact hw_not (Or.inr (hSep_other v hv_other))
        · exact hw_not_rem (hRem_sub (Set.mem_image_of_mem ι_ref (hVert_in_surf hv_rem)))
      · rcases hAR_sub (Set.mem_image_of_mem ι_ref (hVert_in_surf hv_AR)) with ⟨q, hq_AR, hEq_q⟩
        exact hw_not (Or.inl (Or.inl ⟨q, ⟨hq_AR.1, Or.inr hq_AR.2.2.2⟩, hEq_q⟩))
    · obtain ⟨_, hw_not, _⟩ := hV_props v hv
      have hw_bdry : ι_ref (Pi.single v 1) ∈ K₁.bdryCarrier := by
        rw [← hBdry_ref]
        exact Set.mem_image_of_mem ι_ref ⟨f_b, hf_b, hSingle_mem hv_fb⟩
      have hι1_bdry : ι₁ (ι_ref (Pi.single v 1)) ∈
          zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
        rw [← hBdryImg]
        exact Set.mem_image_of_mem ι₁ hw_bdry
      have hInH : ι₁ (ι_ref (Pi.single v 1)) ∈ H_1132 :=
        Set.image_mono hSub_bdry14_1132 hι1_bdry
      exact hw_not (Or.inl (Or.inr ⟨hTetVert_in_K1 ht' hv, hInH⟩))


theorem fc1spperm_presurgery_and_bystander_perm : FC1SPSquarePatchToolkit →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_fine : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_fine
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SASurgeryCoreSpec W₁₁ t₀ K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_K' ι_ref →
      (let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
       let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
       let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
       let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
       let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
       IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) ∧
       surf2Verts K'.n (fc1SurfTris K' X₀_ref) = X₀_ref ∧
       (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref)) ∧
       (∀ v_old ∈ X₀₁, ∃! v_new ∈ X₀_ref, ι_ref (Pi.single v_new 1) = Pi.single v_old 1) ∧
       (∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
         let E_sub := @Finset.filter _
           (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old)
           (Classical.decPred _) (surf2Edges K'.n (fc1SurfTris K' X₀_ref))
         let V_sub := @Finset.filter _
           (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
           (Classical.decPred _) X₀_ref
         E_sub.Nonempty ∧ V_sub.card = E_sub.card + 1) ∧
       (∀ f_old ∈ fc1SurfTris K₁ X₀₁,
         let tris_f := (fc1SurfTris K' X₀_ref).filter
           (fun f' => @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old)
             (Classical.propDecidable _))
         IsFC1SContractiblePatch K'.n tris_f ∧
         surf2Verts K'.n tris_f = @Finset.filter _
           (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)
           (Classical.decPred _) X₀_ref ∧
         surf2Edges K'.n tris_f = @Finset.filter _
           (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old)
           (Classical.decPred _) (surf2Edges K'.n (fc1SurfTris K' X₀_ref))) ∧
       (∀ f' ∈ fc1SurfTris K' X₀_ref,
         ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
           ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old) ∧
       (∀ e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref),
         (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
           ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∨
         ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
             ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∧
           ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
             ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old)) ∧
       (∀ v' ∈ X₀_ref,
         (∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
           ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old) ∨
         (∃! f_old ∈ fc1SurfTris K₁ X₀₁,
           ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)) ∧
       ∃ C_star_ref ∈ fc1SurfComps K' X₀_ref,
         ι_ref '' surf2Carrier K'.n
             ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))) =
           surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) ∧
         (∀ C_r ∈ fc1SurfComps K' X₀_ref, C_r ≠ C_star_ref →
           C_r ∈ fc1SurfComps K' X₀' ∧
           List.Perm
             ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)))
             ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_r)))) ∧
         (∀ v ∈ X₀_ref \ C_star_ref,
           ι_ref (Pi.single v 1) ∈
             surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (¬ (f ⊆ C_star))))) ∧
         (let postComps := (fc1SurfComps K' X₀').filter
            (fun C' => C' ∉ (fc1SurfComps K' X₀_ref).erase C_star_ref)
          let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
          let tris_post := (fc1SurfTris K' X₀').filter
            (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
          (∀ f' : Finset (Fin K'.n),
            f' ∈ tris_pre ↔
              f' ∈ fc1SurfTris K' X₀_ref ∧
              ι_ref '' zhSimplexCarrier K'.n f' ⊆
                surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))) ∧
          (∀ f' : Finset (Fin K'.n),
            f' ∈ tris_post ↔
              f' ∈ fc1SurfTris K' X₀' ∧
              ι_ref '' zhSimplexCarrier K'.n f' ⊆
                (surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) \
                  A_open) ∪ D_neg ∪ D_pos))) :=
by
  intro hTk W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell
    δ_fine M_grid ℒ K' ι_K' f_minus_K' ι_ref hState₁ hSafe hArrFine hCore
  rcases hTk with ⟨_, hTk_nonfold, hTk_patch_full, hTk_triSq, _⟩
  rcases hState₁ with ⟨hManK1, _, _, _, _, _, _, _, _, hClosed1, hVerts1, hNoTet1, _⟩
  rcases hManK1 with ⟨_, _, hTetCard1, hVertInTet1, _⟩
  rcases hSafe with ⟨hCstar_mem, _, _, _, _, _, _, _, _, _, _, _, hEsafe_Sall, hEsafe_SCstar, _⟩
  rcases hArrFine with ⟨hShellK', _, _, _, _, hInj_ref, hCarr_ref, _, _, _, hTetSub, _, _, hChain⟩
  rcases hShellK'.1 with ⟨_, _, hTetCard', hVertInTet', _⟩
  rcases hCore with ⟨hClosed_prime, _, _, _, _, _, _, _, _,
    hClosed_ref, hVerts_ref, hZeroChord_ref, hTris_ref_iff, hCarr_all, hTris_prime_iff, _⟩
  dsimp only
  classical
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
  let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
  let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
  let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
  let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
  let supp : (Fin K₁.n → ℝ) → Finset (Fin K₁.n) :=
    fun w => Finset.univ.filter (fun j => 0 < w j)
  let bary : Finset (Fin K'.n) → (Fin K'.n → ℝ) :=
    fun s' => (s'.card : ℝ)⁻¹ • ∑ v' ∈ s', Pi.single v' (1 : ℝ)

  
  have hSingleSimp : ∀ {N : ℕ} (v : Fin N) (s : Finset (Fin N)),
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N s := by
    intro N v s hvs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · simp
    · have hne : i ≠ v := fun h => hi (h ▸ hvs)
      simp [hne]

  have hSimpMono : ∀ {N : ℕ} {s₁ s₂ : Finset (Fin N)},
      s₁ ⊆ s₂ → zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs₁ => hi (hsub hs₁))⟩

  have hVertCarr' : ∀ v' : Fin K'.n, Pi.single v' (1 : ℝ) ∈ K'.carrier := by
    intro v'
    obtain ⟨t', ht', hv'⟩ := hVertInTet' v'
    exact ⟨t', ht', hSingleSimp v' (zhTetFinset t') hv'⟩

  have hVertImgProps : ∀ v' : Fin K'.n,
      (∀ j : Fin K₁.n, 0 ≤ ι_ref (Pi.single v' 1) j) ∧
      (∑ j : Fin K₁.n, ι_ref (Pi.single v' 1) j = 1) := by
    intro v'
    have hmem : ι_ref (Pi.single v' 1) ∈ K₁.carrier := by
      rw [← hCarr_ref]
      exact ⟨Pi.single v' 1, hVertCarr' v', rfl⟩
    rcases hmem with ⟨t, _, hw⟩
    exact ⟨hw.1, hw.2.1⟩

  have hUnitSupp : ∀ {w : Fin K₁.n → ℝ},
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      (supp w).Nonempty ∧ ∀ s : Finset (Fin K₁.n), w ∈ zhSimplexCarrier K₁.n s ↔ supp w ⊆ s := by
    intro w hnn hsum
    refine ⟨?_, fun s => ⟨?_, ?_⟩⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero : ∀ j : Fin K₁.n, w j = 0 := by
        intro j
        have hj : j ∉ supp w := by rw [hemp]; exact Finset.notMem_empty j
        have hle : ¬ (0 < w j) := by simpa [supp] using hj
        linarith [hnn j]
      have hsum0 : ∑ j : Fin K₁.n, w j = 0 := Finset.sum_eq_zero (fun j _ => hzero j)
      linarith
    · intro hw j hj
      have hj_pos : 0 < w j := (Finset.mem_filter.mp hj).2
      by_contra hj_not
      linarith [hw.2.2 j hj_not]
    · intro hsub
      refine ⟨hnn, hsum, fun j hj => ?_⟩
      have hj_not : j ∉ supp w := fun hm => hj (hsub hm)
      have hle : ¬ (0 < w j) := by simpa [supp] using hj_not
      linarith [hnn j]

  have hSuppVert : ∀ v' : Fin K'.n,
      (supp (ι_ref (Pi.single v' 1))).Nonempty ∧
      ∀ s : Finset (Fin K₁.n),
        ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n s ↔
          supp (ι_ref (Pi.single v' 1)) ⊆ s := by
    intro v'
    obtain ⟨hnn, hsum⟩ := hVertImgProps v'
    exact hUnitSupp hnn hsum

  have hBaryMem : ∀ (s' : Finset (Fin K'.n)), s'.Nonempty →
      bary s' ∈ zhSimplexCarrier K'.n s' ∧ ∀ v' ∈ s', 0 < bary s' v' := by
    intro s' hs'
    have hcard_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs')
    have hval : ∀ i : Fin K'.n, bary s' i = if i ∈ s' then (s'.card : ℝ)⁻¹ else 0 := by
      intro i
      simp [bary, Finset.sum_apply, Pi.single_apply]
    refine ⟨⟨fun i => ?_, ?_, fun i hi => ?_⟩, fun v' hv' => ?_⟩
    · rw [hval i]; split_ifs <;> positivity
    · simp only [hval]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hcard_pos)]
    · simp [hval i, hi]
    · simp [hval v', hv', hs']

  have hDecompZ : ∀ {s' : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      z ∈ zhSimplexCarrier K'.n s' →
      z = ∑ v' ∈ s', z v' • Pi.single v' (1 : ℝ) := by
    intro s' z hz
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hi : i ∈ s'
    · simp [hi]
    · rw [hz.2.2 i hi]
      symm
      refine Finset.sum_eq_zero (fun v' hv' => ?_)
      have hne : i ≠ v' := fun h => hi (h ▸ hv')
      simp [hne]

  have hSuppBary : ∀ (s' : Finset (Fin K'.n)) (s : Finset (Fin K₁.n)),
      s'.Nonempty →
      (ι_ref '' zhSimplexCarrier K'.n s' ⊆ zhSimplexCarrier K₁.n s ↔
        supp (ι_ref (bary s')) ⊆ s) ∧
      supp (ι_ref (bary s')) = s'.biUnion (fun v' => supp (ι_ref (Pi.single v' 1))) := by
    intro s' s hs'
    have hcard_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs')
    have hinv_pos : 0 < (s'.card : ℝ)⁻¹ := inv_pos.mpr hcard_pos
    have hbary_apply : ∀ j : Fin K₁.n,
        ι_ref (bary s') j = (s'.card : ℝ)⁻¹ * ∑ v' ∈ s', ι_ref (Pi.single v' 1) j := by
      intro j
      dsimp only [bary]
      rw [map_smul, map_sum]
      simp [Finset.sum_apply]
    have hSuppEq : supp (ι_ref (bary s')) =
        s'.biUnion (fun v' => supp (ι_ref (Pi.single v' 1))) := by
      ext j
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        hbary_apply]
      constructor
      · intro hpos
        have hsum_pos : 0 < ∑ v' ∈ s', ι_ref (Pi.single v' 1) j :=
          (mul_pos_iff_of_pos_left hinv_pos).mp hpos
        by_contra hall
        simp only [not_exists, not_and, not_lt] at hall
        have hsum0 : ∑ v' ∈ s', ι_ref (Pi.single v' 1) j = 0 :=
          Finset.sum_eq_zero (fun v' hv' => le_antisymm (hall v' hv') ((hVertImgProps v').1 j))
        linarith
      · rintro ⟨v'₀, hv'₀, hpos₀⟩
        refine mul_pos hinv_pos (lt_of_lt_of_le hpos₀ ?_)
        exact Finset.single_le_sum (fun v' _ => (hVertImgProps v').1 j) hv'₀
    refine ⟨⟨?_, ?_⟩, hSuppEq⟩
    · intro hsub
      have hmem : ι_ref (bary s') ∈ zhSimplexCarrier K₁.n s :=
        hsub ⟨bary s', (hBaryMem s' hs').1, rfl⟩
      intro j hj
      have hj_pos : 0 < ι_ref (bary s') j := (Finset.mem_filter.mp hj).2
      by_contra hj_not
      linarith [hmem.2.2 j hj_not]
    · intro hsub y hy
      rcases hy with ⟨z, hz, rfl⟩
      have hz_eq := hDecompZ hz
      have hiz_apply : ∀ j : Fin K₁.n,
          ι_ref z j = ∑ v' ∈ s', z v' * ι_ref (Pi.single v' 1) j := by
        intro j
        conv_lhs => rw [hz_eq]
        rw [map_sum]
        simp [Finset.sum_apply, map_smul]
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · rw [hiz_apply j]
        exact Finset.sum_nonneg (fun v' _ => mul_nonneg (hz.1 v') ((hVertImgProps v').1 j))
      · simp only [hiz_apply]
        rw [Finset.sum_comm]
        have h1 : ∑ x ∈ s', ∑ y : Fin K₁.n, z x * ι_ref (Pi.single x 1) y = ∑ x ∈ s', z x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum, (hVertImgProps x).2, mul_one]
        rw [h1]
        have h2 : ∑ x ∈ s', z x = ∑ x : Fin K'.n, z x :=
          Finset.sum_subset (Finset.subset_univ s') (fun x _ hx => hz.2.2 x hx)
        rw [h2, hz.2.1]
      · rw [hiz_apply j]
        refine Finset.sum_eq_zero (fun v' hv' => ?_)
        have hj_not_supp : j ∉ supp (ι_ref (Pi.single v' 1)) := by
          intro hm
          apply hj
          apply hsub
          rw [hSuppEq]
          exact Finset.mem_biUnion.mpr ⟨v', hv', hm⟩
        have hle : ¬ (0 < ι_ref (Pi.single v' 1) j) := by simpa [supp] using hj_not_supp
        have hzero : ι_ref (Pi.single v' 1) j = 0 :=
          le_antisymm (not_lt.mp hle) ((hVertImgProps v').1 j)
        rw [hzero, mul_zero]

  
  have hInjOnTriple : ∀ (j₀ j₁ j₂ : Fin K₁.n) {y₁ y₂ : Fin K₁.n → ℝ},
      y₁ ∈ zhSimplexCarrier K₁.n {j₀, j₁, j₂} →
      y₂ ∈ zhSimplexCarrier K₁.n {j₀, j₁, j₂} →
      y₁ j₁ = y₂ j₁ → y₁ j₂ = y₂ j₂ → y₁ = y₂ := by
    intro j₀ j₁ j₂ y₁ y₂ hy₁ hy₂ heq1 heq2
    have herase : ∀ i ∈ (Finset.univ : Finset (Fin K₁.n)).erase j₀, y₁ i = y₂ i := by
      intro i hi
      have hne0 : i ≠ j₀ := (Finset.mem_erase.mp hi).1
      by_cases h1 : i = j₁
      · exact h1 ▸ heq1
      · by_cases h2 : i = j₂
        · exact h2 ▸ heq2
        · have hnot : i ∉ ({j₀, j₁, j₂} : Finset (Fin K₁.n)) := by simp [hne0, h1, h2]
          rw [hy₁.2.2 i hnot, hy₂.2.2 i hnot]
    have hsum_er : ∑ i ∈ (Finset.univ : Finset (Fin K₁.n)).erase j₀, y₁ i =
        ∑ i ∈ (Finset.univ : Finset (Fin K₁.n)).erase j₀, y₂ i :=
      Finset.sum_congr rfl herase
    have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Fin K₁.n)) y₁ (Finset.mem_univ j₀)
    have hs2 := Finset.add_sum_erase (Finset.univ : Finset (Fin K₁.n)) y₂ (Finset.mem_univ j₀)
    have heq0 : y₁ j₀ = y₂ j₀ := by linarith [hy₁.2.1, hy₂.2.1]
    ext i
    by_cases h0 : i = j₀
    · exact h0 ▸ heq0
    · exact herase i (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ i⟩)

  
  have hNoTet_ref : ∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ X₀_ref) := by
    intro t' ht' hSub
    have hcard4 : (zhTetFinset t').card = 4 := hTetCard' t' ht'
    obtain ⟨v₀, v₁, v₂, v₃, hv01, hv02, hv03, hv12, hv13, hv23, ht'_eq⟩ :=
      Finset.card_eq_four.mp hcard4
    let u : Fin 4 → Fin K'.n := ![v₀, v₁, v₂, v₃]
    have hu_inj : Function.Injective u := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [u] at hab <;> first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
    have hu_mem : ∀ k : Fin 4, u k ∈ zhTetFinset t' := by
      intro k; rw [ht'_eq]; fin_cases k <;> simp [u]
    obtain ⟨t, ht, hSubTet⟩ := hTetSub t' ht'
    let s_t : Finset (Fin K₁.n) := zhTetFinset t ∩ X₀₁
    let w : Fin 4 → (Fin K₁.n → ℝ) := fun k => ι_ref (Pi.single (u k) 1)
    have hw_in_st : ∀ k : Fin 4, w k ∈ zhSimplexCarrier K₁.n s_t := by
      intro k
      have huk_X : u k ∈ X₀_ref := hSub (hu_mem k)
      have hw_tet : w k ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
        hSubTet ⟨Pi.single (u k) 1, hSingleSimp (u k) (zhTetFinset t') (hu_mem k), rfl⟩
      have hw_surf : w k ∈ S_all := (Finset.mem_filter.mp huk_X).2
      rcases hw_surf with ⟨f_old, hf_old, hw_fold⟩
      have hf_sub_X : f_old ⊆ X₀₁ := by
        have hm := (List.mem_filter.mp hf_old).1
        exact (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hm)).1
      rw [(hSuppVert (u k)).2 s_t]
      refine Finset.subset_inter ?_ ?_
      · exact ((hSuppVert (u k)).2 (zhTetFinset t)).mp hw_tet
      · exact (((hSuppVert (u k)).2 f_old).mp hw_fold).trans hf_sub_X
    have hst_ne : s_t.Nonempty := by
      obtain ⟨j, hj⟩ := (hSuppVert (u 0)).1
      exact ⟨j, ((hSuppVert (u 0)).2 s_t).mp (hw_in_st 0) hj⟩
    have hst_ge1 : 1 ≤ s_t.card := Finset.card_pos.mpr hst_ne
    have hst_le3 : s_t.card ≤ 3 := by
      have hle4 : s_t.card ≤ 4 := by
        rw [← hTetCard1 t ht]
        exact Finset.card_le_card Finset.inter_subset_left
      by_contra hgt3
      have heq4 : (zhTetFinset t).card ≤ s_t.card := by rw [hTetCard1 t ht]; omega
      have hEqTet : s_t = zhTetFinset t :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq4
      apply hNoTet1 t ht
      rw [← hEqTet]
      exact Finset.inter_subset_right
    have hex_triple : ∃ j₀ j₁ j₂ : Fin K₁.n, s_t ⊆ {j₀, j₁, j₂} := by
      have hcases : s_t.card = 1 ∨ s_t.card = 2 ∨ s_t.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · obtain ⟨a, heq⟩ := Finset.card_eq_one.mp hc1
        refine ⟨a, a, a, by rw [heq]; simp⟩
      · obtain ⟨a, b, _, heq⟩ := Finset.card_eq_two.mp hc2
        refine ⟨a, b, b, by rw [heq]; intro x hx; simp at hx ⊢; exact hx⟩
      · obtain ⟨a, b, c, _, _, _, heq⟩ := Finset.card_eq_three.mp hc3
        exact ⟨a, b, c, heq.subset⟩
    obtain ⟨j₀, j₁, j₂, hst_sub⟩ := hex_triple
    have hw_triple : ∀ k : Fin 4, w k ∈ zhSimplexCarrier K₁.n {j₀, j₁, j₂} :=
      fun k => hSimpMono hst_sub (hw_in_st k)
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x =>
          ![∑ r : Fin 3, x r * (w r.succ j₁ - w 0 j₁),
            ∑ r : Fin 3, x r * (w r.succ j₂ - w 0 j₂)]
        map_add' := fun x y => by
          ext m; fin_cases m <;> simp [Fin.sum_univ_three] <;> ring
        map_smul' := fun c x => by
          ext m; fin_cases m <;> simp [Fin.sum_univ_three] <;> ring }
    have hNotInjL : ¬ Function.Injective L := by
      intro hInjL
      have hle : 3 ≤ 2 := le_of_fin_injective ℝ L hInjL
      omega
    unfold Function.Injective at hNotInjL
    simp only [not_forall] at hNotInjL
    obtain ⟨x₁, x₂, hLx, hx_ne⟩ := hNotInjL
    let c : Fin 3 → ℝ := x₁ - x₂
    have hc_ne : ∃ r₀ : Fin 3, c r₀ ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_ne_iff] at hall
      apply hx_ne
      ext r
      have h0 : x₁ r - x₂ r = 0 := hall r
      linarith
    obtain ⟨r₀, hr₀⟩ := hc_ne
    have hLc : L c = 0 := by simp [c, sub_eq_zero.mpr hLx]
    have hLc0 : ∑ r : Fin 3, c r * (w r.succ j₁ - w 0 j₁) = 0 := by
      simpa [L] using congrFun hLc 0
    have hLc1 : ∑ r : Fin 3, c r * (w r.succ j₂ - w 0 j₂) = 0 := by
      simpa [L] using congrFun hLc 1
    let M : ℝ := 4 * (|c 0| + |c 1| + |c 2| + 1)
    have hM_pos : 0 < M := by
      dsimp [M]
      linarith [abs_nonneg (c 0), abs_nonneg (c 1), abs_nonneg (c 2)]
    have hM_inv_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
    let lam_base : Fin 4 → ℝ := fun _ => 1 / 4
    let lam_pert : Fin 4 → ℝ :=
      ![1 / 4 - M⁻¹ * (c 0 + c 1 + c 2),
        1 / 4 + M⁻¹ * c 0,
        1 / 4 + M⁻¹ * c 1,
        1 / 4 + M⁻¹ * c 2]
    have hlam_pert_nn : ∀ k : Fin 4, 0 ≤ lam_pert k := by
      intro k
      have hM_eq : M⁻¹ * M = 1 := inv_mul_cancel₀ (ne_of_gt hM_pos)
      fin_cases k <;> dsimp [lam_pert]
      · have hle : c 0 + c 1 + c 2 < M / 4 := by
          dsimp [M]; linarith [le_abs_self (c 0), le_abs_self (c 1), le_abs_self (c 2)]
        nlinarith
      · have hle : -(M / 4) < c 0 := by dsimp [M]; linarith [neg_le_abs (c 0), abs_nonneg (c 1), abs_nonneg (c 2)]
        nlinarith
      · have hle : -(M / 4) < c 1 := by dsimp [M]; linarith [neg_le_abs (c 1), abs_nonneg (c 0), abs_nonneg (c 2)]
        nlinarith
      · have hle : -(M / 4) < c 2 := by dsimp [M]; linarith [neg_le_abs (c 2), abs_nonneg (c 0), abs_nonneg (c 1)]
        nlinarith
    have hlam_pert_sum : ∑ k : Fin 4, lam_pert k = 1 := by
      rw [Fin.sum_univ_four]; dsimp [lam_pert]; ring
    have hlam_base_nn : ∀ k : Fin 4, 0 ≤ lam_base k := fun _ => by norm_num [lam_base]
    have hlam_base_sum : ∑ k : Fin 4, lam_base k = 1 := by
      rw [Fin.sum_univ_four]; norm_num [lam_base]
    let z_of : (Fin 4 → ℝ) → (Fin K'.n → ℝ) :=
      fun lam => ∑ k : Fin 4, lam k • Pi.single (u k) (1 : ℝ)
    have hz_carr : ∀ (lam : Fin 4 → ℝ),
        (∀ k, 0 ≤ lam k) → (∑ k, lam k = 1) →
        z_of lam ∈ K'.carrier ∧ ι_ref (z_of lam) ∈ zhSimplexCarrier K₁.n {j₀, j₁, j₂} := by
      intro lam hnn hsum
      have hz_simp : z_of lam ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · simp only [z_of, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg (fun k _ => mul_nonneg (hnn k) (by by_cases h : i = u k <;> simp [h]))
        · simp only [z_of, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          have h1 : ∑ x : Fin 4, ∑ y : Fin K'.n, lam x * (Pi.single (u x) (1 : ℝ) : Fin K'.n → ℝ) y = ∑ x : Fin 4, lam x := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [← Finset.mul_sum]
            simp
          rw [h1, hsum]
        · simp only [z_of, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          have hne : i ≠ u k := fun h => hi (h ▸ hu_mem k)
          simp [hne]
      have hiz_eq : ι_ref (z_of lam) = ∑ k : Fin 4, lam k • w k := by
        dsimp [z_of, w]; rw [map_sum]; simp [map_smul]
      refine ⟨⟨t', ht', hz_simp⟩, ?_⟩
      rw [hiz_eq]
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_nonneg (fun k _ => mul_nonneg (hnn k) ((hw_triple k).1 j))
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have h1 : ∑ x : Fin 4, ∑ y : Fin K₁.n, lam x * w x y = ∑ x : Fin 4, lam x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum, (hw_triple x).2.1, mul_one]
        rw [h1, hsum]
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero (fun k _ => by rw [(hw_triple k).2.2 j hj, mul_zero])
    obtain ⟨hz_base_carr, hiz_base_tri⟩ := hz_carr lam_base hlam_base_nn hlam_base_sum
    obtain ⟨hz_pert_carr, hiz_pert_tri⟩ := hz_carr lam_pert hlam_pert_nn hlam_pert_sum
    have hiz_eq : ι_ref (z_of lam_pert) = ι_ref (z_of lam_base) := by
      refine hInjOnTriple j₀ j₁ j₂ hiz_pert_tri hiz_base_tri ?_ ?_
      · have hexp : ∀ lam : Fin 4 → ℝ, ι_ref (z_of lam) j₁ = ∑ k : Fin 4, lam k * w k j₁ := by
          intro lam; dsimp [z_of, w]; rw [map_sum]; simp [Finset.sum_apply, map_smul]
        rw [hexp lam_pert, hexp lam_base, Fin.sum_univ_four, Fin.sum_univ_four]
        rw [Fin.sum_univ_three] at hLc0; dsimp at hLc0
        dsimp [lam_pert, lam_base]
        linarith [show M⁻¹ * ((c 0 * (w 1 j₁ - w 0 j₁) + c 1 * (w 2 j₁ - w 0 j₁) +
          c 2 * (w 3 j₁ - w 0 j₁))) = 0 by rw [hLc0, mul_zero]]
      · have hexp : ∀ lam : Fin 4 → ℝ, ι_ref (z_of lam) j₂ = ∑ k : Fin 4, lam k * w k j₂ := by
          intro lam; dsimp [z_of, w]; rw [map_sum]; simp [Finset.sum_apply, map_smul]
        rw [hexp lam_pert, hexp lam_base, Fin.sum_univ_four, Fin.sum_univ_four]
        rw [Fin.sum_univ_three] at hLc1; dsimp at hLc1
        dsimp [lam_pert, lam_base]
        linarith [show M⁻¹ * ((c 0 * (w 1 j₂ - w 0 j₂) + c 1 * (w 2 j₂ - w 0 j₂) +
          c 2 * (w 3 j₂ - w 0 j₂))) = 0 by rw [hLc1, mul_zero]]
    have hz_eq : z_of lam_pert = z_of lam_base := hInj_ref hz_pert_carr hz_base_carr hiz_eq
    have heval : ∀ (lam : Fin 4 → ℝ) (k₀ : Fin 4), z_of lam (u k₀) = lam k₀ := by
      intro lam k₀
      simp only [z_of, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hu_inj.eq_iff]
      simp [eq_comm]
    have hpert_eq_base : lam_pert r₀.succ = lam_base r₀.succ := by
      rw [← heval lam_pert r₀.succ, ← heval lam_base r₀.succ, hz_eq]
    have hdiff0 : M⁻¹ * c r₀ = 0 := by
      rcases r₀ with ⟨rv, hrv⟩
      interval_cases rv <;> dsimp [lam_pert, lam_base, Fin.succ] at hpert_eq_base ⊢ <;> linarith
    rcases mul_eq_zero.mp hdiff0 with hMinv0 | hcr0
    · linarith
    · exact hr₀ hcr0

  
  have hCornerLift : ∀ v_old ∈ X₀₁,
      ∃! v_new ∈ X₀_ref, ι_ref (Pi.single v_new 1) = Pi.single v_old 1 := by
    intro v_old hv_old
    have hv_surf : v_old ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := by rwa [hVerts1]
    obtain ⟨f_old, hf_old, hv_in_f⟩ := (Finset.mem_filter.mp hv_surf).2
    obtain ⟨t, ht, hv_in_t⟩ := hVertInTet1 v_old
    have hpair_sub : ({v_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t := by
      intro x hx; simp at hx; exact hx ▸ hv_in_t
    obtain ⟨ch, hlen, _, hch0, _, _⟩ := hChain v_old v_old ⟨t, ht, hpair_sub⟩
    have h0 : 0 < ch.length := by omega
    let v_new := ch[0]'h0
    have hv_eq : ι_ref (Pi.single v_new 1) = Pi.single v_old 1 := hch0 h0
    have hv_mem_Xref : v_new ∈ X₀_ref := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hv_eq]
      exact ⟨f_old, hf_old, hSingleSimp v_old f_old hv_in_f⟩
    refine ⟨v_new, ⟨hv_mem_Xref, hv_eq⟩, ?_⟩
    rintro v' ⟨_, hv'_eq⟩
    have hsingle_eq : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) = Pi.single v_new (1 : ℝ) :=
      hInj_ref (hVertCarr' v') (hVertCarr' v_new) (hv'_eq.trans hv_eq.symm)
    by_contra hne
    have hval := congrFun hsingle_eq v'
    simp [hne] at hval

  
  have hEdgeChains : ∀ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
      let E_sub := @Finset.filter _
        (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) (surf2Edges K'.n (fc1SurfTris K' X₀_ref))
      let V_sub := @Finset.filter _
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) X₀_ref
      E_sub.Nonempty ∧ V_sub.card = E_sub.card + 1 := by
    intro e_old he_old
    dsimp only
    obtain ⟨he_card2, f_old, hf_old, he_sub_f⟩ := (Finset.mem_filter.mp he_old).2
    have hf_sub_tet : ∃ t ∈ K₁.tets, f_old ⊆ zhTetFinset t :=
      of_decide_eq_true (List.mem_filter.mp hf_old).2
    obtain ⟨t, ht, hf_sub_t⟩ := hf_sub_tet
    obtain ⟨u_old, v_old, huv_ne, he_eq⟩ := Finset.card_eq_two.mp he_card2
    have huv_sub_t : ({u_old, v_old} : Finset (Fin K₁.n)) ⊆ zhTetFinset t :=
      he_eq ▸ (he_sub_f.trans hf_sub_t)
    obtain ⟨ch, hch_len1, hch_nodup, hch0, hchL, hch_step⟩ :=
      hChain u_old v_old ⟨t, ht, huv_sub_t⟩
    have hch_len2 : 2 ≤ ch.length := by
      by_contra hlt2
      have heq1 : ch.length = 1 := by omega
      have h0 : 0 < ch.length := by omega
      have hL : ch.length - 1 < ch.length := by omega
      have hidx : ch.length - 1 = 0 := by omega
      have heq_u := hch0 h0
      have heq_v := hchL hL
      have hsame : ch[ch.length - 1]'hL = ch[0]'h0 := by simp [hidx]
      rw [hsame, heq_u] at heq_v
      have hval := congrFun heq_v u_old
      simp [huv_ne] at hval
    let k : ℕ := ch.length - 1
    have hk_pos : 0 < k := by dsimp [k]; omega
    have hlen_eq : ch.length = k + 1 := by dsimp [k]; omega
    let cOf : Fin (k + 1) → Fin K'.n := fun i => ch[i.val]'(by omega)
    have hcOf_inj : Function.Injective cOf := by
      intro i j hij
      ext
      exact (hch_nodup.getElem_inj_iff).mp hij
    let θ : Fin (k + 1) → ℝ := fun i => ι_ref (Pi.single (cOf i) 1) v_old
    have hpu_v : (Pi.single u_old (1 : ℝ) : Fin K₁.n → ℝ) v_old = 0 := by
      simp [huv_ne.symm]
    have hpv_v : (Pi.single v_old (1 : ℝ) : Fin K₁.n → ℝ) v_old = 1 := by
      simp
    have hθ0 : θ 0 = 0 := by
      simp only [θ, cOf, Fin.val_zero]
      rw [hch0 (by omega), hpu_v]
    have hθL : θ (Fin.last k) = 1 := by
      dsimp [θ, cOf, Fin.last]
      have hidx : k = ch.length - 1 := rfl
      simpa [hidx, hpv_v] using congrFun (hchL (by omega)) v_old
    have hStepInfo : ∀ m : Fin k,
        (∃ t' ∈ K'.tets, ({cOf m.castSucc, cOf m.succ} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
        0 ≤ θ m.castSucc ∧ θ m.castSucc < θ m.succ ∧ θ m.succ ≤ 1 ∧
        ι_ref (Pi.single (cOf m.castSucc) 1) =
          (1 - θ m.castSucc) • Pi.single u_old 1 + θ m.castSucc • Pi.single v_old 1 ∧
        ι_ref (Pi.single (cOf m.succ) 1) =
          (1 - θ m.succ) • Pi.single u_old 1 + θ m.succ • Pi.single v_old 1 := by
      intro m
      have hm_lt : m.val + 1 < ch.length := by omega
      obtain ⟨htet_m, θ₀, θ₁, h0_nn, h01_lt, h1_le, heqa, heqb⟩ := hch_step m.val hm_lt
      have hθa : θ m.castSucc = θ₀ := by
        have hv := congrFun heqa v_old
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpu_v, hpv_v] at hv
        dsimp [θ, cOf]; linarith
      have hθb : θ m.succ = θ₁ := by
        have hv := congrFun heqb v_old
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpu_v, hpv_v] at hv
        dsimp [θ, cOf]; linarith
      rw [← hθa] at h0_nn h01_lt heqa
      rw [← hθb] at h01_lt h1_le heqb
      exact ⟨htet_m, h0_nn, h01_lt, h1_le, heqa, heqb⟩
    have hθ_strict : StrictMono θ :=
      Fin.strictMono_iff_lt_succ.mpr (fun m => (hStepInfo m).2.2.1)
    have hcOf_line : ∀ i : Fin (k + 1),
        0 ≤ θ i ∧ θ i ≤ 1 ∧
        ι_ref (Pi.single (cOf i) 1) =
          (1 - θ i) • Pi.single u_old 1 + θ i • Pi.single v_old 1 := by
      intro i
      by_cases hi : i.val < k
      · let m : Fin k := ⟨i.val, hi⟩
        have hmi : m.castSucc = i := Fin.ext rfl
        obtain ⟨_, hnn, hlt, hle, heqa, _⟩ := hStepInfo m
        rw [hmi] at hnn hlt heqa
        exact ⟨hnn, le_of_lt (lt_of_lt_of_le hlt hle), heqa⟩
      · have hi_eq : i = Fin.last k := by ext; dsimp [Fin.last]; omega
        let m : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩
        have hms : m.succ = Fin.last k := by ext; dsimp [m, Fin.last]; omega
        obtain ⟨_, hnn, hlt, hle, _, heqb⟩ := hStepInfo m
        rw [hms] at hlt hle heqb
        rw [hi_eq]
        exact ⟨le_of_lt (lt_of_le_of_lt hnn hlt), hle, heqb⟩
    have hLineInEdge : ∀ {τ : ℝ}, 0 ≤ τ → τ ≤ 1 →
        (1 - τ) • Pi.single u_old (1 : ℝ) + τ • Pi.single v_old (1 : ℝ) ∈
          zhSimplexCarrier K₁.n e_old := by
      intro τ h0 h1
      rw [he_eq]
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg h0 ?_)
        · by_cases h : j = u_old <;> simp [h]
        · by_cases h : j = v_old <;> simp [h]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        simp
      · have hju : j ≠ u_old := fun h => hj (by simp [h])
        have hjv : j ≠ v_old := fun h => hj (by simp [h])
        simp [hju, hjv]
    let V_sub := X₀_ref.filter
      (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
    let E_sub := (surf2Edges K'.n (fc1SurfTris K' X₀_ref)).filter
      (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old)
    have hVsub_eq : V_sub = Finset.univ.image cOf := by
      ext v'
      simp only [V_sub, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hv'_edge⟩
        let w' := ι_ref (Pi.single v' 1)
        let τ := w' v_old
        have hw'_edge : w' ∈ zhSimplexCarrier K₁.n {u_old, v_old} := he_eq ▸ hv'_edge
        have hτ0 : 0 ≤ τ := hw'_edge.1 v_old
        have hwu : w' u_old = 1 - τ := by
          have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Fin K₁.n)) w' (Finset.mem_univ u_old)
          have hs2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin K₁.n)).erase u_old) w'
            (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v_old⟩)
          have hs3 : ∑ x ∈ ((Finset.univ : Finset (Fin K₁.n)).erase u_old).erase v_old, w' x = 0 := by
            refine Finset.sum_eq_zero (fun x hx => ?_)
            have hxv : x ≠ v_old := (Finset.mem_erase.mp hx).1
            have hxu : x ≠ u_old := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            exact hw'_edge.2.2 x (by simp [hxu, hxv])
          dsimp [τ]; linarith [hw'_edge.2.1]
        have hτ1 : τ ≤ 1 := by linarith [hw'_edge.1 u_old]
        have hw'_line : w' = (1 - τ) • Pi.single u_old 1 + τ • Pi.single v_old 1 := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hju : j = u_old
          · subst hju; simp [huv_ne, hwu]
          · by_cases hjv : j = v_old
            · subst hjv; simp [huv_ne.symm, τ]
            · rw [hw'_edge.2.2 j (by simp [hju, hjv])]
              simp [hju, hjv]
        let S_le : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => θ i ≤ τ)
        have hSle_ne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by linarith [hθ0]⟩⟩
        let i_max := S_le.max' hSle_ne
        have himax_le : θ i_max ≤ τ := (Finset.mem_filter.mp (Finset.max'_mem S_le hSle_ne)).2
        have hex_m : ∃ m : Fin k, θ m.castSucc ≤ τ ∧ τ ≤ θ m.succ := by
          by_cases hlast : i_max = Fin.last k
          · have hτ_eq1 : τ = 1 := le_antisymm hτ1 (by rw [← hθL, ← hlast]; exact himax_le)
            let m : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩
            have hms : m.succ = Fin.last k := by ext; dsimp [m, Fin.last]; omega
            refine ⟨m, ?_, ?_⟩
            · rw [hτ_eq1]; exact (hcOf_line m.castSucc).2.1
            · rw [hms, hθL, hτ_eq1]
          · have hilt : i_max.val < k := by
              have := i_max.isLt
              have hne_val : i_max.val ≠ k := fun hv => hlast (Fin.ext hv)
              omega
            let m : Fin k := ⟨i_max.val, hilt⟩
            have hmc : m.castSucc = i_max := Fin.ext rfl
            refine ⟨m, hmc ▸ himax_le, ?_⟩
            by_contra hgt
            simp only [not_le] at hgt
            have hms_in : m.succ ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩
            have hms_le : m.succ ≤ i_max := Finset.le_max' S_le m.succ hms_in
            rw [← hmc] at hms_le
            exact absurd hms_le (not_le.mpr m.castSucc_lt_succ)
        obtain ⟨m, hm_lo, hm_hi⟩ := hex_m
        obtain ⟨⟨t', ht', hpair_t'⟩, _, hm_lt, _, heqa, heqb⟩ := hStepInfo m
        let α : ℝ := (τ - θ m.castSucc) / (θ m.succ - θ m.castSucc)
        have hden_pos : 0 < θ m.succ - θ m.castSucc := by linarith
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden_pos)
        have hα1 : 0 ≤ 1 - α := by
          have : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
          linarith
        let z' : Fin K'.n → ℝ := (1 - α) • Pi.single (cOf m.castSucc) 1 + α • Pi.single (cOf m.succ) 1
        have hz'_carr : z' ∈ K'.carrier := by
          refine ⟨t', ht', hSimpMono hpair_t' ⟨fun j => ?_, ?_, fun j hj => ?_⟩⟩
          · simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            refine add_nonneg (mul_nonneg hα1 ?_) (mul_nonneg hα0 ?_)
            · by_cases h : j = cOf m.castSucc <;> simp [h]
            · by_cases h : j = cOf m.succ <;> simp [h]
          · simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            simp
          · have hja : j ≠ cOf m.castSucc := fun h => hj (by simp [h])
            have hjb : j ≠ cOf m.succ := fun h => hj (by simp [h])
            simp [z', hja, hjb]
        have hiz'_eq : ι_ref z' = w' := by
          dsimp [z']
          rw [map_add, map_smul, map_smul, heqa, heqb, hw'_line]
          have hcomb1 : (1 - α) * (1 - θ m.castSucc) + α * (1 - θ m.succ) = 1 - τ := by
            dsimp [α]; field_simp [ne_of_gt hden_pos]; ring
          have hcomb2 : (1 - α) * θ m.castSucc + α * θ m.succ = τ := by
            dsimp [α]; field_simp [ne_of_gt hden_pos]; ring
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hcomb1, ← hcomb2]; ring
        have hz'_eq_v' : z' = Pi.single v' 1 :=
          hInj_ref hz'_carr (hVertCarr' v') hiz'_eq
        by_cases hva : v' = cOf m.castSucc
        · exact ⟨m.castSucc, hva.symm⟩
        · by_cases hvb : v' = cOf m.succ
          · exact ⟨m.succ, hvb.symm⟩
          · exfalso
            have hval := congrFun hz'_eq_v' v'
            simp [z', hva, hvb] at hval
      · rintro ⟨i, rfl⟩
        obtain ⟨hθi0, hθi1, hline_i⟩ := hcOf_line i
        have hin_edge : ι_ref (Pi.single (cOf i) 1) ∈ zhSimplexCarrier K₁.n e_old := by
          rw [hline_i]; exact hLineInEdge hθi0 hθi1
        have hin_f : ι_ref (Pi.single (cOf i) 1) ∈ simplexCarrier K₁.n f_old :=
          hSimpMono he_sub_f hin_edge
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f_old, hf_old, hin_f⟩⟩, hin_edge⟩
    let edgeOf : Fin k → Finset (Fin K'.n) := fun m => {cOf m.castSucc, cOf m.succ}
    have hedgeOf_inj : Function.Injective edgeOf := by
      intro m₁ m₂ heq
      have hm1 : cOf m₁.castSucc ∈ edgeOf m₂ := by rw [← heq]; simp [edgeOf]
      have hm2 : cOf m₁.succ ∈ edgeOf m₂ := by rw [← heq]; simp [edgeOf]
      simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hv1 : m₁.val = m₂.val ∨ m₁.val = m₂.val + 1 := by
        rcases hm1 with h | h
        · left; exact congrArg (Fin.val : Fin (k + 1) → ℕ) (hcOf_inj h)
        · right; exact congrArg (Fin.val : Fin (k + 1) → ℕ) (hcOf_inj h)
      have hv2 : m₁.val + 1 = m₂.val ∨ m₁.val + 1 = m₂.val + 1 := by
        rcases hm2 with h | h
        · left; exact congrArg (Fin.val : Fin (k + 1) → ℕ) (hcOf_inj h)
        · right; exact congrArg (Fin.val : Fin (k + 1) → ℕ) (hcOf_inj h)
      ext; omega
    have hedgeOf_mem : ∀ m : Fin k, edgeOf m ∈ E_sub := by
      intro m
      have hne_m : cOf m.castSucc ≠ cOf m.succ := fun h => by
        have := congrArg Fin.val (hcOf_inj h); dsimp at this; omega
      have hcard_m : (edgeOf m).card = 2 := Finset.card_pair hne_m
      have hsub_X : edgeOf m ⊆ X₀_ref := by
        intro x hx
        have hxV : x ∈ V_sub := by
          rw [hVsub_eq]
          simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_image_of_mem cOf (Finset.mem_univ m.castSucc)
          · exact Finset.mem_image_of_mem cOf (Finset.mem_univ m.succ)
        exact (Finset.mem_filter.mp hxV).1
      have hsurf_e : edgeOf m ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref) :=
        hZeroChord_ref (edgeOf m) hcard_m hsub_X (hStepInfo m).1
      refine Finset.mem_filter.mpr ⟨hsurf_e, ?_⟩
      have he_ne : (edgeOf m).Nonempty := ⟨cOf m.castSucc, by simp [edgeOf]⟩
      rw [(hSuppBary (edgeOf m) e_old he_ne).1, (hSuppBary (edgeOf m) e_old he_ne).2]
      refine Finset.biUnion_subset.mpr (fun x hx => ?_)
      rw [← (hSuppVert x).2 e_old]
      have hxV : x ∈ V_sub := by
        rw [hVsub_eq]
        simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_image_of_mem cOf (Finset.mem_univ m.castSucc)
        · exact Finset.mem_image_of_mem cOf (Finset.mem_univ m.succ)
      exact (Finset.mem_filter.mp hxV).2
    have hEsub_eq : E_sub = Finset.univ.image edgeOf := by
      ext e'
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro he'
        obtain ⟨he'_surf, he'_img⟩ := Finset.mem_filter.mp he'
        obtain ⟨he'_card2, f', hf', he'_sub_f'⟩ := (Finset.mem_filter.mp he'_surf).2
        have hf'_tet : ∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t' := ((hTris_ref_iff f').mp hf').2.1
        obtain ⟨t', ht', hf'_sub_t'⟩ := hf'_tet
        have hf'_sub_X : f' ⊆ X₀_ref :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf').1)).1
        obtain ⟨x₁, x₂, hx12_ne, rfl⟩ := Finset.card_eq_two.mp he'_card2
        have hx1_V : x₁ ∈ V_sub := Finset.mem_filter.mpr
          ⟨hf'_sub_X (he'_sub_f' (by simp)),
           he'_img ⟨Pi.single x₁ 1, hSingleSimp x₁ {x₁, x₂} (by simp), rfl⟩⟩
        have hx2_V : x₂ ∈ V_sub := Finset.mem_filter.mpr
          ⟨hf'_sub_X (he'_sub_f' (by simp)),
           he'_img ⟨Pi.single x₂ 1, hSingleSimp x₂ {x₁, x₂} (by simp), rfl⟩⟩
        rw [hVsub_eq] at hx1_V hx2_V
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx1_V
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hx2_V
        have hi_ne : i₁ ≠ i₂ := fun h => hx12_ne (congrArg cOf h)
        let i : Fin (k + 1) := min i₁ i₂
        let j : Fin (k + 1) := max i₁ i₂
        have hij_lt : i < j := by
          rcases lt_or_gt_of_ne hi_ne with hlt | hgt
          · simpa [i, j, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using hlt
          · simpa [i, j, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using hgt
        have hpair_eq : ({cOf i₁, cOf i₂} : Finset (Fin K'.n)) = {cOf i, cOf j} := by
          rcases le_total i₁ i₂ with hle | hle
          · simp [i, j, min_eq_left hle, max_eq_right hle]
          · simp [i, j, min_eq_right hle, max_eq_left hle, Finset.pair_comm]
        have hj_succ : j.val = i.val + 1 := by
          by_contra hgap
          have hmid_lt : i.val + 1 < j.val := by have := hij_lt; omega
          let mid : Fin (k + 1) := ⟨i.val + 1, lt_trans hmid_lt j.isLt⟩
          have him : i < mid := by show i.val < i.val + 1; omega
          have hmj : mid < j := hmid_lt
          have hθim : θ i < θ mid := hθ_strict him
          have hθmj : θ mid < θ j := hθ_strict hmj
          have hden : 0 < θ j - θ i := by linarith
          let β : ℝ := (θ mid - θ i) / (θ j - θ i)
          have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hden)
          have hβ1 : 0 ≤ 1 - β := by
            have : β ≤ 1 := (div_le_one hden).mpr (by linarith)
            linarith
          let z' : Fin K'.n → ℝ := (1 - β) • Pi.single (cOf i) 1 + β • Pi.single (cOf j) 1
          have hz'_carr : z' ∈ K'.carrier := by
            refine ⟨t', ht', hSimpMono (hpair_eq ▸ (he'_sub_f'.trans hf'_sub_t')) ⟨fun q => ?_, ?_, fun q hq => ?_⟩⟩
            · simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              refine add_nonneg (mul_nonneg hβ1 ?_) (mul_nonneg hβ0 ?_)
              · by_cases h : q = cOf i <;> simp [h]
              · by_cases h : q = cOf j <;> simp [h]
            · simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum]
              simp
            · have hqi : q ≠ cOf i := fun h => hq (by simp [h])
              have hqj : q ≠ cOf j := fun h => hq (by simp [h])
              simp [z', hqi, hqj]
          have hiz'_eq : ι_ref z' = ι_ref (Pi.single (cOf mid) 1) := by
            dsimp [z']
            rw [map_add, map_smul, map_smul, (hcOf_line i).2.2, (hcOf_line j).2.2,
              (hcOf_line mid).2.2]
            have hc1 : (1 - β) * (1 - θ i) + β * (1 - θ j) = 1 - θ mid := by
              dsimp [β]; field_simp [ne_of_gt hden]; ring
            have hc2 : (1 - β) * θ i + β * θ j = θ mid := by
              dsimp [β]; field_simp [ne_of_gt hden]; ring
            ext q
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← hc1, ← hc2]; ring
          have hz'_eq : z' = Pi.single (cOf mid) 1 :=
            hInj_ref hz'_carr (hVertCarr' (cOf mid)) hiz'_eq
          have hmi_ne : cOf mid ≠ cOf i := fun h => by
            have := hcOf_inj h; exact absurd this (ne_of_gt him)
          have hmj_ne : cOf mid ≠ cOf j := fun h => by
            have := hcOf_inj h; exact absurd this (ne_of_lt hmj)
          have hval := congrFun hz'_eq (cOf mid)
          simp [z', hmi_ne, hmj_ne] at hval
        have hi_lt_k : i.val < k := by have := j.isLt; omega
        let m : Fin k := ⟨i.val, hi_lt_k⟩
        have hmc : m.castSucc = i := Fin.ext rfl
        have hms : m.succ = j := by ext; dsimp [m]; omega
        refine ⟨m, ?_⟩
        rw [hpair_eq]
        simp [edgeOf, hmc, hms]
      · rintro ⟨m, rfl⟩
        exact hedgeOf_mem m
    have hVcard : V_sub.card = k + 1 := by
      rw [hVsub_eq, Finset.card_image_of_injective _ hcOf_inj, Finset.card_fin]
    have hEcard : E_sub.card = k := by
      rw [hEsub_eq, Finset.card_image_of_injective _ hedgeOf_inj, Finset.card_fin]
    change E_sub.Nonempty ∧ V_sub.card = E_sub.card + 1
    rw [hVcard, hEcard]
    exact ⟨⟨edgeOf ⟨0, hk_pos⟩, hedgeOf_mem ⟨0, hk_pos⟩⟩, rfl⟩

  
  have hUniqParent : ∀ f' ∈ fc1SurfTris K' X₀_ref,
      ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old := by
    intro f' hf'
    obtain ⟨hf'_card, ⟨t', ht', hf'_sub_t'⟩, hf'_img_S⟩ := (hTris_ref_iff f').mp hf'
    have hf'_ne : f'.Nonempty := Finset.card_pos.mp (by omega)
    have hbary_in : bary f' ∈ zhSimplexCarrier K'.n f' := (hBaryMem f' hf'_ne).1
    have h_ibary_S : ι_ref (bary f') ∈ S_all := hf'_img_S ⟨bary f', hbary_in, rfl⟩
    rcases h_ibary_S with ⟨g_old, hg_old, h_ibary_g⟩
    have hg_card : g_old.card = 3 := hClosed1.2.2.1 g_old hg_old
    let S_f' := supp (ι_ref (bary f'))
    have hSf'_sub_g : S_f' ⊆ g_old := by
      intro j hj
      have hj_pos : 0 < ι_ref (bary f') j := (Finset.mem_filter.mp hj).2
      by_contra hj_not
      linarith [h_ibary_g.2.2 j hj_not]
    have hSf'_le3 : S_f'.card ≤ 3 := hg_card ▸ Finset.card_le_card hSf'_sub_g
    have hSf'_ge1 : 1 ≤ S_f'.card := by
      have ⟨v'₀, hv'₀⟩ := hf'_ne
      obtain ⟨j₀, hj₀⟩ := (hSuppVert v'₀).1
      refine Finset.card_pos.mpr ⟨j₀, ?_⟩
      dsimp [S_f']
      rw [(hSuppBary f' g_old hf'_ne).2]
      exact Finset.mem_biUnion.mpr ⟨v'₀, hv'₀, hj₀⟩
    have hSf'_card3 : S_f'.card = 3 := by
      by_contra hne3
      have hle2 : S_f'.card = 1 ∨ S_f'.card = 2 := by omega
      have hex_pair : ∃ a b : Fin K₁.n, S_f' ⊆ {a, b} := by
        rcases hle2 with hc1 | hc2
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
          exact ⟨a, a, ha ▸ by simp⟩
        · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hc2
          exact ⟨a, b, hab ▸ Finset.Subset.rfl⟩
      obtain ⟨a, b, hsub_ab⟩ := hex_pair
      have himg_ab : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n {b, a, a} := by
        rw [(hSuppBary f' {b, a, a} hf'_ne).1]
        intro x hx
        have hx_ab := hsub_ab hx
        simp at hx_ab ⊢
        tauto
      let g_proj : (Fin K'.n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj a).comp ι_ref
      have hg_cont : ContinuousOn g_proj (zhSimplexCarrier K'.n f') :=
        g_proj.continuous_of_finiteDimensional.continuousOn
      have hg_inj : Set.InjOn g_proj (zhSimplexCarrier K'.n f') := by
        intro x₁ hx₁ x₂ hx₂ hgeq
        have hy₁ : ι_ref x₁ ∈ zhSimplexCarrier K₁.n {b, a, a} := himg_ab ⟨x₁, hx₁, rfl⟩
        have hy₂ : ι_ref x₂ ∈ zhSimplexCarrier K₁.n {b, a, a} := himg_ab ⟨x₂, hx₂, rfl⟩
        have hiy_eq : ι_ref x₁ = ι_ref x₂ := hInjOnTriple b a a hy₁ hy₂ hgeq hgeq
        exact hInj_ref ⟨t', ht', hSimpMono hf'_sub_t' hx₁⟩
          ⟨t', ht', hSimpMono hf'_sub_t' hx₂⟩ hiy_eq
      exact (hTk_nonfold K'.n f' hf'_card).1 g_proj hg_cont hg_inj
    have hSf'_eq_g : S_f' = g_old :=
      Finset.eq_of_subset_of_card_le hSf'_sub_g (by omega)
    refine ⟨g_old, ⟨hg_old, ?_⟩, ?_⟩
    · rw [(hSuppBary f' g_old hf'_ne).1]
      exact hSf'_sub_g
    · rintro f_old ⟨hf_old, hsub_f⟩
      have hf_card : f_old.card = 3 := hClosed1.2.2.1 f_old hf_old
      have hSf'_sub_f : S_f' ⊆ f_old := ((hSuppBary f' f_old hf'_ne).1).mp hsub_f
      have hSf'_eq_f : S_f' = f_old :=
        Finset.eq_of_subset_of_card_le hSf'_sub_f (by omega)
      exact hSf'_eq_f.symm.trans hSf'_eq_g

  
  have hEdgeDich : ∀ e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref),
      (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∨
      ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
          ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old) ∧
        ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
          ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old) := by
    intro e' he'
    obtain ⟨he'_card, f', hf', he'_sub_f'⟩ := (Finset.mem_filter.mp he').2
    have he'_ne : e'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f_old₀, ⟨hf_old₀, hf'_sub_f0⟩, _⟩ := hUniqParent f' hf'
    have hf0_card : f_old₀.card = 3 := hClosed1.2.2.1 f_old₀ hf_old₀
    let S_e' := supp (ι_ref (bary e'))
    have hSe'_sub_f0 : S_e' ⊆ f_old₀ := by
      rw [← (hSuppBary e' f_old₀ he'_ne).1]
      exact (Set.image_mono (hSimpMono he'_sub_f')).trans hf'_sub_f0
    have hSe'_le3 : S_e'.card ≤ 3 := hf0_card ▸ Finset.card_le_card hSe'_sub_f0
    have hSe'_ne1 : S_e'.card ≠ 1 := by
      intro hc1
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨u', v', huv'_ne, he'_eq⟩ := Finset.card_eq_two.mp he'_card
      have himg_x0 : ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n {x₀, x₀, x₀} := by
        rw [(hSuppBary e' {x₀, x₀, x₀} he'_ne).1]
        intro j hj; have hj' : j ∈ ({x₀} : Finset (Fin K₁.n)) := hx₀ ▸ hj; simp at hj' ⊢; exact hj'
      have hu'_x0 : ι_ref (Pi.single u' 1) ∈ zhSimplexCarrier K₁.n {x₀, x₀, x₀} :=
        himg_x0 ⟨Pi.single u' 1, hSingleSimp u' e' (he'_eq ▸ by simp), rfl⟩
      have hv'_x0 : ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n {x₀, x₀, x₀} :=
        himg_x0 ⟨Pi.single v' 1, hSingleSimp v' e' (he'_eq ▸ by simp), rfl⟩
      have hx0_sum : ∀ {y : Fin K₁.n → ℝ}, y ∈ zhSimplexCarrier K₁.n {x₀, x₀, x₀} → y x₀ = 1 := by
        intro y hy
        have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin K₁.n)) y (Finset.mem_univ x₀)
        have hs0 : ∑ i ∈ (Finset.univ : Finset (Fin K₁.n)).erase x₀, y i = 0 :=
          Finset.sum_eq_zero (fun i hi => hy.2.2 i (by simp [(Finset.mem_erase.mp hi).1]))
        linarith [hy.2.1]
      have hiy_eq : ι_ref (Pi.single u' 1) = ι_ref (Pi.single v' 1) :=
        hInjOnTriple x₀ x₀ x₀ hu'_x0 hv'_x0
          ((hx0_sum hu'_x0).trans (hx0_sum hv'_x0).symm)
          ((hx0_sum hu'_x0).trans (hx0_sum hv'_x0).symm)
      have hp_eq : (Pi.single u' (1 : ℝ) : Fin K'.n → ℝ) = Pi.single v' (1 : ℝ) :=
        hInj_ref (hVertCarr' u') (hVertCarr' v') hiy_eq
      have hval := congrFun hp_eq u'
      simp [huv'_ne] at hval
    have hSe'_ge1 : 1 ≤ S_e'.card := by
      have ⟨u', hu'⟩ := he'_ne
      obtain ⟨j₀, hj₀⟩ := (hSuppVert u').1
      refine Finset.card_pos.mpr ⟨j₀, ?_⟩
      dsimp [S_e']
      rw [(hSuppBary e' f_old₀ he'_ne).2]
      exact Finset.mem_biUnion.mpr ⟨u', hu', hj₀⟩
    have hcases : S_e'.card = 2 ∨ S_e'.card = 3 := by omega
    rcases hcases with hc2 | hc3
    · left
      have hSe'_mem : S_e' ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f_old₀, hf_old₀, hSe'_sub_f0⟩
      refine ⟨S_e', ⟨hSe'_mem, ?_⟩, ?_⟩
      · rw [(hSuppBary e' S_e' he'_ne).1]
      · rintro e_old ⟨he_old, hsub_e⟩
        have he_card : e_old.card = 2 := (Finset.mem_filter.mp he_old).2.1
        have hSe'_sub_e : S_e' ⊆ e_old := ((hSuppBary e' e_old he'_ne).1).mp hsub_e
        exact (Finset.eq_of_subset_of_card_le hSe'_sub_e (by omega)).symm
    · right
      refine ⟨?_, f_old₀, ⟨hf_old₀, ?_⟩, ?_⟩
      · rintro ⟨e_old, he_old, hsub_e⟩
        have he_card : e_old.card = 2 := (Finset.mem_filter.mp he_old).2.1
        have hSe'_sub_e : S_e' ⊆ e_old := ((hSuppBary e' e_old he'_ne).1).mp hsub_e
        have := Finset.card_le_card hSe'_sub_e
        omega
      · rw [(hSuppBary e' f_old₀ he'_ne).1]; exact hSe'_sub_f0
      · rintro f_old ⟨hf_old, hsub_f⟩
        have hf_card : f_old.card = 3 := hClosed1.2.2.1 f_old hf_old
        have hSe'_sub_f : S_e' ⊆ f_old := ((hSuppBary e' f_old he'_ne).1).mp hsub_f
        have hSe'_eq_f : S_e' = f_old := Finset.eq_of_subset_of_card_le hSe'_sub_f (by omega)
        have hSe'_eq_f0 : S_e' = f_old₀ := Finset.eq_of_subset_of_card_le hSe'_sub_f0 (by omega)
        exact hSe'_eq_f.symm.trans hSe'_eq_f0

  
  have hVertDich : ∀ v' ∈ X₀_ref,
      (∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
        ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old) ∨
      (∃! f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old) := by
    intro v' hv'
    have hv'_surf : v' ∈ surf2Verts K'.n (fc1SurfTris K' X₀_ref) := by rwa [hVerts_ref]
    obtain ⟨f', hf', hv'_in_f'⟩ := (Finset.mem_filter.mp hv'_surf).2
    obtain ⟨f_old₀, ⟨hf_old₀, hf'_sub_f0⟩, _⟩ := hUniqParent f' hf'
    have hf0_card : f_old₀.card = 3 := hClosed1.2.2.1 f_old₀ hf_old₀
    let S_v' := supp (ι_ref (Pi.single v' 1))
    have hSv'_sub_f0 : S_v' ⊆ f_old₀ := by
      rw [← (hSuppVert v').2 f_old₀]
      exact hf'_sub_f0 ⟨Pi.single v' 1, hSingleSimp v' f' hv'_in_f', rfl⟩
    have hSv'_ge1 : 1 ≤ S_v'.card := Finset.card_pos.mpr (hSuppVert v').1
    have hSv'_le3 : S_v'.card ≤ 3 := hf0_card ▸ Finset.card_le_card hSv'_sub_f0
    have hcases : S_v'.card = 1 ∨ S_v'.card = 2 ∨ S_v'.card = 3 := by omega
    rcases hcases with hc1 | hc2 | hc3
    · left
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      have ha_in : a ∈ f_old₀ := hSv'_sub_f0 (ha ▸ Finset.mem_singleton_self a)
      have her_card : (f_old₀.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha_in, hf0_card]
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (f_old₀.erase a).card)
      obtain ⟨hba_ne, hb_in⟩ := Finset.mem_erase.mp hb
      refine ⟨{a, b}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hba_ne.symm,
        f_old₀, hf_old₀, ?_⟩, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [(hSuppVert v').2 {a, b}]; change S_v' ⊆ {a, b}; rw [ha]; simp
    · left
      refine ⟨S_v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f_old₀, hf_old₀, hSv'_sub_f0⟩, ?_⟩
      rw [(hSuppVert v').2 S_v']
    · right
      refine ⟨f_old₀, ⟨hf_old₀, ?_⟩, ?_⟩
      · rw [(hSuppVert v').2 f_old₀]; exact hSv'_sub_f0
      · rintro f_old ⟨hf_old, hv'_in_fold⟩
        have hf_card : f_old.card = 3 := hClosed1.2.2.1 f_old hf_old
        have hSv'_sub_f : S_v' ⊆ f_old := ((hSuppVert v').2 f_old).mp hv'_in_fold
        have hSv'_eq_f : S_v' = f_old := Finset.eq_of_subset_of_card_le hSv'_sub_f (by omega)
        have hSv'_eq_f0 : S_v' = f_old₀ := Finset.eq_of_subset_of_card_le hSv'_sub_f0 (by omega)
        exact hSv'_eq_f.symm.trans hSv'_eq_f0

  
  have hSimpCompact : ∀ (N : ℕ) (s : Finset (Fin N)), IsCompact (simplexCarrier N s) := by
    intro N s
    let B_box : Set (Fin N → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact B_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hEqSimp : simplexCarrier N s =
        ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩ {w : Fin N → ℝ | ∑ i, w i = 1}) ∩
        (⋂ (i : Fin N) (_ : i ∉ s), {w : Fin N → ℝ | w i = 0}) := by
      ext w; simp [simplexCarrier, and_assoc]
    have hClosedSimp : IsClosed (simplexCarrier N s) := by
      rw [hEqSimp]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)).inter ?_
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompBox hClosedSimp ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  have hPatchCarrAndSkel : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
      let tris_f := (fc1SurfTris K' X₀_ref).filter
        (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))
      IsCompact (surf2Carrier K'.n tris_f) ∧
      surf2Carrier K'.n tris_f ⊆ K'.carrier ∧
      ι_ref '' surf2Carrier K'.n tris_f = zhSimplexCarrier K₁.n f_old ∧
      surf2Verts K'.n tris_f = X₀_ref.filter
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old) ∧
      surf2Edges K'.n tris_f = (surf2Edges K'.n (fc1SurfTris K' X₀_ref)).filter
        (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old) := by
    intro f_old hf_old
    dsimp only
    let tris_f := (fc1SurfTris K' X₀_ref).filter
      (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))
    let A_sub := surf2Carrier K'.n tris_f
    have hAsub_union : A_sub = ⋃ f' ∈ tris_f.toFinset, simplexCarrier K'.n f' := by
      ext w; simp [A_sub, surf2Carrier]
    have hComp_Asub : IsCompact A_sub := by
      rw [hAsub_union]
      exact tris_f.toFinset.finite_toSet.isCompact_biUnion (fun f' _ => hSimpCompact K'.n f')
    have hAsub_carr : A_sub ⊆ K'.carrier := by
      rintro w ⟨f', hf'_mem, hw_f'⟩
      have hf'_ref : f' ∈ fc1SurfTris K' X₀_ref := (List.mem_filter.mp hf'_mem).1
      obtain ⟨_, ⟨t', ht', hf'_sub_t'⟩, _⟩ := (hTris_ref_iff f').mp hf'_ref
      exact ⟨t', ht', hSimpMono hf'_sub_t' hw_f'⟩
    let K_img := ι_ref '' A_sub
    have hClosed_Kimg : IsClosed K_img :=
      (hComp_Asub.image ι_ref.continuous_of_finiteDimensional).isClosed
    have hKimg_sub : K_img ⊆ zhSimplexCarrier K₁.n f_old := by
      rintro y ⟨w, ⟨f', hf'_mem, hw_f'⟩, rfl⟩
      have hf'_sub : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old :=
        of_decide_eq_true (List.mem_filter.mp hf'_mem).2
      exact hf'_sub ⟨w, hw_f', rfl⟩
    have hf_old_card : f_old.card = 3 := hClosed1.2.2.1 f_old hf_old
    have hIntInKimg : ∀ y ∈ zhSimplexCarrier K₁.n f_old,
        (∀ j ∈ f_old, 0 < y j) → y ∈ K_img := by
      intro y hy hy_pos
      have hy_S : y ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) := ⟨f_old, hf_old, hy⟩
      rw [← hCarr_all] at hy_S
      rcases hy_S with ⟨w', ⟨f', hf'_ref, hw'_f'⟩, rfl⟩
      obtain ⟨g_old, ⟨hg_old, hf'_sub_g⟩, _⟩ := hUniqParent f' hf'_ref
      have hg_card : g_old.card = 3 := hClosed1.2.2.1 g_old hg_old
      have hy_g : ι_ref w' ∈ zhSimplexCarrier K₁.n g_old := hf'_sub_g ⟨w', hw'_f', rfl⟩
      have hf_sub_g : f_old ⊆ g_old := by
        intro j hj
        by_contra hj_not
        linarith [hy_pos j hj, hy_g.2.2 j hj_not]
      have hf_eq_g : f_old = g_old := Finset.eq_of_subset_of_card_le hf_sub_g (by omega)
      have hf'_in_trisf : f' ∈ tris_f := by
        refine List.mem_filter.mpr ⟨hf'_ref, decide_eq_true ?_⟩
        rwa [hf_eq_g]
      exact ⟨w', ⟨f', hf'_in_trisf, hw'_f'⟩, rfl⟩
    have hKimg_eq : K_img = zhSimplexCarrier K₁.n f_old := by
      refine Set.Subset.antisymm hKimg_sub ?_
      intro z hz
      by_contra hz_not
      obtain ⟨ε, hε_pos, hball_sub⟩ :=
        Metric.isOpen_iff.mp hClosed_Kimg.isOpen_compl z hz_not
      let b_old : Fin K₁.n → ℝ := (3 : ℝ)⁻¹ • ∑ j ∈ f_old, Pi.single j (1 : ℝ)
      have hb_val : ∀ i : Fin K₁.n, b_old i = if i ∈ f_old then (3 : ℝ)⁻¹ else 0 := by
        intro i; simp [b_old, Finset.sum_apply, Pi.single_apply]
      have hb_simp : b_old ∈ zhSimplexCarrier K₁.n f_old := by
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · rw [hb_val i]; split_ifs <;> norm_num
        · simp only [hb_val, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul, hf_old_card]
          norm_num
        · simp [hb_val i, hi]
      let D : ℝ := 2 * ‖b_old - z‖ + 1
      have hD_pos : 0 < D := by dsimp [D]; linarith [norm_nonneg (b_old - z)]
      let t : ℝ := min (1 / 2) (ε / D)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε_pos hD_pos)
      have ht_le : t ≤ 1 / 2 := min_le_left _ _
      have h1t_pos : 0 < 1 - t := by linarith
      let y_t : Fin K₁.n → ℝ := (1 - t) • z + t • b_old
      have hyt_simp : y_t ∈ zhSimplexCarrier K₁.n f_old := by
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · exact add_nonneg (mul_nonneg (le_of_lt h1t_pos) (hz.1 i))
            (mul_nonneg (le_of_lt ht_pos) (hb_simp.1 i))
        · simp only [y_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hz.2.1, hb_simp.2.1]
          ring
        · simp [y_t, hz.2.2 i hi, hb_simp.2.2 i hi]
      have hyt_int : ∀ j ∈ f_old, 0 < y_t j := by
        intro j hj
        have hbj : b_old j = (3 : ℝ)⁻¹ := by simp [hb_val j, hj]
        simp only [y_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbj]
        have h1 : 0 ≤ (1 - t) * z j := mul_nonneg (le_of_lt h1t_pos) (hz.1 j)
        have h2 : 0 < t * (3 : ℝ)⁻¹ := mul_pos ht_pos (by norm_num)
        linarith
      have hyt_in_K : y_t ∈ K_img := hIntInKimg y_t hyt_simp hyt_int
      have hdiff_eq : y_t - z = t • (b_old - z) := by
        ext i; simp [y_t]; ring
      have hdist_lt : dist y_t z < ε := by
        rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have htD : t * D ≤ ε := by
          calc t * D ≤ (ε / D) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hD_pos)
            _ = ε := div_mul_cancel₀ ε (ne_of_gt hD_pos)
        dsimp [D] at htD
        nlinarith [norm_nonneg (b_old - z)]
      exact hball_sub (Metric.mem_ball.mpr hdist_lt) hyt_in_K
    have hVerts_f : surf2Verts K'.n tris_f = X₀_ref.filter
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old) := by
      ext v'
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f', hf'_in, hv'_f'⟩
        have hf'_ref : f' ∈ fc1SurfTris K' X₀_ref := (List.mem_filter.mp hf'_in).1
        have hf'_sub : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old :=
          of_decide_eq_true (List.mem_filter.mp hf'_in).2
        have hv'_X : v' ∈ X₀_ref :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf'_ref).1)).1 hv'_f'
        exact ⟨hv'_X, hf'_sub ⟨Pi.single v' 1, hSingleSimp v' f' hv'_f', rfl⟩⟩
      · rintro ⟨_, hv'_img⟩
        rw [← hKimg_eq] at hv'_img
        rcases hv'_img with ⟨w', hw'_A, hw'_eq⟩
        have heq : w' = Pi.single v' 1 :=
          hInj_ref (hAsub_carr hw'_A) (hVertCarr' v') hw'_eq
        rcases hw'_A with ⟨f', hf'_in, hw'_f'⟩
        refine ⟨f', hf'_in, ?_⟩
        by_contra hv'_not
        have h0 := hw'_f'.2.2 v' hv'_not
        rw [heq] at h0
        simp at h0
    have hEdges_f : surf2Edges K'.n tris_f = (surf2Edges K'.n (fc1SurfTris K' X₀_ref)).filter
        (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old) := by
      ext e'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he'_card, f', hf'_in, he'_sub_f'⟩
        have hf'_ref : f' ∈ fc1SurfTris K' X₀_ref := (List.mem_filter.mp hf'_in).1
        have hf'_sub : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old :=
          of_decide_eq_true (List.mem_filter.mp hf'_in).2
        exact ⟨⟨he'_card, f', hf'_ref, he'_sub_f'⟩,
          (Set.image_mono (hSimpMono he'_sub_f')).trans hf'_sub⟩
      · rintro ⟨⟨he'_card, f'_amb, hf'_amb, he'_sub_amb⟩, he'_img⟩
        have he'_ne : e'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨hbary_e', hbary_pos⟩ := hBaryMem e' he'_ne
        have hbary_in_f0 : ι_ref (bary e') ∈ zhSimplexCarrier K₁.n f_old :=
          he'_img ⟨bary e', hbary_e', rfl⟩
        rw [← hKimg_eq] at hbary_in_f0
        rcases hbary_in_f0 with ⟨w', hw'_A, hw'_eq⟩
        obtain ⟨_, ⟨t', ht', hf'_sub_t'⟩, _⟩ := (hTris_ref_iff f'_amb).mp hf'_amb
        have hbary_carr : bary e' ∈ K'.carrier :=
          ⟨t', ht', hSimpMono (he'_sub_amb.trans hf'_sub_t') hbary_e'⟩
        have hw'_bary : w' = bary e' := hInj_ref (hAsub_carr hw'_A) hbary_carr hw'_eq
        rcases hw'_A with ⟨f', hf'_in, hw'_f'⟩
        refine ⟨he'_card, f', hf'_in, fun v' hv' => ?_⟩
        by_contra hv'_not
        have h0 := hw'_f'.2.2 v' hv'_not
        rw [hw'_bary] at h0
        linarith [hbary_pos v' hv']
    exact ⟨hComp_Asub, hAsub_carr, hKimg_eq, hVerts_f, hEdges_f⟩

  have hPatchesFull : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
      let tris_f := (fc1SurfTris K' X₀_ref).filter
        (fun f' => @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _))
      IsFC1SContractiblePatch K'.n tris_f ∧
      surf2Verts K'.n tris_f = @Finset.filter _
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old)
        (Classical.decPred _) X₀_ref ∧
      surf2Edges K'.n tris_f = @Finset.filter _
        (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n f_old)
        (Classical.decPred _) (surf2Edges K'.n (fc1SurfTris K' X₀_ref)) ∧
      ι_ref '' surf2Carrier K'.n tris_f = zhSimplexCarrier K₁.n f_old := by
    intro f_old hf_old
    dsimp only
    obtain ⟨hComp_Asub, hAsub_carr, hKimg_eq, hVerts_f, hEdges_f⟩ := hPatchCarrAndSkel f_old hf_old
    let tris_f := (fc1SurfTris K' X₀_ref).filter
      (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))
    have hf_old_card : f_old.card = 3 := hClosed1.2.2.1 f_old hf_old
    have hBdryNe : (surf2BdryEdges K'.n tris_f).Nonempty := by
      obtain ⟨a, b, c, hab, hbc, hca, hf_eq_abc⟩ := Finset.card_eq_three.mp hf_old_card
      let e₀ : Finset (Fin K₁.n) := {a, b}
      have he0_sub_f : e₀ ⊆ f_old := by
        rw [hf_eq_abc]; intro x hx; simp [e₀] at hx ⊢; tauto
      have he0_surf : e₀ ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, f_old, hf_old, he0_sub_f⟩
      let L₀ := (fc1SurfTris K₁ X₀₁).filter (fun f => decide (e₀ ⊆ f))
      have hL0_len : L₀.length = 2 := hClosed1.2.2.2.1 e₀ he0_surf
      have hL0_nodup : L₀.Nodup := hClosed1.2.1.filter _
      obtain ⟨g₁, g₂, hL0_eq⟩ := List.length_eq_two.mp hL0_len
      rw [hL0_eq] at hL0_nodup
      have hg12_ne : g₁ ≠ g₂ := (List.nodup_cons.mp hL0_nodup).1 ∘ List.mem_singleton.mpr
      let f₂ := if g₁ = f_old then g₂ else g₁
      have hf2_in_L0 : f₂ ∈ L₀ := by
        rw [hL0_eq]; dsimp [f₂]; split_ifs <;> simp
      have hf2_ne : f₂ ≠ f_old := by
        dsimp [f₂]; split_ifs with h1
        · exact fun h2 => hg12_ne (h1.trans h2.symm)
        · exact h1
      obtain ⟨hf2_mem, hf2_dec⟩ := List.mem_filter.mp hf2_in_L0
      have he0_sub_f2 : e₀ ⊆ f₂ := of_decide_eq_true hf2_dec
      obtain ⟨⟨e', he'_in_Esub⟩, _⟩ := hEdgeChains e₀ he0_surf
      obtain ⟨he'_surf, he'_img_e0⟩ := Finset.mem_filter.mp he'_in_Esub
      have he'_in_f1 : e' ∈ surf2Edges K'.n tris_f := by
        rw [hEdges_f]
        exact Finset.mem_filter.mpr ⟨he'_surf, he'_img_e0.trans (hSimpMono he0_sub_f)⟩
      obtain ⟨_, f'₁, hf'1_in, he'_sub_f'1⟩ := (Finset.mem_filter.mp he'_in_f1).2
      obtain ⟨_, _, _, _, hEdges_f2⟩ := hPatchCarrAndSkel f₂ hf2_mem
      let tris_f2 := (fc1SurfTris K' X₀_ref).filter
        (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f₂))
      have he'_in_f2 : e' ∈ surf2Edges K'.n tris_f2 := by
        rw [hEdges_f2]
        exact Finset.mem_filter.mpr ⟨he'_surf, he'_img_e0.trans (hSimpMono he0_sub_f2)⟩
      obtain ⟨_, f'₂, hf'2_in, he'_sub_f'2⟩ := (Finset.mem_filter.mp he'_in_f2).2
      obtain ⟨hf'2_ref, hf'2_dec⟩ := List.mem_filter.mp hf'2_in
      have hf'2_sub_f2 : ι_ref '' zhSimplexCarrier K'.n f'₂ ⊆ zhSimplexCarrier K₁.n f₂ :=
        of_decide_eq_true hf'2_dec
      have hf'2_not_trisf : f'₂ ∉ tris_f := by
        intro hm
        have hf'2_sub_fold : ι_ref '' zhSimplexCarrier K'.n f'₂ ⊆ zhSimplexCarrier K₁.n f_old :=
          of_decide_eq_true (List.mem_filter.mp hm).2
        obtain ⟨g_u, _, huniq⟩ := hUniqParent f'₂ hf'2_ref
        have eq1 : f₂ = g_u := huniq f₂ ⟨hf2_mem, hf'2_sub_f2⟩
        have eq2 : f_old = g_u := huniq f_old ⟨hf_old, hf'2_sub_fold⟩
        exact hf2_ne (eq1.trans eq2.symm)
      let L_amb := (fc1SurfTris K' X₀_ref).filter (fun f' => decide (e' ⊆ f'))
      let L_sub := tris_f.filter (fun f' => decide (e' ⊆ f'))
      have hLamb_len : L_amb.length = 2 := hClosed_ref.2.2.2.1 e' he'_surf
      have hLamb_nodup : L_amb.Nodup := hClosed_ref.2.1.filter _
      have hLsub_nodup : L_sub.Nodup := (hClosed_ref.2.1.filter _).filter _
      have hf'1_Lsub : f'₁ ∈ L_sub := List.mem_filter.mpr ⟨hf'1_in, decide_eq_true he'_sub_f'1⟩
      have hLsub_ge1 : 1 ≤ L_sub.length := List.length_pos_of_mem hf'1_Lsub
      have hssub : L_sub.toFinset ⊂ L_amb.toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨f'₂, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf'2_ref, decide_eq_true he'_sub_f'2⟩), ?_⟩
          intro hm
          exact hf'2_not_trisf (List.mem_filter.mp (List.mem_toFinset.mp hm)).1
        · intro x hx
          obtain ⟨hx_trisf, hx_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(List.mem_filter.mp hx_trisf).1, hx_dec⟩)
      have hcard_lt : L_sub.toFinset.card < L_amb.toFinset.card := Finset.card_lt_card hssub
      rw [List.toFinset_card_of_nodup hLsub_nodup, List.toFinset_card_of_nodup hLamb_nodup,
        hLamb_len] at hcard_lt
      have hLsub_len1 : L_sub.length = 1 := by omega
      exact ⟨e', Finset.mem_filter.mpr ⟨he'_in_f1, hLsub_len1⟩⟩
    let A_sub := surf2Carrier K'.n tris_f
    let B_old := zhSimplexCarrier K₁.n f_old
    have hSub_AB : ∀ w ∈ A_sub, ι_ref w ∈ B_old := fun w hw => by
      dsimp only [B_old]; rw [← hKimg_eq]; exact ⟨w, hw, rfl⟩
    let f_res : ↥A_sub → ↥B_old := fun x => ⟨ι_ref x.1, hSub_AB x.1 x.2⟩
    have hCont_fres : Continuous f_res :=
      (ι_ref.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    have hBij_fres : Function.Bijective f_res := by
      refine ⟨fun x₁ x₂ heq => ?_, fun y => ?_⟩
      · exact Subtype.ext (hInj_ref (hAsub_carr x₁.2) (hAsub_carr x₂.2) (congrArg Subtype.val heq))
      · have hy : y.1 ∈ ι_ref '' A_sub := hKimg_eq.symm ▸ y.2
        rcases hy with ⟨x, hx, hxy⟩
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let e_bij : ↥A_sub ≃ ↥B_old := Equiv.ofBijective f_res hBij_fres
    have : CompactSpace ↥A_sub := isCompact_iff_compactSpace.mp hComp_Asub
    have hCont_esymm : Continuous ⇑e_bij.symm :=
      (show Continuous ⇑e_bij from hCont_fres).continuous_symm_of_equiv_compact_to_t2
    let inv_ref : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) :=
      fun y => if hy : y ∈ B_old then (e_bij.symm ⟨y, hy⟩).1 else 0
    have hCont_inv : ContinuousOn inv_ref B_old := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp hCont_esymm).congr (fun ⟨y, hy⟩ => ?_)
      simp [Set.domRestrict, inv_ref, hy]
    have hMaps_inv : Set.MapsTo inv_ref B_old A_sub := by
      intro y hy; simp only [inv_ref, hy, ↓reduceDIte]; exact (e_bij.symm ⟨y, hy⟩).2
    have hLeft_inv : ∀ w ∈ A_sub, inv_ref (ι_ref w) = w := by
      intro w hw
      have hwB : ι_ref w ∈ B_old := hSub_AB w hw
      simp only [inv_ref, hwB, ↓reduceDIte]
      have heq_sub : (⟨ι_ref w, hwB⟩ : ↥B_old) = e_bij ⟨w, hw⟩ := rfl
      rw [heq_sub, e_bij.symm_apply_apply]
    have hRight_inv : ∀ y ∈ B_old, ι_ref (inv_ref y) = y := by
      intro y hy
      simp only [inv_ref, hy, ↓reduceDIte]
      exact congrArg Subtype.val (e_bij.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨φ_f, ψ_f, hCont_φf, hCont_ψf, hMaps_φf, hMaps_ψf, hLeft_f, hRight_f⟩ :=
      hTk_triSq K₁.n f_old hf_old_card
    let φ : (Fin K'.n → ℝ) → ℝ × ℝ := fun w => φ_f (ι_ref w)
    let ψ : ℝ × ℝ → (Fin K'.n → ℝ) := fun p => inv_ref (ψ_f p)
    have hMaps_iota : Set.MapsTo ι_ref A_sub B_old := hSub_AB
    have hPatch : IsFC1SContractiblePatch K'.n tris_f :=
      (hTk_patch_full K'.n (fc1SurfTris K' X₀_ref) tris_f φ ψ hClosed_ref
        (hClosed_ref.2.1.filter _) (fun f' hf' => (List.mem_filter.mp hf').1) hBdryNe
        (hCont_φf.comp ι_ref.continuous_of_finiteDimensional.continuousOn hMaps_iota)
        (hCont_inv.comp hCont_ψf hMaps_ψf)
        (hMaps_φf.comp hMaps_iota)
        (hMaps_inv.comp hMaps_ψf)
        (fun w hw => by dsimp [φ, ψ]; rw [hLeft_f (ι_ref w) (hMaps_iota hw), hLeft_inv w hw])
        (fun p hp => by dsimp [φ, ψ]; rw [hRight_inv (ψ_f p) (hMaps_ψf hp), hRight_f p hp])).1
    exact ⟨hPatch, hVerts_f, hEdges_f, hKimg_eq⟩

  have hPatchConn : ∀ f_old ∈ fc1SurfTris K₁ X₀₁,
      let tris_f := (fc1SurfTris K' X₀_ref).filter
        (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))
      ι_ref '' surf2Carrier K'.n tris_f = zhSimplexCarrier K₁.n f_old ∧
      IsSimpleGraphConn (surf2Verts K'.n tris_f) tris_f ∧
      surf2Verts K'.n tris_f = X₀_ref.filter
        (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old) := by
    intro f_old hf_old
    obtain ⟨hP, hV, _, hImg⟩ := hPatchesFull f_old hf_old
    exact ⟨hImg, hP.2.2.2.2.2.1, hV⟩

  
  have hAdjSymm : ∀ {M : ZHCombMan3} {X : Finset (Fin M.n)} {u v : Fin M.n},
      fc1SurfAdj (fc1SurfTris M X) u v → fc1SurfAdj (fc1SurfTris M X) v u := by
    rintro M X u v ⟨f, hf, hu, hv⟩
    exact ⟨f, hf, hv, hu⟩

  have hRSymm : ∀ {M : ZHCombMan3} {X : Finset (Fin M.n)} {u v : Fin M.n},
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) u v →
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) v u := by
    intro M X u v h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hab _ ih => exact ih.tail (hAdjSymm hab)

  have hCompEqOfMem : ∀ {M : ZHCombMan3} {X : Finset (Fin M.n)} {x₀ y : Fin M.n},
      y ∈ fc1CompVerts M X x₀ → fc1CompVerts M X y = fc1CompVerts M X x₀ := by
    intro M X x₀ y hy
    obtain ⟨_, hRxy⟩ := Finset.mem_filter.mp hy
    ext u
    simp only [fc1CompVerts, Finset.mem_filter]
    exact ⟨fun ⟨huX, hRyu⟩ => ⟨huX, hRxy.trans hRyu⟩,
           fun ⟨huX, hRxu⟩ => ⟨huX, (hRSymm hRxy).trans hRxu⟩⟩

  have hCompDisj : ∀ {M : ZHCombMan3} {X C₁ C₂ : Finset (Fin M.n)},
      C₁ ∈ fc1SurfComps M X → C₂ ∈ fc1SurfComps M X → C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro M X C₁ C₂ hC₁ hC₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
    exact hne ((hCompEqOfMem hy₁).symm.trans (hCompEqOfMem hy₂))

  have hTriSat : ∀ {M : ZHCombMan3} {X C f : Finset (Fin M.n)},
      C ∈ fc1SurfComps M X → f ∈ fc1SurfTris M X → ((f ∩ C).Nonempty ↔ f ⊆ C) := by
    intro M X C f hC hf
    have hf_pow : f ∈ X.powersetCard 3 := Finset.mem_toList.mp (List.mem_filter.mp hf).1
    obtain ⟨hf_sub_X, hf_card3⟩ := Finset.mem_powersetCard.mp hf_pow
    constructor
    · rintro ⟨u, hu_inter⟩ w hw
      rcases Finset.mem_image.mp hC with ⟨x₀, _, rfl⟩
      obtain ⟨hu_f, hu_C⟩ := Finset.mem_inter.mp hu_inter
      obtain ⟨_, hRxu⟩ := Finset.mem_filter.mp hu_C
      exact Finset.mem_filter.mpr ⟨hf_sub_X hw, hRxu.tail ⟨f, hf, hu_f, hw⟩⟩
    · intro hsub
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
      exact ⟨u, Finset.mem_inter.mpr ⟨hu, hsub hu⟩⟩

  let carrOf1 : Finset (Fin K₁.n) → Set (Fin K₁.n → ℝ) :=
    fun C => surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C)))
  let carrOf' : Finset (Fin K'.n) → Set (Fin K'.n → ℝ) :=
    fun C' => surf2Carrier K'.n ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C')))

  have hCarr1Disj : ∀ {C₁ C₂ : Finset (Fin K₁.n)},
      C₁ ∈ fc1SurfComps K₁ X₀₁ → C₂ ∈ fc1SurfComps K₁ X₀₁ → C₁ ≠ C₂ →
      Disjoint (carrOf1 C₁) (carrOf1 C₂) := by
    intro C₁ C₂ hC₁ hC₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨f₁, hf₁_flt, hw₁⟩ ⟨f₂, hf₂_flt, hw₂⟩
    have hf₁_sub : f₁ ⊆ C₁ := of_decide_eq_true (List.mem_filter.mp hf₁_flt).2
    have hf₂_sub : f₂ ⊆ C₂ := of_decide_eq_true (List.mem_filter.mp hf₂_flt).2
    have hex_pos : ∃ j₀ : Fin K₁.n, 0 < w j₀ := by
      by_contra hall
      simp only [not_exists, not_lt] at hall
      have h0 : ∑ j : Fin K₁.n, w j = 0 :=
        Finset.sum_eq_zero (fun j _ => le_antisymm (hall j) (hw₁.1 j))
      linarith [hw₁.2.1]
    obtain ⟨j₀, hj₀_pos⟩ := hex_pos
    have hj₁ : j₀ ∈ f₁ := by
      by_contra hnot; linarith [hw₁.2.2 j₀ hnot]
    have hj₂ : j₀ ∈ f₂ := by
      by_contra hnot; linarith [hw₂.2.2 j₀ hnot]
    exact Finset.disjoint_left.mp (hCompDisj hC₁ hC₂ hne) (hf₁_sub hj₁) (hf₂_sub hj₂)

  let Ψ : Finset (Fin K₁.n) → Finset (Fin K'.n) :=
    fun C => X₀_ref.filter (fun v' => ι_ref (Pi.single v' 1) ∈ carrOf1 C)

  have hPsiTriEquiv : ∀ {C : Finset (Fin K₁.n)} (hC : C ∈ fc1SurfComps K₁ X₀₁)
      {f' : Finset (Fin K'.n)} (hf' : f' ∈ fc1SurfTris K' X₀_ref)
      {f_old : Finset (Fin K₁.n)} (hf_old : f_old ∈ fc1SurfTris K₁ X₀₁)
      (hsub_old : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old),
      (f' ⊆ Ψ C → (f' ∩ Ψ C).Nonempty) ∧
      ((f' ∩ Ψ C).Nonempty → f_old ⊆ C) ∧
      (f_old ⊆ C → ι_ref '' zhSimplexCarrier K'.n f' ⊆ carrOf1 C) ∧
      (ι_ref '' zhSimplexCarrier K'.n f' ⊆ carrOf1 C → f' ⊆ Ψ C) := by
    intro C hC f' hf' f_old hf_old hsub_old
    have hf'_card : f'.card = 3 := ((hTris_ref_iff f').mp hf').1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hsub
      obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by omega : 0 < f'.card)
      exact ⟨v', Finset.mem_inter.mpr ⟨hv', hsub hv'⟩⟩
    · rintro ⟨v', hv'_inter⟩
      obtain ⟨hv'_f', hv'_Psi⟩ := Finset.mem_inter.mp hv'_inter
      have hw_fold : ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old :=
        hsub_old ⟨Pi.single v' 1, hSingleSimp v' f' hv'_f', rfl⟩
      rcases (Finset.mem_filter.mp hv'_Psi).2 with ⟨g_old, hg_flt, hw_gold⟩
      have hg_sub : g_old ⊆ C := of_decide_eq_true (List.mem_filter.mp hg_flt).2
      have hex_pos : ∃ j₀ : Fin K₁.n, 0 < ι_ref (Pi.single v' 1) j₀ := by
        by_contra hall
        simp only [not_exists, not_lt] at hall
        have h0 : ∑ j : Fin K₁.n, ι_ref (Pi.single v' 1) j = 0 :=
          Finset.sum_eq_zero (fun j _ => le_antisymm (hall j) ((hVertImgProps v').1 j))
        linarith [(hVertImgProps v').2]
      obtain ⟨j₀, hj₀_pos⟩ := hex_pos
      have hj_f : j₀ ∈ f_old := by by_contra hnot; linarith [hw_fold.2.2 j₀ hnot]
      have hj_g : j₀ ∈ g_old := by by_contra hnot; linarith [hw_gold.2.2 j₀ hnot]
      exact (hTriSat hC hf_old).mp ⟨j₀, Finset.mem_inter.mpr ⟨hj_f, hg_sub hj_g⟩⟩
    · intro hfold_C y hy
      exact ⟨f_old, List.mem_filter.mpr ⟨hf_old, decide_eq_true hfold_C⟩, hsub_old hy⟩
    · intro himg_C v' hv'_f'
      have hv'_X : v' ∈ X₀_ref :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf').1)).1 hv'_f'
      exact Finset.mem_filter.mpr
        ⟨hv'_X, himg_C ⟨Pi.single v' 1, hSingleSimp v' f' hv'_f', rfl⟩⟩

  have hPsiCarr : ∀ {C : Finset (Fin K₁.n)}, C ∈ fc1SurfComps K₁ X₀₁ →
      ι_ref '' carrOf' (Ψ C) = carrOf1 C := by
    intro C hC
    ext y
    constructor
    · rintro ⟨w', ⟨f', hf'_flt, hw'_f'⟩, rfl⟩
      obtain ⟨hf', hf'_dec⟩ := List.mem_filter.mp hf'_flt
      have hf'_sub_Psi : f' ⊆ Ψ C := of_decide_eq_true hf'_dec
      obtain ⟨f_old, ⟨hf_old, hsub_old⟩, _⟩ := hUniqParent f' hf'
      obtain ⟨h1, h2, h3, _⟩ := hPsiTriEquiv hC hf' hf_old hsub_old
      exact h3 (h2 (h1 hf'_sub_Psi)) ⟨w', hw'_f', rfl⟩
    · rintro ⟨f_old, hf_old_flt, hy_f⟩
      obtain ⟨hf_old, hf_old_dec⟩ := List.mem_filter.mp hf_old_flt
      have hfold_C : f_old ⊆ C := of_decide_eq_true hf_old_dec
      obtain ⟨hCarr_patch, _, _⟩ := hPatchConn f_old hf_old
      have hy_img : y ∈ ι_ref '' surf2Carrier K'.n
          ((fc1SurfTris K' X₀_ref).filter
            (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))) := by
        rwa [hCarr_patch]
      rcases hy_img with ⟨w', ⟨f', hf'_trisf, hw'_f'⟩, rfl⟩
      obtain ⟨hf', hf'_dec⟩ := List.mem_filter.mp hf'_trisf
      have hsub_old : ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old :=
        of_decide_eq_true hf'_dec
      obtain ⟨_, _, h3, h4⟩ := hPsiTriEquiv hC hf' hf_old hsub_old
      have hf'_Psi : f' ⊆ Ψ C := h4 (h3 hfold_C)
      exact ⟨w', ⟨f', List.mem_filter.mpr ⟨hf', decide_eq_true hf'_Psi⟩, hw'_f'⟩, rfl⟩

  let liftV : (x : Fin K₁.n) → x ∈ X₀₁ → Fin K'.n :=
    fun x hx => Classical.choose (hCornerLift x hx)
  have hLiftV_spec : ∀ (x : Fin K₁.n) (hx : x ∈ X₀₁),
      liftV x hx ∈ X₀_ref ∧ ι_ref (Pi.single (liftV x hx) 1) = Pi.single x 1 :=
    fun x hx => (Classical.choose_spec (hCornerLift x hx)).1

  have hConnInPatch : ∀ {f_old : Finset (Fin K₁.n)} (hf_old : f_old ∈ fc1SurfTris K₁ X₀₁)
      {u' v' : Fin K'.n},
      u' ∈ X₀_ref → v' ∈ X₀_ref →
      ι_ref (Pi.single u' 1) ∈ zhSimplexCarrier K₁.n f_old →
      ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old →
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) u' v' := by
    intro f_old hf_old u' v' hu' hv' hu'_img hv'_img
    obtain ⟨_, hConn, hVerts_f⟩ := hPatchConn f_old hf_old
    have hu'_V : u' ∈ surf2Verts K'.n
        ((fc1SurfTris K' X₀_ref).filter
          (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))) := by
      rw [hVerts_f]; exact Finset.mem_filter.mpr ⟨hu', hu'_img⟩
    have hv'_V : v' ∈ surf2Verts K'.n
        ((fc1SurfTris K' X₀_ref).filter
          (fun f' => decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old))) := by
      rw [hVerts_f]; exact Finset.mem_filter.mpr ⟨hv', hv'_img⟩
    have hRel := hConn.2 u' hu'_V v' hv'_V
    clear hu' hv' hu'_img hv'_img hu'_V hv'_V
    induction hRel using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hab _ ih =>
        rcases hab with ⟨f', hf'_in, ha, hb⟩
        exact Relation.ReflTransGen.head ⟨f', (List.mem_filter.mp hf'_in).1, ha, hb⟩ ih

  have hLiftR1 : ∀ {a b : Fin K₁.n},
      Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) a b →
      ∀ (ha : a ∈ X₀₁) (hb : b ∈ X₀₁),
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref))
          (liftV a ha) (liftV b hb) := by
    intro a b hR
    induction hR using Relation.ReflTransGen.head_induction_on with
    | refl => intros; exact .refl
    | @head a d hab _ ih =>
        intro ha hb
        rcases hab with ⟨f_old, hf_old, ha_f, hd_f⟩
        have hf_sub_X : f_old ⊆ X₀₁ :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_old).1)).1
        have hd : d ∈ X₀₁ := hf_sub_X hd_f
        have hstep : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref))
            (liftV a ha) (liftV d hd) := by
          refine hConnInPatch hf_old (hLiftV_spec a ha).1 (hLiftV_spec d hd).1 ?_ ?_
          · rw [(hLiftV_spec a ha).2]; exact hSingleSimp a f_old ha_f
          · rw [(hLiftV_spec d hd).2]; exact hSingleSimp d f_old hd_f
        exact hstep.trans (ih hd hb)

  have hPsiCompEq : ∀ (x₀ : Fin K₁.n) (hx₀ : x₀ ∈ X₀₁),
      Ψ (fc1CompVerts K₁ X₀₁ x₀) = fc1CompVerts K' X₀_ref (liftV x₀ hx₀) := by
    intro x₀ hx₀
    let C := fc1CompVerts K₁ X₀₁ x₀
    have hC_mem : C ∈ fc1SurfComps K₁ X₀₁ := Finset.mem_image_of_mem _ hx₀
    have hLift_in_Psi : liftV x₀ hx₀ ∈ Ψ C := by
      have hx₀_V : x₀ ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := by rwa [hVerts1]
      obtain ⟨f_old, hf_old, hx₀_f⟩ := (Finset.mem_filter.mp hx₀_V).2
      have hx₀_C : x₀ ∈ C := Finset.mem_filter.mpr ⟨hx₀, .refl⟩
      have hf_sub_C : f_old ⊆ C := (hTriSat hC_mem hf_old).mp ⟨x₀, Finset.mem_inter.mpr ⟨hx₀_f, hx₀_C⟩⟩
      refine Finset.mem_filter.mpr ⟨(hLiftV_spec x₀ hx₀).1, ?_⟩
      rw [(hLiftV_spec x₀ hx₀).2]
      exact ⟨f_old, List.mem_filter.mpr ⟨hf_old, decide_eq_true hf_sub_C⟩, hSingleSimp x₀ f_old hx₀_f⟩
    ext v'
    constructor
    · intro hv'_Psi
      obtain ⟨hv'_X, f_old, hf_old_flt, hv'_f⟩ := Finset.mem_filter.mp hv'_Psi
      obtain ⟨hf_old, hf_old_dec⟩ := List.mem_filter.mp hf_old_flt
      have hf_sub_C : f_old ⊆ C := of_decide_eq_true hf_old_dec
      have hf_card : f_old.card = 3 := hClosed1.2.2.1 f_old hf_old
      obtain ⟨y, hy_f⟩ := Finset.card_pos.mp (by omega : 0 < f_old.card)
      obtain ⟨hy_X, hR_x0y⟩ := Finset.mem_filter.mp (hf_sub_C hy_f)
      have hR1 := hLiftR1 hR_x0y hx₀ hy_X
      have hR2 : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref))
          (liftV y hy_X) v' := by
        refine hConnInPatch hf_old (hLiftV_spec y hy_X).1 hv'_X ?_ hv'_f
        rw [(hLiftV_spec y hy_X).2]; exact hSingleSimp y f_old hy_f
      exact Finset.mem_filter.mpr ⟨hv'_X, hR1.trans hR2⟩
    · intro hv'_comp
      obtain ⟨_, hR⟩ := Finset.mem_filter.mp hv'_comp
      have hClosedPsi : ∀ {a' b' : Fin K'.n},
          Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) a' b' →
          a' ∈ Ψ C → b' ∈ Ψ C := by
        intro a' b' hRab
        induction hRab using Relation.ReflTransGen.head_induction_on with
        | refl => exact id
        | @head a' d' had _ ih =>
            intro ha'_Psi
            rcases had with ⟨f', hf', ha'_f', hd'_f'⟩
            obtain ⟨f_old, ⟨hf_old, hsub_old⟩, _⟩ := hUniqParent f' hf'
            obtain ⟨_, h2, h3, h4⟩ := hPsiTriEquiv hC_mem hf' hf_old hsub_old
            have hf'_Psi : f' ⊆ Ψ C :=
              h4 (h3 (h2 ⟨a', Finset.mem_inter.mpr ⟨ha'_f', ha'_Psi⟩⟩))
            exact ih (hf'_Psi hd'_f')
      exact hClosedPsi hR hLift_in_Psi

  have hPsiMem : ∀ {C : Finset (Fin K₁.n)}, C ∈ fc1SurfComps K₁ X₀₁ →
      Ψ C ∈ fc1SurfComps K' X₀_ref := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨x₀, hx₀, rfl⟩
    rw [hPsiCompEq x₀ hx₀]
    exact Finset.mem_image_of_mem _ (hLiftV_spec x₀ hx₀).1

  have hPsiSurj : ∀ C_r ∈ fc1SurfComps K' X₀_ref,
      ∃ C ∈ fc1SurfComps K₁ X₀₁, C_r = Ψ C := by
    intro C_r hCr
    rcases Finset.mem_image.mp hCr with ⟨v', hv'_X, rfl⟩
    rcases (Finset.mem_filter.mp hv'_X).2 with ⟨f_old, hf_old, hv'_f⟩
    have hf_card : f_old.card = 3 := hClosed1.2.2.1 f_old hf_old
    obtain ⟨y, hy_f⟩ := Finset.card_pos.mp (by omega : 0 < f_old.card)
    have hf_sub_X : f_old ⊆ X₀₁ :=
      (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_old).1)).1
    have hy_X : y ∈ X₀₁ := hf_sub_X hy_f
    let C := fc1CompVerts K₁ X₀₁ y
    have hC_mem : C ∈ fc1SurfComps K₁ X₀₁ := Finset.mem_image_of_mem _ hy_X
    have hy_C : y ∈ C := Finset.mem_filter.mpr ⟨hy_X, .refl⟩
    have hf_sub_C : f_old ⊆ C := (hTriSat hC_mem hf_old).mp ⟨y, Finset.mem_inter.mpr ⟨hy_f, hy_C⟩⟩
    have hv'_Psi : v' ∈ Ψ C := Finset.mem_filter.mpr
      ⟨hv'_X, f_old, List.mem_filter.mpr ⟨hf_old, decide_eq_true hf_sub_C⟩, hv'_f⟩
    have hv'_Cr : v' ∈ fc1CompVerts K' X₀_ref v' := Finset.mem_filter.mpr ⟨hv'_X, .refl⟩
    refine ⟨C, hC_mem, ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hCompDisj hCr (hPsiMem hC_mem) hne) hv'_Cr hv'_Psi

  let C_star_ref := Ψ C_star
  have hCstar_ref_mem : C_star_ref ∈ fc1SurfComps K' X₀_ref := hPsiMem hCstar_mem

  have hBystDisjCube : ∀ {C : Finset (Fin K₁.n)},
      C ∈ fc1SurfComps K₁ X₀₁ → C ≠ C_star →
      Disjoint (E_safe '' closedCube3 1) (carrOf1 C) := by
    intro C hC hC_ne
    rw [Set.disjoint_left]
    rintro w ⟨q, hq, rfl⟩ hw_C
    have hw_Sall : E_safe q ∈ S_all := by
      rcases hw_C with ⟨f, hf_flt, hw_f⟩
      exact ⟨f, (List.mem_filter.mp hf_flt).1, hw_f⟩
    have hmax1 : max (|q 0|) (|q 1|) = 1 := (hEsafe_Sall q hq).mp hw_Sall
    have hw_Cstar : E_safe q ∈ carrOf1 C_star := hEsafe_SCstar q hq hmax1
    exact Set.disjoint_left.mp (hCarr1Disj hC hCstar_mem hC_ne) hw_C hw_Cstar

  have hBystPerm : ∀ C_r ∈ fc1SurfComps K' X₀_ref, C_r ≠ C_star_ref →
      C_r ∈ fc1SurfComps K' X₀' ∧
      List.Perm
        ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C_r)))
        ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_r))) := by
    intro C_r hCr_mem hCr_ne
    obtain ⟨C, hC_mem, rfl⟩ := hPsiSurj C_r hCr_mem
    have hC_ne : C ≠ C_star := fun h => hCr_ne (congrArg Ψ h)
    have hDisjCube := hBystDisjCube hC_mem hC_ne
    have hPsi_sub_Xprime : Ψ C ⊆ X₀' := by
      intro v' hv'_Psi
      have hw_C : ι_ref (Pi.single v' 1) ∈ carrOf1 C := (Finset.mem_filter.mp hv'_Psi).2
      have hw_Sall : ι_ref (Pi.single v' 1) ∈ S_all := by
        rcases hw_C with ⟨f, hf_flt, hw_f⟩
        exact ⟨f, (List.mem_filter.mp hf_flt).1, hw_f⟩
      have hw_not_A : ι_ref (Pi.single v' 1) ∉ A_open := by
        rintro ⟨q, ⟨hq_cube, _, _⟩, hq_eq⟩
        exact Set.disjoint_left.mp hDisjCube ⟨q, hq_cube, hq_eq⟩ hw_C
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v', Or.inl ⟨hw_Sall, hw_not_A⟩⟩
    have hTriIff : ∀ f' : Finset (Fin K'.n),
        (f' ∈ fc1SurfTris K' X₀' ∧ (f' ∩ Ψ C).Nonempty) ↔
        (f' ∈ fc1SurfTris K' X₀_ref ∧ f' ⊆ Ψ C) := by
      intro f'
      constructor
      · rintro ⟨hf'_prime, v', hv'_inter⟩
        obtain ⟨hv'_f', hv'_Psi⟩ := Finset.mem_inter.mp hv'_inter
        have hw_C : ι_ref (Pi.single v' 1) ∈ carrOf1 C := (Finset.mem_filter.mp hv'_Psi).2
        obtain ⟨hf'_card, hf'_tet, hcases⟩ := (hTris_prime_iff f').mp hf'_prime
        have hw_in_f' : ι_ref (Pi.single v' 1) ∈ ι_ref '' zhSimplexCarrier K'.n f' :=
          ⟨Pi.single v' 1, hSingleSimp v' f' hv'_f', rfl⟩
        have hf'_sub_Sall : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all := by
          rcases hcases with hrem | hdneg | hdpos
          · exact fun y hy => (hrem hy).1
          · exfalso
            rcases hdneg hw_in_f' with ⟨q, ⟨hq_cube, _⟩, hq_eq⟩
            exact Set.disjoint_left.mp hDisjCube ⟨q, hq_cube, hq_eq⟩ hw_C
          · exfalso
            rcases hdpos hw_in_f' with ⟨q, ⟨hq_cube, _⟩, hq_eq⟩
            exact Set.disjoint_left.mp hDisjCube ⟨q, hq_cube, hq_eq⟩ hw_C
        have hf'_ref : f' ∈ fc1SurfTris K' X₀_ref :=
          (hTris_ref_iff f').mpr ⟨hf'_card, hf'_tet, hf'_sub_Sall⟩
        exact ⟨hf'_ref, (hTriSat hCr_mem hf'_ref).mp ⟨v', hv'_inter⟩⟩
      · rintro ⟨hf'_ref, hf'_sub_Psi⟩
        obtain ⟨hf'_card, hf'_tet, _⟩ := (hTris_ref_iff f').mp hf'_ref
        have hf'_prime : f' ∈ fc1SurfTris K' X₀' := by
          refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr
            ⟨hf'_sub_Psi.trans hPsi_sub_Xprime, hf'_card⟩), decide_eq_true hf'_tet⟩
        obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by omega : 0 < f'.card)
        exact ⟨hf'_prime, v', Finset.mem_inter.mpr ⟨hv', hf'_sub_Psi hv'⟩⟩
    rcases Finset.mem_image.mp hCr_mem with ⟨v'₀, hv'₀_Xref, hEq_v0⟩
    have hv'₀_Psi : v'₀ ∈ Ψ C := by
      rw [← hEq_v0]; exact Finset.mem_filter.mpr ⟨hv'₀_Xref, .refl⟩
    have hv'₀_Xprime : v'₀ ∈ X₀' := hPsi_sub_Xprime hv'₀_Psi
    have hPsi_eq_prime : Ψ C = fc1CompVerts K' X₀' v'₀ := by
      rw [← hEq_v0] at hCr_mem hPsi_sub_Xprime hTriIff ⊢
      ext w'
      constructor
      · intro hw'_Cr
        obtain ⟨_, hR_ref⟩ := Finset.mem_filter.mp hw'_Cr
        have hStepFwd : ∀ {a' b' : Fin K'.n},
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) a' b' →
            a' ∈ fc1CompVerts K' X₀_ref v'₀ →
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) a' b' ∧
              b' ∈ fc1CompVerts K' X₀_ref v'₀ := by
          intro a' b' hR
          induction hR using Relation.ReflTransGen.head_induction_on with
          | refl => intro ha'; exact ⟨.refl, ha'⟩
          | @head a' d' had _ ih =>
              intro ha'
              rcases had with ⟨f', hf'_ref, ha'_f', hd'_f'⟩
              have hf'_sub_Cr : f' ⊆ fc1CompVerts K' X₀_ref v'₀ :=
                (hTriSat hCr_mem hf'_ref).mp ⟨a', Finset.mem_inter.mpr ⟨ha'_f', ha'⟩⟩
              have hf'_prime : f' ∈ fc1SurfTris K' X₀' :=
                ((hTriIff f').mpr ⟨hf'_ref, hf'_sub_Cr⟩).1
              obtain ⟨hR_db, hb'_Cr⟩ := ih (hf'_sub_Cr hd'_f')
              exact ⟨Relation.ReflTransGen.head ⟨f', hf'_prime, ha'_f', hd'_f'⟩ hR_db, hb'_Cr⟩
        obtain ⟨hR_pr, _⟩ := hStepFwd hR_ref (Finset.mem_filter.mpr ⟨hv'₀_Xref, .refl⟩)
        exact Finset.mem_filter.mpr ⟨hPsi_sub_Xprime hw'_Cr, hR_pr⟩
      · intro hw'_pr
        obtain ⟨_, hR_pr⟩ := Finset.mem_filter.mp hw'_pr
        have hStepBwd : ∀ {a' b' : Fin K'.n},
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) a' b' →
            a' ∈ fc1CompVerts K' X₀_ref v'₀ →
            b' ∈ fc1CompVerts K' X₀_ref v'₀ := by
          intro a' b' hR
          induction hR using Relation.ReflTransGen.head_induction_on with
          | refl => exact id
          | @head a' d' had _ ih =>
              intro ha'
              rcases had with ⟨f', hf'_pr, ha'_f', hd'_f'⟩
              have hf'_sub_Cr : f' ⊆ fc1CompVerts K' X₀_ref v'₀ :=
                ((hTriIff f').mp ⟨hf'_pr, a', Finset.mem_inter.mpr ⟨ha'_f', ha'⟩⟩).2
              exact ih (hf'_sub_Cr hd'_f')
        exact hStepBwd hR_pr (Finset.mem_filter.mpr ⟨hv'₀_Xref, .refl⟩)
    refine ⟨hPsi_eq_prime ▸ Finset.mem_image_of_mem _ hv'₀_Xprime, ?_⟩
    rw [List.perm_ext_iff_of_nodup (hClosed_prime.2.1.filter _) (hClosed_ref.2.1.filter _)]
    intro f'
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hf'_pr, hf'_sub⟩
      have hf'_card : f'.card = 3 := hClosed_prime.2.2.1 f' hf'_pr
      obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by omega : 0 < f'.card)
      exact (hTriIff f').mp ⟨hf'_pr, v', Finset.mem_inter.mpr ⟨hv', hf'_sub hv'⟩⟩
    · rintro ⟨hf'_ref, hf'_sub⟩
      exact ⟨((hTriIff f').mpr ⟨hf'_ref, hf'_sub⟩).1, hf'_sub⟩

  have hSep_other : ∀ v ∈ X₀_ref \ C_star_ref,
      ι_ref (Pi.single v 1) ∈
        surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (¬ (f ⊆ C_star)))) := by
    intro v hv
    obtain ⟨hv_X, hv_not_Cstar⟩ := Finset.mem_sdiff.mp hv
    rcases (Finset.mem_filter.mp hv_X).2 with ⟨f_old, hf_old, hv_f⟩
    have hnot_sub : ¬ (f_old ⊆ C_star) := by
      intro hsub
      apply hv_not_Cstar
      exact Finset.mem_filter.mpr
        ⟨hv_X, f_old, List.mem_filter.mpr ⟨hf_old, decide_eq_true hsub⟩, hv_f⟩
    exact ⟨f_old, List.mem_filter.mpr ⟨hf_old, decide_eq_true hnot_sub⟩, hv_f⟩

  have hPre_iff : ∀ f' : Finset (Fin K'.n),
      f' ∈ (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref)) ↔
        f' ∈ fc1SurfTris K' X₀_ref ∧
        ι_ref '' zhSimplexCarrier K'.n f' ⊆ carrOf1 C_star := by
    intro f'
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hf', hf'_sub⟩
      obtain ⟨f_old, ⟨hf_old, hsub_old⟩, _⟩ := hUniqParent f' hf'
      obtain ⟨h1, h2, h3, _⟩ := hPsiTriEquiv hCstar_mem hf' hf_old hsub_old
      exact ⟨hf', h3 (h2 (h1 hf'_sub))⟩
    · rintro ⟨hf', himg⟩
      obtain ⟨f_old, ⟨hf_old, hsub_old⟩, _⟩ := hUniqParent f' hf'
      obtain ⟨_, _, _, h4⟩ := hPsiTriEquiv hCstar_mem hf' hf_old hsub_old
      exact ⟨hf', h4 himg⟩

  let postComps := (fc1SurfComps K' X₀').filter
    (fun C' => C' ∉ (fc1SurfComps K' X₀_ref).erase C_star_ref)
  have hPost_iff : ∀ f' : Finset (Fin K'.n),
      f' ∈ (fc1SurfTris K' X₀').filter (fun f => decide (∃ C' ∈ postComps, f ⊆ C')) ↔
        f' ∈ fc1SurfTris K' X₀' ∧
        ι_ref '' zhSimplexCarrier K'.n f' ⊆
          (carrOf1 C_star \ A_open) ∪ D_neg ∪ D_pos := by
    intro f'
    simp only [List.mem_filter, decide_eq_true_eq]
    by_cases hf'_pr : f' ∈ fc1SurfTris K' X₀'
    · simp only [hf'_pr, true_and]
      have hf'_pow : f' ∈ X₀'.powersetCard 3 :=
        Finset.mem_toList.mp (List.mem_filter.mp hf'_pr).1
      obtain ⟨hf'_sub_X', hf'_card3⟩ := Finset.mem_powersetCard.mp hf'_pow
      obtain ⟨v'₀, hv'₀_f'⟩ := Finset.card_pos.mp (by omega : 0 < f'.card)
      have hv'₀_X' : v'₀ ∈ X₀' := hf'_sub_X' hv'₀_f'
      let C'₀ := fc1CompVerts K' X₀' v'₀
      have hC'0_mem : C'₀ ∈ fc1SurfComps K' X₀' := Finset.mem_image_of_mem _ hv'₀_X'
      have hv'₀_C'0 : v'₀ ∈ C'₀ := Finset.mem_filter.mpr ⟨hv'₀_X', .refl⟩
      have hf'_sub_C'0 : f' ⊆ C'₀ :=
        (hTriSat hC'0_mem hf'_pr).mp ⟨v'₀, Finset.mem_inter.mpr ⟨hv'₀_f', hv'₀_C'0⟩⟩
      by_cases hByst : C'₀ ∈ (fc1SurfComps K' X₀_ref).erase C_star_ref
      · obtain ⟨hC'0_ne_star, hC'0_in_ref⟩ := Finset.mem_erase.mp hByst
        obtain ⟨C, hC_mem, hC'0_eq_Psi⟩ := hPsiSurj C'₀ hC'0_in_ref
        have hC_ne : C ≠ C_star := fun h => hC'0_ne_star (hC'0_eq_Psi.trans (congrArg Ψ h))
        have hDisjCube := hBystDisjCube hC_mem hC_ne
        constructor
        · rintro ⟨C', hC'_post, hf'_sub_C'⟩
          obtain ⟨hC'_mem, hC'_not_er⟩ := Finset.mem_filter.mp hC'_post
          have hEq : C' = C'₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hCompDisj hC'_mem hC'0_mem hne)
              (hf'_sub_C' hv'₀_f') hv'₀_C'0
          exact absurd (hEq ▸ hByst) hC'_not_er
        · intro himg
          exfalso
          have hv'₀_Psi : v'₀ ∈ Ψ C := hC'0_eq_Psi ▸ hv'₀_C'0
          have hw₀_C : ι_ref (Pi.single v'₀ 1) ∈ carrOf1 C :=
            (Finset.mem_filter.mp hv'₀_Psi).2
          have hw₀_rhs : ι_ref (Pi.single v'₀ 1) ∈
              (carrOf1 C_star \ A_open) ∪ D_neg ∪ D_pos :=
            himg ⟨Pi.single v'₀ 1, hSingleSimp v'₀ f' hv'₀_f', rfl⟩
          rcases hw₀_rhs with (hw_rem | hw_dn) | hw_dp
          · exact Set.disjoint_left.mp (hCarr1Disj hC_mem hCstar_mem hC_ne) hw₀_C hw_rem.1
          · rcases hw_dn with ⟨q, ⟨hq_cube, _⟩, hq_eq⟩
            exact Set.disjoint_left.mp hDisjCube ⟨q, hq_cube, hq_eq⟩ hw₀_C
          · rcases hw_dp with ⟨q, ⟨hq_cube, _⟩, hq_eq⟩
            exact Set.disjoint_left.mp hDisjCube ⟨q, hq_cube, hq_eq⟩ hw₀_C
      · constructor
        · intro _
          obtain ⟨_, hf'_tet, hcases⟩ := (hTris_prime_iff f').mp hf'_pr
          rcases hcases with hrem | hdneg | hdpos
          · have hf'_ref : f' ∈ fc1SurfTris K' X₀_ref :=
              (hTris_ref_iff f').mpr ⟨hf'_card3, hf'_tet, fun y hy => (hrem hy).1⟩
            have hv'₀_Xref : v'₀ ∈ X₀_ref :=
              (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf'_ref).1)).1 hv'₀_f'
            let C_r := fc1CompVerts K' X₀_ref v'₀
            have hCr_mem : C_r ∈ fc1SurfComps K' X₀_ref := Finset.mem_image_of_mem _ hv'₀_Xref
            have hv'₀_Cr : v'₀ ∈ C_r := Finset.mem_filter.mpr ⟨hv'₀_Xref, .refl⟩
            have hCr_eq_star : C_r = C_star_ref := by
              by_contra hne
              have hCr_in_prime : C_r ∈ fc1SurfComps K' X₀' := (hBystPerm C_r hCr_mem hne).1
              have hEq : C'₀ = C_r := by
                by_contra hne'
                exact Finset.disjoint_left.mp (hCompDisj hC'0_mem hCr_in_prime hne')
                  hv'₀_C'0 hv'₀_Cr
              exact hByst (hEq ▸ Finset.mem_erase.mpr ⟨hne, hCr_mem⟩)
            have hf'_sub_star : f' ⊆ C_star_ref := hCr_eq_star ▸
              (hTriSat hCr_mem hf'_ref).mp ⟨v'₀, Finset.mem_inter.mpr ⟨hv'₀_f', hv'₀_Cr⟩⟩
            have himg_star : ι_ref '' zhSimplexCarrier K'.n f' ⊆ carrOf1 C_star :=
              ((hPre_iff f').mp (List.mem_filter.mpr ⟨hf'_ref, decide_eq_true hf'_sub_star⟩)).2
            exact fun y hy => Or.inl (Or.inl ⟨himg_star hy, (hrem hy).2⟩)
          · exact fun y hy => Or.inl (Or.inr (hdneg hy))
          · exact fun y hy => Or.inr (hdpos hy)
        · intro _
          exact ⟨C'₀, Finset.mem_filter.mpr ⟨hC'0_mem, hByst⟩, hf'_sub_C'0⟩
    · simp [hf'_pr]

  exact ⟨hClosed_ref, hVerts_ref, hNoTet_ref, hCornerLift, hEdgeChains,
    fun f_old hf_old =>
      let ⟨hP, hV, hE, _⟩ := hPatchesFull f_old hf_old
      ⟨hP, hV, hE⟩,
    hUniqParent, hEdgeDich, hVertDich,
    C_star_ref, hCstar_ref_mem, hPsiCarr hCstar_mem, hBystPerm, hSep_other,
    hPre_iff, hPost_iff⟩


theorem fc1spperm_cap_arr_sliver_safe_carriers : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg δ_fine : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SA1CellInvAndScaleSpec W₁₁ t₀ K₁ ι₁ X₀₁ η_col δ_sep
        E_safe cells_E t_of_cell δ_surg →
      FC1SBLocalArrGlueSpec K₁ 7 M_grid ℒ →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_fine
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SASurgeryCoreSpec W₁₁ t₀ K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_K' ι_ref →
      (let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
       let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
       let tris_D_neg := fc1sppermTrisDNeg K₁ X₀₁ E_safe K' ι_ref
       let tris_D_pos := fc1sppermTrisDPos K₁ X₀₁ E_safe K' ι_ref
       surf2Carrier K'.n tris_D_neg ⊆ K'.carrier ∧
       surf2Carrier K'.n tris_D_pos ⊆ K'.carrier ∧
       (∀ f ∈ tris_D_neg, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') ∧
       Disjoint (surf2Verts K'.n tris_D_neg) (surf2Verts K'.n tris_D_pos) ∧
       ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg ∧
       ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos) :=
by
  classical
  have hOpenDense_list : ∀ (α : Type) (L : List α) (U : α → Set (ℝ × ℝ)),
      (∀ a ∈ L, IsOpen (U a) ∧ Dense (U a)) →
      IsOpen {p : ℝ × ℝ | ∀ a ∈ L, p ∈ U a} ∧ Dense {p : ℝ × ℝ | ∀ a ∈ L, p ∈ U a} := by
    intro α L U hU
    induction L with
    | nil =>
      have hEq : {p : ℝ × ℝ | ∀ a ∈ ([] : List α), p ∈ U a} = Set.univ := by
        ext p; simp
      rw [hEq]
      exact ⟨isOpen_univ, dense_univ⟩
    | cons a as ih =>
      have ha := hU a List.mem_cons_self
      have has := ih (fun b hb => hU b (List.mem_cons_of_mem a hb))
      have hEq : {p : ℝ × ℝ | ∀ b ∈ a :: as, p ∈ U b} =
          U a ∩ {p : ℝ × ℝ | ∀ b ∈ as, p ∈ U b} := by
        ext p; simp [List.mem_cons, forall_eq_or_imp]
      rw [hEq]
      exact ⟨ha.1.inter has.1, ha.2.inter_of_isOpen_left has.2 ha.1⟩
  have hStep_s4 : ∀ (n : ℕ) (E_safe : R3 → (Fin n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin n × Fin n × Fin n × Fin n))
      (B_of_cell : PolyCell3 → ((Fin n → ℝ) →ᵃ[ℝ] R3))
      (ℒ : List (Fin n → ℝ))
      (s_cap : ℝ) (q₀ : R3) (η : ℝ),
      (s_cap = -(1 / 2 : ℝ) ∨ s_cap = (1 / 2 : ℝ)) →
      IsPolyCellPartition (closedCube3 1) cells_E →
      (∀ H ∈ cells_E,
        (zhTetFinset (t_of_cell H)).card = 4 ∧
        E_safe '' polyCellSet H ⊆ zhSimplexCarrier n (zhTetFinset (t_of_cell H)) ∧
        ∃ A_H : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn E_safe A_H (polyCellSet H)) →
      (∀ H ∈ cells_E,
        let B_H := B_of_cell H
        let slicePlanes : List (R3 × ℝ) :=
          [(BraidClosure.mkR3 1 0 0, -1), (BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
           (BraidClosure.mkR3 0 1 0, -1), (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 1),
           (BraidClosure.mkR3 0 0 1, -1), (BraidClosure.mkR3 0 0 1, -(3 / 4)),
           (BraidClosure.mkR3 0 0 1, -(1 / 2)), (BraidClosure.mkR3 0 0 1, 0),
           (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 1, 3 / 4),
           (BraidClosure.mkR3 0 0 1, 1)]
        (∀ q ∈ polyCellSet H, B_H (E_safe q) = q) ∧
        (∀ w ∈ zhSimplexCarrier n (zhTetFinset (t_of_cell H)),
          B_H w ∈ polyCellSet H → E_safe (B_H w) = w) ∧
        (∀ p ∈ H ++ slicePlanes,
          ∃ α ∈ ℒ, ∀ w : Fin n → ℝ, (∑ j : Fin n, w j = 1) →
            zhRefEvalLin α w = inner ℝ p.1 (B_H w) - p.2)) →
      q₀ ∈ closedCube3 1 → q₀ 2 = s_cap → 0 < η →
      ∃ (H : PolyCell3) (x₁ y₁ ρ : ℝ) (Ψ_H C_inv : R3 →ᵃ[ℝ] R3),
        let t_H := t_of_cell H
        H ∈ cells_E ∧
        0 < ρ ∧
        (∀ x ∈ Set.Ioo (x₁ - ρ) (x₁ + ρ), ∀ y ∈ Set.Ioo (y₁ - ρ) (y₁ + ρ),
          let q := BraidClosure.mkR3 x y s_cap
          q ∈ closedCube3 1 ∧ dist q q₀ < η ∧ q ∈ polyCellSet H) ∧
        (∀ q : R3, C_inv (Ψ_H q) = q) ∧
        (∀ u : R3, Ψ_H (C_inv u) = u) ∧
        (∀ q ∈ polyCellSet H, Ψ_H q ∈ stdTetSet3 ∧ zhStdTetEmbed n t_H (Ψ_H q) = E_safe q) ∧
        (∀ u ∈ stdTetSet3, C_inv u ∈ polyCellSet H → E_safe (C_inv u) = zhStdTetEmbed n t_H u) ∧
        (∃ α_cap ∈ ℒ, (zhRefPullPlane t_H α_cap).1 ≠ 0 ∧
          ∀ u : R3,
            inner ℝ (zhRefPullPlane t_H α_cap).1 u - (zhRefPullPlane t_H α_cap).2 =
              (C_inv u) 2 - s_cap) ∧
        (∀ p ∈ H,
          (p.1 = 0 → 0 ≤ p.2) ∧
          (p.1 ≠ 0 → ∃ α_p ∈ ℒ, (zhRefPullPlane t_H α_p).1 ≠ 0 ∧
            ∀ u : R3,
              inner ℝ (zhRefPullPlane t_H α_p).1 u - (zhRefPullPlane t_H α_p).2 =
                inner ℝ p.1 (C_inv u) - p.2)) := by
    intro n E_safe cells_E t_of_cell B_of_cell ℒ s_cap q₀ η hs_cap hPart hCell hInv hq₀ hq₀_2 hη
    let Φ_s : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 p.2 s_cap
    have hCont_Φ : Continuous Φ_s := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp <;> [exact continuous_fst; exact continuous_snd; exact continuous_const]
    have hClosed_poly : ∀ H' : PolyCell3, IsClosed (polyCellSet H') := by
      intro H'
      induction H' with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons r rs ih =>
        have hEq : polyCellSet (r :: rs) = {x : R3 | inner ℝ r.1 x ≤ r.2} ∩ polyCellSet rs := by
          ext x; simp [polyCellSet, List.mem_cons, forall_eq_or_imp]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    let U_cell : PolyCell3 → Set (ℝ × ℝ) := fun H' =>
      interior (Φ_s ⁻¹' polyCellSet H') ∪ (Φ_s ⁻¹' polyCellSet H')ᶜ
    have hOD_each : ∀ H' ∈ cells_E, IsOpen (U_cell H') ∧ Dense (U_cell H') := by
      intro H' _
      have hCl : IsClosed (Φ_s ⁻¹' polyCellSet H') := (hClosed_poly H').preimage hCont_Φ
      refine ⟨isOpen_interior.union hCl.isOpen_compl, dense_iff_inter_open.mpr ?_⟩
      rintro V hV ⟨p, hp⟩
      by_cases hSub : V ⊆ Φ_s ⁻¹' polyCellSet H'
      · exact ⟨p, hp, Or.inl (interior_maximal hSub hV hp)⟩
      · obtain ⟨z, hzV, hzC⟩ := Set.not_subset.mp hSub
        exact ⟨z, hzV, Or.inr hzC⟩
    have hOD_all := hOpenDense_list PolyCell3 cells_E U_cell hOD_each
    let r₀ : ℝ := min (η / 3) (1 / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by norm_num)
    have hr₀_le : r₀ ≤ η / 3 := min_le_left _ _
    have hq₀0 := abs_le.mp (hq₀ 0)
    have hq₀1 := abs_le.mp (hq₀ 1)
    let a₀ : ℝ := max (-1 : ℝ) (q₀ 0 - r₀)
    let b₀ : ℝ := min (1 : ℝ) (q₀ 0 + r₀)
    let a₁ : ℝ := max (-1 : ℝ) (q₀ 1 - r₀)
    let b₁ : ℝ := min (1 : ℝ) (q₀ 1 + r₀)
    have ha₀b₀ : a₀ < b₀ := lt_min (max_lt (by norm_num) (by linarith)) (max_lt (by linarith) (by linarith))
    have ha₁b₁ : a₁ < b₁ := lt_min (max_lt (by norm_num) (by linarith)) (max_lt (by linarith) (by linarith))
    let B₀ : Set (ℝ × ℝ) := Set.Ioo a₀ b₀ ×ˢ Set.Ioo a₁ b₁
    have hOpen_B₀ : IsOpen B₀ := isOpen_Ioo.prod isOpen_Ioo
    have hNe_B₀ : B₀.Nonempty := (Set.nonempty_Ioo.mpr ha₀b₀).prod (Set.nonempty_Ioo.mpr ha₁b₁)
    have hB₀_props : ∀ p ∈ B₀, Φ_s p ∈ closedCube3 1 ∧ dist (Φ_s p) q₀ < η := by
      rintro ⟨x, y⟩ ⟨⟨hax, hxb⟩, ⟨hay, hyb⟩⟩
      have hx_lo : -1 ≤ a₀ := le_max_left _ _
      have hx_hi : b₀ ≤ 1 := min_le_left _ _
      have hy_lo : -1 ≤ a₁ := le_max_left _ _
      have hy_hi : b₁ ≤ 1 := min_le_left _ _
      have hx_qlo : q₀ 0 - r₀ ≤ a₀ := le_max_right _ _
      have hx_qhi : b₀ ≤ q₀ 0 + r₀ := min_le_right _ _
      have hy_qlo : q₀ 1 - r₀ ≤ a₁ := le_max_right _ _
      have hy_qhi : b₁ ≤ q₀ 1 + r₀ := min_le_right _ _
      constructor
      · intro i
        fin_cases i
        · simp only [Φ_s, BraidClosure.mkR3, WithLp.ofLp_toLp]; dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp only [Φ_s, BraidClosure.mkR3, WithLp.ofLp_toLp]; dsimp; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp only [Φ_s, BraidClosure.mkR3, WithLp.ofLp_toLp]; dsimp; rcases hs_cap with rfl | rfl <;> norm_num
      · rw [dist_eq_norm]
        have hsq : ‖Φ_s (x, y) - q₀‖ ^ 2 = ∑ i : Fin 3, ‖(Φ_s (x, y) - q₀).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (Φ_s (x, y) - q₀)
        rw [Fin.sum_univ_three] at hsq
        have hc0 : ‖(Φ_s (x, y) - q₀).ofLp 0‖ ^ 2 = (x - q₀ 0) ^ 2 := by
          simp [Φ_s, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
        have hc1 : ‖(Φ_s (x, y) - q₀).ofLp 1‖ ^ 2 = (y - q₀ 1) ^ 2 := by
          simp [Φ_s, BraidClosure.mkR3, Real.norm_eq_abs, sq_abs]
        have hc2 : ‖(Φ_s (x, y) - q₀).ofLp 2‖ ^ 2 = 0 := by
          have h2 : (Φ_s (x, y) - q₀).ofLp 2 = s_cap - q₀ 2 := by simp [Φ_s, BraidClosure.mkR3]
          rw [h2, hq₀_2, sub_self, norm_zero]; norm_num
        have hx_sq : (x - q₀ 0) ^ 2 < (η / 3) ^ 2 := by nlinarith
        have hy_sq : (y - q₀ 1) ^ 2 < (η / 3) ^ 2 := by nlinarith
        have hnorm_nn : 0 ≤ ‖Φ_s (x, y) - q₀‖ := norm_nonneg _
        nlinarith
    obtain ⟨⟨x₁, y₁⟩, hp₁_B₀, hp₁_O⟩ := hOD_all.2.inter_open_nonempty B₀ hOpen_B₀ hNe_B₀
    have hq₁_cube : Φ_s (x₁, y₁) ∈ closedCube3 1 := (hB₀_props (x₁, y₁) hp₁_B₀).1
    rw [hPart.2.2] at hq₁_cube
    rcases hq₁_cube with ⟨H, hH_mem, hq₁_H⟩
    have hp₁_int : (x₁, y₁) ∈ interior (Φ_s ⁻¹' polyCellSet H) := by
      rcases hp₁_O H hH_mem with hint | hcompl
      · exact hint
      · exact False.elim (hcompl hq₁_H)
    obtain ⟨ρ, hρ_pos, hBall_sub⟩ :=
      Metric.isOpen_iff.mp (hOpen_B₀.inter isOpen_interior) (x₁, y₁) ⟨hp₁_B₀, hp₁_int⟩
    have hBox_props : ∀ x ∈ Set.Ioo (x₁ - ρ) (x₁ + ρ), ∀ y ∈ Set.Ioo (y₁ - ρ) (y₁ + ρ),
        BraidClosure.mkR3 x y s_cap ∈ closedCube3 1 ∧
        dist (BraidClosure.mkR3 x y s_cap) q₀ < η ∧
        BraidClosure.mkR3 x y s_cap ∈ polyCellSet H := by
      intro x hx y hy
      have hxy_ball : (x, y) ∈ Metric.ball (x₁, y₁) ρ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
                     (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hxy_mem := hBall_sub hxy_ball
      have hp_pre : (x, y) ∈ Φ_s ⁻¹' polyCellSet H := interior_subset hxy_mem.2
      exact ⟨(hB₀_props (x, y) hxy_mem.1).1, (hB₀_props (x, y) hxy_mem.1).2, hp_pre⟩
    let t_H := t_of_cell H
    let a := t_H.1; let b := t_H.2.1; let c := t_H.2.2.1; let d := t_H.2.2.2
    have htH_eta : t_H = (a, b, c, d) := rfl
    obtain ⟨hCard_tH, hSub_carr, A_H, hEq_AH⟩ := hCell H hH_mem
    obtain ⟨hBH_left, hBH_right, hBH_planes⟩ := hInv H hH_mem
    let B_H := B_of_cell H
    have hCard_abcd : ({a, b, c, d} : Finset (Fin n)).card = 4 := hCard_tH
    have hcd_le : ({c, d} : Finset (Fin n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le c {d}) (by simp)
    have hbcd_le : ({b, c, d} : Finset (Fin n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le b {c, d}) (Nat.succ_le_succ hcd_le)
    have ha_not : a ∉ ({b, c, d} : Finset (Fin n)) := by
      intro hm
      have heq := Finset.insert_eq_of_mem hm
      change ({a, b, c, d} : Finset (Fin n)) = {b, c, d} at heq
      rw [heq] at hCard_abcd; omega
    have hCard_bcd : ({b, c, d} : Finset (Fin n)).card = 3 := by
      have h := Finset.card_insert_of_notMem ha_not
      change ({a, b, c, d} : Finset (Fin n)).card = _ at h
      omega
    have hb_not : b ∉ ({c, d} : Finset (Fin n)) := by
      intro hm
      have heq := Finset.insert_eq_of_mem hm
      change ({b, c, d} : Finset (Fin n)) = {c, d} at heq
      rw [heq] at hCard_bcd; omega
    have hCard_cd : ({c, d} : Finset (Fin n)).card = 2 := by
      have h := Finset.card_insert_of_notMem hb_not
      change ({b, c, d} : Finset (Fin n)).card = _ at h
      omega
    have hcd : c ≠ d := by
      intro h; rw [h] at hCard_cd; simp at hCard_cd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not hb_not
    rcases ha_not with ⟨hab, hac, had⟩
    rcases hb_not with ⟨hbc, hbd⟩
    let e_a : Fin n → ℝ := Pi.single a 1
    let e_b : Fin n → ℝ := Pi.single b 1
    let e_c : Fin n → ℝ := Pi.single c 1
    let e_d : Fin n → ℝ := Pi.single d 1
    let L_tet : R3 →ₗ[ℝ] (Fin n → ℝ) := {
      toFun := fun u => u 0 • (e_b - e_a) + u 1 • (e_c - e_a) + u 2 • (e_d - e_a)
      map_add' := fun u v => by ext j; simp [PiLp.add_apply]; ring
      map_smul' := fun r u => by ext j; simp [PiLp.smul_apply, smul_eq_mul]; ring
    }
    let E_tet : R3 →ᵃ[ℝ] (Fin n → ℝ) := {
      toFun := zhStdTetEmbed n t_H
      linear := L_tet
      map_vadd' := fun p v => by
        ext j
        rw [htH_eta]
        dsimp [zhStdTetEmbed, zhTetBaryComb, L_tet, e_a, e_b, e_c, e_d]
        ring
    }
    have hEtet_eq : ∀ u : R3, E_tet u = zhStdTetEmbed n t_H u := fun _ => rfl
    have hEtet_sum1 : ∀ u : R3, (∑ j : Fin n, E_tet u j) = 1 := by
      intro u
      rw [hEtet_eq u, htH_eta]
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
      ring
    have hEtet_carr : ∀ u ∈ stdTetSet3, E_tet u ∈ zhSimplexCarrier n (zhTetFinset t_H) := by
      intro u ⟨hu0, hu1, hu2, hu_sum⟩
      have h0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      refine ⟨?_, hEtet_sum1 u, ?_⟩
      · intro j
        rw [hEtet_eq u, htH_eta]
        dsimp [zhStdTetEmbed, zhTetBaryComb]
        have hsingle_nn : ∀ v : Fin n, 0 ≤ (Pi.single v (1 : ℝ) : Fin n → ℝ) j := fun v => by
          by_cases hj : j = v
          · subst hj; simp
          · simp [hj]
        exact add_nonneg
          (add_nonneg
            (add_nonneg (smul_nonneg h0 (hsingle_nn a)) (smul_nonneg hu0 (hsingle_nn b)))
            (smul_nonneg hu1 (hsingle_nn c)))
          (smul_nonneg hu2 (hsingle_nn d))
      · intro j hj
        rw [hEtet_eq u, htH_eta]
        rw [htH_eta] at hj
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rcases hj with ⟨hja, hjb, hjc, hjd⟩
        dsimp [zhStdTetEmbed, zhTetBaryComb]
        simp [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb,
          Pi.single_eq_of_ne hjc, Pi.single_eq_of_ne hjd]
    let π_t := fc1sbTetCoordProj t_H
    let Ψ_H : R3 →ᵃ[ℝ] R3 := π_t.toAffineMap.comp A_H
    let C_inv : R3 →ᵃ[ℝ] R3 := B_H.comp E_tet
    have hSimp_round : ∀ w ∈ zhSimplexCarrier n (zhTetFinset t_H),
        π_t w ∈ stdTetSet3 ∧ E_tet (π_t w) = w := by
      intro w ⟨hw_nn, hw_sum1, hw_supp⟩
      have hw_sum4 : w a + w b + w c + w d = 1 := by
        have hsub : (∑ j ∈ zhTetFinset t_H, w j) = ∑ j : Fin n, w j :=
          Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw_supp j hj)
        rw [hw_sum1] at hsub
        change (∑ j ∈ ({a, b, c, d} : Finset (Fin n)), w j) = 1 at hsub
        rw [Finset.sum_insert (by simp [hab, hac, had]),
            Finset.sum_insert (by simp [hbc, hbd]),
            Finset.sum_insert (by simp [hcd]),
            Finset.sum_singleton] at hsub
        linarith
      have hπ0 : (π_t w) 0 = w b := by simp [π_t, fc1sbTetCoordProj, BraidClosure.mkR3, b]
      have hπ1 : (π_t w) 1 = w c := by simp [π_t, fc1sbTetCoordProj, BraidClosure.mkR3, c]
      have hπ2 : (π_t w) 2 = w d := by simp [π_t, fc1sbTetCoordProj, BraidClosure.mkR3, d]
      refine ⟨⟨hπ0 ▸ hw_nn b, hπ1 ▸ hw_nn c, hπ2 ▸ hw_nn d, by linarith [hw_nn a]⟩, ?_⟩
      ext j
      rw [hEtet_eq (π_t w), htH_eta]
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      simp only [hπ0, hπ1, hπ2]
      have hwa : 1 - w b - w c - w d = w a := by linarith
      rw [hwa]
      by_cases hja : j = a
      · subst hja; simp [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac, Pi.single_eq_of_ne had]
      · by_cases hjb : j = b
        · subst hjb; simp [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hbd]
        · by_cases hjc : j = c
          · subst hjc; simp [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb, Pi.single_eq_of_ne hcd]
          · by_cases hjd : j = d
            · subst hjd; simp [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb, Pi.single_eq_of_ne hjc]
            · have hj_not : j ∉ zhTetFinset t_H := by
                rw [htH_eta]; simp [zhTetFinset, hja, hjb, hjc, hjd]
              rw [hw_supp j hj_not]
              simp [Pi.single_eq_of_ne hja, Pi.single_eq_of_ne hjb, Pi.single_eq_of_ne hjc,
                Pi.single_eq_of_ne hjd]
    have hCell_on_H : ∀ q ∈ polyCellSet H,
        Ψ_H q ∈ stdTetSet3 ∧ zhStdTetEmbed n t_H (Ψ_H q) = E_safe q ∧ C_inv (Ψ_H q) = q := by
      intro q hq
      have hAq : A_H q = E_safe q := (hEq_AH hq).symm
      have hw_carr : E_safe q ∈ zhSimplexCarrier n (zhTetFinset t_H) :=
        hSub_carr (Set.mem_image_of_mem E_safe hq)
      have hΨ_eq : Ψ_H q = π_t (E_safe q) := by simp [Ψ_H, hAq]
      obtain ⟨hStd, hRound⟩ := hSimp_round (E_safe q) hw_carr
      refine ⟨hΨ_eq ▸ hStd, ?_, ?_⟩
      · rw [hΨ_eq, ← hEtet_eq, hRound]
      · change B_H (E_tet (Ψ_H q)) = q
        rw [hΨ_eq, hRound]
        exact hBH_left q hq
    obtain ⟨q_int, hq_int⟩ := hPart.1 H hH_mem
    obtain ⟨r_int, hr_int_pos, hBall_int⟩ := Metric.isOpen_iff.mp isOpen_interior q_int hq_int
    have hq_int_H : q_int ∈ polyCellSet H := interior_subset hq_int
    let F_id : R3 →ᵃ[ℝ] R3 := C_inv.comp Ψ_H
    have hFid_qint : F_id q_int = q_int := (hCell_on_H q_int hq_int_H).2.2
    have hFid_lin : ∀ v : R3, F_id.linear v = v := by
      intro v
      let s : ℝ := r_int / (2 * (‖v‖ + 1))
      have hden_pos : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
      have hs_pos : 0 < s := div_pos hr_int_pos hden_pos
      have hsv_mem : s • v + q_int ∈ polyCellSet H := by
        apply interior_subset (hBall_int _)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
          Real.norm_of_nonneg (le_of_lt hs_pos)]
        dsimp only [s]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith [norm_nonneg v]
      have h1 : F_id (s • v + q_int) = s • v + q_int := (hCell_on_H _ hsv_mem).2.2
      have h2 : F_id (s • v + q_int) = s • F_id.linear v + q_int := by
        have hm := F_id.map_vadd q_int (s • v)
        rw [vadd_eq_add, vadd_eq_add, F_id.linear.map_smul, hFid_qint] at hm
        exact hm
      rw [h2] at h1
      exact smul_right_injective R3 (ne_of_gt hs_pos) (add_right_cancel h1)
    have hLeft_all : ∀ q : R3, C_inv (Ψ_H q) = q := by
      intro q
      change F_id q = q
      have hq_eq : q = (q - q_int) +ᵥ q_int := by rw [vadd_eq_add, sub_add_cancel]
      rw [hq_eq, F_id.map_vadd, hFid_lin, hFid_qint, vadd_eq_add, sub_add_cancel]
    have hInj_Ψlin : Function.Injective Ψ_H.linear :=
      Function.LeftInverse.injective (fun v => show C_inv.linear (Ψ_H.linear v) = v from hFid_lin v)
    let e_Ψ : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo Ψ_H.linear hInj_Ψlin
    have hRight_all : ∀ u : R3, Ψ_H (C_inv u) = u := by
      intro u
      let q_u : R3 := e_Ψ.symm (u - Ψ_H 0)
      have hΨ_qu : Ψ_H q_u = u := by
        have hm := Ψ_H.map_vadd 0 q_u
        rw [vadd_eq_add, vadd_eq_add, add_zero] at hm
        have he : Ψ_H.linear q_u = u - Ψ_H 0 := by
          change e_Ψ (e_Ψ.symm (u - Ψ_H 0)) = u - Ψ_H 0
          exact e_Ψ.apply_symm_apply _
        rw [hm, he, sub_add_cancel]
      rw [← hΨ_qu, hLeft_all, hΨ_qu]
    have hInv_on_std : ∀ u ∈ stdTetSet3, C_inv u ∈ polyCellSet H →
        E_safe (C_inv u) = zhStdTetEmbed n t_H u := by
      intro u hu hCu
      rw [← hEtet_eq u]
      exact hBH_right (E_tet u) (hEtet_carr u hu) hCu
    have hEval_single : ∀ (α : Fin n → ℝ) (v : Fin n),
        (∑ j : Fin n, α j * (Pi.single v (1 : ℝ) : Fin n → ℝ) j) = α v := by
      intro α v
      have hEq : (fun j : Fin n => α j * (Pi.single v (1 : ℝ) : Fin n → ℝ) j) = Pi.single v (α v) := by
        ext j
        by_cases hj : j = v
        · subst hj; simp
        · simp [hj]
      rw [hEq, Fintype.sum_pi_single']
    have hPull_eval : ∀ (α : Fin n → ℝ) (u : R3),
        inner ℝ (zhRefPullPlane t_H α).1 u - (zhRefPullPlane t_H α).2 =
          zhRefEvalLin α (E_tet u) := by
      intro α u
      rw [hEtet_eq u, htH_eta]
      dsimp [zhRefEvalLin, zhStdTetEmbed, zhTetBaryComb]
      have hdist : ∀ j : Fin n,
          α j * ((1 - u 0 - u 1 - u 2) * (Pi.single a (1 : ℝ) : Fin n → ℝ) j +
                 u 0 * (Pi.single b (1 : ℝ) : Fin n → ℝ) j +
                 u 1 * (Pi.single c (1 : ℝ) : Fin n → ℝ) j +
                 u 2 * (Pi.single d (1 : ℝ) : Fin n → ℝ) j) =
          (1 - u 0 - u 1 - u 2) * (α j * (Pi.single a (1 : ℝ) : Fin n → ℝ) j) +
          u 0 * (α j * (Pi.single b (1 : ℝ) : Fin n → ℝ) j) +
          u 1 * (α j * (Pi.single c (1 : ℝ) : Fin n → ℝ) j) +
          u 2 * (α j * (Pi.single d (1 : ℝ) : Fin n → ℝ) j) := fun _ => by ring
      simp_rw [hdist, Finset.sum_add_distrib, ← Finset.mul_sum, hEval_single]
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [zhRefPullPlane, BraidClosure.mkR3, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
      dsimp
      ring
    let slicePlanes : List (R3 × ℝ) :=
      [(BraidClosure.mkR3 1 0 0, -1), (BraidClosure.mkR3 1 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
       (BraidClosure.mkR3 0 1 0, -1), (BraidClosure.mkR3 0 1 0, 0), (BraidClosure.mkR3 0 1 0, 1),
       (BraidClosure.mkR3 0 0 1, -1), (BraidClosure.mkR3 0 0 1, -(3 / 4)),
       (BraidClosure.mkR3 0 0 1, -(1 / 2)), (BraidClosure.mkR3 0 0 1, 0),
       (BraidClosure.mkR3 0 0 1, 1 / 2), (BraidClosure.mkR3 0 0 1, 3 / 4),
       (BraidClosure.mkR3 0 0 1, 1)]
    have hPlane_transfer : ∀ p ∈ H ++ slicePlanes, p.1 ≠ 0 →
        ∃ α_p ∈ ℒ, (zhRefPullPlane t_H α_p).1 ≠ 0 ∧
          ∀ u : R3,
            inner ℝ (zhRefPullPlane t_H α_p).1 u - (zhRefPullPlane t_H α_p).2 =
              inner ℝ p.1 (C_inv u) - p.2 := by
      intro p hp_mem hp_ne
      obtain ⟨α_p, hα_mem, hα_eval⟩ := hBH_planes p hp_mem
      have hId : ∀ u : R3,
          inner ℝ (zhRefPullPlane t_H α_p).1 u - (zhRefPullPlane t_H α_p).2 =
            inner ℝ p.1 (C_inv u) - p.2 := by
        intro u
        rw [hPull_eval α_p u, hα_eval (E_tet u) (hEtet_sum1 u)]
        rfl
      refine ⟨α_p, hα_mem, ?_, hId⟩
      intro hZero
      have h1 := hId (Ψ_H p.1)
      have h0 := hId (Ψ_H 0)
      rw [hZero, inner_zero_left, hLeft_all] at h1 h0
      rw [inner_zero_right] at h0
      have hSelf : inner ℝ p.1 p.1 = 0 := by linarith
      exact hp_ne (inner_self_eq_zero.mp hSelf)
    let p_cap : R3 × ℝ := (BraidClosure.mkR3 0 0 1, s_cap)
    have hp_cap_mem : p_cap ∈ H ++ slicePlanes := by
      apply List.mem_append_right
      rcases hs_cap with rfl | rfl <;> simp [p_cap, slicePlanes]
    have hp_cap_ne : p_cap.1 ≠ 0 := by
      intro h0
      have h2 : p_cap.1 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h0
      simp [p_cap, BraidClosure.mkR3] at h2
    obtain ⟨α_cap, hα_cap_L, hα_cap_ne, hα_cap_eval⟩ := hPlane_transfer p_cap hp_cap_mem hp_cap_ne
    refine ⟨H, x₁, y₁, ρ, Ψ_H, C_inv, hH_mem, hρ_pos, hBox_props, hLeft_all, hRight_all,
      fun q hq => ⟨(hCell_on_H q hq).1, (hCell_on_H q hq).2.1⟩,
      hInv_on_std,
      ⟨α_cap, hα_cap_L, hα_cap_ne, fun u => ?_⟩,
      fun p hp => ⟨?_, fun hp_ne => hPlane_transfer p (List.mem_append_left _ hp) hp_ne⟩⟩
    · rw [hα_cap_eval u]
      congr 1
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [p_cap, BraidClosure.mkR3, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
      dsimp; ring
    · intro hp0
      have hle : inner ℝ p.1 q_int ≤ p.2 := hq_int_H p hp
      rw [hp0, inner_zero_left] at hle
      exact hle
  have hStep_s5 : ∀ (planes : List (R3 × ℝ)) (N_grid : ℕ)
      (chambers : Finset (ArrSign planes.length))
      (Ψ_H C_inv : R3 →ᵃ[ℝ] R3)
      (s_cap x₁ y₁ ρ : ℝ) (H : PolyCell3),
      ArrPosetDiamondAndCarrierSpec planes 2 N_grid →
      chambers.Nonempty →
      (∀ τ ∈ chambers, τ ∈ arrRealizable planes 2 ∧ arrRank planes τ = 3) →
      (⋃ τ ∈ chambers, arrClosedFace planes 2 τ) = stdTetSet3 →
      0 < ρ →
      (∀ q : R3, C_inv (Ψ_H q) = q) →
      (∀ u : R3, Ψ_H (C_inv u) = u) →
      (∀ x ∈ Set.Ioo (x₁ - ρ) (x₁ + ρ), ∀ y ∈ Set.Ioo (y₁ - ρ) (y₁ + ρ),
        Ψ_H (BraidClosure.mkR3 x y s_cap) ∈ stdTetSet3 ∧
        BraidClosure.mkR3 x y s_cap ∈ polyCellSet H) →
      (∃ π_cap ∈ planes, ∀ u : R3, inner ℝ π_cap.1 u - π_cap.2 = (C_inv u) 2 - s_cap) →
      (∀ p ∈ H,
        (p.1 = 0 → 0 ≤ p.2) ∧
        (p.1 ≠ 0 → ∃ π_p ∈ planes, ∀ u : R3, inner ℝ π_p.1 u - π_p.2 = inner ℝ p.1 (C_inv u) - p.2)) →
      let K_loc := arrBuildCombMan3 planes 2 chambers
      ∃ (x₂ y₂ : ℝ)
        (s_loc : Fin K_loc.n × Fin K_loc.n × Fin K_loc.n × Fin K_loc.n)
        (f_loc : Finset (Fin K_loc.n))
        (w_loc : Fin K_loc.n → ℝ),
        x₂ ∈ Set.Ioo (x₁ - ρ) (x₁ + ρ) ∧
        y₂ ∈ Set.Ioo (y₁ - ρ) (y₁ + ρ) ∧
        s_loc ∈ K_loc.tets ∧
        f_loc.card = 3 ∧
        f_loc ⊆ tetFinset s_loc ∧
        w_loc ∈ simplexCarrier K_loc.n f_loc ∧
        K_loc.geomMap w_loc = Ψ_H (BraidClosure.mkR3 x₂ y₂ s_cap) ∧
        (∀ u ∈ K_loc.geomMap '' simplexCarrier K_loc.n f_loc,
          u ∈ stdTetSet3 ∧ C_inv u ∈ polyCellSet H ∧ (C_inv u) 2 = s_cap) := by
    classical
    intro planes N_grid chambers Ψ_H C_inv s_cap x₁ y₁ ρ H
      hArrSpec hChambers_ne hChambers hCover hρ hLeft _hRight hBox hCap_plane hH_planes K_loc
    let L_s : (ℝ × ℝ) →ₗ[ℝ] R3 := {
      toFun := fun p => BraidClosure.mkR3 p.1 p.2 0
      map_add' := fun p q => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.add_apply]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [BraidClosure.mkR3, PiLp.smul_apply, smul_eq_mul]
    }
    let Φ_aff : (ℝ × ℝ) →ᵃ[ℝ] R3 :=
      L_s.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (BraidClosure.mkR3 0 0 s_cap)
    have hΦ_eq : ∀ p : ℝ × ℝ, Φ_aff p = BraidClosure.mkR3 p.1 p.2 s_cap := by
      intro p; ext i; fin_cases i <;> simp [Φ_aff, L_s, BraidClosure.mkR3, PiLp.add_apply]
    let G : (ℝ × ℝ) →ᵃ[ℝ] R3 := Ψ_H.comp Φ_aff
    have hG_diff : ∀ p q : ℝ × ℝ, G p - G q = G.linear (p - q) := by
      intro p q
      have hm := G.map_vadd q (p - q)
      rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at hm
      exact sub_eq_of_eq_add hm
    have hInj_Ψ : Function.Injective Ψ_H := Function.LeftInverse.injective hLeft
    have hInj_G : Function.Injective G.linear := by
      intro d₁ d₂ hEq
      have hGd : G d₁ - G 0 = G d₂ - G 0 := by rw [hG_diff d₁ 0, hG_diff d₂ 0, sub_zero, sub_zero, hEq]
      have hEqG : G d₁ = G d₂ := sub_left_inj.mp hGd
      have hΦ : Φ_aff d₁ = Φ_aff d₂ := hInj_Ψ hEqG
      rw [hΦ_eq d₁, hΦ_eq d₂] at hΦ
      have h0 := congrArg (fun v : R3 => v 0) hΦ
      have h1 := congrArg (fun v : R3 => v 1) hΦ
      simp [BraidClosure.mkR3] at h0 h1
      exact Prod.ext h0 h1
    let f_eval : (R3 × ℝ) → (ℝ × ℝ) → ℝ := fun π p => inner ℝ π.1 (G p) - π.2
    let W_plane : (R3 × ℝ) → Set (ℝ × ℝ) := fun π =>
      if ∀ p : ℝ × ℝ, f_eval π p = 0 then Set.univ else {p : ℝ × ℝ | f_eval π p ≠ 0}
    have hOD_lines : ∀ π ∈ planes, IsOpen (W_plane π) ∧ Dense (W_plane π) := by
      intro π _
      dsimp only [W_plane]
      split_ifs with hAll
      · exact ⟨isOpen_univ, dense_univ⟩
      · have ⟨p_star, hp_star⟩ : ∃ p : ℝ × ℝ, f_eval π p ≠ 0 := by
          by_contra h
          exact hAll fun p => not_ne_iff.mp (forall_not_of_not_exists h p)
        have hCont_f : Continuous (f_eval π) :=
          (continuous_const.inner G.continuous_of_finiteDimensional).sub continuous_const
        refine ⟨isOpen_ne_fun hCont_f continuous_const, dense_iff_inter_open.mpr ?_⟩
        rintro V hV ⟨p₀, hp₀⟩
        by_cases hf0 : f_eval π p₀ = 0
        · obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp hV p₀ hp₀
          let t : ℝ := r / (2 * (‖p_star - p₀‖ + 1))
          have hden : 0 < 2 * (‖p_star - p₀‖ + 1) := by linarith [norm_nonneg (p_star - p₀)]
          have ht_pos : 0 < t := div_pos hr_pos hden
          let p' : ℝ × ℝ := t • (p_star - p₀) + p₀
          have hp'_V : p' ∈ V := by
            apply hBall
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
            dsimp only [t]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            nlinarith [norm_nonneg (p_star - p₀)]
          have hGp' : G p' = t • (G p_star - G p₀) + G p₀ := by
            have hm := G.map_vadd p₀ (t • (p_star - p₀))
            rw [vadd_eq_add, vadd_eq_add, G.linear.map_smul, ← hG_diff p_star p₀] at hm
            exact hm
          have hfp' : f_eval π p' = t * f_eval π p_star + (1 - t) * f_eval π p₀ := by
            dsimp only [f_eval]
            rw [hGp', inner_add_right, inner_smul_right, inner_sub_right]
            ring
          rw [hf0, mul_zero, add_zero] at hfp'
          exact ⟨p', hp'_V, show f_eval π p' ≠ 0 by
            rw [hfp']; exact mul_ne_zero (ne_of_gt ht_pos) hp_star⟩
        · exact ⟨p₀, hp₀, hf0⟩
    have hOD_all := hOpenDense_list (R3 × ℝ) planes W_plane hOD_lines
    let B₁ : Set (ℝ × ℝ) := Set.Ioo (x₁ - ρ) (x₁ + ρ) ×ˢ Set.Ioo (y₁ - ρ) (y₁ + ρ)
    have hOpen_B₁ : IsOpen B₁ := isOpen_Ioo.prod isOpen_Ioo
    have hNe_B₁ : B₁.Nonempty := ⟨(x₁, y₁), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hp₂_O⟩ := hOD_all.2.inter_open_nonempty B₁ hOpen_B₁ hNe_B₁
    let q₂ : R3 := BraidClosure.mkR3 x₂ y₂ s_cap
    let u₂ : R3 := Ψ_H q₂
    have hG_xy2 : G (x₂, y₂) = u₂ := by simp [G, hΦ_eq, u₂, q₂]
    obtain ⟨hu₂_std, hq₂_H⟩ := hBox x₂ hx₂ y₂ hy₂
    have hStd_sub_cube2 : stdTetSet3 ⊆ closedCube3 2 := by
      intro u ⟨hu0, hu1, hu2, hus⟩ i
      fin_cases i <;> dsimp <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hu₂_cube2 : u₂ ∈ closedCube3 2 := hStd_sub_cube2 hu₂_std
    let τ₂ : ArrSign planes.length := arrPtSign planes u₂
    have hMem_dir : ∀ d : ℝ × ℝ, G.linear d ∈ arrDirSubmod planes τ₂ := by
      intro d i hτ₂i
      let π := planes[i.val]'i.isLt
      have hπ_mem : π ∈ planes := List.getElem_mem i.isLt
      have hf_zero_at2 : f_eval π (x₂, y₂) = 0 := by
        dsimp only [τ₂, arrPtSign] at hτ₂i
        split_ifs at hτ₂i with hlt heq
        · exact absurd hτ₂i (by decide)
        · dsimp only [f_eval, π]; rw [hG_xy2, heq, sub_self]
        · exact absurd hτ₂i (by decide)
      have hW := hp₂_O π hπ_mem
      dsimp only [W_plane] at hW
      have hAll : ∀ p : ℝ × ℝ, f_eval π p = 0 := by
        split_ifs at hW with h
        · exact h
        · exact False.elim (hW hf_zero_at2)
      have hd0 : f_eval π d - f_eval π 0 = 0 := by rw [hAll d, hAll 0, sub_self]
      have hlin : G.linear d = G d - G 0 := by
        have h := hG_diff d 0; rw [sub_zero] at h; exact h.symm
      change inner ℝ π.1 (G.linear d) = 0
      rw [hlin, inner_sub_right]
      dsimp only [f_eval] at hd0
      linarith
    let g_cod := G.linear.codRestrict (arrDirSubmod planes τ₂) hMem_dir
    have hInj_cod : Function.Injective g_cod := fun d₁ d₂ h => hInj_G (congrArg Subtype.val h)
    have hRk_lo : 2 ≤ arrRank planes τ₂ := by
      have hle := LinearMap.finrank_le_finrank_of_injective hInj_cod
      rw [Module.finrank_prod, Module.finrank_self] at hle
      exact hle
    obtain ⟨π_cap, hπ_cap_mem, hπ_cap_eval⟩ := hCap_plane
    obtain ⟨k_cap, hk_cap, hπ_cap_get⟩ := List.mem_iff_getElem.mp hπ_cap_mem
    let i_cap : Fin planes.length := ⟨k_cap, hk_cap⟩
    have hτ₂_icap : τ₂ i_cap = 1 := by
      have hCu₂ : C_inv u₂ = q₂ := hLeft q₂
      have hq₂2 : q₂ 2 = s_cap := by simp [q₂, BraidClosure.mkR3]
      have hev := hπ_cap_eval u₂
      rw [hCu₂, hq₂2, sub_self] at hev
      have heq : inner ℝ (planes[i_cap.val]'i_cap.isLt).1 u₂ = (planes[i_cap.val]'i_cap.isLt).2 := by
        change inner ℝ (planes[k_cap]'hk_cap).1 u₂ = (planes[k_cap]'hk_cap).2
        rw [hπ_cap_get]; linarith
      dsimp only [τ₂, arrPtSign]
      split_ifs with hlt
      · linarith
      · rfl
    let v_perp : R3 := Ψ_H (BraidClosure.mkR3 0 0 1) - Ψ_H 0
    have hv_not_dir : v_perp ∉ arrDirSubmod planes τ₂ := by
      intro hv_in
      have h0 : inner ℝ (planes[i_cap.val]'i_cap.isLt).1 v_perp = 0 := hv_in i_cap hτ₂_icap
      change inner ℝ (planes[k_cap]'hk_cap).1 v_perp = 0 at h0
      rw [hπ_cap_get] at h0
      have he1 := hπ_cap_eval (Ψ_H (BraidClosure.mkR3 0 0 1))
      have he0 := hπ_cap_eval (Ψ_H 0)
      rw [hLeft] at he1
      rw [hLeft] at he0
      have hc1 : (BraidClosure.mkR3 0 0 1) 2 = 1 := by simp [BraidClosure.mkR3]
      have hc0 : (0 : R3) 2 = 0 := by simp
      rw [hc1] at he1; rw [hc0] at he0
      have h1 : inner ℝ π_cap.1 v_perp = 1 := by
        dsimp only [v_perp]; rw [inner_sub_right]; linarith
      linarith
    have hNe_top : arrDirSubmod planes τ₂ ≠ ⊤ := fun hTop => hv_not_dir (hTop ▸ Submodule.mem_top)
    have hRk_lt : arrRank planes τ₂ < 3 := by
      have hlt := Submodule.finrank_lt hNe_top
      rw [finrank_euclideanSpace_fin] at hlt
      exact hlt
    have hRank2 : arrRank planes τ₂ = 2 := by omega
    have hu₂_union : u₂ ∈ ⋃ τ ∈ chambers, arrClosedFace planes 2 τ := hCover.symm ▸ hu₂_std
    rcases Set.mem_iUnion₂.mp hu₂_union with ⟨τ₃, hτ₃_ch, hu₂_cf3⟩
    rcases hArrSpec with ⟨hLe_refl, hLe_trans, _, hPt_real, hClosed_iff, hSub_iff, hFace_props,
      _, _, hBary_props, _, _, _, _, _, _, _, _, _, _, hCombMan⟩
    obtain ⟨hτ₂_real, _⟩ := hPt_real u₂ hu₂_cube2
    obtain ⟨hτ₃_real, hτ₃_rk⟩ := hChambers τ₃ hτ₃_ch
    have hLe_23 : arrSignLe τ₂ τ₃ := (hClosed_iff τ₃ hτ₃_real u₂ hu₂_cube2).mp hu₂_cf3
    have hu₂_cf2 : u₂ ∈ arrClosedFace planes 2 τ₂ :=
      (hClosed_iff τ₂ hτ₂_real u₂ hu₂_cube2).mpr (hLe_refl τ₂)
    rcases hCombMan chambers hChambers_ne hChambers with
      ⟨hAct_iff, _, hImg_univ, hPos_eq, _, _, _, _, _, _, _, _, hTets_iff, hRank2_face⟩
    have hτ₂_act : τ₂ ∈ arrActiveVerts planes 2 chambers :=
      (hAct_iff τ₂).mpr ⟨hτ₂_real, τ₃, hτ₃_ch, hLe_23⟩
    have hτ₃_act : τ₃ ∈ arrActiveVerts planes 2 chambers :=
      (hAct_iff τ₃).mpr ⟨hτ₃_real, τ₃, hτ₃_ch, hLe_refl τ₃⟩
    obtain ⟨v₃, _, hv₃_eq⟩ := Finset.mem_image.mp (hImg_univ ▸ hτ₃_act)
    have hu₂_r2 := hu₂_cf2
    rw [hRank2_face τ₂ hτ₂_act hRank2] at hu₂_r2
    rcases hu₂_r2 with ⟨f_loc, hf_card, ⟨τ₀, hτ₀_act, τ₁, hτ₁_act, hrk0, hrk1, hLe01, hLe12, hf_img⟩,
      w_loc, hw_loc, hw_geom⟩
    have hv₃_not_in : v₃ ∉ f_loc := by
      intro hv₃_in
      have hmem : arrVertOf planes 2 chambers v₃ ∈ f_loc.image (arrVertOf planes 2 chambers) :=
        Finset.mem_image_of_mem _ hv₃_in
      rw [hv₃_eq, hf_img] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> omega
    let s_fin : Finset (Fin K_loc.n) := insert v₃ f_loc
    have hs_card : s_fin.card = 4 := by rw [Finset.card_insert_of_notMem hv₃_not_in, hf_card]
    have hF_flag : (τ₀, τ₁, τ₂, τ₃) ∈ arrFlags planes 2 chambers := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨((hAct_iff τ₀).mp hτ₀_act).1, ((hAct_iff τ₁).mp hτ₁_act).1, hτ₂_real, hτ₃_ch,
        hrk0, hrk1, hRank2, hτ₃_rk, hLe01, hLe12, hLe_23⟩
    have hs_img : s_fin.image (arrVertOf planes 2 chambers) = {τ₀, τ₁, τ₂, τ₃} := by
      dsimp only [s_fin]
      rw [Finset.image_insert, hv₃_eq, hf_img]
      ext σ; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hs_in_map : s_fin ∈ K_loc.tets.map tetFinset :=
      (hTets_iff s_fin).mpr ⟨hs_card, (τ₀, τ₁, τ₂, τ₃), hF_flag, hs_img⟩
    obtain ⟨s_loc, hs_loc_mem, hs_loc_eq⟩ := List.mem_map.mp hs_in_map
    have hf_sub_s : f_loc ⊆ tetFinset s_loc := hs_loc_eq ▸ Finset.subset_insert v₃ f_loc
    refine ⟨x₂, y₂, s_loc, f_loc, w_loc, hx₂, hy₂, hs_loc_mem, hf_card, hf_sub_s,
      hw_loc, hw_geom, ?_⟩
    rintro u ⟨w, hw, rfl⟩
    have hw_sum_f : (∑ i ∈ f_loc, w i) = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ f_loc) (fun i _ hi => hw.2.2 i hi), hw.2.1]
    have hw_geom_f : K_loc.geomMap w = ∑ i ∈ f_loc, w i • K_loc.pos i := by
      unfold CombMan3.geomMap
      exact (Finset.sum_subset (Finset.subset_univ f_loc)
        (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])).symm
    have hPos_cf2 : ∀ i ∈ f_loc, K_loc.pos i ∈ arrClosedFace planes 2 τ₂ := by
      intro i hi
      let σ := arrVertOf planes 2 chambers i
      have hσ_act : σ ∈ arrActiveVerts planes 2 chambers := (hPos_eq i).1
      have hσ_real : σ ∈ arrRealizable planes 2 := ((hAct_iff σ).mp hσ_act).1
      have hpos_rel : K_loc.pos i ∈ arrRelInt planes 2 σ := by
        rw [(hPos_eq i).2]; exact (hBary_props σ hσ_real).2.2.1
      have hσ_in : σ ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)) :=
        hf_img ▸ Finset.mem_image_of_mem _ hi
      have hLe_σ2 : arrSignLe σ τ₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_in
        rcases hσ_in with hσ | hσ | hσ <;> rw [hσ]
        · exact hLe_trans _ _ _ hLe01 hLe12
        · exact hLe12
        · exact hLe_refl _
      rw [hClosed_iff τ₂ hτ₂_real (K_loc.pos i) hpos_rel.1, hpos_rel.2]
      exact hLe_σ2
    have hu_cf2 : K_loc.geomMap w ∈ arrClosedFace planes 2 τ₂ := by
      rw [hw_geom_f]
      exact (hFace_props τ₂ hτ₂_real).2.2.1.sum_mem
        (fun i _ => hw.1 i) hw_sum_f hPos_cf2
    have hu_cf3 : K_loc.geomMap w ∈ arrClosedFace planes 2 τ₃ :=
      (hSub_iff τ₂ hτ₂_real τ₃ hτ₃_real).mpr hLe_23 hu_cf2
    have hu_std : K_loc.geomMap w ∈ stdTetSet3 :=
      hCover ▸ Set.mem_iUnion₂.mpr ⟨τ₃, hτ₃_ch, hu_cf3⟩
    have hCu_2 : (C_inv (K_loc.geomMap w)) 2 = s_cap := by
      have hpair := hu_cf2.2 i_cap
      have hle1 : inner ℝ (planes[k_cap]'hk_cap).1 (K_loc.geomMap w) ≤ (planes[k_cap]'hk_cap).2 :=
        hpair.1 (by rw [hτ₂_icap]; decide)
      have hle2 : (planes[k_cap]'hk_cap).2 ≤ inner ℝ (planes[k_cap]'hk_cap).1 (K_loc.geomMap w) :=
        hpair.2 (by rw [hτ₂_icap]; decide)
      rw [hπ_cap_get] at hle1 hle2
      linarith [hπ_cap_eval (K_loc.geomMap w)]
    have hCu_H : C_inv (K_loc.geomMap w) ∈ polyCellSet H := by
      intro p hp
      by_cases hp0 : p.1 = 0
      · rw [hp0, inner_zero_left]
        exact (hH_planes p hp).1 hp0
      · obtain ⟨π_p, hπ_p_mem, hπ_p_eval⟩ := (hH_planes p hp).2 hp0
        obtain ⟨kp, hkp, hπ_p_get⟩ := List.mem_iff_getElem.mp hπ_p_mem
        let i_p : Fin planes.length := ⟨kp, hkp⟩
        have hu₂_le : inner ℝ π_p.1 u₂ ≤ π_p.2 := by
          have hev := hπ_p_eval u₂
          rw [hLeft q₂] at hev
          linarith [hq₂_H p hp]
        have hτ₂_ip_ne2 : τ₂ i_p ≠ 2 := by
          intro h2
          dsimp only [τ₂, arrPtSign] at h2
          split_ifs at h2 with hlt heq
          · exact absurd h2 (by decide)
          · exact absurd h2 (by decide)
          · change ¬ inner ℝ (planes[kp]'hkp).1 u₂ < (planes[kp]'hkp).2 at hlt
            change ¬ inner ℝ (planes[kp]'hkp).1 u₂ = (planes[kp]'hkp).2 at heq
            rw [hπ_p_get] at hlt heq
            exact heq (le_antisymm hu₂_le (not_lt.mp hlt))
        have hle_u : inner ℝ (planes[kp]'hkp).1 (K_loc.geomMap w) ≤ (planes[kp]'hkp).2 :=
          (hu_cf2.2 i_p).1 hτ₂_ip_ne2
        rw [hπ_p_get] at hle_u
        linarith [hπ_p_eval (K_loc.geomMap w)]
    exact ⟨hu_std, hCu_H, hCu_2⟩
  have hStep_s6 : ∀ (K₁ : ZHCombMan3) (X₀₁ : Finset (Fin K₁.n))
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3) (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      ContinuousOn E_safe (closedCube3 1) →
      Set.InjOn E_safe (closedCube3 1) →
      (let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
       let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
       let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
       let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
       let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
       ∀ f' : Finset (Fin K'.n),
         f' ∈ fc1SurfTris K' X₀' ↔
           (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
            (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
             ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
             ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos))) →
      (∀ (s_cap : ℝ), (s_cap = -(1 / 2 : ℝ) ∨ s_cap = (1 / 2 : ℝ)) →
        ∀ q₀ ∈ closedCube3 1, q₀ 2 = s_cap → ∀ η : ℝ, 0 < η →
        ∃ (K_loc : CombMan3)
          (t_H : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
          (emb : Fin K_loc.n → Fin K'.n)
          (s_loc : Fin K_loc.n × Fin K_loc.n × Fin K_loc.n × Fin K_loc.n)
          (f_loc : Finset (Fin K_loc.n))
          (w_loc : Fin K_loc.n → ℝ)
          (q₂ : R3),
          q₂ ∈ closedCube3 1 ∧ q₂ 2 = s_cap ∧ dist q₂ q₀ < η ∧
          Function.Injective emb ∧
          zhRefMapTet4 emb s_loc ∈ K'.tets ∧
          (∀ v : Fin K_loc.n, ι_ref (Pi.single (emb v) 1) = zhStdTetEmbed K₁.n t_H (K_loc.pos v)) ∧
          f_loc.card = 3 ∧
          f_loc ⊆ tetFinset s_loc ∧
          w_loc ∈ simplexCarrier K_loc.n f_loc ∧
          zhStdTetEmbed K₁.n t_H (K_loc.geomMap w_loc) = E_safe q₂ ∧
          (∀ u ∈ K_loc.geomMap '' simplexCarrier K_loc.n f_loc,
            zhStdTetEmbed K₁.n t_H u ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = s_cap})) →
      let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
      let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
      let tris_D_neg := fc1sppermTrisDNeg K₁ X₀₁ E_safe K' ι_ref
      let tris_D_pos := fc1sppermTrisDPos K₁ X₀₁ E_safe K' ι_ref
      surf2Carrier K'.n tris_D_neg ⊆ K'.carrier ∧
      surf2Carrier K'.n tris_D_pos ⊆ K'.carrier ∧
      (∀ f ∈ tris_D_neg, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') ∧
      Disjoint (surf2Verts K'.n tris_D_neg) (surf2Verts K'.n tris_D_pos) ∧
      ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg ∧
      ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos := by
    classical
    intro K₁ X₀₁ E_safe K' ι_ref hCont_Esafe hInj_Esafe hTris_X0p_iff hSupply
    dsimp only
    let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
    have hComp_simp : ∀ f : Finset (Fin K'.n), IsCompact (simplexCarrier K'.n f) := by
      intro f
      have hCl : IsClosed (simplexCarrier K'.n f) := by
        have hEq : simplexCarrier K'.n f =
            ((⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
             {w : Fin K'.n → ℝ | (∑ i : Fin K'.n, w i) = 1}) ∩
            (⋂ i : Fin K'.n, ⋂ (_ : i ∉ f), {w : Fin K'.n → ℝ | w i = 0}) := by
          ext w; simp [simplexCarrier, and_assoc]
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter ?_
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin K'.n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hCl ?_
      intro w hw i _
      exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
    have hComp_surf : ∀ L : List (Finset (Fin K'.n)), IsCompact (surf2Carrier K'.n L) := by
      intro L
      induction L with
      | nil =>
        have hEq : surf2Carrier K'.n [] = ∅ := by ext w; simp [surf2Carrier]
        rw [hEq]; exact isCompact_empty
      | cons f fs ih =>
        have hEq : surf2Carrier K'.n (f :: fs) = simplexCarrier K'.n f ∪ surf2Carrier K'.n fs := by
          ext w; simp [surf2Carrier, List.mem_cons, exists_eq_or_imp]
        rw [hEq]; exact (hComp_simp f).union ih
    have hEmbed_bary : ∀ (t_H : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
        (K_loc : CombMan3) (w : Fin K_loc.n → ℝ),
        (∑ i : Fin K_loc.n, w i) = 1 →
        zhStdTetEmbed K₁.n t_H (K_loc.geomMap w) =
          ∑ i : Fin K_loc.n, w i • zhStdTetEmbed K₁.n t_H (K_loc.pos i) := by
      intro t_H K_loc w hw1
      let e_a : Fin K₁.n → ℝ := Pi.single t_H.1 1
      let e_b : Fin K₁.n → ℝ := Pi.single t_H.2.1 1
      let e_c : Fin K₁.n → ℝ := Pi.single t_H.2.2.1 1
      let e_d : Fin K₁.n → ℝ := Pi.single t_H.2.2.2 1
      let L_tet : R3 →ₗ[ℝ] (Fin K₁.n → ℝ) := {
        toFun := fun u => u 0 • (e_b - e_a) + u 1 • (e_c - e_a) + u 2 • (e_d - e_a)
        map_add' := fun u v => by ext j; simp [PiLp.add_apply]; ring
        map_smul' := fun r u => by ext j; simp [PiLp.smul_apply, smul_eq_mul]; ring
      }
      have hEq_aff : ∀ u : R3, zhStdTetEmbed K₁.n t_H u = L_tet u + e_a := by
        intro u; ext j
        dsimp [L_tet, zhStdTetEmbed, zhTetBaryComb, e_a, e_b, e_c, e_d]
        ring
      calc zhStdTetEmbed K₁.n t_H (K_loc.geomMap w)
          = L_tet (∑ i : Fin K_loc.n, w i • K_loc.pos i) + (1 : ℝ) • e_a := by
              rw [hEq_aff, one_smul]; rfl
        _ = (∑ i : Fin K_loc.n, w i • L_tet (K_loc.pos i)) + (∑ i : Fin K_loc.n, w i) • e_a := by
              rw [map_sum, ← hw1]; simp_rw [map_smul]
        _ = ∑ i : Fin K_loc.n, w i • (L_tet (K_loc.pos i) + e_a) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]; simp_rw [smul_add]
        _ = ∑ i : Fin K_loc.n, w i • zhStdTetEmbed K₁.n t_H (K_loc.pos i) := by
              simp_rw [← hEq_aff]
    have hCap_all : ∀ (s_cap : ℝ) (hs_cap : s_cap = -(1 / 2 : ℝ) ∨ s_cap = (1 / 2 : ℝ))
        (tris_D : List (Finset (Fin K'.n))),
        let D_cap := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = s_cap}
        (∀ f' : Finset (Fin K'.n),
          f' ∈ tris_D ↔ f' ∈ fc1SurfTris K' X₀' ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_cap) →
        surf2Carrier K'.n tris_D ⊆ K'.carrier ∧
        (∀ f ∈ tris_D, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') ∧
        ι_ref '' surf2Carrier K'.n tris_D = D_cap := by
      intro s_cap hs_cap tris_D D_cap hMem_iff
      have hTet_of : ∀ f ∈ tris_D, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
        intro f hf
        exact ((hTris_X0p_iff f).mp ((hMem_iff f).mp hf).1).2.1
      have hSub_carr : surf2Carrier K'.n tris_D ⊆ K'.carrier := by
        rintro w ⟨f, hf, hwf⟩
        obtain ⟨t', ht', hf_sub⟩ := hTet_of f hf
        exact ⟨t', ht', hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun h => hi (hf_sub h))⟩
      have hImg_sub : ι_ref '' surf2Carrier K'.n tris_D ⊆ D_cap := by
        rintro _ ⟨w, ⟨f, hf, hwf⟩, rfl⟩
        exact ((hMem_iff f).mp hf).2 (Set.mem_image_of_mem ι_ref hwf)
      have hClosed_img : IsClosed (ι_ref '' surf2Carrier K'.n tris_D) :=
        ((hComp_surf tris_D).image ι_ref.continuous_of_finiteDimensional).isClosed
      have hCap_sub : D_cap ⊆ ι_ref '' surf2Carrier K'.n tris_D := by
        rintro _ ⟨q₀, ⟨hq₀_cube, hq₀_2⟩, rfl⟩
        rw [Metric.mem_of_closed' hClosed_img]
        intro ε hε
        obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousOn_iff.mp hCont_Esafe q₀ hq₀_cube ε hε
        obtain ⟨K_loc, t_H, emb, s_loc, f_loc, w_loc, q₂,
          hq₂_cube, hq₂_2, hq₂_dist, hInj_emb, ht'_mem, hEmb_pos,
          hf_card, hf_sub, hw_loc, hw_geom, hTri_in_cap⟩ :=
          hSupply s_cap hs_cap q₀ hq₀_cube hq₀_2 η hη_pos
        let f' : Finset (Fin K'.n) := f_loc.image emb
        have hf'_card : f'.card = 3 := by
          rw [Finset.card_image_of_injective f_loc hInj_emb, hf_card]
        have hf'_sub_t' : f' ⊆ zhTetFinset (zhRefMapTet4 emb s_loc) := by
          intro v' hv'
          rcases Finset.mem_image.mp hv' with ⟨i, hi_f, rfl⟩
          have hi_s := hf_sub hi_f
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hi_s
          simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton]
          rcases hi_s with rfl | rfl | rfl | rfl <;> tauto
        have hf'_img_cap : ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_cap := by
          rintro _ ⟨z', hz', rfl⟩
          let w : Fin K_loc.n → ℝ := fun i => z' (emb i)
          have hw_zero : ∀ i : Fin K_loc.n, i ∉ f_loc → w i = 0 := by
            intro i hi
            apply hz'.2.2 (emb i)
            intro hemb
            rcases Finset.mem_image.mp hemb with ⟨j, hj, hjeq⟩
            exact hi (hInj_emb hjeq ▸ hj)
          have hw_sum1 : (∑ i : Fin K_loc.n, w i) = 1 := by
            calc (∑ i : Fin K_loc.n, w i)
                = ∑ i ∈ f_loc, z' (emb i) :=
                  (Finset.sum_subset (Finset.subset_univ f_loc) (fun i _ hi => hw_zero i hi)).symm
              _ = ∑ v' ∈ f', z' v' :=
                  (Finset.sum_image (f := z') (fun i _ j _ h => hInj_emb h)).symm
              _ = ∑ v' : Fin K'.n, z' v' :=
                  Finset.sum_subset (Finset.subset_univ f') (fun v' _ hv' => hz'.2.2 v' hv')
              _ = 1 := hz'.2.1
          have hw_carr : w ∈ simplexCarrier K_loc.n f_loc := ⟨fun i => hz'.1 (emb i), hw_sum1, hw_zero⟩
          have hz'_decomp : z' = ∑ i ∈ f_loc, w i • Pi.single (emb i) (1 : ℝ) := by
            ext v'
            rw [Finset.sum_apply]
            simp only [Pi.smul_apply, smul_eq_mul]
            have h1 : (∑ i ∈ f_loc, w i * (Pi.single (emb i) (1 : ℝ) : Fin K'.n → ℝ) v') =
                ∑ u ∈ f', z' u * (Pi.single u (1 : ℝ) : Fin K'.n → ℝ) v' :=
              (Finset.sum_image (f := fun u => z' u * (Pi.single u (1 : ℝ) : Fin K'.n → ℝ) v')
                (fun i _ j _ h => hInj_emb h)).symm
            rw [h1]
            have h2 : ∀ u : Fin K'.n,
                z' u * (Pi.single u (1 : ℝ) : Fin K'.n → ℝ) v' =
                  (Pi.single u (z' u) : Fin K'.n → ℝ) v' :=
              fun u => by
                by_cases huv : v' = u
                · subst huv; simp
                · simp [huv]
            simp_rw [h2, Finset.sum_pi_single]
            by_cases hv' : v' ∈ f'
            · simp [hv']
            · simp [hv', hz'.2.2 v' hv']
          have hι_z' : ι_ref z' = zhStdTetEmbed K₁.n t_H (K_loc.geomMap w) := by
            rw [hz'_decomp, map_sum]
            simp_rw [map_smul, hEmb_pos]
            rw [hEmbed_bary t_H K_loc w hw_sum1]
            exact Finset.sum_subset (Finset.subset_univ f_loc)
              (fun i _ hi => by rw [hw_zero i hi, zero_smul])
          rw [hι_z']
          exact hTri_in_cap (K_loc.geomMap w) (Set.mem_image_of_mem K_loc.geomMap hw_carr)
        have hf'_X0p : f' ∈ fc1SurfTris K' X₀' := by
          rw [hTris_X0p_iff f']
          refine ⟨hf'_card, ⟨zhRefMapTet4 emb s_loc, ht'_mem, hf'_sub_t'⟩, ?_⟩
          rcases hs_cap with rfl | rfl
          · exact Or.inr (Or.inl hf'_img_cap)
          · exact Or.inr (Or.inr hf'_img_cap)
        have hf'_trisD : f' ∈ tris_D := (hMem_iff f').mpr ⟨hf'_X0p, hf'_img_cap⟩
        let z'_loc : Fin K'.n → ℝ := ∑ i ∈ f_loc, w_loc i • Pi.single (emb i) (1 : ℝ)
        have hz'_loc_carr : z'_loc ∈ simplexCarrier K'.n f' := by
          refine ⟨?_, ?_, ?_⟩
          · intro v'
            dsimp only [z'_loc]
            rw [Finset.sum_apply]
            refine Finset.sum_nonneg fun i _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul]
            have hnn : 0 ≤ (Pi.single (emb i) (1 : ℝ) : Fin K'.n → ℝ) v' := by
              by_cases h : v' = emb i
              · subst h; simp
              · simp [h]
            exact mul_nonneg (hw_loc.1 i) hnn
          · dsimp only [z'_loc]
            simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
            rw [Finset.sum_subset (Finset.subset_univ f_loc) (fun i _ hi => hw_loc.2.2 i hi)]
            exact hw_loc.2.1
          · intro v' hv'
            dsimp only [z'_loc]
            rw [Finset.sum_apply]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : v' ≠ emb i := fun h => hv' (h ▸ Finset.mem_image_of_mem emb hi)
            simp [Pi.single_eq_of_ne hne]
        have hι_zloc : ι_ref z'_loc = E_safe q₂ := by
          dsimp only [z'_loc]
          rw [map_sum]
          simp_rw [map_smul, hEmb_pos]
          have hsum : (∑ i ∈ f_loc, w_loc i • zhStdTetEmbed K₁.n t_H (K_loc.pos i)) =
              ∑ i : Fin K_loc.n, w_loc i • zhStdTetEmbed K₁.n t_H (K_loc.pos i) :=
            Finset.sum_subset (Finset.subset_univ f_loc)
              (fun i _ hi => by rw [hw_loc.2.2 i hi, zero_smul])
          rw [hsum, ← hEmbed_bary t_H K_loc w_loc hw_loc.2.1, hw_geom]
        refine ⟨E_safe q₂, ⟨z'_loc, ⟨f', hf'_trisD, hz'_loc_carr⟩, hι_zloc⟩, ?_⟩
        rw [dist_comm]
        exact hη_cont q₂ hq₂_cube hq₂_dist
      exact ⟨hSub_carr, hTet_of, Set.Subset.antisymm hImg_sub hCap_sub⟩
    have hNeg := hCap_all (-(1 / 2 : ℝ)) (Or.inl rfl)
      (fc1sppermTrisDNeg K₁ X₀₁ E_safe K' ι_ref) (fun f' => by
        simp [fc1sppermTrisDNeg, X₀'])
    have hPos := hCap_all (1 / 2 : ℝ) (Or.inr rfl)
      (fc1sppermTrisDPos K₁ X₀₁ E_safe K' ι_ref) (fun f' => by
        simp [fc1sppermTrisDPos, X₀'])
    refine ⟨hNeg.1, hPos.1, hNeg.2.1, ?_, hNeg.2.2, hPos.2.2⟩
    rw [Finset.disjoint_left]
    intro v hv_neg hv_pos
    have hv_mem : ∀ {tris : List (Finset (Fin K'.n))},
        v ∈ surf2Verts K'.n tris → Pi.single v (1 : ℝ) ∈ surf2Carrier K'.n tris := by
      intro tris hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf, hvf⟩
      refine ⟨f, hf, ?_, Fintype.sum_pi_single' v (1 : ℝ), ?_⟩
      · intro i
        by_cases h : i = v
        · subst h; simp
        · simp [h]
      · intro i hi
        have hne : i ≠ v := fun h => hi (h ▸ hvf)
        exact Pi.single_eq_of_ne hne _
    have himg_neg : ι_ref (Pi.single v (1 : ℝ)) ∈
        E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)} := by
      rw [← hNeg.2.2]; exact Set.mem_image_of_mem ι_ref (hv_mem hv_neg)
    have himg_pos : ι_ref (Pi.single v (1 : ℝ)) ∈
        E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)} := by
      rw [← hPos.2.2]; exact Set.mem_image_of_mem ι_ref (hv_mem hv_pos)
    rcases himg_neg with ⟨q_n, ⟨hqn_c, hqn_2⟩, hEq_n⟩
    rcases himg_pos with ⟨q_p, ⟨hqp_c, hqp_2⟩, hEq_p⟩
    have hqp_eq : q_n = q_p := hInj_Esafe hqn_c hqp_c (hEq_n.trans hEq_p.symm)
    rw [hqp_eq] at hqn_2
    linarith
  
  intro hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell
    δ_surg δ_fine M_grid ℒ K' ι_K' f_minus_K' ι_ref
    hCard4 hSafe hCellInvSpec hGlueSpec hArrFine hCore
  rcases hSafe with ⟨_, _, _, _, _, _, hCont_Esafe, hInj_Esafe, _, _, hPart_cellsE, hCell_props, _⟩
  have hCellInv_all := hCellInvSpec.1
  rcases hGlueSpec with ⟨_, _, _, _, _, _, _, _, _, _, _, hGlue_int, _⟩
  rcases hArrFine with ⟨_, _, _, hFuncs_sub_L, _, _, _, _, _, _, _, hIntTets_arr, _⟩
  rcases hCore with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hTris_X0p_iff, _⟩
  refine hStep_s6 K₁ X₀₁ E_safe K' ι_ref hCont_Esafe hInj_Esafe hTris_X0p_iff ?_
  intro s_cap hs_cap q₀ hq₀_cube hq₀_2 η hη
  obtain ⟨H, x₁, y₁, ρ, Ψ_H, C_inv, hH_mem, hρ_pos, hBox_props, hLeft_all, hRight_all,
    hFwd_H, hInv_std, ⟨α_cap, hα_cap_L, hα_cap_ne, hα_cap_eval⟩, hH_pull⟩ :=
    hStep_s4 K₁.n E_safe cells_E t_of_cell (fun H' => fc1saCellInvAff E_safe (t_of_cell H') H')
      ℒ s_cap q₀ η hs_cap hPart_cellsE
      (fun H' hH' => by
        obtain ⟨ht_mem, _, hSub, hAff⟩ := hCell_props H' hH'
        exact ⟨hCard4 _ ht_mem, hSub, hAff⟩)
      (fun H' hH' => by
        obtain ⟨hL, hR, hPl⟩ := hCellInv_all H' hH'
        exact ⟨hL, hR, fun p hp =>
          let ⟨α, hα_fn, hα_ev⟩ := hPl p hp
          ⟨α, hFuncs_sub_L α hα_fn, hα_ev⟩⟩)
      hq₀_cube hq₀_2 hη
  let t_H := t_of_cell H
  obtain ⟨ht_H_mem, hNoBdry, _, _⟩ := hCell_props H hH_mem
  have hBSlots_nil : fc1sbBSlots K₁ t_H = [] := by
    cases h : fc1sbBSlots K₁ t_H with
    | nil => rfl
    | cons r rs =>
      have hr : r ∈ fc1sbBSlots K₁ t_H := h ▸ List.mem_cons_self
      unfold fc1sbBSlots at hr
      rw [List.mem_filter] at hr
      have hmem : fc1sbTetSlot t_H r ∈ fc1sbBdryVerts K₁ := of_decide_eq_true hr.2
      unfold fc1sbBdryVerts at hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨f, hf, hvf⟩
      have hr_tet : fc1sbTetSlot t_H r ∈ zhTetFinset t_H := by
        fin_cases r <;> simp [fc1sbTetSlot, zhTetFinset]
      exact False.elim (hNoBdry _ hr_tet f hf hvf)
  obtain ⟨hGrid_tH, emb_t, hInj_emb, hEmb_pos, hEmb_tets, _⟩ :=
    hIntTets_arr t_H (by
      rw [List.mem_filter]
      refine ⟨ht_H_mem, decide_eq_true_eq.mpr ?_⟩
      rw [Finset.disjoint_left]
      intro v hv hvb
      rcases (Finset.mem_filter.mp hvb).2 with ⟨f, hf, hvf⟩
      exact hNoBdry v hv f hf hvf)
  have hArr_tH := hArr (zhRefTetPlanes M_grid ℒ t_H) 2 (2 * M_grid) hGrid_tH
  obtain ⟨hCh_ne, hCh_props, hCh_cover, _⟩ := hGlue_int t_H ht_H_mem hBSlots_nil
  have hPull_in_planes : ∀ α ∈ ℒ, (zhRefPullPlane t_H α).1 ≠ 0 →
      zhRefPullPlane t_H α ∈ zhRefTetPlanes M_grid ℒ t_H := by
    intro α hα hne
    unfold zhRefTetPlanes
    apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨List.mem_map_of_mem hα, ?_⟩
    cases @Classical.propDecidable ((zhRefPullPlane t_H α).1 ≠ 0) with
    | isTrue _ => rfl
    | isFalse h => exact False.elim (h hne)
  obtain ⟨x₂, y₂, s_loc, f_loc, w_loc, hx₂, hy₂, hs_loc_mem, hf_card, hf_sub,
    hw_loc, hw_geom, hTri_in⟩ :=
    hStep_s5 (zhRefTetPlanes M_grid ℒ t_H) (2 * M_grid) (zhRefTetChambers M_grid ℒ t_H)
      Ψ_H C_inv s_cap x₁ y₁ ρ H hArr_tH hCh_ne
      (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
      hCh_cover hρ_pos hLeft_all hRight_all
      (fun x hx y hy =>
        let hbp := hBox_props x hx y hy
        ⟨(hFwd_H _ hbp.2.2).1, hbp.2.2⟩)
      ⟨zhRefPullPlane t_H α_cap, hPull_in_planes α_cap hα_cap_L hα_cap_ne, hα_cap_eval⟩
      (fun p hp => ⟨(hH_pull p hp).1, fun hp_ne =>
        let ⟨α_p, hαp_L, hαp_ne, hαp_ev⟩ := (hH_pull p hp).2 hp_ne
        ⟨zhRefPullPlane t_H α_p, hPull_in_planes α_p hαp_L hαp_ne, hαp_ev⟩⟩)
  let q₂ : R3 := BraidClosure.mkR3 x₂ y₂ s_cap
  obtain ⟨hq₂_cube, hq₂_dist, hq₂_H⟩ := hBox_props x₂ hx₂ y₂ hy₂
  have hq₂_2 : q₂ 2 = s_cap := by simp [q₂, BraidClosure.mkR3]
  refine ⟨zhRefTetComb M_grid ℒ t_H, t_H, emb_t, s_loc, f_loc, w_loc, q₂,
    hq₂_cube, hq₂_2, hq₂_dist, hInj_emb, (hEmb_tets s_loc hs_loc_mem).1, hEmb_pos,
    hf_card, hf_sub, hw_loc, ?_, ?_⟩
  · change zhStdTetEmbed K₁.n t_H ((arrBuildCombMan3 _ 2 _).geomMap w_loc) = E_safe q₂
    rw [hw_geom]
    exact (hFwd_H q₂ hq₂_H).2
  · intro u hu
    obtain ⟨hu_std, hCu_H, hCu_2⟩ := hTri_in u hu
    have hCu_cube : C_inv u ∈ closedCube3 1 := by
      rw [hPart_cellsE.2.2]
      exact ⟨H, hH_mem, hCu_H⟩
    exact ⟨C_inv u, ⟨hCu_cube, hCu_2⟩, hInv_std u hu_std hCu_H⟩


theorem fc1spperm_clopen_surf_and_three_way_splits : FC1SPSquarePatchToolkit →
    ∀ (K₁ : ZHCombMan3)
      (X₀₁ C_star : Finset (Fin K₁.n))
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (C_star_ref : Finset (Fin K'.n)),
      (let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
       let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
       let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
       let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
       let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
       let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
       let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
       let postComps := (fc1SurfComps K' X₀').filter
         (fun C' => C' ∉ (fc1SurfComps K' X₀_ref).erase C_star_ref)
       let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
       let tris_post := (fc1SurfTris K' X₀').filter
         (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
       let tris_rem := fc1sppermTrisRem K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
       let tris_A_left := fc1sppermTrisALeft K₁ X₀₁ E_safe K' ι_ref C_star_ref
       let tris_A_right := fc1sppermTrisARight K₁ X₀₁ E_safe K' ι_ref C_star_ref
       let tris_D_neg := fc1sppermTrisDNeg K₁ X₀₁ E_safe K' ι_ref
       let tris_D_pos := fc1sppermTrisDPos K₁ X₀₁ E_safe K' ι_ref
       Set.InjOn ι_ref K'.carrier →
       ContinuousOn E_safe (closedCube3 1) →
       Set.InjOn E_safe (closedCube3 1) →
       (∀ q ∈ closedCube3 1, E_safe q ∈ S_all ↔ max (|q 0|) (|q 1|) = 1) →
       (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar) →
       IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀_ref) →
       IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀') →
       (∀ f' : Finset (Fin K'.n),
         f' ∈ fc1SurfTris K' X₀_ref ↔
           (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
            ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all)) →
       (∀ f' : Finset (Fin K'.n),
         f' ∈ fc1SurfTris K' X₀' ↔
           (f'.card = 3 ∧ (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') ∧
            (ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
             ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg ∨
             ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos))) →
       (∀ f' ∈ fc1SurfTris K' X₀_ref,
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spALeftDomSet ∨
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spARightDomSet) →
       C_star_ref ∈ fc1SurfComps K' X₀_ref →
       ι_ref '' surf2Carrier K'.n tris_pre = S_Cstar →
       (∀ f' : Finset (Fin K'.n),
         f' ∈ tris_pre ↔ f' ∈ fc1SurfTris K' X₀_ref ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_Cstar) →
       (∀ f' : Finset (Fin K'.n),
         f' ∈ tris_post ↔
           f' ∈ fc1SurfTris K' X₀' ∧
           ι_ref '' zhSimplexCarrier K'.n f' ⊆ (S_Cstar \ A_open) ∪ D_neg ∪ D_pos) →
       IsClosedCombSurf2 K'.n tris_pre ∧
       IsClosedCombSurf2 K'.n tris_post ∧
       surf2Carrier K'.n tris_pre ⊆ K'.carrier ∧
       surf2Carrier K'.n tris_post ⊆ K'.carrier ∧
       surf2Carrier K'.n tris_rem ⊆ K'.carrier ∧
       (∀ f ∈ tris_A_left, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') ∧
       List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) ∧
       List.Perm tris_post (tris_rem ++ (tris_D_neg ++ tris_D_pos)) ∧
       Disjoint tris_A_left.toFinset tris_A_right.toFinset) :=
by
  intro hTk K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
    S_all S_Cstar A_open D_neg D_pos X₀_ref X₀' postComps tris_pre tris_post
    tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
    hInj_ref hCont_Esafe hInj_Esafe hEsafe_Sall hEsafe_SCstar
    hSurf_X0ref hSurf_X0p hTris_X0ref_iff hTris_X0p_iff hTri_X0ref_3way
    hCstar_ref hCarr_pre hPre_iff hPost_iff

  have hSCstar_sub_Sall : S_Cstar ⊆ S_all := by
    rintro y ⟨f, hf, hyf⟩
    exact ⟨f, (List.mem_filter.mp hf).1, hyf⟩

  have hSimp_mono : ∀ {N : ℕ} {s t : Finset (Fin N)},
      s ⊆ t → zhSimplexCarrier N s ⊆ zhSimplexCarrier N t := by
    intro N s t hst w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hs => hi (hst hs))⟩

  have hSurf_sub_K : ∀ {tris : List (Finset (Fin K'.n))},
      (∀ f ∈ tris, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      surf2Carrier K'.n tris ⊆ K'.carrier := by
    intro tris hTet w ⟨f, hf, hwf⟩
    obtain ⟨t', ht', hsub⟩ := hTet f hf
    exact ⟨t', ht', hSimp_mono hsub hwf⟩

  have hMem_rem : ∀ {f' : Finset (Fin K'.n)},
      f' ∈ tris_rem ↔ f' ∈ tris_pre ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_Cstar \ A_open := by
    intro f'
    simp only [tris_rem, tris_pre, X₀_ref, S_Cstar, A_open, fc1sppermTrisRem, List.mem_filter,
      decide_eq_true_eq]

  have hMem_AL : ∀ {f' : Finset (Fin K'.n)},
      f' ∈ tris_A_left ↔
        f' ∈ tris_pre ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spALeftDomSet := by
    intro f'
    simp only [tris_A_left, tris_pre, X₀_ref, fc1sppermTrisALeft, List.mem_filter,
      decide_eq_true_eq]

  have hMem_AR : ∀ {f' : Finset (Fin K'.n)},
      f' ∈ tris_A_right ↔
        f' ∈ tris_pre ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spARightDomSet := by
    intro f'
    simp only [tris_A_right, tris_pre, X₀_ref, fc1sppermTrisARight, List.mem_filter,
      decide_eq_true_eq]

  have hMem_Dneg : ∀ {f' : Finset (Fin K'.n)},
      f' ∈ tris_D_neg ↔
        f' ∈ fc1SurfTris K' X₀' ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_neg := by
    intro f'
    simp only [tris_D_neg, X₀', D_neg, fc1sppermTrisDNeg, List.mem_filter, decide_eq_true_eq]

  have hMem_Dpos : ∀ {f' : Finset (Fin K'.n)},
      f' ∈ tris_D_pos ↔
        f' ∈ fc1SurfTris K' X₀' ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ D_pos := by
    intro f'
    simp only [tris_D_pos, X₀', D_pos, fc1sppermTrisDPos, List.mem_filter, decide_eq_true_eq]

  have hRem_sub_post : ∀ f' ∈ tris_rem, f' ∈ tris_post := by
    intro f' hf'
    obtain ⟨hf'_pre, hf'_rem⟩ := hMem_rem.mp hf'
    obtain ⟨hf'_X0ref, _⟩ := (hPre_iff f').mp hf'_pre
    obtain ⟨hf'_card, hf'_tet, _⟩ := (hTris_X0ref_iff f').mp hf'_X0ref
    have hf'_X0p : f' ∈ fc1SurfTris K' X₀' :=
      (hTris_X0p_iff f').mpr ⟨hf'_card, hf'_tet,
        Or.inl (fun y hy => ⟨hSCstar_sub_Sall (hf'_rem hy).1, (hf'_rem hy).2⟩)⟩
    exact (hPost_iff f').mpr ⟨hf'_X0p, fun y hy => Or.inl (Or.inl (hf'_rem hy))⟩

  let q_rem : R3 := BraidClosure.mkR3 1 0 (3 / 4)
  have hq_rem_cube : q_rem ∈ closedCube3 1 := by
    intro i
    fin_cases i
    · simp [q_rem, BraidClosure.mkR3]
    · simp [q_rem, BraidClosure.mkR3]
    · simp [q_rem, BraidClosure.mkR3]; norm_num
  have hq_rem_max : max (|q_rem 0|) (|q_rem 1|) = 1 := by
    simp [q_rem, BraidClosure.mkR3]
  have hEq_rem_pre : E_safe q_rem ∈ ι_ref '' surf2Carrier K'.n tris_pre := by
    rw [hCarr_pre]
    exact hEsafe_SCstar q_rem hq_rem_cube hq_rem_max
  obtain ⟨w₀, ⟨f₀, hf₀_pre, hw₀_f₀⟩, hw₀_eq⟩ := hEq_rem_pre
  have hf₀_rem : f₀ ∈ tris_rem := by
    obtain ⟨hf₀_X0ref, hf₀_SCstar⟩ := (hPre_iff f₀).mp hf₀_pre
    have hw₀_img : E_safe q_rem ∈ ι_ref '' zhSimplexCarrier K'.n f₀ :=
      ⟨w₀, hw₀_f₀, hw₀_eq⟩
    rcases hTri_X0ref_3way f₀ hf₀_X0ref with hNoA | hAL | hAR
    · exact hMem_rem.mpr ⟨hf₀_pre, fun y hy => ⟨hf₀_SCstar hy, (hNoA hy).2⟩⟩
    · exfalso
      obtain ⟨q', hq'_mem, hq'_eq⟩ := hAL hw₀_img
      have hq'_eq_rem : q' = q_rem := hInj_Esafe hq'_mem.1 hq_rem_cube hq'_eq
      have hq'2 : |q' 2| ≤ 1 / 2 := hq'_mem.2.2.1
      rw [hq'_eq_rem] at hq'2
      simp [q_rem, BraidClosure.mkR3] at hq'2
      norm_num at hq'2
    · exfalso
      obtain ⟨q', hq'_mem, hq'_eq⟩ := hAR hw₀_img
      have hq'_eq_rem : q' = q_rem := hInj_Esafe hq'_mem.1 hq_rem_cube hq'_eq
      have hq'2 : |q' 2| ≤ 1 / 2 := hq'_mem.2.2.1
      rw [hq'_eq_rem] at hq'2
      simp [q_rem, BraidClosure.mkR3] at hq'2
      norm_num at hq'2

  have hPre_ne : tris_pre ≠ [] := List.ne_nil_of_mem hf₀_pre
  have hPost_ne : tris_post ≠ [] := List.ne_nil_of_mem (hRem_sub_post f₀ hf₀_rem)

  have hTet_pre : ∀ f ∈ tris_pre, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    exact ((hTris_X0ref_iff f).mp ((hPre_iff f).mp hf).1).2.1

  have hTet_post : ∀ f ∈ tris_post, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' := by
    intro f hf
    exact ((hTris_X0p_iff f).mp ((hPost_iff f).mp hf).1).2.1

  have hSubK_pre : surf2Carrier K'.n tris_pre ⊆ K'.carrier := hSurf_sub_K hTet_pre
  have hSubK_post : surf2Carrier K'.n tris_post ⊆ K'.carrier := hSurf_sub_K hTet_post
  have hSubK_rem : surf2Carrier K'.n tris_rem ⊆ K'.carrier :=
    hSurf_sub_K (fun f hf => hTet_pre f (hMem_rem.mp hf).1)
  have hTet_AL : ∀ f ∈ tris_A_left, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t' :=
    fun f hf => hTet_pre f (hMem_AL.mp hf).1

  have hClopenSurf : ∀ (X₀ : Finset (Fin K'.n)) (𝓕 : Finset (Finset (Fin K'.n)))
      (P : Finset (Fin K'.n) → Bool),
      𝓕 ⊆ fc1SurfComps K' X₀ →
      (∀ f : Finset (Fin K'.n), P f = true ↔ ∃ C ∈ 𝓕, f ⊆ C) →
      IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀) →
      (fc1SurfTris K' X₀).filter P ≠ [] →
      IsClosedCombSurf2 K'.n ((fc1SurfTris K' X₀).filter P) := by
    intro X₀ 𝓕 P h𝓕 hP hFull hNe
    let tris_full := fc1SurfTris K' X₀
    let tris_sub := tris_full.filter P
    have hSat : ∀ {f₁ f₂ : Finset (Fin K'.n)} {v : Fin K'.n},
        f₁ ∈ tris_sub → f₂ ∈ tris_full → v ∈ f₁ → v ∈ f₂ → P f₂ = true := by
      classical
      intro f₁ f₂ v hf₁ hf₂ hv₁ hv₂
      obtain ⟨_, hPf₁⟩ := List.mem_filter.mp hf₁
      obtain ⟨C₁, hC₁_mem, hf₁_sub⟩ := (hP f₁).mp hPf₁
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (h𝓕 hC₁_mem)
      have hv_comp : v ∈ fc1CompVerts K' X₀ x₁ := hf₁_sub hv₁
      have hx₁v : Relation.ReflTransGen (fc1SurfAdj tris_full) x₁ v :=
        (Finset.mem_filter.mp hv_comp).2
      have hf₂_X₀ : f₂ ⊆ X₀ :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf₂).1)).1
      refine (hP f₂).mpr ⟨fc1CompVerts K' X₀ x₁, hC₁_mem, ?_⟩
      intro u hu
      exact Finset.mem_filter.mpr ⟨hf₂_X₀ hu, hx₁v.tail ⟨f₂, hf₂, hv₂, hu⟩⟩
    rcases hFull with ⟨_, hNodup_full, hCard3_full, hEdge2_full, hLink_full⟩
    refine ⟨hNe, hNodup_full.filter P, fun f hf => hCard3_full f (List.mem_filter.mp hf).1,
      ?_, ?_⟩
    · intro e he
      obtain ⟨_, he_card, f₁, hf₁_sub, he_f₁⟩ := Finset.mem_filter.mp he
      have hf₁_full : f₁ ∈ tris_full := (List.mem_filter.mp hf₁_sub).1
      have he_full : e ∈ surf2Edges K'.n tris_full :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f₁, hf₁_full, he_f₁⟩
      obtain ⟨v, hv_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hFiltEq :
          tris_sub.filter (fun f => decide (e ⊆ f)) =
            tris_full.filter (fun f => decide (e ⊆ f)) := by
        dsimp only [tris_sub]
        rw [List.filter_comm]
        exact List.filter_eq_self.mpr fun f hf =>
          hSat hf₁_sub (List.mem_filter.mp hf).1 (he_f₁ hv_e)
            ((of_decide_eq_true (List.mem_filter.mp hf).2) hv_e)
      rw [hFiltEq]
      exact hEdge2_full e he_full
    · intro v hv
      obtain ⟨_, f₁, hf₁_sub, hv_f₁⟩ := Finset.mem_filter.mp hv
      have hf₁_full : f₁ ∈ tris_full := (List.mem_filter.mp hf₁_sub).1
      have hv_full : v ∈ surf2Verts K'.n tris_full :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₁, hf₁_full, hv_f₁⟩
      have hFiltEq :
          tris_sub.filter (fun f => decide (v ∈ f)) =
            tris_full.filter (fun f => decide (v ∈ f)) := by
        dsimp only [tris_sub]
        rw [List.filter_comm]
        exact List.filter_eq_self.mpr fun f hf =>
          hSat hf₁_sub (List.mem_filter.mp hf).1 hv_f₁
            (of_decide_eq_true (List.mem_filter.mp hf).2)
      dsimp only
      rw [hFiltEq]
      exact hLink_full v hv_full

  have hClosed_pre : IsClosedCombSurf2 K'.n tris_pre :=
    hClopenSurf X₀_ref {C_star_ref} (fun f => decide (f ⊆ C_star_ref))
      (Finset.singleton_subset_iff.mpr hCstar_ref)
      (fun f => by simp only [decide_eq_true_eq, Finset.mem_singleton, exists_eq_left])
      hSurf_X0ref hPre_ne

  have hClosed_post : IsClosedCombSurf2 K'.n tris_post :=
    hClopenSurf X₀' postComps (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
      (Finset.filter_subset _ _)
      (fun f => by simp only [decide_eq_true_eq])
      hSurf_X0p hPost_ne

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCompact_cube : IsCompact (closedCube3 1) := by
    have hClosed : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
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

  let ImgE : Set (Fin K₁.n → ℝ) := E_safe '' closedCube3 1
  have hExists_invE : ∃ invE : (Fin K₁.n → ℝ) → R3,
      ContinuousOn invE ImgE ∧
      (∀ q ∈ closedCube3 1, invE (E_safe q) = q) ∧
      (∀ y ∈ ImgE, invE y ∈ closedCube3 1 ∧ E_safe (invE y) = y) := by
    classical
    have : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp hCompact_cube
    let e_E : ↥(closedCube3 1) ≃ ↥ImgE :=
      Equiv.ofBijective (fun q => ⟨E_safe q.1, ⟨q.1, q.2, rfl⟩⟩)
        ⟨fun q₁ q₂ h => Subtype.ext (hInj_Esafe q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨y, q, hq, hEq⟩ => ⟨⟨q, hq⟩, Subtype.ext hEq⟩⟩
    have hCont_eE : Continuous ⇑e_E :=
      (hCont_Esafe.comp_continuous continuous_subtype_val (fun q => q.2)).subtype_mk _
    have hCont_symm : Continuous ⇑e_E.symm :=
      hCont_eE.continuous_symm_of_equiv_compact_to_t2
    let invE : (Fin K₁.n → ℝ) → R3 :=
      fun y => if hy : y ∈ ImgE then (e_E.symm ⟨y, hy⟩).1 else 0
    refine ⟨invE, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : ImgE.domRestrict invE = fun y : ↥ImgE => (e_E.symm y).1 := by
        funext ⟨y, hy⟩
        simp only [Set.domRestrict_apply, invE, hy, ↓reduceDIte]
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_symm
    · intro q hq
      have hmem : E_safe q ∈ ImgE := ⟨q, hq, rfl⟩
      simp only [invE, hmem, ↓reduceDIte]
      exact congrArg Subtype.val (e_E.symm_apply_apply ⟨q, hq⟩)
    · intro y hy
      simp only [invE, hy, ↓reduceDIte]
      exact ⟨(e_E.symm ⟨y, hy⟩).2, Subtype.ext_iff.mp (e_E.apply_symm_apply ⟨y, hy⟩)⟩

  obtain ⟨invE, hCont_invE, hLeft_invE, hRight_invE⟩ := hExists_invE
  let q_map : (Fin K'.n → ℝ) → R3 := fun w => invE (ι_ref w)
  have hCont_iref : Continuous ι_ref := ι_ref.continuous_of_finiteDimensional

  have hCont_qmap : ∀ {f' : Finset (Fin K'.n)},
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ ImgE →
      ContinuousOn q_map (zhSimplexCarrier K'.n f') := by
    intro f' hSub
    exact hCont_invE.comp hCont_iref.continuousOn (Set.mapsTo_iff_image_subset.mpr hSub)

  have hInj_qmap : ∀ {f' : Finset (Fin K'.n)},
      (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ ImgE →
      Set.InjOn q_map (zhSimplexCarrier K'.n f') := by
    intro f' ⟨t', ht', hsub⟩ hImg w₁ hw₁ w₂ hw₂ hEq
    have hw₁_img : ι_ref w₁ ∈ ImgE := hImg ⟨w₁, hw₁, rfl⟩
    have hw₂_img : ι_ref w₂ ∈ ImgE := hImg ⟨w₂, hw₂, rfl⟩
    have hEq_iref : ι_ref w₁ = ι_ref w₂ := by
      calc ι_ref w₁ = E_safe (q_map w₁) := (hRight_invE _ hw₁_img).2.symm
        _ = E_safe (q_map w₂) := by rw [hEq]
        _ = ι_ref w₂ := (hRight_invE _ hw₂_img).2
    exact hInj_ref ⟨t', ht', hSimp_mono hsub hw₁⟩ ⟨t', ht', hSimp_mono hsub hw₂⟩ hEq_iref

  have hQmap_mem : ∀ {f' : Finset (Fin K'.n)} {Q : Set R3},
      Q ⊆ closedCube3 1 →
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' Q →
      ∀ w ∈ zhSimplexCarrier K'.n f', q_map w ∈ Q := by
    intro f' Q hQ_cube hSub w hw
    obtain ⟨q, hqQ, hEq⟩ := hSub ⟨w, hw, rfl⟩
    dsimp only [q_map]
    rw [← hEq, hLeft_invE q (hQ_cube hqQ)]
    exact hqQ

  have hBary_nonempty : ∀ {f' : Finset (Fin K'.n)},
      f'.card = 3 → (zhSimplexCarrier K'.n f').Nonempty := by
    intro f' hf'_card
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hf'_card
    let w : Fin K'.n → ℝ :=
      fun i => (if i = a then (1 / 3 : ℝ) else 0) +
               (if i = b then (1 / 3 : ℝ) else 0) +
               (if i = c then (1 / 3 : ℝ) else 0)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      dsimp only [w]
      split_ifs <;> norm_num
    · dsimp only [w]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hia, hib, hic⟩
      dsimp only [w]
      simp [hia, hib, hic]

  have hPreconn_simp : ∀ (s : Finset (Fin K'.n)), IsPreconnected (zhSimplexCarrier K'.n s) := by
    intro s
    have hConv : Convex ℝ (zhSimplexCarrier K'.n s) := by
      intro x hx y hy α β hα hβ hαβ
      refine ⟨?_, ?_, ?_⟩
      · intro i
        exact add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hαβ]
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
          mul_zero, add_zero]
    exact hConv.isPreconnected

  have hConst_of_abs_eq : ∀ {S : Set (Fin K'.n → ℝ)} {φ : (Fin K'.n → ℝ) → ℝ} {c : ℝ},
      IsPreconnected S → ContinuousOn φ S → 0 < c → (∀ w ∈ S, |φ w| = c) →
      ∀ w₁ ∈ S, ∀ w₂ ∈ S, φ w₁ = φ w₂ := by
    intro S φ c hPre hCont hc hAbs w₁ hw₁ w₂ hw₂
    have hPreImg : IsPreconnected (φ '' S) := hPre.image φ hCont
    have hSub_sep : φ '' S ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) := by
      rintro y ⟨w, hw, rfl⟩
      have hne : φ w ≠ 0 := by
        intro h0
        have habs := hAbs w hw
        rw [h0, abs_zero] at habs
        linarith
      exact lt_or_gt_of_ne hne
    have hDisj_io : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => lt_asymm (Set.mem_Iio.mp h₁) (Set.mem_Ioi.mp h₂)
    rcases hPreImg.subset_or_subset isOpen_Iio isOpen_Ioi hDisj_io hSub_sep with hNeg | hPos
    · have h₁ : φ w₁ < 0 := hNeg ⟨w₁, hw₁, rfl⟩
      have h₂ : φ w₂ < 0 := hNeg ⟨w₂, hw₂, rfl⟩
      have ha₁ := hAbs w₁ hw₁; rw [abs_of_neg h₁] at ha₁
      have ha₂ := hAbs w₂ hw₂; rw [abs_of_neg h₂] at ha₂
      linarith
    · have h₁ : 0 < φ w₁ := hPos ⟨w₁, hw₁, rfl⟩
      have h₂ : 0 < φ w₂ := hPos ⟨w₂, hw₂, rfl⟩
      have ha₁ := hAbs w₁ hw₁; rw [abs_of_pos h₁] at ha₁
      have ha₂ := hAbs w₂ hw₂; rw [abs_of_pos h₂] at ha₂
      linarith

  have hNo_rim_inj : ∀ {f' : Finset (Fin K'.n)},
      f'.card = 3 →
      (∃ t' ∈ K'.tets, f' ⊆ zhTetFinset t') →
      ι_ref '' zhSimplexCarrier K'.n f' ⊆ ImgE →
      (∀ w ∈ zhSimplexCarrier K'.n f', max (|(q_map w) 0|) (|(q_map w) 1|) = 1) →
      (∀ w₁ ∈ zhSimplexCarrier K'.n f', ∀ w₂ ∈ zhSimplexCarrier K'.n f',
        (q_map w₁) 2 = (q_map w₂) 2) →
      False := by
    intro f' hf'_card hf'_tet hf'_Img hMax hZconst
    have hCont_q := hCont_qmap hf'_Img
    have hInj_q := hInj_qmap hf'_tet hf'_Img
    let g₂ : (Fin K'.n → ℝ) → ℝ × ℝ := fun w => ((q_map w) 0, (q_map w) 1)
    have hCont_g₂ : ContinuousOn g₂ (zhSimplexCarrier K'.n f') :=
      ((hCont_coord 0).comp_continuousOn hCont_q).prodMk
        ((hCont_coord 1).comp_continuousOn hCont_q)
    have hMaps_g₂ : Set.MapsTo g₂ (zhSimplexCarrier K'.n f')
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} :=
      fun w hw => hMax w hw
    have hInj_g₂ : Set.InjOn g₂ (zhSimplexCarrier K'.n f') := by
      intro w₁ hw₁ w₂ hw₂ hEq
      obtain ⟨h0, h1⟩ := Prod.mk.inj hEq
      have h2 := hZconst w₁ hw₁ w₂ hw₂
      have hq_eq : q_map w₁ = q_map w₂ := by
        ext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      exact hInj_q hw₁ hw₂ hq_eq
    exact (hTk.2.1 K'.n f' hf'_card).2 g₂ hCont_g₂ hMaps_g₂ hInj_g₂

  have hDisj_Dneg_Dpos : ∀ f', f' ∈ tris_D_neg → f' ∈ tris_D_pos → False := by
    intro f' hN hP
    obtain ⟨hf'_X0p, hSubN⟩ := hMem_Dneg.mp hN
    obtain ⟨_, hSubP⟩ := hMem_Dpos.mp hP
    obtain ⟨hf'_card, _, _⟩ := (hTris_X0p_iff f').mp hf'_X0p
    obtain ⟨w, hw⟩ := hBary_nonempty hf'_card
    have hqN := hQmap_mem (fun _ hq => hq.1) hSubN w hw
    have hqP := hQmap_mem (fun _ hq => hq.1) hSubP w hw
    have hzN : (q_map w) 2 = -(1 / 2 : ℝ) := hqN.2
    have hzP : (q_map w) 2 = (1 / 2 : ℝ) := hqP.2
    linarith

  have hDisj_rem_Dneg : ∀ f', f' ∈ tris_rem → f' ∈ tris_D_neg → False := by
    intro f' hR hN
    obtain ⟨hf'_pre, hSubR⟩ := hMem_rem.mp hR
    obtain ⟨_, hSubN⟩ := hMem_Dneg.mp hN
    obtain ⟨hf'_X0ref, _⟩ := (hPre_iff f').mp hf'_pre
    obtain ⟨hf'_card, hf'_tet, _⟩ := (hTris_X0ref_iff f').mp hf'_X0ref
    have hImg : ι_ref '' zhSimplexCarrier K'.n f' ⊆ ImgE :=
      hSubN.trans (Set.image_mono fun _ hq => hq.1)
    refine hNo_rim_inj hf'_card hf'_tet hImg ?_ ?_
    · intro w hw
      have hqN := hQmap_mem (fun _ hq => hq.1) hSubN w hw
      have hEq_E : E_safe (q_map w) = ι_ref w := (hRight_invE _ (hImg ⟨w, hw, rfl⟩)).2
      have hIn_Sall : E_safe (q_map w) ∈ S_all := by
        rw [hEq_E]
        exact hSCstar_sub_Sall (hSubR ⟨w, hw, rfl⟩).1
      exact (hEsafe_Sall (q_map w) hqN.1).mp hIn_Sall
    · intro w₁ hw₁ w₂ hw₂
      have hz₁ : (q_map w₁) 2 = -(1 / 2 : ℝ) := (hQmap_mem (fun _ hq => hq.1) hSubN w₁ hw₁).2
      have hz₂ : (q_map w₂) 2 = -(1 / 2 : ℝ) := (hQmap_mem (fun _ hq => hq.1) hSubN w₂ hw₂).2
      linarith

  have hDisj_rem_Dpos : ∀ f', f' ∈ tris_rem → f' ∈ tris_D_pos → False := by
    intro f' hR hP
    obtain ⟨hf'_pre, hSubR⟩ := hMem_rem.mp hR
    obtain ⟨_, hSubP⟩ := hMem_Dpos.mp hP
    obtain ⟨hf'_X0ref, _⟩ := (hPre_iff f').mp hf'_pre
    obtain ⟨hf'_card, hf'_tet, _⟩ := (hTris_X0ref_iff f').mp hf'_X0ref
    have hImg : ι_ref '' zhSimplexCarrier K'.n f' ⊆ ImgE :=
      hSubP.trans (Set.image_mono fun _ hq => hq.1)
    refine hNo_rim_inj hf'_card hf'_tet hImg ?_ ?_
    · intro w hw
      have hqP := hQmap_mem (fun _ hq => hq.1) hSubP w hw
      have hEq_E : E_safe (q_map w) = ι_ref w := (hRight_invE _ (hImg ⟨w, hw, rfl⟩)).2
      have hIn_Sall : E_safe (q_map w) ∈ S_all := by
        rw [hEq_E]
        exact hSCstar_sub_Sall (hSubR ⟨w, hw, rfl⟩).1
      exact (hEsafe_Sall (q_map w) hqP.1).mp hIn_Sall
    · intro w₁ hw₁ w₂ hw₂
      have hz₁ : (q_map w₁) 2 = (1 / 2 : ℝ) := (hQmap_mem (fun _ hq => hq.1) hSubP w₁ hw₁).2
      have hz₂ : (q_map w₂) 2 = (1 / 2 : ℝ) := (hQmap_mem (fun _ hq => hq.1) hSubP w₂ hw₂).2
      linarith

  have hDisj_rem_side : ∀ {Q_side : Set R3},
      (∀ q ∈ Q_side, q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2) →
      ∀ f', f' ∈ tris_rem → ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' Q_side → False := by
    intro Q_side hQ_props f' hR hSubS
    obtain ⟨hf'_pre, hSubR⟩ := hMem_rem.mp hR
    obtain ⟨hf'_X0ref, _⟩ := (hPre_iff f').mp hf'_pre
    obtain ⟨hf'_card, hf'_tet, _⟩ := (hTris_X0ref_iff f').mp hf'_X0ref
    have hQ_cube : Q_side ⊆ closedCube3 1 := fun q hq => (hQ_props q hq).1
    have hImg : ι_ref '' zhSimplexCarrier K'.n f' ⊆ ImgE :=
      hSubS.trans (Set.image_mono hQ_cube)
    have hAbsZ : ∀ w ∈ zhSimplexCarrier K'.n f', |(q_map w) 2| = 1 / 2 := by
      intro w hw
      obtain ⟨hq_cube, hq_max, hq_le⟩ := hQ_props (q_map w) (hQmap_mem hQ_cube hSubS w hw)
      have hNotA : ι_ref w ∉ A_open := (hSubR ⟨w, hw, rfl⟩).2
      have hEq_E : E_safe (q_map w) = ι_ref w := (hRight_invE _ (hImg ⟨w, hw, rfl⟩)).2
      have hNotLt : ¬ |(q_map w) 2| < 1 / 2 := by
        intro hlt
        exact hNotA ⟨q_map w, ⟨hq_cube, hq_max, hlt⟩, hEq_E⟩
      linarith
    refine hNo_rim_inj hf'_card hf'_tet hImg
      (fun w hw => (hQ_props (q_map w) (hQmap_mem hQ_cube hSubS w hw)).2.1)
      (hConst_of_abs_eq (hPreconn_simp f')
        ((hCont_coord 2).comp_continuousOn (hCont_qmap hImg)) (by norm_num) hAbsZ)

  have hDisj_rem_AL : ∀ f', f' ∈ tris_rem → f' ∈ tris_A_left → False :=
    fun f' hR hL => hDisj_rem_side (fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩) f' hR (hMem_AL.mp hL).2

  have hDisj_rem_AR : ∀ f', f' ∈ tris_rem → f' ∈ tris_A_right → False :=
    fun f' hR hRg => hDisj_rem_side (fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩) f' hR (hMem_AR.mp hRg).2

  have hDisj_AL_AR : ∀ f', f' ∈ tris_A_left → f' ∈ tris_A_right → False := by
    intro f' hL hRg
    obtain ⟨hf'_pre, hSubL⟩ := hMem_AL.mp hL
    obtain ⟨_, hSubR⟩ := hMem_AR.mp hRg
    obtain ⟨hf'_X0ref, _⟩ := (hPre_iff f').mp hf'_pre
    obtain ⟨hf'_card, hf'_tet, _⟩ := (hTris_X0ref_iff f').mp hf'_X0ref
    have hImg : ι_ref '' zhSimplexCarrier K'.n f' ⊆ ImgE :=
      hSubL.trans (Set.image_mono fun _ hq => hq.1)
    have hCont_q := hCont_qmap hImg
    have hInj_q := hInj_qmap hf'_tet hImg
    have hX0 : ∀ w ∈ zhSimplexCarrier K'.n f', (q_map w) 0 = 0 := by
      intro w hw
      have hle : (q_map w) 0 ≤ 0 := (hQmap_mem (fun _ hq => hq.1) hSubL w hw).2.2.2
      have hge : 0 ≤ (q_map w) 0 := (hQmap_mem (fun _ hq => hq.1) hSubR w hw).2.2.2
      linarith
    have hAbsY : ∀ w ∈ zhSimplexCarrier K'.n f', |(q_map w) 1| = 1 := by
      intro w hw
      have hmax : max (|(q_map w) 0|) (|(q_map w) 1|) = 1 :=
        (hQmap_mem (fun _ hq => hq.1) hSubL w hw).2.1
      rw [hX0 w hw, abs_zero, max_eq_right (abs_nonneg _)] at hmax
      exact hmax
    have hYconst : ∀ w₁ ∈ zhSimplexCarrier K'.n f', ∀ w₂ ∈ zhSimplexCarrier K'.n f',
        (q_map w₁) 1 = (q_map w₂) 1 :=
      hConst_of_abs_eq (hPreconn_simp f')
        ((hCont_coord 1).comp_continuousOn hCont_q) (by norm_num) hAbsY
    let g₁ : (Fin K'.n → ℝ) → ℝ := fun w => (q_map w) 2
    have hCont_g₁ : ContinuousOn g₁ (zhSimplexCarrier K'.n f') :=
      (hCont_coord 2).comp_continuousOn hCont_q
    have hInj_g₁ : Set.InjOn g₁ (zhSimplexCarrier K'.n f') := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hq_eq : q_map w₁ = q_map w₂ := by
        refine PiLp.ext fun i => ?_
        fin_cases i
        · change (q_map w₁) 0 = (q_map w₂) 0
          rw [hX0 w₁ hw₁, hX0 w₂ hw₂]
        · exact hYconst w₁ hw₁ w₂ hw₂
        · exact hEq
      exact hInj_q hw₁ hw₂ hq_eq
    exact (hTk.2.1 K'.n f' hf'_card).1 g₁ hCont_g₁ hInj_g₁

  have hDisj_LR : Disjoint tris_A_left.toFinset tris_A_right.toFinset :=
    Finset.disjoint_left.mpr fun f hfL hfR =>
      hDisj_AL_AR f (List.mem_toFinset.mp hfL) (List.mem_toFinset.mp hfR)

  have hPerm3 : ∀ {L L₁ L₂ L₃ : List (Finset (Fin K'.n))},
      L.Nodup → L₁.Nodup → L₂.Nodup → L₃.Nodup →
      (∀ x, x ∈ L₁ → x ∈ L₂ → False) →
      (∀ x, x ∈ L₁ → x ∈ L₃ → False) →
      (∀ x, x ∈ L₂ → x ∈ L₃ → False) →
      (∀ x, x ∈ L ↔ x ∈ L₁ ∨ x ∈ L₂ ∨ x ∈ L₃) →
      List.Perm L (L₁ ++ (L₂ ++ L₃)) := by
    intro L L₁ L₂ L₃ hNL hN₁ hN₂ hN₃ hD₁₂ hD₁₃ hD₂₃ hCov
    have hN₂₃ : (L₂ ++ L₃).Nodup :=
      List.nodup_append'.mpr ⟨hN₂, hN₃, fun x hx₂ hx₃ => hD₂₃ x hx₂ hx₃⟩
    have hN₁₂₃ : (L₁ ++ (L₂ ++ L₃)).Nodup :=
      List.nodup_append'.mpr ⟨hN₁, hN₂₃, fun x hx₁ hx₂₃ =>
        (List.mem_append.mp hx₂₃).elim (hD₁₂ x hx₁) (hD₁₃ x hx₁)⟩
    rw [List.perm_ext_iff_of_nodup hNL hN₁₂₃]
    intro x
    simp only [List.mem_append]
    exact hCov x

  have hNodup_rem : tris_rem.Nodup := (hSurf_X0ref.2.1.filter _).filter _
  have hNodup_AL : tris_A_left.Nodup := (hSurf_X0ref.2.1.filter _).filter _
  have hNodup_AR : tris_A_right.Nodup := (hSurf_X0ref.2.1.filter _).filter _
  have hNodup_Dneg : tris_D_neg.Nodup := hSurf_X0p.2.1.filter _
  have hNodup_Dpos : tris_D_pos.Nodup := hSurf_X0p.2.1.filter _

  have hPerm_pre : List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) := by
    refine hPerm3 hClosed_pre.2.1 hNodup_rem hNodup_AL hNodup_AR
      hDisj_rem_AL hDisj_rem_AR hDisj_AL_AR ?_
    intro f'
    constructor
    · intro hf'_pre
      obtain ⟨hf'_X0ref, hf'_SCstar⟩ := (hPre_iff f').mp hf'_pre
      rcases hTri_X0ref_3way f' hf'_X0ref with hNoA | hAL | hAR
      · exact Or.inl (hMem_rem.mpr ⟨hf'_pre, fun y hy => ⟨hf'_SCstar hy, (hNoA hy).2⟩⟩)
      · exact Or.inr (Or.inl (hMem_AL.mpr ⟨hf'_pre, hAL⟩))
      · exact Or.inr (Or.inr (hMem_AR.mpr ⟨hf'_pre, hAR⟩))
    · rintro (hR | hL | hRg)
      · exact (hMem_rem.mp hR).1
      · exact (hMem_AL.mp hL).1
      · exact (hMem_AR.mp hRg).1

  have hPerm_post : List.Perm tris_post (tris_rem ++ (tris_D_neg ++ tris_D_pos)) := by
    refine hPerm3 hClosed_post.2.1 hNodup_rem hNodup_Dneg hNodup_Dpos
      hDisj_rem_Dneg hDisj_rem_Dpos hDisj_Dneg_Dpos ?_
    intro f'
    constructor
    · intro hf'_post
      obtain ⟨hf'_X0p, hf'_union⟩ := (hPost_iff f').mp hf'_post
      obtain ⟨hf'_card, hf'_tet, h3⟩ := (hTris_X0p_iff f').mp hf'_X0p
      rcases h3 with hNoA | hDN | hDP
      · have hf'_X0ref : f' ∈ fc1SurfTris K' X₀_ref :=
          (hTris_X0ref_iff f').mpr ⟨hf'_card, hf'_tet, fun y hy => (hNoA hy).1⟩
        have hf'_SCstar : ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_Cstar := by
          intro y hy
          have hy_Sall : y ∈ S_all := (hNoA hy).1
          rcases hf'_union hy with (hy_rem | hy_dn) | hy_dp
          · exact hy_rem.1
          · rcases hy_dn with ⟨q, ⟨hq_cube, _⟩, rfl⟩
            exact hEsafe_SCstar q hq_cube ((hEsafe_Sall q hq_cube).mp hy_Sall)
          · rcases hy_dp with ⟨q, ⟨hq_cube, _⟩, rfl⟩
            exact hEsafe_SCstar q hq_cube ((hEsafe_Sall q hq_cube).mp hy_Sall)
        have hf'_pre : f' ∈ tris_pre := (hPre_iff f').mpr ⟨hf'_X0ref, hf'_SCstar⟩
        exact Or.inl (hMem_rem.mpr ⟨hf'_pre, fun y hy => ⟨hf'_SCstar hy, (hNoA hy).2⟩⟩)
      · exact Or.inr (Or.inl (hMem_Dneg.mpr ⟨hf'_X0p, hDN⟩))
      · exact Or.inr (Or.inr (hMem_Dpos.mpr ⟨hf'_X0p, hDP⟩))
    · rintro (hR | hDN | hDP)
      · exact hRem_sub_post f' hR
      · obtain ⟨hf'_X0p, hSub⟩ := hMem_Dneg.mp hDN
        exact (hPost_iff f').mpr ⟨hf'_X0p, fun y hy => Or.inl (Or.inr (hSub hy))⟩
      · obtain ⟨hf'_X0p, hSub⟩ := hMem_Dpos.mp hDP
        exact (hPost_iff f').mpr ⟨hf'_X0p, fun y hy => Or.inr (hSub hy)⟩

  exact ⟨hClosed_pre, hClosed_post, hSubK_pre, hSubK_post, hSubK_rem,
    hTet_AL, hPerm_pre, hPerm_post, hDisj_LR⟩

