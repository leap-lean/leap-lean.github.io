import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part101
import Submission.ConwayDiagram.ZeroHandle.Part104

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem tietze_crush_lift_error_straightening_and_refl : ∀ (W₁₁ M₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (Δ_minus Δ_plus : (Fin W₁₁.n → ℝ) → ℝ × ℝ)
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ_hat₁ : (Fin M₁.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ r_mid α_gap : ℝ)
      (bdryCellPlanes : (Fin M₁.n × Fin M₁.n × Fin M₁.n × Fin M₁.n) → List (R3 × ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁ →
      Set.InjOn ι₁ M₁.carrier →
      X₁ ⊆ W₁₁.carrier →
      ι₁ '' M₁.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      IsClosed T_minus →
      IsClosed T_plus →
      IsClosed B_in₁ →
      Disjoint T_minus T_plus →
      Disjoint T_minus B_in₁ →
      Disjoint T_plus B_in₁ →
      M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ →
      X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) →
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < r_mid →
      r_mid < α_gap →
      α_gap < 1 / 2 →
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet (1 / 4)) ⊆ ι₁ '' M₁.carrier →
      Disjoint (ι₁ '' (T_minus ∪ T_plus)) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) →
      ContinuousOn g'₁_slab X₁ →
      g'₁_slab '' (ι₁ '' T_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁ '' T_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      ContinuousOn Δ_minus (ι₁ '' T_minus) →
      (∀ w ∈ T_minus,
        (Φ_hat₁ w).2 + (QuotientAddGroup.mk (Δ_minus (ι₁ w)).1, QuotientAddGroup.mk (Δ_minus (ι₁ w)).2) =
          (g'₁_slab (ι₁ w)).2) →
      ContinuousOn Δ_plus (ι₁ '' T_plus) →
      (∀ w ∈ T_plus,
        (Φ_hat₁ w).2 + (QuotientAddGroup.mk (Δ_plus (ι₁ w)).1, QuotientAddGroup.mk (Δ_plus (ι₁ w)).2) =
          (g'₁_slab (ι₁ w)).2) →
      IsSBGBdryCellPlaneSpec M₁ ι₁ T_minus T_plus g'₁_slab bdryCellPlanes →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      ContinuousOn Φ_hat₁ M₁.carrier →
      (∀ w ∈ M₁.carrier, (QuotientAddGroup.mk (Φ_hat₁ w).1, (Φ_hat₁ w).2) = Φ₁₁' (ι₁ w)) →
      (∀ γ : ℝ → (Fin M₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₁ (γ t)).2) →
        IsZHNullhomotopicLoopIn M₁.carrier γ) →
      ∃ δ_target : ℝ,
        0 < δ_target ∧
        ∀ (M₁_ext : ZHCombMan3)
          (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (T'_minus T'_plus S_mid₁ : Set (Fin M₁_ext.n → ℝ)),
          IsSBGOuterMeshSpec W₁₁ M₁ M₁_ext t₀ ι₁ ι₁_ext T_minus T_plus T'_minus T'_plus S_mid₁
            r₂ r_mid δ_target bdryCellPlanes →
          ∃ (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
            (H₁ : ℝ × (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2),
            ContinuousOn φ₁ M₁_ext.carrier ∧
            ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) ∧
            (∀ w ∈ M₁_ext.carrier,
              (QuotientAddGroup.mk (H₁ (0, w)).1, (H₁ (0, w)).2) = Φ₁₁' (ι₁_ext w) ∧
              H₁ (1, w) = φ₁ w) ∧
            (∀ w ∈ T'_minus,
              (φ₁ w).1 = -(1 / 8 : ℝ) ∧
              (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) ∧
            (∀ w ∈ T'_plus,
              (φ₁ w).1 = (1 / 8 : ℝ) ∧
              (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) ∧
            (∀ w ∈ M₁_ext.carrier,
              ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → φ₁ w = (0, 0)) ∧
            (∀ t ∈ M₁_ext.tets,
              ∃ A_t : R3 →ᵃ[ℝ] R3,
                (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_t u - A_t v‖ < 1 / 16) ∧
                ∀ u ∈ stdTetSet3,
                  let y := A_t u
                  φ₁ (zhStdTetEmbed M₁_ext.n t u) =
                    (y 0, (QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2)))) ∧
            (∀ γ : ℝ → (Fin M₁_ext.n → ℝ),
              ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
              γ 0 = γ 1 →
              Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
              IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (γ t)).2) →
              IsZHNullhomotopicLoopIn M₁_ext.carrier γ) :=
by
  classical
  letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  intro W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁ g'₁_slab Δ_minus Δ_plus Φ₁₁' Φ_hat₁
    r₂ r₃ r_mid α_gap bdryCellPlanes
    hMan_W ht₀ _hMan_M1 hInj_ι1 _hX1_sub_W hM1_sub_W hDisj_M1
    hCl_Tm hCl_Tp _hCl_Bin1 hDisj_TmTp _hDisj_TmBin _hDisj_TpBin hBdry_M1 _hInter_X1M1
    hr₂_gt hr₂_lt_r₃ hr₃_lt_mid hmid_lt_gap hα_gap_lt
    hCollar_in_M1 hDisj_Tpm_gap
    _hCont_g'1 hImg_g'1_Tm hImg_g'1_Tp
    hCont_Δm hΔm_eq hCont_Δp hΔp_eq hBdryPlaneSpec
    hCont_Φ11' hCont_Φhat1 hΦhat1_eq hLoopRefl1

  have hcov_circle : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    hcov_circle.continuous

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro α _ f₀ f₁ f₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hContOn_mkR3 : ∀ {α : Type} [TopologicalSpace α] {S : Set α} {f₀ f₁ f₂ : α → ℝ},
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) S := by
    intro α _ S f₀ f₁ f₂ h0 h1 h2
    rw [continuousOn_iff_continuous_domRestrict] at h0 h1 h2 ⊢
    exact hCont_mkR3 h0 h1 h2

  
  have hCl_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsClosed (zhSimplexCarrier n s) := by
    intro n s
    have hEq : zhSimplexCarrier n s =
        (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
        {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
        (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
      ext w
      simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      tauto
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter
      (isClosed_iInter fun i => ?_)
    by_cases hi : i ∈ s
    · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
      rw [hUniv]; exact isClosed_univ
    · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const

  have hConv_simp : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
    intro n s x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hComp_carr : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hComp_simp : ∀ s : Finset (Fin K.n), IsCompact (zhSimplexCarrier K.n s) := by
      intro s
      have hComp_box : IsCompact (Set.univ.pi (fun _ : Fin K.n => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      refine IsCompact.of_isClosed_subset hComp_box (hCl_simp K.n s) ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      rw [← hw.2.1]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    have hEq_carr : K.carrier =
        ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact K.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K z ⟨f, hf_bdry, hzf⟩
    have hlen_pos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; decide
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_mem, hzf.1, hzf.2.1, fun i hi => hzf.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hEq_tetEmb : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n),
      zhStdTetEmbed n t = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t.1 (1 : ℝ) +
        u 0 • Pi.single t.2.1 (1 : ℝ) +
        u 1 • Pi.single t.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t.2.2.2 (1 : ℝ) := by
    intro n t; funext u; simp [zhStdTetEmbed, zhTetBaryComb]

  have hCont_tetEmb : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n),
      Continuous (zhStdTetEmbed n t) := by
    intro n t
    rw [hEq_tetEmb n t]
    exact (((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const) |>.add
      ((hCont_coord 2).smul continuous_const)

  have hTetEmb_aff : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u₁ u₂ : R3) (a b : ℝ),
      a + b = 1 →
      zhStdTetEmbed n t (a • u₁ + b • u₂) =
        a • zhStdTetEmbed n t u₁ + b • zhStdTetEmbed n t u₂ := by
    intro n t u₁ u₂ a b hab
    rw [hEq_tetEmb n t]
    funext x
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have h0 : 1 - (a * u₁ 0 + b * u₂ 0) - (a * u₁ 1 + b * u₂ 1) - (a * u₁ 2 + b * u₂ 2) =
        a * (1 - u₁ 0 - u₁ 1 - u₁ 2) + b * (1 - u₂ 0 - u₂ 1 - u₂ 2) := by linarith
    rw [h0]
    ring

  have hEmb_vert4 : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (j : Fin 4),
      zhStdTetEmbed n t (sbgStdTetVert4 j) =
        Pi.single (![t.1, t.2.1, t.2.2.1, t.2.2.2] j) (1 : ℝ) := by
    intro n t j
    fin_cases j <;>
    · funext x
      simp [sbgStdTetVert4, zhStdTetEmbed, zhTetBaryComb, BraidClosure.mkR3]

  have hVert0_zero : sbgStdTetVert4 0 = (0 : R3) := by
    ext i; fin_cases i <;> simp [sbgStdTetVert4, BraidClosure.mkR3]

  have hVert_mem_std : ∀ j : Fin 4, sbgStdTetVert4 j ∈ stdTetSet3 := by
    intro j
    fin_cases j <;> simp [sbgStdTetVert4, stdTetSet3, BraidClosure.mkR3]

  have hTetProps : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2) ∧
      (∀ u : R3, fc1scTetReadout t (zhStdTetEmbed n t u) = u) ∧
      (∀ u ∈ stdTetSet3, zhStdTetEmbed n t u ∈ zhSimplexCarrier n (zhTetFinset t)) ∧
      (∀ w ∈ zhSimplexCarrier n (zhTetFinset t),
        w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 ∧
        w = zhStdTetEmbed n t (fc1scTetReadout t w) ∧
        fc1scTetReadout t w ∈ stdTetSet3) := by
    intro n t hCard
    let v₀ := t.1; let v₁ := t.2.1; let v₂ := t.2.2.1; let v₃ := t.2.2.2
    have hCard3_le : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)).card ≤ 3 := by
      intro a b c
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (by simp))))
    have hv01 : v₀ ≠ v₁ := by
      intro h
      have hsub : zhTetFinset t ⊆ {v₁, v₂, v₃} := by
        intro x hx; simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃); omega
    have hv02 : v₀ ≠ v₂ := by
      intro h
      have hsub : zhTetFinset t ⊆ {v₁, v₂, v₃} := by
        intro x hx; simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃); omega
    have hv03 : v₀ ≠ v₃ := by
      intro h
      have hsub : zhTetFinset t ⊆ {v₁, v₂, v₃} := by
        intro x hx; simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃); omega
    have hv12 : v₁ ≠ v₂ := by
      intro h
      have hsub : zhTetFinset t ⊆ {v₀, v₂, v₃} := by
        intro x hx; simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₂ v₃); omega
    have hv13 : v₁ ≠ v₃ := by
      intro h
      have hsub : zhTetFinset t ⊆ {v₀, v₂, v₃} := by
        intro x hx; simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₂ v₃); omega
    have hv23 : v₂ ≠ v₃ := by
      intro h
      have hsub : zhTetFinset t ⊆ {v₀, v₁, v₃} := by
        intro x hx; simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inr rfl)
      have := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₁ v₃); omega
    have hEmb_v0 : ∀ u : R3, zhStdTetEmbed n t u v₀ = 1 - u 0 - u 1 - u 2 := fun u => by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
        hv01, hv02, hv03, Ne.symm hv01, Ne.symm hv02, Ne.symm hv03]
    have hEmb_v1 : ∀ u : R3, zhStdTetEmbed n t u v₁ = u 0 := fun u => by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
        hv01, hv12, hv13, Ne.symm hv01, Ne.symm hv12, Ne.symm hv13]
    have hEmb_v2 : ∀ u : R3, zhStdTetEmbed n t u v₂ = u 1 := fun u => by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
        hv02, hv12, hv23, Ne.symm hv02, Ne.symm hv12, Ne.symm hv23]
    have hEmb_v3 : ∀ u : R3, zhStdTetEmbed n t u v₃ = u 2 := fun u => by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
        hv03, hv13, hv23, Ne.symm hv03, Ne.symm hv13, Ne.symm hv23]
    have hEmb_out : ∀ u : R3, ∀ i : Fin n, i ∉ zhTetFinset t → zhStdTetEmbed n t u i = 0 := by
      intro u i hi
      have hi0 : i ≠ v₀ := fun h => hi (by simp [zhTetFinset, v₀, h])
      have hi1 : i ≠ v₁ := fun h => hi (by simp [zhTetFinset, v₁, h])
      have hi2 : i ≠ v₂ := fun h => hi (by simp [zhTetFinset, v₂, h])
      have hi3 : i ≠ v₃ := fun h => hi (by simp [zhTetFinset, v₃, h])
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃, hi0, hi1, hi2, hi3]
    refine ⟨⟨hv01, hv02, hv03, hv12, hv13, hv23⟩, ?_, ?_, ?_⟩
    · intro u
      ext i
      fin_cases i
      · change (BraidClosure.mkR3 (zhStdTetEmbed n t u v₁) _ _) 0 = u 0
        rw [hmk0, hEmb_v1]
      · change (BraidClosure.mkR3 _ (zhStdTetEmbed n t u v₂) _) 1 = u 1
        rw [hmk1, hEmb_v2]
      · change (BraidClosure.mkR3 _ _ (zhStdTetEmbed n t u v₃)) 2 = u 2
        rw [hmk2, hEmb_v3]
    · rintro u ⟨hu0, hu1, hu2, hus⟩
      refine ⟨?_, ?_, fun i hi => hEmb_out u i hi⟩
      · intro i
        by_cases h : i ∈ zhTetFinset t
        · simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl
          · rw [hEmb_v0]; linarith
          · rw [hEmb_v1]; exact hu0
          · rw [hEmb_v2]; exact hu1
          · rw [hEmb_v3]; exact hu2
        · rw [hEmb_out u i h]
      · have hSingleSum : ∀ j : Fin n,
            ∑ x : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) x = 1 := fun j => by simp
        have hEq_fn : zhStdTetEmbed n t u =
            (1 - u 0 - u 1 - u 2) • (Pi.single t.1 (1 : ℝ) : Fin n → ℝ) +
            u 0 • (Pi.single t.2.1 (1 : ℝ) : Fin n → ℝ) +
            u 1 • (Pi.single t.2.2.1 (1 : ℝ) : Fin n → ℝ) +
            u 2 • (Pi.single t.2.2.2 (1 : ℝ) : Fin n → ℝ) := by
          funext x; simp [zhStdTetEmbed, zhTetBaryComb]
        rw [hEq_fn]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingleSum]
        ring
    · intro w hw
      have hsum_t : ∑ i ∈ zhTetFinset t, w i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ (zhTetFinset t)) (fun i _ hi => hw.2.2 i hi),
          hw.2.1]
      have hmem0 : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin n)) := by simp [hv01, hv02, hv03]
      have hmem1 : v₁ ∉ ({v₂, v₃} : Finset (Fin n)) := by simp [hv12, hv13]
      have hmem2 : v₂ ∉ ({v₃} : Finset (Fin n)) := by simp [hv23]
      have hsum4 : w v₀ + w v₁ + w v₂ + w v₃ = 1 := by
        change ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin n)), w i = 1 at hsum_t
        rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
          Finset.sum_singleton] at hsum_t
        linarith
      have hπ0 : (fc1scTetReadout t w) 0 = w v₁ := rfl
      have hπ1 : (fc1scTetReadout t w) 1 = w v₂ := rfl
      have hπ2 : (fc1scTetReadout t w) 2 = w v₃ := rfl
      refine ⟨hsum4, ?_, ?_⟩
      · ext i
        by_cases hi : i ∈ zhTetFinset t
        · simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl
          · rw [hEmb_v0, hπ0, hπ1, hπ2]; linarith
          · rw [hEmb_v1, hπ0]
          · rw [hEmb_v2, hπ1]
          · rw [hEmb_v3, hπ2]
        · rw [hw.2.2 i hi, hEmb_out _ i hi]
      · refine ⟨by rw [hπ0]; exact hw.1 v₁, by rw [hπ1]; exact hw.1 v₂,
          by rw [hπ2]; exact hw.1 v₃, ?_⟩
        rw [hπ0, hπ1, hπ2]; linarith [hw.1 v₀]

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hCl_cube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_cube1 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
        intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    have hCl_tet : IsClosed stdTetSet3 :=
      (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine IsCompact.of_isClosed_subset hCompCube1 hCl_tet ?_
    rintro u ⟨hu0, hu1, hu2, hus⟩
    refine hFin3 ?_ ?_ ?_ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hConv_stdTet : Convex ℝ stdTetSet3 := by
    rintro x ⟨hx0, hx1, hx2, hxs⟩ y ⟨hy0, hy1, hy2, hys⟩ a b ha hb hab
    simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    calc (a * x 0 + b * y 0) + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
        = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)
      _ = 1 := by linarith

  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {S : Set E},
      Convex ℝ S → ∀ {x y z : E}, x ∈ S → y ∈ S → z ∈ S →
      ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a • x + b • y + c • z ∈ S := by
    intro E _ _ S hS x y z hx hy hz a b c ha hb hc habc
    by_cases hbc : b + c = 0
    · have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha1 : a = 1 := by linarith
      simpa [ha1, hb0, hc0] using hx
    · have hbc_pos : 0 < b + c := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      have hyz : (b / (b + c)) • y + (c / (b + c)) • z ∈ S :=
        hS hy hz (div_nonneg hb (le_of_lt hbc_pos)) (div_nonneg hc (le_of_lt hbc_pos))
          (by rw [← add_div, div_self hbc])
      have heq : a • x + b • y + c • z =
          a • x + (b + c) • ((b / (b + c)) • y + (c / (b + c)) • z) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc,
          add_assoc]
      rw [heq]
      exact hS hx hyz ha (le_of_lt hbc_pos) (by linarith)

  
  have hLiftConvex : ∀ (S : Set R3), Convex ℝ S → ∀ (u_base : R3), u_base ∈ S →
      ∀ (q : R3 → AddCircle (1 : ℝ)), ContinuousOn q S →
      ∃ L : R3 → ℝ, ContinuousOn L S ∧
        ∀ u ∈ S, (QuotientAddGroup.mk (L u) : AddCircle (1 : ℝ)) = q u := by
    intro S hConv u_base hu_base q hq
    obtain ⟨c₀, hc₀⟩ := QuotientAddGroup.mk_surjective (q u_base)
    let pathPt : unitInterval × ↥S → R3 :=
      fun p => (1 - (p.1 : ℝ)) • u_base + (p.1 : ℝ) • p.2.1
    have hPathMem : ∀ p : unitInterval × ↥S, pathPt p ∈ S := by
      rintro ⟨⟨t, ht0, ht1⟩, ⟨u, hu⟩⟩
      exact hConv hu_base hu (by linarith) ht0 (by ring)
    have hContPath : Continuous pathPt :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))
    let H_map : C(unitInterval × ↥S, AddCircle (1 : ℝ)) :=
      ⟨fun p => q (pathPt p), hq.comp_continuous hContPath hPathMem⟩
    let f₀_map : C(↥S, ℝ) := ContinuousMap.const ↥S c₀
    have hZero : ∀ x : ↥S, H_map (0, x) = QuotientAddGroup.mk (f₀_map x) := by
      intro x
      change q ((1 - ((0 : unitInterval) : ℝ)) • u_base + ((0 : unitInterval) : ℝ) • x.1) =
        (QuotientAddGroup.mk c₀ : AddCircle (1 : ℝ))
      simp [hc₀]
    let H_lift := hcov_circle.liftHomotopy H_map f₀_map hZero
    have hLifts := hcov_circle.liftHomotopy_lifts H_map f₀_map hZero
    let L : R3 → ℝ := fun u => if hu : u ∈ S then H_lift (1, ⟨u, hu⟩) else 0
    refine ⟨L, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : S.domRestrict L = fun x : ↥S => H_lift (1, x) := by
        funext ⟨u, hu⟩
        simp only [Set.domRestrict, L, hu, ↓reduceDIte]
      rw [hEq]
      exact H_lift.continuous.comp (continuous_const.prodMk continuous_id)
    · intro u hu
      simp only [L, hu, ↓reduceDIte]
      have h1 : (QuotientAddGroup.mk (H_lift (1, ⟨u, hu⟩)) : AddCircle (1 : ℝ)) =
          H_map (1, ⟨u, hu⟩) := congr_fun hLifts (1, ⟨u, hu⟩)
      rw [h1]
      change q ((1 - ((1 : unitInterval) : ℝ)) • u_base + ((1 : unitInterval) : ℝ) • u) = q u
      simp

  
  have hLiftUniqueConst : ∀ {Y : Type} [TopologicalSpace Y] (C : Set Y),
      IsPreconnected C → ∀ (x₀ : Y), x₀ ∈ C → ∀ (g₁ g₂ : Y → ℝ),
      ContinuousOn g₁ C → ContinuousOn g₂ C →
      (∀ x ∈ C,
        (QuotientAddGroup.mk (g₁ x) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (g₂ x)) →
      ∀ x ∈ C, g₁ x = g₂ x + (g₁ x₀ - g₂ x₀) := by
    intro Y _ C hPre x₀ hx₀ g₁ g₂ hg₁ hg₂ hProj
    have : PreconnectedSpace ↥C := isPreconnected_iff_preconnectedSpace.mp hPre
    let G₁ : ↥C → ℝ := C.domRestrict g₁
    let G₂ : ↥C → ℝ := fun z => g₂ z.1 + (g₁ x₀ - g₂ x₀)
    have hCont₁ : Continuous G₁ := continuousOn_iff_continuous_domRestrict.mp hg₁
    have hCont₂ : Continuous G₂ :=
      (continuousOn_iff_continuous_domRestrict.mp hg₂).add continuous_const
    have hComp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ G₁ =
        QuotientAddGroup.mk ∘ G₂ := by
      funext ⟨z, hz⟩
      change (QuotientAddGroup.mk (g₁ z) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (g₂ z + (g₁ x₀ - g₂ x₀))
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, hProj z hz, hProj x₀ hx₀,
        sub_self, add_zero]
    have hEqFun := hcov_circle.eq_of_comp_eq hCont₁ hCont₂ hComp ⟨x₀, hx₀⟩
      (by dsimp [G₁, G₂, Set.domRestrict]; ring)
    intro x hx
    exact congr_fun hEqFun ⟨x, hx⟩

  
  
  
  have hCard_t0 : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
  obtain ⟨⟨hv01, hv02, hv03, hv12, hv13, hv23⟩, hπ_t0_emb, hEmb_t0_mem, hSimp_t0⟩ :=
    hTetProps t₀ hCard_t0
  let π_t0 : (Fin W₁₁.n → ℝ) →ₗ[ℝ] R3 := fc1scTetReadout t₀
  let σ_t0 : (Fin W₁₁.n → ℝ) → ℝ := fc1scTetMinCoord t₀
  have hCont_πt0 : Continuous π_t0 := π_t0.continuous_of_finiteDimensional
  have hCont_σt0 : Continuous σ_t0 :=
    (((continuous_apply t₀.1).min (continuous_apply t₀.2.1)).min
      ((continuous_apply t₀.2.2.1).min (continuous_apply t₀.2.2.2)))
  have hCont_emb_t0 : Continuous (zhStdTetEmbed W₁₁.n t₀) := hCont_tetEmb W₁₁.n t₀
  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    intro u₁ u₂ h
    rw [← hπ_t0_emb u₁, ← hπ_t0_emb u₂, h]

  have hσ_emb : ∀ u : R3,
      σ_t0 (zhStdTetEmbed W₁₁.n t₀ u) =
        min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) := by
    intro u
    change min (min (zhStdTetEmbed W₁₁.n t₀ u t₀.1) (zhStdTetEmbed W₁₁.n t₀ u t₀.2.1))
      (min (zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.1) (zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.2)) = _
    have h0 : zhStdTetEmbed W₁₁.n t₀ u t₀.1 = 1 - u 0 - u 1 - u 2 := by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        hv01, hv02, hv03, Ne.symm hv01, Ne.symm hv02, Ne.symm hv03]
    have h1 : zhStdTetEmbed W₁₁.n t₀ u t₀.2.1 = u 0 := by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        hv01, hv12, hv13, Ne.symm hv01, Ne.symm hv12, Ne.symm hv13]
    have h2 : zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.1 = u 1 := by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        hv02, hv12, hv23, Ne.symm hv02, Ne.symm hv12, Ne.symm hv23]
    have h3 : zhStdTetEmbed W₁₁.n t₀ u t₀.2.2.2 = u 2 := by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        hv03, hv13, hv23, Ne.symm hv03, Ne.symm hv13, Ne.symm hv23]
    rw [h0, h1, h2, h3]

  have hUnique_t0 : ∀ z ∈ W₁₁.carrier, 0 < σ_t0 z →
      z ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro z ⟨t', ht', hzt'⟩ hpos
    have hpos01 : 0 < min (z t₀.1) (z t₀.2.1) := lt_of_lt_of_le hpos (min_le_left _ _)
    have hpos23 : 0 < min (z t₀.2.2.1) (z t₀.2.2.2) := lt_of_lt_of_le hpos (min_le_right _ _)
    have hz0 : 0 < z t₀.1 := lt_of_lt_of_le hpos01 (min_le_left _ _)
    have hz1 : 0 < z t₀.2.1 := lt_of_lt_of_le hpos01 (min_le_right _ _)
    have hz2 : 0 < z t₀.2.2.1 := lt_of_lt_of_le hpos23 (min_le_left _ _)
    have hz3 : 0 < z t₀.2.2.2 := lt_of_lt_of_le hpos23 (min_le_right _ _)
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t' := by
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      by_contra hni
      have hzero := hzt'.2.2 x hni
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
    have hCard_t' : (zhTetFinset t').card = 4 := hMan_W.2.2.1 t' ht'
    have hEq_set : zhTetFinset t₀ = zhTetFinset t' :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rwa [hEq_set]

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ (1 - α) / 4 ≤ σ_t0 (zhStdTetEmbed W₁₁.n t₀ u) := by
    intro α hα0 _hα1 u
    rw [hσ_emb]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      have hu_i : ∀ i : Fin 3,
          ((1 - α) • wtBary3 + α • v) i = (1 - α) * (1 / 4) + α * v i := by
        refine hFin3 ?_ ?_ ?_ <;>
          simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      rw [hu_i 0, hu_i 1, hu_i 2]
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith
    · intro hle
      have hle01 := le_trans hle (min_le_left _ _)
      have hle23 := le_trans hle (min_le_right _ _)
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := le_trans hle01 (min_le_left _ _)
      have h1 : (1 - α) / 4 ≤ u 0 := le_trans hle01 (min_le_right _ _)
      have h2 : (1 - α) / 4 ≤ u 1 := le_trans hle23 (min_le_left _ _)
      have h3 : (1 - α) / 4 ≤ u 2 := le_trans hle23 (min_le_right _ _)
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0), ?_⟩
        dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_le_one hα0]; linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ (1 - α) / 4 < σ_t0 (zhStdTetEmbed W₁₁.n t₀ u) := by
    intro α hα0 _hα1 u
    rw [hσ_emb]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      have hu_i : ∀ i : Fin 3,
          ((1 - α) • wtBary3 + α • v) i = (1 - α) * (1 / 4) + α * v i := by
        refine hFin3 ?_ ?_ ?_ <;>
          simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      rw [hu_i 0, hu_i 1, hu_i 2]
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> nlinarith
    · intro hlt
      have hlt01 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hlt23 := lt_of_lt_of_le hlt (min_le_right _ _)
      have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := lt_of_lt_of_le hlt01 (min_le_left _ _)
      have h1 : (1 - α) / 4 < u 0 := lt_of_lt_of_le hlt01 (min_le_right _ _)
      have h2 : (1 - α) / 4 < u 1 := lt_of_lt_of_le hlt23 (min_le_left _ _)
      have h3 : (1 - α) / 4 < u 2 := lt_of_lt_of_le hlt23 (min_le_right _ _)
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_pos (by linarith) hα0, div_pos (by linarith) hα0,
          div_pos (by linarith) hα0, ?_⟩
        dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_lt_one hα0]; linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hCarr_closedHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α ↔ (1 - α) / 4 ≤ σ_t0 z := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hClosedHom_iff hα0 hα1 u).mp hu
    · intro hle
      have hpos : 0 < σ_t0 z := lt_of_lt_of_le (by linarith) hle
      obtain ⟨_, hz_eq, _⟩ := hSimp_t0 z (hUnique_t0 z hz hpos)
      refine ⟨π_t0 z, ?_, hz_eq.symm⟩
      rw [hClosedHom_iff hα0 hα1, ← hz_eq]
      exact hle

  have hCarr_openHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α ↔ (1 - α) / 4 < σ_t0 z := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hOpenHom_iff hα0 hα1 u).mp hu
    · intro hlt
      have hpos : 0 < σ_t0 z := lt_trans (by linarith) hlt
      obtain ⟨_, hz_eq, _⟩ := hSimp_t0 z (hUnique_t0 z hz hpos)
      refine ⟨π_t0 z, ?_, hz_eq.symm⟩
      rw [hOpenHom_iff hα0 hα1, ← hz_eq]
      exact hlt

  have hHomMono : ∀ {α β : ℝ}, 0 < α → α ≤ β → β < 1 →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hαβ hβ u hu
    rw [hClosedHom_iff (lt_of_lt_of_le hα hαβ) hβ]
    exact le_trans (by linarith) ((hClosedHom_iff hα (lt_of_le_of_lt hαβ hβ) u).mp hu)

  have hHomSubStd : ∀ {α : ℝ}, 0 < α → α < 1 → wtClosedHomTet α ⊆ stdTetSet3 := by
    intro α hα0 hα1 u hu
    have hle := (hClosedHom_iff hα0 hα1 u).mp hu
    rw [hσ_emb] at hle
    have hle01 := le_trans hle (min_le_left _ _)
    have hle23 := le_trans hle (min_le_right _ _)
    have h0 := le_trans hle01 (min_le_left _ _)
    have h1 := le_trans hle01 (min_le_right _ _)
    have h2 := le_trans hle23 (min_le_left _ _)
    have h3 := le_trans hle23 (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  
  let Y_ext : Set (Fin W₁₁.n → ℝ) :=
    (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂)
  have hCont_ι1 : Continuous ι₁ := ι₁.continuous_of_finiteDimensional
  have hComp_imgM1 : IsCompact (ι₁ '' M₁.carrier) := (hComp_carr M₁).image hCont_ι1
  have hYext_eq : Y_ext = (ι₁ '' M₁.carrier) ∩ {z | σ_t0 z ≤ (1 - r₂) / 4} := by
    ext z
    simp only [Y_ext, Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hzM, hnot⟩
      rw [hCarr_openHom_iff (by linarith) (by linarith) z (hM1_sub_W hzM)] at hnot
      exact ⟨hzM, not_lt.mp hnot⟩
    · rintro ⟨hzM, hle⟩
      refine ⟨hzM, ?_⟩
      rw [hCarr_openHom_iff (by linarith) (by linarith) z (hM1_sub_W hzM)]
      linarith
  have hComp_Yext : IsCompact Y_ext := by
    rw [hYext_eq]
    exact hComp_imgM1.inter_right (isClosed_le hCont_σt0 continuous_const)
  have hYext_sub_M1 : Y_ext ⊆ ι₁ '' M₁.carrier := Set.diff_subset
  have hYext_sub_W : Y_ext ⊆ W₁₁.carrier := hYext_sub_M1.trans hM1_sub_W

  haveI : CompactSpace ↥M₁.carrier := isCompact_iff_compactSpace.mp (hComp_carr M₁)
  let e_ι1 : ↥M₁.carrier ≃ ↥(ι₁ '' M₁.carrier) :=
    Equiv.ofBijective
      (fun w => ⟨ι₁ w.1, Set.mem_image_of_mem ι₁ w.2⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (hInj_ι1 w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
  have hCont_eι1 : Continuous ⇑e_ι1 :=
    (hCont_ι1.comp continuous_subtype_val).subtype_mk _
  have hCont_eι1_symm : Continuous ⇑e_ι1.symm :=
    hCont_eι1.continuous_symm_of_equiv_compact_to_t2
  let ι₁_inv : (Fin W₁₁.n → ℝ) → (Fin M₁.n → ℝ) := fun z =>
    if hz : z ∈ ι₁ '' M₁.carrier then (e_ι1.symm ⟨z, hz⟩).1 else 0
  have hCont_ι1inv : ContinuousOn ι₁_inv (ι₁ '' M₁.carrier) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : (ι₁ '' M₁.carrier).domRestrict ι₁_inv =
        fun z : ↥(ι₁ '' M₁.carrier) => (e_ι1.symm z).1 := by
      funext ⟨z, hz⟩; simp only [Set.domRestrict, ι₁_inv, hz, ↓reduceDIte]
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eι1_symm
  have hMaps_ι1inv : Set.MapsTo ι₁_inv (ι₁ '' M₁.carrier) M₁.carrier := by
    intro z hz; simp only [ι₁_inv, hz, ↓reduceDIte]; exact (e_ι1.symm ⟨z, hz⟩).2
  have hLeft_ι1 : ∀ w ∈ M₁.carrier, ι₁_inv (ι₁ w) = w := by
    intro w hw
    have hz : ι₁ w ∈ ι₁ '' M₁.carrier := Set.mem_image_of_mem ι₁ hw
    simp only [ι₁_inv, hz, ↓reduceDIte]
    exact congrArg Subtype.val (e_ι1.symm_apply_apply ⟨w, hw⟩)
  have hRight_ι1 : ∀ z ∈ ι₁ '' M₁.carrier, ι₁ (ι₁_inv z) = z := by
    intro z hz
    simp only [ι₁_inv, hz, ↓reduceDIte]
    exact congrArg Subtype.val (e_ι1.apply_symm_apply ⟨z, hz⟩)

  let f₀ : (Fin W₁₁.n → ℝ) → ℝ × wtTorus2 := fun z => Φ_hat₁ (ι₁_inv z)
  have hCont_f0 : ContinuousOn f₀ (ι₁ '' M₁.carrier) :=
    hCont_Φhat1.comp hCont_ι1inv hMaps_ι1inv
  have hf0_proj : ∀ z ∈ ι₁ '' M₁.carrier,
      (QuotientAddGroup.mk (f₀ z).1, (f₀ z).2) = Φ₁₁' z := by
    intro z hz
    dsimp only [f₀]
    rw [hΦhat1_eq (ι₁_inv z) (hMaps_ι1inv hz), hRight_ι1 z hz]

  
  let r₄ : ℝ := (r_mid + α_gap) / 2
  have hr₄_gt : r_mid < r₄ := by dsimp [r₄]; linarith
  have hr₄_lt : r₄ < α_gap := by dsimp [r₄]; linarith
  have hr₄_pos : 0 < r₄ := by linarith
  have hr₄_lt1 : r₄ < 1 := by linarith

  have hConv_hom_r4 : Convex ℝ (wtClosedHomTet r₄) := by
    intro x hx y hy a b ha hb hab
    rw [hClosedHom_iff hr₄_pos hr₄_lt1, hσ_emb] at hx hy ⊢
    have hx01 := le_trans hx (min_le_left _ _)
    have hx23 := le_trans hx (min_le_right _ _)
    have hx0 := le_trans hx01 (min_le_left _ _)
    have hx1 := le_trans hx01 (min_le_right _ _)
    have hx2 := le_trans hx23 (min_le_left _ _)
    have hx3 := le_trans hx23 (min_le_right _ _)
    have hy01 := le_trans hy (min_le_left _ _)
    have hy23 := le_trans hy (min_le_right _ _)
    have hy0 := le_trans hy01 (min_le_left _ _)
    have hy1 := le_trans hy01 (min_le_right _ _)
    have hy2 := le_trans hy23 (min_le_left _ _)
    have hy3 := le_trans hy23 (min_le_right _ _)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · calc (1 - r₄) / 4 = (a + b) * ((1 - r₄) / 4) := by rw [hab, one_mul]
        _ = a * ((1 - r₄) / 4) + b * ((1 - r₄) / 4) := by ring
        _ ≤ a * (1 - x 0 - x 1 - x 2) + b * (1 - y 0 - y 1 - y 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hx0 ha) (mul_le_mul_of_nonneg_left hy0 hb)
        _ = 1 - (a * x 0 + b * y 0) - (a * x 1 + b * y 1) - (a * x 2 + b * y 2) := by linarith
    · calc (1 - r₄) / 4 = (a + b) * ((1 - r₄) / 4) := by rw [hab, one_mul]
        _ = a * ((1 - r₄) / 4) + b * ((1 - r₄) / 4) := by ring
        _ ≤ a * x 0 + b * y 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
    · calc (1 - r₄) / 4 = (a + b) * ((1 - r₄) / 4) := by rw [hab, one_mul]
        _ = a * ((1 - r₄) / 4) + b * ((1 - r₄) / 4) := by ring
        _ ≤ a * x 1 + b * y 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
    · calc (1 - r₄) / 4 = (a + b) * ((1 - r₄) / 4) := by rw [hab, one_mul]
        _ = a * ((1 - r₄) / 4) + b * ((1 - r₄) / 4) := by ring
        _ ≤ a * x 2 + b * y 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hx3 ha) (mul_le_mul_of_nonneg_left hy3 hb)

  have hBary_in_r4 : wtBary3 ∈ wtClosedHomTet r₄ := by
    rw [hClosedHom_iff hr₄_pos hr₄_lt1, hσ_emb]
    have hb0 : wtBary3 0 = 1 / 4 := rfl
    have hb1 : wtBary3 1 = 1 / 4 := rfl
    have hb2 : wtBary3 2 = 1 / 4 := rfl
    rw [hb0, hb1, hb2]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith

  have hMaps_r4_W : Set.MapsTo (zhStdTetEmbed W₁₁.n t₀) (wtClosedHomTet r₄) W₁₁.carrier := by
    intro u hu
    exact ⟨t₀, ht₀, hEmb_t0_mem u (hHomSubStd hr₄_pos hr₄_lt1 hu)⟩

  have hCont_qshell : ContinuousOn
      (fun u : R3 => (Φ₁₁' (zhStdTetEmbed W₁₁.n t₀ u)).2) (wtClosedHomTet r₄) :=
    continuous_snd.comp_continuousOn
      (hCont_Φ11'.comp hCont_emb_t0.continuousOn hMaps_r4_W)

  obtain ⟨Lshell₁, hCont_Ls1, hProj_Ls1⟩ := hLiftConvex (wtClosedHomTet r₄) hConv_hom_r4
    wtBary3 hBary_in_r4 (fun u => (Φ₁₁' (zhStdTetEmbed W₁₁.n t₀ u)).2.1)
    (continuous_fst.comp_continuousOn hCont_qshell)
  obtain ⟨Lshell₂, hCont_Ls2, hProj_Ls2⟩ := hLiftConvex (wtClosedHomTet r₄) hConv_hom_r4
    wtBary3 hBary_in_r4 (fun u => (Φ₁₁' (zhStdTetEmbed W₁₁.n t₀ u)).2.2)
    (continuous_snd.comp_continuousOn hCont_qshell)

  
  have hTm_sub_M1 : T_minus ⊆ M₁.carrier := fun w hw =>
    hBdry_sub_carr M₁ (hBdry_M1 ▸ Or.inl (Or.inl hw))
  have hTp_sub_M1 : T_plus ⊆ M₁.carrier := fun w hw =>
    hBdry_sub_carr M₁ (hBdry_M1 ▸ Or.inl (Or.inr hw))

  let K_minus : Set (Fin W₁₁.n → ℝ) := ι₁ '' T_minus
  let K_plus : Set (Fin W₁₁.n → ℝ) := ι₁ '' T_plus
  let K_shell : Set (Fin W₁₁.n → ℝ) :=
    zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₄ \ wtOpenHomTet r₂)

  have hCl_Km : IsClosed K_minus :=
    (((hComp_carr M₁).of_isClosed_subset hCl_Tm hTm_sub_M1).image hCont_ι1).isClosed
  have hCl_Kp : IsClosed K_plus :=
    (((hComp_carr M₁).of_isClosed_subset hCl_Tp hTp_sub_M1).image hCont_ι1).isClosed
  have hCl_Ksh : IsClosed K_shell := by
    have hCl_r4 : IsClosed (wtClosedHomTet r₄) := by
      have hEq : wtClosedHomTet r₄ =
          {u : R3 | (1 - r₄) / 4 ≤ σ_t0 (zhStdTetEmbed W₁₁.n t₀ u)} := by
        ext u; exact hClosedHom_iff hr₄_pos hr₄_lt1 u
      rw [hEq]
      exact isClosed_le continuous_const (hCont_σt0.comp hCont_emb_t0)
    have hComp_r4 : IsCompact (wtClosedHomTet r₄) :=
      hComp_stdTet.of_isClosed_subset hCl_r4 (hHomSubStd hr₄_pos hr₄_lt1)
    have hOp_r2 : IsOpen (wtOpenHomTet r₂) := by
      have hEq : wtOpenHomTet r₂ =
          {u : R3 | (1 - r₂) / 4 < σ_t0 (zhStdTetEmbed W₁₁.n t₀ u)} := by
        ext u; exact hOpenHom_iff (by linarith) (by linarith) u
      rw [hEq]
      exact isOpen_lt continuous_const (hCont_σt0.comp hCont_emb_t0)
    exact ((hComp_r4.diff hOp_r2).image hCont_emb_t0).isClosed

  have hDisj_KmKp : Disjoint K_minus K_plus := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
    have hw_eq : w₁ = w₂ := hInj_ι1 (hTm_sub_M1 hw₁) (hTp_sub_M1 hw₂) hEq.symm
    exact Set.disjoint_left.mp hDisj_TmTp hw₁ (hw_eq ▸ hw₂)

  have hDisj_Kmp_Ksh : Disjoint (K_minus ∪ K_plus) K_shell := by
    have hEq_mp : K_minus ∪ K_plus = ι₁ '' (T_minus ∪ T_plus) := (Set.image_union _ _ _).symm
    rw [hEq_mp]
    refine hDisj_Tpm_gap.mono_right (Set.image_mono ?_)
    exact Set.diff_subset.trans (hHomMono hr₄_pos (le_of_lt hr₄_lt) (by linarith))

  have hOpenR2_sub_Gap : wtOpenHomTet r₂ ⊆ wtClosedHomTet α_gap := by
    intro u hu
    rw [hClosedHom_iff (by linarith) (by linarith)]
    exact le_of_lt (lt_trans (by linarith) ((hOpenHom_iff (by linarith) (by linarith) u).mp hu))

  have hKm_sub_Y : K_minus ⊆ Y_ext := by
    rintro z ⟨w, hw, rfl⟩
    refine ⟨Set.mem_image_of_mem ι₁ (hTm_sub_M1 hw), ?_⟩
    intro hmem
    exact Set.disjoint_left.mp hDisj_Tpm_gap
      (Set.mem_image_of_mem ι₁ (Or.inl hw))
      (Set.image_mono hOpenR2_sub_Gap hmem)

  have hKp_sub_Y : K_plus ⊆ Y_ext := by
    rintro z ⟨w, hw, rfl⟩
    refine ⟨Set.mem_image_of_mem ι₁ (hTp_sub_M1 hw), ?_⟩
    intro hmem
    exact Set.disjoint_left.mp hDisj_Tpm_gap
      (Set.mem_image_of_mem ι₁ (Or.inr hw))
      (Set.image_mono hOpenR2_sub_Gap hmem)

  have hKsh_sub_Y : K_shell ⊆ Y_ext := by
    rintro z ⟨u, ⟨hu_r4, hu_nr2⟩, rfl⟩
    have hu_gap : u ∈ wtClosedHomTet α_gap :=
      hHomMono hr₄_pos (le_of_lt hr₄_lt) (by linarith) hu_r4
    have hu_n14 : u ∉ wtOpenHomTet (1 / 4) := by
      intro hu14
      apply hu_nr2
      rw [hOpenHom_iff (by linarith) (by linarith)]
      exact lt_trans (by linarith) ((hOpenHom_iff (by norm_num) (by norm_num) u).mp hu14)
    refine ⟨hCollar_in_M1 ⟨u, ⟨hu_gap, hu_n14⟩, rfl⟩, ?_⟩
    rintro ⟨u', hu'_r2, hEq⟩
    exact hu_nr2 (hInj_tetEmb hEq ▸ hu'_r2)

  
  let Δ_bdry : (Fin W₁₁.n → ℝ) → R3 := fun z =>
    if z ∈ K_minus then
      BraidClosure.mkR3 (-(1 / 8 : ℝ) - (f₀ z).1) (Δ_minus z).1 (Δ_minus z).2
    else if z ∈ K_plus then
      BraidClosure.mkR3 ((1 / 8 : ℝ) - (f₀ z).1) (Δ_plus z).1 (Δ_plus z).2
    else if z ∈ K_shell then
      BraidClosure.mkR3 (-(f₀ z).1) (-(Lshell₁ (π_t0 z))) (-(Lshell₂ (π_t0 z)))
    else 0

  let K_union : Set (Fin W₁₁.n → ℝ) := (K_minus ∪ K_plus) ∪ K_shell
  have hCl_Kun : IsClosed K_union := (hCl_Km.union hCl_Kp).union hCl_Ksh

  have hCont_Δbdry : ContinuousOn Δ_bdry K_union := by
    refine ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed ?_ ?_ hCl_Km hCl_Kp) ?_
      (hCl_Km.union hCl_Kp) hCl_Ksh
    · refine (hContOn_mkR3
        ((continuousOn_const : ContinuousOn (fun _ => -(1 / 8 : ℝ)) K_minus).sub
          (continuous_fst.comp_continuousOn (hCont_f0.mono (hKm_sub_Y.trans hYext_sub_M1))))
        (continuous_fst.comp_continuousOn hCont_Δm)
        (continuous_snd.comp_continuousOn hCont_Δm)).congr ?_
      intro z hz
      simp only [Δ_bdry, if_pos hz]
      rfl
    · refine (hContOn_mkR3
        ((continuousOn_const : ContinuousOn (fun _ => (1 / 8 : ℝ)) K_plus).sub
          (continuous_fst.comp_continuousOn (hCont_f0.mono (hKp_sub_Y.trans hYext_sub_M1))))
        (continuous_fst.comp_continuousOn hCont_Δp)
        (continuous_snd.comp_continuousOn hCont_Δp)).congr ?_
      intro z hz
      have hnm : z ∉ K_minus := Set.disjoint_right.mp hDisj_KmKp hz
      simp only [Δ_bdry, if_neg hnm, if_pos hz]
      rfl
    · have hMaps_π_Ksh : Set.MapsTo π_t0 K_shell (wtClosedHomTet r₄) := by
        rintro _ ⟨u, ⟨hu_r4, _⟩, rfl⟩
        change fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) ∈ wtClosedHomTet r₄
        rwa [hπ_t0_emb u]
      refine (hContOn_mkR3
        ((continuous_fst.comp_continuousOn (hCont_f0.mono (hKsh_sub_Y.trans hYext_sub_M1))).neg)
        ((hCont_Ls1.comp hCont_πt0.continuousOn hMaps_π_Ksh).neg)
        ((hCont_Ls2.comp hCont_πt0.continuousOn hMaps_π_Ksh).neg)).congr ?_
      intro z hz
      have hnmp : z ∉ K_minus ∪ K_plus := Set.disjoint_right.mp hDisj_Kmp_Ksh hz
      have hnm : z ∉ K_minus := fun h => hnmp (Or.inl h)
      have hnp : z ∉ K_plus := fun h => hnmp (Or.inr h)
      simp only [Δ_bdry, if_neg hnm, if_neg hnp, if_pos hz]
      rfl

  have hTietze1 : ∀ i : Fin 3,
      ∃ g : (Fin W₁₁.n → ℝ) → ℝ, Continuous g ∧ ∀ z ∈ K_union, g z = Δ_bdry z i := by
    intro i
    have hf_i : ContinuousOn (fun z => Δ_bdry z i) K_union :=
      (hCont_coord i).comp_continuousOn hCont_Δbdry
    let f_sub : C(↥K_union, ℝ) :=
      ⟨K_union.domRestrict (fun z => Δ_bdry z i),
       continuousOn_iff_continuous_domRestrict.mp hf_i⟩
    obtain ⟨g_map, hg_eq⟩ := ContinuousMap.exists_restrict_eq hCl_Kun f_sub
    exact ⟨g_map, g_map.continuous, fun z hz =>
      congr_arg (fun m : C(↥K_union, ℝ) => m ⟨z, hz⟩) hg_eq⟩

  obtain ⟨Δ₀, hCont_Δ0, hEq_Δ0⟩ := hTietze1 0
  obtain ⟨Δ₁, hCont_Δ1, hEq_Δ1⟩ := hTietze1 1
  obtain ⟨Δ₂, hCont_Δ2, hEq_Δ2⟩ := hTietze1 2
  let Δ_ext : (Fin W₁₁.n → ℝ) → R3 := fun z => BraidClosure.mkR3 (Δ₀ z) (Δ₁ z) (Δ₂ z)
  have hCont_Δext : Continuous Δ_ext := hCont_mkR3 hCont_Δ0 hCont_Δ1 hCont_Δ2
  have hΔext_eq : ∀ z ∈ K_union, Δ_ext z = Δ_bdry z := by
    intro z hz
    ext i
    fin_cases i
    · change Δ₀ z = Δ_bdry z 0; exact hEq_Δ0 z hz
    · change Δ₁ z = Δ_bdry z 1; exact hEq_Δ1 z hz
    · change Δ₂ z = Δ_bdry z 2; exact hEq_Δ2 z hz

  let H_cont : ℝ × (Fin W₁₁.n → ℝ) → ℝ × wtTorus2 := fun p =>
    ((f₀ p.2).1 + p.1 * (Δ_ext p.2) 0,
     ((f₀ p.2).2.1 + QuotientAddGroup.mk (p.1 * (Δ_ext p.2) 1),
      (f₀ p.2).2.2 + QuotientAddGroup.mk (p.1 * (Δ_ext p.2) 2)))
  let φ_cont : (Fin W₁₁.n → ℝ) → ℝ × wtTorus2 := fun z => H_cont (1, z)

  have hCont_Hcont : ContinuousOn H_cont (Set.Icc (0 : ℝ) 1 ×ˢ Y_ext) := by
    have hMaps2 : Set.MapsTo Prod.snd (Set.Icc (0 : ℝ) 1 ×ˢ Y_ext) (ι₁ '' M₁.carrier) :=
      fun _ hp => hYext_sub_M1 hp.2
    have hCont_f0_p : ContinuousOn (fun p : ℝ × (Fin W₁₁.n → ℝ) => f₀ p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Y_ext) :=
      hCont_f0.comp continuous_snd.continuousOn hMaps2
    refine ContinuousOn.prodMk
      ((continuous_fst.comp_continuousOn hCont_f0_p).add
        (continuous_fst.continuousOn.mul
          (((hCont_coord 0).comp (hCont_Δext.comp continuous_snd)).continuousOn)))
      (ContinuousOn.prodMk
        ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hCont_f0_p)).add
          (hCont_mk.comp (continuous_fst.mul
            ((hCont_coord 1).comp (hCont_Δext.comp continuous_snd)))).continuousOn)
        ((continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hCont_f0_p)).add
          (hCont_mk.comp (continuous_fst.mul
            ((hCont_coord 2).comp (hCont_Δext.comp continuous_snd)))).continuousOn))

  have hCont_φcont : ContinuousOn φ_cont Y_ext :=
    hCont_Hcont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨⟨by norm_num, by norm_num⟩, hz⟩)

  have hHcont_zero : ∀ z ∈ Y_ext,
      (QuotientAddGroup.mk (H_cont (0, z)).1, (H_cont (0, z)).2) = Φ₁₁' z := by
    intro z hz
    have h0eq : H_cont (0, z) = f₀ z := by
      dsimp only [H_cont]
      rw [zero_mul, zero_mul, zero_mul, add_zero, QuotientAddGroup.mk_zero, add_zero, add_zero]
    rw [h0eq]
    exact hf0_proj z (hYext_sub_M1 hz)

  have hφcont_Km : ∀ z ∈ K_minus,
      (φ_cont z).1 = -(1 / 8 : ℝ) ∧
      (QuotientAddGroup.mk (φ_cont z).1, (φ_cont z).2) = g'₁_slab z := by
    rintro z ⟨w, hw, rfl⟩
    have hzK : ι₁ w ∈ K_minus := Set.mem_image_of_mem ι₁ hw
    have hzKun : ι₁ w ∈ K_union := Or.inl (Or.inl hzK)
    have hΔz : Δ_ext (ι₁ w) =
        BraidClosure.mkR3 (-(1 / 8 : ℝ) - (f₀ (ι₁ w)).1) (Δ_minus (ι₁ w)).1 (Δ_minus (ι₁ w)).2 := by
      rw [hΔext_eq (ι₁ w) hzKun]; simp only [Δ_bdry, if_pos hzK]
    have hf0_w : f₀ (ι₁ w) = Φ_hat₁ w := by
      dsimp only [f₀]; rw [hLeft_ι1 w (hTm_sub_M1 hw)]
    have h1 : (φ_cont (ι₁ w)).1 = -(1 / 8 : ℝ) := by
      dsimp only [φ_cont, H_cont]
      rw [hΔz, hmk0]; ring
    have h2 : (φ_cont (ι₁ w)).2 = (g'₁_slab (ι₁ w)).2 := by
      dsimp only [φ_cont, H_cont]
      rw [hΔz, hmk1, hmk2, one_mul, one_mul, hf0_w]
      exact hΔm_eq w hw
    have hg1_mem : g'₁_slab (ι₁ w) ∈
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} := by
      rw [← hImg_g'1_Tm]; exact Set.mem_image_of_mem g'₁_slab hzK
    rcases hg1_mem with ⟨x, ⟨_, hx0⟩, hx_eq⟩
    have hg1_fst : (g'₁_slab (ι₁ w)).1 = QuotientAddGroup.mk (-(1 / 8 : ℝ)) := by
      rw [← hx_eq]; dsimp only [torus3Proj]; rw [hx0]
    refine ⟨h1, Prod.ext ?_ h2⟩
    rw [h1, hg1_fst]

  have hφcont_Kp : ∀ z ∈ K_plus,
      (φ_cont z).1 = (1 / 8 : ℝ) ∧
      (QuotientAddGroup.mk (φ_cont z).1, (φ_cont z).2) = g'₁_slab z := by
    rintro z ⟨w, hw, rfl⟩
    have hzK : ι₁ w ∈ K_plus := Set.mem_image_of_mem ι₁ hw
    have hzKun : ι₁ w ∈ K_union := Or.inl (Or.inr hzK)
    have hnm : ι₁ w ∉ K_minus := Set.disjoint_right.mp hDisj_KmKp hzK
    have hΔz : Δ_ext (ι₁ w) =
        BraidClosure.mkR3 ((1 / 8 : ℝ) - (f₀ (ι₁ w)).1) (Δ_plus (ι₁ w)).1 (Δ_plus (ι₁ w)).2 := by
      rw [hΔext_eq (ι₁ w) hzKun]; simp only [Δ_bdry, if_neg hnm, if_pos hzK]
    have hf0_w : f₀ (ι₁ w) = Φ_hat₁ w := by
      dsimp only [f₀]; rw [hLeft_ι1 w (hTp_sub_M1 hw)]
    have h1 : (φ_cont (ι₁ w)).1 = (1 / 8 : ℝ) := by
      dsimp only [φ_cont, H_cont]
      rw [hΔz, hmk0]; ring
    have h2 : (φ_cont (ι₁ w)).2 = (g'₁_slab (ι₁ w)).2 := by
      dsimp only [φ_cont, H_cont]
      rw [hΔz, hmk1, hmk2, one_mul, one_mul, hf0_w]
      exact hΔp_eq w hw
    have hg1_mem : g'₁_slab (ι₁ w) ∈
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} := by
      rw [← hImg_g'1_Tp]; exact Set.mem_image_of_mem g'₁_slab hzK
    rcases hg1_mem with ⟨x, ⟨_, hx0⟩, hx_eq⟩
    have hg1_fst : (g'₁_slab (ι₁ w)).1 = QuotientAddGroup.mk (1 / 8 : ℝ) := by
      rw [← hx_eq]; dsimp only [torus3Proj]; rw [hx0]
    refine ⟨h1, Prod.ext ?_ h2⟩
    rw [h1, hg1_fst]

  have hφcont_mid : ∀ z ∈ Y_ext,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid → φ_cont z = (0, 0) := by
    rintro z hzY ⟨u, hu_mid, rfl⟩
    have hu_r4 : u ∈ wtClosedHomTet r₄ :=
      hHomMono (by linarith) (le_of_lt hr₄_gt) hr₄_lt1 hu_mid
    have hu_nr2 : u ∉ wtOpenHomTet r₂ := fun hr2 => hzY.2 ⟨u, hr2, rfl⟩
    have hzKsh : zhStdTetEmbed W₁₁.n t₀ u ∈ K_shell := ⟨u, ⟨hu_r4, hu_nr2⟩, rfl⟩
    have hzKun : zhStdTetEmbed W₁₁.n t₀ u ∈ K_union := Or.inr hzKsh
    have hnmp : zhStdTetEmbed W₁₁.n t₀ u ∉ K_minus ∪ K_plus :=
      Set.disjoint_right.mp hDisj_Kmp_Ksh hzKsh
    have hnm : zhStdTetEmbed W₁₁.n t₀ u ∉ K_minus := fun h => hnmp (Or.inl h)
    have hnp : zhStdTetEmbed W₁₁.n t₀ u ∉ K_plus := fun h => hnmp (Or.inr h)
    have hΔz : Δ_ext (zhStdTetEmbed W₁₁.n t₀ u) =
        BraidClosure.mkR3 (-(f₀ (zhStdTetEmbed W₁₁.n t₀ u)).1) (-(Lshell₁ u)) (-(Lshell₂ u)) := by
      rw [hΔext_eq _ hzKun]
      simp only [Δ_bdry, if_neg hnm, if_neg hnp, if_pos hzKsh]
      change BraidClosure.mkR3 _
        (-(Lshell₁ (fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u))))
        (-(Lshell₂ (fc1scTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u)))) = _
      rw [hπ_t0_emb u]
    have hf0_snd : (f₀ (zhStdTetEmbed W₁₁.n t₀ u)).2 = (Φ₁₁' (zhStdTetEmbed W₁₁.n t₀ u)).2 :=
      congrArg Prod.snd (hf0_proj _ hzY.1)
    ext
    · dsimp only [φ_cont, H_cont, Prod.fst_zero]
      rw [hΔz, hmk0]; ring
    · dsimp only [φ_cont, H_cont, Prod.snd_zero, Prod.fst_zero]
      rw [hΔz, hmk1, one_mul, QuotientAddGroup.mk_neg, hProj_Ls1 u hu_r4, hf0_snd, add_neg_cancel]
    · dsimp only [φ_cont, H_cont, Prod.snd_zero]
      rw [hΔz, hmk2, one_mul, QuotientAddGroup.mk_neg, hProj_Ls2 u hu_r4, hf0_snd, add_neg_cancel]

  
  let U₀ : Set (AddCircle (1 : ℝ)) := QuotientAddGroup.mk '' Set.Ioo (-(1 / 128 : ℝ)) (1 / 128)
  have hOpenU₀ : IsOpen U₀ := hcov_circle.isOpenMap _ isOpen_Ioo
  have h0_mem : (0 : AddCircle (1 : ℝ)) ∈ U₀ :=
    ⟨0, ⟨by norm_num, by norm_num⟩, QuotientAddGroup.mk_zero _⟩
  obtain ⟨ε₀, hε₀_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpenU₀ 0 h0_mem
  let ε_uc : ℝ := min (1 / 128) ε₀
  have hε_uc_pos : 0 < ε_uc := lt_min (by norm_num) hε₀_pos
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hComp_Yext.uniformContinuousOn_of_continuous hCont_φcont) ε_uc hε_uc_pos

  let δ_target : ℝ := min δ_uc ((r_mid - r₃) / 4)
  have hδ_target_pos : 0 < δ_target := lt_min hδ_uc_pos (by linarith)

  have hMod : ∀ z₁ ∈ Y_ext, ∀ z₂ ∈ Y_ext, ‖z₁ - z₂‖ < δ_target →
      |(φ_cont z₁).1 - (φ_cont z₂).1| < 1 / 128 ∧
      (φ_cont z₁).2.1 - (φ_cont z₂).2.1 ∈ U₀ ∧
      (φ_cont z₁).2.2 - (φ_cont z₂).2.2 ∈ U₀ ∧
      (z₁ ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ →
        z₂ ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) := by
    intro z₁ hz₁ z₂ hz₂ hnorm
    have hlt_uc : dist z₁ z₂ < δ_uc := by
      rw [dist_eq_norm]; exact lt_of_lt_of_le hnorm (min_le_left _ _)
    have hlt_rad : ‖z₁ - z₂‖ < (r_mid - r₃) / 4 :=
      lt_of_lt_of_le hnorm (min_le_right _ _)
    have hdist_out : dist (φ_cont z₁) (φ_cont z₂) < ε_uc := hδ_uc z₁ hz₁ z₂ hz₂ hlt_uc
    have hd1 : dist (φ_cont z₁).1 (φ_cont z₂).1 < 1 / 128 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist_out (min_le_left _ _))
    have hd2 : dist (φ_cont z₁).2.1 (φ_cont z₂).2.1 < ε₀ :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_of_lt_of_le hdist_out (min_le_right _ _))
    have hd3 : dist (φ_cont z₁).2.2 (φ_cont z₂).2.2 < ε₀ :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
        (lt_of_lt_of_le hdist_out (min_le_right _ _))
    refine ⟨by rwa [Real.dist_eq] at hd1, ?_, ?_, ?_⟩
    · apply hBall_sub
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hd2
    · apply hBall_sub
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact hd3
    · intro hz₁_r3
      rw [hCarr_closedHom_iff (by linarith) (by linarith) z₁ (hYext_sub_W hz₁)] at hz₁_r3
      rw [hCarr_closedHom_iff (by linarith) (by linarith) z₂ (hYext_sub_W hz₂)]
      have hle01 := le_trans hz₁_r3 (min_le_left _ _)
      have hle23 := le_trans hz₁_r3 (min_le_right _ _)
      have hz1_0 := le_trans hle01 (min_le_left _ _)
      have hz1_1 := le_trans hle01 (min_le_right _ _)
      have hz1_2 := le_trans hle23 (min_le_left _ _)
      have hz1_3 := le_trans hle23 (min_le_right _ _)
      have hd_v : ∀ v : Fin W₁₁.n, |z₁ v - z₂ v| < (r_mid - r₃) / 4 := by
        intro v
        have hle : ‖(z₁ - z₂) v‖ ≤ ‖z₁ - z₂‖ := norm_le_pi_norm (z₁ - z₂) v
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using lt_of_le_of_lt hle hlt_rad
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
      · linarith [hz1_0, (abs_lt.mp (hd_v t₀.1)).2]
      · linarith [hz1_1, (abs_lt.mp (hd_v t₀.2.1)).2]
      · linarith [hz1_2, (abs_lt.mp (hd_v t₀.2.2.1)).2]
      · linarith [hz1_3, (abs_lt.mp (hd_v t₀.2.2.2)).2]

  
  refine ⟨δ_target, hδ_target_pos, ?_⟩
  intro M₁_ext ι₁_ext T'_minus T'_plus S_mid₁ hOuterMesh

  rcases hOuterMesh with ⟨_hTets_ne, _hNodup_ext, hCard_ext, hInj_ι1ext, hImg_M1ext,
    hCl_T'm, hCl_T'p, hCl_Smid1, hDisj_T'mT'p, hDisj_T'mS1, hDisj_T'pS1,
    hBdry_M1ext, hImg_T'm, hImg_T'p, hTetDichot⟩

  
  
  
  have hCont_ι1ext : Continuous ι₁_ext := ι₁_ext.continuous_of_finiteDimensional
  have hMaps_ι1ext_Y : Set.MapsTo ι₁_ext M₁_ext.carrier Y_ext := by
    intro w hw; dsimp only [Y_ext]; rw [← hImg_M1ext]; exact Set.mem_image_of_mem ι₁_ext hw

  have hZt_mem_Y : ∀ t ∈ M₁_ext.tets, ∀ u ∈ stdTetSet3,
      ι₁_ext (zhStdTetEmbed M₁_ext.n t u) ∈ Y_ext := by
    intro t ht u hu
    apply hMaps_ι1ext_Y
    exact ⟨t, ht, (hTetProps t (hCard_ext t ht)).2.2.1 u hu⟩

  let Prop_mid : (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n) → Prop :=
    fun t => ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t) ⊆
      zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid

  have hZero_in_std : (0 : R3) ∈ stdTetSet3 := by
    simp [stdTetSet3]

  have hEx_ftilde : ∀ t : Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n,
      t ∈ M₁_ext.tets →
      ∃ f_t : R3 → R3,
        (Prop_mid t → f_t = fun _ => 0) ∧
        ContinuousOn f_t stdTetSet3 ∧
        (∀ u ∈ stdTetSet3,
          (f_t u) 0 = (φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).1 ∧
          (QuotientAddGroup.mk ((f_t u) 1), QuotientAddGroup.mk ((f_t u) 2)) =
            (φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).2) ∧
        (∀ u ∈ stdTetSet3, ∀ i : Fin 3, |(f_t u) i - (f_t 0) i| < 1 / 128) := by
    intro t ht
    by_cases hmid : Prop_mid t
    · refine ⟨fun _ => 0, fun _ => rfl, continuousOn_const, ?_, ?_⟩
      · intro u hu
        have hw_mem : zhStdTetEmbed M₁_ext.n t u ∈
            zhSimplexCarrier M₁_ext.n (zhTetFinset t) :=
          (hTetProps t (hCard_ext t ht)).2.2.1 u hu
        have hz_mid : ι₁_ext (zhStdTetEmbed M₁_ext.n t u) ∈
            zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid :=
          hmid (Set.mem_image_of_mem ι₁_ext hw_mem)
        have hφ0 : φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u)) = (0, 0) :=
          hφcont_mid _ (hZt_mem_Y t ht u hu) hz_mid
        rw [hφ0]
        simp [QuotientAddGroup.mk_zero]
      · intro u _ i
        simp
    · rcases hTetDichot t ht with hmid' | ⟨hDiam_t, _⟩
      · exact False.elim (hmid hmid')
      · let z_t : R3 → (Fin W₁₁.n → ℝ) := fun u => ι₁_ext (zhStdTetEmbed M₁_ext.n t u)
        have hCont_zt : Continuous z_t := hCont_ι1ext.comp (hCont_tetEmb M₁_ext.n t)
        have hCont_φzt : ContinuousOn (fun u => φ_cont (z_t u)) stdTetSet3 :=
          hCont_φcont.comp hCont_zt.continuousOn (hZt_mem_Y t ht)
        obtain ⟨Lt₁, hCont_Lt1, hProj_Lt1⟩ := hLiftConvex stdTetSet3 hConv_stdTet 0 hZero_in_std
          (fun u => (φ_cont (z_t u)).2.1)
          (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hCont_φzt))
        obtain ⟨Lt₂, hCont_Lt2, hProj_Lt2⟩ := hLiftConvex stdTetSet3 hConv_stdTet 0 hZero_in_std
          (fun u => (φ_cont (z_t u)).2.2)
          (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hCont_φzt))
        let f_t : R3 → R3 := fun u => BraidClosure.mkR3 (φ_cont (z_t u)).1 (Lt₁ u) (Lt₂ u)
        have hCont_ft : ContinuousOn f_t stdTetSet3 :=
          hContOn_mkR3 (continuous_fst.comp_continuousOn hCont_φzt) hCont_Lt1 hCont_Lt2
        have hOsc_coord : ∀ (L_k : R3 → ℝ),
            ContinuousOn L_k stdTetSet3 →
            (∀ u ∈ stdTetSet3,
              L_k u - L_k 0 ≠ 1 / 128 ∧ L_k u - L_k 0 ≠ -(1 / 128 : ℝ)) →
            ∀ u ∈ stdTetSet3, |L_k u - L_k 0| < 1 / 128 := by
          intro L_k hCont_Lk hNoHit u hu
          let h_diff : R3 → ℝ := fun v => L_k v - L_k 0
          have hCont_hd : ContinuousOn h_diff stdTetSet3 := hCont_Lk.sub continuousOn_const
          let S_img : Set ℝ := h_diff '' stdTetSet3
          have hPre_img : IsPreconnected S_img :=
            hConv_stdTet.isPreconnected.image h_diff hCont_hd
          let U_in : Set ℝ := Set.Ioo (-(1 / 128 : ℝ)) (1 / 128)
          let U_out : Set ℝ := Set.Iio (-(1 / 128 : ℝ)) ∪ Set.Ioi (1 / 128)
          have hOpen_in : IsOpen U_in := isOpen_Ioo
          have hOpen_out : IsOpen U_out := isOpen_Iio.union isOpen_Ioi
          have hDisj_io : Disjoint U_in U_out := by
            refine Set.disjoint_left.mpr ?_
            rintro x (⟨hx1, hx2⟩ : -(1 / 128 : ℝ) < x ∧ x < 1 / 128) (hx_lt | hx_gt)
            · change x < -(1 / 128 : ℝ) at hx_lt; linarith
            · change (1 / 128 : ℝ) < x at hx_gt; linarith
          have hSub_io : S_img ⊆ U_in ∪ U_out := by
            rintro _ ⟨v, hv, rfl⟩
            obtain ⟨hne_pos, hne_neg⟩ := hNoHit v hv
            rcases lt_trichotomy (h_diff v) (-(1 / 128 : ℝ)) with hlt | heq | hgt
            · exact Or.inr (Or.inl hlt)
            · exact False.elim (hne_neg heq)
            · rcases lt_trichotomy (h_diff v) (1 / 128) with hlt2 | heq2 | hgt2
              · exact Or.inl ⟨hgt, hlt2⟩
              · exact False.elim (hne_pos heq2)
              · exact Or.inr (Or.inr hgt2)
          have hNon_io : (S_img ∩ U_in).Nonempty :=
            ⟨0, ⟨0, hZero_in_std, sub_self _⟩, by norm_num, by norm_num⟩
          have hSub_in : S_img ⊆ U_in :=
            hPre_img.subset_left_of_subset_union hOpen_in hOpen_out hDisj_io hSub_io hNon_io
          have hu_in : h_diff u ∈ U_in := hSub_in (Set.mem_image_of_mem h_diff hu)
          exact abs_lt.mpr hu_in
        have hNoHit_from_U0 : ∀ (h : ℝ),
            QuotientAddGroup.mk h ∈ U₀ → h ≠ 1 / 128 ∧ h ≠ -(1 / 128 : ℝ) := by
          rintro h ⟨r, ⟨hr1, hr2⟩, hr_eq⟩
          have hzero : ((h - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
            rw [show ((h - r : ℝ) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (h - r) from rfl,
              QuotientAddGroup.mk_sub, hr_eq, sub_self]
          obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
          rw [zsmul_one] at hm
          constructor <;> intro hh <;> subst hh
          · have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
            have hm_lt : (m : ℝ) < (1 : ℝ) := by linarith
            have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
            have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
            have hm0 : m = 0 := by omega
            rw [hm0] at hm; linarith
          · have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
            have hm_lt : (m : ℝ) < (1 : ℝ) := by linarith
            have hm1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
            have hm2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
            have hm0 : m = 0 := by omega
            rw [hm0] at hm; linarith
        refine ⟨f_t, fun h => False.elim (hmid h), hCont_ft, ?_, ?_⟩
        · intro u hu
          refine ⟨rfl, Prod.ext ?_ ?_⟩
          · dsimp only [f_t]; rw [hmk1, hProj_Lt1 u hu]
          · dsimp only [f_t]; rw [hmk2, hProj_Lt2 u hu]
        · intro u hu
          have hMod_u0 := hMod (z_t u) (hZt_mem_Y t ht u hu) (z_t 0)
            (hZt_mem_Y t ht 0 hZero_in_std) (hDiam_t u hu 0 hZero_in_std)
          refine hFin3 ?_ ?_ ?_
          · dsimp only [f_t]; rw [hmk0, hmk0]; exact hMod_u0.1
          · dsimp only [f_t]; rw [hmk1, hmk1]
            refine hOsc_coord Lt₁ hCont_Lt1 (fun v hv => ?_) u hu
            apply hNoHit_from_U0
            rw [QuotientAddGroup.mk_sub, hProj_Lt1 v hv, hProj_Lt1 0 hZero_in_std]
            exact (hMod (z_t v) (hZt_mem_Y t ht v hv) (z_t 0)
              (hZt_mem_Y t ht 0 hZero_in_std) (hDiam_t v hv 0 hZero_in_std)).2.1
          · dsimp only [f_t]; rw [hmk2, hmk2]
            refine hOsc_coord Lt₂ hCont_Lt2 (fun v hv => ?_) u hu
            apply hNoHit_from_U0
            rw [QuotientAddGroup.mk_sub, hProj_Lt2 v hv, hProj_Lt2 0 hZero_in_std]
            exact (hMod (z_t v) (hZt_mem_Y t ht v hv) (z_t 0)
              (hZt_mem_Y t ht 0 hZero_in_std) (hDiam_t v hv 0 hZero_in_std)).2.2.1

  let f_tilde : (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n) → R3 → R3 :=
    fun t => if ht : t ∈ M₁_ext.tets then Classical.choose (hEx_ftilde t ht) else fun _ => 0

  have hFtilde_spec : ∀ t (ht : t ∈ M₁_ext.tets),
      (Prop_mid t → f_tilde t = fun _ => 0) ∧
      ContinuousOn (f_tilde t) stdTetSet3 ∧
      (∀ u ∈ stdTetSet3,
        (f_tilde t u) 0 = (φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).1 ∧
        (QuotientAddGroup.mk ((f_tilde t u) 1), QuotientAddGroup.mk ((f_tilde t u) 2)) =
          (φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).2) ∧
      (∀ u ∈ stdTetSet3, ∀ i : Fin 3, |(f_tilde t u) i - (f_tilde t 0) i| < 1 / 128) := by
    intro t ht
    have hEq : f_tilde t = Classical.choose (hEx_ftilde t ht) := by
      simp only [f_tilde, ht, ↓reduceDIte]
    rw [hEq]
    exact Classical.choose_spec (hEx_ftilde t ht)

  
  let r3CoordLin : Fin 3 → (R3 →ₗ[ℝ] ℝ) := fun i =>
    { toFun := fun u => u i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

  let A_of : (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n) → (R3 →ᵃ[ℝ] R3) :=
    fun t =>
      let P0 := f_tilde t (sbgStdTetVert4 0)
      let P1 := f_tilde t (sbgStdTetVert4 1)
      let P2 := f_tilde t (sbgStdTetVert4 2)
      let P3 := f_tilde t (sbgStdTetVert4 3)
      (((r3CoordLin 0).smulRight (P1 - P0) +
        (r3CoordLin 1).smulRight (P2 - P0) +
        (r3CoordLin 2).smulRight (P3 - P0)).toAffineMap) +
        AffineMap.const ℝ R3 P0

  have hAof_eval : ∀ t (u : R3),
      A_of t u =
        (1 - u 0 - u 1 - u 2) • f_tilde t (sbgStdTetVert4 0) +
        u 0 • f_tilde t (sbgStdTetVert4 1) +
        u 1 • f_tilde t (sbgStdTetVert4 2) +
        u 2 • f_tilde t (sbgStdTetVert4 3) := by
    intro t u
    ext i
    change ((u 0 • (f_tilde t (sbgStdTetVert4 1) - f_tilde t (sbgStdTetVert4 0)) +
      u 1 • (f_tilde t (sbgStdTetVert4 2) - f_tilde t (sbgStdTetVert4 0)) +
      u 2 • (f_tilde t (sbgStdTetVert4 3) - f_tilde t (sbgStdTetVert4 0))) +
      f_tilde t (sbgStdTetVert4 0)) i = _
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hAof_diam : ∀ t ∈ M₁_ext.tets,
      ∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_of t u - A_of t v‖ < 1 / 16 := by
    intro t ht u hu v hv
    have hOsc := (hFtilde_spec t ht).2.2.2
    have hNorm_ft : ∀ x ∈ stdTetSet3, ‖f_tilde t x - f_tilde t 0‖ < 1 / 64 := by
      intro x hx
      have hsq0 : |(f_tilde t x) 0 - (f_tilde t 0) 0| ^ 2 < (1 / 128 : ℝ) ^ 2 := by
        have h := hOsc x hx 0
        have h1 := abs_nonneg ((f_tilde t x) 0 - (f_tilde t 0) 0)
        nlinarith
      have hsq1 : |(f_tilde t x) 1 - (f_tilde t 0) 1| ^ 2 < (1 / 128 : ℝ) ^ 2 := by
        have h := hOsc x hx 1
        have h1 := abs_nonneg ((f_tilde t x) 1 - (f_tilde t 0) 1)
        nlinarith
      have hsq2 : |(f_tilde t x) 2 - (f_tilde t 0) 2| ^ 2 < (1 / 128 : ℝ) ^ 2 := by
        have h := hOsc x hx 2
        have h1 := abs_nonneg ((f_tilde t x) 2 - (f_tilde t 0) 2)
        nlinarith
      have hnorm_sq : ‖f_tilde t x - f_tilde t 0‖ ^ 2 =
          ∑ i : Fin 3, ‖(f_tilde t x - f_tilde t 0).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (f_tilde t x - f_tilde t 0)
      rw [Fin.sum_univ_three] at hnorm_sq
      have he0 : ‖(f_tilde t x - f_tilde t 0).ofLp 0‖ ^ 2 =
          |(f_tilde t x) 0 - (f_tilde t 0) 0| ^ 2 := by simp [Real.norm_eq_abs]
      have he1 : ‖(f_tilde t x - f_tilde t 0).ofLp 1‖ ^ 2 =
          |(f_tilde t x) 1 - (f_tilde t 0) 1| ^ 2 := by simp [Real.norm_eq_abs]
      have he2 : ‖(f_tilde t x - f_tilde t 0).ofLp 2‖ ^ 2 =
          |(f_tilde t x) 2 - (f_tilde t 0) 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hnn := norm_nonneg (f_tilde t x - f_tilde t 0)
      nlinarith
    let P0 := f_tilde t (sbgStdTetVert4 0)
    have hP0_eq : P0 = f_tilde t 0 := by dsimp [P0]; rw [hVert0_zero]
    have hNorm_A : ∀ x ∈ stdTetSet3, ‖A_of t x - P0‖ < 1 / 32 := by
      rintro x ⟨hx0, hx1, hx2, hxs⟩
      have hsub : A_of t x - P0 =
          x 0 • (f_tilde t (sbgStdTetVert4 1) - P0) +
          x 1 • (f_tilde t (sbgStdTetVert4 2) - P0) +
          x 2 • (f_tilde t (sbgStdTetVert4 3) - P0) := by
        ext i
        rw [hAof_eval]
        simp only [P0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hsub]
      have hd1 : ‖f_tilde t (sbgStdTetVert4 1) - P0‖ < 1 / 64 := by
        rw [hP0_eq]; exact hNorm_ft _ (hVert_mem_std 1)
      have hd2 : ‖f_tilde t (sbgStdTetVert4 2) - P0‖ < 1 / 64 := by
        rw [hP0_eq]; exact hNorm_ft _ (hVert_mem_std 2)
      have hd3 : ‖f_tilde t (sbgStdTetVert4 3) - P0‖ < 1 / 64 := by
        rw [hP0_eq]; exact hNorm_ft _ (hVert_mem_std 3)
      calc ‖x 0 • (f_tilde t (sbgStdTetVert4 1) - P0) +
              x 1 • (f_tilde t (sbgStdTetVert4 2) - P0) +
              x 2 • (f_tilde t (sbgStdTetVert4 3) - P0)‖
          ≤ ‖x 0 • (f_tilde t (sbgStdTetVert4 1) - P0) +
              x 1 • (f_tilde t (sbgStdTetVert4 2) - P0)‖ +
            ‖x 2 • (f_tilde t (sbgStdTetVert4 3) - P0)‖ := norm_add_le _ _
        _ ≤ ‖x 0 • (f_tilde t (sbgStdTetVert4 1) - P0)‖ +
            ‖x 1 • (f_tilde t (sbgStdTetVert4 2) - P0)‖ +
            ‖x 2 • (f_tilde t (sbgStdTetVert4 3) - P0)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ = x 0 * ‖f_tilde t (sbgStdTetVert4 1) - P0‖ +
            x 1 * ‖f_tilde t (sbgStdTetVert4 2) - P0‖ +
            x 2 * ‖f_tilde t (sbgStdTetVert4 3) - P0‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hx0,
                Real.norm_of_nonneg hx1, Real.norm_of_nonneg hx2]
        _ ≤ x 0 * (1 / 64) + x 1 * (1 / 64) + x 2 * (1 / 64) :=
              add_le_add
                (add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hd1) hx0)
                  (mul_le_mul_of_nonneg_left (le_of_lt hd2) hx1))
                (mul_le_mul_of_nonneg_left (le_of_lt hd3) hx2)
        _ < 1 / 32 := by linarith
    have heq_uv : A_of t u - A_of t v = (A_of t u - P0) - (A_of t v - P0) := by abel
    rw [heq_uv]
    calc ‖(A_of t u - P0) - (A_of t v - P0)‖
        ≤ ‖A_of t u - P0‖ + ‖A_of t v - P0‖ := norm_sub_le _ _
      _ < 1 / 32 + 1 / 32 := add_lt_add (hNorm_A u hu) (hNorm_A v hv)
      _ = 1 / 16 := by norm_num

  
  let E_loc : (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n) →
      (Fin M₁_ext.n → ℝ) → R3 :=
    fun t w => A_of t (fc1scTetReadout t w) - f_tilde t (fc1scTetReadout t w)

  have hCont_Eloc : ∀ t ∈ M₁_ext.tets,
      ContinuousOn (E_loc t) (zhSimplexCarrier M₁_ext.n (zhTetFinset t)) := by
    intro t ht
    have hCont_πt : Continuous (fc1scTetReadout t) :=
      (fc1scTetReadout t).continuous_of_finiteDimensional
    have hMaps_πt : Set.MapsTo (fc1scTetReadout t)
        (zhSimplexCarrier M₁_ext.n (zhTetFinset t)) stdTetSet3 :=
      fun w hw => (hTetProps t (hCard_ext t ht)).2.2.2 w hw |>.2.2
    exact ((A_of t).continuous_of_finiteDimensional.comp hCont_πt).continuousOn.sub
      ((hFtilde_spec t ht).2.1.comp hCont_πt.continuousOn hMaps_πt)

  let Q_of : (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n) →
      Fin M₁_ext.n → R3 := fun t i =>
    if i = t.1 then f_tilde t (sbgStdTetVert4 0)
    else if i = t.2.1 then f_tilde t (sbgStdTetVert4 1)
    else if i = t.2.2.1 then f_tilde t (sbgStdTetVert4 2)
    else if i = t.2.2.2 then f_tilde t (sbgStdTetVert4 3)
    else 0

  have hQof_mem : ∀ t ∈ M₁_ext.tets, ∀ i ∈ zhTetFinset t,
      Q_of t i = f_tilde t (fc1scTetReadout t (Pi.single i (1 : ℝ))) := by
    intro t ht i hi
    obtain ⟨⟨hne01, hne02, hne03, hne12, hne13, hne23⟩, hπ_t, _, _⟩ :=
      hTetProps t (hCard_ext t ht)
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp only [Q_of, ↓reduceIte]
      have h0 := hEmb_vert4 t 0
      dsimp at h0
      rw [← h0, hπ_t]
    · simp only [Q_of, Ne.symm hne01, ↓reduceIte]
      have h1 := hEmb_vert4 t 1
      dsimp at h1
      rw [← h1, hπ_t]
    · simp only [Q_of, Ne.symm hne02, Ne.symm hne12, ↓reduceIte]
      have h2 := hEmb_vert4 t 2
      dsimp at h2
      rw [← h2, hπ_t]
    · simp only [Q_of, Ne.symm hne03, Ne.symm hne13, Ne.symm hne23, ↓reduceIte]
      have h3 := hEmb_vert4 t 3
      dsimp at h3
      rw [← h3, hπ_t]

  have hQof_sum : ∀ t ∈ M₁_ext.tets,
      ∀ w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t),
      (∑ i : Fin M₁_ext.n, w i • Q_of t i) = A_of t (fc1scTetReadout t w) := by
    intro t ht w hw
    obtain ⟨⟨hne01, hne02, hne03, hne12, hne13, hne23⟩, _, _, hSimp_t⟩ :=
      hTetProps t (hCard_ext t ht)
    obtain ⟨hsum4, _, _⟩ := hSimp_t w hw
    have hsub : (∑ i ∈ zhTetFinset t, w i • Q_of t i) =
        ∑ i : Fin M₁_ext.n, w i • Q_of t i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hw.2.2 i hi, zero_smul])
    rw [← hsub]
    have hmem0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M₁_ext.n)) := by
      simp [hne01, hne02, hne03]
    have hmem1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin M₁_ext.n)) := by
      simp [hne12, hne13]
    have hmem2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin M₁_ext.n)) := by
      simp [hne23]
    change ∑ i ∈ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M₁_ext.n)), w i • Q_of t i = _
    rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
      Finset.sum_singleton]
    have hQ0 : Q_of t t.1 = f_tilde t (sbgStdTetVert4 0) := by simp [Q_of]
    have hQ1 : Q_of t t.2.1 = f_tilde t (sbgStdTetVert4 1) := by simp [Q_of, Ne.symm hne01]
    have hQ2 : Q_of t t.2.2.1 = f_tilde t (sbgStdTetVert4 2) := by
      simp [Q_of, Ne.symm hne02, Ne.symm hne12]
    have hQ3 : Q_of t t.2.2.2 = f_tilde t (sbgStdTetVert4 3) := by
      simp [Q_of, Ne.symm hne03, Ne.symm hne13, Ne.symm hne23]
    rw [hQ0, hQ1, hQ2, hQ3, hAof_eval]
    have hπ0 : (fc1scTetReadout t w) 0 = w t.2.1 := rfl
    have hπ1 : (fc1scTetReadout t w) 1 = w t.2.2.1 := rfl
    have hπ2 : (fc1scTetReadout t w) 2 = w t.2.2.2 := rfl
    rw [hπ0, hπ1, hπ2, show 1 - w t.2.1 - w t.2.2.1 - w t.2.2.2 = w t.1 by linarith]
    abel

  have hEloc_overlap : ∀ t₁ ∈ M₁_ext.tets, ∀ t₂ ∈ M₁_ext.tets,
      ∀ w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁),
      w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t₂) →
      E_loc t₁ w = E_loc t₂ w := by
    intro t₁ ht₁ t₂ ht₂ w hw₁ hw₂
    let F_com : Finset (Fin M₁_ext.n) := zhTetFinset t₁ ∩ zhTetFinset t₂
    let C_com : Set (Fin M₁_ext.n → ℝ) := zhSimplexCarrier M₁_ext.n F_com
    have hPre_com : IsPreconnected C_com := (hConv_simp M₁_ext.n F_com).isPreconnected
    have hw_com : w ∈ C_com := by
      refine ⟨hw₁.1, hw₁.2.1, fun i hi => ?_⟩
      by_cases hi1 : i ∈ zhTetFinset t₁
      · have hi2 : i ∉ zhTetFinset t₂ := fun h2 => hi (Finset.mem_inter.mpr ⟨hi1, h2⟩)
        exact hw₂.2.2 i hi2
      · exact hw₁.2.2 i hi1
    have hSub1 : C_com ⊆ zhSimplexCarrier M₁_ext.n (zhTetFinset t₁) :=
      fun z hz => ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h => hi (Finset.mem_inter.mp h).1)⟩
    have hSub2 : C_com ⊆ zhSimplexCarrier M₁_ext.n (zhTetFinset t₂) :=
      fun z hz => ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h => hi (Finset.mem_inter.mp h).2)⟩
    let g₁ : (Fin M₁_ext.n → ℝ) → R3 := fun z => f_tilde t₁ (fc1scTetReadout t₁ z)
    let g₂ : (Fin M₁_ext.n → ℝ) → R3 := fun z => f_tilde t₂ (fc1scTetReadout t₂ z)
    have hCont_g1 : ContinuousOn g₁ C_com :=
      (hFtilde_spec t₁ ht₁).2.1.comp (fc1scTetReadout t₁).continuous_of_finiteDimensional.continuousOn
        (fun z hz => ((hTetProps t₁ (hCard_ext t₁ ht₁)).2.2.2 z (hSub1 hz)).2.2)
    have hCont_g2 : ContinuousOn g₂ C_com :=
      (hFtilde_spec t₂ ht₂).2.1.comp (fc1scTetReadout t₂).continuous_of_finiteDimensional.continuousOn
        (fun z hz => ((hTetProps t₂ (hCard_ext t₂ ht₂)).2.2.2 z (hSub2 hz)).2.2)
    have hg_lifts : ∀ z ∈ C_com,
        (g₁ z) 0 = (g₂ z) 0 ∧
        (QuotientAddGroup.mk ((g₁ z) 1) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk ((g₂ z) 1) ∧
        (QuotientAddGroup.mk ((g₁ z) 2) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk ((g₂ z) 2) := by
      intro z hz
      obtain ⟨_, hz1_eq, hu1_std⟩ := (hTetProps t₁ (hCard_ext t₁ ht₁)).2.2.2 z (hSub1 hz)
      obtain ⟨_, hz2_eq, hu2_std⟩ := (hTetProps t₂ (hCard_ext t₂ ht₂)).2.2.2 z (hSub2 hz)
      obtain ⟨hl1_0, hl1_12⟩ := (hFtilde_spec t₁ ht₁).2.2.1 _ hu1_std
      obtain ⟨hl2_0, hl2_12⟩ := (hFtilde_spec t₂ ht₂).2.2.1 _ hu2_std
      rw [← hz1_eq] at hl1_0 hl1_12
      rw [← hz2_eq] at hl2_0 hl2_12
      have h12_eq := hl1_12.trans hl2_12.symm
      exact ⟨hl1_0.trans hl2_0.symm, congrArg Prod.fst h12_eq, congrArg Prod.snd h12_eq⟩
    have hDiff_const : ∀ z ∈ C_com, g₁ z - g₂ z = g₁ w - g₂ w := by
      intro z hz
      have h1_const := hLiftUniqueConst C_com hPre_com w hw_com
        (fun x => (g₁ x) 1) (fun x => (g₂ x) 1)
        ((hCont_coord 1).comp_continuousOn hCont_g1)
        ((hCont_coord 1).comp_continuousOn hCont_g2)
        (fun x hx => (hg_lifts x hx).2.1) z hz
      have h2_const := hLiftUniqueConst C_com hPre_com w hw_com
        (fun x => (g₁ x) 2) (fun x => (g₂ x) 2)
        ((hCont_coord 2).comp_continuousOn hCont_g1)
        ((hCont_coord 2).comp_continuousOn hCont_g2)
        (fun x hx => (hg_lifts x hx).2.2) z hz
      have h0_z := (hg_lifts z hz).1
      have h0_w := (hg_lifts w hw_com).1
      ext k
      simp only [PiLp.sub_apply]
      fin_cases k
      · change (g₁ z) 0 - (g₂ z) 0 = (g₁ w) 0 - (g₂ w) 0
        linarith
      · change (g₁ z) 1 - (g₂ z) 1 = (g₁ w) 1 - (g₂ w) 1
        linarith
      · change (g₁ z) 2 - (g₂ z) 2 = (g₁ w) 2 - (g₂ w) 2
        linarith
    let c_vec : R3 := g₁ w - g₂ w
    have hTerm_eq : ∀ i : Fin M₁_ext.n,
        w i • (Q_of t₁ i - Q_of t₂ i) = w i • c_vec := by
      intro i
      by_cases hwi : w i = 0
      · rw [hwi, zero_smul, zero_smul]
      · have hi1 : i ∈ zhTetFinset t₁ := by
          by_contra hni; exact hwi (hw₁.2.2 i hni)
        have hi2 : i ∈ zhTetFinset t₂ := by
          by_contra hni; exact hwi (hw₂.2.2 i hni)
        have hi_com : i ∈ F_com := Finset.mem_inter.mpr ⟨hi1, hi2⟩
        have hSingle_com : (Pi.single i (1 : ℝ) : Fin M₁_ext.n → ℝ) ∈ C_com := by
          refine ⟨fun j => ?_, by simp, fun j hj => ?_⟩
          · by_cases hij : j = i <;> simp [Pi.single_apply, hij]
          · have hne : j ≠ i := fun h => hj (h ▸ hi_com)
            simp [Pi.single_apply, hne]
        rw [hQof_mem t₁ ht₁ i hi1, hQof_mem t₂ ht₂ i hi2]
        change w i • (g₁ (Pi.single i 1) - g₂ (Pi.single i 1)) = w i • c_vec
        rw [hDiff_const _ hSingle_com]
    have hA_diff : A_of t₁ (fc1scTetReadout t₁ w) - A_of t₂ (fc1scTetReadout t₂ w) = c_vec := by
      rw [← hQof_sum t₁ ht₁ w hw₁, ← hQof_sum t₂ ht₂ w hw₂, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub, hTerm_eq, ← Finset.sum_smul, hw₁.2.1, one_smul]
    dsimp only [E_loc, g₁, g₂, c_vec] at hA_diff ⊢
    exact sub_eq_sub_iff_sub_eq_sub.mp hA_diff

  
  let E_err : (Fin M₁_ext.n → ℝ) → R3 := fun w =>
    if h : ∃ t ∈ M₁_ext.tets, w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t) then
      E_loc (Classical.choose h) w
    else 0

  have hEerr_eq : ∀ t ∈ M₁_ext.tets,
      ∀ w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t), E_err w = E_loc t w := by
    intro t ht w hw
    have hex : ∃ t' ∈ M₁_ext.tets, w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t') := ⟨t, ht, hw⟩
    simp only [E_err, hex, ↓reduceDIte]
    obtain ⟨ht_ch, hw_ch⟩ := Classical.choose_spec hex
    exact hEloc_overlap (Classical.choose hex) ht_ch t ht w hw_ch hw

  have hCont_Eerr_list : ∀ L : List (Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n × Fin M₁_ext.n),
      (∀ t ∈ L, t ∈ M₁_ext.tets) →
      let S_L := {w : Fin M₁_ext.n → ℝ |
        ∃ t ∈ L, w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t)}
      IsClosed S_L ∧ ContinuousOn E_err S_L := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEmpty : {w : Fin M₁_ext.n → ℝ |
          ∃ t ∈ ([] : List _), w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t)} = ∅ := by
        ext w; simp
      dsimp only
      rw [hEmpty]
      exact ⟨isClosed_empty, continuousOn_empty _⟩
    | cons t rest ih =>
      intro hSubL
      have ht_mem : t ∈ M₁_ext.tets := hSubL t (List.mem_cons_self)
      obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun t' ht' => hSubL t' (List.mem_cons_of_mem t ht'))
      have hEq_union : {w : Fin M₁_ext.n → ℝ |
          ∃ t' ∈ t :: rest, w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t')} =
          zhSimplexCarrier M₁_ext.n (zhTetFinset t) ∪
          {w : Fin M₁_ext.n → ℝ |
            ∃ t' ∈ rest, w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t')} := by
        ext w; simp [List.mem_cons, or_and_right, exists_or]
      dsimp only
      rw [hEq_union]
      have hCl_head := hCl_simp M₁_ext.n (zhTetFinset t)
      refine ⟨hCl_head.union hCl_rest,
        ContinuousOn.union_of_isClosed ?_ hCont_rest hCl_head hCl_rest⟩
      exact (hCont_Eloc t ht_mem).congr (fun w hw => hEerr_eq t ht_mem w hw)

  obtain ⟨hCl_M1ext, hCont_Eerr⟩ := hCont_Eerr_list M₁_ext.tets (fun _ h => h)

  
  let H_err : ℝ × (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2 := fun p =>
    ((φ_cont (ι₁_ext p.2)).1 + p.1 * (E_err p.2) 0,
     ((φ_cont (ι₁_ext p.2)).2.1 + QuotientAddGroup.mk (p.1 * (E_err p.2) 1),
      (φ_cont (ι₁_ext p.2)).2.2 + QuotientAddGroup.mk (p.1 * (E_err p.2) 2)))
  let φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2 := fun w => H_err (1, w)

  have hCont_Herr : ContinuousOn H_err (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) := by
    have hCont_φ_p : ContinuousOn (fun p : ℝ × (Fin M₁_ext.n → ℝ) => φ_cont (ι₁_ext p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) :=
      hCont_φcont.comp (hCont_ι1ext.comp continuous_snd).continuousOn
        (fun _ hp => hMaps_ι1ext_Y hp.2)
    have hCont_E_p : ContinuousOn (fun p : ℝ × (Fin M₁_ext.n → ℝ) => E_err p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) :=
      hCont_Eerr.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    refine ContinuousOn.prodMk
      ((continuous_fst.comp_continuousOn hCont_φ_p).add
        (continuous_fst.continuousOn.mul ((hCont_coord 0).comp_continuousOn hCont_E_p)))
      (ContinuousOn.prodMk
        ((continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hCont_φ_p)).add
          (hCont_mk.comp_continuousOn
            (continuous_fst.continuousOn.mul ((hCont_coord 1).comp_continuousOn hCont_E_p))))
        ((continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hCont_φ_p)).add
          (hCont_mk.comp_continuousOn
            (continuous_fst.continuousOn.mul ((hCont_coord 2).comp_continuousOn hCont_E_p)))))

  have hCont_φ1 : ContinuousOn φ₁ M₁_ext.carrier :=
    hCont_Herr.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hw => ⟨⟨by norm_num, by norm_num⟩, hw⟩)

  have hHerr_zero : ∀ w ∈ M₁_ext.carrier, H_err (0, w) = φ_cont (ι₁_ext w) := by
    intro w _
    dsimp only [H_err]
    rw [zero_mul, zero_mul, zero_mul, add_zero, QuotientAddGroup.mk_zero, add_zero, add_zero]

  have hφ1_pa : ∀ t ∈ M₁_ext.tets,
      ∃ A_t : R3 →ᵃ[ℝ] R3,
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_t u - A_t v‖ < 1 / 16) ∧
        ∀ u ∈ stdTetSet3,
          let y := A_t u
          φ₁ (zhStdTetEmbed M₁_ext.n t u) =
            (y 0, (QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2))) := by
    intro t ht
    refine ⟨A_of t, hAof_diam t ht, ?_⟩
    intro u hu
    obtain ⟨_, hπ_t, hEmb_mem_t, _⟩ := hTetProps t (hCard_ext t ht)
    have hw_mem : zhStdTetEmbed M₁_ext.n t u ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t) :=
      hEmb_mem_t u hu
    have hE_u : E_err (zhStdTetEmbed M₁_ext.n t u) = A_of t u - f_tilde t u := by
      rw [hEerr_eq t ht _ hw_mem]
      dsimp only [E_loc]
      rw [hπ_t u]
    obtain ⟨hl_0, hl_12⟩ := (hFtilde_spec t ht).2.2.1 u hu
    have hl_1 : QuotientAddGroup.mk ((f_tilde t u) 1) =
        (φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).2.1 := congrArg Prod.fst hl_12
    have hl_2 : QuotientAddGroup.mk ((f_tilde t u) 2) =
        (φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).2.2 := congrArg Prod.snd hl_12
    ext
    · dsimp only [φ₁, H_err]
      rw [hE_u, PiLp.sub_apply, ← hl_0]; ring
    · dsimp only [φ₁, H_err]
      rw [hE_u, one_mul, PiLp.sub_apply, QuotientAddGroup.mk_sub, ← hl_1, add_sub_cancel]
    · dsimp only [φ₁, H_err]
      rw [hE_u, one_mul, PiLp.sub_apply, QuotientAddGroup.mk_sub, ← hl_2, add_sub_cancel]

  have hφ1_r3 : ∀ w ∈ M₁_ext.carrier,
      ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → φ₁ w = (0, 0) := by
    rintro w ⟨t, ht, hwt⟩ hw_r3
    obtain ⟨_, hπ_t, _, hSimp_t⟩ := hTetProps t (hCard_ext t ht)
    obtain ⟨_, hw_eq, hu0_std⟩ := hSimp_t w hwt
    have hmid_t : Prop_mid t := by
      by_contra hnmid
      rcases hTetDichot t ht with hmid' | ⟨hDiam_t, _⟩
      · exact hnmid hmid'
      · apply hnmid
        rintro _ ⟨w', hw', rfl⟩
        obtain ⟨_, hw'_eq, hu'_std⟩ := hSimp_t w' hw'
        rw [hw'_eq]
        have hnorm_lt := hDiam_t (fc1scTetReadout t w) hu0_std (fc1scTetReadout t w') hu'_std
        rw [← hw_eq] at hnorm_lt
        exact (hMod (ι₁_ext w) (hMaps_ι1ext_Y ⟨t, ht, hwt⟩)
          (ι₁_ext (zhStdTetEmbed M₁_ext.n t (fc1scTetReadout t w')))
          (hZt_mem_Y t ht _ hu'_std) hnorm_lt).2.2.2 hw_r3
    have hft_zero : f_tilde t = fun _ => 0 := (hFtilde_spec t ht).1 hmid_t
    have hA_zero : A_of t (fc1scTetReadout t w) = 0 := by
      rw [hAof_eval, hft_zero]; simp
    have hE_zero : E_err w = 0 := by
      rw [hEerr_eq t ht w hwt]
      dsimp only [E_loc]
      rw [hA_zero, hft_zero, sub_zero]
    have hφc_zero : φ_cont (ι₁_ext w) = (0, 0) :=
      hφcont_mid (ι₁_ext w) (hMaps_ι1ext_Y ⟨t, ht, hwt⟩)
        (hmid_t (Set.mem_image_of_mem ι₁_ext hwt))
    dsimp only [φ₁, H_err]
    rw [hE_zero, hφc_zero]
    simp [QuotientAddGroup.mk_zero]

  
  have hBdrySideExact : ∀ (T_side : Set (Fin M₁.n → ℝ))
      (T'_side T'_other : Set (Fin M₁_ext.n → ℝ)) (c₀ : ℝ),
      T_side ⊆ T_minus ∪ T_plus →
      IsClosed T'_side →
      IsClosed T'_other →
      Disjoint T'_side T'_other →
      M₁_ext.bdryCarrier = T'_side ∪ T'_other →
      ι₁_ext '' T'_side = ι₁ '' T_side →
      (∀ z ∈ ι₁ '' T_side,
        (φ_cont z).1 = c₀ ∧ (QuotientAddGroup.mk (φ_cont z).1, (φ_cont z).2) = g'₁_slab z) →
      (∀ t_M ∈ M₁.tets, ∀ A_sub : R3 →ᵃ[ℝ] R3,
        Function.Injective A_sub →
        A_sub '' stdTetSet3 ⊆ stdTetSet3 →
        (∀ p ∈ bdryCellPlanes t_M,
          (∀ u ∈ stdTetSet3, inner ℝ p.1 (A_sub u) ≤ p.2) ∨
          (∀ u ∈ stdTetSet3, p.2 ≤ inner ℝ p.1 (A_sub u))) →
        ∀ a b c : Fin 4, a < b → b < c →
          let F_sub : Set R3 := convexHull ℝ {sbgStdTetVert4 a, sbgStdTetVert4 b, sbgStdTetVert4 c}
          (∀ u ∈ F_sub, ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)) ∈ ι₁ '' T_side) →
          ∃ L_F : R3 →ᵃ[ℝ] (ℝ × ℝ),
            ∀ u ∈ F_sub,
              (QuotientAddGroup.mk c₀,
                (QuotientAddGroup.mk (L_F u).1, QuotientAddGroup.mk (L_F u).2)) =
                g'₁_slab (ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)))) →
      ∀ w ∈ T'_side,
        (φ₁ w).1 = c₀ ∧ (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w) := by
    intro T_side T'_side T'_other c₀ hT_sub_mp hCl_side hCl_other hDisj_so hBdry_split
      hImg_side hφcont_side hPlaneSide w hw_side
    have hw_bdry : w ∈ M₁_ext.bdryCarrier := hBdry_split ▸ Or.inl hw_side
    rcases hw_bdry with ⟨f, hf_bdry, hwf⟩
    have hlen_pos : 0 < (M₁_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; decide
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht_filt with ⟨ht, hf_sub_dec⟩
    have hf_sub_t : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
    have hwt : w ∈ zhSimplexCarrier M₁_ext.n (zhTetFinset t) :=
      ⟨hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hf_sub_t hif))⟩

    let C_f : Set (Fin M₁_ext.n → ℝ) := zhSimplexCarrier M₁_ext.n f
    have hCf_sub_bdry : C_f ⊆ T'_side ∪ T'_other := by
      rw [← hBdry_split]
      exact fun z hz => ⟨f, hf_bdry, hz⟩
    have hEmpty_so : C_f ∩ (T'_side ∩ T'_other) = ∅ := by
      rw [hDisj_so.inter_eq, Set.inter_empty]
    have hCf_sub_side : C_f ⊆ T'_side := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        (hConv_simp M₁_ext.n f).isPreconnected T'_side T'_other
        hCl_side hCl_other hCf_sub_bdry hEmpty_so with hL | hR
      · exact hL
      · exact False.elim (Set.disjoint_left.mp hDisj_so hw_side (hR hwf))

    have hnmid : ¬ Prop_mid t := by
      intro hmid
      have hz_mid : ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid :=
        hmid (Set.mem_image_of_mem ι₁_ext hwt)
      have hz_gap : ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap :=
        Set.image_mono (hHomMono (by linarith) (le_of_lt hmid_lt_gap) (by linarith)) hz_mid
      have hz_Tside : ι₁_ext w ∈ ι₁ '' T_side := by
        rw [← hImg_side]; exact Set.mem_image_of_mem ι₁_ext hw_side
      exact Set.disjoint_left.mp hDisj_Tpm_gap (Set.image_mono hT_sub_mp hz_Tside) hz_gap

    rcases hTetDichot t ht with hmid' | ⟨_, t_M, A_sub, ht_M, hInj_Asub, hMaps_Asub,
        hEmb_sub, hPlanes_sub⟩
    · exact False.elim (hnmid hmid')
    · obtain ⟨⟨hne01, hne02, hne03, hne12, hne13, hne23⟩, hπ_t, _, hSimp_t⟩ :=
        hTetProps t (hCard_ext t ht)
      obtain ⟨hsum4, _, _⟩ := hSimp_t w hwt
      let v_slot : Fin 4 → Fin M₁_ext.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      have hCard_f : f.card = 3 := hf_bdry.1
      have hTriple : ∃ a b c d : Fin 4,
          a < b ∧ b < c ∧
          v_slot a ∈ f ∧ v_slot b ∈ f ∧ v_slot c ∈ f ∧ v_slot d ∉ f ∧
          (∀ (Φ : Fin 4 → R3),
            w (v_slot 0) • Φ 0 + w (v_slot 1) • Φ 1 +
              w (v_slot 2) • Φ 2 + w (v_slot 3) • Φ 3 =
            w (v_slot a) • Φ a + w (v_slot b) • Φ b +
              w (v_slot c) • Φ c + w (v_slot d) • Φ d) ∧
          w (v_slot a) + w (v_slot b) + w (v_slot c) + w (v_slot d) = 1 := by
        by_cases hm0 : t.1 ∈ f
        · by_cases hm1 : t.2.1 ∈ f
          · by_cases hm2 : t.2.2.1 ∈ f
            · by_cases hm3 : t.2.2.2 ∈ f
              · exfalso
                have hsub4 : zhTetFinset t ⊆ f := by
                  intro x hx
                  simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;> assumption
                have hle4 := Finset.card_le_card hsub4
                have hct := hCard_ext t ht
                omega
              · refine ⟨0, 1, 2, 3, by decide, by decide, hm0, hm1, hm2, hm3,
                  fun _ => rfl, hsum4⟩
            · have hm3 : t.2.2.2 ∈ f := by
                by_contra hm3
                have hsub2 : f ⊆ {t.1, t.2.1} := by
                  intro x hxf
                  have hxt := hf_sub_t hxf
                  simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hxt ⊢
                  rcases hxt with rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact False.elim (hm2 hxf)
                  · exact False.elim (hm3 hxf)
                have hle2 := le_trans (Finset.card_le_card hsub2) (Finset.card_insert_le _ _)
                simp at hle2; omega
              refine ⟨0, 1, 3, 2, by decide, by decide, hm0, hm1, hm3, hm2,
                fun Φ => by dsimp [v_slot]; abel, by dsimp [v_slot]; linarith⟩
          · have hm23 : t.2.2.1 ∈ f ∧ t.2.2.2 ∈ f := by
              by_contra hnot
              have hsub2 : f ⊆ if t.2.2.1 ∈ f then {t.1, t.2.2.1} else {t.1, t.2.2.2} := by
                intro x hxf
                have hxt := hf_sub_t hxf
                by_cases h2 : t.2.2.1 ∈ f
                · have h3 : t.2.2.2 ∉ f := fun h3 => hnot ⟨h2, h3⟩
                  simp only [h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
                  simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hxt
                  rcases hxt with rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact False.elim (hm1 hxf)
                  · exact Or.inr rfl
                  · exact False.elim (h3 hxf)
                · simp only [h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
                  simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hxt
                  rcases hxt with rfl | rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact False.elim (hm1 hxf)
                  · exact False.elim (h2 hxf)
                  · exact Or.inr rfl
              have hcard_rhs : (if t.2.2.1 ∈ f then ({t.1, t.2.2.1} : Finset _)
                  else {t.1, t.2.2.2}).card ≤ 2 := by
                split_ifs <;>
                  exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))
              have := le_trans (Finset.card_le_card hsub2) hcard_rhs
              omega
            refine ⟨0, 2, 3, 1, by decide, by decide, hm0, hm23.1, hm23.2, hm1,
              fun Φ => by dsimp [v_slot]; abel, by dsimp [v_slot]; linarith⟩
        · have hm123 : t.2.1 ∈ f ∧ t.2.2.1 ∈ f ∧ t.2.2.2 ∈ f := by
            have hsub3 : f ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
              intro x hxf
              have hxt := hf_sub_t hxf
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hxt ⊢
              rcases hxt with rfl | rfl | rfl | rfl
              · exact False.elim (hm0 hxf)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            have hcard3 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M₁_ext.n)).card ≤ 3 :=
              le_trans (Finset.card_insert_le _ _)
                (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
                  (Nat.succ_le_succ (by simp))))
            have hEq_f : f = {t.2.1, t.2.2.1, t.2.2.2} :=
              Finset.eq_of_subset_of_card_le hsub3 (by omega)
            rw [hEq_f]
            simp
          refine ⟨1, 2, 3, 0, by decide, by decide, hm123.1, hm123.2.1, hm123.2.2, hm0,
            fun Φ => by dsimp [v_slot]; abel, by dsimp [v_slot]; linarith⟩

      obtain ⟨a, b, c, d, hab, hbc, ha_f, hb_f, hc_f, hd_nf, hPerm4, hSum_abcd⟩ := hTriple
      have hwd_zero : w (v_slot d) = 0 := hwf.2.2 (v_slot d) hd_nf
      let α_w : ℝ := w (v_slot a)
      let β_w : ℝ := w (v_slot b)
      let γ_w : ℝ := w (v_slot c)
      have hα_nn : 0 ≤ α_w := hwf.1 (v_slot a)
      have hβ_nn : 0 ≤ β_w := hwf.1 (v_slot b)
      have hγ_nn : 0 ≤ γ_w := hwf.1 (v_slot c)
      have hαβγ_sum : α_w + β_w + γ_w = 1 := by
        dsimp [α_w, β_w, γ_w]; linarith

      let v_a : R3 := sbgStdTetVert4 a
      let v_b : R3 := sbgStdTetVert4 b
      let v_c : R3 := sbgStdTetVert4 c
      let F_sub : Set R3 := convexHull ℝ {v_a, v_b, v_c}
      have hva_F : v_a ∈ F_sub := subset_convexHull ℝ _ (Or.inl rfl)
      have hvb_F : v_b ∈ F_sub := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hvc_F : v_c ∈ F_sub := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      have hConv_F : Convex ℝ F_sub := convex_convexHull ℝ _
      have hF_sub_std : F_sub ⊆ stdTetSet3 := by
        refine convexHull_min ?_ hConv_stdTet
        rintro u (rfl | rfl | rfl) <;> exact hVert_mem_std _

      let u₀ : R3 := fc1scTetReadout t w
      have hu0_comb : u₀ = α_w • v_a + β_w • v_b + γ_w • v_c := by
        have hLHS : u₀ =
            w (v_slot 0) • sbgStdTetVert4 0 + w (v_slot 1) • sbgStdTetVert4 1 +
            w (v_slot 2) • sbgStdTetVert4 2 + w (v_slot 3) • sbgStdTetVert4 3 := by
          ext i
          fin_cases i <;>
            simp [u₀, fc1scTetReadout, v_slot, sbgStdTetVert4, BraidClosure.mkR3,
              PiLp.add_apply, PiLp.smul_apply]
        rw [hLHS, hPerm4 sbgStdTetVert4, hwd_zero, zero_smul, add_zero]
      have hu0_F : u₀ ∈ F_sub := by
        rw [hu0_comb]
        exact hConv3 hConv_F hva_F hvb_F hvc_F hα_nn hβ_nn hγ_nn hαβγ_sum

      have hA_u0_comb : A_of t u₀ =
          α_w • f_tilde t v_a + β_w • f_tilde t v_b + γ_w • f_tilde t v_c := by
        have hLHS : A_of t u₀ =
            w (v_slot 0) • f_tilde t (sbgStdTetVert4 0) +
            w (v_slot 1) • f_tilde t (sbgStdTetVert4 1) +
            w (v_slot 2) • f_tilde t (sbgStdTetVert4 2) +
            w (v_slot 3) • f_tilde t (sbgStdTetVert4 3) := by
          rw [hAof_eval]
          have hπ0 : u₀ 0 = w t.2.1 := rfl
          have hπ1 : u₀ 1 = w t.2.2.1 := rfl
          have hπ2 : u₀ 2 = w t.2.2.2 := rfl
          rw [hπ0, hπ1, hπ2, show 1 - w t.2.1 - w t.2.2.1 - w t.2.2.2 = w t.1 by linarith]
          rfl
        rw [hLHS, hPerm4 (fun j => f_tilde t (sbgStdTetVert4 j)), hwd_zero, zero_smul, add_zero]

      have hF_maps_Cf : ∀ u ∈ F_sub, zhStdTetEmbed M₁_ext.n t u ∈ C_f := by
        have hConv_pre : Convex ℝ {u : R3 | zhStdTetEmbed M₁_ext.n t u ∈ C_f} := by
          intro x hx y hy r₁ r₂ hr₁ hr₂ hr12
          change zhStdTetEmbed M₁_ext.n t (r₁ • x + r₂ • y) ∈ C_f
          rw [hTetEmb_aff t x y r₁ r₂ hr12]
          exact hConv_simp M₁_ext.n f hx hy hr₁ hr₂ hr12
        have hSub_verts : ({v_a, v_b, v_c} : Set R3) ⊆
            {u : R3 | zhStdTetEmbed M₁_ext.n t u ∈ C_f} := by
          have hSingle_in_Cf : ∀ {v : Fin M₁_ext.n}, v ∈ f →
              (Pi.single v (1 : ℝ) : Fin M₁_ext.n → ℝ) ∈ C_f := by
            intro v hvf
            refine ⟨fun i => ?_, by simp, fun i hi => ?_⟩
            · by_cases hiv : i = v <;> simp [Pi.single_apply, hiv]
            · have hne : i ≠ v := fun h => hi (h ▸ hvf)
              simp [Pi.single_apply, hne]
          rintro u (rfl | rfl | rfl)
          · change zhStdTetEmbed M₁_ext.n t (sbgStdTetVert4 a) ∈ C_f
            rw [hEmb_vert4]; exact hSingle_in_Cf ha_f
          · change zhStdTetEmbed M₁_ext.n t (sbgStdTetVert4 b) ∈ C_f
            rw [hEmb_vert4]; exact hSingle_in_Cf hb_f
          · change zhStdTetEmbed M₁_ext.n t (sbgStdTetVert4 c) ∈ C_f
            rw [hEmb_vert4]; exact hSingle_in_Cf hc_f
        exact convexHull_min hSub_verts hConv_pre

      have hF_in_Tside : ∀ u ∈ F_sub,
          ι₁ (zhStdTetEmbed M₁.n t_M (A_sub u)) ∈ ι₁ '' T_side := by
        intro u hu
        rw [← hEmb_sub u (hF_sub_std hu), ← hImg_side]
        exact Set.mem_image_of_mem ι₁_ext (hCf_sub_side (hF_maps_Cf u hu))

      obtain ⟨L_F, hLF_eq⟩ :=
        hPlaneSide t_M ht_M A_sub hInj_Asub hMaps_Asub hPlanes_sub a b c hab hbc hF_in_Tside

      have hCont_LF : Continuous L_F := L_F.continuous_of_finiteDimensional
      have hCont_ft_F : ContinuousOn (f_tilde t) F_sub :=
        (hFtilde_spec t ht).2.1.mono hF_sub_std

      have hFt_on_F : ∀ u ∈ F_sub,
          (f_tilde t u) 0 = c₀ ∧
          (QuotientAddGroup.mk ((f_tilde t u) 1) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk (L_F u).1 ∧
          (QuotientAddGroup.mk ((f_tilde t u) 2) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk (L_F u).2 := by
        intro u hu
        have hu_std : u ∈ stdTetSet3 := hF_sub_std hu
        obtain ⟨hl_0, hl_12⟩ := (hFtilde_spec t ht).2.2.1 u hu_std
        have hz_mem : ι₁_ext (zhStdTetEmbed M₁_ext.n t u) ∈ ι₁ '' T_side := by
          rw [hEmb_sub u hu_std]; exact hF_in_Tside u hu
        obtain ⟨hφ_0, hφ_slab⟩ := hφcont_side _ hz_mem
        have hφ_snd : (φ_cont (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).2 =
            (g'₁_slab (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).2 :=
          congrArg Prod.snd hφ_slab
        have hLF_u := hLF_eq u hu
        rw [← hEmb_sub u hu_std] at hLF_u
        have hLF_snd : (QuotientAddGroup.mk (L_F u).1, QuotientAddGroup.mk (L_F u).2) =
            (g'₁_slab (ι₁_ext (zhStdTetEmbed M₁_ext.n t u))).2 :=
          congrArg Prod.snd hLF_u
        have h12_eq := hl_12.trans (hφ_snd.trans hLF_snd.symm)
        exact ⟨hl_0.trans hφ_0, congrArg Prod.fst h12_eq, congrArg Prod.snd h12_eq⟩

      have hPre_F : IsPreconnected F_sub := hConv_F.isPreconnected
      have hConst1 := hLiftUniqueConst F_sub hPre_F u₀ hu0_F
        (fun u => (f_tilde t u) 1) (fun u => (L_F u).1)
        (show ContinuousOn (fun u => (f_tilde t u) 1) F_sub from
          (hCont_coord 1).comp_continuousOn hCont_ft_F)
        (show ContinuousOn (fun u => (L_F u).1) F_sub from
          (continuous_fst.comp hCont_LF).continuousOn)
        (fun u hu => (hFt_on_F u hu).2.1)
      have hConst2 := hLiftUniqueConst F_sub hPre_F u₀ hu0_F
        (fun u => (f_tilde t u) 2) (fun u => (L_F u).2)
        (show ContinuousOn (fun u => (f_tilde t u) 2) F_sub from
          (hCont_coord 2).comp_continuousOn hCont_ft_F)
        (show ContinuousOn (fun u => (L_F u).2) F_sub from
          (continuous_snd.comp hCont_LF).continuousOn)
        (fun u hu => (hFt_on_F u hu).2.2)

      have hLF_comb : L_F u₀ = α_w • L_F v_a + β_w • L_F v_b + γ_w • L_F v_c := by
        have hpt : u₀ = (β_w • (v_b -ᵥ v_a) + γ_w • (v_c -ᵥ v_a)) +ᵥ v_a := by
          rw [hu0_comb]
          simp only [vsub_eq_sub, vadd_eq_add]
          calc α_w • v_a + β_w • v_b + γ_w • v_c
              = (1 - β_w - γ_w) • v_a + β_w • v_b + γ_w • v_c := by
                  rw [show α_w = 1 - β_w - γ_w by linarith]
            _ = (β_w • (v_b - v_a) + γ_w • (v_c - v_a)) + v_a := by module
        rw [hpt, L_F.map_vadd, map_add, map_smul, map_smul,
          L_F.linear_apply_vsub, L_F.linear_apply_vsub]
        simp only [vsub_eq_sub, vadd_eq_add]
        calc (β_w • (L_F v_b - L_F v_a) + γ_w • (L_F v_c - L_F v_a)) + L_F v_a
            = (1 - β_w - γ_w) • L_F v_a + β_w • L_F v_b + γ_w • L_F v_c := by module
          _ = α_w • L_F v_a + β_w • L_F v_b + γ_w • L_F v_c := by
                rw [show 1 - β_w - γ_w = α_w by linarith]

      have hLF_comb1 : (L_F u₀).1 =
          α_w * (L_F v_a).1 + β_w * (L_F v_b).1 + γ_w * (L_F v_c).1 :=
        congrArg Prod.fst hLF_comb
      have hLF_comb2 : (L_F u₀).2 =
          α_w * (L_F v_a).2 + β_w * (L_F v_b).2 + γ_w * (L_F v_c).2 :=
        congrArg Prod.snd hLF_comb

      have hA_eq_ft_u0 : A_of t u₀ = f_tilde t u₀ := by
        ext k
        rw [hA_u0_comb]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        fin_cases k
        · change α_w * (f_tilde t v_a) 0 + β_w * (f_tilde t v_b) 0 +
            γ_w * (f_tilde t v_c) 0 = (f_tilde t u₀) 0
          rw [(hFt_on_F v_a hva_F).1, (hFt_on_F v_b hvb_F).1,
            (hFt_on_F v_c hvc_F).1, (hFt_on_F u₀ hu0_F).1]
          linear_combination c₀ * hαβγ_sum
        · change α_w * (f_tilde t v_a) 1 + β_w * (f_tilde t v_b) 1 +
            γ_w * (f_tilde t v_c) 1 = (f_tilde t u₀) 1
          rw [hConst1 v_a hva_F, hConst1 v_b hvb_F, hConst1 v_c hvc_F]
          linear_combination ((f_tilde t u₀) 1 - (L_F u₀).1) * hαβγ_sum - hLF_comb1
        · change α_w * (f_tilde t v_a) 2 + β_w * (f_tilde t v_b) 2 +
            γ_w * (f_tilde t v_c) 2 = (f_tilde t u₀) 2
          rw [hConst2 v_a hva_F, hConst2 v_b hvb_F, hConst2 v_c hvc_F]
          linear_combination ((f_tilde t u₀) 2 - (L_F u₀).2) * hαβγ_sum - hLF_comb2

      have hE_w_zero : E_err w = 0 := by
        rw [hEerr_eq t ht w hwt]
        dsimp only [E_loc]
        exact sub_eq_zero.mpr hA_eq_ft_u0

      have hφ1_eq_φcont : φ₁ w = φ_cont (ι₁_ext w) := by
        dsimp only [φ₁, H_err]
        rw [hE_w_zero]
        simp [QuotientAddGroup.mk_zero]

      rw [hφ1_eq_φcont]
      exact hφcont_side (ι₁_ext w) (by rw [← hImg_side]; exact Set.mem_image_of_mem ι₁_ext hw_side)

  have hφ1_Tm : ∀ w ∈ T'_minus,
      (φ₁ w).1 = -(1 / 8 : ℝ) ∧
      (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w) := by
    refine hBdrySideExact T_minus T'_minus (T'_plus ∪ S_mid₁) (-(1 / 8 : ℝ))
      Set.subset_union_left hCl_T'm (hCl_T'p.union hCl_Smid1)
      (hDisj_T'mT'p.union_right hDisj_T'mS1)
      (by rw [hBdry_M1ext, Set.union_assoc])
      hImg_T'm hφcont_Km
      (fun t_M ht_M A_sub hInj hMaps hPl a b c hab hbc =>
        (hBdryPlaneSpec t_M ht_M A_sub hInj hMaps hPl a b c hab hbc).1)

  have hφ1_Tp : ∀ w ∈ T'_plus,
      (φ₁ w).1 = (1 / 8 : ℝ) ∧
      (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w) := by
    have hBdry_perm : M₁_ext.bdryCarrier = T'_plus ∪ (T'_minus ∪ S_mid₁) := by
      rw [hBdry_M1ext, Set.union_comm T'_minus T'_plus, Set.union_assoc]
    refine hBdrySideExact T_plus T'_plus (T'_minus ∪ S_mid₁) (1 / 8 : ℝ)
      Set.subset_union_right hCl_T'p (hCl_T'm.union hCl_Smid1)
      (hDisj_T'mT'p.symm.union_right hDisj_T'pS1)
      hBdry_perm hImg_T'p hφcont_Kp
      (fun t_M ht_M A_sub hInj hMaps hPl a b c hab hbc =>
        (hBdryPlaneSpec t_M ht_M A_sub hInj hMaps hPl a b c hab hbc).2)

  
  
  
  let H₁ : ℝ × (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2 := fun p =>
    if p.1 ≤ 1 / 2 then H_cont (2 * p.1, ι₁_ext p.2) else H_err (2 * p.1 - 1, p.2)

  have hCont_H1 : ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) := by
    let S_lo : Set (ℝ × (Fin M₁_ext.n → ℝ)) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ M₁_ext.carrier
    let S_hi : Set (ℝ × (Fin M₁_ext.n → ℝ)) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ M₁_ext.carrier
    have hCl_lo : IsClosed S_lo := isClosed_Icc.prod hCl_M1ext
    have hCl_hi : IsClosed S_hi := isClosed_Icc.prod hCl_M1ext
    have hEq_S : Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier = S_lo ∪ S_hi := by
      ext ⟨s, w⟩
      simp only [S_lo, S_hi, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, hw⟩
        rcases le_total s (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨hs0, hle⟩, hw⟩
        · exact Or.inr ⟨⟨hge, hs1⟩, hw⟩
      · rintro (⟨⟨hs0, hle⟩, hw⟩ | ⟨⟨hge, hs1⟩, hw⟩)
        · exact ⟨⟨hs0, by linarith⟩, hw⟩
        · exact ⟨⟨by linarith, hs1⟩, hw⟩
    rw [hEq_S]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_lo hCl_hi
    · have hCont_arg_lo : Continuous (fun p : ℝ × (Fin M₁_ext.n → ℝ) => (2 * p.1, ι₁_ext p.2)) :=
        (continuous_const.mul continuous_fst).prodMk (hCont_ι1ext.comp continuous_snd)
      refine (hCont_Hcont.comp hCont_arg_lo.continuousOn
        (fun p hp => ⟨⟨by dsimp; linarith [hp.1.1], by dsimp; linarith [hp.1.2]⟩,
          hMaps_ι1ext_Y hp.2⟩)).congr ?_
      intro p hp
      simp only [H₁, if_pos hp.1.2]
      rfl
    · have hCont_arg_hi : Continuous (fun p : ℝ × (Fin M₁_ext.n → ℝ) => (2 * p.1 - 1, p.2)) :=
        ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
      refine (hCont_Herr.comp hCont_arg_hi.continuousOn
        (fun p hp => ⟨⟨by dsimp; linarith [hp.1.1], by dsimp; linarith [hp.1.2]⟩, hp.2⟩)).congr ?_
      intro p hp
      dsimp only [H₁, Function.comp_apply]
      by_cases hle : p.1 ≤ 1 / 2
      · rw [if_pos hle]
        have heq_s : p.1 = 1 / 2 := le_antisymm hle hp.1.1
        rw [heq_s]
        norm_num
        exact (hHerr_zero p.2 hp.2).symm
      · rw [if_neg hle]

  have hH1_ends : ∀ w ∈ M₁_ext.carrier,
      (QuotientAddGroup.mk (H₁ (0, w)).1, (H₁ (0, w)).2) = Φ₁₁' (ι₁_ext w) ∧
      H₁ (1, w) = φ₁ w := by
    intro w hw
    refine ⟨?_, ?_⟩
    · have h0 : H₁ (0, w) = H_cont (0, ι₁_ext w) := by
        dsimp only [H₁]; rw [if_pos (by norm_num)]; norm_num
      rw [h0]
      exact hHcont_zero (ι₁_ext w) (hMaps_ι1ext_Y hw)
    · dsimp only [H₁, φ₁]
      rw [if_neg (by norm_num)]
      norm_num

  
  let g_rad : (Fin W₁₁.n → ℝ) → ℝ := fun z => max (1 / 4) (1 - 4 * σ_t0 z)
  let R_push : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun z =>
    if σ_t0 z ≤ (1 - r₂) / 4 then z
    else zhStdTetEmbed W₁₁.n t₀ (wtBary3 + (r₂ / g_rad z) • (π_t0 z - wtBary3))

  have hCont_grad : Continuous g_rad :=
    continuous_const.max (continuous_const.sub (continuous_const.mul hCont_σt0))
  have hgrad_ne : ∀ z : Fin W₁₁.n → ℝ, g_rad z ≠ 0 := by
    intro z
    have hge : (1 / 4 : ℝ) ≤ g_rad z := le_max_left _ _
    linarith
  have hCont_Rpush_branch :
      Continuous (fun z : Fin W₁₁.n → ℝ =>
        zhStdTetEmbed W₁₁.n t₀ (wtBary3 + (r₂ / g_rad z) • (π_t0 z - wtBary3))) :=
    hCont_emb_t0.comp
      (continuous_const.add
        ((continuous_const.div hCont_grad hgrad_ne).smul (hCont_πt0.sub continuous_const)))

  have hCont_Rpush_W : ContinuousOn R_push W₁₁.carrier := by
    let S_lo : Set (Fin W₁₁.n → ℝ) := W₁₁.carrier ∩ {z | σ_t0 z ≤ (1 - r₂) / 4}
    let S_hi : Set (Fin W₁₁.n → ℝ) := W₁₁.carrier ∩ {z | (1 - r₂) / 4 ≤ σ_t0 z}
    have hCl_W : IsClosed W₁₁.carrier := (hComp_carr W₁₁).isClosed
    have hCl_lo : IsClosed S_lo := hCl_W.inter (isClosed_le hCont_σt0 continuous_const)
    have hCl_hi : IsClosed S_hi := hCl_W.inter (isClosed_le continuous_const hCont_σt0)
    have hUnion_S : W₁₁.carrier = S_lo ∪ S_hi := by
      ext z
      simp only [S_lo, S_hi, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hz
        rcases le_total (σ_t0 z) ((1 - r₂) / 4) with hle | hge
        · exact Or.inl ⟨hz, hle⟩
        · exact Or.inr ⟨hz, hge⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    rw [hUnion_S]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_lo hCl_hi
    · refine continuousOn_id.congr ?_
      rintro z ⟨_, hle⟩
      have hle' : σ_t0 z ≤ (1 - r₂) / 4 := hle
      dsimp only [R_push]; rw [if_pos hle']; rfl
    · refine hCont_Rpush_branch.continuousOn.congr ?_
      rintro z ⟨hzW, hge⟩
      have hge' : (1 - r₂) / 4 ≤ σ_t0 z := hge
      dsimp only [R_push]
      by_cases hle : σ_t0 z ≤ (1 - r₂) / 4
      · rw [if_pos hle]
        have hEq_σ : σ_t0 z = (1 - r₂) / 4 := le_antisymm hle hge'
        have hpos_σ : 0 < σ_t0 z := by linarith
        obtain ⟨_, hz_eq, _⟩ := hSimp_t0 z (hUnique_t0 z hzW hpos_σ)
        have hgrad_eq : g_rad z = r₂ := by
          dsimp only [g_rad]; rw [hEq_σ]
          have h1 : 1 - 4 * ((1 - r₂) / 4) = r₂ := by ring
          rw [h1]
          exact max_eq_right (by linarith)
        rw [hgrad_eq, div_self (by linarith : r₂ ≠ 0), one_smul, add_sub_cancel]
        exact hz_eq
      · rw [if_neg hle]

  have hMaps_Rpush : Set.MapsTo R_push (ι₁ '' M₁.carrier) (ι₁_ext '' M₁_ext.carrier) := by
    intro z hzM
    rw [hImg_M1ext]
    have hzW : z ∈ W₁₁.carrier := hM1_sub_W hzM
    dsimp only [R_push]
    by_cases hle : σ_t0 z ≤ (1 - r₂) / 4
    · rw [if_pos hle]
      refine ⟨hzM, ?_⟩
      rw [hCarr_openHom_iff (by linarith) (by linarith) z hzW]
      linarith
    · rw [if_neg hle]
      push_neg at hle
      have hpos_σ : 0 < σ_t0 z := lt_trans (by linarith) hle
      obtain ⟨_, hz_eq, _⟩ := hSimp_t0 z (hUnique_t0 z hzW hpos_σ)
      have hz_not14 : z ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4) :=
        Set.disjoint_left.mp hDisj_M1 hzM
      rw [hCarr_openHom_iff (by norm_num) (by norm_num) z hzW] at hz_not14
      have hσ_le_316 : σ_t0 z ≤ 3 / 16 := by linarith
      let g : ℝ := 1 - 4 * σ_t0 z
      have hg_ge : 1 / 4 ≤ g := by dsimp [g]; linarith
      have hg_pos : 0 < g := by linarith
      have hg_ne : g ≠ 0 := ne_of_gt hg_pos
      have hgrad_eq : g_rad z = g := max_eq_right hg_ge
      rw [hgrad_eq]
      set u : R3 := π_t0 z
      have hσ_u : min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) = σ_t0 z := by
        rw [← hσ_emb u]; exact congrArg σ_t0 hz_eq.symm
      set c_s : ℝ := r₂ / g
      have hc_nn : 0 ≤ c_s := div_nonneg (by linarith) (le_of_lt hg_pos)
      set u' : R3 := wtBary3 + c_s • (u - wtBary3)
      have hu'_i : ∀ i : Fin 3, u' i = 1 / 4 + c_s * (u i - 1 / 4) := by
        refine hFin3 ?_ ?_ ?_ <;>
          simp [u', wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
      have hu'_0 : 1 - u' 0 - u' 1 - u' 2 = 1 / 4 + c_s * ((1 - u 0 - u 1 - u 2) - 1 / 4) := by
        rw [hu'_i 0, hu'_i 1, hu'_i 2]; ring
      have hAffMin : ∀ a b : ℝ,
          min (1 / 4 + c_s * (a - 1 / 4)) (1 / 4 + c_s * (b - 1 / 4)) =
            1 / 4 + c_s * (min a b - 1 / 4) := by
        intro a b
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, min_eq_left]
          linarith [mul_le_mul_of_nonneg_left hab hc_nn]
        · rw [min_eq_right hba, min_eq_right]
          linarith [mul_le_mul_of_nonneg_left hba hc_nn]
      have hσ_u' : σ_t0 (zhStdTetEmbed W₁₁.n t₀ u') = (1 - r₂) / 4 := by
        rw [hσ_emb, hu'_0, hu'_i 0, hu'_i 1, hu'_i 2, hAffMin, hAffMin, hAffMin, hσ_u]
        have hcg : c_s * (σ_t0 z - 1 / 4) = -r₂ / 4 := by
          dsimp [c_s]
          have hsub_eq : σ_t0 z - 1 / 4 = -g / 4 := by dsimp [g]; ring
          rw [hsub_eq]
          field_simp [hg_ne]
        linarith
      have hu'_cl_gap : u' ∈ wtClosedHomTet α_gap := by
        rw [hClosedHom_iff (by linarith) (by linarith), hσ_u']
        linarith
      have hu'_not_14 : u' ∉ wtOpenHomTet (1 / 4) := by
        rw [hOpenHom_iff (by norm_num) (by norm_num), hσ_u']
        linarith
      have hu'_not_r2 : u' ∉ wtOpenHomTet r₂ := by
        rw [hOpenHom_iff (by linarith) (by linarith), hσ_u']
        linarith
      refine ⟨hCollar_in_M1 ⟨u', ⟨hu'_cl_gap, hu'_not_14⟩, rfl⟩, ?_⟩
      rintro ⟨u'', hu''_r2, hEq_emb⟩
      exact hu'_not_r2 (hInj_tetEmb hEq_emb ▸ hu''_r2)

  have hRpush_id_Y : ∀ y ∈ Y_ext, R_push y = y := by
    intro y hy
    have hle : σ_t0 y ≤ (1 - r₂) / 4 := (hYext_eq ▸ hy).2
    dsimp only [R_push]; rw [if_pos hle]

  haveI : CompactSpace ↥M₁_ext.carrier := isCompact_iff_compactSpace.mp (hComp_carr M₁_ext)
  let e_ext : ↥M₁_ext.carrier ≃ ↥(ι₁_ext '' M₁_ext.carrier) :=
    Equiv.ofBijective
      (fun w => ⟨ι₁_ext w.1, Set.mem_image_of_mem ι₁_ext w.2⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (hInj_ι1ext w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
  have hCont_eext : Continuous ⇑e_ext :=
    (hCont_ι1ext.comp continuous_subtype_val).subtype_mk _
  have hCont_eext_symm : Continuous ⇑e_ext.symm :=
    hCont_eext.continuous_symm_of_equiv_compact_to_t2
  let ι₁_ext_inv : (Fin W₁₁.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun z =>
    if hz : z ∈ ι₁_ext '' M₁_ext.carrier then (e_ext.symm ⟨z, hz⟩).1 else 0
  have hCont_ext_inv : ContinuousOn ι₁_ext_inv (ι₁_ext '' M₁_ext.carrier) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : (ι₁_ext '' M₁_ext.carrier).domRestrict ι₁_ext_inv =
        fun z : ↥(ι₁_ext '' M₁_ext.carrier) => (e_ext.symm z).1 := by
      funext ⟨z, hz⟩; simp only [Set.domRestrict, ι₁_ext_inv, hz, ↓reduceDIte]
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eext_symm
  have hMaps_ext_inv : Set.MapsTo ι₁_ext_inv (ι₁_ext '' M₁_ext.carrier) M₁_ext.carrier := by
    intro z hz; simp only [ι₁_ext_inv, hz, ↓reduceDIte]; exact (e_ext.symm ⟨z, hz⟩).2
  have hLeft_ext : ∀ w ∈ M₁_ext.carrier, ι₁_ext_inv (ι₁_ext w) = w := by
    intro w hw
    have hz : ι₁_ext w ∈ ι₁_ext '' M₁_ext.carrier := Set.mem_image_of_mem ι₁_ext hw
    simp only [ι₁_ext_inv, hz, ↓reduceDIte]
    exact congrArg Subtype.val (e_ext.symm_apply_apply ⟨w, hw⟩)

  let r_ext : (Fin M₁.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun m => ι₁_ext_inv (R_push (ι₁ m))
  have hCont_rext : ContinuousOn r_ext M₁.carrier :=
    hCont_ext_inv.comp
      ((hCont_Rpush_W.mono hM1_sub_W).comp hCont_ι1.continuousOn (Set.mapsTo_image ι₁ M₁.carrier))
      (hMaps_Rpush.comp (Set.mapsTo_image ι₁ M₁.carrier))
  have hMaps_rext : Set.MapsTo r_ext M₁.carrier M₁_ext.carrier :=
    hMaps_ext_inv.comp (hMaps_Rpush.comp (Set.mapsTo_image ι₁ M₁.carrier))
  have hRext_sec : ∀ w ∈ M₁_ext.carrier, r_ext (ι₁_inv (ι₁_ext w)) = w := by
    intro w hw
    have hzY : ι₁_ext w ∈ Y_ext := hMaps_ι1ext_Y hw
    dsimp only [r_ext]
    rw [hRight_ι1 (ι₁_ext w) (hYext_sub_M1 hzY), hRpush_id_Y (ι₁_ext w) hzY, hLeft_ext w hw]

  
  have hLoopRefl_ext : ∀ γ : ℝ → (Fin M₁_ext.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
      IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (γ t)).2) →
      IsZHNullhomotopicLoopIn M₁_ext.carrier γ := by
    intro γ hγ_cont hγ_cl hγ_maps hγ_null
    let γ_M1 : ℝ → (Fin M₁.n → ℝ) := fun t => ι₁_inv (ι₁_ext (γ t))
    have hMaps_ιext_γ : Set.MapsTo (fun t => ι₁_ext (γ t))
        (Set.Icc (0 : ℝ) 1) (ι₁ '' M₁.carrier) :=
      fun t ht => hYext_sub_M1 (hMaps_ι1ext_Y (hγ_maps ht))
    have hCont_γM1 : ContinuousOn γ_M1 (Set.Icc (0 : ℝ) 1) :=
      hCont_ι1inv.comp (hCont_ι1ext.comp_continuousOn hγ_cont) hMaps_ιext_γ
    have hCl_γM1 : γ_M1 0 = γ_M1 1 := by dsimp only [γ_M1]; rw [hγ_cl]
    have hMaps_γM1 : Set.MapsTo γ_M1 (Set.Icc (0 : ℝ) 1) M₁.carrier :=
      hMaps_ι1inv.comp hMaps_ιext_γ
    have hProj_γM1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (Φ_hat₁ (γ_M1 t)).2 = (H₁ (0, γ t)).2 := by
      intro t ht
      have h1 := congrArg Prod.snd (hΦhat1_eq (γ_M1 t) (hMaps_γM1 ht))
      dsimp only [γ_M1] at h1
      rw [hRight_ι1 (ι₁_ext (γ t)) (hMaps_ιext_γ ht)] at h1
      exact h1.trans (congrArg Prod.snd (hH1_ends (γ t) (hγ_maps ht)).1).symm

    obtain ⟨K_null, p₀, _, hCont_Knull, _, hKnull_loop, hKnull_ends⟩ := hγ_null
    let K_comb : ℝ × ℝ → wtTorus2 := fun q =>
      if q.1 ≤ 1 / 2 then (H₁ (2 * q.1, γ q.2)).2 else K_null (2 * q.1 - 1, q.2)

    have hCont_Kcomb : ContinuousOn K_comb (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      let Q_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
      let Q_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      have hCl_Qlo : IsClosed Q_lo := isClosed_Icc.prod isClosed_Icc
      have hCl_Qhi : IsClosed Q_hi := isClosed_Icc.prod isClosed_Icc
      have hEq_Q : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = Q_lo ∪ Q_hi := by
        ext ⟨s, t⟩
        simp only [Q_lo, Q_hi, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨⟨hs0, hs1⟩, ht⟩
          rcases le_total s (1 / 2) with hle | hge
          · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
          · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
        · rintro (⟨⟨hs0, hle⟩, ht⟩ | ⟨⟨hge, hs1⟩, ht⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht⟩
          · exact ⟨⟨by linarith, hs1⟩, ht⟩
      rw [hEq_Q]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_Qlo hCl_Qhi
      · have hCont_qlo1 : Continuous (fun q : ℝ × ℝ => 2 * q.1) :=
          continuous_const.mul continuous_fst
        have hCont_qlo : ContinuousOn (fun q : ℝ × ℝ => (2 * q.1, γ q.2)) Q_lo :=
          hCont_qlo1.continuousOn.prodMk
            (hγ_cont.comp continuous_snd.continuousOn (fun q hq => hq.2))
        refine (continuous_snd.comp_continuousOn
          (hCont_H1.comp hCont_qlo
            (fun q hq => ⟨⟨by dsimp; linarith [hq.1.1], by dsimp; linarith [hq.1.2]⟩,
              hγ_maps hq.2⟩))).congr ?_
        intro q hq
        simp only [K_comb, if_pos hq.1.2]
        rfl
      · have hCont_qhi : Continuous (fun q : ℝ × ℝ => (2 * q.1 - 1, q.2)) :=
          ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
        refine (hCont_Knull.comp hCont_qhi.continuousOn
          (fun q hq => ⟨⟨by dsimp; linarith [hq.1.1], by dsimp; linarith [hq.1.2]⟩, hq.2⟩)).congr ?_
        intro q hq
        dsimp only [K_comb, Function.comp_apply]
        by_cases hle : q.1 ≤ 1 / 2
        · rw [if_pos hle]
          have heq_s : q.1 = 1 / 2 := le_antisymm hle hq.1.1
          rw [heq_s]
          norm_num
          rw [(hH1_ends (γ q.2) (hγ_maps hq.2)).2]
          exact (hKnull_ends q.2 hq.2).1.symm
        · rw [if_neg hle]

    have hKcomb_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, K_comb (s, 0) = K_comb (s, 1) := by
      intro s hs
      dsimp only [K_comb]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle, if_pos hle, hγ_cl]
      · rw [if_neg hle, if_neg hle]
        exact hKnull_loop (2 * s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩

    let q_base : wtTorus2 := (H₁ (0, γ 0)).2
    let K_based : ℝ × ℝ → wtTorus2 := fun q => K_comb q - K_comb (q.1, 0) + q_base
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hCont_Kbased : ContinuousOn K_based (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (hCont_Kcomb.sub
        (hCont_Kcomb.comp (continuous_fst.prodMk continuous_const).continuousOn
          (fun q hq => ⟨hq.1, h0_Icc⟩))).add continuousOn_const

    have hNull_γM1 : IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₁ (γ_M1 t)).2) := by
      refine ⟨K_based, q_base, Set.mem_univ _, hCont_Kbased,
        fun _ _ _ _ => Set.mem_univ _, ?_, ?_⟩
      · intro s hs
        dsimp only [K_based]
        rw [hKcomb_loop s hs]
      · intro t ht
        refine ⟨?_, ?_⟩
        · dsimp only [K_based, K_comb]
          rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          norm_num
          rw [sub_add_cancel, hProj_γM1 t ht]
        · dsimp only [K_based, K_comb]
          rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          norm_num
          rw [(hKnull_ends t ht).2, (hKnull_ends 0 h0_Icc).2, sub_self]

    obtain ⟨H_M1, m₀, hm₀_mem, hCont_HM1, hMaps_HM1, hHM1_loop, hHM1_ends⟩ :=
      hLoopRefl1 γ_M1 hCont_γM1 hCl_γM1 hMaps_γM1 hNull_γM1

    refine ⟨fun q => r_ext (H_M1 q), r_ext m₀, hMaps_rext hm₀_mem,
      hCont_rext.comp hCont_HM1 (fun q hq => hMaps_HM1 q.1 hq.1 q.2 hq.2),
      fun s hs t ht => hMaps_rext (hMaps_HM1 s hs t ht),
      fun s hs => congrArg r_ext (hHM1_loop s hs), ?_⟩
    intro t ht
    obtain ⟨h0_t, h1_t⟩ := hHM1_ends t ht
    refine ⟨?_, congrArg r_ext h1_t⟩
    dsimp only
    rw [h0_t]
    exact hRext_sec (γ t) (hγ_maps ht)

  exact ⟨φ₁, H₁, hCont_φ1, hCont_H1, hH1_ends, hφ1_Tm, hφ1_Tp, hφ1_r3, hφ1_pa, hLoopRefl_ext⟩


theorem slab_box_gl2_alignment_and_collar_split : ∀ (W₁₁ M₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
      (f_minus₁ : Finset (Fin M₁.n))
      (g₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ_hat₁ : (Fin M₁.n → ℝ) → ℝ × wtTorus2),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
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
      ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      M₁.isBdryFace f_minus₁ →
      zhSimplexCarrier M₁.n f_minus₁ ⊆ B_in₁ →
      ι₁ '' zhSimplexCarrier M₁.n f_minus₁ =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} →
      (∃ A_m₁ : R3 →ᵃ[ℝ] (Fin M₁.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_m₁ u ∈ zhSimplexCarrier M₁.n f_minus₁ ∧
          ι₁ (A_m₁ u) = zhStdTetEmbed W₁₁.n t₀ u) →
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
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      ContinuousOn Φ_hat₁ M₁.carrier →
      (∀ w ∈ M₁.carrier, (QuotientAddGroup.mk (Φ_hat₁ w).1, (Φ_hat₁ w).2) = Φ₁₁' (ι₁ w)) →
      (∀ γ : ℝ → (Fin M₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₁ (γ t)).2) →
        IsZHNullhomotopicLoopIn M₁.carrier γ) →
      ∃ (r₂ r₃ : ℝ)
        (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
        (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
        (M₁_ext M_col : ZHCombMan3)
        (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T'_minus T'_plus S_mid₁ : Set (Fin M₁_ext.n → ℝ))
        (S_mid_col B_in_col : Set (Fin M_col.n → ℝ))
        (f_minus_col : Finset (Fin M_col.n))
        (v_r2₁ v_r3₁ : Fin 4 → Fin M₁_ext.n)
        (w_r2 w_r1 : Fin 4 → Fin M_col.n)
        (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
        (H₁ : ℝ × (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2),
        3 / 8 < r₂ ∧
        r₂ < r₃ ∧
        r₃ < 1 / 2 ∧
        Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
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
        IsZHOrientablePLMan3 M₁_ext ∧
        IsPreconnected M₁_ext.carrier ∧
        Set.InjOn ι₁_ext M₁_ext.carrier ∧
        ι₁_ext '' M₁_ext.carrier =
          (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) ∧
        Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        IsClosed T'_minus ∧
        IsClosed T'_plus ∧
        IsClosed S_mid₁ ∧
        Disjoint T'_minus T'_plus ∧
        Disjoint T'_minus S_mid₁ ∧
        Disjoint T'_plus S_mid₁ ∧
        M₁_ext.bdryCarrier = T'_minus ∪ T'_plus ∪ S_mid₁ ∧
        ι₁_ext '' T'_minus = ι₁ '' T_minus ∧
        ι₁_ext '' T'_plus = ι₁ '' T_plus ∧
        wtHasOuterShell12 W₁₁ M₁_ext t₀ ι₁_ext S_mid₁ r₂ r₃ v_r2₁ v_r3₁ ∧
        IsZHOrientablePLMan3 M_col ∧
        IsPreconnected M_col.carrier ∧
        Set.InjOn ι_col M_col.carrier ∧
        ι_col '' M_col.carrier =
          zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) ∧
        IsClosed S_mid_col ∧
        IsClosed B_in_col ∧
        Disjoint S_mid_col B_in_col ∧
        M_col.bdryCarrier = S_mid_col ∪ B_in_col ∧
        ι_col '' B_in_col = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        wtHasInnerShell12 W₁₁ M_col t₀ ι_col S_mid_col (5 / 16) r₂ w_r2 w_r1 ∧
        M_col.isBdryFace f_minus_col ∧
        zhSimplexCarrier M_col.n f_minus_col ⊆ B_in_col ∧
        ι_col '' zhSimplexCarrier M_col.n f_minus_col =
          zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
            {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
        (∃ A_m_col : R3 →ᵃ[ℝ] (Fin M_col.n → ℝ),
          ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
            A_m_col u ∈ zhSimplexCarrier M_col.n f_minus_col ∧
            ι_col (A_m_col u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
        ContinuousOn φ₁ M₁_ext.carrier ∧
        ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) ∧
        (∀ w ∈ M₁_ext.carrier,
          (QuotientAddGroup.mk (H₁ (0, w)).1, (H₁ (0, w)).2) = Φ₁₁' (ι₁_ext w) ∧
          H₁ (1, w) = φ₁ w) ∧
        (∀ w ∈ T'_minus,
          (φ₁ w).1 = -(1 / 8 : ℝ) ∧
          (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) ∧
        (∀ w ∈ T'_plus,
          (φ₁ w).1 = (1 / 8 : ℝ) ∧
          (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) ∧
        (∀ w ∈ M₁_ext.carrier,
          ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → φ₁ w = (0, 0)) ∧
        (∀ t ∈ M₁_ext.tets,
          ∃ A_t : R3 →ᵃ[ℝ] R3,
            (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_t u - A_t v‖ < 1 / 16) ∧
            ∀ u ∈ stdTetSet3,
              let y := A_t u
              φ₁ (zhStdTetEmbed M₁_ext.n t u) =
                (y 0, (QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2)))) ∧
        (∀ γ : ℝ → (Fin M₁_ext.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (γ t)).2) →
          IsZHNullhomotopicLoopIn M₁_ext.carrier γ) :=
by
  classical
  letI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  intro W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁ f_minus₁ g₁_slab g₁_slab_inv
    Φ₁₁' Φ₁₁'_inv Φ_hat₁ P₁ B_slab_neg B_slab_pos
    hMan_W _hBdry_W _hPre_W ht₀ hMan_M1 hPre_M1 hInj_ι1 hComp_X1
    hDisj_X1 hDisj_M1 hUnion_M1
    hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1 hImg_Bin1
    hf_minus1_bdry _hf_minus1_sub hf_minus1_img _hAm1 hInter_X1M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_Tm hImg_Tp hPA_neg hPA_pos
    hCont_Φ11' hCont_Φ11'inv hMaps_Φ11'inv hLeft_Φ11' hRight_Φ11'
    hCont_Φhat1 hΦhat1_eq hLoopRefl1

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  
  have hComp_carr : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hComp_simp : ∀ s : Finset (Fin K.n), IsCompact (zhSimplexCarrier K.n s) := by
      intro s
      let K_box : Set (Fin K.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hCl_simp : IsClosed (zhSimplexCarrier K.n s) := by
        have hEq : zhSimplexCarrier K.n s =
            (⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K.n → ℝ | (∑ i : Fin K.n, w i) = 1} ∩
            (⋂ i : Fin K.n, {w : Fin K.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
            continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hUniv : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hUniv]
          exact isClosed_univ
        · have hZero : {w : Fin K.n → ℝ | i ∉ s → w i = 0} = {w : Fin K.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hZero]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      rw [← hw.2.1]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    have hEq_carr : K.carrier =
        ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact K.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K z ⟨f, hf_bdry, hzf⟩
    have hlen_pos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; decide
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_mem, hzf.1, hzf.2.1, fun i hi => hzf.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hTm_sub_M1 : T_minus ⊆ M₁.carrier := fun w hw =>
    hBdry_sub_carr M₁ (hBdry_M1 ▸ Or.inl (Or.inl hw))
  have hTp_sub_M1 : T_plus ⊆ M₁.carrier := fun w hw =>
    hBdry_sub_carr M₁ (hBdry_M1 ▸ Or.inl (Or.inr hw))
  have hBin_sub_M1 : B_in₁ ⊆ M₁.carrier := fun w hw =>
    hBdry_sub_carr M₁ (hBdry_M1 ▸ Or.inr hw)

  have hX1_sub_W : X₁ ⊆ W₁₁.carrier := fun z hz => hUnion_M1 ▸ Or.inl (Or.inl hz)
  have hM1_sub_W : ι₁ '' M₁.carrier ⊆ W₁₁.carrier := fun z hz => hUnion_M1 ▸ Or.inl (Or.inr hz)
  have hHom14_sub_W : zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4) ⊆ W₁₁.carrier :=
    fun z hz => hUnion_M1 ▸ Or.inr hz

  
  let v₀ : Fin W₁₁.n := t₀.1
  let v₁ : Fin W₁₁.n := t₀.2.1
  let v₂ : Fin W₁₁.n := t₀.2.2.1
  let v₃ : Fin W₁₁.n := t₀.2.2.2
  have hCard_t0 : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
  have hCard3_le : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (by simp))))
  have hv01 : v₀ ≠ v₁ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx
      simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃)
    omega
  have hv02 : v₀ ≠ v₂ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx
      simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃)
    omega
  have hv03 : v₀ ≠ v₃ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₁, v₂, v₃} := by
      intro x hx
      simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₁ v₂ v₃)
    omega
  have hv12 : v₁ ≠ v₂ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx
      simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₂ v₃)
    omega
  have hv13 : v₁ ≠ v₃ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₂, v₃} := by
      intro x hx
      simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₂ v₃)
    omega
  have hv23 : v₂ ≠ v₃ := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {v₀, v₁, v₃} := by
      intro x hx
      simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr rfl)
    have hle := le_trans (Finset.card_le_card hsub) (hCard3_le v₀ v₁ v₃)
    omega

  have hEmb_v0 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u v₀ = 1 - u 0 - u 1 - u 2 := by
    intro u
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
      hv01, hv02, hv03, Ne.symm hv01, Ne.symm hv02, Ne.symm hv03]
  have hEmb_v1 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u v₁ = u 0 := by
    intro u
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
      hv01, hv12, hv13, Ne.symm hv01, Ne.symm hv12, Ne.symm hv13]
  have hEmb_v2 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u v₂ = u 1 := by
    intro u
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
      hv02, hv12, hv23, Ne.symm hv02, Ne.symm hv12, Ne.symm hv23]
  have hEmb_v3 : ∀ u : R3, zhStdTetEmbed W₁₁.n t₀ u v₃ = u 2 := by
    intro u
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃,
      hv03, hv13, hv23, Ne.symm hv03, Ne.symm hv13, Ne.symm hv23]
  have hEmb_out : ∀ u : R3, ∀ i : Fin W₁₁.n, i ∉ zhTetFinset t₀ →
      zhStdTetEmbed W₁₁.n t₀ u i = 0 := by
    intro u i hi
    have hi0 : i ≠ v₀ := fun h => hi (by simp [zhTetFinset, v₀, h])
    have hi1 : i ≠ v₁ := fun h => hi (by simp [zhTetFinset, v₁, h])
    have hi2 : i ≠ v₂ := fun h => hi (by simp [zhTetFinset, v₂, h])
    have hi3 : i ≠ v₃ := fun h => hi (by simp [zhTetFinset, v₃, h])
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply, v₀, v₁, v₂, v₃, hi0, hi1, hi2, hi3]

  let π_t0 : (Fin W₁₁.n → ℝ) →ₗ[ℝ] R3 := fc1scTetReadout t₀
  let σ_t0 : (Fin W₁₁.n → ℝ) → ℝ := fc1scTetMinCoord t₀

  have hCont_π : Continuous π_t0 := π_t0.continuous_of_finiteDimensional
  have hCont_σ : Continuous σ_t0 :=
    (((continuous_apply v₀).min (continuous_apply v₁)).min
      ((continuous_apply v₂).min (continuous_apply v₃)))
  have hCont_tetEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq_emb : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      funext u; simp [zhStdTetEmbed, zhTetBaryComb]
    rw [hEq_emb]
    exact (((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const) |>.add
      ((hCont_coord 2).smul continuous_const)

  have hπ_emb : ∀ u : R3, π_t0 (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    ext i
    fin_cases i
    · change (BraidClosure.mkR3 (zhStdTetEmbed W₁₁.n t₀ u v₁) _ _) 0 = u 0
      rw [hmk0, hEmb_v1]
    · change (BraidClosure.mkR3 _ (zhStdTetEmbed W₁₁.n t₀ u v₂) _) 1 = u 1
      rw [hmk1, hEmb_v2]
    · change (BraidClosure.mkR3 _ _ (zhStdTetEmbed W₁₁.n t₀ u v₃)) 2 = u 2
      rw [hmk2, hEmb_v3]

  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    intro u₁ u₂ h
    rw [← hπ_emb u₁, ← hπ_emb u₂, h]

  have hσ_emb : ∀ u : R3,
      σ_t0 (zhStdTetEmbed W₁₁.n t₀ u) =
        min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) := by
    intro u
    change min (min (zhStdTetEmbed W₁₁.n t₀ u v₀) (zhStdTetEmbed W₁₁.n t₀ u v₁))
      (min (zhStdTetEmbed W₁₁.n t₀ u v₂) (zhStdTetEmbed W₁₁.n t₀ u v₃)) = _
    rw [hEmb_v0, hEmb_v1, hEmb_v2, hEmb_v3]

  have hEmb_mem_simp : ∀ u ∈ stdTetSet3,
      zhStdTetEmbed W₁₁.n t₀ u ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro u ⟨hu0, hu1, hu2, hus⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl
        · rw [hEmb_v0]; linarith
        · rw [hEmb_v1]; exact hu0
        · rw [hEmb_v2]; exact hu1
        · rw [hEmb_v3]; exact hu2
      · rw [hEmb_out u i h]
    · have hSingleSum : ∀ j : Fin W₁₁.n,
          ∑ x : Fin W₁₁.n, (Pi.single j (1 : ℝ) : Fin W₁₁.n → ℝ) x = 1 :=
        fun j => by simp
      have hEq_fn : zhStdTetEmbed W₁₁.n t₀ u =
          (1 - u 0 - u 1 - u 2) • (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) +
          u 0 • (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) +
          u 1 • (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) +
          u 2 • (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) := by
        funext x
        simp [zhStdTetEmbed, zhTetBaryComb]
      rw [hEq_fn]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSingleSum]
      ring
    · intro i hi
      exact hEmb_out u i hi

  have hSimp_t0_eq : ∀ z ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀),
      z = zhStdTetEmbed W₁₁.n t₀ (π_t0 z) ∧ π_t0 z ∈ stdTetSet3 := by
    intro z hz
    have hsum_t0 : ∑ i ∈ zhTetFinset t₀, z i = 1 := by
      have hsub := Finset.sum_subset (Finset.subset_univ (zhTetFinset t₀))
        (fun i _ hi => hz.2.2 i hi)
      rw [hsub, hz.2.1]
    have hmem0 : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin W₁₁.n)) := by
      simp [hv01, hv02, hv03]
    have hmem1 : v₁ ∉ ({v₂, v₃} : Finset (Fin W₁₁.n)) := by
      simp [hv12, hv13]
    have hmem2 : v₂ ∉ ({v₃} : Finset (Fin W₁₁.n)) := by
      simp [hv23]
    have hsum4 : z v₀ + z v₁ + z v₂ + z v₃ = 1 := by
      change ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin W₁₁.n)), z i = 1 at hsum_t0
      rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
        Finset.sum_singleton] at hsum_t0
      linarith
    have hπ0 : (π_t0 z) 0 = z v₁ := rfl
    have hπ1 : (π_t0 z) 1 = z v₂ := rfl
    have hπ2 : (π_t0 z) 2 = z v₃ := rfl
    refine ⟨?_, ?_⟩
    · ext i
      by_cases hi : i ∈ zhTetFinset t₀
      · simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [hEmb_v0, hπ0, hπ1, hπ2]; linarith
        · rw [hEmb_v1, hπ0]
        · rw [hEmb_v2, hπ1]
        · rw [hEmb_v3, hπ2]
      · rw [hz.2.2 i hi, hEmb_out _ i hi]
    · refine ⟨by rw [hπ0]; exact hz.1 v₁, by rw [hπ1]; exact hz.1 v₂,
        by rw [hπ2]; exact hz.1 v₃, ?_⟩
      rw [hπ0, hπ1, hπ2]
      linarith [hz.1 v₀]

  have hUnique_t0 : ∀ z ∈ W₁₁.carrier, 0 < σ_t0 z →
      z ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro z ⟨t', ht', hzt'⟩ hpos
    have hpos01 : 0 < min (z v₀) (z v₁) := lt_of_lt_of_le hpos (min_le_left _ _)
    have hpos23 : 0 < min (z v₂) (z v₃) := lt_of_lt_of_le hpos (min_le_right _ _)
    have hz0 : 0 < z v₀ := lt_of_lt_of_le hpos01 (min_le_left _ _)
    have hz1 : 0 < z v₁ := lt_of_lt_of_le hpos01 (min_le_right _ _)
    have hz2 : 0 < z v₂ := lt_of_lt_of_le hpos23 (min_le_left _ _)
    have hz3 : 0 < z v₃ := lt_of_lt_of_le hpos23 (min_le_right _ _)
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t' := by
      intro x hx
      simp only [zhTetFinset, v₀, v₁, v₂, v₃, Finset.mem_insert, Finset.mem_singleton] at hx
      by_contra hni
      have hzero := hzt'.2.2 x hni
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
    have hCard_t' : (zhTetFinset t').card = 4 := hMan_W.2.2.1 t' ht'
    have hEq_set : zhTetFinset t₀ = zhTetFinset t' :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rwa [hEq_set]

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ (1 - α) / 4 ≤ σ_t0 (zhStdTetEmbed W₁₁.n t₀ u) := by
    intro α hα0 hα1 u
    rw [hσ_emb]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      have hu_i : ∀ i : Fin 3,
          ((1 - α) • wtBary3 + α • v) i = (1 - α) * (1 / 4) + α * v i := by
        refine hFin3 ?_ ?_ ?_ <;>
          simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      rw [hu_i 0, hu_i 1, hu_i 2]
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith
    · intro hle
      have hle01 := le_trans hle (min_le_left _ _)
      have hle23 := le_trans hle (min_le_right _ _)
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := le_trans hle01 (min_le_left _ _)
      have h1 : (1 - α) / 4 ≤ u 0 := le_trans hle01 (min_le_right _ _)
      have h2 : (1 - α) / 4 ≤ u 1 := le_trans hle23 (min_le_left _ _)
      have h3 : (1 - α) / 4 ≤ u 2 := le_trans hle23 (min_le_right _ _)
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0),
          div_nonneg (by linarith) (le_of_lt hα0), ?_⟩
        dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_le_one hα0]
        linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ (1 - α) / 4 < σ_t0 (zhStdTetEmbed W₁₁.n t₀ u) := by
    intro α hα0 hα1 u
    rw [hσ_emb]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      have hu_i : ∀ i : Fin 3,
          ((1 - α) • wtBary3 + α • v) i = (1 - α) * (1 / 4) + α * v i := by
        refine hFin3 ?_ ?_ ?_ <;>
          simp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
      rw [hu_i 0, hu_i 1, hu_i 2]
      refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> nlinarith
    · intro hlt
      have hlt01 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hlt23 := lt_of_lt_of_le hlt (min_le_right _ _)
      have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := lt_of_lt_of_le hlt01 (min_le_left _ _)
      have h1 : (1 - α) / 4 < u 0 := lt_of_lt_of_le hlt01 (min_le_right _ _)
      have h2 : (1 - α) / 4 < u 1 := lt_of_lt_of_le hlt23 (min_le_left _ _)
      have h3 : (1 - α) / 4 < u 2 := lt_of_lt_of_le hlt23 (min_le_right _ _)
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_pos (by linarith) hα0, div_pos (by linarith) hα0,
          div_pos (by linarith) hα0, ?_⟩
        dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_lt_one hα0]
        linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hCarr_closedHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α ↔ (1 - α) / 4 ≤ σ_t0 z := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hClosedHom_iff hα0 hα1 u).mp hu
    · intro hle
      have hpos : 0 < σ_t0 z := lt_of_lt_of_le (by linarith) hle
      obtain ⟨hz_eq, _⟩ := hSimp_t0_eq z (hUnique_t0 z hz hpos)
      refine ⟨π_t0 z, ?_, hz_eq.symm⟩
      rw [hClosedHom_iff hα0 hα1, ← hz_eq]
      exact hle

  have hCarr_openHom_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α ↔ (1 - α) / 4 < σ_t0 z := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hOpenHom_iff hα0 hα1 u).mp hu
    · intro hlt
      have hpos : 0 < σ_t0 z := lt_trans (by linarith) hlt
      obtain ⟨hz_eq, _⟩ := hSimp_t0_eq z (hUnique_t0 z hz hpos)
      refine ⟨π_t0 z, ?_, hz_eq.symm⟩
      rw [hOpenHom_iff hα0 hα1, ← hz_eq]
      exact hlt

  have hHomMono : ∀ {α β : ℝ}, 0 < α → α ≤ β → β < 1 →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hαβ hβ u hu
    rw [hClosedHom_iff (lt_of_lt_of_le hα hαβ) hβ]
    exact le_trans (by linarith) ((hClosedHom_iff hα (lt_of_le_of_lt hαβ hβ) u).mp hu)

  have hHomSubStd : ∀ {α : ℝ}, 0 < α → α < 1 → wtClosedHomTet α ⊆ stdTetSet3 := by
    intro α hα0 hα1 u hu
    have hle := (hClosedHom_iff hα0 hα1 u).mp hu
    rw [hσ_emb] at hle
    have hle01 := le_trans hle (min_le_left _ _)
    have hle23 := le_trans hle (min_le_right _ _)
    have h0 := le_trans hle01 (min_le_left _ _)
    have h1 := le_trans hle01 (min_le_right _ _)
    have h2 := le_trans hle23 (min_le_left _ _)
    have h3 := le_trans hle23 (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  
  have hAlphaGapEx : ∃ α_gap : ℝ,
      3 / 8 < α_gap ∧ α_gap < 1 / 2 ∧
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) := by
    by_cases hne : X₁.Nonempty
    · obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        hComp_X1.exists_isMaxOn hne hCont_σ.continuousOn
      have hz_max' : ∀ z ∈ X₁, σ_t0 z ≤ σ_t0 z_max := isMaxOn_iff.mp hz_max
      have hz_lt : σ_t0 z_max < 5 / 32 := by
        have hnot : z_max ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8) :=
          Set.disjoint_left.mp hDisj_X1 hz_max_mem
        rw [hCarr_closedHom_iff (by norm_num) (by norm_num) z_max (hX1_sub_W hz_max_mem)] at hnot
        linarith
      let μ_gap : ℝ := max (9 / 64) ((σ_t0 z_max + 5 / 32) / 2)
      have hμ_lo : 9 / 64 ≤ μ_gap := le_max_left _ _
      have hμ_hi : μ_gap < 5 / 32 := max_lt (by norm_num) (by linarith)
      have hμ_gt : σ_t0 z_max < μ_gap := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      let α_gap : ℝ := 1 - 4 * μ_gap
      have hα_lo : 3 / 8 < α_gap := by dsimp [α_gap]; linarith
      have hα_hi : α_gap < 1 / 2 := by dsimp [α_gap]; linarith
      refine ⟨α_gap, hα_lo, hα_hi, Set.disjoint_left.mpr ?_⟩
      intro z hz hmem
      rw [hCarr_closedHom_iff (by linarith) (by linarith) z (hX1_sub_W hz)] at hmem
      have hle_z := hz_max' z hz
      have hEq_μ : (1 - α_gap) / 4 = μ_gap := by dsimp [α_gap]; ring
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨7 / 16, by norm_num, by norm_num, ?_⟩
      rw [hne]
      exact Set.disjoint_left.mpr (fun _ h => False.elim h)

  obtain ⟨α_gap, hα_gap_gt, hα_gap_lt, hDisj_X1_gap⟩ := hAlphaGapEx
  let δ_g : ℝ := α_gap - 3 / 8
  let r₂ : ℝ := 3 / 8 + δ_g / 4
  let r₃ : ℝ := 3 / 8 + 2 * δ_g / 4
  let r_mid : ℝ := 3 / 8 + 3 * δ_g / 4
  have hr₂_gt : 3 / 8 < r₂ := by dsimp [r₂, δ_g]; linarith
  have hr₂_lt_r₃ : r₂ < r₃ := by dsimp [r₂, r₃, δ_g]; linarith
  have hr₃_lt_mid : r₃ < r_mid := by dsimp [r₃, r_mid, δ_g]; linarith
  have hmid_lt_gap : r_mid < α_gap := by dsimp [r_mid, δ_g]; linarith
  have hr₃_lt_half : r₃ < 1 / 2 := by linarith

  have hDisj_X1_r3 : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) :=
    hDisj_X1_gap.mono_right
      (Set.image_mono (hHomMono (by linarith) (by linarith) (by linarith)))

  have hDisj_Tpm_gap :
      Disjoint (ι₁ '' (T_minus ∪ T_plus)) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) := by
    refine hDisj_X1_gap.mono_left ?_
    rw [← hInter_X1M1]
    exact Set.inter_subset_left

  have hCollar_in_M1 :
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet (1 / 4)) ⊆
        ι₁ '' M₁.carrier := by
    rintro z ⟨u, ⟨hu_cl, hu_not_op⟩, rfl⟩
    have hu_std : u ∈ stdTetSet3 := hHomSubStd (by linarith) (by linarith) hu_cl
    have hz_W : zhStdTetEmbed W₁₁.n t₀ u ∈ W₁₁.carrier :=
      ⟨t₀, ht₀, hEmb_mem_simp u hu_std⟩
    rw [← hUnion_M1] at hz_W
    rcases hz_W with (hzX | hzM) | ⟨u', hu'_14, hEq_emb⟩
    · exact False.elim (Set.disjoint_left.mp hDisj_X1_gap hzX ⟨u, hu_cl, rfl⟩)
    · exact hzM
    · have hu_eq : u' = u := hInj_tetEmb hEq_emb
      rw [hu_eq] at hu'_14
      have hz_bdry : zhStdTetEmbed W₁₁.n t₀ u ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) :=
        ⟨u, ⟨hu'_14, hu_not_op⟩, rfl⟩
      rw [← hImg_Bin1] at hz_bdry
      exact Set.image_mono hBin_sub_M1 hz_bdry

  
  let P_minus : Set Torus3 :=
    torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)}
  let P_plus : Set Torus3 :=
    torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)}
  let e_slab : Torus3 → Torus3 := Φ₁₁' ∘ g₁_slab_inv
  let M_hat₁ : Set (Fin W₁₁.n → ℝ) :=
    (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4))
  let K_comp : Set Torus3 := Φ₁₁' '' M_hat₁

  have hCont_eslab : ContinuousOn e_slab P₁ :=
    hCont_Φ11'.comp hCont_g1inv (hMaps_g1inv.mono_right hX1_sub_W)

  have hInj_Φ11' : Set.InjOn Φ₁₁' W₁₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = Φ₁₁'_inv (Φ₁₁' w₁) := (hLeft_Φ11' w₁ hw₁).symm
      _ = Φ₁₁'_inv (Φ₁₁' w₂) := congrArg Φ₁₁'_inv hEq
      _ = w₂ := hLeft_Φ11' w₂ hw₂

  have hInj_eslab : Set.InjOn e_slab P₁ := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hg_eq : g₁_slab_inv q₁ = g₁_slab_inv q₂ :=
      hInj_Φ11' (hX1_sub_W (hMaps_g1inv hq₁)) (hX1_sub_W (hMaps_g1inv hq₂)) hEq
    calc q₁ = g₁_slab (g₁_slab_inv q₁) := (hRight_g1 q₁ hq₁).symm
      _ = g₁_slab (g₁_slab_inv q₂) := congrArg g₁_slab hg_eq
      _ = q₂ := hRight_g1 q₂ hq₂

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hCl_cube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hCompCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_cube1 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (1 : ℝ) ^ 2 := by
        intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    have hCl_tet : IsClosed stdTetSet3 :=
      (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine IsCompact.of_isClosed_subset hCompCube1 hCl_tet ?_
    rintro u ⟨hu0, hu1, hu2, hus⟩
    refine hFin3 ?_ ?_ ?_ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hConv_stdTet : Convex ℝ stdTetSet3 := by
    rintro x ⟨hx0, hx1, hx2, hxs⟩ y ⟨hy0, hy1, hy2, hys⟩ a b ha hb hab
    simp only [stdTetSet3, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
    calc (a * x 0 + b * y 0) + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
        = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hxs ha) (mul_le_mul_of_nonneg_left hys hb)
      _ = 1 := by linarith

  let hom14 : R3 → R3 := fun v => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v
  have hCont_hom14 : Continuous hom14 :=
    continuous_const.add
      ((continuous_const : Continuous (fun _ : R3 => (1 / 4 : ℝ))).smul continuous_id)
  have hEq_hom14 : wtClosedHomTet (1 / 4) = hom14 '' stdTetSet3 := by
    ext u
    simp only [wtClosedHomTet, hom14, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

  have hCont_ι1 : Continuous ι₁ := ι₁.continuous_of_finiteDimensional
  have hComp_Mhat1 : IsCompact M_hat₁ := by
    refine ((hComp_carr M₁).image hCont_ι1).union ?_
    rw [hEq_hom14]
    exact (hComp_stdTet.image hCont_hom14).image hCont_tetEmb

  have hMhat1_sub_W : M_hat₁ ⊆ W₁₁.carrier := Set.union_subset hM1_sub_W hHom14_sub_W

  have hComp_Kcomp : IsCompact K_comp :=
    hComp_Mhat1.image_of_continuousOn (hCont_Φ11'.mono hMhat1_sub_W)

  have hPre_Mhat1 : IsPreconnected M_hat₁ := by
    have hPre_left : IsPreconnected (ι₁ '' M₁.carrier) :=
      hPre_M1.image ι₁ hCont_ι1.continuousOn
    have hPre_right : IsPreconnected (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) := by
      rw [hEq_hom14]
      exact (hConv_stdTet.isPreconnected.image hom14 hCont_hom14.continuousOn).image
        (zhStdTetEmbed W₁₁.n t₀) hCont_tetEmb.continuousOn
    let w₀ : Fin W₁₁.n → ℝ := zhStdTetEmbed W₁₁.n t₀ (wtInnerTetVert 0)
    have hw₀_right : w₀ ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4) := by
      refine Set.mem_image_of_mem _ ⟨BraidClosure.mkR3 0 0 0, ?_, ?_⟩
      · simp [stdTetSet3, BraidClosure.mkR3]
      · change (3 / 4 : ℝ) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0 =
            (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • BraidClosure.mkR3 0 0 0
        norm_num
    have hw₀_left : w₀ ∈ ι₁ '' M₁.carrier := by
      have hw₀_hull : w₀ ∈ zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} :=
        Set.mem_image_of_mem _ (subset_convexHull ℝ _ (Or.inl rfl))
      rw [← hf_minus1_img] at hw₀_hull
      rcases hw₀_hull with ⟨z, hz_f, hzw₀⟩
      have hlen_pos : 0 < (M₁.tets.filter (fun t => decide (f_minus₁ ⊆ zhTetFinset t))).length := by
        rw [hf_minus1_bdry.2]; decide
      obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
      rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
      have hf_sub' : f_minus₁ ⊆ zhTetFinset t := of_decide_eq_true hf_sub
      refine ⟨z, ⟨t, ht_mem, hz_f.1, hz_f.2.1, fun i hi => hz_f.2.2 i (fun hif => hi (hf_sub' hif))⟩,
        hzw₀⟩
    exact hPre_left.union w₀ hw₀_left hw₀_right hPre_right

  have hPre_Kcomp : IsPreconnected K_comp :=
    hPre_Mhat1.image Φ₁₁' (hCont_Φ11'.mono hMhat1_sub_W)

  have hg1_inv_P1 : g₁_slab_inv '' P₁ = X₁ := by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hMaps_g1inv hq
    · intro hw
      exact ⟨g₁_slab w, hMaps_g1 hw, hLeft_g1 w hw⟩

  have hUnion_Kcomp : (e_slab '' P₁) ∪ K_comp = Set.univ := by
    have he_P1 : e_slab '' P₁ = Φ₁₁' '' X₁ := by
      dsimp [e_slab]
      rw [Set.image_comp, hg1_inv_P1]
    rw [he_P1]
    dsimp [K_comp, M_hat₁]
    rw [← Set.image_union, ← Set.union_assoc, hUnion_M1]
    ext p
    constructor
    · intro _; exact Set.mem_univ p
    · intro _
      exact ⟨Φ₁₁'_inv p, hMaps_Φ11'inv (Set.mem_univ p), hRight_Φ11' p⟩

  have hInter_Kcomp : (e_slab '' P₁) ∩ K_comp = e_slab '' (P_minus ∪ P_plus) := by
    have he_P1 : e_slab '' P₁ = Φ₁₁' '' X₁ := by
      dsimp [e_slab]; rw [Set.image_comp, hg1_inv_P1]
    have hDisj_X1_14 : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) :=
      hDisj_X1.mono_right
        (Set.image_mono (hHomMono (by norm_num) (by norm_num) (by norm_num)))
    have hInter_XMhat : X₁ ∩ M_hat₁ = ι₁ '' (T_minus ∪ T_plus) := by
      dsimp [M_hat₁]
      rw [Set.inter_union_distrib_left,
        Disjoint.inter_eq hDisj_X1_14, Set.union_empty, hInter_X1M1]
    have hg1_inv_Pmp : g₁_slab_inv '' (P_minus ∪ P_plus) = ι₁ '' (T_minus ∪ T_plus) := by
      have hPmp_eq : P_minus ∪ P_plus = g₁_slab '' (ι₁ '' (T_minus ∪ T_plus)) := by
        dsimp [P_minus, P_plus]
        rw [Set.image_union, Set.image_union, hImg_Tm, hImg_Tp]
      rw [hPmp_eq]
      ext w
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz_X1 : z ∈ X₁ := (hInter_X1M1 ▸ hz).1
        rwa [hLeft_g1 z hz_X1]
      · intro hw
        have hw_X1 : w ∈ X₁ := (hInter_X1M1 ▸ hw).1
        exact ⟨g₁_slab w, Set.mem_image_of_mem g₁_slab hw, hLeft_g1 w hw_X1⟩
    have he_Pmp : e_slab '' (P_minus ∪ P_plus) = Φ₁₁' '' (ι₁ '' (T_minus ∪ T_plus)) := by
      dsimp [e_slab]; rw [Set.image_comp, hg1_inv_Pmp]
    rw [he_P1, he_Pmp, ← hInter_XMhat]
    ext q
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      have hy_eq : y = x := hInj_Φ11' (hMhat1_sub_W hy) (hX1_sub_W hx) hyx
      rw [← hy_eq] at hx
      exact ⟨y, ⟨hx, hy⟩, hyx⟩
    · rintro ⟨z, ⟨hzX, hzM⟩, rfl⟩
      exact ⟨⟨z, hzX, rfl⟩, ⟨z, hzM, rfl⟩⟩

  have hEx_hminus : ∃ h_minus : Torus3 → ℝ,
      ContinuousOn h_minus (e_slab '' P_minus) ∧
      ∀ q ∈ e_slab '' P_minus, QuotientAddGroup.mk (h_minus q) = q.1 := by
    haveI : CompactSpace ↥M₁.carrier := isCompact_iff_compactSpace.mp (hComp_carr M₁)
    let e_ι1 : ↥M₁.carrier ≃ ↥(ι₁ '' M₁.carrier) :=
      Equiv.ofBijective
        (fun w => ⟨ι₁ w.1, Set.mem_image_of_mem ι₁ w.2⟩)
        ⟨fun w₁ w₂ h => Subtype.ext (hInj_ι1 w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
    have hCont_eι1 : Continuous ⇑e_ι1 :=
      (hCont_ι1.comp continuous_subtype_val).subtype_mk _
    have hCont_eι1_symm : Continuous ⇑e_ι1.symm :=
      hCont_eι1.continuous_symm_of_equiv_compact_to_t2
    let ι₁_inv : (Fin W₁₁.n → ℝ) → (Fin M₁.n → ℝ) := fun z =>
      if hz : z ∈ ι₁ '' M₁.carrier then (e_ι1.symm ⟨z, hz⟩).1 else 0
    have hCont_ι1inv : ContinuousOn ι₁_inv (ι₁ '' M₁.carrier) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : (ι₁ '' M₁.carrier).domRestrict ι₁_inv =
          fun z : ↥(ι₁ '' M₁.carrier) => (e_ι1.symm z).1 := by
        funext ⟨z, hz⟩; dsimp [ι₁_inv]; exact dif_pos hz
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_eι1_symm
    have hMaps_ι1inv : Set.MapsTo ι₁_inv (ι₁ '' M₁.carrier) M₁.carrier := by
      intro z hz; dsimp [ι₁_inv]; rw [dif_pos hz]; exact (e_ι1.symm ⟨z, hz⟩).2
    have hLeft_ι1 : ∀ w ∈ M₁.carrier, ι₁_inv (ι₁ w) = w := by
      intro w hw
      have hz : ι₁ w ∈ ι₁ '' M₁.carrier := Set.mem_image_of_mem ι₁ hw
      dsimp [ι₁_inv]; rw [dif_pos hz]
      exact congrArg Subtype.val (e_ι1.symm_apply_apply ⟨w, hw⟩)
    have hg1_inv_Pm : g₁_slab_inv '' P_minus = ι₁ '' T_minus := by
      dsimp [P_minus]; rw [← hImg_Tm]
      ext w
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz_X1 : z ∈ X₁ :=
          (hInter_X1M1 ▸ Set.mem_image_of_mem ι₁ (Or.inl (hz.choose_spec.1)) |>
            fun _ => by
              rcases hz with ⟨m, hm, rfl⟩
              exact (hInter_X1M1 ▸ Set.mem_image_of_mem ι₁ (Or.inl hm)).1)
        rwa [hLeft_g1 z hz_X1]
      · rintro ⟨m, hm, rfl⟩
        have hz_X1 : ι₁ m ∈ X₁ := (hInter_X1M1 ▸ Set.mem_image_of_mem ι₁ (Or.inl hm)).1
        exact ⟨g₁_slab (ι₁ m), Set.mem_image_of_mem g₁_slab (Set.mem_image_of_mem ι₁ hm),
          hLeft_g1 (ι₁ m) hz_X1⟩
    have he_Pm : e_slab '' P_minus = Φ₁₁' '' (ι₁ '' T_minus) := by
      dsimp [e_slab]; rw [Set.image_comp, hg1_inv_Pm]
    let h_minus : Torus3 → ℝ := fun q => (Φ_hat₁ (ι₁_inv (Φ₁₁'_inv q))).1
    have hMaps_Φinv_Pm : Set.MapsTo Φ₁₁'_inv (e_slab '' P_minus) (ι₁ '' M₁.carrier) := by
      rw [he_Pm]
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      have hm_carr : m ∈ M₁.carrier := hTm_sub_M1 hm
      have hι_W : ι₁ m ∈ W₁₁.carrier := hM1_sub_W (Set.mem_image_of_mem ι₁ hm_carr)
      rw [hLeft_Φ11' (ι₁ m) hι_W]
      exact Set.mem_image_of_mem ι₁ hm_carr
    refine ⟨h_minus, ?_, ?_⟩
    · exact continuous_fst.comp_continuousOn
        (hCont_Φhat1.comp (hCont_ι1inv.comp hCont_Φ11'inv.continuousOn hMaps_Φinv_Pm)
          (hMaps_ι1inv.comp hMaps_Φinv_Pm))
    · rw [he_Pm]
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      have hm_carr : m ∈ M₁.carrier := hTm_sub_M1 hm
      have hι_W : ι₁ m ∈ W₁₁.carrier := hM1_sub_W (Set.mem_image_of_mem ι₁ hm_carr)
      dsimp [h_minus]
      rw [hLeft_Φ11' (ι₁ m) hι_W, hLeft_ι1 m hm_carr]
      exact congrArg Prod.fst (hΦhat1_eq m hm_carr)

  
  have hBuildRef : ∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh ∧
      ZHRawStarRefinementSpec M C₀ δ_mesh (zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh) := by
    intro M T₀ C₀ φ_star cells_vt δ_mesh hSpec hδ
    have hGlue := zh_ref_local_chambers_and_bary_glue
      arrangement_face_poset_barycenters_and_carrier_bij M T₀ C₀ φ_star cells_vt δ_mesh hSpec hδ
    obtain ⟨hNe, hNodup, hCard, hVert, hInj, hImg, hMesh⟩ :=
      zh_ref_tets_carrier_bij_and_mesh
        arrangement_face_poset_barycenters_and_carrier_bij M T₀ C₀ φ_star cells_vt δ_mesh
        hSpec hδ hGlue
    have hOri := zh_ref_coherent_face_orientation
      arrangement_face_poset_barycenters_and_carrier_bij M T₀ C₀ φ_star cells_vt δ_mesh
      hSpec hδ hGlue hNodup
    have hStar := zh_ref_star_chart_affinity_and_balls
      arrangement_face_poset_barycenters_and_carrier_bij M T₀ C₀ φ_star cells_vt δ_mesh
      hSpec hδ hGlue hVert hInj hImg
    exact ⟨hGlue, hNe, hNodup, hCard, hVert, hOri, hInj, hImg, hMesh, hStar⟩

  obtain ⟨b₁₁, b₁₂, b₂₁, b₂₂, F_tilde, hDet_B, hCont_Ftil, hProj_Ftil, hPer_Ftil⟩ :=
    torus3_bicollared_slab_gl2z_winding e_slab K_comp
      hCont_eslab hInj_eslab hComp_Kcomp hPre_Kcomp hUnion_Kcomp hInter_Kcomp hEx_hminus

  obtain ⟨g'₁_slab, g'₁_slab_inv, Δ_minus, Δ_plus, bdryCellPlanes,
      hCont_g'1, hCont_g'1inv, hMaps_g'1, hMaps_g'1inv, hLeft_g'1, hRight_g'1,
      hImg_g'1_Tm, hImg_g'1_Tp, hPA'_neg, hPA'_pos,
      hCont_Δm, hΔm_eq, hCont_Δp, hΔp_eq, hBdryPlaneSpec⟩ :=
    slab_gl2z_box_slicing_and_bdry_planes W₁₁ M₁ ι₁ X₁ T_minus T_plus B_in₁
      g₁_slab g₁_slab_inv Φ₁₁' Φ_hat₁ b₁₁ b₁₂ b₂₁ b₂₂ F_tilde
      hMan_M1 hInj_ι1 hComp_X1 hX1_sub_W hM1_sub_W
      hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1 hInter_X1M1
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_Tm hImg_Tp hPA_neg hPA_pos
      hCont_Φ11' hCont_Φhat1 hΦhat1_eq
      hDet_B hCont_Ftil hProj_Ftil hPer_Ftil

  obtain ⟨M_col, ι_col, S_mid_col, B_in_col, f_minus_col, w_r2, w_r1,
      hFC1_Mcol, hPre_Mcol, hInj_ιcol, hImg_Mcol,
      hCl_Smidcol, hCl_Bincol, hDisj_ScolBin, hBdry_Mcol, hImg_Bincol, hInnerShell,
      hf_mcol_bdry, hf_mcol_sub, hf_mcol_img, hAm_col⟩ :=
    hom_tet_collar_24tet_fc1_and_section W₁₁ t₀ r₂ hMan_W ht₀ hr₂_gt (by linarith)

  have hMan_Mcol : IsZHOrientablePLMan3 M_col :=
    (fc1_comb_links_iff_orientable_pl_man3 comb_disk2_square_pl_param M_col).mpr hFC1_Mcol

  obtain ⟨δ_target, hδ_pos, hBuildPhi⟩ :=
    tietze_crush_lift_error_straightening_and_refl W₁₁ M₁ t₀ ι₁ X₁ T_minus T_plus B_in₁
      g'₁_slab Δ_minus Δ_plus Φ₁₁' Φ_hat₁ r₂ r₃ r_mid α_gap bdryCellPlanes
      hMan_W ht₀ hMan_M1 hInj_ι1 hX1_sub_W hM1_sub_W hDisj_M1
      hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1 hInter_X1M1
      hr₂_gt hr₂_lt_r₃ hr₃_lt_mid hmid_lt_gap hα_gap_lt
      hCollar_in_M1 hDisj_Tpm_gap
      hCont_g'1 hImg_g'1_Tm hImg_g'1_Tp
      hCont_Δm hΔm_eq hCont_Δp hΔp_eq hBdryPlaneSpec
      hCont_Φ11' hCont_Φhat1 hΦhat1_eq hLoopRefl1

  obtain ⟨M₁_ext, ι₁_ext, T'_minus, T'_plus, S_mid₁, v_r2₁, v_r3₁,
      hMan_M1ext, hOuterShell1, hOuterMesh⟩ :=
    outer_manifold_frustum_graft_and_orientable_pl
      zh_clopen_component_and_star_chart_balls
      arrangement_face_poset_barycenters_and_carrier_bij
      hBuildRef
      star_shaped_simplicial_cone_cube_and_halfcube_charts
      W₁₁ M₁ t₀ ι₁ T_minus T_plus B_in₁ r₂ r₃ r_mid α_gap δ_target bdryCellPlanes
      hMan_W ht₀ hMan_M1 hPre_M1 hInj_ι1 hM1_sub_W hDisj_M1
      hCl_Tm hCl_Tp hCl_Bin1 hDisj_TmTp hDisj_TmBin hDisj_TpBin hBdry_M1 hImg_Bin1
      hr₂_gt hr₂_lt_r₃ hr₃_lt_mid hmid_lt_gap hα_gap_lt
      hCollar_in_M1 hDisj_Tpm_gap hδ_pos

  obtain ⟨φ₁, H₁, hCont_φ1, hCont_H1, hH1_ends, hφ1_Tm, hφ1_Tp, hφ1_r3, hφ1_pa,
      hLoopRefl_M1ext⟩ :=
    hBuildPhi M₁_ext ι₁_ext T'_minus T'_plus S_mid₁ hOuterMesh

  rcases hOuterMesh with ⟨_, _, _, hInj_ι1ext, hImg_M1ext,
    hCl_T'm, hCl_T'p, hCl_Smid1, hDisj_T'mT'p, hDisj_T'mS1, hDisj_T'pS1,
    hBdry_M1ext, hImg_T'm, hImg_T'p, _⟩

  
  have hSub_38_open_r2 : wtClosedHomTet (3 / 8) ⊆ wtOpenHomTet r₂ := by
    intro u hu
    rw [hOpenHom_iff (by linarith) (by linarith)]
    exact lt_of_lt_of_le (by linarith) ((hClosedHom_iff (by norm_num) (by norm_num) u).mp hu)

  have hDisj_M1ext_38 :
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) := by
    rw [hImg_M1ext]
    exact Set.disjoint_sdiff_left.mono_right (Set.image_mono hSub_38_open_r2)

  
  let g_rad : (Fin W₁₁.n → ℝ) → ℝ := fun z => max (1 / 4) (1 - 4 * σ_t0 z)
  let R_push : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun z =>
    if σ_t0 z ≤ (1 - r₂) / 4 then z
    else zhStdTetEmbed W₁₁.n t₀ (wtBary3 + (r₂ / g_rad z) • (π_t0 z - wtBary3))

  have hCont_grad : Continuous g_rad :=
    continuous_const.max (continuous_const.sub (continuous_const.mul hCont_σ))
  have hgrad_ne : ∀ z : Fin W₁₁.n → ℝ, g_rad z ≠ 0 := by
    intro z
    have hge : (1 / 4 : ℝ) ≤ g_rad z := le_max_left _ _
    linarith
  have hCont_Rpush_branch :
      Continuous (fun z : Fin W₁₁.n → ℝ =>
        zhStdTetEmbed W₁₁.n t₀ (wtBary3 + (r₂ / g_rad z) • (π_t0 z - wtBary3))) :=
    hCont_tetEmb.comp
      (continuous_const.add
        ((continuous_const.div hCont_grad hgrad_ne).smul (hCont_π.sub continuous_const)))

  have hCont_Rpush_W : ContinuousOn R_push W₁₁.carrier := by
    let S_lo : Set (Fin W₁₁.n → ℝ) := W₁₁.carrier ∩ {z | σ_t0 z ≤ (1 - r₂) / 4}
    let S_hi : Set (Fin W₁₁.n → ℝ) := W₁₁.carrier ∩ {z | (1 - r₂) / 4 ≤ σ_t0 z}
    have hCl_W : IsClosed W₁₁.carrier := (hComp_carr W₁₁).isClosed
    have hCl_lo : IsClosed S_lo := hCl_W.inter (isClosed_le hCont_σ continuous_const)
    have hCl_hi : IsClosed S_hi := hCl_W.inter (isClosed_le continuous_const hCont_σ)
    have hUnion_S : W₁₁.carrier = S_lo ∪ S_hi := by
      ext z
      simp only [S_lo, S_hi, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hz
        rcases le_total (σ_t0 z) ((1 - r₂) / 4) with hle | hge
        · exact Or.inl ⟨hz, hle⟩
        · exact Or.inr ⟨hz, hge⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    rw [hUnion_S]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCl_lo hCl_hi
    · refine continuousOn_id.congr ?_
      rintro z ⟨_, hle⟩
      have hle' : σ_t0 z ≤ (1 - r₂) / 4 := hle
      dsimp [R_push]; rw [if_pos hle']
    · refine hCont_Rpush_branch.continuousOn.congr ?_
      rintro z ⟨hzW, hge⟩
      have hge' : (1 - r₂) / 4 ≤ σ_t0 z := hge
      dsimp [R_push]
      by_cases hle : σ_t0 z ≤ (1 - r₂) / 4
      · rw [if_pos hle]
        have hEq_σ : σ_t0 z = (1 - r₂) / 4 := le_antisymm hle hge'
        have hpos_σ : 0 < σ_t0 z := by linarith
        obtain ⟨hz_eq, _⟩ := hSimp_t0_eq z (hUnique_t0 z hzW hpos_σ)
        have hgrad_eq : g_rad z = r₂ := by
          dsimp [g_rad]; rw [hEq_σ]
          have h1 : 1 - 4 * ((1 - r₂) / 4) = r₂ := by ring
          rw [h1]
          exact max_eq_right (by linarith)
        rw [hgrad_eq, div_self (by linarith : r₂ ≠ 0), one_smul, add_sub_cancel]
        exact hz_eq
      · rw [if_neg hle]

  have hRpush_img : R_push '' (ι₁ '' M₁.carrier) = ι₁_ext '' M₁_ext.carrier := by
    rw [hImg_M1ext]
    ext y
    constructor
    · rintro ⟨z, hzM, rfl⟩
      have hzW : z ∈ W₁₁.carrier := hM1_sub_W hzM
      dsimp [R_push]
      by_cases hle : σ_t0 z ≤ (1 - r₂) / 4
      · rw [if_pos hle]
        refine ⟨hzM, ?_⟩
        rw [hCarr_openHom_iff (by linarith) (by linarith) z hzW]
        linarith
      · rw [if_neg hle]
        push_neg at hle
        have hpos_σ : 0 < σ_t0 z := lt_trans (by linarith) hle
        obtain ⟨hz_eq, _⟩ := hSimp_t0_eq z (hUnique_t0 z hzW hpos_σ)
        have hz_not14 : z ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4) :=
          Set.disjoint_left.mp hDisj_M1 hzM
        rw [hCarr_openHom_iff (by norm_num) (by norm_num) z hzW] at hz_not14
        have hσ_le_316 : σ_t0 z ≤ 3 / 16 := by linarith
        let g : ℝ := 1 - 4 * σ_t0 z
        have hg_ge : 1 / 4 ≤ g := by dsimp [g]; linarith
        have hg_pos : 0 < g := by linarith
        have hg_ne : g ≠ 0 := ne_of_gt hg_pos
        have hgrad_eq : g_rad z = g := max_eq_right hg_ge
        rw [hgrad_eq]
        set u : R3 := π_t0 z
        have hσ_u : min (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) = σ_t0 z := by
          rw [← hσ_emb u, ← hz_eq]
        set c : ℝ := r₂ / g
        have hc_nn : 0 ≤ c := div_nonneg (by linarith) (le_of_lt hg_pos)
        set u' : R3 := wtBary3 + c • (u - wtBary3)
        have hu'_i : ∀ i : Fin 3, u' i = 1 / 4 + c * (u i - 1 / 4) := by
          refine hFin3 ?_ ?_ ?_ <;>
            simp [u', wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
        have hu'_0 : 1 - u' 0 - u' 1 - u' 2 = 1 / 4 + c * ((1 - u 0 - u 1 - u 2) - 1 / 4) := by
          rw [hu'_i 0, hu'_i 1, hu'_i 2]; ring
        have hAffMin : ∀ a b : ℝ,
            min (1 / 4 + c * (a - 1 / 4)) (1 / 4 + c * (b - 1 / 4)) =
              1 / 4 + c * (min a b - 1 / 4) := by
          intro a b
          rcases le_total a b with hab | hba
          · rw [min_eq_left hab, min_eq_left]
            linarith [mul_le_mul_of_nonneg_left hab hc_nn]
          · rw [min_eq_right hba, min_eq_right]
            linarith [mul_le_mul_of_nonneg_left hba hc_nn]
        have hσ_u' : σ_t0 (zhStdTetEmbed W₁₁.n t₀ u') = (1 - r₂) / 4 := by
          rw [hσ_emb, hu'_0, hu'_i 0, hu'_i 1, hu'_i 2, hAffMin, hAffMin, hAffMin, hσ_u]
          have hcg : c * (σ_t0 z - 1 / 4) = -r₂ / 4 := by
            dsimp [c]
            have hsub_eq : σ_t0 z - 1 / 4 = -g / 4 := by dsimp [g]; ring
            rw [hsub_eq]
            field_simp [hg_ne]
          linarith
        have hu'_cl_gap : u' ∈ wtClosedHomTet α_gap := by
          rw [hClosedHom_iff (by linarith) (by linarith), hσ_u']
          linarith
        have hu'_not_14 : u' ∉ wtOpenHomTet (1 / 4) := by
          rw [hOpenHom_iff (by norm_num) (by norm_num), hσ_u']
          linarith
        have hu'_not_r2 : u' ∉ wtOpenHomTet r₂ := by
          rw [hOpenHom_iff (by linarith) (by linarith), hσ_u']
          linarith
        refine ⟨hCollar_in_M1 ⟨u', ⟨hu'_cl_gap, hu'_not_14⟩, rfl⟩, ?_⟩
        rintro ⟨u'', hu''_r2, hEq_emb⟩
        exact hu'_not_r2 (hInj_tetEmb hEq_emb ▸ hu''_r2)
    · rintro ⟨hyM, hynR2⟩
      have hyW : y ∈ W₁₁.carrier := hM1_sub_W hyM
      rw [hCarr_openHom_iff (by linarith) (by linarith) y hyW] at hynR2
      have hle : σ_t0 y ≤ (1 - r₂) / 4 := not_lt.mp hynR2
      refine ⟨y, hyM, ?_⟩
      dsimp [R_push]; rw [if_pos hle]

  have hPre_img_M1ext : IsPreconnected (ι₁_ext '' M₁_ext.carrier) := by
    rw [← hRpush_img]
    exact (hPre_M1.image ι₁ hCont_ι1.continuousOn).image R_push
      (hCont_Rpush_W.mono hM1_sub_W)

  have hPre_M1ext : IsPreconnected M₁_ext.carrier := by
    have hCont_ι1ext : Continuous ι₁_ext := ι₁_ext.continuous_of_finiteDimensional
    haveI : CompactSpace ↥M₁_ext.carrier :=
      isCompact_iff_compactSpace.mp (hComp_carr M₁_ext)
    let e_ext : ↥M₁_ext.carrier ≃ ↥(ι₁_ext '' M₁_ext.carrier) :=
      Equiv.ofBijective
        (fun w => ⟨ι₁_ext w.1, Set.mem_image_of_mem ι₁_ext w.2⟩)
        ⟨fun w₁ w₂ h => Subtype.ext (hInj_ι1ext w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
    have hCont_eext : Continuous ⇑e_ext :=
      (hCont_ι1ext.comp continuous_subtype_val).subtype_mk _
    have hCont_eext_symm : Continuous ⇑e_ext.symm :=
      hCont_eext.continuous_symm_of_equiv_compact_to_t2
    let ι₁_ext_inv : (Fin W₁₁.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun z =>
      if hz : z ∈ ι₁_ext '' M₁_ext.carrier then (e_ext.symm ⟨z, hz⟩).1 else 0
    have hCont_inv : ContinuousOn ι₁_ext_inv (ι₁_ext '' M₁_ext.carrier) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : (ι₁_ext '' M₁_ext.carrier).domRestrict ι₁_ext_inv =
          fun z : ↥(ι₁_ext '' M₁_ext.carrier) => (e_ext.symm z).1 := by
        funext ⟨z, hz⟩; dsimp [ι₁_ext_inv]; exact dif_pos hz
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_eext_symm
    have hInv_img : ι₁_ext_inv '' (ι₁_ext '' M₁_ext.carrier) = M₁_ext.carrier := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        dsimp [ι₁_ext_inv]; rw [dif_pos hz]
        exact (e_ext.symm ⟨z, hz⟩).2
      · intro hw
        have hz : ι₁_ext w ∈ ι₁_ext '' M₁_ext.carrier := Set.mem_image_of_mem ι₁_ext hw
        refine ⟨ι₁_ext w, hz, ?_⟩
        dsimp [ι₁_ext_inv]; rw [dif_pos hz]
        exact congrArg Subtype.val (e_ext.symm_apply_apply ⟨w, hw⟩)
    rw [← hInv_img]
    exact hPre_img_M1ext.image ι₁_ext_inv hCont_inv

  exact ⟨r₂, r₃, g'₁_slab, g'₁_slab_inv, M₁_ext, M_col, ι₁_ext, ι_col,
    T'_minus, T'_plus, S_mid₁, S_mid_col, B_in_col, f_minus_col,
    v_r2₁, v_r3₁, w_r2, w_r1, φ₁, H₁,
    hr₂_gt, hr₂_lt_r₃, hr₃_lt_half, hDisj_X1_r3,
    hCont_g'1, hCont_g'1inv, hMaps_g'1, hMaps_g'1inv, hLeft_g'1, hRight_g'1,
    hImg_g'1_Tm, hImg_g'1_Tp, hPA'_neg, hPA'_pos,
    hMan_M1ext, hPre_M1ext, hInj_ι1ext, hImg_M1ext, hDisj_M1ext_38,
    hCl_T'm, hCl_T'p, hCl_Smid1, hDisj_T'mT'p, hDisj_T'mS1, hDisj_T'pS1,
    hBdry_M1ext, hImg_T'm, hImg_T'p, hOuterShell1,
    hMan_Mcol, hPre_Mcol, hInj_ιcol, hImg_Mcol,
    hCl_Smidcol, hCl_Bincol, hDisj_ScolBin, hBdry_Mcol, hImg_Bincol, hInnerShell,
    hf_mcol_bdry, hf_mcol_sub, hf_mcol_img, hAm_col,
    hCont_φ1, hCont_H1, hH1_ends, hφ1_Tm, hφ1_Tp, hφ1_r3, hφ1_pa, hLoopRefl_M1ext⟩


theorem c2is_punctured_cube_bdry_preconnected_and_dense : ∀ (Q : Set R3), Q.Finite →
      IsPreconnected ((closedCube3 1 \ openCube3 1) \ Q) ∧
      closedCube3 1 \ openCube3 1 ⊆ closure ((closedCube3 1 \ openCube3 1) \ Q) :=
by
  intro Q hQ
  have hFinrank : 1 < Module.finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  have hRank := Module.one_lt_rank_of_one_lt_finrank hFinrank
  let φ : ℝ → ℝ := fun t => t / (1 + |t|)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (φ p.1, φ p.2)
  let U2 : Set (ℝ × ℝ) := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1
  let sq2 : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hDenom_pos : ∀ t : ℝ, 0 < 1 + |t| := fun t => by linarith [abs_nonneg t]
  have hDenom_ne : ∀ t : ℝ, 1 + |t| ≠ 0 := fun t => ne_of_gt (hDenom_pos t)
  have hφ_cont : Continuous φ :=
    continuous_id.div (continuous_const.add continuous_abs) hDenom_ne
  have hΦ_cont : Continuous Φ :=
    (hφ_cont.comp continuous_fst).prodMk (hφ_cont.comp continuous_snd)
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ hEq
    have hAbs : |t₁| / (1 + |t₁|) = |t₂| / (1 + |t₂|) := by
      have h := congrArg abs hEq
      simpa only [φ, abs_div, abs_of_pos (hDenom_pos _)] using h
    have hCross : |t₁| * (1 + |t₂|) = |t₂| * (1 + |t₁|) :=
      (div_eq_div_iff (hDenom_ne t₁) (hDenom_ne t₂)).mp hAbs
    have hAbsEq : |t₁| = |t₂| := by linarith
    dsimp only [φ] at hEq
    rw [← hAbsEq] at hEq
    have hMul := congrArg (· * (1 + |t₁|)) hEq
    simpa only [div_mul_cancel₀ _ (hDenom_ne t₁)] using hMul
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hEq
    injection hEq with h1 h2
    exact Prod.ext (hφ_inj h1) (hφ_inj h2)
  have hφ_range : ∀ y : ℝ, (∃ t : ℝ, φ t = y) ↔ y ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro y
    constructor
    · rintro ⟨t, rfl⟩
      dsimp only [φ]
      have hpos := hDenom_pos t
      refine ⟨(lt_div_iff₀ hpos).mpr ?_, (div_lt_iff₀ hpos).mpr ?_⟩
      · linarith [neg_abs_le t]
      · linarith [le_abs_self t]
    · intro hy
      have hy_abs : |y| < 1 := abs_lt.mpr hy
      have h1y_pos : 0 < 1 - |y| := by linarith
      have h1y_ne : 1 - |y| ≠ 0 := ne_of_gt h1y_pos
      refine ⟨y / (1 - |y|), ?_⟩
      dsimp only [φ]
      rw [abs_div, abs_of_pos h1y_pos]
      field_simp [h1y_ne]
      ring
  have hΦ_univ : Φ '' Set.univ = U2 := by
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, Prod.exists, Φ, Prod.mk.injEq, U2,
      Set.mem_prod]
    exact ⟨fun ⟨u₁, u₂, hu₁, hu₂⟩ => ⟨(hφ_range y₁).mp ⟨u₁, hu₁⟩, (hφ_range y₂).mp ⟨u₂, hu₂⟩⟩,
      fun ⟨hy₁, hy₂⟩ =>
        let ⟨u₁, hu₁⟩ := (hφ_range y₁).mpr hy₁
        let ⟨u₂, hu₂⟩ := (hφ_range y₂).mpr hy₂
        ⟨u₁, u₂, hu₁, hu₂⟩⟩
  have hU2_sub_sq2 : U2 ⊆ sq2 :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hClos_U2 : closure U2 = sq2 := by
    dsimp only [U2, sq2]
    rw [closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  have hSq2_props : ∀ F : Set (ℝ × ℝ), F.Finite →
      IsPreconnected (sq2 \ F) ∧ sq2 ⊆ closure (sq2 \ F) := by
    intro F hF
    let F_til : Set (ℝ × ℝ) := Φ ⁻¹' F
    have hF_cnt : F_til.Countable := (hF.preimage hΦ_inj.injOn).countable
    have hImg_compl : Φ '' (F_tilᶜ) = U2 \ F := by
      have hEq : F_tilᶜ = Set.univ \ Φ ⁻¹' F := by ext p; simp [F_til]
      rw [hEq, Set.image_sdiff_preimage, hΦ_univ]
    have hPre_U2F : IsPreconnected (U2 \ F) := by
      rw [← hImg_compl]
      exact (Set.Countable.isConnected_compl_of_one_lt_rank hRank hF_cnt).isPreconnected.image
        Φ hΦ_cont.continuousOn
    have hClos_compl : closure (F_tilᶜ) = Set.univ := (hF_cnt.dense_compl ℝ).closure_eq
    have hU2_sub_clos : U2 ⊆ closure (U2 \ F) := by
      calc U2 = Φ '' Set.univ := hΦ_univ.symm
        _ = Φ '' closure (F_tilᶜ) := by rw [hClos_compl]
        _ ⊆ closure (Φ '' (F_tilᶜ)) := image_closure_subset_closure_image hΦ_cont
        _ = closure (U2 \ F) := by rw [hImg_compl]
    have hSq2_sub_clos_U2F : sq2 ⊆ closure (U2 \ F) := by
      rw [← hClos_U2]
      exact closure_minimal hU2_sub_clos isClosed_closure
    have hU2F_sub_sq2F : U2 \ F ⊆ sq2 \ F := Set.sdiff_subset_sdiff_left hU2_sub_sq2
    refine ⟨?_, hSq2_sub_clos_U2F.trans (closure_mono hU2F_sub_sq2F)⟩
    exact hPre_U2F.subset_closure hU2F_sub_sq2F (Set.sdiff_subset.trans hSq2_sub_clos_U2F)
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk_cont : ∀ (f g h : (ℝ × ℝ) → ℝ),
      Continuous f → Continuous g → Continuous h →
      Continuous (fun p => BraidClosure.mkR3 (f p) (g p) (h p)) := by
    intro f g h hf hg hh
    unfold BraidClosure.mkR3
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [hf, hg, hh]
  let ι : Fin 3 → ℝ → (ℝ × ℝ) → R3 := fun k ε p =>
    if k.val = 0 then BraidClosure.mkR3 ε p.1 p.2
    else if k.val = 1 then BraidClosure.mkR3 p.1 ε p.2
    else BraidClosure.mkR3 p.1 p.2 ε
  let face : Fin 3 → ℝ → Set R3 := fun k ε => ι k ε '' sq2
  let S1 : Set R3 := closedCube3 1 \ openCube3 1
  have hι_cont : ∀ (k : Fin 3) (ε : ℝ), Continuous (ι k ε) := by
    intro k ε
    fin_cases k
    · exact hMk_cont _ _ _ continuous_const continuous_fst continuous_snd
    · exact hMk_cont _ _ _ continuous_fst continuous_const continuous_snd
    · exact hMk_cont _ _ _ continuous_fst continuous_snd continuous_const
  have hι_inj : ∀ (k : Fin 3) (ε : ℝ), Function.Injective (ι k ε) := by
    intro k ε p q hEq
    fin_cases k
    · exact Prod.ext
        (by simpa [ι, hMk1] using congrArg (fun x : R3 => x 1) hEq)
        (by simpa [ι, hMk2] using congrArg (fun x : R3 => x 2) hEq)
    · exact Prod.ext
        (by simpa [ι, hMk0] using congrArg (fun x : R3 => x 0) hEq)
        (by simpa [ι, hMk2] using congrArg (fun x : R3 => x 2) hEq)
    · exact Prod.ext
        (by simpa [ι, hMk0] using congrArg (fun x : R3 => x 0) hEq)
        (by simpa [ι, hMk1] using congrArg (fun x : R3 => x 1) hEq)
  have hFace_mem : ∀ (k : Fin 3) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      ∀ x : R3, x ∈ face k ε ↔ (x ∈ closedCube3 1 ∧ x k = ε) := by
    intro k ε hε x
    have hε_abs : |ε| ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
    constructor
    · rintro ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩
      have hp₁_abs : |p₁| ≤ 1 := abs_le.mpr hp₁
      have hp₂_abs : |p₂| ≤ 1 := abs_le.mpr hp₂
      fin_cases k
      · refine ⟨fun i => ?_, by simp [ι, hMk0]⟩
        fin_cases i <;> simp [ι, hMk0, hMk1, hMk2, hε_abs, hp₁_abs, hp₂_abs]
      · refine ⟨fun i => ?_, by simp [ι, hMk1]⟩
        fin_cases i <;> simp [ι, hMk0, hMk1, hMk2, hε_abs, hp₁_abs, hp₂_abs]
      · refine ⟨fun i => ?_, by simp [ι, hMk2]⟩
        fin_cases i <;> simp [ι, hMk0, hMk1, hMk2, hε_abs, hp₁_abs, hp₂_abs]
    · rintro ⟨hx_cube, hxk⟩
      fin_cases k
      · refine ⟨(x 1, x 2), ⟨abs_le.mp (hx_cube 1), abs_le.mp (hx_cube 2)⟩, ?_⟩
        ext i; fin_cases i
        · exact (hMk0 ε (x 1) (x 2)).trans hxk.symm
        · exact hMk1 ε (x 1) (x 2)
        · exact hMk2 ε (x 1) (x 2)
      · refine ⟨(x 0, x 2), ⟨abs_le.mp (hx_cube 0), abs_le.mp (hx_cube 2)⟩, ?_⟩
        ext i; fin_cases i
        · exact hMk0 (x 0) ε (x 2)
        · exact (hMk1 (x 0) ε (x 2)).trans hxk.symm
        · exact hMk2 (x 0) ε (x 2)
      · refine ⟨(x 0, x 1), ⟨abs_le.mp (hx_cube 0), abs_le.mp (hx_cube 1)⟩, ?_⟩
        ext i; fin_cases i
        · exact hMk0 (x 0) (x 1) ε
        · exact hMk1 (x 0) (x 1) ε
        · exact (hMk2 (x 0) (x 1) ε).trans hxk.symm
  have hFace_sub_S1 : ∀ (k : Fin 3) (ε : ℝ), (ε = 1 ∨ ε = -1) → face k ε ⊆ S1 := by
    intro k ε hε x hx
    rcases (hFace_mem k ε hε x).mp hx with ⟨hx_cube, hxk⟩
    refine ⟨hx_cube, fun hx_open => ?_⟩
    have hlt : |x k| < 1 := hx_open k
    rw [hxk] at hlt
    rcases hε with rfl | rfl <;> norm_num at hlt
  have hS1_eq :
      S1 = (((((face 0 1 ∪ face 1 1) ∪ face 1 (-1)) ∪ face 2 1) ∪ face 2 (-1)) ∪ face 0 (-1)) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx_cube, hx_not_open⟩
      simp only [openCube3, Set.mem_ofPred_eq, not_forall, not_lt] at hx_not_open
      rcases hx_not_open with ⟨k, hxk_ge⟩
      have hxk_abs : |x k| = 1 := le_antisymm (hx_cube k) hxk_ge
      have hxk_cases : x k = 1 ∨ x k = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hxk_abs
      fin_cases k
      · rcases hxk_cases with hpos | hneg
        · left; left; left; left; left; exact (hFace_mem 0 1 (Or.inl rfl) x).mpr ⟨hx_cube, hpos⟩
        · right; exact (hFace_mem 0 (-1) (Or.inr rfl) x).mpr ⟨hx_cube, hneg⟩
      · rcases hxk_cases with hpos | hneg
        · left; left; left; left; right; exact (hFace_mem 1 1 (Or.inl rfl) x).mpr ⟨hx_cube, hpos⟩
        · left; left; left; right; exact (hFace_mem 1 (-1) (Or.inr rfl) x).mpr ⟨hx_cube, hneg⟩
      · rcases hxk_cases with hpos | hneg
        · left; left; right; exact (hFace_mem 2 1 (Or.inl rfl) x).mpr ⟨hx_cube, hpos⟩
        · left; right; exact (hFace_mem 2 (-1) (Or.inr rfl) x).mpr ⟨hx_cube, hneg⟩
    · refine Set.union_subset (Set.union_subset (Set.union_subset
        (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_) ?_
      · exact hFace_sub_S1 0 1 (Or.inl rfl)
      · exact hFace_sub_S1 1 1 (Or.inl rfl)
      · exact hFace_sub_S1 1 (-1) (Or.inr rfl)
      · exact hFace_sub_S1 2 1 (Or.inl rfl)
      · exact hFace_sub_S1 2 (-1) (Or.inr rfl)
      · exact hFace_sub_S1 0 (-1) (Or.inr rfl)
  have hFace_punc : ∀ (k : Fin 3) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      IsPreconnected (face k ε \ Q) ∧ face k ε ⊆ closure (S1 \ Q) := by
    intro k ε hε
    let F_Q : Set (ℝ × ℝ) := ι k ε ⁻¹' Q
    have hFQ_fin : F_Q.Finite := hQ.preimage (hι_inj k ε).injOn
    obtain ⟨hPre_sq, hClos_sq⟩ := hSq2_props F_Q hFQ_fin
    have hImg_eq : ι k ε '' (sq2 \ F_Q) = face k ε \ Q := Set.image_sdiff_preimage
    refine ⟨?_, ?_⟩
    · rw [← hImg_eq]
      exact hPre_sq.image (ι k ε) (hι_cont k ε).continuousOn
    · calc face k ε = ι k ε '' sq2 := rfl
        _ ⊆ ι k ε '' closure (sq2 \ F_Q) := Set.image_mono hClos_sq
        _ ⊆ closure (ι k ε '' (sq2 \ F_Q)) := image_closure_subset_closure_image (hι_cont k ε)
        _ = closure (face k ε \ Q) := by rw [hImg_eq]
        _ ⊆ closure (S1 \ Q) := closure_mono (Set.sdiff_subset_sdiff_left (hFace_sub_S1 k ε hε))
  have hDense : S1 ⊆ closure (S1 \ Q) := by
    intro x hx
    change x ∈ S1 at hx
    rw [hS1_eq] at hx
    rcases hx with ((((h01 | h11) | h1m) | h21) | h2m) | h0m
    · exact (hFace_punc 0 1 (Or.inl rfl)).2 h01
    · exact (hFace_punc 1 1 (Or.inl rfl)).2 h11
    · exact (hFace_punc 1 (-1) (Or.inr rfl)).2 h1m
    · exact (hFace_punc 2 1 (Or.inl rfl)).2 h21
    · exact (hFace_punc 2 (-1) (Or.inr rfl)).2 h2m
    · exact (hFace_punc 0 (-1) (Or.inr rfl)).2 h0m
  have hEdge_avoid : ∀ γ : ℝ → R3, Function.Injective γ →
      ∃ t ∈ Set.Ioo (-1 : ℝ) 1, γ t ∉ Q := by
    intro γ hγ
    have hInf : (Set.Ioo (-1 : ℝ) 1 \ γ ⁻¹' Q).Infinite :=
      (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff (hQ.preimage hγ.injOn)
    rcases hInf.nonempty with ⟨t, ht_ioo, ht_notQ⟩
    exact ⟨t, ht_ioo, ht_notQ⟩
  have hMk_cube : ∀ a b c : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ 1 →
      BraidClosure.mkR3 a b c ∈ closedCube3 1 := by
    intro a b c ha hb hc i
    fin_cases i <;> simp [hMk0, hMk1, hMk2, ha, hb, hc]
  have hP01 := (hFace_punc 0 1 (Or.inl rfl)).1
  have hP11 := (hFace_punc 1 1 (Or.inl rfl)).1
  have hP1m := (hFace_punc 1 (-1) (Or.inr rfl)).1
  have hP21 := (hFace_punc 2 1 (Or.inl rfl)).1
  have hP2m := (hFace_punc 2 (-1) (Or.inr rfl)).1
  have hP0m := (hFace_punc 0 (-1) (Or.inr rfl)).1
  obtain ⟨t₁, ht₁, hw₁_notQ⟩ := hEdge_avoid (fun t => BraidClosure.mkR3 1 1 t)
    (fun s t h => by simpa [hMk2] using congrArg (fun x : R3 => x 2) h)
  have hw₁_cube : BraidClosure.mkR3 1 1 t₁ ∈ closedCube3 1 :=
    hMk_cube 1 1 t₁ (by norm_num) (by norm_num) (abs_le.mpr ⟨le_of_lt ht₁.1, le_of_lt ht₁.2⟩)
  have hA1 : IsPreconnected ((face 0 1 \ Q) ∪ (face 1 1 \ Q)) :=
    IsPreconnected.union (BraidClosure.mkR3 1 1 t₁)
      ⟨(hFace_mem 0 1 (Or.inl rfl) _).mpr ⟨hw₁_cube, hMk0 _ _ _⟩, hw₁_notQ⟩
      ⟨(hFace_mem 1 1 (Or.inl rfl) _).mpr ⟨hw₁_cube, hMk1 _ _ _⟩, hw₁_notQ⟩
      hP01 hP11
  obtain ⟨t₂, ht₂, hw₂_notQ⟩ := hEdge_avoid (fun t => BraidClosure.mkR3 1 (-1) t)
    (fun s t h => by simpa [hMk2] using congrArg (fun x : R3 => x 2) h)
  have hw₂_cube : BraidClosure.mkR3 1 (-1) t₂ ∈ closedCube3 1 :=
    hMk_cube 1 (-1) t₂ (by norm_num) (by norm_num) (abs_le.mpr ⟨le_of_lt ht₂.1, le_of_lt ht₂.2⟩)
  have hA2 : IsPreconnected (((face 0 1 \ Q) ∪ (face 1 1 \ Q)) ∪ (face 1 (-1) \ Q)) :=
    IsPreconnected.union (BraidClosure.mkR3 1 (-1) t₂)
      (Or.inl ⟨(hFace_mem 0 1 (Or.inl rfl) _).mpr ⟨hw₂_cube, hMk0 _ _ _⟩, hw₂_notQ⟩)
      ⟨(hFace_mem 1 (-1) (Or.inr rfl) _).mpr ⟨hw₂_cube, hMk1 _ _ _⟩, hw₂_notQ⟩
      hA1 hP1m
  obtain ⟨t₃, ht₃, hw₃_notQ⟩ := hEdge_avoid (fun t => BraidClosure.mkR3 1 t 1)
    (fun s t h => by simpa [hMk1] using congrArg (fun x : R3 => x 1) h)
  have hw₃_cube : BraidClosure.mkR3 1 t₃ 1 ∈ closedCube3 1 :=
    hMk_cube 1 t₃ 1 (by norm_num) (abs_le.mpr ⟨le_of_lt ht₃.1, le_of_lt ht₃.2⟩) (by norm_num)
  have hA3 : IsPreconnected
      ((((face 0 1 \ Q) ∪ (face 1 1 \ Q)) ∪ (face 1 (-1) \ Q)) ∪ (face 2 1 \ Q)) :=
    IsPreconnected.union (BraidClosure.mkR3 1 t₃ 1)
      (Or.inl (Or.inl ⟨(hFace_mem 0 1 (Or.inl rfl) _).mpr ⟨hw₃_cube, hMk0 _ _ _⟩, hw₃_notQ⟩))
      ⟨(hFace_mem 2 1 (Or.inl rfl) _).mpr ⟨hw₃_cube, hMk2 _ _ _⟩, hw₃_notQ⟩
      hA2 hP21
  obtain ⟨t₄, ht₄, hw₄_notQ⟩ := hEdge_avoid (fun t => BraidClosure.mkR3 1 t (-1))
    (fun s t h => by simpa [hMk1] using congrArg (fun x : R3 => x 1) h)
  have hw₄_cube : BraidClosure.mkR3 1 t₄ (-1) ∈ closedCube3 1 :=
    hMk_cube 1 t₄ (-1) (by norm_num) (abs_le.mpr ⟨le_of_lt ht₄.1, le_of_lt ht₄.2⟩) (by norm_num)
  have hA4 : IsPreconnected
      (((((face 0 1 \ Q) ∪ (face 1 1 \ Q)) ∪ (face 1 (-1) \ Q)) ∪ (face 2 1 \ Q)) ∪
        (face 2 (-1) \ Q)) :=
    IsPreconnected.union (BraidClosure.mkR3 1 t₄ (-1))
      (Or.inl (Or.inl (Or.inl
        ⟨(hFace_mem 0 1 (Or.inl rfl) _).mpr ⟨hw₄_cube, hMk0 _ _ _⟩, hw₄_notQ⟩)))
      ⟨(hFace_mem 2 (-1) (Or.inr rfl) _).mpr ⟨hw₄_cube, hMk2 _ _ _⟩, hw₄_notQ⟩
      hA3 hP2m
  obtain ⟨t₅, ht₅, hw₅_notQ⟩ := hEdge_avoid (fun t => BraidClosure.mkR3 (-1) 1 t)
    (fun s t h => by simpa [hMk2] using congrArg (fun x : R3 => x 2) h)
  have hw₅_cube : BraidClosure.mkR3 (-1) 1 t₅ ∈ closedCube3 1 :=
    hMk_cube (-1) 1 t₅ (by norm_num) (by norm_num) (abs_le.mpr ⟨le_of_lt ht₅.1, le_of_lt ht₅.2⟩)
  have hA5 : IsPreconnected
      ((((((face 0 1 \ Q) ∪ (face 1 1 \ Q)) ∪ (face 1 (-1) \ Q)) ∪ (face 2 1 \ Q)) ∪
        (face 2 (-1) \ Q)) ∪ (face 0 (-1) \ Q)) :=
    IsPreconnected.union (BraidClosure.mkR3 (-1) 1 t₅)
      (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨(hFace_mem 1 1 (Or.inl rfl) _).mpr ⟨hw₅_cube, hMk1 _ _ _⟩, hw₅_notQ⟩))))
      ⟨(hFace_mem 0 (-1) (Or.inr rfl) _).mpr ⟨hw₅_cube, hMk0 _ _ _⟩, hw₅_notQ⟩
      hA4 hP0m
  have hPre_S1Q : IsPreconnected (S1 \ Q) := by
    rw [hS1_eq]
    simp only [Set.union_sdiff_distrib]
    exact hA5
  exact ⟨hPre_S1Q, hDense⟩


theorem c2is_pa_cube_inj_zero_open_nhd : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (Q : Set R3), Q.Finite →
      IsPreconnected ((closedCube3 1 \ openCube3 1) \ Q) ∧
      closedCube3 1 \ openCube3 1 ⊆ closure ((closedCube3 1 \ openCube3 1) \ Q)) →
    ∀ (f : R3 → R3),
      IsPiecewiseAffineMapOn (closedCube3 1) f →
      Set.InjOn f (closedCube3 1) →
      f 0 = 0 →
      ∃ r_min : ℝ, 0 < r_min ∧ openCube3 r_min ⊆ f '' closedCube3 1 :=
by
  classical
  intro hArr hPunc f hPA hInj hf0
  rcases hPA with ⟨hCont_f, cells_f, hPart_f, hAff_f⟩

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_cubeNorm : Continuous cubeNorm3 := by
    unfold cubeNorm3
    exact (((hCont_coord 0).abs.max (hCont_coord 1).abs).max (hCont_coord 2).abs)
  have hCoord_le_cubeNorm : ∀ (z : R3) (i : Fin 3), |z i| ≤ cubeNorm3 z := by
    intro z i
    unfold cubeNorm3
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  have hCubeNorm_nonneg : ∀ z : R3, 0 ≤ cubeNorm3 z :=
    fun z => le_trans (abs_nonneg (z 0)) (hCoord_le_cubeNorm z 0)
  have hClosedCube_iff : ∀ (B : ℝ) (z : R3), z ∈ closedCube3 B ↔ cubeNorm3 z ≤ B := by
    intro B z
    constructor
    · intro hz
      unfold cubeNorm3
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro hle i
      exact le_trans (hCoord_le_cubeNorm z i) hle
  have hOpenCube_iff : ∀ (B : ℝ) (z : R3), z ∈ openCube3 B ↔ cubeNorm3 z < B := by
    intro B z
    constructor
    · intro hz
      unfold cubeNorm3
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro hlt i
      exact lt_of_le_of_lt (hCoord_le_cubeNorm z i) hlt
  have hBdryCube_iff : ∀ (B : ℝ) (z : R3),
      z ∈ closedCube3 B \ openCube3 B ↔ cubeNorm3 z = B := by
    intro B z
    rw [Set.mem_sdiff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hCubeNorm_eq_zero : ∀ z : R3, cubeNorm3 z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro hz0
      ext i
      have hi : |z i| ≤ 0 := hz0 ▸ hCoord_le_cubeNorm z i
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    · rintro rfl
      unfold cubeNorm3
      simp
  have hCubeNorm_pos : ∀ {z : R3}, z ≠ 0 → 0 < cubeNorm3 z := by
    intro z hz
    exact lt_of_le_of_ne (hCubeNorm_nonneg z) (fun h => hz ((hCubeNorm_eq_zero z).mp h.symm))
  have hCubeNorm_smul : ∀ (c : ℝ) (z : R3), cubeNorm3 (c • z) = |c| * cubeNorm3 z := by
    intro c z
    unfold cubeNorm3
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
    rw [mul_max_of_nonneg _ _ (abs_nonneg c), mul_max_of_nonneg _ _ (abs_nonneg c)]
  have hProj_mem_bdry : ∀ {r : ℝ} {z : R3}, 0 < r → z ≠ 0 →
      cubeSphereProj r z ∈ closedCube3 r \ openCube3 r := by
    intro r z hr hz
    rw [hBdryCube_iff]
    unfold cubeSphereProj
    have hnz : 0 < cubeNorm3 z := hCubeNorm_pos hz
    have hdiv_pos : 0 < r / cubeNorm3 z := div_pos hr hnz
    rw [hCubeNorm_smul, abs_of_pos hdiv_pos, div_mul_cancel₀ _ hnz.ne']
  have hProj_smul : ∀ (r : ℝ) {c : ℝ} (hc : 0 < c) (z : R3),
      cubeSphereProj r (c • z) = cubeSphereProj r z := by
    intro r c hc z
    unfold cubeSphereProj
    rw [hCubeNorm_smul, abs_of_pos hc, smul_smul]
    congr 1
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp [hc_ne]
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = {z : R3 | cubeNorm3 z < B} := by
      ext z; exact hOpenCube_iff B z
    rw [hEq]
    exact isOpen_lt hCont_cubeNorm continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = {z : R3 | cubeNorm3 z ≤ B} := by
      ext z; exact hClosedCube_iff B z
    rw [hEq]
    exact isClosed_le hCont_cubeNorm continuous_const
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
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  let S₁ : Set R3 := closedCube3 1 \ openCube3 1
  let coneOf : Set R3 → Set R3 := fun W =>
    ⋃ (c : ℝ) (_ : 0 < c), (fun y : R3 => c • y) ⁻¹' W
  have hConeOf_open : ∀ {W : Set R3}, IsOpen W → IsOpen (coneOf W) := by
    intro W hW
    exact isOpen_iUnion fun c => isOpen_iUnion fun _ =>
      hW.preimage ((continuous_const : Continuous fun _ : R3 => c).smul continuous_id)
  have hConeOf_inter_S₁ : ∀ {W : Set R3}, (0 : R3) ∉ W →
      S₁ ∩ coneOf W = cubeSphereProj 1 '' W := by
    intro W h0W
    ext y
    constructor
    · rintro ⟨hyS₁, hyCone⟩
      rcases Set.mem_iUnion₂.mp hyCone with ⟨c, hc, hcyW⟩
      refine ⟨c • y, hcyW, ?_⟩
      rw [hProj_smul 1 hc y]
      have hy1 : cubeNorm3 y = 1 := (hBdryCube_iff 1 y).mp hyS₁
      unfold cubeSphereProj
      rw [hy1, div_one, one_smul]
    · rintro ⟨z, hzW, rfl⟩
      have hz_ne : z ≠ 0 := fun h => h0W (h ▸ hzW)
      have hcz_pos : 0 < cubeNorm3 z := hCubeNorm_pos hz_ne
      refine ⟨hProj_mem_bdry zero_lt_one hz_ne, Set.mem_iUnion₂.mpr ⟨cubeNorm3 z, hcz_pos, ?_⟩⟩
      change cubeNorm3 z • ((1 / cubeNorm3 z) • z) ∈ W
      rw [smul_smul, mul_one_div_cancel hcz_pos.ne', one_smul]
      exact hzW

  
  let planes : List (R3 × ℝ) :=
    arrGridPlanes 1 1 ++ (cells_f.flatMap id).filter (fun p => decide (p.1 ≠ 0))
  have hGrid : HasCubeGridPlanes planes 1 1 := by
    refine ⟨zero_lt_one, le_rfl, ?_, fun p hp => List.mem_append_left _ hp⟩
    intro p hp
    rcases List.mem_append.mp hp with hp_grid | hp_filt
    · unfold arrGridPlanes at hp_grid
      rcases List.mem_flatMap.mp hp_grid with ⟨j, _, hp_map⟩
      rcases List.mem_map.mp hp_map with ⟨k, _, rfl⟩
      intro h0
      have hj : (arrAxisVec j) j = (0 : R3) j := congrArg (fun v : R3 => v j) h0
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
    · exact of_decide_eq_true (List.mem_filter.mp hp_filt).2

  have hSpec := hArr planes 1 1 hGrid
  obtain ⟨hSpec_refl, hSpec_trans, _hSpec_anti, hSpec_pt, hSpec_closed, _hSpec_sub,
    hSpec_rk_le, _hSpec_lt, hSpec_ball, _hSpec_bary, _hSpec_rk0, hSpec_rk3, _hSpec_rest⟩ := hSpec

  have hPtSign_eq0_iff : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 z < (planes[i.val]'i.isLt).2 := by
    intro z i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · simp [hlt]
    · constructor
      · intro h; nomatch h
      · intro h; exact absurd h hlt
    · constructor
      · intro h; nomatch h
      · intro h; exact absurd h hlt
  have hPtSign_eq1_iff : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 z = (planes[i.val]'i.isLt).2 := by
    intro z i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · constructor
      · intro h; nomatch h
      · intro h; linarith
    · simp [heq]
    · constructor
      · intro h; nomatch h
      · intro h; exact absurd h heq
  have hPtSign_eq2_iff : ∀ (z : R3) (i : Fin planes.length),
      arrPtSign planes z i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 z := by
    intro z i
    unfold arrPtSign
    dsimp only
    split_ifs with hlt heq
    · constructor
      · intro h; nomatch h
      · intro h; linarith
    · constructor
      · intro h; nomatch h
      · intro h; linarith
    · have hgt : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 z :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      simp [hgt]
  have hPtSign_bounds : ∀ (z : R3) (i : Fin planes.length),
      let p := planes[i.val]'i.isLt
      (arrPtSign planes z i ≠ 2 → inner ℝ p.1 z ≤ p.2) ∧
      (arrPtSign planes z i ≠ 0 → p.2 ≤ inner ℝ p.1 z) := by
    intro z i
    refine ⟨fun hne2 => not_lt.mp (fun hgt => hne2 ((hPtSign_eq2_iff z i).mpr hgt)),
      fun hne0 => not_lt.mp (fun hlt => hne0 ((hPtSign_eq0_iff z i).mpr hlt))⟩

  have hRank_eq3_of_no1 : ∀ (τ : ArrSign planes.length),
      (∀ i : Fin planes.length, τ i ≠ 1) → arrRank planes τ = 3 := by
    intro τ hno1
    have htop : arrDirSubmod planes τ = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true]
      intro i hi
      exact absurd hi (hno1 i)
    rw [arrRank, htop, finrank_top, finrank_euclideanSpace_fin]

  have hClosed_cell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ (p : R3 × ℝ) (_ : p ∈ H), {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hOpen_cell_ball : ∀ (L : List PolyCell3) (V : Set R3),
      IsOpen V → V.Nonempty → (∀ x ∈ V, ∃ H ∈ L, x ∈ polyCellSet H) →
      ∃ H₀ ∈ L, ∃ z₀ : R3, ∃ η₀ : ℝ, 0 < η₀ ∧ Metric.ball z₀ η₀ ⊆ V ∩ polyCellSet H₀ := by
    intro L
    induction L with
    | nil =>
      intro V _ ⟨x, hx⟩ hCov
      rcases hCov x hx with ⟨_, hmem, _⟩
      nomatch hmem
    | cons H rest ih =>
      intro V hV_open hV_ne hCov
      by_cases hSub : V ⊆ polyCellSet H
      · rcases hV_ne with ⟨z₀, hz₀⟩
        obtain ⟨η₀, hη₀, hBall⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀
        exact ⟨H, List.mem_cons_self, z₀, η₀, hη₀,
          fun y hy => ⟨hBall hy, hSub (hBall hy)⟩⟩
      · rcases Set.not_subset.mp hSub with ⟨x₁, hx₁V, hx₁H⟩
        let V' : Set R3 := V \ polyCellSet H
        have hV'_open : IsOpen V' := hV_open.sdiff (hClosed_cell H)
        have hV'_ne : V'.Nonempty := ⟨x₁, hx₁V, hx₁H⟩
        have hCov' : ∀ x ∈ V', ∃ H' ∈ rest, x ∈ polyCellSet H' := by
          intro x hx
          rcases hCov x hx.1 with ⟨H', hH'_mem, hxH'⟩
          rcases List.mem_cons.mp hH'_mem with rfl | h_in
          · exact absurd hxH' hx.2
          · exact ⟨H', h_in, hxH'⟩
        obtain ⟨H₀, hH₀_rest, z₀, η₀, hη₀, hBall⟩ := ih V' hV'_open hV'_ne hCov'
        exact ⟨H₀, List.mem_cons_of_mem H hH₀_rest, z₀, η₀, hη₀,
          fun y hy => ⟨(hBall hy).1.1, (hBall hy).2⟩⟩

  have hChamberLin : ∀ τ₃ ∈ arrRealizable planes 1,
      arrRank planes τ₃ = 3 →
      (0 : R3) ∈ arrClosedFace planes 1 τ₃ →
      ∃ L : R3 ≃ₗ[ℝ] R3, ∀ x ∈ arrClosedFace planes 1 τ₃, f x = L x := by
    intro τ₃ hτ₃ hrk3 h0_face
    let U : Set R3 := arrRelInt planes 1 τ₃
    have hU_ne : U.Nonempty := by
      have hmem := hτ₃
      unfold arrRealizable at hmem
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem).2
    have hU_open : IsOpen U := (hSpec_rk3 τ₃ hτ₃ hrk3).2.1
    have hU_cov : ∀ x ∈ U, ∃ H ∈ cells_f, x ∈ polyCellSet H := by
      intro x hx
      have hx_cube : x ∈ closedCube3 1 := hx.1
      rw [hPart_f.2.2] at hx_cube
      exact hx_cube
    obtain ⟨H₀, hH₀_mem, z₀, η₀, hη₀, hBall_H₀⟩ := hOpen_cell_ball cells_f U hU_open hU_ne hU_cov
    have hz₀_mem : z₀ ∈ U ∩ polyCellSet H₀ := hBall_H₀ (Metric.mem_ball_self hη₀)
    have hFace_sub_H₀ : arrClosedFace planes 1 τ₃ ⊆ polyCellSet H₀ := by
      intro x hx p hp
      by_cases hp0 : p.1 = 0
      · rw [hp0, inner_zero_left]
        have hz₀_p : inner ℝ p.1 z₀ ≤ p.2 := hz₀_mem.2 p hp
        rwa [hp0, inner_zero_left] at hz₀_p
      · have hp_flat : p ∈ cells_f.flatMap id := List.mem_flatMap.mpr ⟨H₀, hH₀_mem, hp⟩
        have hp_filt : p ∈ (cells_f.flatMap id).filter (fun q => decide (q.1 ≠ 0)) :=
          List.mem_filter.mpr ⟨hp_flat, decide_eq_true hp0⟩
        have hp_planes : p ∈ planes := List.mem_append_right _ hp_filt
        obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp_planes
        let i : Fin planes.length := ⟨k, hk⟩
        have hi_eq : planes[i.val]'i.isLt = p := hpk
        have hz₀_le : inner ℝ (planes[i.val]'i.isLt).1 z₀ ≤ (planes[i.val]'i.isLt).2 := by
          rw [hi_eq]; exact hz₀_mem.2 p hp
        have hτ₃_i : τ₃ i ≠ 2 := by
          rw [← hz₀_mem.1.2]
          intro h2
          have hgt := (hPtSign_eq2_iff z₀ i).mp h2
          linarith
        have hx_le := (hx.2 i).1 hτ₃_i
        rwa [hi_eq] at hx_le
    obtain ⟨A, hA_eq⟩ := hAff_f H₀ hH₀_mem
    have hA0 : A 0 = 0 := by
      rw [← hA_eq (hFace_sub_H₀ h0_face), hf0]
    have hA_lin : ∀ v : R3, A v = A.linear v := by
      intro v
      have hd := congrFun (AffineMap.decomp A) v
      simpa [hA0] using hd
    have hInj_Alin : Function.Injective A.linear := by
      intro u₁ u₂ hEq
      by_contra hne
      let v : R3 := u₁ - u₂
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hAv0 : A.linear v = 0 := by
        dsimp only [v]
        rw [map_sub, hEq, sub_self]
      let t : ℝ := η₀ / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hη₀ (mul_pos zero_lt_two hv_pos)
      have hz_shift_ball : z₀ + t • v ∈ Metric.ball z₀ η₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]
        have hcalc : η₀ / (2 * ‖v‖) * ‖v‖ = η₀ / 2 := by
          field_simp [hv_pos.ne']
        linarith
      have hz_shift_mem := hBall_H₀ hz_shift_ball
      have hfz_eq : f (z₀ + t • v) = f z₀ := by
        rw [hA_eq hz_shift_mem.2, hA_eq hz₀_mem.2, hA_lin, hA_lin,
          map_add, map_smul, hAv0, smul_zero, add_zero]
      have hz_eq := hInj hz_shift_mem.1.1 hz₀_mem.1.1 hfz_eq
      have htv0 : t • v = 0 := by
        calc t • v = (z₀ + t • v) - z₀ := (add_sub_cancel_left _ _).symm
          _ = z₀ - z₀ := by rw [hz_eq]
          _ = 0 := sub_self _
      rcases smul_eq_zero.mp htv0 with ht0 | hv0
      · exact ht_pos.ne' ht0
      · exact hv_ne hv0
    refine ⟨LinearEquiv.ofInjectiveEndo A.linear hInj_Alin, ?_⟩
    intro x hx
    rw [hA_eq (hFace_sub_H₀ hx), hA_lin]
    exact (congrFun (LinearEquiv.coe_ofInjectiveEndo A.linear hInj_Alin) x).symm

  
  have h0_cube1 : (0 : R3) ∈ closedCube3 1 := fun i => by simp
  let τ₀ : ArrSign planes.length := arrPtSign planes 0
  have hτ₀_real : τ₀ ∈ arrRealizable planes 1 := (hSpec_pt 0 h0_cube1).1
  have h0_relInt : (0 : R3) ∈ arrRelInt planes 1 τ₀ := (hSpec_pt 0 h0_cube1).2
  obtain ⟨ε₀, hε₀_pos, hBall_ε₀, _⟩ := hSpec_ball τ₀ hτ₀_real 0 h0_relInt

  let ρ : ℝ := min (1 / 2) (ε₀ / 4)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ_le_ε : ρ ≤ ε₀ / 4 := min_le_right _ _

  have hCubeρ_sub : ∀ y ∈ closedCube3 ρ, y ∈ Metric.ball (0 : R3) ε₀ ∧ y ∈ closedCube3 1 := by
    intro y hy
    have hy_norm : ‖y‖ < ε₀ := by
      have hsq : ∀ i : Fin 3, |y i| ^ 2 ≤ ρ ^ 2 := by
        intro i
        have hi := hy i
        have h0 := abs_nonneg (y i)
        nlinarith
      have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) y
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖y.ofLp 0‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖y.ofLp 1‖ ^ 2 = |y 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖y.ofLp 2‖ ^ 2 = |y 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnorm_nn : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith
    refine ⟨?_, fun i => le_trans (hy i) (by linarith)⟩
    rwa [Metric.mem_ball, dist_zero_right]

  have hCentral_rhs_zero : ∀ i : Fin planes.length, τ₀ i = 1 → (planes[i.val]'i.isLt).2 = 0 := by
    intro i hi
    have heq := (hPtSign_eq1_iff 0 i).mp hi
    rw [inner_zero_right] at heq
    exact heq.symm

  have hOrigin_in_central : ∀ τ ∈ arrRealizable planes 1, arrSignLe τ₀ τ →
      (0 : R3) ∈ arrClosedFace planes 1 τ :=
    fun τ hτ hLe => (hSpec_closed τ hτ 0 h0_cube1).mpr hLe

  have hCone_closed : ∀ τ ∈ arrRealizable planes 1, arrSignLe τ₀ τ →
      ∀ u ∈ arrClosedFace planes 1 τ, ∀ c : ℝ,
        0 ≤ c → c • u ∈ closedCube3 ρ → c • u ∈ arrClosedFace planes 1 τ := by
    intro τ _hτ hLe u hu c hc hcu_ρ
    have hcu_sub := hCubeρ_sub (c • u) hcu_ρ
    have hLe_cu : arrSignLe τ₀ (arrPtSign planes (c • u)) :=
      hBall_ε₀ (c • u) ⟨hcu_sub.1, hcu_sub.2⟩
    refine ⟨hcu_sub.2, fun i => ?_⟩
    dsimp only
    by_cases hτ₀1 : τ₀ i = 1
    · have hp0 : (planes[i.val]'i.isLt).2 = 0 := hCentral_rhs_zero i hτ₀1
      rw [inner_smul_right, hp0]
      refine ⟨fun hne2 => ?_, fun hne0 => ?_⟩
      · have hu_le := (hu.2 i).1 hne2
        rw [hp0] at hu_le
        exact mul_nonpos_of_nonneg_of_nonpos hc hu_le
      · have hu_ge := (hu.2 i).2 hne0
        rw [hp0] at hu_ge
        exact mul_nonneg hc hu_ge
    · have hτ_eq : τ₀ i = τ i := (hLe i).resolve_right hτ₀1
      have hcu_eq : τ₀ i = arrPtSign planes (c • u) i := (hLe_cu i).resolve_right hτ₀1
      have hsign : arrPtSign planes (c • u) i = τ i := hcu_eq.symm.trans hτ_eq
      have hb := hPtSign_bounds (c • u) i
      exact ⟨fun hne2 => hb.1 (hsign ▸ hne2), fun hne0 => hb.2 (hsign ▸ hne0)⟩

  have hFin3_cases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by
    intro a; fin_cases a <;> simp

  have hCone_relInt : ∀ τ ∈ arrRealizable planes 1, arrSignLe τ₀ τ →
      ∀ u ∈ arrRelInt planes 1 τ, ∀ c : ℝ,
        0 < c → c • u ∈ closedCube3 ρ → c • u ∈ arrRelInt planes 1 τ := by
    intro τ _hτ hLe u hu c hc hcu_ρ
    have hcu_sub := hCubeρ_sub (c • u) hcu_ρ
    have hLe_cu : arrSignLe τ₀ (arrPtSign planes (c • u)) :=
      hBall_ε₀ (c • u) ⟨hcu_sub.1, hcu_sub.2⟩
    refine ⟨hcu_sub.2, funext fun i => ?_⟩
    by_cases hτ₀1 : τ₀ i = 1
    · have hp0 : (planes[i.val]'i.isLt).2 = 0 := hCentral_rhs_zero i hτ₀1
      rw [← hu.2]
      rcases hFin3_cases (arrPtSign planes u i) with h0 | h1 | h2
      · rw [h0, (hPtSign_eq0_iff (c • u) i), inner_smul_right, hp0]
        have hu_lt := (hPtSign_eq0_iff u i).mp h0
        rw [hp0] at hu_lt
        exact mul_neg_of_pos_of_neg hc hu_lt
      · rw [h1, (hPtSign_eq1_iff (c • u) i), inner_smul_right, hp0]
        have hu_eq := (hPtSign_eq1_iff u i).mp h1
        rw [hp0] at hu_eq
        rw [hu_eq, mul_zero]
      · rw [h2, (hPtSign_eq2_iff (c • u) i), inner_smul_right, hp0]
        have hu_gt := (hPtSign_eq2_iff u i).mp h2
        rw [hp0] at hu_gt
        exact mul_pos hc hu_gt
    · have hτ_eq : τ₀ i = τ i := (hLe i).resolve_right hτ₀1
      have hcu_eq : τ₀ i = arrPtSign planes (c • u) i := (hLe_cu i).resolve_right hτ₀1
      exact hcu_eq.symm.trans hτ_eq

  have hAvoidVec : ∀ (L : List R3), (∀ n ∈ L, n ≠ 0) →
      ∃ w : R3, ∀ n ∈ L, inner ℝ n w ≠ 0 := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0, by simp⟩
    | cons n₀ rest ih =>
      intro hL_ne
      obtain ⟨w₀, hw₀⟩ := ih (fun n hn => hL_ne n (List.mem_cons_of_mem n₀ hn))
      by_cases hn₀_w₀ : inner ℝ n₀ w₀ = 0
      · have hn₀_ne : n₀ ≠ 0 := hL_ne n₀ List.mem_cons_self
        have hn₀_inner_pos : 0 < inner ℝ n₀ n₀ := by
          rw [real_inner_self_eq_norm_sq]
          exact sq_pos_of_pos (norm_pos_iff.mpr hn₀_ne)
        let stepFn : R3 → ℝ → ℝ := fun n acc =>
          min acc (|inner ℝ n w₀| / (2 * (|inner ℝ n n₀| + 1)))
        have hFold : ∀ (ns : List R3), (∀ n ∈ ns, inner ℝ n w₀ ≠ 0) →
            0 < ns.foldr stepFn 1 ∧
            ∀ n ∈ ns, ns.foldr stepFn 1 ≤ |inner ℝ n w₀| / (2 * (|inner ℝ n n₀| + 1)) := by
          intro ns
          induction ns with
          | nil => exact fun _ => ⟨zero_lt_one, by simp⟩
          | cons m ms ih_ms =>
            intro hms
            obtain ⟨hpos_ms, hle_ms⟩ := ih_ms (fun n hn => hms n (List.mem_cons_of_mem m hn))
            have hm_pos : 0 < |inner ℝ m w₀| := abs_pos.mpr (hms m List.mem_cons_self)
            have hden_pos : 0 < 2 * (|inner ℝ m n₀| + 1) := by positivity
            have hquot_pos : 0 < |inner ℝ m w₀| / (2 * (|inner ℝ m n₀| + 1)) :=
              div_pos hm_pos hden_pos
            refine ⟨lt_min hpos_ms hquot_pos, fun n hn => ?_⟩
            rcases List.mem_cons.mp hn with rfl | h_in
            · exact min_le_right _ _
            · exact le_trans (min_le_left _ _) (hle_ms n h_in)
        obtain ⟨ht₀_pos, ht₀_le⟩ := hFold rest hw₀
        let t₀ : ℝ := rest.foldr stepFn 1
        refine ⟨w₀ + t₀ • n₀, fun n hn => ?_⟩
        rcases List.mem_cons.mp hn with rfl | h_in
        · rw [inner_add_right, inner_smul_right, hn₀_w₀, zero_add]
          exact (mul_pos ht₀_pos hn₀_inner_pos).ne'
        · have hle := ht₀_le n h_in
          have hden_pos : 0 < 2 * (|inner ℝ n n₀| + 1) := by positivity
          have hmul_le : t₀ * (2 * (|inner ℝ n n₀| + 1)) ≤ |inner ℝ n w₀| :=
            (le_div_iff₀ hden_pos).mp hle
          have hnw₀_pos : 0 < |inner ℝ n w₀| := abs_pos.mpr (hw₀ n h_in)
          have hterm_lt : |t₀ * inner ℝ n n₀| < |inner ℝ n w₀| := by
            rw [abs_mul, abs_of_pos ht₀_pos]
            nlinarith [abs_nonneg (inner ℝ n n₀)]
          intro hzero
          rw [inner_add_right, inner_smul_right] at hzero
          have heq_abs : |inner ℝ n w₀| = |t₀ * inner ℝ n n₀| := by
            have hneg : inner ℝ n w₀ = -(t₀ * inner ℝ n n₀) := by linarith
            rw [hneg, abs_neg]
          linarith
      · refine ⟨w₀, fun n hn => ?_⟩
        rcases List.mem_cons.mp hn with rfl | h_in
        · exact hn₀_w₀
        · exact hw₀ n h_in

  obtain ⟨w_av, hw_av_map⟩ := hAvoidVec (planes.map Prod.fst) (by
    intro n hn
    rcases List.mem_map.mp hn with ⟨p, hp, rfl⟩
    exact hGrid.2.2.1 p hp)
  have hw_av : ∀ i : Fin planes.length, inner ℝ (planes[i.val]'i.isLt).1 w_av ≠ 0 :=
    fun i => hw_av_map _ (List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩)

  have hCover : ∀ x ∈ closedCube3 ρ,
      ∃ τ₃ ∈ arrRealizable planes 1,
        arrRank planes τ₃ = 3 ∧ arrSignLe τ₀ τ₃ ∧ x ∈ arrClosedFace planes 1 τ₃ := by
    intro x hx_ρ
    have hx_sub := hCubeρ_sub x hx_ρ
    have hx_norm_lt : ‖x‖ < ε₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx_sub.1
    let t_bnd : ℝ := min (1 / (4 * (‖w_av‖ + 1))) ((ε₀ - ‖x‖) / (2 * (‖w_av‖ + 1)))
    have hw_den_pos : 0 < ‖w_av‖ + 1 := by linarith [norm_nonneg w_av]
    have ht_bnd_pos : 0 < t_bnd := lt_min (by positivity) (div_pos (by linarith) (by positivity))
    let gapStep : Fin planes.length → ℝ → ℝ := fun i acc =>
      let p := planes[i.val]'i.isLt
      if inner ℝ p.1 x = p.2 then acc
      else min acc (|inner ℝ p.1 x - p.2| / (2 * |inner ℝ p.1 w_av|))
    have hGapFold : ∀ (is : List (Fin planes.length)),
        0 < is.foldr gapStep t_bnd ∧
        is.foldr gapStep t_bnd ≤ t_bnd ∧
        ∀ i ∈ is, inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 →
          is.foldr gapStep t_bnd * |inner ℝ (planes[i.val]'i.isLt).1 w_av| ≤
            |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| / 2 := by
      intro is
      induction is with
      | nil => exact ⟨ht_bnd_pos, le_rfl, by simp⟩
      | cons i₀ rest ih =>
        obtain ⟨hpos_r, hle_r, hgap_r⟩ := ih
        dsimp only [List.foldr]
        by_cases heq0 : inner ℝ (planes[i₀.val]'i₀.isLt).1 x = (planes[i₀.val]'i₀.isLt).2
        · have hstep_eq : gapStep i₀ (List.foldr gapStep t_bnd rest) =
              List.foldr gapStep t_bnd rest := by
            simp only [gapStep, heq0, ↓reduceIte]
          rw [hstep_eq]
          refine ⟨hpos_r, hle_r, fun i hi hne => ?_⟩
          rcases List.mem_cons.mp hi with rfl | h_in
          · exact absurd heq0 hne
          · exact hgap_r i h_in hne
        · have hstep_ne : gapStep i₀ (List.foldr gapStep t_bnd rest) =
              min (List.foldr gapStep t_bnd rest)
                (|inner ℝ (planes[i₀.val]'i₀.isLt).1 x - (planes[i₀.val]'i₀.isLt).2| /
                  (2 * |inner ℝ (planes[i₀.val]'i₀.isLt).1 w_av|)) := by
            simp only [gapStep, heq0, ↓reduceIte]
          rw [hstep_ne]
          have hnum_pos : 0 < |inner ℝ (planes[i₀.val]'i₀.isLt).1 x - (planes[i₀.val]'i₀.isLt).2| :=
            abs_pos.mpr (sub_ne_zero.mpr heq0)
          have hden_pos : 0 < |inner ℝ (planes[i₀.val]'i₀.isLt).1 w_av| :=
            abs_pos.mpr (hw_av i₀)
          have hq_pos : 0 < |inner ℝ (planes[i₀.val]'i₀.isLt).1 x - (planes[i₀.val]'i₀.isLt).2| /
              (2 * |inner ℝ (planes[i₀.val]'i₀.isLt).1 w_av|) :=
            div_pos hnum_pos (mul_pos zero_lt_two hden_pos)
          refine ⟨lt_min hpos_r hq_pos, le_trans (min_le_left _ _) hle_r, fun i hi hne => ?_⟩
          rcases List.mem_cons.mp hi with rfl | h_in
          · have hmin_r := min_le_right (List.foldr gapStep t_bnd rest)
              (|inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| /
                (2 * |inner ℝ (planes[i.val]'i.isLt).1 w_av|))
            have hmul := mul_le_mul_of_nonneg_right hmin_r hden_pos.le
            have hrhs : |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| /
                (2 * |inner ℝ (planes[i.val]'i.isLt).1 w_av|) *
                |inner ℝ (planes[i.val]'i.isLt).1 w_av| =
                |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| / 2 := by
              field_simp [hden_pos.ne']
            linarith
          · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
              (hgap_r i h_in hne)
    let allIdx := List.finRange planes.length
    obtain ⟨ht_pos, ht_le_bnd, ht_gap⟩ := hGapFold allIdx
    let t : ℝ := allIdx.foldr gapStep t_bnd
    let y : R3 := x + t • w_av
    have htw_lt1 : t * ‖w_av‖ < 1 / 4 := by
      have hb1 : t_bnd ≤ 1 / (4 * (‖w_av‖ + 1)) := min_le_left _ _
      have hmul : t * (‖w_av‖ + 1) ≤ 1 / 4 := by
        have h := mul_le_mul_of_nonneg_right (le_trans ht_le_bnd hb1) hw_den_pos.le
        have hr : 1 / (4 * (‖w_av‖ + 1)) * (‖w_av‖ + 1) = 1 / 4 := by
          field_simp [hw_den_pos.ne']
        linarith
      nlinarith [norm_nonneg w_av]
    have htw_lt2 : t * ‖w_av‖ < (ε₀ - ‖x‖) / 2 := by
      have hb2 : t_bnd ≤ (ε₀ - ‖x‖) / (2 * (‖w_av‖ + 1)) := min_le_right _ _
      have hmul : t * (‖w_av‖ + 1) ≤ (ε₀ - ‖x‖) / 2 := by
        have h := mul_le_mul_of_nonneg_right (le_trans ht_le_bnd hb2) hw_den_pos.le
        have hr : (ε₀ - ‖x‖) / (2 * (‖w_av‖ + 1)) * (‖w_av‖ + 1) = (ε₀ - ‖x‖) / 2 := by
          field_simp [hw_den_pos.ne']
        linarith
      nlinarith [norm_nonneg w_av]
    have hy_cube1 : y ∈ closedCube3 1 := by
      intro j
      dsimp only [y]
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hxj : |x j| ≤ 1 / 2 := le_trans (hx_ρ j) hρ_le_half
      have hwj : |w_av j| ≤ ‖w_av‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w_av j
      have htwj : |t * w_av j| ≤ t * ‖w_av‖ := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact mul_le_mul_of_nonneg_left hwj ht_pos.le
      linarith [abs_add_le (x j) (t * w_av j)]
    have hy_ball : y ∈ Metric.ball (0 : R3) ε₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [y]
      have htri : ‖x + t • w_av‖ ≤ ‖x‖ + t * ‖w_av‖ := by
        calc ‖x + t • w_av‖ ≤ ‖x‖ + ‖t • w_av‖ := norm_add_le _ _
          _ = ‖x‖ + t * ‖w_av‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      linarith
    let τ₃ : ArrSign planes.length := arrPtSign planes y
    have hτ₃_real : τ₃ ∈ arrRealizable planes 1 := (hSpec_pt y hy_cube1).1
    have hτ₃_le : arrSignLe τ₀ τ₃ := hBall_ε₀ y ⟨hy_ball, hy_cube1⟩
    have hτ₃_no1 : ∀ i : Fin planes.length, τ₃ i ≠ 1 := by
      intro i h1
      have hy_eq := (hPtSign_eq1_iff y i).mp h1
      dsimp only [y] at hy_eq
      rw [inner_add_right, inner_smul_right] at hy_eq
      by_cases hx_eq : inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2
      · rw [hx_eq] at hy_eq
        have hmul0 : t * inner ℝ (planes[i.val]'i.isLt).1 w_av = 0 := by linarith
        exact (mul_ne_zero ht_pos.ne' (hw_av i)) hmul0
      · have hgap := ht_gap i (List.mem_finRange i) hx_eq
        have hdiff_pos : 0 < |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| :=
          abs_pos.mpr (sub_ne_zero.mpr hx_eq)
        have habs_eq : |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| =
            t * |inner ℝ (planes[i.val]'i.isLt).1 w_av| := by
          calc |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2|
              = |-(t * inner ℝ (planes[i.val]'i.isLt).1 w_av)| := by
                congr 1; linarith
            _ = t * |inner ℝ (planes[i.val]'i.isLt).1 w_av| := by
                rw [abs_neg, abs_mul, abs_of_pos ht_pos]
        linarith
    refine ⟨τ₃, hτ₃_real, hRank_eq3_of_no1 τ₃ hτ₃_no1, hτ₃_le, hx_sub.2, fun i => ?_⟩
    rcases lt_trichotomy (inner ℝ (planes[i.val]'i.isLt).1 x) (planes[i.val]'i.isLt).2 with
      hlt | heq | hgt
    · have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 := hlt.ne
      have hgap := ht_gap i (List.mem_finRange i) hne
      have htw_abs : |t * inner ℝ (planes[i.val]'i.isLt).1 w_av| ≤
          ((planes[i.val]'i.isLt).2 - inner ℝ (planes[i.val]'i.isLt).1 x) / 2 := by
        rw [abs_mul, abs_of_pos ht_pos]
        have habs_x : |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| =
            (planes[i.val]'i.isLt).2 - inner ℝ (planes[i.val]'i.isLt).1 x := by
          rw [abs_of_neg (by linarith)]; ring
        linarith
      have hy_lt : inner ℝ (planes[i.val]'i.isLt).1 y < (planes[i.val]'i.isLt).2 := by
        dsimp only [y]
        rw [inner_add_right, inner_smul_right]
        linarith [(abs_le.mp htw_abs).2]
      have hτ₃_0 : τ₃ i = 0 := (hPtSign_eq0_iff y i).mpr hy_lt
      exact ⟨fun _ => hlt.le, fun hne0 => absurd hτ₃_0 hne0⟩
    · exact ⟨fun _ => heq.le, fun _ => heq.ge⟩
    · have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 := hgt.ne'
      have hgap := ht_gap i (List.mem_finRange i) hne
      have htw_abs : |t * inner ℝ (planes[i.val]'i.isLt).1 w_av| ≤
          (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2) / 2 := by
        rw [abs_mul, abs_of_pos ht_pos]
        have habs_x : |inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2| =
            inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2 :=
          abs_of_pos (by linarith)
        linarith
      have hy_gt : (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 y := by
        dsimp only [y]
        rw [inner_add_right, inner_smul_right]
        linarith [(abs_le.mp htw_abs).1]
      have hτ₃_2 : τ₃ i = 2 := (hPtSign_eq2_iff y i).mpr hy_gt
      exact ⟨fun hne2 => absurd hτ₃_2 hne2, fun _ => hgt.le⟩

  have hCentral_face_in_submod : ∀ (τ : ArrSign planes.length), arrSignLe τ₀ τ →
      ∀ x ∈ arrClosedFace planes 1 τ, x ∈ arrDirSubmod planes τ := by
    intro τ hLe x hx i hτ1
    have hτ₀1 : τ₀ i = 1 := by
      rcases hLe i with heq | h1
      · exact heq.trans hτ1
      · exact h1
    have hp0 : (planes[i.val]'i.isLt).2 = 0 := hCentral_rhs_zero i hτ₀1
    have hle := (hx.2 i).1 (by rw [hτ1]; decide)
    have hge := (hx.2 i).2 (by rw [hτ1]; decide)
    linarith

  let S_ρ : Set R3 := closedCube3 ρ \ openCube3 ρ
  let R₁ : Finset (ArrSign planes.length) :=
    (arrRealizable planes 1).filter (fun τ₁ => arrRank planes τ₁ = 1 ∧ arrSignLe τ₀ τ₁)
  let X_rays : Set R3 := ⋃ τ₁ ∈ R₁, (arrClosedFace planes 1 τ₁ ∩ S_ρ)
  have hX_sub : X_rays ⊆ S_ρ :=
    Set.iUnion₂_subset fun _ _ => Set.inter_subset_right
  have hX_fin : X_rays.Finite := by
    refine R₁.finite_toSet.biUnion fun τ₁ hτ₁ => ?_
    rcases (Finset.mem_filter.mp hτ₁).2 with ⟨hrk1, hLe1⟩
    let A : Set R3 := arrClosedFace planes 1 τ₁ ∩ S_ρ
    by_cases hAne : A.Nonempty
    · rcases hAne with ⟨v₁, hv₁_face, hv₁_Sρ⟩
      have hv₁_norm : cubeNorm3 v₁ = ρ := (hBdryCube_iff ρ v₁).mp hv₁_Sρ
      have hv₁_ne : v₁ ≠ 0 := fun h0 => by
        rw [h0, (hCubeNorm_eq_zero 0).mpr rfl] at hv₁_norm
        linarith
      have hv₁_sub : v₁ ∈ arrDirSubmod planes τ₁ := hCentral_face_in_submod τ₁ hLe1 v₁ hv₁_face
      have hSpan_le : Submodule.span ℝ ({v₁} : Set R3) ≤ arrDirSubmod planes τ₁ :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_sub)
      have hSpan_rk : Module.finrank ℝ (Submodule.span ℝ ({v₁} : Set R3)) = 1 :=
        finrank_span_singleton hv₁_ne
      have hSpan_eq : Submodule.span ℝ ({v₁} : Set R3) = arrDirSubmod planes τ₁ :=
        Submodule.eq_of_le_of_finrank_eq hSpan_le (hSpan_rk.trans hrk1.symm)
      refine Set.Finite.subset ((Set.finite_singleton v₁).insert (-v₁)) ?_
      intro x ⟨hx_face, hx_Sρ⟩
      have hx_span : x ∈ Submodule.span ℝ ({v₁} : Set R3) := by
        rw [hSpan_eq]; exact hCentral_face_in_submod τ₁ hLe1 x hx_face
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
      have hx_norm : cubeNorm3 (c • v₁) = ρ := (hBdryCube_iff ρ _).mp hx_Sρ
      rw [hCubeNorm_smul, hv₁_norm] at hx_norm
      have hc_abs : |c| = 1 := by
        have h1 : |c| * ρ = 1 * ρ := by linarith
        exact mul_right_cancel₀ hρ_pos.ne' h1
      rcases eq_or_eq_neg_of_abs_eq hc_abs with rfl | rfl
      · simp
      · simp
    · change A.Finite
      rw [Set.not_nonempty_iff_eq_empty.mp hAne]
      exact Set.finite_empty

  have hStrat : ∀ x₀ ∈ S_ρ \ X_rays,
      let σ := arrPtSign planes x₀
      σ ∈ arrRealizable planes 1 ∧ arrSignLe τ₀ σ ∧
        (arrRank planes σ = 3 ∨ arrRank planes σ = 2) := by
    intro x₀ hx₀
    have hx₀_norm : cubeNorm3 x₀ = ρ := (hBdryCube_iff ρ x₀).mp hx₀.1
    have hx₀_ne : x₀ ≠ 0 := fun h0 => by
      rw [h0, (hCubeNorm_eq_zero 0).mpr rfl] at hx₀_norm
      linarith
    have hx₀_sub := hCubeρ_sub x₀ hx₀.1.1
    let σ := arrPtSign planes x₀
    have hσ_real : σ ∈ arrRealizable planes 1 := (hSpec_pt x₀ hx₀_sub.2).1
    have hσ_le : arrSignLe τ₀ σ := hBall_ε₀ x₀ ⟨hx₀_sub.1, hx₀_sub.2⟩
    have hx₀_face : x₀ ∈ arrClosedFace planes 1 σ :=
      (hSpec_closed σ hσ_real x₀ hx₀_sub.2).mpr (hSpec_refl σ)
    have hx₀_dir : x₀ ∈ arrDirSubmod planes σ := hCentral_face_in_submod σ hσ_le x₀ hx₀_face
    have hrk_le : arrRank planes σ ≤ 3 := (hSpec_rk_le σ hσ_real).1
    have hrk_ne0 : arrRank planes σ ≠ 0 := by
      intro hrk0
      have hbot : arrDirSubmod planes σ = ⊥ := Submodule.finrank_eq_zero.mp hrk0
      rw [hbot, Submodule.mem_bot] at hx₀_dir
      exact hx₀_ne hx₀_dir
    have hrk_ne1 : arrRank planes σ ≠ 1 := by
      intro hrk1
      have hσ_R₁ : σ ∈ R₁ := Finset.mem_filter.mpr ⟨hσ_real, hrk1, hσ_le⟩
      exact hx₀.2 (Set.mem_iUnion₂.mpr ⟨σ, hσ_R₁, hx₀_face, hx₀.1⟩)
    have hrk_or : arrRank planes σ = 3 ∨ arrRank planes σ = 2 := by omega
    exact ⟨hσ_real, hσ_le, hrk_or⟩

  
  have hRank2Split : ∀ (σ : ArrSign planes.length) (x₀ : R3),
      σ ∈ arrRealizable planes 1 →
      arrSignLe τ₀ σ →
      arrRank planes σ = 2 →
      x₀ ∈ arrRelInt planes 1 σ →
      x₀ ∈ openCube3 1 \ {(0 : R3)} →
      ∃ (τ_p τ_m : ArrSign planes.length) (n_σ : R3) (r_x : ℝ),
        τ_p ∈ arrRealizable planes 1 ∧ arrRank planes τ_p = 3 ∧ arrSignLe τ₀ τ_p ∧
        τ_m ∈ arrRealizable planes 1 ∧ arrRank planes τ_m = 3 ∧ arrSignLe τ₀ τ_m ∧
        0 < r_x ∧ n_σ ≠ 0 ∧ inner ℝ n_σ x₀ = 0 ∧
        Metric.ball x₀ r_x ⊆ openCube3 1 \ {(0 : R3)} ∧
        (∀ y ∈ Metric.ball x₀ r_x, 0 ≤ inner ℝ n_σ y → y ∈ arrClosedFace planes 1 τ_p) ∧
        (∀ y ∈ Metric.ball x₀ r_x, inner ℝ n_σ y ≤ 0 → y ∈ arrClosedFace planes 1 τ_m) := by
    intro σ x₀ hσ_real hσ_le hrk2 hx₀_rel hx₀_open
    have hex_i₀ : ∃ i₀ : Fin planes.length, σ i₀ = 1 := by
      by_contra hall
      have hall' : ∀ i : Fin planes.length, σ i ≠ 1 := fun i h => hall ⟨i, h⟩
      have hrk3 := hRank_eq3_of_no1 σ hall'
      omega
    rcases hex_i₀ with ⟨i₀, hσ_i₀⟩
    let n_σ : R3 := (planes[i₀.val]'i₀.isLt).1
    have hn_ne : n_σ ≠ 0 := hGrid.2.2.1 _ (List.getElem_mem i₀.isLt)
    have hn_pos : 0 < ‖n_σ‖ := norm_pos_iff.mpr hn_ne
    have hn_inner_pos : 0 < inner ℝ n_σ n_σ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hn_pos
    have hσ1_rhs0 : ∀ j : Fin planes.length, σ j = 1 → (planes[j.val]'j.isLt).2 = 0 := by
      intro j hσj
      apply hCentral_rhs_zero j
      rcases hσ_le j with heq | h1
      · exact heq.trans hσj
      · exact h1
    have hn_x₀ : inner ℝ n_σ x₀ = 0 := by
      have h1 : arrPtSign planes x₀ i₀ = 1 := by rw [hx₀_rel.2, hσ_i₀]
      have heq := (hPtSign_eq1_iff x₀ i₀).mp h1
      rwa [hσ1_rhs0 i₀ hσ_i₀] at heq
    let φ : R3 →ₗ[ℝ] ℝ := (innerSL ℝ n_σ).toLinearMap
    have hSub_le_ker : arrDirSubmod planes σ ≤ LinearMap.ker φ :=
      fun v hv => hv i₀ hσ_i₀
    have hRange_top : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨(r / inner ℝ n_σ n_σ) • n_σ, ?_⟩
      change inner ℝ n_σ ((r / inner ℝ n_σ n_σ) • n_σ) = r
      rw [inner_smul_right, div_mul_cancel₀ _ hn_inner_pos.ne']
    have hKer_rk2 : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
      have hrr := LinearMap.finrank_range_add_finrank_ker φ
      rw [hRange_top, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrr
      omega
    have hSub_eq_ker : arrDirSubmod planes σ = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hSub_le_ker (hrk2.trans hKer_rk2.symm)
    have hCollinear : ∀ j : Fin planes.length, σ j = 1 →
        ∃ c_j : ℝ, c_j ≠ 0 ∧ (planes[j.val]'j.isLt).1 = c_j • n_σ := by
      intro j hσj
      let p_j := (planes[j.val]'j.isLt).1
      let c_j : ℝ := inner ℝ n_σ p_j / inner ℝ n_σ n_σ
      let u_j : R3 := p_j - c_j • n_σ
      have hu_ker : u_j ∈ LinearMap.ker φ := by
        change inner ℝ n_σ (p_j - c_j • n_σ) = 0
        rw [inner_sub_right, inner_smul_right]
        dsimp only [c_j]
        rw [div_mul_cancel₀ _ hn_inner_pos.ne', sub_self]
      have hu_dir : u_j ∈ arrDirSubmod planes σ := hSub_eq_ker ▸ hu_ker
      have hp_u : inner ℝ p_j u_j = 0 := hu_dir j hσj
      have hu_self : inner ℝ u_j u_j = 0 := by
        change inner ℝ (p_j - c_j • n_σ) u_j = 0
        rw [inner_sub_left, real_inner_smul_left, hp_u,
          (show inner ℝ n_σ u_j = 0 from hu_ker), mul_zero, sub_zero]
      have hu_zero : u_j = 0 := inner_self_eq_zero.mp hu_self
      have hp_eq : p_j = c_j • n_σ := sub_eq_zero.mp hu_zero
      have hcj_ne : c_j ≠ 0 := by
        intro hc0
        have hp_ne : p_j ≠ 0 := hGrid.2.2.1 _ (List.getElem_mem j.isLt)
        rw [hp_eq, hc0, zero_smul] at hp_ne
        exact hp_ne rfl
      exact ⟨c_j, hcj_ne, hp_eq⟩

    obtain ⟨ε_x, hεx_pos, hBall_εx, _⟩ := hSpec_ball σ hσ_real x₀ hx₀_rel
    have hx₀_ne : x₀ ≠ 0 := hx₀_open.2
    have hx₀_norm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hx₀_cnorm_lt : cubeNorm3 x₀ < 1 := (hOpenCube_iff 1 x₀).mp hx₀_open.1
    let r_x : ℝ := min (min (ε_x / 2) (‖x₀‖ / 2)) ((1 - cubeNorm3 x₀) / 2)
    have hrx_pos : 0 < r_x :=
      lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hrx_le_ε : r_x ≤ ε_x / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hrx_le_nx : r_x ≤ ‖x₀‖ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hrx_le_cn : r_x ≤ (1 - cubeNorm3 x₀) / 2 := min_le_right _ _

    have hBall_sub : Metric.ball x₀ r_x ⊆ openCube3 1 \ {(0 : R3)} := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      refine ⟨fun k => ?_, ?_⟩
      · have hyk : |y k - x₀ k| ≤ ‖y - x₀‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x₀) k
        have hxk : |x₀ k| ≤ cubeNorm3 x₀ := hCoord_le_cubeNorm x₀ k
        have htri : |y k| ≤ |y k - x₀ k| + |x₀ k| := by
          calc |y k| = |(y k - x₀ k) + x₀ k| := by ring_nf
            _ ≤ |y k - x₀ k| + |x₀ k| := abs_add_le _ _
        linarith
      · intro hy0
        rw [Set.mem_singleton_iff] at hy0
        rw [hy0, zero_sub, norm_neg] at hy
        linarith

    have hBall_signLe : ∀ y ∈ Metric.ball x₀ r_x, arrSignLe σ (arrPtSign planes y) := by
      intro y hy
      have hy_open := (hBall_sub hy).1
      have hy_cube1 : y ∈ closedCube3 1 := fun k => (hy_open k).le
      have hy_εx : y ∈ Metric.ball x₀ ε_x := by
        rw [Metric.mem_ball] at hy ⊢; linarith
      exact hBall_εx y ⟨hy_εx, hy_cube1⟩

    let s_step : ℝ := r_x / (2 * ‖n_σ‖)
    have hs_pos : 0 < s_step := div_pos hrx_pos (mul_pos zero_lt_two hn_pos)
    have hs_norm : s_step * ‖n_σ‖ = r_x / 2 := by
      dsimp only [s_step]; field_simp [hn_pos.ne']
    let y_p : R3 := x₀ + s_step • n_σ
    let y_m : R3 := x₀ - s_step • n_σ
    have hy_p_ball : y_p ∈ Metric.ball x₀ r_x := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs_pos.le, hs_norm]
      linarith
    have hy_m_ball : y_m ∈ Metric.ball x₀ r_x := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y_m - x₀ = -(s_step • n_σ) := by dsimp only [y_m]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, hs_norm]
      linarith
    have hy_p_inner : 0 < inner ℝ n_σ y_p := by
      dsimp only [y_p]
      rw [inner_add_right, inner_smul_right, hn_x₀, zero_add]
      exact mul_pos hs_pos hn_inner_pos
    have hy_m_inner : inner ℝ n_σ y_m < 0 := by
      dsimp only [y_m]
      rw [inner_sub_right, inner_smul_right, hn_x₀, zero_sub, neg_lt_zero]
      exact mul_pos hs_pos hn_inner_pos

    let τ_p : ArrSign planes.length := arrPtSign planes y_p
    let τ_m : ArrSign planes.length := arrPtSign planes y_m
    have hy_p_cube1 : y_p ∈ closedCube3 1 := fun k => ((hBall_sub hy_p_ball).1 k).le
    have hy_m_cube1 : y_m ∈ closedCube3 1 := fun k => ((hBall_sub hy_m_ball).1 k).le
    have hτ_p_real : τ_p ∈ arrRealizable planes 1 := (hSpec_pt y_p hy_p_cube1).1
    have hτ_m_real : τ_m ∈ arrRealizable planes 1 := (hSpec_pt y_m hy_m_cube1).1
    have hσ_le_τ_p : arrSignLe σ τ_p := hBall_signLe y_p hy_p_ball
    have hσ_le_τ_m : arrSignLe σ τ_m := hBall_signLe y_m hy_m_ball
    have hτ_p_le : arrSignLe τ₀ τ_p := hSpec_trans τ₀ σ τ_p hσ_le hσ_le_τ_p
    have hτ_m_le : arrSignLe τ₀ τ_m := hSpec_trans τ₀ σ τ_m hσ_le hσ_le_τ_m
    have hτ_p_no1 : ∀ j : Fin planes.length, τ_p j ≠ 1 := by
      intro j
      by_cases hσj : σ j = 1
      · obtain ⟨c_j, hcj_ne, hp_eq⟩ := hCollinear j hσj
        intro h1
        have heq := (hPtSign_eq1_iff y_p j).mp h1
        rw [hp_eq, hσ1_rhs0 j hσj, real_inner_smul_left] at heq
        exact (mul_ne_zero hcj_ne hy_p_inner.ne') heq
      · rw [← (hσ_le_τ_p j).resolve_right hσj]
        exact hσj
    have hτ_m_no1 : ∀ j : Fin planes.length, τ_m j ≠ 1 := by
      intro j
      by_cases hσj : σ j = 1
      · obtain ⟨c_j, hcj_ne, hp_eq⟩ := hCollinear j hσj
        intro h1
        have heq := (hPtSign_eq1_iff y_m j).mp h1
        rw [hp_eq, hσ1_rhs0 j hσj, real_inner_smul_left] at heq
        exact (mul_ne_zero hcj_ne hy_m_inner.ne) heq
      · rw [← (hσ_le_τ_m j).resolve_right hσj]
        exact hσj

    refine ⟨τ_p, τ_m, n_σ, r_x,
      hτ_p_real, hRank_eq3_of_no1 τ_p hτ_p_no1, hτ_p_le,
      hτ_m_real, hRank_eq3_of_no1 τ_m hτ_m_no1, hτ_m_le,
      hrx_pos, hn_ne, hn_x₀, hBall_sub, ?_, ?_⟩
    · intro y hy hny_nonneg
      have hy_cube1 : y ∈ closedCube3 1 := fun k => ((hBall_sub hy).1 k).le
      refine ⟨hy_cube1, fun j => ?_⟩
      dsimp only
      by_cases hσj : σ j = 1
      · obtain ⟨c_j, hcj_ne, hp_eq⟩ := hCollinear j hσj
        have hp0 := hσ1_rhs0 j hσj
        rcases lt_or_gt_of_ne hcj_ne with hcj_neg | hcj_pos
        · have hy_p_lt : inner ℝ (planes[j.val]'j.isLt).1 y_p < (planes[j.val]'j.isLt).2 := by
            rw [hp_eq, hp0, real_inner_smul_left]
            exact mul_neg_of_neg_of_pos hcj_neg hy_p_inner
          have hτ_p_0 : τ_p j = 0 := (hPtSign_eq0_iff y_p j).mpr hy_p_lt
          refine ⟨fun _ => ?_, fun hne0 => absurd hτ_p_0 hne0⟩
          rw [hp_eq, hp0, real_inner_smul_left]
          exact mul_nonpos_of_nonpos_of_nonneg hcj_neg.le hny_nonneg
        · have hy_p_gt : (planes[j.val]'j.isLt).2 < inner ℝ (planes[j.val]'j.isLt).1 y_p := by
            rw [hp_eq, hp0, real_inner_smul_left]
            exact mul_pos hcj_pos hy_p_inner
          have hτ_p_2 : τ_p j = 2 := (hPtSign_eq2_iff y_p j).mpr hy_p_gt
          refine ⟨fun hne2 => absurd hτ_p_2 hne2, fun _ => ?_⟩
          rw [hp_eq, hp0, real_inner_smul_left]
          exact mul_nonneg hcj_pos.le hny_nonneg
      · have hy_eq : σ j = arrPtSign planes y j := (hBall_signLe y hy j).resolve_right hσj
        have hτ_p_eq : σ j = τ_p j := (hσ_le_τ_p j).resolve_right hσj
        have hsign : arrPtSign planes y j = τ_p j := hy_eq.symm.trans hτ_p_eq
        have hb := hPtSign_bounds y j
        exact ⟨fun hne2 => hb.1 (hsign ▸ hne2), fun hne0 => hb.2 (hsign ▸ hne0)⟩
    · intro y hy hny_nonpos
      have hy_cube1 : y ∈ closedCube3 1 := fun k => ((hBall_sub hy).1 k).le
      refine ⟨hy_cube1, fun j => ?_⟩
      dsimp only
      by_cases hσj : σ j = 1
      · obtain ⟨c_j, hcj_ne, hp_eq⟩ := hCollinear j hσj
        have hp0 := hσ1_rhs0 j hσj
        rcases lt_or_gt_of_ne hcj_ne with hcj_neg | hcj_pos
        · have hy_m_gt : (planes[j.val]'j.isLt).2 < inner ℝ (planes[j.val]'j.isLt).1 y_m := by
            rw [hp_eq, hp0, real_inner_smul_left]
            exact mul_pos_of_neg_of_neg hcj_neg hy_m_inner
          have hτ_m_2 : τ_m j = 2 := (hPtSign_eq2_iff y_m j).mpr hy_m_gt
          refine ⟨fun hne2 => absurd hτ_m_2 hne2, fun _ => ?_⟩
          rw [hp_eq, hp0, real_inner_smul_left]
          exact mul_nonneg_of_nonpos_of_nonpos hcj_neg.le hny_nonpos
        · have hy_m_lt : inner ℝ (planes[j.val]'j.isLt).1 y_m < (planes[j.val]'j.isLt).2 := by
            rw [hp_eq, hp0, real_inner_smul_left]
            exact mul_neg_of_pos_of_neg hcj_pos hy_m_inner
          have hτ_m_0 : τ_m j = 0 := (hPtSign_eq0_iff y_m j).mpr hy_m_lt
          refine ⟨fun _ => ?_, fun hne0 => absurd hτ_m_0 hne0⟩
          rw [hp_eq, hp0, real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos hcj_pos.le hny_nonpos
      · have hy_eq : σ j = arrPtSign planes y j := (hBall_signLe y hy j).resolve_right hσj
        have hτ_m_eq : σ j = τ_m j := (hσ_le_τ_m j).resolve_right hσj
        have hsign : arrPtSign planes y j = τ_m j := hy_eq.symm.trans hτ_m_eq
        have hb := hPtSign_bounds y j
        exact ⟨fun hne2 => hb.1 (hsign ▸ hne2), fun hne0 => hb.2 (hsign ▸ hne0)⟩

  
  have hTwoChamberOpen : ∀ (L_p L_m : R3 ≃ₗ[ℝ] R3) (x₀ n : R3) (r_x : ℝ),
      0 < r_x →
      x₀ ≠ 0 →
      n ≠ 0 →
      inner ℝ n x₀ = 0 →
      Set.InjOn f (Metric.ball x₀ r_x) →
      (∀ y ∈ Metric.ball x₀ r_x, 0 ≤ inner ℝ n y → f y = L_p y) →
      (∀ y ∈ Metric.ball x₀ r_x, inner ℝ n y ≤ 0 → f y = L_m y) →
      ∃ O_z : Set R3,
        IsOpen O_z ∧
        f x₀ ∈ O_z ∧
        (0 : R3) ∉ O_z ∧
        ∀ z ∈ O_z,
          (∃ y ∈ Metric.ball x₀ r_x, 0 ≤ inner ℝ n y ∧ z = L_p y) ∨
          (∃ y ∈ Metric.ball x₀ r_x, inner ℝ n y ≤ 0 ∧ z = L_m y) := by
    intro L_p L_m x₀ n r_x hrx_pos hx₀_ne hn_ne hn_x₀ hInj_B hf_pos hf_neg
    let B_x : Set R3 := Metric.ball x₀ r_x
    let e_p : R3 ≃ₜ R3 := L_p.toContinuousLinearEquiv.toHomeomorph
    let e_m : R3 ≃ₜ R3 := L_m.toContinuousLinearEquiv.toHomeomorph
    have he_p_apply : ∀ y : R3, e_p y = L_p y := fun _ => rfl
    have he_m_apply : ∀ y : R3, e_m y = L_m y := fun _ => rfl
    have hx₀_B : x₀ ∈ B_x := Metric.mem_ball_self hrx_pos
    have hfx₀_pos : f x₀ = L_p x₀ := hf_pos x₀ hx₀_B (ge_of_eq hn_x₀)
    have hfx₀_neg : f x₀ = L_m x₀ := hf_neg x₀ hx₀_B (le_of_eq hn_x₀)
    have hLx₀_eq : L_p x₀ = L_m x₀ := hfx₀_pos.symm.trans hfx₀_neg

    have hKer_agree : ∀ v : R3, inner ℝ n v = 0 → L_p v = L_m v := by
      intro v hnv
      let c : ℝ := r_x / (2 * (‖v‖ + 1))
      have hv_den : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
      have hc_pos : 0 < c := div_pos hrx_pos (mul_pos zero_lt_two hv_den)
      have hy_B : x₀ + c • v ∈ B_x := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc_pos.le]
        have hcmul : c * (‖v‖ + 1) = r_x / 2 := by
          dsimp only [c]; field_simp [hv_den.ne']
        nlinarith [norm_nonneg v]
      have hny : inner ℝ n (x₀ + c • v) = 0 := by
        rw [inner_add_right, inner_smul_right, hn_x₀, hnv, mul_zero, add_zero]
      have h1 := hf_pos (x₀ + c • v) hy_B (ge_of_eq hny)
      have h2 := hf_neg (x₀ + c • v) hy_B (le_of_eq hny)
      have hL_eq : L_p (x₀ + c • v) = L_m (x₀ + c • v) := h1.symm.trans h2
      rw [map_add, map_add, map_smul, map_smul, hLx₀_eq] at hL_eq
      have hc_eq : c • L_p v = c • L_m v := add_left_cancel hL_eq
      have hsub0 : c • (L_p v - L_m v) = 0 := by rw [smul_sub, hc_eq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left hc_pos.ne')

    let m_p : R3 := (LinearMap.adjoint L_p.symm.toLinearMap) n
    have hm_p_inner : ∀ z : R3, inner ℝ m_p z = inner ℝ n (L_p.symm z) :=
      fun z => LinearMap.adjoint_inner_left L_p.symm.toLinearMap z n
    have hm_p_L_p : ∀ y : R3, inner ℝ m_p (L_p y) = inner ℝ n y := by
      intro y; rw [hm_p_inner, L_p.symm_apply_apply]

    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
    have hn_inner_pos : 0 < inner ℝ n n := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hn_pos
    let κ : ℝ := inner ℝ m_p (L_m n) / inner ℝ n n
    have hm_p_L_m : ∀ y : R3, inner ℝ m_p (L_m y) = κ * inner ℝ n y := by
      intro y
      let c_y : ℝ := inner ℝ n y / inner ℝ n n
      let y_par : R3 := y - c_y • n
      have hny_par : inner ℝ n y_par = 0 := by
        dsimp only [y_par, c_y]
        rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hn_inner_pos.ne', sub_self]
      have hy_decomp : y = y_par + c_y • n := by dsimp only [y_par]; abel
      calc inner ℝ m_p (L_m y)
          = inner ℝ m_p (L_m (y_par + c_y • n)) := by rw [← hy_decomp]
        _ = inner ℝ m_p (L_m y_par) + c_y * inner ℝ m_p (L_m n) := by
            rw [map_add, map_smul, inner_add_right, inner_smul_right]
        _ = inner ℝ m_p (L_p y_par) + c_y * inner ℝ m_p (L_m n) := by
            rw [hKer_agree y_par hny_par]
        _ = inner ℝ n y_par + c_y * inner ℝ m_p (L_m n) := by rw [hm_p_L_p]
        _ = κ * inner ℝ n y := by
            rw [hny_par, zero_add]
            dsimp only [c_y, κ]
            field_simp [hn_inner_pos.ne']

    have hκ_ne : κ ≠ 0 := by
      intro hκ0
      have hm_Ln0 : inner ℝ m_p (L_m n) = 0 := by
        dsimp only [κ] at hκ0
        exact (div_eq_zero_iff.mp hκ0).resolve_right hn_inner_pos.ne'
      let v : R3 := L_p.symm (L_m n)
      have hL_pv : L_p v = L_m n := L_p.apply_symm_apply _
      have hnv : inner ℝ n v = 0 := by
        rw [← hm_p_L_p v, hL_pv, hm_Ln0]
      have hL_mv : L_m v = L_m n := (hKer_agree v hnv).symm.trans hL_pv
      have hvn : v = n := L_m.injective hL_mv
      rw [hvn] at hnv
      exact hn_inner_pos.ne' hnv

    have hκ_pos : 0 < κ := by
      by_contra hnot
      have hκ_neg : κ < 0 := lt_of_le_of_ne (not_lt.mp hnot) hκ_ne
      have hOpen_pos_img : IsOpen (e_p '' B_x) := e_p.isOpenMap _ Metric.isOpen_ball
      have hmem_pos_img : L_m x₀ ∈ e_p '' B_x := ⟨x₀, hx₀_B, hLx₀_eq⟩
      obtain ⟨δ, hδ_pos, hBall_δ⟩ := Metric.isOpen_iff.mp hOpen_pos_img (L_m x₀) hmem_pos_img
      have hLn_den : 0 < ‖L_m n‖ + 1 := by linarith [norm_nonneg (L_m n)]
      let t : ℝ := min (r_x / (2 * ‖n‖)) (δ / (2 * (‖L_m n‖ + 1)))
      have ht_pos : 0 < t := lt_min (div_pos hrx_pos (mul_pos zero_lt_two hn_pos))
        (div_pos hδ_pos (mul_pos zero_lt_two hLn_den))
      let x_m : R3 := x₀ - t • n
      have hx_m_B : x_m ∈ B_x := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x_m - x₀ = -(t • n) := by dsimp only [x_m]; abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have htle : t ≤ r_x / (2 * ‖n‖) := min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_right htle hn_pos.le
        have hr : r_x / (2 * ‖n‖) * ‖n‖ = r_x / 2 := by field_simp [hn_pos.ne']
        linarith
      have hnx_m_neg : inner ℝ n x_m < 0 := by
        dsimp only [x_m]
        rw [inner_sub_right, inner_smul_right, hn_x₀, zero_sub, neg_lt_zero]
        exact mul_pos ht_pos hn_inner_pos
      have hLx_m_ball : L_m x_m ∈ Metric.ball (L_m x₀) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : L_m x_m - L_m x₀ = -(t • L_m n) := by
          dsimp only [x_m]; rw [map_sub, map_smul]; abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have htle : t ≤ δ / (2 * (‖L_m n‖ + 1)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right htle hLn_den.le
        have hr : δ / (2 * (‖L_m n‖ + 1)) * (‖L_m n‖ + 1) = δ / 2 := by
          field_simp [hLn_den.ne']
        nlinarith [norm_nonneg (L_m n)]
      obtain ⟨x_p, hx_p_B, hx_p_eq⟩ := hBall_δ hLx_m_ball
      rw [he_p_apply] at hx_p_eq
      have hnx_p_pos : 0 < inner ℝ n x_p := by
        rw [← hm_p_L_p x_p, hx_p_eq, hm_p_L_m x_m]
        exact mul_pos_of_neg_of_neg hκ_neg hnx_m_neg
      have hfx_eq : f x_p = f x_m := by
        rw [hf_pos x_p hx_p_B hnx_p_pos.le, hf_neg x_m hx_m_B hnx_m_neg.le, hx_p_eq]
      have hx_eq := hInj_B hx_p_B hx_m_B hfx_eq
      rw [hx_eq] at hnx_p_pos
      linarith

    let O_z : Set R3 := ((e_p '' B_x) ∩ (e_m '' B_x)) \ {(0 : R3)}
    have hOpen_Oz : IsOpen O_z :=
      ((e_p.isOpenMap _ Metric.isOpen_ball).inter
        (e_m.isOpenMap _ Metric.isOpen_ball)).sdiff isClosed_singleton
    have hfx₀_ne0 : f x₀ ≠ 0 := by
      rw [hfx₀_pos]
      intro h0
      exact hx₀_ne (L_p.injective (h0.trans (map_zero L_p).symm))
    have hfx₀_Oz : f x₀ ∈ O_z :=
      ⟨⟨⟨x₀, hx₀_B, hfx₀_pos.symm⟩, ⟨x₀, hx₀_B, hfx₀_neg.symm⟩⟩, hfx₀_ne0⟩
    refine ⟨O_z, hOpen_Oz, hfx₀_Oz, fun h => h.2 rfl, fun z hz => ?_⟩
    by_cases hmz : 0 ≤ inner ℝ m_p z
    · rcases hz.1.1 with ⟨y, hyB, rfl⟩
      rw [he_p_apply] at hmz ⊢
      rw [hm_p_L_p] at hmz
      exact Or.inl ⟨y, hyB, hmz, rfl⟩
    · have hmz_lt : inner ℝ m_p z < 0 := not_le.mp hmz
      rcases hz.1.2 with ⟨y, hyB, rfl⟩
      rw [he_m_apply] at hmz_lt ⊢
      rw [hm_p_L_m] at hmz_lt
      have hny_le : inner ℝ n y ≤ 0 := by nlinarith
      exact Or.inr ⟨y, hyB, hny_le, rfl⟩

  
  let Φ : R3 → R3 := fun x => cubeSphereProj 1 (f x)
  have hSρ_sub_cube1 : S_ρ ⊆ closedCube3 1 := fun x hx => (hCubeρ_sub x hx.1).2
  have hSρ_fx_ne0 : ∀ x ∈ S_ρ, f x ≠ 0 := by
    intro x hx hfx0
    have hx_norm : cubeNorm3 x = ρ := (hBdryCube_iff ρ x).mp hx
    have hx_ne0 : x ≠ 0 := fun h0 => by
      rw [h0, (hCubeNorm_eq_zero 0).mpr rfl] at hx_norm
      linarith
    exact hx_ne0 (hInj (hSρ_sub_cube1 hx) h0_cube1 (hfx0.trans hf0.symm))
  have hSρ_fnorm_pos : ∀ x ∈ S_ρ, 0 < cubeNorm3 (f x) :=
    fun x hx => hCubeNorm_pos (hSρ_fx_ne0 x hx)
  have hΦ_maps : ∀ x ∈ S_ρ, Φ x ∈ S₁ :=
    fun x hx => hProj_mem_bdry zero_lt_one (hSρ_fx_ne0 x hx)

  have hCont_f_Sρ : ContinuousOn f S_ρ := hCont_f.mono hSρ_sub_cube1
  have hCont_fnorm_Sρ : ContinuousOn (fun x => cubeNorm3 (f x)) S_ρ :=
    hCont_cubeNorm.comp_continuousOn hCont_f_Sρ
  have hCont_Φ : ContinuousOn Φ S_ρ :=
    (continuousOn_const.div hCont_fnorm_Sρ (fun x hx => (hSρ_fnorm_pos x hx).ne')).smul
      hCont_f_Sρ

  have hCompact_Sρ : IsCompact S_ρ := (hCompactCube ρ).diff (hOpenCube ρ)
  let F_img : Set R3 := Φ '' S_ρ
  have hCompact_Fimg : IsCompact F_img := hCompact_Sρ.image_of_continuousOn hCont_Φ
  have hClosed_Fimg : IsClosed F_img := hCompact_Fimg.isClosed

  have hInj_Φ_le : ∀ x₁ ∈ S_ρ, ∀ x₂ ∈ S_ρ,
      Φ x₁ = Φ x₂ → cubeNorm3 (f x₁) ≤ cubeNorm3 (f x₂) → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hΦ_eq hs_le
    let s₁ : ℝ := cubeNorm3 (f x₁)
    let s₂ : ℝ := cubeNorm3 (f x₂)
    have hs₁_pos : 0 < s₁ := hSρ_fnorm_pos x₁ hx₁
    have hs₂_pos : 0 < s₂ := hSρ_fnorm_pos x₂ hx₂
    let c : ℝ := s₁ / s₂
    have hc_nonneg : 0 ≤ c := div_nonneg hs₁_pos.le hs₂_pos.le
    have hc_le1 : c ≤ 1 := (div_le_one hs₂_pos).mpr hs_le
    have hfx₁_eq : f x₁ = c • f x₂ := by
      have hsmul := congrArg (fun z : R3 => s₁ • z) hΦ_eq
      dsimp only [Φ, cubeSphereProj] at hsmul
      rw [smul_smul, smul_smul, mul_one_div_cancel hs₁_pos.ne', one_smul] at hsmul
      simpa only [c, s₂, div_eq_mul_inv, one_div, one_mul] using hsmul
    obtain ⟨τ₃, hτ₃_real, hrk3, hτ₃_le, hx₂_face⟩ := hCover x₂ hx₂.1
    have hcx₂_ρ : c • x₂ ∈ closedCube3 ρ := by
      rw [hClosedCube_iff, hCubeNorm_smul, abs_of_nonneg hc_nonneg,
        (hBdryCube_iff ρ x₂).mp hx₂]
      nlinarith
    have h0_face := hOrigin_in_central τ₃ hτ₃_real hτ₃_le
    have hcx₂_face := hCone_closed τ₃ hτ₃_real hτ₃_le x₂ hx₂_face c hc_nonneg hcx₂_ρ
    obtain ⟨L, hL_eq⟩ := hChamberLin τ₃ hτ₃_real hrk3 h0_face
    have hfcx₂ : f (c • x₂) = f x₁ := by
      rw [hL_eq (c • x₂) hcx₂_face, map_smul, ← hL_eq x₂ hx₂_face, ← hfx₁_eq]
    have hcx₂_eq_x₁ : c • x₂ = x₁ := hInj hcx₂_face.1 (hSρ_sub_cube1 hx₁) hfcx₂
    have hc_eq1 : c = 1 := by
      have hn := congrArg cubeNorm3 hcx₂_eq_x₁
      rw [hCubeNorm_smul, abs_of_nonneg hc_nonneg,
        (hBdryCube_iff ρ x₂).mp hx₂, (hBdryCube_iff ρ x₁).mp hx₁] at hn
      exact mul_right_cancel₀ hρ_pos.ne' (by linarith)
    rw [← hcx₂_eq_x₁, hc_eq1, one_smul]

  have hInj_Φ : Set.InjOn Φ S_ρ := by
    intro x₁ hx₁ x₂ hx₂ hΦ_eq
    rcases le_total (cubeNorm3 (f x₁)) (cubeNorm3 (f x₂)) with hle | hge
    · exact hInj_Φ_le x₁ hx₁ x₂ hx₂ hΦ_eq hle
    · exact (hInj_Φ_le x₂ hx₂ x₁ hx₁ hΦ_eq.symm hge).symm

  have hSρ_diff_ne : (S_ρ \ X_rays).Nonempty := by
    let γ : ℝ → R3 := fun t => BraidClosure.mkR3 ρ t 0
    have hγ_inj : Function.Injective γ := by
      intro t₁ t₂ hEq
      have h1 := congrArg (fun z : R3 => z 1) hEq
      simpa [γ, BraidClosure.mkR3] using h1
    have hγ_sub : γ '' Set.Ioo (-ρ) ρ ⊆ S_ρ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hBdryCube_iff]
      have ht_abs : |t| < ρ := abs_lt.mpr ht
      have h0 : (γ t) 0 = ρ := by simp [γ, BraidClosure.mkR3]
      have h1 : (γ t) 1 = t := by simp [γ, BraidClosure.mkR3]
      have h2 : (γ t) 2 = 0 := by simp [γ, BraidClosure.mkR3]
      unfold cubeNorm3
      rw [h0, h1, h2, abs_of_pos hρ_pos, abs_zero, max_eq_left ht_abs.le, max_eq_left hρ_pos.le]
    have hIoo_inf : (Set.Ioo (-ρ) ρ).Infinite := Set.Ioo_infinite (by linarith)
    have hSρ_inf : S_ρ.Infinite :=
      (hIoo_inf.image hγ_inj.injOn).mono hγ_sub
    exact (hSρ_inf.sdiff hX_fin).nonempty
  obtain ⟨x_wit, hx_wit⟩ := hSρ_diff_ne

  have hLocalOpen : ∀ x₀ ∈ S_ρ \ X_rays,
      ∃ U : Set R3, IsOpen U ∧ Φ x₀ ∈ U ∧ S₁ ∩ U ⊆ F_img := by
    intro x₀ hx₀
    obtain ⟨hσ_real, hσ_le, hrk_or⟩ := hStrat x₀ hx₀
    let σ := arrPtSign planes x₀
    have hx₀_cube1 : x₀ ∈ closedCube3 1 := hSρ_sub_cube1 hx₀.1
    have hx₀_rel : x₀ ∈ arrRelInt planes 1 σ := (hSpec_pt x₀ hx₀_cube1).2
    have hx₀_norm : cubeNorm3 x₀ = ρ := (hBdryCube_iff ρ x₀).mp hx₀.1
    have hx₀_ne0 : x₀ ≠ 0 := fun h0 => by
      rw [h0, (hCubeNorm_eq_zero 0).mpr rfl] at hx₀_norm; linarith
    rcases hrk_or with hrk3 | hrk2
    · have h0_face := hOrigin_in_central σ hσ_real hσ_le
      obtain ⟨L, hL_eq⟩ := hChamberLin σ hσ_real hrk3 h0_face
      let e_L : R3 ≃ₜ R3 := L.toContinuousLinearEquiv.toHomeomorph
      let W : Set R3 := e_L '' (arrRelInt planes 1 σ \ {(0 : R3)})
      have hOpen_W : IsOpen W :=
        e_L.isOpenMap _ ((hSpec_rk3 σ hσ_real hrk3).2.1.sdiff isClosed_singleton)
      have h0_not_W : (0 : R3) ∉ W := by
        rintro ⟨u, ⟨_, hu_ne⟩, hu_eq⟩
        change L u = 0 at hu_eq
        exact hu_ne (L.injective (hu_eq.trans (map_zero L).symm))
      have hx₀_face : x₀ ∈ arrClosedFace planes 1 σ :=
        (hSpec_closed σ hσ_real x₀ hx₀_cube1).mpr (hSpec_refl σ)
      have hfx₀_W : f x₀ ∈ W := ⟨x₀, ⟨hx₀_rel, hx₀_ne0⟩, (hL_eq x₀ hx₀_face).symm⟩
      let U : Set R3 := coneOf W
      have hSU_eq : S₁ ∩ U = cubeSphereProj 1 '' W := hConeOf_inter_S₁ h0_not_W
      have hΦx₀_SU : Φ x₀ ∈ S₁ ∩ U := by
        rw [hSU_eq]; exact ⟨f x₀, hfx₀_W, rfl⟩
      refine ⟨U, hConeOf_open hOpen_W, hΦx₀_SU.2, ?_⟩
      rw [hSU_eq]
      rintro _ ⟨_, ⟨u, ⟨hu_rel, hu_ne0⟩, rfl⟩, rfl⟩
      change cubeSphereProj 1 (L u) ∈ F_img
      have hu_pos : 0 < cubeNorm3 u := hCubeNorm_pos hu_ne0
      let c : ℝ := ρ / cubeNorm3 u
      have hc_pos : 0 < c := div_pos hρ_pos hu_pos
      let x' : R3 := c • u
      have hx'_Sρ : x' ∈ S_ρ := by
        rw [hBdryCube_iff]
        dsimp only [x', c]
        rw [hCubeNorm_smul, abs_of_pos hc_pos, div_mul_cancel₀ _ hu_pos.ne']
      have hx'_rel : x' ∈ arrRelInt planes 1 σ :=
        hCone_relInt σ hσ_real hσ_le u hu_rel c hc_pos hx'_Sρ.1
      have hx'_face : x' ∈ arrClosedFace planes 1 σ :=
        (hSpec_closed σ hσ_real x' hx'_rel.1).mpr (hx'_rel.2.symm ▸ hSpec_refl σ)
      refine ⟨x', hx'_Sρ, ?_⟩
      dsimp only [Φ, x']
      rw [hL_eq (c • u) hx'_face, map_smul, hProj_smul 1 hc_pos]
    · have hx₀_open1 : x₀ ∈ openCube3 1 \ {(0 : R3)} :=
        ⟨(hOpenCube_iff 1 x₀).mpr (by linarith), hx₀_ne0⟩
      obtain ⟨τ_p, τ_m, n_σ, r_x, hτ_p_real, hrk3_p, hτ_p_le, hτ_m_real, hrk3_m, hτ_m_le,
        hrx_pos, hn_ne, hn_x₀, hBall_sub, hHalf_pos, hHalf_neg⟩ :=
        hRank2Split σ x₀ hσ_real hσ_le hrk2 hx₀_rel hx₀_open1
      obtain ⟨L_p, hL_p_eq⟩ :=
        hChamberLin τ_p hτ_p_real hrk3_p (hOrigin_in_central τ_p hτ_p_real hτ_p_le)
      obtain ⟨L_m, hL_m_eq⟩ :=
        hChamberLin τ_m hτ_m_real hrk3_m (hOrigin_in_central τ_m hτ_m_real hτ_m_le)
      have hInj_B : Set.InjOn f (Metric.ball x₀ r_x) :=
        hInj.mono (fun y hy => fun k => ((hBall_sub hy).1 k).le)
      obtain ⟨O_z, hOpen_Oz, hfx₀_Oz, h0_not_Oz, hOz_cov⟩ :=
        hTwoChamberOpen L_p L_m x₀ n_σ r_x hrx_pos hx₀_ne0 hn_ne hn_x₀ hInj_B
          (fun y hy hny => hL_p_eq y (hHalf_pos y hy hny))
          (fun y hy hny => hL_m_eq y (hHalf_neg y hy hny))
      let U : Set R3 := coneOf O_z
      have hSU_eq : S₁ ∩ U = cubeSphereProj 1 '' O_z := hConeOf_inter_S₁ h0_not_Oz
      have hΦx₀_SU : Φ x₀ ∈ S₁ ∩ U := by
        rw [hSU_eq]; exact ⟨f x₀, hfx₀_Oz, rfl⟩
      refine ⟨U, hConeOf_open hOpen_Oz, hΦx₀_SU.2, ?_⟩
      rw [hSU_eq]
      rintro _ ⟨z, hz_Oz, rfl⟩
      rcases hOz_cov z hz_Oz with ⟨y, hyB, hny, rfl⟩ | ⟨y, hyB, hny, rfl⟩
      · have hy_ne0 : y ≠ 0 := (hBall_sub hyB).2
        have hy_pos : 0 < cubeNorm3 y := hCubeNorm_pos hy_ne0
        let c : ℝ := ρ / cubeNorm3 y
        have hc_pos : 0 < c := div_pos hρ_pos hy_pos
        let x' : R3 := c • y
        have hx'_Sρ : x' ∈ S_ρ := by
          rw [hBdryCube_iff]
          dsimp only [x', c]
          rw [hCubeNorm_smul, abs_of_pos hc_pos, div_mul_cancel₀ _ hy_pos.ne']
        have hx'_face :=
          hCone_closed τ_p hτ_p_real hτ_p_le y (hHalf_pos y hyB hny) c hc_pos.le hx'_Sρ.1
        refine ⟨x', hx'_Sρ, ?_⟩
        dsimp only [Φ, x']
        rw [hL_p_eq (c • y) hx'_face, map_smul, hProj_smul 1 hc_pos]
      · have hy_ne0 : y ≠ 0 := (hBall_sub hyB).2
        have hy_pos : 0 < cubeNorm3 y := hCubeNorm_pos hy_ne0
        let c : ℝ := ρ / cubeNorm3 y
        have hc_pos : 0 < c := div_pos hρ_pos hy_pos
        let x' : R3 := c • y
        have hx'_Sρ : x' ∈ S_ρ := by
          rw [hBdryCube_iff]
          dsimp only [x', c]
          rw [hCubeNorm_smul, abs_of_pos hc_pos, div_mul_cancel₀ _ hy_pos.ne']
        have hx'_face :=
          hCone_closed τ_m hτ_m_real hτ_m_le y (hHalf_neg y hyB hny) c hc_pos.le hx'_Sρ.1
        refine ⟨x', hx'_Sρ, ?_⟩
        dsimp only [Φ, x']
        rw [hL_m_eq (c • y) hx'_face, map_smul, hProj_smul 1 hc_pos]

  let Q₁ : Set R3 := Φ '' X_rays
  have hQ₁_fin : Q₁.Finite := hX_fin.image Φ
  let S' : Set R3 := S₁ \ Q₁
  obtain ⟨hPreconn_S', hDense_S'⟩ := hPunc Q₁ hQ₁_fin

  let U_in : Set R3 := ⋃₀ {U : Set R3 | IsOpen U ∧ S₁ ∩ U ⊆ F_img}
  let V_out : Set R3 := F_imgᶜ
  have hOpen_Uin : IsOpen U_in := isOpen_sUnion fun _ hU => hU.1
  have hOpen_Vout : IsOpen V_out := hClosed_Fimg.isOpen_compl
  have hCover_S' : S' ⊆ U_in ∪ V_out := by
    intro y hy
    by_cases hyF : y ∈ F_img
    · rcases hyF with ⟨x₀, hx₀_Sρ, rfl⟩
      have hx₀_not_X : x₀ ∉ X_rays := fun hxX => hy.2 ⟨x₀, hxX, rfl⟩
      obtain ⟨U, hU_open, hΦ_in_U, hSU⟩ := hLocalOpen x₀ ⟨hx₀_Sρ, hx₀_not_X⟩
      exact Or.inl ⟨U, ⟨hU_open, hSU⟩, hΦ_in_U⟩
    · exact Or.inr hyF
  have hDisj_S' : S' ∩ (U_in ∩ V_out) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hyS', hyUin, hyVout⟩
    rcases hyUin with ⟨U, ⟨_, hSU⟩, hyU⟩
    exact hyVout (hSU ⟨hyS'.1, hyU⟩)
  have hSub_or :=
    (isPreconnected_iff_subset_of_disjoint.mp hPreconn_S') U_in V_out
      hOpen_Uin hOpen_Vout hCover_S' hDisj_S'
  have hy_wit_S' : Φ x_wit ∈ S' := by
    refine ⟨hΦ_maps x_wit hx_wit.1, ?_⟩
    rintro ⟨x', hx'_X, hEq⟩
    have hx_eq := hInj_Φ (hX_sub hx'_X) hx_wit.1 hEq
    exact hx_wit.2 (hx_eq ▸ hx'_X)
  have hS'_sub_Uin : S' ⊆ U_in := by
    rcases hSub_or with h_in | h_out
    · exact h_in
    · exfalso
      exact h_out hy_wit_S' ⟨x_wit, hx_wit.1, rfl⟩
  have hS'_sub_Fimg : S' ⊆ F_img := by
    intro y hy
    rcases hS'_sub_Uin hy with ⟨U, ⟨_, hSU⟩, hyU⟩
    exact hSU ⟨hy.1, hyU⟩
  have hS₁_sub_Fimg : S₁ ⊆ F_img :=
    Set.Subset.trans hDense_S' (closure_minimal hS'_sub_Fimg hClosed_Fimg)

  obtain ⟨x_min, hx_min_Sρ, hMin⟩ :=
    hCompact_Sρ.exists_isMinOn ⟨x_wit, hx_wit.1⟩ hCont_fnorm_Sρ
  have hMin_le : ∀ x ∈ S_ρ, cubeNorm3 (f x_min) ≤ cubeNorm3 (f x) :=
    isMinOn_iff.mp hMin
  let r_min : ℝ := cubeNorm3 (f x_min)
  have hr_min_pos : 0 < r_min := hSρ_fnorm_pos x_min hx_min_Sρ

  refine ⟨r_min, hr_min_pos, fun y hy => ?_⟩
  by_cases hy0 : y = 0
  · subst hy0
    exact ⟨0, h0_cube1, hf0⟩
  · have hy_lt : cubeNorm3 y < r_min := (hOpenCube_iff r_min y).mp hy
    have hy_pos : 0 < cubeNorm3 y := hCubeNorm_pos hy0
    have hz_S₁ : cubeSphereProj 1 y ∈ S₁ := hProj_mem_bdry zero_lt_one hy0
    obtain ⟨x, hx_Sρ, hΦx_eq⟩ := hS₁_sub_Fimg hz_S₁
    have hfx_pos : 0 < cubeNorm3 (f x) := hSρ_fnorm_pos x hx_Sρ
    have hfx_ge : r_min ≤ cubeNorm3 (f x) := hMin_le x hx_Sρ
    let t : ℝ := cubeNorm3 y / cubeNorm3 (f x)
    have ht_pos : 0 < t := div_pos hy_pos hfx_pos
    have ht_lt1 : t < 1 := (div_lt_one hfx_pos).mpr (lt_of_lt_of_le hy_lt hfx_ge)
    have htx_ρ : t • x ∈ closedCube3 ρ := by
      rw [hClosedCube_iff, hCubeNorm_smul, abs_of_pos ht_pos,
        (hBdryCube_iff ρ x).mp hx_Sρ]
      nlinarith
    obtain ⟨τ₃, hτ₃_real, hrk3, hτ₃_le, hx_face⟩ := hCover x hx_Sρ.1
    have h0_face := hOrigin_in_central τ₃ hτ₃_real hτ₃_le
    have htx_face := hCone_closed τ₃ hτ₃_real hτ₃_le x hx_face t ht_pos.le htx_ρ
    obtain ⟨L, hL_eq⟩ := hChamberLin τ₃ hτ₃_real hrk3 h0_face
    refine ⟨t • x, htx_face.1, ?_⟩
    rw [hL_eq (t • x) htx_face, map_smul, ← hL_eq x hx_face]
    have ht_smul : t • f x = cubeNorm3 y • Φ x := by
      dsimp only [t, Φ, cubeSphereProj]
      rw [smul_smul, div_eq_mul_inv, one_div]
    rw [ht_smul, hΦx_eq]
    unfold cubeSphereProj
    rw [smul_smul, mul_one_div_cancel hy_pos.ne', one_smul]


theorem c2is_zh_chart_pa_pullback_and_periodic_slab : (∀ (R : ℝ), 0 < R → ∀ (planes : List (R3 × ℝ)),
      ∃ cells : List PolyCell3,
        IsPolyCellPartition (closedCube3 R) cells ∧
        ∀ H ∈ cells, ∀ p ∈ planes,
          (∀ x ∈ polyCellSet H, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet H, p.2 ≤ inner ℝ p.1 x)) →
    (∀ {n : ℕ} (Y : Set R3) (ψ : R3 → (Fin n → ℝ)) (E : R3 →ᵃ[ℝ] R3),
      IsZHChartPAOn Y ψ →
      Set.MapsTo E (closedCube3 1) Y →
      IsZHChartPAOn (closedCube3 1) (ψ ∘ E)) ∧
    (∀ {n : ℕ} (ψ₁ ψ₂ : R3 → (Fin n → ℝ)) (f : R3 → R3),
      IsZHChartPAOn (closedCube3 1) ψ₁ →
      IsZHChartPAOn (closedCube3 1) ψ₂ →
      Set.InjOn ψ₂ (closedCube3 1) →
      Set.MapsTo f (closedCube3 1) (closedCube3 1) →
      (∀ u ∈ closedCube3 1, ψ₂ (f u) = ψ₁ u) →
      IsPiecewiseAffineMapOn (closedCube3 1) f) ∧
    (∀ {n : ℕ} (F_slab : R3 → (Fin n → ℝ)),
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      let B_per := closedBox3 (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2))
        (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2))
      (∀ (x : R3) (k m₁ m₂ : ℤ),
        F_slab (x - BraidClosure.mkR3 (k : ℝ) (m₁ : ℝ) (m₂ : ℝ)) = F_slab x) →
      IsZHChartPAOn B_slab_neg F_slab →
      IsZHChartPAOn B_slab_pos F_slab →
      IsZHChartPAOn B_per F_slab) :=
by
  classical
  intro hCubePart

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b :=
    fun a b c => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c :=
    fun a b c => by simp [BraidClosure.mkR3]

  have hPullbackPlaneIff : ∀ (M : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (u : R3),
      inner ℝ (pullbackPlane3 M q).1 u ≤ (pullbackPlane3 M q).2 ↔
      inner ℝ q.1 (M u) ≤ q.2 := by
    intro M q u
    have hlin : M.linear u = M u - M 0 := by
      simpa using M.linear_apply_vsub u (0 : R3)
    have hadj : inner ℝ (pullbackPlane3 M q).1 u = inner ℝ q.1 (M u) - inner ℝ q.1 (M 0) := by
      unfold pullbackPlane3
      rw [LinearMap.adjoint_inner_left, hlin, inner_sub_right]
    have hsnd : (pullbackPlane3 M q).2 = q.2 - inner ℝ q.1 (M 0) := rfl
    rw [hadj, hsnd]
    constructor <;> intro h <;> linarith

  have hSignDefInterior : ∀ {S : Set R3} {u₀ : R3} {p : R3 × ℝ},
      u₀ ∈ interior S →
      inner ℝ p.1 u₀ ≤ p.2 →
      ((∀ u ∈ S, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ S, p.2 ≤ inner ℝ p.1 u)) →
      ∀ u ∈ S, inner ℝ p.1 u ≤ p.2 := by
    intro S u₀ p hu₀ hu₀_le hOr
    rcases hOr with hLe | hGe
    · exact hLe
    · have hu₀_S : u₀ ∈ S := interior_subset hu₀
      have hu₀_eq : inner ℝ p.1 u₀ = p.2 := le_antisymm hu₀_le (hGe u₀ hu₀_S)
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀
      have hp1_zero : p.1 = 0 := by
        by_contra hp1_ne
        have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1_ne
        let c : ℝ := δ / (2 * ‖p.1‖)
        have hc_pos : 0 < c := div_pos hδ_pos (by linarith)
        let u' : R3 := u₀ - c • p.1
        have hu'_ball : u' ∈ Metric.ball u₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : u' - u₀ = -(c • p.1) := by dsimp [u']; abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
          have hc_mul : c * ‖p.1‖ = δ / 2 := by
            dsimp [c]
            field_simp [hnorm_pos.ne']
          linarith
        have hu'_S : u' ∈ S := interior_subset (hBall hu'_ball)
        have hge_u' : p.2 ≤ inner ℝ p.1 u' := hGe u' hu'_S
        have hinner_u' : inner ℝ p.1 u' = p.2 - c * ‖p.1‖ ^ 2 := by
          dsimp [u']
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀_eq]
        rw [hinner_u'] at hge_u'
        have hpos_sq : 0 < c * ‖p.1‖ ^ 2 := mul_pos hc_pos (pow_pos hnorm_pos 2)
        linarith
      intro u _
      rw [hp1_zero, inner_zero_left]
      rw [hp1_zero, inner_zero_left] at hu₀_le
      exact hu₀_le

  refine ⟨?_, ?_, ?_⟩

  
  · intro n Y ψ E hPA hMaps
    rcases hPA with ⟨hCont_ψ, cells_Y, hPart_Y, hAff_Y⟩
    have hCont_comp : ContinuousOn (ψ ∘ E) (closedCube3 1) :=
      hCont_ψ.comp (AffineMap.continuous_of_finiteDimensional E).continuousOn hMaps
    let planes_E : List (R3 × ℝ) := cells_Y.flatten.map (pullbackPlane3 E)
    obtain ⟨cells_1, hPart_1, hSign_1⟩ := hCubePart 1 zero_lt_one planes_E
    refine ⟨hCont_comp, cells_1, hPart_1, ?_⟩
    intro C hC
    obtain ⟨u₀, hu₀_int⟩ := hPart_1.1 C hC
    have hu₀_C : u₀ ∈ polyCellSet C := interior_subset hu₀_int
    have hu₀_cube : u₀ ∈ closedCube3 1 := by
      rw [hPart_1.2.2]
      exact ⟨C, hC, hu₀_C⟩
    have hEu₀_Y : E u₀ ∈ Y := hMaps hu₀_cube
    rw [hPart_Y.2.2] at hEu₀_Y
    rcases hEu₀_Y with ⟨H₀, hH₀, hEu₀_H₀⟩
    obtain ⟨A₀, hA₀_eq⟩ := hAff_Y H₀ hH₀
    refine ⟨A₀.comp E, ?_⟩
    intro u hu_C
    have hEu_H₀ : E u ∈ polyCellSet H₀ := by
      intro q hq
      have hq_flat : q ∈ cells_Y.flatten := List.mem_flatten.mpr ⟨H₀, hH₀, hq⟩
      have hp_mem : pullbackPlane3 E q ∈ planes_E := List.mem_map_of_mem hq_flat
      have hu₀_pb : inner ℝ (pullbackPlane3 E q).1 u₀ ≤ (pullbackPlane3 E q).2 :=
        (hPullbackPlaneIff E q u₀).mpr (hEu₀_H₀ q hq)
      have hu_pb : inner ℝ (pullbackPlane3 E q).1 u ≤ (pullbackPlane3 E q).2 :=
        hSignDefInterior hu₀_int hu₀_pb (hSign_1 C hC (pullbackPlane3 E q) hp_mem) u hu_C
      exact (hPullbackPlaneIff E q u).mp hu_pb
    exact hA₀_eq hEu_H₀

  
  · intro n ψ₁ ψ₂ f hPA₁ hPA₂ hInj₂ hMaps_f hEq_ψ
    rcases hPA₁ with ⟨hCont₁, cells₁, hPart₁, hAff₁⟩
    rcases hPA₂ with ⟨hCont₂, cells₂, hPart₂, hAff₂⟩

    have hClosedX : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter (fun i => isClosed_le (hCont_coord i).abs continuous_const)

    have hCompX : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedX ?_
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

    have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
      intro H
      induction H with
      | nil =>
          have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
          rw [hEq]; exact isClosed_univ
      | cons p ps ih =>
          have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
            ext x; simp [polyCellSet]
          rw [hEq]
          exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

    have hPreClosed : ∀ F_cl : Set R3, IsClosed F_cl → IsClosed (closedCube3 1 ∩ f ⁻¹' F_cl) := by
      intro F_cl hF_cl
      have hSetEq : closedCube3 1 ∩ f ⁻¹' F_cl =
          closedCube3 1 ∩ ψ₁ ⁻¹' (ψ₂ '' (closedCube3 1 ∩ F_cl)) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨huX, hfuF⟩
          exact ⟨huX, f u, ⟨hMaps_f huX, hfuF⟩, hEq_ψ u huX⟩
        · rintro ⟨huX, x, ⟨hxX, hxF⟩, hx_eq⟩
          refine ⟨huX, ?_⟩
          have hfu_eq_x : f u = x := by
            apply hInj₂ (hMaps_f huX) hxX
            rw [hEq_ψ u huX, hx_eq]
          rwa [hfu_eq_x]
      rw [hSetEq]
      have hComp_inter : IsCompact (closedCube3 1 ∩ F_cl) := hCompX.inter_right hF_cl
      have hComp_img : IsCompact (ψ₂ '' (closedCube3 1 ∩ F_cl)) :=
        hComp_inter.image_of_continuousOn (hCont₂.mono Set.inter_subset_left)
      exact hCont₁.preimage_isClosed_of_isClosed hClosedX hComp_img.isClosed

    have hCont_f : ContinuousOn f (closedCube3 1) := by
      rw [continuousOn_iff_isClosed]
      intro t ht
      refine ⟨closedCube3 1 ∩ f ⁻¹' t, hPreClosed t ht, ?_⟩
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto

    let A₁ : Fin cells₁.length → (R3 →ᵃ[ℝ] (Fin n → ℝ)) :=
      fun i => Classical.choose (hAff₁ (cells₁[i.val]'i.isLt) (List.getElem_mem i.isLt))
    have hA₁_eq : ∀ i : Fin cells₁.length,
        Set.EqOn ψ₁ (A₁ i) (polyCellSet (cells₁[i.val]'i.isLt)) :=
      fun i => Classical.choose_spec (hAff₁ (cells₁[i.val]'i.isLt) (List.getElem_mem i.isLt))

    let B₂ : Fin cells₂.length → (R3 →ᵃ[ℝ] (Fin n → ℝ)) :=
      fun j => Classical.choose (hAff₂ (cells₂[j.val]'j.isLt) (List.getElem_mem j.isLt))
    have hB₂_eq : ∀ j : Fin cells₂.length,
        Set.EqOn ψ₂ (B₂ j) (polyCellSet (cells₂[j.val]'j.isLt)) :=
      fun j => Classical.choose_spec (hAff₂ (cells₂[j.val]'j.isLt) (List.getElem_mem j.isLt))

    have hCell₂_sub_X : ∀ j : Fin cells₂.length,
        polyCellSet (cells₂[j.val]'j.isLt) ⊆ closedCube3 1 := by
      intro j x hx
      rw [hPart₂.2.2]
      exact ⟨cells₂[j.val]'j.isLt, List.getElem_mem j.isLt, hx⟩

    have hKer_B₂ : ∀ j : Fin cells₂.length, (B₂ j).linear.ker = ⊥ := by
      intro j
      rw [Submodule.eq_bot_iff]
      intro v hv
      change (B₂ j).linear v = 0 at hv
      by_contra hv_ne
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      obtain ⟨v₀, hv₀_int⟩ := hPart₂.1 (cells₂[j.val]'j.isLt) (List.getElem_mem j.isLt)
      obtain ⟨δ_j, hδ_j, hBall_j⟩ := Metric.isOpen_iff.mp isOpen_interior v₀ hv₀_int
      let c : ℝ := δ_j / (2 * ‖v‖)
      have hc_pos : 0 < c := div_pos hδ_j (by linarith)
      let v₁ : R3 := v₀ + c • v
      have hv₁_ball : v₁ ∈ Metric.ball v₀ δ_j := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : v₁ - v₀ = c • v := by dsimp [v₁]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hc_mul : c * ‖v‖ = δ_j / 2 := by
          dsimp [c]; field_simp [hnorm_pos.ne']
        linarith
      have hv₀_cell : v₀ ∈ polyCellSet (cells₂[j.val]'j.isLt) := interior_subset hv₀_int
      have hv₁_cell : v₁ ∈ polyCellSet (cells₂[j.val]'j.isLt) := interior_subset (hBall_j hv₁_ball)
      have hB_diff : B₂ j v₁ - B₂ j v₀ = 0 := by
        have hlin : (B₂ j).linear (v₁ - v₀) = B₂ j v₁ - B₂ j v₀ := by
          simpa using (B₂ j).linear_apply_vsub v₁ v₀
        rw [← hlin]
        have hsub : v₁ - v₀ = c • v := by dsimp [v₁]; abel
        rw [hsub, map_smul, hv, smul_zero]
      have hB_eq : B₂ j v₁ = B₂ j v₀ := sub_eq_zero.mp hB_diff
      have hψ₂_eq : ψ₂ v₁ = ψ₂ v₀ := by
        rw [hB₂_eq j hv₁_cell, hB₂_eq j hv₀_cell, hB_eq]
      have hv_eq : v₁ = v₀ := hInj₂ (hCell₂_sub_X j hv₁_cell) (hCell₂_sub_X j hv₀_cell) hψ₂_eq
      have hcv_zero : c • v = 0 := by
        calc c • v = v₁ - v₀ := by dsimp [v₁]; abel
          _ = 0 := sub_eq_zero.mpr hv_eq
      rcases smul_eq_zero.mp hcv_zero with hc0 | hv0
      · exact hc_pos.ne' hc0
      · exact hv_ne hv0

    let M₂ : Fin cells₂.length → ((Fin n → ℝ) →ₗ[ℝ] R3) :=
      fun j => Classical.choose (LinearMap.exists_leftInverse_of_injective (B₂ j).linear (hKer_B₂ j))
    have hM₂_spec : ∀ j : Fin cells₂.length, (M₂ j).comp (B₂ j).linear = LinearMap.id :=
      fun j => Classical.choose_spec (LinearMap.exists_leftInverse_of_injective (B₂ j).linear (hKer_B₂ j))

    let L₂ : Fin cells₂.length → ((Fin n → ℝ) →ᵃ[ℝ] R3) :=
      fun j => (M₂ j).toAffineMap + AffineMap.const ℝ (Fin n → ℝ) (- M₂ j (B₂ j 0))
    have hL₂_left : ∀ (j : Fin cells₂.length) (x : R3), L₂ j (B₂ j x) = x := by
      intro j x
      have hEval : L₂ j (B₂ j x) = M₂ j (B₂ j x) + (- M₂ j (B₂ j 0)) := rfl
      rw [hEval, ← sub_eq_add_neg, ← map_sub]
      have hlin : B₂ j x - B₂ j 0 = (B₂ j).linear x := by
        simpa using ((B₂ j).linear_apply_vsub x (0 : R3)).symm
      rw [hlin]
      exact LinearMap.congr_fun (hM₂_spec j) x

    have hClosedCoverBall : ∀ {α : Type} (L : List α) (S : α → Set R3),
        (∀ a ∈ L, IsClosed (S a)) →
        ∀ (U : Set R3), IsOpen U → U.Nonempty → (∀ u ∈ U, ∃ a ∈ L, u ∈ S a) →
        ∃ a₀ ∈ L, ∃ u₁ : R3, ∃ δ₁ : ℝ, 0 < δ₁ ∧ Metric.ball u₁ δ₁ ⊆ U ∩ S a₀ := by
      intro α L S
      induction L with
      | nil =>
          intro _ U _ hNeU hSubU
          rcases hNeU with ⟨u, hu⟩
          rcases hSubU u hu with ⟨a, ha, _⟩
          cases ha
      | cons a rest ih =>
          intro hClosedS U hOpenU hNeU hSubU
          by_cases hAll : ∀ u ∈ U, u ∈ S a
          · rcases hNeU with ⟨u₁, hu₁⟩
            obtain ⟨δ₁, hδ₁, hBall⟩ := Metric.isOpen_iff.mp hOpenU u₁ hu₁
            exact ⟨a, List.mem_cons_self, u₁, δ₁, hδ₁,
              fun u hu => ⟨hBall hu, hAll u (hBall hu)⟩⟩
          · push Not at hAll
            rcases hAll with ⟨z, hzU, hznS⟩
            let U' : Set R3 := U \ S a
            have hOpenU' : IsOpen U' := hOpenU.sdiff (hClosedS a List.mem_cons_self)
            have hNeU' : U'.Nonempty := ⟨z, hzU, hznS⟩
            have hSubU' : ∀ u ∈ U', ∃ b ∈ rest, u ∈ S b := by
              intro u hu
              rcases hSubU u hu.1 with ⟨b, hb, hub⟩
              rcases List.mem_cons.mp hb with rfl | hb_rest
              · exact False.elim (hu.2 hub)
              · exact ⟨b, hb_rest, hub⟩
            obtain ⟨a₀, ha₀, u₁, δ₁, hδ₁, hBall'⟩ :=
              ih (fun b hb => hClosedS b (List.mem_cons_of_mem a hb)) U' hOpenU' hNeU' hSubU'
            exact ⟨a₀, List.mem_cons_of_mem a ha₀, u₁, δ₁, hδ₁,
              fun u hu => ⟨(hBall' hu).1.1, (hBall' hu).2⟩⟩

    let planes_all : List (R3 × ℝ) :=
      cells₁.flatten ++
      (List.finRange cells₁.length).flatMap (fun i =>
        (List.finRange cells₂.length).flatMap (fun j =>
          (cells₂[j.val]'j.isLt).map (pullbackPlane3 ((L₂ j).comp (A₁ i)))))

    obtain ⟨cells_ref, hPart_ref, hSign_ref⟩ := hCubePart 1 zero_lt_one planes_all
    refine ⟨hCont_f, cells_ref, hPart_ref, ?_⟩
    intro C hC
    have hC_sub_X : polyCellSet C ⊆ closedCube3 1 := by
      intro u hu
      rw [hPart_ref.2.2]
      exact ⟨C, hC, hu⟩
    obtain ⟨u₀, hu₀_int⟩ := hPart_ref.1 C hC
    obtain ⟨δ₀, hδ₀, hBall₀⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀_int
    have hu₀_X : u₀ ∈ closedCube3 1 := hC_sub_X (interior_subset hu₀_int)

    
    have hu₀_ex₁ : ∃ H₁ ∈ cells₁, u₀ ∈ polyCellSet H₁ := by
      rw [hPart₁.2.2] at hu₀_X
      exact hu₀_X
    rcases hu₀_ex₁ with ⟨H₁, hH₁, hu₀_H₁⟩
    rcases List.mem_iff_getElem.mp hH₁ with ⟨k₁, hk₁, rfl⟩
    let i₀ : Fin cells₁.length := ⟨k₁, hk₁⟩
    have hC_sub_i₀ : polyCellSet C ⊆ polyCellSet (cells₁[i₀.val]'i₀.isLt) := by
      intro u hu p hp
      have hp_flat : p ∈ cells₁.flatten :=
        List.mem_flatten.mpr ⟨cells₁[i₀.val]'i₀.isLt, List.getElem_mem i₀.isLt, hp⟩
      have hp_all : p ∈ planes_all := List.mem_append_left _ hp_flat
      exact hSignDefInterior hu₀_int (hu₀_H₁ p hp) (hSign_ref C hC p hp_all) u hu

    
    let S_j : Fin cells₂.length → Set R3 :=
      fun j => closedCube3 1 ∩ f ⁻¹' polyCellSet (cells₂[j.val]'j.isLt)
    have hClosed_Sj : ∀ j ∈ List.finRange cells₂.length, IsClosed (S_j j) :=
      fun j _ => hPreClosed _ (hClosedCell _)
    have hCover_B₀ : ∀ u ∈ Metric.ball u₀ δ₀, ∃ j ∈ List.finRange cells₂.length, u ∈ S_j j := by
      intro u hu_b₀
      have hu_X : u ∈ closedCube3 1 := hC_sub_X (interior_subset (hBall₀ hu_b₀))
      have hfu_X : f u ∈ closedCube3 1 := hMaps_f hu_X
      rw [hPart₂.2.2] at hfu_X
      rcases hfu_X with ⟨H₂, hH₂, hfu_H₂⟩
      rcases List.mem_iff_getElem.mp hH₂ with ⟨k₂, hk₂, rfl⟩
      let j : Fin cells₂.length := ⟨k₂, hk₂⟩
      exact ⟨j, List.mem_finRange j, hu_X, hfu_H₂⟩

    obtain ⟨j₀, _, u₁, δ₁, hδ₁, hBall₁⟩ :=
      hClosedCoverBall (List.finRange cells₂.length) S_j hClosed_Sj
        (Metric.ball u₀ δ₀) Metric.isOpen_ball ⟨u₀, Metric.mem_ball_self hδ₀⟩ hCover_B₀

    let M₀ : R3 →ᵃ[ℝ] R3 := (L₂ j₀).comp (A₁ i₀)
    refine ⟨M₀, ?_⟩

    have hu₁_ball₁ : u₁ ∈ Metric.ball u₁ δ₁ := Metric.mem_ball_self hδ₁
    have hu₁_intC : u₁ ∈ interior (polyCellSet C) := hBall₀ (hBall₁ hu₁_ball₁).1

    have hBall₁_eq : ∀ u ∈ Metric.ball u₁ δ₁,
        f u = M₀ u ∧ B₂ j₀ (M₀ u) = A₁ i₀ u := by
      intro u hu_b₁
      have hu_intC : u ∈ interior (polyCellSet C) := hBall₀ (hBall₁ hu_b₁).1
      have hu_C : u ∈ polyCellSet C := interior_subset hu_intC
      have hu_X : u ∈ closedCube3 1 := hC_sub_X hu_C
      have hfu_cell : f u ∈ polyCellSet (cells₂[j₀.val]'j₀.isLt) := (hBall₁ hu_b₁).2.2
      have hBfu_eq : B₂ j₀ (f u) = A₁ i₀ u := by
        calc B₂ j₀ (f u) = ψ₂ (f u) := (hB₂_eq j₀ hfu_cell).symm
          _ = ψ₁ u := hEq_ψ u hu_X
          _ = A₁ i₀ u := hA₁_eq i₀ (hC_sub_i₀ hu_C)
      have hfu_M₀ : f u = M₀ u := by
        calc f u = L₂ j₀ (B₂ j₀ (f u)) := (hL₂_left j₀ (f u)).symm
          _ = L₂ j₀ (A₁ i₀ u) := by rw [hBfu_eq]
          _ = M₀ u := rfl
      refine ⟨hfu_M₀, ?_⟩
      rwa [← hfu_M₀]

    
    let G₁ : R3 →ᵃ[ℝ] (Fin n → ℝ) := (B₂ j₀).comp M₀
    let G₂ : R3 →ᵃ[ℝ] (Fin n → ℝ) := A₁ i₀
    have hG_u₁ : G₁ u₁ = G₂ u₁ := (hBall₁_eq u₁ hu₁_ball₁).2
    have hG_lin : ∀ v : R3, G₁.linear v = G₂.linear v := by
      intro v
      by_cases hv : v = 0
      · rw [hv, map_zero, map_zero]
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let c : ℝ := δ₁ / (2 * ‖v‖)
        have hc_pos : 0 < c := div_pos hδ₁ (by linarith)
        let u' : R3 := u₁ + c • v
        have hu'_b₁ : u' ∈ Metric.ball u₁ δ₁ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : u' - u₁ = c • v := by dsimp [u']; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg hc_pos.le]
          have hc_mul : c * ‖v‖ = δ₁ / 2 := by
            dsimp [c]; field_simp [hnorm_pos.ne']
          linarith
        have hG_u' : G₁ u' = G₂ u' := (hBall₁_eq u' hu'_b₁).2
        have hsmul_eq : c • G₁.linear v = c • G₂.linear v := by
          have hsub : u' - u₁ = c • v := by dsimp [u']; abel
          have h1 : G₁.linear (u' - u₁) = G₁ u' - G₁ u₁ := by
            simpa using G₁.linear_apply_vsub u' u₁
          have h2 : G₂.linear (u' - u₁) = G₂ u' - G₂ u₁ := by
            simpa using G₂.linear_apply_vsub u' u₁
          rw [hsub, map_smul] at h1 h2
          rw [h1, hG_u', hG_u₁, ← h2]
        calc G₁.linear v = c⁻¹ • (c • G₁.linear v) := (inv_smul_smul₀ hc_pos.ne' _).symm
          _ = c⁻¹ • (c • G₂.linear v) := by rw [hsmul_eq]
          _ = G₂.linear v := inv_smul_smul₀ hc_pos.ne' _

    have hG_all : ∀ u : R3, B₂ j₀ (M₀ u) = A₁ i₀ u := by
      intro u
      change G₁ u = G₂ u
      have h1 : G₁.linear (u - u₁) = G₁ u - G₁ u₁ := by
        simpa using G₁.linear_apply_vsub u u₁
      have h2 : G₂.linear (u - u₁) = G₂ u - G₂ u₁ := by
        simpa using G₂.linear_apply_vsub u u₁
      have hdiff : G₁ u - G₁ u₁ = G₂ u - G₂ u₁ := by
        rw [← h1, hG_lin (u - u₁), h2]
      calc G₁ u = (G₁ u - G₁ u₁) + G₁ u₁ := (sub_add_cancel _ _).symm
        _ = (G₂ u - G₂ u₁) + G₂ u₁ := by rw [hdiff, hG_u₁]
        _ = G₂ u := sub_add_cancel _ _

    
    have hM₀_u₁_cell : M₀ u₁ ∈ polyCellSet (cells₂[j₀.val]'j₀.isLt) := by
      rw [← (hBall₁_eq u₁ hu₁_ball₁).1]
      exact (hBall₁ hu₁_ball₁).2.2

    have hM₀_in_cell₂ : ∀ u ∈ polyCellSet C, M₀ u ∈ polyCellSet (cells₂[j₀.val]'j₀.isLt) := by
      intro u hu_C q hq
      have hp_all : pullbackPlane3 M₀ q ∈ planes_all := by
        refine List.mem_append_right _ ?_
        refine List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, ?_⟩
        refine List.mem_flatMap.mpr ⟨j₀, List.mem_finRange j₀, ?_⟩
        exact List.mem_map_of_mem hq
      have hu₁_pb : inner ℝ (pullbackPlane3 M₀ q).1 u₁ ≤ (pullbackPlane3 M₀ q).2 :=
        (hPullbackPlaneIff M₀ q u₁).mpr (hM₀_u₁_cell q hq)
      have hu_pb : inner ℝ (pullbackPlane3 M₀ q).1 u ≤ (pullbackPlane3 M₀ q).2 :=
        hSignDefInterior hu₁_intC hu₁_pb (hSign_ref C hC (pullbackPlane3 M₀ q) hp_all) u hu_C
      exact (hPullbackPlaneIff M₀ q u).mp hu_pb

    
    intro u hu_C
    have hu_X : u ∈ closedCube3 1 := hC_sub_X hu_C
    have hfu_X : f u ∈ closedCube3 1 := hMaps_f hu_X
    have hM₀u_cell : M₀ u ∈ polyCellSet (cells₂[j₀.val]'j₀.isLt) := hM₀_in_cell₂ u hu_C
    have hM₀u_X : M₀ u ∈ closedCube3 1 := hCell₂_sub_X j₀ hM₀u_cell
    apply hInj₂ hfu_X hM₀u_X
    rw [hEq_ψ u hu_X, hA₁_eq i₀ (hC_sub_i₀ hu_C), ← hG_all u, hB₂_eq j₀ hM₀u_cell]

  
  · intro n F_slab B_slab_neg B_slab_pos B_per hPer hPA_neg hPA_pos

    have hShiftPA : ∀ (a b v : R3),
        (∀ x : R3, F_slab (x - v) = F_slab x) →
        IsZHChartPAOn (closedBox3 a b) F_slab →
        IsZHChartPAOn (closedBox3 (a + v) (b + v)) F_slab := by
      intro a b v hFv hPA
      rcases hPA with ⟨hCont, cells, hPart, hAff⟩
      have hBoxSub : ∀ x : R3, x ∈ closedBox3 (a + v) (b + v) ↔ x - v ∈ closedBox3 a b := by
        intro x
        simp only [closedBox3, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.sub_apply]
        constructor <;> intro hx i
        · have hi := hx i; exact ⟨by linarith, by linarith⟩
        · have hi := hx i; exact ⟨by linarith, by linarith⟩
      have hCont_shift : ContinuousOn F_slab (closedBox3 (a + v) (b + v)) := by
        have hEqF : F_slab = (fun x : R3 => F_slab (x - v)) := funext (fun x => (hFv x).symm)
        rw [hEqF]
        exact hCont.comp (continuous_id.sub continuous_const).continuousOn
          (fun x hx => (hBoxSub x).mp hx)
      let shiftCell : PolyCell3 → PolyCell3 :=
        fun H => H.map (fun p => (p.1, p.2 + inner ℝ p.1 v))
      have hCellPre : ∀ H : PolyCell3,
          polyCellSet (shiftCell H) = ⇑(Homeomorph.subRight v) ⁻¹' polyCellSet H := by
        intro H
        ext x
        simp only [polyCellSet, shiftCell, Set.mem_ofPred_eq, Set.mem_preimage, List.forall_mem_map]
        have hsub_app : (Homeomorph.subRight v) x = x - v := rfl
        rw [hsub_app]
        constructor <;> intro hx p hp
        · have h1 := hx p hp
          rw [inner_sub_right]; linarith
        · have h1 := hx p hp
          rw [inner_sub_right] at h1; linarith
      have hIntPre : ∀ H : PolyCell3,
          interior (polyCellSet (shiftCell H)) =
            ⇑(Homeomorph.subRight v) ⁻¹' interior (polyCellSet H) := by
        intro H
        rw [hCellPre H, ← (Homeomorph.subRight v).preimage_interior]
      refine ⟨hCont_shift, cells.map shiftCell, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
        obtain ⟨y₀, hy₀⟩ := hPart.1 H hH
        refine ⟨y₀ + v, ?_⟩
        rw [hIntPre H, Set.mem_preimage]
        change (y₀ + v) - v ∈ interior (polyCellSet H)
        rwa [add_sub_cancel_right]
      · intro i j hij
        let i' : Fin cells.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin cells.length := ⟨j.val, by simpa using j.isLt⟩
        have hij' : i' ≠ j' := by
          intro h
          injection h with hval
          exact hij (Fin.ext hval)
        simp only [Fin.getElem_fin, List.getElem_map]
        rw [hIntPre, hIntPre]
        exact Disjoint.preimage _ (hPart.2.1 i' j' hij')
      · ext x
        simp only [Set.mem_ofPred_eq, List.mem_map]
        rw [hBoxSub x]
        have hMemPart : x - v ∈ closedBox3 a b ↔ ∃ H ∈ cells, x - v ∈ polyCellSet H := by
          nth_rw 1 [hPart.2.2]; rfl
        rw [hMemPart]
        constructor
        · rintro ⟨H, hH, hxH⟩
          refine ⟨shiftCell H, ⟨H, hH, rfl⟩, ?_⟩
          rw [hCellPre H]; exact hxH
        · rintro ⟨_, ⟨H, hH, rfl⟩, hxH⟩
          rw [hCellPre H] at hxH
          exact ⟨H, hH, hxH⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
        obtain ⟨A_H, hAH_eq⟩ := hAff H hH
        let T_sub : R3 →ᵃ[ℝ] R3 := AffineMap.id ℝ R3 + AffineMap.const ℝ R3 (-v)
        refine ⟨A_H.comp T_sub, ?_⟩
        intro x hx
        rw [hCellPre H] at hx
        change F_slab x = A_H (x + -v)
        rw [← sub_eq_add_neg, ← hFv x]
        exact hAH_eq hx

    have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
      intro a b
      have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
        ext x; simp [closedBox3]
      rw [hEq]
      exact isClosed_iInter (fun i =>
        (isClosed_le continuous_const (hCont_coord i)).inter
          (isClosed_le (hCont_coord i) continuous_const))

    have hIntBox : ∀ a b : R3, interior (closedBox3 a b) ⊆ openBox3 a b := by
      intro a b x hx i
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then ε / 4 else 0)
      have hv_norm_lt : ‖v‖ < ε := by
        have hnorm_sq : ‖v‖ ^ 2 = ∑ j : Fin 3, ‖v.ofLp j‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
        have hsum_eq : (∑ j : Fin 3, ‖v.ofLp j‖ ^ 2) = (ε / 4) ^ 2 := by
          rw [Fin.sum_univ_three]
          fin_cases i <;>
          · simp only [v, Fin.isValue, Real.norm_eq_abs, sq_abs]
            norm_num
        rw [hsum_eq] at hnorm_sq
        have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
        nlinarith
      have hxm_mem : x - v ∈ closedBox3 a b := by
        apply interior_subset (hBall _)
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (x - v) - x = -v := by abel
        rwa [hsub, norm_neg]
      have hxp_mem : x + v ∈ closedBox3 a b := by
        apply interior_subset (hBall _)
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (x + v) - x = v := by abel
        rwa [hsub]
      have hlo := (hxm_mem i).1
      have hhi := (hxp_mem i).2
      have hvi : v i = ε / 4 := by simp [v]
      have hxmi : (x - v) i = x i - ε / 4 := by simp [PiLp.sub_apply, hvi]
      have hxpi : (x + v) i = x i + ε / 4 := by simp [PiLp.add_apply, hvi]
      rw [hxmi] at hlo
      rw [hxpi] at hhi
      exact ⟨by linarith, by linarith⟩

    have hBoxListZHPA : ∀ (L : List (ℤ × ℤ × ℤ)) (lo hi : (ℤ × ℤ × ℤ) → R3),
        L.Nodup →
        (∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b))) →
        (∀ a ∈ L, IsZHChartPAOn (closedBox3 (lo a) (hi a)) F_slab) →
        let U_L : Set R3 := {x : R3 | ∃ a ∈ L, x ∈ closedBox3 (lo a) (hi a)}
        IsClosed U_L ∧
        ContinuousOn F_slab U_L ∧
        ∃ cells : List PolyCell3,
          IsPolyCellPartition U_L cells ∧
          (∀ H ∈ cells, ∃ a ∈ L, polyCellSet H ⊆ closedBox3 (lo a) (hi a)) ∧
          (∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn F_slab A (polyCellSet H)) := by
      intro L lo hi
      induction L with
      | nil =>
          intro _ _ _
          have hEmpty : ({x : R3 | ∃ a ∈ ([] : List (ℤ × ℤ × ℤ)), x ∈ closedBox3 (lo a) (hi a)} : Set R3) = ∅ := by
            ext x; simp
          refine ⟨by rw [hEmpty]; exact isClosed_empty,
            by rw [hEmpty]; exact continuousOn_empty F_slab,
            [], ⟨by simp, fun i => Fin.elim0 i, by ext x; simp⟩, by simp, by simp⟩
      | cons a as ih =>
          intro hNodup hDisjOpen hPA_each
          obtain ⟨ha_not_mem, has_nodup⟩ := List.nodup_cons.mp hNodup
          obtain ⟨hCl_as, hCont_as, cells_as, hPart_as, hBox_as, hAff_as⟩ :=
            ih has_nodup
              (fun b₁ hb₁ b₂ hb₂ hne =>
                hDisjOpen b₁ (List.mem_cons_of_mem a hb₁) b₂ (List.mem_cons_of_mem a hb₂) hne)
              (fun b hb => hPA_each b (List.mem_cons_of_mem a hb))
          obtain ⟨hCont_a, cells_a, hPart_a, hAff_a⟩ := hPA_each a List.mem_cons_self
          have hCell_a_sub : ∀ H ∈ cells_a, polyCellSet H ⊆ closedBox3 (lo a) (hi a) := by
            intro H hH x hx
            rw [hPart_a.2.2]
            exact ⟨H, hH, hx⟩
          let U_as : Set R3 := {x : R3 | ∃ b ∈ as, x ∈ closedBox3 (lo b) (hi b)}
          let U_tot : Set R3 := {x : R3 | ∃ b ∈ a :: as, x ∈ closedBox3 (lo b) (hi b)}
          have hU_eq : U_tot = closedBox3 (lo a) (hi a) ∪ U_as := by
            ext x
            simp [U_tot, U_as, List.mem_cons, exists_eq_or_imp]
          have hCl_tot : IsClosed U_tot := by
            rw [hU_eq]
            exact (hClosedBox (lo a) (hi a)).union hCl_as
          have hCont_tot : ContinuousOn F_slab U_tot := by
            rw [hU_eq]
            exact hCont_a.union_of_isClosed hCont_as (hClosedBox (lo a) (hi a)) hCl_as
          refine ⟨hCl_tot, hCont_tot, cells_a ++ cells_as, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
          · intro H hH
            rcases List.mem_append.mp hH with hHa | hHas
            · exact hPart_a.1 H hHa
            · exact hPart_as.1 H hHas
          · intro i j hij
            simp only [Fin.getElem_fin]
            by_cases hi_lt : i.val < cells_a.length
            · rw [List.getElem_append_left hi_lt]
              by_cases hj_lt : j.val < cells_a.length
              · rw [List.getElem_append_left hj_lt]
                have hij_a : (⟨i.val, hi_lt⟩ : Fin cells_a.length) ≠ ⟨j.val, hj_lt⟩ := by
                  intro h
                  injection h with hval
                  exact hij (Fin.ext hval)
                exact hPart_a.2.1 ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hij_a
              · have hj_ge : cells_a.length ≤ j.val := Nat.le_of_not_lt hj_lt
                rw [List.getElem_append_right hj_ge]
                have hj_sub : j.val - cells_a.length < cells_as.length := by
                  have hlt := j.isLt; simp only [List.length_append] at hlt; omega
                have hH₁_mem : cells_a[i.val]'hi_lt ∈ cells_a := List.getElem_mem hi_lt
                have hH₂_mem : cells_as[j.val - cells_a.length]'hj_sub ∈ cells_as :=
                  List.getElem_mem hj_sub
                obtain ⟨b, hb, hSub₂⟩ := hBox_as _ hH₂_mem
                have hab : a ≠ b := fun h => ha_not_mem (h ▸ hb)
                have hInt₁ : interior (polyCellSet (cells_a[i.val]'hi_lt)) ⊆ openBox3 (lo a) (hi a) :=
                  Set.Subset.trans (interior_mono (hCell_a_sub _ hH₁_mem)) (hIntBox (lo a) (hi a))
                have hInt₂ : interior (polyCellSet (cells_as[j.val - cells_a.length]'hj_sub)) ⊆
                    openBox3 (lo b) (hi b) :=
                  Set.Subset.trans (interior_mono hSub₂) (hIntBox (lo b) (hi b))
                exact Disjoint.mono hInt₁ hInt₂
                  (hDisjOpen a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab)
            · have hi_ge : cells_a.length ≤ i.val := Nat.le_of_not_lt hi_lt
              rw [List.getElem_append_right hi_ge]
              have hi_sub : i.val - cells_a.length < cells_as.length := by
                have hlt := i.isLt; simp only [List.length_append] at hlt; omega
              by_cases hj_lt : j.val < cells_a.length
              · rw [List.getElem_append_left hj_lt]
                have hH₁_mem : cells_as[i.val - cells_a.length]'hi_sub ∈ cells_as :=
                  List.getElem_mem hi_sub
                have hH₂_mem : cells_a[j.val]'hj_lt ∈ cells_a := List.getElem_mem hj_lt
                obtain ⟨b, hb, hSub₁⟩ := hBox_as _ hH₁_mem
                have hba : b ≠ a := fun h => ha_not_mem (h ▸ hb)
                have hInt₁ : interior (polyCellSet (cells_as[i.val - cells_a.length]'hi_sub)) ⊆
                    openBox3 (lo b) (hi b) :=
                  Set.Subset.trans (interior_mono hSub₁) (hIntBox (lo b) (hi b))
                have hInt₂ : interior (polyCellSet (cells_a[j.val]'hj_lt)) ⊆ openBox3 (lo a) (hi a) :=
                  Set.Subset.trans (interior_mono (hCell_a_sub _ hH₂_mem)) (hIntBox (lo a) (hi a))
                exact Disjoint.mono hInt₁ hInt₂
                  (hDisjOpen b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba)
              · have hj_ge : cells_a.length ≤ j.val := Nat.le_of_not_lt hj_lt
                rw [List.getElem_append_right hj_ge]
                have hj_sub : j.val - cells_a.length < cells_as.length := by
                  have hlt := j.isLt; simp only [List.length_append] at hlt; omega
                have hij_sub : (⟨i.val - cells_a.length, hi_sub⟩ : Fin cells_as.length) ≠
                    ⟨j.val - cells_a.length, hj_sub⟩ := by
                  intro h
                  have hval : i.val - cells_a.length = j.val - cells_a.length :=
                    congrArg Fin.val h
                  exact hij (Fin.ext (by omega))
                exact hPart_as.2.1 ⟨i.val - cells_a.length, hi_sub⟩
                  ⟨j.val - cells_a.length, hj_sub⟩ hij_sub
          · change U_tot = {x : R3 | ∃ H ∈ cells_a ++ cells_as, x ∈ polyCellSet H}
            rw [hU_eq]
            ext x
            simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
            have h1 : x ∈ closedBox3 (lo a) (hi a) ↔ ∃ H ∈ cells_a, x ∈ polyCellSet H := by
              nth_rw 1 [hPart_a.2.2]; rfl
            have h2 : x ∈ U_as ↔ ∃ H ∈ cells_as, x ∈ polyCellSet H := by
              dsimp only [U_as]; nth_rw 1 [hPart_as.2.2]; rfl
            rw [h1, h2]
            constructor
            · rintro (⟨H, hHa, hx⟩ | ⟨H, hHas, hx⟩)
              · exact ⟨H, Or.inl hHa, hx⟩
              · exact ⟨H, Or.inr hHas, hx⟩
            · rintro ⟨H, hHa | hHas, hx⟩
              · exact Or.inl ⟨H, hHa, hx⟩
              · exact Or.inr ⟨H, hHas, hx⟩
          · intro H hH
            rcases List.mem_append.mp hH with hHa | hHas
            · exact ⟨a, List.mem_cons_self, hCell_a_sub H hHa⟩
            · obtain ⟨b, hb, hSub⟩ := hBox_as H hHas
              exact ⟨b, List.mem_cons_of_mem a hb, hSub⟩
          · intro H hH
            rcases List.mem_append.mp hH with hHa | hHas
            · exact hAff_a H hHa
            · exact hAff_as H hHas

    let L_idx : List (ℤ × ℤ × ℤ) :=
      ([0, 1] : List ℤ).flatMap (fun s =>
        ([-1, 0, 1] : List ℤ).flatMap (fun m₁ =>
          ([-1, 0, 1] : List ℤ).map (fun m₂ => (s, m₁, m₂))))
    have hNodup_idx : L_idx.Nodup := by decide

    let shiftVec : (ℤ × ℤ × ℤ) → R3 :=
      fun idx => BraidClosure.mkR3 (idx.1 : ℝ) (idx.2.1 : ℝ) (idx.2.2 : ℝ)
    let baseLo : ℤ → R3 :=
      fun s => if s = 0 then BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2)
        else BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2)
    let baseHi : ℤ → R3 :=
      fun s => if s = 0 then BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2)
        else BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2)
    let lo : (ℤ × ℤ × ℤ) → R3 := fun idx => baseLo idx.1 + shiftVec idx
    let hi : (ℤ × ℤ × ℤ) → R3 := fun idx => baseHi idx.1 + shiftVec idx

    have hBase0_zero : (baseLo 0) 0 = 1 / 8 ∧ (baseHi 0) 0 = 1 / 2 := by
      simp [baseLo, baseHi, hMkR3_0]
    have hBase0_one : (baseLo 1) 0 = -1 / 2 ∧ (baseHi 1) 0 = -1 / 8 := by
      simp [baseLo, baseHi, hMkR3_0]
    have hBase1 : ∀ s : ℤ, (baseLo s) 1 = -1 / 2 ∧ (baseHi s) 1 = 1 / 2 := by
      intro s; dsimp [baseLo, baseHi]; split_ifs <;> simp [hMkR3_1]
    have hBase2 : ∀ s : ℤ, (baseLo s) 2 = -1 / 2 ∧ (baseHi s) 2 = 1 / 2 := by
      intro s; dsimp [baseLo, baseHi]; split_ifs <;> simp [hMkR3_2]

    have hMem_idx : ∀ idx : ℤ × ℤ × ℤ, idx ∈ L_idx ↔
        (idx.1 = 0 ∨ idx.1 = 1) ∧
        (idx.2.1 = -1 ∨ idx.2.1 = 0 ∨ idx.2.1 = 1) ∧
        (idx.2.2 = -1 ∨ idx.2.2 = 0 ∨ idx.2.2 = 1) := by
      rintro ⟨s, m₁, m₂⟩
      simp only [L_idx, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨s', hs', m₁', hm₁', m₂', hm₂', rfl, rfl, rfl⟩
        exact ⟨by simpa using hs', by simpa using hm₁', by simpa using hm₂'⟩
      · rintro ⟨hs, hm₁, hm₂⟩
        exact ⟨s, by simpa using hs, m₁, by simpa using hm₁, m₂, by simpa using hm₂, rfl, rfl, rfl⟩

    have hPA_idx : ∀ idx ∈ L_idx, IsZHChartPAOn (closedBox3 (lo idx) (hi idx)) F_slab := by
      rintro ⟨s, m₁, m₂⟩ _
      dsimp only [lo, hi]
      refine hShiftPA (baseLo s) (baseHi s) (shiftVec (s, m₁, m₂))
        (fun x => hPer x s m₁ m₂) ?_
      by_cases hs : s = 0
      · subst hs
        simpa [baseLo, baseHi, B_slab_pos] using hPA_pos
      · have hLo : baseLo s = BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2) := by
          simp [baseLo, hs]
        have hHi : baseHi s = BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2) := by
          simp [baseHi, hs]
        rw [hLo, hHi]
        exact hPA_neg

    have hDisj_idx : ∀ a ∈ L_idx, ∀ b ∈ L_idx, a ≠ b →
        Disjoint (openBox3 (lo a) (hi a)) (openBox3 (lo b) (hi b)) := by
      rintro ⟨s, m₁, m₂⟩ ha ⟨s', m₁', m₂'⟩ hb hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      have hs := ((hMem_idx (s, m₁, m₂)).mp ha).1
      have hs' := ((hMem_idx (s', m₁', m₂')).mp hb).1
      have hx0a := hxa 0
      have hx0b := hxb 0
      have hss' : s = s' := by
        rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
        · rfl
        · simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_0,
            hBase0_zero.1, hBase0_zero.2, hBase0_one.1, hBase0_one.2] at hx0a hx0b
          norm_num at hx0a hx0b
          linarith
        · simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_0,
            hBase0_zero.1, hBase0_zero.2, hBase0_one.1, hBase0_one.2] at hx0a hx0b
          norm_num at hx0a hx0b
          linarith
        · rfl
      have hm1_eq : m₁ = m₁' := by
        have hx1a := hxa 1
        have hx1b := hxb 1
        simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_1,
          (hBase1 s).1, (hBase1 s).2, (hBase1 s').1, (hBase1 s').2] at hx1a hx1b
        have hgt : (-1 : ℤ) < m₁ - m₁' := by
          exact_mod_cast (show (-1 : ℝ) < ((m₁ - m₁' : ℤ) : ℝ) by push_cast; linarith)
        have hlt : m₁ - m₁' < (1 : ℤ) := by
          exact_mod_cast (show (((m₁ - m₁' : ℤ) : ℝ) < (1 : ℝ)) by push_cast; linarith)
        omega
      have hm2_eq : m₂ = m₂' := by
        have hx2a := hxa 2
        have hx2b := hxb 2
        simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_2,
          (hBase2 s).1, (hBase2 s).2, (hBase2 s').1, (hBase2 s').2] at hx2a hx2b
        have hgt : (-1 : ℤ) < m₂ - m₂' := by
          exact_mod_cast (show (-1 : ℝ) < ((m₂ - m₂' : ℤ) : ℝ) by push_cast; linarith)
        have hlt : m₂ - m₂' < (1 : ℤ) := by
          exact_mod_cast (show (((m₂ - m₂' : ℤ) : ℝ) < (1 : ℝ)) by push_cast; linarith)
        omega
      exact hab (by rw [hss', hm1_eq, hm2_eq])

    have hUnion_eq : {x : R3 | ∃ a ∈ L_idx, x ∈ closedBox3 (lo a) (hi a)} = B_per := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨s, m₁, m₂⟩, hmem, hx⟩
        obtain ⟨hs, hm₁, hm₂⟩ := (hMem_idx (s, m₁, m₂)).mp hmem
        intro i
        fin_cases i
        · have hx0 := hx 0
          change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 0 ≤ x 0 ∧
            x 0 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 0
          rw [hMkR3_0, hMkR3_0]
          rcases hs with rfl | rfl <;>
          · simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_0,
              hBase0_zero.1, hBase0_zero.2, hBase0_one.1, hBase0_one.2] at hx0
            norm_num at hx0
            exact ⟨by linarith, by linarith⟩
        · have hx1 := hx 1
          change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 1 ≤ x 1 ∧
            x 1 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 1
          rw [hMkR3_1, hMkR3_1]
          simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_1,
            (hBase1 s).1, (hBase1 s).2] at hx1
          rcases hm₁ with rfl | rfl | rfl <;> norm_num at hx1 <;> exact ⟨by linarith, by linarith⟩
        · have hx2 := hx 2
          change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 2 ≤ x 2 ∧
            x 2 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 2
          rw [hMkR3_2, hMkR3_2]
          simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_2,
            (hBase2 s).1, (hBase2 s).2] at hx2
          rcases hm₂ with rfl | rfl | rfl <;> norm_num at hx2 <;> exact ⟨by linarith, by linarith⟩
      · intro hx
        have hx0 := hx 0
        have hx1 := hx 1
        have hx2 := hx 2
        change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 0 ≤ x 0 ∧
          x 0 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 0 at hx0
        change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 1 ≤ x 1 ∧
          x 1 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 1 at hx1
        change (BraidClosure.mkR3 (1 / 8) (-3 / 2) (-3 / 2)) 2 ≤ x 2 ∧
          x 2 ≤ (BraidClosure.mkR3 (7 / 8) (3 / 2) (3 / 2)) 2 at hx2
        rw [hMkR3_0, hMkR3_0] at hx0
        rw [hMkR3_1, hMkR3_1] at hx1
        rw [hMkR3_2, hMkR3_2] at hx2
        let s : ℤ := if x 0 ≤ 1 / 2 then 0 else 1
        let sel : ℝ → ℤ := fun t => if t ≤ -1 / 2 then -1 else if t ≤ 1 / 2 then 0 else 1
        have hSel_mem : ∀ t : ℝ, sel t = -1 ∨ sel t = 0 ∨ sel t = 1 := by
          intro t; dsimp [sel]; split_ifs <;> simp
        have hSel_bounds : ∀ t : ℝ, -3 / 2 ≤ t ∧ t ≤ 3 / 2 →
            -1 / 2 + (sel t : ℝ) ≤ t ∧ t ≤ 1 / 2 + (sel t : ℝ) := by
          intro t ht
          dsimp [sel]
          split_ifs with h1 h2 <;> norm_num <;> exact ⟨by linarith, by linarith⟩
        refine ⟨(s, sel (x 1), sel (x 2)), ?_, ?_⟩
        · rw [hMem_idx]
          refine ⟨?_, hSel_mem (x 1), hSel_mem (x 2)⟩
          dsimp [s]; split_ifs <;> simp
        · intro i
          fin_cases i
          · change (lo (s, sel (x 1), sel (x 2))) 0 ≤ x 0 ∧
              x 0 ≤ (hi (s, sel (x 1), sel (x 2))) 0
            by_cases h0 : x 0 ≤ 1 / 2
            · have hs0 : s = 0 := by simp [s]; linarith
              rw [hs0]
              simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_0,
                hBase0_zero.1, hBase0_zero.2]
              norm_num
              exact ⟨hx0.1, h0⟩
            · have hs1 : s = 1 := by simp [s]; linarith
              rw [hs1]
              simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_0,
                hBase0_one.1, hBase0_one.2]
              norm_num
              exact ⟨by linarith, by linarith⟩
          · change (lo (s, sel (x 1), sel (x 2))) 1 ≤ x 1 ∧
              x 1 ≤ (hi (s, sel (x 1), sel (x 2))) 1
            simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_1,
              (hBase1 s).1, (hBase1 s).2]
            exact hSel_bounds (x 1) hx1
          · change (lo (s, sel (x 1), sel (x 2))) 2 ≤ x 2 ∧
              x 2 ≤ (hi (s, sel (x 1), sel (x 2))) 2
            simp only [lo, hi, shiftVec, PiLp.add_apply, hMkR3_2,
              (hBase2 s).1, (hBase2 s).2]
            exact hSel_bounds (x 2) hx2

    obtain ⟨_, hCont_tot, cells_tot, hPart_tot, _, hAff_tot⟩ :=
      hBoxListZHPA L_idx lo hi hNodup_idx hDisj_idx hPA_idx
    rw [hUnion_eq] at hCont_tot hPart_tot
    exact ⟨hCont_tot, cells_tot, hPart_tot, hAff_tot⟩

