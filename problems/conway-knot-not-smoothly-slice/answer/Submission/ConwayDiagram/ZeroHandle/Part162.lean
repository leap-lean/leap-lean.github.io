import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part160
import Submission.ConwayDiagram.ZeroHandle.Part161

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem mhe_excised_outer_complex_and_lid_faces : (∀ (M : ZHCombMan3) (γ₀ : ℝ → (Fin M.n → ℝ)),
      IsZHOrientablePLMan3 M →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) M.bdryCarrier →
      IsZHNullhomotopicLoopIn M.carrier γ₀ →
      ∃ (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
        (C₀ : Set (Fin M.n → ℝ))
        (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
        (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3),
        ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (C₀ ∩ M.bdryCarrier) ∧
        IsZHNullhomotopicLoopIn C₀ γ₀) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh ∧
      ZHRawStarRefinementSpec M C₀ δ_mesh (zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh)) →
    ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (r₂ r₃ r_mid α_gap d_buf : ℝ)
      (cells_E' : List PolyCell3),
      3 / 8 < r₂ →
      r₂ < r_mid →
      r_mid < α_gap →
      α_gap < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₂_ext →
      IsPreconnected M₂_ext.carrier →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₂_ext '' T_mer) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      IsClosed T_mer →
      IsClosed S_mid₂ →
      Disjoint T_mer S_mid₂ →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      ContinuousOn E_Δ (closedCube3 1) →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      IsMHEPreparedHandleData W₁₁ M₂_ext t₀ ι₂_ext E_Δ r₂ r₃ α_gap d_buf cells_E' →
      ∃ (K_keep : ZHCombMan3)
        (ι_keep : (Fin K_keep.n → ℝ) →ₗ[ℝ] (Fin M₂_ext.n → ℝ))
        (V_mid : Finset (Fin K_keep.n))
        (topTris : Fin 4 → List (Fin K_keep.n × Fin K_keep.n × Fin K_keep.n))
        (L_keep : Fin K_keep.n → ((Fin K_keep.n → ℝ) →ₗ[ℝ] R3))
        (f_neg_keep f_pos_keep : Finset (Fin K_keep.n))
        (U_neg₀ U_neg₁ U_neg₂ U_pos₀ U_pos₁ U_pos₂ : R3)
        (A_fn_keep A_fp_keep : R3 →ᵃ[ℝ] (Fin K_keep.n → ℝ)),
        IsMHEExcisedOuterData W₁₁ M₂_ext t₀ ι₂_ext T_mer E_Δ r_mid α_gap
          K_keep ι_keep V_mid topTris L_keep f_neg_keep f_pos_keep
          U_neg₀ U_neg₁ U_neg₂ U_pos₀ U_pos₁ U_pos₂ A_fn_keep A_fp_keep :=
by
  classical
  intro hClopen hArrPoset hBuildRef
    W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃ r_mid α_gap d_buf cells_E'
    hr₂_gt hr₂_lt_rmid hrmid_lt_α hα_lt_r₃ hr₃_lt
    hMan_W ht₀ hMan_M2ext hPre_M2ext hInj_ι2ext hM2_sub_W
    hDisj_M2ext_r2 _hDisj_Tmer_r3
    hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
    hEΔ_cont hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim hPrep

  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i; fin_cases i <;> assumption
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hr2_pos : 0 < r₂ := by linarith
  have hrmid_pos : 0 < r_mid := by linarith
  have hα_pos : 0 < α_gap := by linarith
  have hrmid_lt_1 : r_mid < 1 := by linarith
  have hα_lt_1 : α_gap < 1 := by linarith
  have hr2_lt_1 : r₂ < 1 := by linarith

  have hDisj_EΔ_α :
      Disjoint (ι₂_ext '' (E_Δ '' closedCube3 1)) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) :=
    hPrep.2.2.1
  have hCollar_in_M2 :
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet r₂) ⊆
        ι₂_ext '' M₂_ext.carrier :=
    hPrep.2.2.2.1
  have hd_buf_pos : 0 < d_buf := hPrep.2.2.2.2.2.1
  have hSep_58_12 := hPrep.2.2.2.2.2.2.2.1
  have hPrep_cells := hPrep.2.2.2.2.2.2.2.2.2.2

  
  have ht₀_card : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
  have hCard3_W : ∀ (a b c : Fin W₁₁.n), ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
    intro a b c
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have hne10 : t₀.2.1 ≠ t₀.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne12 : t₀.2.1 ≠ t₀.2.2.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne13 : t₀.2.1 ≠ t₀.2.2.2 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne20 : t₀.2.2.1 ≠ t₀.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega
  have hne30 : t₀.2.2.2 ≠ t₀.1 := by
    intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.1} := by
      intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3_W _ _ _); omega

  let v_t0 : Fin 4 → Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]

  have hEmb_eval_vt0 : ∀ (u : R3) (m : Fin 4),
      (zhStdTetEmbed W₁₁.n t₀ u) (v_t0 m) = mheTetFaceCoord m u := by
    intro u m
    fin_cases m
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb,
        Ne.symm hne10, Ne.symm hne20, Ne.symm hne30]
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb, hne10, hne12, hne13]
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb, hne20, Ne.symm hne12, hne23]
    · simp [v_t0, mheTetFaceCoord, zhStdTetEmbed, zhTetBaryComb,
        hne30, Ne.symm hne13, Ne.symm hne23]

  have hRead_emb : ∀ u : R3, mheTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    intro u
    ext i
    refine @hFin3 (fun j => (mheTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u)) j = u j) ?_ ?_ ?_ i
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb, hne10, hne12, hne13]
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
        hne20, Ne.symm hne12, hne23]
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
        hne30, Ne.symm hne13, Ne.symm hne23]

  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    intro u₁ u₂ hEq
    rw [← hRead_emb u₁, ← hRead_emb u₂, hEq]

  have hW_in_tet0 : ∀ z ∈ W₁₁.carrier, (∀ m : Fin 4, 0 < z (v_t0 m)) →
      z = zhStdTetEmbed W₁₁.n t₀ (mheTetReadout t₀ z) := by
    rintro z ⟨t_W, ht_W, hzt⟩ hpos
    have hSub : zhTetFinset t₀ ⊆ zhTetFinset t_W := by
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      have hx_pos : 0 < z x := by
        rcases hx with rfl | rfl | rfl | rfl
        · exact hpos 0
        · exact hpos 1
        · exact hpos 2
        · exact hpos 3
      by_contra hnot
      linarith [hzt.2.2 x hnot]
    have hEq_set : zhTetFinset t₀ = zhTetFinset t_W :=
      Finset.eq_of_subset_of_card_le hSub (by rw [ht₀_card, hMan_W.2.2.1 t_W ht_W])
    have hZero_out : ∀ x : Fin W₁₁.n, x ∉ zhTetFinset t₀ → z x = 0 :=
      fun x hx => hzt.2.2 x (hEq_set ▸ hx)
    have hSum4 : z t₀.1 + z t₀.2.1 + z t₀.2.2.1 + z t₀.2.2.2 = 1 := by
      have hSum_eq : ∑ x ∈ zhTetFinset t₀, z x = ∑ x : Fin W₁₁.n, z x :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hZero_out x hx)
      have h1not : t₀.1 ∉ ({t₀.2.1, t₀.2.2.1, t₀.2.2.2} : Finset _) := by
        simp [Ne.symm hne10, Ne.symm hne20, Ne.symm hne30]
      have h2not : t₀.2.1 ∉ ({t₀.2.2.1, t₀.2.2.2} : Finset _) := by
        simp [hne12, hne13]
      have h3not : t₀.2.2.1 ∉ ({t₀.2.2.2} : Finset _) := by
        simp [hne23]
      dsimp [zhTetFinset] at hSum_eq
      rw [Finset.sum_insert h1not, Finset.sum_insert h2not,
        Finset.sum_insert h3not, Finset.sum_singleton, hzt.2.1] at hSum_eq
      linarith
    ext x
    by_cases hx : x ∈ zhTetFinset t₀
    · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          Ne.symm hne10, Ne.symm hne20, Ne.symm hne30]
        linarith
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          hne10, hne12, hne13]
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          hne20, Ne.symm hne12, hne23]
      · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
          hne30, Ne.symm hne13, Ne.symm hne23]
    · have hnot : x ≠ t₀.1 ∧ x ≠ t₀.2.1 ∧ x ≠ t₀.2.2.1 ∧ x ≠ t₀.2.2.2 := by
        simpa [zhTetFinset] using hx
      rw [hZero_out x hx]
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply,
        hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α ≤ 1
        rw [← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α < 1
        rw [← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenSubClosedHom : ∀ α : ℝ, wtOpenHomTet α ⊆ wtClosedHomTet α := by
    rintro α _ ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    exact ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hvs⟩, rfl⟩

  have hClosedMonoHom : ∀ {α β : ℝ}, 0 < α → α ≤ β →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hle u hu
    rw [hClosedHom_iff (by linarith)]
    intro m
    have hm := (hClosedHom_iff hα u).mp hu m
    linarith

  have hClosedHom_W_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α ↔
        ∀ m : Fin 4, (1 - α) / 4 ≤ z (v_t0 m) := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩ m
      rw [hEmb_eval_vt0]
      exact (hClosedHom_iff hα0 u).mp hu m
    · intro hm
      have hEq_z := hW_in_tet0 z hz (fun m => lt_of_lt_of_le (by linarith) (hm m))
      refine ⟨mheTetReadout t₀ z, (hClosedHom_iff hα0 _).mpr fun m => ?_, hEq_z.symm⟩
      rw [← hEmb_eval_vt0, ← hEq_z]
      exact hm m

  have hOpenHom_W_iff : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α ↔
        ∀ m : Fin 4, (1 - α) / 4 < z (v_t0 m) := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩ m
      rw [hEmb_eval_vt0]
      exact (hOpenHom_iff hα0 u).mp hu m
    · intro hm
      have hEq_z := hW_in_tet0 z hz (fun m => lt_trans (by linarith) (hm m))
      refine ⟨mheTetReadout t₀ z, (hOpenHom_iff hα0 _).mpr fun m => ?_, hEq_z.symm⟩
      rw [← hEmb_eval_vt0, ← hEq_z]
      exact hm m

  
  have hBdry_ne : M₂_ext.bdryCarrier.Nonempty := by
    refine ⟨Pi.single (v_r2₂ 1) 1, ?_⟩
    rw [hBdry_M2ext]
    right
    rw [hOuterShell2.2.2.2.2.2.1]
    refine Set.mem_iUnion.mpr ⟨0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = v_r2₂ 1 <;> simp [Pi.single_apply, h]
    · simp [Fintype.sum_pi_single']
    · intro i hi
      have hne : i ≠ v_r2₂ 1 := by
        rintro rfl
        exact hi (Finset.mem_image.mpr ⟨1, by decide, rfl⟩)
      simp [Pi.single_apply, hne]

  let C_ι : ℝ := 1 + ∑ i : Fin M₂_ext.n, ‖ι₂_ext (Pi.single i 1)‖
  have hC_ι_ge1 : 1 ≤ C_ι := by
    have hsum_nn : 0 ≤ ∑ i : Fin M₂_ext.n, ‖ι₂_ext (Pi.single i 1)‖ :=
      Finset.sum_nonneg (fun i _ => norm_nonneg (ι₂_ext (Pi.single i 1)))
    dsimp [C_ι]
    linarith
  have hC_ι_pos : 0 < C_ι := by linarith

  have hι2_lip : ∀ x y : Fin M₂_ext.n → ℝ, ‖ι₂_ext x - ι₂_ext y‖ ≤ C_ι * ‖x - y‖ := by
    intro x y
    have hdiff : x - y = ∑ i : Fin M₂_ext.n, (x i - y i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hmap : ι₂_ext x - ι₂_ext y =
        ∑ i : Fin M₂_ext.n, (x i - y i) • ι₂_ext (Pi.single i 1) := by
      rw [← map_sub, hdiff, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul ι₂_ext (x i - y i) (Pi.single i 1)
    rw [hmap]
    calc ‖∑ i : Fin M₂_ext.n, (x i - y i) • ι₂_ext (Pi.single i 1)‖
        ≤ ∑ i : Fin M₂_ext.n, ‖(x i - y i) • ι₂_ext (Pi.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin M₂_ext.n, |x i - y i| * ‖ι₂_ext (Pi.single i 1)‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin M₂_ext.n, ‖x - y‖ * ‖ι₂_ext (Pi.single i 1)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcoord : |x i - y i| ≤ ‖x - y‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
          exact mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
      _ = ‖x - y‖ * ∑ i : Fin M₂_ext.n, ‖ι₂_ext (Pi.single i 1)‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ‖x - y‖ * C_ι := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          dsimp [C_ι]; linarith
      _ = C_ι * ‖x - y‖ := mul_comm _ _

  let δ_mesh : ℝ :=
    min (d_buf / 4) (min ((α_gap - r_mid) / (64 * C_ι)) ((r_mid - r₂) / (64 * C_ι)))
  have hδ_pos : 0 < δ_mesh := by
    refine lt_min (by linarith) (lt_min ?_ ?_)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hδ_dbuf : δ_mesh ≤ d_buf / 4 := min_le_left _ _
  have hδ_α : C_ι * δ_mesh ≤ (α_gap - r_mid) / 64 := by
    have hle : δ_mesh ≤ (α_gap - r_mid) / (64 * C_ι) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hC_ι_pos)
    have hEq : C_ι * ((α_gap - r_mid) / (64 * C_ι)) = (α_gap - r_mid) / 64 := by
      field_simp [ne_of_gt hC_ι_pos]
    linarith
  have hδ_r2 : C_ι * δ_mesh ≤ (r_mid - r₂) / 64 := by
    have hle : δ_mesh ≤ (r_mid - r₂) / (64 * C_ι) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hC_ι_pos)
    have hEq : C_ι * ((r_mid - r₂) / (64 * C_ι)) = (r_mid - r₂) / 64 := by
      field_simp [ne_of_gt hC_ι_pos]
    linarith

  
  have hInner_coord3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hPullPlane_eval : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (y : R3),
      inner ℝ (pullbackPlane3 A p).1 y - (pullbackPlane3 A p).2 =
        inner ℝ p.1 (A y) - p.2 := by
    intro A p y
    have hAy : A y = A.linear y + A 0 := by
      have hy0 : y +ᵥ (0 : R3) = y := add_zero y
      calc A y = A (y +ᵥ (0 : R3)) := congrArg A hy0.symm
        _ = A.linear y +ᵥ A 0 := AffineMap.map_vadd A (0 : R3) y
        _ = A.linear y + A 0 := rfl
    dsimp [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left, hAy, inner_add_right]
    ring

  let c_rmid : (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) → Fin 4 → ℝ :=
    fun t_M m => (ι₂_ext (Pi.single t_M.1 1)) (v_t0 m)
  let n_rmid : (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) → Fin 4 → R3 :=
    fun t_M m =>
      BraidClosure.mkR3
        ((ι₂_ext (Pi.single t_M.2.1 1 - Pi.single t_M.1 1)) (v_t0 m))
        ((ι₂_ext (Pi.single t_M.2.2.1 1 - Pi.single t_M.1 1)) (v_t0 m))
        ((ι₂_ext (Pi.single t_M.2.2.2 1 - Pi.single t_M.1 1)) (v_t0 m))

  have hRmidPlane_eval :
      ∀ (t_M : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) (m : Fin 4) (y : R3),
        (ι₂_ext (zhStdTetEmbed M₂_ext.n t_M y)) (v_t0 m) =
          inner ℝ (n_rmid t_M m) y + c_rmid t_M m := by
    intro t_M m y
    have hEmb_exp : zhStdTetEmbed M₂_ext.n t_M y =
        (1 - y 0 - y 1 - y 2) • Pi.single t_M.1 (1 : ℝ) +
        y 0 • Pi.single t_M.2.1 (1 : ℝ) +
        y 1 • Pi.single t_M.2.2.1 (1 : ℝ) +
        y 2 • Pi.single t_M.2.2.2 (1 : ℝ) := by
      rfl
    rw [hEmb_exp, hInner_coord3]
    dsimp [n_rmid, c_rmid, BraidClosure.mkR3]
    simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

  let cellWitness := fun (x : {H // H ∈ cells_E'}) => (hPrep_cells x.1 x.2).2.2.2
  let t_of_cell := fun (x : {H // H ∈ cells_E'}) => Classical.choose (cellWitness x)
  let M_of_cell := fun (x : {H // H ∈ cells_E'}) =>
    Classical.choose (Classical.choose_spec (cellWitness x))
  let Minv_of_cell := fun (x : {H // H ∈ cells_E'}) =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (cellWitness x)))
  have hCell_spec : ∀ x : {H // H ∈ cells_E'},
      t_of_cell x ∈ M₂_ext.tets ∧
      (∀ u : R3, Minv_of_cell x (M_of_cell x u) = u) ∧
      (∀ y : R3, M_of_cell x (Minv_of_cell x y) = y) ∧
      M_of_cell x '' polyCellSet x.1 ⊆ stdTetSet3 ∧
      (∀ u ∈ polyCellSet x.1, E_Δ u = zhStdTetEmbed M₂_ext.n (t_of_cell x) (M_of_cell x u)) :=
    fun x => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (cellWitness x)))

  let extraPlanes : (Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n) → List (R3 × ℝ) :=
    fun t_M =>
      (cells_E'.attach.flatMap (fun x =>
        if t_of_cell x = t_M then x.1.map (pullbackPlane3 (Minv_of_cell x)) else [])) ++
      (List.finRange 4).map (fun m => (n_rmid t_M m, (1 - r_mid) / 4 - c_rmid t_M m))

  obtain ⟨T₀, φ_star, cells'_vt, hClopenFull, hAllTets, hSplitSign⟩ :=
    mhe_poly_cell_split_many_and_clopen_full M₂_ext extraPlanes
      (fun γ₀ hγ_cont hγ_maps hγ_null => hClopen M₂_ext γ₀ hMan_M2ext hγ_cont hγ_maps hγ_null)
      hMan_M2ext hPre_M2ext hBdry_ne

  obtain ⟨hGlue, hRawSpec₀⟩ :=
    hBuildRef M₂_ext T₀ M₂_ext.carrier φ_star cells'_vt δ_mesh hClopenFull hδ_pos

  have hRmidPlanes_sign :
      ∀ t_M ∈ T₀, ∀ H' ∈ cells'_vt t_M.1 t_M, ∀ m : Fin 4,
        (∀ y ∈ polyCellSet H',
          (ι₂_ext (zhStdTetEmbed M₂_ext.n t_M y)) (v_t0 m) ≤ (1 - r_mid) / 4) ∨
        (∀ y ∈ polyCellSet H',
          (1 - r_mid) / 4 ≤ (ι₂_ext (zhStdTetEmbed M₂_ext.n t_M y)) (v_t0 m)) := by
    intro t_M ht_M H' hH' m
    have hv_in : t_M.1 ∈ zhTetFinset t_M := by simp [zhTetFinset]
    have hp_mem : (n_rmid t_M m, (1 - r_mid) / 4 - c_rmid t_M m) ∈ extraPlanes t_M := by
      dsimp [extraPlanes]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
    rcases hSplitSign t_M ht_M t_M.1 hv_in H' hH' _ hp_mem with hle | hge
    · left
      intro y hy
      rw [hRmidPlane_eval]
      linarith [hle y hy]
    · right
      intro y hy
      rw [hRmidPlane_eval]
      linarith [hge y hy]

  have hCellPlanes_sign :
      ∀ H ∈ cells_E',
        ∃ (t_H : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
          (M_H M_H_inv : R3 →ᵃ[ℝ] R3),
          t_H ∈ T₀ ∧
          (∀ x : R3, M_H_inv (M_H x) = x) ∧
          (∀ y : R3, M_H (M_H_inv y) = y) ∧
          M_H '' polyCellSet H ⊆ stdTetSet3 ∧
          (∀ u ∈ polyCellSet H, E_Δ u = zhStdTetEmbed M₂_ext.n t_H (M_H u)) ∧
          (∀ H' ∈ cells'_vt t_H.1 t_H, ∀ r_h ∈ H,
            (∀ y ∈ polyCellSet H', inner ℝ r_h.1 (M_H_inv y) ≤ r_h.2) ∨
            (∀ y ∈ polyCellSet H', r_h.2 ≤ inner ℝ r_h.1 (M_H_inv y))) := by
    intro H hH
    let x : {H // H ∈ cells_E'} := ⟨H, hH⟩
    obtain ⟨ht_M, hL_inv, hR_inv, hSub_tet, hE_eq⟩ := hCell_spec x
    have ht_T0 : t_of_cell x ∈ T₀ := hAllTets (t_of_cell x) ht_M
    refine ⟨t_of_cell x, M_of_cell x, Minv_of_cell x,
      ht_T0, hL_inv, hR_inv, hSub_tet, hE_eq, ?_⟩
    intro H' hH' r_h hr_h
    have hv_in : (t_of_cell x).1 ∈ zhTetFinset (t_of_cell x) := by simp [zhTetFinset]
    have hp_mem : pullbackPlane3 (Minv_of_cell x) r_h ∈ extraPlanes (t_of_cell x) := by
      dsimp [extraPlanes]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, List.mem_attach _ x, ?_⟩)
      rw [if_pos rfl]
      exact List.mem_map_of_mem hr_h
    rcases hSplitSign (t_of_cell x) ht_T0 (t_of_cell x).1 hv_in H' hH' _ hp_mem with hle | hge
    · left
      intro y hy
      have hEval := hPullPlane_eval (Minv_of_cell x) r_h y
      linarith [hle y hy]
    · right
      intro y hy
      have hEval := hPullPlane_eval (Minv_of_cell x) r_h y
      linarith [hge y hy]

  have hRefData :=
    mhe_ref_plane_sliced_chamber_dichotomy hArrPoset
      W₁₁ M₂_ext t₀ ι₂_ext E_Δ r₂ r₃ r_mid α_gap d_buf δ_mesh cells_E'
      T₀ φ_star cells'_vt
      hδ_pos hδ_dbuf hMan_M2ext hEΔ_inj hEΔ_sub hPrep
      hClopenFull hGlue hRawSpec₀ hRmidPlanes_sign hCellPlanes_sign

  generalize hK₀_eq : zhRefBuildRaw M₂_ext T₀ φ_star cells'_vt δ_mesh = K₀ at hRefData
  clear hK₀_eq hRawSpec₀ hGlue hCellPlanes_sign hRmidPlanes_sign
    hSplitSign hAllTets hClopenFull T₀ φ_star cells'_vt extraPlanes
    hCell_spec Minv_of_cell M_of_cell t_of_cell cellWitness

  
  let O_band3 : Set (Fin M₂_ext.n → ℝ) :=
    E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}
  let R_exc : Set (Fin M₂_ext.n → ℝ) := M₂_ext.carrier \ O_band3

  have hRefData_keep := hRefData
  rcases hRefData with ⟨hRawSpec, hRef_parent, hRef_rmid, hRef_band, _hRef_cell⟩
  rcases hRawSpec with ⟨_hK0_ne, hK0_nodup, hK0_card4, _hK0_vcov, hK0_ori,
    hK0_inj, hK0_img, hK0_mesh, _hK0_stars⟩

  let keepPred : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Prop :=
    fun q =>
      ¬ (ι₂_ext '' (K₀.baseMap '' simplexCarrier K₀.n (tetFinset q)) ⊆
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) ∧
      K₀.baseMap (simpBarycenter K₀.n (tetFinset q)) ∉ O_band3

  let K_keep_pre : List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) :=
    K₀.tets.filter (fun q => @decide (keepPred q) (Classical.propDecidable _))

  have hKeepPre_iff : ∀ q : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
      q ∈ K_keep_pre ↔ (q ∈ K₀.tets ∧ keepPred q) := by
    intro q
    simp only [K_keep_pre, List.mem_filter, decide_eq_true_eq]

  let V_act : Finset (Fin K₀.n) := K_keep_pre.toFinset.biUnion tetFinset
  let e_keep : ↥V_act ≃ Fin V_act.card := V_act.equivFin
  let emb : Fin V_act.card → Fin K₀.n := fun v => (e_keep.symm v).1

  have hEmb_inj : Function.Injective emb := by
    intro v₁ v₂ hEq
    exact e_keep.symm.injective (Subtype.ext hEq)

  let mkKeepTet : {q // q ∈ K_keep_pre} →
      Fin V_act.card × Fin V_act.card × Fin V_act.card × Fin V_act.card :=
    fun ⟨q, hq⟩ =>
      have h0 : q.1 ∈ V_act :=
        Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp [tetFinset]⟩
      have h1 : q.2.1 ∈ V_act :=
        Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp [tetFinset]⟩
      have h2 : q.2.2.1 ∈ V_act :=
        Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp [tetFinset]⟩
      have h3 : q.2.2.2 ∈ V_act :=
        Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, by simp [tetFinset]⟩
      (e_keep ⟨q.1, h0⟩, e_keep ⟨q.2.1, h1⟩, e_keep ⟨q.2.2.1, h2⟩, e_keep ⟨q.2.2.2, h3⟩)

  let K_keep : ZHCombMan3 :=
    { n := V_act.card
      tets := K_keep_pre.attach.map mkKeepTet }

  let ι_keep : (Fin K_keep.n → ℝ) →ₗ[ℝ] (Fin M₂_ext.n → ℝ) :=
    Fintype.linearCombination ℝ (fun v => K₀.baseVert (emb v))

  have hMkKeep_emb : ∀ x : {q // q ∈ K_keep_pre},
      (emb (mkKeepTet x).1, emb (mkKeepTet x).2.1,
       emb (mkKeepTet x).2.2.1, emb (mkKeepTet x).2.2.2) = x.1 := by
    rintro ⟨q, hq⟩
    dsimp [mkKeepTet, emb]
    simp only [Equiv.symm_apply_apply]

  have hMkKeep_finset : ∀ x : {q // q ∈ K_keep_pre},
      (zhTetFinset (mkKeepTet x)).image emb = tetFinset x.1 := by
    intro x
    have hEq := hMkKeep_emb x
    ext u
    simp only [zhTetFinset, tetFinset, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl (congrArg Prod.fst hEq)
      · exact Or.inr (Or.inl (congrArg (fun p => p.2.1) hEq))
      · exact Or.inr (Or.inr (Or.inl (congrArg (fun p => p.2.2.1) hEq)))
      · exact Or.inr (Or.inr (Or.inr (congrArg (fun p => p.2.2.2) hEq)))
    · intro hu
      rw [← hEq] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨(mkKeepTet x).1, Or.inl rfl, rfl⟩
      · exact ⟨(mkKeepTet x).2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨(mkKeepTet x).2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨(mkKeepTet x).2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

  have hKeepTet_in_pre : ∀ q ∈ K_keep.tets,
      (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) ∈ K_keep_pre := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨x, _, rfl⟩
    rw [hMkKeep_emb]
    exact x.2

  have hKeepTet_in_K0 : ∀ q ∈ K_keep.tets,
      (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) ∈ K₀.tets := by
    intro q hq
    exact ((hKeepPre_iff _).mp (hKeepTet_in_pre q hq)).1

  have hTetFinset_image_emb : ∀ q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n,
      (zhTetFinset q).image emb = tetFinset (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) := by
    intro q
    ext u
    simp [zhTetFinset, tetFinset]

  have hPushSimp_emb : ∀ f : Finset (Fin K_keep.n),
      wtPushBaryLin emb '' zhSimplexCarrier K_keep.n f = simplexCarrier K₀.n (f.image emb) := by
    intro f
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i
        exact Finset.sum_nonneg (fun i _ => hx.1 i)
      · change (∑ j : Fin K₀.n, ∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i) = 1
        rw [← Finset.sum_biUnion]
        · have hUniv : (Finset.univ : Finset (Fin K₀.n)).biUnion
              (fun j => Finset.univ.filter (fun i => emb i = j)) = Finset.univ := by
            ext i; simp
          rw [hUniv]; exact hx.2.1
        · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
          have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
          have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
          exact False.elim (hne (h1.symm.trans h2))
      · intro j hj
        change (∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i) = 0
        refine Finset.sum_eq_zero fun i hi => hx.2.2 i (fun hif => ?_)
        have hij := (Finset.mem_filter.mp hi).2
        exact hj (hij ▸ Finset.mem_image_of_mem emb hif)
    · intro hz
      let x : Fin K_keep.n → ℝ := fun i => z (emb i)
      have hx_mem : x ∈ zhSimplexCarrier K_keep.n f := by
        refine ⟨fun i => hz.1 (emb i), ?_, ?_⟩
        · have hSum : ∑ i : Fin K_keep.n, x i = ∑ j : Fin K₀.n, z j := by
            refine Fintype.sum_of_injective emb hEmb_inj x z (fun j hj => ?_) (fun _ => rfl)
            refine hz.2.2 j (fun hjf => ?_)
            rcases Finset.mem_image.mp hjf with ⟨i, _, rfl⟩
            exact hj ⟨i, rfl⟩
          exact hSum.trans hz.2.1
        · intro i hif
          exact hz.2.2 (emb i) (fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨i', hi'f, hEq⟩
            exact hif (hEmb_inj hEq ▸ hi'f))
      refine ⟨x, hx_mem, ?_⟩
      ext j
      change (∑ i ∈ Finset.univ.filter (fun i => emb i = j), z (emb i)) = z j
      by_cases hex : ∃ i₀ : Fin K_keep.n, emb i₀ = j
      · obtain ⟨i₀, rfl⟩ := hex
        have hFilt : Finset.univ.filter (fun i => emb i = emb i₀) = {i₀} := by
          ext i; simp [hEmb_inj.eq_iff]
        rw [hFilt, Finset.sum_singleton]
      · push_neg at hex
        have hFilt : Finset.univ.filter (fun i => emb i = j) = ∅ := by
          ext i; simp [hex i]
        rw [hFilt, Finset.sum_empty]
        refine (hz.2.2 j (fun hjf => ?_)).symm
        rcases Finset.mem_image.mp hjf with ⟨i, _, hi_eq⟩
        exact hex i hi_eq

  have hPush_emb_inj : Function.Injective (wtPushBaryLin emb) := by
    intro x₁ x₂ hEq
    ext i
    have hval := congrArg (fun z => z (emb i)) hEq
    change (∑ u ∈ Finset.univ.filter (fun u => emb u = emb i), x₁ u) =
      (∑ u ∈ Finset.univ.filter (fun u => emb u = emb i), x₂ u) at hval
    have hFilt : Finset.univ.filter (fun u => emb u = emb i) = {i} := by
      ext u; simp [hEmb_inj.eq_iff]
    simpa [hFilt] using hval

  have hιkeep_single : ∀ v : Fin K_keep.n, ι_keep (Pi.single v 1) = K₀.baseVert (emb v) := by
    intro v
    dsimp [ι_keep]
    rw [Fintype.linearCombination_apply_single, one_smul]

  have hιkeep_eq_push : ∀ x : Fin K_keep.n → ℝ,
      ι_keep x = K₀.baseMap (wtPushBaryLin emb x) := by
    intro x
    dsimp [ι_keep, ZHLoopMan3.baseMap]
    rw [Fintype.linearCombination_apply]
    have hTerm : ∀ j : Fin K₀.n,
        (wtPushBaryLin emb x j) • K₀.baseVert j =
          ∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i • K₀.baseVert (emb i) := by
      intro j
      change (∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i) • K₀.baseVert j = _
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    calc ∑ i : Fin K_keep.n, x i • K₀.baseVert (emb i)
        = ∑ i ∈ (Finset.univ : Finset (Fin K₀.n)).biUnion
            (fun j => Finset.univ.filter (fun i => emb i = j)),
              x i • K₀.baseVert (emb i) := by
            have hUniv : (Finset.univ : Finset (Fin K₀.n)).biUnion
                (fun j => Finset.univ.filter (fun i => emb i = j)) = Finset.univ := by
              ext i; simp
            rw [hUniv]
      _ = ∑ j : Fin K₀.n,
            ∑ i ∈ Finset.univ.filter (fun i => emb i = j), x i • K₀.baseVert (emb i) := by
            refine Finset.sum_biUnion ?_
            intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
            have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
            have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
            exact False.elim (hne (h1.symm.trans h2))
      _ = ∑ j : Fin K₀.n, (wtPushBaryLin emb x j) • K₀.baseVert j :=
            Finset.sum_congr rfl fun j _ => (hTerm j).symm

  have hBaseMap_single : ∀ u : Fin K₀.n, K₀.baseMap (Pi.single u 1) = K₀.baseVert u := by
    intro u
    dsimp [ZHLoopMan3.baseMap]
    simp [Pi.single_apply]

  have hSingle_mem_simp : ∀ {n : ℕ} {s : Finset (Fin n)} (u : Fin n),
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u hus
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = u <;> simp [Pi.single_apply, h]
    · simp [Fintype.sum_pi_single']
    · have hne : i ≠ u := fun h => hi (h ▸ hus)
      simp [Pi.single_apply, hne]

  
  have hDirect_in_keep : ∀ x ∈ M₂_ext.carrier,
      x ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2} →
      ι₂_ext x ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid →
      ∃ q' ∈ K_keep.tets, x ∈ ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q') := by
    intro x hxM hx_not_half hx_not_rmid
    have hx_img : x ∈ K₀.baseMap '' K₀.carrier := hK0_img.symm ▸ hxM
    rcases hx_img with ⟨w₀, ⟨q₀, hq₀_mem, hw₀_simp⟩, rfl⟩
    have hq₀_pre : q₀ ∈ K_keep_pre := by
      rw [hKeepPre_iff]
      refine ⟨hq₀_mem, ?_, ?_⟩
      · intro hSub
        exact hx_not_rmid (hSub ⟨K₀.baseMap w₀, ⟨w₀, hw₀_simp, rfl⟩, rfl⟩)
      · intro hb_in
        exact hx_not_half ((hRef_band q₀ hq₀_mem).1 hb_in ⟨w₀, hw₀_simp, rfl⟩)
    let q' : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n :=
      mkKeepTet ⟨q₀, hq₀_pre⟩
    have hq'_mem : q' ∈ K_keep.tets :=
      List.mem_map.mpr ⟨⟨q₀, hq₀_pre⟩, List.mem_attach _ _, rfl⟩
    have hSimp_eq :
        wtPushBaryLin emb '' zhSimplexCarrier K_keep.n (zhTetFinset q') =
          simplexCarrier K₀.n (tetFinset q₀) :=
      (hPushSimp_emb (zhTetFinset q')).trans
        (congrArg (simplexCarrier K₀.n) (hMkKeep_finset ⟨q₀, hq₀_pre⟩))
    have hw₀_push : w₀ ∈ wtPushBaryLin emb '' zhSimplexCarrier K_keep.n (zhTetFinset q') :=
      Eq.mpr (congrArg (w₀ ∈ ·) hSimp_eq) hw₀_simp
    rcases hw₀_push with ⟨w_k, hw_k_simp, rfl⟩
    exact ⟨q', hq'_mem, w_k, hw_k_simp, hιkeep_eq_push w_k⟩

  
  have hKeep_ne : K_keep.tets ≠ [] := by
    let r_test : ℝ := (r_mid + α_gap) / 2
    let u_test : R3 := wtHomTetVert r_test 0
    have hu_in_α : u_test ∈ wtClosedHomTet α_gap := by
      refine (hClosedHom_iff hα_pos u_test).mpr fun m => ?_
      fin_cases m <;>
        simp [u_test, r_test, mheTetFaceCoord, wtHomTetVert, wtBary3, BraidClosure.mkR3,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> linarith
    have hu_face1 : mheTetFaceCoord 1 u_test = (1 - r_test) / 4 := by
      simp [u_test, mheTetFaceCoord, wtHomTetVert, wtBary3, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hu_not_rmid : u_test ∉ wtClosedHomTet r_mid := by
      intro hmem
      have hm1 := (hClosedHom_iff hrmid_pos u_test).mp hmem 1
      rw [hu_face1] at hm1
      dsimp [r_test] at hm1; linarith
    have hu_not_r2 : u_test ∉ wtOpenHomTet r₂ := by
      intro hmem
      have hm1 := (hOpenHom_iff hr2_pos u_test).mp hmem 1
      rw [hu_face1] at hm1
      dsimp [r_test] at hm1; linarith
    have hz_in_M2 : zhStdTetEmbed W₁₁.n t₀ u_test ∈ ι₂_ext '' M₂_ext.carrier :=
      hCollar_in_M2 ⟨u_test, ⟨hu_in_α, hu_not_r2⟩, rfl⟩
    rcases hz_in_M2 with ⟨x_test, hx_test_M, hx_test_eq⟩
    have hx_not_half : x_test ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2} := by
      rintro ⟨u, ⟨hu1, _⟩, rfl⟩
      exact Set.disjoint_left.mp hDisj_EΔ_α
        (Set.mem_image_of_mem ι₂_ext ⟨u, hu1, rfl⟩)
        (hx_test_eq ▸ ⟨u_test, hu_in_α, rfl⟩)
    have hz_not_rmid : ι₂_ext x_test ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
      rw [hx_test_eq]
      rintro ⟨u', hu', hEq⟩
      exact hu_not_rmid (hInj_tetEmb hEq ▸ hu')
    obtain ⟨q', hq'_mem, _⟩ := hDirect_in_keep x_test hx_test_M hx_not_half hz_not_rmid
    exact List.ne_nil_of_mem hq'_mem

  
  have hKeep_nodup : (K_keep.tets.map zhTetFinset).Nodup := by
    have hPre_nodup : (K_keep_pre.map tetFinset).Nodup :=
      hK0_nodup.sublist ((List.filter_sublist).map tetFinset)
    have hMap_eq :
        (K_keep.tets.map zhTetFinset).map (Finset.image emb) = K_keep_pre.map tetFinset := by
      dsimp [K_keep]
      rw [List.map_map, List.map_map]
      have hComp : ((Finset.image emb ∘ zhTetFinset) ∘ mkKeepTet) =
          tetFinset ∘ Subtype.val := by
        funext x; exact hMkKeep_finset x
      rw [hComp, ← List.map_map, List.attach_map_subtype_val]
    exact List.Nodup.of_map (Finset.image emb) (hMap_eq ▸ hPre_nodup)

  
  have hKeep_card4 : ∀ q ∈ K_keep.tets, (zhTetFinset q).card = 4 := by
    intro q hq
    rw [← Finset.card_image_of_injective _ hEmb_inj, hTetFinset_image_emb]
    exact hK0_card4 _ (hKeepTet_in_K0 q hq)

  
  have hKeep_vcov : ∀ v : Fin K_keep.n, ∃ q ∈ K_keep.tets, v ∈ zhTetFinset q := by
    intro v
    have hv_mem : emb v ∈ V_act := (e_keep.symm v).2
    rcases Finset.mem_biUnion.mp hv_mem with ⟨q₀, hq₀_fin, hv_q₀⟩
    have hq₀_pre : q₀ ∈ K_keep_pre := List.mem_toFinset.mp hq₀_fin
    let q' : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n :=
      mkKeepTet ⟨q₀, hq₀_pre⟩
    refine ⟨q', List.mem_map.mpr ⟨⟨q₀, hq₀_pre⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    have hv_img : emb v ∈ (zhTetFinset q').image emb :=
      Eq.mpr (congrArg (emb v ∈ ·) (hMkKeep_finset ⟨q₀, hq₀_pre⟩)) hv_q₀
    rcases Finset.mem_image.mp hv_img with ⟨v', hv'_in, hv'_eq⟩
    exact hEmb_inj hv'_eq ▸ hv'_in

  
  have hKeep_ori : ∀ q₁ ∈ K_keep.tets, ∀ q₂ ∈ K_keep.tets, q₁ ≠ q₂ →
      ∀ a b c : Fin K_keep.n,
        ¬ (zhTetHasOrientedFace q₁ a b c = true ∧ zhTetHasOrientedFace q₂ a b c = true) := by
    intro q₁ hq₁ q₂ hq₂ hne a b c ⟨hF₁, hF₂⟩
    let q₁_0 := (emb q₁.1, emb q₁.2.1, emb q₁.2.2.1, emb q₁.2.2.2)
    let q₂_0 := (emb q₂.1, emb q₂.2.1, emb q₂.2.2.1, emb q₂.2.2.2)
    have hne_0 : q₁_0 ≠ q₂_0 := by
      intro hEq
      have h1 : q₁.1 = q₂.1 := hEmb_inj (congrArg Prod.fst hEq)
      have h2 : q₁.2.1 = q₂.2.1 := hEmb_inj (congrArg (fun p => p.2.1) hEq)
      have h3 : q₁.2.2.1 = q₂.2.2.1 := hEmb_inj (congrArg (fun p => p.2.2.1) hEq)
      have h4 : q₁.2.2.2 = q₂.2.2.2 := hEmb_inj (congrArg (fun p => p.2.2.2) hEq)
      rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
      rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
      dsimp at h1 h2 h3 h4
      subst h1 h2 h3 h4
      exact hne rfl
    have hLift : ∀ q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n,
        zhTetHasOrientedFace (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2)
          (emb a) (emb b) (emb c) = zhTetHasOrientedFace q a b c := by
      intro q
      simp only [zhTetHasOrientedFace, zhEvenCycle3, hEmb_inj.eq_iff]
    exact hK0_ori q₁_0 (hKeepTet_in_K0 q₁ hq₁) q₂_0 (hKeepTet_in_K0 q₂ hq₂) hne_0
      (emb a) (emb b) (emb c) ⟨(hLift q₁).trans hF₁, (hLift q₂).trans hF₂⟩

  
  have hPush_in_K0 : ∀ w ∈ K_keep.carrier, wtPushBaryLin emb w ∈ K₀.carrier := by
    rintro w ⟨q, hq, hwq⟩
    refine ⟨(emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2), hKeepTet_in_K0 q hq, ?_⟩
    rw [← hTetFinset_image_emb, ← hPushSimp_emb]
    exact ⟨w, hwq, rfl⟩

  have hInj_ιkeep : Set.InjOn ι_keep K_keep.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hιkeep_eq_push, hιkeep_eq_push] at hEq
    exact hPush_emb_inj (hK0_inj (hPush_in_K0 w₁ hw₁) (hPush_in_K0 w₂ hw₂) hEq)

  
  have hSub_ιkeep_Rexc : ι_keep '' K_keep.carrier ⊆ R_exc := by
    rintro _ ⟨w, ⟨q, hq, hwq⟩, rfl⟩
    have hq_pre := (hKeepPre_iff _).mp (hKeepTet_in_pre q hq)
    rw [hιkeep_eq_push]
    refine (hRef_band _ hq_pre.1).2 hq_pre.2.2 ⟨wtPushBaryLin emb w, ?_, rfl⟩
    rw [← hTetFinset_image_emb, ← hPushSimp_emb]
    exact ⟨w, hwq, rfl⟩

  
  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let K_box : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl_simp : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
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
    refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  have hComp_keep : IsCompact K_keep.carrier := by
    have hEq : K_keep.carrier =
        ⋃ q ∈ K_keep.tets.toFinset, zhSimplexCarrier K_keep.n (zhTetFinset q) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K_keep.tets.toFinset.isCompact_biUnion (fun q _ => hComp_simp K_keep.n (zhTetFinset q))

  have hCont_ι2ext : Continuous ι₂_ext := ι₂_ext.continuous_of_finiteDimensional
  have hCont_ιkeep : Continuous ι_keep := ι_keep.continuous_of_finiteDimensional
  have hCl_keep_W : IsClosed (ι₂_ext '' (ι_keep '' K_keep.carrier)) :=
    ((hComp_keep.image hCont_ιkeep).image hCont_ι2ext).isClosed

  have hCont_tetEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      funext u; rfl
    rw [hEq]
    exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const)).add
      ((hCont_coord 2).smul continuous_const)

  have hKeep_not_sub_rmid : ∀ q ∈ K_keep.tets,
      ¬ (ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q)) ⊆
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) := by
    intro q hq hSub
    have hq_pre := (hKeepPre_iff _).mp (hKeepTet_in_pre q hq)
    refine hq_pre.2.1 ?_
    rintro _ ⟨z, ⟨w₀, hw₀, rfl⟩, rfl⟩
    rw [← hTetFinset_image_emb, ← hPushSimp_emb] at hw₀
    rcases hw₀ with ⟨w_k, hw_k, rfl⟩
    rw [← hιkeep_eq_push]
    exact hSub ⟨ι_keep w_k, ⟨w_k, hw_k, rfl⟩, rfl⟩

  have hKeep_rmid_planes : ∀ q ∈ K_keep.tets, ∀ m : Fin 4,
      (∀ u ∈ zhTetFinset q, (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m) ≤ (1 - r_mid) / 4) ∨
      (∀ u ∈ zhTetFinset q, (1 - r_mid) / 4 ≤ (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m)) := by
    intro q hq m
    rcases hRef_rmid _ (hKeepTet_in_K0 q hq) m with hle | hge
    · left
      intro u hu
      rw [hιkeep_single]
      exact hle (emb u) (hTetFinset_image_emb q ▸ Finset.mem_image_of_mem emb hu)
    · right
      intro u hu
      rw [hιkeep_single]
      exact hge (emb u) (hTetFinset_image_emb q ▸ Finset.mem_image_of_mem emb hu)

  have hImg_Kkeep :
      ι₂_ext '' (ι_keep '' K_keep.carrier) =
        (ι₂_ext '' R_exc) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid) := by
    ext z
    constructor
    · rintro ⟨x, ⟨w, ⟨q, hq, hwq⟩, rfl⟩, rfl⟩
      refine ⟨Set.mem_image_of_mem ι₂_ext (hSub_ιkeep_Rexc ⟨w, ⟨q, hq, hwq⟩, rfl⟩), ?_⟩
      intro hz_open
      have hz_W : ι₂_ext (ι_keep w) ∈ W₁₁.carrier :=
        hM2_sub_W ⟨ι_keep w, (hSub_ιkeep_Rexc ⟨w, ⟨q, hq, hwq⟩, rfl⟩).1, rfl⟩
      have hex_m : ∃ m : Fin 4,
          ∀ u ∈ zhTetFinset q, (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m) ≤ (1 - r_mid) / 4 := by
        by_contra hno
        push_neg at hno
        have hall_ge : ∀ m : Fin 4, ∀ u ∈ zhTetFinset q,
            (1 - r_mid) / 4 ≤ (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m) := by
          intro m
          rcases hKeep_rmid_planes q hq m with hle | hge
          · obtain ⟨u₀, hu₀, hu₀_gt⟩ := hno m
            linarith [hle u₀ hu₀]
          · exact hge
        refine hKeep_not_sub_rmid q hq ?_
        rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
        have hw'_W : ι₂_ext (ι_keep w') ∈ W₁₁.carrier :=
          hM2_sub_W ⟨ι_keep w', (hSub_ιkeep_Rexc ⟨w', ⟨q, hq, hw'⟩, rfl⟩).1, rfl⟩
        refine (hClosedHom_W_iff hrmid_pos hrmid_lt_1 _ hw'_W).mpr fun m => ?_
        have hw'_exp : w' = ∑ u : Fin K_keep.n, w' u • Pi.single u (1 : ℝ) := by
          ext u; simp [Finset.sum_apply, Pi.single_apply]
        have hval : (ι₂_ext (ι_keep w')) (v_t0 m) =
            ∑ u : Fin K_keep.n, w' u * (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m) := by
          conv_lhs => rw [hw'_exp]
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hval]
        calc (1 - r_mid) / 4
            = (∑ u : Fin K_keep.n, w' u) * ((1 - r_mid) / 4) := by rw [hw'.2.1, one_mul]
          _ = ∑ u : Fin K_keep.n, w' u * ((1 - r_mid) / 4) := Finset.sum_mul _ _ _
          _ ≤ ∑ u : Fin K_keep.n, w' u * (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m) := by
                refine Finset.sum_le_sum fun u _ => ?_
                by_cases hwu : w' u = 0
                · simp [hwu]
                · have huq : u ∈ zhTetFinset q := by
                    by_contra hn; exact hwu (hw'.2.2 u hn)
                  exact mul_le_mul_of_nonneg_left (hall_ge m u huq) (hw'.1 u)
      obtain ⟨m_star, hm_star⟩ := hex_m
      have hw_exp : w = ∑ u : Fin K_keep.n, w u • Pi.single u (1 : ℝ) := by
        ext u; simp [Finset.sum_apply, Pi.single_apply]
      have hval_w : (ι₂_ext (ι_keep w)) (v_t0 m_star) =
          ∑ u : Fin K_keep.n, w u * (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m_star) := by
        conv_lhs => rw [hw_exp]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hle_w : (ι₂_ext (ι_keep w)) (v_t0 m_star) ≤ (1 - r_mid) / 4 := by
        rw [hval_w]
        calc ∑ u : Fin K_keep.n, w u * (ι₂_ext (ι_keep (Pi.single u 1))) (v_t0 m_star)
            ≤ ∑ u : Fin K_keep.n, w u * ((1 - r_mid) / 4) := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hwu : w u = 0
              · simp [hwu]
              · have huq : u ∈ zhTetFinset q := by
                  by_contra hn; exact hwu (hwq.2.2 u hn)
                exact mul_le_mul_of_nonneg_left (hm_star u huq) (hwq.1 u)
          _ = (∑ u : Fin K_keep.n, w u) * ((1 - r_mid) / 4) := (Finset.sum_mul _ _ _).symm
          _ = (1 - r_mid) / 4 := by rw [hwq.2.1, one_mul]
      have hgt_w := (hOpenHom_W_iff hrmid_pos hrmid_lt_1 _ hz_W).mp hz_open m_star
      linarith
    · rintro ⟨⟨x, hxR, rfl⟩, hz_not_op⟩
      by_contra hz_not_in
      obtain ⟨ε, hε_pos, hε_ball⟩ :=
        Metric.isOpen_iff.mp hCl_keep_W.isOpen_compl (ι₂_ext x) hz_not_in
      by_cases hz_cl : ι₂_ext x ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid
      · rcases hz_cl with ⟨u₀, hu₀_cl, hEq_u₀⟩
        have hu₀_not_op : u₀ ∉ wtOpenHomTet r_mid :=
          fun hop => hz_not_op (hEq_u₀ ▸ ⟨u₀, hop, rfl⟩)
        rcases hu₀_cl with ⟨v₀, hv₀_tet, rfl⟩
        have hv₀_not_op : ¬ ∀ m : Fin 4, (1 - r_mid) / 4 <
            mheTetFaceCoord m ((1 - r_mid) • wtBary3 + r_mid • v₀) :=
          fun hall => hu₀_not_op ((hOpenHom_iff hrmid_pos _).mpr hall)
        push_neg at hv₀_not_op
        obtain ⟨m₀, hm₀_le⟩ := hv₀_not_op
        have hm₀_ge := (hClosedHom_iff hrmid_pos _).mp ⟨v₀, hv₀_tet, rfl⟩ m₀
        have hm₀_eq : mheTetFaceCoord m₀ ((1 - r_mid) • wtBary3 + r_mid • v₀) =
            (1 - r_mid) / 4 := le_antisymm hm₀_le hm₀_ge
        have hv₀_m0 : mheTetFaceCoord m₀ v₀ = 0 := by
          fin_cases m₀ <;>
            simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul] at hm₀_eq ⊢
          · nlinarith
          · nlinarith
          · nlinarith
          · nlinarith
        let γ_hom : ℝ → Fin W₁₁.n → ℝ :=
          fun r => zhStdTetEmbed W₁₁.n t₀ ((1 - r) • wtBary3 + r • v₀)
        have hCont_γ : Continuous γ_hom :=
          hCont_tetEmb.comp
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
        obtain ⟨δ_t, hδ_t_pos, hδ_t_dist⟩ :=
          Metric.continuousAt_iff.mp (hCont_γ.continuousAt (x := r_mid)) ε hε_pos
        let r' : ℝ := r_mid + min (δ_t / 2) ((α_gap - r_mid) / 2)
        have hr'_gt : r_mid < r' := by
          dsimp [r']; linarith [lt_min (half_pos hδ_t_pos) (by linarith : 0 < (α_gap - r_mid) / 2)]
        have hr'_lt : r' < α_gap := by
          dsimp [r']; linarith [min_le_right (δ_t / 2) ((α_gap - r_mid) / 2)]
        have hr'_dist : dist r' r_mid < δ_t := by
          rw [Real.dist_eq]
          have h1 : r' - r_mid = min (δ_t / 2) ((α_gap - r_mid) / 2) := by dsimp [r']; ring
          rw [h1, abs_of_pos (lt_min (half_pos hδ_t_pos) (by linarith))]
          linarith [min_le_left (δ_t / 2) ((α_gap - r_mid) / 2)]
        let u' : R3 := (1 - r') • wtBary3 + r' • v₀
        have hu'_in_α : u' ∈ wtClosedHomTet α_gap :=
          hClosedMonoHom (by linarith) (le_of_lt hr'_lt) ⟨v₀, hv₀_tet, rfl⟩
        have hu'_m0 : mheTetFaceCoord m₀ u' = (1 - r') / 4 := by
          fin_cases m₀ <;>
            simp [u', mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul] at hv₀_m0 ⊢
          · calc
              1 - ((1 - r') * 4⁻¹ + r' * v₀.ofLp 0) -
                  ((1 - r') * 4⁻¹ + r' * v₀.ofLp 1) -
                  ((1 - r') * 4⁻¹ + r' * v₀.ofLp 2)
                = (1 - r') / 4 + r' * (1 - v₀.ofLp 0 - v₀.ofLp 1 - v₀.ofLp 2) := by ring
              _ = (1 - r') / 4 := by rw [hv₀_m0]; ring
          · rw [hv₀_m0]; ring
          · rw [hv₀_m0]; ring
          · rw [hv₀_m0]; ring
        have hu'_not_rmid : u' ∉ wtClosedHomTet r_mid := by
          intro hmem
          have hm := (hClosedHom_iff hrmid_pos u').mp hmem m₀
          rw [hu'_m0] at hm; linarith
        have hu'_not_r2 : u' ∉ wtOpenHomTet r₂ := by
          intro hmem
          have hm := (hOpenHom_iff hr2_pos u').mp hmem m₀
          rw [hu'_m0] at hm; linarith
        rcases hCollar_in_M2 ⟨u', ⟨hu'_in_α, hu'_not_r2⟩, rfl⟩ with ⟨x', hx'_M, hx'_eq⟩
        have hx'_not_half : x' ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2} := by
          rintro ⟨u, ⟨hu1, _⟩, rfl⟩
          exact Set.disjoint_left.mp hDisj_EΔ_α
            (Set.mem_image_of_mem ι₂_ext ⟨u, hu1, rfl⟩)
            (hx'_eq ▸ ⟨u', hu'_in_α, rfl⟩)
        have hx'_not_rmid : ι₂_ext x' ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
          rw [hx'_eq]
          rintro ⟨u'', hu'', hEq⟩
          exact hu'_not_rmid (hInj_tetEmb hEq ▸ hu'')
        obtain ⟨q', hq'_mem, hx'_keep⟩ :=
          hDirect_in_keep x' hx'_M hx'_not_half hx'_not_rmid
        have hz'_in : ι₂_ext x' ∈ ι₂_ext '' (ι_keep '' K_keep.carrier) := by
          rcases hx'_keep with ⟨w', hw', rfl⟩
          exact ⟨ι_keep w', ⟨w', ⟨q', hq'_mem, hw'⟩, rfl⟩, rfl⟩
        have hz'_ball : ι₂_ext x' ∈ Metric.ball (ι₂_ext x) ε := by
          rw [Metric.mem_ball, hx'_eq, ← hEq_u₀]
          exact hδ_t_dist hr'_dist
        exact hε_ball hz'_ball hz'_in
      · by_cases hx_half : x ∈ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2}
        · rcases hx_half with ⟨u₀, ⟨hu₀_cube, hu₀_le⟩, rfl⟩
          have hu₀_ge : 1 / 2 ≤ |u₀ 2| := by
            by_contra hlt
            push_neg at hlt
            exact hxR.2 ⟨u₀, ⟨hu₀_cube, hlt⟩, rfl⟩
          have hu₀_abs : |u₀ 2| = 1 / 2 := le_antisymm hu₀_le hu₀_ge
          let σ : ℝ := if 0 ≤ u₀ 2 then 1 else -1
          have hσ_cases : σ = 1 ∨ σ = -1 := by
            dsimp [σ]; split_ifs <;> simp
          have hσ_abs : |σ| = 1 := by
            rcases hσ_cases with hσ | hσ <;> rw [hσ] <;> norm_num
          have hu₀_2 : u₀ 2 = σ * (1 / 2) := by
            dsimp [σ]
            split_ifs with h0
            · have := abs_of_nonneg h0; linarith
            · push_neg at h0; have := abs_of_neg h0; linarith
          have hCont_comp : ContinuousOn (ι₂_ext ∘ E_Δ) (closedCube3 1) :=
            hCont_ι2ext.comp_continuousOn hEΔ_cont
          obtain ⟨δ_u, hδ_u_pos, hδ_u_dist⟩ :=
            Metric.continuousOn_iff.mp hCont_comp u₀ hu₀_cube ε hε_pos
          let η : ℝ := min (δ_u / 2) (1 / 4)
          have hη_pos : 0 < η := lt_min (half_pos hδ_u_pos) (by norm_num)
          have hη_le : η ≤ 1 / 4 := min_le_right _ _
          have hη_lt_δ : η < δ_u :=
            lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_u_pos)
          let u' : R3 := BraidClosure.mkR3 (u₀ 0) (u₀ 1) (σ * (1 / 2 + η))
          have hu'_cube : u' ∈ closedCube3 1 := by
            refine hFin3 ?_ ?_ ?_
            · simpa [u', BraidClosure.mkR3] using hu₀_cube 0
            · simpa [u', BraidClosure.mkR3] using hu₀_cube 1
            · simp only [u', BraidClosure.mkR3]
              change |σ * (1 / 2 + η)| ≤ 1
              rw [abs_mul, hσ_abs, one_mul, abs_of_pos (by linarith : 0 < 1 / 2 + η)]
              linarith
          have hu'_dist : dist u' u₀ < δ_u := by
            rw [dist_eq_norm]
            have hnorm_sq : ‖u' - u₀‖ ^ 2 = η ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u' - u₀), Fin.sum_univ_three]
              have h0 : (u' - u₀).ofLp 0 = 0 := by simp [u', BraidClosure.mkR3]
              have h1 : (u' - u₀).ofLp 1 = 0 := by simp [u', BraidClosure.mkR3]
              have h2 : (u' - u₀).ofLp 2 = σ * η := by
                change u' 2 - u₀ 2 = σ * η
                rw [hu₀_2]; simp [u', BraidClosure.mkR3]; ring
              rw [h0, h1, h2]
              simp only [Real.norm_eq_abs, abs_zero, abs_mul]
              rw [hσ_abs, one_mul, abs_of_pos hη_pos]
              ring
            have hnorm_eq : ‖u' - u₀‖ = η := by
              nlinarith [norm_nonneg (u' - u₀)]
            linarith
          have hx'_M : E_Δ u' ∈ M₂_ext.carrier := hEΔ_sub ⟨u', hu'_cube, rfl⟩
          have hx'_not_half : E_Δ u' ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2} := by
            rintro ⟨u'', ⟨hu''_cube, hu''_le⟩, hEq⟩
            have heq := hEΔ_inj hu''_cube hu'_cube hEq
            have hu'_abs : |u' 2| = 1 / 2 + η := by
              change |σ * (1 / 2 + η)| = 1 / 2 + η
              rw [abs_mul, hσ_abs, one_mul, abs_of_pos (by linarith : 0 < 1 / 2 + η)]
            rw [heq, hu'_abs] at hu''_le
            linarith
          have hx'_not_rmid :
              ι₂_ext (E_Δ u') ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
            rintro ⟨w_u, hw_u, hEq⟩
            exact Set.disjoint_left.mp hDisj_EΔ_α
              (Set.mem_image_of_mem ι₂_ext ⟨u', hu'_cube, rfl⟩)
              (hEq ▸ ⟨w_u, hClosedMonoHom hrmid_pos (le_of_lt hrmid_lt_α) hw_u, rfl⟩)
          obtain ⟨q', hq'_mem, hx'_keep⟩ :=
            hDirect_in_keep (E_Δ u') hx'_M hx'_not_half hx'_not_rmid
          have hz'_in : ι₂_ext (E_Δ u') ∈ ι₂_ext '' (ι_keep '' K_keep.carrier) := by
            rcases hx'_keep with ⟨w', hw', hw'_eq⟩
            exact ⟨E_Δ u', ⟨w', ⟨q', hq'_mem, hw'⟩, hw'_eq⟩, rfl⟩
          have hz'_ball : ι₂_ext (E_Δ u') ∈ Metric.ball (ι₂_ext (E_Δ u₀)) ε :=
            Metric.mem_ball.mpr (hδ_u_dist u' hu'_cube hu'_dist)
          exact hε_ball hz'_ball hz'_in
        · obtain ⟨q', hq'_mem, hx_keep⟩ :=
            hDirect_in_keep x hxR.1 hx_half hz_cl
          have hz_in : ι₂_ext x ∈ ι₂_ext '' (ι_keep '' K_keep.carrier) := by
            rcases hx_keep with ⟨w', hw', rfl⟩
            exact ⟨ι_keep w', ⟨w', ⟨q', hq'_mem, hw'⟩, rfl⟩, rfl⟩
          exact hz_not_in hz_in

  
  have hSub_ιkeep_M2 : ι_keep '' K_keep.carrier ⊆ M₂_ext.carrier :=
    fun _ hz => (hSub_ιkeep_Rexc hz).1

  have hBdry_rmid_in_keep :
      zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid ⊆ ι₂_ext '' (ι_keep '' K_keep.carrier) := by
    rw [hImg_Kkeep]
    rintro _ ⟨u, ⟨hu_cl, hu_not_op⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have hu_α : u ∈ wtClosedHomTet α_gap :=
        hClosedMonoHom hrmid_pos (le_of_lt hrmid_lt_α) hu_cl
      have hu_not_r2 : u ∉ wtOpenHomTet r₂ := by
        intro hr2
        exact hu_not_op ((hOpenHom_iff hrmid_pos u).mpr fun m =>
          lt_trans (by linarith) ((hOpenHom_iff hr2_pos u).mp hr2 m))
      rcases hCollar_in_M2 ⟨u, ⟨hu_α, hu_not_r2⟩, rfl⟩ with ⟨x, hxM, hx_eq⟩
      refine ⟨x, ⟨hxM, ?_⟩, hx_eq⟩
      rintro ⟨u_e, ⟨hu_e1, _⟩, rfl⟩
      exact Set.disjoint_left.mp hDisj_EΔ_α
        (Set.mem_image_of_mem ι₂_ext ⟨u_e, hu_e1, rfl⟩)
        (hx_eq ▸ ⟨u, hu_α, rfl⟩)
    · rintro ⟨u', hu'_op, hEq⟩
      exact hu_not_op (hInj_tetEmb hEq ▸ hu'_op)

  have hKeep_mesh_W : ∀ q ∈ K_keep.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
      ‖ι₂_ext (ι_keep (Pi.single u 1)) - ι₂_ext (ι_keep (Pi.single v 1))‖ <
        (α_gap - r_mid) / 16 := by
    intro q hq u hu v hv
    rw [hιkeep_single, hιkeep_single]
    have hq0 := hKeepTet_in_K0 q hq
    have hu0 : emb u ∈ tetFinset (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) :=
      hTetFinset_image_emb q ▸ Finset.mem_image_of_mem emb hu
    have hv0 : emb v ∈ tetFinset (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2) :=
      hTetFinset_image_emb q ▸ Finset.mem_image_of_mem emb hv
    have hlt_M := hK0_mesh _ hq0 _ hu0 _ hv0
    have hle_W := hι2_lip (K₀.baseVert (emb u)) (K₀.baseVert (emb v))
    have hmul : C_ι * ‖K₀.baseVert (emb u) - K₀.baseVert (emb v)‖ < C_ι * δ_mesh :=
      mul_lt_mul_of_pos_left hlt_M hC_ι_pos
    linarith

  have hKeep_parent : ∀ q ∈ K_keep.tets,
      ∃ (t_M : Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n × Fin M₂_ext.n)
        (y₀ y₁ y₂ y₃ : R3),
        t_M ∈ M₂_ext.tets ∧
        ι_keep (Pi.single q.1 1) = zhStdTetEmbed M₂_ext.n t_M y₀ ∧
        ι_keep (Pi.single q.2.1 1) = zhStdTetEmbed M₂_ext.n t_M y₁ ∧
        ι_keep (Pi.single q.2.2.1 1) = zhStdTetEmbed M₂_ext.n t_M y₂ ∧
        ι_keep (Pi.single q.2.2.2 1) = zhStdTetEmbed M₂_ext.n t_M y₃ ∧
        y₀ ∈ stdTetSet3 ∧ y₁ ∈ stdTetSet3 ∧ y₂ ∈ stdTetSet3 ∧ y₃ ∈ stdTetSet3 ∧
        (1 / 4 : ℝ) • (y₀ + y₁ + y₂ + y₃) ∈ wtOpenTet3 ∧
        0 < det3Vec (y₁ - y₀) (y₂ - y₀) (y₃ - y₀) := by
    intro q hq
    rw [hιkeep_single, hιkeep_single, hιkeep_single, hιkeep_single]
    exact hRef_parent _ (hKeepTet_in_K0 q hq)

  obtain ⟨V_mid, topTris,
      hNear_rmid, hVmid_iff, hSub_rmid_Vmid,
      hInj_pos_Vmid, hPos_Vmid, hInj_topTris, hTopTris_spec, hRidge_spec⟩ :=
    mhe_shell12_collar_det_and_top_tris
      W₁₁ M₂_ext K_keep t₀ ι₂_ext ι_keep S_mid₂ v_r2₂ v_r3₂ r₂ r₃ r_mid α_gap
      hr2_pos hr₂_lt_rmid hrmid_lt_α hα_lt_r₃ hr₃_lt
      hMan_W ht₀ hMan_M2ext hInj_ι2ext hM2_sub_W hDisj_M2ext_r2 hOuterShell2
      hKeep_card4 hKeep_vcov hInj_ιkeep hSub_ιkeep_M2
      hBdry_rmid_in_keep hKeep_not_sub_rmid hKeep_rmid_planes hKeep_mesh_W hKeep_parent

  
  have hCap_in_keep :
      E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ 1 / 2 ≤ |u 2|} ⊆ ι_keep '' K_keep.carrier := by
    rintro _ ⟨u, ⟨hu_cube, hu_ge⟩, rfl⟩
    have hx_Rexc : E_Δ u ∈ R_exc := by
      refine ⟨hEΔ_sub ⟨u, hu_cube, rfl⟩, ?_⟩
      rintro ⟨u', ⟨hu'_cube, hu'_lt⟩, hEq⟩
      have heq := hEΔ_inj hu'_cube hu_cube hEq
      rw [heq] at hu'_lt; linarith
    have hz_not_op : ι₂_ext (E_Δ u) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
      rintro ⟨u_w, hu_w, hEq⟩
      exact Set.disjoint_left.mp hDisj_EΔ_α
        (Set.mem_image_of_mem ι₂_ext ⟨u, hu_cube, rfl⟩)
        (hEq ▸ ⟨u_w, hClosedMonoHom hrmid_pos (le_of_lt hrmid_lt_α) (hOpenSubClosedHom _ hu_w), rfl⟩)
    have hz_in : ι₂_ext (E_Δ u) ∈ ι₂_ext '' (ι_keep '' K_keep.carrier) :=
      hImg_Kkeep.symm ▸ ⟨Set.mem_image_of_mem ι₂_ext hx_Rexc, hz_not_op⟩
    rcases hz_in with ⟨x_k, hx_k, hEq_W⟩
    exact (hInj_ι2ext (hSub_ιkeep_M2 hx_k) hx_Rexc.1 hEq_W) ▸ hx_k

  have hSmid2_in_r2 : ι₂_ext '' S_mid₂ ⊆ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂ := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hOuterShell2.2.2.2.2.2.1] at hs
    rcases Set.mem_iUnion.mp hs with ⟨i₀, hsi⟩
    have hs_M : s ∈ M₂_ext.carrier := by
      have hs_bdry : s ∈ M₂_ext.bdryCarrier := hBdry_M2ext ▸ Or.inr (by
        rw [hOuterShell2.2.2.2.2.2.1]; exact Set.mem_iUnion.mpr ⟨i₀, hsi⟩)
      rcases hs_bdry with ⟨f_b, hf_b, hsf⟩
      have hlen : 0 < (M₂_ext.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length := by
        rw [hf_b.2]; decide
      obtain ⟨t_b, ht_filt⟩ := List.exists_mem_of_length_pos hlen
      rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
      have hf_sub' : f_b ⊆ zhTetFinset t_b := of_decide_eq_true hf_sub
      exact ⟨t_b, ht_mem, hsf.1, hsf.2.1, fun j hj => hsf.2.2 j (fun hjf => hj (hf_sub' hjf))⟩
    have hs_W : ι₂_ext s ∈ W₁₁.carrier := hM2_sub_W ⟨s, hs_M, rfl⟩
    refine (hClosedHom_W_iff hr2_pos hr2_lt_1 _ hs_W).mpr fun m => ?_
    have hs_exp : s = ∑ j : Fin M₂_ext.n, s j • Pi.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hval : (ι₂_ext s) (v_t0 m) =
        ∑ j : Fin M₂_ext.n, s j * (ι₂_ext (Pi.single j 1)) (v_t0 m) := by
      conv_lhs => rw [hs_exp]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hval]
    calc (1 - r₂) / 4
        = (∑ j : Fin M₂_ext.n, s j) * ((1 - r₂) / 4) := by rw [hsi.2.1, one_mul]
      _ = ∑ j : Fin M₂_ext.n, s j * ((1 - r₂) / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin M₂_ext.n, s j * (ι₂_ext (Pi.single j 1)) (v_t0 m) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hsj : s j = 0
            · simp [hsj]
            · have hj_in : j ∈ (Finset.univ.erase i₀).image v_r2₂ := by
                by_contra hn; exact hsj (hsi.2.2 j hn)
              rcases Finset.mem_image.mp hj_in with ⟨k, _, rfl⟩
              rw [hOuterShell2.2.2.2.1 k, hEmb_eval_vt0]
              have hk_mem : wtHomTetVert r₂ k ∈ wtClosedHomTet r₂ := by
                refine ⟨![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
                  BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] k, ?_, rfl⟩
                fin_cases k <;> simp [stdTetSet3, BraidClosure.mkR3]
              exact mul_le_mul_of_nonneg_left
                ((hClosedHom_iff hr2_pos _).mp hk_mem m) (hsi.1 _)

  have hClass1_clear : ∀ v : Fin K_keep.n, v ∉ V_mid →
      ι_keep (Pi.single v 1) ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 5 / 8} →
      (∀ q₀ ∈ K₀.tets, emb v ∈ tetFinset q₀ →
        ∃ q ∈ K_keep.tets, q₀ = (emb q.1, emb q.2.1, emb q.2.2.1, emb q.2.2.2)) ∧
      Disjoint (K₀.baseMap '' K₀.closedStar (emb v)) S_mid₂ := by
    intro v hv_not_mid hv_not_58
    obtain ⟨q_v, hq_v, hv_in_qv⟩ := hKeep_vcov v
    have hsingle_carr : Pi.single v 1 ∈ K_keep.carrier :=
      ⟨q_v, hq_v, hSingle_mem_simp v hv_in_qv⟩
    have hzv_M : ι_keep (Pi.single v 1) ∈ M₂_ext.carrier :=
      hSub_ιkeep_M2 ⟨Pi.single v 1, hsingle_carr, rfl⟩
    have hzv_W : ι₂_ext (ι_keep (Pi.single v 1)) ∈ W₁₁.carrier :=
      hM2_sub_W ⟨ι_keep (Pi.single v 1), hzv_M, rfl⟩
    have hzv_not_op :
        ι₂_ext (ι_keep (Pi.single v 1)) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
      have hmem_img : ι₂_ext (ι_keep (Pi.single v 1)) ∈
          ι₂_ext '' (ι_keep '' K_keep.carrier) :=
        ⟨ι_keep (Pi.single v 1), ⟨Pi.single v 1, hsingle_carr, rfl⟩, rfl⟩
      rw [hImg_Kkeep] at hmem_img
      exact hmem_img.2
    have hzv_not_cl :
        ι₂_ext (ι_keep (Pi.single v 1)) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
      rintro ⟨u, hu_cl, hEq⟩
      have hu_not_op : u ∉ wtOpenHomTet r_mid :=
        fun hop => hzv_not_op ⟨u, hop, hEq⟩
      exact hv_not_mid ((hVmid_iff v).mpr ⟨u, ⟨hu_cl, hu_not_op⟩, hEq⟩)
    have hSimpDist : ∀ {q₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n},
        q₀ ∈ K₀.tets → emb v ∈ tetFinset q₀ →
        ∀ w₀ ∈ simplexCarrier K₀.n (tetFinset q₀),
          ‖K₀.baseMap w₀ - K₀.baseVert (emb v)‖ ≤ δ_mesh := by
      intro q₀ hq₀ hv_q₀ w₀ hw₀
      have hsum_eq : K₀.baseMap w₀ - K₀.baseVert (emb v) =
          ∑ u : Fin K₀.n, w₀ u • (K₀.baseVert u - K₀.baseVert (emb v)) := by
        dsimp [ZHLoopMan3.baseMap]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₀.2.1, one_smul]
      rw [hsum_eq]
      calc ‖∑ u : Fin K₀.n, w₀ u • (K₀.baseVert u - K₀.baseVert (emb v))‖
          ≤ ∑ u : Fin K₀.n, ‖w₀ u • (K₀.baseVert u - K₀.baseVert (emb v))‖ := norm_sum_le _ _
        _ = ∑ u : Fin K₀.n, w₀ u * ‖K₀.baseVert u - K₀.baseVert (emb v)‖ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀.1 u)]
        _ ≤ ∑ u : Fin K₀.n, w₀ u * δ_mesh := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hwu : w₀ u = 0
              · simp [hwu]
              · have hu_q₀ : u ∈ tetFinset q₀ := by
                  by_contra hn; exact hwu (hw₀.2.2 u hn)
                exact mul_le_mul_of_nonneg_left
                  (le_of_lt (hK0_mesh q₀ hq₀ u hu_q₀ (emb v) hv_q₀)) (hw₀.1 u)
        _ = (∑ u : Fin K₀.n, w₀ u) * δ_mesh := (Finset.sum_mul _ _ _).symm
        _ = δ_mesh := by rw [hw₀.2.1, one_mul]
    refine ⟨?_, ?_⟩
    · intro q₀ hq₀ hv_q₀
      have hq₀_pre : q₀ ∈ K_keep_pre := by
        rw [hKeepPre_iff]
        refine ⟨hq₀, ?_, ?_⟩
        · intro hSub
          have hmem_v : Pi.single (emb v) (1 : ℝ) ∈ simplexCarrier K₀.n (tetFinset q₀) :=
            hSingle_mem_simp (emb v) hv_q₀
          have hz_in : ι₂_ext (ι_keep (Pi.single v 1)) ∈
              ι₂_ext '' (K₀.baseMap '' simplexCarrier K₀.n (tetFinset q₀)) := by
            rw [hιkeep_single, ← hBaseMap_single]
            exact ⟨K₀.baseMap (Pi.single (emb v) 1), ⟨_, hmem_v, rfl⟩, rfl⟩
          exact hzv_not_cl (hSub hz_in)
        · intro hb_in
          have hb_simp : simpBarycenter K₀.n (tetFinset q₀) ∈
              simplexCarrier K₀.n (tetFinset q₀) := by
            have hcard := hK0_card4 q₀ hq₀
            refine ⟨fun i => ?_, ?_, fun i hi => by simp [simpBarycenter, hi]⟩
            · dsimp [simpBarycenter]
              split_ifs
              · rw [hcard]; norm_num
              · norm_num
            · dsimp [simpBarycenter]
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard]
              norm_num
          have hdist_le :
              ‖K₀.baseMap (simpBarycenter K₀.n (tetFinset q₀)) - ι_keep (Pi.single v 1)‖ ≤ δ_mesh := by
            rw [hιkeep_single]
            exact hSimpDist hq₀ hv_q₀ _ hb_simp
          have hzv_not_lt58 :
              ι_keep (Pi.single v 1) ∉ E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 5 / 8} := by
            rintro ⟨u, ⟨hu1, hu2⟩, hEq⟩
            exact hv_not_58 ⟨u, ⟨hu1, le_of_lt hu2⟩, hEq⟩
          have hb_le12 :
              K₀.baseMap (simpBarycenter K₀.n (tetFinset q₀)) ∈
                E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| ≤ 1 / 2} := by
            rcases hb_in with ⟨u, ⟨hu1, hu2⟩, hEq⟩
            exact ⟨u, ⟨hu1, le_of_lt hu2⟩, hEq⟩
          have hsep := hSep_58_12 (ι_keep (Pi.single v 1)) ⟨hzv_M, hzv_not_lt58⟩ _ hb_le12
          rw [norm_sub_rev] at hdist_le
          linarith
      exact ⟨mkKeepTet ⟨q₀, hq₀_pre⟩,
        List.mem_map.mpr ⟨⟨q₀, hq₀_pre⟩, List.mem_attach _ _, rfl⟩,
        (hMkKeep_emb ⟨q₀, hq₀_pre⟩).symm⟩
    · have hnot_all : ¬ ∀ m : Fin 4, (1 - r_mid) / 4 ≤ (ι₂_ext (ι_keep (Pi.single v 1))) (v_t0 m) :=
        fun hall => hzv_not_cl ((hClosedHom_W_iff hrmid_pos hrmid_lt_1 _ hzv_W).mpr hall)
      push_neg at hnot_all
      obtain ⟨m_star, hm_star_lt⟩ := hnot_all
      rw [Set.disjoint_left]
      rintro _ ⟨w₀, ⟨q₀, hq₀, hv_q₀, hw₀_simp⟩, rfl⟩ hs_mid
      have hdist_M : ‖K₀.baseMap w₀ - ι_keep (Pi.single v 1)‖ ≤ δ_mesh := by
        rw [hιkeep_single]
        exact hSimpDist hq₀ hv_q₀ w₀ hw₀_simp
      have hdist_W :
          ‖ι₂_ext (K₀.baseMap w₀) - ι₂_ext (ι_keep (Pi.single v 1))‖ ≤ (r_mid - r₂) / 64 := by
        calc ‖ι₂_ext (K₀.baseMap w₀) - ι₂_ext (ι_keep (Pi.single v 1))‖
            ≤ C_ι * ‖K₀.baseMap w₀ - ι_keep (Pi.single v 1)‖ := hι2_lip _ _
          _ ≤ C_ι * δ_mesh := mul_le_mul_of_nonneg_left hdist_M (le_of_lt hC_ι_pos)
          _ ≤ (r_mid - r₂) / 64 := hδ_r2
      have hcoord_diff :
          |(ι₂_ext (K₀.baseMap w₀)) (v_t0 m_star) -
            (ι₂_ext (ι_keep (Pi.single v 1))) (v_t0 m_star)| ≤ (r_mid - r₂) / 64 := by
        refine le_trans ?_ hdist_W
        simpa [Real.norm_eq_abs] using
          norm_le_pi_norm (ι₂_ext (K₀.baseMap w₀) - ι₂_ext (ι_keep (Pi.single v 1))) (v_t0 m_star)
      have hs_r2 : ι₂_ext (K₀.baseMap w₀) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂ :=
        hSmid2_in_r2 ⟨K₀.baseMap w₀, hs_mid, rfl⟩
      rcases hs_r2 with ⟨u_s, hu_s, hu_s_eq⟩
      have hm_ge : (1 - r₂) / 4 ≤ (ι₂_ext (K₀.baseMap w₀)) (v_t0 m_star) := by
        rw [← hu_s_eq, hEmb_eval_vt0]
        exact (hClosedHom_iff hr2_pos u_s).mp hu_s m_star
      linarith [(abs_le.mp hcoord_diff).2]

  obtain ⟨L_keep, f_neg_keep, f_pos_keep,
      U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂, A_fn_keep, A_fp_keep,
      hSat_Sout, hLkeep_spec,
      hf_neg_card, hf_neg_tet, hU_neg_mem, hU_neg_det, hf_neg_img, hA_fn_keep,
      hf_pos_card, hf_pos_tet, hU_pos_mem, hU_pos_det, hf_pos_img, hA_fp_keep⟩ :=
    mhe_cap_stars_and_lid_faces
      W₁₁ M₂_ext K_keep t₀ ι₂_ext T_mer S_mid₂ E_Δ r₂ r₃ r_mid α_gap d_buf δ_mesh
      cells_E' K₀ emb ι_keep V_mid
      hδ_pos hδ_dbuf hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext
      hEΔ_cont hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim hPrep hRefData_keep
      hEmb_inj hKeep_vcov hKeepTet_in_K0 hιkeep_eq_push
      hInj_ιkeep hSub_ιkeep_Rexc hCap_in_keep hClass1_clear

  exact ⟨K_keep, ι_keep, V_mid, topTris, L_keep, f_neg_keep, f_pos_keep,
    U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂, A_fn_keep, A_fp_keep,
    hKeep_ne, hKeep_nodup, hKeep_card4, hKeep_vcov, hKeep_ori,
    hInj_ιkeep, hSub_ιkeep_Rexc, hImg_Kkeep,
    hNear_rmid, hVmid_iff, hSub_rmid_Vmid, hInj_pos_Vmid, hPos_Vmid,
    hInj_topTris, hTopTris_spec, hRidge_spec,
    hSat_Sout, hLkeep_spec,
    hf_neg_card, hf_neg_tet, hU_neg_mem, hU_neg_det, hf_neg_img, hA_fn_keep,
    hf_pos_card, hf_pos_tet, hU_pos_mem, hU_pos_det, hf_pos_img, hA_fp_keep⟩


theorem mfg_shell12_dets_and_freudenthal_bijection : ∀ (r₂ r'_3 r_mid : ℝ) (N_keep : ℕ) (pos_V : Fin N_keep → R3),
      0 < r₂ → r₂ < r'_3 → r'_3 < r_mid → r_mid < 1 →
      let pos_graft := mfgPosGraft r₂ r'_3 r_mid pos_V
      let graftMap := Fintype.linearCombination ℝ pos_graft
      let shell12Tets := mfgShell12Tets N_keep
      let shell12Carrier : Set (Fin (N_keep + 12) → ℝ) :=
        {w | ∃ t ∈ shell12Tets, w ∈ zhSimplexCarrier (N_keep + 12) (zhTetFinset t)}
      (shell12Tets.map zhTetFinset).Nodup ∧
      (∀ j : Fin 4, ∃ t ∈ shell12Tets, mfgVr3Vert N_keep j ∈ zhTetFinset t) ∧
      (∀ j : Fin 4, ∃ t ∈ shell12Tets, mfgVr2Vert N_keep j ∈ zhTetFinset t) ∧
      (∀ t ∈ shell12Tets, ∀ v ∈ zhTetFinset t,
        (∃ j : Fin 4, v = mfgVr3Vert N_keep j) ∨ (∃ j : Fin 4, v = mfgVr2Vert N_keep j)) ∧
      (∀ t ∈ shell12Tets,
        0 < det3Vec (pos_graft t.2.1 - pos_graft t.1)
              (pos_graft t.2.2.1 - pos_graft t.1) (pos_graft t.2.2.2 - pos_graft t.1)) ∧
      Set.InjOn graftMap shell12Carrier ∧
      graftMap '' shell12Carrier = wtClosedHomTet r'_3 \ wtOpenHomTet r₂ :=
by
  intro r₂ r'_3 r_mid N_keep pos_V hr₂ hr'_3 _hr_mid _hr_mid1 pos_graft graftMap shell12Tets shell12Carrier
  have hr3' : 0 < r'_3 := lt_trans hr₂ hr'_3
  have hdiff : 0 < r'_3 - r₂ := sub_pos.mpr hr'_3
  have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂
  have hr3'_ne : r'_3 ≠ 0 := ne_of_gt hr3'
  have hdiff_ne : r'_3 - r₂ ≠ 0 := ne_of_gt hdiff
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ j : Fin 3, P j := by
    intro P h0 h1 h2 j; fin_cases j <;> assumption

  let vr3 : Fin 4 → Fin 8 := fun j => ⟨j.val, by omega⟩
  let vr2 : Fin 4 → Fin 8 := fun j => ⟨4 + j.val, by omega⟩
  let tets8 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
    wtShell12Pattern.map (mfgShellPatTet vr2 vr3)
  let inTetB : (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Fin 8 → Bool :=
    fun t v => (v == t.1) || (v == t.2.1) || (v == t.2.2.1) || (v == t.2.2.2)
  let inStairB : Fin 4 → Fin 4 → Fin 8 → Bool :=
    fun j₀ m v =>
      if h4 : v.val < 4 then
        let k : Fin 4 := ⟨v.val, h4⟩
        decide (k ≤ m ∧ k ≠ j₀)
      else
        let k : Fin 4 := ⟨v.val - 4, by omega⟩
        decide (m ≤ k ∧ k ≠ j₀)
  let stairSupp : Fin 4 → Fin 4 → Finset (Fin 8) :=
    fun j₀ m => Finset.univ.filter (fun v => inStairB j₀ m v = true)
  let carrier8 : Set (Fin 8 → ℝ) :=
    {z | ∃ t ∈ tets8, z ∈ zhSimplexCarrier 8 (zhTetFinset t)}
  let stairCarrier8 : Set (Fin 8 → ℝ) :=
    {z | ∃ j₀ m : Fin 4, z ∈ zhSimplexCarrier 8 (stairSupp j₀ m)}

  have hInTet_iff : ∀ (t : Fin 8 × Fin 8 × Fin 8 × Fin 8) (v : Fin 8),
      v ∈ zhTetFinset t ↔ inTetB t v = true := by
    intro t v
    simp only [zhTetFinset, inTetB, Finset.mem_insert, Finset.mem_singleton,
      Bool.or_eq_true, beq_iff_eq, or_assoc]

  let maskOf : Finset (Fin 8) → List Bool :=
    fun s => (List.finRange 8).map (fun v => decide (v ∈ s))
  let tetMask : (Fin 8 × Fin 8 × Fin 8 × Fin 8) → List Bool :=
    fun t => (List.finRange 8).map (inTetB t)
  have hMask_eq : (tets8.map zhTetFinset).map maskOf = tets8.map tetMask := by
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    dsimp only [Function.comp_apply, maskOf, tetMask]
    refine List.map_congr_left fun v _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hInTet_iff t v
  have hTetMask_nodup : (tets8.map tetMask).Nodup := by decide
  have hNodup8 : (tets8.map zhTetFinset).Nodup := by
    rw [← hMask_eq] at hTetMask_nodup
    exact List.Nodup.of_map maskOf hTetMask_nodup

  have hCov3_b : ((List.finRange 4).all (fun j => tets8.any (fun t => inTetB t (vr3 j)))) = true := by
    decide
  have hCov3_8 : ∀ j : Fin 4, ∃ t ∈ tets8, vr3 j ∈ zhTetFinset t := by
    intro j
    have hj := List.all_eq_true.mp hCov3_b j (List.mem_finRange j)
    obtain ⟨t, ht, htb⟩ := List.any_eq_true.mp hj
    exact ⟨t, ht, (hInTet_iff t (vr3 j)).mpr htb⟩

  have hCov2_b : ((List.finRange 4).all (fun j => tets8.any (fun t => inTetB t (vr2 j)))) = true := by
    decide
  have hCov2_8 : ∀ j : Fin 4, ∃ t ∈ tets8, vr2 j ∈ zhTetFinset t := by
    intro j
    have hj := List.all_eq_true.mp hCov2_b j (List.mem_finRange j)
    obtain ⟨t, ht, htb⟩ := List.any_eq_true.mp hj
    exact ⟨t, ht, (hInTet_iff t (vr2 j)).mpr htb⟩

  have hSub_fwd_b : ((List.finRange 4).all (fun j₀ => (List.finRange 4).all (fun m =>
      tets8.any (fun t => (List.finRange 8).all (fun v =>
        !(inStairB j₀ m v) || inTetB t v))))) = true := by
    decide
  have hStair_to_tet : ∀ j₀ m : Fin 4, ∃ t ∈ tets8, stairSupp j₀ m ⊆ zhTetFinset t := by
    intro j₀ m
    have h1 := List.all_eq_true.mp hSub_fwd_b j₀ (List.mem_finRange j₀)
    have h2 := List.all_eq_true.mp h1 m (List.mem_finRange m)
    obtain ⟨t, ht, h3⟩ := List.any_eq_true.mp h2
    refine ⟨t, ht, fun v hv => ?_⟩
    have hv_st : inStairB j₀ m v = true := (Finset.mem_filter.mp hv).2
    have hv_or := List.all_eq_true.mp h3 v (List.mem_finRange v)
    rw [hv_st] at hv_or
    simpa [hInTet_iff] using hv_or

  have hSub_rev_b : (tets8.all (fun t => (List.finRange 4).any (fun j₀ => (List.finRange 4).any (fun m =>
      (List.finRange 8).all (fun v => !(inTetB t v) || inStairB j₀ m v))))) = true := by
    decide
  have hTet_to_stair : ∀ t ∈ tets8, ∃ j₀ m : Fin 4, zhTetFinset t ⊆ stairSupp j₀ m := by
    intro t ht
    have h1 := List.all_eq_true.mp hSub_rev_b t ht
    obtain ⟨j₀, _, h2⟩ := List.any_eq_true.mp h1
    obtain ⟨m, _, h3⟩ := List.any_eq_true.mp h2
    refine ⟨j₀, m, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩⟩
    have hv_tet : inTetB t v = true := (hInTet_iff t v).mp hv
    have hv_or := List.all_eq_true.mp h3 v (List.mem_finRange v)
    rw [hv_tet] at hv_or
    simpa using hv_or

  have hSimp_mono : ∀ {s₁ s₂ : Finset (Fin 8)}, s₁ ⊆ s₂ →
      zhSimplexCarrier 8 s₁ ⊆ zhSimplexCarrier 8 s₂ := by
    intro s₁ s₂ hsub z hz
    exact ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h => hi (hsub h))⟩

  have hCarrier8_eq : carrier8 = stairCarrier8 := by
    ext z
    constructor
    · rintro ⟨t, ht, hz⟩
      obtain ⟨j₀, m, hsub⟩ := hTet_to_stair t ht
      exact ⟨j₀, m, hSimp_mono hsub hz⟩
    · rintro ⟨j₀, m, hz⟩
      obtain ⟨t, ht, hsub⟩ := hStair_to_tet j₀ m
      exact ⟨t, ht, hSimp_mono hsub hz⟩

  let pos8 : Fin 8 → R3 := fun v =>
    if h4 : v.val < 4 then wtHomTetVert r'_3 ⟨v.val, h4⟩
    else wtHomTetVert r₂ ⟨v.val - 4, by omega⟩
  let homCoord : ℝ → Fin 4 → Fin 3 → ℝ := fun α j c =>
    (1 - α) / 4 + if j.val = c.val + 1 then α else 0
  have hHom_coord : ∀ (α : ℝ) (j : Fin 4) (c : Fin 3),
      wtHomTetVert α j c = homCoord α j c := by
    intro α j c
    fin_cases j <;> fin_cases c <;>
      simp [wtHomTetVert, wtBary3, homCoord, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  let pos8Coord : Fin 8 → Fin 3 → ℝ := fun v c =>
    if h4 : v.val < 4 then homCoord r'_3 ⟨v.val, h4⟩ c
    else homCoord r₂ ⟨v.val - 4, by omega⟩ c
  have hPos8_coord : ∀ (v : Fin 8) (c : Fin 3), pos8 v c = pos8Coord v c := by
    intro v c
    dsimp only [pos8, pos8Coord]
    split_ifs <;> exact hHom_coord _ _ c
  have hDet_pos8 : ∀ (a b c d : Fin 8),
      det3Vec (pos8 b - pos8 a) (pos8 c - pos8 a) (pos8 d - pos8 a) =
        (pos8Coord b 0 - pos8Coord a 0) *
          ((pos8Coord c 1 - pos8Coord a 1) * (pos8Coord d 2 - pos8Coord a 2) -
           (pos8Coord c 2 - pos8Coord a 2) * (pos8Coord d 1 - pos8Coord a 1)) -
        (pos8Coord b 1 - pos8Coord a 1) *
          ((pos8Coord c 0 - pos8Coord a 0) * (pos8Coord d 2 - pos8Coord a 2) -
           (pos8Coord c 2 - pos8Coord a 2) * (pos8Coord d 0 - pos8Coord a 0)) +
        (pos8Coord b 2 - pos8Coord a 2) *
          ((pos8Coord c 0 - pos8Coord a 0) * (pos8Coord d 1 - pos8Coord a 1) -
           (pos8Coord c 1 - pos8Coord a 1) * (pos8Coord d 0 - pos8Coord a 0)) := by
    intro a b c d
    simp only [det3Vec, PiLp.sub_apply, hPos8_coord]

  have hDA_pos : 0 < (1 / 4 : ℝ) * r'_3 ^ 2 * (r'_3 - r₂) := by positivity
  have hDB_pos : 0 < (1 / 4 : ℝ) * r₂ * r'_3 * (r'_3 - r₂) := by positivity
  have hDC_pos : 0 < (1 / 4 : ℝ) * r₂ ^ 2 * (r'_3 - r₂) := by positivity
  have hDet8 : ∀ t ∈ tets8,
      0 < det3Vec (pos8 t.2.1 - pos8 t.1) (pos8 t.2.2.1 - pos8 t.1) (pos8 t.2.2.2 - pos8 t.1) := by
    intro t ht
    dsimp only [tets8, wtShell12Pattern, List.map, mfgShellPatTet, vr2, vr3] at ht
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply lt_of_lt_of_eq hDA_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDB_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDC_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDA_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDB_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDC_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDA_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDB_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDC_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDA_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDB_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring
    · apply lt_of_lt_of_eq hDC_pos; rw [hDet_pos8]; dsimp [pos8Coord, homCoord]; norm_num; ring

  let geom8 : (Fin 8 → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos8
  let bary4 : R3 → Fin 4 → ℝ := fun u k =>
    if k = 0 then 1 - u 0 - u 1 - u 2
    else if k = 1 then u 0
    else if k = 2 then u 1
    else u 2
  let baryMin : R3 → ℝ := fun u =>
    min (min (bary4 u 0) (bary4 u 1)) (min (bary4 u 2) (bary4 u 3))
  let pref5 : R3 → Fin 5 → ℝ := fun u i =>
    let μ := baryMin u
    let d0 := bary4 u 0 - μ
    let d1 := bary4 u 1 - μ
    let d2 := bary4 u 2 - μ
    let d3 := bary4 u 3 - μ
    if i = 0 then 0
    else if i = 1 then d0
    else if i = 2 then d0 + d1
    else if i = 3 then d0 + d1 + d2
    else d0 + d1 + d2 + d3
  let clampAB : ℝ → ℝ → ℝ → ℝ := fun A B x => min B (max A x)
  let psi8 : R3 → Fin 8 → ℝ := fun u v =>
    let P := pref5 u
    let r := P 4
    let C := r'_3 * (r - r₂) / (r'_3 - r₂)
    if h4 : v.val < 4 then
      let k : Fin 4 := ⟨v.val, h4⟩
      (r'_3)⁻¹ * max (0 : ℝ) (min C (P k.succ) - max (0 : ℝ) (P k.castSucc))
    else
      let k : Fin 4 := ⟨v.val - 4, by omega⟩
      r₂⁻¹ * max (0 : ℝ) (min r (P k.succ) - max C (P k.castSucc))

  have hLe_baryMin : ∀ (u : R3) (c : ℝ), c ≤ baryMin u ↔ ∀ k : Fin 4, c ≤ bary4 u k := by
    intro u c
    simp only [baryMin, le_min_iff]
    constructor
    · intro h k; fin_cases k <;> tauto
    · intro h; exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩

  have hLt_baryMin : ∀ (u : R3) (c : ℝ), c < baryMin u ↔ ∀ k : Fin 4, c < bary4 u k := by
    intro u c
    simp only [baryMin, lt_min_iff]
    constructor
    · intro h k; fin_cases k <;> tauto
    · intro h; exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩

  have hBaryMin_le : ∀ (u : R3) (k : Fin 4), baryMin u ≤ bary4 u k :=
    fun u k => (hLe_baryMin u (baryMin u)).mp le_rfl k

  have hExists_baryMin : ∀ u : R3, ∃ j₀ : Fin 4, bary4 u j₀ = baryMin u := by
    intro u
    dsimp only [baryMin]
    rcases min_choice (min (bary4 u 0) (bary4 u 1)) (min (bary4 u 2) (bary4 u 3)) with hL | hR
    · rw [hL]
      rcases min_choice (bary4 u 0) (bary4 u 1) with h0 | h1
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, h1.symm⟩
    · rw [hR]
      rcases min_choice (bary4 u 2) (bary4 u 3) with h2 | h3
      · exact ⟨2, h2.symm⟩
      · exact ⟨3, h3.symm⟩

  have hBary4_inj : ∀ u₁ u₂ : R3, (∀ k : Fin 4, bary4 u₁ k = bary4 u₂ k) → u₁ = u₂ := by
    intro u₁ u₂ h
    ext i
    fin_cases i
    · simpa [bary4] using h 1
    · simpa [bary4] using h 2
    · simpa [bary4] using h 3

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ (1 - α) / 4 ≤ baryMin u := by
    intro α hα u
    rw [hLe_baryMin]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ k
      fin_cases k <;>
        simp [bary4, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      simp [bary4] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α ≤ 1
        rw [← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ (1 - α) / 4 < baryMin u := by
    intro α hα u
    rw [hLt_baryMin]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ k
      fin_cases k <;>
        simp [bary4, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      simp [bary4] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α < 1
        rw [← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hCollar_iff : ∀ u : R3,
      u ∈ wtClosedHomTet r'_3 \ wtOpenHomTet r₂ ↔
        (1 - r'_3) / 4 ≤ baryMin u ∧ baryMin u ≤ (1 - r₂) / 4 := by
    intro u
    change (u ∈ wtClosedHomTet r'_3 ∧ u ∉ wtOpenHomTet r₂) ↔ _
    rw [hClosedHom_iff hr3', hOpenHom_iff hr₂, not_lt]

  have hPref_0 : ∀ u : R3, pref5 u 0 = 0 := fun _ => rfl
  have hPref_4 : ∀ u : R3, pref5 u 4 = 1 - 4 * baryMin u := by
    intro u; simp [pref5, bary4]; ring
  have hPref_diff : ∀ (u : R3) (k : Fin 4),
      pref5 u k.succ - pref5 u k.castSucc = bary4 u k - baryMin u := by
    intro u k; fin_cases k <;> simp [pref5, bary4]
  have hPref_mono : ∀ u : R3, Monotone (pref5 u) := by
    intro u
    refine Fin.monotone_iff_le_succ.mpr fun k => ?_
    have hd := hPref_diff u k
    have hb := hBaryMin_le u k
    linarith
  have hPref_nonneg : ∀ (u : R3) (i : Fin 5), 0 ≤ pref5 u i := by
    intro u i
    rw [← hPref_0 u]
    exact hPref_mono u (Fin.zero_le i)
  have hPref_le4 : ∀ (u : R3) (i : Fin 5), pref5 u i ≤ pref5 u 4 := by
    intro u i
    exact hPref_mono u (Fin.le_last i)

  have hClamp_seg : ∀ {A B p q : ℝ}, A ≤ B → p ≤ q →
      max (0 : ℝ) (min B q - max A p) = clampAB A B q - clampAB A B p := by
    intro A B p q hAB hpq
    dsimp only [clampAB]
    rcases le_total q A with hqA | hAq
    · have hpA : p ≤ A := le_trans hpq hqA
      rw [max_eq_left hqA, max_eq_left hpA, min_eq_right hAB, sub_self,
          min_eq_right (le_trans hqA hAB), max_eq_left (by linarith)]
    · rcases le_total B p with hBp | hpB
      · have hBq : B ≤ q := le_trans hBp hpq
        rw [max_eq_right hAq, min_eq_left hBq, max_eq_right (le_trans hAB hBp),
            min_eq_left hBp, sub_self, max_eq_left (by linarith)]
      · rw [max_eq_right hAq, min_eq_right (max_le hAB hpB),
            max_eq_right (sub_nonneg.mpr (le_min (max_le hAB hpB) (max_le hAq hpq)))]

  have hClamp_part : ∀ {C r x : ℝ}, 0 ≤ C → C ≤ r → 0 ≤ x → x ≤ r →
      clampAB 0 C x + clampAB C r x = C + x := by
    intro C r x _h0C hCr h0x hxr
    dsimp only [clampAB]
    rw [max_eq_right h0x, min_eq_right (max_le hCr hxr), min_add_max]

  have hTele5 : ∀ g : Fin 5 → ℝ,
      (∑ k : Fin 4, (g k.succ - g k.castSucc)) = g 4 - g 0 := by
    intro g; rw [Fin.sum_univ_four]; dsimp; ring

  have hSum8 : ∀ f : Fin 8 → ℝ,
      (∑ v : Fin 8, f v) = (∑ k : Fin 4, f (vr3 k)) + (∑ k : Fin 4, f (vr2 k)) := by
    intro f
    rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp [vr3, vr2]
    ring

  have hHomBary : ∀ (α : ℝ) (k q : Fin 4),
      bary4 (wtHomTetVert α k) q = (1 - α) / 4 + if k = q then α else 0 := by
    intro α k q
    fin_cases k <;> fin_cases q <;>
      simp [bary4, wtHomTetVert, wtBary3, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hGeom8_bary : ∀ (z : Fin 8 → ℝ),
      (∑ v : Fin 8, z v) = 1 →
      let S₃ := ∑ k : Fin 4, z (vr3 k)
      let S₂ := ∑ k : Fin 4, z (vr2 k)
      let R := r'_3 * S₃ + r₂ * S₂
      ∀ q : Fin 4,
        bary4 (geom8 z) q = (1 - R) / 4 + r'_3 * z (vr3 q) + r₂ * z (vr2 q) := by
    intro z hz_sum S₃ S₂ R q
    have hS32 : S₃ + S₂ = 1 := by
      dsimp only [S₃, S₂]; rw [← hSum8 z]; exact hz_sum
    have hc : ∀ c : Fin 3, (geom8 z) c = ∑ v : Fin 8, z v * (pos8 v c) := by
      intro c
      dsimp only [geom8]
      rw [Fintype.linearCombination_apply]
      change (∑ v : Fin 8, z v • pos8 v).ofLp c = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    have hcomb : bary4 (geom8 z) q = ∑ v : Fin 8, z v * bary4 (pos8 v) q := by
      fin_cases q
      · simp only [bary4]
        rw [hc 0, hc 1, hc 2]
        calc 1 - (∑ v, z v * pos8 v 0) - (∑ v, z v * pos8 v 1) - (∑ v, z v * pos8 v 2)
            = (∑ v, z v) - (∑ v, z v * pos8 v 0) - (∑ v, z v * pos8 v 1) - (∑ v, z v * pos8 v 2) := by
                rw [hz_sum]
          _ = ∑ v, (z v - z v * pos8 v 0 - z v * pos8 v 1 - z v * pos8 v 2) := by
                simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          _ = ∑ v, z v * (1 - pos8 v 0 - pos8 v 1 - pos8 v 2) :=
                Finset.sum_congr rfl fun v _ => by ring
      · simpa [bary4] using hc 0
      · simpa [bary4] using hc 1
      · simpa [bary4] using hc 2
    rw [hcomb, hSum8]
    have hp3 : ∀ k : Fin 4, pos8 (vr3 k) = wtHomTetVert r'_3 k := by
      intro k
      dsimp only [pos8, vr3]
      rw [dif_pos k.isLt]
    have hp2 : ∀ k : Fin 4, pos8 (vr2 k) = wtHomTetVert r₂ k := by
      intro k
      dsimp only [pos8, vr2]
      have hn4 : ¬ (4 + k.val < 4) := by omega
      rw [dif_neg hn4]
      congr 1; ext; dsimp; omega
    have hsum3 : (∑ k : Fin 4, z (vr3 k) * bary4 (pos8 (vr3 k)) q) =
        S₃ * ((1 - r'_3) / 4) + r'_3 * z (vr3 q) := by
      calc ∑ k : Fin 4, z (vr3 k) * bary4 (pos8 (vr3 k)) q
          = ∑ k : Fin 4, (z (vr3 k) * ((1 - r'_3) / 4) +
              if k = q then r'_3 * z (vr3 k) else 0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hp3 k, hHomBary]
              split_ifs <;> ring
        _ = S₃ * ((1 - r'_3) / 4) + r'_3 * z (vr3 q) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              simp [S₃, Finset.sum_ite_eq']
    have hsum2 : (∑ k : Fin 4, z (vr2 k) * bary4 (pos8 (vr2 k)) q) =
        S₂ * ((1 - r₂) / 4) + r₂ * z (vr2 q) := by
      calc ∑ k : Fin 4, z (vr2 k) * bary4 (pos8 (vr2 k)) q
          = ∑ k : Fin 4, (z (vr2 k) * ((1 - r₂) / 4) +
              if k = q then r₂ * z (vr2 k) else 0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hp2 k, hHomBary]
              split_ifs <;> ring
        _ = S₂ * ((1 - r₂) / 4) + r₂ * z (vr2 q) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              simp [S₂, Finset.sum_ite_eq']
    rw [hsum3, hsum2]
    dsimp only [R]
    linarith

  have hPsi_vr3 : ∀ (u : R3) (k : Fin 4),
      psi8 u (vr3 k) =
        (r'_3)⁻¹ * max (0 : ℝ)
          (min (r'_3 * (pref5 u 4 - r₂) / (r'_3 - r₂)) (pref5 u k.succ) -
            max (0 : ℝ) (pref5 u k.castSucc)) := by
    intro u k
    dsimp only [psi8, vr3]
    rw [dif_pos k.isLt]

  have hPsi_vr2 : ∀ (u : R3) (k : Fin 4),
      psi8 u (vr2 k) =
        r₂⁻¹ * max (0 : ℝ)
          (min (pref5 u 4) (pref5 u k.succ) -
            max (r'_3 * (pref5 u 4 - r₂) / (r'_3 - r₂)) (pref5 u k.castSucc)) := by
    intro u k
    dsimp only [psi8, vr2]
    have hn4 : ¬ (4 + k.val < 4) := by omega
    rw [dif_neg hn4]
    have hk_eq : (⟨4 + k.val - 4, by omega⟩ : Fin 4) = k := by ext; dsimp; omega
    rw [hk_eq]

  have hStair_vr3 : ∀ (j₀ m k : Fin 4), vr3 k ∈ stairSupp j₀ m ↔ k ≤ m ∧ k ≠ j₀ := by
    intro j₀ m k
    simp only [stairSupp, Finset.mem_filter, Finset.mem_univ, true_and, inStairB, vr3,
      k.isLt, ↓reduceDIte, Fin.eta, decide_eq_true_eq]

  have hStair_vr2 : ∀ (j₀ m k : Fin 4), vr2 k ∈ stairSupp j₀ m ↔ m ≤ k ∧ k ≠ j₀ := by
    intro j₀ m k
    have hn4 : ¬ (4 + k.val < 4) := by omega
    have hk_eq : (⟨4 + k.val - 4, by omega⟩ : Fin 4) = k := by ext; dsimp; omega
    simp only [stairSupp, Finset.mem_filter, Finset.mem_univ, true_and, inStairB, vr2,
      hn4, ↓reduceDIte, hk_eq, decide_eq_true_eq]

  have hRightInv : ∀ u ∈ wtClosedHomTet r'_3 \ wtOpenHomTet r₂,
      psi8 u ∈ stairCarrier8 ∧ geom8 (psi8 u) = u := by
    intro u hu
    obtain ⟨hμ_lo, hμ_hi⟩ := (hCollar_iff u).mp hu
    let P := pref5 u
    let r := P 4
    let C := r'_3 * (r - r₂) / (r'_3 - r₂)
    have hr_eq : r = 1 - 4 * baryMin u := hPref_4 u
    have hr_lo : r₂ ≤ r := by linarith
    have hr_hi : r ≤ r'_3 := by linarith
    have h0C : 0 ≤ C :=
      div_nonneg (mul_nonneg (le_of_lt hr3') (by linarith)) (le_of_lt hdiff)
    have hr_sub_C : r - C = r₂ * (r'_3 - r) / (r'_3 - r₂) := by
      dsimp only [C]; field_simp [hdiff_ne]; ring
    have hCr : C ≤ r := by
      have hnn : 0 ≤ r - C := by
        rw [hr_sub_C]
        exact div_nonneg (mul_nonneg (le_of_lt hr₂) (by linarith)) (le_of_lt hdiff)
      linarith
    have h0r : 0 ≤ r := le_trans (le_of_lt hr₂) hr_lo
    have hPsi_nn : ∀ v : Fin 8, 0 ≤ psi8 u v := by
      intro v
      dsimp only [psi8]
      split_ifs
      · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr3')) (le_max_left 0 _)
      · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr₂)) (le_max_left 0 _)
    have hS3 : (∑ k : Fin 4, psi8 u (vr3 k)) = (r - r₂) / (r'_3 - r₂) := by
      have hterm : ∀ k : Fin 4,
          psi8 u (vr3 k) = (r'_3)⁻¹ * (clampAB 0 C (P k.succ) - clampAB 0 C (P k.castSucc)) := by
        intro k
        rw [hPsi_vr3]
        change (r'_3)⁻¹ * max 0 (min C (P k.succ) - max 0 (P k.castSucc)) = _
        rw [hClamp_seg h0C (hPref_mono u (Fin.castSucc_le_succ k))]
      calc ∑ k : Fin 4, psi8 u (vr3 k)
          = ∑ k : Fin 4, (r'_3)⁻¹ * (clampAB 0 C (P k.succ) - clampAB 0 C (P k.castSucc)) :=
              Finset.sum_congr rfl fun k _ => hterm k
        _ = (r'_3)⁻¹ * (clampAB 0 C (P 4) - clampAB 0 C (P 0)) := by
              rw [← Finset.mul_sum, hTele5 (fun i => clampAB 0 C (P i))]
        _ = (r'_3)⁻¹ * C := by
              dsimp only [clampAB, P]
              rw [hPref_0 u, max_self, min_eq_right h0C, sub_zero]
              change (r'_3)⁻¹ * min C (max 0 r) = _
              rw [max_eq_right h0r, min_eq_left hCr]
        _ = (r - r₂) / (r'_3 - r₂) := by
              dsimp only [C]; field_simp [hr3'_ne, hdiff_ne]
    have hS2 : (∑ k : Fin 4, psi8 u (vr2 k)) = (r'_3 - r) / (r'_3 - r₂) := by
      have hterm : ∀ k : Fin 4,
          psi8 u (vr2 k) = r₂⁻¹ * (clampAB C r (P k.succ) - clampAB C r (P k.castSucc)) := by
        intro k
        rw [hPsi_vr2]
        change r₂⁻¹ * max 0 (min r (P k.succ) - max C (P k.castSucc)) = _
        rw [hClamp_seg hCr (hPref_mono u (Fin.castSucc_le_succ k))]
      calc ∑ k : Fin 4, psi8 u (vr2 k)
          = ∑ k : Fin 4, r₂⁻¹ * (clampAB C r (P k.succ) - clampAB C r (P k.castSucc)) :=
              Finset.sum_congr rfl fun k _ => hterm k
        _ = r₂⁻¹ * (clampAB C r (P 4) - clampAB C r (P 0)) := by
              rw [← Finset.mul_sum, hTele5 (fun i => clampAB C r (P i))]
        _ = r₂⁻¹ * (r - C) := by
              dsimp only [clampAB, P]
              rw [hPref_0 u, max_eq_left h0C, min_eq_right hCr]
              change r₂⁻¹ * (min r (max C r) - C) = _
              rw [max_eq_right hCr, min_self]
        _ = (r'_3 - r) / (r'_3 - r₂) := by
              rw [hr_sub_C]; field_simp [hr₂_ne, hdiff_ne]
    have hPsi_sum : (∑ v : Fin 8, psi8 u v) = 1 := by
      rw [hSum8, hS3, hS2]
      field_simp [hdiff_ne]; ring
    have hRec : geom8 (psi8 u) = u := by
      apply hBary4_inj
      intro q
      rw [hGeom8_bary (psi8 u) hPsi_sum, hS3, hS2]
      have hR_eq : r'_3 * ((r - r₂) / (r'_3 - r₂)) + r₂ * ((r'_3 - r) / (r'_3 - r₂)) = r := by
        field_simp [hdiff_ne]; ring
      rw [hR_eq, hr_eq]
      have hq_comb : r'_3 * psi8 u (vr3 q) + r₂ * psi8 u (vr2 q) = bary4 u q - baryMin u := by
        rw [hPsi_vr3, hPsi_vr2]
        change r'_3 * ((r'_3)⁻¹ * max 0 (min C (P q.succ) - max 0 (P q.castSucc))) +
            r₂ * (r₂⁻¹ * max 0 (min r (P q.succ) - max C (P q.castSucc))) = _
        rw [mul_inv_cancel_left₀ hr3'_ne, mul_inv_cancel_left₀ hr₂_ne,
            hClamp_seg h0C (hPref_mono u (Fin.castSucc_le_succ q)),
            hClamp_seg hCr (hPref_mono u (Fin.castSucc_le_succ q))]
        have hpart_succ := hClamp_part h0C hCr (hPref_nonneg u q.succ) (hPref_le4 u q.succ)
        have hpart_cast := hClamp_part h0C hCr (hPref_nonneg u q.castSucc) (hPref_le4 u q.castSucc)
        have hdiff_q := hPref_diff u q
        linarith
      linarith
    obtain ⟨j₀, hj₀⟩ := hExists_baryMin u
    have hPj₀ : P j₀.succ = P j₀.castSucc := by
      have hd := hPref_diff u j₀
      dsimp only [P]; linarith
    have hex_m : ∃ m : Fin 4, P m.castSucc ≤ C ∧ C ≤ P m.succ := by
      by_cases h1 : C ≤ P 1
      · exact ⟨0, by dsimp only [P]; rw [show (0 : Fin 4).castSucc = 0 from rfl, hPref_0 u]; exact h0C, h1⟩
      · by_cases h2 : C ≤ P 2
        · exact ⟨1, le_of_not_ge h1, h2⟩
        · by_cases h3 : C ≤ P 3
          · exact ⟨2, le_of_not_ge h2, h3⟩
          · exact ⟨3, le_of_not_ge h3, hCr⟩
    obtain ⟨m, hm_lo, hm_hi⟩ := hex_m
    refine ⟨⟨j₀, m, hPsi_nn, hPsi_sum, fun v hv_not => ?_⟩, hRec⟩
    by_cases h4 : v.val < 4
    · let k : Fin 4 := ⟨v.val, h4⟩
      have hv_eq : v = vr3 k := by ext; rfl
      rw [hv_eq] at hv_not ⊢
      have hnk : ¬ (k ≤ m ∧ k ≠ j₀) := mt (hStair_vr3 j₀ m k).mpr hv_not
      rw [hPsi_vr3]
      change (r'_3)⁻¹ * max 0 (min C (P k.succ) - max 0 (P k.castSucc)) = 0
      have hle0 : min C (P k.succ) - max 0 (P k.castSucc) ≤ 0 := by
        by_cases hkj : k = j₀
        · subst hkj
          have h1 : min C (P k.succ) ≤ P k.succ := min_le_right _ _
          have h2 : P k.castSucc ≤ max 0 (P k.castSucc) := le_max_right _ _
          linarith
        · have hmk : m < k := lt_of_not_ge (fun hle => hnk ⟨hle, hkj⟩)
          have hms_le : m.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hmk
          have hPm_le : P m.succ ≤ P k.castSucc := hPref_mono u hms_le
          have h1 : min C (P k.succ) ≤ C := min_le_left _ _
          have h2 : P k.castSucc ≤ max 0 (P k.castSucc) := le_max_right _ _
          linarith
      rw [max_eq_left hle0, mul_zero]
    · let k : Fin 4 := ⟨v.val - 4, by omega⟩
      have hv_eq : v = vr2 k := by ext; dsimp [vr2, k]; omega
      rw [hv_eq] at hv_not ⊢
      have hnk : ¬ (m ≤ k ∧ k ≠ j₀) := mt (hStair_vr2 j₀ m k).mpr hv_not
      rw [hPsi_vr2]
      change r₂⁻¹ * max 0 (min r (P k.succ) - max C (P k.castSucc)) = 0
      have hle0 : min r (P k.succ) - max C (P k.castSucc) ≤ 0 := by
        by_cases hkj : k = j₀
        · subst hkj
          have h1 : min r (P k.succ) ≤ P k.succ := min_le_right _ _
          have h2 : P k.castSucc ≤ max C (P k.castSucc) := le_max_right _ _
          linarith
        · have hkm : k < m := lt_of_not_ge (fun hle => hnk ⟨hle, hkj⟩)
          have hks_le : k.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hkm
          have hPk_le : P k.succ ≤ P m.castSucc := hPref_mono u hks_le
          have h1 : min r (P k.succ) ≤ P k.succ := min_le_right _ _
          have h2 : C ≤ max C (P k.castSucc) := le_max_left _ _
          linarith
      rw [max_eq_left hle0, mul_zero]

  have hLeftInv : ∀ z ∈ stairCarrier8,
      geom8 z ∈ wtClosedHomTet r'_3 \ wtOpenHomTet r₂ ∧ psi8 (geom8 z) = z := by
    rintro z ⟨j₀, m, hz_nn, hz_sum, hz_supp⟩
    let z3 : Fin 4 → ℝ := fun k => z (vr3 k)
    let z2 : Fin 4 → ℝ := fun k => z (vr2 k)
    let S₃ : ℝ := ∑ k : Fin 4, z3 k
    let S₂ : ℝ := ∑ k : Fin 4, z2 k
    let R : ℝ := r'_3 * S₃ + r₂ * S₂
    let u : R3 := geom8 z
    have hz3_nn : ∀ k : Fin 4, 0 ≤ z3 k := fun k => hz_nn (vr3 k)
    have hz2_nn : ∀ k : Fin 4, 0 ≤ z2 k := fun k => hz_nn (vr2 k)
    have hS3_nn : 0 ≤ S₃ := Finset.sum_nonneg fun k _ => hz3_nn k
    have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun k _ => hz2_nn k
    have hS32 : S₃ + S₂ = 1 := by
      dsimp only [S₃, S₂, z3, z2]; rw [← hSum8 z]; exact hz_sum
    have hz3_j0 : z3 j₀ = 0 :=
      hz_supp (vr3 j₀) (fun h => ((hStair_vr3 j₀ m j₀).mp h).2 rfl)
    have hz2_j0 : z2 j₀ = 0 :=
      hz_supp (vr2 j₀) (fun h => ((hStair_vr2 j₀ m j₀).mp h).2 rfl)
    have hz3_gt : ∀ k : Fin 4, m < k → z3 k = 0 :=
      fun k hmk => hz_supp (vr3 k) (fun h => not_le_of_gt hmk ((hStair_vr3 j₀ m k).mp h).1)
    have hz2_lt : ∀ k : Fin 4, k < m → z2 k = 0 :=
      fun k hkm => hz_supp (vr2 k) (fun h => not_le_of_gt hkm ((hStair_vr2 j₀ m k).mp h).1)
    have hR_lo : r₂ ≤ R := by dsimp only [R]; nlinarith
    have hR_hi : R ≤ r'_3 := by dsimp only [R]; nlinarith
    let δ : Fin 4 → ℝ := fun q => r'_3 * z3 q + r₂ * z2 q
    have hδ_nn : ∀ q : Fin 4, 0 ≤ δ q := fun q =>
      add_nonneg (mul_nonneg (le_of_lt hr3') (hz3_nn q)) (mul_nonneg (le_of_lt hr₂) (hz2_nn q))
    have hu_bary : ∀ q : Fin 4, bary4 u q = (1 - R) / 4 + δ q := by
      intro q
      have hq := hGeom8_bary z hz_sum q
      dsimp only [u, R, S₃, S₂, δ, z3, z2] at hq ⊢
      linarith
    have hμ_eq : baryMin u = (1 - R) / 4 := by
      apply le_antisymm
      · calc baryMin u ≤ bary4 u j₀ := hBaryMin_le u j₀
          _ = (1 - R) / 4 + (r'_3 * z3 j₀ + r₂ * z2 j₀) := hu_bary j₀
          _ = (1 - R) / 4 := by rw [hz3_j0, hz2_j0]; ring
      · refine (hLe_baryMin u ((1 - R) / 4)).mpr fun q => ?_
        rw [hu_bary q]
        linarith [hδ_nn q]
    have hu_collar : u ∈ wtClosedHomTet r'_3 \ wtOpenHomTet r₂ := by
      rw [hCollar_iff, hμ_eq]
      exact ⟨by linarith, by linarith⟩
    let P := pref5 u
    have hP0 : P 0 = 0 := hPref_0 u
    have hP4_eq : P 4 = R := by
      dsimp only [P]
      rw [hPref_4 u, hμ_eq]; ring
    have hP_step : ∀ k : Fin 4, P k.succ - P k.castSucc = δ k := by
      intro k
      dsimp only [P]
      rw [hPref_diff u k, hu_bary k, hμ_eq]; ring
    have hP1 : P 1 = δ 0 := by
      have h0 := hP_step 0
      change P 1 - P 0 = δ 0 at h0; linarith
    have hP2 : P 2 = δ 0 + δ 1 := by
      have h1 := hP_step 1
      change P 2 - P 1 = δ 1 at h1; linarith
    have hP3 : P 3 = δ 0 + δ 1 + δ 2 := by
      have h2 := hP_step 2
      change P 3 - P 2 = δ 2 at h2; linarith
    let C := r'_3 * (P 4 - r₂) / (r'_3 - r₂)
    have hC_eq : C = r'_3 * S₃ := by
      dsimp only [C]
      rw [hP4_eq]
      have hS2_eq : S₂ = 1 - S₃ := by linarith [hS32]
      have hR_sub : R - r₂ = (r'_3 - r₂) * S₃ := by
        dsimp only [R]; rw [hS2_eq]; ring
      rw [hR_sub]
      field_simp [hdiff_ne]
    have hS3_expand : S₃ = z3 0 + z3 1 + z3 2 + z3 3 := by
      dsimp only [S₃]; rw [Fin.sum_univ_four]
    have hm_split : C = P m.castSucc + r'_3 * z3 m ∧ P m.succ = C + r₂ * z2 m := by
      fin_cases m
      · have hz3_1 : z3 1 = 0 := hz3_gt 1 (by decide)
        have hz3_2 : z3 2 = 0 := hz3_gt 2 (by decide)
        have hz3_3 : z3 3 = 0 := hz3_gt 3 (by decide)
        change C = P 0 + r'_3 * z3 0 ∧ P 1 = C + r₂ * z2 0
        rw [hC_eq, hS3_expand, hz3_1, hz3_2, hz3_3, hP0, hP1]
        dsimp only [δ]; constructor <;> ring
      · have hz3_2 : z3 2 = 0 := hz3_gt 2 (by decide)
        have hz3_3 : z3 3 = 0 := hz3_gt 3 (by decide)
        have hz2_0 : z2 0 = 0 := hz2_lt 0 (by decide)
        change C = P 1 + r'_3 * z3 1 ∧ P 2 = C + r₂ * z2 1
        rw [hC_eq, hS3_expand, hz3_2, hz3_3, hP1, hP2]
        dsimp only [δ]; rw [hz2_0]; constructor <;> ring
      · have hz3_3 : z3 3 = 0 := hz3_gt 3 (by decide)
        have hz2_0 : z2 0 = 0 := hz2_lt 0 (by decide)
        have hz2_1 : z2 1 = 0 := hz2_lt 1 (by decide)
        change C = P 2 + r'_3 * z3 2 ∧ P 3 = C + r₂ * z2 2
        rw [hC_eq, hS3_expand, hz3_3, hP2, hP3]
        dsimp only [δ]; rw [hz2_0, hz2_1]; constructor <;> ring
      · have hz2_0 : z2 0 = 0 := hz2_lt 0 (by decide)
        have hz2_1 : z2 1 = 0 := hz2_lt 1 (by decide)
        have hz2_2 : z2 2 = 0 := hz2_lt 2 (by decide)
        have h3 := hP_step 3
        change P 4 - P 3 = δ 3 at h3
        change C = P 3 + r'_3 * z3 3 ∧ P 4 = C + r₂ * z2 3
        rw [hC_eq, hS3_expand]
        have hP3' : P 3 = r'_3 * z3 0 + r'_3 * z3 1 + r'_3 * z3 2 := by
          rw [hP3]; dsimp only [δ]; rw [hz2_0, hz2_1, hz2_2]; ring
        have hδ3 : δ 3 = r'_3 * z3 3 + r₂ * z2 3 := rfl
        constructor <;> linarith
    have hPm_lo : P m.castSucc ≤ C := by
      linarith [hm_split.1, mul_nonneg (le_of_lt hr3') (hz3_nn m)]
    have hPm_hi : C ≤ P m.succ := by
      linarith [hm_split.2, mul_nonneg (le_of_lt hr₂) (hz2_nn m)]
    have hPsi_rec3 : ∀ k : Fin 4, psi8 u (vr3 k) = z3 k := by
      intro k
      rw [hPsi_vr3]
      change (r'_3)⁻¹ * max 0 (min C (P k.succ) - max 0 (P k.castSucc)) = z3 k
      rw [max_eq_right (hPref_nonneg u k.castSucc)]
      rcases lt_trichotomy k m with hkm | rfl | hmk
      · have hks_le : k.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hkm
        have hPk_le_C : P k.succ ≤ C := le_trans (hPref_mono u hks_le) hPm_lo
        have hz2_k : z2 k = 0 := hz2_lt k hkm
        have hdiff_k : P k.succ - P k.castSucc = r'_3 * z3 k := by
          rw [hP_step k]; dsimp only [δ]; rw [hz2_k]; ring
        rw [min_eq_right hPk_le_C, hdiff_k,
            max_eq_right (mul_nonneg (le_of_lt hr3') (hz3_nn k)),
            inv_mul_cancel_left₀ hr3'_ne]
      · have hdiff_m : C - P k.castSucc = r'_3 * z3 k := by linarith [hm_split.1]
        rw [min_eq_left hPm_hi, hdiff_m,
            max_eq_right (mul_nonneg (le_of_lt hr3') (hz3_nn k)),
            inv_mul_cancel_left₀ hr3'_ne]
      · have hms_le : m.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hmk
        have hC_le_Pk : C ≤ P k.castSucc := le_trans hPm_hi (hPref_mono u hms_le)
        have hz3_k : z3 k = 0 := hz3_gt k hmk
        rw [min_eq_left (le_trans hC_le_Pk (hPref_mono u (Fin.castSucc_le_succ k))),
            max_eq_left (by linarith), mul_zero, hz3_k]
    have hPsi_rec2 : ∀ k : Fin 4, psi8 u (vr2 k) = z2 k := by
      intro k
      rw [hPsi_vr2]
      change r₂⁻¹ * max 0 (min (P 4) (P k.succ) - max C (P k.castSucc)) = z2 k
      rw [min_eq_right (hPref_le4 u k.succ)]
      rcases lt_trichotomy k m with hkm | rfl | hmk
      · have hks_le : k.succ ≤ m.castSucc := Fin.succ_le_castSucc_iff.mpr hkm
        have hPk_le_C : P k.succ ≤ C := le_trans (hPref_mono u hks_le) hPm_lo
        have hz2_k : z2 k = 0 := hz2_lt k hkm
        rw [max_eq_left (le_trans (hPref_mono u (Fin.castSucc_le_succ k)) hPk_le_C),
            max_eq_left (by linarith), mul_zero, hz2_k]
      · have hdiff_m : P k.succ - C = r₂ * z2 k := by linarith [hm_split.2]
        rw [max_eq_left hPm_lo, hdiff_m,
            max_eq_right (mul_nonneg (le_of_lt hr₂) (hz2_nn k)),
            inv_mul_cancel_left₀ hr₂_ne]
      · have hms_le : m.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hmk
        have hC_le_Pk : C ≤ P k.castSucc := le_trans hPm_hi (hPref_mono u hms_le)
        have hz3_k : z3 k = 0 := hz3_gt k hmk
        have hdiff_k : P k.succ - P k.castSucc = r₂ * z2 k := by
          rw [hP_step k]; dsimp only [δ]; rw [hz3_k]; ring
        rw [max_eq_right hC_le_Pk, hdiff_k,
            max_eq_right (mul_nonneg (le_of_lt hr₂) (hz2_nn k)),
            inv_mul_cancel_left₀ hr₂_ne]
    refine ⟨hu_collar, ?_⟩
    ext v
    by_cases h4 : v.val < 4
    · have hv_eq : v = vr3 ⟨v.val, h4⟩ := by ext; rfl
      rw [hv_eq]; exact hPsi_rec3 ⟨v.val, h4⟩
    · have hv_eq : v = vr2 ⟨v.val - 4, by omega⟩ := by ext; dsimp [vr2]; omega
      rw [hv_eq]; exact hPsi_rec2 ⟨v.val - 4, by omega⟩

  let emb : Fin 8 → Fin (N_keep + 12) :=
    fun v => Fin.natAdd N_keep ⟨4 + v.val, by omega⟩
  have hEmb_inj : Function.Injective emb := by
    intro v₁ v₂ h
    have hv := congrArg Fin.val h
    simp only [emb, Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  have hEmb_vr3 : ∀ j : Fin 4, emb (vr3 j) = mfgVr3Vert N_keep j := fun _ => rfl
  have hEmb_vr2 : ∀ j : Fin 4, emb (vr2 j) = mfgVr2Vert N_keep j := by
    intro j; ext; simp only [emb, vr2, mfgVr2Vert, Fin.val_natAdd]; omega
  have hPat_map : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      let t₈ := mfgShellPatTet vr2 vr3 pat
      mfgShellPatTet (mfgVr2Vert N_keep) (mfgVr3Vert N_keep) pat =
        (emb t₈.1, emb t₈.2.1, emb t₈.2.2.1, emb t₈.2.2.2) := by
    intro pat
    dsimp only [mfgShellPatTet]
    ext <;> split_ifs <;> simp only [hEmb_vr2, hEmb_vr3]
  have hPat_finset : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      zhTetFinset (mfgShellPatTet (mfgVr2Vert N_keep) (mfgVr3Vert N_keep) pat) =
        (zhTetFinset (mfgShellPatTet vr2 vr3 pat)).image emb := by
    intro pat
    rw [hPat_map pat]
    dsimp only [zhTetFinset]
    simp only [Finset.image_insert, Finset.image_singleton]
  have hPos_emb : ∀ v : Fin 8, pos_graft (emb v) = pos8 v := by
    intro v
    dsimp only [pos_graft, mfgPosGraft, emb, pos8]
    rw [Fin.addCases_right]
    dsimp only [mfgNewPos]
    have hn4 : ¬ (4 + v.val < 4) := by omega
    rw [dif_neg hn4]
    by_cases h4 : v.val < 4
    · have hlt8 : 4 + v.val < 8 := by omega
      rw [dif_pos hlt8, dif_pos h4]
      congr 1; ext; dsimp; omega
    · have hn8 : ¬ (4 + v.val < 8) := by omega
      rw [dif_neg hn8, dif_neg h4]
      congr 1; ext; dsimp; omega

  let push8 : (Fin 8 → ℝ) → (Fin (N_keep + 12) → ℝ) :=
    fun z => ∑ v : Fin 8, z v • Pi.single (emb v) (1 : ℝ)
  let pull8 : (Fin (N_keep + 12) → ℝ) → (Fin 8 → ℝ) :=
    fun w v => w (emb v)

  have hPush_apply : ∀ (z : Fin 8 → ℝ) (x : Fin (N_keep + 12)),
      push8 z x = ∑ v : Fin 8, z v * (if x = emb v then 1 else 0) := by
    intro z x
    dsimp only [push8]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]

  have hPull_push : ∀ z : Fin 8 → ℝ, pull8 (push8 z) = z := by
    intro z
    ext v₀
    dsimp only [pull8]
    rw [hPush_apply]
    simp only [hEmb_inj.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

  have hPush_sum : ∀ z : Fin 8 → ℝ,
      (∑ x : Fin (N_keep + 12), push8 z x) = ∑ v : Fin 8, z v := by
    intro z
    calc ∑ x : Fin (N_keep + 12), push8 z x
        = ∑ x : Fin (N_keep + 12), ∑ v : Fin 8, z v * (if x = emb v then 1 else 0) :=
            Finset.sum_congr rfl fun x _ => hPush_apply z x
      _ = ∑ v : Fin 8, ∑ x : Fin (N_keep + 12), z v * (if x = emb v then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ v : Fin 8, z v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]

  have hGraft_push : ∀ z : Fin 8 → ℝ, graftMap (push8 z) = geom8 z := by
    intro z
    dsimp only [graftMap, geom8, push8]
    rw [map_sum, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, Fintype.linearCombination_apply_single, one_smul, hPos_emb]

  have hPush_simp : ∀ (s₈ : Finset (Fin 8)) (z : Fin 8 → ℝ),
      z ∈ zhSimplexCarrier 8 s₈ →
      push8 z ∈ zhSimplexCarrier (N_keep + 12) (s₈.image emb) := by
    intro s₈ z hz
    refine ⟨fun x => ?_, ?_, fun x hx_not => ?_⟩
    · rw [hPush_apply]
      refine Finset.sum_nonneg fun v _ => mul_nonneg (hz.1 v) ?_
      split_ifs <;> norm_num
    · rw [hPush_sum, hz.2.1]
    · rw [hPush_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ s₈
      · have hne : x ≠ emb v := fun h => hx_not (h ▸ Finset.mem_image_of_mem emb hv)
        rw [if_neg hne, mul_zero]
      · rw [hz.2.2 v hv, zero_mul]

  have hPull_simp : ∀ (s₈ : Finset (Fin 8)) (w : Fin (N_keep + 12) → ℝ),
      w ∈ zhSimplexCarrier (N_keep + 12) (s₈.image emb) →
      push8 (pull8 w) = w ∧ pull8 w ∈ zhSimplexCarrier 8 s₈ := by
    intro s₈ w hw
    have hPP : push8 (pull8 w) = w := by
      ext x
      by_cases hx : x ∈ Finset.univ.image emb
      · rcases Finset.mem_image.mp hx with ⟨v₀, _, rfl⟩
        change pull8 (push8 (pull8 w)) v₀ = pull8 w v₀
        rw [hPull_push]
      · have hx_not_s : x ∉ s₈.image emb :=
          fun hm => hx (Finset.image_subset_image (Finset.subset_univ s₈) hm)
        rw [hw.2.2 x hx_not_s, hPush_apply]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hne : x ≠ emb v := fun h => hx (h ▸ Finset.mem_image_of_mem emb (Finset.mem_univ v))
        rw [if_neg hne, mul_zero]
    refine ⟨hPP, fun v => hw.1 (emb v), ?_, fun v hv_not => ?_⟩
    · rw [← hPush_sum, hPP, hw.2.1]
    · refine hw.2.2 (emb v) fun hm => hv_not ?_
      rcases Finset.mem_image.mp hm with ⟨v', hv', heq⟩
      exact (hEmb_inj heq) ▸ hv'

  have hPush_carrier : ∀ z ∈ stairCarrier8, push8 z ∈ shell12Carrier := by
    intro z hz
    rw [← hCarrier8_eq] at hz
    rcases hz with ⟨t₈, ht₈, hz_t⟩
    rcases List.mem_map.mp ht₈ with ⟨pat, hpat, rfl⟩
    refine ⟨mfgShellPatTet (mfgVr2Vert N_keep) (mfgVr3Vert N_keep) pat,
      List.mem_map_of_mem hpat, ?_⟩
    rw [hPat_finset pat]
    exact hPush_simp _ z hz_t

  have hPull_carrier : ∀ w ∈ shell12Carrier,
      pull8 w ∈ stairCarrier8 ∧ push8 (pull8 w) = w := by
    rintro w ⟨t, ht, hw_t⟩
    rcases List.mem_map.mp ht with ⟨pat, hpat, rfl⟩
    rw [hPat_finset pat] at hw_t
    obtain ⟨hPP, hp_simp⟩ := hPull_simp _ w hw_t
    refine ⟨?_, hPP⟩
    rw [← hCarrier8_eq]
    exact ⟨mfgShellPatTet vr2 vr3 pat, List.mem_map_of_mem hpat, hp_simp⟩

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hMap_eq : shell12Tets.map zhTetFinset =
        (tets8.map zhTetFinset).map (Finset.image emb) := by
      dsimp only [shell12Tets, mfgShell12Tets, tets8]
      rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun pat _ => ?_
      exact hPat_finset pat
    rw [hMap_eq]
    exact List.Nodup.map (Finset.image_injective hEmb_inj) hNodup8
  · intro j
    obtain ⟨t₈, ht₈, hj_in⟩ := hCov3_8 j
    rcases List.mem_map.mp ht₈ with ⟨pat, hpat, rfl⟩
    refine ⟨mfgShellPatTet (mfgVr2Vert N_keep) (mfgVr3Vert N_keep) pat,
      List.mem_map_of_mem hpat, ?_⟩
    rw [hPat_finset pat, ← hEmb_vr3 j]
    exact Finset.mem_image_of_mem emb hj_in
  · intro j
    obtain ⟨t₈, ht₈, hj_in⟩ := hCov2_8 j
    rcases List.mem_map.mp ht₈ with ⟨pat, hpat, rfl⟩
    refine ⟨mfgShellPatTet (mfgVr2Vert N_keep) (mfgVr3Vert N_keep) pat,
      List.mem_map_of_mem hpat, ?_⟩
    rw [hPat_finset pat, ← hEmb_vr2 j]
    exact Finset.mem_image_of_mem emb hj_in
  · intro t ht v hv
    rcases List.mem_map.mp ht with ⟨pat, _, rfl⟩
    rw [hPat_finset pat] at hv
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    by_cases h4 : u.val < 4
    · refine Or.inl ⟨⟨u.val, h4⟩, ?_⟩
      rw [← hEmb_vr3]
    · refine Or.inr ⟨⟨u.val - 4, by omega⟩, ?_⟩
      rw [← hEmb_vr2]
      congr 1; ext; dsimp [vr2]; omega
  · intro t ht
    rcases List.mem_map.mp ht with ⟨pat, hpat, rfl⟩
    let t₈ := mfgShellPatTet vr2 vr3 pat
    have ht₈ : t₈ ∈ tets8 := List.mem_map_of_mem hpat
    rw [hPat_map pat]
    dsimp only
    rw [hPos_emb t₈.1, hPos_emb t₈.2.1, hPos_emb t₈.2.2.1, hPos_emb t₈.2.2.2]
    exact hDet8 t₈ ht₈
  · intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨hp₁, hPP₁⟩ := hPull_carrier w₁ hw₁
    obtain ⟨hp₂, hPP₂⟩ := hPull_carrier w₂ hw₂
    have hGeom_eq : geom8 (pull8 w₁) = geom8 (pull8 w₂) := by
      calc geom8 (pull8 w₁) = graftMap (push8 (pull8 w₁)) := (hGraft_push _).symm
        _ = graftMap w₁ := by rw [hPP₁]
        _ = graftMap w₂ := hEq
        _ = graftMap (push8 (pull8 w₂)) := by rw [hPP₂]
        _ = geom8 (pull8 w₂) := hGraft_push _
    have hPull_eq : pull8 w₁ = pull8 w₂ := by
      calc pull8 w₁ = psi8 (geom8 (pull8 w₁)) := ((hLeftInv _ hp₁).2).symm
        _ = psi8 (geom8 (pull8 w₂)) := by rw [hGeom_eq]
        _ = pull8 w₂ := (hLeftInv _ hp₂).2
    rw [← hPP₁, ← hPP₂, hPull_eq]
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hp, hPP⟩ := hPull_carrier w hw
      rw [← hPP, hGraft_push]
      exact (hLeftInv _ hp).1
    · intro u hu
      obtain ⟨hz_st, hz_rec⟩ := hRightInv u hu
      refine ⟨push8 (psi8 u), hPush_carrier _ hz_st, ?_⟩
      rw [hGraft_push, hz_rec]


theorem mfg_frustum_cone_nodup_and_compat : ∀ (r₂ r'_3 r_mid : ℝ) (N_keep : ℕ) (V_mid : Finset (Fin N_keep))
      (pos_V : Fin N_keep → R3)
      (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep))
      (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)),
      r'_3 < r_mid →
      IsMFGSeamSpec r_mid N_keep V_mid pos_V trisD ridgeCh →
      let pos_graft := mfgPosGraft r₂ r'_3 r_mid pos_V
      let frustAll := mfgFrustAllTets r₂ r'_3 r_mid pos_V trisD ridgeCh
      (frustAll.map zhTetFinset).Nodup ∧
      (∀ i : Fin 4, ∃ t ∈ frustAll, mfgCentVert N_keep i ∈ zhTetFinset t) ∧
      (∀ t ∈ frustAll,
        (∃ i : Fin 4, mfgCentVert N_keep i ∈ zhTetFinset t) ∧
        (∀ j : Fin 4, mfgVr2Vert N_keep j ∉ zhTetFinset t)) ∧
      (∀ t ∈ frustAll,
        (∃ u : Fin N_keep, Fin.castAdd 12 u ∈ zhTetFinset t) →
        ∃ (i : Fin 4) (τ : Fin N_keep × Fin N_keep × Fin N_keep),
          τ ∈ trisD i ∧
          ∀ u : Fin N_keep, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ mfgTriFinset τ) ∧
      (∀ t ∈ frustAll, ∃ i : Fin 4, ∀ v ∈ zhTetFinset t,
        mheTetFaceCoord i (pos_graft v) ≤ (1 - r'_3) / 4 ∧
        (mheTetFaceCoord i (pos_graft v) = (1 - r'_3) / 4 →
          ∃ j : Fin 4, v = mfgVr3Vert N_keep j)) :=
by
  intro r₂ r'_3 r_mid N_keep V_mid pos_V trisD ridgeCh hr_mid hSeam
  dsimp only
  obtain ⟨_, _, hSeamTris, hSeamRidges⟩ := hSeam
  let pos_graft : Fin (N_keep + 12) → R3 := mfgPosGraft r₂ r'_3 r_mid pos_V
  let frustAll := mfgFrustAllTets r₂ r'_3 r_mid pos_V trisD ridgeCh

  have hOrientFinset : ∀ {n : ℕ} (P : Fin n → R3) (a b c d : Fin n),
      zhTetFinset (mfgOrientPos P a b c d) = ({a, b, c, d} : Finset (Fin n)) := by
    intro n P a b c d
    unfold mfgOrientPos
    split_ifs
    · ext v
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
    · ext v
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto

  have hGetElem_congr : ∀ (l : List (Fin N_keep)) (a b : ℕ)
      (ha : a < l.length) (hb : b < l.length), a = b → l[a]'ha = l[b]'hb := by
    rintro l a _ ha hb rfl
    rfl

  have hInj_cast : Function.Injective (Fin.castAdd 12 : Fin N_keep → Fin (N_keep + 12)) :=
    Fin.castAdd_injective N_keep 12

  have hInj_cent : Function.Injective (mfgCentVert N_keep) := by
    intro i₁ i₂ h
    have hv := congrArg Fin.val h
    simp only [mfgCentVert, Fin.val_natAdd] at hv
    exact Fin.ext (by omega)

  have hInj_vr3 : Function.Injective (mfgVr3Vert N_keep) := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    simp only [mfgVr3Vert, Fin.val_natAdd] at hv
    exact Fin.ext (by omega)

  have hCast_ne_cent : ∀ (u : Fin N_keep) (i : Fin 4),
      Fin.castAdd 12 u ≠ mfgCentVert N_keep i := by
    intro u i h
    have hv := congrArg Fin.val h
    simp only [mfgCentVert, Fin.val_castAdd, Fin.val_natAdd] at hv
    have := u.isLt
    omega

  have hCent_ne_cast : ∀ (i : Fin 4) (u : Fin N_keep),
      mfgCentVert N_keep i ≠ Fin.castAdd 12 u :=
    fun i u h => hCast_ne_cent u i h.symm

  have hCast_ne_vr3 : ∀ (u : Fin N_keep) (j : Fin 4),
      Fin.castAdd 12 u ≠ mfgVr3Vert N_keep j := by
    intro u j h
    have hv := congrArg Fin.val h
    simp only [mfgVr3Vert, Fin.val_castAdd, Fin.val_natAdd] at hv
    have := u.isLt
    omega

  have hVr3_ne_cast : ∀ (j : Fin 4) (u : Fin N_keep),
      mfgVr3Vert N_keep j ≠ Fin.castAdd 12 u :=
    fun j u h => hCast_ne_vr3 u j h.symm

  have hCast_ne_vr2 : ∀ (u : Fin N_keep) (j : Fin 4),
      Fin.castAdd 12 u ≠ mfgVr2Vert N_keep j := by
    intro u j h
    have hv := congrArg Fin.val h
    simp only [mfgVr2Vert, Fin.val_castAdd, Fin.val_natAdd] at hv
    have := u.isLt
    omega

  have hCent_ne_vr3 : ∀ (i j : Fin 4),
      mfgCentVert N_keep i ≠ mfgVr3Vert N_keep j := by
    intro i j h
    have hv := congrArg Fin.val h
    simp only [mfgCentVert, mfgVr3Vert, Fin.val_natAdd] at hv
    have := i.isLt
    omega

  have hVr3_ne_cent : ∀ (j i : Fin 4),
      mfgVr3Vert N_keep j ≠ mfgCentVert N_keep i :=
    fun j i h => hCent_ne_vr3 i j h.symm

  have hCent_ne_vr2 : ∀ (i j : Fin 4),
      mfgCentVert N_keep i ≠ mfgVr2Vert N_keep j := by
    intro i j h
    have hv := congrArg Fin.val h
    simp only [mfgCentVert, mfgVr2Vert, Fin.val_natAdd] at hv
    have := i.isLt
    omega

  have hVr3_ne_vr2 : ∀ (i j : Fin 4),
      mfgVr3Vert N_keep i ≠ mfgVr2Vert N_keep j := by
    intro i j h
    have hv := congrArg Fin.val h
    simp only [mfgVr3Vert, mfgVr2Vert, Fin.val_natAdd] at hv
    have := i.isLt
    omega

  have hFaceCoord_aff2 : ∀ (m : Fin 4) (a b : ℝ) (p q : R3),
      a + b = 1 →
      mheTetFaceCoord m (a • p + b • q) = a * mheTetFaceCoord m p + b * mheTetFaceCoord m q := by
    intro m a b p q hab
    have ha : a = 1 - b := by linarith
    subst ha
    fin_cases m <;> simp [mheTetFaceCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hHomVert_coord : ∀ (α : ℝ) (j m : Fin 4),
      mheTetFaceCoord m (wtHomTetVert α j) = (1 - α) / 4 + if m = j then α else 0 := by
    intro α j m
    fin_cases j <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, mheTetFaceCoord, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hCent_coord : ∀ (i : Fin 4),
      mheTetFaceCoord i (mfgFrustCent r'_3 r_mid i) = (2 - r'_3 - r_mid) / 8 := by
    intro i
    fin_cases i <;>
      simp [mfgFrustCent, mfgOther3, wtHomTetVert, wtBary3, mheTetFaceCoord,
        BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hPos_cast : ∀ u : Fin N_keep, pos_graft (Fin.castAdd 12 u) = pos_V u :=
    fun u => Fin.addCases_left u

  have hPos_cent : ∀ i : Fin 4,
      pos_graft (mfgCentVert N_keep i) = mfgFrustCent r'_3 r_mid i := by
    intro i
    have h_add : pos_graft (mfgCentVert N_keep i) =
        mfgNewPos r₂ r'_3 r_mid ⟨i.val, by omega⟩ :=
      Fin.addCases_right _
    rw [h_add]
    dsimp [mfgNewPos]
    rw [dif_pos i.isLt]

  have hPos_vr3 : ∀ j : Fin 4,
      pos_graft (mfgVr3Vert N_keep j) = wtHomTetVert r'_3 j := by
    intro j
    have hj_lt : j.val < 4 := j.isLt
    have h_add : pos_graft (mfgVr3Vert N_keep j) =
        mfgNewPos r₂ r'_3 r_mid ⟨4 + j.val, by omega⟩ :=
      Fin.addCases_right _
    rw [h_add]
    dsimp [mfgNewPos]
    have hnot4 : ¬ (4 + j.val < 4) := by omega
    have hlt8 : 4 + j.val < 8 := by omega
    rw [dif_neg hnot4, dif_pos hlt8]
    congr 1
    ext
    dsimp
    omega

  let castPre : Finset (Fin (N_keep + 12)) → Finset (Fin N_keep) :=
    fun S => Finset.univ.filter (fun u => Fin.castAdd 12 u ∈ S)
  let vr3Pre : Finset (Fin (N_keep + 12)) → Finset (Fin 4) :=
    fun S => Finset.univ.filter (fun k => mfgVr3Vert N_keep k ∈ S)

  have hCastPre_bot : ∀ (i a b c : Fin 4),
      castPre ({mfgCentVert N_keep i, mfgVr3Vert N_keep a,
        mfgVr3Vert N_keep b, mfgVr3Vert N_keep c} : Finset (Fin (N_keep + 12))) = ∅ := by
    intro i a b c
    ext u
    simp [castPre, hCast_ne_cent, hCast_ne_vr3]

  have hCastPre_top : ∀ (i : Fin 4) (τ : Fin N_keep × Fin N_keep × Fin N_keep),
      castPre ({mfgCentVert N_keep i, Fin.castAdd 12 τ.1,
        Fin.castAdd 12 τ.2.1, Fin.castAdd 12 τ.2.2} : Finset (Fin (N_keep + 12))) =
        mfgTriFinset τ := by
    intro i τ
    ext u
    simp [castPre, mfgTriFinset, hCast_ne_cent, hInj_cast.eq_iff]

  have hCastPre_seg : ∀ (i lo : Fin 4) (a b : Fin N_keep),
      castPre ({mfgCentVert N_keep i, mfgVr3Vert N_keep lo,
        Fin.castAdd 12 a, Fin.castAdd 12 b} : Finset (Fin (N_keep + 12))) = {a, b} := by
    intro i lo a b
    ext u
    simp [castPre, hCast_ne_cent, hCast_ne_vr3, hInj_cast.eq_iff]

  have hVr3Pre_seg : ∀ (i lo : Fin 4) (a b : Fin N_keep),
      vr3Pre ({mfgCentVert N_keep i, mfgVr3Vert N_keep lo,
        Fin.castAdd 12 a, Fin.castAdd 12 b} : Finset (Fin (N_keep + 12))) = {lo} := by
    intro i lo a b
    ext k
    simp [vr3Pre, hVr3_ne_cent, hVr3_ne_cast, hInj_vr3.eq_iff]

  have hCastPre_cap : ∀ (i lo hi : Fin 4) (a : Fin N_keep),
      castPre ({mfgCentVert N_keep i, mfgVr3Vert N_keep lo,
        Fin.castAdd 12 a, mfgVr3Vert N_keep hi} : Finset (Fin (N_keep + 12))) = {a} := by
    intro i lo hi a
    ext u
    simp [castPre, hCast_ne_cent, hCast_ne_vr3, hInj_cast.eq_iff]

  have hVr3Pre_cap : ∀ (i lo hi : Fin 4) (a : Fin N_keep),
      vr3Pre ({mfgCentVert N_keep i, mfgVr3Vert N_keep lo,
        Fin.castAdd 12 a, mfgVr3Vert N_keep hi} : Finset (Fin (N_keep + 12))) = {lo, hi} := by
    intro i lo hi a
    ext k
    simp [vr3Pre, hVr3_ne_cent, hVr3_ne_cast, hInj_vr3.eq_iff]

  have hOther3_ne : ∀ i : Fin 4,
      (mfgOther3 i).1 ≠ i ∧ (mfgOther3 i).2.1 ≠ i ∧ (mfgOther3 i).2.2 ≠ i := by
    intro i; fin_cases i <;> decide

  have hRidgePairs_nodup : ∀ i : Fin 4, (mfgRidgePairs i).Nodup := by
    intro i; fin_cases i <;> decide

  have hRidgePairs_mem : ∀ (i : Fin 4) (p : Fin 4 × Fin 4),
      p ∈ mfgRidgePairs i → p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 < p.2 := by
    intro i p hp
    revert p hp
    fin_cases i <;> decide

  let segTet (i lo hi : Fin 4) (s : Fin ((ridgeCh lo hi).length - 1)) :=
    have hs0 : s.val < (ridgeCh lo hi).length := Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)
    have hs1 : s.val + 1 < (ridgeCh lo hi).length := Nat.add_lt_of_lt_sub s.isLt
    mfgOrientPos pos_graft (mfgCentVert N_keep i) (mfgVr3Vert N_keep lo)
      (Fin.castAdd 12 ((ridgeCh lo hi)[s.val]'hs0))
      (Fin.castAdd 12 ((ridgeCh lo hi)[s.val + 1]'hs1))

  have hLatPair_unfold : ∀ (i lo hi : Fin 4) (h_lt : lo < hi),
      mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i lo hi =
        (List.finRange ((ridgeCh lo hi).length - 1)).map (segTet i lo hi) ++
        [mfgOrientPos pos_graft (mfgCentVert N_keep i) (mfgVr3Vert N_keep lo)
          (Fin.castAdd 12 ((ridgeCh lo hi)[(ridgeCh lo hi).length - 1]'
            (by have := (hSeamRidges lo hi h_lt).1; omega)))
          (mfgVr3Vert N_keep hi)] := by
    intro i lo hi h_lt
    dsimp only [mfgLatPairTets]
    rw [dif_pos (hSeamRidges lo hi h_lt).1]

  have hLatFinset_cases : ∀ (i lo hi : Fin 4) (h_lt : lo < hi)
      (S : Finset (Fin (N_keep + 12))),
      S ∈ (mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i lo hi).map zhTetFinset →
      (∃ s : Fin ((ridgeCh lo hi).length - 1),
        let hs0 : s.val < (ridgeCh lo hi).length := Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)
        let hs1 : s.val + 1 < (ridgeCh lo hi).length := Nat.add_lt_of_lt_sub s.isLt
        S = {mfgCentVert N_keep i, mfgVr3Vert N_keep lo,
          Fin.castAdd 12 ((ridgeCh lo hi)[s.val]'hs0),
          Fin.castAdd 12 ((ridgeCh lo hi)[s.val + 1]'hs1)}) ∨
      (S = {mfgCentVert N_keep i, mfgVr3Vert N_keep lo,
        Fin.castAdd 12 ((ridgeCh lo hi)[(ridgeCh lo hi).length - 1]'
          (by have := (hSeamRidges lo hi h_lt).1; omega)),
        mfgVr3Vert N_keep hi}) := by
    intro i lo hi h_lt S hS
    rw [hLatPair_unfold i lo hi h_lt, List.map_append, List.mem_append] at hS
    rcases hS with hSeg | hCap
    · rw [List.map_map, List.mem_map] at hSeg
      rcases hSeg with ⟨s, _, rfl⟩
      left
      exact ⟨s, hOrientFinset _ _ _ _ _⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hCap
      right
      rw [hCap, hOrientFinset]

  have hSector_props : ∀ (i : Fin 4)
      (t : Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12) × Fin (N_keep + 12)),
      t ∈ mfgFrustTets r₂ r'_3 r_mid pos_V trisD ridgeCh i →
      let S := zhTetFinset t
      (∀ j : Fin 4, mfgCentVert N_keep j ∈ S ↔ j = i) ∧
      (∀ j : Fin 4, mfgVr2Vert N_keep j ∉ S) ∧
      ((∃ u : Fin N_keep, Fin.castAdd 12 u ∈ S) →
        ∃ τ ∈ trisD i, ∀ u : Fin N_keep, Fin.castAdd 12 u ∈ S → u ∈ mfgTriFinset τ) ∧
      (∀ v ∈ S,
        v = mfgCentVert N_keep i ∨
        (∃ u : Fin N_keep, v = Fin.castAdd 12 u) ∨
        (∃ k : Fin 4, k ≠ i ∧ v = mfgVr3Vert N_keep k)) := by
    intro i t ht
    dsimp only [mfgFrustTets] at ht
    rcases List.mem_append.mp ht with ht_bt | ht_lat
    · rcases List.mem_append.mp ht_bt with ht_bot | ht_top
      · rw [List.mem_singleton] at ht_bot
        subst ht_bot
        have hS : zhTetFinset (mfgBotTet r₂ r'_3 r_mid pos_V i) =
            {mfgCentVert N_keep i, mfgVr3Vert N_keep (mfgOther3 i).1,
             mfgVr3Vert N_keep (mfgOther3 i).2.1, mfgVr3Vert N_keep (mfgOther3 i).2.2} :=
          hOrientFinset _ _ _ _ _
        obtain ⟨ho1, ho2, ho3⟩ := hOther3_ne i
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j; rw [hS]; simp [hInj_cent.eq_iff, hCent_ne_vr3]
        · intro j hj
          rw [hS] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h | h | h
          · exact hCent_ne_vr2 i j h.symm
          · exact hVr3_ne_vr2 _ j h.symm
          · exact hVr3_ne_vr2 _ j h.symm
          · exact hVr3_ne_vr2 _ j h.symm
        · rintro ⟨u, hu⟩
          rw [hS] at hu
          simp [hCast_ne_cent, hCast_ne_vr3] at hu
        · intro v hv
          rw [hS] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨(mfgOther3 i).1, ho1, rfl⟩)
          · exact Or.inr (Or.inr ⟨(mfgOther3 i).2.1, ho2, rfl⟩)
          · exact Or.inr (Or.inr ⟨(mfgOther3 i).2.2, ho3, rfl⟩)
      · dsimp only [mfgTopTets] at ht_top
        rcases List.mem_map.mp ht_top with ⟨τ, hτ, rfl⟩
        have hS : zhTetFinset (mfgOrientPos (mfgPosGraft r₂ r'_3 r_mid pos_V)
            (mfgCentVert N_keep i) (Fin.castAdd 12 τ.1)
            (Fin.castAdd 12 τ.2.1) (Fin.castAdd 12 τ.2.2)) =
            {mfgCentVert N_keep i, Fin.castAdd 12 τ.1,
             Fin.castAdd 12 τ.2.1, Fin.castAdd 12 τ.2.2} :=
          hOrientFinset _ _ _ _ _
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j; rw [hS]; simp [hInj_cent.eq_iff, hCent_ne_cast]
        · intro j hj
          rw [hS] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h | h | h
          · exact hCent_ne_vr2 i j h.symm
          · exact hCast_ne_vr2 _ j h.symm
          · exact hCast_ne_vr2 _ j h.symm
          · exact hCast_ne_vr2 _ j h.symm
        · intro _
          refine ⟨τ, hτ, fun u hu => ?_⟩
          rw [hS] at hu
          simpa [mfgTriFinset, hCast_ne_cent, hInj_cast.eq_iff] using hu
        · intro v hv
          rw [hS] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨τ.1, rfl⟩)
          · exact Or.inr (Or.inl ⟨τ.2.1, rfl⟩)
          · exact Or.inr (Or.inl ⟨τ.2.2, rfl⟩)
    · rcases List.mem_flatMap.mp ht_lat with ⟨⟨lo, hi⟩, hp_mem, ht_pair⟩
      obtain ⟨h_lo_i, h_hi_i, h_lt⟩ := hRidgePairs_mem i (lo, hi) hp_mem
      have hS_mem : zhTetFinset t ∈
          (mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i lo hi).map zhTetFinset :=
        List.mem_map_of_mem ht_pair
      rcases hLatFinset_cases i lo hi h_lt (zhTetFinset t) hS_mem with ⟨s, hS⟩ | hS
      · let hs0 : s.val < (ridgeCh lo hi).length := Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)
        let hs1 : s.val + 1 < (ridgeCh lo hi).length := Nat.add_lt_of_lt_sub s.isLt
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j; rw [hS]; simp [hInj_cent.eq_iff, hCent_ne_vr3, hCent_ne_cast]
        · intro j hj
          rw [hS] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h | h | h
          · exact hCent_ne_vr2 i j h.symm
          · exact hVr3_ne_vr2 _ j h.symm
          · exact hCast_ne_vr2 _ j h.symm
          · exact hCast_ne_vr2 _ j h.symm
        · intro _
          obtain ⟨τ, hτ, hsub⟩ :=
            ((hSeamRidges lo hi h_lt).2.2.2.2.2 s.val hs1).2 i h_lo_i h_hi_i
          refine ⟨τ, hτ, fun u hu => hsub ?_⟩
          rw [hS] at hu
          simpa [hCast_ne_cent, hCast_ne_vr3, hInj_cast.eq_iff] using hu
        · intro v hv
          rw [hS] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨lo, h_lo_i, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · have h2 : 2 ≤ (ridgeCh lo hi).length := (hSeamRidges lo hi h_lt).1
        have hm : (ridgeCh lo hi).length - 1 < (ridgeCh lo hi).length := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro j; rw [hS]; simp [hInj_cent.eq_iff, hCent_ne_vr3, hCent_ne_cast]
        · intro j hj
          rw [hS] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h | h | h
          · exact hCent_ne_vr2 i j h.symm
          · exact hVr3_ne_vr2 _ j h.symm
          · exact hCast_ne_vr2 _ j h.symm
          · exact hVr3_ne_vr2 _ j h.symm
        · intro _
          let s_last : ℕ := (ridgeCh lo hi).length - 2
          have hs_last : s_last + 1 < (ridgeCh lo hi).length := by omega
          obtain ⟨τ, hτ, hsub⟩ :=
            ((hSeamRidges lo hi h_lt).2.2.2.2.2 s_last hs_last).2 i h_lo_i h_hi_i
          have h_eq_last : (ridgeCh lo hi)[(ridgeCh lo hi).length - 1]'hm =
              (ridgeCh lo hi)[s_last + 1]'hs_last :=
            hGetElem_congr (ridgeCh lo hi) ((ridgeCh lo hi).length - 1) (s_last + 1)
              hm hs_last (by dsimp [s_last]; omega)
          refine ⟨τ, hτ, fun u hu => ?_⟩
          rw [hS] at hu
          have hu_eq : u = (ridgeCh lo hi)[(ridgeCh lo hi).length - 1]'hm := by
            simpa [hCast_ne_cent, hCast_ne_vr3, hInj_cast.eq_iff] using hu
          rw [hu_eq, h_eq_last]
          exact hsub (by simp)
        · intro v hv
          rw [hS] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨lo, h_lo_i, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
          · exact Or.inr (Or.inr ⟨hi, h_hi_i, rfl⟩)

  have hChain_mono0 : ∀ (lo hi : Fin 4) (h_lt : lo < hi)
      (h0 : 0 < (ridgeCh lo hi).length) (k : ℕ) (hk : k < (ridgeCh lo hi).length),
      mheTetFaceCoord hi (pos_V ((ridgeCh lo hi)[0]'h0)) ≤
        mheTetFaceCoord hi (pos_V ((ridgeCh lo hi)[k]'hk)) := by
    intro lo hi h_lt h0 k
    induction k with
    | zero =>
      intro _
      exact le_rfl
    | succ k ih =>
      intro hk
      have hk0 : k < (ridgeCh lo hi).length := Nat.lt_of_succ_lt hk
      have hstep := ((hSeamRidges lo hi h_lt).2.2.2.2.2 k hk).1
      exact le_trans (ih hk0) (le_of_lt hstep)

  have hChain_gt_lo : ∀ (lo hi : Fin 4) (h_lt : lo < hi) (s : ℕ)
      (hs1 : s + 1 < (ridgeCh lo hi).length),
      (1 - r_mid) / 4 < mheTetFaceCoord hi (pos_V ((ridgeCh lo hi)[s + 1]'hs1)) := by
    intro lo hi h_lt s hs1
    have h0 : 0 < (ridgeCh lo hi).length := Nat.zero_lt_of_lt hs1
    have hs0 : s < (ridgeCh lo hi).length := Nat.lt_of_succ_lt hs1
    have hle0 := hChain_mono0 lo hi h_lt h0 s hs0
    have hlt_s := ((hSeamRidges lo hi h_lt).2.2.2.2.2 s hs1).1
    have hpos0 := (hSeamRidges lo hi h_lt).2.2.2.1 h0
    have hne : hi ≠ lo := ne_of_gt h_lt
    have hf0 : mheTetFaceCoord hi (pos_V ((ridgeCh lo hi)[0]'h0)) = (1 - r_mid) / 4 := by
      rw [hpos0, hHomVert_coord, if_neg hne, add_zero]
    linarith

  have hSegPair_card2 : ∀ (lo hi : Fin 4) (h_lt : lo < hi)
      (s : Fin ((ridgeCh lo hi).length - 1)),
      let hs0 : s.val < (ridgeCh lo hi).length := Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)
      let hs1 : s.val + 1 < (ridgeCh lo hi).length := Nat.add_lt_of_lt_sub s.isLt
      (({(ridgeCh lo hi)[s.val]'hs0, (ridgeCh lo hi)[s.val + 1]'hs1} :
        Finset (Fin N_keep)).card) = 2 := by
    intro lo hi h_lt s
    have h_nodup : (ridgeCh lo hi).Nodup := (hSeamRidges lo hi h_lt).2.1
    refine Finset.card_pair ?_
    intro hEq
    rw [h_nodup.getElem_inj_iff] at hEq
    omega

  have hLatPair_nodup : ∀ (i lo hi : Fin 4), lo < hi →
      ((mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i lo hi).map zhTetFinset).Nodup := by
    intro i lo hi h_lt
    have h_nodup : (ridgeCh lo hi).Nodup := (hSeamRidges lo hi h_lt).2.1
    rw [hLatPair_unfold i lo hi h_lt, List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map]
      refine (List.nodup_finRange _).map_on fun s₁ _ s₂ _ hEq => ?_
      dsimp only [Function.comp_apply, segTet] at hEq
      rw [hOrientFinset, hOrientFinset] at hEq
      have hPre := congrArg castPre hEq
      rw [hCastPre_seg, hCastPre_seg] at hPre
      let hs0_1 : s₁.val < (ridgeCh lo hi).length := Nat.lt_of_lt_of_le s₁.isLt (Nat.sub_le _ _)
      let hs1_1 : s₁.val + 1 < (ridgeCh lo hi).length := Nat.add_lt_of_lt_sub s₁.isLt
      have hm1 : (ridgeCh lo hi)[s₁.val]'hs0_1 ∈
          ({(ridgeCh lo hi)[s₁.val]'hs0_1, (ridgeCh lo hi)[s₁.val + 1]'hs1_1} :
            Finset (Fin N_keep)) := by simp
      have hm2 : (ridgeCh lo hi)[s₁.val + 1]'hs1_1 ∈
          ({(ridgeCh lo hi)[s₁.val]'hs0_1, (ridgeCh lo hi)[s₁.val + 1]'hs1_1} :
            Finset (Fin N_keep)) := by simp
      rw [hPre] at hm1 hm2
      simp only [Finset.mem_insert, Finset.mem_singleton, h_nodup.getElem_inj_iff] at hm1 hm2
      exact Fin.ext (by omega)
    · simp only [List.map_cons, List.map_nil]
      exact List.nodup_singleton _
    · intro S₁ hS₁ S₂ hS₂ hEq
      subst hEq
      rw [List.map_map, List.mem_map] at hS₁
      rcases hS₁ with ⟨s, _, rfl⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hS₂
      have hc1 : (castPre ((zhTetFinset ∘ segTet i lo hi) s)).card = 2 := by
        dsimp only [Function.comp_apply, segTet]
        rw [hOrientFinset, hCastPre_seg]
        exact hSegPair_card2 lo hi h_lt s
      have hc2 : (castPre ((zhTetFinset ∘ segTet i lo hi) s)).card = 1 := by
        rw [hS₂, hOrientFinset, hCastPre_cap]
        exact Finset.card_singleton _
      omega

  have hLatAll_nodup : ∀ i : Fin 4,
      (((mfgRidgePairs i).flatMap (fun p =>
        mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i p.1 p.2)).map zhTetFinset).Nodup := by
    intro i
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p hp => hLatPair_nodup i p.1 p.2 (hRidgePairs_mem i p hp).2.2, ?_⟩
    refine (hRidgePairs_nodup i).pairwise_of_forall_ne ?_
    rintro ⟨lo₁, hi₁⟩ hp₁ ⟨lo₂, hi₂⟩ hp₂ hne S hS₁ hS₂
    have h_lt₁ : lo₁ < hi₁ := (hRidgePairs_mem i (lo₁, hi₁) hp₁).2.2
    have h_lt₂ : lo₂ < hi₂ := (hRidgePairs_mem i (lo₂, hi₂) hp₂).2.2
    rcases hLatFinset_cases i lo₁ hi₁ h_lt₁ S hS₁ with ⟨s₁, hEq₁⟩ | hEq₁ <;>
    rcases hLatFinset_cases i lo₂ hi₂ h_lt₂ S hS₂ with ⟨s₂, hEq₂⟩ | hEq₂
    · have hVr3 : ({lo₁} : Finset (Fin 4)) = {lo₂} := by
        calc ({lo₁} : Finset (Fin 4))
            = vr3Pre S := by rw [hEq₁, hVr3Pre_seg]
          _ = {lo₂} := by rw [hEq₂, hVr3Pre_seg]
      have h_lo_eq : lo₁ = lo₂ := Finset.singleton_inj.mp hVr3
      subst h_lo_eq
      have h_hi_ne : hi₁ ≠ hi₂ := fun h => hne (Prod.ext rfl h)
      let hs0_1 : s₁.val < (ridgeCh lo₁ hi₁).length := Nat.lt_of_lt_of_le s₁.isLt (Nat.sub_le _ _)
      let hs1_1 : s₁.val + 1 < (ridgeCh lo₁ hi₁).length := Nat.add_lt_of_lt_sub s₁.isLt
      let hs0_2 : s₂.val < (ridgeCh lo₁ hi₂).length := Nat.lt_of_lt_of_le s₂.isLt (Nat.sub_le _ _)
      let hs1_2 : s₂.val + 1 < (ridgeCh lo₁ hi₂).length := Nat.add_lt_of_lt_sub s₂.isLt
      let u_b : Fin N_keep := (ridgeCh lo₁ hi₁)[s₁.val + 1]'hs1_1
      have hCast : ({(ridgeCh lo₁ hi₁)[s₁.val]'hs0_1, u_b} : Finset (Fin N_keep)) =
          {(ridgeCh lo₁ hi₂)[s₂.val]'hs0_2, (ridgeCh lo₁ hi₂)[s₂.val + 1]'hs1_2} := by
        calc ({(ridgeCh lo₁ hi₁)[s₁.val]'hs0_1, u_b} : Finset (Fin N_keep))
            = castPre S := by rw [hEq₁, hCastPre_seg]
          _ = {(ridgeCh lo₁ hi₂)[s₂.val]'hs0_2, (ridgeCh lo₁ hi₂)[s₂.val + 1]'hs1_2} := by
              rw [hEq₂, hCastPre_seg]
      have hu_b_mem2 : u_b ∈ ridgeCh lo₁ hi₂ := by
        have hm : u_b ∈ ({(ridgeCh lo₁ hi₁)[s₁.val]'hs0_1, u_b} : Finset (Fin N_keep)) := by simp
        rw [hCast] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> rw [h] <;> exact List.getElem_mem _
      have hf_gt : (1 - r_mid) / 4 < mheTetFaceCoord hi₁ (pos_V u_b) :=
        hChain_gt_lo lo₁ hi₁ h_lt₁ s₁.val hs1_1
      obtain ⟨_, a, b, _, _, hab, hp⟩ :=
        ((hSeamRidges lo₁ hi₂ h_lt₂).2.2.1 u_b).mp hu_b_mem2
      have hf_eq : mheTetFaceCoord hi₁ (pos_V u_b) = (1 - r_mid) / 4 := by
        rw [← hp, hFaceCoord_aff2 hi₁ a b _ _ hab,
          hHomVert_coord r_mid lo₁ hi₁, hHomVert_coord r_mid hi₂ hi₁,
          if_neg (ne_of_gt h_lt₁), if_neg h_hi_ne]
        calc a * ((1 - r_mid) / 4 + 0) + b * ((1 - r_mid) / 4 + 0)
            = (a + b) * ((1 - r_mid) / 4) := by ring
          _ = (1 - r_mid) / 4 := by rw [hab, one_mul]
      linarith
    · have hc1 : (castPre S).card = 2 := by
        rw [hEq₁, hCastPre_seg]; exact hSegPair_card2 lo₁ hi₁ h_lt₁ s₁
      have hc2 : (castPre S).card = 1 := by
        rw [hEq₂, hCastPre_cap]; exact Finset.card_singleton _
      omega
    · have hc1 : (castPre S).card = 1 := by
        rw [hEq₁, hCastPre_cap]; exact Finset.card_singleton _
      have hc2 : (castPre S).card = 2 := by
        rw [hEq₂, hCastPre_seg]; exact hSegPair_card2 lo₂ hi₂ h_lt₂ s₂
      omega
    · have hVr3 : ({lo₁, hi₁} : Finset (Fin 4)) = {lo₂, hi₂} := by
        calc ({lo₁, hi₁} : Finset (Fin 4))
            = vr3Pre S := by rw [hEq₁, hVr3Pre_cap]
          _ = {lo₂, hi₂} := by rw [hEq₂, hVr3Pre_cap]
      have hm_lo : lo₁ ∈ ({lo₂, hi₂} : Finset (Fin 4)) := by rw [← hVr3]; simp
      have hm_hi : hi₁ ∈ ({lo₂, hi₂} : Finset (Fin 4)) := by rw [← hVr3]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_lo hm_hi
      have h1 : lo₁.val < hi₁.val := h_lt₁
      have h2 : lo₂.val < hi₂.val := h_lt₂
      rcases hm_lo with rfl | rfl <;> rcases hm_hi with rfl | rfl
      · omega
      · exact hne rfl
      · omega
      · omega

  have hSector_nodup : ∀ i : Fin 4,
      ((mfgFrustTets r₂ r'_3 r_mid pos_V trisD ridgeCh i).map zhTetFinset).Nodup := by
    intro i
    dsimp only [mfgFrustTets]
    rw [List.map_append, List.map_append]
    have hBot_card : ∀ S ∈ ([mfgBotTet r₂ r'_3 r_mid pos_V i]).map zhTetFinset,
        (castPre S).card = 0 := by
      intro S hS
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hS
      rw [hS]
      dsimp only [mfgBotTet]
      rw [hOrientFinset, hCastPre_bot, Finset.card_empty]
    have hTop_card : ∀ S ∈ (mfgTopTets r₂ r'_3 r_mid pos_V trisD i).map zhTetFinset,
        (castPre S).card = 3 := by
      intro S hS
      dsimp only [mfgTopTets] at hS
      rw [List.map_map, List.mem_map] at hS
      rcases hS with ⟨τ, hτ, rfl⟩
      dsimp only [Function.comp_apply]
      rw [hOrientFinset, hCastPre_top]
      exact ((hSeamTris i).2.1 τ hτ).1
    have hTop_nodup : ((mfgTopTets r₂ r'_3 r_mid pos_V trisD i).map zhTetFinset).Nodup := by
      refine List.Nodup.of_map castPre ?_
      dsimp only [mfgTopTets]
      rw [List.map_map, List.map_map]
      have h_fn : ((castPre ∘ zhTetFinset) ∘ fun τ : Fin N_keep × Fin N_keep × Fin N_keep =>
          mfgOrientPos (mfgPosGraft r₂ r'_3 r_mid pos_V) (mfgCentVert N_keep i)
            (Fin.castAdd 12 τ.1) (Fin.castAdd 12 τ.2.1) (Fin.castAdd 12 τ.2.2)) =
          mfgTriFinset := by
        funext τ
        dsimp only [Function.comp_apply]
        rw [hOrientFinset, hCastPre_top]
      rw [h_fn]
      exact (hSeamTris i).1
    have hLat_card : ∀ S ∈ ((mfgRidgePairs i).flatMap (fun p =>
        mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i p.1 p.2)).map zhTetFinset,
        (castPre S).card = 2 ∨ (castPre S).card = 1 := by
      intro S hS
      rw [List.map_flatMap, List.mem_flatMap] at hS
      rcases hS with ⟨⟨lo, hi⟩, hp, hSp⟩
      have h_lt : lo < hi := (hRidgePairs_mem i (lo, hi) hp).2.2
      rcases hLatFinset_cases i lo hi h_lt S hSp with ⟨s, rfl⟩ | rfl
      · left; rw [hCastPre_seg]; exact hSegPair_card2 lo hi h_lt s
      · right; rw [hCastPre_cap]; exact Finset.card_singleton _
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, hTop_nodup, ?_⟩, hLatAll_nodup i, ?_⟩
    · simp only [List.map_cons, List.map_nil]
      exact List.nodup_singleton _
    · intro S₁ hS₁ S₂ hS₂ hEq
      subst hEq
      have hc0 := hBot_card S₁ hS₁
      have hc3 := hTop_card S₁ hS₂
      omega
    · intro S₁ hS₁ S₂ hS₂ hEq
      subst hEq
      have hc12 := hLat_card S₁ hS₂
      rcases List.mem_append.mp hS₁ with hBot | hTop
      · have hc0 := hBot_card S₁ hBot; omega
      · have hc3 := hTop_card S₁ hTop; omega

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [frustAll, mfgFrustAllTets]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun i _ => hSector_nodup i, ?_⟩
    refine (List.nodup_finRange 4).pairwise_of_forall_ne ?_
    intro i₁ _ i₂ _ hne S hS₁ hS₂
    rcases List.mem_map.mp hS₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨t₂, ht₂, hEq⟩
    have hc₁ : mfgCentVert N_keep i₁ ∈ zhTetFinset t₁ :=
      ((hSector_props i₁ t₁ ht₁).1 i₁).mpr rfl
    rw [← hEq] at hc₁
    exact hne (((hSector_props i₂ t₂ ht₂).1 i₁).mp hc₁)
  · intro i
    let t := mfgBotTet r₂ r'_3 r_mid pos_V i
    have ht_sec : t ∈ mfgFrustTets r₂ r'_3 r_mid pos_V trisD ridgeCh i := by
      dsimp only [mfgFrustTets]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self t))
    have ht_all : t ∈ frustAll :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ht_sec⟩
    exact ⟨t, ht_all, ((hSector_props i t ht_sec).1 i).mpr rfl⟩
  · intro t ht
    rcases List.mem_flatMap.mp ht with ⟨i, _, ht_sec⟩
    obtain ⟨hP1, hP2, _, _⟩ := hSector_props i t ht_sec
    exact ⟨⟨i, (hP1 i).mpr rfl⟩, hP2⟩
  · intro t ht hex
    rcases List.mem_flatMap.mp ht with ⟨i, _, ht_sec⟩
    obtain ⟨_, _, hP3, _⟩ := hSector_props i t ht_sec
    obtain ⟨τ, hτ, hsub⟩ := hP3 hex
    exact ⟨i, τ, hτ, hsub⟩
  · intro t ht
    rcases List.mem_flatMap.mp ht with ⟨i, _, ht_sec⟩
    obtain ⟨_, _, hP3, hP4⟩ := hSector_props i t ht_sec
    refine ⟨i, fun v hv => ?_⟩
    rcases hP4 v hv with rfl | ⟨u, rfl⟩ | ⟨k, hk_ne, rfl⟩
    · have hc : mheTetFaceCoord i (pos_graft (mfgCentVert N_keep i)) =
          (2 - r'_3 - r_mid) / 8 := by
        rw [hPos_cent i, hCent_coord i]
      refine ⟨by linarith, fun hEq => by linarith⟩
    · obtain ⟨τ, hτ, hsub⟩ := hP3 ⟨u, hv⟩
      have hu_τ : u ∈ mfgTriFinset τ := hsub u hv
      have hc : mheTetFaceCoord i (pos_graft (Fin.castAdd 12 u)) = (1 - r_mid) / 4 := by
        rw [hPos_cast u]
        exact (((hSeamTris i).2.1 τ hτ).2.2 u hu_τ).2
      refine ⟨by linarith, fun hEq => by linarith⟩
    · have hc : mheTetFaceCoord i (pos_graft (mfgVr3Vert N_keep k)) = (1 - r'_3) / 4 := by
        rw [hPos_vr3 k, hHomVert_coord r'_3 k i, if_neg (Ne.symm hk_ne), add_zero]
      exact ⟨by linarith, fun _ => ⟨k, rfl⟩⟩


theorem mfg_frustum_cone_pos_det : ∀ (r₂ r'_3 r_mid : ℝ) (N_keep : ℕ) (V_mid : Finset (Fin N_keep))
      (pos_V : Fin N_keep → R3)
      (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep))
      (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)),
      0 < r'_3 →
      r'_3 < r_mid →
      IsMFGSeamSpec r_mid N_keep V_mid pos_V trisD ridgeCh →
      let pos_graft := mfgPosGraft r₂ r'_3 r_mid pos_V
      ∀ t ∈ mfgFrustAllTets r₂ r'_3 r_mid pos_V trisD ridgeCh,
        0 < det3Vec (pos_graft t.2.1 - pos_graft t.1)
              (pos_graft t.2.2.1 - pos_graft t.1) (pos_graft t.2.2.2 - pos_graft t.1) :=
by
  intro r₂ r'_3 r_mid N_keep V_mid pos_V trisD ridgeCh hr'_3 hr_mid hSeam
  let pos_graft : Fin (N_keep + 12) → R3 := mfgPosGraft r₂ r'_3 r_mid pos_V
  change ∀ t ∈ mfgFrustAllTets r₂ r'_3 r_mid pos_V trisD ridgeCh,
    0 < det3Vec (pos_graft t.2.1 - pos_graft t.1)
          (pos_graft t.2.2.1 - pos_graft t.1) (pos_graft t.2.2.2 - pos_graft t.1)
  intro t ht_all

  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ j : Fin 3, P j := by
    intro P h0 h1 h2 j
    fin_cases j <;> assumption

  have hSwap : ∀ U V W : R3, det3Vec U W V = -det3Vec U V W := by
    intro U V W
    dsimp [det3Vec]
    ring

  have hOrientPos : ∀ (a b c d : Fin (N_keep + 12)),
      det3Vec (pos_graft b - pos_graft a) (pos_graft c - pos_graft a)
        (pos_graft d - pos_graft a) ≠ 0 →
      ∀ q, q = mfgOrientPos pos_graft a b c d →
      0 < det3Vec (pos_graft q.2.1 - pos_graft q.1)
            (pos_graft q.2.2.1 - pos_graft q.1) (pos_graft q.2.2.2 - pos_graft q.1) := by
    intro a b c d hne q hq
    dsimp only [mfgOrientPos] at hq
    split_ifs at hq with hdec
    · simp only [decide_eq_true_eq] at hdec
      subst hq
      exact hdec
    · simp only [decide_eq_true_eq] at hdec
      subst hq
      have hlt : det3Vec (pos_graft b - pos_graft a) (pos_graft c - pos_graft a)
          (pos_graft d - pos_graft a) < 0 :=
        lt_of_le_of_ne (not_lt.mp hdec) hne
      rw [hSwap]
      linarith

  have hCombZero : ∀ (α₀ α₁ α₂ : ℝ) (U V W : R3),
      α₀ * U 0 + α₁ * V 0 + α₂ * W 0 = 0 →
      α₀ * U 1 + α₁ * V 1 + α₂ * W 1 = 0 →
      α₀ * U 2 + α₁ * V 2 + α₂ * W 2 = 0 →
      α₀ • U + α₁ • V + α₂ • W = 0 := by
    intro α₀ α₁ α₂ U V W h0 h1 h2
    ext j
    refine @hFin3 (fun k => (α₀ • U + α₁ • V + α₂ • W) k = (0 : R3) k) ?_ ?_ ?_ j
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; exact h0
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; exact h1
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; exact h2

  have hLinDep3 : ∀ U V W : R3,
      det3Vec U V W = 0 →
      ∃ α₀ α₁ α₂ : ℝ, (α₀ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0) ∧ α₀ • U + α₁ • V + α₂ • W = 0 := by
    intro U V W hdet
    by_cases hU0 : U 0 = 0 ∧ U 1 = 0 ∧ U 2 = 0
    · refine ⟨1, 0, 0, Or.inl one_ne_zero, hCombZero 1 0 0 U V W ?_ ?_ ?_⟩ <;>
        linarith [hU0.1, hU0.2.1, hU0.2.2]
    · let n₀ : ℝ := U 1 * V 2 - U 2 * V 1
      let n₁ : ℝ := U 2 * V 0 - U 0 * V 2
      let n₂ : ℝ := U 0 * V 1 - U 1 * V 0
      let S : ℝ := n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2
      by_cases hS : S = 0
      · have hn0_sq : n₀ ^ 2 = 0 := by
          have := sq_nonneg n₀; have := sq_nonneg n₁; have := sq_nonneg n₂
          dsimp [S] at hS; linarith
        have hn1_sq : n₁ ^ 2 = 0 := by
          have := sq_nonneg n₀; have := sq_nonneg n₁; have := sq_nonneg n₂
          dsimp [S] at hS; linarith
        have hn2_sq : n₂ ^ 2 = 0 := by
          have := sq_nonneg n₀; have := sq_nonneg n₁; have := sq_nonneg n₂
          dsimp [S] at hS; linarith
        have hn0 : n₀ = 0 := sq_eq_zero_iff.mp hn0_sq
        have hn1 : n₁ = 0 := sq_eq_zero_iff.mp hn1_sq
        have hn2 : n₂ = 0 := sq_eq_zero_iff.mp hn2_sq
        by_cases hu0 : U 0 = 0
        · by_cases hu1 : U 1 = 0
          · have hu2 : U 2 ≠ 0 := fun hu2 => hU0 ⟨hu0, hu1, hu2⟩
            refine ⟨V 2, -U 2, 0, Or.inr (Or.inl (neg_ne_zero.mpr hu2)),
              hCombZero (V 2) (-U 2) 0 U V W ?_ ?_ ?_⟩
            · dsimp [n₁] at hn1; linarith
            · dsimp [n₀] at hn0; linarith
            · ring
          · refine ⟨V 1, -U 1, 0, Or.inr (Or.inl (neg_ne_zero.mpr hu1)),
              hCombZero (V 1) (-U 1) 0 U V W ?_ ?_ ?_⟩
            · dsimp [n₂] at hn2; linarith
            · ring
            · dsimp [n₀] at hn0; linarith
        · refine ⟨V 0, -U 0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hu0)),
            hCombZero (V 0) (-U 0) 0 U V W ?_ ?_ ?_⟩
          · ring
          · dsimp [n₂] at hn2; linarith
          · dsimp [n₁] at hn1; linarith
      · let α₀ : ℝ := (W 1 * V 2 - W 2 * V 1) * n₀ +
          (W 2 * V 0 - W 0 * V 2) * n₁ + (W 0 * V 1 - W 1 * V 0) * n₂
        let α₁ : ℝ := (U 1 * W 2 - U 2 * W 1) * n₀ +
          (U 2 * W 0 - U 0 * W 2) * n₁ + (U 0 * W 1 - U 1 * W 0) * n₂
        refine ⟨α₀, α₁, -S, Or.inr (Or.inr (neg_ne_zero.mpr hS)),
          hCombZero α₀ α₁ (-S) U V W ?_ ?_ ?_⟩
        · calc α₀ * U 0 + α₁ * V 0 + (-S) * W 0
              = -(det3Vec U V W) * n₀ := by dsimp [α₀, α₁, S, n₀, n₁, n₂, det3Vec]; ring
            _ = 0 := by rw [hdet]; ring
        · calc α₀ * U 1 + α₁ * V 1 + (-S) * W 1
              = -(det3Vec U V W) * n₁ := by dsimp [α₀, α₁, S, n₀, n₁, n₂, det3Vec]; ring
            _ = 0 := by rw [hdet]; ring
        · calc α₀ * U 2 + α₁ * V 2 + (-S) * W 2
              = -(det3Vec U V W) * n₂ := by dsimp [α₀, α₁, S, n₀, n₁, n₂, det3Vec]; ring
            _ = 0 := by rw [hdet]; ring

  have hPG_cast : ∀ u : Fin N_keep, pos_graft (Fin.castAdd 12 u) = pos_V u :=
    fun u => Fin.addCases_left u

  have hPG_cent : ∀ i : Fin 4,
      pos_graft (mfgCentVert N_keep i) = mfgFrustCent r'_3 r_mid i := by
    intro i
    have h_add : pos_graft (mfgCentVert N_keep i) =
        mfgNewPos r₂ r'_3 r_mid ⟨i.val, by omega⟩ :=
      Fin.addCases_right _
    rw [h_add]
    dsimp [mfgNewPos]
    rw [dif_pos i.isLt]

  have hPG_vr3 : ∀ j : Fin 4,
      pos_graft (mfgVr3Vert N_keep j) = wtHomTetVert r'_3 j := by
    intro j
    have h_add : pos_graft (mfgVr3Vert N_keep j) =
        mfgNewPos r₂ r'_3 r_mid ⟨4 + j.val, by omega⟩ :=
      Fin.addCases_right _
    rw [h_add]
    dsimp [mfgNewPos]
    have hnot4 : ¬ (4 + j.val < 4) := by omega
    have hlt8 : 4 + j.val < 8 := by omega
    rw [dif_neg hnot4, dif_pos hlt8]
    congr 1
    ext
    dsimp
    omega

  have hFaceDiff_lin : ∀ (α₀ α₁ α₂ : ℝ) (Q₀ Q₁ Q₂ c : R3) (m : Fin 4),
      α₀ • (Q₀ - c) + α₁ • (Q₁ - c) + α₂ • (Q₂ - c) = 0 →
      α₀ * (mheTetFaceCoord m Q₀ - mheTetFaceCoord m c) +
        α₁ * (mheTetFaceCoord m Q₁ - mheTetFaceCoord m c) +
        α₂ * (mheTetFaceCoord m Q₂ - mheTetFaceCoord m c) = 0 := by
    intro α₀ α₁ α₂ Q₀ Q₁ Q₂ c m hrel
    have hj : ∀ j : Fin 3, α₀ * (Q₀ j - c j) + α₁ * (Q₁ j - c j) + α₂ * (Q₂ j - c j) = 0 := by
      intro j
      have h := congrArg (fun x : R3 => x j) hrel
      simpa only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul] using h
    have hj0 := hj 0; have hj1 := hj 1; have hj2 := hj 2
    fin_cases m <;> dsimp [mheTetFaceCoord] <;> linarith

  have hFaceHom_lin : ∀ (α₀ α₁ α₂ : ℝ) (Q₀ Q₁ Q₂ c : R3) (m : Fin 4),
      α₀ + α₁ + α₂ = 0 →
      α₀ • (Q₀ - c) + α₁ • (Q₁ - c) + α₂ • (Q₂ - c) = 0 →
      α₀ * mheTetFaceCoord m Q₀ + α₁ * mheTetFaceCoord m Q₁ + α₂ * mheTetFaceCoord m Q₂ = 0 := by
    intro α₀ α₁ α₂ Q₀ Q₁ Q₂ c m hsum hrel
    have hd := hFaceDiff_lin α₀ α₁ α₂ Q₀ Q₁ Q₂ c m hrel
    calc α₀ * mheTetFaceCoord m Q₀ + α₁ * mheTetFaceCoord m Q₁ + α₂ * mheTetFaceCoord m Q₂
        = (α₀ * (mheTetFaceCoord m Q₀ - mheTetFaceCoord m c) +
           α₁ * (mheTetFaceCoord m Q₁ - mheTetFaceCoord m c) +
           α₂ * (mheTetFaceCoord m Q₂ - mheTetFaceCoord m c)) +
          (α₀ + α₁ + α₂) * mheTetFaceCoord m c := by ring
      _ = 0 := by rw [hd, hsum]; ring

  have hVecHom_lin : ∀ (α₀ α₁ α₂ : ℝ) (Q₀ Q₁ Q₂ c : R3),
      α₀ + α₁ + α₂ = 0 →
      α₀ • (Q₀ - c) + α₁ • (Q₁ - c) + α₂ • (Q₂ - c) = 0 →
      α₀ • Q₀ + α₁ • Q₁ + α₂ • Q₂ = 0 := by
    intro α₀ α₁ α₂ Q₀ Q₁ Q₂ c hsum hrel
    have hj : ∀ j : Fin 3, α₀ * Q₀ j + α₁ * Q₁ j + α₂ * Q₂ j = 0 := by
      intro j
      have h := congrArg (fun x : R3 => x j) hrel
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul] at h
      calc α₀ * Q₀ j + α₁ * Q₁ j + α₂ * Q₂ j
          = (α₀ * (Q₀ j - c j) + α₁ * (Q₁ j - c j) + α₂ * (Q₂ j - c j)) +
            (α₀ + α₁ + α₂) * c j := by ring
        _ = 0 := by rw [h, hsum]; ring
    exact hCombZero α₀ α₁ α₂ Q₀ Q₁ Q₂ (hj 0) (hj 1) (hj 2)

  have hFaceCoord_aff2 : ∀ (m : Fin 4) (a b : ℝ) (p q : R3),
      a + b = 1 →
      mheTetFaceCoord m (a • p + b • q) = a * mheTetFaceCoord m p + b * mheTetFaceCoord m q := by
    intro m a b p q hab
    have ha : a = 1 - b := by linarith
    subst ha
    fin_cases m <;> simp [mheTetFaceCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hHomVert_coord : ∀ (α : ℝ) (j m : Fin 4),
      mheTetFaceCoord m (wtHomTetVert α j) = (1 - α) / 4 + if m = j then α else 0 := by
    intro α j m
    fin_cases j <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, mheTetFaceCoord, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hCent_coord : ∀ (i m : Fin 4),
      mheTetFaceCoord m (mfgFrustCent r'_3 r_mid i) =
        if m = i then (2 - r'_3 - r_mid) / 8 else (6 + r'_3 + r_mid) / 24 := by
    intro i m
    fin_cases i <;> fin_cases m <;>
      simp [mfgFrustCent, mfgOther3, wtHomTetVert, wtBary3, mheTetFaceCoord,
        BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hBotPos : ∀ i : Fin 4,
      let q := mfgBotTet r₂ r'_3 r_mid pos_V i
      0 < det3Vec (pos_graft q.2.1 - pos_graft q.1)
            (pos_graft q.2.2.1 - pos_graft q.1) (pos_graft q.2.2.2 - pos_graft q.1) := by
    intro i
    let o := mfgOther3 i
    have ho_dist : o.1 ≠ i ∧ o.2.1 ≠ i ∧ o.2.2 ≠ i ∧ o.1 ≠ o.2.1 ∧ o.1 ≠ o.2.2 ∧ o.2.1 ≠ o.2.2 := by
      dsimp [o, mfgOther3]
      fin_cases i <;> decide
    rcases ho_dist with ⟨ho1_i, ho2_i, ho3_i, ho12, ho13, ho23⟩
    refine hOrientPos (mfgCentVert N_keep i) (mfgVr3Vert N_keep o.1)
      (mfgVr3Vert N_keep o.2.1) (mfgVr3Vert N_keep o.2.2) ?_
      (mfgBotTet r₂ r'_3 r_mid pos_V i) rfl
    rw [hPG_cent, hPG_vr3, hPG_vr3, hPG_vr3]
    intro hdet0
    obtain ⟨α₀, α₁, α₂, hα_ne, hrel⟩ := hLinDep3 _ _ _ hdet0
    have hsum : α₀ + α₁ + α₂ = 0 := by
      have hd := hFaceDiff_lin α₀ α₁ α₂ _ _ _ _ i hrel
      rw [hHomVert_coord r'_3 o.1 i, hHomVert_coord r'_3 o.2.1 i, hHomVert_coord r'_3 o.2.2 i,
        hCent_coord i i, if_neg ho1_i.symm, if_neg ho2_i.symm, if_neg ho3_i.symm, if_pos rfl] at hd
      nlinarith
    have hα0 : α₀ = 0 := by
      have hm := hFaceHom_lin α₀ α₁ α₂ _ _ _ _ o.1 hsum hrel
      rw [hHomVert_coord r'_3 o.1 o.1, hHomVert_coord r'_3 o.2.1 o.1, hHomVert_coord r'_3 o.2.2 o.1,
        if_pos rfl, if_neg ho12, if_neg ho13] at hm
      nlinarith
    have hα1 : α₁ = 0 := by
      have hm := hFaceHom_lin α₀ α₁ α₂ _ _ _ _ o.2.1 hsum hrel
      rw [hHomVert_coord r'_3 o.1 o.2.1, hHomVert_coord r'_3 o.2.1 o.2.1, hHomVert_coord r'_3 o.2.2 o.2.1,
        if_neg ho12.symm, if_pos rfl, if_neg ho23] at hm
      nlinarith
    have hα2 : α₂ = 0 := by
      have hm := hFaceHom_lin α₀ α₁ α₂ _ _ _ _ o.2.2 hsum hrel
      rw [hHomVert_coord r'_3 o.1 o.2.2, hHomVert_coord r'_3 o.2.1 o.2.2, hHomVert_coord r'_3 o.2.2 o.2.2,
        if_neg ho13.symm, if_neg ho23.symm, if_pos rfl] at hm
      nlinarith
    rcases hα_ne with h | h | h <;> exact h (by assumption)

  have hTopPos : ∀ (i : Fin 4) (q : Fin (N_keep + 12) × Fin (N_keep + 12) ×
      Fin (N_keep + 12) × Fin (N_keep + 12)),
      q ∈ mfgTopTets r₂ r'_3 r_mid pos_V trisD i →
      0 < det3Vec (pos_graft q.2.1 - pos_graft q.1)
            (pos_graft q.2.2.1 - pos_graft q.1) (pos_graft q.2.2.2 - pos_graft q.1) := by
    intro i q hq
    rcases List.mem_map.mp hq with ⟨τ, hτ, hq_eq⟩
    let u₀ := τ.1; let u₁ := τ.2.1; let u₂ := τ.2.2
    refine hOrientPos (mfgCentVert N_keep i) (Fin.castAdd 12 u₀)
      (Fin.castAdd 12 u₁) (Fin.castAdd 12 u₂) ?_ q hq_eq.symm
    rw [hPG_cent, hPG_cast, hPG_cast, hPG_cast]
    intro hdet0
    obtain ⟨α₀, α₁, α₂, hα_ne, hrel⟩ := hLinDep3 _ _ _ hdet0
    obtain ⟨hcard, _, hplane⟩ := (hSeam.2.2.1 i).2.1 τ hτ
    have hcard_pair_le : ∀ a b : Fin N_keep, ({a, b} : Finset (Fin N_keep)).card ≤ 2 := by
      intro a b
      calc ({a, b} : Finset (Fin N_keep)).card
          ≤ ({b} : Finset (Fin N_keep)).card + 1 := Finset.card_insert_le a {b}
        _ = 2 := by rw [Finset.card_singleton]
    have hu01 : u₀ ≠ u₁ := by
      intro heq
      have hsub : mfgTriFinset τ ⊆ ({u₁, u₂} : Finset (Fin N_keep)) := by
        intro x hx
        simp only [mfgTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl heq
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle := le_trans (Finset.card_le_card hsub) (hcard_pair_le u₁ u₂)
      omega
    have hu02 : u₀ ≠ u₂ := by
      intro heq
      have hsub : mfgTriFinset τ ⊆ ({u₁, u₂} : Finset (Fin N_keep)) := by
        intro x hx
        simp only [mfgTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr heq
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hle := le_trans (Finset.card_le_card hsub) (hcard_pair_le u₁ u₂)
      omega
    have hu12 : u₁ ≠ u₂ := by
      intro heq
      have hsub : mfgTriFinset τ ⊆ ({u₀, u₂} : Finset (Fin N_keep)) := by
        intro x hx
        simp only [mfgTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr heq
        · exact Or.inr rfl
      have hle := le_trans (Finset.card_le_card hsub) (hcard_pair_le u₀ u₂)
      omega
    have hmem0 : u₀ ∈ mfgTriFinset τ := by simp [mfgTriFinset, u₀]
    have hmem1 : u₁ ∈ mfgTriFinset τ := by simp [mfgTriFinset, u₁]
    have hmem2 : u₂ ∈ mfgTriFinset τ := by simp [mfgTriFinset, u₂]
    have hl0 : mheTetFaceCoord i (pos_V u₀) = (1 - r_mid) / 4 := (hplane u₀ hmem0).2
    have hl1 : mheTetFaceCoord i (pos_V u₁) = (1 - r_mid) / 4 := (hplane u₁ hmem1).2
    have hl2 : mheTetFaceCoord i (pos_V u₂) = (1 - r_mid) / 4 := (hplane u₂ hmem2).2
    have hsum : α₀ + α₁ + α₂ = 0 := by
      have hd := hFaceDiff_lin α₀ α₁ α₂ _ _ _ _ i hrel
      rw [hl0, hl1, hl2, hCent_coord i i, if_pos rfl] at hd
      nlinarith
    have hQ_rel : α₀ • pos_V u₀ + α₁ • pos_V u₁ + α₂ • pos_V u₂ = 0 :=
      hVecHom_lin α₀ α₁ α₂ _ _ _ _ hsum hrel
    let M : ℝ := |α₀| + |α₁| + |α₂|
    have hM_pos : 0 < M := by
      have h0 := abs_nonneg α₀; have h1 := abs_nonneg α₁; have h2 := abs_nonneg α₂
      dsimp [M]
      rcases hα_ne with hne | hne | hne
      · have := abs_pos.mpr hne; linarith
      · have := abs_pos.mpr hne; linarith
      · have := abs_pos.mpr hne; linarith
    let ε : ℝ := 1 / (6 * M)
    have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith)
    have hεM : ε * M = 1 / 6 := by
      dsimp [ε]
      field_simp [ne_of_gt hM_pos]
    have hc0_nn : 0 ≤ 1 / 3 + ε * α₀ := by
      have hle : -M ≤ α₀ := by
        dsimp [M]; linarith [neg_abs_le α₀, abs_nonneg α₁, abs_nonneg α₂]
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hε_pos)
      linarith
    have hc1_nn : 0 ≤ 1 / 3 + ε * α₁ := by
      have hle : -M ≤ α₁ := by
        dsimp [M]; linarith [neg_abs_le α₁, abs_nonneg α₀, abs_nonneg α₂]
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hε_pos)
      linarith
    have hc2_nn : 0 ≤ 1 / 3 + ε * α₂ := by
      have hle : -M ≤ α₂ := by
        dsimp [M]; linarith [neg_abs_le α₂, abs_nonneg α₀, abs_nonneg α₁]
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hε_pos)
      linarith
    have hSingle_nn : ∀ (u v : Fin N_keep), 0 ≤ (Pi.single u 1 : Fin N_keep → ℝ) v := by
      intro u v
      by_cases h : v = u <;> simp [Pi.single_apply, h]
    have hMemCarrier : ∀ (c₀ c₁ c₂ : ℝ), 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        c₀ • Pi.single u₀ (1 : ℝ) + c₁ • Pi.single u₁ (1 : ℝ) + c₂ • Pi.single u₂ (1 : ℝ) ∈
          zhSimplexCarrier N_keep (mfgTriFinset τ) := by
      intro c₀ c₁ c₂ hc0 hc1 hc2 hcs
      refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (add_nonneg (mul_nonneg hc0 (hSingle_nn u₀ v))
          (mul_nonneg hc1 (hSingle_nn u₁ v))) (mul_nonneg hc2 (hSingle_nn u₂ v))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
        exact hcs
      · simp only [mfgTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        rcases hv with ⟨hne0, hne1, hne2⟩
        dsimp only [u₀, u₁, u₂]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
          mul_zero, add_zero]
    let w : Fin N_keep → ℝ :=
      (1 / 3 : ℝ) • Pi.single u₀ 1 + (1 / 3 : ℝ) • Pi.single u₁ 1 + (1 / 3 : ℝ) • Pi.single u₂ 1
    let w' : Fin N_keep → ℝ :=
      (1 / 3 + ε * α₀) • Pi.single u₀ 1 + (1 / 3 + ε * α₁) • Pi.single u₁ 1 +
        (1 / 3 + ε * α₂) • Pi.single u₂ 1
    have hw_mem : w ∈ {z | ∃ i' : Fin 4, ∃ τ' ∈ trisD i',
        z ∈ zhSimplexCarrier N_keep (mfgTriFinset τ')} :=
      ⟨i, τ, hτ, hMemCarrier (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    have hw'_mem : w' ∈ {z | ∃ i' : Fin 4, ∃ τ' ∈ trisD i',
        z ∈ zhSimplexCarrier N_keep (mfgTriFinset τ')} :=
      ⟨i, τ, hτ, hMemCarrier _ _ _ hc0_nn hc1_nn hc2_nn (by
        calc (1 / 3 + ε * α₀) + (1 / 3 + ε * α₁) + (1 / 3 + ε * α₂)
            = 1 + ε * (α₀ + α₁ + α₂) := by ring
          _ = 1 := by rw [hsum]; ring)⟩
    let L_V : (Fin N_keep → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_V
    have hLV_eval : ∀ c₀ c₁ c₂ : ℝ,
        L_V (c₀ • Pi.single u₀ 1 + c₁ • Pi.single u₁ 1 + c₂ • Pi.single u₂ 1) =
          c₀ • pos_V u₀ + c₁ • pos_V u₁ + c₂ • pos_V u₂ := by
      intro c₀ c₁ c₂
      simp only [L_V, map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]
    have hLV_eq : L_V w' = L_V w := by
      dsimp only [w', w]
      rw [hLV_eval, hLV_eval]
      ext j
      have hqj := congrArg (fun x : R3 => x j) hQ_rel
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hqj ⊢
      nlinarith
    have hw_eq : w' = w := hSeam.2.1 hw'_mem hw_mem hLV_eq
    have hα0 : α₀ = 0 := by
      have hev := congrArg (fun f => f u₀) hw_eq
      simp only [w', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hu01, Pi.single_eq_of_ne hu02, mul_one, mul_zero, add_zero] at hev
      nlinarith
    have hα1 : α₁ = 0 := by
      have hev := congrArg (fun f => f u₁) hw_eq
      simp only [w', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hu01.symm, Pi.single_eq_of_ne hu12,
        mul_one, mul_zero, add_zero, zero_add] at hev
      nlinarith
    have hα2 : α₂ = 0 := by
      have hev := congrArg (fun f => f u₂) hw_eq
      simp only [w', w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hu02.symm, Pi.single_eq_of_ne hu12.symm,
        mul_one, mul_zero, zero_add] at hev
      nlinarith
    rcases hα_ne with h | h | h <;> exact h (by assumption)

  have hLatPos : ∀ (i lo hi : Fin 4) (q : Fin (N_keep + 12) × Fin (N_keep + 12) ×
      Fin (N_keep + 12) × Fin (N_keep + 12)),
      (lo, hi) ∈ mfgRidgePairs i →
      q ∈ mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i lo hi →
      0 < det3Vec (pos_graft q.2.1 - pos_graft q.1)
            (pos_graft q.2.2.1 - pos_graft q.1) (pos_graft q.2.2.2 - pos_graft q.1) := by
    intro i lo hi q hp hq
    have hp_props : lo < hi ∧ lo ≠ i ∧ hi ≠ i ∧
        ∃ m_star : Fin 4, m_star ≠ i ∧ m_star ≠ lo ∧ m_star ≠ hi := by
      revert hp
      fin_cases i <;> fin_cases lo <;> fin_cases hi <;> decide
    obtain ⟨h_lt, hlo_i, hhi_i, m_star, hm_i, hm_lo, hm_hi⟩ := hp_props
    have hlo_hi : lo ≠ hi := ne_of_lt h_lt
    obtain ⟨h2, _, hmem_ch, _, hlast, hmono⟩ := hSeam.2.2.2 lo hi h_lt
    let ch := ridgeCh lo hi
    have hSeg_coord : ∀ u ∈ ch, ∀ m : Fin 4, m ≠ lo → m ≠ hi →
        mheTetFaceCoord m (pos_V u) = (1 - r_mid) / 4 := by
      intro u hu m hmlo hmhi
      obtain ⟨_, a, b, _, _, hab, hpos_eq⟩ := (hmem_ch u).mp hu
      rw [← hpos_eq, hFaceCoord_aff2 m a b _ _ hab,
        hHomVert_coord r_mid lo m, hHomVert_coord r_mid hi m,
        if_neg hmlo, if_neg hmhi]
      calc a * ((1 - r_mid) / 4 + 0) + b * ((1 - r_mid) / 4 + 0)
          = (a + b) * ((1 - r_mid) / 4) := by ring
        _ = (1 - r_mid) / 4 := by rw [hab, one_mul]
    have hLatSumZero : ∀ (α₀ α₁ α₂ : ℝ) (Q₀ Q₁ Q₂ : R3),
        mheTetFaceCoord m_star Q₀ = mheTetFaceCoord i Q₀ →
        mheTetFaceCoord m_star Q₁ = mheTetFaceCoord i Q₁ →
        mheTetFaceCoord m_star Q₂ = mheTetFaceCoord i Q₂ →
        α₀ • (Q₀ - mfgFrustCent r'_3 r_mid i) +
          α₁ • (Q₁ - mfgFrustCent r'_3 r_mid i) +
          α₂ • (Q₂ - mfgFrustCent r'_3 r_mid i) = 0 →
        α₀ + α₁ + α₂ = 0 := by
      intro α₀ α₁ α₂ Q₀ Q₁ Q₂ hq0 hq1 hq2 hrel
      have hdi := hFaceDiff_lin α₀ α₁ α₂ Q₀ Q₁ Q₂ (mfgFrustCent r'_3 r_mid i) i hrel
      have hdm := hFaceDiff_lin α₀ α₁ α₂ Q₀ Q₁ Q₂ (mfgFrustCent r'_3 r_mid i) m_star hrel
      rw [hq0, hq1, hq2, hCent_coord i m_star, if_neg hm_i] at hdm
      rw [hCent_coord i i, if_pos rfl] at hdi
      nlinarith
    dsimp only [mfgLatPairTets] at hq
    rw [dif_pos h2] at hq
    rcases List.mem_append.mp hq with hq_seg | hq_cap
    · rcases List.mem_map.mp hq_seg with ⟨s, _, hq_eq⟩
      have hs0 : s.val < ch.length := Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)
      have hs1 : s.val + 1 < ch.length := Nat.add_lt_of_lt_sub s.isLt
      refine hOrientPos (mfgCentVert N_keep i) (mfgVr3Vert N_keep lo)
        (Fin.castAdd 12 (ch[s.val]'hs0)) (Fin.castAdd 12 (ch[s.val + 1]'hs1)) ?_ q hq_eq.symm
      rw [hPG_cent, hPG_vr3, hPG_cast, hPG_cast]
      intro hdet0
      obtain ⟨α₀, α₁, α₂, hα_ne, hrel⟩ := hLinDep3 _ _ _ hdet0
      have hu1_mem : ch[s.val]'hs0 ∈ ch := List.getElem_mem hs0
      have hu2_mem : ch[s.val + 1]'hs1 ∈ ch := List.getElem_mem hs1
      have hl0_i : mheTetFaceCoord i (wtHomTetVert r'_3 lo) = (1 - r'_3) / 4 := by
        rw [hHomVert_coord r'_3 lo i, if_neg hlo_i.symm, add_zero]
      have hl0_m : mheTetFaceCoord m_star (wtHomTetVert r'_3 lo) = (1 - r'_3) / 4 := by
        rw [hHomVert_coord r'_3 lo m_star, if_neg hm_lo, add_zero]
      have hl1_i : mheTetFaceCoord i (pos_V (ch[s.val]'hs0)) = (1 - r_mid) / 4 :=
        hSeg_coord _ hu1_mem i hlo_i.symm hhi_i.symm
      have hl1_m : mheTetFaceCoord m_star (pos_V (ch[s.val]'hs0)) = (1 - r_mid) / 4 :=
        hSeg_coord _ hu1_mem m_star hm_lo hm_hi
      have hl2_i : mheTetFaceCoord i (pos_V (ch[s.val + 1]'hs1)) = (1 - r_mid) / 4 :=
        hSeg_coord _ hu2_mem i hlo_i.symm hhi_i.symm
      have hl2_m : mheTetFaceCoord m_star (pos_V (ch[s.val + 1]'hs1)) = (1 - r_mid) / 4 :=
        hSeg_coord _ hu2_mem m_star hm_lo hm_hi
      have hsum : α₀ + α₁ + α₂ = 0 :=
        hLatSumZero α₀ α₁ α₂ _ _ _ (hl0_m.trans hl0_i.symm)
          (hl1_m.trans hl1_i.symm) (hl2_m.trans hl2_i.symm) hrel
      have hα0 : α₀ = 0 := by
        have hmi := hFaceHom_lin α₀ α₁ α₂ _ _ _ _ i hsum hrel
        rw [hl0_i, hl1_i, hl2_i] at hmi
        nlinarith
      have hhi_lt : mheTetFaceCoord hi (pos_V (ch[s.val]'hs0)) <
          mheTetFaceCoord hi (pos_V (ch[s.val + 1]'hs1)) :=
        (hmono s.val hs1).1
      have hα1 : α₁ = 0 := by
        have hmhi := hFaceHom_lin α₀ α₁ α₂ _ _ _ _ hi hsum hrel
        have hα2_eq : α₂ = -α₁ := by linarith
        rw [hα0, hα2_eq] at hmhi
        have hprod : α₁ * (mheTetFaceCoord hi (pos_V (ch[s.val]'hs0)) -
            mheTetFaceCoord hi (pos_V (ch[s.val + 1]'hs1))) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h1 | hdiff
        · exact h1
        · linarith
      have hα2 : α₂ = 0 := by linarith
      rcases hα_ne with h | h | h <;> exact h (by assumption)
    · simp only [List.mem_singleton] at hq_cap
      have hm_last : ch.length - 1 < ch.length := by dsimp [ch]; omega
      refine hOrientPos (mfgCentVert N_keep i) (mfgVr3Vert N_keep lo)
        (Fin.castAdd 12 (ch[ch.length - 1]'hm_last)) (mfgVr3Vert N_keep hi) ?_ q hq_cap
      rw [hPG_cent, hPG_vr3, hPG_cast, hPG_vr3, hlast hm_last]
      intro hdet0
      obtain ⟨α₀, α₁, α₂, hα_ne, hrel⟩ := hLinDep3 _ _ _ hdet0
      have hl0_i : mheTetFaceCoord i (wtHomTetVert r'_3 lo) = (1 - r'_3) / 4 := by
        rw [hHomVert_coord r'_3 lo i, if_neg hlo_i.symm, add_zero]
      have hl0_m : mheTetFaceCoord m_star (wtHomTetVert r'_3 lo) = (1 - r'_3) / 4 := by
        rw [hHomVert_coord r'_3 lo m_star, if_neg hm_lo, add_zero]
      have hl1_i : mheTetFaceCoord i (wtHomTetVert r_mid hi) = (1 - r_mid) / 4 := by
        rw [hHomVert_coord r_mid hi i, if_neg hhi_i.symm, add_zero]
      have hl1_m : mheTetFaceCoord m_star (wtHomTetVert r_mid hi) = (1 - r_mid) / 4 := by
        rw [hHomVert_coord r_mid hi m_star, if_neg hm_hi, add_zero]
      have hl2_i : mheTetFaceCoord i (wtHomTetVert r'_3 hi) = (1 - r'_3) / 4 := by
        rw [hHomVert_coord r'_3 hi i, if_neg hhi_i.symm, add_zero]
      have hl2_m : mheTetFaceCoord m_star (wtHomTetVert r'_3 hi) = (1 - r'_3) / 4 := by
        rw [hHomVert_coord r'_3 hi m_star, if_neg hm_hi, add_zero]
      have hsum : α₀ + α₁ + α₂ = 0 :=
        hLatSumZero α₀ α₁ α₂ _ _ _ (hl0_m.trans hl0_i.symm)
          (hl1_m.trans hl1_i.symm) (hl2_m.trans hl2_i.symm) hrel
      have hα1 : α₁ = 0 := by
        have hmi := hFaceHom_lin α₀ α₁ α₂ _ _ _ _ i hsum hrel
        rw [hl0_i, hl1_i, hl2_i] at hmi
        nlinarith
      have hα2 : α₂ = 0 := by
        have hmhi := hFaceHom_lin α₀ α₁ α₂ _ _ _ _ hi hsum hrel
        rw [hHomVert_coord r'_3 lo hi, hHomVert_coord r'_3 hi hi,
          if_neg hlo_hi.symm, if_pos rfl] at hmhi
        have hα0_eq : α₀ = -α₂ := by linarith
        rw [hα1, hα0_eq] at hmhi
        have hprod : α₂ * r'_3 = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h2z | hr0
        · exact h2z
        · linarith
      have hα0 : α₀ = 0 := by linarith
      rcases hα_ne with h | h | h <;> exact h (by assumption)

  simp only [mfgFrustAllTets, mfgFrustTets, List.mem_flatMap, List.mem_append,
    List.mem_singleton, or_assoc] at ht_all
  rcases ht_all with ⟨i, _, rfl | ht_top | ⟨p, hp, ht_p⟩⟩
  · exact hBotPos i
  · exact hTopPos i t ht_top
  · exact hLatPos i p.1 p.2 t hp ht_p


theorem mfg_frustum_sectors_gauge_and_trapezoid_bijection : ∀ (r₂ r'_3 r_mid : ℝ) (N_keep : ℕ) (V_mid : Finset (Fin N_keep))
      (pos_V : Fin N_keep → R3)
      (trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep))
      (ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep)),
      0 < r₂ → r₂ < r'_3 → r'_3 < r_mid → r_mid < 1 →
      IsMFGSeamSpec r_mid N_keep V_mid pos_V trisD ridgeCh →
      let pos_graft := mfgPosGraft r₂ r'_3 r_mid pos_V
      let graftMap := Fintype.linearCombination ℝ pos_graft
      let frustAll := mfgFrustAllTets r₂ r'_3 r_mid pos_V trisD ridgeCh
      let frustCarrier : Set (Fin (N_keep + 12) → ℝ) :=
        {w | ∃ t ∈ frustAll, w ∈ zhSimplexCarrier (N_keep + 12) (zhTetFinset t)}
      Set.InjOn graftMap frustCarrier ∧
      graftMap '' frustCarrier = wtClosedHomTet r_mid \ wtOpenHomTet r'_3 :=
by
  intro r₂ r'_3 r_mid N_keep V_mid pos_V trisD ridgeCh
    hr₂ hr'_3 hr_mid _hr_mid1 hSeam
    pos_graft graftMap frustAll frustCarrier
  have hr3p_pos : 0 < r'_3 := lt_trans hr₂ hr'_3
  have hrmid_pos : 0 < r_mid := lt_trans hr3p_pos hr_mid
  have hdiff_pos : 0 < r_mid - r'_3 := sub_pos.mpr hr_mid
  have hsum_pos : 0 < r'_3 + r_mid := add_pos hr3p_pos hrmid_pos
  have hdiff_ne : r_mid - r'_3 ≠ 0 := ne_of_gt hdiff_pos
  have hsum_ne : r'_3 + r_mid ≠ 0 := ne_of_gt hsum_pos
  have hr3p_ne : r'_3 ≠ 0 := ne_of_gt hr3p_pos
  have hrmid_ne : r_mid ≠ 0 := ne_of_gt hrmid_pos

  
  
  
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ j : Fin 3, P j := by
    intro P h0 h1 h2 j; fin_cases j <;> assumption

  have hOther3_cov : ∀ i m : Fin 4,
      m = i ∨ m = (mfgOther3 i).1 ∨ m = (mfgOther3 i).2.1 ∨ m = (mfgOther3 i).2.2 := by
    intro i m; fin_cases i <;> fin_cases m <;> decide

  have hOther3_ne : ∀ i : Fin 4,
      (mfgOther3 i).1 ≠ i ∧ (mfgOther3 i).2.1 ≠ i ∧ (mfgOther3 i).2.2 ≠ i ∧
      (mfgOther3 i).1 ≠ (mfgOther3 i).2.1 ∧ (mfgOther3 i).1 ≠ (mfgOther3 i).2.2 ∧
      (mfgOther3 i).2.1 ≠ (mfgOther3 i).2.2 := by
    intro i; fin_cases i <;> decide

  have hRidgePairs_info : ∀ (i lo hi : Fin 4), (lo, hi) ∈ mfgRidgePairs i →
      lo < hi ∧ lo ≠ i ∧ hi ≠ i ∧
      (mfgMinOther lo hi = i ∨ mfgMaxOther lo hi = i) ∧
      ((lo ≠ (mfgOther3 i).1 ∧ hi ≠ (mfgOther3 i).1) ∨
       (lo ≠ (mfgOther3 i).2.1 ∧ hi ≠ (mfgOther3 i).2.1) ∨
       (lo ≠ (mfgOther3 i).2.2 ∧ hi ≠ (mfgOther3 i).2.2)) := by
    intro i lo hi; fin_cases i <;> fin_cases lo <;> fin_cases hi <;> decide

  have hTrap_perm : ∀ lo hi : Fin 4, lo < hi →
      let i₁ := mfgMinOther lo hi
      let i₂ := mfgMaxOther lo hi
      lo ≠ hi ∧ i₁ ≠ lo ∧ i₁ ≠ hi ∧ i₂ ≠ lo ∧ i₂ ≠ hi ∧ i₁ ≠ i₂ ∧
      (∀ m : Fin 4, m = lo ∨ m = hi ∨ m = i₁ ∨ m = i₂) := by
    intro lo hi; fin_cases lo <;> fin_cases hi <;> decide

  have hCompRidge_spec : ∀ i m : Fin 4, m ≠ i →
      let p := mfgCompRidge i m
      p.1 < p.2 ∧ p ∈ mfgRidgePairs i ∧
      ((mfgMinOther p.1 p.2 = i ∧ mfgMaxOther p.1 p.2 = m) ∨
       (mfgMinOther p.1 p.2 = m ∧ mfgMaxOther p.1 p.2 = i)) := by
    intro i m; fin_cases i <;> fin_cases m <;> decide

  have hTwoRidges_dich : ∀ lo₁ hi₁ lo₂ hi₂ : Fin 4,
      lo₁ < hi₁ → lo₂ < hi₂ → (lo₁, hi₁) ≠ (lo₂, hi₂) →
      let j₁ := mfgMinOther lo₁ hi₁
      let j'₁ := mfgMaxOther lo₁ hi₁
      let j₂ := mfgMinOther lo₂ hi₂
      let j'₂ := mfgMaxOther lo₂ hi₂
      (∀ m : Fin 4, m = j₁ ∨ m = j'₁ ∨ m = j₂ ∨ m = j'₂) ∨
      ∃ k_star o₁ o₂ : Fin 4,
        ((lo₁ = k_star ∧ hi₁ = o₁) ∨ (lo₁ = o₁ ∧ hi₁ = k_star)) ∧
        ((lo₂ = k_star ∧ hi₂ = o₂) ∨ (lo₂ = o₂ ∧ hi₂ = k_star)) ∧
        (o₁ = j₂ ∨ o₁ = j'₂) ∧
        (o₂ = j₁ ∨ o₂ = j'₁) ∧
        k_star ≠ j₁ ∧ k_star ≠ j'₁ ∧ k_star ≠ j₂ ∧ k_star ≠ j'₂ := by
    intro lo₁ hi₁ lo₂ hi₂
    fin_cases lo₁ <;> fin_cases hi₁ <;> fin_cases lo₂ <;> fin_cases hi₂ <;> decide

  have hFace_ext : ∀ u₁ u₂ : R3,
      (∀ m : Fin 4, mheTetFaceCoord m u₁ = mheTetFaceCoord m u₂) → u₁ = u₂ := by
    intro u₁ u₂ h
    ext j
    refine @hFin3 (fun k => u₁ k = u₂ k) (h 1) (h 2) (h 3) j

  have hFin4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ j : Fin 4, P j := by
    intro P h0 h1 h2 h3 j; fin_cases j <;> assumption

  have hFin5 : ∀ {P : Fin 5 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → ∀ j : Fin 5, P j := by
    intro P h0 h1 h2 h3 h4 j; fin_cases j <;> assumption

  have hFaceSum4 : ∀ u : R3,
      mheTetFaceCoord 0 u + mheTetFaceCoord 1 u + mheTetFaceCoord 2 u + mheTetFaceCoord 3 u = 1 := by
    intro u; dsimp [mheTetFaceCoord]; ring

  have hFaceSum_other3 : ∀ (i : Fin 4) (u : R3),
      mheTetFaceCoord i u + mheTetFaceCoord (mfgOther3 i).1 u +
        mheTetFaceCoord (mfgOther3 i).2.1 u + mheTetFaceCoord (mfgOther3 i).2.2 u = 1 := by
    intro i u
    have hO3_vals : ∀ k : Fin 4,
        (k = 0 ∧ mfgOther3 k = (1, 2, 3)) ∨
        (k = 1 ∧ mfgOther3 k = (0, 2, 3)) ∨
        (k = 2 ∧ mfgOther3 k = (0, 1, 3)) ∨
        (k = 3 ∧ mfgOther3 k = (0, 1, 2)) := by
      intro k; fin_cases k <;> decide
    rcases hO3_vals i with ⟨hk, ho⟩ | ⟨hk, ho⟩ | ⟨hk, ho⟩ | ⟨hk, ho⟩ <;>
      (rw [ho, hk]; dsimp only; linarith [hFaceSum4 u])

  have hFaceSum_trap : ∀ (lo hi : Fin 4), lo < hi → ∀ u : R3,
      mheTetFaceCoord lo u + mheTetFaceCoord hi u +
        mheTetFaceCoord (mfgMinOther lo hi) u + mheTetFaceCoord (mfgMaxOther lo hi) u = 1 := by
    intro lo hi hlt u
    have hPerm_idx : ∀ a b : Fin 4, a < b →
        (a = 0 ∧ b = 1 ∧ mfgMinOther a b = 2 ∧ mfgMaxOther a b = 3) ∨
        (a = 0 ∧ b = 2 ∧ mfgMinOther a b = 1 ∧ mfgMaxOther a b = 3) ∨
        (a = 0 ∧ b = 3 ∧ mfgMinOther a b = 1 ∧ mfgMaxOther a b = 2) ∨
        (a = 1 ∧ b = 2 ∧ mfgMinOther a b = 0 ∧ mfgMaxOther a b = 3) ∨
        (a = 1 ∧ b = 3 ∧ mfgMinOther a b = 0 ∧ mfgMaxOther a b = 2) ∨
        (a = 2 ∧ b = 3 ∧ mfgMinOther a b = 0 ∧ mfgMaxOther a b = 1) := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    rcases hPerm_idx lo hi hlt with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      (rw [h3, h4, h1, h2]; linarith [hFaceSum4 u])

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α ≤ 1
        rw [← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α < 1
        rw [← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hFaceCoord_comb : ∀ {k : ℕ} (m : Fin 4) (w : Fin k → ℝ) (p : Fin k → R3),
      (∑ i : Fin k, w i) = 1 →
      mheTetFaceCoord m (∑ i : Fin k, w i • p i) =
        ∑ i : Fin k, w i * mheTetFaceCoord m (p i) := by
    intro k m w p hw
    have hc : ∀ j : Fin 3, (∑ i : Fin k, w i • p i) j = ∑ i : Fin k, w i * (p i j) := by
      intro j
      change (∑ i : Fin k, w i • p i).ofLp j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    fin_cases m
    · dsimp [mheTetFaceCoord]
      rw [hc 0, hc 1, hc 2]
      calc 1 - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2)
          = (∑ i, w i) - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2) := by
              rw [hw]
        _ = ∑ i, (w i - w i * p i 0 - w i * p i 1 - w i * p i 2) := by
              simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ i, w i * (1 - p i 0 - p i 1 - p i 2) :=
              Finset.sum_congr rfl fun i _ => by ring
    · dsimp [mheTetFaceCoord]; exact hc 0
    · dsimp [mheTetFaceCoord]; exact hc 1
    · dsimp [mheTetFaceCoord]; exact hc 2

  have hFaceCoord_aff2 : ∀ (m : Fin 4) (a b : ℝ) (p q : R3),
      a + b = 1 →
      mheTetFaceCoord m (a • p + b • q) = a * mheTetFaceCoord m p + b * mheTetFaceCoord m q := by
    intro m a b p q hab
    have ha : a = 1 - b := by linarith
    subst ha
    fin_cases m <;> simp [mheTetFaceCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hFaceCoord_aff3 : ∀ (m : Fin 4) (a b c : ℝ) (p₀ p₁ p₂ : R3),
      a + b + c = 1 →
      mheTetFaceCoord m (a • p₀ + b • p₁ + c • p₂) =
        a * mheTetFaceCoord m p₀ + b * mheTetFaceCoord m p₁ + c * mheTetFaceCoord m p₂ := by
    intro m a b c p₀ p₁ p₂ habc
    have ha : a = 1 - b - c := by linarith
    subst ha
    fin_cases m <;> simp [mheTetFaceCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hFaceCoord_ray : ∀ (m : Fin 4) (c u : R3) (t : ℝ),
      mheTetFaceCoord m (c + t • (u - c)) =
        mheTetFaceCoord m c + t * (mheTetFaceCoord m u - mheTetFaceCoord m c) := by
    intro m c u t
    fin_cases m <;>
      simp [mheTetFaceCoord, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
      ring

  have hHomVert_coord : ∀ (α : ℝ) (j m : Fin 4),
      mheTetFaceCoord m (wtHomTetVert α j) = (1 - α) / 4 + if m = j then α else 0 := by
    intro α j m
    fin_cases j <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, mheTetFaceCoord, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hCent_coord : ∀ (i m : Fin 4),
      mheTetFaceCoord m (mfgFrustCent r'_3 r_mid i) =
        if m = i then (2 - r'_3 - r_mid) / 8 else (6 + r'_3 + r_mid) / 24 := by
    intro i m
    fin_cases i <;> fin_cases m <;>
      simp [mfgFrustCent, mfgOther3, wtHomTetVert, wtBary3, mheTetFaceCoord,
        BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hPos_cast : ∀ u : Fin N_keep, pos_graft (Fin.castAdd 12 u) = pos_V u :=
    fun u => Fin.addCases_left u

  have hPos_cent : ∀ i : Fin 4, pos_graft (mfgCentVert N_keep i) = mfgFrustCent r'_3 r_mid i := by
    intro i
    have h_add : pos_graft (mfgCentVert N_keep i) = mfgNewPos r₂ r'_3 r_mid ⟨i.val, by omega⟩ :=
      Fin.addCases_right _
    rw [h_add]
    dsimp [mfgNewPos]
    rw [dif_pos i.isLt]

  have hPos_vr3 : ∀ j : Fin 4, pos_graft (mfgVr3Vert N_keep j) = wtHomTetVert r'_3 j := by
    intro j
    have hj_lt : j.val < 4 := j.isLt
    have h_add : pos_graft (mfgVr3Vert N_keep j) = mfgNewPos r₂ r'_3 r_mid ⟨4 + j.val, by omega⟩ :=
      Fin.addCases_right _
    rw [h_add]
    dsimp [mfgNewPos]
    have hnot4 : ¬ (4 + j.val < 4) := by omega
    have hlt8 : 4 + j.val < 8 := by omega
    rw [dif_neg hnot4, dif_pos hlt8]
    congr 1
    ext; dsimp; omega

  have hInj_cast : Function.Injective (Fin.castAdd 12 : Fin N_keep → Fin (N_keep + 12)) :=
    Fin.castAdd_injective N_keep 12

  have hInj_vr3 : Function.Injective (mfgVr3Vert N_keep) := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    simp only [mfgVr3Vert, Fin.coe_natAdd] at hv
    exact Fin.ext (by omega)

  have hCast_ne_vr3 : ∀ (u : Fin N_keep) (j : Fin 4), Fin.castAdd 12 u ≠ mfgVr3Vert N_keep j := by
    intro u j h
    have hv := congrArg Fin.val h
    simp only [mfgVr3Vert, Fin.coe_castAdd, Fin.coe_natAdd] at hv
    have := u.isLt; omega

  have hCast_ne_cent : ∀ (u : Fin N_keep) (i : Fin 4), Fin.castAdd 12 u ≠ mfgCentVert N_keep i := by
    intro u i h
    have hv := congrArg Fin.val h
    simp only [mfgCentVert, Fin.coe_castAdd, Fin.coe_natAdd] at hv
    have := u.isLt; omega

  have hVr3_ne_cent : ∀ (j i : Fin 4), mfgVr3Vert N_keep j ≠ mfgCentVert N_keep i := by
    intro j i h
    have hv := congrArg Fin.val h
    simp only [mfgVr3Vert, mfgCentVert, Fin.coe_natAdd] at hv
    have := i.isLt; omega

  
  
  
  have hCollar_cover :
      (⋃ i : Fin 4, mfsFrustSector r'_3 r_mid i) = wtClosedHomTet r_mid \ wtOpenHomTet r'_3 := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_diff]
    constructor
    · rintro ⟨i, hi_lo, hi_hi, hi_min⟩
      refine ⟨(hClosedHom_iff hrmid_pos u).mpr fun m => le_trans hi_lo (hi_min m), ?_⟩
      intro hu_open
      have hi_gt := (hOpenHom_iff hr3p_pos u).mp hu_open i
      linarith
    · rintro ⟨hu_cl, hu_not_op⟩
      obtain ⟨i, _, hi_min⟩ :=
        Finset.exists_min_image Finset.univ (fun m : Fin 4 => mheTetFaceCoord m u)
          Finset.univ_nonempty
      have h_not_all : ¬ ∀ m : Fin 4, (1 - r'_3) / 4 < mheTetFaceCoord m u :=
        fun hall => hu_not_op ((hOpenHom_iff hr3p_pos u).mpr hall)
      push_neg at h_not_all
      rcases h_not_all with ⟨m₀, hm₀⟩
      exact ⟨i, (hClosedHom_iff hrmid_pos u).mp hu_cl i,
        le_trans (hi_min m₀ (Finset.mem_univ m₀)) hm₀,
        fun m => hi_min m (Finset.mem_univ m)⟩

  have hGauge_le_iff : ∀ (i : Fin 4) (u : R3) (M : ℝ),
      mfsSectorGauge r'_3 r_mid i u ≤ M ↔ ∀ α : Fin 5, mfsGaugeFunc r'_3 r_mid i α u ≤ M := by
    intro i u M
    dsimp [mfsSectorGauge]
    simp only [max_le_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3, h4⟩ α
      fin_cases α <;> assumption
    · intro h
      exact ⟨⟨h 0, h 1⟩, h 2, h 3, h 4⟩

  have hFunc_le_gauge : ∀ (i : Fin 4) (α : Fin 5) (u : R3),
      mfsGaugeFunc r'_3 r_mid i α u ≤ mfsSectorGauge r'_3 r_mid i u :=
    fun i α u => (hGauge_le_iff i u _).mp le_rfl α

  have hGF : ∀ (i : Fin 4) (u : R3),
      mfsGaugeFunc r'_3 r_mid i 0 u =
        8 * (mheTetFaceCoord i u - (2 - r'_3 - r_mid) / 8) / (r_mid - r'_3) ∧
      mfsGaugeFunc r'_3 r_mid i 1 u =
        8 * ((2 - r'_3 - r_mid) / 8 - mheTetFaceCoord i u) / (r_mid - r'_3) ∧
      mfsGaugeFunc r'_3 r_mid i 2 u =
        1 - 6 * (mheTetFaceCoord (mfgOther3 i).1 u - mheTetFaceCoord i u) / (r'_3 + r_mid) ∧
      mfsGaugeFunc r'_3 r_mid i 3 u =
        1 - 6 * (mheTetFaceCoord (mfgOther3 i).2.1 u - mheTetFaceCoord i u) / (r'_3 + r_mid) ∧
      mfsGaugeFunc r'_3 r_mid i 4 u =
        1 - 6 * (mheTetFaceCoord (mfgOther3 i).2.2 u - mheTetFaceCoord i u) / (r'_3 + r_mid) := by
    intro i u
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

  have hGauge_nonneg : ∀ (i : Fin 4) (u : R3), 0 ≤ mfsSectorGauge r'_3 r_mid i u := by
    intro i u
    have h0 := hFunc_le_gauge i 0 u
    have h1 := hFunc_le_gauge i 1 u
    have hsum0 : mfsGaugeFunc r'_3 r_mid i 0 u + mfsGaugeFunc r'_3 r_mid i 1 u = 0 := by
      rw [(hGF i u).1, (hGF i u).2.1]; ring
    linarith

  have hcdiff : (6 + r'_3 + r_mid) / 24 - (2 - r'_3 - r_mid) / 8 = (r'_3 + r_mid) / 6 := by
    ring

  have hFunc_cent : ∀ (i : Fin 4) (α : Fin 5),
      mfsGaugeFunc r'_3 r_mid i α (mfgFrustCent r'_3 r_mid i) = 0 := by
    intro i α
    obtain ⟨hne1, hne2, hne3, _, _, _⟩ := hOther3_ne i
    let c := mfgFrustCent r'_3 r_mid i
    refine @hFin5 (fun β => mfsGaugeFunc r'_3 r_mid i β c = 0) ?_ ?_ ?_ ?_ ?_ α
    · rw [(hGF i c).1, hCent_coord i i, if_pos rfl]; ring
    · rw [(hGF i c).2.1, hCent_coord i i, if_pos rfl]; ring
    · rw [(hGF i c).2.2.1, hCent_coord i (mfgOther3 i).1, hCent_coord i i,
        if_neg hne1, if_pos rfl, hcdiff]
      field_simp [hsum_ne]; ring
    · rw [(hGF i c).2.2.2.1, hCent_coord i (mfgOther3 i).2.1, hCent_coord i i,
        if_neg hne2, if_pos rfl, hcdiff]
      field_simp [hsum_ne]; ring
    · rw [(hGF i c).2.2.2.2, hCent_coord i (mfgOther3 i).2.2, hCent_coord i i,
        if_neg hne3, if_pos rfl, hcdiff]
      field_simp [hsum_ne]; ring

  have hGauge_eq_zero_iff : ∀ (i : Fin 4) (u : R3),
      mfsSectorGauge r'_3 r_mid i u = 0 ↔ u = mfgFrustCent r'_3 r_mid i := by
    intro i u
    constructor
    · intro h0
      have hle : ∀ α : Fin 5, mfsGaugeFunc r'_3 r_mid i α u ≤ 0 :=
        (hGauge_le_iff i u 0).mp (le_of_eq h0)
      have hf0 := hle 0; have hf1 := hle 1; have hf2 := hle 2; have hf3 := hle 3; have hf4 := hle 4
      rw [(hGF i u).1, div_le_iff₀ hdiff_pos, zero_mul] at hf0
      rw [(hGF i u).2.1, div_le_iff₀ hdiff_pos, zero_mul] at hf1
      rw [(hGF i u).2.2.1] at hf2
      rw [(hGF i u).2.2.2.1] at hf3
      rw [(hGF i u).2.2.2.2] at hf4
      have hli_eq : mheTetFaceCoord i u = (2 - r'_3 - r_mid) / 8 := by linarith
      have hk1 : (6 + r'_3 + r_mid) / 24 ≤ mheTetFaceCoord (mfgOther3 i).1 u := by
        have hsub : 1 ≤ 6 * (mheTetFaceCoord (mfgOther3 i).1 u - mheTetFaceCoord i u) / (r'_3 + r_mid) := by
          linarith
        rw [le_div_iff₀ hsum_pos, one_mul, hli_eq] at hsub
        linarith
      have hk2 : (6 + r'_3 + r_mid) / 24 ≤ mheTetFaceCoord (mfgOther3 i).2.1 u := by
        have hsub : 1 ≤ 6 * (mheTetFaceCoord (mfgOther3 i).2.1 u - mheTetFaceCoord i u) / (r'_3 + r_mid) := by
          linarith
        rw [le_div_iff₀ hsum_pos, one_mul, hli_eq] at hsub
        linarith
      have hk3 : (6 + r'_3 + r_mid) / 24 ≤ mheTetFaceCoord (mfgOther3 i).2.2 u := by
        have hsub : 1 ≤ 6 * (mheTetFaceCoord (mfgOther3 i).2.2 u - mheTetFaceCoord i u) / (r'_3 + r_mid) := by
          linarith
        rw [le_div_iff₀ hsum_pos, one_mul, hli_eq] at hsub
        linarith
      have hsum_u := hFaceSum_other3 i u
      refine hFace_ext u (mfgFrustCent r'_3 r_mid i) fun m => ?_
      rw [hCent_coord]
      rcases hOther3_cov i m with rfl | rfl | rfl | rfl
      · rw [if_pos rfl]; exact hli_eq
      · rw [if_neg (hOther3_ne i).1]; linarith
      · rw [if_neg (hOther3_ne i).2.1]; linarith
      · rw [if_neg (hOther3_ne i).2.2.1]; linarith
    · rintro rfl
      exact le_antisymm ((hGauge_le_iff i _ 0).mpr fun α => le_of_eq (hFunc_cent i α))
        (hGauge_nonneg i _)

  have hFunc_ray : ∀ (i : Fin 4) (α : Fin 5) (u : R3) (t : ℝ),
      mfsGaugeFunc r'_3 r_mid i α
          (mfgFrustCent r'_3 r_mid i + t • (u - mfgFrustCent r'_3 r_mid i)) =
        t * mfsGaugeFunc r'_3 r_mid i α u := by
    intro i α u t
    obtain ⟨hne1, hne2, hne3, _, _, _⟩ := hOther3_ne i
    let c := mfgFrustCent r'_3 r_mid i
    let ut := c + t • (u - c)
    have hci : mheTetFaceCoord i c = (2 - r'_3 - r_mid) / 8 := by
      dsimp [c]; rw [hCent_coord, if_pos rfl]
    have hRay_k : ∀ k : Fin 4, k ≠ i →
        1 - 6 * (mheTetFaceCoord k ut - mheTetFaceCoord i ut) / (r'_3 + r_mid) =
          t * (1 - 6 * (mheTetFaceCoord k u - mheTetFaceCoord i u) / (r'_3 + r_mid)) := by
      intro k hki
      have hck : mheTetFaceCoord k c = (6 + r'_3 + r_mid) / 24 := by
        dsimp [c]; rw [hCent_coord, if_neg hki]
      have hdiff_ut : mheTetFaceCoord k ut - mheTetFaceCoord i ut =
          (r'_3 + r_mid) / 6 + t * ((mheTetFaceCoord k u - mheTetFaceCoord i u) -
            (r'_3 + r_mid) / 6) := by
        dsimp [ut]
        rw [hFaceCoord_ray k c u t, hFaceCoord_ray i c u t, hck, hci]
        linarith [hcdiff]
      rw [hdiff_ut]
      field_simp [hsum_ne]; ring
    refine @hFin5 (fun β => mfsGaugeFunc r'_3 r_mid i β ut = t * mfsGaugeFunc r'_3 r_mid i β u)
      ?_ ?_ ?_ ?_ ?_ α
    · rw [(hGF i ut).1, (hGF i u).1]; dsimp [ut]; rw [hFaceCoord_ray i c u t, hci]
      field_simp [hdiff_ne]; ring
    · rw [(hGF i ut).2.1, (hGF i u).2.1]; dsimp [ut]; rw [hFaceCoord_ray i c u t, hci]
      field_simp [hdiff_ne]; ring
    · rw [(hGF i ut).2.2.1, (hGF i u).2.2.1]; exact hRay_k _ hne1
    · rw [(hGF i ut).2.2.2.1, (hGF i u).2.2.2.1]; exact hRay_k _ hne2
    · rw [(hGF i ut).2.2.2.2, (hGF i u).2.2.2.2]; exact hRay_k _ hne3

  have hGauge_ray : ∀ (i : Fin 4) (u : R3) (t : ℝ), 0 ≤ t →
      mfsSectorGauge r'_3 r_mid i
          (mfgFrustCent r'_3 r_mid i + t • (u - mfgFrustCent r'_3 r_mid i)) =
        t * mfsSectorGauge r'_3 r_mid i u := by
    intro i u t ht
    dsimp [mfsSectorGauge]
    rw [hFunc_ray i 0 u t, hFunc_ray i 1 u t, hFunc_ray i 2 u t, hFunc_ray i 3 u t,
      hFunc_ray i 4 u t]
    simp only [← mul_max_of_nonneg _ _ ht]

  have hFunc_le_one_iff : ∀ (i : Fin 4) (u : R3),
      (mfsGaugeFunc r'_3 r_mid i 0 u ≤ 1 ↔ mheTetFaceCoord i u ≤ (1 - r'_3) / 4) ∧
      (mfsGaugeFunc r'_3 r_mid i 1 u ≤ 1 ↔ (1 - r_mid) / 4 ≤ mheTetFaceCoord i u) ∧
      (mfsGaugeFunc r'_3 r_mid i 2 u ≤ 1 ↔ mheTetFaceCoord i u ≤ mheTetFaceCoord (mfgOther3 i).1 u) ∧
      (mfsGaugeFunc r'_3 r_mid i 3 u ≤ 1 ↔ mheTetFaceCoord i u ≤ mheTetFaceCoord (mfgOther3 i).2.1 u) ∧
      (mfsGaugeFunc r'_3 r_mid i 4 u ≤ 1 ↔ mheTetFaceCoord i u ≤ mheTetFaceCoord (mfgOther3 i).2.2 u) := by
    intro i u
    have hLat_le : ∀ k : Fin 4,
        1 - 6 * (mheTetFaceCoord k u - mheTetFaceCoord i u) / (r'_3 + r_mid) ≤ 1 ↔
          mheTetFaceCoord i u ≤ mheTetFaceCoord k u := by
      intro k
      constructor
      · intro h
        have h0 : 0 ≤ 6 * (mheTetFaceCoord k u - mheTetFaceCoord i u) / (r'_3 + r_mid) := by
          linarith
        rw [div_nonneg_iff] at h0
        rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      · intro h
        have h0 : 0 ≤ 6 * (mheTetFaceCoord k u - mheTetFaceCoord i u) / (r'_3 + r_mid) :=
          div_nonneg (by linarith) (le_of_lt hsum_pos)
        linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [(hGF i u).1, div_le_one hdiff_pos]; constructor <;> intro h <;> linarith
    · rw [(hGF i u).2.1, div_le_one hdiff_pos]; constructor <;> intro h <;> linarith
    · rw [(hGF i u).2.2.1]; exact hLat_le _
    · rw [(hGF i u).2.2.2.1]; exact hLat_le _
    · rw [(hGF i u).2.2.2.2]; exact hLat_le _

  have hGauge_le_one_iff : ∀ (i : Fin 4) (u : R3),
      mfsSectorGauge r'_3 r_mid i u ≤ 1 ↔ u ∈ mfsFrustSector r'_3 r_mid i := by
    intro i u
    rw [hGauge_le_iff]
    obtain ⟨e0, e1, e2, e3, e4⟩ := hFunc_le_one_iff i u
    constructor
    · intro hall
      refine ⟨e1.mp (hall 1), e0.mp (hall 0), fun m => ?_⟩
      rcases hOther3_cov i m with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact e2.mp (hall 2)
      · exact e3.mp (hall 3)
      · exact e4.mp (hall 4)
    · rintro ⟨hlo, hhi, hmin⟩ α
      refine @hFin5 (fun β => mfsGaugeFunc r'_3 r_mid i β u ≤ 1) ?_ ?_ ?_ ?_ ?_ α
      · exact e0.mpr hhi
      · exact e1.mpr hlo
      · exact e2.mpr (hmin _)
      · exact e3.mpr (hmin _)
      · exact e4.mpr (hmin _)

  have hFunc_eq_one_iff : ∀ (i : Fin 4) (u : R3),
      (mfsGaugeFunc r'_3 r_mid i 0 u = 1 ↔ mheTetFaceCoord i u = (1 - r'_3) / 4) ∧
      (mfsGaugeFunc r'_3 r_mid i 1 u = 1 ↔ mheTetFaceCoord i u = (1 - r_mid) / 4) ∧
      (mfsGaugeFunc r'_3 r_mid i 2 u = 1 ↔ mheTetFaceCoord (mfgOther3 i).1 u = mheTetFaceCoord i u) ∧
      (mfsGaugeFunc r'_3 r_mid i 3 u = 1 ↔ mheTetFaceCoord (mfgOther3 i).2.1 u = mheTetFaceCoord i u) ∧
      (mfsGaugeFunc r'_3 r_mid i 4 u = 1 ↔ mheTetFaceCoord (mfgOther3 i).2.2 u = mheTetFaceCoord i u) := by
    intro i u
    have hLat_eq : ∀ k : Fin 4,
        1 - 6 * (mheTetFaceCoord k u - mheTetFaceCoord i u) / (r'_3 + r_mid) = 1 ↔
          mheTetFaceCoord k u = mheTetFaceCoord i u := by
      intro k
      constructor
      · intro h
        have h0 : 6 * (mheTetFaceCoord k u - mheTetFaceCoord i u) / (r'_3 + r_mid) = 0 := by
          linarith
        rcases div_eq_zero_iff.mp h0 with h1 | h2 <;> linarith
      · intro h; rw [h]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [(hGF i u).1, div_eq_one_iff_eq hdiff_ne]; constructor <;> intro h <;> linarith
    · rw [(hGF i u).2.1, div_eq_one_iff_eq hdiff_ne]; constructor <;> intro h <;> linarith
    · rw [(hGF i u).2.2.1]; exact hLat_eq _
    · rw [(hGF i u).2.2.2.1]; exact hLat_eq _
    · rw [(hGF i u).2.2.2.2]; exact hLat_eq _

  have hGauge_eq_one_elim : ∀ (i : Fin 4) (u : R3),
      mfsSectorGauge r'_3 r_mid i u = 1 →
      u ∈ mfsFrustSector r'_3 r_mid i ∧
      (mheTetFaceCoord i u = (1 - r'_3) / 4 ∨
       mheTetFaceCoord i u = (1 - r_mid) / 4 ∨
       ∃ m : Fin 4, m ≠ i ∧ mheTetFaceCoord m u = mheTetFaceCoord i u) := by
    intro i u h1
    have hsec : u ∈ mfsFrustSector r'_3 r_mid i := (hGauge_le_one_iff i u).mp (le_of_eq h1)
    have hle_all : ∀ α : Fin 5, mfsGaugeFunc r'_3 r_mid i α u ≤ 1 :=
      (hGauge_le_iff i u 1).mp (le_of_eq h1)
    have hge1 : 1 ≤ mfsSectorGauge r'_3 r_mid i u := le_of_eq h1.symm
    dsimp [mfsSectorGauge] at hge1
    simp only [le_max_iff] at hge1
    obtain ⟨eq0, eq1, eq2, eq3, eq4⟩ := hFunc_eq_one_iff i u
    obtain ⟨hne1, hne2, hne3, _, _, _⟩ := hOther3_ne i
    refine ⟨hsec, ?_⟩
    rcases hge1 with (hg0 | hg1) | hg2 | hg3 | hg4
    · exact Or.inl (eq0.mp (le_antisymm (hle_all 0) hg0))
    · exact Or.inr (Or.inl (eq1.mp (le_antisymm (hle_all 1) hg1)))
    · exact Or.inr (Or.inr ⟨(mfgOther3 i).1, hne1, eq2.mp (le_antisymm (hle_all 2) hg2)⟩)
    · exact Or.inr (Or.inr ⟨(mfgOther3 i).2.1, hne2, eq3.mp (le_antisymm (hle_all 3) hg3)⟩)
    · exact Or.inr (Or.inr ⟨(mfgOther3 i).2.2, hne3, eq4.mp (le_antisymm (hle_all 4) hg4)⟩)

  have hFunc_comb : ∀ {k : ℕ} (i : Fin 4) (α : Fin 5) (w : Fin k → ℝ) (p : Fin k → R3),
      (∑ j : Fin k, w j) = 1 →
      mfsGaugeFunc r'_3 r_mid i α (∑ j : Fin k, w j • p j) =
        ∑ j : Fin k, w j * mfsGaugeFunc r'_3 r_mid i α (p j) := by
    intro k i α w p hw
    let S := ∑ j : Fin k, w j • p j
    have hLat_comb : ∀ m : Fin 4,
        1 - 6 * (mheTetFaceCoord m S - mheTetFaceCoord i S) / (r'_3 + r_mid) =
          ∑ j : Fin k, w j *
            (1 - 6 * (mheTetFaceCoord m (p j) - mheTetFaceCoord i (p j)) / (r'_3 + r_mid)) := by
      intro m
      dsimp [S]
      rw [hFaceCoord_comb m w p hw, hFaceCoord_comb i w p hw]
      calc 1 - 6 * ((∑ j, w j * mheTetFaceCoord m (p j)) -
              (∑ j, w j * mheTetFaceCoord i (p j))) / (r'_3 + r_mid)
          = (∑ j, w j) - (∑ j, w j * (6 * (mheTetFaceCoord m (p j) -
              mheTetFaceCoord i (p j)) / (r'_3 + r_mid))) := by
              rw [hw, ← Finset.sum_sub_distrib]
              congr 1
              rw [Finset.mul_sum, Finset.sum_div]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, w j * (1 - 6 * (mheTetFaceCoord m (p j) -
              mheTetFaceCoord i (p j)) / (r'_3 + r_mid)) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
    refine @hFin5 (fun β => mfsGaugeFunc r'_3 r_mid i β S =
      ∑ j : Fin k, w j * mfsGaugeFunc r'_3 r_mid i β (p j)) ?_ ?_ ?_ ?_ ?_ α
    · rw [(hGF i S).1]
      simp only [Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (hGF i (p j)).1]
      dsimp [S]; rw [hFaceCoord_comb i w p hw]
      calc 8 * ((∑ j, w j * mheTetFaceCoord i (p j)) - (2 - r'_3 - r_mid) / 8) / (r_mid - r'_3)
          = 8 * ((∑ j, w j * mheTetFaceCoord i (p j)) -
              (∑ j, w j) * ((2 - r'_3 - r_mid) / 8)) / (r_mid - r'_3) := by rw [hw, one_mul]
        _ = (∑ j, w j * (8 * (mheTetFaceCoord i (p j) - (2 - r'_3 - r_mid) / 8))) / (r_mid - r'_3) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, w j * (8 * (mheTetFaceCoord i (p j) - (2 - r'_3 - r_mid) / 8) / (r_mid - r'_3)) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    · rw [(hGF i S).2.1]
      simp only [Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (hGF i (p j)).2.1]
      dsimp [S]; rw [hFaceCoord_comb i w p hw]
      calc 8 * ((2 - r'_3 - r_mid) / 8 - (∑ j, w j * mheTetFaceCoord i (p j))) / (r_mid - r'_3)
          = 8 * ((∑ j, w j) * ((2 - r'_3 - r_mid) / 8) -
              (∑ j, w j * mheTetFaceCoord i (p j))) / (r_mid - r'_3) := by rw [hw, one_mul]
        _ = (∑ j, w j * (8 * ((2 - r'_3 - r_mid) / 8 - mheTetFaceCoord i (p j)))) / (r_mid - r'_3) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j, w j * (8 * ((2 - r'_3 - r_mid) / 8 - mheTetFaceCoord i (p j)) / (r_mid - r'_3)) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    · rw [(hGF i S).2.2.1, hLat_comb (mfgOther3 i).1]
      exact Finset.sum_congr rfl fun j _ => by rw [(hGF i (p j)).2.2.1]
    · rw [(hGF i S).2.2.2.1, hLat_comb (mfgOther3 i).2.1]
      exact Finset.sum_congr rfl fun j _ => by rw [(hGF i (p j)).2.2.2.1]
    · rw [(hGF i S).2.2.2.2, hLat_comb (mfgOther3 i).2.2]
      exact Finset.sum_congr rfl fun j _ => by rw [(hGF i (p j)).2.2.2.2]

  
  
  
  have hOrient_finset : ∀ {n : ℕ} (P : Fin n → R3) (a b c d : Fin n),
      zhTetFinset (mfgOrientPos P a b c d) = insert a ({b, c, d} : Finset (Fin n)) := by
    intro n P a b c d
    dsimp only [mfgOrientPos]
    split_ifs <;> (ext v; dsimp [zhTetFinset]; simp; try tauto)

  have hLatPair_map : ∀ (i lo hi : Fin 4),
      (mfgLatPairTets r₂ r'_3 r_mid pos_V ridgeCh i lo hi).map zhTetFinset =
        (mfsLatPairFinsets N_keep ridgeCh lo hi).map (insert (mfgCentVert N_keep i)) := by
    intro i lo hi
    dsimp only [mfgLatPairTets, mfsLatPairFinsets]
    by_cases h2 : 2 ≤ (ridgeCh lo hi).length
    · rw [dif_pos h2, dif_pos h2, List.map_append, List.map_append, List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun s _ => ?_
        dsimp only [Function.comp]
        exact hOrient_finset _ _ _ _ _
      · simp only [List.map_cons, List.map_nil]
        rw [hOrient_finset]
    · rw [dif_neg h2, dif_neg h2]
      rfl

  have hFrustTets_map : ∀ i : Fin 4,
      (mfgFrustTets r₂ r'_3 r_mid pos_V trisD ridgeCh i).map zhTetFinset =
        (mfsSectorBdryFinsets N_keep trisD ridgeCh i).map (insert (mfgCentVert N_keep i)) := by
    intro i
    dsimp only [mfgFrustTets, mfsSectorBdryFinsets, mfgBotTet, mfsBotFinset,
      mfgTopTets, mfsTopFinset, mfgRidgePairs]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.map_cons, List.map_nil, List.map_map]
    rw [hOrient_finset]
    congr 1
    congr 1
    · refine List.map_congr_left fun τ _ => ?_
      dsimp only [Function.comp]
      exact hOrient_finset _ _ _ _ _
    · rw [hLatPair_map, hLatPair_map, hLatPair_map]

  have hFrustCarrier_iff : ∀ w : Fin (N_keep + 12) → ℝ,
      w ∈ frustCarrier ↔
        ∃ (i : Fin 4) (B : Finset (Fin (N_keep + 12))),
          B ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i ∧
          w ∈ zhSimplexCarrier (N_keep + 12) (insert (mfgCentVert N_keep i) B) := by
    intro w
    dsimp only [frustCarrier, frustAll, mfgFrustAllTets]
    constructor
    · rintro ⟨t, ht_all, hwt⟩
      rcases List.mem_flatMap.mp ht_all with ⟨i, _, ht_i⟩
      have hmem_map : zhTetFinset t ∈
          (mfgFrustTets r₂ r'_3 r_mid pos_V trisD ridgeCh i).map zhTetFinset :=
        List.mem_map_of_mem ht_i
      rw [hFrustTets_map i] at hmem_map
      rcases List.mem_map.mp hmem_map with ⟨B, hB, hEq_set⟩
      exact ⟨i, B, hB, hEq_set ▸ hwt⟩
    · rintro ⟨i, B, hB, hwt⟩
      have hmem_map : insert (mfgCentVert N_keep i) B ∈
          (mfsSectorBdryFinsets N_keep trisD ridgeCh i).map (insert (mfgCentVert N_keep i)) :=
        List.mem_map_of_mem hB
      rw [← hFrustTets_map i] at hmem_map
      rcases List.mem_map.mp hmem_map with ⟨t, ht_i, hEq_set⟩
      exact ⟨t, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ht_i⟩, hEq_set.symm ▸ hwt⟩

  have hSeg_coord : ∀ (lo hi m : Fin 4) (p : R3),
      p ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi) →
      (1 - r_mid) / 4 ≤ mheTetFaceCoord m p ∧
      (m ≠ lo → m ≠ hi → mheTetFaceCoord m p = (1 - r_mid) / 4) := by
    rintro lo hi m p ⟨a, b, ha, hb, hab, rfl⟩
    rw [hFaceCoord_aff2 m a b _ _ hab, hHomVert_coord r_mid lo m, hHomVert_coord r_mid hi m]
    refine ⟨?_, fun hmlo hmhi => ?_⟩
    · split_ifs
      · calc a * ((1 - r_mid) / 4 + r_mid) + b * ((1 - r_mid) / 4 + r_mid)
            = (a + b) * ((1 - r_mid) / 4 + r_mid) := by ring
          _ = (1 - r_mid) / 4 + r_mid := by rw [hab, one_mul]
          _ ≥ (1 - r_mid) / 4 := by linarith
      · have hbr : 0 ≤ a * r_mid := mul_nonneg ha (le_of_lt hrmid_pos)
        calc a * ((1 - r_mid) / 4 + r_mid) + b * ((1 - r_mid) / 4 + 0)
            = (a + b) * ((1 - r_mid) / 4) + a * r_mid := by ring
          _ = (1 - r_mid) / 4 + a * r_mid := by rw [hab, one_mul]
          _ ≥ (1 - r_mid) / 4 := by linarith
      · have hbr : 0 ≤ b * r_mid := mul_nonneg hb (le_of_lt hrmid_pos)
        calc a * ((1 - r_mid) / 4 + 0) + b * ((1 - r_mid) / 4 + r_mid)
            = (a + b) * ((1 - r_mid) / 4) + b * r_mid := by ring
          _ = (1 - r_mid) / 4 + b * r_mid := by rw [hab, one_mul]
          _ ≥ (1 - r_mid) / 4 := by linarith
      · calc a * ((1 - r_mid) / 4 + 0) + b * ((1 - r_mid) / 4 + 0)
            = (a + b) * ((1 - r_mid) / 4) := by ring
          _ = (1 - r_mid) / 4 := by rw [hab, one_mul]
          _ ≥ (1 - r_mid) / 4 := le_rfl
    · rw [if_neg hmlo, if_neg hmhi]
      calc a * ((1 - r_mid) / 4 + 0) + b * ((1 - r_mid) / 4 + 0)
          = (a + b) * ((1 - r_mid) / 4) := by ring
        _ = (1 - r_mid) / 4 := by rw [hab, one_mul]

  have hBdryFinset_props : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12))),
      B ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i →
      mfgCentVert N_keep i ∉ B ∧
      (∀ v ∈ B, pos_graft v ∈ mfsFrustSector r'_3 r_mid i ∧
        ((∃ j : Fin 4, j ≠ i ∧ v = mfgVr3Vert N_keep j ∧
            mheTetFaceCoord i (pos_graft v) = (1 - r'_3) / 4) ∨
         (∃ u ∈ V_mid, v = Fin.castAdd 12 u ∧
            mheTetFaceCoord i (pos_graft v) = (1 - r_mid) / 4))) ∧
      (∃ α₀ : Fin 5, ∀ v ∈ B, mfsGaugeFunc r'_3 r_mid i α₀ (pos_graft v) = 1) := by
    intro i B hB
    obtain ⟨hne1, hne2, hne3, _, _, _⟩ := hOther3_ne i
    have hVr3_in_sec : ∀ j : Fin 4, j ≠ i →
        pos_graft (mfgVr3Vert N_keep j) ∈ mfsFrustSector r'_3 r_mid i ∧
        mheTetFaceCoord i (pos_graft (mfgVr3Vert N_keep j)) = (1 - r'_3) / 4 := by
      intro j hji
      rw [hPos_vr3 j]
      have hli : mheTetFaceCoord i (wtHomTetVert r'_3 j) = (1 - r'_3) / 4 := by
        rw [hHomVert_coord, if_neg hji.symm, add_zero]
      refine ⟨⟨by linarith, le_of_eq hli, fun m => ?_⟩, hli⟩
      rw [hli, hHomVert_coord]
      split_ifs <;> linarith
    dsimp only [mfsSectorBdryFinsets] at hB
    rcases List.mem_append.mp hB with hB_bt | hB_lat
    · rcases List.mem_append.mp hB_bt with hB_bot | hB_top
      · simp only [List.mem_singleton] at hB_bot
        subst hB_bot
        refine ⟨?_, ?_, 0, ?_⟩
        · intro hc
          dsimp [mfsBotFinset] at hc
          rcases Finset.mem_insert.mp hc with h | h
          · exact hVr3_ne_cent _ i h.symm
          · rcases Finset.mem_insert.mp h with h | h
            · exact hVr3_ne_cent _ i h.symm
            · exact hVr3_ne_cent _ i (Finset.mem_singleton.mp h).symm
        · intro v hv
          dsimp [mfsBotFinset] at hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ⟨(hVr3_in_sec _ hne1).1, Or.inl ⟨_, hne1, rfl, (hVr3_in_sec _ hne1).2⟩⟩
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ⟨(hVr3_in_sec _ hne2).1, Or.inl ⟨_, hne2, rfl, (hVr3_in_sec _ hne2).2⟩⟩
            · rw [Finset.mem_singleton.mp hv]
              exact ⟨(hVr3_in_sec _ hne3).1, Or.inl ⟨_, hne3, rfl, (hVr3_in_sec _ hne3).2⟩⟩
        · intro v hv
          rw [(hFunc_eq_one_iff i (pos_graft v)).1]
          dsimp [mfsBotFinset] at hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (hVr3_in_sec _ hne1).2
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact (hVr3_in_sec _ hne2).2
            · rw [Finset.mem_singleton.mp hv]; exact (hVr3_in_sec _ hne3).2
      · rcases List.mem_map.mp hB_top with ⟨τ, hτ, rfl⟩
        obtain ⟨_, hτ_Vmid, hτ_pos⟩ := (hSeam.2.2.1 i).2.1 τ hτ
        have hTop_vert : ∀ u ∈ mfgTriFinset τ,
            pos_graft (Fin.castAdd 12 u) ∈ mfsFrustSector r'_3 r_mid i ∧
            u ∈ V_mid ∧
            mheTetFaceCoord i (pos_graft (Fin.castAdd 12 u)) = (1 - r_mid) / 4 := by
          intro u hu
          rw [hPos_cast u]
          obtain ⟨hu_cl, hu_li⟩ := hτ_pos u hu
          refine ⟨⟨le_of_eq hu_li.symm, by linarith, fun m => ?_⟩, hτ_Vmid hu, hu_li⟩
          rw [hu_li]
          exact (hClosedHom_iff hrmid_pos _).mp hu_cl m
        refine ⟨?_, ?_, 1, ?_⟩
        · intro hc
          dsimp [mfsTopFinset] at hc
          rcases Finset.mem_insert.mp hc with h | h
          · exact hCast_ne_cent _ i h.symm
          · rcases Finset.mem_insert.mp h with h | h
            · exact hCast_ne_cent _ i h.symm
            · exact hCast_ne_cent _ i (Finset.mem_singleton.mp h).symm
        · intro v hv
          dsimp [mfsTopFinset] at hv
          have hex_u : ∃ u ∈ mfgTriFinset τ, v = Fin.castAdd 12 u := by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ⟨τ.1, by simp [mfgTriFinset], rfl⟩
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · exact ⟨τ.2.1, by simp [mfgTriFinset], rfl⟩
              · exact ⟨τ.2.2, by simp [mfgTriFinset], Finset.mem_singleton.mp hv⟩
          rcases hex_u with ⟨u, hu, rfl⟩
          obtain ⟨hsec, huV, hli⟩ := hTop_vert u hu
          exact ⟨hsec, Or.inr ⟨u, huV, rfl, hli⟩⟩
        · intro v hv
          rw [(hFunc_eq_one_iff i (pos_graft v)).2.1]
          dsimp [mfsTopFinset] at hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (hTop_vert τ.1 (by simp [mfgTriFinset])).2.2
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact (hTop_vert τ.2.1 (by simp [mfgTriFinset])).2.2
            · rw [Finset.mem_singleton.mp hv]
              exact (hTop_vert τ.2.2 (by simp [mfgTriFinset])).2.2
    · rcases List.mem_flatMap.mp hB_lat with ⟨⟨lo, hi⟩, hp_mem, hB_pair⟩
      obtain ⟨hlt, hlo_ne, hhi_ne, _, h_third⟩ := hRidgePairs_info i lo hi hp_mem
      obtain ⟨h2, _, h_mem_ch, _, _, _⟩ := hSeam.2.2.2 lo hi hlt
      dsimp only [mfsLatPairFinsets] at hB_pair
      rw [dif_pos h2] at hB_pair
      have hB_vert_forms : ∀ v ∈ B,
          v = mfgVr3Vert N_keep lo ∨ v = mfgVr3Vert N_keep hi ∨
          ∃ u ∈ ridgeCh lo hi, v = Fin.castAdd 12 u := by
        intro v hv
        rcases List.mem_append.mp hB_pair with h_seg | h_cap
        · rcases List.mem_map.mp h_seg with ⟨s, _, rfl⟩
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩)
            · exact Or.inr (Or.inr ⟨_, List.getElem_mem _, Finset.mem_singleton.mp hv⟩)
        · simp only [List.mem_singleton] at h_cap
          subst h_cap
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩)
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp hv))
      have hCh_in_sec : ∀ u ∈ ridgeCh lo hi,
          pos_graft (Fin.castAdd 12 u) ∈ mfsFrustSector r'_3 r_mid i ∧
          u ∈ V_mid ∧
          mheTetFaceCoord i (pos_graft (Fin.castAdd 12 u)) = (1 - r_mid) / 4 ∧
          ∀ k : Fin 4, k ≠ lo → k ≠ hi →
            mheTetFaceCoord k (pos_graft (Fin.castAdd 12 u)) =
              mheTetFaceCoord i (pos_graft (Fin.castAdd 12 u)) := by
        intro u hu
        rw [hPos_cast u]
        obtain ⟨huV, hu_seg⟩ := (h_mem_ch u).mp hu
        have hli := (hSeg_coord lo hi i (pos_V u) hu_seg).2 hlo_ne.symm hhi_ne.symm
        refine ⟨⟨le_of_eq hli.symm, by linarith, fun m => ?_⟩, huV, hli, fun k hklo hkhi => ?_⟩
        · rw [hli]; exact (hSeg_coord lo hi m (pos_V u) hu_seg).1
        · rw [hli, (hSeg_coord lo hi k (pos_V u) hu_seg).2 hklo hkhi]
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        rcases hB_vert_forms _ hc with h | h | ⟨u, _, h⟩
        · exact hVr3_ne_cent lo i h.symm
        · exact hVr3_ne_cent hi i h.symm
        · exact hCast_ne_cent u i h.symm
      · intro v hv
        rcases hB_vert_forms v hv with rfl | rfl | ⟨u, hu, rfl⟩
        · exact ⟨(hVr3_in_sec lo hlo_ne).1, Or.inl ⟨lo, hlo_ne, rfl, (hVr3_in_sec lo hlo_ne).2⟩⟩
        · exact ⟨(hVr3_in_sec hi hhi_ne).1, Or.inl ⟨hi, hhi_ne, rfl, (hVr3_in_sec hi hhi_ne).2⟩⟩
        · obtain ⟨hsec, huV, hli, _⟩ := hCh_in_sec u hu
          exact ⟨hsec, Or.inr ⟨u, huV, rfl, hli⟩⟩
      · have hEq_k : ∀ k : Fin 4, k ≠ lo → k ≠ hi → ∀ v ∈ B,
            mheTetFaceCoord k (pos_graft v) = mheTetFaceCoord i (pos_graft v) := by
          intro k hklo hkhi v hv
          rcases hB_vert_forms v hv with rfl | rfl | ⟨u, hu, rfl⟩
          · rw [hPos_vr3 lo, hHomVert_coord, hHomVert_coord, if_neg hklo, if_neg hlo_ne.symm]
          · rw [hPos_vr3 hi, hHomVert_coord, hHomVert_coord, if_neg hkhi, if_neg hhi_ne.symm]
          · exact (hCh_in_sec u hu).2.2.2 k hklo hkhi
        rcases h_third with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
        · exact ⟨2, fun v hv => (hFunc_eq_one_iff i (pos_graft v)).2.2.1.mpr
            (hEq_k _ hk1.symm hk2.symm v hv)⟩
        · exact ⟨3, fun v hv => (hFunc_eq_one_iff i (pos_graft v)).2.2.2.1.mpr
            (hEq_k _ hk1.symm hk2.symm v hv)⟩
        · exact ⟨4, fun v hv => (hFunc_eq_one_iff i (pos_graft v)).2.2.2.2.mpr
            (hEq_k _ hk1.symm hk2.symm v hv)⟩

  have hSimplex_cone_readout : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12))),
      B ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i →
      ∀ w ∈ zhSimplexCarrier (N_keep + 12) (insert (mfgCentVert N_keep i) B),
        graftMap w ∈ mfsFrustSector r'_3 r_mid i ∧
        mfsSectorGauge r'_3 r_mid i (graftMap w) = 1 - w (mfgCentVert N_keep i) ∧
        (0 < w (mfgCentVert N_keep i) → ∀ m : Fin 4, m ≠ i →
          mheTetFaceCoord i (graftMap w) < mheTetFaceCoord m (graftMap w)) := by
    intro i B hB w hw
    obtain ⟨hc_not_B, hB_verts, α₀, hα₀⟩ := hBdryFinset_props i B hB
    let cv := mfgCentVert N_keep i
    have hsum_ins : w cv + ∑ v ∈ B, w v = 1 := by
      calc w cv + ∑ v ∈ B, w v
          = ∑ v ∈ insert cv B, w v := (Finset.sum_insert hc_not_B).symm
        _ = ∑ v ∈ Finset.univ, w v :=
              Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw.2.2 v hv)
        _ = 1 := hw.2.1
    have hsum_B : ∑ v ∈ B, w v = 1 - w cv := by linarith
    have hFunc_eval : ∀ α : Fin 5,
        mfsGaugeFunc r'_3 r_mid i α (graftMap w) =
          ∑ v ∈ B, w v * mfsGaugeFunc r'_3 r_mid i α (pos_graft v) := by
      intro α
      dsimp [graftMap]
      rw [Fintype.linearCombination_apply, hFunc_comb i α w pos_graft hw.2.1]
      calc ∑ v ∈ Finset.univ, w v * mfsGaugeFunc r'_3 r_mid i α (pos_graft v)
          = ∑ v ∈ insert cv B, w v * mfsGaugeFunc r'_3 r_mid i α (pos_graft v) :=
              (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
                rw [hw.2.2 v hv, zero_mul])).symm
        _ = w cv * mfsGaugeFunc r'_3 r_mid i α (pos_graft cv) +
              ∑ v ∈ B, w v * mfsGaugeFunc r'_3 r_mid i α (pos_graft v) :=
              Finset.sum_insert hc_not_B
        _ = ∑ v ∈ B, w v * mfsGaugeFunc r'_3 r_mid i α (pos_graft v) := by
              rw [hPos_cent i, hFunc_cent i α, mul_zero, zero_add]
    have hFunc_ub : ∀ α : Fin 5,
        mfsGaugeFunc r'_3 r_mid i α (graftMap w) ≤ 1 - w cv := by
      intro α
      rw [hFunc_eval α, ← hsum_B]
      refine Finset.sum_le_sum fun v hv => ?_
      have hv_le1 : mfsGaugeFunc r'_3 r_mid i α (pos_graft v) ≤ 1 :=
        (hGauge_le_iff i _ 1).mp ((hGauge_le_one_iff i _).mpr (hB_verts v hv).1) α
      exact le_trans (mul_le_mul_of_nonneg_left hv_le1 (hw.1 v)) (by rw [mul_one])
    have hFunc_α0 : mfsGaugeFunc r'_3 r_mid i α₀ (graftMap w) = 1 - w cv := by
      rw [hFunc_eval α₀, ← hsum_B]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hα₀ v hv, mul_one]
    have hGauge_eq : mfsSectorGauge r'_3 r_mid i (graftMap w) = 1 - w cv :=
      le_antisymm ((hGauge_le_iff i _ _).mpr hFunc_ub)
        (hFunc_α0 ▸ hFunc_le_gauge i α₀ (graftMap w))
    have hSec : graftMap w ∈ mfsFrustSector r'_3 r_mid i :=
      (hGauge_le_one_iff i _).mp (by linarith [hw.1 cv])
    refine ⟨hSec, hGauge_eq, fun hpos m hmi => ?_⟩
    have hlt1 : mfsSectorGauge r'_3 r_mid i (graftMap w) < 1 := by linarith
    rcases hOther3_cov i m with rfl | rfl | rfl | rfl
    · exact False.elim (hmi rfl)
    · have hf2 : mfsGaugeFunc r'_3 r_mid i 2 (graftMap w) < 1 :=
        lt_of_le_of_lt (hFunc_le_gauge i 2 _) hlt1
      rw [(hGF i (graftMap w)).2.2.1] at hf2
      have hdiv : 0 < 6 * (mheTetFaceCoord (mfgOther3 i).1 (graftMap w) -
          mheTetFaceCoord i (graftMap w)) / (r'_3 + r_mid) := by linarith
      have hnum : 0 < 6 * (mheTetFaceCoord (mfgOther3 i).1 (graftMap w) -
          mheTetFaceCoord i (graftMap w)) := (div_pos_iff_of_pos_right hsum_pos).mp hdiv
      linarith
    · have hf3 : mfsGaugeFunc r'_3 r_mid i 3 (graftMap w) < 1 :=
        lt_of_le_of_lt (hFunc_le_gauge i 3 _) hlt1
      rw [(hGF i (graftMap w)).2.2.2.1] at hf3
      have hdiv : 0 < 6 * (mheTetFaceCoord (mfgOther3 i).2.1 (graftMap w) -
          mheTetFaceCoord i (graftMap w)) / (r'_3 + r_mid) := by linarith
      have hnum : 0 < 6 * (mheTetFaceCoord (mfgOther3 i).2.1 (graftMap w) -
          mheTetFaceCoord i (graftMap w)) := (div_pos_iff_of_pos_right hsum_pos).mp hdiv
      linarith
    · have hf4 : mfsGaugeFunc r'_3 r_mid i 4 (graftMap w) < 1 :=
        lt_of_le_of_lt (hFunc_le_gauge i 4 _) hlt1
      rw [(hGF i (graftMap w)).2.2.2.2] at hf4
      have hdiv : 0 < 6 * (mheTetFaceCoord (mfgOther3 i).2.2 (graftMap w) -
          mheTetFaceCoord i (graftMap w)) / (r'_3 + r_mid) := by linarith
      have hnum : 0 < 6 * (mheTetFaceCoord (mfgOther3 i).2.2 (graftMap w) -
          mheTetFaceCoord i (graftMap w)) := (div_pos_iff_of_pos_right hsum_pos).mp hdiv
      linarith

  
  
  
  have hMkSimp3 : ∀ {s : Finset (Fin (N_keep + 12))} (v₀ v₁ v₂ : Fin (N_keep + 12))
      (a₀ a₁ a₂ : ℝ),
      v₀ ∈ s → v₁ ∈ s → v₂ ∈ s →
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
      a₀ • Pi.single v₀ (1 : ℝ) + a₁ • Pi.single v₁ (1 : ℝ) + a₂ • Pi.single v₂ (1 : ℝ) ∈
        zhSimplexCarrier (N_keep + 12) s := by
    intro s v₀ v₁ v₂ a₀ a₁ a₂ hv0 hv1 hv2 ha0 ha1 ha2 habc
    have hnn_single : ∀ (u v : Fin (N_keep + 12)),
        0 ≤ (Pi.single u (1 : ℝ) : Fin (N_keep + 12) → ℝ) v := by
      intro u v
      by_cases h : v = u <;> simp [Pi.single_apply, h]
    refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg ha0 (hnn_single v₀ v))
        (mul_nonneg ha1 (hnn_single v₁ v))) (mul_nonneg ha2 (hnn_single v₂ v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
      exact habc
    · have h0 : v ≠ v₀ := fun h => hv (h ▸ hv0)
      have h1 : v ≠ v₁ := fun h => hv (h ▸ hv1)
      have h2 : v ≠ v₂ := fun h => hv (h ▸ hv2)
      simp [Pi.single_apply, h0, h1, h2]

  have hGraft3 : ∀ (v₀ v₁ v₂ : Fin (N_keep + 12)) (a₀ a₁ a₂ : ℝ),
      graftMap (a₀ • Pi.single v₀ (1 : ℝ) + a₁ • Pi.single v₁ (1 : ℝ) +
          a₂ • Pi.single v₂ (1 : ℝ)) =
        a₀ • pos_graft v₀ + a₁ • pos_graft v₁ + a₂ • pos_graft v₂ := by
    intro v₀ v₁ v₂ a₀ a₁ a₂
    dsimp [graftMap]
    simp only [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]

  have hUnpackSimp3 : ∀ {v₀ v₁ v₂ : Fin (N_keep + 12)}
      (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
      {w : Fin (N_keep + 12) → ℝ},
      w ∈ zhSimplexCarrier (N_keep + 12) {v₀, v₁, v₂} →
      0 ≤ w v₀ ∧ 0 ≤ w v₁ ∧ 0 ≤ w v₂ ∧
      w v₀ + w v₁ + w v₂ = 1 ∧
      w = w v₀ • Pi.single v₀ (1 : ℝ) + w v₁ • Pi.single v₁ (1 : ℝ) +
            w v₂ • Pi.single v₂ (1 : ℝ) := by
    intro v₀ v₁ v₂ h01 h02 h12 w hw
    have hv0_not : v₀ ∉ ({v₁, v₂} : Finset (Fin (N_keep + 12))) := by simp [h01, h02]
    have hv1_not : v₁ ∉ ({v₂} : Finset (Fin (N_keep + 12))) := by simp [h12]
    have hsum : w v₀ + w v₁ + w v₂ = 1 := by
      calc w v₀ + w v₁ + w v₂
          = w v₀ + (w v₁ + ∑ x ∈ ({v₂} : Finset (Fin (N_keep + 12))), w x) := by
              rw [Finset.sum_singleton]; ring
        _ = w v₀ + ∑ x ∈ ({v₁, v₂} : Finset (Fin (N_keep + 12))), w x := by
              rw [Finset.sum_insert hv1_not]
        _ = ∑ x ∈ ({v₀, v₁, v₂} : Finset (Fin (N_keep + 12))), w x :=
              (Finset.sum_insert hv0_not).symm
        _ = ∑ x ∈ Finset.univ, w x :=
              Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hw.2.2 x hx)
        _ = 1 := hw.2.1
    refine ⟨hw.1 v₀, hw.1 v₁, hw.1 v₂, hsum, ?_⟩
    ext v
    by_cases hv0 : v = v₀
    · subst hv0; simp [Pi.single_apply, h01, h02]
    · by_cases hv1 : v = v₁
      · subst hv1; simp [Pi.single_apply, Ne.symm h01, h12]
      · by_cases hv2 : v = v₂
        · subst hv2; simp [Pi.single_apply, Ne.symm h02, Ne.symm h12]
        · have hv_not : v ∉ ({v₀, v₁, v₂} : Finset (Fin (N_keep + 12))) := by
            simp [hv0, hv1, hv2]
          rw [hw.2.2 v hv_not]
          simp [Pi.single_apply, hv0, hv1, hv2]

  have hTrap_bij : ∀ (lo hi : Fin 4), lo < hi →
      let trapCarrier : Set (Fin (N_keep + 12) → ℝ) :=
        {w | ∃ B ∈ mfsLatPairFinsets N_keep ridgeCh lo hi,
          w ∈ zhSimplexCarrier (N_keep + 12) B}
      Set.InjOn graftMap trapCarrier ∧
      graftMap '' trapCarrier = mfsTrapSet r'_3 r_mid lo hi := by
    intro lo hi hlt trapCarrier
    obtain ⟨h_lohi, hi1_lo, hi1_hi, hi2_lo, hi2_hi, hi1_i2, h_perm⟩ := hTrap_perm lo hi hlt
    let i₁ := mfgMinOther lo hi
    let i₂ := mfgMaxOther lo hi
    let Δ : ℝ := (r_mid - r'_3) / 4
    have hΔ_pos : 0 < Δ := div_pos hdiff_pos (by norm_num)
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos

    have hTrap_iff : ∀ q : R3,
        q ∈ mfsTrapSet r'_3 r_mid lo hi ↔
          mheTetFaceCoord i₂ q = mheTetFaceCoord i₁ q ∧
          0 ≤ mfsTrapX r_mid lo hi q ∧
          mfsTrapX r_mid lo hi q ≤ Δ ∧
          0 ≤ mfsTrapY lo hi q ∧
          4 * mfsTrapX r_mid lo hi q + mfsTrapY lo hi q ≤ r_mid := by
      intro q
      dsimp [mfsTrapSet, mfsTrapX, mfsTrapY, i₁, i₂, Δ]
      have hsum_q := hFaceSum_trap lo hi hlt q
      change (mheTetFaceCoord i₂ q = mheTetFaceCoord i₁ q ∧
          (1 - r_mid) / 4 ≤ mheTetFaceCoord i₁ q ∧
          mheTetFaceCoord i₁ q ≤ (1 - r'_3) / 4 ∧
          mheTetFaceCoord i₁ q ≤ mheTetFaceCoord lo q ∧
          mheTetFaceCoord i₁ q ≤ mheTetFaceCoord hi q) ↔ _
      change mheTetFaceCoord lo q + mheTetFaceCoord hi q +
          mheTetFaceCoord i₁ q + mheTetFaceCoord i₂ q = 1 at hsum_q
      constructor
      · rintro ⟨heq, h1, h2, h3, h4⟩
        exact ⟨heq, by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨heq, h1, h2, h3, h4⟩
        exact ⟨heq, by linarith, by linarith, by linarith, by linarith⟩

    have hTrap_ext : ∀ q₁ q₂ : R3,
        mheTetFaceCoord i₂ q₁ = mheTetFaceCoord i₁ q₁ →
        mheTetFaceCoord i₂ q₂ = mheTetFaceCoord i₁ q₂ →
        mfsTrapX r_mid lo hi q₁ = mfsTrapX r_mid lo hi q₂ →
        mfsTrapY lo hi q₁ = mfsTrapY lo hi q₂ →
        q₁ = q₂ := by
      intro q₁ q₂ heq1 heq2 hx hy
      dsimp [mfsTrapX, mfsTrapY] at hx hy
      change mheTetFaceCoord i₁ q₁ - (1 - r_mid) / 4 =
        mheTetFaceCoord i₁ q₂ - (1 - r_mid) / 4 at hx
      change mheTetFaceCoord hi q₁ - mheTetFaceCoord i₁ q₁ =
        mheTetFaceCoord hi q₂ - mheTetFaceCoord i₁ q₂ at hy
      have hs1 := hFaceSum_trap lo hi hlt q₁
      have hs2 := hFaceSum_trap lo hi hlt q₂
      change mheTetFaceCoord lo q₁ + mheTetFaceCoord hi q₁ +
        mheTetFaceCoord i₁ q₁ + mheTetFaceCoord i₂ q₁ = 1 at hs1
      change mheTetFaceCoord lo q₂ + mheTetFaceCoord hi q₂ +
        mheTetFaceCoord i₁ q₂ + mheTetFaceCoord i₂ q₂ = 1 at hs2
      refine hFace_ext q₁ q₂ fun m => ?_
      rcases h_perm m with rfl | rfl | rfl | rfl <;> linarith

    have hTrapX_aff3 : ∀ (a b c : ℝ) (p₀ p₁ p₂ : R3), a + b + c = 1 →
        mfsTrapX r_mid lo hi (a • p₀ + b • p₁ + c • p₂) =
          a * mfsTrapX r_mid lo hi p₀ + b * mfsTrapX r_mid lo hi p₁ +
            c * mfsTrapX r_mid lo hi p₂ := by
      intro a b c p₀ p₁ p₂ habc
      have ha : a = 1 - b - c := by linarith
      subst ha
      dsimp [mfsTrapX]
      rw [hFaceCoord_aff3 _ (1 - b - c) b c p₀ p₁ p₂ (by ring)]
      ring

    have hTrapY_aff3 : ∀ (a b c : ℝ) (p₀ p₁ p₂ : R3), a + b + c = 1 →
        mfsTrapY lo hi (a • p₀ + b • p₁ + c • p₂) =
          a * mfsTrapY lo hi p₀ + b * mfsTrapY lo hi p₁ +
            c * mfsTrapY lo hi p₂ := by
      intro a b c p₀ p₁ p₂ habc
      dsimp [mfsTrapY]
      rw [hFaceCoord_aff3 _ a b c p₀ p₁ p₂ habc, hFaceCoord_aff3 _ a b c p₀ p₁ p₂ habc]
      linarith

    let ch := ridgeCh lo hi
    obtain ⟨h2, _, h_mem_ch, h_ch0, h_chM, h_ch_step⟩ := hSeam.2.2.2 lo hi hlt
    let M : ℕ := ch.length - 1
    have hM_pos : 1 ≤ M := by dsimp [M, ch]; omega
    have hM_lt : M < ch.length := by dsimp [M, ch]; omega
    let A := mfgVr3Vert N_keep lo
    let B_hi := mfgVr3Vert N_keep hi

    have hA_ne_Bhi : A ≠ B_hi := fun h => h_lohi (hInj_vr3 h)

    have hA_coords : mheTetFaceCoord i₂ (pos_graft A) = mheTetFaceCoord i₁ (pos_graft A) ∧
        mfsTrapX r_mid lo hi (pos_graft A) = Δ ∧
        mfsTrapY lo hi (pos_graft A) = 0 ∧
        pos_graft A ∈ mfsTrapSet r'_3 r_mid lo hi := by
      have h1 : mheTetFaceCoord i₁ (pos_graft A) = (1 - r'_3) / 4 := by
        dsimp [A]; rw [hPos_vr3 lo, hHomVert_coord, if_neg hi1_lo, add_zero]
      have h2' : mheTetFaceCoord i₂ (pos_graft A) = (1 - r'_3) / 4 := by
        dsimp [A]; rw [hPos_vr3 lo, hHomVert_coord, if_neg hi2_lo, add_zero]
      have hhi : mheTetFaceCoord hi (pos_graft A) = (1 - r'_3) / 4 := by
        dsimp [A]; rw [hPos_vr3 lo, hHomVert_coord, if_neg h_lohi.symm, add_zero]
      have hx : mfsTrapX r_mid lo hi (pos_graft A) = Δ := by
        dsimp [mfsTrapX, Δ]; change mheTetFaceCoord i₁ (pos_graft A) - (1 - r_mid) / 4 = _
        rw [h1]; ring
      have hy : mfsTrapY lo hi (pos_graft A) = 0 := by
        dsimp [mfsTrapY]; change mheTetFaceCoord hi (pos_graft A) - mheTetFaceCoord i₁ (pos_graft A) = 0
        rw [hhi, h1]; ring
      refine ⟨by rw [h1, h2'], hx, hy, (hTrap_iff _).mpr ⟨by rw [h1, h2'], ?_, ?_, ?_, ?_⟩⟩
      · rw [hx]; exact le_of_lt hΔ_pos
      · rw [hx]
      · rw [hy]
      · rw [hx, hy]; dsimp [Δ]; linarith

    have hBhi_coords : mheTetFaceCoord i₂ (pos_graft B_hi) = mheTetFaceCoord i₁ (pos_graft B_hi) ∧
        mfsTrapX r_mid lo hi (pos_graft B_hi) = Δ ∧
        mfsTrapY lo hi (pos_graft B_hi) = r'_3 ∧
        pos_graft B_hi ∈ mfsTrapSet r'_3 r_mid lo hi := by
      have h1 : mheTetFaceCoord i₁ (pos_graft B_hi) = (1 - r'_3) / 4 := by
        dsimp [B_hi]; rw [hPos_vr3 hi, hHomVert_coord, if_neg hi1_hi, add_zero]
      have h2' : mheTetFaceCoord i₂ (pos_graft B_hi) = (1 - r'_3) / 4 := by
        dsimp [B_hi]; rw [hPos_vr3 hi, hHomVert_coord, if_neg hi2_hi, add_zero]
      have hhi : mheTetFaceCoord hi (pos_graft B_hi) = (1 - r'_3) / 4 + r'_3 := by
        dsimp [B_hi]; rw [hPos_vr3 hi, hHomVert_coord, if_pos rfl]
      have hx : mfsTrapX r_mid lo hi (pos_graft B_hi) = Δ := by
        dsimp [mfsTrapX, Δ]; change mheTetFaceCoord i₁ (pos_graft B_hi) - (1 - r_mid) / 4 = _
        rw [h1]; ring
      have hy : mfsTrapY lo hi (pos_graft B_hi) = r'_3 := by
        dsimp [mfsTrapY]; change mheTetFaceCoord hi (pos_graft B_hi) - mheTetFaceCoord i₁ (pos_graft B_hi) = _
        rw [hhi, h1]; ring
      refine ⟨by rw [h1, h2'], hx, hy, (hTrap_iff _).mpr ⟨by rw [h1, h2'], ?_, ?_, ?_, ?_⟩⟩
      · rw [hx]; exact le_of_lt hΔ_pos
      · rw [hx]
      · rw [hy]; exact le_of_lt hr3p_pos
      · rw [hx, hy]; dsimp [Δ]; linarith

    let y_fn : ℕ → ℝ := fun s =>
      if hs : s < ch.length then mfsTrapY lo hi (pos_V (ch[s]'hs)) else 0

    have hPs_coords : ∀ (s : ℕ) (hs : s < ch.length),
        let Ps := Fin.castAdd 12 (ch[s]'hs)
        mheTetFaceCoord i₂ (pos_graft Ps) = mheTetFaceCoord i₁ (pos_graft Ps) ∧
        mfsTrapX r_mid lo hi (pos_graft Ps) = 0 ∧
        mfsTrapY lo hi (pos_graft Ps) = y_fn s ∧
        0 ≤ y_fn s ∧ y_fn s ≤ r_mid ∧
        pos_graft Ps ∈ mfsTrapSet r'_3 r_mid lo hi := by
      intro s hs Ps
      have hy_def : y_fn s = mfsTrapY lo hi (pos_V (ch[s]'hs)) := dif_pos hs
      have hseg := ((h_mem_ch (ch[s]'hs)).mp (List.getElem_mem hs)).2
      have h1 : mheTetFaceCoord i₁ (pos_V (ch[s]'hs)) = (1 - r_mid) / 4 :=
        (hSeg_coord lo hi i₁ _ hseg).2 hi1_lo hi1_hi
      have h2' : mheTetFaceCoord i₂ (pos_V (ch[s]'hs)) = (1 - r_mid) / 4 :=
        (hSeg_coord lo hi i₂ _ hseg).2 hi2_lo hi2_hi
      have hlo_ge : (1 - r_mid) / 4 ≤ mheTetFaceCoord lo (pos_V (ch[s]'hs)) :=
        (hSeg_coord lo hi lo _ hseg).1
      have hhi_ge : (1 - r_mid) / 4 ≤ mheTetFaceCoord hi (pos_V (ch[s]'hs)) :=
        (hSeg_coord lo hi hi _ hseg).1
      have hsum_p := hFaceSum_trap lo hi hlt (pos_V (ch[s]'hs))
      change mheTetFaceCoord lo _ + mheTetFaceCoord hi _ +
        mheTetFaceCoord i₁ _ + mheTetFaceCoord i₂ _ = 1 at hsum_p
      have hx : mfsTrapX r_mid lo hi (pos_V (ch[s]'hs)) = 0 := by
        dsimp [mfsTrapX]; change mheTetFaceCoord i₁ _ - (1 - r_mid) / 4 = 0; linarith
      have hy_nn : 0 ≤ y_fn s := by
        rw [hy_def]; dsimp [mfsTrapY]; change 0 ≤ mheTetFaceCoord hi _ - mheTetFaceCoord i₁ _
        linarith
      have hy_le : y_fn s ≤ r_mid := by
        rw [hy_def]; dsimp [mfsTrapY]; change mheTetFaceCoord hi _ - mheTetFaceCoord i₁ _ ≤ r_mid
        linarith
      dsimp [Ps]
      rw [hPos_cast]
      refine ⟨by rw [h1, h2'], hx, hy_def.symm, hy_nn, hy_le,
        (hTrap_iff _).mpr ⟨by rw [h1, h2'], by linarith, by linarith, ?_, ?_⟩⟩
      · rw [← hy_def]; exact hy_nn
      · rw [hx, ← hy_def]; linarith

    have hy_0 : y_fn 0 = 0 := by
      have h0 : 0 < ch.length := by omega
      dsimp [y_fn]
      rw [dif_pos h0, h_ch0 h0]
      dsimp [mfsTrapY]
      rw [hHomVert_coord, hHomVert_coord, if_neg h_lohi.symm, if_neg hi1_lo]
      ring

    have hy_M : y_fn M = r_mid := by
      dsimp [y_fn]
      rw [dif_pos hM_lt, h_chM hM_lt]
      dsimp [mfsTrapY]
      rw [hHomVert_coord, hHomVert_coord, if_pos rfl, if_neg hi1_hi]
      ring

    have hy_step : ∀ (s : ℕ), s + 1 < ch.length → y_fn s < y_fn (s + 1) := by
      intro s hs
      have hs0 : s < ch.length := Nat.lt_of_succ_lt hs
      have hlt_hi := (h_ch_step s hs).1
      have hseg0 := ((h_mem_ch _).mp (List.getElem_mem hs0)).2
      have hseg1 := ((h_mem_ch _).mp (List.getElem_mem hs)).2
      have hi1_0 := (hSeg_coord lo hi i₁ _ hseg0).2 hi1_lo hi1_hi
      have hi1_1 := (hSeg_coord lo hi i₁ _ hseg1).2 hi1_lo hi1_hi
      dsimp [y_fn]
      rw [dif_pos hs0, dif_pos hs]
      dsimp [mfsTrapY]
      change mheTetFaceCoord hi _ - mheTetFaceCoord i₁ _ <
        mheTetFaceCoord hi _ - mheTetFaceCoord i₁ _
      linarith

    have hy_mono : ∀ {a b : ℕ}, a < b → b < ch.length → y_fn a < y_fn b := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt_k | rfl
        · exact lt_trans (ih hlt_k (Nat.lt_of_succ_lt hb)) (hy_step k hb)
        · exact hy_step a hb

    have hy_mono_le : ∀ {a b : ℕ}, a ≤ b → b < ch.length → y_fn a ≤ y_fn b := by
      intro a b hab hb
      rcases eq_or_lt_of_le hab with rfl | hlt_ab
      · exact le_rfl
      · exact le_of_lt (hy_mono hlt_ab hb)

    let P_vert : (s : ℕ) → s < ch.length → Fin (N_keep + 12) :=
      fun s hs => Fin.castAdd 12 (ch[s]'hs)

    have hP_ne_succ : ∀ (s : ℕ) (hs : s + 1 < ch.length),
        P_vert s (Nat.lt_of_succ_lt hs) ≠ P_vert (s + 1) hs := by
      intro s hs hEq
      have hch_eq : ch[s]'(Nat.lt_of_succ_lt hs) = ch[s + 1]'hs := hInj_cast hEq
      have hy_lt := hy_step s hs
      dsimp [y_fn] at hy_lt
      rw [dif_pos (Nat.lt_of_succ_lt hs), dif_pos hs, hch_eq] at hy_lt
      exact lt_irrefl _ hy_lt

    have hMem_latFinsets : ∀ B : Finset (Fin (N_keep + 12)),
        B ∈ mfsLatPairFinsets N_keep ridgeCh lo hi ↔
          (∃ (s : ℕ) (hs : s + 1 < ch.length),
            B = {A, P_vert s (Nat.lt_of_succ_lt hs), P_vert (s + 1) hs}) ∨
          B = {A, P_vert M hM_lt, B_hi} := by
      intro B
      dsimp only [mfsLatPairFinsets]
      change B ∈ (if h2' : 2 ≤ ch.length then _ else _) ↔ _
      rw [dif_pos h2, List.mem_append, List.mem_singleton]
      constructor
      · rintro (hseg | rfl)
        · rcases List.mem_map.mp hseg with ⟨s, _, rfl⟩
          exact Or.inl ⟨s.val, Nat.add_lt_of_lt_sub s.isLt, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨s, hs, rfl⟩ | rfl)
        · refine Or.inl (List.mem_map.mpr ⟨⟨s, by dsimp [ch] at hs; omega⟩, List.mem_finRange _, rfl⟩)
        · exact Or.inr rfl

    refine ⟨?_, ?_⟩
    · 
      have hSegSeg_le : ∀ (s₁ s₂ : ℕ) (hs₁ : s₁ + 1 < ch.length) (hs₂ : s₂ + 1 < ch.length),
          s₁ ≤ s₂ →
          ∀ w₁ ∈ zhSimplexCarrier (N_keep + 12)
              {A, P_vert s₁ (Nat.lt_of_succ_lt hs₁), P_vert (s₁ + 1) hs₁},
          ∀ w₂ ∈ zhSimplexCarrier (N_keep + 12)
              {A, P_vert s₂ (Nat.lt_of_succ_lt hs₂), P_vert (s₂ + 1) hs₂},
          graftMap w₁ = graftMap w₂ → w₁ = w₂ := by
        intro s₁ s₂ hs₁ hs₂ hs12 w₁ hw₁ w₂ hw₂ hEq
        have hs1_0 := Nat.lt_of_succ_lt hs₁
        have hs2_0 := Nat.lt_of_succ_lt hs₂
        let P10 := P_vert s₁ hs1_0; let P11 := P_vert (s₁ + 1) hs₁
        let P20 := P_vert s₂ hs2_0; let P21 := P_vert (s₂ + 1) hs₂
        obtain ⟨ha1, hu0, hu1, hsum1, hw1_eq⟩ := hUnpackSimp3
          (hCast_ne_vr3 _ lo).symm (hCast_ne_vr3 _ lo).symm (hP_ne_succ s₁ hs₁) hw₁
        obtain ⟨ha2, hv0, hv1, hsum2, hw2_eq⟩ := hUnpackSimp3
          (hCast_ne_vr3 _ lo).symm (hCast_ne_vr3 _ lo).symm (hP_ne_succ s₂ hs₂) hw₂
        have hg1 : graftMap w₁ = w₁ A • pos_graft A + w₁ P10 • pos_graft P10 +
            w₁ P11 • pos_graft P11 := by
          conv_lhs => rw [hw1_eq]
          exact hGraft3 A P10 P11 _ _ _
        have hg2 : graftMap w₂ = w₂ A • pos_graft A + w₂ P20 • pos_graft P20 +
            w₂ P21 • pos_graft P21 := by
          conv_lhs => rw [hw2_eq]
          exact hGraft3 A P20 P21 _ _ _
        have hx_eq : w₁ A * Δ = w₂ A * Δ := by
          have hx1 : mfsTrapX r_mid lo hi (graftMap w₁) = w₁ A * Δ := by
            rw [hg1, hTrapX_aff3 (w₁ A) (w₁ P10) (w₁ P11)
              (pos_graft A) (pos_graft P10) (pos_graft P11) hsum1]
            dsimp only [P10, P11, P_vert]
            rw [hA_coords.2.1, (hPs_coords s₁ hs1_0).2.1, (hPs_coords (s₁ + 1) hs₁).2.1]
            ring
          have hx2 : mfsTrapX r_mid lo hi (graftMap w₂) = w₂ A * Δ := by
            rw [hg2, hTrapX_aff3 (w₂ A) (w₂ P20) (w₂ P21)
              (pos_graft A) (pos_graft P20) (pos_graft P21) hsum2]
            dsimp only [P20, P21, P_vert]
            rw [hA_coords.2.1, (hPs_coords s₂ hs2_0).2.1, (hPs_coords (s₂ + 1) hs₂).2.1]
            ring
          rw [← hx1, hEq, hx2]
        have ha_eq : w₁ A = w₂ A := mul_right_cancel₀ hΔ_ne hx_eq
        have h_uv_sum : w₁ P10 + w₁ P11 = w₂ P20 + w₂ P21 := by
          dsimp [A, P10, P11, P20, P21, P_vert] at ha_eq ⊢
          linarith
        have hy_eq : w₁ P10 * y_fn s₁ + w₁ P11 * y_fn (s₁ + 1) =
            w₂ P20 * y_fn s₂ + w₂ P21 * y_fn (s₂ + 1) := by
          have hy1 : mfsTrapY lo hi (graftMap w₁) =
              w₁ P10 * y_fn s₁ + w₁ P11 * y_fn (s₁ + 1) := by
            rw [hg1, hTrapY_aff3 (w₁ A) (w₁ P10) (w₁ P11)
              (pos_graft A) (pos_graft P10) (pos_graft P11) hsum1]
            dsimp only [P10, P11, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords s₁ hs1_0).2.2.1, (hPs_coords (s₁ + 1) hs₁).2.2.1]
            ring
          have hy2 : mfsTrapY lo hi (graftMap w₂) =
              w₂ P20 * y_fn s₂ + w₂ P21 * y_fn (s₂ + 1) := by
            rw [hg2, hTrapY_aff3 (w₂ A) (w₂ P20) (w₂ P21)
              (pos_graft A) (pos_graft P20) (pos_graft P21) hsum2]
            dsimp only [P20, P21, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords s₂ hs2_0).2.2.1, (hPs_coords (s₂ + 1) hs₂).2.2.1]
            ring
          rw [← hy1, hEq, hy2]
        rcases eq_or_lt_of_le hs12 with rfl | hlt12
        · have hy_lt := hy_step s₁ hs₁
          have hP10_eq : P20 = P10 := rfl
          have hP11_eq : P21 = P11 := rfl
          rw [hP10_eq, hP11_eq] at h_uv_sum hy_eq
          have hmul0 : (w₁ P11 - w₂ P11) * (y_fn (s₁ + 1) - y_fn s₁) = 0 := by
            calc (w₁ P11 - w₂ P11) * (y_fn (s₁ + 1) - y_fn s₁)
                = (w₁ P10 * y_fn s₁ + w₁ P11 * y_fn (s₁ + 1)) -
                  (w₂ P10 * y_fn s₁ + w₂ P11 * y_fn (s₁ + 1)) -
                  (w₁ P10 + w₁ P11 - (w₂ P10 + w₂ P11)) * y_fn s₁ := by ring
              _ = 0 := by rw [hy_eq, h_uv_sum]; ring
          have hu1_eq : w₁ P11 = w₂ P11 := by
            rcases mul_eq_zero.mp hmul0 with hsub | hdy
            · linarith
            · linarith
          have hu0_eq : w₁ P10 = w₂ P10 := by linarith
          dsimp [A, P10, P11, P_vert] at ha_eq hu0_eq hu1_eq
          rw [hw1_eq, hw2_eq, ha_eq, hu0_eq, hu1_eq]
        · have hy1_lt := hy_step s₁ hs₁
          have hy2_lt := hy_step s₂ hs₂
          have hy_mid : y_fn (s₁ + 1) ≤ y_fn s₂ := hy_mono_le (Nat.succ_le_of_lt hlt12) hs2_0
          have h_comb0 :
              w₁ P10 * (y_fn (s₁ + 1) - y_fn s₁) +
              w₂ P20 * (y_fn s₂ - y_fn (s₁ + 1)) +
              w₂ P21 * (y_fn (s₂ + 1) - y_fn (s₁ + 1)) = 0 := by
            calc w₁ P10 * (y_fn (s₁ + 1) - y_fn s₁) +
                  w₂ P20 * (y_fn s₂ - y_fn (s₁ + 1)) +
                  w₂ P21 * (y_fn (s₂ + 1) - y_fn (s₁ + 1))
                = (w₁ P10 + w₁ P11 - (w₂ P20 + w₂ P21)) * y_fn (s₁ + 1) -
                  ((w₁ P10 * y_fn s₁ + w₁ P11 * y_fn (s₁ + 1)) -
                   (w₂ P20 * y_fn s₂ + w₂ P21 * y_fn (s₂ + 1))) := by ring
              _ = 0 := by rw [h_uv_sum, hy_eq]; ring
          have hu0' : 0 ≤ w₁ P10 := hu0
          have hv0' : 0 ≤ w₂ P20 := hv0
          have hv1' : 0 ≤ w₂ P21 := hv1
          have ht1_nn : 0 ≤ w₁ P10 * (y_fn (s₁ + 1) - y_fn s₁) :=
            mul_nonneg hu0' (by linarith)
          have ht2_nn : 0 ≤ w₂ P20 * (y_fn s₂ - y_fn (s₁ + 1)) :=
            mul_nonneg hv0' (by linarith)
          have ht3_nn : 0 ≤ w₂ P21 * (y_fn (s₂ + 1) - y_fn (s₁ + 1)) :=
            mul_nonneg hv1' (by linarith)
          have hu0_zero : w₁ P10 = 0 := by
            have ht1_0 : w₁ P10 * (y_fn (s₁ + 1) - y_fn s₁) = 0 := by linarith
            rcases mul_eq_zero.mp ht1_0 with h0 | hdy
            · exact h0
            · linarith
          have hv1_zero : w₂ P21 = 0 := by
            have ht3_0 : w₂ P21 * (y_fn (s₂ + 1) - y_fn (s₁ + 1)) = 0 := by linarith
            rcases mul_eq_zero.mp ht3_0 with h0 | hdy
            · exact h0
            · linarith
          have hu1_eq_v0 : w₁ P11 = w₂ P20 := by linarith
          by_cases hv0_zero : w₂ P20 = 0
          · have hu1_zero : w₁ P11 = 0 := by linarith
            dsimp [A, P10, P11, P20, P21, P_vert] at ha_eq hu0_zero hu1_zero hv0_zero hv1_zero
            rw [hw1_eq, hw2_eq, ha_eq, hu0_zero, hu1_zero, hv0_zero, hv1_zero]
            simp
          · have hy_s2_eq : y_fn s₂ = y_fn (s₁ + 1) := by
              have hprod0 : w₂ P20 * (y_fn s₂ - y_fn (s₁ + 1)) = 0 := by linarith
              rcases mul_eq_zero.mp hprod0 with h0 | hsub
              · exact False.elim (hv0_zero h0)
              · linarith
            have hs2_eq : s₂ = s₁ + 1 := by
              by_contra hne_s
              have hlt_s : s₁ + 1 < s₂ := by omega
              linarith [hy_mono hlt_s hs2_0]
            subst hs2_eq
            dsimp [A, P10, P11, P20, P21, P_vert] at ha_eq hu0_zero hv1_zero hu1_eq_v0
            rw [hw1_eq, hw2_eq, ha_eq, hu0_zero, hv1_zero, hu1_eq_v0]
            simp

      have hSegCap : ∀ (s : ℕ) (hs : s + 1 < ch.length),
          ∀ w₁ ∈ zhSimplexCarrier (N_keep + 12)
              {A, P_vert s (Nat.lt_of_succ_lt hs), P_vert (s + 1) hs},
          ∀ w₂ ∈ zhSimplexCarrier (N_keep + 12) {A, P_vert M hM_lt, B_hi},
          graftMap w₁ = graftMap w₂ → w₁ = w₂ := by
        intro s hs w₁ hw₁ w₂ hw₂ hEq
        have hs0 := Nat.lt_of_succ_lt hs
        let P0 := P_vert s hs0; let P1 := P_vert (s + 1) hs; let PM := P_vert M hM_lt
        obtain ⟨ha1, hu0, hu1, hsum1, hw1_eq⟩ := hUnpackSimp3
          (hCast_ne_vr3 _ lo).symm (hCast_ne_vr3 _ lo).symm (hP_ne_succ s hs) hw₁
        obtain ⟨ha2, hp2, hb2, hsum2, hw2_eq⟩ := hUnpackSimp3
          (hCast_ne_vr3 _ lo).symm hA_ne_Bhi (hCast_ne_vr3 _ hi) hw₂
        have hg1 : graftMap w₁ = w₁ A • pos_graft A + w₁ P0 • pos_graft P0 +
            w₁ P1 • pos_graft P1 := by
          conv_lhs => rw [hw1_eq]; exact hGraft3 A P0 P1 _ _ _
        have hg2 : graftMap w₂ = w₂ A • pos_graft A + w₂ PM • pos_graft PM +
            w₂ B_hi • pos_graft B_hi := by
          conv_lhs => rw [hw2_eq]; exact hGraft3 A PM B_hi _ _ _
        have hx_eq : w₁ A * Δ = (w₂ A + w₂ B_hi) * Δ := by
          have hx1 : mfsTrapX r_mid lo hi (graftMap w₁) = w₁ A * Δ := by
            rw [hg1, hTrapX_aff3 (w₁ A) (w₁ P0) (w₁ P1)
              (pos_graft A) (pos_graft P0) (pos_graft P1) hsum1]
            dsimp only [P0, P1, P_vert]
            rw [hA_coords.2.1, (hPs_coords s hs0).2.1, (hPs_coords (s + 1) hs).2.1]
            ring
          have hx2 : mfsTrapX r_mid lo hi (graftMap w₂) = (w₂ A + w₂ B_hi) * Δ := by
            rw [hg2, hTrapX_aff3 (w₂ A) (w₂ PM) (w₂ B_hi)
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum2]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.1, (hPs_coords M hM_lt).2.1, hBhi_coords.2.1]
            ring
          rw [← hx1, hEq, hx2]
        have ha_rel : w₁ A = w₂ A + w₂ B_hi := mul_right_cancel₀ hΔ_ne hx_eq
        have hp_rel : w₁ P0 + w₁ P1 = w₂ PM := by
          dsimp [A, B_hi, P0, P1, PM, P_vert] at ha_rel ⊢
          linarith
        have hy_eq : w₁ P0 * y_fn s + w₁ P1 * y_fn (s + 1) = w₂ PM * r_mid + w₂ B_hi * r'_3 := by
          have hy1 : mfsTrapY lo hi (graftMap w₁) = w₁ P0 * y_fn s + w₁ P1 * y_fn (s + 1) := by
            rw [hg1, hTrapY_aff3 (w₁ A) (w₁ P0) (w₁ P1)
              (pos_graft A) (pos_graft P0) (pos_graft P1) hsum1]
            dsimp only [P0, P1, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords s hs0).2.2.1, (hPs_coords (s + 1) hs).2.2.1]
            ring
          have hy2 : mfsTrapY lo hi (graftMap w₂) = w₂ PM * r_mid + w₂ B_hi * r'_3 := by
            rw [hg2, hTrapY_aff3 (w₂ A) (w₂ PM) (w₂ B_hi)
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum2]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords M hM_lt).2.2.1, hy_M, hBhi_coords.2.2.1]
            ring
          rw [← hy1, hEq, hy2]
        have hs_lt_M : s < M := by dsimp [M]; omega
        have hys_lt : y_fn s < r_mid := hy_M ▸ hy_mono hs_lt_M hM_lt
        have hys1_le : y_fn (s + 1) ≤ r_mid := (hPs_coords (s + 1) hs).2.2.2.2.1
        have h_comb0 :
            w₁ P0 * (r_mid - y_fn s) + w₁ P1 * (r_mid - y_fn (s + 1)) + w₂ B_hi * r'_3 = 0 := by
          calc w₁ P0 * (r_mid - y_fn s) + w₁ P1 * (r_mid - y_fn (s + 1)) + w₂ B_hi * r'_3
              = (w₁ P0 + w₁ P1 - w₂ PM) * r_mid +
                ((w₂ PM * r_mid + w₂ B_hi * r'_3) - (w₁ P0 * y_fn s + w₁ P1 * y_fn (s + 1))) := by
                  ring
            _ = 0 := by rw [hp_rel, hy_eq]; ring
        have hu0' : 0 ≤ w₁ P0 := hu0
        have hu1' : 0 ≤ w₁ P1 := hu1
        have ht1_nn : 0 ≤ w₁ P0 * (r_mid - y_fn s) := mul_nonneg hu0' (by linarith)
        have ht2_nn : 0 ≤ w₁ P1 * (r_mid - y_fn (s + 1)) := mul_nonneg hu1' (by linarith)
        have ht3_nn : 0 ≤ w₂ B_hi * r'_3 := mul_nonneg hb2 (le_of_lt hr3p_pos)
        have hu0_zero : w₁ P0 = 0 := by
          have ht1_0 : w₁ P0 * (r_mid - y_fn s) = 0 := by linarith
          rcases mul_eq_zero.mp ht1_0 with h0 | hdy
          · exact h0
          · linarith
        have hb2_zero : w₂ B_hi = 0 := by
          have ht3_0 : w₂ B_hi * r'_3 = 0 := by linarith
          rcases mul_eq_zero.mp ht3_0 with h0 | hr0
          · exact h0
          · linarith
        have ha_eq : w₁ A = w₂ A := by linarith
        have hu1_eq_p2 : w₁ P1 = w₂ PM := by linarith
        by_cases hu1_zero : w₁ P1 = 0
        · have hp2_zero : w₂ PM = 0 := by linarith
          dsimp [A, B_hi, P0, P1, PM, P_vert] at ha_eq hu0_zero hu1_zero hp2_zero hb2_zero
          rw [hw1_eq, hw2_eq, ha_eq, hu0_zero, hu1_zero, hp2_zero, hb2_zero]
          simp
        · have hys1_eq : y_fn (s + 1) = r_mid := by
            have hprod0 : w₁ P1 * (r_mid - y_fn (s + 1)) = 0 := by linarith
            rcases mul_eq_zero.mp hprod0 with h0 | hsub
            · exact False.elim (hu1_zero h0)
            · linarith
          have hs1_eq_M : s + 1 = M := by
            by_contra hne_M
            have hlt_M : s + 1 < M := by dsimp [M]; omega
            linarith [hy_M ▸ hy_mono hlt_M hM_lt]
          have hget_eq : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < ch.length) (hk₂ : k₂ < ch.length),
              k₁ = k₂ → ch[k₁]'hk₁ = ch[k₂]'hk₂ := by
            intro k₁ k₂ hk₁ hk₂ hk; subst hk; rfl
          have hch_eq := hget_eq (s + 1) M hs hM_lt hs1_eq_M
          dsimp [A, B_hi, P0, P1, PM, P_vert] at ha_eq hu0_zero hb2_zero hu1_eq_p2 hw2_eq ⊢
          rw [hw1_eq, hw2_eq, ha_eq, hu0_zero, hb2_zero, hu1_eq_p2, hch_eq]
          simp

      rintro w₁ ⟨B₁, hB₁, hw₁⟩ w₂ ⟨B₂, hB₂, hw₂⟩ hEq
      rw [hMem_latFinsets] at hB₁ hB₂
      rcases hB₁ with ⟨s₁, hs₁, rfl⟩ | rfl <;> rcases hB₂ with ⟨s₂, hs₂, rfl⟩ | rfl
      · rcases le_total s₁ s₂ with hle | hge
        · exact hSegSeg_le s₁ s₂ hs₁ hs₂ hle w₁ hw₁ w₂ hw₂ hEq
        · exact (hSegSeg_le s₂ s₁ hs₂ hs₁ hge w₂ hw₂ w₁ hw₁ hEq.symm).symm
      · exact hSegCap s₁ hs₁ w₁ hw₁ w₂ hw₂ hEq
      · exact (hSegCap s₂ hs₂ w₂ hw₂ w₁ hw₁ hEq.symm).symm
      · let PM := P_vert M hM_lt
        obtain ⟨_, _, _, hsum1, hw1_eq⟩ := hUnpackSimp3
          (hCast_ne_vr3 _ lo).symm hA_ne_Bhi (hCast_ne_vr3 _ hi) hw₁
        obtain ⟨_, _, _, hsum2, hw2_eq⟩ := hUnpackSimp3
          (hCast_ne_vr3 _ lo).symm hA_ne_Bhi (hCast_ne_vr3 _ hi) hw₂
        have hg1 : graftMap w₁ = w₁ A • pos_graft A + w₁ PM • pos_graft PM +
            w₁ B_hi • pos_graft B_hi := by
          conv_lhs => rw [hw1_eq]; exact hGraft3 A PM B_hi _ _ _
        have hg2 : graftMap w₂ = w₂ A • pos_graft A + w₂ PM • pos_graft PM +
            w₂ B_hi • pos_graft B_hi := by
          conv_lhs => rw [hw2_eq]; exact hGraft3 A PM B_hi _ _ _
        have hx_eq : (w₁ A + w₁ B_hi) * Δ = (w₂ A + w₂ B_hi) * Δ := by
          have hx1 : mfsTrapX r_mid lo hi (graftMap w₁) = (w₁ A + w₁ B_hi) * Δ := by
            rw [hg1, hTrapX_aff3 (w₁ A) (w₁ PM) (w₁ B_hi)
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum1]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.1, (hPs_coords M hM_lt).2.1, hBhi_coords.2.1]
            ring
          have hx2 : mfsTrapX r_mid lo hi (graftMap w₂) = (w₂ A + w₂ B_hi) * Δ := by
            rw [hg2, hTrapX_aff3 (w₂ A) (w₂ PM) (w₂ B_hi)
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum2]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.1, (hPs_coords M hM_lt).2.1, hBhi_coords.2.1]
            ring
          rw [← hx1, hEq, hx2]
        have hab_eq : w₁ A + w₁ B_hi = w₂ A + w₂ B_hi := mul_right_cancel₀ hΔ_ne hx_eq
        have hp_eq : w₁ PM = w₂ PM := by
          dsimp [A, B_hi, PM, P_vert] at hab_eq ⊢
          linarith
        have hy_eq : w₁ PM * r_mid + w₁ B_hi * r'_3 = w₂ PM * r_mid + w₂ B_hi * r'_3 := by
          have hy1 : mfsTrapY lo hi (graftMap w₁) = w₁ PM * r_mid + w₁ B_hi * r'_3 := by
            rw [hg1, hTrapY_aff3 (w₁ A) (w₁ PM) (w₁ B_hi)
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum1]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords M hM_lt).2.2.1, hy_M, hBhi_coords.2.2.1]
            ring
          have hy2 : mfsTrapY lo hi (graftMap w₂) = w₂ PM * r_mid + w₂ B_hi * r'_3 := by
            rw [hg2, hTrapY_aff3 (w₂ A) (w₂ PM) (w₂ B_hi)
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum2]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords M hM_lt).2.2.1, hy_M, hBhi_coords.2.2.1]
            ring
          rw [← hy1, hEq, hy2]
        have hb_eq : w₁ B_hi = w₂ B_hi := by nlinarith
        have ha_eq : w₁ A = w₂ A := by linarith
        dsimp [A, B_hi, PM, P_vert] at ha_eq hp_eq hb_eq
        rw [hw1_eq, hw2_eq, ha_eq, hp_eq, hb_eq]

    · 
      apply Set.Subset.antisymm
      · 
        rintro _ ⟨w, ⟨B, hB, hw⟩, rfl⟩
        have hB_in_trap : ∀ v ∈ B, pos_graft v ∈ mfsTrapSet r'_3 r_mid lo hi := by
          rw [hMem_latFinsets] at hB
          rcases hB with ⟨s, hs, rfl⟩ | rfl
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hA_coords.2.2.2
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · exact (hPs_coords s (Nat.lt_of_succ_lt hs)).2.2.2.2.2
              · rw [Finset.mem_singleton.mp hv]; exact (hPs_coords (s + 1) hs).2.2.2.2.2
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hA_coords.2.2.2
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · exact (hPs_coords M hM_lt).2.2.2.2.2
              · rw [Finset.mem_singleton.mp hv]; exact hBhi_coords.2.2.2
        have h_coord_w : ∀ m : Fin 4,
            mheTetFaceCoord m (graftMap w) = ∑ v, w v * mheTetFaceCoord m (pos_graft v) := by
          intro m; dsimp [graftMap]; rw [Fintype.linearCombination_apply]
          exact hFaceCoord_comb m w pos_graft hw.2.1
        have h_vert_prop : ∀ v : Fin (N_keep + 12), w v ≠ 0 →
            pos_graft v ∈ mfsTrapSet r'_3 r_mid lo hi :=
          fun v hne => hB_in_trap v (by by_contra hn; exact hne (hw.2.2 v hn))
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [h_coord_w i₂, h_coord_w i₁]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h0 : w v = 0
          · rw [h0, zero_mul, zero_mul]
          · rw [(h_vert_prop v h0).1]
        · rw [h_coord_w i₁]
          calc (1 - r_mid) / 4
              = (∑ v, w v) * ((1 - r_mid) / 4) := by rw [hw.2.1, one_mul]
            _ = ∑ v, w v * ((1 - r_mid) / 4) := Finset.sum_mul _ _ _
            _ ≤ ∑ v, w v * mheTetFaceCoord i₁ (pos_graft v) := Finset.sum_le_sum fun v _ => by
                by_cases h0 : w v = 0
                · rw [h0, zero_mul, zero_mul]
                · exact mul_le_mul_of_nonneg_left (h_vert_prop v h0).2.1 (hw.1 v)
        · rw [h_coord_w i₁]
          calc ∑ v, w v * mheTetFaceCoord i₁ (pos_graft v)
              ≤ ∑ v, w v * ((1 - r'_3) / 4) := Finset.sum_le_sum fun v _ => by
                by_cases h0 : w v = 0
                · rw [h0, zero_mul, zero_mul]
                · exact mul_le_mul_of_nonneg_left (h_vert_prop v h0).2.2.1 (hw.1 v)
            _ = (∑ v, w v) * ((1 - r'_3) / 4) := (Finset.sum_mul _ _ _).symm
            _ = (1 - r'_3) / 4 := by rw [hw.2.1, one_mul]
        · rw [h_coord_w i₁, h_coord_w lo]
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h0 : w v = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (h_vert_prop v h0).2.2.2.1 (hw.1 v)
        · rw [h_coord_w i₁, h_coord_w hi]
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h0 : w v = 0
          · rw [h0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (h_vert_prop v h0).2.2.2.2 (hw.1 v)

      · 
        intro q hq
        obtain ⟨hq_eq, hx_nn, hx_le, hy_nn, h4xy_le⟩ := (hTrap_iff q).mp hq
        let xq := mfsTrapX r_mid lo hi q
        let yq := mfsTrapY lo hi q
        let σ := xq / Δ
        have hσ_nn : 0 ≤ σ := div_nonneg hx_nn (le_of_lt hΔ_pos)
        have hσ_le1 : σ ≤ 1 := (div_le_one hΔ_pos).mpr hx_le
        by_cases h_br : yq < (1 - σ) * r_mid
        · 
          have h1σ_pos : 0 < 1 - σ := by
            have hprod : 0 < (1 - σ) * r_mid := lt_of_le_of_lt hy_nn h_br
            exact (mul_pos_iff_of_pos_right hrmid_pos).mp hprod
          have h1σ_ne : 1 - σ ≠ 0 := ne_of_gt h1σ_pos
          let y_til : ℝ := yq / (1 - σ)
          have hytil_nn : 0 ≤ y_til := div_nonneg hy_nn (le_of_lt h1σ_pos)
          have hytil_lt : y_til < r_mid := (div_lt_iff₀ h1σ_pos).mpr (by linarith)
          let Pred : ℕ → Prop := fun s => s < M ∧ y_til ≤ y_fn (s + 1)
          letI : DecidablePred Pred := Classical.decPred Pred
          have hex : ∃ s : ℕ, Pred s := by
            refine ⟨M - 1, by omega, ?_⟩
            have h_idx : M - 1 + 1 = M := by omega
            rw [h_idx, hy_M]
            exact le_of_lt hytil_lt
          let s := Nat.find hex
          obtain ⟨hs_lt_M, h_ytil_hi⟩ := Nat.find_spec hex
          have h_ytil_lo : y_fn s ≤ y_til := by
            by_cases hs0_eq : s = 0
            · rw [hs0_eq, hy_0]; exact hytil_nn
            · have hs_sub_lt : s - 1 < s := by omega
              have hnot := Nat.find_min hex hs_sub_lt
              dsimp [Pred] at hnot
              push_neg at hnot
              have h_idx : s - 1 + 1 = s := by omega
              have hlt' := hnot (by omega)
              rw [h_idx] at hlt'
              exact le_of_lt hlt'
          have hs1_lt : s + 1 < ch.length := by omega
          have hs0_lt : s < ch.length := Nat.lt_of_succ_lt hs1_lt
          have hdy_pos : 0 < y_fn (s + 1) - y_fn s := sub_pos.mpr (hy_step s hs1_lt)
          have hdy_ne : y_fn (s + 1) - y_fn s ≠ 0 := ne_of_gt hdy_pos
          let α : ℝ := (yq - (1 - σ) * y_fn s) / (y_fn (s + 1) - y_fn s)
          let β : ℝ := ((1 - σ) * y_fn (s + 1) - yq) / (y_fn (s + 1) - y_fn s)
          have hα_nn : 0 ≤ α := by
            refine div_nonneg ?_ (le_of_lt hdy_pos)
            have := (le_div_iff₀ h1σ_pos).mp h_ytil_lo
            linarith
          have hβ_nn : 0 ≤ β := by
            refine div_nonneg ?_ (le_of_lt hdy_pos)
            have := (div_le_iff₀ h1σ_pos).mp h_ytil_hi
            linarith
          have hsum_w : σ + β + α = 1 := by
            dsimp [α, β]; field_simp [hdy_ne]; ring
          let P0 := P_vert s hs0_lt; let P1 := P_vert (s + 1) hs1_lt
          let B_seg : Finset (Fin (N_keep + 12)) := {A, P0, P1}
          let w := σ • Pi.single A (1 : ℝ) + β • Pi.single P0 (1 : ℝ) + α • Pi.single P1 (1 : ℝ)
          have hw_mem : w ∈ zhSimplexCarrier (N_keep + 12) B_seg :=
            hMkSimp3 A P0 P1 σ β α (by simp [B_seg]) (by simp [B_seg]) (by simp [B_seg])
              hσ_nn hβ_nn hα_nn hsum_w
          have hB_mem : B_seg ∈ mfsLatPairFinsets N_keep ridgeCh lo hi :=
            (hMem_latFinsets B_seg).mpr (Or.inl ⟨s, hs1_lt, rfl⟩)
          refine ⟨w, ⟨B_seg, hB_mem, hw_mem⟩, ?_⟩
          have hg_w : graftMap w = σ • pos_graft A + β • pos_graft P0 + α • pos_graft P1 :=
            hGraft3 A P0 P1 σ β α
          refine hTrap_ext (graftMap w) q ?_ hq_eq ?_ ?_
          · rw [hg_w, hFaceCoord_aff3 i₂ σ β α
              (pos_graft A) (pos_graft P0) (pos_graft P1) hsum_w,
              hFaceCoord_aff3 i₁ σ β α
              (pos_graft A) (pos_graft P0) (pos_graft P1) hsum_w]
            dsimp only [P0, P1, P_vert]
            rw [hA_coords.1, (hPs_coords s hs0_lt).1, (hPs_coords (s + 1) hs1_lt).1]
          · rw [hg_w, hTrapX_aff3 σ β α
              (pos_graft A) (pos_graft P0) (pos_graft P1) hsum_w]
            dsimp only [P0, P1, P_vert]
            rw [hA_coords.2.1, (hPs_coords s hs0_lt).2.1, (hPs_coords (s + 1) hs1_lt).2.1]
            dsimp [σ, xq]; field_simp [hΔ_ne]; ring
          · rw [hg_w, hTrapY_aff3 σ β α
              (pos_graft A) (pos_graft P0) (pos_graft P1) hsum_w]
            dsimp only [P0, P1, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords s hs0_lt).2.2.1, (hPs_coords (s + 1) hs1_lt).2.2.1]
            dsimp [α, β, yq]; field_simp [hdy_ne]; ring
        · 
          have h_ge : (1 - σ) * r_mid ≤ yq := le_of_not_gt h_br
          let lam_P : ℝ := 1 - σ
          let lam_B : ℝ := (yq - (1 - σ) * r_mid) / r'_3
          let lam_A : ℝ := (r_mid - 4 * xq - yq) / r'_3
          have hlamP_nn : 0 ≤ lam_P := by linarith
          have hlamB_nn : 0 ≤ lam_B := div_nonneg (by linarith) (le_of_lt hr3p_pos)
          have hlamA_nn : 0 ≤ lam_A := div_nonneg (by dsimp [xq, yq]; linarith) (le_of_lt hr3p_pos)
          have hsum_w : lam_A + lam_P + lam_B = 1 := by
            dsimp [lam_A, lam_P, lam_B, σ, Δ]
            field_simp [hr3p_ne, hdiff_ne]
            ring
          let PM := P_vert M hM_lt
          let B_cap : Finset (Fin (N_keep + 12)) := {A, PM, B_hi}
          let w := lam_A • Pi.single A (1 : ℝ) + lam_P • Pi.single PM (1 : ℝ) +
            lam_B • Pi.single B_hi (1 : ℝ)
          have hw_mem : w ∈ zhSimplexCarrier (N_keep + 12) B_cap :=
            hMkSimp3 A PM B_hi lam_A lam_P lam_B (by simp [B_cap]) (by simp [B_cap])
              (by simp [B_cap]) hlamA_nn hlamP_nn hlamB_nn hsum_w
          have hB_mem : B_cap ∈ mfsLatPairFinsets N_keep ridgeCh lo hi :=
            (hMem_latFinsets B_cap).mpr (Or.inr rfl)
          refine ⟨w, ⟨B_cap, hB_mem, hw_mem⟩, ?_⟩
          have hg_w : graftMap w =
              lam_A • pos_graft A + lam_P • pos_graft PM + lam_B • pos_graft B_hi :=
            hGraft3 A PM B_hi lam_A lam_P lam_B
          refine hTrap_ext (graftMap w) q ?_ hq_eq ?_ ?_
          · rw [hg_w, hFaceCoord_aff3 i₂ lam_A lam_P lam_B
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum_w,
              hFaceCoord_aff3 i₁ lam_A lam_P lam_B
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum_w]
            dsimp only [PM, P_vert]
            rw [hA_coords.1, (hPs_coords M hM_lt).1, hBhi_coords.1]
          · rw [hg_w, hTrapX_aff3 lam_A lam_P lam_B
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum_w]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.1, (hPs_coords M hM_lt).2.1, hBhi_coords.2.1]
            dsimp [lam_A, lam_B, σ, xq, Δ]
            field_simp [hr3p_ne, hdiff_ne]
            ring
          · rw [hg_w, hTrapY_aff3 lam_A lam_P lam_B
              (pos_graft A) (pos_graft PM) (pos_graft B_hi) hsum_w]
            dsimp only [PM, P_vert]
            rw [hA_coords.2.2.1, (hPs_coords M hM_lt).2.2.1, hy_M, hBhi_coords.2.2.1]
            dsimp [lam_P, lam_B, yq]
            field_simp [hr3p_ne]
            ring

  
  
  
  have hBot_surj : ∀ (i : Fin 4) (q : R3),
      q ∈ mfsFrustSector r'_3 r_mid i →
      mheTetFaceCoord i q = (1 - r'_3) / 4 →
      ∃ w ∈ zhSimplexCarrier (N_keep + 12) (mfsBotFinset N_keep i), graftMap w = q := by
    intro i q hq hli
    let o := mfgOther3 i
    obtain ⟨hne1, hne2, hne3, _, _, _⟩ := hOther3_ne i
    let a₁ : ℝ := (mheTetFaceCoord o.1 q - (1 - r'_3) / 4) / r'_3
    let a₂ : ℝ := (mheTetFaceCoord o.2.1 q - (1 - r'_3) / 4) / r'_3
    let a₃ : ℝ := (mheTetFaceCoord o.2.2 q - (1 - r'_3) / 4) / r'_3
    have ha1_nn : 0 ≤ a₁ := div_nonneg (by linarith [hq.2.2 o.1]) (le_of_lt hr3p_pos)
    have ha2_nn : 0 ≤ a₂ := div_nonneg (by linarith [hq.2.2 o.2.1]) (le_of_lt hr3p_pos)
    have ha3_nn : 0 ≤ a₃ := div_nonneg (by linarith [hq.2.2 o.2.2]) (le_of_lt hr3p_pos)
    have hsum_q := hFaceSum_other3 i q
    have hsum_a : a₁ + a₂ + a₃ = 1 := by
      dsimp [a₁, a₂, a₃, o]
      field_simp [hr3p_ne]
      linarith
    let v₁ := mfgVr3Vert N_keep o.1
    let v₂ := mfgVr3Vert N_keep o.2.1
    let v₃ := mfgVr3Vert N_keep o.2.2
    let w := a₁ • Pi.single v₁ (1 : ℝ) + a₂ • Pi.single v₂ (1 : ℝ) + a₃ • Pi.single v₃ (1 : ℝ)
    refine ⟨w, hMkSimp3 v₁ v₂ v₃ a₁ a₂ a₃
      (by simp [mfsBotFinset, v₁, o]) (by simp [mfsBotFinset, v₂, o])
      (by simp [mfsBotFinset, v₃, o]) ha1_nn ha2_nn ha3_nn hsum_a, ?_⟩
    rw [hGraft3 v₁ v₂ v₃ a₁ a₂ a₃, hPos_vr3, hPos_vr3, hPos_vr3]
    refine hFace_ext _ q fun m => ?_
    rw [hFaceCoord_aff3 m a₁ a₂ a₃ _ _ _ hsum_a,
      hHomVert_coord, hHomVert_coord, hHomVert_coord]
    rcases hOther3_cov i m with rfl | rfl | rfl | rfl
    · rw [if_neg hne1.symm, if_neg hne2.symm, if_neg hne3.symm, hli]
      have ha3_eq : a₃ = 1 - a₁ - a₂ := by linarith [hsum_a]
      rw [ha3_eq]; ring
    · obtain ⟨_, _, _, h12, h13, _⟩ := hOther3_ne i
      change _ = mheTetFaceCoord o.1 q
      rw [if_pos rfl, if_neg h12, if_neg h13]
      have ha3_eq : a₃ = 1 - a₁ - a₂ := by linarith [hsum_a]
      rw [ha3_eq]
      dsimp [a₁]; field_simp [hr3p_ne]; ring
    · obtain ⟨_, _, _, h12, _, h23⟩ := hOther3_ne i
      change _ = mheTetFaceCoord o.2.1 q
      rw [if_neg h12.symm, if_pos rfl, if_neg h23]
      have ha3_eq : a₃ = 1 - a₁ - a₂ := by linarith [hsum_a]
      rw [ha3_eq]
      dsimp [a₂]; field_simp [hr3p_ne]; ring
    · obtain ⟨_, _, _, _, h13, h23⟩ := hOther3_ne i
      change _ = mheTetFaceCoord o.2.2 q
      rw [if_neg h13.symm, if_neg h23.symm, if_pos rfl]
      have ha1_eq : a₁ = 1 - a₂ - a₃ := by linarith [hsum_a]
      rw [ha1_eq]
      dsimp [a₃]; field_simp [hr3p_ne]; ring

  have hTop_surj : ∀ (i : Fin 4) (q : R3),
      q ∈ mfsFrustSector r'_3 r_mid i →
      mheTetFaceCoord i q = (1 - r_mid) / 4 →
      ∃ τ ∈ trisD i, ∃ w ∈ zhSimplexCarrier (N_keep + 12) (mfsTopFinset τ), graftMap w = q := by
    intro i q hq hli
    have hq_cl : q ∈ wtClosedHomTet r_mid :=
      (hClosedHom_iff hrmid_pos q).mpr fun m => hli ▸ hq.2.2 m
    have hq_mem : q ∈ ⋃ τ ∈ trisD i,
        (Fintype.linearCombination ℝ pos_V) '' zhSimplexCarrier N_keep (mfgTriFinset τ) := by
      rw [(hSeam.2.2.1 i).2.2]
      exact ⟨hq_cl, hli⟩
    rcases Set.mem_iUnion₂.mp hq_mem with ⟨τ, hτ, x, hx, rfl⟩
    let w : Fin (N_keep + 12) → ℝ := Fin.addCases x (fun _ => 0)
    refine ⟨τ, hτ, w, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      refine Fin.addCases (fun u => ?_) (fun k => ?_) v
      · dsimp [w]; rw [Fin.addCases_left]; exact hx.1 u
      · dsimp [w]; rw [Fin.addCases_right]
    · dsimp [w]
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero, add_zero]
      exact hx.2.1
    · intro v hv
      refine Fin.addCases (fun u => ?_) (fun k => ?_) v hv
      · intro hu_not
        dsimp [w]; rw [Fin.addCases_left]
        refine hx.2.2 u fun hu_in => hu_not ?_
        dsimp [mfgTriFinset] at hu_in
        dsimp [mfsTopFinset]
        rcases Finset.mem_insert.mp hu_in with rfl | hu_in
        · simp
        · rcases Finset.mem_insert.mp hu_in with rfl | hu_in
          · simp
          · rw [Finset.mem_singleton.mp hu_in]; simp
      · intro _
        dsimp [w]; rw [Fin.addCases_right]
    · dsimp [graftMap, w]
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, hPos_cast, zero_smul,
        Finset.sum_const_zero, add_zero]

  have hVr3_readout : ∀ (w : Fin (N_keep + 12) → ℝ),
      (∑ v : Fin (N_keep + 12), w v) = 1 →
      (∀ v : Fin (N_keep + 12), w v ≠ 0 → v ∈ Finset.univ.image (mfgVr3Vert N_keep)) →
      ∀ m : Fin 4,
        mheTetFaceCoord m (graftMap w) = (1 - r'_3) / 4 + r'_3 * w (mfgVr3Vert N_keep m) := by
    intro w hw_sum hw_supp m
    let S3 := Finset.univ.image (mfgVr3Vert N_keep)
    have hS3_sum : ∑ j : Fin 4, w (mfgVr3Vert N_keep j) = 1 := by
      calc ∑ j : Fin 4, w (mfgVr3Vert N_keep j)
          = ∑ v ∈ S3, w v := (Finset.sum_image (fun _ _ _ _ h => hInj_vr3 h)).symm
        _ = ∑ v ∈ Finset.univ, w v :=
              Finset.sum_subset (Finset.subset_univ S3)
                (fun v _ hv => by by_contra hne; exact hv (hw_supp v hne))
        _ = 1 := hw_sum
    dsimp [graftMap]
    rw [Fintype.linearCombination_apply, hFaceCoord_comb m w pos_graft hw_sum]
    calc ∑ v : Fin (N_keep + 12), w v * mheTetFaceCoord m (pos_graft v)
        = ∑ v ∈ S3, w v * mheTetFaceCoord m (pos_graft v) :=
            (Finset.sum_subset (Finset.subset_univ S3) (fun v _ hv => by
              have hw0 : w v = 0 := by by_contra hne; exact hv (hw_supp v hne)
              rw [hw0, zero_mul])).symm
      _ = ∑ j : Fin 4, w (mfgVr3Vert N_keep j) *
            mheTetFaceCoord m (pos_graft (mfgVr3Vert N_keep j)) :=
            Finset.sum_image (fun _ _ _ _ h => hInj_vr3 h)
      _ = ∑ j : Fin 4,
            (w (mfgVr3Vert N_keep j) * ((1 - r'_3) / 4) +
             if j = m then r'_3 * w (mfgVr3Vert N_keep j) else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hPos_vr3 j, hHomVert_coord]
            by_cases hjm : j = m
            · subst hjm; simp; ring
            · have hmj : m ≠ j := Ne.symm hjm
              simp [hjm, hmj]
      _ = (∑ j : Fin 4, w (mfgVr3Vert N_keep j)) * ((1 - r'_3) / 4) +
            r'_3 * w (mfgVr3Vert N_keep m) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            simp [Finset.sum_ite_eq']
      _ = (1 - r'_3) / 4 + r'_3 * w (mfgVr3Vert N_keep m) := by
            rw [hS3_sum, one_mul]

  have hBdryFinset_cast_tri : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12))),
      B ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i →
      (∃ u : Fin N_keep, Fin.castAdd 12 u ∈ B) →
      ∃ τ ∈ trisD i, ∀ u : Fin N_keep, Fin.castAdd 12 u ∈ B → u ∈ mfgTriFinset τ := by
    intro i B hB ⟨u₀, hu₀⟩
    dsimp only [mfsSectorBdryFinsets] at hB
    rcases List.mem_append.mp hB with hB_bt | hB_lat
    · rcases List.mem_append.mp hB_bt with hB_bot | hB_top
      · simp only [List.mem_singleton] at hB_bot
        subst hB_bot
        exfalso
        dsimp [mfsBotFinset] at hu₀
        rcases Finset.mem_insert.mp hu₀ with h | h
        · exact hCast_ne_vr3 u₀ _ h
        · rcases Finset.mem_insert.mp h with h | h
          · exact hCast_ne_vr3 u₀ _ h
          · exact hCast_ne_vr3 u₀ _ (Finset.mem_singleton.mp h)
      · rcases List.mem_map.mp hB_top with ⟨τ, hτ, rfl⟩
        refine ⟨τ, hτ, fun u hu => ?_⟩
        dsimp [mfsTopFinset] at hu
        dsimp [mfgTriFinset]
        rcases Finset.mem_insert.mp hu with h | h
        · rw [hInj_cast h]; simp
        · rcases Finset.mem_insert.mp h with h | h
          · rw [hInj_cast h]; simp
          · rw [hInj_cast (Finset.mem_singleton.mp h)]; simp
    · rcases List.mem_flatMap.mp hB_lat with ⟨⟨lo, hi⟩, hp_mem, hB_pair⟩
      obtain ⟨hlt, hlo_ne, hhi_ne, _, _⟩ := hRidgePairs_info i lo hi hp_mem
      obtain ⟨h2, _, _, _, _, h_step_tri⟩ := hSeam.2.2.2 lo hi hlt
      dsimp only [mfsLatPairFinsets] at hB_pair
      rw [dif_pos h2] at hB_pair
      rcases List.mem_append.mp hB_pair with h_seg | h_cap
      · rcases List.mem_map.mp h_seg with ⟨s, _, rfl⟩
        have hs1 : s.val + 1 < (ridgeCh lo hi).length := Nat.add_lt_of_lt_sub s.isLt
        obtain ⟨τ, hτ, hsub⟩ := (h_step_tri s.val hs1).2 i hlo_ne hhi_ne
        refine ⟨τ, hτ, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with h | hu
        · exact False.elim (hCast_ne_vr3 u lo h)
        · rcases Finset.mem_insert.mp hu with h | hu
          · rw [hInj_cast h]; exact hsub (by simp)
          · rw [hInj_cast (Finset.mem_singleton.mp hu)]; exact hsub (by simp)
      · simp only [List.mem_singleton] at h_cap
        subst h_cap
        have hs1 : (ridgeCh lo hi).length - 2 + 1 < (ridgeCh lo hi).length := by omega
        obtain ⟨τ, hτ, hsub⟩ := (h_step_tri ((ridgeCh lo hi).length - 2) hs1).2 i hlo_ne hhi_ne
        refine ⟨τ, hτ, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with h | hu
        · exact False.elim (hCast_ne_vr3 u lo h)
        · rcases Finset.mem_insert.mp hu with h | hu
          · rw [hInj_cast h]
            have h_idx : (ridgeCh lo hi).length - 2 + 1 = (ridgeCh lo hi).length - 1 := by omega
            have hmem2 : (ridgeCh lo hi)[(ridgeCh lo hi).length - 2 + 1]'hs1 ∈ mfgTriFinset τ :=
              hsub (by simp)
            simpa [h_idx] using hmem2
          · exact False.elim (hCast_ne_vr3 u hi (Finset.mem_singleton.mp hu))

  have hBdry_inj : ∀ (i₁ i₂ : Fin 4) (B₁ B₂ : Finset (Fin (N_keep + 12))),
      B₁ ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i₁ →
      B₂ ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i₂ →
      ∀ w₁ ∈ zhSimplexCarrier (N_keep + 12) B₁,
      ∀ w₂ ∈ zhSimplexCarrier (N_keep + 12) B₂,
      graftMap w₁ = graftMap w₂ → w₁ = w₂ := by
    intro i₁ i₂ B₁ B₂ hB₁ hB₂ w₁ hw₁ w₂ hw₂ hEq
    have hw1_ins : w₁ ∈ zhSimplexCarrier (N_keep + 12) (insert (mfgCentVert N_keep i₁) B₁) :=
      ⟨hw₁.1, hw₁.2.1, fun v hv => hw₁.2.2 v (fun h => hv (Finset.mem_insert_of_mem h))⟩
    have hw2_ins : w₂ ∈ zhSimplexCarrier (N_keep + 12) (insert (mfgCentVert N_keep i₂) B₂) :=
      ⟨hw₂.1, hw₂.2.1, fun v hv => hw₂.2.2 v (fun h => hv (Finset.mem_insert_of_mem h))⟩
    let q := graftMap w₁
    have hq_sec1 : q ∈ mfsFrustSector r'_3 r_mid i₁ :=
      (hSimplex_cone_readout i₁ B₁ hB₁ w₁ hw1_ins).1
    have hq_sec2 : q ∈ mfsFrustSector r'_3 r_mid i₂ := by
      dsimp [q]; rw [hEq]
      exact (hSimplex_cone_readout i₂ B₂ hB₂ w₂ hw2_ins).1
    let L := mheTetFaceCoord i₁ q
    have hL_eq2 : mheTetFaceCoord i₂ q = L :=
      le_antisymm (hq_sec2.2.2 i₁) (hq_sec1.2.2 i₂)
    have hL_lo : (1 - r_mid) / 4 ≤ L := hq_sec1.1
    have hL_hi : L ≤ (1 - r'_3) / 4 := hq_sec1.2.1

    obtain ⟨_, hB1_verts, _⟩ := hBdryFinset_props i₁ B₁ hB₁
    obtain ⟨_, hB2_verts, _⟩ := hBdryFinset_props i₂ B₂ hB₂

    rcases eq_or_lt_of_le hL_hi with hL_top_r3 | hL_lt_r3
    · 
      have hSupp_vr3 : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12))) (w : Fin (N_keep + 12) → ℝ),
          (∀ v ∈ B, pos_graft v ∈ mfsFrustSector r'_3 r_mid i ∧
            ((∃ j : Fin 4, j ≠ i ∧ v = mfgVr3Vert N_keep j ∧
                mheTetFaceCoord i (pos_graft v) = (1 - r'_3) / 4) ∨
             (∃ u ∈ V_mid, v = Fin.castAdd 12 u ∧
                mheTetFaceCoord i (pos_graft v) = (1 - r_mid) / 4))) →
          w ∈ zhSimplexCarrier (N_keep + 12) B →
          mheTetFaceCoord i (graftMap w) = (1 - r'_3) / 4 →
          ∀ v : Fin (N_keep + 12), w v ≠ 0 → v ∈ Finset.univ.image (mfgVr3Vert N_keep) := by
        intro i B w hBv hw hli_eq v hwv
        have hvB : v ∈ B := by by_contra hn; exact hwv (hw.2.2 v hn)
        let g : Fin (N_keep + 12) → ℝ :=
          fun x => w x * ((1 - r'_3) / 4 - mheTetFaceCoord i (pos_graft x))
        have hg_nn : ∀ x ∈ (Finset.univ : Finset (Fin (N_keep + 12))), 0 ≤ g x := by
          intro x _
          dsimp [g]
          by_cases hwx : w x = 0
          · rw [hwx, zero_mul]
          · have hxB : x ∈ B := by by_contra hn; exact hwx (hw.2.2 x hn)
            exact mul_nonneg (hw.1 x) (sub_nonneg.mpr (hBv x hxB).1.2.1)
        have hg_sum0 : ∑ x : Fin (N_keep + 12), g x = 0 := by
          dsimp [g]
          have hcomb : mheTetFaceCoord i (graftMap w) =
              ∑ x, w x * mheTetFaceCoord i (pos_graft x) := by
            dsimp [graftMap]; rw [Fintype.linearCombination_apply]
            exact hFaceCoord_comb i w pos_graft hw.2.1
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul,
            ← hcomb, hli_eq, sub_self]
        have hg0 := (Finset.sum_eq_zero_iff_of_nonneg hg_nn).mp hg_sum0 v (Finset.mem_univ v)
        dsimp [g] at hg0
        rcases (hBv v hvB).2 with ⟨j, _, rfl, _⟩ | ⟨u, _, rfl, hmid⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        · exfalso
          rw [hmid] at hg0
          rcases mul_eq_zero.mp hg0 with h0 | hsub
          · exact hwv h0
          · linarith
      have hs1 := hSupp_vr3 i₁ B₁ w₁ hB1_verts hw₁ hL_top_r3
      have hs2 := hSupp_vr3 i₂ B₂ w₂ hB2_verts hw₂ (by rw [← hEq]; exact hL_eq2.trans hL_top_r3)
      ext v
      by_cases hv_in : v ∈ Finset.univ.image (mfgVr3Vert N_keep)
      · rcases Finset.mem_image.mp hv_in with ⟨m, _, rfl⟩
        have hr1 := hVr3_readout w₁ hw₁.2.1 hs1 m
        have hr2 := hVr3_readout w₂ hw₂.2.1 hs2 m
        rw [hEq] at hr1
        nlinarith
      · have h1 : w₁ v = 0 := by by_contra hne; exact hv_in (hs1 v hne)
        have h2' : w₂ v = 0 := by by_contra hne; exact hv_in (hs2 v hne)
        rw [h1, h2']

    · rcases eq_or_lt_of_le hL_lo with hL_bot_mid | hL_gt_mid
      · 
        have hL_mid : L = (1 - r_mid) / 4 := hL_bot_mid.symm
        have hSupp_cast : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12))) (w : Fin (N_keep + 12) → ℝ),
            (∀ v ∈ B, pos_graft v ∈ mfsFrustSector r'_3 r_mid i ∧
              ((∃ j : Fin 4, j ≠ i ∧ v = mfgVr3Vert N_keep j ∧
                  mheTetFaceCoord i (pos_graft v) = (1 - r'_3) / 4) ∨
               (∃ u ∈ V_mid, v = Fin.castAdd 12 u ∧
                  mheTetFaceCoord i (pos_graft v) = (1 - r_mid) / 4))) →
            w ∈ zhSimplexCarrier (N_keep + 12) B →
            mheTetFaceCoord i (graftMap w) = (1 - r_mid) / 4 →
            ∀ k : Fin 12, w (Fin.natAdd N_keep k) = 0 := by
          intro i B w hBv hw hli_eq k
          by_contra hwk
          have hvk : Fin.natAdd N_keep k ∈ B := by by_contra hn; exact hwk (hw.2.2 _ hn)
          let g : Fin (N_keep + 12) → ℝ :=
            fun x => w x * (mheTetFaceCoord i (pos_graft x) - (1 - r_mid) / 4)
          have hg_nn : ∀ x ∈ (Finset.univ : Finset (Fin (N_keep + 12))), 0 ≤ g x := by
            intro x _
            dsimp [g]
            by_cases hwx : w x = 0
            · rw [hwx, zero_mul]
            · have hxB : x ∈ B := by by_contra hn; exact hwx (hw.2.2 x hn)
              exact mul_nonneg (hw.1 x) (sub_nonneg.mpr (hBv x hxB).1.1)
          have hg_sum0 : ∑ x : Fin (N_keep + 12), g x = 0 := by
            dsimp [g]
            have hcomb : mheTetFaceCoord i (graftMap w) =
                ∑ x, w x * mheTetFaceCoord i (pos_graft x) := by
              dsimp [graftMap]; rw [Fintype.linearCombination_apply]
              exact hFaceCoord_comb i w pos_graft hw.2.1
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul,
              ← hcomb, hli_eq, sub_self]
          have hg0 := (Finset.sum_eq_zero_iff_of_nonneg hg_nn).mp hg_sum0
            (Fin.natAdd N_keep k) (Finset.mem_univ _)
          dsimp [g] at hg0
          rcases (hBv _ hvk).2 with ⟨j, _, _, hr3⟩ | ⟨u, _, hu_eq, _⟩
          · rw [hr3] at hg0
            rcases mul_eq_zero.mp hg0 with h0 | hsub
            · exact hwk h0
            · linarith
          · have hv := congrArg Fin.val hu_eq
            simp only [Fin.coe_natAdd, Fin.coe_castAdd] at hv
            have := u.isLt; omega
        have hnat1 := hSupp_cast i₁ B₁ w₁ hB1_verts hw₁ hL_mid
        have hnat2 := hSupp_cast i₂ B₂ w₂ hB2_verts hw₂
          (by rw [← hEq]; exact hL_eq2.trans hL_mid)
        have hPull : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12))) (w : Fin (N_keep + 12) → ℝ),
            B ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i →
            w ∈ zhSimplexCarrier (N_keep + 12) B →
            (∀ k : Fin 12, w (Fin.natAdd N_keep k) = 0) →
            (∃ τ ∈ trisD i,
              (fun u => w (Fin.castAdd 12 u)) ∈ zhSimplexCarrier N_keep (mfgTriFinset τ)) ∧
            Fintype.linearCombination ℝ pos_V (fun u => w (Fin.castAdd 12 u)) = graftMap w := by
          intro i B w hB hw hnat0
          have hsum_u : ∑ u : Fin N_keep, w (Fin.castAdd 12 u) = 1 := by
            have hs := hw.2.1
            rw [Fin.sum_univ_add] at hs
            have h0 : ∑ k : Fin 12, w (Fin.natAdd N_keep k) = 0 :=
              Finset.sum_eq_zero fun k _ => hnat0 k
            linarith
          have hex_u : ∃ u : Fin N_keep, Fin.castAdd 12 u ∈ B := by
            by_contra hno
            push_neg at hno
            have h0 : ∑ u : Fin N_keep, w (Fin.castAdd 12 u) = 0 :=
              Finset.sum_eq_zero fun u _ => hw.2.2 _ (hno u)
            linarith
          obtain ⟨τ, hτ, hsub⟩ := hBdryFinset_cast_tri i B hB hex_u
          refine ⟨⟨τ, hτ, fun u => hw.1 _, hsum_u, fun u hu => ?_⟩, ?_⟩
          · exact hw.2.2 _ (fun hmem => hu (hsub u hmem))
          · dsimp [graftMap]
            rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, Fin.sum_univ_add]
            have h0 : ∑ k : Fin 12, w (Fin.natAdd N_keep k) • pos_graft (Fin.natAdd N_keep k) = 0 :=
              Finset.sum_eq_zero fun k _ => by rw [hnat0 k, zero_smul]
            rw [h0, add_zero]
            exact Finset.sum_congr rfl fun u _ => by rw [hPos_cast u]
        obtain ⟨⟨τ₁, hτ₁, hx₁⟩, hLV₁⟩ := hPull i₁ B₁ w₁ hB₁ hw₁ hnat1
        obtain ⟨⟨τ₂, hτ₂, hx₂⟩, hLV₂⟩ := hPull i₂ B₂ w₂ hB₂ hw₂ hnat2
        have hx_eq : (fun u => w₁ (Fin.castAdd 12 u)) = (fun u => w₂ (Fin.castAdd 12 u)) :=
          hSeam.2.1 ⟨i₁, τ₁, hτ₁, hx₁⟩ ⟨i₂, τ₂, hτ₂, hx₂⟩ (by rw [hLV₁, hLV₂, hEq])
        ext v
        refine Fin.addCases (fun u => ?_) (fun k => ?_) v
        · exact congrFun hx_eq u
        · rw [hnat1 k, hnat2 k]

      · 
        have hMust_lat : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12)))
            (w : Fin (N_keep + 12) → ℝ),
            B ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i →
            w ∈ zhSimplexCarrier (N_keep + 12) B →
            (1 - r_mid) / 4 < mheTetFaceCoord i (graftMap w) →
            mheTetFaceCoord i (graftMap w) < (1 - r'_3) / 4 →
            ∃ lo hi : Fin 4, (lo, hi) ∈ mfgRidgePairs i ∧
              B ∈ mfsLatPairFinsets N_keep ridgeCh lo hi := by
          intro i B w hB hw hgt hlt_hi
          dsimp only [mfsSectorBdryFinsets] at hB
          rcases List.mem_append.mp hB with hB_bt | hB_lat
          · exfalso
            have hcomb : mheTetFaceCoord i (graftMap w) =
                ∑ v, w v * mheTetFaceCoord i (pos_graft v) := by
              dsimp [graftMap]; rw [Fintype.linearCombination_apply]
              exact hFaceCoord_comb i w pos_graft hw.2.1
            rcases List.mem_append.mp hB_bt with hB_bot | hB_top
            · simp only [List.mem_singleton] at hB_bot
              subst hB_bot
              obtain ⟨hne1, hne2, hne3, _, _, _⟩ := hOther3_ne i
              have hval : mheTetFaceCoord i (graftMap w) = (1 - r'_3) / 4 := by
                rw [hcomb]
                calc ∑ v, w v * mheTetFaceCoord i (pos_graft v)
                    = ∑ v, w v * ((1 - r'_3) / 4) := Finset.sum_congr rfl fun v _ => by
                      by_cases hwv : w v = 0
                      · rw [hwv, zero_mul, zero_mul]
                      · have hvB : v ∈ mfsBotFinset N_keep i := by
                          by_contra hn; exact hwv (hw.2.2 v hn)
                        dsimp [mfsBotFinset] at hvB
                        rcases Finset.mem_insert.mp hvB with rfl | hvB
                        · rw [hPos_vr3, hHomVert_coord, if_neg hne1.symm, add_zero]
                        · rcases Finset.mem_insert.mp hvB with rfl | hvB
                          · rw [hPos_vr3, hHomVert_coord, if_neg hne2.symm, add_zero]
                          · rw [Finset.mem_singleton.mp hvB, hPos_vr3, hHomVert_coord,
                              if_neg hne3.symm, add_zero]
                  _ = (∑ v, w v) * ((1 - r'_3) / 4) := (Finset.sum_mul _ _ _).symm
                  _ = (1 - r'_3) / 4 := by rw [hw.2.1, one_mul]
              linarith
            · rcases List.mem_map.mp hB_top with ⟨τ, hτ, rfl⟩
              obtain ⟨_, _, hτ_pos⟩ := (hSeam.2.2.1 i).2.1 τ hτ
              have hval : mheTetFaceCoord i (graftMap w) = (1 - r_mid) / 4 := by
                rw [hcomb]
                calc ∑ v, w v * mheTetFaceCoord i (pos_graft v)
                    = ∑ v, w v * ((1 - r_mid) / 4) := Finset.sum_congr rfl fun v _ => by
                      by_cases hwv : w v = 0
                      · rw [hwv, zero_mul, zero_mul]
                      · have hvB : v ∈ mfsTopFinset τ := by
                          by_contra hn; exact hwv (hw.2.2 v hn)
                        dsimp [mfsTopFinset] at hvB
                        rcases Finset.mem_insert.mp hvB with rfl | hvB
                        · rw [hPos_cast, (hτ_pos τ.1 (by simp [mfgTriFinset])).2]
                        · rcases Finset.mem_insert.mp hvB with rfl | hvB
                          · rw [hPos_cast, (hτ_pos τ.2.1 (by simp [mfgTriFinset])).2]
                          · rw [Finset.mem_singleton.mp hvB, hPos_cast,
                              (hτ_pos τ.2.2 (by simp [mfgTriFinset])).2]
                  _ = (∑ v, w v) * ((1 - r_mid) / 4) := (Finset.sum_mul _ _ _).symm
                  _ = (1 - r_mid) / 4 := by rw [hw.2.1, one_mul]
              linarith
          · rcases List.mem_flatMap.mp hB_lat with ⟨⟨lo, hi⟩, hp_mem, hB_pair⟩
            exact ⟨lo, hi, hp_mem, hB_pair⟩

        obtain ⟨lo₁, hi₁, hp₁, hB₁_lat⟩ := hMust_lat i₁ B₁ w₁ hB₁ hw₁ hL_gt_mid hL_lt_r3
        obtain ⟨lo₂, hi₂, hp₂, hB₂_lat⟩ := hMust_lat i₂ B₂ w₂ hB₂ hw₂
          (by rw [← hEq, hL_eq2]; exact hL_gt_mid) (by rw [← hEq, hL_eq2]; exact hL_lt_r3)
        obtain ⟨hlt₁, _, _, hi1_or, _⟩ := hRidgePairs_info i₁ lo₁ hi₁ hp₁
        obtain ⟨hlt₂, _, _, hi2_or, _⟩ := hRidgePairs_info i₂ lo₂ hi₂ hp₂

        by_cases h_same_ridge : (lo₁, hi₁) = (lo₂, hi₂)
        · rcases Prod.mk.inj h_same_ridge with ⟨rfl, rfl⟩
          exact (hTrap_bij lo₁ hi₁ hlt₁).1 ⟨B₁, hB₁_lat, hw₁⟩ ⟨B₂, hB₂_lat, hw₂⟩ hEq
        · 
          have hq_trap1 : q ∈ mfsTrapSet r'_3 r_mid lo₁ hi₁ := by
            rw [← (hTrap_bij lo₁ hi₁ hlt₁).2]
            exact ⟨w₁, ⟨B₁, hB₁_lat, hw₁⟩, rfl⟩
          have hq_trap2 : q ∈ mfsTrapSet r'_3 r_mid lo₂ hi₂ := by
            dsimp [q]; rw [hEq, ← (hTrap_bij lo₂ hi₂ hlt₂).2]
            exact ⟨w₂, ⟨B₂, hB₂_lat, hw₂⟩, rfl⟩
          let j₁ := mfgMinOther lo₁ hi₁; let j'₁ := mfgMaxOther lo₁ hi₁
          let j₂ := mfgMinOther lo₂ hi₂; let j'₂ := mfgMaxOther lo₂ hi₂
          have hlj1 : mheTetFaceCoord j₁ q = L ∧ mheTetFaceCoord j'₁ q = L := by
            have heq := hq_trap1.1
            change mheTetFaceCoord j'₁ q = mheTetFaceCoord j₁ q at heq
            rcases hi1_or with h | h
            · change j₁ = i₁ at h; subst h; exact ⟨rfl, heq⟩
            · change j'₁ = i₁ at h; subst h; exact ⟨heq.symm, rfl⟩
          have hlj2 : mheTetFaceCoord j₂ q = L ∧ mheTetFaceCoord j'₂ q = L := by
            have heq := hq_trap2.1
            change mheTetFaceCoord j'₂ q = mheTetFaceCoord j₂ q at heq
            rcases hi2_or with h | h
            · change j₂ = i₂ at h; subst h; exact ⟨hL_eq2, heq.trans hL_eq2⟩
            · change j'₂ = i₂ at h; subst h; exact ⟨heq.symm.trans hL_eq2, hL_eq2⟩

          rcases hTwoRidges_dich lo₁ hi₁ lo₂ hi₂ hlt₁ hlt₂ h_same_ridge with
              h_opp | ⟨k_star, o₁, o₂, hpair1, hpair2, ho1_in, ho2_in, hk_nj1, _, _, _⟩
          · exfalso
            have hall_L : ∀ m : Fin 4, mheTetFaceCoord m q = L := by
              intro m
              rcases h_opp m with rfl | rfl | rfl | rfl
              · exact hlj1.1
              · exact hlj1.2
              · exact hlj2.1
              · exact hlj2.2
            have hsum_q := hFaceSum4 q
            rw [hall_L 0, hall_L 1, hall_L 2, hall_L 3] at hsum_q
            linarith
          · 
            obtain ⟨h2_1, _, h_mem1, h_ch0_1, h_chM_1, _⟩ := hSeam.2.2.2 lo₁ hi₁ hlt₁
            have hex_ustar : ∃ u_star ∈ V_mid, pos_V u_star = wtHomTetVert r_mid k_star := by
              rcases hpair1 with ⟨hlo_eq, _⟩ | ⟨_, hhi_eq⟩
              · have h0 : 0 < (ridgeCh lo₁ hi₁).length := by omega
                refine ⟨(ridgeCh lo₁ hi₁)[0]'h0,
                  ((h_mem1 _).mp (List.getElem_mem h0)).1, ?_⟩
                rw [h_ch0_1 h0, hlo_eq]
              · have hm : (ridgeCh lo₁ hi₁).length - 1 < (ridgeCh lo₁ hi₁).length := by omega
                refine ⟨(ridgeCh lo₁ hi₁)[(ridgeCh lo₁ hi₁).length - 1]'hm,
                  ((h_mem1 _).mp (List.getElem_mem hm)).1, ?_⟩
                rw [h_chM_1 hm, hhi_eq]
            obtain ⟨u_star, hu_star_V, hu_star_pos⟩ := hex_ustar
            let a_star := mfgVr3Vert N_keep k_star
            let b_star := Fin.castAdd 12 u_star
            have hab_ne : a_star ≠ b_star := (hCast_ne_vr3 u_star k_star).symm

            have hCorner_collapse : ∀ (lo hi o_c : Fin 4) (hlt_c : lo < hi)
                (B : Finset (Fin (N_keep + 12))) (w : Fin (N_keep + 12) → ℝ),
                ((lo = k_star ∧ hi = o_c) ∨ (lo = o_c ∧ hi = k_star)) →
                B ∈ mfsLatPairFinsets N_keep ridgeCh lo hi →
                w ∈ zhSimplexCarrier (N_keep + 12) B →
                mheTetFaceCoord o_c (graftMap w) =
                  mheTetFaceCoord (mfgMinOther lo hi) (graftMap w) →
                ∀ v : Fin (N_keep + 12), w v ≠ 0 → v = a_star ∨ v = b_star := by
              intro lo hi o_c hlt_c B w hpair_c hB_c hw_c hcoord_eq v hwv
              obtain ⟨h_lohi_c, hj_lo, hj_hi, _, _, _, _⟩ := hTrap_perm lo hi hlt_c
              let jc := mfgMinOther lo hi
              obtain ⟨h2_c, _, h_mem_c, _, _, _⟩ := hSeam.2.2.2 lo hi hlt_c
              have hvB : v ∈ B := by by_contra hn; exact hwv (hw_c.2.2 v hn)
              have hB_forms : ∀ x ∈ B,
                  x = mfgVr3Vert N_keep lo ∨ x = mfgVr3Vert N_keep hi ∨
                  ∃ u ∈ ridgeCh lo hi, x = Fin.castAdd 12 u := by
                intro x hx
                dsimp only [mfsLatPairFinsets] at hB_c
                rw [dif_pos h2_c] at hB_c
                rcases List.mem_append.mp hB_c with hseg | hcap
                · rcases List.mem_map.mp hseg with ⟨s, _, rfl⟩
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact Or.inl rfl
                  · rcases Finset.mem_insert.mp hx with rfl | hx
                    · exact Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩)
                    · exact Or.inr (Or.inr ⟨_, List.getElem_mem _, Finset.mem_singleton.mp hx⟩)
                · simp only [List.mem_singleton] at hcap; subst hcap
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact Or.inl rfl
                  · rcases Finset.mem_insert.mp hx with rfl | hx
                    · exact Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩)
                    · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx))
              have hB_ge : ∀ x ∈ B,
                  mheTetFaceCoord jc (pos_graft x) ≤ mheTetFaceCoord o_c (pos_graft x) := by
                intro x hx
                have hx_trap : pos_graft x ∈ mfsTrapSet r'_3 r_mid lo hi := by
                  rcases hB_forms x hx with rfl | rfl | ⟨u, hu, rfl⟩
                  · rw [hPos_vr3 lo]
                    refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    · rw [hHomVert_coord, hHomVert_coord, if_neg (hTrap_perm lo hi hlt_c).2.2.2.1,
                        if_neg hj_lo]
                    · rw [hHomVert_coord, if_neg hj_lo]; linarith
                    · rw [hHomVert_coord, if_neg hj_lo]; linarith
                    · rw [hHomVert_coord, hHomVert_coord, if_neg hj_lo, if_pos rfl]; linarith
                    · rw [hHomVert_coord, hHomVert_coord, if_neg hj_lo, if_neg h_lohi_c.symm]
                  · rw [hPos_vr3 hi]
                    refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    · rw [hHomVert_coord, hHomVert_coord,
                        if_neg (hTrap_perm lo hi hlt_c).2.2.2.2.1, if_neg hj_hi]
                    · rw [hHomVert_coord, if_neg hj_hi]; linarith
                    · rw [hHomVert_coord, if_neg hj_hi]; linarith
                    · rw [hHomVert_coord, hHomVert_coord, if_neg hj_hi, if_neg h_lohi_c]
                    · rw [hHomVert_coord, hHomVert_coord, if_neg hj_hi, if_pos rfl]; linarith
                  · rw [hPos_cast u]
                    have hseg := ((h_mem_c u).mp hu).2
                    have hj1 := (hSeg_coord lo hi jc _ hseg).2 hj_lo hj_hi
                    have hj2 := (hSeg_coord lo hi (mfgMaxOther lo hi) _ hseg).2
                      (hTrap_perm lo hi hlt_c).2.2.2.1 (hTrap_perm lo hi hlt_c).2.2.2.2.1
                    exact ⟨by change _ = mheTetFaceCoord jc _; rw [hj1, hj2],
                      by change _ ≤ mheTetFaceCoord jc _; rw [hj1],
                      by change mheTetFaceCoord jc _ ≤ _; rw [hj1]; linarith,
                      by change mheTetFaceCoord jc _ ≤ _; rw [hj1]; exact (hSeg_coord lo hi lo _ hseg).1,
                      by change mheTetFaceCoord jc _ ≤ _; rw [hj1]; exact (hSeg_coord lo hi hi _ hseg).1⟩
                rcases hpair_c with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact hx_trap.2.2.2.2
                · exact hx_trap.2.2.2.1
              let g : Fin (N_keep + 12) → ℝ :=
                fun x => w x * (mheTetFaceCoord o_c (pos_graft x) - mheTetFaceCoord jc (pos_graft x))
              have hg_nn : ∀ x ∈ (Finset.univ : Finset (Fin (N_keep + 12))), 0 ≤ g x := by
                intro x _
                dsimp [g]
                by_cases hwx : w x = 0
                · rw [hwx, zero_mul]
                · have hxB : x ∈ B := by by_contra hn; exact hwx (hw_c.2.2 x hn)
                  exact mul_nonneg (hw_c.1 x) (sub_nonneg.mpr (hB_ge x hxB))
              have hg_sum0 : ∑ x : Fin (N_keep + 12), g x = 0 := by
                dsimp [g]
                have hc1 : mheTetFaceCoord o_c (graftMap w) =
                    ∑ x, w x * mheTetFaceCoord o_c (pos_graft x) := by
                  dsimp [graftMap]; rw [Fintype.linearCombination_apply]
                  exact hFaceCoord_comb o_c w pos_graft hw_c.2.1
                have hc2 : mheTetFaceCoord jc (graftMap w) =
                    ∑ x, w x * mheTetFaceCoord jc (pos_graft x) := by
                  dsimp [graftMap]; rw [Fintype.linearCombination_apply]
                  exact hFaceCoord_comb jc w pos_graft hw_c.2.1
                simp only [mul_sub, Finset.sum_sub_distrib, ← hc1, ← hc2]
                change mheTetFaceCoord o_c (graftMap w) - mheTetFaceCoord jc (graftMap w) = 0
                linarith [hcoord_eq]
              have hg0 := (Finset.sum_eq_zero_iff_of_nonneg hg_nn).mp hg_sum0 v (Finset.mem_univ v)
              dsimp [g] at hg0
              have hv_eq_coord : mheTetFaceCoord o_c (pos_graft v) =
                  mheTetFaceCoord jc (pos_graft v) := by
                rcases mul_eq_zero.mp hg0 with h0 | hsub
                · exact False.elim (hwv h0)
                · linarith
              rcases hB_forms v hvB with rfl | rfl | ⟨u, hu, rfl⟩
              · rcases hpair_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl rfl
                · exfalso
                  rw [hPos_vr3, hHomVert_coord, hHomVert_coord, if_pos rfl, if_neg hj_lo] at hv_eq_coord
                  linarith
              · rcases hpair_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exfalso
                  rw [hPos_vr3, hHomVert_coord, hHomVert_coord, if_pos rfl, if_neg hj_hi] at hv_eq_coord
                  linarith
                · exact Or.inl rfl
              · obtain ⟨huV, a, b, _, _, hab, hp_u⟩ := (h_mem_c u).mp hu
                rw [hPos_cast u, ← hp_u, hFaceCoord_aff2 o_c a b _ _ hab,
                  hFaceCoord_aff2 jc a b _ _ hab,
                  hHomVert_coord r_mid lo jc, hHomVert_coord r_mid hi jc,
                  if_neg hj_lo, if_neg hj_hi] at hv_eq_coord
                have hpos_eq : pos_V u = wtHomTetVert r_mid k_star := by
                  rcases hpair_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rw [hHomVert_coord, hHomVert_coord, if_neg h_lohi_c.symm, if_pos rfl] at hv_eq_coord
                    have hb0 : b = 0 := by nlinarith
                    have ha1 : a = 1 := by linarith
                    rw [← hp_u, ha1, hb0, one_smul, zero_smul, add_zero]
                  · rw [hHomVert_coord, hHomVert_coord, if_pos rfl, if_neg h_lohi_c] at hv_eq_coord
                    have ha0 : a = 0 := by nlinarith
                    have hb1 : b = 1 := by linarith
                    rw [← hp_u, ha0, hb1, zero_smul, one_smul, zero_add]
                have hu_eq : u = u_star :=
                  hSeam.1 huV hu_star_V (hpos_eq.trans hu_star_pos.symm)
                subst hu_eq
                exact Or.inr rfl

            have ho1_L : mheTetFaceCoord o₁ (graftMap w₁) = mheTetFaceCoord j₁ (graftMap w₁) := by
              change mheTetFaceCoord o₁ q = mheTetFaceCoord j₁ q
              rw [hlj1.1]
              rcases ho1_in with rfl | rfl
              · exact hlj2.1
              · exact hlj2.2
            have ho2_L : mheTetFaceCoord o₂ (graftMap w₂) = mheTetFaceCoord j₂ (graftMap w₂) := by
              rw [← hEq]
              change mheTetFaceCoord o₂ q = mheTetFaceCoord j₂ q
              rw [hlj2.1]
              rcases ho2_in with rfl | rfl
              · exact hlj1.1
              · exact hlj1.2

            have hs1 := hCorner_collapse lo₁ hi₁ o₁ hlt₁ B₁ w₁ hpair1 hB₁_lat hw₁ ho1_L
            have hs2 := hCorner_collapse lo₂ hi₂ o₂ hlt₂ B₂ w₂ hpair2 hB₂_lat hw₂ ho2_L

            have hPair_read : ∀ (w : Fin (N_keep + 12) → ℝ),
                (∑ v, w v) = 1 →
                (∀ v, w v ≠ 0 → v = a_star ∨ v = b_star) →
                w a_star + w b_star = 1 ∧
                mheTetFaceCoord j₁ (graftMap w) =
                  w a_star * ((1 - r'_3) / 4) + w b_star * ((1 - r_mid) / 4) := by
              intro w hw_sum hw_supp
              have hsum_ab : w a_star + w b_star = 1 := by
                calc w a_star + w b_star
                    = ∑ v ∈ ({a_star, b_star} : Finset (Fin (N_keep + 12))), w v :=
                        (Finset.sum_pair hab_ne).symm
                  _ = ∑ v ∈ Finset.univ, w v :=
                        Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
                          by_contra hne
                          rcases hw_supp v hne with rfl | rfl <;> simp at hv)
                  _ = 1 := hw_sum
              refine ⟨hsum_ab, ?_⟩
              dsimp [graftMap]
              rw [Fintype.linearCombination_apply, hFaceCoord_comb j₁ w pos_graft hw_sum]
              calc ∑ v, w v * mheTetFaceCoord j₁ (pos_graft v)
                  = ∑ v ∈ ({a_star, b_star} : Finset (Fin (N_keep + 12))),
                      w v * mheTetFaceCoord j₁ (pos_graft v) :=
                        (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
                          have hw0 : w v = 0 := by
                            by_contra hne
                            rcases hw_supp v hne with rfl | rfl <;> simp at hv
                          rw [hw0, zero_mul])).symm
                _ = w a_star * mheTetFaceCoord j₁ (pos_graft a_star) +
                      w b_star * mheTetFaceCoord j₁ (pos_graft b_star) :=
                        Finset.sum_pair hab_ne
                _ = w a_star * ((1 - r'_3) / 4) + w b_star * ((1 - r_mid) / 4) := by
                      dsimp [a_star, b_star]
                      rw [hPos_vr3, hPos_cast, hu_star_pos,
                        hHomVert_coord, hHomVert_coord]
                      have hne_jk : j₁ ≠ k_star := hk_nj1.symm
                      simp only [hne_jk, ↓reduceIte, add_zero]

            obtain ⟨hsum1, hl1⟩ := hPair_read w₁ hw₁.2.1 hs1
            obtain ⟨hsum2, hl2⟩ := hPair_read w₂ hw₂.2.1 hs2
            rw [hEq] at hl1
            have ha_eq : w₁ a_star = w₂ a_star := by nlinarith
            have hb_eq : w₁ b_star = w₂ b_star := by linarith
            ext v
            by_cases hva : v = a_star
            · subst hva; exact ha_eq
            · by_cases hvb : v = b_star
              · subst hvb; exact hb_eq
              · have h1 : w₁ v = 0 := by
                  by_contra hne
                  rcases hs1 v hne with h | h
                  · exact hva h
                  · exact hvb h
                have h2' : w₂ v = 0 := by
                  by_contra hne
                  rcases hs2 v hne with h | h
                  · exact hva h
                  · exact hvb h
                rw [h1, h2']

  
  
  
  have hCone_pt : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12)))
      (z : Fin (N_keep + 12) → ℝ) (μ : ℝ),
      z ∈ zhSimplexCarrier (N_keep + 12) B →
      0 ≤ μ → μ ≤ 1 →
      let w := (1 - μ) • Pi.single (mfgCentVert N_keep i) (1 : ℝ) + μ • z
      w ∈ zhSimplexCarrier (N_keep + 12) (insert (mfgCentVert N_keep i) B) ∧
      graftMap w = (1 - μ) • mfgFrustCent r'_3 r_mid i + μ • graftMap z := by
    intro i B z μ hz hμ0 hμ1 w
    let cv := mfgCentVert N_keep i
    have h1μ : 0 ≤ 1 - μ := by linarith
    refine ⟨⟨fun v => ?_, ?_, fun v hv => ?_⟩, ?_⟩
    · dsimp [w]
      have hnn : 0 ≤ (Pi.single cv (1 : ℝ) : Fin (N_keep + 12) → ℝ) v := by
        by_cases h : v = cv <;> simp [Pi.single_apply, h]
      exact add_nonneg (mul_nonneg h1μ hnn) (mul_nonneg hμ0 (hz.1 v))
    · dsimp [w]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte, hz.2.1]
      ring
    · dsimp [w]
      have hne : v ≠ mfgCentVert N_keep i := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
      have hnotB : v ∉ B := fun h => hv (Finset.mem_insert_of_mem h)
      simp [Pi.single_apply, hne, hz.2.2 v hnotB]
    · dsimp [graftMap, w]
      rw [map_add, map_smul, map_smul, Fintype.linearCombination_apply_single,
        one_smul, hPos_cent i]

  have hPeel_one : ∀ (cv : Fin (N_keep + 12)) (B : Finset (Fin (N_keep + 12)))
      (w : Fin (N_keep + 12) → ℝ),
      w ∈ zhSimplexCarrier (N_keep + 12) (insert cv B) →
      w cv = 1 → w = Pi.single cv (1 : ℝ) := by
    intro cv B w hw h1
    have hsum_er : ∑ v ∈ Finset.univ.erase cv, w v = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ cv)
      linarith [hw.2.1]
    have her0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hw.1 v)).mp hsum_er
    ext v
    by_cases h : v = cv
    · subst h; rw [h1, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact her0 v (Finset.mem_erase.mpr ⟨h, Finset.mem_univ v⟩)

  have hPeel_lt_one : ∀ (i : Fin 4) (B : Finset (Fin (N_keep + 12)))
      (w : Fin (N_keep + 12) → ℝ),
      w ∈ zhSimplexCarrier (N_keep + 12) (insert (mfgCentVert N_keep i) B) →
      w (mfgCentVert N_keep i) < 1 →
      let cv := mfgCentVert N_keep i
      let μ := 1 - w cv
      let z : Fin (N_keep + 12) → ℝ := fun v => if v = cv then 0 else μ⁻¹ * w v
      z ∈ zhSimplexCarrier (N_keep + 12) B ∧
      w = (w cv) • Pi.single cv (1 : ℝ) + μ • z ∧
      graftMap w = (w cv) • mfgFrustCent r'_3 r_mid i + μ • graftMap z := by
    intro i B w hw hlt cv μ z
    have hμ_pos : 0 < μ := sub_pos.mpr hlt
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hw_decomp : w = (w cv) • Pi.single cv (1 : ℝ) + μ • z := by
      ext v
      dsimp [z]
      by_cases h : v = cv
      · subst h; simp [Pi.single_apply]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h,
          mul_zero, zero_add, if_neg h, ← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]
    have hz_sum : ∑ v : Fin (N_keep + 12), z v = 1 := by
      have hs := hw.2.1
      conv_lhs at hs => rw [hw_decomp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one] at hs
      have hmul : μ * (∑ v, z v) = μ * 1 := by dsimp [μ]; linarith
      exact mul_left_cancel₀ hμ_ne hmul
    refine ⟨⟨fun v => ?_, hz_sum, fun v hv => ?_⟩, hw_decomp, ?_⟩
    · dsimp [z]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hμ_pos)) (hw.1 v)
    · dsimp [z]
      by_cases h : v = cv
      · rw [if_pos h]
      · have hv_not_ins : v ∉ insert (mfgCentVert N_keep i) B := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact h h1
          · exact hv h2
        rw [if_neg h, hw.2.2 v hv_not_ins, mul_zero]
    · conv_lhs => rw [hw_decomp]
      dsimp [graftMap]
      rw [map_add, map_smul, map_smul, Fintype.linearCombination_apply_single,
        one_smul, hPos_cent i]

  refine ⟨?_, ?_⟩
  · 
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨i₁, B₁, hB₁, hw₁_c⟩ := (hFrustCarrier_iff w₁).mp hw₁
    obtain ⟨i₂, B₂, hB₂, hw₂_c⟩ := (hFrustCarrier_iff w₂).mp hw₂
    obtain ⟨hsec1, hgauge1, hint1⟩ := hSimplex_cone_readout i₁ B₁ hB₁ w₁ hw₁_c
    obtain ⟨hsec2, hgauge2, hint2⟩ := hSimplex_cone_readout i₂ B₂ hB₂ w₂ hw₂_c
    by_cases hi_eq : i₁ = i₂
    · subst hi_eq
      let cv := mfgCentVert N_keep i₁
      rw [hEq] at hgauge1
      have hlam_eq : w₁ cv = w₂ cv := by linarith
      have hw1_le1 : w₁ cv ≤ 1 :=
        hw₁_c.2.1 ▸ Finset.single_le_sum (fun v _ => hw₁_c.1 v) (Finset.mem_univ cv)
      rcases eq_or_lt_of_le hw1_le1 with h1 | hlt1
      · rw [hPeel_one cv B₁ w₁ hw₁_c h1, hPeel_one cv B₂ w₂ hw₂_c (hlam_eq ▸ h1)]
      · let z₁ : Fin (N_keep + 12) → ℝ := fun v => if v = cv then 0 else (1 - w₁ cv)⁻¹ * w₁ v
        let z₂ : Fin (N_keep + 12) → ℝ := fun v => if v = cv then 0 else (1 - w₂ cv)⁻¹ * w₂ v
        obtain ⟨hz₁, hd₁, hg₁⟩ : z₁ ∈ zhSimplexCarrier (N_keep + 12) B₁ ∧
            w₁ = (w₁ cv) • Pi.single cv (1 : ℝ) + (1 - w₁ cv) • z₁ ∧
            graftMap w₁ = (w₁ cv) • mfgFrustCent r'_3 r_mid i₁ + (1 - w₁ cv) • graftMap z₁ :=
          hPeel_lt_one i₁ B₁ w₁ hw₁_c hlt1
        obtain ⟨hz₂, hd₂, hg₂⟩ : z₂ ∈ zhSimplexCarrier (N_keep + 12) B₂ ∧
            w₂ = (w₂ cv) • Pi.single cv (1 : ℝ) + (1 - w₂ cv) • z₂ ∧
            graftMap w₂ = (w₂ cv) • mfgFrustCent r'_3 r_mid i₁ + (1 - w₂ cv) • graftMap z₂ :=
          hPeel_lt_one i₁ B₂ w₂ hw₂_c (hlam_eq ▸ hlt1)
        rw [hg₁, hg₂, hlam_eq] at hEq
        have hμ_ne : 1 - w₂ cv ≠ 0 := ne_of_gt (sub_pos.mpr (hlam_eq ▸ hlt1))
        have hsmul_eq : (1 - w₂ cv) • graftMap z₁ = (1 - w₂ cv) • graftMap z₂ :=
          add_left_cancel hEq
        have hsub0 : (1 - w₂ cv) • (graftMap z₁ - graftMap z₂) = 0 := by
          rw [smul_sub, hsmul_eq, sub_self]
        have hgz_eq : graftMap z₁ = graftMap z₂ := by
          rcases smul_eq_zero.mp hsub0 with h0 | hsub
          · exact False.elim (hμ_ne h0)
          · exact sub_eq_zero.mp hsub
        have hz_eq : z₁ = z₂ := hBdry_inj i₁ i₁ B₁ B₂ hB₁ hB₂ z₁ hz₁ z₂ hz₂ hgz_eq
        rw [hd₁, hd₂, hlam_eq, hz_eq]
    · 
      have hli_eq : mheTetFaceCoord i₁ (graftMap w₁) = mheTetFaceCoord i₂ (graftMap w₁) :=
        le_antisymm (hsec1.2.2 i₂) (by rw [hEq]; exact hsec2.2.2 i₁)
      have hw1_c0 : w₁ (mfgCentVert N_keep i₁) = 0 := by
        rcases eq_or_lt_of_le (hw₁_c.1 (mfgCentVert N_keep i₁)) with h0 | hpos
        · exact h0.symm
        · linarith [hint1 hpos i₂ (Ne.symm hi_eq)]
      have hw2_c0 : w₂ (mfgCentVert N_keep i₂) = 0 := by
        rcases eq_or_lt_of_le (hw₂_c.1 (mfgCentVert N_keep i₂)) with h0 | hpos
        · exact h0.symm
        · have hlt2 := hint2 hpos i₁ hi_eq
          rw [← hEq] at hlt2
          linarith
      have hw1_B : w₁ ∈ zhSimplexCarrier (N_keep + 12) B₁ := by
        refine ⟨hw₁_c.1, hw₁_c.2.1, fun v hv => ?_⟩
        by_cases h : v = mfgCentVert N_keep i₁
        · subst h; exact hw1_c0
        · exact hw₁_c.2.2 v (by simp [Finset.mem_insert, h, hv])
      have hw2_B : w₂ ∈ zhSimplexCarrier (N_keep + 12) B₂ := by
        refine ⟨hw₂_c.1, hw₂_c.2.1, fun v hv => ?_⟩
        by_cases h : v = mfgCentVert N_keep i₂
        · subst h; exact hw2_c0
        · exact hw₂_c.2.2 v (by simp [Finset.mem_insert, h, hv])
      exact hBdry_inj i₁ i₂ B₁ B₂ hB₁ hB₂ w₁ hw1_B w₂ hw2_B hEq

  · 
    rw [← hCollar_cover]
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨i, B, hB, hw_c⟩ := (hFrustCarrier_iff w).mp hw
      exact Set.mem_iUnion.mpr ⟨i, (hSimplex_cone_readout i B hB w hw_c).1⟩
    · intro u hu
      rcases Set.mem_iUnion.mp hu with ⟨i, hu_sec⟩
      let μ := mfsSectorGauge r'_3 r_mid i u
      have hμ_nn : 0 ≤ μ := hGauge_nonneg i u
      have hμ_le1 : μ ≤ 1 := (hGauge_le_one_iff i u).mpr hu_sec
      rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
      · have hu_cent : u = mfgFrustCent r'_3 r_mid i := (hGauge_eq_zero_iff i u).mp hμ0.symm
        subst hu_cent
        let cv := mfgCentVert N_keep i
        let B₀ := mfsBotFinset N_keep i
        have hB₀ : B₀ ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i := by
          dsimp [mfsSectorBdryFinsets, B₀]; simp
        have hsingle : Pi.single cv (1 : ℝ) ∈ zhSimplexCarrier (N_keep + 12) (insert cv B₀) := by
          refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
          · by_cases h : v = cv <;> simp [Pi.single_apply, h]
          · simp only [Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte]
          · have hne : v ≠ cv := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
            simp [Pi.single_apply, hne]
        refine ⟨Pi.single cv (1 : ℝ), (hFrustCarrier_iff _).mpr ⟨i, B₀, hB₀, hsingle⟩, ?_⟩
        dsimp [graftMap]
        rw [Fintype.linearCombination_apply_single, one_smul, hPos_cent i]
      · have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
        let ci := mfgFrustCent r'_3 r_mid i
        let q : R3 := ci + μ⁻¹ • (u - ci)
        have hq_gauge : mfsSectorGauge r'_3 r_mid i q = 1 := by
          dsimp [q, ci]
          rw [hGauge_ray i u μ⁻¹ (inv_nonneg.mpr (le_of_lt hμ_pos))]
          exact inv_mul_cancel₀ hμ_ne
        obtain ⟨hq_sec, hq_cases⟩ := hGauge_eq_one_elim i q hq_gauge
        have hex_bdry : ∃ B ∈ mfsSectorBdryFinsets N_keep trisD ridgeCh i,
            ∃ z ∈ zhSimplexCarrier (N_keep + 12) B, graftMap z = q := by
          rcases hq_cases with hbot | htop | ⟨m, hmi, hlat⟩
          · obtain ⟨z, hz, hgz⟩ := hBot_surj i q hq_sec hbot
            refine ⟨mfsBotFinset N_keep i, ?_, z, hz, hgz⟩
            dsimp [mfsSectorBdryFinsets]; simp
          · obtain ⟨τ, hτ, z, hz, hgz⟩ := hTop_surj i q hq_sec htop
            refine ⟨mfsTopFinset τ, ?_, z, hz, hgz⟩
            dsimp [mfsSectorBdryFinsets]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hτ))
          · obtain ⟨hp_lt, hp_in, hp_ord⟩ := hCompRidge_spec i m hmi
            let p := mfgCompRidge i m
            have hq_trap : q ∈ mfsTrapSet r'_3 r_mid p.1 p.2 := by
              rcases hp_ord with ⟨hmin_i, hmax_m⟩ | ⟨hmin_m, hmax_i⟩
              · refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · change mheTetFaceCoord (mfgMaxOther p.1 p.2) q =
                    mheTetFaceCoord (mfgMinOther p.1 p.2) q
                  rw [hmax_m, hmin_i, hlat]
                · change _ ≤ mheTetFaceCoord (mfgMinOther p.1 p.2) q; rw [hmin_i]; exact hq_sec.1
                · change mheTetFaceCoord (mfgMinOther p.1 p.2) q ≤ _; rw [hmin_i]; exact hq_sec.2.1
                · change mheTetFaceCoord (mfgMinOther p.1 p.2) q ≤ _; rw [hmin_i]; exact hq_sec.2.2 p.1
                · change mheTetFaceCoord (mfgMinOther p.1 p.2) q ≤ _; rw [hmin_i]; exact hq_sec.2.2 p.2
              · refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · change mheTetFaceCoord (mfgMaxOther p.1 p.2) q =
                    mheTetFaceCoord (mfgMinOther p.1 p.2) q
                  rw [hmax_i, hmin_m, hlat]
                · change _ ≤ mheTetFaceCoord (mfgMinOther p.1 p.2) q
                  rw [hmin_m, hlat]; exact hq_sec.1
                · change mheTetFaceCoord (mfgMinOther p.1 p.2) q ≤ _
                  rw [hmin_m, hlat]; exact hq_sec.2.1
                · change mheTetFaceCoord (mfgMinOther p.1 p.2) q ≤ _
                  rw [hmin_m, hlat]; exact hq_sec.2.2 p.1
                · change mheTetFaceCoord (mfgMinOther p.1 p.2) q ≤ _
                  rw [hmin_m, hlat]; exact hq_sec.2.2 p.2
            have hq_img : q ∈ graftMap '' {w | ∃ B ∈ mfsLatPairFinsets N_keep ridgeCh p.1 p.2,
                w ∈ zhSimplexCarrier (N_keep + 12) B} := by
              rw [(hTrap_bij p.1 p.2 hp_lt).2]
              exact hq_trap
            rcases hq_img with ⟨z, ⟨B, hB_lat, hz⟩, hgz⟩
            refine ⟨B, ?_, z, hz, hgz⟩
            dsimp [mfsSectorBdryFinsets]
            let f_lat : Fin 4 × Fin 4 → List (Finset (Fin (N_keep + 12))) :=
              fun q => mfsLatPairFinsets N_keep ridgeCh q.1 q.2
            have hB_fl : B ∈ (mfgRidgePairs i).flatMap f_lat :=
              List.mem_flatMap.mpr ⟨p, hp_in, hB_lat⟩
            exact List.mem_cons_of_mem _ (List.mem_append_right _ hB_fl)
        obtain ⟨B, hB, z, hz, hgz⟩ := hex_bdry
        obtain ⟨hw_mem, hgw⟩ := hCone_pt i B z μ hz hμ_nn hμ_le1
        refine ⟨(1 - μ) • Pi.single (mfgCentVert N_keep i) (1 : ℝ) + μ • z,
          (hFrustCarrier_iff _).mpr ⟨i, B, hB, hw_mem⟩, ?_⟩
        rw [hgw, hgz]
        dsimp [q, ci]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]
        have h1_sum : (1 - μ) + μ = 1 := by ring
        calc (1 - μ) • ci + (μ • ci + (u - ci))
            = ((1 - μ) + μ) • ci + (u - ci) := by rw [add_smul]; abel
          _ = u := by rw [h1_sum, one_smul]; abel

