import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part090
import Submission.ConwayDiagram.ZeroHandle.Part124
import Submission.ConwayDiagram.ZeroHandle.Part125

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2e_sd1_slice_transfer_and_measure_eq : ∀ (W₁₁ M₁_ext K K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (v_r2_K v_r3_K : Fin 4 → Fin K.n)
      (X₀ : Finset (Fin K.n))
      (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ))
      (π_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (σ_sd : (Fin K.n → ℝ) → (Fin K₁.n → ℝ))
      (τ_of : Fin K₁.n → Finset (Fin K.n))
      (q_orig : Fin K.n → Fin K₁.n),
      let U_act : Finset (Fin K.n) :=
        Finset.univ.filter (fun z : Fin K.n => ∃ t ∈ K.tets, z ∈ zhTetFinset t ∧ (zhTetFinset t ∩ X₀).Nonempty)
      let V_fix : Finset (Fin K.n) := Finset.univ \ U_act
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
      IsFC1CombMan3 K₁ →
      Continuous σ_sd →
      Set.MapsTo π_sd K₁.carrier K.carrier →
      Set.MapsTo σ_sd K.carrier K₁.carrier →
      (∀ w ∈ K₁.carrier, σ_sd (π_sd w) = w) →
      (∀ z : Fin K.n → ℝ, π_sd (σ_sd z) = z) →
      (∀ w ∈ K₁.carrier, π_sd w ∈ K.bdryCarrier ↔ w ∈ K₁.bdryCarrier) →
      Function.Injective τ_of →
      (∀ v : Fin K₁.n,
        (τ_of v).Nonempty ∧
        (∃ t₀_k ∈ K.tets, τ_of v ⊆ zhTetFinset t₀_k) ∧
        π_sd (Pi.single v 1) = simpBarycenter K.n (τ_of v)) →
      (∀ z : Fin K.n, τ_of (q_orig z) = {z}) →
      (∀ s : Finset (Fin K.n),
        s ∈ Set.range τ_of ↔
          ((∃ z : Fin K.n, s = {z}) ∨
           (2 ≤ s.card ∧ ¬ (s ⊆ V_fix) ∧ ∃ t₀_k ∈ K.tets, s ⊆ zhTetFinset t₀_k))) →
      (∀ t ∈ K₁.tets, ∃ t₀_k ∈ K.tets, ∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
      (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
        (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2) ∈ K₁.tets) →
      (∀ t ∈ K₁.tets, ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ⊆ V_fix →
        (∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
        t = (q_orig t₀_k.1, q_orig t₀_k.2.1, q_orig t₀_k.2.2.1, q_orig t₀_k.2.2.2)) →
      (∀ t ∈ K₁.tets, ∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ∩ V_fix = ∅ →
        (∀ v ∈ zhTetFinset t, τ_of v ⊆ zhTetFinset t₀_k) →
        ∃ p₀ p₁ p₂ p₃ : Fin K.n,
          [p₀, p₁, p₂, p₃].Nodup ∧
          ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k ∧
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) →
      (∀ t₀_k ∈ K.tets, zhTetFinset t₀_k ∩ V_fix = ∅ →
        ∀ p₀ p₁ p₂ p₃ : Fin K.n,
          [p₀, p₁, p₂, p₃].Nodup →
          ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k →
          ∃ t ∈ K₁.tets,
            (zhTetFinset t).image τ_of =
              {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) →
      (∀ f_b : Finset (Fin K₁.n),
        K₁.isBdryFace f_b ↔
          (f_b.card = 3 ∧
           (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
           ∃ g_b : Finset (Fin K.n), K.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of v ⊆ g_b)) →
      ∃ (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
        (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
        (X₀_1 : Finset (Fin K₁.n))
        (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
        (h_1 : Fin K₁.n → ℝ),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 ∧
        (∀ v ∈ X₀_1, h_1 v = c₁) ∧
        (∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀_1).Nonempty →
          (∀ v ∈ zhTetFinset t, |h_1 v - c₁| < 1 / 8 ∧ (h_1 v = c₁ ↔ v ∈ X₀_1)) ∧
          (∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
            ψ_1 w = QuotientAddGroup.mk (∑ i : Fin K₁.n, w i * h_1 i)) ∧
          ((∀ v ∈ zhTetFinset t \ X₀_1, h_1 v < c₁) ∨
           (∀ v ∈ zhTetFinset t \ X₀_1, c₁ < h_1 v))) ∧
        (∀ f ∈ fc1SurfTris K₁ X₀_1,
          ¬ K₁.isBdryFace f ∧
          (∃ t_neg ∈ K₁.tets, f ⊆ zhTetFinset t_neg ∧ ∀ v ∈ zhTetFinset t_neg \ f, h_1 v < c₁) ∧
          (∃ t_pos ∈ K₁.tets, f ⊆ zhTetFinset t_pos ∧ ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_1 v)) ∧
        (∃ (N₀ : ℕ) (K₀ : ZHCombMan3) (V_fix₀ : Finset (Fin K₀.n))
            (τ_of₀ : Fin K₁.n → Finset (Fin K₀.n)) (X₀_0 : Finset (Fin K₀.n)),
          K₀.n = N₀ ∧ IsFC1CombMan3 K₀ ∧
          Function.Injective τ_of₀ ∧
          (∀ v : Fin K₁.n, (τ_of₀ v).Nonempty ∧ (v ∈ X₀_1 ↔ τ_of₀ v ⊆ X₀_0)) ∧
          (∀ t ∈ K₁.tets, ∃ t₀_k ∈ K₀.tets, ∀ v ∈ zhTetFinset t, τ_of₀ v ⊆ zhTetFinset t₀_k) ∧
          (∀ t ∈ K₁.tets, (∃ v ∈ zhTetFinset t, (τ_of₀ v ∩ X₀_0).Nonempty) →
            ∃ t₀_k ∈ K₀.tets, zhTetFinset t₀_k ∩ V_fix₀ = ∅ ∧
              ∃ p₀ p₁ p₂ p₃ : Fin K₀.n,
                [p₀, p₁, p₂, p₃].Nodup ∧
                ({p₀, p₁, p₂, p₃} : Finset (Fin K₀.n)) = zhTetFinset t₀_k ∧
                (zhTetFinset t).image τ_of₀ =
                  {({p₀} : Finset (Fin K₀.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
          (∀ t₀_k ∈ K₀.tets, (zhTetFinset t₀_k ∩ X₀_0).Nonempty →
            zhTetFinset t₀_k ∩ V_fix₀ = ∅ ∧
            ∀ p₀ p₁ p₂ p₃ : Fin K₀.n,
              [p₀, p₁, p₂, p₃].Nodup →
              ({p₀, p₁, p₂, p₃} : Finset (Fin K₀.n)) = zhTetFinset t₀_k →
              ∃ t ∈ K₁.tets,
                (zhTetFinset t).image τ_of₀ =
                  {({p₀} : Finset (Fin K₀.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
          (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ↔
            (f_b.card = 3 ∧ (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
             ∃ g_b : Finset (Fin K₀.n), K₀.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of₀ v ⊆ g_b)) ∧
          (∀ s ⊆ X₀_0, s.Nonempty → s.card ≤ 3 →
            (∃ t₀_k ∈ K₀.tets, s ⊆ zhTetFinset t₀_k) →
            (s.card = 2 → s ∈ surf2Edges K₀.n (fc1SurfTris K₀ X₀_0)) ∧
            (s.card = 3 → s ∈ fc1SurfTris K₀ X₀_0))) ∧
        (∀ C ∈ fc1SurfComps K₁ X₀_1, ∀ t ∈ K₁.tets,
          (zhTetFinset t ∩ C).Nonempty → zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ C) ∧
        cut2CompMeasure K₁ X₀_1 = cut2CompMeasure K X₀ :=
by
  intro W₁₁ M₁_ext K K₁ t₀ ι₁_ext ι_K X₁ T'_minus T'_plus T_K_m T_K_p S_mid_K
    g'₁_slab φ₁ r₂ r₃ c₁ v_r2_K v_r3_K X₀ ψ_K y₂_K π_sd σ_sd τ_of q_orig
    U_act V_fix
    hSlice_K hFC1_1 hCont_σ hMaps_π hMaps_σ hLeftInv_σ hRightInv_σ hBdry_π
    hInj_τ hVert_τ hSing_q hRange_τ hParent_1 hFixed_mem hFixed_uniq
    hFlag_fwd hFlag_bwd hBdryFace_1

  rcases hSlice_K with
    ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
     hFC1_K, hPre_K, hInj_ιK, hImg_ιK,
     hCl_Tm, hCl_Tp, hCl_Smid,
     hDisj_Tm_Tp, hDisj_Tm_Smid, hDisj_Tp_Smid,
     hBdry_K, hImg_Tm, hImg_Tp, hShell_K, hTetPush_K,
     ⟨α_safe, hr3_α, hα_hi, hDisj_X1_α, hDisj_act_α⟩,
     hCont_ψK, hCont_y2K, hy2_φ1,
     ⟨G_K, hCont_GK, hGK0, hGK1, hGK_bdry⟩,
     hg_Tm, hg_Tp, hψ_r3, hAff_K, hNull_K,
     hSurfVerts_0, hLevel_0, hNoFullTet_0, hChord_0,
     hBdryVert_0, hBdryEdge_0, hSurfBdry_0,
     ⟨h_K, hhK_X0, hhK_act, hhK_tris⟩,
     ⟨hEdgeMult_0, hLink_0⟩⟩

  let ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K.comp π_sd
  let T_K1_m : Set (Fin K₁.n → ℝ) := K₁.carrier ∩ (π_sd ⁻¹' T_K_m)
  let T_K1_p : Set (Fin K₁.n → ℝ) := K₁.carrier ∩ (π_sd ⁻¹' T_K_p)
  let S_mid_1 : Set (Fin K₁.n → ℝ) := K₁.carrier ∩ (π_sd ⁻¹' S_mid_K)
  let v_r2_1 : Fin 4 → Fin K₁.n := fun j => q_orig (v_r2_K j)
  let v_r3_1 : Fin 4 → Fin K₁.n := fun j => q_orig (v_r3_K j)
  let X₀_1 : Finset (Fin K₁.n) := Finset.univ.filter (fun v : Fin K₁.n => τ_of v ⊆ X₀)
  let ψ_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ) := ψ_K ∘ π_sd
  let y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ) := y₂_K ∘ π_sd
  let h_1 : Fin K₁.n → ℝ := fun v => ((τ_of v).card : ℝ)⁻¹ * ∑ u ∈ τ_of v, h_K u

  have hr2_pos : 0 < r₂ := by linarith

  have hAct_disj : ∀ t₀_k ∈ K.tets, (zhTetFinset t₀_k ∩ X₀).Nonempty →
      zhTetFinset t₀_k ∩ V_fix = ∅ := by
    intro t₀_k ht₀ hne
    ext z
    simp only [Finset.mem_inter, V_fix, U_act, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_filter, true_and]
    constructor
    · rintro ⟨hz_tet, hnot⟩
      exact absurd ⟨t₀_k, ht₀, hz_tet, hne⟩ hnot
    · intro hz
      simp at hz

  have hFlag_fwd_X0_full : ∀ t ∈ K₁.tets, (∃ v ∈ zhTetFinset t, (τ_of v ∩ X₀).Nonempty) →
      ∃ t₀_k ∈ K.tets, zhTetFinset t₀_k ∩ V_fix = ∅ ∧
        ∃ p₀ p₁ p₂ p₃ : Fin K.n,
          [p₀, p₁, p₂, p₃].Nodup ∧
          ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k ∧
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}} := by
    intro t ht ⟨v₀, hv₀_t, u₀, hu₀_inter⟩
    obtain ⟨t₀_k, ht₀_k, hSub_t⟩ := hParent_1 t ht
    rcases Finset.mem_inter.mp hu₀_inter with ⟨hu₀_τ, hu₀_X0⟩
    have hu₀_tet : u₀ ∈ zhTetFinset t₀_k := hSub_t v₀ hv₀_t hu₀_τ
    have hne_t0 : (zhTetFinset t₀_k ∩ X₀).Nonempty :=
      ⟨u₀, Finset.mem_inter.mpr ⟨hu₀_tet, hu₀_X0⟩⟩
    have hDisj_t0 : zhTetFinset t₀_k ∩ V_fix = ∅ := hAct_disj t₀_k ht₀_k hne_t0
    obtain ⟨p₀, p₁, p₂, p₃, hNodup, hEq_tet, hImg⟩ :=
      hFlag_fwd t ht t₀_k ht₀_k hDisj_t0 hSub_t
    exact ⟨t₀_k, ht₀_k, hDisj_t0, p₀, p₁, p₂, p₃, hNodup, hEq_tet, hImg⟩

  have hFlag_fwd_X0 : ∀ t ∈ K₁.tets, (∃ v ∈ zhTetFinset t, (τ_of v ∩ X₀).Nonempty) →
      ∃ t₀_k ∈ K.tets,
        ∃ p₀ p₁ p₂ p₃ : Fin K.n,
          [p₀, p₁, p₂, p₃].Nodup ∧
          ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k ∧
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}} := by
    intro t ht hex
    rcases hFlag_fwd_X0_full t ht hex with ⟨t₀_k, ht₀_k, _, p₀, p₁, p₂, p₃, hN, hE, hI⟩
    exact ⟨t₀_k, ht₀_k, p₀, p₁, p₂, p₃, hN, hE, hI⟩

  have hFlag_bwd_X0 : ∀ t₀_k ∈ K.tets, (zhTetFinset t₀_k ∩ X₀).Nonempty →
      ∀ p₀ p₁ p₂ p₃ : Fin K.n,
        [p₀, p₁, p₂, p₃].Nodup →
        ({p₀, p₁, p₂, p₃} : Finset (Fin K.n)) = zhTetFinset t₀_k →
        ∃ t ∈ K₁.tets,
          (zhTetFinset t).image τ_of =
            {({p₀} : Finset (Fin K.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}} := by
    intro t₀_k ht₀ hne
    exact hFlag_bwd t₀_k ht₀ (hAct_disj t₀_k ht₀ hne)

  obtain ⟨hSimp_π, hShell_1, hAff_1, hG2, hG3⟩ :=
    cut2e_sd1_shell_lifts_and_h1_active W₁₁ K K₁ t₀ ι_K S_mid_K r₂ r₃ α_safe c₁
      v_r2_K v_r3_K X₀ ψ_K y₂_K h_K π_sd τ_of q_orig
      hr2_pos hr2_r3 hr3_α hFC1_K.2.2.1 hShell_K hDisj_act_α hAff_K
      hhK_X0 hhK_act hInj_τ hVert_τ hSing_q hRange_τ hParent_1 hFixed_mem hFixed_uniq

  obtain ⟨hVertSpec, hFlagTriSpec, hSurfVerts_1, hNoFullTet_1, hChord_1,
      hIso_1, hSurfCarrImg, hG4⟩ :=
    cut2e_sd1_flag_tris_carrier_and_flanking K K₁ X₀ c₁ h_K π_sd τ_of q_orig
      hFC1_K hFC1_1.2.2.1 hSurfVerts_0 hNoFullTet_0 hChord_0 hhK_X0 hhK_tris
      hInj_τ hVert_τ hSing_q hFlag_fwd_X0 hFlag_bwd_X0 hBdryFace_1

  obtain ⟨hBdryEdgePush, hBdryVert_1, hBdryEdge_1, ⟨hEdgeMult_1, hLink_1⟩⟩ :=
    cut2e_sd1_bdry_edges_and_vertex_links K K₁ X₀ τ_of q_orig
      hFC1_K hBdryVert_0 hBdryEdge_0
      (fun f₀ hf₀ => (hhK_tris f₀ hf₀).1)
      hEdgeMult_0 hLink_0 hInj_τ hSing_q
      hVertSpec hFlagTriSpec hChord_1 hFlag_bwd_X0 hBdryFace_1

  have hMeas_eq : cut2CompMeasure K₁ X₀_1 = cut2CompMeasure K X₀ :=
    cut2e_sd1_comps_bij_and_measure_eq K K₁ X₀ τ_of q_orig
      hSurfVerts_0 hInj_τ hSing_q hVertSpec hFlagTriSpec

  have hCont_π : Continuous π_sd := LinearMap.continuous_of_finiteDimensional π_sd

  have hComp_K1 : IsCompact K₁.carrier := by
    have hBox : IsCompact (Set.univ.pi fun _ : Fin K₁.n => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hComp_simp : ∀ s : Finset (Fin K₁.n), IsCompact (zhSimplexCarrier K₁.n s) := by
      intro s
      have hClosed_s : IsClosed (zhSimplexCarrier K₁.n s) := by
        have hEq_s : zhSimplexCarrier K₁.n s =
            (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K₁.n → ℝ | ∑ i : Fin K₁.n, w i = 1} ∩
            (⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin K₁.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hEq_i]; exact isClosed_univ
        · have hEq_i : {w : Fin K₁.n → ℝ | i ∉ s → w i = 0} =
              {w : Fin K₁.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin K₁.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : K₁.carrier =
        ⋃ t ∈ K₁.tets.toFinset, zhSimplexCarrier K₁.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact K₁.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hCl_K1 : IsClosed K₁.carrier := hComp_K1.isClosed
  have hCl_T1m : IsClosed T_K1_m := hCl_K1.inter (hCl_Tm.preimage hCont_π)
  have hCl_T1p : IsClosed T_K1_p := hCl_K1.inter (hCl_Tp.preimage hCont_π)
  have hCl_Smid1 : IsClosed S_mid_1 := hCl_K1.inter (hCl_Smid.preimage hCont_π)

  have hBdrySub : ∀ M : ZHCombMan3, M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, hf_bdry, hw_f⟩
    cases hL : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
        have h1 := hf_bdry.2
        rw [hL] at h1
        simp at h1
    | cons t rest =>
        have ht_mem : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hL]; simp
        rcases List.mem_filter.mp ht_mem with ⟨ht_tets, hf_sub_dec⟩
        have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
        exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hSurfCarrSub_1 : surf2Carrier K₁.n (fc1SurfTris K₁ X₀_1) ⊆ K₁.carrier := by
    rintro w ⟨f, hf_mem, hw_f⟩
    have hf_ex : ∃ t ∈ K₁.tets, f ⊆ zhTetFinset t :=
      of_decide_eq_true (List.mem_filter.mp hf_mem).2
    rcases hf_ex with ⟨t, ht, hf_sub⟩
    exact ⟨t, ht, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hSurfBdrySub_1 : surf2BdryCarrier K₁.n (fc1SurfTris K₁ X₀_1) ⊆ K₁.carrier := by
    rintro w ⟨e, he_bdry, hw_e⟩
    have he_edge : e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      (Finset.mem_filter.mp he_bdry).1
    rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_mem, he_sub⟩
    refine hSurfCarrSub_1 ⟨f, hf_mem, hw_e.1, hw_e.2.1, fun i hi => ?_⟩
    exact hw_e.2.2 i (fun hie => hi (he_sub hie))

  have hCarrEq_σ : K₁.carrier = σ_sd '' K.carrier := by
    ext w
    constructor
    · intro hw
      exact ⟨π_sd w, hMaps_π hw, hLeftInv_σ w hw⟩
    · rintro ⟨z, hz, rfl⟩
      exact hMaps_σ hz

  have hPre_1 : IsPreconnected K₁.carrier := by
    rw [hCarrEq_σ]
    exact hPre_K.image σ_sd hCont_σ.continuousOn

  have hInj_ιK1 : Set.InjOn ι_K₁ K₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hπ_eq : π_sd w₁ = π_sd w₂ := hInj_ιK (hMaps_π hw₁) (hMaps_π hw₂) hEq
    calc w₁ = σ_sd (π_sd w₁) := (hLeftInv_σ w₁ hw₁).symm
      _ = σ_sd (π_sd w₂) := by rw [hπ_eq]
      _ = w₂ := hLeftInv_σ w₂ hw₂

  have hImg_π_carr : π_sd '' K₁.carrier = K.carrier := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hMaps_π hw
    · intro hz
      exact ⟨σ_sd z, hMaps_σ hz, hRightInv_σ z⟩

  have hImg_ιK1 : ι_K₁ '' K₁.carrier = ι₁_ext '' M₁_ext.carrier := by
    change (ι_K ∘ π_sd) '' K₁.carrier = ι₁_ext '' M₁_ext.carrier
    rw [Set.image_comp, hImg_π_carr, hImg_ιK]

  have hDisj_T1m_T1p : Disjoint T_K1_m T_K1_p :=
    Set.disjoint_left.mpr fun _ h1 h2 => Set.disjoint_left.mp hDisj_Tm_Tp h1.2 h2.2
  have hDisj_T1m_Smid1 : Disjoint T_K1_m S_mid_1 :=
    Set.disjoint_left.mpr fun _ h1 h2 => Set.disjoint_left.mp hDisj_Tm_Smid h1.2 h2.2
  have hDisj_T1p_Smid1 : Disjoint T_K1_p S_mid_1 :=
    Set.disjoint_left.mpr fun _ h1 h2 => Set.disjoint_left.mp hDisj_Tp_Smid h1.2 h2.2

  have hBdry_1 : K₁.bdryCarrier = T_K1_m ∪ T_K1_p ∪ S_mid_1 := by
    ext w
    constructor
    · intro hw_b
      have hw_c : w ∈ K₁.carrier := hBdrySub K₁ hw_b
      have hπ_b : π_sd w ∈ K.bdryCarrier := (hBdry_π w hw_c).mpr hw_b
      rw [hBdry_K] at hπ_b
      rcases hπ_b with (hm | hp) | hs
      · exact Or.inl (Or.inl ⟨hw_c, hm⟩)
      · exact Or.inl (Or.inr ⟨hw_c, hp⟩)
      · exact Or.inr ⟨hw_c, hs⟩
    · intro hw_u
      have hw_c : w ∈ K₁.carrier := by
        rcases hw_u with (hm | hp) | hs
        · exact hm.1
        · exact hp.1
        · exact hs.1
      refine (hBdry_π w hw_c).mp ?_
      rw [hBdry_K]
      rcases hw_u with (hm | hp) | hs
      · exact Or.inl (Or.inl hm.2)
      · exact Or.inl (Or.inr hp.2)
      · exact Or.inr hs.2

  have hImg_π_Tm : π_sd '' T_K1_m = T_K_m := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw.2
    · intro hz
      have hz_b : z ∈ K.bdryCarrier := by
        rw [hBdry_K]
        exact Or.inl (Or.inl hz)
      have hz_c : z ∈ K.carrier := hBdrySub K hz_b
      exact ⟨σ_sd z, ⟨hMaps_σ hz_c, by change π_sd (σ_sd z) ∈ T_K_m; rw [hRightInv_σ z]; exact hz⟩,
        hRightInv_σ z⟩

  have hImg_T1m : ι_K₁ '' T_K1_m = ι₁_ext '' T'_minus := by
    change (ι_K ∘ π_sd) '' T_K1_m = ι₁_ext '' T'_minus
    rw [Set.image_comp, hImg_π_Tm, hImg_Tm]

  have hImg_π_Tp : π_sd '' T_K1_p = T_K_p := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw.2
    · intro hz
      have hz_b : z ∈ K.bdryCarrier := by
        rw [hBdry_K]
        exact Or.inl (Or.inr hz)
      have hz_c : z ∈ K.carrier := hBdrySub K hz_b
      exact ⟨σ_sd z, ⟨hMaps_σ hz_c, by change π_sd (σ_sd z) ∈ T_K_p; rw [hRightInv_σ z]; exact hz⟩,
        hRightInv_σ z⟩

  have hImg_T1p : ι_K₁ '' T_K1_p = ι₁_ext '' T'_plus := by
    change (ι_K ∘ π_sd) '' T_K1_p = ι₁_ext '' T'_plus
    rw [Set.image_comp, hImg_π_Tp, hImg_Tp]

  have hTetPush_1 : ∀ t ∈ K₁.tets, ∃ t₁ ∈ M₁_ext.tets,
      ι_K₁ '' zhSimplexCarrier K₁.n (zhTetFinset t) ⊆
        ι₁_ext '' zhSimplexCarrier M₁_ext.n (zhTetFinset t₁) := by
    intro t ht
    obtain ⟨t₀_k, ht₀_k, hSub_t⟩ := hParent_1 t ht
    obtain ⟨t₁, ht₁, hSub_0⟩ := hTetPush_K t₀_k ht₀_k
    refine ⟨t₁, ht₁, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    exact hSub_0 ⟨π_sd w, hSimp_π (zhTetFinset t) (zhTetFinset t₀_k) hSub_t ⟨w, hw, rfl⟩, rfl⟩

  have hSafe_1 : ∃ α_safe' : ℝ,
      r₃ < α_safe' ∧ α_safe' < 1 / 2 ∧
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe') ∧
      ∀ t ∈ K₁.tets, (zhTetFinset t ∩ X₀_1).Nonempty →
        Disjoint (ι_K₁ '' zhSimplexCarrier K₁.n (zhTetFinset t))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe') := by
    refine ⟨α_safe, hr3_α, hα_hi, hDisj_X1_α, ?_⟩
    intro t ht ⟨v₀, hv₀_inter⟩
    obtain ⟨t₀_k, ht₀_k, hSub_t⟩ := hParent_1 t ht
    rcases Finset.mem_inter.mp hv₀_inter with ⟨hv₀_t, hv₀_X1⟩
    have hv₀_sub : τ_of v₀ ⊆ X₀ := (Finset.mem_filter.mp hv₀_X1).2
    obtain ⟨u₀, hu₀_τ⟩ := (hVert_τ v₀).1
    have hne_0 : (zhTetFinset t₀_k ∩ X₀).Nonempty :=
      ⟨u₀, Finset.mem_inter.mpr ⟨hSub_t v₀ hv₀_t hu₀_τ, hv₀_sub hu₀_τ⟩⟩
    have hDisj_0 := hDisj_act_α t₀_k ht₀_k hne_0
    refine Set.disjoint_left.mpr fun y hy_1 hy_hom => ?_
    rcases hy_1 with ⟨w, hw, rfl⟩
    exact Set.disjoint_left.mp hDisj_0
      ⟨π_sd w, hSimp_π (zhTetFinset t) (zhTetFinset t₀_k) hSub_t ⟨w, hw, rfl⟩, rfl⟩ hy_hom

  have hCont_ψ1 : ContinuousOn ψ_1 K₁.carrier :=
    hCont_ψK.comp hCont_π.continuousOn hMaps_π
  have hCont_y21 : ContinuousOn y₂_1 K₁.carrier :=
    hCont_y2K.comp hCont_π.continuousOn hMaps_π

  have hy2_φ1_1 : ∀ w ∈ K₁.carrier, ∀ w₁ ∈ M₁_ext.carrier,
      ι_K₁ w = ι₁_ext w₁ → y₂_1 w = (φ₁ w₁).2.2 :=
    fun w hw w₁ hw₁ hEq => hy2_φ1 (π_sd w) (hMaps_π hw) w₁ hw₁ hEq

  have hG_K1 : ∃ G_K₁ : ℝ × (Fin K₁.n → ℝ) → AddCircle (1 : ℝ),
      ContinuousOn G_K₁ (Set.Icc (0 : ℝ) 1 ×ˢ K₁.carrier) ∧
      (∀ w ∈ K₁.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K₁ w = ι₁_ext w₁ → G_K₁ (0, w) = (φ₁ w₁).2.1) ∧
      (∀ w ∈ K₁.carrier, G_K₁ (1, w) = ψ_1 w) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ T_K1_m ∪ T_K1_p, G_K₁ (s, w) = ψ_1 w) := by
    refine ⟨fun p => G_K (p.1, π_sd p.2), ?_, ?_, ?_, ?_⟩
    · refine hCont_GK.comp
        (continuous_fst.prodMk (hCont_π.comp continuous_snd)).continuousOn ?_
      rintro ⟨s, w⟩ ⟨hs, hw⟩
      exact ⟨hs, hMaps_π hw⟩
    · intro w hw w₁ hw₁ hEq
      exact hGK0 (π_sd w) (hMaps_π hw) w₁ hw₁ hEq
    · intro w hw
      exact hGK1 (π_sd w) (hMaps_π hw)
    · intro s hs w hw
      have hπ_mem : π_sd w ∈ T_K_m ∪ T_K_p := by
        rcases hw with hm | hp
        · exact Or.inl hm.2
        · exact Or.inr hp.2
      exact hGK_bdry s hs (π_sd w) hπ_mem

  have hg_T1m : ∀ w ∈ T_K1_m,
      (QuotientAddGroup.mk (-(1 / 8 : ℝ)), (ψ_1 w, y₂_1 w)) = g'₁_slab (ι_K₁ w) :=
    fun w hw => hg_Tm (π_sd w) hw.2

  have hg_T1p : ∀ w ∈ T_K1_p,
      (QuotientAddGroup.mk (1 / 8 : ℝ), (ψ_1 w, y₂_1 w)) = g'₁_slab (ι_K₁ w) :=
    fun w hw => hg_Tp (π_sd w) hw.2

  have hψ_r3_1 : ∀ w ∈ K₁.carrier,
      ι_K₁ w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → ψ_1 w = 0 :=
    fun w hw h_in => hψ_r3 (π_sd w) (hMaps_π hw) h_in

  have hNull_1 : ∀ γ : ℝ → (Fin K₁.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) K₁.carrier →
      IsZHNullhomotopicLoopIn Set.univ (fun t => (ψ_1 (γ t), y₂_1 (γ t))) →
      IsZHNullhomotopicLoopIn K₁.carrier γ := by
    intro γ hCont_γ hClosed_γ hMaps_γ hNull_univ
    have hCont_γ0 : ContinuousOn (π_sd ∘ γ) (Set.Icc (0 : ℝ) 1) :=
      hCont_π.comp_continuousOn hCont_γ
    have hClosed_γ0 : (π_sd ∘ γ) 0 = (π_sd ∘ γ) 1 := congrArg π_sd hClosed_γ
    have hMaps_γ0 : Set.MapsTo (π_sd ∘ γ) (Set.Icc (0 : ℝ) 1) K.carrier :=
      hMaps_π.comp hMaps_γ
    obtain ⟨H₀, p₀, hp₀, hCont_H0, hMaps_H0, hPer_H0, hEnds_H0⟩ :=
      hNull_K (π_sd ∘ γ) hCont_γ0 hClosed_γ0 hMaps_γ0 hNull_univ
    refine ⟨σ_sd ∘ H₀, σ_sd p₀, hMaps_σ hp₀, hCont_σ.comp_continuousOn hCont_H0, ?_, ?_, ?_⟩
    · intro s hs t ht
      exact hMaps_σ (hMaps_H0 s hs t ht)
    · intro s hs
      exact congrArg σ_sd (hPer_H0 s hs)
    · intro t ht
      obtain ⟨h0, h1⟩ := hEnds_H0 t ht
      refine ⟨?_, congrArg σ_sd h1⟩
      dsimp only [Function.comp_apply]
      rw [h0]
      exact hLeftInv_σ (γ t) (hMaps_γ ht)

  have hLevel_1 : ∀ w ∈ K₁.carrier,
      ψ_1 w = QuotientAddGroup.mk c₁ ↔ w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀_1) := by
    intro w hw
    change ψ_K (π_sd w) = QuotientAddGroup.mk c₁ ↔ w ∈ surf2Carrier K₁.n (fc1SurfTris K₁ X₀_1)
    rw [hLevel_0 (π_sd w) (hMaps_π hw), ← hSurfCarrImg]
    constructor
    · rintro ⟨w', hw', hEq⟩
      have hw'_c : w' ∈ K₁.carrier := hSurfCarrSub_1 hw'
      have h_eq : w = w' := by
        calc w = σ_sd (π_sd w) := (hLeftInv_σ w hw).symm
          _ = σ_sd (π_sd w') := by rw [hEq]
          _ = w' := hLeftInv_σ w' hw'_c
      rwa [h_eq]
    · intro hw_surf
      exact ⟨w, hw_surf, rfl⟩

  have hSurfBdry_1 : ∀ w ∈ surf2BdryCarrier K₁.n (fc1SurfTris K₁ X₀_1),
      w ∈ T_K1_m ∪ T_K1_p := by
    intro w hw
    have hw_c : w ∈ K₁.carrier := hSurfBdrySub_1 hw
    rcases hw with ⟨e₁, he₁_bdry, hw_e1⟩
    obtain ⟨e₀, he₀_bdry, hSub_e⟩ := hBdryEdgePush e₁ he₁_bdry
    have hw_zh : w ∈ zhSimplexCarrier K₁.n e₁ := hw_e1
    have hπ_e0 : π_sd w ∈ simplexCarrier K.n e₀ :=
      hSimp_π e₁ e₀ hSub_e ⟨w, hw_zh, rfl⟩
    have hπ_bdry : π_sd w ∈ surf2BdryCarrier K.n (fc1SurfTris K X₀) :=
      ⟨e₀, he₀_bdry, hπ_e0⟩
    rcases hSurfBdry_0 (π_sd w) hπ_bdry with hm | hp
    · exact Or.inl ⟨hw_c, hm⟩
    · exact Or.inr ⟨hw_c, hp⟩

  have hG5 : ∃ (N₀ : ℕ) (K₀ : ZHCombMan3) (V_fix₀ : Finset (Fin K₀.n))
      (τ_of₀ : Fin K₁.n → Finset (Fin K₀.n)) (X₀_0 : Finset (Fin K₀.n)),
      K₀.n = N₀ ∧ IsFC1CombMan3 K₀ ∧
      Function.Injective τ_of₀ ∧
      (∀ v : Fin K₁.n, (τ_of₀ v).Nonempty ∧ (v ∈ X₀_1 ↔ τ_of₀ v ⊆ X₀_0)) ∧
      (∀ t ∈ K₁.tets, ∃ t₀_k ∈ K₀.tets, ∀ v ∈ zhTetFinset t, τ_of₀ v ⊆ zhTetFinset t₀_k) ∧
      (∀ t ∈ K₁.tets, (∃ v ∈ zhTetFinset t, (τ_of₀ v ∩ X₀_0).Nonempty) →
        ∃ t₀_k ∈ K₀.tets, zhTetFinset t₀_k ∩ V_fix₀ = ∅ ∧
          ∃ p₀ p₁ p₂ p₃ : Fin K₀.n,
            [p₀, p₁, p₂, p₃].Nodup ∧
            ({p₀, p₁, p₂, p₃} : Finset (Fin K₀.n)) = zhTetFinset t₀_k ∧
            (zhTetFinset t).image τ_of₀ =
              {({p₀} : Finset (Fin K₀.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
      (∀ t₀_k ∈ K₀.tets, (zhTetFinset t₀_k ∩ X₀_0).Nonempty →
        zhTetFinset t₀_k ∩ V_fix₀ = ∅ ∧
        ∀ p₀ p₁ p₂ p₃ : Fin K₀.n,
          [p₀, p₁, p₂, p₃].Nodup →
          ({p₀, p₁, p₂, p₃} : Finset (Fin K₀.n)) = zhTetFinset t₀_k →
          ∃ t ∈ K₁.tets,
            (zhTetFinset t).image τ_of₀ =
              {({p₀} : Finset (Fin K₀.n)), {p₀, p₁}, {p₀, p₁, p₂}, {p₀, p₁, p₂, p₃}}) ∧
      (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ↔
        (f_b.card = 3 ∧ (∃ t ∈ K₁.tets, f_b ⊆ zhTetFinset t) ∧
         ∃ g_b : Finset (Fin K₀.n), K₀.isBdryFace g_b ∧ ∀ v ∈ f_b, τ_of₀ v ⊆ g_b)) ∧
      (∀ s ⊆ X₀_0, s.Nonempty → s.card ≤ 3 →
        (∃ t₀_k ∈ K₀.tets, s ⊆ zhTetFinset t₀_k) →
        (s.card = 2 → s ∈ surf2Edges K₀.n (fc1SurfTris K₀ X₀_0)) ∧
        (s.card = 3 → s ∈ fc1SurfTris K₀ X₀_0)) := by
    refine ⟨K.n, K, V_fix, τ_of, X₀, rfl, hFC1_K, hInj_τ, ?_, hParent_1,
      hFlag_fwd_X0_full, ?_, hBdryFace_1, ?_⟩
    · intro v
      refine ⟨(hVert_τ v).1, ?_⟩
      simp only [X₀_1, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro t₀_k ht₀ hne
      exact ⟨hAct_disj t₀_k ht₀ hne, hFlag_bwd t₀_k ht₀ (hAct_disj t₀_k ht₀ hne)⟩
    · intro s hs_X0 _hs_ne _hs_le3 hex_tet
      refine ⟨fun hc2 => hChord_0 s hc2 hs_X0 hex_tet, fun hc3 => ?_⟩
      unfold fc1SurfTris
      rw [List.mem_filter]
      exact ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hs_X0, hc3⟩),
        decide_eq_true hex_tet⟩

  have hSlice_1 : IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
      r₂ r₃ c₁ K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 :=
    ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi,
     hFC1_1, hPre_1, hInj_ιK1, hImg_ιK1,
     hCl_T1m, hCl_T1p, hCl_Smid1,
     hDisj_T1m_T1p, hDisj_T1m_Smid1, hDisj_T1p_Smid1,
     hBdry_1, hImg_T1m, hImg_T1p, hShell_1, hTetPush_1,
     hSafe_1, hCont_ψ1, hCont_y21, hy2_φ1_1,
     hG_K1, hg_T1m, hg_T1p, hψ_r3_1, hAff_1, hNull_1,
     hSurfVerts_1, hLevel_1, hNoFullTet_1, hChord_1,
     hBdryVert_1, hBdryEdge_1, hSurfBdry_1,
     ⟨h_1, hG2, hG3, hG4⟩,
     ⟨hEdgeMult_1, hLink_1⟩⟩

  exact ⟨ι_K₁, T_K1_m, T_K1_p, S_mid_1, v_r2_1, v_r3_1, X₀_1, ψ_1, y₂_1, h_1,
    hSlice_1, hG2, hG3, hG4, hG5, hIso_1, hMeas_eq⟩


theorem cut2e_comps_partition_and_zero_measure_euler : (∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      let chi : ℤ := (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)
      Even chi ∧ chi ≤ 2) →
    ∀ (K₁ : ZHCombMan3) (X₀_1 : Finset (Fin K₁.n)) (cyc_m_raw cyc_p_raw : List (Fin K₁.n)),
      let trisX := fc1SurfTris K₁ X₀_1
      let E_m := (surf2BdryEdges K₁.n trisX).filter (fun e => e ⊆ cyc_m_raw.toFinset)
      let E_p := (surf2BdryEdges K₁.n trisX).filter (fun e => e ⊆ cyc_p_raw.toFinset)
      surf2Verts K₁.n trisX = X₀_1 →
      cut2CompMeasure K₁ X₀_1 = 0 →
      3 ≤ cyc_m_raw.length →
      cyc_m_raw.Nodup →
      3 ≤ cyc_p_raw.length →
      cyc_p_raw.Nodup →
      Disjoint cyc_m_raw.toFinset cyc_p_raw.toFinset →
      surf2BdryEdges K₁.n trisX = E_m ∪ E_p →
      (∀ v : Fin K₁.n, v ∈ cyc_m_raw ↔ ∃ e ∈ E_m, v ∈ e) →
      (∀ v : Fin K₁.n, v ∈ cyc_p_raw ↔ ∃ e ∈ E_p, v ∈ e) →
      (∀ k : Fin cyc_m_raw.length,
        ({cyc_m_raw[k.val]'k.isLt,
          cyc_m_raw[(k.val + 1) % cyc_m_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n)) ∈ E_m) →
      (∀ k : Fin cyc_p_raw.length,
        ({cyc_p_raw[k.val]'k.isLt,
          cyc_p_raw[(k.val + 1) % cyc_p_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n)) ∈ E_p) →
      (∀ C ∈ fc1SurfComps K₁ X₀_1,
        let trisC := trisX.filter (fun f => decide (f ⊆ C))
        C.Nonempty ∧
        C ⊆ X₀_1 ∧
        trisC ≠ [] ∧
        surf2Verts K₁.n trisC = C ∧
        IsSimpleGraphConn C trisC ∧
        (∀ f ∈ trisX, (f ∩ C).Nonempty → f ⊆ C) ∧
        (surf2BdryEdges K₁.n trisC = ∅ ∨
         (surf2BdryEdges K₁.n trisC = E_m ∪ E_p ∧
          cyc_m_raw.toFinset ⊆ C ∧ cyc_p_raw.toFinset ⊆ C))) →
      (∀ C ∈ fc1SurfComps K₁ X₀_1,
        let trisC := trisX.filter (fun f => decide (f ⊆ C))
        (surf2BdryEdges K₁.n trisC = ∅ → FC1EDCoherentOriSurf2 K₁.n C trisC) ∧
        (∀ (V_m V_p : Finset (Fin K₁.n)) (L_m L_p : List (Finset (Fin K₁.n))),
          let E_b := surf2BdryEdges K₁.n trisC
          V_m.Nonempty →
          V_p.Nonempty →
          Disjoint V_m V_p →
          V_m ∪ V_p = E_b.biUnion id →
          (∀ e ∈ E_b, e ⊆ V_m ∨ e ⊆ V_p) →
          (∀ e : Finset (Fin K₁.n), e ∈ L_m ↔ (e ∈ E_b ∧ e ⊆ V_m)) →
          (∀ e : Finset (Fin K₁.n), e ∈ L_p ↔ (e ∈ E_b ∧ e ⊆ V_p)) →
          IsSimpleGraphConn V_m L_m →
          IsSimpleGraphConn V_p L_p →
          ∃ (C_hat : Finset (Fin (K₁.n + 2))) (tris_hat : List (Finset (Fin (K₁.n + 2)))),
            FC1EDCoherentOriSurf2 (K₁.n + 2) C_hat tris_hat ∧
            ((C_hat.card : ℤ) - ((surf2Edges (K₁.n + 2) tris_hat).card : ℤ) + (tris_hat.length : ℤ)) =
              ((C.card : ℤ) - ((surf2Edges K₁.n trisC).card : ℤ) + (trisC.length : ℤ)) + 2)) →
      ∃ C_ann ∈ fc1SurfComps K₁ X₀_1,
        let F_ann := trisX.filter (fun f => decide (f ⊆ C_ann))
        C_ann ⊆ X₀_1 ∧
        surf2BdryEdges K₁.n F_ann = E_m ∪ E_p ∧
        cyc_m_raw.toFinset ⊆ C_ann ∧
        cyc_p_raw.toFinset ⊆ C_ann ∧
        ((C_ann.card : ℤ) - ((surf2Edges K₁.n F_ann).card : ℤ) + (F_ann.length : ℤ) = 0) ∧
        (∀ C₁ ∈ fc1SurfComps K₁ X₀_1, ∀ C₂ ∈ fc1SurfComps K₁ X₀_1, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
        (fc1SurfComps K₁ X₀_1).biUnion id = X₀_1 ∧
        (∀ C ∈ (fc1SurfComps K₁ X₀_1).erase C_ann,
          let trisC := trisX.filter (fun f => decide (f ⊆ C))
          surf2BdryEdges K₁.n trisC = ∅ ∧
          (C.card : ℤ) - ((surf2Edges K₁.n trisC).card : ℤ) + (trisC.length : ℤ) = 2) :=
by
  intro hClosedEuler K₁ X₀_1 cyc_m_raw cyc_p_raw trisX E_m E_p
    hVertsX hMeas0 hLen_m _hNodup_m hLen_p _hNodup_p hDisj_mp hBdry_union
    hMem_m_iff hMem_p_iff hStep_m hStep_p hComps_spec hConeCap
  have hAdj_symm : ∀ {u v : Fin K₁.n}, fc1SurfAdj trisX u v → fc1SurfAdj trisX v u := by
    rintro u v ⟨f, hf, hu, hv⟩
    exact ⟨f, hf, hv, hu⟩
  have hSymmR : ∀ {a b : Fin K₁.n},
      Relation.ReflTransGen (fc1SurfAdj trisX) a b →
      Relation.ReflTransGen (fc1SurfAdj trisX) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h_bc ih => exact Relation.ReflTransGen.head (hAdj_symm h_bc) ih
  have hComps_disj : ∀ C₁ ∈ fc1SurfComps K₁ X₀_1, ∀ C₂ ∈ fc1SurfComps K₁ X₀_1,
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hNe
    rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, hv₁⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, hv₂⟩
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hz₁' : z ∈ X₀_1 ∧ Relation.ReflTransGen (fc1SurfAdj trisX) v₁ z := by
      rw [← hv₁] at hz₁
      simpa only [fc1CompVerts, Finset.mem_filter] using hz₁
    have hz₂' : z ∈ X₀_1 ∧ Relation.ReflTransGen (fc1SurfAdj trisX) v₂ z := by
      rw [← hv₂] at hz₂
      simpa only [fc1CompVerts, Finset.mem_filter] using hz₂
    have h12 : Relation.ReflTransGen (fc1SurfAdj trisX) v₁ v₂ :=
      hz₁'.2.trans (hSymmR hz₂'.2)
    have h21 : Relation.ReflTransGen (fc1SurfAdj trisX) v₂ v₁ :=
      hz₂'.2.trans (hSymmR hz₁'.2)
    apply hNe
    rw [← hv₁, ← hv₂]
    ext u
    simp only [fc1CompVerts, Finset.mem_filter]
    exact ⟨fun ⟨hu, hvu⟩ => ⟨hu, h21.trans hvu⟩, fun ⟨hu, hvu⟩ => ⟨hu, h12.trans hvu⟩⟩
  have hComps_biUnion : (fc1SurfComps K₁ X₀_1).biUnion id = X₀_1 := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨C, hC_mem, hxC⟩
      exact (hComps_spec C hC_mem).2.1 hxC
    · intro hx
      refine ⟨fc1CompVerts K₁ X₀_1 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      simp only [id_eq, fc1CompVerts, Finset.mem_filter]
      exact ⟨hx, Relation.ReflTransGen.refl⟩
  have h0_m : 0 < cyc_m_raw.length := by omega
  let v₀ : Fin K₁.n := cyc_m_raw[0]'h0_m
  let v₁ : Fin K₁.n := cyc_m_raw[(0 + 1) % cyc_m_raw.length]'(Nat.mod_lt _ h0_m)
  let e₀ : Finset (Fin K₁.n) := {v₀, v₁}
  have he₀_Em : e₀ ∈ E_m := hStep_m ⟨0, h0_m⟩
  have he₀_bdryX : e₀ ∈ surf2BdryEdges K₁.n trisX := (Finset.mem_filter.mp he₀_Em).1
  obtain ⟨he₀_edgesX, he₀_multX⟩ := Finset.mem_filter.mp he₀_bdryX
  obtain ⟨he₀_card, f₀, hf₀_X, he₀_f₀⟩ := (Finset.mem_filter.mp he₀_edgesX).2
  have hv₀_f₀ : v₀ ∈ f₀ := he₀_f₀ (Finset.mem_insert_self v₀ {v₁})
  have hv₀_X : v₀ ∈ X₀_1 := by
    rw [← hVertsX]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, f₀, hf₀_X, hv₀_f₀⟩
  let C_ann : Finset (Fin K₁.n) := fc1CompVerts K₁ X₀_1 v₀
  let F_ann : List (Finset (Fin K₁.n)) := trisX.filter (fun f => decide (f ⊆ C_ann))
  have hCann_mem : C_ann ∈ fc1SurfComps K₁ X₀_1 :=
    Finset.mem_image.mpr ⟨v₀, hv₀_X, rfl⟩
  have hv₀_Cann : v₀ ∈ C_ann := by
    simp only [C_ann, fc1CompVerts, Finset.mem_filter]
    exact ⟨hv₀_X, Relation.ReflTransGen.refl⟩
  obtain ⟨_, hCann_sub, _, _, _, hTrap_ann, hDich_ann⟩ := hComps_spec C_ann hCann_mem
  have hf₀_sub : f₀ ⊆ C_ann :=
    hTrap_ann f₀ hf₀_X ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_f₀, hv₀_Cann⟩⟩
  have hf₀_Fann : f₀ ∈ F_ann :=
    List.mem_filter.mpr ⟨hf₀_X, decide_eq_true hf₀_sub⟩
  have he₀_edges_Fann : e₀ ∈ surf2Edges K₁.n F_ann :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀_card, f₀, hf₀_Fann, he₀_f₀⟩
  have hFilter_e₀ : F_ann.filter (fun f => decide (e₀ ⊆ f)) =
      trisX.filter (fun f => decide (e₀ ⊆ f)) := by
    dsimp only [F_ann]
    rw [List.filter_filter]
    refine List.filter_congr fun f hf => ?_
    by_cases h_ef : e₀ ⊆ f
    · have hf_sub : f ⊆ C_ann :=
        hTrap_ann f hf ⟨v₀, Finset.mem_inter.mpr ⟨h_ef (Finset.mem_insert_self v₀ {v₁}), hv₀_Cann⟩⟩
      simp [h_ef, hf_sub]
    · simp [h_ef]
  have he₀_bdry_Fann : e₀ ∈ surf2BdryEdges K₁.n F_ann := by
    refine Finset.mem_filter.mpr ⟨he₀_edges_Fann, ?_⟩
    rw [hFilter_e₀]
    exact he₀_multX
  have hFann_ne_empty : surf2BdryEdges K₁.n F_ann ≠ ∅ := by
    intro hEmpty
    rw [hEmpty] at he₀_bdry_Fann
    exact Finset.notMem_empty e₀ he₀_bdry_Fann
  obtain ⟨hFann_bdry, hCycm_sub, hCycp_sub⟩ :
      surf2BdryEdges K₁.n F_ann = E_m ∪ E_p ∧
      cyc_m_raw.toFinset ⊆ C_ann ∧ cyc_p_raw.toFinset ⊆ C_ann :=
    hDich_ann.resolve_left hFann_ne_empty
  have hWeight0 : ∀ C ∈ fc1SurfComps K₁ X₀_1, cut2CompWeight K₁ X₀_1 C = 0 :=
    Finset.sum_eq_zero_iff.mp hMeas0
  have hRem_spec : ∀ C ∈ (fc1SurfComps K₁ X₀_1).erase C_ann,
      let trisC := trisX.filter (fun f => decide (f ⊆ C))
      surf2BdryEdges K₁.n trisC = ∅ ∧
      (C.card : ℤ) - ((surf2Edges K₁.n trisC).card : ℤ) + (trisC.length : ℤ) = 2 := by
    intro C hC_rem
    dsimp only
    obtain ⟨hC_ne, hC_mem⟩ := Finset.mem_erase.mp hC_rem
    set trisC := trisX.filter (fun f => decide (f ⊆ C))
    have hDisj_C : Disjoint C C_ann := hComps_disj C hC_mem C_ann hCann_mem hC_ne
    have hDich_C := (hComps_spec C hC_mem).2.2.2.2.2.2
    have hBdry0 : surf2BdryEdges K₁.n trisC = ∅ := by
      rcases hDich_C with h0 | ⟨_, hCycm_C, _⟩
      · exact h0
      · exfalso
        have hv₀_C : v₀ ∈ C := hCycm_C (List.mem_toFinset.mpr (List.getElem_mem h0_m))
        exact Finset.disjoint_left.mp hDisj_C hv₀_C hv₀_Cann
    have hNotNe : ¬ (surf2BdryEdges K₁.n trisC).Nonempty :=
      Finset.not_nonempty_iff_eq_empty.mpr hBdry0
    let chiC : ℤ := (C.card : ℤ) - ((surf2Edges K₁.n trisC).card : ℤ) + (trisC.length : ℤ)
    have hW_C : cut2CompWeight K₁ X₀_1 C = 0 := hWeight0 C hC_mem
    unfold cut2CompWeight at hW_C
    dsimp only [cut2SurfTris] at hW_C
    change (@ite _ (surf2BdryEdges K₁.n trisC).Nonempty (Classical.propDecidable _)
      (-chiC).toNat (1 - chiC).toNat) = 0 at hW_C
    split_ifs at hW_C
    have hLe1 : 1 - chiC ≤ 0 := Int.toNat_eq_zero.mp hW_C
    have hCoh_C : FC1EDCoherentOriSurf2 K₁.n C trisC := (hConeCap C hC_mem).1 hBdry0
    obtain ⟨⟨r, hr⟩, hLe2⟩ := hClosedEuler K₁.n C trisC hCoh_C
    have hChi2 : chiC = 2 := by omega
    exact ⟨hBdry0, hChi2⟩
  have hCycConn : ∀ (cyc : List (Fin K₁.n)) (E_s : Finset (Finset (Fin K₁.n))),
      3 ≤ cyc.length →
      (∀ k : Fin cyc.length,
        ({cyc[k.val]'k.isLt,
          cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin K₁.n)) ∈ E_s) →
      IsSimpleGraphConn cyc.toFinset E_s.toList := by
    intro cyc E_s hLen hStep
    have h0 : 0 < cyc.length := by omega
    let adj : Fin K₁.n → Fin K₁.n → Prop := fun a b => ∃ c ∈ E_s.toList, a ∈ c ∧ b ∈ c
    have hSymmAdj : ∀ {a b : Fin K₁.n},
        Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h_yz ih =>
          rcases h_yz with ⟨c, hc, hy, hz⟩
          exact Relation.ReflTransGen.head ⟨c, hc, hz, hy⟩ ih
    have hWalk0 : ∀ (r : ℕ) (hr : r < cyc.length),
        Relation.ReflTransGen adj (cyc[0]'h0) (cyc[r]'hr) := by
      intro r
      induction r with
      | zero =>
          intro _
          exact Relation.ReflTransGen.refl
      | succ r ih =>
          intro hr
          have hr0 : r < cyc.length := Nat.lt_of_succ_lt hr
          let e_r : Finset (Fin K₁.n) :=
            {cyc[r]'hr0, cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ h0)}
          have he_mem : e_r ∈ E_s.toList := Finset.mem_toList.mpr (hStep ⟨r, hr0⟩)
          have h1 : cyc[r]'hr0 ∈ e_r := Finset.mem_insert_self _ _
          have hget : cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ h0) = cyc[r + 1]'hr := by
            simp only [Nat.mod_eq_of_lt hr]
          have h2 : cyc[r + 1]'hr ∈ e_r :=
            Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hget.symm)
          exact Relation.ReflTransGen.tail (ih hr0) ⟨e_r, he_mem, h1, h2⟩
    refine ⟨⟨cyc[0]'h0, List.mem_toFinset.mpr (List.getElem_mem h0)⟩, ?_⟩
    intro u hu v hv
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hu) with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hv) with ⟨j, hj, rfl⟩
    exact (hSymmAdj (hWalk0 i hi)).trans (hWalk0 j hj)
  let chi_ann : ℤ := (C_ann.card : ℤ) - ((surf2Edges K₁.n F_ann).card : ℤ) + (F_ann.length : ℤ)
  have hBdryNe_ann : (surf2BdryEdges K₁.n F_ann).Nonempty := ⟨e₀, he₀_bdry_Fann⟩
  have hW_ann : cut2CompWeight K₁ X₀_1 C_ann = 0 := hWeight0 C_ann hCann_mem
  unfold cut2CompWeight at hW_ann
  dsimp only [cut2SurfTris] at hW_ann
  change (@ite _ (surf2BdryEdges K₁.n F_ann).Nonempty (Classical.propDecidable _)
    (-chi_ann).toNat (1 - chi_ann).toNat) = 0 at hW_ann
  split_ifs at hW_ann
  have hChi_ann_nonneg : 0 ≤ chi_ann := by
    have h := Int.toNat_eq_zero.mp hW_ann
    omega
  have h0_p : 0 < cyc_p_raw.length := by omega
  let V_m : Finset (Fin K₁.n) := cyc_m_raw.toFinset
  let V_p : Finset (Fin K₁.n) := cyc_p_raw.toFinset
  let L_m : List (Finset (Fin K₁.n)) := E_m.toList
  let L_p : List (Finset (Fin K₁.n)) := E_p.toList
  have hEb_eq_X : surf2BdryEdges K₁.n F_ann = surf2BdryEdges K₁.n trisX :=
    hFann_bdry.trans hBdry_union.symm
  have hVm_ne : V_m.Nonempty := ⟨cyc_m_raw[0]'h0_m, List.mem_toFinset.mpr (List.getElem_mem h0_m)⟩
  have hVp_ne : V_p.Nonempty := ⟨cyc_p_raw[0]'h0_p, List.mem_toFinset.mpr (List.getElem_mem h0_p)⟩
  have hV_biUnion : V_m ∪ V_p = (surf2BdryEdges K₁.n F_ann).biUnion id := by
    rw [hFann_bdry]
    ext x
    rw [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hxm | hxp)
      · obtain ⟨e, he, hxe⟩ := (hMem_m_iff x).mp (List.mem_toFinset.mp hxm)
        exact ⟨e, Finset.mem_union_left _ he, hxe⟩
      · obtain ⟨e, he, hxe⟩ := (hMem_p_iff x).mp (List.mem_toFinset.mp hxp)
        exact ⟨e, Finset.mem_union_right _ he, hxe⟩
    · rintro ⟨e, he_union, hxe⟩
      rcases Finset.mem_union.mp he_union with he_m | he_p
      · exact Or.inl ((Finset.mem_filter.mp he_m).2 hxe)
      · exact Or.inr ((Finset.mem_filter.mp he_p).2 hxe)
  have hEb_sub : ∀ e ∈ surf2BdryEdges K₁.n F_ann, e ⊆ V_m ∨ e ⊆ V_p := by
    intro e he
    rw [hFann_bdry] at he
    rcases Finset.mem_union.mp he with he_m | he_p
    · exact Or.inl (Finset.mem_filter.mp he_m).2
    · exact Or.inr (Finset.mem_filter.mp he_p).2
  have hLm_iff : ∀ e : Finset (Fin K₁.n),
      e ∈ L_m ↔ (e ∈ surf2BdryEdges K₁.n F_ann ∧ e ⊆ V_m) := by
    intro e
    rw [Finset.mem_toList, hEb_eq_X]
    exact Finset.mem_filter
  have hLp_iff : ∀ e : Finset (Fin K₁.n),
      e ∈ L_p ↔ (e ∈ surf2BdryEdges K₁.n F_ann ∧ e ⊆ V_p) := by
    intro e
    rw [Finset.mem_toList, hEb_eq_X]
    exact Finset.mem_filter
  obtain ⟨C_hat, tris_hat, hCoh_hat, hChi_hat⟩ :=
    (hConeCap C_ann hCann_mem).2 V_m V_p L_m L_p
      hVm_ne hVp_ne hDisj_mp hV_biUnion hEb_sub hLm_iff hLp_iff
      (hCycConn cyc_m_raw E_m hLen_m hStep_m)
      (hCycConn cyc_p_raw E_p hLen_p hStep_p)
  change ((C_hat.card : ℤ) - ((surf2Edges (K₁.n + 2) tris_hat).card : ℤ) +
      (tris_hat.length : ℤ)) = chi_ann + 2 at hChi_hat
  have hHat_le2 : ((C_hat.card : ℤ) - ((surf2Edges (K₁.n + 2) tris_hat).card : ℤ) +
      (tris_hat.length : ℤ)) ≤ 2 :=
    (hClosedEuler (K₁.n + 2) C_hat tris_hat hCoh_hat).2
  have hChi_ann_zero : chi_ann = 0 := by omega
  exact ⟨C_ann, hCann_mem, hCann_sub, hFann_bdry, hCycm_sub, hCycp_sub,
    hChi_ann_zero, hComps_disj, hComps_biUnion, hRem_spec⟩


theorem cut2e_reindex_ori_annulus_and_stokes_sum : ∀ (N : ℕ) (C_ann : Finset (Fin N)) (cyc_m_raw cyc_p_raw : List (Fin N))
      (oriTris : List (Fin N × Fin N × Fin N)) (δ : Fin N → Fin N → ℝ),
      let trisX := oriTris.map pbtcTriFinset
      let F_ann := trisX.filter (fun f => decide (f ⊆ C_ann))
      let E_m := (surf2BdryEdges N trisX).filter (fun e => e ⊆ cyc_m_raw.toFinset)
      let E_p := (surf2BdryEdges N trisX).filter (fun e => e ⊆ cyc_p_raw.toFinset)
      let vAnn : Fin C_ann.card → Fin N := fun i => (C_ann.equivFin.symm i).1
      C_ann.Nonempty →
      F_ann ≠ [] →
      trisX.Nodup →
      (∀ f ∈ trisX, f.card = 3) →
      surf2Verts N F_ann = C_ann →
      IsSimpleGraphConn C_ann F_ann →
      (∀ f ∈ trisX, (f ∩ C_ann).Nonempty → f ⊆ C_ann) →
      3 ≤ cyc_m_raw.length →
      cyc_m_raw.Nodup →
      3 ≤ cyc_p_raw.length →
      cyc_p_raw.Nodup →
      Disjoint cyc_m_raw.toFinset cyc_p_raw.toFinset →
      cyc_m_raw.toFinset ⊆ C_ann →
      cyc_p_raw.toFinset ⊆ C_ann →
      surf2BdryEdges N trisX = E_m ∪ E_p →
      surf2BdryEdges N F_ann = E_m ∪ E_p →
      (∀ v : Fin N, v ∈ cyc_m_raw ↔ ∃ e ∈ E_m, v ∈ e) →
      (∀ v : Fin N, v ∈ cyc_p_raw ↔ ∃ e ∈ E_p, v ∈ e) →
      (∀ k : Fin cyc_m_raw.length,
        ({cyc_m_raw[k.val]'k.isLt,
          cyc_m_raw[(k.val + 1) % cyc_m_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N)) ∈ E_m) →
      E_m.card = cyc_m_raw.length →
      (∀ k : Fin cyc_p_raw.length,
        ({cyc_p_raw[k.val]'k.isLt,
          cyc_p_raw[(k.val + 1) % cyc_p_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
            Finset (Fin N)) ∈ E_p) →
      E_p.card = cyc_p_raw.length →
      (∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris, τ₁ ≠ τ₂ → ∀ a b : Fin N,
        ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) →
      (∀ e ∈ surf2Edges N trisX, e ∉ surf2BdryEdges N trisX →
        ∀ a ∈ e, ∀ b ∈ e, a ≠ b → ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ a b = true) →
      ((∀ k : Fin cyc_m_raw.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc_m_raw[k.val]'k.isLt)
            (cyc_m_raw[(k.val + 1) % cyc_m_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
       (∀ k : Fin cyc_m_raw.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
            (cyc_m_raw[(k.val + 1) % cyc_m_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
            (cyc_m_raw[k.val]'k.isLt) = true)) →
      ((∀ k : Fin cyc_p_raw.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ (cyc_p_raw[k.val]'k.isLt)
            (cyc_p_raw[(k.val + 1) % cyc_p_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) = true) ∨
       (∀ k : Fin cyc_p_raw.length,
          ∃ τ ∈ oriTris, pbtcTriHasDirEdge τ
            (cyc_p_raw[(k.val + 1) % cyc_p_raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
            (cyc_p_raw[k.val]'k.isLt) = true)) →
      (∀ v ∈ C_ann,
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N trisX, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N trisX, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
      (C_ann.card : ℤ) - ((surf2Edges N F_ann).card : ℤ) + (F_ann.length : ℤ) = 0 →
      (∀ u v : Fin N, δ v u = - δ u v) →
      (∀ τ ∈ oriTris, δ τ.1 τ.2.1 + δ τ.2.1 τ.2.2 + δ τ.2.2 τ.1 = 0) →
      ∃ (tris_ann : List (CombTri C_ann.card)) (cyc_m cyc_p : List (Fin C_ann.card)),
        IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p ∧
        (∀ f : Finset (Fin N), f ∈ F_ann ↔ ∃ τ ∈ tris_ann, f = {vAnn τ.1, vAnn τ.2.1, vAnn τ.2.2}) ∧
        (∀ u : Fin C_ann.card, u ∈ cyc_m ↔ vAnn u ∈ cyc_m_raw) ∧
        (∀ u : Fin C_ann.card, u ∈ cyc_p ↔ vAnn u ∈ cyc_p_raw) ∧
        (∀ i : Fin cyc_m.length,
          ({vAnn (cyc_m[i.val]'i.isLt),
            vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
              Finset (Fin N)) ∈ E_m) ∧
        (∀ i : Fin cyc_p.length,
          ({vAnn (cyc_p[i.val]'i.isLt),
            vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
              Finset (Fin N)) ∈ E_p) ∧
        (∑ i : Fin cyc_m.length,
          δ (vAnn (cyc_m[i.val]'i.isLt))
            (vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) =
        (∑ i : Fin cyc_p.length,
          δ (vAnn (cyc_p[i.val]'i.isLt))
            (vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) :=
by
  intro N C_ann cyc_m_raw cyc_p_raw oriTris δ trisX F_ann E_m E_p vAnn
    hCann_ne hFann_ne hTrisX_nodup hCard3 hVerts_Fann hConn_Cann hTrap
    hLen_m hNodup_m hLen_p hNodup_p hDisj_mp hSub_m hSub_p
    hBdry_X hBdry_Fann hMem_m hMem_p hStep_m hCard_Em hStep_p hCard_Ep
    hOri_uniq hOri_int hCoh_m hCoh_p hLink hChi hSkew hCocyc

  
  let eAnn : ↥C_ann ≃ Fin C_ann.card := C_ann.equivFin
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvAnn_inj : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective
  have hvAnn_eAnn : ∀ (x : Fin N) (hx : x ∈ C_ann), vAnn (eAnn ⟨x, hx⟩) = x := by
    intro x hx
    simp [vAnn, eAnn]
  have hvAnn_img : Finset.univ.image vAnn = C_ann := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hvAnn_mem i, fun hx => ⟨eAnn ⟨x, hx⟩, hvAnn_eAnn x hx⟩⟩

  let oriC : List (Fin N × Fin N × Fin N) :=
    oriTris.filter (fun τ => decide (pbtcTriFinset τ ⊆ C_ann))
  let tris_ann : List (CombTri C_ann.card) :=
    oriC.attach.map (fun ⟨τ, hτ⟩ =>
      have hsub : pbtcTriFinset τ ⊆ C_ann := of_decide_eq_true (List.mem_filter.mp hτ).2
      (eAnn ⟨τ.1, hsub (by simp [pbtcTriFinset])⟩,
       eAnn ⟨τ.2.1, hsub (by simp [pbtcTriFinset])⟩,
       eAnn ⟨τ.2.2, hsub (by simp [pbtcTriFinset])⟩))
  let mapTri : CombTri C_ann.card → Fin N × Fin N × Fin N :=
    fun τ => (vAnn τ.1, vAnn τ.2.1, vAnn τ.2.2)
  have hMapTri_inj : Function.Injective mapTri := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [mapTri, Prod.mk.injEq, hvAnn_inj.eq_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  have hTrisMap : tris_ann.map mapTri = oriC := by
    dsimp only [tris_ann]
    rw [List.map_map]
    have hcomp :
        (mapTri ∘ fun x : {x // x ∈ oriC} =>
          have hsub : pbtcTriFinset x.1 ⊆ C_ann := of_decide_eq_true (List.mem_filter.mp x.2).2
          (eAnn ⟨x.1.1, hsub (by simp [pbtcTriFinset])⟩,
           eAnn ⟨x.1.2.1, hsub (by simp [pbtcTriFinset])⟩,
           eAnn ⟨x.1.2.2, hsub (by simp [pbtcTriFinset])⟩)) = Subtype.val := by
      funext ⟨⟨a, b, c⟩, hτ⟩
      simp [mapTri, hvAnn_eAnn]
    rw [hcomp]
    exact List.attach_map_subtype_val oriC
  have hOriC_map : oriC.map pbtcTriFinset = F_ann := by
    dsimp only [F_ann, trisX, oriC]
    rw [List.filter_map]
    rfl
  let F_std : List (Finset (Fin C_ann.card)) := tris_ann.map dTriFinset
  have hFstdMap : F_std.map (fun f => f.image vAnn) = F_ann := by
    dsimp only [F_std]
    rw [List.map_map]
    have hcomp : ((fun f : Finset (Fin C_ann.card) => f.image vAnn) ∘ dTriFinset) =
        pbtcTriFinset ∘ mapTri := by
      funext ⟨a, b, c⟩
      simp [dTriFinset, pbtcTriFinset, mapTri]
    rw [hcomp, ← List.map_map, hTrisMap, hOriC_map]
  have hO2 : ∀ f : Finset (Fin N),
      f ∈ F_ann ↔ ∃ τ ∈ tris_ann, f = {vAnn τ.1, vAnn τ.2.1, vAnn τ.2.2} := by
    intro f
    rw [← hFstdMap]
    dsimp only [F_std]
    rw [List.map_map]
    simp only [List.mem_map, Function.comp_apply, dTriFinset,
      Finset.image_insert, Finset.image_singleton]
    exact ⟨fun ⟨τ, hτ, h⟩ => ⟨τ, hτ, h.symm⟩, fun ⟨τ, hτ, h⟩ => ⟨τ, hτ, h.symm⟩⟩

  
  have hA1 : 0 < C_ann.card := Finset.card_pos.mpr hCann_ne
  have hA2 : tris_ann ≠ [] := by
    intro hnil
    apply hFann_ne
    rw [← hFstdMap]
    simp [F_std, hnil]
  have hFann_nodup : F_ann.Nodup := hTrisX_nodup.filter _
  have hA3 : F_std.Nodup := by
    have h := hFann_nodup
    rw [← hFstdMap] at h
    exact List.Nodup.of_map _ h
  have hCard3_dist : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α).card = 3 → a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro α _ a b c hc
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hle : ({a, a, c} : Finset α).card ≤ 2 := by
        simpa using Finset.card_le_two (a := a) (b := c)
      omega
    · rintro rfl
      have hle : ({a, b, b} : Finset α).card ≤ 2 := by
        simpa using Finset.card_le_two (a := a) (b := b)
      omega
    · rintro rfl
      have heq : ({c, b, c} : Finset α) = {c, b} := by ext x; simp; tauto
      rw [heq] at hc
      have hle := Finset.card_le_two (a := c) (b := b)
      omega
  have hA4 : ∀ τ ∈ tris_ann, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    have hf_mem : (dTriFinset τ).image vAnn ∈ F_ann := by
      rw [← hFstdMap]
      exact List.mem_map.mpr ⟨dTriFinset τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, rfl⟩
    have hf_X : (dTriFinset τ).image vAnn ∈ trisX := (List.mem_filter.mp hf_mem).1
    have hcard : (dTriFinset τ).card = 3 := by
      have hc3 := hCard3 _ hf_X
      rwa [Finset.card_image_of_injective _ hvAnn_inj] at hc3
    dsimp only [dTriFinset] at hcard
    exact hCard3_dist τ.1 τ.2.1 τ.2.2 hcard
  have hA5 : surf2Verts C_ann.card F_std = Finset.univ := by
    ext u
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hvu : vAnn u ∈ surf2Verts N F_ann := by
      rw [hVerts_Fann]
      exact hvAnn_mem u
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hvu
    rcases hvu with ⟨f', hf', hv_f'⟩
    rw [← hFstdMap, List.mem_map] at hf'
    rcases hf' with ⟨f, hf, rfl⟩
    exact ⟨f, hf, (hvAnn_inj.mem_finset_image).mp hv_f'⟩

  have hPullConn : ∀ (V : Finset (Fin C_ann.card)) (cells : List (Finset (Fin C_ann.card))),
      IsSimpleGraphConn (V.image vAnn) (cells.map (fun s => s.image vAnn)) →
      IsSimpleGraphConn V cells := by
    intro V cells ⟨hne, hwalk⟩
    refine ⟨Finset.Nonempty.of_image hne, ?_⟩
    have hpull : ∀ {x y : Fin N},
        Relation.ReflTransGen
          (fun a b => ∃ c' ∈ cells.map (fun s => s.image vAnn), a ∈ c' ∧ b ∈ c') x y →
        ∀ u w : Fin C_ann.card, vAnn u = x → vAnn w = y →
          Relation.ReflTransGen (fun a b => ∃ s ∈ cells, a ∈ s ∧ b ∈ s) u w := by
      intro x y hrel
      induction hrel with
      | refl =>
        intro u w hu hw
        have : u = w := hvAnn_inj (hu.trans hw.symm)
        subst this
        exact Relation.ReflTransGen.refl
      | @tail z y' _ hstep ih =>
        intro u w hu hw
        rcases hstep with ⟨c', hc', hz, hy'⟩
        rcases List.mem_map.mp hc' with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨m, hm_s, hm_eq⟩
        have hw_s : w ∈ s := (hvAnn_inj.mem_finset_image).mp (hw ▸ hy')
        exact Relation.ReflTransGen.tail (ih u m hu hm_eq) ⟨s, hs, hm_s, hw_s⟩
    intro u hu w hw
    exact hpull (hwalk (vAnn u) (Finset.mem_image_of_mem _ hu)
      (vAnn w) (Finset.mem_image_of_mem _ hw)) u w rfl rfl

  have hA6 : IsSimpleGraphConn Finset.univ F_std := by
    apply hPullConn
    rwa [hvAnn_img, hFstdMap]

  have hEdges_iff : ∀ e : Finset (Fin C_ann.card),
      e ∈ surf2Edges C_ann.card F_std ↔ e.image vAnn ∈ surf2Edges N F_ann := by
    intro e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_image_of_injective _ hvAnn_inj]
    refine and_congr_right fun _ => ?_
    rw [← hFstdMap]
    constructor
    · rintro ⟨f, hf, hef⟩
      exact ⟨f.image vAnn, List.mem_map.mpr ⟨f, hf, rfl⟩, Finset.image_subset_image hef⟩
    · rintro ⟨f', hf', hef'⟩
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      exact ⟨f, hf, (Finset.image_subset_image_iff hvAnn_inj).mp hef'⟩

  have hEdges_img :
      (surf2Edges C_ann.card F_std).image (fun e => e.image vAnn) = surf2Edges N F_ann := by
    ext e'
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (hEdges_iff e).mp he
    · intro he'
      have he'_copy := he'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'_copy
      rcases he'_copy with ⟨_, f', hf', hef'⟩
      have hf'_sub : f' ⊆ C_ann := of_decide_eq_true (List.mem_filter.mp hf').2
      have he'_sub : e' ⊆ Finset.univ.image vAnn := by
        rw [hvAnn_img]
        exact hef'.trans hf'_sub
      rcases Finset.subset_image_iff.mp he'_sub with ⟨e, _, rfl⟩
      exact ⟨e, (hEdges_iff e).mpr he', rfl⟩

  have hA17 :
      (C_ann.card : ℤ) - ((surf2Edges C_ann.card F_std).card : ℤ) + (tris_ann.length : ℤ) = 0 := by
    have hcardE : (surf2Edges C_ann.card F_std).card = (surf2Edges N F_ann).card := by
      rw [← hEdges_img, Finset.card_image_of_injective _ (Finset.image_injective hvAnn_inj)]
    have hlenF : tris_ann.length = F_ann.length := by
      calc tris_ann.length
        _ = F_std.length := (List.length_map _).symm
        _ = (F_std.map (fun f => f.image vAnn)).length := (List.length_map _).symm
        _ = F_ann.length := congrArg List.length hFstdMap
    rw [hcardE, hlenF]
    exact hChi

  have hBdryEdges_iff : ∀ e : Finset (Fin C_ann.card),
      e ∈ surf2BdryEdges C_ann.card F_std ↔ e.image vAnn ∈ surf2BdryEdges N F_ann := by
    intro e
    simp only [surf2BdryEdges, Finset.mem_filter]
    refine and_congr (hEdges_iff e) ?_
    have hlen_eq : (F_ann.filter (fun f' => decide (e.image vAnn ⊆ f'))).length =
        (F_std.filter (fun f => decide (e ⊆ f))).length := by
      rw [← hFstdMap, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun f _ => ?_
      exact Bool.decide_congr (Finset.image_subset_image_iff hvAnn_inj)
    rw [hlen_eq]

  
  have hori_nodup : oriTris.Nodup := List.Nodup.of_map pbtcTriFinset hTrisX_nodup
  have hori_finset_inj : ∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris,
      pbtcTriFinset τ₁ = pbtcTriFinset τ₂ → τ₁ = τ₂ :=
    (List.nodup_map_iff_inj_on hori_nodup).mp hTrisX_nodup
  have hori_dist : ∀ τ' ∈ oriTris, τ'.1 ≠ τ'.2.1 ∧ τ'.2.1 ≠ τ'.2.2 ∧ τ'.2.2 ≠ τ'.1 := by
    intro τ' hτ'
    have hf : pbtcTriFinset τ' ∈ trisX := List.mem_map.mpr ⟨τ', hτ', rfl⟩
    have hc3 := hCard3 _ hf
    dsimp only [pbtcTriFinset] at hc3
    exact hCard3_dist τ'.1 τ'.2.1 τ'.2.2 hc3
  have hori_no_opp : ∀ τ' ∈ oriTris, ∀ x y : Fin N,
      pbtcTriHasDirEdge τ' x y = true → pbtcTriHasDirEdge τ' y x = true → False := by
    intro τ' hτ' x y hxy hyx
    obtain ⟨hab, hbc, hca⟩ := hori_dist τ' hτ'
    simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hxy hyx
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hyx with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hab h1.symm
      · exact hca h2.symm
      · exact hbc h1
    · rcases hyx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hca h1
      · exact hbc h1.symm
      · exact hab h2.symm
    · rcases hyx with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc h2.symm
      · exact hab h1
      · exact hca h1.symm

  have hDirIff : ∀ a b : Fin C_ann.card,
      (a, b) ∈ combDirEdges tris_ann ↔
        ∃ τ' ∈ oriTris, pbtcTriHasDirEdge τ' (vAnn a) (vAnn b) = true := by
    intro a b
    simp only [combDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq]
    constructor
    · rintro ⟨τ, hτ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hm : mapTri τ ∈ oriC := by rw [← hTrisMap]; exact List.mem_map_of_mem hτ
        exact ⟨mapTri τ, (List.mem_filter.mp hm).1, by simp [pbtcTriHasDirEdge, mapTri]⟩
      · have hm : mapTri τ ∈ oriC := by rw [← hTrisMap]; exact List.mem_map_of_mem hτ
        exact ⟨mapTri τ, (List.mem_filter.mp hm).1, by simp [pbtcTriHasDirEdge, mapTri]⟩
      · have hm : mapTri τ ∈ oriC := by rw [← hTrisMap]; exact List.mem_map_of_mem hτ
        exact ⟨mapTri τ, (List.mem_filter.mp hm).1, by simp [pbtcTriHasDirEdge, mapTri]⟩
    · rintro ⟨τ', hτ', hdir⟩
      have hva_in : vAnn a ∈ pbtcTriFinset τ' := by
        simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
        rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [pbtcTriFinset, h1]
      have hsub : pbtcTriFinset τ' ⊆ C_ann :=
        hTrap (pbtcTriFinset τ') (List.mem_map.mpr ⟨τ', hτ', rfl⟩)
          ⟨vAnn a, Finset.mem_inter.mpr ⟨hva_in, hvAnn_mem a⟩⟩
      have hτ'_oriC : τ' ∈ oriC :=
        List.mem_filter.mpr ⟨hτ', decide_eq_true hsub⟩
      rw [← hTrisMap, List.mem_map] at hτ'_oriC
      rcases hτ'_oriC with ⟨τ, hτ, rfl⟩
      simp only [pbtcTriHasDirEdge, mapTri, decide_eq_true_eq, hvAnn_inj.eq_iff] at hdir
      exact ⟨τ, hτ, hdir⟩

  have hA12 : (combDirEdges tris_ann).Nodup := by
    have hTrisAnn_nodup : tris_ann.Nodup := by
      have h : oriC.Nodup := hori_nodup.filter _
      rw [← hTrisMap] at h
      exact List.Nodup.of_map _ h
    rw [combDirEdges, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, c⟩ hτ
      obtain ⟨h12, h23, h31⟩ := hA4 (a, b, c) hτ
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, not_or, List.nodup_nil, and_true]
      exact ⟨⟨fun h => h12 h.1, fun h => h31 h.1.symm⟩, fun h => h23 h.1, not_false⟩
    · refine hTrisAnn_nodup.pairwise_of_forall_ne fun τ₁ hτ₁ τ₂ hτ₂ hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      rintro ⟨a, b⟩ hab₁ hab₂
      have hm1 : mapTri τ₁ ∈ oriTris :=
        (List.mem_filter.mp (hTrisMap ▸ List.mem_map_of_mem hτ₁)).1
      have hm2 : mapTri τ₂ ∈ oriTris :=
        (List.mem_filter.mp (hTrisMap ▸ List.mem_map_of_mem hτ₂)).1
      have hd1 : pbtcTriHasDirEdge (mapTri τ₁) (vAnn a) (vAnn b) = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab₁
        rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [pbtcTriHasDirEdge, mapTri]
      have hd2 : pbtcTriHasDirEdge (mapTri τ₂) (vAnn a) (vAnn b) = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab₂
        rcases hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [pbtcTriHasDirEdge, mapTri]
      exact hOri_uniq (mapTri τ₁) hm1 (mapTri τ₂) hm2 (hMapTri_inj.ne hne)
        (vAnn a) (vAnn b) ⟨hd1, hd2⟩

  have hRevStep : ∀ (cyc : List (Fin C_ann.card)), 3 ≤ cyc.length →
      ∀ i : Fin cyc.reverse.length,
      ∃ k : Fin cyc.length,
        cyc.reverse[i.val]'i.isLt =
          (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∧
        cyc.reverse[(i.val + 1) % cyc.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          (cyc[k.val]'k.isLt) := by
    intro cyc h3 i
    have hi_lt : i.val < cyc.length := by simpa only [List.length_reverse] using i.isLt
    by_cases hi : i.val = cyc.length - 1
    · refine ⟨⟨cyc.length - 1, by omega⟩, ?_, ?_⟩
      · simp only [List.getElem_reverse]
        have hm : (cyc.length - 1 + 1) % cyc.length = 0 := by
          rw [show cyc.length - 1 + 1 = cyc.length by omega, Nat.mod_self]
        congr 1
        omega
      · simp only [List.getElem_reverse, List.length_reverse]
        have hm : (i.val + 1) % cyc.length = 0 := by
          rw [show i.val + 1 = cyc.length by omega, Nat.mod_self]
        congr 1
        omega
    · refine ⟨⟨cyc.length - 2 - i.val, by omega⟩, ?_, ?_⟩
      · simp only [List.getElem_reverse]
        have hm : (cyc.length - 2 - i.val + 1) % cyc.length = cyc.length - 1 - i.val := by
          rw [show cyc.length - 2 - i.val + 1 = cyc.length - 1 - i.val by omega,
            Nat.mod_eq_of_lt (by omega)]
        congr 1
        omega
      · simp only [List.getElem_reverse, List.length_reverse]
        have hm : (i.val + 1) % cyc.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        congr 1
        omega

  have hGetMap : ∀ {cyc : List (Fin C_ann.card)} {raw : List (Fin N)}
      (hmap : cyc.map vAnn = raw) (n : ℕ) (hn : n < cyc.length),
      vAnn (cyc[n]'hn) = raw[n]'(by rw [← hmap, List.length_map]; exact hn) := by
    intro cyc raw hmap n hn
    subst hmap
    exact (List.getElem_map vAnn).symm

  let c₀_p : List (Fin C_ann.card) :=
    cyc_p_raw.attach.map (fun ⟨x, hx⟩ => eAnn ⟨x, hSub_p (List.mem_toFinset.mpr hx)⟩)
  have hc0p_map : c₀_p.map vAnn = cyc_p_raw := by
    dsimp only [c₀_p]
    rw [List.map_map]
    have hfun : (vAnn ∘ fun x : {x // x ∈ cyc_p_raw} =>
        eAnn ⟨x.1, hSub_p (List.mem_toFinset.mpr x.2)⟩) = Subtype.val := by
      funext ⟨x, hx⟩
      exact hvAnn_eAnn x _
    rw [hfun]
    exact List.attach_map_subtype_val cyc_p_raw
  have hc0p_len : c₀_p.length = cyc_p_raw.length := by
    rw [← hc0p_map]
    exact (List.length_map _).symm
  have hc0p_nodup : c₀_p.Nodup :=
    List.Nodup.of_map vAnn (hc0p_map.symm ▸ hNodup_p)
  have hc0p_mem : ∀ u : Fin C_ann.card, u ∈ c₀_p ↔ vAnn u ∈ cyc_p_raw := by
    intro u
    rw [← hc0p_map]
    exact ⟨fun hu => List.mem_map_of_mem hu,
      fun hvu => by rcases List.mem_map.mp hvu with ⟨w, hw, hweq⟩; exact hvAnn_inj hweq ▸ hw⟩
  have hc0p_step : ∀ k : Fin c₀_p.length,
      ({vAnn (c₀_p[k.val]'k.isLt),
        vAnn (c₀_p[(k.val + 1) % c₀_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))} :
          Finset (Fin N)) ∈ E_p := by
    intro k
    have hk_raw : k.val < cyc_p_raw.length := hc0p_len ▸ k.isLt
    have h := hStep_p ⟨k.val, hk_raw⟩
    have h1 := hGetMap hc0p_map k.val k.isLt
    have h2 := hGetMap hc0p_map ((k.val + 1) % c₀_p.length)
      (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    rw [h1, h2]
    convert h using 3
    congr 1
    simp [hc0p_len]

  have hEx_p : ∃ cyc_p : List (Fin C_ann.card),
      cyc_p.length = cyc_p_raw.length ∧
      cyc_p.Nodup ∧
      (∀ u : Fin C_ann.card, u ∈ cyc_p ↔ vAnn u ∈ cyc_p_raw) ∧
      (∀ i : Fin cyc_p.length,
        (cyc_p[i.val]'i.isLt,
         cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          combDirEdges tris_ann) ∧
      (∀ i : Fin cyc_p.length,
        ({vAnn (cyc_p[i.val]'i.isLt),
          vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin N)) ∈ E_p) := by
    rcases hCoh_p with hPfwd | hPbwd
    · refine ⟨c₀_p, hc0p_len, hc0p_nodup, hc0p_mem, ?_, hc0p_step⟩
      intro i
      rw [hDirIff]
      have hi_raw : i.val < cyc_p_raw.length := hc0p_len ▸ i.isLt
      obtain ⟨τ', hτ', hdir⟩ := hPfwd ⟨i.val, hi_raw⟩
      refine ⟨τ', hτ', ?_⟩
      rw [hGetMap hc0p_map i.val i.isLt,
        hGetMap hc0p_map ((i.val + 1) % c₀_p.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
      convert hdir using 2
      congr 1
      simp [hc0p_len]
    · refine ⟨c₀_p.reverse, by rw [List.length_reverse, hc0p_len],
        List.nodup_reverse.mpr hc0p_nodup,
        fun u => by rw [List.mem_reverse]; exact hc0p_mem u, ?_, ?_⟩
      · intro i
        obtain ⟨k, hk1, hk2⟩ := hRevStep c₀_p (hc0p_len.symm ▸ hLen_p) i
        rw [hk1, hk2, hDirIff]
        have hk_raw : k.val < cyc_p_raw.length := hc0p_len ▸ k.isLt
        obtain ⟨τ', hτ', hdir⟩ := hPbwd ⟨k.val, hk_raw⟩
        refine ⟨τ', hτ', ?_⟩
        rw [hGetMap hc0p_map ((k.val + 1) % c₀_p.length)
          (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
          hGetMap hc0p_map k.val k.isLt]
        convert hdir using 2
        congr 1
        simp [hc0p_len]
      · intro i
        obtain ⟨k, hk1, hk2⟩ := hRevStep c₀_p (hc0p_len.symm ▸ hLen_p) i
        rw [hk1, hk2, Finset.pair_comm]
        exact hc0p_step k
  obtain ⟨cyc_p, hLen_cp_eq, hNodup_cp, hMem_cp, hDir_cp, hStep_cp⟩ := hEx_p

  let c₀_m : List (Fin C_ann.card) :=
    cyc_m_raw.attach.map (fun ⟨x, hx⟩ => eAnn ⟨x, hSub_m (List.mem_toFinset.mpr hx)⟩)
  have hc0m_map : c₀_m.map vAnn = cyc_m_raw := by
    dsimp only [c₀_m]
    rw [List.map_map]
    have hfun : (vAnn ∘ fun x : {x // x ∈ cyc_m_raw} =>
        eAnn ⟨x.1, hSub_m (List.mem_toFinset.mpr x.2)⟩) = Subtype.val := by
      funext ⟨x, hx⟩
      exact hvAnn_eAnn x _
    rw [hfun]
    exact List.attach_map_subtype_val cyc_m_raw
  have hc0m_len : c₀_m.length = cyc_m_raw.length := by
    rw [← hc0m_map]
    exact (List.length_map _).symm
  have hc0m_nodup : c₀_m.Nodup :=
    List.Nodup.of_map vAnn (hc0m_map.symm ▸ hNodup_m)
  have hc0m_mem : ∀ u : Fin C_ann.card, u ∈ c₀_m ↔ vAnn u ∈ cyc_m_raw := by
    intro u
    rw [← hc0m_map]
    exact ⟨fun hu => List.mem_map_of_mem hu,
      fun hvu => by rcases List.mem_map.mp hvu with ⟨w, hw, hweq⟩; exact hvAnn_inj hweq ▸ hw⟩
  have hc0m_step : ∀ k : Fin c₀_m.length,
      ({vAnn (c₀_m[k.val]'k.isLt),
        vAnn (c₀_m[(k.val + 1) % c₀_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))} :
          Finset (Fin N)) ∈ E_m := by
    intro k
    have hk_raw : k.val < cyc_m_raw.length := hc0m_len ▸ k.isLt
    have h := hStep_m ⟨k.val, hk_raw⟩
    have h1 := hGetMap hc0m_map k.val k.isLt
    have h2 := hGetMap hc0m_map ((k.val + 1) % c₀_m.length)
      (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    rw [h1, h2]
    convert h using 3
    congr 1
    simp [hc0m_len]

  have hEx_m : ∃ cyc_m : List (Fin C_ann.card),
      cyc_m.length = cyc_m_raw.length ∧
      cyc_m.Nodup ∧
      (∀ u : Fin C_ann.card, u ∈ cyc_m ↔ vAnn u ∈ cyc_m_raw) ∧
      (∀ i : Fin cyc_m.length,
        (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
         cyc_m[i.val]'i.isLt) ∈ combDirEdges tris_ann) ∧
      (∀ i : Fin cyc_m.length,
        ({vAnn (cyc_m[i.val]'i.isLt),
          vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin N)) ∈ E_m) := by
    rcases hCoh_m with hMfwd | hMbwd
    · refine ⟨c₀_m.reverse, by rw [List.length_reverse, hc0m_len],
        List.nodup_reverse.mpr hc0m_nodup,
        fun u => by rw [List.mem_reverse]; exact hc0m_mem u, ?_, ?_⟩
      · intro i
        obtain ⟨k, hk1, hk2⟩ := hRevStep c₀_m (hc0m_len.symm ▸ hLen_m) i
        rw [hk1, hk2, hDirIff]
        have hk_raw : k.val < cyc_m_raw.length := hc0m_len ▸ k.isLt
        obtain ⟨τ', hτ', hdir⟩ := hMfwd ⟨k.val, hk_raw⟩
        refine ⟨τ', hτ', ?_⟩
        rw [hGetMap hc0m_map k.val k.isLt,
          hGetMap hc0m_map ((k.val + 1) % c₀_m.length)
            (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))]
        convert hdir using 2
        congr 1
        simp [hc0m_len]
      · intro i
        obtain ⟨k, hk1, hk2⟩ := hRevStep c₀_m (hc0m_len.symm ▸ hLen_m) i
        rw [hk1, hk2, Finset.pair_comm]
        exact hc0m_step k
    · refine ⟨c₀_m, hc0m_len, hc0m_nodup, hc0m_mem, ?_, hc0m_step⟩
      intro i
      rw [hDirIff]
      have hi_raw : i.val < cyc_m_raw.length := hc0m_len ▸ i.isLt
      obtain ⟨τ', hτ', hdir⟩ := hMbwd ⟨i.val, hi_raw⟩
      refine ⟨τ', hτ', ?_⟩
      rw [hGetMap hc0m_map ((i.val + 1) % c₀_m.length)
        (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
        hGetMap hc0m_map i.val i.isLt]
      convert hdir using 2
      congr 1
      simp [hc0m_len]
  obtain ⟨cyc_m, hLen_cm_eq, hNodup_cm, hMem_cm, hDir_cm, hStep_cm⟩ := hEx_m

  have hA7 : 3 ≤ cyc_m.length := hLen_cm_eq.symm ▸ hLen_m
  have hA8 : 3 ≤ cyc_p.length := hLen_cp_eq.symm ▸ hLen_p
  have hA11 : ∀ u ∈ cyc_m, u ∉ cyc_p := by
    intro u hum hup
    exact Finset.disjoint_left.mp hDisj_mp
      (List.mem_toFinset.mpr ((hMem_cm u).mp hum))
      (List.mem_toFinset.mpr ((hMem_cp u).mp hup))

  have hStepImgEq : ∀ (cyc : List (Fin C_ann.card)) (E_side : Finset (Finset (Fin N))),
      3 ≤ cyc.length →
      cyc.Nodup →
      (∀ i : Fin cyc.length,
        ({vAnn (cyc[i.val]'i.isLt),
          vAnn (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin N)) ∈ E_side) →
      E_side.card = cyc.length →
      Finset.univ.image (fun i : Fin cyc.length =>
        ({vAnn (cyc[i.val]'i.isLt),
          vAnn (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin N))) = E_side := by
    intro cyc E_side h3 hnd hmem hcard
    have hinj : Function.Injective (fun i : Fin cyc.length =>
        ({vAnn (cyc[i.val]'i.isLt),
          vAnn (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
            Finset (Fin N))) := by
      intro i j hij
      dsimp only at hij
      have hm1 : vAnn (cyc[i.val]'i.isLt) ∈
          ({vAnn (cyc[j.val]'j.isLt),
            vAnn (cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))} :
              Finset (Fin N)) := by
        rw [← hij]; simp
      have hm2 : vAnn (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          ({vAnn (cyc[j.val]'j.isLt),
            vAnn (cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))} :
              Finset (Fin N)) := by
        rw [← hij]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, hvAnn_inj.eq_iff,
        List.Nodup.getElem_inj_iff hnd] at hm1 hm2
      by_cases hi : i.val + 1 < cyc.length <;> by_cases hj : j.val + 1 < cyc.length
      · rw [Nat.mod_eq_of_lt hi] at hm2
        rw [Nat.mod_eq_of_lt hj] at hm1 hm2
        exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt hi] at hm2
        rw [show j.val + 1 = cyc.length by omega, Nat.mod_self] at hm1 hm2
        exact Fin.ext (by omega)
      · rw [show i.val + 1 = cyc.length by omega, Nat.mod_self] at hm2
        rw [Nat.mod_eq_of_lt hj] at hm1 hm2
        exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hmem i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]

  have hImg_Ep : Finset.univ.image (fun i : Fin cyc_p.length =>
      ({vAnn (cyc_p[i.val]'i.isLt),
        vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
          Finset (Fin N))) = E_p :=
    hStepImgEq cyc_p E_p hA8 hNodup_cp hStep_cp (hCard_Ep.trans hLen_cp_eq.symm)
  have hImg_Em : Finset.univ.image (fun i : Fin cyc_m.length =>
      ({vAnn (cyc_m[i.val]'i.isLt),
        vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
          Finset (Fin N))) = E_m :=
    hStepImgEq cyc_m E_m hA7 hNodup_cm hStep_cm (hCard_Em.trans hLen_cm_eq.symm)

  let bdryDir : List (Fin C_ann.card × Fin C_ann.card) :=
    cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap

  have hBdry_mem_props : ∀ d ∈ bdryDir,
      d ∈ combDirEdges tris_ann ∧ ({vAnn d.1, vAnn d.2} : Finset (Fin N)) ∈ E_m ∪ E_p := by
    intro d hd
    rcases List.mem_append.mp hd with hdp | hdm
    · simp only [cut2eCycleDirEdges, List.mem_map, List.mem_finRange, true_and] at hdp
      rcases hdp with ⟨i, rfl⟩
      exact ⟨hDir_cp i, Finset.mem_union_right _ (hStep_cp i)⟩
    · simp only [cut2eCycleDirEdges, List.mem_map, List.mem_finRange, true_and] at hdm
      rcases hdm with ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only [Prod.swap]
      rw [Finset.pair_comm]
      exact ⟨hDir_cm i, Finset.mem_union_left _ (hStep_cm i)⟩

  have hBdry_undir_iff : ∀ e : Finset (Fin C_ann.card),
      e.image vAnn ∈ E_m ∪ E_p ↔ ∃ d ∈ bdryDir, e = {d.1, d.2} := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_union.mp he with hem | hep
      · rw [← hImg_Em, Finset.mem_image] at hem
        rcases hem with ⟨i, _, hi_eq⟩
        let d : Fin C_ann.card × Fin C_ann.card :=
          (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
           cyc_m[i.val]'i.isLt)
        have hd_mem : d ∈ bdryDir := by
          refine List.mem_append_right _ ?_
          simp only [cut2eCycleDirEdges, List.mem_map, List.mem_finRange, true_and]
          exact ⟨(cyc_m[i.val]'i.isLt,
            cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))),
            ⟨i, rfl⟩, rfl⟩
        have he_eq : e = {d.1, d.2} := by
          apply Finset.image_injective hvAnn_inj
          simp only [d, Finset.image_insert, Finset.image_singleton]
          exact hi_eq.symm.trans (Finset.pair_comm _ _)
        exact ⟨d, hd_mem, he_eq⟩
      · rw [← hImg_Ep, Finset.mem_image] at hep
        rcases hep with ⟨i, _, hi_eq⟩
        let d : Fin C_ann.card × Fin C_ann.card :=
          (cyc_p[i.val]'i.isLt,
           cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        have hd_mem : d ∈ bdryDir := by
          refine List.mem_append_left _ ?_
          simp only [cut2eCycleDirEdges, List.mem_map, List.mem_finRange, true_and]
          exact ⟨i, rfl⟩
        have he_eq : e = {d.1, d.2} := by
          apply Finset.image_injective hvAnn_inj
          simpa only [d, Finset.image_insert, Finset.image_singleton] using hi_eq.symm
        exact ⟨d, hd_mem, he_eq⟩
    · rintro ⟨d, hd, rfl⟩
      simpa only [Finset.image_insert, Finset.image_singleton] using (hBdry_mem_props d hd).2

  have hA15 : ∀ e : Finset (Fin C_ann.card),
      e ∈ surf2BdryEdges C_ann.card F_std ↔ ∃ d ∈ bdryDir, e = {d.1, d.2} := by
    intro e
    rw [hBdryEdges_iff e, hBdry_Fann]
    exact hBdry_undir_iff e

  have hA13 : ∀ e ∈ bdryDir,
      e ∈ combDirEdges tris_ann ∧ (e.2, e.1) ∉ combDirEdges tris_ann := by
    intro e he
    obtain ⟨he_dir, he_bdry⟩ := hBdry_mem_props e he
    refine ⟨he_dir, fun hrev => ?_⟩
    rw [← hBdry_X] at he_bdry
    have hlen1 : (trisX.filter (fun f => decide (({vAnn e.1, vAnn e.2} : Finset (Fin N)) ⊆ f))).length = 1 :=
      (Finset.mem_filter.mp he_bdry).2
    obtain ⟨τ₁, hτ₁, hd₁⟩ := (hDirIff e.1 e.2).mp he_dir
    obtain ⟨τ₂, hτ₂, hd₂⟩ := (hDirIff e.2 e.1).mp hrev
    have hne_τ : τ₁ ≠ τ₂ := fun h => hori_no_opp τ₁ hτ₁ (vAnn e.1) (vAnn e.2) hd₁ (h ▸ hd₂)
    have hne_f : pbtcTriFinset τ₁ ≠ pbtcTriFinset τ₂ :=
      fun h => hne_τ (hori_finset_inj τ₁ hτ₁ τ₂ hτ₂ h)
    have hsub₁ : ({vAnn e.1, vAnn e.2} : Finset (Fin N)) ⊆ pbtcTriFinset τ₁ := by
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hd₁
      rcases hd₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx;
         rcases hx with rfl | rfl <;> simp [pbtcTriFinset, h1, h2])
    have hsub₂ : ({vAnn e.1, vAnn e.2} : Finset (Fin N)) ⊆ pbtcTriFinset τ₂ := by
      simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hd₂
      rcases hd₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx;
         rcases hx with rfl | rfl <;> simp [pbtcTriFinset, h1, h2])
    have hm₁ : pbtcTriFinset τ₁ ∈
        trisX.filter (fun f => decide (({vAnn e.1, vAnn e.2} : Finset (Fin N)) ⊆ f)) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩, decide_eq_true hsub₁⟩
    have hm₂ : pbtcTriFinset τ₂ ∈
        trisX.filter (fun f => decide (({vAnn e.1, vAnn e.2} : Finset (Fin N)) ⊆ f)) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩, decide_eq_true hsub₂⟩
    rcases List.length_eq_one_iff.mp hlen1 with ⟨g, hg⟩
    rw [hg, List.mem_singleton] at hm₁ hm₂
    exact hne_f (hm₁.trans hm₂.symm)

  have hA14 : ∀ e ∈ combDirEdges tris_ann,
      (e.2, e.1) ∈ combDirEdges tris_ann ↔ e ∉ bdryDir := by
    rintro ⟨a, b⟩ hab
    constructor
    · intro hba hb
      exact (hA13 (a, b) hb).2 hba
    · intro hnb
      have hab_ne : a ≠ b := by
        simp only [combDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hab
        rcases hab with ⟨τ, hτ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (hA4 τ hτ).1
        · exact (hA4 τ hτ).2.1
        · exact (hA4 τ hτ).2.2
      obtain ⟨τ', hτ', hdir⟩ := (hDirIff a b).mp hab
      let e' : Finset (Fin N) := {vAnn a, vAnn b}
      have he'_sub : e' ⊆ pbtcTriFinset τ' := by
        simp only [pbtcTriHasDirEdge, decide_eq_true_eq] at hdir
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (intro x hx; simp only [e', Finset.mem_insert, Finset.mem_singleton] at hx;
           rcases hx with rfl | rfl <;> simp [pbtcTriFinset, h1, h2])
      have he'_surf : e' ∈ surf2Edges N trisX := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.card_pair (hvAnn_inj.ne hab_ne),
          pbtcTriFinset τ', List.mem_map.mpr ⟨τ', hτ', rfl⟩, he'_sub⟩
      by_cases hbX : e' ∈ surf2BdryEdges N trisX
      · exfalso
        rw [hBdry_X] at hbX
        have he_img : ({a, b} : Finset (Fin C_ann.card)).image vAnn ∈ E_m ∪ E_p := by
          simpa only [e', Finset.image_insert, Finset.image_singleton] using hbX
        obtain ⟨d, hd, hpair⟩ := (hBdry_undir_iff {a, b}).mp he_img
        have ha_mem : a = d.1 ∨ a = d.2 := by
          have : a ∈ ({d.1, d.2} : Finset (Fin C_ann.card)) := hpair ▸ (by simp)
          simpa using this
        have hb_mem : b = d.1 ∨ b = d.2 := by
          have : b ∈ ({d.1, d.2} : Finset (Fin C_ann.card)) := hpair ▸ (by simp)
          simpa using this
        rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2
        · exact hab_ne (ha1.trans hb1.symm)
        · exact hnb (by rw [ha1, hb2]; exact hd)
        · have hrev_in : (d.2, d.1) ∈ combDirEdges tris_ann := by
            rwa [← ha2, ← hb1]
          exact (hA13 d hd).2 hrev_in
        · exact hab_ne (ha2.trans hb2.symm)
      · obtain ⟨τ₂, hτ₂, hdir₂⟩ := hOri_int e' he'_surf hbX (vAnn b) (by simp [e'])
          (vAnn a) (by simp [e']) (hvAnn_inj.ne hab_ne.symm)
        exact (hDirIff b a).mpr ⟨τ₂, hτ₂, hdir₂⟩

  have hA16 : ∀ v : Fin C_ann.card,
      let lkEdges := (F_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((v ∈ cyc_m ∨ v ∈ cyc_p) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((v ∉ cyc_m ∧ v ∉ cyc_p) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v lkEdges lkVerts
    let lkEdges_X := (trisX.filter (fun f => decide (vAnn v ∈ f))).map (fun f => f \ {vAnn v})
    let lkVerts_X := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_X, u ∈ s)
    have hFlt_X_eq : trisX.filter (fun f => decide (vAnn v ∈ f)) =
        F_ann.filter (fun f => decide (vAnn v ∈ f)) := by
      dsimp only [F_ann]
      rw [List.filter_filter]
      refine List.filter_congr fun f hf => ?_
      by_cases hvf : vAnn v ∈ f
      · have hsub : f ⊆ C_ann := hTrap f hf ⟨vAnn v, Finset.mem_inter.mpr ⟨hvf, hvAnn_mem v⟩⟩
        simp [hvf, hsub]
      · simp [hvf]
    have hImgSdiff : ∀ f : Finset (Fin C_ann.card),
        (f.image vAnn) \ {vAnn v} = (f \ {v}).image vAnn := by
      intro f
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hne⟩
        exact ⟨a, ⟨ha, fun hav => hne (hav ▸ rfl)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hvAnn_inj.ne hne⟩
    have hLkEdges_eq : lkEdges_X = lkEdges.map (fun s => s.image vAnn) := by
      dsimp only [lkEdges_X, lkEdges]
      rw [hFlt_X_eq, ← hFstdMap, List.filter_map]
      have hflt_std : F_std.filter ((fun f' => decide (vAnn v ∈ f')) ∘ fun f => f.image vAnn) =
          F_std.filter (fun f => decide (v ∈ f)) := by
        refine List.filter_congr fun f _ => ?_
        exact Bool.decide_congr hvAnn_inj.mem_finset_image
      rw [hflt_std, List.map_map, List.map_map]
      refine List.map_congr_left fun f _ => ?_
      exact hImgSdiff f
    have hLkVerts_eq : lkVerts.image vAnn = lkVerts_X := by
      ext u'
      simp only [lkVerts, lkVerts_X, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, ⟨s, hs, hus⟩, rfl⟩
        rw [hLkEdges_eq]
        exact ⟨s.image vAnn, List.mem_map.mpr ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hus⟩
      · rintro ⟨s', hs', hu's'⟩
        rw [hLkEdges_eq, List.mem_map] at hs'
        rcases hs' with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hu's' with ⟨u, hus, rfl⟩
        exact ⟨u, ⟨s, hs, hus⟩, rfl⟩
    have hDeg_eq : ∀ u : Fin C_ann.card,
        (lkEdges_X.filter (fun s' => decide (vAnn u ∈ s'))).length =
          (lkEdges.filter (fun s => decide (u ∈ s))).length := by
      intro u
      rw [hLkEdges_eq, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun s _ => ?_
      exact Bool.decide_congr hvAnn_inj.mem_finset_image
    have hBdryV_iff : (v ∈ cyc_m ∨ v ∈ cyc_p) ↔ (∃ e ∈ surf2BdryEdges N trisX, vAnn v ∈ e) := by
      rw [hMem_cm v, hMem_cp v, hMem_m (vAnn v), hMem_p (vAnn v), hBdry_X]
      constructor
      · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
        · exact ⟨e, Finset.mem_union_left _ he, hv⟩
        · exact ⟨e, Finset.mem_union_right _ he, hv⟩
      · rintro ⟨e, he, hv⟩
        rcases Finset.mem_union.mp he with hem | hep
        · exact Or.inl ⟨e, hem, hv⟩
        · exact Or.inr ⟨e, hep, hv⟩
    obtain ⟨hConn_X, hBdry_X_lk, hInt_X_lk⟩ := hLink (vAnn v) (hvAnn_mem v)
    refine ⟨?_, ?_, ?_⟩
    · apply hPullConn
      rwa [hLkVerts_eq, ← hLkEdges_eq]
    · intro hmp
      obtain ⟨hcard2, hdeg12⟩ := hBdry_X_lk (hBdryV_iff.mp hmp)
      have hDeg1_img :
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).image vAnn =
            lkVerts_X.filter (fun u' => (lkEdges_X.filter (fun s' => decide (u' ∈ s'))).length = 1) := by
        ext u'
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨hu, hd1⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [← hLkVerts_eq]; exact Finset.mem_image_of_mem _ hu
          · rw [hDeg_eq u]; exact hd1
        · rintro ⟨hu', hd1'⟩
          rw [← hLkVerts_eq, Finset.mem_image] at hu'
          rcases hu' with ⟨u, hu, rfl⟩
          rw [hDeg_eq u] at hd1'
          exact ⟨u, ⟨hu, hd1'⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← Finset.card_image_of_injective _ hvAnn_inj, hDeg1_img]
        exact hcard2
      · intro u hu
        have hu' : vAnn u ∈ lkVerts_X := hLkVerts_eq ▸ Finset.mem_image_of_mem _ hu
        have h12 : (lkEdges_X.filter (fun s => decide (vAnn u ∈ s))).length = 1 ∨
            (lkEdges_X.filter (fun s => decide (vAnn u ∈ s))).length = 2 :=
          hdeg12 (vAnn u) hu'
        rwa [hDeg_eq u] at h12
    · rintro ⟨hnm, hnp⟩ u hu
      have hnot_b : ¬ ∃ e ∈ surf2BdryEdges N trisX, vAnn v ∈ e :=
        fun hb => (hBdryV_iff.mpr hb).elim hnm hnp
      have hu' : vAnn u ∈ lkVerts_X := hLkVerts_eq ▸ Finset.mem_image_of_mem _ hu
      have h2 : (lkEdges_X.filter (fun s => decide (vAnn u ∈ s))).length = 2 :=
        hInt_X_lk hnot_b (vAnn u) hu'
      rwa [hDeg_eq u] at h2

  have hOriAnn : IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p :=
    ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hNodup_cm, hNodup_cp, hA11,
      hA12, hA13, hA14, hA15, hA16, hA17⟩

  
  have hO7 :
      (∑ i : Fin cyc_m.length,
        δ (vAnn (cyc_m[i.val]'i.isLt))
          (vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) =
      (∑ i : Fin cyc_p.length,
        δ (vAnn (cyc_p[i.val]'i.isLt))
          (vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) := by
    classical
    let δ' : Fin C_ann.card → Fin C_ann.card → ℝ := fun a b => δ (vAnn a) (vAnn b)
    have hSkew' : ∀ a b : Fin C_ann.card, δ' b a = - δ' a b :=
      fun a b => hSkew (vAnn a) (vAnn b)
    have hCocyc' : ∀ τ ∈ tris_ann, δ' τ.1 τ.2.1 + δ' τ.2.1 τ.2.2 + δ' τ.2.2 τ.1 = 0 := by
      intro τ hτ
      have hm : mapTri τ ∈ oriTris :=
        (List.mem_filter.mp (hTrisMap ▸ List.mem_map_of_mem hτ)).1
      exact hCocyc (mapTri τ) hm
    have hListSum0 : ∀ (L : List (CombTri C_ann.card)),
        (∀ τ ∈ L, δ' τ.1 τ.2.1 + δ' τ.2.1 τ.2.2 + δ' τ.2.2 τ.1 = 0) →
        ((combDirEdges L).map (fun e => δ' e.1 e.2)).sum = 0 := by
      intro L hL
      induction L with
      | nil => simp [combDirEdges]
      | cons τ rest ih =>
        have hτ0 := hL τ List.mem_cons_self
        have hrest := ih (fun σ hσ => hL σ (List.mem_cons_of_mem _ hσ))
        simp only [combDirEdges, List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have htri : δ' τ.1 τ.2.1 + (δ' τ.2.1 τ.2.2 + δ' τ.2.2 τ.1) = 0 := by linarith
        change (δ' τ.1 τ.2.1 + (δ' τ.2.1 τ.2.2 + δ' τ.2.2 τ.1)) +
          ((combDirEdges rest).map (fun e => δ' e.1 e.2)).sum = 0
        rw [htri, hrest, add_zero]
    let D : Finset (Fin C_ann.card × Fin C_ann.card) := (combDirEdges tris_ann).toFinset
    have hSumD : ∑ e ∈ D, δ' e.1 e.2 = 0 := by
      dsimp only [D]
      rw [List.sum_toFinset (fun e => δ' e.1 e.2) hA12]
      exact hListSum0 tris_ann hCocyc'
    let D_sym := D.filter (fun e => (e.2, e.1) ∈ D)
    let D_asym := D.filter (fun e => (e.2, e.1) ∉ D)
    have hSplitD : (∑ e ∈ D_sym, δ' e.1 e.2) + (∑ e ∈ D_asym, δ' e.1 e.2) = 0 := by
      dsimp only [D_sym, D_asym]
      rw [Finset.sum_filter_add_sum_filter_not D (fun e => (e.2, e.1) ∈ D) (fun e => δ' e.1 e.2)]
      exact hSumD
    have hSym0 : ∑ e ∈ D_sym, δ' e.1 e.2 = 0 := by
      have hswap : ∑ e ∈ D_sym, δ' e.1 e.2 = ∑ e ∈ D_sym, (- δ' e.1 e.2) := by
        refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heD, hrevD⟩
          exact Finset.mem_filter.mpr ⟨hrevD, heD⟩
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heD, hrevD⟩
          exact Finset.mem_filter.mpr ⟨hrevD, heD⟩
        · intro e _; exact Prod.swap_swap e
        · intro e _; exact Prod.swap_swap e
        · intro e _
          dsimp only [Prod.swap]
          exact hSkew' e.2 e.1
      rw [Finset.sum_neg_distrib] at hswap
      linarith
    have hAsym0 : ∑ e ∈ D_asym, δ' e.1 e.2 = 0 := by linarith
    have hAsym_eq : D_asym = bdryDir.toFinset := by
      ext e
      simp only [D_asym, D, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨he_in, he_nrev⟩
        by_contra hnb
        exact he_nrev ((hA14 e he_in).mpr hnb)
      · intro hb
        exact hA13 e hb
    have hCycDirNodup : ∀ (cyc : List (Fin C_ann.card)),
        cyc.Nodup → (cut2eCycleDirEdges cyc).Nodup := by
      intro cyc hnd
      dsimp only [cut2eCycleDirEdges]
      refine List.Nodup.map ?_ (List.nodup_finRange cyc.length)
      intro i j hij
      dsimp only at hij
      have h1 : cyc[i.val]'i.isLt = cyc[j.val]'j.isLt := (Prod.mk.inj hij).1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
    have hBdryNodup : bdryDir.Nodup := by
      dsimp only [bdryDir]
      rw [List.nodup_append]
      refine ⟨hCycDirNodup cyc_p hNodup_cp,
        (hCycDirNodup cyc_m hNodup_cm).map Prod.swap_injective, ?_⟩
      intro e₁ hep e₂ hem heq
      subst heq
      rcases List.mem_map.mp hep with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hem with ⟨p, hp, hswap_eq⟩
      rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
      have hv_eq : cyc_m[(j.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          cyc_p[i.val]'i.isLt := (Prod.mk.inj hswap_eq).1
      exact hA11 _ (hv_eq ▸ List.getElem_mem _) (List.getElem_mem _)
    rw [hAsym_eq, List.sum_toFinset (fun e => δ' e.1 e.2) hBdryNodup] at hAsym0
    dsimp only [bdryDir] at hAsym0
    rw [List.map_append, List.sum_append] at hAsym0
    have hSumP : ((cut2eCycleDirEdges cyc_p).map (fun e => δ' e.1 e.2)).sum =
        ∑ i : Fin cyc_p.length,
          δ' (cyc_p[i.val]'i.isLt)
            (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      dsimp only [cut2eCycleDirEdges]
      rw [List.map_map, ← Fin.sum_univ_def]
      rfl
    have hSumM : (((cut2eCycleDirEdges cyc_m).map Prod.swap).map (fun e => δ' e.1 e.2)).sum =
        - ∑ i : Fin cyc_m.length,
            δ' (cyc_m[i.val]'i.isLt)
              (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      dsimp only [cut2eCycleDirEdges]
      rw [List.map_map, List.map_map, ← Fin.sum_univ_def]
      have hneg :
          (∑ i : Fin cyc_m.length,
            δ' (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (cyc_m[i.val]'i.isLt)) =
          ∑ i : Fin cyc_m.length,
            (- δ' (cyc_m[i.val]'i.isLt)
              (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact hSkew' _ _
      rw [Finset.sum_neg_distrib] at hneg
      exact hneg
    rw [hSumP, hSumM] at hAsym0
    dsimp only [δ'] at hAsym0
    linarith

  exact ⟨tris_ann, cyc_m, cyc_p, hOriAnn, hO2, hMem_cm, hMem_cp, hStep_cm, hStep_cp, hO7⟩


theorem cut2e_addcircle_inj_cycle_unit_winding_and_lift : (∀ (K : ZHCombMan3) (y₂ : (Fin K.n → ℝ) → AddCircle (1 : ℝ)) (δ : Fin K.n → Fin K.n → ℝ),
      (∀ t ∈ K.tets, ∃ m_t : R3 →ᵃ[ℝ] ℝ,
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t u - m_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3, y₂ (zhStdTetEmbed K.n t u) = QuotientAddGroup.mk (m_t u))) →
      ∀ u v : Fin K.n,
        (∃ t ∈ K.tets, u ∈ zhTetFinset t ∧ v ∈ zhTetFinset t) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          y₂ ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ)) =
            y₂ (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * δ u v)) →
        |δ u v| < 1 / 8) ∧
    (∀ (N nV : ℕ) (vEmb : Fin nV → Fin N) (cyc : List (Fin nV))
      (B : Set (Fin N → ℝ)) (y₂ : (Fin N → ℝ) → AddCircle (1 : ℝ)) (δ : Fin N → Fin N → ℝ),
      Function.Injective vEmb →
      3 ≤ cyc.length →
      cyc.Nodup →
      Set.InjOn y₂ B →
      (∀ k : Fin cyc.length,
        let u := vEmb (cyc[k.val]'k.isLt)
        let v := vEmb (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        simplexCarrier N {u, v} ⊆ B ∧
        |δ u v| < 1 / 8 ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          y₂ ((1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ)) =
            y₂ (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (α * δ u v)) →
      let Δ : ℝ := ∑ k : Fin cyc.length,
        δ (vEmb (cyc[k.val]'k.isLt))
          (vEmb (cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))
      (Δ = 1 ∨ Δ = -1) ∧
      ∀ s₂ : ℝ, s₂ = Δ →
        ∃ z : Fin (cyc.length + 1) → ℝ,
          z (Fin.last cyc.length) = z 0 + 1 ∧
          ∀ i : Fin cyc.length,
            z i.castSucc < z i.succ ∧
            z i.succ - z i.castSucc < 1 / 8 ∧
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              let w := (1 - α) • Pi.single (vEmb (cyc[i.val]'i.isLt)) (1 : ℝ) +
                       α • Pi.single (vEmb (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) (1 : ℝ)
              y₂ w = QuotientAddGroup.mk (s₂ * ((1 - α) * z i.castSucc + α * z i.succ))) :=
by
  constructor
  · intro K y₂ δ hm_ex u v ⟨t, ht, hu, hv⟩ hSeg
    let u_std : Fin 4 → R3 :=
      ![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
        BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1]
    let tetVert : Fin 4 → Fin K.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have hu_std : ∀ j : Fin 4, u_std j ∈ stdTetSet3 := by
      intro j
      fin_cases j <;>
        change 0 ≤ (u_std _) 0 ∧ 0 ≤ (u_std _) 1 ∧ 0 ≤ (u_std _) 2 ∧
          (u_std _) 0 + (u_std _) 1 + (u_std _) 2 ≤ 1 <;>
        simp [u_std, BraidClosure.mkR3]
    have hStdTet_conv : ∀ {p q : R3} {s : ℝ},
        p ∈ stdTetSet3 → q ∈ stdTetSet3 → s ∈ Set.Icc (0 : ℝ) 1 →
        (1 - s) • p + s • q ∈ stdTetSet3 := by
      rintro p q s ⟨hp0, hp1, hp2, hpsum⟩ ⟨hq0, hq1, hq2, hqsum⟩ ⟨hs0, hs1⟩
      have h1s : 0 ≤ 1 - s := by linarith
      change 0 ≤ ((1 - s) • p + s • q) 0 ∧ 0 ≤ ((1 - s) • p + s • q) 1 ∧
        0 ≤ ((1 - s) • p + s • q) 2 ∧
        ((1 - s) • p + s • q) 0 + ((1 - s) • p + s • q) 1 + ((1 - s) • p + s • q) 2 ≤ 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hEmbed_std : ∀ j : Fin 4,
        zhStdTetEmbed K.n t (u_std j) = Pi.single (tetVert j) (1 : ℝ) := by
      intro j
      ext w
      fin_cases j <;> simp [zhStdTetEmbed, zhTetBaryComb, u_std, tetVert, BraidClosure.mkR3]
    have hEmbed_conv : ∀ (p q : R3) (s : ℝ),
        zhStdTetEmbed K.n t ((1 - s) • p + s • q) =
          (1 - s) • zhStdTetEmbed K.n t p + s • zhStdTetEmbed K.n t q := by
      intro p q s
      ext w
      simp [zhStdTetEmbed, zhTetBaryComb, PiLp.add_apply, PiLp.smul_apply]
      ring
    have hMem_tet : ∀ x : Fin K.n, x ∈ zhTetFinset t → ∃ j : Fin 4, tetVert j = x := by
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨m_t, hbd, heq⟩ := hm_ex t ht
    obtain ⟨i, hi⟩ := hMem_tet u hu
    obtain ⟨j, hj⟩ := hMem_tet v hv
    let d_aff : ℝ := m_t (u_std j) - m_t (u_std i)
    have hd_aff_lt : |d_aff| < 1 / 8 := hbd (u_std j) (hu_std j) (u_std i) (hu_std i)
    have h_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ((s * (δ u v - d_aff) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      intro s hs
      let p : R3 := (1 - s) • u_std i + s • u_std j
      have hp_mem : p ∈ stdTetSet3 := hStdTet_conv (hu_std i) (hu_std j) hs
      have hp_emb : zhStdTetEmbed K.n t p =
          (1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ) := by
        dsimp only [p]
        rw [hEmbed_conv, hEmbed_std, hEmbed_std, hi, hj]
      have hp_aff : m_t p = m_t (u_std i) + s * d_aff := by
        have hcomb : m_t p = (1 - s) • m_t (u_std i) + s • m_t (u_std j) :=
          Convex.combo_affine_apply (by ring)
        simp only [smul_eq_mul] at hcomb
        rw [hcomb]
        dsimp only [d_aff]
        ring
      have h_eq_aff : y₂ ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ)) =
          y₂ (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * d_aff) := by
        calc y₂ ((1 - s) • Pi.single u (1 : ℝ) + s • Pi.single v (1 : ℝ))
            = y₂ (zhStdTetEmbed K.n t p) := by rw [hp_emb]
          _ = QuotientAddGroup.mk (m_t p) := heq p hp_mem
          _ = QuotientAddGroup.mk (m_t (u_std i) + s * d_aff) := by rw [hp_aff]
          _ = QuotientAddGroup.mk (m_t (u_std i)) + QuotientAddGroup.mk (s * d_aff) := by
              rw [QuotientAddGroup.mk_add]
          _ = y₂ (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (s * d_aff) := by
              rw [← heq (u_std i) (hu_std i), hEmbed_std, hi]
      have h_mk_eq : (QuotientAddGroup.mk (s * δ u v) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (s * d_aff) :=
        add_left_cancel ((hSeg s hs).symm.trans h_eq_aff)
      have h_sub : s * (δ u v - d_aff) = s * δ u v - s * d_aff := by ring
      change (QuotientAddGroup.mk (s * (δ u v - d_aff)) : AddCircle (1 : ℝ)) = 0
      rw [h_sub, QuotientAddGroup.mk_sub, h_mk_eq, sub_self]
    have h1_zero := h_zero 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at h1_zero
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1_zero
    rw [zsmul_one] at hk
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · exfalso
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      let s₀ : ℝ := 1 / (-2 * (k : ℝ))
      have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [s₀]
        refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (h_zero s₀ hs₀_mem)
      rw [zsmul_one, ← hk] at hn
      have hn_val : (n : ℝ) = -(1 / 2) := by
        rw [hn]
        dsimp only [s₀]
        field_simp
      have h2n : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h2n_int : 2 * n = -1 := Int.cast_injective h2n
      omega
    · rw [Int.cast_zero] at hk
      have hδ_eq : δ u v = d_aff := by linarith
      rw [hδ_eq]
      exact hd_aff_lt
    · exfalso
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      let s₀ : ℝ := 1 / (2 * (k : ℝ))
      have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [s₀]
        refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (h_zero s₀ hs₀_mem)
      rw [zsmul_one, ← hk] at hn
      have hn_val : (n : ℝ) = 1 / 2 := by
        rw [hn]
        dsimp only [s₀]
        field_simp
      have h2n : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h2n_int : 2 * n = 1 := Int.cast_injective h2n
      omega
  · intro N nV vEmb cyc B y₂ δ hvEmb hLen hNodup hInjB hEdges Δ
    let L : ℕ := cyc.length
    have hL_pos : 0 < L := by dsimp only [L]; omega
    let uMod (m : ℕ) : Fin N := vEmb (cyc[m % L]'(Nat.mod_lt m hL_pos))
    let d_step (k : Fin L) : ℝ :=
      δ (vEmb (cyc[k.val]'k.isLt))
        (vEmb (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))
    have hΔ_def : Δ = ∑ k : Fin L, d_step k := rfl
    have hSeg_eval : ∀ (u v i : Fin N) (α : ℝ),
        ((1 - α) • (Pi.single u (1 : ℝ) : Fin N → ℝ) +
          α • (Pi.single v (1 : ℝ) : Fin N → ℝ)) i =
          (if i = u then 1 - α else 0) + (if i = v then α else 0) := by
      intro u v i α
      by_cases hiu : i = u <;> by_cases hiv : i = v <;> simp [Pi.single_apply, hiu, hiv]
    have hSegMem : ∀ (u v : Fin N) {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
        (1 - α) • (Pi.single u (1 : ℝ) : Fin N → ℝ) +
          α • (Pi.single v (1 : ℝ) : Fin N → ℝ) ∈ simplexCarrier N {u, v} := by
      rintro u v α ⟨hα0, hα1⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hSeg_eval]
        split_ifs <;> linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Fintype.sum_pi_single']
        ring
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hSeg_eval]
        simp only [hi.1, hi.2, ↓reduceIte, add_zero]
    have hSingleL : ∀ u v : Fin N, Pi.single u (1 : ℝ) ∈ simplexCarrier N {u, v} := by
      intro u v
      have h0 := hSegMem u v ⟨le_rfl, zero_le_one⟩
      rwa [sub_zero, one_smul, zero_smul, add_zero] at h0
    have hSingleR : ∀ u v : Fin N, Pi.single v (1 : ℝ) ∈ simplexCarrier N {u, v} := by
      intro u v
      have h1 := hSegMem u v ⟨zero_le_one, le_rfl⟩
      rwa [sub_self, zero_smul, one_smul, zero_add] at h1
    have huMod_lt : ∀ (m : ℕ) (hm : m < L), uMod m = vEmb (cyc[m]'hm) := by
      intro m hm
      dsimp only [uMod]
      congr 2
      exact Nat.mod_eq_of_lt hm
    have hu_inj : ∀ {i j : ℕ}, i < L → j < L → uMod i = uMod j → i = j := by
      intro i j hi hj hEq
      rw [huMod_lt i hi, huMod_lt j hj] at hEq
      exact hNodup.getElem_inj_iff.mp (hvEmb hEq)
    have hMod1_ne : ∀ {k : ℕ}, k < L → (k + 1) % L ≠ k := by
      intro k hk
      have hLen' : 3 ≤ L := hLen
      by_cases h1 : k + 1 < L
      · rw [Nat.mod_eq_of_lt h1]; omega
      · rw [show k + 1 = L by omega, Nat.mod_self]; omega
    have hMod2_ne : ∀ {k : ℕ}, k < L → ((k + 1) % L + 1) % L ≠ k := by
      intro k hk
      have hLen' : 3 ≤ L := hLen
      by_cases h1 : k + 1 < L
      · rw [Nat.mod_eq_of_lt h1]
        by_cases h2 : k + 2 < L
        · rw [Nat.mod_eq_of_lt h2]; omega
        · rw [show k + 1 + 1 = L by omega, Nat.mod_self]; omega
      · rw [show k + 1 = L by omega, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (show 1 < L by omega)]
        omega
    have hd_ne : ∀ k : Fin L, d_step k ≠ 0 := by
      intro k hd0
      let u := vEmb (cyc[k.val]'k.isLt)
      let v := vEmb (cyc[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      have hseg1 := (hEdges k).2.2 1 ⟨zero_le_one, le_rfl⟩
      change y₂ ((1 - (1 : ℝ)) • Pi.single u (1 : ℝ) + (1 : ℝ) • Pi.single v (1 : ℝ)) =
        y₂ (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk ((1 : ℝ) * d_step k) at hseg1
      rw [sub_self, zero_smul, one_smul, zero_add, hd0, mul_zero,
        QuotientAddGroup.mk_zero, add_zero] at hseg1
      have hu_B : Pi.single u (1 : ℝ) ∈ B := (hEdges k).1 (hSingleL u v)
      have hv_B : Pi.single v (1 : ℝ) ∈ B := (hEdges k).1 (hSingleR u v)
      have huv_vec := hInjB hv_B hu_B hseg1
      have huv_ne : u ≠ v := by
        intro huv_eq
        have heq_mod : uMod k.val = uMod ((k.val + 1) % L) := by
          rw [huMod_lt k.val k.isLt, huMod_lt ((k.val + 1) % L) (Nat.mod_lt _ hL_pos)]
          exact huv_eq
        exact hMod1_ne k.isLt (hu_inj k.isLt (Nat.mod_lt _ hL_pos) heq_mod).symm
      have hval := congrFun huv_vec u
      rw [Pi.single_eq_of_ne huv_ne, Pi.single_eq_same] at hval
      norm_num at hval
    have hNoOpp : ∀ k : Fin L,
        let k₁ : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL_pos⟩
        ¬ ((0 < d_step k ∧ d_step k₁ < 0) ∨ (d_step k < 0 ∧ 0 < d_step k₁)) := by
      intro k k₁ hOpp
      let a := vEmb (cyc[k.val]'k.isLt)
      let b := vEmb (cyc[k₁.val]'k₁.isLt)
      let c := vEmb (cyc[(k₁.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)))
      have hab : a ≠ b := by
        intro hEq
        have heq_mod : uMod k.val = uMod k₁.val := by
          rw [huMod_lt k.val k.isLt, huMod_lt k₁.val k₁.isLt]
          exact hEq
        exact hMod1_ne k.isLt (hu_inj k.isLt k₁.isLt heq_mod).symm
      have hac : a ≠ c := by
        intro hEq
        have heq_mod : uMod k.val = uMod ((k₁.val + 1) % L) := by
          rw [huMod_lt k.val k.isLt, huMod_lt ((k₁.val + 1) % L) (Nat.mod_lt _ hL_pos)]
          exact hEq
        exact hMod2_ne k.isLt (hu_inj k.isLt (Nat.mod_lt _ hL_pos) heq_mod).symm
      let d₀ : ℝ := d_step k
      let d₁ : ℝ := d_step k₁
      have hd₀_ne : d₀ ≠ 0 := hd_ne k
      have hd₁_ne : d₁ ≠ 0 := hd_ne k₁
      have hd₀_abs : 0 < |d₀| := abs_pos.mpr hd₀_ne
      have hd₁_abs : 0 < |d₁| := abs_pos.mpr hd₁_ne
      let ε : ℝ := min (|d₀|) (|d₁|) / 2
      have hε_pos : 0 < ε := div_pos (lt_min hd₀_abs hd₁_abs) (by norm_num)
      let t₁ : ℝ := ε / |d₀|
      let α₁ : ℝ := 1 - t₁
      let α₂ : ℝ := ε / |d₁|
      have ht₁_pos : 0 < t₁ := div_pos hε_pos hd₀_abs
      have ht₁_le : t₁ ≤ 1 / 2 := by
        dsimp only [t₁, ε]
        rw [div_le_iff₀ hd₀_abs]
        linarith [min_le_left (|d₀|) (|d₁|)]
      have hα₂_pos : 0 < α₂ := div_pos hε_pos hd₁_abs
      have hα₂_le : α₂ ≤ 1 / 2 := by
        dsimp only [α₂, ε]
        rw [div_le_iff₀ hd₁_abs]
        linarith [min_le_right (|d₀|) (|d₁|)]
      have hα₁_mem : α₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [α₁]; linarith, by dsimp only [α₁]; linarith⟩
      have hα₂_mem : α₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hα₂_pos, by linarith⟩
      let w₁ : Fin N → ℝ := (1 - α₁) • Pi.single a (1 : ℝ) + α₁ • Pi.single b (1 : ℝ)
      let w₂ : Fin N → ℝ := (1 - α₂) • Pi.single b (1 : ℝ) + α₂ • Pi.single c (1 : ℝ)
      have hw₁_B : w₁ ∈ B := (hEdges k).1 (hSegMem a b hα₁_mem)
      have hw₂_B : w₂ ∈ B := (hEdges k₁).1 (hSegMem b c hα₂_mem)
      have hy2_b : y₂ (Pi.single b (1 : ℝ)) =
          y₂ (Pi.single a (1 : ℝ)) + QuotientAddGroup.mk d₀ := by
        have h1 := (hEdges k).2.2 1 ⟨zero_le_one, le_rfl⟩
        change y₂ ((1 - (1 : ℝ)) • Pi.single a (1 : ℝ) + (1 : ℝ) • Pi.single b (1 : ℝ)) =
          y₂ (Pi.single a (1 : ℝ)) + QuotientAddGroup.mk ((1 : ℝ) * d₀) at h1
        rwa [sub_self, zero_smul, one_smul, zero_add, one_mul] at h1
      have hy2_w₁ : y₂ w₁ = y₂ (Pi.single b (1 : ℝ)) + QuotientAddGroup.mk (-t₁ * d₀) := by
        have h1 : y₂ w₁ = y₂ (Pi.single a (1 : ℝ)) + QuotientAddGroup.mk (α₁ * d₀) :=
          (hEdges k).2.2 α₁ hα₁_mem
        have hsplit : α₁ * d₀ = d₀ + (-t₁ * d₀) := by dsimp only [α₁]; ring
        rw [h1, hsplit, QuotientAddGroup.mk_add, ← add_assoc, ← hy2_b]
      have hy2_w₂ : y₂ w₂ = y₂ (Pi.single b (1 : ℝ)) + QuotientAddGroup.mk (α₂ * d₁) :=
        (hEdges k₁).2.2 α₂ hα₂_mem
      have hshift_eq : -t₁ * d₀ = α₂ * d₁ := by
        have hd₀_ne' : d_step k ≠ 0 := hd_ne k
        have hd₁_ne' : d_step k₁ ≠ 0 := hd_ne k₁
        dsimp only [t₁, α₂, d₀, d₁]
        rcases hOpp with ⟨hd₀_p, hd₁_n⟩ | ⟨hd₀_n, hd₁_p⟩
        · rw [abs_of_pos hd₀_p, abs_of_neg hd₁_n]
          field_simp
        · rw [abs_of_neg hd₀_n, abs_of_pos hd₁_p]
          field_simp
      have hy2_eq : y₂ w₁ = y₂ w₂ := by rw [hy2_w₁, hy2_w₂, hshift_eq]
      have hw_eq : w₁ = w₂ := hInjB hw₁_B hw₂_B hy2_eq
      have hval := congrFun hw_eq a
      dsimp only [w₁, w₂] at hval
      rw [hSeg_eval, hSeg_eval] at hval
      simp only [↓reduceIte, hab, hac, add_zero] at hval
      dsimp only [α₁] at hval
      linarith
    have hAllPos : 0 < d_step ⟨0, hL_pos⟩ → ∀ (m : ℕ) (hm : m < L), 0 < d_step ⟨m, hm⟩ := by
      intro h0 m
      induction m with
      | zero => intro _; exact h0
      | succ m ih =>
        intro hm1
        have hm : m < L := Nat.lt_of_succ_lt hm1
        have hprev : 0 < d_step ⟨m, hm⟩ := ih hm
        have hk1_eq : (⟨(m + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨m + 1, hm1⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm1)
        rcases lt_trichotomy (d_step ⟨m + 1, hm1⟩) 0 with hneg | hzero | hpos
        · exfalso
          apply hNoOpp ⟨m, hm⟩
          left
          refine ⟨hprev, ?_⟩
          dsimp only
          rwa [hk1_eq]
        · exact absurd hzero (hd_ne ⟨m + 1, hm1⟩)
        · exact hpos
    have hAllNeg : d_step ⟨0, hL_pos⟩ < 0 → ∀ (m : ℕ) (hm : m < L), d_step ⟨m, hm⟩ < 0 := by
      intro h0 m
      induction m with
      | zero => intro _; exact h0
      | succ m ih =>
        intro hm1
        have hm : m < L := Nat.lt_of_succ_lt hm1
        have hprev : d_step ⟨m, hm⟩ < 0 := ih hm
        have hk1_eq : (⟨(m + 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = ⟨m + 1, hm1⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm1)
        rcases lt_trichotomy (d_step ⟨m + 1, hm1⟩) 0 with hneg | hzero | hpos
        · exact hneg
        · exact absurd hzero (hd_ne ⟨m + 1, hm1⟩)
        · exfalso
          apply hNoOpp ⟨m, hm⟩
          right
          refine ⟨hprev, ?_⟩
          dsimp only
          rwa [hk1_eq]
    have hExists_σ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k : Fin L, 0 < σ * d_step k := by
      rcases lt_trichotomy (d_step ⟨0, hL_pos⟩) 0 with hneg | hzero | hpos
      · refine ⟨-1, Or.inr rfl, fun k => ?_⟩
        have hk := hAllNeg hneg k.val k.isLt
        linarith
      · exact absurd hzero (hd_ne ⟨0, hL_pos⟩)
      · refine ⟨1, Or.inl rfl, fun k => ?_⟩
        have hk := hAllPos hpos k.val k.isLt
        linarith
    obtain ⟨σ, hσ_pm, he_pos⟩ := hExists_σ
    let e_step (k : Fin L) : ℝ := σ * d_step k
    have hσσ : σ * σ = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
    have hmk_σ : (QuotientAddGroup.mk σ : AddCircle (1 : ℝ)) = 0 := by
      rcases hσ_pm with rfl | rfl
      · exact AddCircle.coe_period (1 : ℝ)
      · rw [QuotientAddGroup.mk_neg]
        change -((1 : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [AddCircle.coe_period (1 : ℝ), neg_zero]
    have he_lt : ∀ k : Fin L, e_step k < 1 / 8 := by
      intro k
      have hbd := abs_lt.mp (hEdges k).2.1
      change -(1 / 8) < d_step k ∧ d_step k < 1 / 8 at hbd
      rcases hσ_pm with rfl | rfl <;> dsimp only [e_step] <;> linarith
    let S (m : ℕ) : ℝ := ∑ i : Fin L, if i.val < m then d_step i else 0
    let T (m : ℕ) : ℝ := σ * S m
    have hS0 : S 0 = 0 := by
      dsimp only [S]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp
    have hT0 : T 0 = 0 := by dsimp only [T]; rw [hS0, mul_zero]
    have hSL : S L = Δ := by
      dsimp only [S]
      rw [hΔ_def]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [i.isLt]
    have hTL : T L = σ * Δ := by dsimp only [T]; rw [hSL]
    have hS_step : ∀ (j : ℕ) (hj : j < L), S (j + 1) = S j + d_step ⟨j, hj⟩ := by
      intro j hj
      have hpt : ∀ i : Fin L,
          (if i.val < j + 1 then d_step i else 0) =
            (if i.val < j then d_step i else 0) + (if i = ⟨j, hj⟩ then d_step i else 0) := by
        intro i
        rcases lt_trichotomy i.val j with hlt | heq | hgt
        · have hne : i ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
          have hlt1 : i.val < j + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt1, hlt, hne, ↓reduceIte, add_zero]
        · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
          subst hi_eq
          simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, zero_add]
        · have hne : i ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_gt hgt (congrArg Fin.val h)
          have hnlt1 : ¬ (i.val < j + 1) := by omega
          have hnlt : ¬ (i.val < j) := by omega
          simp only [hnlt1, hnlt, hne, ↓reduceIte, add_zero]
      dsimp only [S]
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hT_step : ∀ (j : ℕ) (hj : j < L), T (j + 1) = T j + e_step ⟨j, hj⟩ := by
      intro j hj
      dsimp only [T, e_step]
      rw [hS_step j hj]
      ring
    have hTL_pos : 0 < T L := by
      rw [hTL, hΔ_def, Finset.mul_sum]
      exact Finset.sum_pos (fun k _ => he_pos k) ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩
    have hVert_y2 : ∀ m : ℕ, m ≤ L →
        y₂ (Pi.single (uMod m) (1 : ℝ)) =
          y₂ (Pi.single (uMod 0) (1 : ℝ)) + QuotientAddGroup.mk (S m) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [hS0, QuotientAddGroup.mk_zero, add_zero]
      | succ j ih =>
        intro hj1
        have hj : j < L := Nat.lt_of_succ_le hj1
        have hseg1 := (hEdges ⟨j, hj⟩).2.2 1 ⟨zero_le_one, le_rfl⟩
        change y₂ ((1 - (1 : ℝ)) • Pi.single (vEmb (cyc[j]'hj)) (1 : ℝ) +
            (1 : ℝ) • Pi.single (uMod (j + 1)) (1 : ℝ)) =
          y₂ (Pi.single (vEmb (cyc[j]'hj)) (1 : ℝ)) +
            QuotientAddGroup.mk ((1 : ℝ) * d_step ⟨j, hj⟩) at hseg1
        rw [sub_self, zero_smul, one_smul, zero_add, one_mul, ← huMod_lt j hj] at hseg1
        rw [hseg1, ih (Nat.le_of_lt hj), add_assoc, ← QuotientAddGroup.mk_add, ← hS_step j hj]
    have huMod_L : uMod L = uMod 0 := by
      dsimp only [uMod]
      congr 2
      rw [Nat.mod_self, Nat.zero_mod]
    have hmk_Δ : ((Δ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have hL_eq := hVert_y2 L le_rfl
      rw [huMod_L, hSL] at hL_eq
      exact add_left_cancel (hL_eq.symm.trans (add_zero _).symm)
    obtain ⟨M_int, hM_int⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hmk_Δ
    rw [zsmul_one] at hM_int
    have hExists_K : ∃ K_int : ℤ, (K_int : ℝ) = T L := by
      rw [hTL, ← hM_int]
      rcases hσ_pm with rfl | rfl
      · exact ⟨M_int, by ring⟩
      · exact ⟨-M_int, by push_cast; ring⟩
    obtain ⟨K_int, hK_int⟩ := hExists_K
    have hK_ge1 : 1 ≤ K_int := by
      have hpos_cast : ((0 : ℤ) : ℝ) < (K_int : ℝ) := by
        rw [Int.cast_zero, hK_int]
        exact hTL_pos
      have hpos_int : 0 < K_int := Int.cast_lt.mp hpos_cast
      omega
    have hCross : ∀ m : ℕ, m ≤ L → (1 : ℝ) < T m →
        ∃ j : ℕ, j < m ∧ T j ≤ 1 ∧ (1 : ℝ) < T (j + 1) := by
      intro m
      induction m with
      | zero =>
        intro _ hgt
        rw [hT0] at hgt
        linarith
      | succ m ih =>
        intro hm1 hgt
        rcases le_or_gt (T m) 1 with hle | hgt_m
        · exact ⟨m, Nat.lt_succ_self m, hle, hgt⟩
        · obtain ⟨j, hjm, hj_le, hj_gt⟩ := ih (Nat.le_of_succ_le hm1) hgt_m
          exact ⟨j, Nat.lt_succ_of_lt hjm, hj_le, hj_gt⟩
    have hK_lt2 : ¬ (2 ≤ K_int) := by
      intro hK2
      have hTL2 : (2 : ℝ) ≤ T L := by
        rw [← hK_int]
        exact_mod_cast hK2
      obtain ⟨j, hjL, hj_le, hj_gt⟩ := hCross L le_rfl (by linarith)
      have hj_ne0 : j ≠ 0 := by
        intro hj0
        subst hj0
        have hT1 : T 1 = e_step ⟨0, hjL⟩ := by rw [hT_step 0 hjL, hT0, zero_add]
        have he0 := he_lt ⟨0, hjL⟩
        linarith
      have hj1_lt : j + 1 < L := by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hjL) with hlt | heq
        · exact hlt
        · exfalso
          have hTL_step : T L = T j + e_step ⟨j, hjL⟩ :=
            (congrArg T heq.symm).trans (hT_step j hjL)
          have hej := he_lt ⟨j, hjL⟩
          linarith
      have hej_pos : 0 < e_step ⟨j, hjL⟩ := he_pos ⟨j, hjL⟩
      have hj_gt' : 1 < T j + e_step ⟨j, hjL⟩ := by rwa [hT_step j hjL] at hj_gt
      let α_star : ℝ := (1 - T j) / e_step ⟨j, hjL⟩
      have hα_star_mem : α_star ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [α_star]
        refine ⟨div_nonneg (by linarith) (le_of_lt hej_pos), le_of_lt ?_⟩
        rw [div_lt_one hej_pos]
        linarith
      have hα_mul : α_star * e_step ⟨j, hjL⟩ = 1 - T j :=
        div_mul_cancel₀ (1 - T j) (ne_of_gt hej_pos)
      have hS_star : S j + α_star * d_step ⟨j, hjL⟩ = σ := by
        calc S j + α_star * d_step ⟨j, hjL⟩
            = (σ * σ) * S j + α_star * ((σ * σ) * d_step ⟨j, hjL⟩) := by rw [hσσ]; ring
          _ = σ * (T j + α_star * e_step ⟨j, hjL⟩) := by dsimp only [T, e_step]; ring
          _ = σ * (T j + (1 - T j)) := by rw [hα_mul]
          _ = σ := by ring
      let uj := vEmb (cyc[j]'hjL)
      let vj := vEmb (cyc[(j + 1) % L]'(Nat.mod_lt _ hL_pos))
      let w_star : Fin N → ℝ :=
        (1 - α_star) • Pi.single uj (1 : ℝ) + α_star • Pi.single vj (1 : ℝ)
      have hw_star_B : w_star ∈ B := (hEdges ⟨j, hjL⟩).1 (hSegMem uj vj hα_star_mem)
      have hu0_B : Pi.single (uMod 0) (1 : ℝ) ∈ B := by
        rw [huMod_lt 0 hL_pos]
        exact (hEdges ⟨0, hL_pos⟩).1 (hSingleL _ _)
      have hy2_star : y₂ w_star = y₂ (Pi.single (uMod 0) (1 : ℝ)) := by
        have hseg : y₂ w_star =
            y₂ (Pi.single uj (1 : ℝ)) + QuotientAddGroup.mk (α_star * d_step ⟨j, hjL⟩) :=
          (hEdges ⟨j, hjL⟩).2.2 α_star hα_star_mem
        have huj_mod : uj = uMod j := (huMod_lt j hjL).symm
        rw [hseg, huj_mod, hVert_y2 j (Nat.le_of_lt hjL), add_assoc, ← QuotientAddGroup.mk_add,
          hS_star, hmk_σ, add_zero]
      have hw_eq : w_star = Pi.single (uMod 0) (1 : ℝ) := hInjB hw_star_B hu0_B hy2_star
      have hu0_ne_uj : uMod 0 ≠ uj := by
        intro hEq
        dsimp only [uj] at hEq
        rw [← huMod_lt j hjL] at hEq
        exact hj_ne0 (hu_inj hL_pos hjL hEq).symm
      have hu0_ne_vj : uMod 0 ≠ vj := by
        intro hEq
        have h0j1 : 0 = j + 1 := hu_inj hL_pos hj1_lt hEq
        omega
      have hval := congrFun hw_eq (uMod 0)
      dsimp only [w_star] at hval
      rw [hSeg_eval, Pi.single_eq_same] at hval
      simp only [hu0_ne_uj, hu0_ne_vj, ↓reduceIte, add_zero] at hval
      norm_num at hval
    have hK_eq1 : K_int = 1 := by omega
    have hTL_one : T L = 1 := by rw [← hK_int, hK_eq1, Int.cast_one]
    have hΔ_eq : Δ = σ := by
      calc Δ = (σ * σ) * Δ := by rw [hσσ, one_mul]
        _ = σ * (σ * Δ) := by ring
        _ = σ * T L := by rw [hTL]
        _ = σ := by rw [hTL_one, mul_one]
    refine ⟨hΔ_eq ▸ hσ_pm, ?_⟩
    intro s₂ hs₂
    have hs₂_σ : s₂ = σ := hs₂.trans hΔ_eq
    obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (y₂ (Pi.single (uMod 0) (1 : ℝ)))
    let z : Fin (L + 1) → ℝ := fun m => σ * r₀ + T m.val
    refine ⟨z, ?_, ?_⟩
    · dsimp only [z]
      rw [Fin.val_last, Fin.val_zero, hTL_one, hT0]
      ring
    · intro i
      have hz_diff : z i.succ - z i.castSucc = e_step i := by
        dsimp only [z]
        rw [Fin.val_succ, Fin.val_castSucc, hT_step i.val i.isLt]
        ring
      refine ⟨by linarith [he_pos i], hz_diff.symm ▸ he_lt i, ?_⟩
      intro α hα w
      have h_lin : s₂ * ((1 - α) * z i.castSucc + α * z i.succ) =
          (r₀ + S i.val) + α * d_step i := by
        rw [hs₂_σ]
        dsimp only [z]
        rw [Fin.val_castSucc, Fin.val_succ, hT_step i.val i.isLt]
        dsimp only [T, e_step]
        calc σ * ((1 - α) * (σ * r₀ + σ * S i.val) +
              α * (σ * r₀ + (σ * S i.val + σ * d_step i)))
            = (σ * σ) * r₀ + (σ * σ) * S i.val + α * ((σ * σ) * d_step i) := by ring
          _ = (r₀ + S i.val) + α * d_step i := by rw [hσσ]; ring
      have hw_seg : y₂ w = y₂ (Pi.single (vEmb (cyc[i.val]'i.isLt)) (1 : ℝ)) +
          QuotientAddGroup.mk (α * d_step i) :=
        (hEdges i).2.2 α hα
      rw [h_lin, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hr₀,
        ← hVert_y2 i.val (Nat.le_of_lt i.isLt), huMod_lt i.val i.isLt, ← hw_seg]


theorem cut2e_closed_comp_to_pbtc_comb_2sphere : ∀ (N : ℕ) (C : Finset (Fin N)) (oriTris : List (Fin N × Fin N × Fin N)),
      let trisX := oriTris.map pbtcTriFinset
      let F_C := trisX.filter (fun f => decide (f ⊆ C))
      C.Nonempty →
      F_C ≠ [] →
      trisX.Nodup →
      (∀ f ∈ trisX, f.card = 3) →
      surf2Verts N F_C = C →
      IsSimpleGraphConn C F_C →
      (∀ f ∈ trisX, (f ∩ C).Nonempty → f ⊆ C) →
      surf2BdryEdges N F_C = ∅ →
      (∀ e ∈ surf2Edges N trisX,
        (trisX.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (trisX.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ τ₁ ∈ oriTris, ∀ τ₂ ∈ oriTris, τ₁ ≠ τ₂ → ∀ a b : Fin N,
        ¬ (pbtcTriHasDirEdge τ₁ a b = true ∧ pbtcTriHasDirEdge τ₂ a b = true)) →
      (∀ v ∈ C,
        let lkEdges := (trisX.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) →
      (C.card : ℤ) - ((surf2Edges N F_C).card : ℤ) + (F_C.length : ℤ) = 2 →
      ∃ (S : PBTCCombSurf2) (ι : Fin S.n → Fin N),
        IsPBTCComb2Sphere S ∧
        Function.Injective ι ∧
        Finset.univ.image ι = C ∧
        pbtcPushLinear ι '' S.carrier = surf2Carrier N F_C :=
by
  have hPreconnPullback : ∀ (m N : ℕ) (ι : Fin m → Fin N)
      (V : Finset (Fin m)) (cells : List (Finset (Fin m))),
      Function.Injective ι →
      (∀ s ∈ cells, s.Nonempty ∧ s ⊆ V) →
      (∀ u ∈ V, ∃ s ∈ cells, u ∈ s) →
      IsSimpleGraphConn (V.image ι) (cells.map (fun s => s.image ι)) →
      IsPreconnected {w : Fin m → ℝ | ∃ s ∈ cells, w ∈ zhSimplexCarrier m s} := by
    intro m N ι V cells hι_inj hCells hCov hConn'
    obtain ⟨hV_img_ne, hWalk'⟩ := hConn'
    have hV_ne : V.Nonempty := Finset.image_nonempty.mp hV_img_ne
    let Adj : Fin m → Fin m → Prop := fun a b => ∃ s ∈ cells, a ∈ s ∧ b ∈ s
    let Adj' : Fin N → Fin N → Prop :=
      fun a' b' => ∃ s' ∈ cells.map (fun s => s.image ι), a' ∈ s' ∧ b' ∈ s'
    have hPullWalk : ∀ {x' y' : Fin N}, Relation.ReflTransGen Adj' x' y' →
        ∀ (x y : Fin m), ι x = x' → ι y = y' → Relation.ReflTransGen Adj x y := by
      intro x' y' h
      induction h with
      | refl =>
        intro x y hx hy
        have hxy : x = y := hι_inj (hx.trans hy.symm)
        subst hxy
        exact Relation.ReflTransGen.refl
      | tail _ hbc' ih =>
        intro x y hx hy
        rcases hbc' with ⟨s', hs', hb'_mem, hc'_mem⟩
        rcases List.mem_map.mp hs' with ⟨s, hs_mem, rfl⟩
        rcases Finset.mem_image.mp hb'_mem with ⟨b, hb_s, hιb⟩
        have hy_img : ι y ∈ s.image ι := hy ▸ hc'_mem
        have hy_s : y ∈ s := (hι_inj.mem_finset_image).mp hy_img
        exact (ih x b hx hιb).tail ⟨s, hs_mem, hb_s, hy_s⟩
    have hSingleMem : ∀ (s : Finset (Fin m)) (u : Fin m), u ∈ s →
        (Pi.single u (1 : ℝ) : Fin m → ℝ) ∈ zhSimplexCarrier m s := by
      intro s u hu
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hiu : i = u
        · subst hiu
          rw [Pi.single_eq_same]
          norm_num
        · rw [Pi.single_eq_of_ne hiu]
      · rw [Finset.sum_eq_single u]
        · rw [Pi.single_eq_same]
        · intro b _ hbu
          rw [Pi.single_eq_of_ne hbu]
        · intro hu_univ
          exact False.elim (hu_univ (Finset.mem_univ u))
      · intro i his
        have hiu : i ≠ u := fun h => his (h ▸ hu)
        rw [Pi.single_eq_of_ne hiu]
    have hSimpPre : ∀ s : Finset (Fin m), IsPreconnected (zhSimplexCarrier m s) := by
      intro s
      have hConv : Convex ℝ (zhSimplexCarrier m s) := by
        intro x hx y hy a b ha hb hab
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hx.2.1, hy.2.1, mul_one, mul_one, hab]
        · intro i his
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hx.2.2 i his, hy.2.2 i his, mul_zero, add_zero]
      exact hConv.isPreconnected
    let A : Set (Fin m → ℝ) := {w : Fin m → ℝ | ∃ s ∈ cells, w ∈ zhSimplexCarrier m s}
    obtain ⟨u₀, hu₀⟩ := hV_ne
    obtain ⟨s₀, hs₀_mem, hu₀_s₀⟩ := hCov u₀ hu₀
    let p₀ : Fin m → ℝ := Pi.single u₀ (1 : ℝ)
    have hSubSimp : ∀ {s : Finset (Fin m)}, s ∈ cells → zhSimplexCarrier m s ⊆ A :=
      fun hs _ hw => ⟨_, hs, hw⟩
    have hReach : ∀ (u : Fin m), Relation.ReflTransGen Adj u₀ u →
        ∃ B : Set (Fin m → ℝ), B ⊆ A ∧ IsPreconnected B ∧ p₀ ∈ B ∧
          (Pi.single u (1 : ℝ) : Fin m → ℝ) ∈ B := by
      intro u h
      induction h with
      | refl =>
        exact ⟨zhSimplexCarrier m s₀, hSubSimp hs₀_mem, hSimpPre s₀,
          hSingleMem s₀ u₀ hu₀_s₀, hSingleMem s₀ u₀ hu₀_s₀⟩
      | tail _ hbc ih =>
        rcases ih with ⟨B_b, hBb_sub, hBb_pre, hp₀_Bb, hb_Bb⟩
        rcases hbc with ⟨s, hs_mem, hb_s, hc_s⟩
        exact ⟨B_b ∪ zhSimplexCarrier m s,
          Set.union_subset hBb_sub (hSubSimp hs_mem),
          hBb_pre.union (Pi.single _ (1 : ℝ)) hb_Bb (hSingleMem s _ hb_s) (hSimpPre s),
          Or.inl hp₀_Bb,
          Or.inr (hSingleMem s _ hc_s)⟩
    let ℱ : Set (Set (Fin m → ℝ)) := {D | D ⊆ A ∧ IsPreconnected D ∧ p₀ ∈ D}
    have hA_eq : A = ⋃₀ ℱ := by
      ext w
      constructor
      · rintro ⟨s, hs_mem, hw_s⟩
        obtain ⟨hs_ne, hs_subV⟩ := hCells s hs_mem
        obtain ⟨u_s, hu_s⟩ := hs_ne
        have hus_V : u_s ∈ V := hs_subV hu_s
        have hWalk_us : Relation.ReflTransGen Adj u₀ u_s :=
          hPullWalk (hWalk' (ι u₀) (Finset.mem_image_of_mem ι hu₀)
            (ι u_s) (Finset.mem_image_of_mem ι hus_V)) u₀ u_s rfl rfl
        obtain ⟨B_s, hBs_sub, hBs_pre, hp₀_Bs, hus_Bs⟩ := hReach u_s hWalk_us
        exact Set.mem_sUnion.mpr ⟨B_s ∪ zhSimplexCarrier m s,
          ⟨Set.union_subset hBs_sub (hSubSimp hs_mem),
            hBs_pre.union (Pi.single u_s (1 : ℝ)) hus_Bs (hSingleMem s u_s hu_s) (hSimpPre s),
            Or.inl hp₀_Bs⟩,
          Or.inr hw_s⟩
      · rintro ⟨D, hD, hwD⟩
        exact hD.1 hwD
    change IsPreconnected A
    rw [hA_eq]
    exact isPreconnected_sUnion p₀ ℱ (fun D hD => hD.2.2) (fun D hD => hD.2.1)

  have hPushCarrier : ∀ (m N : ℕ) (ι : Fin m → Fin N) (cells : List (Finset (Fin m))),
      Function.Injective ι →
      pbtcPushLinear ι '' {u : Fin m → ℝ | ∃ s ∈ cells, u ∈ zhSimplexCarrier m s} =
        surf2Carrier N (cells.map (fun s => s.image ι)) := by
    intro m N ι cells hι_inj
    have hEval : ∀ (u : Fin m → ℝ) (k : Fin N),
        (pbtcPushLinear ι u) k = ∑ i : Fin m, u i * (Pi.single (ι i) (1 : ℝ) : Fin N → ℝ) k := by
      intro u k
      change (∑ i : Fin m, u i • (Pi.single (ι i) (1 : ℝ) : Fin N → ℝ)) k = _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hEvalImg : ∀ (u : Fin m → ℝ) (j : Fin m),
        (pbtcPushLinear ι u) (ι j) = u j := by
      intro u j
      rw [hEval, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hij
        have hneq : ι j ≠ ι i := fun h => hij (hι_inj h.symm)
        rw [Pi.single_eq_of_ne hneq, mul_zero]
      · intro hj_univ
        exact False.elim (hj_univ (Finset.mem_univ j))
    have hEvalOut : ∀ (u : Fin m → ℝ) (k : Fin N),
        k ∉ (Finset.univ : Finset (Fin m)).image ι → (pbtcPushLinear ι u) k = 0 := by
      intro u k hk
      rw [hEval]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hneq : k ≠ ι i := fun h => hk (h ▸ Finset.mem_image_of_mem ι (Finset.mem_univ i))
      rw [Pi.single_eq_of_ne hneq, mul_zero]
    have hSumPush : ∀ u : Fin m → ℝ,
        (∑ k : Fin N, (pbtcPushLinear ι u) k) = ∑ i : Fin m, u i := by
      intro u
      simp_rw [hEval]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_eq_single (ι i)]
      · rw [Pi.single_eq_same, mul_one]
      · intro k _ hki
        rw [Pi.single_eq_of_ne hki]
      · intro hi_univ
        exact False.elim (hi_univ (Finset.mem_univ (ι i)))
    have hSimpImg : ∀ s : Finset (Fin m),
        pbtcPushLinear ι '' zhSimplexCarrier m s = simplexCarrier N (s.image ι) := by
      intro s
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro k
          rw [hEval]
          refine Finset.sum_nonneg fun i _ => mul_nonneg (hu.1 i) ?_
          by_cases hki : k = ι i
          · subst hki
            rw [Pi.single_eq_same]
            norm_num
          · rw [Pi.single_eq_of_ne hki]
        · rw [hSumPush, hu.2.1]
        · intro k hk
          rw [hEval]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases his : i ∈ s
          · have hki : k ≠ ι i := fun h => hk (h ▸ Finset.mem_image_of_mem ι his)
            rw [Pi.single_eq_of_ne hki, mul_zero]
          · rw [hu.2.2 i his, zero_mul]
      · intro hw
        let u : Fin m → ℝ := fun i => w (ι i)
        have hu_mem : u ∈ zhSimplexCarrier m s := by
          refine ⟨fun i => hw.1 (ι i), ?_, ?_⟩
          · have hInjOn : Set.InjOn ι ↑(Finset.univ : Finset (Fin m)) :=
              fun a _ b _ h => hι_inj h
            have hSum1 : ∑ k ∈ (Finset.univ : Finset (Fin m)).image ι, w k = ∑ i : Fin m, u i :=
              Finset.sum_image hInjOn
            have hSum2 : ∑ k ∈ (Finset.univ : Finset (Fin m)).image ι, w k = ∑ k : Fin N, w k := by
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not_img => ?_
              refine hw.2.2 k fun hk_s => hk_not_img ?_
              exact Finset.image_subset_image (Finset.subset_univ s) hk_s
            rw [← hSum1, hSum2, hw.2.1]
          · intro i his
            refine hw.2.2 (ι i) fun hmem => his ?_
            exact (hι_inj.mem_finset_image).mp hmem
        refine ⟨u, hu_mem, ?_⟩
        ext k
        by_cases hk : k ∈ (Finset.univ : Finset (Fin m)).image ι
        · rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
          exact hEvalImg u j
        · rw [hEvalOut u k hk]
          symm
          refine hw.2.2 k fun hk_s => hk ?_
          exact Finset.image_subset_image (Finset.subset_univ s) hk_s
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, surf2Carrier, List.mem_map]
    constructor
    · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
      refine ⟨s.image ι, ⟨s, hs, rfl⟩, ?_⟩
      rw [← hSimpImg s]
      exact ⟨u, hu, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hz⟩
      rw [← hSimpImg s] at hz
      rcases hz with ⟨u, hu, rfl⟩
      exact ⟨u, ⟨s, hs, hu⟩, rfl⟩

  intro N C oriTris trisX F_C hC_ne hFC_ne hTrisX_nodup hCard3 hVerts_FC
    hConn_C hTrap hBdry0 hMult hNoDupDir hLinkConn hChi2
  let e_C : ↥C ≃ Fin C.card := C.equivFin
  let ι : Fin C.card → Fin N := fun i => (e_C.symm i).1
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e_C.symm.injective
  have hι_mem : ∀ i : Fin C.card, ι i ∈ C := fun i => (e_C.symm i).2
  have hι_img : (Finset.univ : Finset (Fin C.card)).image ι = C := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hι_mem i
    · intro hx
      refine Finset.mem_image.mpr ⟨e_C ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      dsimp only [ι]
      rw [e_C.symm_apply_apply]

  let ori_C : List (Fin N × Fin N × Fin N) :=
    oriTris.filter (fun τ => decide (pbtcTriFinset τ ⊆ C))
  have hFC_eq_oriC : F_C = ori_C.map pbtcTriFinset := by
    dsimp only [F_C, trisX, ori_C]
    rw [List.filter_map]
    rfl

  let mapTri : {τ // τ ∈ ori_C} → Fin C.card × Fin C.card × Fin C.card := fun p =>
    let hsub : pbtcTriFinset p.1 ⊆ C := of_decide_eq_true (List.mem_filter.mp p.2).2
    (e_C ⟨p.1.1, hsub (by simp [pbtcTriFinset])⟩,
     e_C ⟨p.1.2.1, hsub (by simp [pbtcTriFinset])⟩,
     e_C ⟨p.1.2.2, hsub (by simp [pbtcTriFinset])⟩)
  let S : PBTCCombSurf2 := { n := C.card, tris := ori_C.attach.map mapTri }
  let pushTri : Fin S.n × Fin S.n × Fin S.n → Fin N × Fin N × Fin N :=
    fun f => (ι f.1, ι f.2.1, ι f.2.2)

  have hPush_inj : Function.Injective pushTri := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    rcases Prod.mk.inj h with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    exact Prod.ext (hι_inj h1) (Prod.ext (hι_inj h2) (hι_inj h3))

  have hMapPush : S.tris.map pushTri = ori_C := by
    dsimp only [S]
    rw [List.map_map]
    have hcomp : (pushTri ∘ mapTri) = Subtype.val := by
      funext p
      dsimp only [Function.comp_apply, pushTri, mapTri, ι]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact congrArg Subtype.val (e_C.symm_apply_apply _)
      · exact congrArg Subtype.val (e_C.symm_apply_apply _)
      · exact congrArg Subtype.val (e_C.symm_apply_apply _)
    rw [hcomp]
    exact List.unattach_attach

  have hPushFinset : ∀ f : Fin S.n × Fin S.n × Fin S.n,
      pbtcTriFinset (pushTri f) = (pbtcTriFinset f).image ι := by
    intro f
    simp [pbtcTriFinset, pushTri]

  let F_S : List (Finset (Fin S.n)) := S.tris.map pbtcTriFinset
  have hMapFS : F_S.map (fun s => s.image ι) = F_C := by
    calc (S.tris.map pbtcTriFinset).map (fun s => s.image ι)
        = S.tris.map ((fun s => s.image ι) ∘ pbtcTriFinset) := List.map_map
      _ = S.tris.map (pbtcTriFinset ∘ pushTri) := by
          refine congrArg (fun g => List.map g S.tris) ?_
          funext f
          exact (hPushFinset f).symm
      _ = (S.tris.map pushTri).map pbtcTriFinset := List.map_map.symm
      _ = ori_C.map pbtcTriFinset := by rw [hMapPush]
      _ = F_C := hFC_eq_oriC.symm

  have hStris_ne : S.tris ≠ [] := by
    intro hNil
    apply hFC_ne
    rw [← hMapFS]
    simp [F_S, hNil]

  have hFS_nodup : F_S.Nodup := by
    have hFC_nodup : F_C.Nodup := hTrisX_nodup.filter _
    rw [← hMapFS] at hFC_nodup
    exact List.Nodup.of_map _ hFC_nodup

  have hS_card3 : ∀ f ∈ S.tris, (pbtcTriFinset f).card = 3 := by
    intro f hf
    have hf_FC : (pbtcTriFinset f).image ι ∈ F_C := by
      rw [← hMapFS]
      exact List.mem_map.mpr ⟨pbtcTriFinset f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩
    have hf_X : (pbtcTriFinset f).image ι ∈ trisX := (List.mem_filter.mp hf_FC).1
    have hcard := hCard3 _ hf_X
    rwa [Finset.card_image_of_injective _ hι_inj] at hcard

  have hS_vertCov : ∀ v : Fin S.n, ∃ f ∈ S.tris, v ∈ pbtcTriFinset f := by
    intro v
    have hιv_C : ι v ∈ C := hι_mem v
    rw [← hVerts_FC] at hιv_C
    obtain ⟨_, ⟨f', hf'_FC, hιv_f'⟩⟩ := Finset.mem_filter.mp hιv_C
    rw [← hMapFS] at hf'_FC
    rcases List.mem_map.mp hf'_FC with ⟨s, hs_FS, rfl⟩
    rcases List.mem_map.mp hs_FS with ⟨f, hf_S, rfl⟩
    exact ⟨f, hf_S, (hι_inj.mem_finset_image).mp hιv_f'⟩

  have hS_noDupDir : ∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris, f₁ ≠ f₂ → ∀ a b : Fin S.n,
      ¬ (pbtcTriHasDirEdge f₁ a b = true ∧ pbtcTriHasDirEdge f₂ a b = true) := by
    have hDirPush : ∀ (f : Fin S.n × Fin S.n × Fin S.n) (a b : Fin S.n),
        pbtcTriHasDirEdge (pushTri f) (ι a) (ι b) = pbtcTriHasDirEdge f a b := by
      intro f a b
      simp only [pbtcTriHasDirEdge, pushTri, hι_inj.eq_iff]
    intro f₁ hf₁ f₂ hf₂ hne a b
    have hp₁_oriC : pushTri f₁ ∈ ori_C := by
      rw [← hMapPush]
      exact List.mem_map.mpr ⟨f₁, hf₁, rfl⟩
    have hp₂_oriC : pushTri f₂ ∈ ori_C := by
      rw [← hMapPush]
      exact List.mem_map.mpr ⟨f₂, hf₂, rfl⟩
    have hp₁_ori : pushTri f₁ ∈ oriTris := (List.mem_filter.mp hp₁_oriC).1
    have hp₂_ori : pushTri f₂ ∈ oriTris := (List.mem_filter.mp hp₂_oriC).1
    have hp_ne : pushTri f₁ ≠ pushTri f₂ := fun h => hne (hPush_inj h)
    rw [← hDirPush f₁ a b, ← hDirPush f₂ a b]
    exact hNoDupDir (pushTri f₁) hp₁_ori (pushTri f₂) hp₂_ori hp_ne (ι a) (ι b)

  have hFiltLen : ∀ e : Finset (Fin S.n),
      (F_C.filter (fun f' => decide (e.image ι ⊆ f'))).length =
        (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length := by
    intro e
    have hFC_map : F_C = S.tris.map (fun f => (pbtcTriFinset f).image ι) := by
      rw [← hMapFS]
      dsimp only [F_S]
      rw [List.map_map]
      rfl
    rw [hFC_map, List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr fun f _ => ?_)
    dsimp only [Function.comp_apply]
    exact decide_eq_decide.mpr (Finset.image_subset_image_iff hι_inj)

  have hMultFC : ∀ e' ∈ surf2Edges N F_C,
      (F_C.filter (fun f => decide (e' ⊆ f))).length = 2 := by
    intro e' he'
    obtain ⟨_, he'_card, f₀, hf₀_FC, he'_sub_f₀⟩ := Finset.mem_filter.mp he'
    obtain ⟨hf₀_X, hf₀_subC_dec⟩ := List.mem_filter.mp hf₀_FC
    have hf₀_subC : f₀ ⊆ C := of_decide_eq_true hf₀_subC_dec
    have he'_X : e' ∈ surf2Edges N trisX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'_card, f₀, hf₀_X, he'_sub_f₀⟩
    obtain ⟨x₀, hx₀_e'⟩ := Finset.card_pos.mp (by omega : 0 < e'.card)
    have hx₀_C : x₀ ∈ C := hf₀_subC (he'_sub_f₀ hx₀_e')
    have hFiltEq : F_C.filter (fun f => decide (e' ⊆ f)) =
        trisX.filter (fun f => decide (e' ⊆ f)) := by
      dsimp only [F_C]
      rw [List.filter_filter]
      refine List.filter_congr fun f hf_X => ?_
      by_cases hsub : e' ⊆ f
      · have hf_subC : f ⊆ C :=
          hTrap f hf_X ⟨x₀, Finset.mem_inter.mpr ⟨hsub hx₀_e', hx₀_C⟩⟩
        simp [hsub, hf_subC]
      · simp [hsub]
    have h12 : (F_C.filter (fun f => decide (e' ⊆ f))).length = 1 ∨
        (F_C.filter (fun f => decide (e' ⊆ f))).length = 2 := by
      rw [hFiltEq]
      exact hMult e' he'_X
    rcases h12 with hlen1 | hlen2
    · exfalso
      have he'_bdry : e' ∈ surf2BdryEdges N F_C :=
        Finset.mem_filter.mpr ⟨he', hlen1⟩
      rw [hBdry0] at he'_bdry
      exact Finset.notMem_empty e' he'_bdry
    · exact hlen2

  have hEdgeImg : S.edgeSet.image (fun e => e.image ι) = surf2Edges N F_C := by
    ext e'
    constructor
    · intro he'
      rcases Finset.mem_image.mp he' with ⟨e, he_S, rfl⟩
      obtain ⟨he_pow, he_len⟩ := Finset.mem_filter.mp he_S
      have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he_pow).2
      obtain ⟨f, hf_filt⟩ := List.exists_mem_of_length_pos he_len
      obtain ⟨hf_S, hef_dec⟩ := List.mem_filter.mp hf_filt
      have hef : e ⊆ pbtcTriFinset f := of_decide_eq_true hef_dec
      have hf_FC : (pbtcTriFinset f).image ι ∈ F_C := by
        rw [← hMapFS]
        exact List.mem_map.mpr ⟨pbtcTriFinset f, List.mem_map.mpr ⟨f, hf_S, rfl⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        (pbtcTriFinset f).image ι, hf_FC, Finset.image_subset_image hef⟩
      rw [Finset.card_image_of_injective e hι_inj]
      exact he_card
    · intro he'
      obtain ⟨_, he'_card, f', hf'_FC, he'_sub⟩ := Finset.mem_filter.mp he'
      rw [← hMapFS] at hf'_FC
      rcases List.mem_map.mp hf'_FC with ⟨s, hs_FS, rfl⟩
      rcases List.mem_map.mp hs_FS with ⟨f, hf_S, rfl⟩
      obtain ⟨e, hef_sub, rfl⟩ := Finset.subset_image_iff.mp he'_sub
      have he_card : e.card = 2 := by
        rwa [Finset.card_image_of_injective e hι_inj] at he'_card
      have he_pow : e ∈ (Finset.univ : Finset (Fin S.n)).powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he_card⟩
      have hf_mem_filt : f ∈ S.tris.filter (fun g => decide (e ⊆ pbtcTriFinset g)) :=
        List.mem_filter.mpr ⟨hf_S, decide_eq_true hef_sub⟩
      have he_S : e ∈ S.edgeSet :=
        Finset.mem_filter.mpr ⟨he_pow, List.length_pos_of_mem hf_mem_filt⟩
      exact Finset.mem_image_of_mem _ he_S

  have hS_edgeMult2 : ∀ e ∈ S.edgeSet,
      (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length = 2 := by
    intro e he
    have he_img : e.image ι ∈ surf2Edges N F_C := by
      rw [← hEdgeImg]
      exact Finset.mem_image_of_mem _ he
    rw [← hFiltLen e]
    exact hMultFC (e.image ι) he_img

  have hS_chi2 : (S.n : ℤ) - (S.edgeSet.card : ℤ) + (S.tris.length : ℤ) = 2 := by
    have hEdgeCard : S.edgeSet.card = (surf2Edges N F_C).card := by
      rw [← hEdgeImg, Finset.card_image_of_injective S.edgeSet (Finset.image_injective hι_inj)]
    have hTrisLen : S.tris.length = F_C.length := by
      have hlen := congrArg List.length hMapFS
      dsimp only [F_S] at hlen
      rwa [List.length_map, List.length_map] at hlen
    rw [hEdgeCard, hTrisLen]
    exact hChi2

  have hSCarr_eq : {w : Fin S.n → ℝ | ∃ s ∈ F_S, w ∈ zhSimplexCarrier S.n s} = S.carrier := by
    ext w
    simp only [PBTCCombSurf2.carrier, F_S, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, hw⟩
      exact ⟨f, hf, hw⟩
    · rintro ⟨f, hf, hw⟩
      exact ⟨pbtcTriFinset f, ⟨f, hf, rfl⟩, hw⟩

  have hS_preconn : IsPreconnected S.carrier := by
    rw [← hSCarr_eq]
    refine hPreconnPullback S.n N ι Finset.univ F_S hι_inj ?_ ?_ ?_
    · intro s hs
      rcases List.mem_map.mp hs with ⟨f, hf, rfl⟩
      have hc3 := hS_card3 f hf
      exact ⟨Finset.card_pos.mp (by omega), Finset.subset_univ _⟩
    · intro u _
      obtain ⟨f, hf, hu⟩ := hS_vertCov u
      exact ⟨pbtcTriFinset f, List.mem_map.mpr ⟨f, hf, rfl⟩, hu⟩
    · rw [show (Finset.univ : Finset (Fin S.n)).image ι = C from hι_img, hMapFS]
      exact hConn_C

  have hS_links : ∀ v : Fin S.n,
      IsPreconnected {w : Fin S.n → ℝ |
        ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧ w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v})} := by
    intro v
    let cells_v : List (Finset (Fin S.n)) :=
      (F_S.filter (fun s => decide (v ∈ s))).map (fun s => s \ {v})
    let V_v : Finset (Fin S.n) := Finset.univ.filter (fun u => ∃ s ∈ cells_v, u ∈ s)
    let lkEdges : List (Finset (Fin N)) :=
      (trisX.filter (fun f => decide (ι v ∈ f))).map (fun f => f \ {ι v})
    let lkVerts : Finset (Fin N) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)

    have hFiltV : F_C.filter (fun f => decide (ι v ∈ f)) =
        trisX.filter (fun f => decide (ι v ∈ f)) := by
      dsimp only [F_C]
      rw [List.filter_filter]
      refine List.filter_congr fun f hf_X => ?_
      by_cases hmem : ι v ∈ f
      · have hf_subC : f ⊆ C :=
          hTrap f hf_X ⟨ι v, Finset.mem_inter.mpr ⟨hmem, hι_mem v⟩⟩
        simp [hmem, hf_subC]
      · simp [hmem]

    have hCellsV_map : cells_v.map (fun e => e.image ι) = lkEdges := by
      dsimp only [lkEdges]
      rw [← hFiltV, ← hMapFS, List.filter_map]
      have hFiltFS : F_S.filter ((fun f => decide (ι v ∈ f)) ∘ fun s => s.image ι) =
          F_S.filter (fun s => decide (v ∈ s)) := by
        refine List.filter_congr fun s _ => ?_
        dsimp only [Function.comp_apply]
        exact decide_eq_decide.mpr hι_inj.mem_finset_image
      rw [hFiltFS]
      dsimp only [cells_v]
      rw [List.map_map, List.map_map]
      refine congrArg (fun g => List.map g (F_S.filter (fun s => decide (v ∈ s)))) ?_
      funext s
      dsimp only [Function.comp_apply]
      rw [Finset.image_sdiff s {v} hι_inj, Finset.image_singleton]

    have hVV_img : V_v.image ι = lkVerts := by
      ext x
      simp only [V_v, lkVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, ⟨s, hs, hus⟩, rfl⟩
        refine ⟨s.image ι, ?_, Finset.mem_image_of_mem ι hus⟩
        rw [← hCellsV_map]
        exact List.mem_map.mpr ⟨s, hs, rfl⟩
      · rintro ⟨e, he_lk, hxe⟩
        rw [← hCellsV_map] at he_lk
        rcases List.mem_map.mp he_lk with ⟨s, hs, rfl⟩
        rcases Finset.mem_image.mp hxe with ⟨u, hus, rfl⟩
        exact ⟨u, ⟨s, hs, hus⟩, rfl⟩

    have hLkSet_eq : {w : Fin S.n → ℝ | ∃ s ∈ cells_v, w ∈ zhSimplexCarrier S.n s} =
        {w : Fin S.n → ℝ |
          ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧
            w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v})} := by
      ext w
      simp only [cells_v, F_S, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨_, ⟨⟨f, hf, rfl⟩, hvf⟩, rfl⟩, hw⟩
        exact ⟨f, hf, hvf, hw⟩
      · rintro ⟨f, hf, hvf, hw⟩
        exact ⟨pbtcTriFinset f \ {v}, ⟨pbtcTriFinset f, ⟨⟨f, hf, rfl⟩, hvf⟩, rfl⟩, hw⟩

    rw [← hLkSet_eq]
    refine hPreconnPullback S.n N ι V_v cells_v hι_inj ?_ ?_ ?_
    · intro s hs
      rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
      obtain ⟨ht_FS, hvt_dec⟩ := List.mem_filter.mp ht_filt
      have hvt : v ∈ t := of_decide_eq_true hvt_dec
      rcases List.mem_map.mp ht_FS with ⟨f, hf_S, rfl⟩
      have hc3 := hS_card3 f hf_S
      have hc2 : (pbtcTriFinset f \ {v}).card = 2 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvt, hc3]
      refine ⟨Finset.card_pos.mp (by omega), fun u hu => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, pbtcTriFinset f \ {v}, hs, hu⟩
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · rw [hVV_img, hCellsV_map]
      exact hLinkConn (ι v) (hι_mem v)

  have hPushEq : pbtcPushLinear ι '' S.carrier = surf2Carrier N F_C := by
    rw [← hSCarr_eq, hPushCarrier S.n N ι F_S hι_inj, hMapFS]

  exact ⟨S, ι,
    ⟨⟨hStris_ne, hFS_nodup, hS_card3, hS_vertCov, hS_edgeMult2, hS_noDupDir, hS_links⟩,
      hS_preconn, hS_chi2⟩,
    hι_inj, hι_img, hPushEq⟩


theorem cut2e_terminal_annulus_and_spheres_from_measure_zero : (∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      let chi : ℤ := (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)
      Even chi ∧ chi ≤ 2) →
    ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (cyc_m_raw cyc_p_raw : List (Fin K₁.n))
      (oriTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_y₂ : Fin K₁.n → Fin K₁.n → ℝ),
      IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 →
      cut2CompMeasure K₁ X₀_1 = 0 →
      (∀ C ∈ fc1SurfComps K₁ X₀_1, ∀ t ∈ K₁.tets,
        (zhTetFinset t ∩ C).Nonempty → zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ C) →
      Set.BijOn y₂_1 (surf2BdryCarrier K₁.n (fc1SurfTris K₁ X₀_1) ∩ T_K1_p) Set.univ →
      Cut2SHCoOrientAndBdrySpec K₁ T_K1_m T_K1_p X₀_1 ψ_1 y₂_1 c₁ cyc_m_raw cyc_p_raw oriTris δ_y₂ →
      ∃ (s₂ : ℝ)
        (C_ann : Finset (Fin K₁.n))
        (tris_ann : List (CombTri C_ann.card))
        (cyc_m cyc_p : List (Fin C_ann.card))
        (z_m : Fin (cyc_m.length + 1) → ℝ)
        (z_p : Fin (cyc_p.length + 1) → ℝ)
        (m_sph : ℕ)
        (S_sph : Fin m_sph → PBTCCombSurf2)
        (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n),
        let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
        let F_ann := (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
        (s₂ = 1 ∨ s₂ = -1) ∧
        C_ann ∈ fc1SurfComps K₁ X₀_1 ∧
        C_ann ⊆ X₀_1 ∧
        IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p ∧
        (∀ f : Finset (Fin K₁.n),
          f ∈ F_ann ↔ ∃ τ ∈ tris_ann, f = {vAnn τ.1, vAnn τ.2.1, vAnn τ.2.2}) ∧
        (∀ u ∈ cyc_m, Pi.single (vAnn u) (1 : ℝ) ∈ T_K1_m) ∧
        (∀ u ∈ cyc_p, Pi.single (vAnn u) (1 : ℝ) ∈ T_K1_p) ∧
        (∀ u : Fin C_ann.card, u ∉ cyc_m → u ∉ cyc_p →
          ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → vAnn u ∉ f_b) ∧
        z_m (Fin.last cyc_m.length) = z_m 0 + 1 ∧
        z_p (Fin.last cyc_p.length) = z_p 0 + 1 ∧
        (∀ i : Fin cyc_m.length,
          z_m i.castSucc < z_m i.succ ∧
          z_m i.succ - z_m i.castSucc < 1 / 8 ∧
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            let w := (1 - α) • Pi.single (vAnn (cyc_m[i.val]'i.isLt)) (1 : ℝ) +
                     α • Pi.single (vAnn (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) (1 : ℝ)
            w ∈ T_K1_m ∧ y₂_1 w = QuotientAddGroup.mk (s₂ * ((1 - α) * z_m i.castSucc + α * z_m i.succ))) ∧
        (∀ i : Fin cyc_p.length,
          z_p i.castSucc < z_p i.succ ∧
          z_p i.succ - z_p i.castSucc < 1 / 8 ∧
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            let w := (1 - α) • Pi.single (vAnn (cyc_p[i.val]'i.isLt)) (1 : ℝ) +
                     α • Pi.single (vAnn (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) (1 : ℝ)
            w ∈ T_K1_p ∧ y₂_1 w = QuotientAddGroup.mk (s₂ * ((1 - α) * z_p i.castSucc + α * z_p i.succ))) ∧
        (∀ t ∈ K₁.tets, (zhTetFinset t ∩ C_ann).Nonempty → zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ C_ann) ∧
        (∀ j : Fin m_sph,
          IsPBTCComb2Sphere (S_sph j) ∧
          Function.Injective (ι_sph j) ∧
          Finset.univ.image (ι_sph j) ∈ (fc1SurfComps K₁ X₀_1).erase C_ann ∧
          (∀ t ∈ K₁.tets, (zhTetFinset t ∩ Finset.univ.image (ι_sph j)).Nonempty →
            zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ Finset.univ.image (ι_sph j)) ∧
          (∀ i : Fin (S_sph j).n, ∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → ι_sph j i ∉ f_b) ∧
          pbtcPushLinear (ι_sph j) '' (S_sph j).carrier =
            surf2Carrier K₁.n ((fc1SurfTris K₁ X₀_1).filter
              (fun f => decide (f ⊆ Finset.univ.image (ι_sph j))))) ∧
        (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
          Disjoint (Finset.univ.image (ι_sph j₁)) (Finset.univ.image (ι_sph j₂)) ∧
          ∀ t ∈ K₁.tets, ¬ ((zhTetFinset t ∩ Finset.univ.image (ι_sph j₁)).Nonempty ∧
                            (zhTetFinset t ∩ Finset.univ.image (ι_sph j₂)).Nonempty)) ∧
        X₀_1 = C_ann ∪ Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph j)) :=
by
  intro hClosedEuler W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
    T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ v_r2_1 v_r3_1 X₀_1
    ψ_1 y₂_1 cyc_m_raw cyc_p_raw oriTris δ_y₂
    hSlice hMeas0 hIso hBij_Bp hCoSpec
  obtain ⟨_, _, _, _, _, hFC1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hTetAff, _, hVerts_X, _, hNoFullTet, _,
    hBdryVert_iff, hBdryEdge_iff, hBdryCarr_sub,
    ⟨h_K₁, hh_on_X, hh_tet, hh_tri⟩, hEdgeMult, hLinkSpec⟩ := hSlice
  obtain ⟨_, _, _, _, _, _, hBm_eq, hBij_Bm,
    hLen_m, hNodup_m, hLen_p, hNodup_p, hDisj_mp_raw, hBdry_union,
    hMem_m_iff, hMem_p_iff, hStep_m_in_Em, hStep_p_in_Ep,
    hCard_Em, hCard_Ep, hTrisX_nodup, hOri_map, hOri_uniq, hOri_int,
    hOri_cyc_m, hOri_cyc_p, hDelta_skew, hDelta_tri, hDelta_edge,
    _, _, hComps_spec⟩ := hCoSpec
  let trisX := fc1SurfTris K₁ X₀_1
  let B_m := surf2BdryCarrier K₁.n trisX ∩ T_K1_m
  let B_p := surf2BdryCarrier K₁.n trisX ∩ T_K1_p
  let E_m := (surf2BdryEdges K₁.n trisX).filter (fun e => e ⊆ cyc_m_raw.toFinset)
  let E_p := (surf2BdryEdges K₁.n trisX).filter (fun e => e ⊆ cyc_p_raw.toFinset)
  have hTriSpec : ∀ f ∈ trisX, f.card = 3 ∧ ∃ t ∈ K₁.tets, f ⊆ zhTetFinset t := by
    intro f hf
    rcases List.mem_filter.mp hf with ⟨hpow, hdec⟩
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_toList.mp hpow)).2,
      of_decide_eq_true hdec⟩
  have hConeCap := (cut2ad_two_sided_ori_and_two_cycle_cone_cap K₁ X₀_1 c₁ h_K₁
    hFC1 hVerts_X hNoFullTet hBdryEdge_iff hh_on_X
    (fun t ht hne => ⟨(hh_tet t ht hne).1, (hh_tet t ht hne).2.2⟩)
    hh_tri hEdgeMult hLinkSpec).2
  obtain ⟨C_ann, hC_ann_mem, hC_ann_sub, hF_ann_bdry, hCyc_m_sub, hCyc_p_sub,
    hChi_ann, hComps_disj, hComps_biUnion, hRem_spec⟩ :=
    cut2e_comps_partition_and_zero_measure_euler hClosedEuler K₁ X₀_1 cyc_m_raw cyc_p_raw
      hVerts_X hMeas0 hLen_m hNodup_m hLen_p hNodup_p hDisj_mp_raw hBdry_union
      hMem_m_iff hMem_p_iff hStep_m_in_Em hStep_p_in_Ep hComps_spec hConeCap
  obtain ⟨hCann_ne, _, hFann_ne, hVerts_Fann, hConn_Cann, hTrap_Cann, _⟩ :=
    hComps_spec C_ann hC_ann_mem
  have hs3_raw := @cut2e_reindex_ori_annulus_and_stokes_sum
    K₁.n C_ann cyc_m_raw cyc_p_raw oriTris δ_y₂
  dsimp only at hs3_raw
  rw [hOri_map] at hs3_raw
  obtain ⟨tris_ann, cyc_m, cyc_p, hOriAnn, hFann_iff, hMem_cycm_iff, hMem_cycp_iff,
    hStep_cycm_Em, hStep_cycp_Ep, hStokes_eq⟩ :=
    hs3_raw hCann_ne hFann_ne hTrisX_nodup (fun f hf => (hTriSpec f hf).1)
      hVerts_Fann hConn_Cann hTrap_Cann hLen_m hNodup_m hLen_p hNodup_p
      hDisj_mp_raw hCyc_m_sub hCyc_p_sub hBdry_union hF_ann_bdry
      hMem_m_iff hMem_p_iff hStep_m_in_Em hCard_Em hStep_p_in_Ep hCard_Ep
      hOri_uniq hOri_int hOri_cyc_m hOri_cyc_p
      (fun v hv => hLinkSpec v (hC_ann_sub hv))
      hChi_ann hDelta_skew hDelta_tri
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  have hvAnn_inj : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective
  have hSingleMem : ∀ {s : Finset (Fin K₁.n)} {u : Fin K₁.n},
      u ∈ s → Pi.single u (1 : ℝ) ∈ simplexCarrier K₁.n s := by
    intro s u hu
    refine ⟨fun i => ?_, by simp, fun i hi => ?_⟩
    · rcases eq_or_ne i u with rfl | hne <;> simp [*]
    · rcases eq_or_ne i u with rfl | hne
      · exact absurd hu hi
      · simp [hne]
  have hSegMem : ∀ (u v : Fin K₁.n) {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ) ∈
        simplexCarrier K₁.n {u, v} := by
    intro u v α hα
    have h1m : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hu_nn : ∀ i : Fin K₁.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin K₁.n → ℝ) i := by
      intro i; rcases eq_or_ne i u with rfl | hne <;> simp [*]
    have hv_nn : ∀ i : Fin K₁.n, 0 ≤ (Pi.single v (1 : ℝ) : Fin K₁.n → ℝ) i := by
      intro i; rcases eq_or_ne i v with rfl | hne <;> simp [*]
    refine ⟨fun i => add_nonneg (mul_nonneg h1m (hu_nn i)) (mul_nonneg hα.1 (hv_nn i)),
      ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp
    · have hiu : i ≠ u := fun h => hi (by simp [h])
      have hiv : i ≠ v := fun h => hi (by simp [h])
      simp [hiu, hiv]
  have hEm_sub_Bm : ∀ e ∈ E_m, simplexCarrier K₁.n e ⊆ B_m := by
    intro e he w hw
    dsimp [B_m, trisX]
    rw [hBm_eq]
    exact ⟨e, he, hw⟩
  have hEp_sub_Bp : ∀ e ∈ E_p, simplexCarrier K₁.n e ⊆ B_p := by
    intro e he w hw
    obtain ⟨he_bdry, he_sub_p⟩ := Finset.mem_filter.mp he
    have hw_bdry : w ∈ surf2BdryCarrier K₁.n trisX := ⟨e, he_bdry, hw⟩
    rcases hBdryCarr_sub w hw_bdry with hw_m | hw_p
    · exfalso
      have hw_Bm : w ∈ surf2BdryCarrier K₁.n (fc1SurfTris K₁ X₀_1) ∩ T_K1_m := ⟨hw_bdry, hw_m⟩
      rw [hBm_eq] at hw_Bm
      rcases hw_Bm with ⟨e', he', hw'⟩
      obtain ⟨_, he'_sub_m⟩ := Finset.mem_filter.mp he'
      have hsum_ne : ∑ i ∈ (Finset.univ : Finset (Fin K₁.n)), w i ≠ 0 := by
        rw [hw.2.1]; norm_num
      obtain ⟨i, _, hwi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hi_e : i ∈ e := by by_contra hni; exact hwi (hw.2.2 i hni)
      have hi_e' : i ∈ e' := by by_contra hni; exact hwi (hw'.2.2 i hni)
      exact Finset.disjoint_left.mp hDisj_mp_raw (he'_sub_m hi_e') (he_sub_p hi_e)
    · exact ⟨hw_bdry, hw_p⟩
  obtain ⟨hs4_bound, hs4_lift⟩ := cut2e_addcircle_inj_cycle_unit_winding_and_lift
  have hTetAff_m : ∀ t ∈ K₁.tets, ∃ m_t : R3 →ᵃ[ℝ] ℝ,
      (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |m_t u - m_t v| < 1 / 8) ∧
      (∀ u ∈ stdTetSet3, y₂_1 (zhStdTetEmbed K₁.n t u) = QuotientAddGroup.mk (m_t u)) := by
    intro t ht
    obtain ⟨_, m_t, hdiff, heval⟩ := hTetAff t ht
    exact ⟨m_t, fun u hu v hv => (hdiff u hu v hv).2, fun u hu => (heval u hu).2⟩
  have hEdgeDeltaLt : ∀ e ∈ surf2Edges K₁.n trisX, ∀ u ∈ e, ∀ v ∈ e, |δ_y₂ u v| < 1 / 8 := by
    intro e he u hu v hv
    obtain ⟨_, f, hf_mem, hef_sub⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨_, t, ht_mem, hft_sub⟩ := hTriSpec f hf_mem
    exact hs4_bound K₁ y₂_1 δ_y₂ hTetAff_m u v
      ⟨t, ht_mem, hft_sub (hef_sub hu), hft_sub (hef_sub hv)⟩
      (hDelta_edge e he u hu v hv)
  have ⟨_, _, _, _, _, _, hLen_cycm, hLen_cycp, hNodup_cycm, hNodup_cycp, _⟩ := hOriAnn
  have hStepSpec_p : ∀ k : Fin cyc_p.length,
      let u := vAnn (cyc_p[k.val]'k.isLt)
      let v := vAnn (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      simplexCarrier K₁.n {u, v} ⊆ B_p ∧
      |δ_y₂ u v| < 1 / 8 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        y₂_1 ((1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ)) =
          y₂_1 (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (α * δ_y₂ u v) := by
    intro k
    have he_Ep := hStep_cycp_Ep k
    have he_surf : ({vAnn (cyc_p[k.val]'k.isLt),
        vAnn (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))} :
          Finset (Fin K₁.n)) ∈ surf2Edges K₁.n trisX :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he_Ep).1).1
    refine ⟨hEp_sub_Bp _ he_Ep,
      hEdgeDeltaLt _ he_surf _ (by simp) _ (by simp),
      hDelta_edge _ he_surf _ (by simp) _ (by simp)⟩
  have hStepSpec_m : ∀ k : Fin cyc_m.length,
      let u := vAnn (cyc_m[k.val]'k.isLt)
      let v := vAnn (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      simplexCarrier K₁.n {u, v} ⊆ B_m ∧
      |δ_y₂ u v| < 1 / 8 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        y₂_1 ((1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ)) =
          y₂_1 (Pi.single u (1 : ℝ)) + QuotientAddGroup.mk (α * δ_y₂ u v) := by
    intro k
    have he_Em := hStep_cycm_Em k
    have he_surf : ({vAnn (cyc_m[k.val]'k.isLt),
        vAnn (cyc_m[(k.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))} :
          Finset (Fin K₁.n)) ∈ surf2Edges K₁.n trisX :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he_Em).1).1
    refine ⟨hEm_sub_Bm _ he_Em,
      hEdgeDeltaLt _ he_surf _ (by simp) _ (by simp),
      hDelta_edge _ he_surf _ (by simp) _ (by simp)⟩
  obtain ⟨hDelta_p_pm, hLift_p⟩ :=
    hs4_lift K₁.n C_ann.card vAnn cyc_p B_p y₂_1 δ_y₂
      hvAnn_inj hLen_cycp hNodup_cycp hBij_Bp.injOn hStepSpec_p
  obtain ⟨_, hLift_m⟩ :=
    hs4_lift K₁.n C_ann.card vAnn cyc_m B_m y₂_1 δ_y₂
      hvAnn_inj hLen_cycm hNodup_cycm hBij_Bm.injOn hStepSpec_m
  let s₂ : ℝ := ∑ k : Fin cyc_p.length,
    δ_y₂ (vAnn (cyc_p[k.val]'k.isLt))
      (vAnn (cyc_p[(k.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))
  obtain ⟨z_p, hzp_end, hzp_step⟩ := hLift_p s₂ rfl
  obtain ⟨z_m, hzm_end, hzm_step⟩ := hLift_m s₂ hStokes_eq.symm
  let remComps := (fc1SurfComps K₁ X₀_1).erase C_ann
  let m_sph : ℕ := remComps.card
  let eSph : Fin m_sph ≃ ↥remComps := remComps.equivFin.symm
  have hs5_all : ∀ j : Fin m_sph,
      let C_j := (eSph j).1
      let F_Cj := trisX.filter (fun f => decide (f ⊆ C_j))
      ∃ (S : PBTCCombSurf2) (ι : Fin S.n → Fin K₁.n),
        IsPBTCComb2Sphere S ∧
        Function.Injective ι ∧
        Finset.univ.image ι = C_j ∧
        pbtcPushLinear ι '' S.carrier = surf2Carrier K₁.n F_Cj := by
    intro j
    have hCj_rem : (eSph j).1 ∈ remComps := (eSph j).2
    have hCj_mem : (eSph j).1 ∈ fc1SurfComps K₁ X₀_1 := (Finset.mem_erase.mp hCj_rem).2
    obtain ⟨hCj_ne, hCj_sub, hFCj_ne, hVerts_FCj, hConn_Cj, hTrap_Cj, _⟩ :=
      hComps_spec (eSph j).1 hCj_mem
    obtain ⟨hCj_bdry0, hCj_chi2⟩ := hRem_spec (eSph j).1 hCj_rem
    have hs5_j := @cut2e_closed_comp_to_pbtc_comb_2sphere K₁.n (eSph j).1 oriTris
    dsimp only at hs5_j
    rw [hOri_map] at hs5_j
    exact hs5_j hCj_ne hFCj_ne hTrisX_nodup (fun f hf => (hTriSpec f hf).1)
      hVerts_FCj hConn_Cj hTrap_Cj hCj_bdry0 hEdgeMult hOri_uniq
      (fun v hv => (hLinkSpec v (hCj_sub hv)).1) hCj_chi2
  let S_sph : Fin m_sph → PBTCCombSurf2 := fun j => Classical.choose (hs5_all j)
  let ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n :=
    fun j => Classical.choose (Classical.choose_spec (hs5_all j))
  have hSph_spec : ∀ j : Fin m_sph,
      IsPBTCComb2Sphere (S_sph j) ∧
      Function.Injective (ι_sph j) ∧
      Finset.univ.image (ι_sph j) = (eSph j).1 ∧
      pbtcPushLinear (ι_sph j) '' (S_sph j).carrier =
        surf2Carrier K₁.n (trisX.filter (fun f => decide (f ⊆ (eSph j).1))) :=
    fun j => Classical.choose_spec (Classical.choose_spec (hs5_all j))
  refine ⟨s₂, C_ann, tris_ann, cyc_m, cyc_p, z_m, z_p, m_sph, S_sph, ι_sph,
    hDelta_p_pm, hC_ann_mem, hC_ann_sub, hOriAnn, hFann_iff,
    ?_, ?_, ?_, hzm_end, hzp_end, ?_, ?_, hIso C_ann hC_ann_mem, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨e, he_Em, hve⟩ := (hMem_m_iff (vAnn u)).mp ((hMem_cycm_iff u).mp hu)
    exact (hEm_sub_Bm e he_Em (hSingleMem hve)).2
  · intro u hu
    obtain ⟨e, he_Ep, hve⟩ := (hMem_p_iff (vAnn u)).mp ((hMem_cycp_iff u).mp hu)
    exact (hEp_sub_Bp e he_Ep (hSingleMem hve)).2
  · intro u hnm hnp f_b hfb hv_fb
    have hv_X : vAnn u ∈ X₀_1 := hC_ann_sub (C_ann.equivFin.symm u).2
    obtain ⟨e, he_bdry, hve⟩ := (hBdryVert_iff (vAnn u) hv_X).mp ⟨f_b, hfb, hv_fb⟩
    rw [hBdry_union] at he_bdry
    rcases Finset.mem_union.mp he_bdry with he_Em | he_Ep
    · exact hnm ((hMem_cycm_iff u).mpr ((hMem_m_iff (vAnn u)).mpr ⟨e, he_Em, hve⟩))
    · exact hnp ((hMem_cycp_iff u).mpr ((hMem_p_iff (vAnn u)).mpr ⟨e, he_Ep, hve⟩))
  · intro i
    obtain ⟨h1, h2, h3⟩ := hzm_step i
    refine ⟨h1, h2, fun α hα => ⟨?_, h3 α hα⟩⟩
    exact (hEm_sub_Bm _ (hStep_cycm_Em i) (hSegMem _ _ hα)).2
  · intro i
    obtain ⟨h1, h2, h3⟩ := hzp_step i
    refine ⟨h1, h2, fun α hα => ⟨?_, h3 α hα⟩⟩
    exact (hEp_sub_Bp _ (hStep_cycp_Ep i) (hSegMem _ _ hα)).2
  · intro j
    obtain ⟨hSp, hInj, hImg, hCarr⟩ := hSph_spec j
    have hCj_rem : (eSph j).1 ∈ remComps := (eSph j).2
    obtain ⟨hCj_ne_ann, hCj_mem⟩ := Finset.mem_erase.mp hCj_rem
    have hCj_sub : (eSph j).1 ⊆ X₀_1 := (hComps_spec (eSph j).1 hCj_mem).2.1
    refine ⟨hSp, hInj, ?_, ?_, ?_, ?_⟩
    · rw [hImg]; exact hCj_rem
    · rw [hImg]; exact hIso (eSph j).1 hCj_mem
    · intro i f_b hfb hv_fb
      have hv_Cj : ι_sph j i ∈ (eSph j).1 := by
        rw [← hImg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨e, he_bdry, hve⟩ :=
        (hBdryVert_iff (ι_sph j i) (hCj_sub hv_Cj)).mp ⟨f_b, hfb, hv_fb⟩
      rw [hBdry_union] at he_bdry
      have hv_Cann : ι_sph j i ∈ C_ann := by
        rcases Finset.mem_union.mp he_bdry with he_Em | he_Ep
        · exact hCyc_m_sub ((Finset.mem_filter.mp he_Em).2 hve)
        · exact hCyc_p_sub ((Finset.mem_filter.mp he_Ep).2 hve)
      exact Finset.disjoint_left.mp
        (hComps_disj (eSph j).1 hCj_mem C_ann hC_ann_mem hCj_ne_ann) hv_Cj hv_Cann
    · rw [hImg]; exact hCarr
  · intro j₁ j₂ hj12
    have hImg1 := (hSph_spec j₁).2.2.1
    have hImg2 := (hSph_spec j₂).2.2.1
    rw [hImg1, hImg2]
    have hC1_mem : (eSph j₁).1 ∈ fc1SurfComps K₁ X₀_1 := (Finset.mem_erase.mp (eSph j₁).2).2
    have hC2_mem : (eSph j₂).1 ∈ fc1SurfComps K₁ X₀_1 := (Finset.mem_erase.mp (eSph j₂).2).2
    have hC2_sub : (eSph j₂).1 ⊆ X₀_1 := (hComps_spec (eSph j₂).1 hC2_mem).2.1
    have hC12_ne : (eSph j₁).1 ≠ (eSph j₂).1 :=
      fun h => hj12 (eSph.injective (Subtype.ext h))
    have hDisj12 := hComps_disj (eSph j₁).1 hC1_mem (eSph j₂).1 hC2_mem hC12_ne
    refine ⟨hDisj12, fun t ht ⟨hne1, ⟨x, hx⟩⟩ => ?_⟩
    obtain ⟨hxt, hxC2⟩ := Finset.mem_inter.mp hx
    have hx_X : x ∈ zhTetFinset t ∩ X₀_1 := Finset.mem_inter.mpr ⟨hxt, hC2_sub hxC2⟩
    rw [hIso (eSph j₁).1 hC1_mem t ht hne1] at hx_X
    exact Finset.disjoint_left.mp hDisj12 (Finset.mem_inter.mp hx_X).2 hxC2
  · ext x
    constructor
    · intro hx
      rw [← hComps_biUnion, Finset.mem_biUnion] at hx
      rcases hx with ⟨C, hC_mem, hxC⟩
      by_cases hEq : C = C_ann
      · subst hEq; exact Finset.mem_union_left _ hxC
      · have hCr : C ∈ remComps := Finset.mem_erase.mpr ⟨hEq, hC_mem⟩
        let j : Fin m_sph := eSph.symm ⟨C, hCr⟩
        have hj_eq : Finset.univ.image (ι_sph j) = C := by
          rw [(hSph_spec j).2.2.1]
          exact congrArg Subtype.val (eSph.apply_symm_apply ⟨C, hCr⟩)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        rwa [hj_eq]
    · intro hx
      rcases Finset.mem_union.mp hx with hx_ann | hx_sph
      · exact hC_ann_sub hx_ann
      · rcases Finset.mem_biUnion.mp hx_sph with ⟨j, _, hxj⟩
        rw [(hSph_spec j).2.2.1] at hxj
        have hCj_mem : (eSph j).1 ∈ fc1SurfComps K₁ X₀_1 := (Finset.mem_erase.mp (eSph j).2).2
        exact (hComps_spec (eSph j).1 hCj_mem).2.1 hxj


theorem cut2e_terminal_comps_and_local_sd_rel : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ S : PBTCCombSurf2, IsPBTCClosedOrientSurf2 S → IsPreconnected S.carrier → pecsSurfEuler S ≤ 2) →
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
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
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
      ∃ (K₁ : ZHCombMan3)
        (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
        (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
        (X₀_1 : Finset (Fin K₁.n))
        (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
        (h_1 : Fin K₁.n → ℝ)
        (s₂ : ℝ)
        (C_ann : Finset (Fin K₁.n))
        (tris_ann : List (CombTri C_ann.card))
        (cyc_m cyc_p : List (Fin C_ann.card))
        (z_m : Fin (cyc_m.length + 1) → ℝ)
        (z_p : Fin (cyc_p.length + 1) → ℝ)
        (m_sph : ℕ)
        (S_sph : Fin m_sph → PBTCCombSurf2)
        (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n),
        IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
          C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph :=
by
  intro _hEquiv _hEulerLe2 W₁₁ M₁_ext K t₀ ι₁_ext ι_K X₁ T'_minus T'_plus T_K_m T_K_p S_mid_K
    g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ v_r2_K v_r3_K X₀ ψ_K y₂_K P₁
    _hMan_W _ht₀ _hMan_M hInj_ι1 _hComp_X1 hX1_inter hDisj_T
    hg_cont hg_inv_cont hg_maps hg_inv_maps hg_left hg_right hg_minus hg_plus
    _hφ1_cont _hφ1_zero _hφ1_aff hSlice_K hMeas0
  have hFC1_K : IsFC1CombMan3 K := hSlice_K.2.2.2.2.2.1
  obtain ⟨hFull, hEdgeBisect⟩ :=
    c2is_bdry_fullness_and_weighted_edge_bisect
      fc1imb_surf2_relabel_and_cycle_susp
      fc1imb_surf2_interior_edge_subdiv
      c2is_surf2_path_susp_and_bdry_edge_subdiv
  obtain ⟨hTetStep, hFaceStep⟩ :=
    cut2e_tet_and_face_stellar_with_bdry
      hFull
      fc1imb_surf2_relabel_and_cycle_susp.1
      fc1imb_surf2_relabel_and_cycle_susp.2
      fc1imb_surf2_interior_edge_subdiv
      c2is_surf2_path_susp_and_bdry_edge_subdiv.2
      fc1tpsd_surf2_tri_subdiv
  let U_act : Finset (Fin K.n) :=
    Finset.univ.filter (fun z : Fin K.n => ∃ t ∈ K.tets, z ∈ zhTetFinset t ∧ (zhTetFinset t ∩ X₀).Nonempty)
  let V_fix : Finset (Fin K.n) := Finset.univ \ U_act
  rcases cut2e_local_sd_rel_with_bdry_and_shell hTetStep hFaceStep hEdgeBisect K V_fix hFC1_K with
    ⟨K₁, π_sd, σ_sd, τ_of, q_orig, hFC1_1, hCont_σ, hMaps_π, hMaps_σ, hLeftInv_σ, hRightInv_σ,
     hBdry_π, hInj_τ, hVert_τ, hSing_q, hRange_τ, hParent_1, hFixed_mem, hFixed_uniq,
     hFlag_fwd, hFlag_bwd, hBdryFace_1⟩
  rcases cut2e_sd1_slice_transfer_and_measure_eq W₁₁ M₁_ext K K₁ t₀ ι₁_ext ι_K X₁ T'_minus T'_plus
      T_K_m T_K_p S_mid_K g'₁_slab φ₁ r₂ r₃ c₁ v_r2_K v_r3_K X₀ ψ_K y₂_K π_sd σ_sd τ_of q_orig
      hSlice_K hFC1_1 hCont_σ hMaps_π hMaps_σ hLeftInv_σ hRightInv_σ hBdry_π hInj_τ hVert_τ
      hSing_q hRange_τ hParent_1 hFixed_mem hFixed_uniq hFlag_fwd hFlag_bwd hBdryFace_1 with
    ⟨ι_K₁, T_K1_m, T_K1_p, S_mid_1, v_r2_1, v_r3_1, X₀_1, ψ_1, y₂_1, h_1,
     hSlice_1, hP14, hP15, hP16, hP17, hIso_1, hMeas_eq⟩
  have hMeas0_1 : cut2CompMeasure K₁ X₀_1 = 0 := hMeas_eq.trans hMeas0
  rcases cut2sh_co_periph_circle_slices_and_two_bdry_cycles
      pecs_two_regular_graph_cycle_walk W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus
      g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ hX1_inter hg_left hg_minus hg_plus
      K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 hSlice_1 with
    ⟨_, _, _, _, _, _, hBij_Bp, _⟩
  rcases cut2sh_rn_co_orient_and_two_bdry_cycles
      pecs_two_regular_graph_cycle_walk W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus
      g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ hInj_ι1 hX1_inter hDisj_T
      hg_cont hg_inv_cont hg_maps hg_inv_maps hg_left hg_right hg_minus hg_plus
      K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 hSlice_1 with
    ⟨cyc_m_raw, cyc_p_raw, oriTris, δ_y₂, hCoSpec⟩
  rcases cut2e_terminal_annulus_and_spheres_from_measure_zero
      cut2ad_coherent_closed_surf_even_and_le_two W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1
      cyc_m_raw cyc_p_raw oriTris δ_y₂ hSlice_1 hMeas0_1 hIso_1 hBij_Bp hCoSpec with
    ⟨s₂, C_ann, tris_ann, cyc_m, cyc_p, z_m, z_p, m_sph, S_sph, ι_sph,
     hs2, hCann_mem, hCann_sub, hOriAnn, hFann, hCycm_Tm, hCycp_Tp, hInt_noBdry,
     hzm_last, hzp_last, hzm_step, hzp_step, hCann_iso, hSph_spec, hSph_disj, hX0_part⟩
  exact ⟨K₁, ι_K₁, T_K1_m, T_K1_p, S_mid_1, v_r2_1, v_r3_1, X₀_1, ψ_1, y₂_1, h_1,
    s₂, C_ann, tris_ann, cyc_m, cyc_p, z_m, z_p, m_sph, S_sph, ι_sph,
    hSlice_1, hs2, hCann_mem, hCann_sub, hOriAnn, hFann, hCycm_Tm, hCycp_Tp, hInt_noBdry,
    hzm_last, hzp_last, hzm_step, hzp_step, hP14, hP15, hP16, hP17,
    hCann_iso, hSph_spec, hSph_disj, hX0_part⟩


theorem cut2ea_bary_sd_comb_and_euler : ∀ (V : ℕ) (S : List (CombTri V)) (c_m c_p : List (Fin V)),
      IsCut2EOriAnnulus2 V S c_m c_p →
      Cut2EASdCombSpec V S c_m c_p :=
by
  have hNodupFlatMapUniq : ∀ {α β : Type} (l : List α) (f : α → List β),
      l.Nodup → (l.flatMap f).Nodup →
      ∀ x ∈ l, ∀ y ∈ l, ∀ z : β, z ∈ f x → z ∈ f y → x = y := by
    intro α β l f hl hfl
    induction l with
    | nil =>
        intro x hx
        cases hx
    | cons a as ih =>
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons, List.nodup_append] at hfl
        intro x hx y hy z hzx hzy
        rcases List.mem_cons.mp hx with rfl | hx_as <;>
          rcases List.mem_cons.mp hy with rfl | hy_as
        · rfl
        · exfalso
          exact hfl.2.2 z hzx z (List.mem_flatMap.mpr ⟨y, hy_as, hzy⟩) rfl
        · exfalso
          exact hfl.2.2 z hzy z (List.mem_flatMap.mpr ⟨x, hx_as, hzx⟩) rfl
        · exact ih hl.2 hfl.2.1 x hx_as y hy_as z hzx hzy

  have hPairFlatMap : ∀ {α β : Type} (l : List α) (g₁ g₂ : α → β),
      let M := l.flatMap (fun x => [g₁ x, g₂ x])
      M.length = 2 * l.length ∧
      ∀ (r : ℕ) (hr : r < l.length) (h0 : 2 * r < M.length) (h1 : 2 * r + 1 < M.length),
        M[2 * r]'h0 = g₁ (l[r]'hr) ∧ M[2 * r + 1]'h1 = g₂ (l[r]'hr) := by
    intro α β l g₁ g₂
    induction l with
    | nil =>
        refine ⟨rfl, fun r hr => ?_⟩
        cases hr
    | cons x xs ih =>
        dsimp only
        refine ⟨?_, ?_⟩
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
            ih.1]
          omega
        · intro r hr h0 h1
          cases r with
          | zero =>
              exact ⟨rfl, rfl⟩
          | succ r' =>
              have hr' : r' < xs.length := Nat.lt_of_succ_lt_succ hr
              have h0' : 2 * r' < (xs.flatMap (fun x => [g₁ x, g₂ x])).length := by
                simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.length_cons] at h0
                omega
              have h1' : 2 * r' + 1 < (xs.flatMap (fun x => [g₁ x, g₂ x])).length := by
                simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.length_cons] at h1
                omega
              exact ih.2 r' hr' h0' h1'

  have hMMP_symm : ∀ {nV : ℕ} (a b : Fin nV),
      fc1tpbMinMaxPair a b = fc1tpbMinMaxPair b a := by
    intro nV a b
    unfold fc1tpbMinMaxPair
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [if_pos hab, if_neg (lt_asymm hab)]
    · rfl
    · rw [if_neg (lt_asymm hba), if_pos hba]

  have hMMP_lt_pair : ∀ {nV : ℕ} {a b : Fin nV}, a ≠ b →
      (fc1tpbMinMaxPair a b).1 < (fc1tpbMinMaxPair a b).2 ∧
      ({(fc1tpbMinMaxPair a b).1, (fc1tpbMinMaxPair a b).2} : Finset (Fin nV)) = {a, b} := by
    intro nV a b hne
    unfold fc1tpbMinMaxPair
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [if_pos hab]
      exact ⟨hab, rfl⟩
    · exact absurd rfl hne
    · rw [if_neg (lt_asymm hba)]
      exact ⟨hba, Finset.pair_comm b a⟩

  have hOrdPair_eq : ∀ {nV : ℕ} {p₁ p₂ : Fin nV × Fin nV},
      p₁.1 < p₁.2 → p₂.1 < p₂.2 →
      ({p₁.1, p₁.2} : Finset (Fin nV)) = {p₂.1, p₂.2} → p₁ = p₂ := by
    intro nV p₁ p₂ hp1 hp2 hEq
    have hm11 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin nV)) := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    have hm12 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin nV)) := by
      rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hm21 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin nV)) := by
      rw [hEq]; exact Finset.mem_insert_self _ _
    have hm22 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin nV)) := by
      rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm11 hm12 hm21 hm22
    have hlt1 : p₁.1.val < p₁.2.val := hp1
    have hlt2 : p₂.1.val < p₂.2.val := hp2
    have hv1 : p₁.1.val = p₂.1.val := by
      rcases hm11 with h | h <;> rcases hm21 with h' | h' <;>
        simp only [Fin.ext_iff] at h h' <;> omega
    have hv2 : p₁.2.val = p₂.2.val := by
      rcases hm12 with h | h <;> rcases hm22 with h' | h' <;>
        simp only [Fin.ext_iff] at h h' <;> omega
    exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)

  have hBdryNodupLen : ∀ {nV : ℕ} (cm cp : List (Fin nV)),
      cm.Nodup → cp.Nodup → (∀ u ∈ cm, u ∉ cp) →
      let B := cut2eCycleDirEdges cp ++ (cut2eCycleDirEdges cm).map Prod.swap
      B.Nodup ∧ B.length = cp.length + cm.length := by
    intro nV cm cp hcm_nd hcp_nd hdisj
    have hCycNd : ∀ (C : List (Fin nV)), C.Nodup →
        (cut2eCycleDirEdges C).Nodup ∧ (cut2eCycleDirEdges C).length = C.length := by
      intro C hC
      refine ⟨?_, by simp [cut2eCycleDirEdges]⟩
      unfold cut2eCycleDirEdges
      refine List.Nodup.map ?_ (List.nodup_finRange C.length)
      intro i₁ i₂ hEq
      have h1 : C[i₁.val]'i₁.isLt = C[i₂.val]'i₂.isLt := congrArg Prod.fst hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hC).mp h1)
    obtain ⟨hcp_e_nd, hcp_e_len⟩ := hCycNd cp hcp_nd
    obtain ⟨hcm_e_nd, hcm_e_len⟩ := hCycNd cm hcm_nd
    have hcm_sw_nd : ((cut2eCycleDirEdges cm).map Prod.swap).Nodup :=
      List.Nodup.map Prod.swap_injective hcm_e_nd
    refine ⟨List.Nodup.append hcp_e_nd hcm_sw_nd ?_, ?_⟩
    · intro e hep hem
      rcases List.mem_map.mp hep with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hem with ⟨d, hd, hswap⟩
      rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
      have he1 : cm[(j.val + 1) % cm.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          cp[i.val]'i.isLt := congrArg Prod.fst hswap
      exact hdisj _ (List.getElem_mem _) (he1 ▸ List.getElem_mem i.isLt)
    · simp only [List.length_append, List.length_map, hcp_e_len, hcm_e_len]

  have hSurfDoubleCount : ∀ (nV : ℕ) (T : List (CombTri nV)) (B : List (Fin nV × Fin nV)),
      (∀ τ ∈ T, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      (combDirEdges T).Nodup →
      B.Nodup →
      (∀ d ∈ B, d ∈ combDirEdges T ∧ (d.2, d.1) ∉ combDirEdges T) →
      (∀ d ∈ combDirEdges T, (d.2, d.1) ∈ combDirEdges T ↔ d ∉ B) →
      (∀ e : Finset (Fin nV),
        e ∈ surf2BdryEdges nV (T.map dTriFinset) ↔ ∃ d ∈ B, e = {d.1, d.2}) ∧
      (surf2Edges nV (T.map dTriFinset)).card = (cut2eabUndirEdgeList T).length ∧
      2 * (cut2eabUndirEdgeList T).length = 3 * T.length + B.length := by
    intro nV T B hDist hDE_nd hB_nd hB_in hInt
    let F_T := T.map dTriFinset
    let E_T := cut2eabUndirEdgeList T
    let tDir3 : Fin T.length → List (Fin nV × Fin nV) := fun i =>
      let τ := T[i.val]'i.isLt
      [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
    have hDE_len : (combDirEdges T).length = 3 * T.length := by
      have hAux : ∀ L : List (CombTri nV), (combDirEdges L).length = 3 * L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons τ ts ih =>
            have hcons : combDirEdges (τ :: ts) =
                [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ++ combDirEdges ts := rfl
            rw [hcons, List.length_append, ih]
            simp only [List.length_cons, List.length_nil]
            omega
      exact hAux T
    have hDE_ne : ∀ d ∈ combDirEdges T, d.1 ≠ d.2 := by
      intro d hd
      rcases List.mem_flatMap.mp hd with ⟨τ, hτ, hd_in⟩
      obtain ⟨h12, h23, h31⟩ := hDist τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_in
      rcases hd_in with rfl | rfl | rfl
      · exact h12
      · exact h23
      · exact h31
    have hSub_dir : ∀ τ ∈ T, ∀ x y : Fin nV, x ≠ y →
        (({x, y} : Finset (Fin nV)) ⊆ dTriFinset τ ↔
          (x, y) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∨
          (y, x) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) ∧
        ¬ ((x, y) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
           (y, x) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) := by
      intro τ hτ x y hxy
      obtain ⟨h12, h23, h31⟩ := hDist τ hτ
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hsub
        have hx : x ∈ dTriFinset τ := hsub (Finset.mem_insert_self _ _)
        have hy : y ∈ dTriFinset τ :=
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with hy_eq | hy_eq | hy_eq
        · exact absurd hy_eq.symm hxy
        · left; simp [hy_eq]
        · right; simp [hy_eq]
        · right; simp [hy_eq]
        · exact absurd hy_eq.symm hxy
        · left; simp [hy_eq]
        · left; simp [hy_eq]
        · right; simp [hy_eq]
        · exact absurd hy_eq.symm hxy
      · rintro (h | h) <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          intro z hz <;>
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hz ⊢ <;>
          tauto
      · rintro ⟨h1, h2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
          first
          | exact h12 h2a | exact h12 h2a.symm | exact h12 h2b | exact h12 h2b.symm
          | exact h23 h2a | exact h23 h2a.symm | exact h23 h2b | exact h23 h2b.symm
          | exact h31 h2a | exact h31 h2a.symm | exact h31 h2b | exact h31 h2b.symm
    have hT_eq : T = (List.finRange T.length).map (fun i => T[i.val]'i.isLt) := by
      refine List.ext_getElem (by simp) (fun k hk1 hk2 => ?_)
      simp
    have hFT_eq : F_T = (List.finRange T.length).map (fun i => dTriFinset (T[i.val]'i.isLt)) := by
      dsimp only [F_T]
      conv_lhs => rw [hT_eq]
      rw [List.map_map]
      rfl
    have hDE_eq : combDirEdges T = (List.finRange T.length).flatMap tDir3 := by
      unfold combDirEdges
      conv_lhs => rw [hT_eq]
      rw [List.flatMap_map]
    have hDE_uniq : ∀ i₁ i₂ : Fin T.length, ∀ d : Fin nV × Fin nV,
        d ∈ tDir3 i₁ → d ∈ tDir3 i₂ → i₁ = i₂ := by
      intro i₁ i₂ d hd1 hd2
      exact hNodupFlatMapUniq (List.finRange T.length) tDir3 (List.nodup_finRange _)
        (hDE_eq ▸ hDE_nd) i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂) d hd1 hd2
    have hDE_mem_iff : ∀ d : Fin nV × Fin nV,
        d ∈ combDirEdges T ↔ ∃ i : Fin T.length, d ∈ tDir3 i := by
      intro d
      rw [hDE_eq, List.mem_flatMap]
      exact ⟨fun ⟨i, _, hd⟩ => ⟨i, hd⟩, fun ⟨i, hd⟩ => ⟨i, List.mem_finRange i, hd⟩⟩
    let I_fn : Finset (Fin nV) → List (Fin T.length) := fun e =>
      (List.finRange T.length).filter (fun i => decide (e ⊆ dTriFinset (T[i.val]'i.isLt)))
    have hFilt_len : ∀ e : Finset (Fin nV),
        (F_T.filter (fun f => decide (e ⊆ f))).length = (I_fn e).length := by
      intro e
      rw [hFT_eq, List.filter_map, List.length_map]
      rfl
    have hIfn_card : ∀ e : Finset (Fin nV), (I_fn e).length = (I_fn e).toFinset.card := by
      intro e
      exact (List.toFinset_card_of_nodup
        (List.Nodup.filter _ (List.nodup_finRange T.length))).symm
    have hLen1_one_dir : ∀ x y : Fin nV, x ≠ y →
        (x, y) ∈ combDirEdges T → (y, x) ∉ combDirEdges T →
        (I_fn {x, y}).length = 1 := by
      intro x y hxy hxy_in hyx_out
      obtain ⟨i₀, hi₀⟩ := (hDE_mem_iff (x, y)).mp hxy_in
      have hSetEq : (I_fn {x, y}).toFinset = {i₀} := by
        ext i
        simp only [I_fn, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Finset.mem_singleton]
        rw [(hSub_dir (T[i.val]'i.isLt) (List.getElem_mem i.isLt) x y hxy).1]
        constructor
        · rintro (h1 | h2)
          · exact hDE_uniq i i₀ (x, y) h1 hi₀
          · exfalso
            exact hyx_out ((hDE_mem_iff (y, x)).mpr ⟨i, h2⟩)
        · rintro rfl
          exact Or.inl hi₀
      rw [hIfn_card, hSetEq, Finset.card_singleton]
    have hNot_len1_both : ∀ x y : Fin nV, x ≠ y →
        (x, y) ∈ combDirEdges T → (y, x) ∈ combDirEdges T →
        (I_fn {x, y}).length ≠ 1 := by
      intro x y hxy hxy_in hyx_in
      obtain ⟨i₁, hi₁⟩ := (hDE_mem_iff (x, y)).mp hxy_in
      obtain ⟨i₂, hi₂⟩ := (hDE_mem_iff (y, x)).mp hyx_in
      have hi12 : i₁ ≠ i₂ := by
        intro hEq
        subst hEq
        exact (hSub_dir (T[i₁.val]'i₁.isLt) (List.getElem_mem i₁.isLt) x y hxy).2 ⟨hi₁, hi₂⟩
      have hSub2 : ({i₁, i₂} : Finset (Fin T.length)) ⊆ (I_fn {x, y}).toFinset := by
        intro i hi
        simp only [I_fn, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        rw [(hSub_dir (T[i.val]'i.isLt) (List.getElem_mem i.isLt) x y hxy).1]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Or.inl hi₁
        · rw [Finset.mem_singleton.mp hi']
          exact Or.inr hi₂
      have hle : 2 ≤ (I_fn {x, y}).toFinset.card := by
        have hc2 : ({i₁, i₂} : Finset (Fin T.length)).card = 2 := Finset.card_pair hi12
        rw [← hc2]
        exact Finset.card_le_card hSub2
      rw [hIfn_card]
      omega
    have hBdry_iff : ∀ e : Finset (Fin nV),
        e ∈ surf2BdryEdges nV F_T ↔ ∃ d ∈ B, e = {d.1, d.2} := by
      intro e
      simp only [surf2BdryEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hFilt_len]
      constructor
      · rintro ⟨⟨hcard, f, hf_mem, he_sub⟩, hlen1⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
        rcases List.mem_map.mp hf_mem with ⟨τ, hτ, rfl⟩
        have hdir := (hSub_dir τ hτ x y hxy).1.mp he_sub
        rcases hdir with hxy_t | hyx_t
        · have hxy_in : (x, y) ∈ combDirEdges T :=
            List.mem_flatMap.mpr ⟨τ, hτ, hxy_t⟩
          have hyx_out : (y, x) ∉ combDirEdges T := fun hyx_in =>
            hNot_len1_both x y hxy hxy_in hyx_in hlen1
          have hxy_B : (x, y) ∈ B := by
            by_contra hnotB
            exact hyx_out ((hInt (x, y) hxy_in).mpr hnotB)
          exact ⟨(x, y), hxy_B, rfl⟩
        · have hyx_in : (y, x) ∈ combDirEdges T :=
            List.mem_flatMap.mpr ⟨τ, hτ, hyx_t⟩
          have hxy_out : (x, y) ∉ combDirEdges T := fun hxy_in =>
            hNot_len1_both x y hxy hxy_in hyx_in hlen1
          have hyx_B : (y, x) ∈ B := by
            by_contra hnotB
            exact hxy_out ((hInt (y, x) hyx_in).mpr hnotB)
          exact ⟨(y, x), hyx_B, Finset.pair_comm x y⟩
      · rintro ⟨d, hdB, rfl⟩
        obtain ⟨hd_in, hd_rev_out⟩ := hB_in d hdB
        have hd_ne : d.1 ≠ d.2 := hDE_ne d hd_in
        rcases List.mem_flatMap.mp hd_in with ⟨τ, hτ, hd_τ⟩
        have hsub : ({d.1, d.2} : Finset (Fin nV)) ⊆ dTriFinset τ :=
          (hSub_dir τ hτ d.1 d.2 hd_ne).1.mpr (Or.inl hd_τ)
        exact ⟨⟨Finset.card_pair hd_ne, dTriFinset τ, List.mem_map_of_mem hτ, hsub⟩,
          hLen1_one_dir d.1 d.2 hd_ne hd_in hd_rev_out⟩
    have hET_nd : E_T.Nodup := List.nodup_dedup _
    have hET_mem : ∀ p : Fin nV × Fin nV,
        p ∈ E_T ↔ ∃ d ∈ combDirEdges T, fc1tpbMinMaxPair d.1 d.2 = p := by
      intro p
      dsimp only [E_T, cut2eabUndirEdgeList]
      rw [List.mem_dedup, List.mem_map]
    have hCardEdges : (surf2Edges nV F_T).card = E_T.length := by
      rw [← List.toFinset_card_of_nodup hET_nd]
      symm
      refine Finset.card_bij (fun (p : Fin nV × Fin nV) _ => ({p.1, p.2} : Finset (Fin nV)))
        ?_ ?_ ?_
      · intro p hp
        rcases (hET_mem p).mp (List.mem_toFinset.mp hp) with ⟨d, hd_in, rfl⟩
        have hd_ne : d.1 ≠ d.2 := hDE_ne d hd_in
        obtain ⟨hp_lt, hp_pair⟩ := hMMP_lt_pair hd_ne
        have hp_ne : (fc1tpbMinMaxPair d.1 d.2).1 ≠ (fc1tpbMinMaxPair d.1 d.2).2 := ne_of_lt hp_lt
        rcases List.mem_flatMap.mp hd_in with ⟨τ, hτ, hd_τ⟩
        have hsub : ({d.1, d.2} : Finset (Fin nV)) ⊆ dTriFinset τ :=
          (hSub_dir τ hτ d.1 d.2 hd_ne).1.mpr (Or.inl hd_τ)
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.card_pair hp_ne, dTriFinset τ, List.mem_map_of_mem hτ, hp_pair ▸ hsub⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        rcases (hET_mem p₁).mp (List.mem_toFinset.mp hp₁) with ⟨d₁, hd₁, rfl⟩
        rcases (hET_mem p₂).mp (List.mem_toFinset.mp hp₂) with ⟨d₂, hd₂, rfl⟩
        exact hOrdPair_eq (hMMP_lt_pair (hDE_ne d₁ hd₁)).1
          (hMMP_lt_pair (hDE_ne d₂ hd₂)).1 hEq
      · intro e he
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he with ⟨hcard, f, hf_mem, he_sub⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
        rcases List.mem_map.mp hf_mem with ⟨τ, hτ, rfl⟩
        have hdir := (hSub_dir τ hτ x y hxy).1.mp he_sub
        have hp_in : fc1tpbMinMaxPair x y ∈ E_T := by
          rcases hdir with h1 | h2
          · exact (hET_mem _).mpr ⟨(x, y), List.mem_flatMap.mpr ⟨τ, hτ, h1⟩, rfl⟩
          · exact (hET_mem _).mpr ⟨(y, x), List.mem_flatMap.mpr ⟨τ, hτ, h2⟩, hMMP_symm y x⟩
        exact ⟨fc1tpbMinMaxPair x y, List.mem_toFinset.mpr hp_in, (hMMP_lt_pair hxy).2⟩
    have hDouble : 2 * E_T.length = 3 * T.length + B.length := by
      let D : Finset (Fin nV × Fin nV) := (combDirEdges T).toFinset
      let B_set : Finset (Fin nV × Fin nV) := B.toFinset
      let B_rev : Finset (Fin nV × Fin nV) := B_set.image Prod.swap
      let U : Finset (Fin nV × Fin nV) := D ∪ B_rev
      have hD_card : D.card = 3 * T.length := by
        dsimp only [D]
        rw [List.toFinset_card_of_nodup hDE_nd, hDE_len]
      have hBrev_card : B_rev.card = B.length := by
        dsimp only [B_rev, B_set]
        rw [Finset.card_image_of_injective _ Prod.swap_injective,
          List.toFinset_card_of_nodup hB_nd]
      have hDisj : Disjoint D B_rev := by
        rw [Finset.disjoint_left]
        intro e heD heBrev
        have he_in : e ∈ combDirEdges T := List.mem_toFinset.mp heD
        rcases Finset.mem_image.mp heBrev with ⟨d, hdB, rfl⟩
        exact (hB_in d (List.mem_toFinset.mp hdB)).2 he_in
      have hU_card : U.card = 3 * T.length + B.length := by
        dsimp only [U]
        rw [Finset.card_union_of_disjoint hDisj, hD_card, hBrev_card]
      have hU_ne : ∀ e ∈ U, e.1 ≠ e.2 := by
        intro e heU
        rcases Finset.mem_union.mp heU with heD | heB
        · exact hDE_ne e (List.mem_toFinset.mp heD)
        · rcases Finset.mem_image.mp heB with ⟨d, hdB, rfl⟩
          exact (hDE_ne d (hB_in d (List.mem_toFinset.mp hdB)).1).symm
      have hU_swap : ∀ e ∈ U, (e.2, e.1) ∈ U := by
        intro e heU
        rcases Finset.mem_union.mp heU with heD | heB
        · have he_in : e ∈ combDirEdges T := List.mem_toFinset.mp heD
          by_cases he_inB : e ∈ B
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he_inB, rfl⟩)
          · exact Finset.mem_union_left _
              (List.mem_toFinset.mpr ((hInt e he_in).mpr he_inB))
        · rcases Finset.mem_image.mp heB with ⟨d, hdB, rfl⟩
          exact Finset.mem_union_left _
            (List.mem_toFinset.mpr (hB_in d (List.mem_toFinset.mp hdB)).1)
      have hET_filt : E_T.toFinset = U.filter (fun e => e.1 < e.2) := by
        ext p
        simp only [List.mem_toFinset, Finset.mem_filter]
        constructor
        · intro hp
          rcases (hET_mem p).mp hp with ⟨d, hd_in, rfl⟩
          have hd_ne : d.1 ≠ d.2 := hDE_ne d hd_in
          have hdU : d ∈ U := Finset.mem_union_left _ (List.mem_toFinset.mpr hd_in)
          refine ⟨?_, (hMMP_lt_pair hd_ne).1⟩
          unfold fc1tpbMinMaxPair
          split_ifs with hlt
          · exact hdU
          · exact hU_swap d hdU
        · rintro ⟨hpU, hp_lt⟩
          rcases Finset.mem_union.mp hpU with hpD | hpB
          · refine (hET_mem p).mpr ⟨p, List.mem_toFinset.mp hpD, ?_⟩
            unfold fc1tpbMinMaxPair
            exact if_pos hp_lt
          · rcases Finset.mem_image.mp hpB with ⟨d, hdB, hswap⟩
            have hd_in : d ∈ combDirEdges T := (hB_in d (List.mem_toFinset.mp hdB)).1
            refine (hET_mem p).mpr ⟨d, hd_in, ?_⟩
            have hp_eq : (d.2, d.1) = p := hswap
            rw [← hp_eq, hMMP_symm d.1 d.2]
            have hd_lt : d.2 < d.1 := by rw [← hp_eq] at hp_lt; exact hp_lt
            unfold fc1tpbMinMaxPair
            exact if_pos hd_lt
      have hHalf_eq :
          (U.filter (fun e => e.1 < e.2)).card =
            (U.filter (fun e => ¬ e.1 < e.2)).card := by
        refine Finset.card_bij (fun (e : Fin nV × Fin nV) _ => (e.2, e.1)) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heU, he_lt⟩
          exact Finset.mem_filter.mpr ⟨hU_swap e heU, lt_asymm he_lt⟩
        · intro e₁ _ e₂ _ hEq
          exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqU, hq_nlt⟩
          have hq_ne : q.1 ≠ q.2 := hU_ne q hqU
          have hq_gt : q.2 < q.1 := by
            rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
            · exact absurd hlt hq_nlt
            · exact absurd heq hq_ne
            · exact hgt
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨hU_swap q hqU, hq_gt⟩, rfl⟩
      have hSum :
          (U.filter (fun e => e.1 < e.2)).card +
            (U.filter (fun e => ¬ e.1 < e.2)).card = U.card :=
        Finset.card_filter_add_card_filter_not (fun e : Fin nV × Fin nV => e.1 < e.2)
      have hET_card : (U.filter (fun e => e.1 < e.2)).card = E_T.length := by
        rw [← hET_filt, List.toFinset_card_of_nodup hET_nd]
      omega
    exact ⟨hBdry_iff, hCardEdges, hDouble⟩

  intro V S c_m c_p hAnn
  rcases hAnn with ⟨hV_pos, hS_ne, _hF_nd, hS_dist, hVerts, hConn,
    hcm_len, hcp_len, hcm_nd, hcp_nd, hcm_cp_disj, hDE_nd,
    hBdry_in, hInt_iff, _hBdry_iff, _hLinks, hEuler⟩

  let E_L := cut2eabUndirEdgeList S
  let V' := cut2eabSdNumVerts V S
  let S' := cut2eabSdTris S
  let F'_std := S'.map dTriFinset
  let c_m' := cut2eabLiftCycle S c_m
  let c_p' := cut2eabLiftCycle S c_p
  let bdryDir := cut2eCycleDirEdges c_p ++ (cut2eCycleDirEdges c_m).map Prod.swap
  let bdryDir' := cut2eCycleDirEdges c_p' ++ (cut2eCycleDirEdges c_m').map Prod.swap

  have hDE_S_ne : ∀ e ∈ combDirEdges S, e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨τ, hτ, he_in⟩
    obtain ⟨h12, h23, h31⟩ := hS_dist τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
    rcases he_in with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31

  have hUndir_ne_mem : ∀ {a b : Fin V}, cut2eabHasUndirEdge S a b →
      a ≠ b ∧ fc1tpbMinMaxPair a b ∈ E_L := by
    intro a b hab
    dsimp only [E_L, cut2eabUndirEdgeList]
    rw [List.mem_dedup, List.mem_map]
    rcases hab with hab_d | hba_d
    · exact ⟨hDE_S_ne (a, b) hab_d, ⟨(a, b), hab_d, rfl⟩⟩
    · exact ⟨(hDE_S_ne (b, a) hba_d).symm, ⟨(b, a), hba_d, hMMP_symm b a⟩⟩

  
  have hEdgeSymm : ∀ a b : Fin V, cut2eabEdgeVert S a b = cut2eabEdgeVert S b a := by
    intro a b
    let mkEV : Fin V × Fin V → Fin V' := fun p =>
      let idx := E_L.idxOf p
      if h : idx < E_L.length then
        ⟨V + idx, by unfold V' cut2eabSdNumVerts; dsimp only [E_L] at h; omega⟩
      else
        cut2eabOrigVert S p.1
    change mkEV (fc1tpbMinMaxPair a b) = mkEV (fc1tpbMinMaxPair b a)
    exact congrArg mkEV (hMMP_symm a b)

  
  have hEdgeVal : ∀ {a b : Fin V}, cut2eabHasUndirEdge S a b →
      (cut2eabEdgeVert S a b).val = V + E_L.idxOf (fc1tpbMinMaxPair a b) ∧
      E_L.idxOf (fc1tpbMinMaxPair a b) < E_L.length := by
    intro a b hab
    have hp : fc1tpbMinMaxPair a b ∈ E_L := (hUndir_ne_mem hab).2
    have hidx : E_L.idxOf (fc1tpbMinMaxPair a b) < E_L.length :=
      List.idxOf_lt_length_of_mem hp
    refine ⟨?_, hidx⟩
    unfold cut2eabEdgeVert
    dsimp only
    rw [dif_pos hidx]

  
  have hEdgeBounds : ∀ a b : Fin V, cut2eabHasUndirEdge S a b →
      V ≤ (cut2eabEdgeVert S a b).val ∧ (cut2eabEdgeVert S a b).val < V + E_L.length := by
    intro a b hab
    obtain ⟨hval, hlt⟩ := hEdgeVal hab
    omega

  
  have hEdgeInj : ∀ a₁ b₁ a₂ b₂ : Fin V,
      cut2eabHasUndirEdge S a₁ b₁ → cut2eabHasUndirEdge S a₂ b₂ →
      (cut2eabEdgeVert S a₁ b₁ = cut2eabEdgeVert S a₂ b₂ ↔
        ({a₁, b₁} : Finset (Fin V)) = {a₂, b₂}) := by
    intro a₁ b₁ a₂ b₂ h1 h2
    obtain ⟨hne1, _⟩ := hUndir_ne_mem h1
    obtain ⟨hne2, _⟩ := hUndir_ne_mem h2
    obtain ⟨hval1, hlt1⟩ := hEdgeVal h1
    obtain ⟨hval2, hlt2⟩ := hEdgeVal h2
    obtain ⟨hp1_lt, hp1_pair⟩ := hMMP_lt_pair hne1
    obtain ⟨hp2_lt, hp2_pair⟩ := hMMP_lt_pair hne2
    constructor
    · intro hEq
      have hidx_eq : E_L.idxOf (fc1tpbMinMaxPair a₁ b₁) =
          E_L.idxOf (fc1tpbMinMaxPair a₂ b₂) := by
        have hv : (cut2eabEdgeVert S a₁ b₁).val = (cut2eabEdgeVert S a₂ b₂).val :=
          congrArg Fin.val hEq
        omega
      have hp_eq : fc1tpbMinMaxPair a₁ b₁ = fc1tpbMinMaxPair a₂ b₂ := by
        have hg1 : E_L[E_L.idxOf (fc1tpbMinMaxPair a₁ b₁)]'hlt1 = fc1tpbMinMaxPair a₁ b₁ :=
          List.getElem_idxOf hlt1
        have hg2 : E_L[E_L.idxOf (fc1tpbMinMaxPair a₂ b₂)]'hlt2 = fc1tpbMinMaxPair a₂ b₂ :=
          List.getElem_idxOf hlt2
        rw [← hg1, ← hg2]
        simp [hidx_eq]
      rw [← hp1_pair, ← hp2_pair, hp_eq]
    · intro hPairEq
      have hp_eq : fc1tpbMinMaxPair a₁ b₁ = fc1tpbMinMaxPair a₂ b₂ :=
        hOrdPair_eq hp1_lt hp2_lt (hp1_pair.trans (hPairEq.trans hp2_pair.symm))
      apply Fin.ext
      rw [hval1, hval2, hp_eq]

  
  have hVertTrich : ∀ u : Fin V',
      (∃ v : Fin V, u = cut2eabOrigVert S v) ∨
      (∃ a b : Fin V, cut2eabHasUndirEdge S a b ∧ u = cut2eabEdgeVert S a b) ∨
      (∃ i : Fin S.length, u = cut2eabFaceVert S i) := by
    intro u
    by_cases h1 : u.val < V
    · exact Or.inl ⟨⟨u.val, h1⟩, Fin.ext rfl⟩
    · by_cases h2 : u.val < V + E_L.length
      · right; left
        let k : ℕ := u.val - V
        have hk : k < E_L.length := by omega
        let p := E_L[k]'hk
        have hp_mem : p ∈ E_L := List.getElem_mem hk
        have hp_ex : ∃ e ∈ combDirEdges S, fc1tpbMinMaxPair e.1 e.2 = p := by
          dsimp only [E_L, cut2eabUndirEdgeList] at hp_mem
          exact List.mem_map.mp (List.mem_dedup.mp hp_mem)
        rcases hp_ex with ⟨e, he_in, he_eq⟩
        have he_ne : e.1 ≠ e.2 := hDE_S_ne e he_in
        have hp_lt : p.1 < p.2 := he_eq ▸ (hMMP_lt_pair he_ne).1
        have hp_mmp : fc1tpbMinMaxPair p.1 p.2 = p := by
          unfold fc1tpbMinMaxPair
          exact if_pos hp_lt
        have hp_undir : cut2eabHasUndirEdge S p.1 p.2 := by
          rw [← he_eq]
          unfold fc1tpbMinMaxPair
          split_ifs with hlt
          · exact Or.inl he_in
          · exact Or.inr he_in
        obtain ⟨hval, hidx_lt⟩ := hEdgeVal hp_undir
        have hEL_nd : E_L.Nodup := List.nodup_dedup _
        have hidx_eq : E_L.idxOf (fc1tpbMinMaxPair p.1 p.2) = k := by
          rw [hp_mmp]
          have hg : E_L[E_L.idxOf p]'(hp_mmp ▸ hidx_lt) = E_L[k]'hk :=
            List.getElem_idxOf (hp_mmp ▸ hidx_lt)
          exact (List.Nodup.getElem_inj_iff hEL_nd).mp hg
        refine ⟨p.1, p.2, hp_undir, Fin.ext ?_⟩
        rw [hval, hidx_eq]
        omega
      · right; right
        have hu_lt : u.val < V + E_L.length + S.length := u.isLt
        let i : Fin S.length := ⟨u.val - V - E_L.length, by omega⟩
        refine ⟨i, Fin.ext ?_⟩
        dsimp only [cut2eabFaceVert, i]
        change u.val = V + E_L.length + (u.val - V - E_L.length)
        omega

  
  let modelSixTris : List (CombTri 7) :=
    [(0, 3, 6), (3, 1, 6), (1, 4, 6), (4, 2, 6), (2, 5, 6), (5, 0, 6)]

  have hMod_tri : ∀ σ ∈ modelSixTris,
      σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 ∧
      σ.2.2 = 6 ∧ σ.1.val < 6 ∧ σ.2.1.val < 6 := by
    intro σ hσ
    dsimp only [modelSixTris] at hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

  have hMod_dTri_nd : (modelSixTris.map dTriFinset).Nodup := by
    dsimp only [modelSixTris]
    decide

  have hMod_de_nd : (combDirEdges modelSixTris).Nodup := by
    dsimp only [modelSixTris]
    decide

  have hMod_de_6 : ∀ p ∈ combDirEdges modelSixTris,
      (p.1 = 6 ∨ p.2 = 6) → (p.2, p.1) ∈ combDirEdges modelSixTris := by
    dsimp only [modelSixTris]
    decide

  have hMod_de_non6 : ∀ p ∈ combDirEdges modelSixTris,
      p.1 ≠ 6 → p.2 ≠ 6 →
      p = (0, 3) ∨ p = (3, 1) ∨ p = (1, 4) ∨ p = (4, 2) ∨ p = (2, 5) ∨ p = (5, 0) := by
    dsimp only [modelSixTris]
    decide

  have hMod_de_mem :
      ((0 : Fin 7), (3 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((3 : Fin 7), (1 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((1 : Fin 7), (4 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((4 : Fin 7), (2 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((2 : Fin 7), (5 : Fin 7)) ∈ combDirEdges modelSixTris ∧
      ((5 : Fin 7), (0 : Fin 7)) ∈ combDirEdges modelSixTris := by
    simp [modelSixTris, combDirEdges]

  have hMod_star6 : ∀ k : Fin 7,
      ∃ σ ∈ modelSixTris, k ∈ dTriFinset σ ∧ (6 : Fin 7) ∈ dTriFinset σ := by
    dsimp only [modelSixTris]
    decide

  let blockVert : Fin S.length → Fin 7 → Fin V' := fun i k =>
    let t := S[i.val]'i.isLt
    match k.val with
    | 0 => cut2eabOrigVert S t.1
    | 1 => cut2eabOrigVert S t.2.1
    | 2 => cut2eabOrigVert S t.2.2
    | 3 => cut2eabEdgeVert S t.1 t.2.1
    | 4 => cut2eabEdgeVert S t.2.1 t.2.2
    | 5 => cut2eabEdgeVert S t.2.2 t.1
    | _ => cut2eabFaceVert S i

  let blockTris : Fin S.length → List (CombTri V') := fun i =>
    modelSixTris.map (fun σ => (blockVert i σ.1, blockVert i σ.2.1, blockVert i σ.2.2))

  have hS'_eq : S' = (List.finRange S.length).flatMap blockTris := rfl

  let triDir3 : Fin S.length → List (Fin V × Fin V) := fun i =>
    let t := S[i.val]'i.isLt
    [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hS_eq_map : S = (List.finRange S.length).map (fun i => S[i.val]'i.isLt) := by
    refine List.ext_getElem (by simp) (fun k hk1 hk2 => ?_)
    simp

  have hDE_S_eq : combDirEdges S = (List.finRange S.length).flatMap triDir3 := by
    unfold combDirEdges
    conv_lhs => rw [hS_eq_map]
    rw [List.flatMap_map]

  have hTri_edges_in : ∀ i : Fin S.length,
      let t := S[i.val]'i.isLt
      (t.1, t.2.1) ∈ combDirEdges S ∧
      (t.2.1, t.2.2) ∈ combDirEdges S ∧
      (t.2.2, t.1) ∈ combDirEdges S := by
    intro i
    have hmem : ∀ d ∈ triDir3 i, d ∈ combDirEdges S := fun d hd => by
      rw [hDE_S_eq]
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hd⟩
    exact ⟨hmem _ (by simp [triDir3]), hmem _ (by simp [triDir3]), hmem _ (by simp [triDir3])⟩

  have hBv_tiers : ∀ (i : Fin S.length) (k : Fin 7),
      (k.val < 3 → (blockVert i k).val < V) ∧
      (3 ≤ k.val → k.val < 6 →
        V ≤ (blockVert i k).val ∧ (blockVert i k).val < V + E_L.length) ∧
      (k.val = 6 → (blockVert i k).val = V + E_L.length + i.val) := by
    intro i ⟨kv, hkv⟩
    obtain ⟨he12, he23, he31⟩ := hTri_edges_in i
    match kv with
    | 0 =>
        dsimp only [blockVert, cut2eabOrigVert]
        exact ⟨fun _ => (S[i.val]'i.isLt).1.isLt, fun h => by omega, fun h => by omega⟩
    | 1 =>
        dsimp only [blockVert, cut2eabOrigVert]
        exact ⟨fun _ => (S[i.val]'i.isLt).2.1.isLt, fun h => by omega, fun h => by omega⟩
    | 2 =>
        dsimp only [blockVert, cut2eabOrigVert]
        exact ⟨fun _ => (S[i.val]'i.isLt).2.2.isLt, fun h => by omega, fun h => by omega⟩
    | 3 =>
        dsimp only [blockVert]
        exact ⟨fun h => by omega, fun _ _ => hEdgeBounds _ _ (Or.inl he12), fun h => by omega⟩
    | 4 =>
        dsimp only [blockVert]
        exact ⟨fun h => by omega, fun _ _ => hEdgeBounds _ _ (Or.inl he23), fun h => by omega⟩
    | 5 =>
        dsimp only [blockVert]
        exact ⟨fun h => by omega, fun _ _ => hEdgeBounds _ _ (Or.inl he31), fun h => by omega⟩
    | 6 =>
        dsimp only [blockVert, cut2eabFaceVert]
        exact ⟨fun h => by omega, fun _ h => by omega, fun _ => rfl⟩
    | _ + 7 => omega

  have hBv_lt6 : ∀ (i : Fin S.length) (k : Fin 7),
      k.val < 6 → (blockVert i k).val < V + E_L.length := by
    intro i k hk
    by_cases hk3 : k.val < 3
    · have h0 := (hBv_tiers i k).1 hk3
      omega
    · exact ((hBv_tiers i k).2.1 (by omega) hk).2

  have hBv_inj : ∀ i : Fin S.length, Function.Injective (blockVert i) := by
    intro i x y hxy
    rcases x with ⟨xv, hxv⟩
    rcases y with ⟨yv, hyv⟩
    have hval : (blockVert i ⟨xv, hxv⟩).val = (blockVert i ⟨yv, hyv⟩).val := congrArg Fin.val hxy
    obtain ⟨h12, h23, h31⟩ := hS_dist (S[i.val]'i.isLt) (List.getElem_mem i.isLt)
    obtain ⟨he12, he23, he31⟩ := hTri_edges_in i
    have hx_t := hBv_tiers i ⟨xv, hxv⟩
    have hy_t := hBv_tiers i ⟨yv, hyv⟩
    dsimp only at hx_t hy_t
    by_cases hx3 : xv < 3
    · have hy3 : yv < 3 := by
        by_contra hny3
        by_cases hy6 : yv < 6
        · have := (hy_t.2.1 (by omega) hy6).1
          have := hx_t.1 hx3
          omega
        · have hy_eq6 : yv = 6 := by omega
          have := hy_t.2.2 hy_eq6
          have := hx_t.1 hx3
          omega
      match xv, yv with
      | 0, 0 => rfl
      | 0, 1 => exact absurd (Fin.ext (by dsimp only [blockVert, cut2eabOrigVert] at hval; exact hval)) h12
      | 0, 2 => exact absurd (Fin.ext (by dsimp only [blockVert, cut2eabOrigVert] at hval; exact hval)) h31.symm
      | 1, 0 => exact absurd (Fin.ext (by dsimp only [blockVert, cut2eabOrigVert] at hval; exact hval)) h12.symm
      | 1, 1 => rfl
      | 1, 2 => exact absurd (Fin.ext (by dsimp only [blockVert, cut2eabOrigVert] at hval; exact hval)) h23
      | 2, 0 => exact absurd (Fin.ext (by dsimp only [blockVert, cut2eabOrigVert] at hval; exact hval)) h31
      | 2, 1 => exact absurd (Fin.ext (by dsimp only [blockVert, cut2eabOrigVert] at hval; exact hval)) h23.symm
      | 2, 2 => rfl
      | _ + 3, _ => omega
      | _, _ + 3 => omega
    · by_cases hx6 : xv < 6
      · have hy_mid : 3 ≤ yv ∧ yv < 6 := by
          refine ⟨?_, ?_⟩
          · by_contra hy_lt3
            have := hy_t.1 (by omega)
            have := (hx_t.2.1 (by omega) hx6).1
            omega
          · by_contra hy_ge6
            have := hy_t.2.2 (by omega)
            have := (hx_t.2.1 (by omega) hx6).2
            omega
        have hPairDisj : ∀ {a b c : Fin V}, a ≠ b → b ≠ c → c ≠ a →
            ({a, b} : Finset (Fin V)) ≠ {b, c} := by
          intro a b c hab _ hca hEq
          have ha : a ∈ ({b, c} : Finset (Fin V)) := by
            rw [← hEq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp ha with rfl | hac
          · exact hab rfl
          · exact hca (Finset.mem_singleton.mp hac).symm
        match xv, yv with
        | 3, 3 => rfl
        | 3, 4 =>
            exfalso
            exact hPairDisj h12 h23 h31 ((hEdgeInj _ _ _ _ (Or.inl he12) (Or.inl he23)).mp hxy)
        | 3, 5 =>
            exfalso
            have hp := (hEdgeInj _ _ _ _ (Or.inl he12) (Or.inl he31)).mp hxy
            rw [Finset.pair_comm (S[i.val]'i.isLt).1] at hp
            exact hPairDisj h12.symm h31.symm h23.symm (hp.trans (Finset.pair_comm _ _))
        | 4, 3 =>
            exfalso
            exact hPairDisj h12 h23 h31
              ((hEdgeInj _ _ _ _ (Or.inl he23) (Or.inl he12)).mp hxy).symm
        | 4, 4 => rfl
        | 4, 5 =>
            exfalso
            exact hPairDisj h23 h31 h12 ((hEdgeInj _ _ _ _ (Or.inl he23) (Or.inl he31)).mp hxy)
        | 5, 3 =>
            exfalso
            exact hPairDisj h31 h12 h23 ((hEdgeInj _ _ _ _ (Or.inl he31) (Or.inl he12)).mp hxy)
        | 5, 4 =>
            exfalso
            exact hPairDisj h23 h31 h12
              ((hEdgeInj _ _ _ _ (Or.inl he31) (Or.inl he23)).mp hxy).symm
        | 5, 5 => rfl
        | 0, _ | 1, _ | 2, _ | _ + 6, _ => omega
        | _, 0 | _, 1 | _, 2 | _, _ + 6 => omega
      · have hx_eq6 : xv = 6 := by omega
        have hy_eq6 : yv = 6 := by
          by_contra hny6
          have hlt := hBv_lt6 i ⟨yv, hyv⟩ (by dsimp only; omega)
          have heq6 := hx_t.2.2 hx_eq6
          omega
        exact Fin.ext (hx_eq6.trans hy_eq6.symm)

  
  have hV'_pos : 0 < V' := by
    dsimp only [V', cut2eabSdNumVerts]
    omega

  have hS'_len : S'.length = 6 * S.length := by
    have hAux : ∀ l : List (Fin S.length), (l.flatMap blockTris).length = 6 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons i is ih =>
          rw [List.flatMap_cons, List.length_append, ih]
          have hbt : (blockTris i).length = 6 := rfl
          rw [hbt, List.length_cons]
          omega
    rw [hS'_eq, hAux, List.length_finRange]

  have hS'_ne : S' ≠ [] := by
    have hpos : 0 < S.length := List.length_pos_of_ne_nil hS_ne
    intro hnil
    rw [hnil, List.length_nil] at hS'_len
    omega

  
  have hTri'_dist_and_face :
      (∀ τ ∈ S', τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
      (∀ τ ∈ S', ∃ i : Fin S.length, τ.2.2 = cut2eabFaceVert S i) := by
    refine ⟨?_, ?_⟩
    · intro τ hτ
      rw [hS'_eq, List.mem_flatMap] at hτ
      rcases hτ with ⟨i, _, hτ_in⟩
      rcases List.mem_map.mp hτ_in with ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2, h3, _, _, _⟩ := hMod_tri σ hσ
      exact ⟨fun h => h1 (hBv_inj i h), fun h => h2 (hBv_inj i h), fun h => h3 (hBv_inj i h)⟩
    · intro τ hτ
      rw [hS'_eq, List.mem_flatMap] at hτ
      rcases hτ with ⟨i, _, hτ_in⟩
      rcases List.mem_map.mp hτ_in with ⟨σ, hσ, rfl⟩
      obtain ⟨_, _, _, h6, _, _⟩ := hMod_tri σ hσ
      exact ⟨i, by rw [h6]; rfl⟩

  
  have hF'_nd : F'_std.Nodup := by
    have hMapEq : F'_std =
        (List.finRange S.length).flatMap (fun i => (blockTris i).map dTriFinset) := by
      dsimp only [F'_std]
      rw [hS'_eq, List.map_flatMap]
    rw [hMapEq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      have hImgEq : (blockTris i).map dTriFinset =
          (modelSixTris.map dTriFinset).map (Finset.image (blockVert i)) := by
        dsimp only [blockTris]
        rw [List.map_map, List.map_map]
        refine List.map_congr_left (fun σ _ => ?_)
        ext u
        simp [dTriFinset]
      rw [hImgEq]
      exact List.Nodup.map (Finset.image_injective (hBv_inj i)) hMod_dTri_nd
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange S.length)
      intro i₁ i₂ _ _ hne f hf1 hf2
      rcases List.mem_map.mp hf1 with ⟨τ₁, hτ₁, rfl⟩
      rcases List.mem_map.mp hτ₁ with ⟨σ₁, hσ₁, rfl⟩
      rcases List.mem_map.mp hf2 with ⟨τ₂, hτ₂, hf_eq⟩
      rcases List.mem_map.mp hτ₂ with ⟨σ₂, hσ₂, rfl⟩
      obtain ⟨_, _, _, h6_1, _, _⟩ := hMod_tri σ₁ hσ₁
      obtain ⟨_, _, _, h6_2, hlt1_2, hlt2_2⟩ := hMod_tri σ₂ hσ₂
      have hfi1_mem : blockVert i₁ 6 ∈
          dTriFinset (blockVert i₂ σ₂.1, blockVert i₂ σ₂.2.1, blockVert i₂ σ₂.2.2) := by
        rw [hf_eq, ← h6_1]
        simp [dTriFinset]
      rw [h6_2] at hfi1_mem
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hfi1_mem
      have hge1 : V + E_L.length ≤ (blockVert i₁ 6).val := by
        rw [(hBv_tiers i₁ 6).2.2 rfl]; omega
      rcases hfi1_mem with hEq | hEq | hEq
      · have := hBv_lt6 i₂ σ₂.1 hlt1_2
        rw [← hEq] at this; omega
      · have := hBv_lt6 i₂ σ₂.2.1 hlt2_2
        rw [← hEq] at this; omega
      · have hv1 := (hBv_tiers i₁ 6).2.2 rfl
        have hv2 := (hBv_tiers i₂ 6).2.2 rfl
        have hvEq : (blockVert i₁ 6).val = (blockVert i₂ 6).val := congrArg Fin.val hEq
        exact hne (Fin.ext (by omega))

  
  let Step' : Fin V' → Fin V' → Prop := fun x y => ∃ f ∈ F'_std, x ∈ f ∧ y ∈ f

  have hBv_step_face : ∀ (i : Fin S.length) (k : Fin 7),
      Step' (blockVert i k) (cut2eabFaceVert S i) := by
    intro i k
    obtain ⟨σ, hσ, hk_in, h6_in⟩ := hMod_star6 k
    let τ : CombTri V' := (blockVert i σ.1, blockVert i σ.2.1, blockVert i σ.2.2)
    have hτ_mem : τ ∈ S' := by
      rw [hS'_eq]
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hσ⟩
    have hd_eq : dTriFinset τ = (dTriFinset σ).image (blockVert i) := by
      ext u; simp [τ, dTriFinset]
    refine ⟨dTriFinset τ, List.mem_map_of_mem hτ_mem, ?_, ?_⟩
    · rw [hd_eq]; exact Finset.mem_image_of_mem _ hk_in
    · rw [hd_eq]; exact Finset.mem_image_of_mem (blockVert i) h6_in

  have hOrig_in_bv : ∀ (i : Fin S.length) {v : Fin V},
      v ∈ dTriFinset (S[i.val]'i.isLt) →
      ∃ k : Fin 7, cut2eabOrigVert S v = blockVert i k := by
    intro i v hv
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

  have hEdge_in_bv : ∀ {a b : Fin V}, cut2eabHasUndirEdge S a b →
      ∃ (i : Fin S.length) (k : Fin 7), cut2eabEdgeVert S a b = blockVert i k := by
    intro a b hab
    have hex_dir : ∃ u w : Fin V, (u, w) ∈ combDirEdges S ∧
        cut2eabEdgeVert S a b = cut2eabEdgeVert S u w := by
      rcases hab with hd | hd
      · exact ⟨a, b, hd, rfl⟩
      · exact ⟨b, a, hd, hEdgeSymm a b⟩
    rcases hex_dir with ⟨u, w, huw, hEq⟩
    rw [hDE_S_eq, List.mem_flatMap] at huw
    rcases huw with ⟨i, _, huw_i⟩
    simp only [triDir3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huw_i
    rcases huw_i with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, 3, hEq⟩
    · exact ⟨i, 4, hEq⟩
    · exact ⟨i, 5, hEq⟩

  have hVerts' : surf2Verts V' F'_std = Finset.univ := by
    ext u
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hVertTrich u with ⟨v, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨i, rfl⟩
    · have hv_mem : v ∈ surf2Verts V (S.map dTriFinset) := by rw [hVerts]; exact Finset.mem_univ v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      rcases hv_mem with ⟨f, hf_mem, hv_f⟩
      rw [hS_eq_map, List.map_map] at hf_mem
      rcases List.mem_map.mp hf_mem with ⟨i, _, rfl⟩
      obtain ⟨k, hk⟩ := hOrig_in_bv i hv_f
      rw [hk]
      obtain ⟨f', hf', h1, _⟩ := hBv_step_face i k
      exact ⟨f', hf', h1⟩
    · obtain ⟨i, k, hk⟩ := hEdge_in_bv hab
      rw [hk]
      obtain ⟨f', hf', h1, _⟩ := hBv_step_face i k
      exact ⟨f', hf', h1⟩
    · obtain ⟨f', hf', _, h2⟩ := hBv_step_face i 0
      exact ⟨f', hf', h2⟩

  have hConn' : IsSimpleGraphConn Finset.univ F'_std := by
    refine ⟨⟨⟨0, hV'_pos⟩, Finset.mem_univ _⟩, ?_⟩
    have hStepSymm : ∀ {x y : Fin V'}, Step' x y → Step' y x :=
      fun ⟨f, hf, hx, hy⟩ => ⟨f, hf, hy, hx⟩
    have hRTGSymm : ∀ {x y : Fin V'},
        Relation.ReflTransGen Step' x y → Relation.ReflTransGen Step' y x := by
      intro x y h
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact (Relation.ReflTransGen.single (hStepSymm hbc)).trans ih
    have hOrigPath : ∀ v₁ v₂ : Fin V,
        Relation.ReflTransGen Step' (cut2eabOrigVert S v₁) (cut2eabOrigVert S v₂) := by
      intro v₁ v₂
      have hpath := hConn.2 v₁ (Finset.mem_univ v₁) v₂ (Finset.mem_univ v₂)
      induction hpath with
      | refl => exact .refl
      | tail _ hab ih =>
          rcases hab with ⟨c, hc_mem, ha_c, hb_c⟩
          rw [hS_eq_map, List.map_map] at hc_mem
          rcases List.mem_map.mp hc_mem with ⟨i, _, rfl⟩
          obtain ⟨k_a, hka⟩ := hOrig_in_bv i ha_c
          obtain ⟨k_b, hkb⟩ := hOrig_in_bv i hb_c
          have hs1 : Step' (cut2eabOrigVert S _) (cut2eabFaceVert S i) :=
            hka ▸ hBv_step_face i k_a
          have hs2 : Step' (cut2eabFaceVert S i) (cut2eabOrigVert S _) :=
            hStepSymm (hkb ▸ hBv_step_face i k_b)
          exact ih.trans ((Relation.ReflTransGen.single hs1).trans
            (Relation.ReflTransGen.single hs2))
    have hToOrig : ∀ u : Fin V', ∃ v : Fin V,
        Relation.ReflTransGen Step' u (cut2eabOrigVert S v) := by
      intro u
      rcases hVertTrich u with ⟨v, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨v, .refl⟩
      · obtain ⟨i, k, hk⟩ := hEdge_in_bv hab
        refine ⟨(S[i.val]'i.isLt).1, ?_⟩
        rw [hk]
        exact (Relation.ReflTransGen.single (hBv_step_face i k)).trans
          (Relation.ReflTransGen.single (hStepSymm (hBv_step_face i 0)))
      · exact ⟨(S[i.val]'i.isLt).1,
          Relation.ReflTransGen.single (hStepSymm (hBv_step_face i 0))⟩
    intro u _ w _
    obtain ⟨v_u, hpu⟩ := hToOrig u
    obtain ⟨v_w, hpw⟩ := hToOrig w
    exact hpu.trans ((hOrigPath v_u v_w).trans (hRTGSymm hpw))

  
  have hDE_S'_eq : combDirEdges S' =
      (List.finRange S.length).flatMap (fun i =>
        (combDirEdges modelSixTris).map (fun p => (blockVert i p.1, blockVert i p.2))) := by
    have hMapDE : ∀ (g : Fin 7 → Fin V') (L : List (CombTri 7)),
        combDirEdges (L.map (fun σ => (g σ.1, g σ.2.1, g σ.2.2))) =
          (combDirEdges L).map (fun p => (g p.1, g p.2)) := by
      intro g L
      induction L with
      | nil => rfl
      | cons σ ts ih =>
          simp only [List.map_cons, combDirEdges, List.flatMap_cons, List.map_append]
          exact congrArg _ ih
    unfold combDirEdges
    rw [hS'_eq, List.flatMap_assoc]
    refine congrArg (List.flatMap · (List.finRange S.length)) (funext fun i => ?_)
    exact hMapDE (blockVert i) modelSixTris

  have hBlockNonFace : ∀ (i : Fin S.length) (p : Fin 7 × Fin 7),
      p ∈ combDirEdges modelSixTris → p.1 ≠ 6 → p.2 ≠ 6 →
      (∃ u w : Fin V, (u, w) ∈ triDir3 i ∧
        (blockVert i p.1, blockVert i p.2) = (cut2eabOrigVert S u, cut2eabEdgeVert S u w)) ∨
      (∃ u w : Fin V, (u, w) ∈ triDir3 i ∧
        (blockVert i p.1, blockVert i p.2) = (cut2eabEdgeVert S u w, cut2eabOrigVert S w)) := by
    intro i p hp hp1 hp2
    rcases hMod_de_non6 p hp hp1 hp2 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨(S[i.val]'i.isLt).1, (S[i.val]'i.isLt).2.1, by simp [triDir3], rfl⟩
    · exact Or.inr ⟨(S[i.val]'i.isLt).1, (S[i.val]'i.isLt).2.1, by simp [triDir3], rfl⟩
    · exact Or.inl ⟨(S[i.val]'i.isLt).2.1, (S[i.val]'i.isLt).2.2, by simp [triDir3], rfl⟩
    · exact Or.inr ⟨(S[i.val]'i.isLt).2.1, (S[i.val]'i.isLt).2.2, by simp [triDir3], rfl⟩
    · exact Or.inl ⟨(S[i.val]'i.isLt).2.2, (S[i.val]'i.isLt).1, by simp [triDir3], rfl⟩
    · exact Or.inr ⟨(S[i.val]'i.isLt).2.2, (S[i.val]'i.isLt).1, by simp [triDir3], rfl⟩

  
  have hSubdivPair : ∀ a b : Fin V, (a, b) ∈ combDirEdges S →
      (cut2eabOrigVert S a, cut2eabEdgeVert S a b) ∈ combDirEdges S' ∧
      (cut2eabEdgeVert S a b, cut2eabOrigVert S b) ∈ combDirEdges S' := by
    intro a b hab
    rw [hDE_S_eq, List.mem_flatMap] at hab
    rcases hab with ⟨i, _, hab_i⟩
    have hEmit : ∀ p ∈ combDirEdges modelSixTris,
        (blockVert i p.1, blockVert i p.2) ∈ combDirEdges S' := fun p hp => by
      rw [hDE_S'_eq]
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hp⟩
    obtain ⟨hm03, hm31, hm14, hm42, hm25, hm50⟩ := hMod_de_mem
    simp only [triDir3, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_i
    rcases hab_i with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hEmit (0, 3) hm03, hEmit (3, 1) hm31⟩
    · exact ⟨hEmit (1, 4) hm14, hEmit (4, 2) hm42⟩
    · exact ⟨hEmit (2, 5) hm25, hEmit (5, 0) hm50⟩

  
  have hNonFaceEdge : ∀ x y : Fin V', (x, y) ∈ combDirEdges S' →
      (∀ i : Fin S.length, x ≠ cut2eabFaceVert S i ∧ y ≠ cut2eabFaceVert S i) →
      ∃ a b : Fin V, cut2eabHasUndirEdge S a b ∧
        ({x, y} : Finset (Fin V')) = {cut2eabOrigVert S a, cut2eabEdgeVert S a b} := by
    intro x y hxy hNoFace
    rw [hDE_S'_eq, List.mem_flatMap] at hxy
    rcases hxy with ⟨i, _, hxy_i⟩
    rcases List.mem_map.mp hxy_i with ⟨p, hp, hEq⟩
    have hp1 : p.1 ≠ 6 := by
      intro h6
      have hx : x = cut2eabFaceVert S i := (congrArg Prod.fst hEq).symm.trans (by rw [h6]; rfl)
      exact (hNoFace i).1 hx
    have hp2 : p.2 ≠ 6 := by
      intro h6
      have hy : y = cut2eabFaceVert S i := (congrArg Prod.snd hEq).symm.trans (by rw [h6]; rfl)
      exact (hNoFace i).2 hy
    rcases hBlockNonFace i p hp hp1 hp2 with ⟨u, w, huw, hp_eq⟩ | ⟨u, w, huw, hp_eq⟩
    · have huw_S : (u, w) ∈ combDirEdges S := by
        rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, huw⟩
      have hx : x = cut2eabOrigVert S u := congrArg Prod.fst (hEq.symm.trans hp_eq)
      have hy : y = cut2eabEdgeVert S u w := congrArg Prod.snd (hEq.symm.trans hp_eq)
      exact ⟨u, w, Or.inl huw_S, by rw [hx, hy]⟩
    · have huw_S : (u, w) ∈ combDirEdges S := by
        rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, huw⟩
      have hx : x = cut2eabEdgeVert S u w := congrArg Prod.fst (hEq.symm.trans hp_eq)
      have hy : y = cut2eabOrigVert S w := congrArg Prod.snd (hEq.symm.trans hp_eq)
      refine ⟨w, u, Or.inr huw_S, ?_⟩
      rw [hx, hy, Finset.pair_comm, hEdgeSymm u w]

  
  have hHalfMatch : ∀ {a b u w : Fin V},
      cut2eabHasUndirEdge S a b → cut2eabHasUndirEdge S u w →
      a = u → cut2eabEdgeVert S a b = cut2eabEdgeVert S u w → b = w := by
    intro a b u w hab huw hau heEq
    subst hau
    have hab_ne : a ≠ b := (hUndir_ne_mem hab).1
    have hp := (hEdgeInj a b a w hab huw).mp heEq
    have hb_mem : b ∈ ({a, w} : Finset (Fin V)) := by
      rw [← hp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hb_mem with rfl | hbw
    · exact absurd rfl hab_ne
    · exact Finset.mem_singleton.mp hbw

  
  have hDE'_nd : (combDirEdges S').Nodup := by
    rw [hDE_S'_eq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      refine List.Nodup.map ?_ hMod_de_nd
      intro p₁ p₂ hEq
      exact Prod.ext (hBv_inj i (congrArg Prod.fst hEq)) (hBv_inj i (congrArg Prod.snd hEq))
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange S.length)
      intro i₁ i₂ _ _ hne e he1 he2
      rcases List.mem_map.mp he1 with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_map.mp he2 with ⟨p₂, hp₂, hEq⟩
      have hEq1 : blockVert i₁ p₁.1 = blockVert i₂ p₂.1 := (congrArg Prod.fst hEq).symm
      have hEq2 : blockVert i₁ p₁.2 = blockVert i₂ p₂.2 := (congrArg Prod.snd hEq).symm
      have h6_iff : ∀ {j₁ j₂ : Fin S.length} {k₁ k₂ : Fin 7},
          blockVert j₁ k₁ = blockVert j₂ k₂ → (k₁ = 6 → j₁ = j₂) ∧ (k₂ = 6 → j₁ = j₂) := by
        intro j₁ j₂ k₁ k₂ hB
        have hv : (blockVert j₁ k₁).val = (blockVert j₂ k₂).val := congrArg Fin.val hB
        refine ⟨fun hk1 => ?_, fun hk2 => ?_⟩
        · have hv1 := (hBv_tiers j₁ k₁).2.2 (congrArg Fin.val hk1)
          have hk2_eq6 : k₂.val = 6 := by
            by_contra hnk2
            have := hBv_lt6 j₂ k₂ (by have := k₂.isLt; omega)
            omega
          have hv2 := (hBv_tiers j₂ k₂).2.2 hk2_eq6
          exact Fin.ext (by omega)
        · have hv2 := (hBv_tiers j₂ k₂).2.2 (congrArg Fin.val hk2)
          have hk1_eq6 : k₁.val = 6 := by
            by_contra hnk1
            have := hBv_lt6 j₁ k₁ (by have := k₁.isLt; omega)
            omega
          have hv1 := (hBv_tiers j₁ k₁).2.2 hk1_eq6
          exact Fin.ext (by omega)
      by_cases hp1_6 : p₁.1 = 6
      · exact hne ((h6_iff hEq1).1 hp1_6)
      · by_cases hp1_2_6 : p₁.2 = 6
        · exact hne ((h6_iff hEq2).1 hp1_2_6)
        · have hp2_6 : p₂.1 ≠ 6 := fun h => hne ((h6_iff hEq1).2 h)
          have hp2_2_6 : p₂.2 ≠ 6 := fun h => hne ((h6_iff hEq2).2 h)
          have hCombEq : (blockVert i₁ p₁.1, blockVert i₁ p₁.2) =
              (blockVert i₂ p₂.1, blockVert i₂ p₂.2) := hEq.symm
          rcases hBlockNonFace i₁ p₁ hp₁ hp1_6 hp1_2_6 with
              ⟨u₁, w₁, huw₁, hb1⟩ | ⟨u₁, w₁, huw₁, hb1⟩ <;>
            rcases hBlockNonFace i₂ p₂ hp₂ hp2_6 hp2_2_6 with
              ⟨u₂, w₂, huw₂, hb2⟩ | ⟨u₂, w₂, huw₂, hb2⟩
          · have hPair : (cut2eabOrigVert S u₁, cut2eabEdgeVert S u₁ w₁) =
                (cut2eabOrigVert S u₂, cut2eabEdgeVert S u₂ w₂) :=
              hb1.symm.trans (hCombEq.trans hb2)
            have hu1_in : (u₁, w₁) ∈ combDirEdges S := by
              rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, huw₁⟩
            have hu2_in : (u₂, w₂) ∈ combDirEdges S := by
              rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, huw₂⟩
            have hu_eq : u₁ = u₂ := Fin.ext (by
              have hv := congrArg Fin.val (congrArg Prod.fst hPair)
              dsimp only [cut2eabOrigVert] at hv
              exact hv)
            have hw_eq : w₁ = w₂ := hHalfMatch (Or.inl hu1_in) (Or.inl hu2_in) hu_eq
              (congrArg Prod.snd hPair)
            have hi_eq := hNodupFlatMapUniq (List.finRange S.length) triDir3
              (List.nodup_finRange _) (hDE_S_eq ▸ hDE_nd)
              i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂)
              (u₁, w₁) huw₁ (hu_eq ▸ hw_eq ▸ huw₂)
            exact hne hi_eq
          · have hPair : (cut2eabOrigVert S u₁, cut2eabEdgeVert S u₁ w₁) =
                (cut2eabEdgeVert S u₂ w₂, cut2eabOrigVert S w₂) :=
              hb1.symm.trans (hCombEq.trans hb2)
            have hu2_in : (u₂, w₂) ∈ combDirEdges S := by
              rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, huw₂⟩
            have hv1 : (cut2eabOrigVert S u₁).val < V := u₁.isLt
            have hv2 : V ≤ (cut2eabEdgeVert S u₂ w₂).val := (hEdgeBounds _ _ (Or.inl hu2_in)).1
            have hvEq : (cut2eabOrigVert S u₁).val = (cut2eabEdgeVert S u₂ w₂).val :=
              congrArg Fin.val (congrArg Prod.fst hPair)
            omega
          · have hPair : (cut2eabEdgeVert S u₁ w₁, cut2eabOrigVert S w₁) =
                (cut2eabOrigVert S u₂, cut2eabEdgeVert S u₂ w₂) :=
              hb1.symm.trans (hCombEq.trans hb2)
            have hu1_in : (u₁, w₁) ∈ combDirEdges S := by
              rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, huw₁⟩
            have hv1 : V ≤ (cut2eabEdgeVert S u₁ w₁).val := (hEdgeBounds _ _ (Or.inl hu1_in)).1
            have hv2 : (cut2eabOrigVert S u₂).val < V := u₂.isLt
            have hvEq : (cut2eabEdgeVert S u₁ w₁).val = (cut2eabOrigVert S u₂).val :=
              congrArg Fin.val (congrArg Prod.fst hPair)
            omega
          · have hPair : (cut2eabEdgeVert S u₁ w₁, cut2eabOrigVert S w₁) =
                (cut2eabEdgeVert S u₂ w₂, cut2eabOrigVert S w₂) :=
              hb1.symm.trans (hCombEq.trans hb2)
            have hu1_in : (u₁, w₁) ∈ combDirEdges S := by
              rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, huw₁⟩
            have hu2_in : (u₂, w₂) ∈ combDirEdges S := by
              rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, huw₂⟩
            have hw_eq : w₁ = w₂ := Fin.ext (by
              have hv := congrArg Fin.val (congrArg Prod.snd hPair)
              dsimp only [cut2eabOrigVert] at hv
              exact hv)
            have he_sym : cut2eabEdgeVert S w₁ u₁ = cut2eabEdgeVert S w₂ u₂ :=
              (hEdgeSymm w₁ u₁).trans ((congrArg Prod.fst hPair).trans (hEdgeSymm u₂ w₂))
            have hu_eq : u₁ = u₂ := hHalfMatch (Or.inr hu1_in) (Or.inr hu2_in) hw_eq he_sym
            have hi_eq := hNodupFlatMapUniq (List.finRange S.length) triDir3
              (List.nodup_finRange _) (hDE_S_eq ▸ hDE_nd)
              i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂)
              (u₁, w₁) huw₁ (hu_eq ▸ hw_eq ▸ huw₂)
            exact hne hi_eq

  
  have hHalfEdgeIff : ∀ {a b : Fin V}, cut2eabHasUndirEdge S a b →
      ((cut2eabOrigVert S a, cut2eabEdgeVert S a b) ∈ combDirEdges S' ↔
        (a, b) ∈ combDirEdges S) ∧
      ((cut2eabEdgeVert S a b, cut2eabOrigVert S b) ∈ combDirEdges S' ↔
        (a, b) ∈ combDirEdges S) := by
    intro a b hab
    obtain ⟨heb_lo, heb_hi⟩ := hEdgeBounds a b hab
    refine ⟨⟨?_, fun h => (hSubdivPair a b h).1⟩, ⟨?_, fun h => (hSubdivPair a b h).2⟩⟩
    · intro hmem
      rw [hDE_S'_eq, List.mem_flatMap] at hmem
      rcases hmem with ⟨i, _, hmem_i⟩
      rcases List.mem_map.mp hmem_i with ⟨p, hp, hEq⟩
      have hp1 : p.1 ≠ 6 := by
        intro h6
        have hv1 := (hBv_tiers i p.1).2.2 (congrArg Fin.val h6)
        have hv2 : (blockVert i p.1).val = a.val := congrArg Fin.val (congrArg Prod.fst hEq)
        have := a.isLt
        omega
      have hp2 : p.2 ≠ 6 := by
        intro h6
        have hv1 := (hBv_tiers i p.2).2.2 (congrArg Fin.val h6)
        have hv2 : (blockVert i p.2).val = (cut2eabEdgeVert S a b).val :=
          congrArg Fin.val (congrArg Prod.snd hEq)
        omega
      rcases hBlockNonFace i p hp hp1 hp2 with ⟨u, w, huw, hb⟩ | ⟨u, w, huw, hb⟩
      · have huw_S : (u, w) ∈ combDirEdges S := by
          rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, huw⟩
        have hPair := hb.symm.trans hEq
        have hau : a = u := Fin.ext (congrArg Fin.val (congrArg Prod.fst hPair)).symm
        have hbw : b = w := hHalfMatch hab (Or.inl huw_S) hau (congrArg Prod.snd hPair).symm
        rwa [hau, hbw]
      · exfalso
        have huw_S : (u, w) ∈ combDirEdges S := by
          rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, huw⟩
        have hv1 : V ≤ (cut2eabEdgeVert S u w).val := (hEdgeBounds _ _ (Or.inl huw_S)).1
        have hvEq : (cut2eabEdgeVert S u w).val = a.val :=
          congrArg Fin.val (congrArg Prod.fst (hb.symm.trans hEq))
        have := a.isLt
        omega
    · intro hmem
      rw [hDE_S'_eq, List.mem_flatMap] at hmem
      rcases hmem with ⟨i, _, hmem_i⟩
      rcases List.mem_map.mp hmem_i with ⟨p, hp, hEq⟩
      have hp1 : p.1 ≠ 6 := by
        intro h6
        have hv1 := (hBv_tiers i p.1).2.2 (congrArg Fin.val h6)
        have hv2 : (blockVert i p.1).val = (cut2eabEdgeVert S a b).val :=
          congrArg Fin.val (congrArg Prod.fst hEq)
        omega
      have hp2 : p.2 ≠ 6 := by
        intro h6
        have hv1 := (hBv_tiers i p.2).2.2 (congrArg Fin.val h6)
        have hv2 : (blockVert i p.2).val = b.val := congrArg Fin.val (congrArg Prod.snd hEq)
        have := b.isLt
        omega
      rcases hBlockNonFace i p hp hp1 hp2 with ⟨u, w, _huw, hb⟩ | ⟨u, w, huw, hb⟩
      · exfalso
        have hvEq : u.val = (cut2eabEdgeVert S a b).val :=
          congrArg Fin.val (congrArg Prod.fst (hb.symm.trans hEq))
        have := u.isLt
        omega
      · have huw_S : (u, w) ∈ combDirEdges S := by
          rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, huw⟩
        have hPair := hb.symm.trans hEq
        have hbw : b = w := Fin.ext (congrArg Fin.val (congrArg Prod.snd hPair)).symm
        have he_sym : cut2eabEdgeVert S b a = cut2eabEdgeVert S w u :=
          (hEdgeSymm b a).trans ((congrArg Prod.fst hPair).symm.trans (hEdgeSymm u w))
        have hau : a = u := hHalfMatch (Or.symm hab) (Or.inr huw_S) hbw he_sym
        rwa [hau, hbw]

  
  have hLiftCyc : ∀ C : List (Fin V),
      3 ≤ C.length → C.Nodup →
      (∀ k : Fin C.length,
        cut2eabHasUndirEdge S (C[k.val]'k.isLt)
          (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) →
      let C' := cut2eabLiftCycle S C
      C'.length = 2 * C.length ∧
      C'.Nodup ∧
      (∀ k : Fin C.length,
        ∀ h0 : 2 * k.val < C'.length, ∀ h1 : 2 * k.val + 1 < C'.length,
          C'[2 * k.val]'h0 = cut2eabOrigVert S (C[k.val]'k.isLt) ∧
          C'[2 * k.val + 1]'h1 =
            cut2eabEdgeVert S (C[k.val]'k.isLt)
              (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
      (∀ u : Fin V',
        u ∈ C' ↔
          (∃ v ∈ C, u = cut2eabOrigVert S v) ∨
          (∃ k : Fin C.length,
            u = cut2eabEdgeVert S (C[k.val]'k.isLt)
              (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))))) := by
    intro C hC_len hC_nd hC_edges
    let L := C.length
    let g₁ : Fin L → Fin V' := fun k => cut2eabOrigVert S (C[k.val]'k.isLt)
    let g₂ : Fin L → Fin V' := fun k =>
      cut2eabEdgeVert S (C[k.val]'k.isLt)
        (C[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
    obtain ⟨hlen_raw, hget_raw⟩ := hPairFlatMap (List.finRange L) g₁ g₂
    have hlen : (cut2eabLiftCycle S C).length = 2 * L := by
      change ((List.finRange L).flatMap (fun k => [g₁ k, g₂ k])).length = 2 * L
      rw [hlen_raw, List.length_finRange]
    have hget : ∀ k : Fin L,
        ∀ h0 : 2 * k.val < (cut2eabLiftCycle S C).length,
        ∀ h1 : 2 * k.val + 1 < (cut2eabLiftCycle S C).length,
          (cut2eabLiftCycle S C)[2 * k.val]'h0 = g₁ k ∧
          (cut2eabLiftCycle S C)[2 * k.val + 1]'h1 = g₂ k := by
      intro k h0 h1
      have hkr : k.val < (List.finRange L).length := by rw [List.length_finRange]; exact k.isLt
      have hfin_eq : (List.finRange L)[k.val]'hkr = k := by
        ext; simp
      obtain ⟨hg0, hg1⟩ := hget_raw k.val hkr h0 h1
      rw [hfin_eq] at hg0 hg1
      exact ⟨hg0, hg1⟩
    have hmem : ∀ u : Fin V',
        u ∈ cut2eabLiftCycle S C ↔
          (∃ v ∈ C, u = cut2eabOrigVert S v) ∨ (∃ k : Fin L, u = g₂ k) := by
      intro u
      unfold cut2eabLiftCycle
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨k, _, hu_in⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_in
        rcases hu_in with rfl | rfl
        · exact Or.inl ⟨C[k.val]'k.isLt, List.getElem_mem k.isLt, rfl⟩
        · exact Or.inr ⟨k, rfl⟩
      · rintro (⟨v, hv_C, rfl⟩ | ⟨k, rfl⟩)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_C
          exact ⟨⟨i, hi⟩, List.mem_finRange _, by simp⟩
        · exact ⟨k, List.mem_finRange k, by simp [g₂, L]⟩
    have hnd : (cut2eabLiftCycle S C).Nodup := by
      unfold cut2eabLiftCycle
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro k _
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro hEq
        have hv1 : (cut2eabOrigVert S (C[k.val]'k.isLt)).val < V := (C[k.val]'k.isLt).isLt
        have hv2 : V ≤ (g₂ k).val := (hEdgeBounds _ _ (hC_edges k)).1
        have hvEq : (cut2eabOrigVert S (C[k.val]'k.isLt)).val = (g₂ k).val :=
          congrArg Fin.val hEq
        omega
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange L)
        intro k₁ k₂ _ _ hne u hu1 hu2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with hEq | hEq
        · have hc_eq : C[k₁.val]'k₁.isLt = C[k₂.val]'k₂.isLt := Fin.ext (by
            have hv := congrArg Fin.val hEq
            dsimp only [cut2eabOrigVert] at hv
            exact hv)
          exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp hc_eq))
        · have hv1 : (C[k₁.val]'k₁.isLt).val < V := (C[k₁.val]'k₁.isLt).isLt
          have hv2 : V ≤ (g₂ k₂).val := (hEdgeBounds _ _ (hC_edges k₂)).1
          have hvEq : (C[k₁.val]'k₁.isLt).val = (g₂ k₂).val := congrArg Fin.val hEq
          omega
        · have hv1 : V ≤ (g₂ k₁).val := (hEdgeBounds _ _ (hC_edges k₁)).1
          have hv2 : (C[k₂.val]'k₂.isLt).val < V := (C[k₂.val]'k₂.isLt).isLt
          have hvEq : (g₂ k₁).val = (C[k₂.val]'k₂.isLt).val := congrArg Fin.val hEq
          omega
        · have hp := (hEdgeInj _ _ _ _ (hC_edges k₁) (hC_edges k₂)).mp hEq
          have hm1 : C[k₁.val]'k₁.isLt ∈
              ({C[k₂.val]'k₂.isLt,
                C[(k₂.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} :
                Finset (Fin V)) := by
            rw [← hp]; exact Finset.mem_insert_self _ _
          have hm2 : C[k₂.val]'k₂.isLt ∈
              ({C[k₁.val]'k₁.isLt,
                C[(k₁.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))} :
                Finset (Fin V)) := by
            rw [hp]; exact Finset.mem_insert_self _ _
          have hk1_mod : k₁.val = (k₂.val + 1) % L := by
            rcases Finset.mem_insert.mp hm1 with h12 | h1_next
            · exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp h12)) hne
            · exact (List.Nodup.getElem_inj_iff hC_nd).mp (Finset.mem_singleton.mp h1_next)
          have hk2_mod : k₂.val = (k₁.val + 1) % L := by
            rcases Finset.mem_insert.mp hm2 with h21 | h2_next
            · exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp h21)).symm hne
            · exact (List.Nodup.getElem_inj_iff hC_nd).mp (Finset.mem_singleton.mp h2_next)
          have hSuccMod : ∀ a : ℕ, a < L → (a + 1) % L = if a + 1 < L then a + 1 else 0 := by
            intro a ha
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have heq : a + 1 = L := by omega
              rw [heq, Nat.mod_self]
          rw [hSuccMod k₂.val k₂.isLt] at hk1_mod
          rw [hSuccMod k₁.val k₁.isLt] at hk2_mod
          have := k₁.isLt
          have := k₂.isLt
          split_ifs at hk1_mod hk2_mod <;> omega
    exact ⟨hlen, hnd, hget, hmem⟩

  
  have hcp_edges : ∀ k : Fin c_p.length,
      cut2eabHasUndirEdge S (c_p[k.val]'k.isLt)
        (c_p[(k.val + 1) % c_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro k
    have hmem : (c_p[k.val]'k.isLt,
        c_p[(k.val + 1) % c_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈ bdryDir :=
      List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    exact Or.inl (hBdry_in _ hmem).1

  have hcm_edges : ∀ k : Fin c_m.length,
      cut2eabHasUndirEdge S (c_m[k.val]'k.isLt)
        (c_m[(k.val + 1) % c_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro k
    have hcyc : (c_m[k.val]'k.isLt,
        c_m[(k.val + 1) % c_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∈
        cut2eCycleDirEdges c_m :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hmem : (c_m[(k.val + 1) % c_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)),
        c_m[k.val]'k.isLt) ∈ bdryDir :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hcyc, rfl⟩)
    exact Or.inr (hBdry_in _ hmem).1

  obtain ⟨hcm'_len2, hcm'_nd, hcm'_get, hcm'_mem⟩ := hLiftCyc c_m hcm_len hcm_nd hcm_edges
  obtain ⟨hcp'_len2, hcp'_nd, hcp'_get, hcp'_mem⟩ := hLiftCyc c_p hcp_len hcp_nd hcp_edges

  have hcm'_len : 3 ≤ c_m'.length := by dsimp only [c_m']; omega
  have hcp'_len : 3 ≤ c_p'.length := by dsimp only [c_p']; omega

  have hcm'_cp'_disj : ∀ u ∈ c_m', u ∉ c_p' := by
    intro u hum hup
    rcases (hcm'_mem u).mp hum with ⟨v₁, hv₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
      rcases (hcp'_mem _).mp hup with ⟨v₂, hv₂, hEq⟩ | ⟨k₂, hEq⟩
    · have hvEq : v₁ = v₂ := Fin.ext (by
        have hv := congrArg Fin.val hEq
        dsimp only [cut2eabOrigVert] at hv
        exact hv)
      exact hcm_cp_disj v₁ hv₁ (hvEq ▸ hv₂)
    · have hv1 : v₁.val < V := v₁.isLt
      have hv2 := (hEdgeBounds _ _ (hcp_edges k₂)).1
      have hvEq := congrArg Fin.val hEq
      dsimp only [cut2eabOrigVert] at hvEq
      omega
    · have hv1 := (hEdgeBounds _ _ (hcm_edges k₁)).1
      have hv2 : v₂.val < V := v₂.isLt
      have hvEq := congrArg Fin.val hEq
      dsimp only [cut2eabOrigVert] at hvEq
      omega
    · have hp := (hEdgeInj _ _ _ _ (hcm_edges k₁) (hcp_edges k₂)).mp hEq
      have hm : c_m[k₁.val]'k₁.isLt ∈
          ({c_p[k₂.val]'k₂.isLt,
            c_p[(k₂.val + 1) % c_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))} :
            Finset (Fin V)) := by
        rw [← hp]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hcm_cp_disj _ (List.getElem_mem k₁.isLt) (h1 ▸ List.getElem_mem k₂.isLt)
      · exact hcm_cp_disj _ (List.getElem_mem k₁.isLt)
          ((Finset.mem_singleton.mp h2) ▸ List.getElem_mem _)

  
  have hLiftCycDirEdges : ∀ (C : List (Fin V)),
      3 ≤ C.length → C.Nodup →
      (∀ k : Fin C.length,
        cut2eabHasUndirEdge S (C[k.val]'k.isLt)
          (C[(k.val + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) →
      ∀ d : Fin V' × Fin V',
        d ∈ cut2eCycleDirEdges (cut2eabLiftCycle S C) ↔
          ∃ u w : Fin V, (u, w) ∈ cut2eCycleDirEdges C ∧
            (d = (cut2eabOrigVert S u, cut2eabEdgeVert S u w) ∨
             d = (cut2eabEdgeVert S u w, cut2eabOrigVert S w)) := by
    intro C hC_len hC_nd hC_edges d
    obtain ⟨hL2, _, hC'_get, _⟩ := hLiftCyc C hC_len hC_nd hC_edges
    let L := C.length
    let C' := cut2eabLiftCycle S C
    have hL_pos : 0 < L := by omega
    constructor
    · intro hd
      rcases List.mem_map.mp hd with ⟨m, _, rfl⟩
      have hm_lt : m.val < 2 * L := hL2 ▸ m.isLt
      let k : Fin L := ⟨m.val / 2, by omega⟩
      let k_next : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL_pos⟩
      have h0 : 2 * k.val < C'.length := by rw [hL2]; omega
      have h1 : 2 * k.val + 1 < C'.length := by rw [hL2]; omega
      obtain ⟨hget0, hget1⟩ := hC'_get k h0 h1
      have hkn0 : 2 * k_next.val < C'.length := by rw [hL2]; have := k_next.isLt; omega
      have hkn1 : 2 * k_next.val + 1 < C'.length := by rw [hL2]; have := k_next.isLt; omega
      obtain ⟨hget_next0, _⟩ := hC'_get k_next hkn0 hkn1
      have huw_mem : (C[k.val]'k.isLt, C[k_next.val]'k_next.isLt) ∈ cut2eCycleDirEdges C :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      by_cases hpar : m.val % 2 = 0
      · have hm0 : m.val = 2 * k.val := by dsimp [k]; omega
        have hm1 : (m.val + 1) % (cut2eabLiftCycle S C).length = 2 * k.val + 1 := by
          rw [hm0, hL2]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨C[k.val]'k.isLt, C[k_next.val]'k_next.isLt, huw_mem, Or.inl ?_⟩
        exact Prod.ext (by simp [hm0, hget0]) (by simp [hm1, hget1, k_next, L])
      · have hm1 : m.val = 2 * k.val + 1 := by dsimp [k]; omega
        have hm2 : (m.val + 1) % (cut2eabLiftCycle S C).length = 2 * k_next.val := by
          rw [hm1, hL2]
          have hmul : 2 * k.val + 1 + 1 = 2 * (k.val + 1) := by omega
          rw [hmul, Nat.mul_mod_mul_left 2 (k.val + 1) L]
        refine ⟨C[k.val]'k.isLt, C[k_next.val]'k_next.isLt, huw_mem, Or.inr ?_⟩
        exact Prod.ext (by simp [hm1, hget1, k_next, L]) (by simp [hm2, hget_next0])
    · rintro ⟨u, w, huw, hd_eq⟩
      rcases List.mem_map.mp huw with ⟨k, _, hkw⟩
      have hu : C[k.val]'k.isLt = u := congrArg Prod.fst hkw
      have hw : C[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos) = w := congrArg Prod.snd hkw
      subst hu hw
      let k_next : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL_pos⟩
      have h0 : 2 * k.val < C'.length := by rw [hL2]; omega
      have h1 : 2 * k.val + 1 < C'.length := by rw [hL2]; omega
      obtain ⟨hget0, hget1⟩ := hC'_get k h0 h1
      have hkn0 : 2 * k_next.val < C'.length := by rw [hL2]; have := k_next.isLt; omega
      have hkn1 : 2 * k_next.val + 1 < C'.length := by rw [hL2]; have := k_next.isLt; omega
      obtain ⟨hget_next0, _⟩ := hC'_get k_next hkn0 hkn1
      rcases hd_eq with rfl | rfl
      · let m : Fin C'.length := ⟨2 * k.val, h0⟩
        have hm1 : (2 * k.val + 1) % (cut2eabLiftCycle S C).length = 2 * k.val + 1 := by
          rw [hL2]; exact Nat.mod_eq_of_lt (by omega)
        refine List.mem_map.mpr ⟨m, List.mem_finRange m, ?_⟩
        exact Prod.ext (by simp [m, hget0]) (by simp [m, C', hm1, hget1, L])
      · let m : Fin C'.length := ⟨2 * k.val + 1, h1⟩
        have hm2 : (2 * k.val + 1 + 1) % (cut2eabLiftCycle S C).length = 2 * k_next.val := by
          rw [hL2]
          have hmul : 2 * k.val + 1 + 1 = 2 * (k.val + 1) := by omega
          rw [hmul, Nat.mul_mod_mul_left 2 (k.val + 1) L]
        refine List.mem_map.mpr ⟨m, List.mem_finRange m, ?_⟩
        exact Prod.ext (by simp [m, hget1, L]) (by simp [m, C', hm2, hget_next0, k_next, L])

  have hBdryDir'_iff : ∀ e : Fin V' × Fin V',
      e ∈ bdryDir' ↔
        ∃ a b : Fin V, (a, b) ∈ bdryDir ∧
          (e = (cut2eabOrigVert S a, cut2eabEdgeVert S a b) ∨
           e = (cut2eabEdgeVert S a b, cut2eabOrigVert S b)) := by
    intro e
    dsimp only [bdryDir', bdryDir]
    rw [List.mem_append]
    constructor
    · rintro (hep | hem)
      · obtain ⟨a, b, hab, he_eq⟩ :=
          (hLiftCycDirEdges c_p hcp_len hcp_nd hcp_edges e).mp hep
        exact ⟨a, b, List.mem_append_left _ hab, he_eq⟩
      · rcases List.mem_map.mp hem with ⟨d, hd, rfl⟩
        obtain ⟨u, w, huw, hd_eq⟩ :=
          (hLiftCycDirEdges c_m hcm_len hcm_nd hcm_edges d).mp hd
        have hw_u : (w, u) ∈ bdryDir :=
          List.mem_append_right _ (List.mem_map.mpr ⟨(u, w), huw, rfl⟩)
        rcases hd_eq with rfl | rfl
        · refine ⟨w, u, hw_u, Or.inr ?_⟩
          simp [Prod.swap, hEdgeSymm u w]
        · refine ⟨w, u, hw_u, Or.inl ?_⟩
          simp [Prod.swap, hEdgeSymm u w]
    · rintro ⟨a, b, hab_bdry, he_eq⟩
      rcases List.mem_append.mp hab_bdry with hab_p | hab_m
      · exact Or.inl ((hLiftCycDirEdges c_p hcp_len hcp_nd hcp_edges e).mpr
          ⟨a, b, hab_p, he_eq⟩)
      · rcases List.mem_map.mp hab_m with ⟨⟨u, w⟩, huw, hswap⟩
        have ha : w = a := congrArg Prod.fst hswap
        have hb : u = b := congrArg Prod.snd hswap
        subst ha hb
        refine Or.inr (List.mem_map.mpr ⟨(e.2, e.1), ?_, Prod.swap_swap e⟩)
        refine (hLiftCycDirEdges c_m hcm_len hcm_nd hcm_edges (e.2, e.1)).mpr ⟨u, w, huw, ?_⟩
        rcases he_eq with rfl | rfl
        · exact Or.inr (by simp [hEdgeSymm w u])
        · exact Or.inl (by simp [hEdgeSymm w u])

  
  have hBdry'_in : ∀ e ∈ bdryDir',
      e ∈ combDirEdges S' ∧ (e.2, e.1) ∉ combDirEdges S' := by
    intro e he
    obtain ⟨a, b, hab_B, he_eq⟩ := (hBdryDir'_iff e).mp he
    obtain ⟨hab_in, hba_out⟩ := hBdry_in (a, b) hab_B
    have hba_undir : cut2eabHasUndirEdge S b a := Or.inr hab_in
    rcases he_eq with rfl | rfl
    · refine ⟨(hSubdivPair a b hab_in).1, ?_⟩
      dsimp only
      rw [hEdgeSymm a b]
      exact fun h => hba_out ((hHalfEdgeIff hba_undir).2.mp h)
    · refine ⟨(hSubdivPair a b hab_in).2, ?_⟩
      dsimp only
      rw [hEdgeSymm a b]
      exact fun h => hba_out ((hHalfEdgeIff hba_undir).1.mp h)

  
  have hInt'_iff : ∀ e ∈ combDirEdges S',
      (e.2, e.1) ∈ combDirEdges S' ↔ e ∉ bdryDir' := by
    intro e he_in
    constructor
    · intro hrev he_B
      exact (hBdry'_in e he_B).2 hrev
    · intro he_notB
      rw [hDE_S'_eq, List.mem_flatMap] at he_in
      rcases he_in with ⟨i, _, he_i⟩
      rcases List.mem_map.mp he_i with ⟨p, hp, hEq⟩
      by_cases hp6 : p.1 = 6 ∨ p.2 = 6
      · have hp_rev := hMod_de_6 p hp hp6
        rw [← hEq, hDE_S'_eq]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hp_rev⟩
      · have ⟨hp6_1, hp6_2⟩ := not_or.mp hp6
        rcases hBlockNonFace i p hp hp6_1 hp6_2 with ⟨u, w, huw, hb⟩ | ⟨u, w, huw, hb⟩
        · have huw_S : (u, w) ∈ combDirEdges S := by
            rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, huw⟩
          have he_form : e = (cut2eabOrigVert S u, cut2eabEdgeVert S u w) := hEq.symm.trans hb
          have huw_notB : (u, w) ∉ bdryDir := fun huw_B =>
            he_notB ((hBdryDir'_iff e).mpr ⟨u, w, huw_B, Or.inl he_form⟩)
          have hwu_S : (w, u) ∈ combDirEdges S := (hInt_iff (u, w) huw_S).mpr huw_notB
          rw [he_form]
          dsimp only
          rw [hEdgeSymm u w]
          exact (hSubdivPair w u hwu_S).2
        · have huw_S : (u, w) ∈ combDirEdges S := by
            rw [hDE_S_eq]; exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, huw⟩
          have he_form : e = (cut2eabEdgeVert S u w, cut2eabOrigVert S w) := hEq.symm.trans hb
          have huw_notB : (u, w) ∉ bdryDir := fun huw_B =>
            he_notB ((hBdryDir'_iff e).mpr ⟨u, w, huw_B, Or.inr he_form⟩)
          have hwu_S : (w, u) ∈ combDirEdges S := (hInt_iff (u, w) huw_S).mpr huw_notB
          rw [he_form]
          dsimp only
          rw [hEdgeSymm u w]
          exact (hSubdivPair w u hwu_S).1

  
  obtain ⟨hBdry_nd, hBdry_len⟩ := hBdryNodupLen c_m c_p hcm_nd hcp_nd hcm_cp_disj
  obtain ⟨hBdry'_nd, hBdry'_len⟩ := hBdryNodupLen c_m' c_p' hcm'_nd hcp'_nd hcm'_cp'_disj

  obtain ⟨_, hCardEdges_S, hDouble_S⟩ :=
    hSurfDoubleCount V S bdryDir hS_dist hDE_nd hBdry_nd hBdry_in hInt_iff
  obtain ⟨hBdry_edges', hCardEdges_S', hDouble_S'⟩ :=
    hSurfDoubleCount V' S' bdryDir' hTri'_dist_and_face.1 hDE'_nd hBdry'_nd hBdry'_in hInt'_iff

  have hEuler' : (V' : ℤ) - ((surf2Edges V' F'_std).card : ℤ) + (S'.length : ℤ) = 0 := by
    have hV'_def : V' = V + (cut2eabUndirEdgeList S).length + S.length := rfl
    dsimp only [F'_std]
    rw [hCardEdges_S] at hEuler
    rw [hCardEdges_S']
    dsimp only [V', S', c_m', c_p', bdryDir, bdryDir'] at hV'_def hS'_len hDouble_S hBdry_len hDouble_S' hBdry'_len hcm'_len2 hcp'_len2 ⊢
    omega

  exact ⟨hV'_pos, hS'_ne, hF'_nd, hTri'_dist_and_face.1, hVerts', hConn',
    hcm'_len, hcp'_len, hcm'_nd, hcp'_nd, hcm'_cp'_disj, hDE'_nd,
    hBdry'_in, hInt'_iff, hBdry_edges', hEuler',
    hEdgeSymm, hEdgeBounds, hEdgeInj, hSubdivPair,
    hTri'_dist_and_face.2, hNonFaceEdge, hLiftCyc⟩

