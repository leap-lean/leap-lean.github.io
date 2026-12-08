import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part136

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epz_clearance_delta_and_map_transfers : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ)
      (sh₁ sh₂ : CombTri N₂ → ℤ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let π := fc1tpzPi C_ann N₂ ι_surf
       let ι_K' := ι_K₁.comp π
       let vMap := fc1tpzVMap C_ann N₂
       let emb_out := fc1tpzEmbOut C_ann N₂
       let h' := cut2epzH C_ann h_1 c₁ N₂
       let ψ' := ψ_1 ∘ π
       let y₂' := y₂_1 ∘ π
       let T_K'_m := K'.carrier ∩ π ⁻¹' T_K1_m
       let T_K'_p := K'.carrier ∩ π ⁻¹' T_K1_p
       let S_mid_K' := K'.carrier ∩ π ⁻¹' S_mid_1
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
       ∃ (δ : ℝ) (v_r2' v_r3' : Fin 4 → Fin K'.n),
         0 < δ ∧ δ < 1 / 32 ∧
         Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
         IsPreconnected K'.carrier ∧
         IsClosed T_K'_m ∧ IsClosed T_K'_p ∧ IsClosed S_mid_K' ∧
         Disjoint T_K'_m T_K'_p ∧ Disjoint T_K'_m S_mid_K' ∧ Disjoint T_K'_p S_mid_K' ∧
         K'.bdryCarrier = T_K'_m ∪ T_K'_p ∪ S_mid_K' ∧
         wtHasOuterShell12 W₁₁ K' t₀ ι_K' S_mid_K' r₂ r₃ v_r2' v_r3' ∧
         (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
           Disjoint (zhSimplexCarrier K'.n (zhTetFinset t)) S_mid_K' ∧
           (∀ i : Fin 4, v_r2' i ∉ zhTetFinset t ∧ v_r3' i ∉ zhTetFinset t)) ∧
         (∀ w ∈ K'.bdryCarrier, w ∈ T_K'_m ∨ w ∈ T_K'_p ∨ w ∈ S_mid_K') ∧
         (∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b →
           zhSimplexCarrier K'.n f_b ⊆ T_K'_m ∨
           zhSimplexCarrier K'.n f_b ⊆ T_K'_p ∨
           zhSimplexCarrier K'.n f_b ⊆ S_mid_K') ∧
         ι_K' '' T_K'_m = ι₁_ext '' T'_minus ∧
         ι_K' '' T_K'_p = ι₁_ext '' T'_plus ∧
         ContinuousOn ψ' K'.carrier ∧
         ContinuousOn y₂' K'.carrier ∧
         (∀ w ∈ S_mid_K', ψ' w = 0) ∧
         (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → y₂' w = (φ₁ w₁).2.2) ∧
         (∃ G' : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ),
           ContinuousOn G' (Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier) ∧
           (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → G' (0, w) = (φ₁ w₁).2.1) ∧
           (∀ w ∈ K'.carrier, G' (1, w) = ψ' w)) ∧
         (∀ w ∈ T_K'_m, (QuotientAddGroup.mk (-(1 / 8 : ℝ)), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w)) ∧
         (∀ w ∈ T_K'_p, (QuotientAddGroup.mk (1 / 8 : ℝ), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w)) ∧
         (∀ t ∈ K'.tets,
           ∃ (ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
             (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ_t u - ℓ_t v| < 1 / 8 ∧ |m_t u - m_t v| < 1 / 8) ∧
             (∀ u ∈ stdTetSet3,
               ψ' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (ℓ_t u) ∧
               y₂' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (m_t u))) ∧
         (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
           ∀ b ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' b - c₁|) ∧
         (∀ u : Fin N₂, ∀ (k : ℤ) (τ : CombTri N₂), τ ∈ tris₂ → u ∈ dTriFinset τ →
           let T := cut2eLiftTri2D pFund sh₁ sh₂ τ k
           ∀ t ∈ K'.tets, vMap u ∈ zhTetFinset t → ∀ b ∈ zhTetFinset t \ C'₂,
             ∀ (_ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
               (∀ q ∈ stdTetSet3, y₂' (zhStdTetEmbed K'.n t q) = QuotientAddGroup.mk (m_t q)) →
               ∀ q_u ∈ stdTetSet3, ∀ q_b ∈ stdTetSet3,
                 zhStdTetEmbed K'.n t q_u = Pi.single (vMap u) 1 →
                 zhStdTetEmbed K'.n t q_b = Pi.single b 1 →
                 (δ / |h' b - c₁|) * |m_t q_b - m_t q_u| <
                   (1 / 16) * det2D (T.2.1 - T.1) (T.2.2 - T.1) /
                     (1 + |(T.2.1 - T.1).1| + |(T.2.1 - T.1).2| +
                       |(T.2.2 - T.1).1| + |(T.2.2 - T.1).2|)) ∧
         (∀ (ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n),
           (∀ (j : Fin m_sph) (s : Fin (S_sph j).n),
             ∃ hs : ι_sph j s ∉ C_ann, ι_sph' j s = emb_out ⟨ι_sph j s, hs⟩) →
           let V_sph_all := Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph' j))
           (∀ w ∈ K'.carrier,
             (∀ v ∈ C'₂ ∪ V_sph_all, w v = 0) →
             ∀ r ∈ Set.Icc (c₁ - δ) (c₁ + δ), ψ' w ≠ QuotientAddGroup.mk r) ∧
           (∀ w ∈ K'.carrier,
             ψ' w = QuotientAddGroup.mk c₁ ↔
               w ∈ surf2Carrier K'.n (tris₂.map (fun τ => {vMap τ.1, vMap τ.2.1, vMap τ.2.2})) ∨
               ∃ j : Fin m_sph, w ∈ pbtcPushLinear (ι_sph' j) '' (S_sph j).carrier) ∧
           (∀ j : Fin m_sph,
             let V_j := Finset.univ.image (ι_sph' j)
             ∀ t ∈ K'.tets, (zhTetFinset t ∩ V_j).Nonempty →
               ∀ w ∈ zhTetFinset t \ V_j, 3 * δ ≤ |h' w - c₁|))) :=
by
  classical
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund sh₁ sh₂
    hPrep _hRef hStrip hPatch hCarr hBase
  dsimp only
  let K' : ZHCombMan3 := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1tpzPi C_ann N₂ ι_surf
  let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K₁.comp π
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let h' : Fin K'.n → ℝ := cut2epzH C_ann h_1 c₁ N₂
  let ψ' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := ψ_1 ∘ π
  let y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := y₂_1 ∘ π
  let T_K'_m : Set (Fin K'.n → ℝ) := K'.carrier ∩ π ⁻¹' T_K1_m
  let T_K'_p : Set (Fin K'.n → ℝ) := K'.carrier ∩ π ⁻¹' T_K1_p
  let S_mid_K' : Set (Fin K'.n → ℝ) := K'.carrier ∩ π ⁻¹' S_mid_1
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let F_ann : List (Finset (Fin K₁.n)) :=
    (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
  let F'₂ : List (Finset (Fin K'.n)) :=
    tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)))

  rcases hPrep with ⟨hProper, _, _, hCann_sub, hOriAnn, hFann_iff,
    _, _, _, _, _, _, _, _, hh1_star, hf_surf_2sided, _,
    hStar_Cann, hSph_all, _, hX0_union⟩
  rcases hProper with ⟨hr2_lo, hr2_r3, _, _, _, hFC1_K1, hPreconn_K1, _, _,
    hCl_TK1m, hCl_TK1p, hCl_Smid1, hDisj_K1_mp, hDisj_K1_mS, hDisj_K1_pS,
    hBdry_K1, hImg_TK1m, hImg_TK1p, hShell_K1, _,
    ⟨α_safe, hr3_α, _, hDisj_X1_α, hDisj_X0_α⟩,
    hCont_ψ1, hCont_y2_1, hy2_1_compat,
    ⟨G_K1, hCont_GK1, hGK1_0, hGK1_1, _⟩,
    hslab_K1_m, hslab_K1_p, hψ1_r3, hAff_K1, _, _, hZero_K1, hNotSub_X0_K1, _⟩
  rcases hCarr with ⟨hInj_π_raw, hImg_π_raw, hImg_F'2_raw, hTet_π⟩
  rcases hBase with ⟨_, _, _, _, _, _, _, hBdry_π_raw, _⟩
  have hInj_π : Set.InjOn π K'.carrier := hInj_π_raw
  have hImg_π : π '' K'.carrier = K₁.carrier := hImg_π_raw
  have hImg_F'2 : π '' surf2Carrier K'.n F'₂ = surf2Carrier K₁.n F_ann := hImg_F'2_raw
  have hBdry_π : π '' K'.bdryCarrier = K₁.bdryCarrier := hBdry_π_raw
  rcases hShell_K1 with ⟨hInj_vr2_1, hInj_vr3_1, hNe_vr23_1,
    hImg_vr2_1, hImg_vr3_1, hSmid1_eq, hPat_fwd_1, hPat_rev_1⟩
  have hCard4_K1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hFC1_K1.2.2.1
  have hVertTet_K1 : ∀ v : Fin K₁.n, ∃ t ∈ K₁.tets, v ∈ zhTetFinset t := hFC1_K1.2.2.2.1
  have hOriAnn_nd : ∀ τ ∈ tris_ann, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hOriAnn.2.2.2.1
  have hStrip_tri := hStrip.2.2.2.2.2.1
  have hTet_m0 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), t.1 ∈ zhTetFinset t :=
    fun _ => by simp [zhTetFinset]
  have hTet_m1 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), t.2.1 ∈ zhTetFinset t :=
    fun _ => by simp [zhTetFinset]
  have hTet_m2 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), t.2.2.1 ∈ zhTetFinset t :=
    fun _ => by simp [zhTetFinset]
  have hTet_m3 : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), t.2.2.2 ∈ zhTetFinset t :=
    fun _ => by simp [zhTetFinset]

  
  
  
  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    have hComp_box : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed_s : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
            (⋂ i : Fin n, ⋂ (_ : i ∉ s), {w : Fin n → ℝ | w i = 0})) := by
        ext w; simp [zhSimplexCarrier]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
      refine (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const).inter ?_
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_box hClosed_s ?_
    intro w ⟨hw_nonneg, hw_sum, _⟩ i _
    refine ⟨hw_nonneg i, ?_⟩
    calc w i ≤ ∑ j : Fin n, w j :=
        Finset.single_le_sum (fun j _ => hw_nonneg j) (Finset.mem_univ i)
      _ = 1 := hw_sum

  have hComp_carr : ∀ M : ZHCombMan3, IsCompact M.carrier := by
    intro M
    have hEq : M.carrier = ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact M.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp M.n (zhTetFinset t))

  have hBdry_sub_carr : ∀ M : ZHCombMan3, M.bdryCarrier ⊆ M.carrier := by
    rintro M w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hne : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp at hlen
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at ht_mem
    exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (ht_mem.2 hf))⟩

  have hSingle_mem_simp : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v <;> simp [h]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hi; exact Pi.single_eq_of_ne hi 1
      · intro h_abs; exact absurd (Finset.mem_univ v) h_abs
    · have hne : i ≠ v := fun h => hi (h ▸ hv)
      exact Pi.single_eq_of_ne hne 1

  have hInj_emb : Function.Injective emb_out := by
    intro x y hxy
    have h1 := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hxy
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    exact Subtype.ext (Subtype.mk.inj h2)

  have hEmb_not_C'2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
    intro x hmem
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
    have hlt : (emb_out x).val < fc1tpzNOut C_ann := by
      dsimp only [emb_out, fc1tpzEmbOut, fc1tpzNOut]
      rw [Fin.val_castAdd]
      exact ((fc1tpzOutFinset C_ann).equivFin _).isLt
    have hge : fc1tpzNOut C_ann ≤ (vMap u).val := by
      dsimp only [vMap, fc1tpzVMap]
      rw [Fin.val_natAdd]
      omega
    have heq : (vMap u).val = (emb_out x).val := congrArg Fin.val hu
    omega

  have hPi_single : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
      π (Pi.single (emb_out x) 1) = Pi.single x.1 (1 : ℝ) := by
    intro x
    change Fintype.linearCombination ℝ (fc1tpzVertVec C_ann N₂ ι_surf)
      (Pi.single (emb_out x) 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [emb_out, fc1tpzEmbOut, fc1tpzVertVec, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hh'_emb : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, h' (emb_out x) = h_1 x.1 := by
    intro x
    dsimp only [h', emb_out, cut2epzH, fc1tpzEmbOut, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hPi_out : ∀ (w : Fin K'.n → ℝ) (x : {i : Fin K₁.n // i ∉ C_ann}),
      (π w) x.1 = w (emb_out x) := by
    intro w x
    change (∑ q : Fin (fc1tpzNOut C_ann + N₂), w q • fc1tpzVertVec C_ann N₂ ι_surf q) x.1 = _
    rw [Finset.sum_apply, Fin.sum_univ_add]
    have hR : (∑ u : Fin N₂, (w (Fin.natAdd (fc1tpzNOut C_ann) u) •
        fc1tpzVertVec C_ann N₂ ι_surf (Fin.natAdd (fc1tpzNOut C_ann) u)) x.1) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      simp only [fc1tpzVertVec, Fin.addCases_right, fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      suffices (∑ r : Fin C_ann.card,
          ι_surf (Pi.single u 1) r *
            (Pi.single ((C_ann.equivFin.symm r).1) (1 : ℝ) : Fin K₁.n → ℝ) x.1) = 0 by
        rw [this, mul_zero]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : x.1 ≠ (C_ann.equivFin.symm r).1 := fun heq =>
        x.2 (heq ▸ (C_ann.equivFin.symm r).2)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hR, add_zero]
    let j₀ : Fin (fc1tpzNOut C_ann) :=
      (fc1tpzOutFinset C_ann).equivFin ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
    rw [Finset.sum_eq_single j₀]
    · dsimp only [fc1tpzVertVec, emb_out, fc1tpzEmbOut, fc1tpzNOut, j₀]
      rw [Fin.addCases_left, Equiv.symm_apply_apply]
      simp
    · intro j _ hj
      simp only [fc1tpzVertVec, Fin.addCases_left, Pi.smul_apply, smul_eq_mul]
      have hne : x.1 ≠ ((fc1tpzOutFinset C_ann).equivFin.symm j).1 := by
        intro heq
        apply hj
        apply (fc1tpzOutFinset C_ann).equivFin.symm.injective
        apply Subtype.ext
        dsimp only [j₀]
        rw [Equiv.symm_apply_apply]
        exact heq.symm
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h_abs
      exact absurd (Finset.mem_univ j₀) h_abs

  have hPi_in : ∀ (w : Fin K'.n → ℝ),
      (∀ u : Fin N₂, w (vMap u) = 0) → ∀ i ∈ C_ann, (π w) i = 0 := by
    intro w hw0 i hi
    change (∑ q : Fin (fc1tpzNOut C_ann + N₂), w q • fc1tpzVertVec C_ann N₂ ι_surf q) i = 0
    rw [Finset.sum_apply, Fin.sum_univ_add]
    have hL : (∑ j : Fin (fc1tpzNOut C_ann), (w (Fin.castAdd N₂ j) •
        fc1tpzVertVec C_ann N₂ ι_surf (Fin.castAdd N₂ j)) i) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [fc1tpzVertVec, Fin.addCases_left, Pi.smul_apply, smul_eq_mul]
      have hmem := ((fc1tpzOutFinset C_ann).equivFin.symm j).2
      have hnot : ((fc1tpzOutFinset C_ann).equivFin.symm j).1 ∉ C_ann :=
        (Finset.mem_sdiff.mp hmem).2
      have hne : i ≠ ((fc1tpzOutFinset C_ann).equivFin.symm j).1 :=
        fun heq => hnot (heq ▸ hi)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    have hR : (∑ u : Fin N₂, (w (Fin.natAdd (fc1tpzNOut C_ann) u) •
        fc1tpzVertVec C_ann N₂ ι_surf (Fin.natAdd (fc1tpzNOut C_ann) u)) i) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have h0 : w (Fin.natAdd (fc1tpzNOut C_ann) u) = 0 := hw0 u
      simp [h0]
    rw [hL, hR, add_zero]

  have hOutC_len : ∀ (s : Finset (Fin K₁.n))
      (dec : (w : Fin K₁.n) → Decidable (w ∈ s ∧ w ∉ C_ann)),
      ((List.finRange K₁.n).filterMap (fun w =>
        @dite (Option {x : Fin K₁.n // x ∉ C_ann}) (w ∈ s ∧ w ∉ C_ann) (dec w)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none))).length =
      (s \ C_ann).card := by
    intro s dec
    have hmap : ∀ L : List (Fin K₁.n),
        (L.filterMap (fun w =>
          @dite (Option {x : Fin K₁.n // x ∉ C_ann}) (w ∈ s ∧ w ∉ C_ann) (dec w)
            (fun hw => some ⟨w, hw.2⟩) (fun _ => none))).map Subtype.val =
        L.filter (fun w => decide (w ∈ s ∧ w ∉ C_ann)) := by
      intro L
      induction L with
      | nil => rfl
      | cons a as ih =>
        cases dec a with
        | isFalse ha => simp [ha, ih]
        | isTrue ha => simp [ha, ih]
    rw [← List.length_map (f := Subtype.val), hmap]
    have hnodup : ((List.finRange K₁.n).filter (fun w => decide (w ∈ s ∧ w ∉ C_ann))).Nodup :=
      (List.nodup_finRange K₁.n).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext w
    simp [Finset.mem_sdiff]

  have hEmit_c0 : ∀ t₁ ∈ K₁.tets, ∀ (hv_out : ∀ v ∈ zhTetFinset t₁, v ∉ C_ann),
      cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
        [(fc1tpzEmbOut C_ann N₂ ⟨t₁.1, hv_out t₁.1 (hTet_m0 t₁)⟩,
          fc1tpzEmbOut C_ann N₂ ⟨t₁.2.1, hv_out t₁.2.1 (hTet_m1 t₁)⟩,
          fc1tpzEmbOut C_ann N₂ ⟨t₁.2.2.1, hv_out t₁.2.2.1 (hTet_m2 t₁)⟩,
          fc1tpzEmbOut C_ann N₂ ⟨t₁.2.2.2, hv_out t₁.2.2.2 (hTet_m3 t₁)⟩)] := by
    intro t₁ ht₁ hv_out
    have hcard := hCard4_K1 t₁ ht₁
    unfold cut2epzEmitTet
    dsimp only
    generalize hinC_def : List.filter _ (List.finRange C_ann.card) = inC
    generalize houtC_def : List.filterMap _ (List.finRange K₁.n) = outC
    have hinC : inC = [] := by
      rw [← hinC_def, List.eq_nil_iff_forall_not_mem]
      intro i hi
      have hmem : (C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁ :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hi).2
      exact hv_out _ hmem (C_ann.equivFin.symm i).2
    have hout_len : outC.length = 4 := by
      rw [← houtC_def, hOutC_len (zhTetFinset t₁) (fun _ => Classical.propDecidable _)]
      have hsdiff : zhTetFinset t₁ \ C_ann = zhTetFinset t₁ := by
        ext w; simp only [Finset.mem_sdiff]; exact ⟨fun h => h.1, fun h => ⟨h, hv_out w h⟩⟩
      rw [hsdiff, hcard]
    rcases h_o : outC with _ | ⟨o₀, _ | ⟨o₁, _ | ⟨o₂, _ | ⟨o₃, _ | _⟩⟩⟩⟩
    · simp [h_o] at hout_len
    · simp [h_o] at hout_len
    · simp [h_o] at hout_len
    · simp [h_o] at hout_len
    · subst hinC
      have h0 : t₁.1 ∉ C_ann := hv_out t₁.1 (hTet_m0 t₁)
      have h1 : t₁.2.1 ∉ C_ann := hv_out t₁.2.1 (hTet_m1 t₁)
      have h2 : t₁.2.2.1 ∉ C_ann := hv_out t₁.2.2.1 (hTet_m2 t₁)
      have h3 : t₁.2.2.2 ∉ C_ann := hv_out t₁.2.2.2 (hTet_m3 t₁)
      simp only [fc1tpzMapVOpt, h0, h1, h2, h3, ↓reduceDIte]
    · simp [h_o] at hout_len

  
  
  
  have hComp_K' : IsCompact K'.carrier := hComp_carr K'
  have hCl_K' : IsClosed K'.carrier := hComp_K'.isClosed
  have hCont_π : Continuous π := π.continuous_of_finiteDimensional
  have hMaps_π : Set.MapsTo π K'.carrier K₁.carrier := by
    intro w hw; rw [← hImg_π]; exact ⟨w, hw, rfl⟩

  have hPreconn_K' : IsPreconnected K'.carrier := by
    let f_res : ↥K'.carrier → ↥K₁.carrier := fun x => ⟨π x.1, hMaps_π x.2⟩
    have hbij : Function.Bijective f_res := by
      refine ⟨fun x y hxy => Subtype.ext (hInj_π x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
      intro z
      have hz : z.1 ∈ π '' K'.carrier := by rw [hImg_π]; exact z.2
      rcases hz with ⟨w, hw, hfw⟩
      exact ⟨⟨w, hw⟩, Subtype.ext hfw⟩
    let e_π : ↥K'.carrier ≃ ↥K₁.carrier := Equiv.ofBijective f_res hbij
    have hCont_e : Continuous e_π :=
      Continuous.subtype_mk (hCont_π.comp continuous_subtype_val) _
    have _hCS : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp hComp_K'
    have hCont_symm : Continuous e_π.symm :=
      hCont_e.continuous_symm_of_equiv_compact_to_t2
    let σ_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) :=
      fun y => if hy : y ∈ K₁.carrier then (e_π.symm ⟨y, hy⟩).1 else 0
    have hCont_σ : ContinuousOn σ_inv K₁.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : K₁.carrier.domRestrict σ_inv = fun y : ↥K₁.carrier => (e_π.symm y).1 := by
        funext y
        change (if hy : y.1 ∈ K₁.carrier then (e_π.symm ⟨y.1, hy⟩).1 else 0) = (e_π.symm y).1
        simp only [y.2, ↓reduceDIte]
      rw [hEq]
      exact continuous_subtype_val.comp hCont_symm
    have hImg_σ : σ_inv '' K₁.carrier = K'.carrier := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [σ_inv, hy, ↓reduceDIte]
        exact (e_π.symm ⟨y, hy⟩).2
      · intro hw
        have hπw : π w ∈ K₁.carrier := hMaps_π hw
        refine ⟨π w, hπw, ?_⟩
        simp only [σ_inv, hπw, ↓reduceDIte]
        have heq : (⟨π w, hπw⟩ : ↥K₁.carrier) = e_π ⟨w, hw⟩ := rfl
        rw [heq, e_π.symm_apply_apply]
    rw [← hImg_σ]
    exact hPreconn_K1.image σ_inv hCont_σ

  have hCl_Tm : IsClosed T_K'_m := hCl_K'.inter (hCl_TK1m.preimage hCont_π)
  have hCl_Tp : IsClosed T_K'_p := hCl_K'.inter (hCl_TK1p.preimage hCont_π)
  have hCl_Smid : IsClosed S_mid_K' := hCl_K'.inter (hCl_Smid1.preimage hCont_π)

  have hDisj_mp : Disjoint T_K'_m T_K'_p :=
    Set.disjoint_left.mpr fun _ hw1 hw2 => Set.disjoint_left.mp hDisj_K1_mp hw1.2 hw2.2
  have hDisj_mS : Disjoint T_K'_m S_mid_K' :=
    Set.disjoint_left.mpr fun _ hw1 hw2 => Set.disjoint_left.mp hDisj_K1_mS hw1.2 hw2.2
  have hDisj_pS : Disjoint T_K'_p S_mid_K' :=
    Set.disjoint_left.mpr fun _ hw1 hw2 => Set.disjoint_left.mp hDisj_K1_pS hw1.2 hw2.2

  have hBdry_eq : K'.bdryCarrier = T_K'_m ∪ T_K'_p ∪ S_mid_K' := by
    ext w
    constructor
    · intro hw
      have hw_carr : w ∈ K'.carrier := hBdry_sub_carr K' hw
      have hπw_bdry : π w ∈ K₁.bdryCarrier := by
        rw [← hBdry_π]; exact ⟨w, hw, rfl⟩
      rw [hBdry_K1] at hπw_bdry
      rcases hπw_bdry with (hm | hp) | hs
      · left; left; exact ⟨hw_carr, hm⟩
      · left; right; exact ⟨hw_carr, hp⟩
      · right; exact ⟨hw_carr, hs⟩
    · intro hw
      have hw_pair : w ∈ K'.carrier ∧ π w ∈ K₁.bdryCarrier := by
        rw [hBdry_K1]
        rcases hw with (⟨hc, hm⟩ | ⟨hc, hp⟩) | ⟨hc, hs⟩
        · exact ⟨hc, Or.inl (Or.inl hm)⟩
        · exact ⟨hc, Or.inl (Or.inr hp)⟩
        · exact ⟨hc, Or.inr hs⟩
      rw [← hBdry_π] at hw_pair
      rcases hw_pair.2 with ⟨w', hw'_bdry, hEq_π⟩
      have hw_eq : w = w' := hInj_π hw_pair.1 (hBdry_sub_carr K' hw'_bdry) hEq_π.symm
      exact hw_eq ▸ hw'_bdry

  have hBdry_mem3 : ∀ w ∈ K'.bdryCarrier, w ∈ T_K'_m ∨ w ∈ T_K'_p ∨ w ∈ S_mid_K' := by
    intro w hw
    rw [hBdry_eq] at hw
    rcases hw with (hm | hp) | hs
    · exact Or.inl hm
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hs)

  have hBdry_face3 : ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b →
      zhSimplexCarrier K'.n f_b ⊆ T_K'_m ∨
      zhSimplexCarrier K'.n f_b ⊆ T_K'_p ∨
      zhSimplexCarrier K'.n f_b ⊆ S_mid_K' := by
    intro f_b hf_b
    let S_f := zhSimplexCarrier K'.n f_b
    have hConv_Sf : Convex ℝ S_f := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
      · calc ∑ i : Fin K'.n, (a * x i + b * y i)
            = a * (∑ i : Fin K'.n, x i) + b * (∑ i : Fin K'.n, y i) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = a * 1 + b * 1 := by rw [hx.2.1, hy.2.1]
          _ = 1 := by linarith
      · intro i hi
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi]
    have hPre_Sf : IsPreconnected S_f := hConv_Sf.isPreconnected
    have hSub_bdry : S_f ⊆ (T_K'_m ∪ T_K'_p) ∪ S_mid_K' := by
      rw [← hBdry_eq]
      intro w hw
      exact ⟨f_b, hf_b, hw⟩
    have hDisj_mp_S : Disjoint (T_K'_m ∪ T_K'_p) S_mid_K' :=
      Disjoint.union_left hDisj_mS hDisj_pS
    have hSplit1 : S_f ⊆ T_K'_m ∪ T_K'_p ∨ S_f ⊆ S_mid_K' := by
      refine isPreconnected_iff_subset_of_disjoint_closed.mp hPre_Sf
        (T_K'_m ∪ T_K'_p) S_mid_K' (hCl_Tm.union hCl_Tp) hCl_Smid hSub_bdry ?_
      rw [Set.disjoint_iff_inter_eq_empty.mp hDisj_mp_S, Set.inter_empty]
    rcases hSplit1 with hSub_mp | hSub_S
    · have hSplit2 : S_f ⊆ T_K'_m ∨ S_f ⊆ T_K'_p := by
        refine isPreconnected_iff_subset_of_disjoint_closed.mp hPre_Sf
          T_K'_m T_K'_p hCl_Tm hCl_Tp hSub_mp ?_
        rw [Set.disjoint_iff_inter_eq_empty.mp hDisj_mp, Set.inter_empty]
      rcases hSplit2 with hm | hp
      · exact Or.inl hm
      · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hSub_S)

  have hImg_Tm : ι_K' '' T_K'_m = ι₁_ext '' T'_minus := by
    have hπ_Tm : π '' T_K'_m = T_K1_m := by
      ext y
      constructor
      · rintro ⟨w, ⟨_, hπw⟩, rfl⟩; exact hπw
      · intro hy
        have hy_bdry : y ∈ K₁.bdryCarrier := by
          rw [hBdry_K1]; exact Or.inl (Or.inl hy)
        have hy_carr : y ∈ π '' K'.carrier := by
          rw [hImg_π]; exact hBdry_sub_carr K₁ hy_bdry
        rcases hy_carr with ⟨w, hw, rfl⟩
        exact ⟨w, ⟨hw, hy⟩, rfl⟩
    calc ι_K' '' T_K'_m = ι_K₁ '' (π '' T_K'_m) := Set.image_comp ι_K₁ π T_K'_m
      _ = ι_K₁ '' T_K1_m := by rw [hπ_Tm]
      _ = ι₁_ext '' T'_minus := hImg_TK1m

  have hImg_Tp : ι_K' '' T_K'_p = ι₁_ext '' T'_plus := by
    have hπ_Tp : π '' T_K'_p = T_K1_p := by
      ext y
      constructor
      · rintro ⟨w, ⟨_, hπw⟩, rfl⟩; exact hπw
      · intro hy
        have hy_bdry : y ∈ K₁.bdryCarrier := by
          rw [hBdry_K1]; exact Or.inl (Or.inr hy)
        have hy_carr : y ∈ π '' K'.carrier := by
          rw [hImg_π]; exact hBdry_sub_carr K₁ hy_bdry
        rcases hy_carr with ⟨w, hw, rfl⟩
        exact ⟨w, ⟨hw, hy⟩, rfl⟩
    calc ι_K' '' T_K'_p = ι_K₁ '' (π '' T_K'_p) := Set.image_comp ι_K₁ π T_K'_p
      _ = ι_K₁ '' T_K1_p := by rw [hπ_Tp]
      _ = ι₁_ext '' T'_plus := hImg_TK1p

  have hCont_ψ' : ContinuousOn ψ' K'.carrier :=
    hCont_ψ1.comp hCont_π.continuousOn hMaps_π
  have hCont_y2' : ContinuousOn y₂' K'.carrier :=
    hCont_y2_1.comp hCont_π.continuousOn hMaps_π

  have hy2'_compat : ∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier,
      ι_K' w = ι₁_ext w₁ → y₂' w = (φ₁ w₁).2.2 :=
    fun w hw w₁ hw₁ hEq => hy2_1_compat (π w) (hMaps_π hw) w₁ hw₁ hEq

  have hG' : ∃ G' : ℝ × (Fin K'.n → ℝ) → AddCircle (1 : ℝ),
      ContinuousOn G' (Set.Icc (0 : ℝ) 1 ×ˢ K'.carrier) ∧
      (∀ w ∈ K'.carrier, ∀ w₁ ∈ M₁_ext.carrier, ι_K' w = ι₁_ext w₁ → G' (0, w) = (φ₁ w₁).2.1) ∧
      (∀ w ∈ K'.carrier, G' (1, w) = ψ' w) := by
    refine ⟨fun p => G_K1 (p.1, π p.2), ?_, ?_, ?_⟩
    · refine hCont_GK1.comp
        (continuous_fst.prodMk (hCont_π.comp continuous_snd)).continuousOn ?_
      rintro ⟨s, w⟩ ⟨hs, hw⟩
      exact ⟨hs, hMaps_π hw⟩
    · exact fun w hw w₁ hw₁ hEq => hGK1_0 (π w) (hMaps_π hw) w₁ hw₁ hEq
    · exact fun w hw => hGK1_1 (π w) (hMaps_π hw)

  have hslab_m : ∀ w ∈ T_K'_m,
      (QuotientAddGroup.mk (-(1 / 8 : ℝ)), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w) :=
    fun w hw => hslab_K1_m (π w) hw.2

  have hslab_p : ∀ w ∈ T_K'_p,
      (QuotientAddGroup.mk (1 / 8 : ℝ), (ψ' w, y₂' w)) = g'₁_slab (ι_K' w) :=
    fun w hw => hslab_K1_p (π w) hw.2

  have hCoordProj : ∀ t₁ ∈ K₁.tets, ∀ y ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁),
      c2aTetCoordProj t₁ y ∈ stdTetSet3 ∧ zhStdTetEmbed K₁.n t₁ (c2aTetCoordProj t₁ y) = y := by
    intro t₁ ht₁ y hy
    have hcard := hCard4_K1 t₁ ht₁
    have hdist : t₁.1 ≠ t₁.2.1 ∧ t₁.1 ≠ t₁.2.2.1 ∧ t₁.1 ≠ t₁.2.2.2 ∧
        t₁.2.1 ≠ t₁.2.2.1 ∧ t₁.2.1 ≠ t₁.2.2.2 ∧ t₁.2.2.1 ≠ t₁.2.2.2 := by
      have hc : ∀ {a b c : Fin K₁.n}, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
        intro a b c
        calc ({a, b, c} : Finset (Fin K₁.n)).card
            ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
          _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
          _ = 3 := by simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
      · have hsub : zhTetFinset t₁ = {t₁.2.1, t₁.2.2.1, t₁.2.2.2} := by
          ext x; simp [zhTetFinset, heq]
        have hc3 := hc (a := t₁.2.1) (b := t₁.2.2.1) (c := t₁.2.2.2)
        rw [hsub] at hcard; omega
      · have hsub : zhTetFinset t₁ = {t₁.2.1, t₁.2.2.1, t₁.2.2.2} := by
          ext x; simp [zhTetFinset, heq]
        have hc3 := hc (a := t₁.2.1) (b := t₁.2.2.1) (c := t₁.2.2.2)
        rw [hsub] at hcard; omega
      · have hsub : zhTetFinset t₁ = {t₁.2.1, t₁.2.2.1, t₁.2.2.2} := by
          ext x; simp [zhTetFinset, heq]
        have hc3 := hc (a := t₁.2.1) (b := t₁.2.2.1) (c := t₁.2.2.2)
        rw [hsub] at hcard; omega
      · have hsub : zhTetFinset t₁ = {t₁.1, t₁.2.2.1, t₁.2.2.2} := by
          ext x; simp [zhTetFinset, heq]
        have hc3 := hc (a := t₁.1) (b := t₁.2.2.1) (c := t₁.2.2.2)
        rw [hsub] at hcard; omega
      · have hsub : zhTetFinset t₁ = {t₁.1, t₁.2.2.1, t₁.2.2.2} := by
          ext x; simp [zhTetFinset, heq]
        have hc3 := hc (a := t₁.1) (b := t₁.2.2.1) (c := t₁.2.2.2)
        rw [hsub] at hcard; omega
      · have hsub : zhTetFinset t₁ = {t₁.1, t₁.2.1, t₁.2.2.2} := by
          ext x; simp [zhTetFinset, heq]
        have hc3 := hc (a := t₁.1) (b := t₁.2.1) (c := t₁.2.2.2)
        rw [hsub] at hcard; omega
    rcases hdist with ⟨h01, h02, h03, h12, h13, h23⟩
    have hsum4 : y t₁.1 + y t₁.2.1 + y t₁.2.2.1 + y t₁.2.2.2 = 1 := by
      have hsub : ∑ i ∈ zhTetFinset t₁, y i = ∑ i : Fin K₁.n, y i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hy.2.2 i hi)
      rw [hy.2.1] at hsub
      dsimp only [zhTetFinset] at hsub
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at hsub
      linarith
    have hc0 : (c2aTetCoordProj t₁ y) 0 = y t₁.2.1 := by
      simp [c2aTetCoordProj, BraidClosure.mkR3]
    have hc1 : (c2aTetCoordProj t₁ y) 1 = y t₁.2.2.1 := by
      simp [c2aTetCoordProj, BraidClosure.mkR3]
    have hc2 : (c2aTetCoordProj t₁ y) 2 = y t₁.2.2.2 := by
      simp [c2aTetCoordProj, BraidClosure.mkR3]
    refine ⟨⟨hc0 ▸ hy.1 t₁.2.1, hc1 ▸ hy.1 t₁.2.2.1, hc2 ▸ hy.1 t₁.2.2.2, ?_⟩, ?_⟩
    · rw [hc0, hc1, hc2]; linarith [hy.1 t₁.1]
    · ext k
      simp only [zhStdTetEmbed, zhTetBaryComb, hc0, hc1, hc2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1y : 1 - y t₁.2.1 - y t₁.2.2.1 - y t₁.2.2.2 = y t₁.1 := by linarith
      rw [h1y]
      by_cases hk0 : k = t₁.1
      · subst hk0; simp [h01, h02, h03]
      · by_cases hk1 : k = t₁.2.1
        · subst hk1; simp [Ne.symm h01, h12, h13]
        · by_cases hk2 : k = t₁.2.2.1
          · subst hk2; simp [Ne.symm h02, Ne.symm h12, h23]
          · by_cases hk3 : k = t₁.2.2.2
            · subst hk3; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
            · have hknot : k ∉ zhTetFinset t₁ := by simp [zhTetFinset, hk0, hk1, hk2, hk3]
              simp [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1,
                Pi.single_eq_of_ne hk2, Pi.single_eq_of_ne hk3, hy.2.2 k hknot]

  have hAff_lifts : ∀ t ∈ K'.tets,
      ∃ (ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |ℓ_t u - ℓ_t v| < 1 / 8 ∧ |m_t u - m_t v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3,
          ψ' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (ℓ_t u) ∧
          y₂' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (m_t u)) := by
    intro t ht
    obtain ⟨t₁, ht₁, _, _, _, hSub_t⟩ := hTet_π t ht
    obtain ⟨ℓ₁, m₁, hVar₁, hLift₁⟩ := hAff_K1 t₁ ht₁
    let d₁ : Fin K'.n → ℝ := Pi.single t.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)
    let d₂ : Fin K'.n → ℝ := Pi.single t.2.2.1 (1 : ℝ) - Pi.single t.1 (1 : ℝ)
    let d₃ : Fin K'.n → ℝ := Pi.single t.2.2.2 (1 : ℝ) - Pi.single t.1 (1 : ℝ)
    let L_t : R3 →ₗ[ℝ] (Fin K'.n → ℝ) := {
      toFun := fun u => u 0 • d₁ + u 1 • d₂ + u 2 • d₃
      map_add' := fun x y => by
        ext k; simp only [Pi.add_apply, PiLp.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c x => by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    }
    let p₀ : Fin K'.n → ℝ := Pi.single t.1 (1 : ℝ)
    let E_t : R3 →ᵃ[ℝ] (Fin K'.n → ℝ) :=
      L_t.toAffineMap + AffineMap.const ℝ R3 p₀
    have hEt_eq : ∀ u : R3, E_t u = zhStdTetEmbed K'.n t u := by
      intro u
      ext k
      simp [E_t, p₀, L_t, d₁, d₂, d₃, zhStdTetEmbed, zhTetBaryComb]
      ring
    have hEmb_mem : ∀ u ∈ stdTetSet3,
        zhStdTetEmbed K'.n t u ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
      rintro u ⟨hu0, hu1, hu2, hus⟩
      have h1u : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
        · exact mul_nonneg h1u (by by_cases h : i = t.1 <;> simp [h])
        · exact mul_nonneg hu0 (by by_cases h : i = t.2.1 <;> simp [h])
        · exact mul_nonneg hu1 (by by_cases h : i = t.2.2.1 <;> simp [h])
        · exact mul_nonneg hu2 (by by_cases h : i = t.2.2.2 <;> simp [h])
      · have hps : ∀ v : Fin K'.n, ∑ i : Fin K'.n, (Pi.single v (1 : ℝ) : Fin K'.n → ℝ) i = 1 :=
          fun v => (hSingle_mem_simp (Finset.mem_univ v)).2.1
        simp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hps, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      · intro i hi
        have h0 : i ≠ t.1 := fun h => hi (by simp [zhTetFinset, h])
        have h1 : i ≠ t.2.1 := fun h => hi (by simp [zhTetFinset, h])
        have h2 : i ≠ t.2.2.1 := fun h => hi (by simp [zhTetFinset, h])
        have h3 : i ≠ t.2.2.2 := fun h => hi (by simp [zhTetFinset, h])
        simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
    let A_t : R3 →ᵃ[ℝ] R3 := (c2aTetCoordProj t₁).toAffineMap.comp (π.toAffineMap.comp E_t)
    have hAt_prop : ∀ u ∈ stdTetSet3,
        A_t u ∈ stdTetSet3 ∧ zhStdTetEmbed K₁.n t₁ (A_t u) = π (zhStdTetEmbed K'.n t u) := by
      intro u hu
      have hπu : π (zhStdTetEmbed K'.n t u) ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
        hSub_t ⟨zhStdTetEmbed K'.n t u, hEmb_mem u hu, rfl⟩
      have hAt_eval : A_t u = c2aTetCoordProj t₁ (π (zhStdTetEmbed K'.n t u)) := by
        simp [A_t, hEt_eq u]
      rw [hAt_eval]
      exact hCoordProj t₁ ht₁ _ hπu
    refine ⟨ℓ₁.comp A_t, m₁.comp A_t, ?_, ?_⟩
    · intro u hu v hv
      exact hVar₁ (A_t u) (hAt_prop u hu).1 (A_t v) (hAt_prop v hv).1
    · intro u hu
      obtain ⟨hu_std, hEmb_eq⟩ := hAt_prop u hu
      obtain ⟨hψ_eq, hy_eq⟩ := hLift₁ (A_t u) hu_std
      exact ⟨by change ψ_1 (π (zhStdTetEmbed K'.n t u)) = _; rw [← hEmb_eq, hψ_eq]; rfl,
             by change y₂_1 (π (zhStdTetEmbed K'.n t u)) = _; rw [← hEmb_eq, hy_eq]; rfl⟩

  
  
  
  have hHomMono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → 0 < b →
      wtClosedHomTet a ⊆ wtClosedHomTet b := by
    rintro a b ha0 hab hb_pos u ⟨v, hv, rfl⟩
    let θ : ℝ := a / b
    have hθ0 : 0 ≤ θ := div_nonneg ha0 (le_of_lt hb_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hb_pos).mpr hab
    let v' : R3 := (1 - θ) • wtBary3 + θ • v
    have hv' : v' ∈ stdTetSet3 := by
      rcases hv with ⟨hv0, hv1, hv2, hvs⟩
      have hb0 : wtBary3 0 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      have hb1 : wtBary3 1 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      have hb2 : wtBary3 2 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
      have hc0 : v' 0 = (1 - θ) * (1 / 4) + θ * v 0 := by simp [v', hb0]
      have hc1 : v' 1 = (1 - θ) * (1 / 4) + θ * v 1 := by simp [v', hb1]
      have hc2 : v' 2 = (1 - θ) * (1 / 4) + θ * v 2 := by simp [v', hb2]
      refine ⟨by rw [hc0]; nlinarith, by rw [hc1]; nlinarith, by rw [hc2]; nlinarith, ?_⟩
      rw [hc0, hc1, hc2]
      calc (1 - θ) * (1 / 4) + θ * v 0 + ((1 - θ) * (1 / 4) + θ * v 1) +
            ((1 - θ) * (1 / 4) + θ * v 2)
          = (1 - θ) * (3 / 4) + θ * (v 0 + v 1 + v 2) := by ring
        _ ≤ (1 - θ) * 1 + θ * 1 :=
            add_le_add (by linarith) (mul_le_mul_of_nonneg_left hvs hθ0)
        _ = 1 := by ring
    refine ⟨v', hv', ?_⟩
    ext i
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    simp only [v', θ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring

  have hSub_r2_r3 : wtClosedHomTet r₂ ⊆ wtClosedHomTet r₃ :=
    hHomMono (by linarith) (le_of_lt hr2_r3) (by linarith)
  have hSub_r3_α : wtClosedHomTet r₃ ⊆ wtClosedHomTet α_safe :=
    hHomMono (by linarith) (le_of_lt hr3_α) (by linarith)

  have hDisj_X1_r3 : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) :=
    hDisj_X1_α.mono_right (Set.image_mono hSub_r3_α)

  have hHomVert_mem : ∀ (r : ℝ) (j : Fin 4), wtHomTetVert r j ∈ wtClosedHomTet r := by
    intro r j
    refine ⟨![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
              BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j, ?_, rfl⟩
    fin_cases j <;> simp [stdTetSet3, BraidClosure.mkR3]

  have hShellTet_disj_Cann : ∀ t₁ ∈ K₁.tets,
      ((∃ j : Fin 4, v_r2_1 j ∈ zhTetFinset t₁) ∨ (∃ j : Fin 4, v_r3_1 j ∈ zhTetFinset t₁)) →
      ∀ v ∈ zhTetFinset t₁, v ∉ C_ann := by
    intro t₁ ht₁ hEx v hv hvc
    have hne_X0 : (zhTetFinset t₁ ∩ X₀_1).Nonempty :=
      ⟨v, Finset.mem_inter.mpr ⟨hv, hCann_sub hvc⟩⟩
    have hDisj_t1 := hDisj_X0_α t₁ ht₁ hne_X0
    rcases hEx with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h1 : ι_K₁ (Pi.single (v_r2_1 j) 1) ∈
          ι_K₁ '' zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
        ⟨Pi.single (v_r2_1 j) 1, hSingle_mem_simp hj, rfl⟩
      have h2 : ι_K₁ (Pi.single (v_r2_1 j) 1) ∈
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe := by
        rw [hImg_vr2_1 j]
        exact ⟨wtHomTetVert r₂ j, hSub_r3_α (hSub_r2_r3 (hHomVert_mem r₂ j)), rfl⟩
      exact Set.disjoint_left.mp hDisj_t1 h1 h2
    · have h1 : ι_K₁ (Pi.single (v_r3_1 j) 1) ∈
          ι_K₁ '' zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
        ⟨Pi.single (v_r3_1 j) 1, hSingle_mem_simp hj, rfl⟩
      have h2 : ι_K₁ (Pi.single (v_r3_1 j) 1) ∈
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_safe := by
        rw [hImg_vr3_1 j]
        exact ⟨wtHomTetVert r₃ j, hSub_r3_α (hHomVert_mem r₃ j), rfl⟩
      exact Set.disjoint_left.mp hDisj_t1 h1 h2

  have hv2_out : ∀ j : Fin 4, v_r2_1 j ∉ C_ann := by
    intro j
    obtain ⟨t₁, ht₁, hj_mem⟩ := hVertTet_K1 (v_r2_1 j)
    exact hShellTet_disj_Cann t₁ ht₁ (Or.inl ⟨j, hj_mem⟩) (v_r2_1 j) hj_mem
  have hv3_out : ∀ j : Fin 4, v_r3_1 j ∉ C_ann := by
    intro j
    obtain ⟨t₁, ht₁, hj_mem⟩ := hVertTet_K1 (v_r3_1 j)
    exact hShellTet_disj_Cann t₁ ht₁ (Or.inr ⟨j, hj_mem⟩) (v_r3_1 j) hj_mem

  let v_r2' : Fin 4 → Fin K'.n := fun j => emb_out ⟨v_r2_1 j, hv2_out j⟩
  let v_r3' : Fin 4 → Fin K'.n := fun j => emb_out ⟨v_r3_1 j, hv3_out j⟩

  have hInj_vr2' : Function.Injective v_r2' :=
    fun _ _ h => hInj_vr2_1 (congrArg Subtype.val (hInj_emb h))
  have hInj_vr3' : Function.Injective v_r3' :=
    fun _ _ h => hInj_vr3_1 (congrArg Subtype.val (hInj_emb h))
  have hNe_vr23' : ∀ i j : Fin 4, v_r2' i ≠ v_r3' j :=
    fun i j h => hNe_vr23_1 i j (congrArg Subtype.val (hInj_emb h))
  have hImg_vr2' : ∀ j : Fin 4,
      ι_K' (Pi.single (v_r2' j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) := by
    intro j
    change ι_K₁ (π (Pi.single (emb_out ⟨v_r2_1 j, hv2_out j⟩) 1)) = _
    rw [hPi_single, hImg_vr2_1 j]
  have hImg_vr3' : ∀ j : Fin 4,
      ι_K' (Pi.single (v_r3' j) 1) = zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₃ j) := by
    intro j
    change ι_K₁ (π (Pi.single (emb_out ⟨v_r3_1 j, hv3_out j⟩) 1)) = _
    rw [hPi_single, hImg_vr3_1 j]

  have hPat_fwd' : ∀ pat ∈ wtShell12Pattern,
      let u0 := if pat.2.2.2.2.1 then v_r2' pat.1 else v_r3' pat.1
      let u1 := if pat.2.2.2.2.2.1 then v_r2' pat.2.1 else v_r3' pat.2.1
      let u2 := if pat.2.2.2.2.2.2.1 then v_r2' pat.2.2.1 else v_r3' pat.2.2.1
      let u3 := if pat.2.2.2.2.2.2.2 then v_r2' pat.2.2.2.1 else v_r3' pat.2.2.2.1
      (u0, u1, u2, u3) ∈ K'.tets := by
    intro pat hpat
    let u0_1 := if pat.2.2.2.2.1 then v_r2_1 pat.1 else v_r3_1 pat.1
    let u1_1 := if pat.2.2.2.2.2.1 then v_r2_1 pat.2.1 else v_r3_1 pat.2.1
    let u2_1 := if pat.2.2.2.2.2.2.1 then v_r2_1 pat.2.2.1 else v_r3_1 pat.2.2.1
    let u3_1 := if pat.2.2.2.2.2.2.2 then v_r2_1 pat.2.2.2.1 else v_r3_1 pat.2.2.2.1
    have ht1 : (u0_1, u1_1, u2_1, u3_1) ∈ K₁.tets := hPat_fwd_1 pat hpat
    have hEx_shell : (∃ j : Fin 4, v_r2_1 j ∈ zhTetFinset (u0_1, u1_1, u2_1, u3_1)) ∨
        (∃ j : Fin 4, v_r3_1 j ∈ zhTetFinset (u0_1, u1_1, u2_1, u3_1)) := by
      cases hb : pat.2.2.2.2.1
      · right; exact ⟨pat.1, by simp [zhTetFinset, u0_1, hb]⟩
      · left; exact ⟨pat.1, by simp [zhTetFinset, u0_1, hb]⟩
    have hv_out_pat := hShellTet_disj_Cann _ ht1 hEx_shell
    have hEmit := hEmit_c0 (u0_1, u1_1, u2_1, u3_1) ht1 hv_out_pat
    have hSlot : ∀ (b : Bool) (i : Fin 4) (h : (if b then v_r2_1 i else v_r3_1 i) ∉ C_ann),
        fc1tpzEmbOut C_ann N₂ ⟨if b then v_r2_1 i else v_r3_1 i, h⟩ =
          if b then v_r2' i else v_r3' i := by
      intro b i h; cases b <;> rfl
    change _ ∈ K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf)
    refine List.mem_flatMap.mpr ⟨(u0_1, u1_1, u2_1, u3_1), ht1, ?_⟩
    refine Eq.mpr (congrArg (fun L =>
      (_ : Fin (fc1tpzNOut C_ann + N₂) × _ × _ × _) ∈ L) hEmit)
      (List.mem_singleton.mpr ?_)
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only [u0_1]; exact (hSlot _ _ _).symm
    · dsimp only [u1_1]; exact (hSlot _ _ _).symm
    · dsimp only [u2_1]; exact (hSlot _ _ _).symm
    · dsimp only [u3_1]; exact (hSlot _ _ _).symm

  have hPat_rev' : ∀ t ∈ K'.tets, (∃ j : Fin 4, v_r2' j ∈ zhTetFinset t) →
      ∃ pat ∈ wtShell12Pattern,
        let u0 := if pat.2.2.2.2.1 then v_r2' pat.1 else v_r3' pat.1
        let u1 := if pat.2.2.2.2.2.1 then v_r2' pat.2.1 else v_r3' pat.2.1
        let u2 := if pat.2.2.2.2.2.2.1 then v_r2' pat.2.2.1 else v_r3' pat.2.2.1
        let u3 := if pat.2.2.2.2.2.2.2 then v_r2' pat.2.2.2.1 else v_r3' pat.2.2.2.1
        t = (u0, u1, u2, u3) := by
    rintro t ht ⟨j, hj⟩
    obtain ⟨t₁, ht₁, ht_emit, _, hsdiff_eq, _⟩ := hTet_π t ht
    have hj_sdiff : v_r2' j ∈ zhTetFinset t \ C'₂ :=
      Finset.mem_sdiff.mpr ⟨hj, hEmb_not_C'2 ⟨v_r2_1 j, hv2_out j⟩⟩
    rw [hsdiff_eq] at hj_sdiff
    rcases Finset.mem_image.mp hj_sdiff with ⟨⟨w, hw⟩, _, hw_eq⟩
    have hw_vr2 : w = v_r2_1 j := congrArg Subtype.val (hInj_emb hw_eq)
    have hj_t1 : v_r2_1 j ∈ zhTetFinset t₁ := hw_vr2 ▸ (Finset.mem_sdiff.mp hw).1
    obtain ⟨pat, hpat, rfl⟩ := hPat_rev_1 t₁ ht₁ ⟨j, hj_t1⟩
    have hv_out_pat := hShellTet_disj_Cann _ ht₁ (Or.inl ⟨j, hj_t1⟩)
    have hEmit_pat := hEmit_c0 _ ht₁ hv_out_pat
    have hSlot : ∀ (b : Bool) (i : Fin 4) (h : (if b then v_r2_1 i else v_r3_1 i) ∉ C_ann),
        fc1tpzEmbOut C_ann N₂ ⟨if b then v_r2_1 i else v_r3_1 i, h⟩ =
          if b then v_r2' i else v_r3' i := by
      intro b i h; cases b <;> rfl
    have ht_eq : (t : Fin (fc1tpzNOut C_ann + N₂) × _ × _ × _) =
        (fc1tpzEmbOut C_ann N₂ ⟨_, hv_out_pat _ (hTet_m0 _)⟩,
         fc1tpzEmbOut C_ann N₂ ⟨_, hv_out_pat _ (hTet_m1 _)⟩,
         fc1tpzEmbOut C_ann N₂ ⟨_, hv_out_pat _ (hTet_m2 _)⟩,
         fc1tpzEmbOut C_ann N₂ ⟨_, hv_out_pat _ (hTet_m3 _)⟩) :=
      List.mem_singleton.mp (Eq.mp (congrArg (fun L =>
        (t : Fin (fc1tpzNOut C_ann + N₂) × _ × _ × _) ∈ L) hEmit_pat) ht_emit)
    refine ⟨pat, hpat, ht_eq.trans ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only; exact hSlot _ _ _
    · dsimp only; exact hSlot _ _ _
    · dsimp only; exact hSlot _ _ _
    · dsimp only; exact hSlot _ _ _

  have hSmid_face_sub_carr : ∀ i : Fin 4,
      zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2') ⊆ K'.carrier := by
    intro i w hw
    have hex_pat : ∃ pat ∈ wtShell12Pattern,
        let u0 := if pat.2.2.2.2.1 then v_r2' pat.1 else v_r3' pat.1
        let u1 := if pat.2.2.2.2.2.1 then v_r2' pat.2.1 else v_r3' pat.2.1
        let u2 := if pat.2.2.2.2.2.2.1 then v_r2' pat.2.2.1 else v_r3' pat.2.2.1
        let u3 := if pat.2.2.2.2.2.2.2 then v_r2' pat.2.2.2.1 else v_r3' pat.2.2.2.1
        (Finset.univ.erase i).image v_r2' ⊆ zhTetFinset (u0, u1, u2, u3) := by
      fin_cases i
      · refine ⟨(1, 1, 3, 2, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
        dsimp only; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        fin_cases j <;> simp at hj <;> simp [zhTetFinset]
      · refine ⟨(0, 0, 2, 3, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
        dsimp only; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        fin_cases j <;> simp at hj <;> simp [zhTetFinset]
      · refine ⟨(0, 0, 3, 1, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
        dsimp only; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        fin_cases j <;> simp at hj <;> simp [zhTetFinset]
      · refine ⟨(0, 0, 1, 2, false, true, true, true), by simp [wtShell12Pattern], ?_⟩
        dsimp only; intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        fin_cases j <;> simp at hj <;> simp [zhTetFinset]
    obtain ⟨pat, hpat, hsub⟩ := hex_pat
    exact ⟨_, hPat_fwd' pat hpat, hw.1, hw.2.1, fun q hq => hw.2.2 q (fun h => hq (hsub h))⟩

  have hSmid_K'_eq : S_mid_K' =
      ⋃ i : Fin 4, zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2') := by
    have hPi_comb : ∀ (i : Fin 4) (c : Fin 4 → ℝ),
        (∀ j ∈ Finset.univ.erase i, 0 ≤ c j) →
        (∑ j ∈ Finset.univ.erase i, c j) = 1 →
        (∑ j ∈ Finset.univ.erase i, c j • Pi.single (v_r2' j) (1 : ℝ)) ∈
          zhSimplexCarrier K'.n ((Finset.univ.erase i).image v_r2') ∧
        (∑ j ∈ Finset.univ.erase i, c j • Pi.single (v_r2_1 j) (1 : ℝ)) ∈
          zhSimplexCarrier K₁.n ((Finset.univ.erase i).image v_r2_1) ∧
        π (∑ j ∈ Finset.univ.erase i, c j • Pi.single (v_r2' j) (1 : ℝ)) =
          ∑ j ∈ Finset.univ.erase i, c j • Pi.single (v_r2_1 j) (1 : ℝ) := by
      intro i c hc0 hcsum
      have hSimp_gen : ∀ {m : ℕ} (v_fn : Fin 4 → Fin m), Function.Injective v_fn →
          (∑ j ∈ Finset.univ.erase i, c j • Pi.single (v_fn j) (1 : ℝ)) ∈
            zhSimplexCarrier m ((Finset.univ.erase i).image v_fn) := by
        intro m v_fn _
        refine ⟨?_, ?_, ?_⟩
        · intro q
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg fun j hj =>
            mul_nonneg (hc0 j hj) (by by_cases h : q = v_fn j <;> simp [h])
        · have hps : ∀ j : Fin 4,
              ∑ q : Fin m, (Pi.single (v_fn j) (1 : ℝ) : Fin m → ℝ) q = 1 :=
            fun j => (hSingle_mem_simp (Finset.mem_univ (v_fn j))).2.1
          calc ∑ q : Fin m, (∑ j ∈ Finset.univ.erase i, c j • Pi.single (v_fn j) (1 : ℝ)) q
              = ∑ q : Fin m, ∑ j ∈ Finset.univ.erase i,
                  c j * (Pi.single (v_fn j) (1 : ℝ) : Fin m → ℝ) q := by
                refine Finset.sum_congr rfl fun q _ => ?_
                simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            _ = ∑ j ∈ Finset.univ.erase i, c j *
                  (∑ q : Fin m, (Pi.single (v_fn j) (1 : ℝ) : Fin m → ℝ) q) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ j ∈ Finset.univ.erase i, c j := by simp [hps]
            _ = 1 := hcsum
        · intro q hq
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : q ≠ v_fn j := fun heq =>
            hq (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
          rw [Pi.single_eq_of_ne hne, mul_zero]
      refine ⟨hSimp_gen v_r2' hInj_vr2', hSimp_gen v_r2_1 hInj_vr2_1, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hPi_single ⟨v_r2_1 j, hv2_out j⟩]
    have hExpand_simp : ∀ {m : ℕ} (v_fn : Fin 4 → Fin m) (i : Fin 4)
        (z : Fin m → ℝ), Function.Injective v_fn →
        z ∈ zhSimplexCarrier m ((Finset.univ.erase i).image v_fn) →
        (∑ j ∈ Finset.univ.erase i, z (v_fn j)) = 1 ∧
        z = ∑ j ∈ Finset.univ.erase i, z (v_fn j) • Pi.single (v_fn j) (1 : ℝ) := by
      intro m v_fn i z hInj hz
      have hsum_eq : (∑ j ∈ Finset.univ.erase i, z (v_fn j)) = 1 := by
        rw [← Finset.sum_image (fun a _ b _ h => hInj h),
            Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz.2.2 q hq), hz.2.1]
      refine ⟨hsum_eq, ?_⟩
      ext q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hq : q ∈ (Finset.univ.erase i).image v_fn
      · rcases Finset.mem_image.mp hq with ⟨j₀, hj₀, rfl⟩
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj
          rw [Pi.single_eq_of_ne (fun h => hj (hInj h).symm), mul_zero]
        · intro h_abs; exact absurd hj₀ h_abs
      · symm
        rw [hz.2.2 q hq]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : v_fn j ≠ q := fun h => hq (Finset.mem_image.mpr ⟨j, hj, h⟩)
        rw [Pi.single_eq_of_ne hne.symm, mul_zero]
    ext w
    constructor
    · intro ⟨hw_carr, hπw⟩
      change π w ∈ S_mid_1 at hπw
      rw [hSmid1_eq, Set.mem_iUnion] at hπw
      rcases hπw with ⟨i, hy_i⟩
      obtain ⟨hysum, hy_exp⟩ := hExpand_simp v_r2_1 i (π w) hInj_vr2_1 hy_i
      obtain ⟨hw'_mem, _, hπw'_eq⟩ :=
        hPi_comb i (fun j => (π w) (v_r2_1 j)) (fun j _ => hy_i.1 (v_r2_1 j)) hysum
      let w' := ∑ j ∈ Finset.univ.erase i, (π w) (v_r2_1 j) • Pi.single (v_r2' j) (1 : ℝ)
      have hw'_carr : w' ∈ K'.carrier := hSmid_face_sub_carr i hw'_mem
      have hπ_eq : π w' = π w := hπw'_eq.trans hy_exp.symm
      have hw_eq : w = w' := hInj_π hw_carr hw'_carr hπ_eq.symm
      exact Set.mem_iUnion.mpr ⟨i, hw_eq ▸ hw'_mem⟩
    · intro hw_un
      rw [Set.mem_iUnion] at hw_un
      rcases hw_un with ⟨i, hw_i⟩
      obtain ⟨hwsum, hw_exp⟩ := hExpand_simp v_r2' i w hInj_vr2' hw_i
      obtain ⟨_, hy_mem, hπ_eq⟩ :=
        hPi_comb i (fun j => w (v_r2' j)) (fun j _ => hw_i.1 (v_r2' j)) hwsum
      refine ⟨hSmid_face_sub_carr i hw_i, ?_⟩
      change π w ∈ S_mid_1
      rw [hw_exp, hπ_eq, hSmid1_eq]
      exact Set.mem_iUnion.mpr ⟨i, hy_mem⟩

  have hShell' : wtHasOuterShell12 W₁₁ K' t₀ ι_K' S_mid_K' r₂ r₃ v_r2' v_r3' :=
    ⟨hInj_vr2', hInj_vr3', hNe_vr23', hImg_vr2', hImg_vr3', hSmid_K'_eq, hPat_fwd', hPat_rev'⟩

  have hC2_Smid_vr : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      Disjoint (zhSimplexCarrier K'.n (zhTetFinset t)) S_mid_K' ∧
      (∀ i : Fin 4, v_r2' i ∉ zhTetFinset t ∧ v_r3' i ∉ zhTetFinset t) := by
    intro t ht hne_C2
    obtain ⟨t₁, ht₁, _, hne_iff, hsdiff_eq, _⟩ := hTet_π t ht
    obtain ⟨v_c, hv_c⟩ := hne_iff.mp hne_C2
    have hvr_not : ∀ i : Fin 4, v_r2' i ∉ zhTetFinset t ∧ v_r3' i ∉ zhTetFinset t := by
      intro i
      constructor
      · intro hmem
        have hsdiff : v_r2' i ∈ zhTetFinset t \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨hmem, hEmb_not_C'2 ⟨v_r2_1 i, hv2_out i⟩⟩
        rw [hsdiff_eq] at hsdiff
        rcases Finset.mem_image.mp hsdiff with ⟨⟨w, hw⟩, _, hw_eq⟩
        have hw_eq' : w = v_r2_1 i := congrArg Subtype.val (hInj_emb hw_eq)
        have hi_t1 : v_r2_1 i ∈ zhTetFinset t₁ := hw_eq' ▸ (Finset.mem_sdiff.mp hw).1
        exact hShellTet_disj_Cann t₁ ht₁ (Or.inl ⟨i, hi_t1⟩)
          v_c (Finset.mem_inter.mp hv_c).1 (Finset.mem_inter.mp hv_c).2
      · intro hmem
        have hsdiff : v_r3' i ∈ zhTetFinset t \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨hmem, hEmb_not_C'2 ⟨v_r3_1 i, hv3_out i⟩⟩
        rw [hsdiff_eq] at hsdiff
        rcases Finset.mem_image.mp hsdiff with ⟨⟨w, hw⟩, _, hw_eq⟩
        have hw_eq' : w = v_r3_1 i := congrArg Subtype.val (hInj_emb hw_eq)
        have hi_t1 : v_r3_1 i ∈ zhTetFinset t₁ := hw_eq' ▸ (Finset.mem_sdiff.mp hw).1
        exact hShellTet_disj_Cann t₁ ht₁ (Or.inr ⟨i, hi_t1⟩)
          v_c (Finset.mem_inter.mp hv_c).1 (Finset.mem_inter.mp hv_c).2
    refine ⟨Set.disjoint_left.mpr ?_, hvr_not⟩
    intro w hw_t hw_S
    rw [hSmid_K'_eq, Set.mem_iUnion] at hw_S
    rcases hw_S with ⟨i, hw_i⟩
    have hzero : ∀ q : Fin K'.n, w q = 0 := by
      intro q
      by_cases hq : q ∈ (Finset.univ.erase i).image v_r2'
      · rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
        exact hw_t.2.2 (v_r2' j) (hvr_not j).1
      · exact hw_i.2.2 q hq
    have hsum := hw_t.2.1
    simp [hzero] at hsum

  have hψ'_Smid : ∀ w ∈ S_mid_K', ψ' w = 0 := by
    intro w ⟨hw_carr, hπw_S⟩
    have hy_carr : π w ∈ K₁.carrier := hMaps_π hw_carr
    change π w ∈ S_mid_1 at hπw_S
    rw [hSmid1_eq, Set.mem_iUnion] at hπw_S
    rcases hπw_S with ⟨i, hy_i⟩
    let lam : Fin 4 → ℝ := fun j => if j = i then 0 else (π w) (v_r2_1 j)
    have hlam0 : ∀ j : Fin 4, 0 ≤ lam j := by
      intro j; dsimp only [lam]; split_ifs with hj
      · exact le_refl 0
      · exact hy_i.1 (v_r2_1 j)
    have hlam_sum : ∑ j : Fin 4, lam j = 1 := by
      have h1 : ∑ j : Fin 4, lam j = ∑ j ∈ Finset.univ.erase i, (π w) (v_r2_1 j) := by
        rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i)]
        simp only [lam, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [h1, ← Finset.sum_image (fun a _ b _ h => hInj_vr2_1 h),
          Finset.sum_subset (Finset.subset_univ _) (fun m _ hm => hy_i.2.2 m hm), hy_i.2.1]
    have hy_comb : π w = ∑ j : Fin 4, lam j • Pi.single (v_r2_1 j) (1 : ℝ) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hm : m ∈ (Finset.univ.erase i).image v_r2_1
      · rcases Finset.mem_image.mp hm with ⟨j₀, hj₀, rfl⟩
        rw [Finset.sum_eq_single j₀]
        · simp [lam, (Finset.mem_erase.mp hj₀).1]
        · intro j _ hj
          rw [Pi.single_eq_of_ne (fun h => hj (hInj_vr2_1 h).symm), mul_zero]
        · intro h_abs; exact absurd (Finset.mem_univ j₀) h_abs
      · rw [hy_i.2.2 m hm]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = i
        · simp [lam, hj]
        · have hne : m ≠ v_r2_1 j := fun heq =>
            hm (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, heq.symm⟩)
          rw [Pi.single_eq_of_ne hne, mul_zero]
    have hι_eq : ι_K₁ (π w) = ∑ j : Fin 4, lam j • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) := by
      calc ι_K₁ (π w)
          = ι_K₁ (∑ j : Fin 4, lam j • Pi.single (v_r2_1 j) (1 : ℝ)) := congrArg ι_K₁ hy_comb
        _ = ∑ j : Fin 4, lam j • ι_K₁ (Pi.single (v_r2_1 j) (1 : ℝ)) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul ι_K₁ _ _
        _ = ∑ j : Fin 4, lam j • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) :=
            Finset.sum_congr rfl fun j _ => by rw [hImg_vr2_1 j]
    have hsum4 : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hlam_sum
    have hlam0_eq : lam 0 = 1 - lam 1 - lam 2 - lam 3 := by linarith
    let v_b : R3 := BraidClosure.mkR3 (lam 1) (lam 2) (lam 3)
    have hvb : v_b ∈ stdTetSet3 := by
      have hc0 : v_b 0 = lam 1 := by simp [v_b, BraidClosure.mkR3]
      have hc1 : v_b 1 = lam 2 := by simp [v_b, BraidClosure.mkR3]
      have hc2 : v_b 2 = lam 3 := by simp [v_b, BraidClosure.mkR3]
      refine ⟨hc0 ▸ hlam0 1, hc1 ▸ hlam0 2, hc2 ▸ hlam0 3, ?_⟩
      rw [hc0, hc1, hc2]; linarith [hlam0 0]
    let u_b : R3 := (1 - r₂) • wtBary3 + r₂ • v_b
    have hub_r3 : u_b ∈ wtClosedHomTet r₃ := hSub_r2_r3 ⟨v_b, hvb, rfl⟩
    have hemb_ub : zhStdTetEmbed W₁₁.n t₀ u_b =
        ∑ j : Fin 4, lam j • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) := by
      ext m
      simp only [u_b, v_b, zhStdTetEmbed, zhTetBaryComb, wtHomTetVert, wtBary3,
        BraidClosure.mkR3, Fin.sum_univ_four, hlam0_eq, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp]
      norm_num
      ring
    exact hψ1_r3 (π w) hy_carr ⟨u_b, hub_r3, hemb_ub.trans hι_eq.symm⟩

  
  
  
  let K1_out : Set (Fin K₁.n → ℝ) :=
    K₁.carrier ∩ ⋂ i ∈ X₀_1, {y : Fin K₁.n → ℝ | y i = 0}
  have hComp_K1out : IsCompact K1_out := by
    refine (hComp_carr K₁).inter_right ?_
    exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
  let g_norm : (Fin K₁.n → ℝ) → ℝ := fun y => ‖ψ_1 y - QuotientAddGroup.mk c₁‖
  have hCont_gnorm : ContinuousOn g_norm K1_out :=
    ((hCont_ψ1.mono Set.inter_subset_left).sub continuousOn_const).norm
  have hPos_gnorm : ∀ y ∈ K1_out, 0 < g_norm y := by
    intro y ⟨hy_carr, hy_zero⟩
    rcases lt_or_eq_of_le (norm_nonneg (ψ_1 y - QuotientAddGroup.mk c₁)) with hpos | hzero
    · exact hpos
    · exfalso
      have hψ_eq : ψ_1 y = QuotientAddGroup.mk c₁ :=
        sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
      obtain ⟨f, hf_mem, hy_f⟩ := (hZero_K1 y hy_carr).mp hψ_eq
      have hf_sub_X0 : f ⊆ X₀_1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.mem_filter.mp hf_mem).1)).1
      have hy_all0 : ∀ i : Fin K₁.n, y i = 0 := by
        intro i
        by_cases hi : i ∈ f
        · exact (Set.mem_iInter₂.mp hy_zero) i (hf_sub_X0 hi)
        · exact hy_f.2.2 i hi
      have hsum1 := hy_f.2.1
      simp [hy_all0] at hsum1

  have hEx_δ_out : ∃ δ_out : ℝ, 0 < δ_out ∧ ∀ y ∈ K1_out, δ_out ≤ g_norm y := by
    by_cases hne : K1_out.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hComp_K1out.exists_isMinOn hne hCont_gnorm
      exact ⟨g_norm y₀, hPos_gnorm y₀ hy₀, isMinOn_iff.mp hmin⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun y hy => ?_⟩
      rw [hne] at hy; exact absurd hy (Set.notMem_empty y)
  obtain ⟨δ_out, hδ_out_pos, hδ_out_min⟩ := hEx_δ_out

  have hF'2_sub_carr : surf2Carrier K'.n F'₂ ⊆ K'.carrier := by
    rintro w ⟨f', hf'_mem, hw_f'⟩
    rcases List.mem_map.mp hf'_mem with ⟨τ, hτ_mem, rfl⟩
    obtain ⟨σ, ⟨hσ_mem, hτ_patch⟩, _⟩ := hPatch.1 τ hτ_mem
    have hσ_nd := hOriAnn_nd σ hσ_mem
    let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
    have hf_σ_Fann : f_σ ∈ F_ann := (hFann_iff f_σ).mpr ⟨σ, hσ_mem, rfl⟩
    have hf_σ_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf_σ_Fann).1
    obtain ⟨_, ⟨t₁, ht₁, hf_sub_t1, _⟩, _⟩ := hf_surf_2sided f_σ hf_σ_surf
    have hnotsub_Cann : ¬ (zhTetFinset t₁ ⊆ C_ann) :=
      fun hsub => hNotSub_X0_K1 t₁ ht₁ (hsub.trans hCann_sub)
    have hInj_vAnn : Function.Injective vAnn := fun a b hab =>
      C_ann.equivFin.symm.injective (Subtype.ext hab)
    have hf_card : f_σ.card = 3 := by
      dsimp only [f_σ]
      rw [Finset.card_insert_of_notMem (by simp [hInj_vAnn.eq_iff, hσ_nd.1, hσ_nd.2.2.symm]),
          Finset.card_insert_of_notMem (by simp [hInj_vAnn.eq_iff, hσ_nd.2.1]),
          Finset.card_singleton]
    have hf_inter : f_σ ⊆ zhTetFinset t₁ ∩ C_ann := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨hf_sub_t1 hx, ?_⟩
      simp only [f_σ, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact (C_ann.equivFin.symm _).2
    have hsdiff_ne : (zhTetFinset t₁ \ C_ann).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
      exact hnotsub_Cann h_empty
    have hsdiff_pos : 0 < (zhTetFinset t₁ \ C_ann).card := Finset.Nonempty.card_pos hsdiff_ne
    have hcard_t1 := hCard4_K1 t₁ ht₁
    have hsum_card := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
    have hinter_ge : 3 ≤ (zhTetFinset t₁ ∩ C_ann).card := hf_card ▸ Finset.card_le_card hf_inter
    have hinter_card : (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega
    have hsdiff_card : (zhTetFinset t₁ \ C_ann).card = 1 := by omega
    have hinter_eq : zhTetFinset t₁ ∩ C_ann = f_σ :=
      (Finset.eq_of_subset_of_card_le hf_inter (by omega)).symm
    have hdTri_card : (dTriFinset σ).card = 3 := by
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem (by simp [hσ_nd.1, hσ_nd.2.2.symm]),
          Finset.card_insert_of_notMem (by simp [hσ_nd.2.1]),
          Finset.card_singleton]
    have hEx_t' : ∃ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
        ({fc1tpzVMap C_ann N₂ τ.1, fc1tpzVMap C_ann N₂ τ.2.1,
          fc1tpzVMap C_ann N₂ τ.2.2} : Finset _) ⊆ zhTetFinset t' := by
      unfold cut2epzEmitTet
      dsimp only
      generalize hinC_def : List.filter _ (List.finRange C_ann.card) = inC
      generalize houtC_def : List.filterMap _ (List.finRange K₁.n) = outC
      have hinC_nodup : inC.Nodup := by
        rw [← hinC_def]; exact (List.nodup_finRange _).filter _
      have hinC_finset : inC.toFinset = dTriFinset σ := by
        rw [← hinC_def]
        ext i
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
        constructor
        · intro hi
          have hv_mem : vAnn i ∈ zhTetFinset t₁ :=
            @of_decide_eq_true _ (Classical.propDecidable _) hi
          have hmem : vAnn i ∈ f_σ := by
            rw [← hinter_eq]; exact Finset.mem_inter.mpr ⟨hv_mem, (C_ann.equivFin.symm i).2⟩
          simp only [f_σ, Finset.mem_insert, Finset.mem_singleton, hInj_vAnn.eq_iff] at hmem
          simpa [dTriFinset] using hmem
        · intro hi
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
          have hv_mem : vAnn i ∈ zhTetFinset t₁ := by
            rcases hi with rfl | rfl | rfl <;> exact hf_sub_t1 (by simp [f_σ, vAnn])
          exact @decide_eq_true _ (Classical.propDecidable _) hv_mem
      have hinC_len : inC.length = 3 := by
        rw [← List.toFinset_card_of_nodup hinC_nodup, hinC_finset, hdTri_card]
      have houtC_len : outC.length = 1 := by
        rw [← houtC_def, hOutC_len (zhTetFinset t₁) (fun _ => Classical.propDecidable _),
          hsdiff_card]
      rcases h_in : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
      · simp [h_in] at hinC_len
      · simp [h_in] at hinC_len
      · simp [h_in] at hinC_len
      · rcases h_out : outC with _ | ⟨w_out, _ | _⟩
        · simp [h_out] at houtC_len
        · dsimp only
          generalize hfind : List.find? _ tris_ann = opt_σ
          have hdTri_mem : ∀ x : Fin C_ann.card, x ∈ dTriFinset σ ↔ x = i₀ ∨ x = i₁ ∨ x = i₂ := by
            intro x; rw [← hinC_finset, h_in]; simp
          rcases opt_σ with _ | σ'
          · exfalso
            have hfalse := List.find?_eq_none.mp hfind σ hσ_mem
            apply hfalse
            refine @decide_eq_true _ (Classical.propDecidable _) ?_
            ext x; simp [hdTri_mem x]
          · have hp_true := @of_decide_eq_true _ (Classical.propDecidable _)
              (List.find?_eq_some_iff_append.mp hfind).1
            have hdTri_σ' : dTriFinset σ' = dTriFinset σ := by
              ext x; rw [hp_true, hdTri_mem x]; simp
            have hτ' : τ ∈ cut2epPatchTris σ' tris₂ ι_surf := by
              rcases List.mem_filter.mp hτ_patch with ⟨hτ_m, hτ_d⟩
              have hτ_prop := @of_decide_eq_true _ (Classical.propDecidable _) hτ_d
              rw [← hdTri_σ'] at hτ_prop
              exact List.mem_filter.mpr ⟨hτ_m, @decide_eq_true _ (Classical.propDecidable _) hτ_prop⟩
            dsimp only
            refine ⟨_, List.mem_map.mpr ⟨τ, hτ', rfl⟩, ?_⟩
            split_ifs <;>
              · intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl <;> simp [zhTetFinset]
        · simp [h_out] at houtC_len
      · simp [h_in] at hinC_len
    obtain ⟨t', ht'_emit, hsub_t'⟩ := hEx_t'
    have ht'_mem : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩
    exact ⟨t', ht'_mem, hw_f'.1, hw_f'.2.1, fun q hq => hw_f'.2.2 q (fun h => hq (hsub_t' h))⟩

  
  
  
  let S_gap : Finset ℝ :=
    ((K₁.tets.toFinset.filter (fun t₁ => (zhTetFinset t₁ ∩ X₀_1).Nonempty)).biUnion
      (fun t₁ => zhTetFinset t₁ \ X₀_1)).image (fun w => |h_1 w - c₁|)
  let Δ_min : ℝ := (insert (1 : ℝ) S_gap).min' (Finset.insert_nonempty _ _)
  have hΔ_pos : 0 < Δ_min := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_gap
    · exact one_pos
    · rcases Finset.mem_image.mp hr_gap with ⟨w, hw_bi, rfl⟩
      rcases Finset.mem_biUnion.mp hw_bi with ⟨t₁, ht₁_filt, hw_sdiff⟩
      rcases Finset.mem_filter.mp ht₁_filt with ⟨ht₁_to, hne_X0⟩
      rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hw_t1, hw_not_X0⟩
      have hiff := ((hh1_star t₁ (List.mem_toFinset.mp ht₁_to) hne_X0).1 w hw_t1).2
      exact abs_pos.mpr (sub_ne_zero.mpr (fun heq => hw_not_X0 (hiff.mp heq)))
  have hΔ_le_gap : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁ ∩ X₀_1).Nonempty →
      ∀ w ∈ zhTetFinset t₁ \ X₀_1, Δ_min ≤ |h_1 w - c₁| := by
    intro t₁ ht₁ hne w hw
    refine Finset.min'_le _ _ (Finset.mem_insert_of_mem ?_)
    refine Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr ⟨t₁, ?_, hw⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht₁, hne⟩

  have hGap_C2_Δ : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      ∀ b ∈ zhTetFinset t \ C'₂, Δ_min ≤ |h' b - c₁| := by
    intro t ht hne_C2 b hb
    obtain ⟨t₁, ht₁, _, hne_iff, hsdiff_eq, _⟩ := hTet_π t ht
    have hne_Cann : (zhTetFinset t₁ ∩ C_ann).Nonempty := hne_iff.mp hne_C2
    have hne_X0 : (zhTetFinset t₁ ∩ X₀_1).Nonempty :=
      hne_Cann.mono (Finset.inter_subset_inter_left hCann_sub)
    rw [hsdiff_eq] at hb
    rcases Finset.mem_image.mp hb with ⟨⟨w, hw⟩, _, rfl⟩
    rcases Finset.mem_sdiff.mp hw with ⟨hw_t1, hw_not_Cann⟩
    have hw_not_X0 : w ∉ X₀_1 := by
      intro hw_X0
      have hmem : w ∈ zhTetFinset t₁ ∩ X₀_1 := Finset.mem_inter.mpr ⟨hw_t1, hw_X0⟩
      rw [hStar_Cann t₁ ht₁ hne_Cann] at hmem
      exact hw_not_Cann (Finset.mem_inter.mp hmem).2
    rw [hh'_emb ⟨w, hw_not_Cann⟩]
    exact hΔ_le_gap t₁ ht₁ hne_X0 w (Finset.mem_sdiff.mpr ⟨hw_t1, hw_not_X0⟩)

  let stripRatio : CombTri N₂ → ℝ := fun τ =>
    let T₀ := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    (1 / 16) * det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) /
      (1 + |(T₀.2.1 - T₀.1).1| + |(T₀.2.1 - T₀.1).2| +
        |(T₀.2.2 - T₀.1).1| + |(T₀.2.2 - T₀.1).2|)
  let η_strip : ℝ :=
    (insert (1 : ℝ) (tris₂.toFinset.image stripRatio)).min' (Finset.insert_nonempty _ _)
  have hη_pos : 0 < η_strip := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact one_pos
    · rcases Finset.mem_image.mp hr_img with ⟨τ, hτ_to, rfl⟩
      have hdet_pos : 0 < det2D ((cut2eLiftTri2D pFund sh₁ sh₂ τ 0).2.1 -
          (cut2eLiftTri2D pFund sh₁ sh₂ τ 0).1)
          ((cut2eLiftTri2D pFund sh₁ sh₂ τ 0).2.2 -
          (cut2eLiftTri2D pFund sh₁ sh₂ τ 0).1) :=
        (hStrip_tri τ (List.mem_toFinset.mp hτ_to)).2.2.2.2.2.2
      dsimp only [stripRatio]
      exact div_pos (mul_pos (by norm_num) hdet_pos) (by positivity)
  have hη_le : ∀ τ ∈ tris₂, η_strip ≤ stripRatio τ := fun τ hτ =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem stripRatio (List.mem_toFinset.mpr hτ)))

  let δ_geom : ℝ := min (Δ_min / 3) (4 * Δ_min * η_strip)
  have hδ_geom_pos : 0 < δ_geom := lt_min (by positivity) (by positivity)
  let δ : ℝ := min (1 / 64) (min (δ_out / 2) δ_geom)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) hδ_geom_pos)
  have hδ_lt : δ < 1 / 32 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_out : δ ≤ δ_out / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_geom : δ ≤ δ_geom := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ_le_Δ3 : δ ≤ Δ_min / 3 := le_trans hδ_le_geom (min_le_left _ _)
  have hδ_le_4Δη : δ ≤ 4 * Δ_min * η_strip := le_trans hδ_le_geom (min_le_right _ _)

  have hGap_C2 : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      ∀ b ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' b - c₁| := by
    intro t ht hne b hb
    have h1 := hGap_C2_Δ t ht hne b hb
    linarith

  have hShear : ∀ u : Fin N₂, ∀ (k : ℤ) (τ : CombTri N₂), τ ∈ tris₂ → u ∈ dTriFinset τ →
      let T := cut2eLiftTri2D pFund sh₁ sh₂ τ k
      ∀ t ∈ K'.tets, vMap u ∈ zhTetFinset t → ∀ b ∈ zhTetFinset t \ C'₂,
        ∀ (_ℓ_t m_t : R3 →ᵃ[ℝ] ℝ),
          (∀ q ∈ stdTetSet3, y₂' (zhStdTetEmbed K'.n t q) = QuotientAddGroup.mk (m_t q)) →
          ∀ q_u ∈ stdTetSet3, ∀ q_b ∈ stdTetSet3,
            zhStdTetEmbed K'.n t q_u = Pi.single (vMap u) 1 →
            zhStdTetEmbed K'.n t q_b = Pi.single b 1 →
            (δ / |h' b - c₁|) * |m_t q_b - m_t q_u| <
              (1 / 16) * det2D (T.2.1 - T.1) (T.2.2 - T.1) /
                (1 + |(T.2.1 - T.1).1| + |(T.2.1 - T.1).2| +
                  |(T.2.2 - T.1).1| + |(T.2.2 - T.1).2|) := by
    intro u k τ hτ _ T t ht hu_t b hb _ℓ_t m_t hm_lift q_u hqu q_b hqb _ _
    obtain ⟨_, m₀, hm0_var, hm0_lift⟩ := hAff_lifts t ht
    have hSlope : |m_t q_b - m_t q_u| < 1 / 8 := by
      have heq_mk : ∀ q ∈ stdTetSet3,
          (QuotientAddGroup.mk (m_t q) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (m₀ q) :=
        fun q hq => (hm_lift q hq).symm.trans (hm0_lift q hq).2
      have hAff_seg : ∀ (f : R3 →ᵃ[ℝ] ℝ) (s : ℝ),
          f ((1 - s) • q_u + s • q_b) = s * (f q_b - f q_u) + f q_u := by
        intro f s
        have heq : (1 - s) • q_u + s • q_b = (s • (q_b -ᵥ q_u)) +ᵥ q_u := by
          simp [vsub_eq_sub, vadd_eq_add, sub_smul, smul_sub]
          abel
        rw [heq, AffineMap.map_vadd, LinearMap.map_smul, AffineMap.linear_apply_vsub]
        simp [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      have hmk_int : ∀ a₁ a₂ : ℝ,
          (QuotientAddGroup.mk a₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk a₂ →
          ∃ n : ℤ, a₁ - a₂ = (n : ℝ) := by
        intro a₁ a₂ hab
        have h0 : (QuotientAddGroup.mk (a₁ - a₂) : AddCircle (1 : ℝ)) = 0 := by
          rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact hab
        obtain ⟨n, hn⟩ :=
          AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff (a₁ - a₂)).mp h0)
        rw [zsmul_one] at hn
        exact ⟨n, hn.symm⟩
      obtain ⟨n₀, hn₀⟩ := hmk_int (m_t q_u) (m₀ q_u) (heq_mk q_u hqu)
      let Δ_s : ℝ := (m_t q_b - m_t q_u) - (m₀ q_b - m₀ q_u)
      have hΔ_zero : Δ_s = 0 := by
        by_contra hΔ_ne
        have hΔs_pos : 0 < |Δ_s| := abs_pos.mpr hΔ_ne
        let s : ℝ := min 1 (1 / (2 * |Δ_s|))
        have hs_pos : 0 < s := lt_min zero_lt_one (div_pos one_pos (by positivity))
        have hs0 : 0 ≤ s := le_of_lt hs_pos
        have hs_bound : s ≤ 1 / (2 * |Δ_s|) := min_le_right _ _
        let q_s : R3 := (1 - s) • q_u + s • q_b
        have hqs : q_s ∈ stdTetSet3 := by
          rcases hqu with ⟨hu0, hu1, hu2, hus⟩
          rcases hqb with ⟨hb0, hb1, hb2, hbs⟩
          have hs1 : s ≤ 1 := min_le_left _ _
          have h1s : 0 ≤ 1 - s := by linarith
          have hc0 : q_s 0 = (1 - s) * q_u 0 + s * q_b 0 := by simp [q_s]
          have hc1 : q_s 1 = (1 - s) * q_u 1 + s * q_b 1 := by simp [q_s]
          have hc2 : q_s 2 = (1 - s) * q_u 2 + s * q_b 2 := by simp [q_s]
          refine ⟨by rw [hc0]; nlinarith, by rw [hc1]; nlinarith, by rw [hc2]; nlinarith, ?_⟩
          rw [hc0, hc1, hc2]
          calc (1 - s) * q_u 0 + s * q_b 0 + ((1 - s) * q_u 1 + s * q_b 1) +
                ((1 - s) * q_u 2 + s * q_b 2)
              = (1 - s) * (q_u 0 + q_u 1 + q_u 2) + s * (q_b 0 + q_b 1 + q_b 2) := by ring
            _ ≤ (1 - s) * 1 + s * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hus h1s) (mul_le_mul_of_nonneg_left hbs hs0)
            _ = 1 := by ring
        obtain ⟨n_s, hns⟩ := hmk_int (m_t q_s) (m₀ q_s) (heq_mk q_s hqs)
        have hlin : s * Δ_s = ((n_s - n₀ : ℤ) : ℝ) := by
          have h1 := hAff_seg m_t s
          have h2 := hAff_seg m₀ s
          dsimp only [q_s, Δ_s] at hns ⊢
          rw [Int.cast_sub]
          linarith
        have habs_eq : (((|n_s - n₀| : ℤ) : ℝ)) = s * |Δ_s| := by
          rw [Int.cast_abs, ← hlin, abs_mul, abs_of_pos hs_pos]
        have hprod_pos : 0 < s * |Δ_s| := mul_pos hs_pos hΔs_pos
        have hprod_lt : s * |Δ_s| < 1 := by
          have hle : s * |Δ_s| ≤ (1 / (2 * |Δ_s|)) * |Δ_s| :=
            mul_le_mul_of_nonneg_right hs_bound (le_of_lt hΔs_pos)
          have heq_half : (1 / (2 * |Δ_s|)) * |Δ_s| = 1 / 2 := by
            have hne : |Δ_s| ≠ 0 := ne_of_gt hΔs_pos
            field_simp
          linarith
        have hk_pos : (0 : ℤ) < |n_s - n₀| := Int.cast_pos.mp (habs_eq.symm ▸ hprod_pos)
        have hk_lt : |n_s - n₀| < (1 : ℤ) := by exact_mod_cast (habs_eq.symm ▸ hprod_lt)
        omega
      have heq_diff : m_t q_b - m_t q_u = m₀ q_b - m₀ q_u := by
        dsimp only [Δ_s] at hΔ_zero; linarith
      rw [heq_diff]
      exact (hm0_var q_b hqb q_u hqu).2
    have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
      ⟨vMap u, Finset.mem_inter.mpr ⟨hu_t, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩
    have hGap_b : Δ_min ≤ |h' b - c₁| := hGap_C2_Δ t ht hne_C2 b hb
    have hdiv_le : δ / |h' b - c₁| ≤ δ / Δ_min :=
      div_le_div_of_nonneg_left (le_of_lt hδ_pos) hΔ_pos hGap_b
    have hdiv_4η : δ / Δ_min ≤ 4 * η_strip := by
      rw [div_le_iff₀ hΔ_pos]
      linarith
    let T₀ := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    have hT21 : T.2.1 - T.1 = T₀.2.1 - T₀.1 := by
      ext
      · simp [T, T₀, cut2eLiftTri2D, cut2eAddZ1]
      · simp [T, T₀, cut2eLiftTri2D, cut2eAddZ1, Int.cast_add]; ring
    have hT22 : T.2.2 - T.1 = T₀.2.2 - T₀.1 := by
      ext
      · simp [T, T₀, cut2eLiftTri2D, cut2eAddZ1]
      · simp [T, T₀, cut2eLiftTri2D, cut2eAddZ1, Int.cast_add]; ring
    rw [hT21, hT22]
    change (δ / |h' b - c₁|) * |m_t q_b - m_t q_u| < stripRatio τ
    calc (δ / |h' b - c₁|) * |m_t q_b - m_t q_u|
        ≤ (δ / Δ_min) * |m_t q_b - m_t q_u| :=
          mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _)
      _ < (δ / Δ_min) * (1 / 8) :=
          mul_lt_mul_of_pos_left hSlope (div_pos hδ_pos hΔ_pos)
      _ ≤ (4 * η_strip) * (1 / 8) := by linarith
      _ < η_strip := by linarith [hη_pos]
      _ ≤ stripRatio τ := hη_le τ hτ

  
  
  
  have hSph_clause : ∀ (ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n),
      (∀ (j : Fin m_sph) (s : Fin (S_sph j).n),
        ∃ hs : ι_sph j s ∉ C_ann, ι_sph' j s = emb_out ⟨ι_sph j s, hs⟩) →
      let V_sph_all := Finset.univ.biUnion (fun j : Fin m_sph => Finset.univ.image (ι_sph' j))
      (∀ w ∈ K'.carrier,
        (∀ v ∈ C'₂ ∪ V_sph_all, w v = 0) →
        ∀ r ∈ Set.Icc (c₁ - δ) (c₁ + δ), ψ' w ≠ QuotientAddGroup.mk r) ∧
      (∀ w ∈ K'.carrier,
        ψ' w = QuotientAddGroup.mk c₁ ↔
          w ∈ surf2Carrier K'.n (tris₂.map (fun τ => {vMap τ.1, vMap τ.2.1, vMap τ.2.2})) ∨
          ∃ j : Fin m_sph, w ∈ pbtcPushLinear (ι_sph' j) '' (S_sph j).carrier) ∧
      (∀ j : Fin m_sph,
        let V_j := Finset.univ.image (ι_sph' j)
        ∀ t ∈ K'.tets, (zhTetFinset t ∩ V_j).Nonempty →
          ∀ w ∈ zhTetFinset t \ V_j, 3 * δ ≤ |h' w - c₁|) := by
    intro ι_sph' hι_sph' V_sph_all
    refine ⟨?_, ?_, ?_⟩
    
    · intro w hw hw_zero r hr hψ_eq
      have hπw_K1out : π w ∈ K1_out := by
        refine ⟨hMaps_π hw, Set.mem_iInter₂.mpr ?_⟩
        intro i hi_X0
        change (π w) i = 0
        rw [hX0_union] at hi_X0
        rcases Finset.mem_union.mp hi_X0 with hi_Cann | hi_sph
        · exact hPi_in w
            (fun u => hw_zero (vMap u)
              (Finset.mem_union_left _ (Finset.mem_image_of_mem vMap (Finset.mem_univ u))))
            i hi_Cann
        · rcases Finset.mem_biUnion.mp hi_sph with ⟨j, _, hj_img⟩
          rcases Finset.mem_image.mp hj_img with ⟨s, _, rfl⟩
          obtain ⟨hs, h_eq⟩ := hι_sph' j s
          rw [hPi_out w ⟨ι_sph j s, hs⟩, ← h_eq]
          exact hw_zero (ι_sph' j s) (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_image_of_mem (ι_sph' j) (Finset.mem_univ s)⟩))
      have hmin_le : δ_out ≤ ‖ψ_1 (π w) - QuotientAddGroup.mk c₁‖ := hδ_out_min (π w) hπw_K1out
      change ψ_1 (π w) = QuotientAddGroup.mk r at hψ_eq
      rw [hψ_eq, ← QuotientAddGroup.mk_sub] at hmin_le
      have hnorm_le : ‖(QuotientAddGroup.mk (r - c₁) : AddCircle (1 : ℝ))‖ ≤ |r - c₁| := by
        calc ‖(QuotientAddGroup.mk (r - c₁) : AddCircle (1 : ℝ))‖
            ≤ ‖r - c₁‖ := QuotientAddGroup.norm_mk_le_norm
          _ = |r - c₁| := Real.norm_eq_abs _
      have hr_abs : |r - c₁| ≤ δ := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      linarith
    
    · have hPi_push : ∀ (j : Fin m_sph) (u : Fin (S_sph j).n → ℝ),
          π (pbtcPushLinear (ι_sph' j) u) = pbtcPushLinear (ι_sph j) u := by
        intro j u
        change π (∑ s : Fin (S_sph j).n, u s • Pi.single (ι_sph' j s) (1 : ℝ)) =
          ∑ s : Fin (S_sph j).n, u s • Pi.single (ι_sph j s) (1 : ℝ)
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        obtain ⟨hs, h_eq⟩ := hι_sph' j s
        rw [map_smul, h_eq, hPi_single ⟨ι_sph j s, hs⟩]
      have hSph_sub_carr : ∀ (j : Fin m_sph) (u : Fin (S_sph j).n → ℝ),
          u ∈ (S_sph j).carrier → pbtcPushLinear (ι_sph' j) u ∈ K'.carrier := by
        intro j u hu
        rcases hu with ⟨f_s, hf_s, hu_f⟩
        let w' := pbtcPushLinear (ι_sph' j) u
        let y' := pbtcPushLinear (ι_sph j) u
        have hπw' : π w' = y' := hPi_push j u
        have hy'_surf : y' ∈ surf2Carrier K₁.n ((fc1SurfTris K₁ X₀_1).filter
            (fun f => decide (f ⊆ Finset.univ.image (ι_sph j)))) := by
          rw [← (hSph_all j).2.2.2.2.2]
          exact ⟨u, ⟨f_s, hf_s, hu_f⟩, rfl⟩
        rcases hy'_surf with ⟨g₁, hg₁_filt, hy'_g1⟩
        rcases List.mem_filter.mp hg₁_filt with ⟨hg₁_surf, hg₁_sub_dec⟩
        have hg₁_sub_Vj : g₁ ⊆ Finset.univ.image (ι_sph j) := of_decide_eq_true hg₁_sub_dec
        rcases List.mem_filter.mp hg₁_surf with ⟨hg₁_pow, hg₁_tet_dec⟩
        have hg₁_card : g₁.card = 3 :=
          (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hg₁_pow)).2
        have hg₁_ne : g₁.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨t₁, ht₁, hg₁_sub_t1⟩ := of_decide_eq_true hg₁_tet_dec
        have hne_Vj1 : (zhTetFinset t₁ ∩ Finset.univ.image (ι_sph j)).Nonempty :=
          hg₁_ne.mono (Finset.subset_inter hg₁_sub_t1 hg₁_sub_Vj)
        have hStar_j1 := (hSph_all j).2.2.2.1 t₁ ht₁ hne_Vj1
        have hv_t1_out : ∀ v ∈ zhTetFinset t₁, v ∉ C_ann := by
          intro v hv hvc
          have hv_inter : v ∈ zhTetFinset t₁ ∩ X₀_1 :=
            Finset.mem_inter.mpr ⟨hv, hCann_sub hvc⟩
          rw [hStar_j1] at hv_inter
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hv_inter).2 with ⟨s, _, rfl⟩
          exact (hι_sph' j s).1 hvc
        let t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
          (emb_out ⟨t₁.1, hv_t1_out t₁.1 (hTet_m0 t₁)⟩,
           emb_out ⟨t₁.2.1, hv_t1_out t₁.2.1 (hTet_m1 t₁)⟩,
           emb_out ⟨t₁.2.2.1, hv_t1_out t₁.2.2.1 (hTet_m2 t₁)⟩,
           emb_out ⟨t₁.2.2.2, hv_t1_out t₁.2.2.2 (hTet_m3 t₁)⟩)
        have ht'_mem : t' ∈ K'.tets := by
          refine List.mem_flatMap.mpr ⟨t₁, ht₁, ?_⟩
          have hEmit_t1 := hEmit_c0 t₁ ht₁ hv_t1_out
          exact Eq.mpr (congrArg (fun L =>
            (t' : Fin (fc1tpzNOut C_ann + N₂) × _ × _ × _) ∈ L) hEmit_t1)
            (List.mem_singleton.mpr rfl)
        change w' ∈ K'.carrier
        refine ⟨t', ht'_mem, ?_, ?_, ?_⟩
        · intro q
          simp only [w', pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg fun s _ =>
            mul_nonneg (hu_f.1 s) (by by_cases h : q = ι_sph' j s <;> simp [h])
        · have hps : ∀ s : Fin (S_sph j).n,
              ∑ q : Fin K'.n, (Pi.single (ι_sph' j s) (1 : ℝ) : Fin K'.n → ℝ) q = 1 :=
            fun s => (hSingle_mem_simp (Finset.mem_univ (ι_sph' j s))).2.1
          calc ∑ q : Fin K'.n, w' q
              = ∑ q : Fin K'.n, ∑ s : Fin (S_sph j).n,
                  u s * (Pi.single (ι_sph' j s) (1 : ℝ) : Fin K'.n → ℝ) q := by
                refine Finset.sum_congr rfl fun q _ => ?_
                simp [w', pbtcPushLinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            _ = ∑ s : Fin (S_sph j).n, u s *
                  (∑ q : Fin K'.n, (Pi.single (ι_sph' j s) (1 : ℝ) : Fin K'.n → ℝ) q) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ s : Fin (S_sph j).n, u s := by simp [hps]
            _ = 1 := hu_f.2.1
        · intro q hq_not
          by_cases hEx_s : ∃ s : Fin (S_sph j).n, q = ι_sph' j s
          · rcases hEx_s with ⟨s, rfl⟩
            obtain ⟨hs, h_eq⟩ := hι_sph' j s
            rw [h_eq, ← hPi_out w' ⟨ι_sph j s, hs⟩, hπw']
            have hnot_t1 : ι_sph j s ∉ zhTetFinset t₁ := by
              intro hm_t1
              apply hq_not
              rw [h_eq]
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hm_t1
              rcases hm_t1 with hm | hm | hm | hm
              · simp only [t', zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
                left; exact congrArg emb_out (Subtype.ext hm)
              · simp only [t', zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
                right; left; exact congrArg emb_out (Subtype.ext hm)
              · simp only [t', zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
                right; right; left; exact congrArg emb_out (Subtype.ext hm)
              · simp only [t', zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
                right; right; right; exact congrArg emb_out (Subtype.ext hm)
            exact hy'_g1.2.2 (ι_sph j s) (fun hg => hnot_t1 (hg₁_sub_t1 hg))
          · have hNe_s : ∀ s : Fin (S_sph j).n, q ≠ ι_sph' j s := fun s h => hEx_s ⟨s, h⟩
            simp only [w', pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun s _ => by
              rw [Pi.single_eq_of_ne (hNe_s s), mul_zero]
      intro w hw
      change ψ_1 (π w) = QuotientAddGroup.mk c₁ ↔
        w ∈ surf2Carrier K'.n F'₂ ∨
        ∃ j : Fin m_sph, w ∈ pbtcPushLinear (ι_sph' j) '' (S_sph j).carrier
      rw [hZero_K1 (π w) (hMaps_π hw)]
      constructor
      · intro ⟨f, hf_surf, hπw_f⟩
        rcases List.mem_filter.mp hf_surf with ⟨hf_pow, hf_tet_dec⟩
        obtain ⟨hf_sub_X0, hf_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow)
        obtain ⟨t₁, ht₁, hf_sub_t1⟩ := of_decide_eq_true hf_tet_dec
        obtain ⟨v₀, hv₀_f⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
        have hv₀_X0 : v₀ ∈ X₀_1 := hf_sub_X0 hv₀_f
        rw [hX0_union] at hv₀_X0
        rcases Finset.mem_union.mp hv₀_X0 with hv₀_Cann | hv₀_sph
        · have hf_sub_Cann : f ⊆ C_ann := by
            intro x hx
            have hx_inter : x ∈ zhTetFinset t₁ ∩ X₀_1 :=
              Finset.mem_inter.mpr ⟨hf_sub_t1 hx, hf_sub_X0 hx⟩
            rw [hStar_Cann t₁ ht₁ ⟨v₀, Finset.mem_inter.mpr ⟨hf_sub_t1 hv₀_f, hv₀_Cann⟩⟩] at hx_inter
            exact (Finset.mem_inter.mp hx_inter).2
          have hπw_Fann : π w ∈ surf2Carrier K₁.n F_ann :=
            ⟨f, List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_sub_Cann⟩, hπw_f⟩
          rw [← hImg_F'2] at hπw_Fann
          rcases hπw_Fann with ⟨w', hw'_F'2, hπ_eq⟩
          have hw_eq : w = w' := hInj_π hw (hF'2_sub_carr hw'_F'2) hπ_eq.symm
          exact Or.inl (hw_eq ▸ hw'_F'2)
        · rcases Finset.mem_biUnion.mp hv₀_sph with ⟨j, _, hv₀_Vj⟩
          have hf_sub_Vj : f ⊆ Finset.univ.image (ι_sph j) := by
            intro x hx
            have hx_inter : x ∈ zhTetFinset t₁ ∩ X₀_1 :=
              Finset.mem_inter.mpr ⟨hf_sub_t1 hx, hf_sub_X0 hx⟩
            rw [(hSph_all j).2.2.2.1 t₁ ht₁
              ⟨v₀, Finset.mem_inter.mpr ⟨hf_sub_t1 hv₀_f, hv₀_Vj⟩⟩] at hx_inter
            exact (Finset.mem_inter.mp hx_inter).2
          have hπw_Fj : π w ∈ surf2Carrier K₁.n ((fc1SurfTris K₁ X₀_1).filter
              (fun g => decide (g ⊆ Finset.univ.image (ι_sph j)))) :=
            ⟨f, List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_sub_Vj⟩, hπw_f⟩
          rw [← (hSph_all j).2.2.2.2.2] at hπw_Fj
          rcases hπw_Fj with ⟨u, hu_carr, hu_eq⟩
          have hπ_eq : π (pbtcPushLinear (ι_sph' j) u) = π w := (hPi_push j u).trans hu_eq
          have hw_eq : w = pbtcPushLinear (ι_sph' j) u :=
            hInj_π hw (hSph_sub_carr j u hu_carr) hπ_eq.symm
          exact Or.inr ⟨j, u, hu_carr, hw_eq.symm⟩
      · rintro (hw_F'2 | ⟨j, u, hu_carr, rfl⟩)
        · have hπw_Fann : π w ∈ surf2Carrier K₁.n F_ann := by
            rw [← hImg_F'2]; exact ⟨w, hw_F'2, rfl⟩
          rcases hπw_Fann with ⟨f, hf_filt, hπw_f⟩
          exact ⟨f, (List.mem_filter.mp hf_filt).1, hπw_f⟩
        · rw [hPi_push j u]
          have hy_Fj : pbtcPushLinear (ι_sph j) u ∈ surf2Carrier K₁.n
              ((fc1SurfTris K₁ X₀_1).filter
                (fun g => decide (g ⊆ Finset.univ.image (ι_sph j)))) := by
            rw [← (hSph_all j).2.2.2.2.2]; exact ⟨u, hu_carr, rfl⟩
          rcases hy_Fj with ⟨f, hf_filt, hy_f⟩
          exact ⟨f, (List.mem_filter.mp hf_filt).1, hy_f⟩
    
    · intro j V_j t ht hne_Vj w hw_sdiff
      obtain ⟨v₀, hv₀⟩ := hne_Vj
      rcases Finset.mem_inter.mp hv₀ with ⟨hv₀_t, hv₀_Vj⟩
      rcases Finset.mem_image.mp hv₀_Vj with ⟨s₀, _, hs₀_eq⟩
      obtain ⟨hs₀_out, hι_s0⟩ := hι_sph' j s₀
      have hv₀_emb : v₀ = emb_out ⟨ι_sph j s₀, hs₀_out⟩ := hs₀_eq.symm.trans hι_s0
      obtain ⟨t₁, ht₁, _, hne_C2_iff, hsdiff_C2_eq, _⟩ := hTet_π t ht
      have hv₀_sdiff_C2 : v₀ ∈ zhTetFinset t \ C'₂ := by
        refine Finset.mem_sdiff.mpr ⟨hv₀_t, ?_⟩
        rw [hv₀_emb]; exact hEmb_not_C'2 _
      rw [hsdiff_C2_eq] at hv₀_sdiff_C2
      rcases Finset.mem_image.mp hv₀_sdiff_C2 with ⟨⟨x₀, hx₀⟩, _, hx₀_eq⟩
      have hx₀_s0 : x₀ = ι_sph j s₀ :=
        congrArg Subtype.val (hInj_emb (hx₀_eq.trans hv₀_emb))
      have hs0_t1 : ι_sph j s₀ ∈ zhTetFinset t₁ := hx₀_s0 ▸ (Finset.mem_sdiff.mp hx₀).1
      have hne_Vj1 : (zhTetFinset t₁ ∩ Finset.univ.image (ι_sph j)).Nonempty :=
        ⟨ι_sph j s₀, Finset.mem_inter.mpr ⟨hs0_t1, Finset.mem_image_of_mem _ (Finset.mem_univ s₀)⟩⟩
      have hStar_j1 := (hSph_all j).2.2.2.1 t₁ ht₁ hne_Vj1
      have hDisj_t_C2 : ¬ (zhTetFinset t ∩ C'₂).Nonempty := by
        rw [hne_C2_iff]
        rintro ⟨c, hc⟩
        rcases Finset.mem_inter.mp hc with ⟨hc_t1, hc_Cann⟩
        have hc_inter : c ∈ zhTetFinset t₁ ∩ X₀_1 :=
          Finset.mem_inter.mpr ⟨hc_t1, hCann_sub hc_Cann⟩
        rw [hStar_j1] at hc_inter
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hc_inter).2 with ⟨s, _, rfl⟩
        exact (hι_sph' j s).1 hc_Cann
      rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hw_t, hw_not_Vj⟩
      have hw_not_C2 : w ∉ C'₂ := fun hw_C2 =>
        hDisj_t_C2 ⟨w, Finset.mem_inter.mpr ⟨hw_t, hw_C2⟩⟩
      have hw_sdiff_C2 : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hw_t, hw_not_C2⟩
      rw [hsdiff_C2_eq] at hw_sdiff_C2
      rcases Finset.mem_image.mp hw_sdiff_C2 with ⟨⟨x, hx⟩, _, hx_w_eq⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hx_t1, hx_not_Cann⟩
      have hw_emb : w = emb_out ⟨x, hx_not_Cann⟩ :=
        hx_w_eq.symm.trans (congrArg emb_out (Subtype.ext rfl))
      have hx_not_X0 : x ∉ X₀_1 := by
        intro hx_X0
        have hx_inter : x ∈ zhTetFinset t₁ ∩ X₀_1 := Finset.mem_inter.mpr ⟨hx_t1, hx_X0⟩
        rw [hStar_j1] at hx_inter
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hx_inter).2 with ⟨s, _, rfl⟩
        obtain ⟨hs, h_eq⟩ := hι_sph' j s
        have hw_eq_s : w = ι_sph' j s :=
          hw_emb.trans ((congrArg emb_out (Subtype.ext rfl)).trans h_eq.symm)
        rw [hw_eq_s] at hw_not_Vj
        exact hw_not_Vj (Finset.mem_image_of_mem (ι_sph' j) (Finset.mem_univ s))
      have hne_X0 : (zhTetFinset t₁ ∩ X₀_1).Nonempty := by
        rw [hStar_j1]; exact hne_Vj1
      rw [hw_emb, hh'_emb ⟨x, hx_not_Cann⟩]
      have hΔ_le := hΔ_le_gap t₁ ht₁ hne_X0 x (Finset.mem_sdiff.mpr ⟨hx_t1, hx_not_X0⟩)
      linarith

  exact ⟨δ, v_r2', v_r3', hδ_pos, hδ_lt, hDisj_X1_r3, hPreconn_K',
    hCl_Tm, hCl_Tp, hCl_Smid, hDisj_mp, hDisj_mS, hDisj_pS, hBdry_eq,
    hShell', hC2_Smid_vr, hBdry_mem3, hBdry_face3, hImg_Tm, hImg_Tp,
    hCont_ψ', hCont_y2', hψ'_Smid, hy2'_compat, hG', hslab_m, hslab_p,
    hAff_lifts, hGap_C2, hShear, hSph_clause⟩


theorem cut2ep_zero_bary_annulus_pushforward_man3 : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ)
      (sh₁ sh₂ : CombTri N₂ → ℤ),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
      X₁ ⊆ W₁₁.carrier →
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      ∃ (δ : ℝ)
        (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K'_m T_K'_p S_mid_K' : Set (Fin K'.n → ℝ))
        (h' : Fin K'.n → ℝ)
        (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
        (vMap : Fin N₂ → Fin K'.n)
        (v_r2' v_r3' : Fin 4 → Fin K'.n)
        (ι_sph' : (j : Fin m_sph) → Fin (S_sph j).n → Fin K'.n),
        IsCut2EPPushforwardState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
          r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ m_sph S_sph
          K' ι_K' T_K'_m T_K'_p S_mid_K' h' ψ' y₂' vMap v_r2' v_r3' ι_sph' :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund sh₁ sh₂
    _hW₁₁ _hW₁₁_bdry _ht₀ _hM₁_ext _hInj_ι₁ _hComp_X₁ _hX₁_sub
    hPrep hRef hStrip hPatch
  have hFull : ∀ (K : ZHCombMan3),
      IsFC1CombMan3 K →
      ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
        (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
        s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b := by
    intro K hK t ht s hs_tet hs_ne hv_bdry
    suffices hEx : ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b by
      obtain ⟨f_b, hf_b, hs_fb⟩ := hEx
      exact ⟨hf_b.1 ▸ Finset.card_le_card hs_fb, f_b, hf_b, hs_fb⟩
    induction s using Finset.cons_induction with
    | empty => exact absurd rfl hs_ne.ne_empty
    | cons v₀ s' hv₀ ih =>
      rcases s'.eq_empty_or_nonempty with rfl | hs'_ne
      · obtain ⟨f_b, hf_b, hv₀_fb⟩ := hv_bdry v₀ (Finset.mem_cons_self v₀ ∅)
        refine ⟨f_b, hf_b, ?_⟩
        intro x hx
        rcases Finset.mem_cons.mp hx with rfl | hx'
        · exact hv₀_fb
        · exact absurd hx' (Finset.notMem_empty x)
      · have hs'_tet : s' ⊆ zhTetFinset t :=
          fun x hx => hs_tet (Finset.mem_cons.mpr (Or.inr hx))
        obtain ⟨f', hf', hs'_f'⟩ :=
          ih hs'_tet hs'_ne (fun x hx => hv_bdry x (Finset.mem_cons.mpr (Or.inr hx)))
        let w' : Fin K.n → ℝ := fun i => if i ∈ s' then ((s'.card : ℝ))⁻¹ else 0
        have hcard_pos : (0 : ℝ) < (s'.card : ℝ) := Nat.cast_pos.mpr hs'_ne.card_pos
        have hw'_nonneg : ∀ i : Fin K.n, 0 ≤ w' i := by
          intro i
          dsimp only [w']
          split_ifs
          · exact inv_nonneg.mpr (le_of_lt hcard_pos)
          · exact le_refl 0
        have hw'_sum : ∑ i : Fin K.n, w' i = 1 := by
          dsimp only [w']
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_inv_cancel₀ (ne_of_gt hcard_pos)]
        have hw'_star : w' ∈ K.closedStar v₀ := by
          refine ⟨t, ht, hs_tet (Finset.mem_cons_self v₀ s'), hw'_nonneg, hw'_sum, ?_⟩
          intro i hi
          have hi_s' : i ∉ s' := fun h => hi (hs'_tet h)
          simp [w', hi_s']
        have hw'_bdry : w' ∈ K.bdryCarrier := by
          refine ⟨f', hf', hw'_nonneg, hw'_sum, ?_⟩
          intro i hi
          have hi_s' : i ∉ s' := fun h => hi (hs'_f' h)
          simp [w', hi_s']
        have hStarBdry :=
          ((hK.2.2.2.2.2.2 v₀).2 (hv_bdry v₀ (Finset.mem_cons_self v₀ s'))).2.2
        have hw'_mem : w' ∈ K.closedStar v₀ ∩ K.bdryCarrier := ⟨hw'_star, hw'_bdry⟩
        rw [hStarBdry] at hw'_mem
        obtain ⟨f_b, hf_b, hv₀_fb, hw'_fb⟩ := hw'_mem
        refine ⟨f_b, hf_b, ?_⟩
        intro u hu
        rcases Finset.mem_cons.mp hu with rfl | hu'
        · exact hv₀_fb
        · by_contra hnu
          have h0 : w' u = 0 := hw'_fb.2.2 u hnu
          have hpos : 0 < w' u := by
            simp only [w', hu', ↓reduceIte]
            exact inv_pos.mpr hcard_pos
          linarith
  have hCarr : IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf :=
    cut2epz_carrier_inj_and_bdry_image W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch
  have hBase : IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf :=
    cut2epz_tet_nodup_oriented_faces_and_bdry_iff W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch
  let K' : ZHCombMan3 := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1tpzPi C_ann N₂ ι_surf
  let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K₁.comp π
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let h' : Fin K'.n → ℝ := cut2epzH C_ann h_1 c₁ N₂
  let ψ' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := ψ_1 ∘ π
  let y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ) := y₂_1 ∘ π
  let T_K'_m : Set (Fin K'.n → ℝ) := K'.carrier ∩ π ⁻¹' T_K1_m
  let T_K'_p : Set (Fin K'.n → ℝ) := K'.carrier ∩ π ⁻¹' T_K1_p
  let S_mid_K' : Set (Fin K'.n → ℝ) := K'.carrier ∩ π ⁻¹' S_mid_1
  have hComb : IsFC1CombMan3 K' :=
    cut2epz_interior_and_bdry_links_comb_man3 hFull W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase
  obtain ⟨ι_sph', hι_sph', hFlank_m, hFlank_p, hvMap_bdry, hNotSub_C2, hFullEdge_C2,
      hFullTri_C2, hTwoSided_C2, hh'_C2, hStar_C2_s5, hSph_s5, hSph_disj⟩ :=
    cut2epz_bdry_flanking_and_sd_rel_flag_invariants W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hCarr hBase
  obtain ⟨δ, v_r2', v_r3', hδ_pos, hδ_lt, hDisj_X1_r3, hPreconn_K',
      hCl_Tm, hCl_Tp, hCl_Smid, hDisj_mp, hDisj_mS, hDisj_pS, hBdry_eq,
      hShell, hC2_Smid_vr, hBdry_mem3, hBdry_face3, hImg_Tm, hImg_Tp,
      hCont_ψ', hCont_y2', hψ'_Smid, hy2'_compat, hG', hslab_m, hslab_p,
      hAff_lifts, hGap_C2, hShear, hSph_clearance⟩ :=
    cut2epz_clearance_delta_and_map_transfers W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus
      T_K1_m T_K1_p S_mid_1 g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund sh₁ sh₂ hPrep hRef hStrip hPatch hCarr hBase
  obtain ⟨hOff_avoid, hZero_iff, hGap_Vj⟩ := hSph_clearance ι_sph' hι_sph'
  have hProper := hPrep.1
  have hr2_lo : 3 / 8 < r₂ := hProper.1
  have hr2_r3 : r₂ < r₃ := hProper.2.1
  have hr3_hi : r₃ < 1 / 2 := hProper.2.2.1
  have hc1_lo : 3 / 8 < c₁ := hProper.2.2.2.1
  have hc1_hi : c₁ < 7 / 16 := hProper.2.2.2.2.1
  have hInj_K1 : Set.InjOn ι_K₁ K₁.carrier := hProper.2.2.2.2.2.2.2.1
  have hImg_K1 : ι_K₁ '' K₁.carrier = ι₁_ext '' M₁_ext.carrier := hProper.2.2.2.2.2.2.2.2.1
  have hs2 : s₂ = 1 ∨ s₂ = -1 := hPrep.2.1
  have hMaps_π : Set.MapsTo π K'.carrier K₁.carrier := by
    intro w hw
    rw [← hCarr.2.1]
    exact Set.mem_image_of_mem π hw
  have hInj_ιK' : Set.InjOn ι_K' K'.carrier := by
    change Set.InjOn (⇑ι_K₁ ∘ ⇑π) K'.carrier
    exact hInj_K1.comp hCarr.1 hMaps_π
  have hImg_ιK' : ι_K' '' K'.carrier = ι₁_ext '' M₁_ext.carrier :=
    calc ι_K' '' K'.carrier
        = ι_K₁ '' (π '' K'.carrier) := Set.image_comp ι_K₁ π K'.carrier
      _ = ι_K₁ '' K₁.carrier := congrArg (Set.image ι_K₁) hCarr.2.1
      _ = ι₁_ext '' M₁_ext.carrier := hImg_K1
  have hInj_vMap : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  refine ⟨δ, K', ι_K', T_K'_m, T_K'_p, S_mid_K', h', ψ', y₂', vMap, v_r2', v_r3', ι_sph', ?_⟩
  refine ⟨hr2_lo, hr2_r3, hr3_hi, hc1_lo, hc1_hi, hδ_pos, hδ_lt, hs2,
    hDisj_X1_r3, hComb, hPreconn_K', hInj_ιK', hImg_ιK',
    hCl_Tm, hCl_Tp, hCl_Smid, hDisj_mp, hDisj_mS, hDisj_pS, hBdry_eq,
    hShell, hC2_Smid_vr, hBdry_mem3, hBdry_face3, hFlank_m, hFlank_p,
    hImg_Tm, hImg_Tp, hCont_ψ', hCont_y2', hψ'_Smid, hy2'_compat, hG',
    hslab_m, hslab_p, hAff_lifts, hInj_vMap, hvMap_bdry,
    hNotSub_C2, hFullEdge_C2, hFullTri_C2, hTwoSided_C2, hh'_C2, ?_,
    hShear, hOff_avoid, hZero_iff, ?_, hSph_disj⟩
  · intro t ht hne
    obtain ⟨hd_sph, hd_r3, hh'_lt, hψ'_lin, hh'_sgn, hb_int, hb_bdry⟩ := hStar_C2_s5 t ht hne
    exact ⟨hd_sph, hd_r3, hh'_lt, hGap_C2 t ht hne, hψ'_lin, hh'_sgn, hb_int, hb_bdry⟩
  · intro j
    obtain ⟨hSph_j, hInj_j, hDisj_j, hNotBdry_j, hh'_j, hNotSub_j,
      hFullEdge_j, hFullTri_j, hTwoSided_j, hStar_j⟩ := hSph_s5 j
    refine ⟨hSph_j, hInj_j, hDisj_j, hNotBdry_j, hh'_j, hNotSub_j,
      hFullEdge_j, hFullTri_j, hTwoSided_j, ?_⟩
    intro t ht hne
    obtain ⟨hd_r3, hh'_sgn, hψ'_lin⟩ := hStar_j t ht hne
    exact ⟨hd_r3, hGap_Vj j t ht hne, hh'_sgn, hψ'_lin⟩


theorem cut2epm_iter_bisect_invariants_and_tet_taxonomy : ((∀ (K : ZHCombMan3),
        IsFC1CombMan3 K →
        ∀ t ∈ K.tets, ∀ s : Finset (Fin K.n), s ⊆ zhTetFinset t → s.Nonempty →
          (∀ v ∈ s, ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f) →
          s.card ≤ 3 ∧ ∃ f_b : Finset (Fin K.n), K.isBdryFace f_b ∧ s ⊆ f_b) ∧
      (∀ (K : ZHCombMan3) (a b : Fin K.n) (lam : ℝ),
        IsFC1CombMan3 K →
        a ≠ b →
        (∃ t ∈ K.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) →
        lam ∈ Set.Ioo (0 : ℝ) 1 →
        let K' := fc1iMidBisect K a b
        let π : (Fin (K.n + 1) → ℝ) → (Fin K.n → ℝ) := fun w i =>
          w i.castSucc + w (Fin.last K.n) * (if i = a then 1 - lam else if i = b then lam else 0)
        IsFC1CombMan3 K' ∧
        (∃ σ_inv : (Fin K.n → ℝ) → (Fin (K.n + 1) → ℝ),
          Continuous σ_inv ∧
          Set.MapsTo π K'.carrier K.carrier ∧
          Set.MapsTo σ_inv K.carrier K'.carrier ∧
          (∀ w ∈ K'.carrier, σ_inv (π w) = w) ∧
          (∀ z : Fin K.n → ℝ, π (σ_inv z) = z)) ∧
        (∀ w ∈ K'.carrier, π w ∈ K.bdryCarrier ↔ w ∈ K'.bdryCarrier) ∧
        (∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
           (t' : Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)),
          t' ∈ fc1tBisectTets [t] a b →
          π '' zhSimplexCarrier (K.n + 1) (zhTetFinset t') ⊆
            zhSimplexCarrier K.n (zhTetFinset t)))) →
    ∀ (K' : ZHCombMan3) (C'₂ : Finset (Fin K'.n)) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ),
      IsFC1CombMan3 K' →
      0 < δ →
      (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ C'₂)) →
      (∀ u ∈ C'₂, h' u = c₁) →
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
        (∀ b ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' b - c₁|) ∧
        ((∀ b ∈ zhTetFinset t \ C'₂, h' b < c₁) ∨ (∀ b ∈ zhTetFinset t \ C'₂, c₁ < h' b)) ∧
        (∃ b_int ∈ (zhTetFinset t \ C'₂) \ cut2epmBdryVerts K', True) ∧
        (∀ b ∈ (zhTetFinset t \ C'₂) ∩ cut2epmBdryVerts K',
          ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ (zhTetFinset t ∩ C'₂) ∪ {b} ⊆ f_b)) →
      IsCut2EPMBisectSpec K' C'₂ h' c₁ δ :=
by
  rintro ⟨_hFull, hBisStep⟩ K' C'₂ h' c₁ δ hFC1 hδ hNotSub hh'_C2 hStar
  let m_len := (cut2epmCrossEdges K' C'₂).length
  let r₁ := (cut2epmBdryCrossEdges K' C'₂).length
  let e_fn := cut2epmCrossFn K' C'₂
  let lam_fn := cut2epmLamFn K' C'₂ h' c₁ δ
  let K_bis := cut2epmBisMan K' C'₂
  let π_tot := cut2epmPiTot K' C'₂ h' c₁ δ
  let C'₂_bis := cut2epmC2Bis K' C'₂
  let V_off := cut2epmVOff K' C'₂
  let V_lid := cut2epmVLid K' C'₂
  let T_ext_raw := cut2epmExtTetsRaw K' C'₂
  let subTets := fun t => fc1tIterTets m_len [t] e_fn

  
  have hMemBdryEdges : ∀ p : Fin K'.n × Fin K'.n,
      p ∈ cut2epmBdryCrossEdges K' C'₂ ↔
        p.1 ∈ C'₂ ∧ p.2 ∉ C'₂ ∧ p.2 ∈ cut2epmBdryVerts K' ∧
        ∃ t ∈ K'.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t := by
    rintro ⟨u, b⟩
    simp only [cut2epmBdryCrossEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨b', hb', u', hu', rfl, rfl⟩
      exact ⟨hu'.1, hb'.1, hb'.2, hu'.2⟩
    · rintro ⟨huC, hbnC, hbB, hex⟩
      exact ⟨b, ⟨hbnC, hbB⟩, u, ⟨huC, hex⟩, rfl, rfl⟩

  have hMemIntEdges : ∀ p : Fin K'.n × Fin K'.n,
      p ∈ cut2epmIntCrossEdges K' C'₂ ↔
        p.1 ∈ C'₂ ∧ p.2 ∉ C'₂ ∧ p.2 ∉ cut2epmBdryVerts K' ∧
        ∃ t ∈ K'.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t := by
    rintro ⟨u, b⟩
    simp only [cut2epmIntCrossEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨b', hb', u', hu', rfl, rfl⟩
      exact ⟨hu'.1, hb'.1, hb'.2, hu'.2⟩
    · rintro ⟨huC, hbnC, hbnB, hex⟩
      exact ⟨b, ⟨hbnC, hbnB⟩, u, ⟨huC, hex⟩, rfl, rfl⟩

  have hMemCrossEdges : ∀ p : Fin K'.n × Fin K'.n,
      p ∈ cut2epmCrossEdges K' C'₂ ↔
        p.1 ∈ C'₂ ∧ p.2 ∉ C'₂ ∧ ∃ t ∈ K'.tets, p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t := by
    intro p
    unfold cut2epmCrossEdges
    rw [List.mem_append, hMemBdryEdges, hMemIntEdges]
    constructor
    · rintro (h1 | h2)
      · exact ⟨h1.1, h1.2.1, h1.2.2.2⟩
      · exact ⟨h2.1, h2.2.1, h2.2.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hb : p.2 ∈ cut2epmBdryVerts K'
      · exact Or.inl ⟨h1, h2, hb, h3⟩
      · exact Or.inr ⟨h1, h2, hb, h3⟩

  have hNodupStage : ∀ (P : Fin K'.n → Bool) (Q : Fin K'.n → Fin K'.n → Bool),
      (((List.finRange K'.n).filter P).flatMap (fun b =>
        ((List.finRange K'.n).filter (Q b)).map (fun u => (u, b)))).Nodup := by
    intro P Q
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => ((List.nodup_finRange K'.n).filter (Q b)).map
      (fun u₁ u₂ h => (Prod.mk.inj h).1), ?_⟩
    refine (((List.nodup_finRange K'.n).filter P).imp ?_)
    intro b₁ b₂ hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).2.symm

  have hNodupCross : (cut2epmCrossEdges K' C'₂).Nodup := by
    unfold cut2epmCrossEdges
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · unfold cut2epmBdryCrossEdges; exact hNodupStage _ _
    · unfold cut2epmIntCrossEdges; exact hNodupStage _ _
    · intro p hp1 q hq2 hEq
      subst hEq
      exact ((hMemIntEdges p).mp hq2).2.2.1 ((hMemBdryEdges p).mp hp1).2.2.1

  have hCrossProps : ∀ j : Fin m_len,
      (e_fn j).1 ∈ C'₂ ∧ (e_fn j).2 ∉ C'₂ ∧ (e_fn j).1 ≠ (e_fn j).2 ∧
      (∃ t ∈ K'.tets, (e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) ∧
      lam_fn j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    have hmem : e_fn j ∈ cut2epmCrossEdges K' C'₂ := List.getElem_mem j.isLt
    obtain ⟨huC, hbnC, t, ht, hu_t, hb_t⟩ := (hMemCrossEdges (e_fn j)).mp hmem
    have hne_ub : (e_fn j).1 ≠ (e_fn j).2 := fun hEq => hbnC (hEq ▸ huC)
    have ht_ne : (zhTetFinset t ∩ C'₂).Nonempty := ⟨(e_fn j).1, Finset.mem_inter.mpr ⟨hu_t, huC⟩⟩
    have hb_sd : (e_fn j).2 ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hb_t, hbnC⟩
    have h3δ : 3 * δ ≤ |h' (e_fn j).2 - c₁| := (hStar t ht ht_ne).1 (e_fn j).2 hb_sd
    have hden_pos : 0 < |h' (e_fn j).2 - c₁| := by linarith
    refine ⟨huC, hbnC, hne_ub, ⟨t, ht, hu_t, hb_t⟩, ?_⟩
    dsimp only [lam_fn, cut2epmLamFn]
    exact ⟨div_pos hδ hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

  
  have hTetMap : ∀ {m₁ m₂ : ℕ} (g : Fin m₁ → Fin m₂)
      (σ : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (fc1iMapTet4 g σ) = (zhTetFinset σ).image g := by
    intro m₁ m₂ g σ
    simp [zhTetFinset, fc1iMapTet4, Finset.image_insert, Finset.image_singleton]

  have hBisectFlatMap : ∀ {n : ℕ} {α : Type} (L : List α)
      (f : α → List (Fin n × Fin n × Fin n × Fin n)) (a b : Fin n),
      fc1tBisectTets (L.flatMap f) a b = L.flatMap (fun x => fc1tBisectTets (f x) a b) := by
    intro n α L f a b
    unfold fc1tBisectTets
    rw [List.flatMap_assoc]

  have hBisectAnc : ∀ {n : ℕ} {a b : Fin n} (_hab : a ≠ b)
      (τ : Fin n × Fin n × Fin n × Fin n)
      (τ' : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)),
      τ' ∈ fc1tBisectTets [τ] a b →
      (∀ i : Fin n, i.castSucc ∈ zhTetFinset τ' → i ∈ zhTetFinset τ) ∧
      (Fin.last n ∈ zhTetFinset τ' → a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ) ∧
      ¬ (a.castSucc ∈ zhTetFinset τ' ∧ b.castSucc ∈ zhTetFinset τ') := by
    intro n a b _hab τ τ' hτ'
    unfold fc1tBisectTets at hτ'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hτ'
    by_cases h : a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ
    · simp only [h, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ'
      rcases hτ' with rfl | rfl <;> rw [hTetMap]
      · refine ⟨?_, fun _ => h, ?_⟩
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨y, hy, hy_eq⟩
          unfold fc1iRepVert at hy_eq
          by_cases hyb : y = b
          · simp only [hyb, ↓reduceIte] at hy_eq; exact absurd hy_eq.symm (Fin.castSucc_ne_last i)
          · simp only [hyb, ↓reduceIte] at hy_eq; rwa [← Fin.castSucc_injective n hy_eq]
        · rintro ⟨_, hb_in⟩
          rcases Finset.mem_image.mp hb_in with ⟨y, _, hy_eq⟩
          unfold fc1iRepVert at hy_eq
          by_cases hyb : y = b
          · simp only [hyb, ↓reduceIte] at hy_eq; exact Fin.castSucc_ne_last b hy_eq.symm
          · simp only [hyb, ↓reduceIte] at hy_eq; exact hyb (Fin.castSucc_injective n hy_eq)
      · refine ⟨?_, fun _ => h, ?_⟩
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨y, hy, hy_eq⟩
          unfold fc1iRepVert at hy_eq
          by_cases hya : y = a
          · simp only [hya, ↓reduceIte] at hy_eq; exact absurd hy_eq.symm (Fin.castSucc_ne_last i)
          · simp only [hya, ↓reduceIte] at hy_eq; rwa [← Fin.castSucc_injective n hy_eq]
        · rintro ⟨ha_in, _⟩
          rcases Finset.mem_image.mp ha_in with ⟨y, _, hy_eq⟩
          unfold fc1iRepVert at hy_eq
          by_cases hya : y = a
          · simp only [hya, ↓reduceIte] at hy_eq; exact Fin.castSucc_ne_last a hy_eq.symm
          · simp only [hya, ↓reduceIte] at hy_eq; exact hya (Fin.castSucc_injective n hy_eq)
    · simp only [h, ↓reduceIte, List.mem_singleton] at hτ'
      subst hτ'; rw [hTetMap]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_image.mp hi with ⟨y, hy, hy_eq⟩
        rwa [← Fin.castSucc_injective n hy_eq]
      · intro hlast
        rcases Finset.mem_image.mp hlast with ⟨y, _, hy_eq⟩
        exact absurd hy_eq (Fin.castSucc_ne_last y)
      · rintro ⟨ha_in, hb_in⟩
        rcases Finset.mem_image.mp ha_in with ⟨y₁, hy₁, heq₁⟩
        rcases Finset.mem_image.mp hb_in with ⟨y₂, hy₂, heq₂⟩
        exact h ⟨Fin.castSucc_injective n heq₁ ▸ hy₁, Fin.castSucc_injective n heq₂ ▸ hy₂⟩

  have hBisectPersist : ∀ {n : ℕ} {a b : Fin n} (hab : a ≠ b)
      (τ : Fin n × Fin n × Fin n × Fin n) (x y : Fin n),
      x ∈ zhTetFinset τ → y ∈ zhTetFinset τ → (x, y) ≠ (a, b) → (x, y) ≠ (b, a) →
      ∃ τ' ∈ fc1tBisectTets [τ] a b,
        x.castSucc ∈ zhTetFinset τ' ∧ y.castSucc ∈ zhTetFinset τ' := by
    intro n a b hab τ x y hx hy hne1 hne2
    unfold fc1tBisectTets
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ
    · simp only [h, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hxb : x ≠ b ∧ y ≠ b
      · refine ⟨fc1iMapTet4 (fc1iRepVert b) τ, Or.inl rfl, ?_, ?_⟩ <;> rw [hTetMap]
        · exact Finset.mem_image.mpr ⟨x, hx, by simp [fc1iRepVert, hxb.1]⟩
        · exact Finset.mem_image.mpr ⟨y, hy, by simp [fc1iRepVert, hxb.2]⟩
      · have hxa : x ≠ a ∧ y ≠ a := by
          by_cases hx_eq : x = b
          · subst hx_eq
            exact ⟨hab.symm, fun hya => hne2 (Prod.ext rfl hya)⟩
          · have hy_eq : y = b := by
              by_cases hyb : y = b
              · exact hyb
              · exact absurd ⟨hx_eq, hyb⟩ hxb
            subst hy_eq
            exact ⟨fun hxa' => hne1 (Prod.ext hxa' rfl), hab.symm⟩
        refine ⟨fc1iMapTet4 (fc1iRepVert a) τ, Or.inr rfl, ?_, ?_⟩ <;> rw [hTetMap]
        · exact Finset.mem_image.mpr ⟨x, hx, by simp [fc1iRepVert, hxa.1]⟩
        · exact Finset.mem_image.mpr ⟨y, hy, by simp [fc1iRepVert, hxa.2]⟩
    · simp only [h, ↓reduceIte, List.mem_singleton]
      exact ⟨fc1iMapTet4 Fin.castSucc τ, rfl, by rw [hTetMap]; exact Finset.mem_image_of_mem _ hx,
        by rw [hTetMap]; exact Finset.mem_image_of_mem _ hy⟩

  have hBisectKeepVert : ∀ {n : ℕ} {a b : Fin n}
      (τ : Fin n × Fin n × Fin n × Fin n) (x : Fin n),
      x ∈ zhTetFinset τ → x ≠ a → x ≠ b →
      ∀ τ' ∈ fc1tBisectTets [τ] a b, x.castSucc ∈ zhTetFinset τ' := by
    intro n a b τ x hx hxa hxb τ' hτ'
    unfold fc1tBisectTets at hτ'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hτ'
    by_cases h : a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ
    · simp only [h, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ'
      rcases hτ' with rfl | rfl <;> rw [hTetMap]
      · exact Finset.mem_image.mpr ⟨x, hx, by simp [fc1iRepVert, hxb]⟩
      · exact Finset.mem_image.mpr ⟨x, hx, by simp [fc1iRepVert, hxa]⟩
    · simp only [h, ↓reduceIte, List.mem_singleton] at hτ'
      subst hτ'; rw [hTetMap]; exact Finset.mem_image_of_mem _ hx

  have hBisectSimplexSurj : ∀ {n : ℕ} {a b : Fin n} (hab : a ≠ b) {lam : ℝ}
      (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
      (τ : Fin n × Fin n × Fin n × Fin n) (z : Fin n → ℝ),
      z ∈ zhSimplexCarrier n (zhTetFinset τ) →
      let π : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun w i =>
        w i.castSucc + w (Fin.last n) * (if i = a then 1 - lam else if i = b then lam else 0)
      ∃ τ' ∈ fc1tBisectTets [τ] a b,
        ∃ w ∈ zhSimplexCarrier (n + 1) (zhTetFinset τ'), π w = z := by
    intro n a b hab lam hlam τ z hz π
    have hlam0 : 0 < lam := hlam.1
    have h1lam0 : 0 < 1 - lam := sub_pos.mpr hlam.2
    unfold fc1tBisectTets
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ
    · simp only [h, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      let θ : ℝ := min (z a / (1 - lam)) (z b / lam)
      have hθ0 : 0 ≤ θ := le_min (div_nonneg (hz.1 a) (le_of_lt h1lam0))
        (div_nonneg (hz.1 b) (le_of_lt hlam0))
      have hθa : θ * (1 - lam) ≤ z a := (le_div_iff₀ h1lam0).mp (min_le_left _ _)
      have hθb : θ * lam ≤ z b := (le_div_iff₀ hlam0).mp (min_le_right _ _)
      let w : Fin (n + 1) → ℝ := Fin.lastCases θ
        (fun i => z i - θ * (if i = a then 1 - lam else if i = b then lam else 0))
      have hw_nonneg : ∀ k : Fin (n + 1), 0 ≤ w k := by
        refine Fin.lastCases ?_ (fun i => ?_)
        · simpa [w] using hθ0
        · simp only [w, Fin.lastCases_castSucc]
          by_cases hia : i = a
          · subst hia; simp only [↓reduceIte]; linarith
          · by_cases hib : i = b
            · subst hib; simp only [hia, ↓reduceIte]; linarith
            · simp only [hia, hib, ↓reduceIte, mul_zero, sub_zero]; exact hz.1 i
      have hπw : π w = z := by
        funext i
        simp only [π, w, Fin.lastCases_castSucc, Fin.lastCases_last]
        ring
      have hsum_ite : (∑ i : Fin n, (if i = a then 1 - lam else if i = b then lam else 0)) = 1 := by
        have hsplit : ∀ i : Fin n,
            (if i = a then 1 - lam else if i = b then lam else 0) =
              (if i = a then 1 - lam else 0) + (if i = b then lam else 0) := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [hab]
          · by_cases hib : i = b
            · subst hib; simp [hia]
            · simp [hia, hib]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      have hw_sum : ∑ k : Fin (n + 1), w k = 1 := by
        have hsum_π : ∑ i : Fin n, π w i = ∑ k : Fin (n + 1), w k := by
          simp only [π, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ite, mul_one]
          exact (Fin.sum_univ_castSucc w).symm
        rw [← hsum_π, hπw, hz.2.1]
      rcases le_total (z a / (1 - lam)) (z b / lam) with hle_ab | hle_ba
      · have hθ_eq : θ = z a / (1 - lam) := min_eq_left hle_ab
        refine ⟨fc1iMapTet4 (fc1iRepVert a) τ, Or.inr rfl, w, ⟨hw_nonneg, hw_sum, ?_⟩, hπw⟩
        refine Fin.lastCases ?_ (fun i hi_not => ?_)
        · intro hlast_not
          exfalso; apply hlast_not; rw [hTetMap]
          exact Finset.mem_image.mpr ⟨a, h.1, by simp [fc1iRepVert]⟩
        · simp only [w, Fin.lastCases_castSucc]
          by_cases hia : i = a
          · subst hia; simp only [↓reduceIte, hθ_eq, div_mul_cancel₀ _ (ne_of_gt h1lam0), sub_self]
          · have hi_not_τ : i ∉ zhTetFinset τ := by
              intro hi_τ; apply hi_not; rw [hTetMap]
              exact Finset.mem_image.mpr ⟨i, hi_τ, by simp [fc1iRepVert, hia]⟩
            have hib : i ≠ b := fun hib' => hi_not_τ (hib' ▸ h.2)
            simp only [hia, hib, ↓reduceIte, mul_zero, sub_zero]
            exact hz.2.2 i hi_not_τ
      · have hθ_eq : θ = z b / lam := min_eq_right hle_ba
        refine ⟨fc1iMapTet4 (fc1iRepVert b) τ, Or.inl rfl, w, ⟨hw_nonneg, hw_sum, ?_⟩, hπw⟩
        refine Fin.lastCases ?_ (fun i hi_not => ?_)
        · intro hlast_not
          exfalso; apply hlast_not; rw [hTetMap]
          exact Finset.mem_image.mpr ⟨b, h.2, by simp [fc1iRepVert]⟩
        · simp only [w, Fin.lastCases_castSucc]
          by_cases hib : i = b
          · subst hib
            simp only [hab.symm, ↓reduceIte, hθ_eq, div_mul_cancel₀ _ (ne_of_gt hlam0), sub_self]
          · have hi_not_τ : i ∉ zhTetFinset τ := by
              intro hi_τ; apply hi_not; rw [hTetMap]
              exact Finset.mem_image.mpr ⟨i, hi_τ, by simp [fc1iRepVert, hib]⟩
            have hia : i ≠ a := fun hia' => hi_not_τ (hia' ▸ h.1)
            simp only [hia, hib, ↓reduceIte, mul_zero, sub_zero]
            exact hz.2.2 i hi_not_τ
    · simp only [h, ↓reduceIte, List.mem_singleton]
      let w : Fin (n + 1) → ℝ := Fin.lastCases 0 z
      refine ⟨fc1iMapTet4 Fin.castSucc τ, rfl, w, ⟨?_, ?_, ?_⟩, ?_⟩
      · refine Fin.lastCases (by simp [w]) (fun i => by simpa [w] using hz.1 i)
      · rw [Fin.sum_univ_castSucc]; simp [w, hz.2.1]
      · refine Fin.lastCases (fun _ => by simp [w]) (fun i hi_not => ?_)
        simp only [w, Fin.lastCases_castSucc]
        refine hz.2.2 i (fun hi_τ => hi_not ?_)
        rw [hTetMap]; exact Finset.mem_image_of_mem _ hi_τ
      · funext i; simp [π, w]

  
  let e_pref : ∀ (r : ℕ), r ≤ m_len → Fin r → Fin K'.n × Fin K'.n :=
    fun r hr s => e_fn ⟨s.val, lt_of_lt_of_le s.isLt hr⟩
  let lam_pref : ∀ (r : ℕ), r ≤ m_len → Fin r → ℝ :=
    fun r hr s => lam_fn ⟨s.val, lt_of_lt_of_le s.isLt hr⟩
  let π_pref : ∀ (r : ℕ), r ≤ m_len → (Fin (K'.n + r) → ℝ) → (Fin K'.n → ℝ) :=
    fun r hr w i =>
      w (fc1tCast0 i) +
      ∑ s : Fin r,
        w (fc1tMidVert K'.n s) *
          (if i = (e_pref r hr s).1 then 1 - lam_pref r hr s
           else if i = (e_pref r hr s).2 then lam_pref r hr s
           else 0)

  have hCast0_inj : ∀ {r : ℕ}, Function.Injective (fc1tCast0 : Fin K'.n → Fin (K'.n + r)) := by
    intro r x y hxy
    have hv := congrArg Fin.val hxy
    exact Fin.ext hv

  have hMid_inj : ∀ {r : ℕ}, Function.Injective (fc1tMidVert K'.n : Fin r → Fin (K'.n + r)) := by
    intro r s₁ s₂ hs
    have hv := congrArg Fin.val hs
    dsimp only [fc1tMidVert] at hv
    exact Fin.ext (by omega)

  have hCast0_ne_mid : ∀ {r : ℕ} (x : Fin K'.n) (s : Fin r),
      (fc1tCast0 x : Fin (K'.n + r)) ≠ fc1tMidVert K'.n s := by
    intro r x s hEq
    have hv := congrArg Fin.val hEq
    have hx := x.isLt
    dsimp only [fc1tCast0, fc1tMidVert] at hv
    omega

  have hPrefInd : ∀ (r : ℕ) (hr : r ≤ m_len),
      let K_r := fc1tIterMan K' r (e_pref r hr)
      let sub_r := fun t => fc1tIterTets r [t] (e_pref r hr)
      let π_r := π_pref r hr
      IsFC1CombMan3 K_r ∧
      (∃ σ_r : (Fin K'.n → ℝ) → (Fin (K'.n + r) → ℝ),
        Continuous σ_r ∧
        Set.MapsTo π_r K_r.carrier K'.carrier ∧
        Set.MapsTo σ_r K'.carrier K_r.carrier ∧
        (∀ w ∈ K_r.carrier, σ_r (π_r w) = w) ∧
        (∀ z : Fin K'.n → ℝ, π_r (σ_r z) = z)) ∧
      (∀ w ∈ K_r.carrier, π_r w ∈ K'.bdryCarrier ↔ w ∈ K_r.bdryCarrier) ∧
      K_r.tets = K'.tets.flatMap sub_r ∧
      (∀ t ∈ K'.tets,
        (⋃ τ ∈ (sub_r t).toFinset, π_r '' zhSimplexCarrier (K'.n + r) (zhTetFinset τ)) =
          zhSimplexCarrier K'.n (zhTetFinset t)) ∧
      (∀ t ∈ K'.tets, Disjoint (zhTetFinset t) C'₂ →
        sub_r t = [fc1iMapTet4 fc1tCast0 t]) ∧
      (∀ t, ∀ τ ∈ sub_r t,
        (∀ x : Fin K'.n, fc1tCast0 x ∈ zhTetFinset τ → x ∈ zhTetFinset t) ∧
        (∀ s : Fin r, fc1tMidVert K'.n s ∈ zhTetFinset τ →
          (e_pref r hr s).1 ∈ zhTetFinset t ∧ (e_pref r hr s).2 ∈ zhTetFinset t)) ∧
      (∀ s : Fin r, ∀ τ ∈ K_r.tets,
        ¬ (fc1tCast0 (e_pref r hr s).1 ∈ zhTetFinset τ ∧
           fc1tCast0 (e_pref r hr s).2 ∈ zhTetFinset τ)) ∧
      (∀ t, ∀ x ∈ zhTetFinset t, ∀ y ∈ zhTetFinset t,
        (∀ s : Fin r, e_pref r hr s ≠ (x, y) ∧ e_pref r hr s ≠ (y, x)) →
        ∃ τ ∈ sub_r t, fc1tCast0 x ∈ zhTetFinset τ ∧ fc1tCast0 y ∈ zhTetFinset τ) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hπ0 : π_pref 0 hr = id := by
        funext w i
        simp only [π_pref, Finset.univ_eq_empty, Finset.sum_empty, add_zero, id_eq]
        rfl
      refine ⟨hFC1, ⟨id, continuous_id, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hπ0]; exact fun _ hw => hw
      · exact fun _ hw => hw
      · rw [hπ0]; intro _ _; rfl
      · rw [hπ0]; intro _; rfl
      · rw [hπ0]; intro _ _; exact Iff.rfl
      · change K'.tets = K'.tets.flatMap (fun t => [t])
        induction K'.tets with
        | nil => rfl
        | cons hd tl ih => exact congrArg (hd :: ·) ih
      · intro t _
        dsimp only [fc1tIterTets]
        rw [hπ0]
        simp
      · intro t _ _; rfl
      · intro t τ hτ
        dsimp only [fc1tIterTets] at hτ
        rw [List.mem_singleton] at hτ; subst hτ
        exact ⟨fun x hx => hx, fun s => Fin.elim0 s⟩
      · intro s; exact Fin.elim0 s
      · intro t x hx y hy _
        exact ⟨t, List.mem_singleton.mpr rfl, hx, hy⟩
    | succ r ih =>
      intro hr1
      have hr : r ≤ m_len := Nat.le_of_succ_le hr1
      obtain ⟨hFC1_r, ⟨σ_r, hCont_σr, hMaps_πr, hMaps_σr, hLeft_r, hRight_r⟩,
        hBdry_r, hFlat_r, hCov_r, hDisjSub_r, hAnc_r, hElim_r, hPers_r⟩ := ih hr
      let j_cur : Fin m_len := ⟨r, hr1⟩
      let u_r : Fin K'.n := (e_fn j_cur).1
      let b_r : Fin K'.n := (e_fn j_cur).2
      let lam_r : ℝ := lam_fn j_cur
      obtain ⟨hu_C2, hb_nC2, hub_ne, ⟨t_wit, ht_wit, hu_wit, hb_wit⟩, hlam_r⟩ := hCrossProps j_cur
      let K_r := fc1tIterMan K' r (e_pref r hr)
      let a_r : Fin (K'.n + r) := fc1tCast0 u_r
      let d_r : Fin (K'.n + r) := fc1tCast0 b_r
      have had_ne : a_r ≠ d_r := fun hEq => hub_ne (hCast0_inj hEq)
      have hAdj_r : ∃ τ ∈ K_r.tets, a_r ∈ zhTetFinset τ ∧ d_r ∈ zhTetFinset τ := by
        have hNotBefore : ∀ s : Fin r, e_pref r hr s ≠ (u_r, b_r) ∧ e_pref r hr s ≠ (b_r, u_r) := by
          intro s
          refine ⟨?_, ?_⟩
          · intro hEq
            have hIdx := (List.Nodup.getElem_inj_iff hNodupCross).mp hEq
            exact Nat.ne_of_lt s.isLt hIdx
          · intro hEq
            have hb_in_C2 : b_r ∈ C'₂ := by
              have h1 : (e_pref r hr s).1 ∈ C'₂ :=
                (hCrossProps ⟨s.val, lt_of_lt_of_le s.isLt hr⟩).1
              rwa [hEq] at h1
            exact hb_nC2 hb_in_C2
        obtain ⟨τ, hτ_sub, ha_τ, hd_τ⟩ := hPers_r t_wit u_r hu_wit b_r hb_wit hNotBefore
        refine ⟨τ, ?_, ha_τ, hd_τ⟩
        rw [hFlat_r]
        exact List.mem_flatMap.mpr ⟨t_wit, ht_wit, hτ_sub⟩
      obtain ⟨hFC1_step, ⟨σ_step, hCont_step, hMaps_πstep, hMaps_σstep, hLeft_step, hRight_step⟩,
        hBdry_step, hSimp_step⟩ := hBisStep K_r a_r d_r lam_r hFC1_r had_ne hAdj_r hlam_r
      let π_step : (Fin (K'.n + (r + 1)) → ℝ) → (Fin (K'.n + r) → ℝ) := fun w k =>
        w k.castSucc + w (Fin.last (K'.n + r)) * (if k = a_r then 1 - lam_r else if k = d_r then lam_r else 0)
      have hK_eq : fc1tIterMan K' (r + 1) (e_pref (r + 1) hr1) = fc1iMidBisect K_r a_r d_r := rfl
      have hSub_eq : ∀ L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          fc1tIterTets (r + 1) L (e_pref (r + 1) hr1) =
            fc1tBisectTets (fc1tIterTets r L (e_pref r hr)) a_r d_r := fun _ => rfl
      have hCast_cs : ∀ x : Fin K'.n,
          (fc1tCast0 x : Fin (K'.n + r)).castSucc = (fc1tCast0 x : Fin (K'.n + (r + 1))) :=
        fun _ => Fin.ext rfl
      have hMid_cs : ∀ s : Fin r,
          (fc1tMidVert K'.n s : Fin (K'.n + r)).castSucc = fc1tMidVert K'.n s.castSucc :=
        fun _ => Fin.ext rfl
      have hLast_mid : (Fin.last (K'.n + r) : Fin (K'.n + (r + 1))) = fc1tMidVert K'.n (Fin.last r) :=
        Fin.ext rfl
      have hπ_comp : ∀ w : Fin (K'.n + (r + 1)) → ℝ,
          π_pref r hr (π_step w) = π_pref (r + 1) hr1 w := by
        intro w
        funext i
        dsimp only [π_pref]
        rw [Fin.sum_univ_castSucc]
        have h1 : π_step w (fc1tCast0 i) =
            w (fc1tCast0 i) + w (fc1tMidVert K'.n (Fin.last r)) *
              (if i = u_r then 1 - lam_r else if i = b_r then lam_r else 0) := by
          dsimp only [π_step]
          rw [hCast_cs, hLast_mid]
          have hia : (fc1tCast0 i = a_r) ↔ (i = u_r) := hCast0_inj.eq_iff
          have hid : (fc1tCast0 i = d_r) ↔ (i = b_r) := hCast0_inj.eq_iff
          simp only [hia, hid]
        have h2 : ∀ s : Fin r, π_step w (fc1tMidVert K'.n s) = w (fc1tMidVert K'.n s.castSucc) := by
          intro s
          dsimp only [π_step]
          have hne_a : fc1tMidVert K'.n s ≠ a_r := (hCast0_ne_mid u_r s).symm
          have hne_d : fc1tMidVert K'.n s ≠ d_r := (hCast0_ne_mid b_r s).symm
          simp only [hne_a, hne_d, ↓reduceIte, mul_zero, add_zero, hMid_cs]
        rw [h1]
        simp_rw [h2]
        have he_last : e_pref (r + 1) hr1 (Fin.last r) = (u_r, b_r) := rfl
        have hlam_last : lam_pref (r + 1) hr1 (Fin.last r) = lam_r := rfl
        have he_cs : ∀ s : Fin r, e_pref (r + 1) hr1 s.castSucc = e_pref r hr s := fun _ => rfl
        have hlam_cs : ∀ s : Fin r, lam_pref (r + 1) hr1 s.castSucc = lam_pref r hr s := fun _ => rfl
        simp_rw [he_cs, hlam_cs]
        rw [he_last, hlam_last]
        abel
      refine ⟨hFC1_step, ⟨σ_step ∘ σ_r, hCont_step.comp hCont_σr, ?_, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rw [← hπ_comp w]
        exact hMaps_πr (hMaps_πstep hw)
      · intro z hz
        exact hMaps_σstep (hMaps_σr hz)
      · intro w hw
        dsimp only [Function.comp_apply]
        rw [← hπ_comp w, hLeft_r _ (hMaps_πstep hw)]
        exact hLeft_step w hw
      · intro z
        dsimp only [Function.comp_apply]
        rw [← hπ_comp]
        have hstep_z : π_step (σ_step (σ_r z)) = σ_r z := hRight_step (σ_r z)
        rw [hstep_z, hRight_r]
      · intro w hw
        rw [← hπ_comp w, hBdry_r _ (hMaps_πstep hw)]
        exact hBdry_step w hw
      · change fc1tBisectTets (fc1tIterMan K' r (e_pref r hr)).tets a_r d_r =
          K'.tets.flatMap (fun t => fc1tIterTets (r + 1) [t] (e_pref (r + 1) hr1))
        rw [hFlat_r, hBisectFlatMap]
        rfl
      · intro t ht
        apply Set.Subset.antisymm
        · intro z hz
          simp only [Set.mem_iUnion, List.mem_toFinset, Set.mem_image] at hz
          rcases hz with ⟨τ', hτ'_sub, w, hw, rfl⟩
          rw [hSub_eq] at hτ'_sub
          unfold fc1tBisectTets at hτ'_sub
          rcases List.mem_flatMap.mp hτ'_sub with ⟨τ, hτ_sub, hτ'_in⟩
          have hτ'_single : τ' ∈ fc1tBisectTets [τ] a_r d_r := by
            unfold fc1tBisectTets; simpa using hτ'_in
          have hπstep_mem : π_step w ∈ zhSimplexCarrier (K'.n + r) (zhTetFinset τ) :=
            hSimp_step τ τ' hτ'_single ⟨w, hw, rfl⟩
          rw [← hπ_comp w, ← hCov_r t ht]
          simp only [Set.mem_iUnion, List.mem_toFinset]
          exact ⟨τ, hτ_sub, ⟨π_step w, hπstep_mem, rfl⟩⟩
        · intro z hz
          rw [← hCov_r t ht] at hz
          simp only [Set.mem_iUnion, List.mem_toFinset, Set.mem_image] at hz ⊢
          rcases hz with ⟨τ, hτ_sub, y, hy, rfl⟩
          obtain ⟨τ', hτ'_in, w, hw, hπw⟩ := hBisectSimplexSurj had_ne hlam_r τ y hy
          have hτ'_sub : τ' ∈ fc1tIterTets (r + 1) [t] (e_pref (r + 1) hr1) := by
            rw [hSub_eq]; unfold fc1tBisectTets
            exact List.mem_flatMap.mpr ⟨τ, hτ_sub, by unfold fc1tBisectTets at hτ'_in; simpa using hτ'_in⟩
          have hπw' : π_step w = y := hπw
          refine ⟨τ', hτ'_sub, w, hw, ?_⟩
          rw [← hπ_comp w, hπw']
      · intro t ht hDisj
        have hDisj' : fc1tIterTets r [t] (e_pref r hr) = [fc1iMapTet4 fc1tCast0 t] :=
          hDisjSub_r t ht hDisj
        dsimp only
        rw [hSub_eq, hDisj']
        unfold fc1tBisectTets
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hNotIn : ¬ (a_r ∈ zhTetFinset (fc1iMapTet4 fc1tCast0 t) ∧
            d_r ∈ zhTetFinset (fc1iMapTet4 fc1tCast0 t)) := by
          rintro ⟨ha_in, _⟩
          rw [hTetMap] at ha_in
          rcases Finset.mem_image.mp ha_in with ⟨y, hy, hy_eq⟩
          have hy_u : y = u_r := hCast0_inj hy_eq
          exact Finset.disjoint_left.mp hDisj hy (hy_u ▸ hu_C2)
        simp only [hNotIn, ↓reduceIte]
        rcases t with ⟨v₀, v₁, v₂, v₃⟩
        rfl
      · intro t τ' hτ'
        dsimp only at hτ'
        rw [hSub_eq] at hτ'
        unfold fc1tBisectTets at hτ'
        rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ_sub, hτ'_in⟩
        have hτ'_single : τ' ∈ fc1tBisectTets [τ] a_r d_r := by
          unfold fc1tBisectTets; simpa using hτ'_in
        obtain ⟨hA_cast, hA_last, _⟩ := hBisectAnc had_ne τ τ' hτ'_single
        obtain ⟨hIH_cast, hIH_mid⟩ := hAnc_r t τ hτ_sub
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [← hCast_cs x] at hx
          exact hIH_cast x (hA_cast _ hx)
        · refine Fin.lastCases ?_ (fun s hs => ?_)
          · intro hlast
            rw [← hLast_mid] at hlast
            obtain ⟨ha_τ, hd_τ⟩ := hA_last hlast
            exact ⟨hIH_cast u_r ha_τ, hIH_cast b_r hd_τ⟩
          · rw [← hMid_cs s] at hs
            exact hIH_mid s (hA_cast _ hs)
      · refine Fin.lastCases ?_ (fun s τ' hτ' => ?_)
        · intro τ' hτ'
          dsimp only [fc1tIterMan] at hτ'
          rw [hSub_eq] at hτ'
          unfold fc1tBisectTets at hτ'
          rcases List.mem_flatMap.mp hτ' with ⟨τ, _, hτ'_in⟩
          have hτ'_single : τ' ∈ fc1tBisectTets [τ] a_r d_r := by
            unfold fc1tBisectTets; simpa using hτ'_in
          have hNo := (hBisectAnc had_ne τ τ' hτ'_single).2.2
          rwa [hCast_cs u_r, hCast_cs b_r] at hNo
        · dsimp only [fc1tIterMan] at hτ'
          rw [hSub_eq] at hτ'
          unfold fc1tBisectTets at hτ'
          rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ_mem, hτ'_in⟩
          have hτ'_single : τ' ∈ fc1tBisectTets [τ] a_r d_r := by
            unfold fc1tBisectTets; simpa using hτ'_in
          obtain ⟨hA_cast, _, _⟩ := hBisectAnc had_ne τ τ' hτ'_single
          rintro ⟨h1, h2⟩
          rw [← hCast_cs] at h1 h2
          exact hElim_r s τ hτ_mem ⟨hA_cast _ h1, hA_cast _ h2⟩
      · intro t x hx y hy hNot
        have hNot_r : ∀ s : Fin r, e_pref r hr s ≠ (x, y) ∧ e_pref r hr s ≠ (y, x) :=
          fun s => hNot s.castSucc
        obtain ⟨τ, hτ_sub, hx_τ, hy_τ⟩ := hPers_r t x hx y hy hNot_r
        obtain ⟨hne_xy_cur, hne_yx_cur⟩ := hNot (Fin.last r)
        have hne1 : ((fc1tCast0 x : Fin (K'.n + r)), (fc1tCast0 y : Fin (K'.n + r))) ≠ (a_r, d_r) := by
          intro hEq
          exact hne_xy_cur (Prod.ext (hCast0_inj (Prod.mk.inj hEq).1).symm
            (hCast0_inj (Prod.mk.inj hEq).2).symm)
        have hne2 : ((fc1tCast0 x : Fin (K'.n + r)), (fc1tCast0 y : Fin (K'.n + r))) ≠ (d_r, a_r) := by
          intro hEq
          exact hne_yx_cur (Prod.ext (hCast0_inj (Prod.mk.inj hEq).2).symm
            (hCast0_inj (Prod.mk.inj hEq).1).symm)
        obtain ⟨τ', hτ'_single, hx_τ', hy_τ'⟩ :=
          hBisectPersist had_ne τ (fc1tCast0 x) (fc1tCast0 y) hx_τ hy_τ hne1 hne2
        rw [hCast_cs x] at hx_τ'
        rw [hCast_cs y] at hy_τ'
        refine ⟨τ', ?_, hx_τ', hy_τ'⟩
        dsimp only
        rw [hSub_eq]; unfold fc1tBisectTets
        exact List.mem_flatMap.mpr ⟨τ, hτ_sub, by unfold fc1tBisectTets at hτ'_single; simpa using hτ'_single⟩

  
  obtain ⟨hFC1_bis, hσ_tot_ex, hBdryCarr_bis, hFlat_bis, hSimpCov_bis,
    hDisjSub_bis, hAnc_bis, hElim_bis, _⟩ := hPrefInd m_len le_rfl

  
  have hNoMix : ∀ τ ∈ K_bis.tets,
      ¬ ((zhTetFinset τ ∩ C'₂_bis).Nonempty ∧ (zhTetFinset τ ∩ V_off).Nonempty) := by
    rintro τ hτ ⟨⟨q_u, hqu⟩, ⟨q_b, hqb⟩⟩
    rcases Finset.mem_inter.mp hqu with ⟨hqu_τ, hqu_C⟩
    rcases Finset.mem_inter.mp hqb with ⟨hqb_τ, hqb_O⟩
    rcases Finset.mem_image.mp hqu_C with ⟨u, hu_C, rfl⟩
    rcases Finset.mem_image.mp hqb_O with ⟨b, hb_O, rfl⟩
    have hb_nC : b ∉ C'₂ := (Finset.mem_sdiff.mp hb_O).2
    rw [hFlat_bis] at hτ
    rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_sub⟩
    have hu_t : u ∈ zhTetFinset t := (hAnc_bis t τ hτ_sub).1 u hqu_τ
    have hb_t : b ∈ zhTetFinset t := (hAnc_bis t τ hτ_sub).1 b hqb_τ
    have hmem_ub : (u, b) ∈ cut2epmCrossEdges K' C'₂ :=
      (hMemCrossEdges (u, b)).mpr ⟨hu_C, hb_nC, t, ht, hu_t, hb_t⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_ub
    let j : Fin m_len := ⟨idx, hidx⟩
    have hej : e_fn j = (u, b) := hget
    have hEl := hElim_bis j τ (by rw [hFlat_bis]; exact List.mem_flatMap.mpr ⟨t, ht, hτ_sub⟩)
    change ¬ (fc1tCast0 (e_fn j).1 ∈ zhTetFinset τ ∧ fc1tCast0 (e_fn j).2 ∈ zhTetFinset τ) at hEl
    rw [hej] at hEl
    exact hEl ⟨hqu_τ, hqb_τ⟩

  
  have hr₁_le : r₁ ≤ m_len := by
    dsimp only [r₁, m_len, cut2epmCrossEdges]
    rw [List.length_append]
    exact Nat.le_add_right _ _

  have hStage1_ind : ∀ (r : ℕ) (hr₁ : r₁ ≤ r) (hr : r ≤ m_len),
      ∀ τ ∈ (fc1tIterMan K' r (e_pref r hr)).tets,
        (∃ b ∈ cut2epmBdryVerts K' \ C'₂, fc1tCast0 b ∈ zhTetFinset τ) →
        (∀ u ∈ C'₂, fc1tCast0 u ∉ zhTetFinset τ) ∧
        (∀ s : Fin r, fc1tMidVert K'.n s ∈ zhTetFinset τ → s.val < r₁) := by
    let P_s1 : ℕ → Prop := fun n => ∀ (hr : n ≤ m_len),
      ∀ τ ∈ (fc1tIterMan K' n (e_pref n hr)).tets,
        (∃ b ∈ cut2epmBdryVerts K' \ C'₂, fc1tCast0 b ∈ zhTetFinset τ) →
        (∀ u ∈ C'₂, fc1tCast0 u ∉ zhTetFinset τ) ∧
        (∀ s : Fin n, fc1tMidVert K'.n s ∈ zhTetFinset τ → s.val < r₁)
    have hAtR1 : P_s1 r₁ := by
      intro hr_r1
      obtain ⟨_, _, _, hFlat1, _, _, hAnc1, hElim1, _⟩ := hPrefInd r₁ hr_r1
      rintro τ hτ ⟨b, hb_mem, hb_τ⟩
      rcases Finset.mem_sdiff.mp hb_mem with ⟨hb_B, hb_nC⟩
      refine ⟨?_, fun s _ => s.isLt⟩
      intro u hu_C hu_τ
      have hτ' : τ ∈ K'.tets.flatMap (fun t => fc1tIterTets r₁ [t] (e_pref r₁ hr_r1)) := hFlat1 ▸ hτ
      rcases List.mem_flatMap.mp hτ' with ⟨t, ht, hτ_sub⟩
      have hu_t : u ∈ zhTetFinset t := (hAnc1 t τ hτ_sub).1 u hu_τ
      have hb_t : b ∈ zhTetFinset t := (hAnc1 t τ hτ_sub).1 b hb_τ
      have hmem_bdry : (u, b) ∈ cut2epmBdryCrossEdges K' C'₂ :=
        (hMemBdryEdges (u, b)).mpr ⟨hu_C, hb_nC, hb_B, t, ht, hu_t, hb_t⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_bdry
      let s₀ : Fin r₁ := ⟨idx, hidx⟩
      have hes₀ : e_pref r₁ hr_r1 s₀ = (u, b) := by
        dsimp only [e_pref, e_fn, cut2epmCrossFn, cut2epmCrossEdges]
        exact (List.getElem_append_left hidx).trans hget
      have hEl := hElim1 s₀ τ hτ
      rw [hes₀] at hEl
      exact hEl ⟨hu_τ, hb_τ⟩
    have hInd_s1 : ∀ (r : ℕ), r₁ ≤ r → P_s1 r := by
      intro r
      induction r with
      | zero =>
        intro hr₁
        have hr0 : r₁ = 0 := Nat.eq_zero_of_le_zero hr₁
        exact hr0 ▸ hAtR1
      | succ r ih =>
        intro hr₁
        rcases Nat.of_le_succ hr₁ with hle | heq
        · intro hr1 τ' hτ' ⟨b, hb_mem, hb_τ'⟩
          have hr : r ≤ m_len := Nat.le_of_succ_le hr1
          dsimp only [fc1tIterMan, fc1tIterTets, e_pref] at hτ'
          let u_r := (e_fn ⟨r, hr1⟩).1
          let b_r := (e_fn ⟨r, hr1⟩).2
          have hub_ne : (fc1tCast0 u_r : Fin (K'.n + r)) ≠ fc1tCast0 b_r :=
            fun hEq => (hCrossProps ⟨r, hr1⟩).2.2.1 (hCast0_inj hEq)
          unfold fc1tBisectTets at hτ'
          rcases List.mem_flatMap.mp hτ' with ⟨τ, hτ_mem, hτ'_in⟩
          have hτ'_single : τ' ∈ fc1tBisectTets [τ] (fc1tCast0 u_r) (fc1tCast0 b_r) :=
            List.mem_flatMap.mpr ⟨τ, List.mem_singleton.mpr rfl, hτ'_in⟩
          have hb_τ : (fc1tCast0 b : Fin (K'.n + r)) ∈ zhTetFinset τ :=
            (hBisectAnc hub_ne τ τ' hτ'_single).1 (fc1tCast0 b) hb_τ'
          obtain ⟨hNoU_τ, hMid_τ⟩ := ih hle hr τ hτ_mem ⟨b, hb_mem, hb_τ⟩
          have hu_r_C : u_r ∈ C'₂ := (hCrossProps ⟨r, hr1⟩).1
          have hNotSplit : ¬ (fc1tCast0 u_r ∈ zhTetFinset τ ∧ fc1tCast0 b_r ∈ zhTetFinset τ) :=
            fun h => hNoU_τ u_r hu_r_C h.1
          unfold fc1tBisectTets at hτ'_single
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hNotSplit, ↓reduceIte,
            List.mem_singleton] at hτ'_single
          subst hτ'_single
          rw [hTetMap]
          refine ⟨?_, ?_⟩
          · intro u hu_C hu_in
            rcases Finset.mem_image.mp hu_in with ⟨y, hy, hy_eq⟩
            have hy_eq' : y = fc1tCast0 u := Fin.castSucc_injective _ hy_eq
            exact hNoU_τ u hu_C (hy_eq' ▸ hy)
          · refine Fin.lastCases ?_ (fun s hs_in => ?_)
            · intro hlast_in
              rcases Finset.mem_image.mp hlast_in with ⟨y, _, hy_eq⟩
              exact absurd hy_eq (Fin.castSucc_ne_last y)
            · rcases Finset.mem_image.mp hs_in with ⟨y, hy, hy_eq⟩
              have hy_eq' : y = fc1tMidVert K'.n s := Fin.castSucc_injective _ hy_eq
              exact hMid_τ s (hy_eq' ▸ hy)
        · rw [show r + 1 = r₁ from heq.symm]; exact hAtR1
    exact hInd_s1

  have hStage1 : ∀ τ ∈ K_bis.tets,
      (∃ b ∈ cut2epmBdryVerts K' \ C'₂, fc1tCast0 b ∈ zhTetFinset τ) →
      Disjoint (zhTetFinset τ) C'₂_bis ∧
      ∀ j : Fin m_len, fc1tMidVert K'.n j ∈ zhTetFinset τ →
        (e_fn j).2 ∈ cut2epmBdryVerts K' \ C'₂ := by
    intro τ hτ hex
    obtain ⟨hNoU, hMidLt⟩ := hStage1_ind m_len hr₁_le le_rfl τ hτ hex
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro q hq_τ hq_C
      rcases Finset.mem_image.mp hq_C with ⟨u, hu_C, rfl⟩
      exact hNoU u hu_C hq_τ
    · intro j hj
      have hj_lt : j.val < r₁ := hMidLt j hj
      have hej_mem : e_fn j ∈ cut2epmBdryCrossEdges K' C'₂ := by
        have hEq : e_fn j = (cut2epmBdryCrossEdges K' C'₂)[j.val]'hj_lt := by
          dsimp only [e_fn, cut2epmCrossFn, cut2epmCrossEdges]
          exact List.getElem_append_left hj_lt
        rw [hEq]
        exact List.getElem_mem hj_lt
      obtain ⟨_, hb_nC, hb_B, _⟩ := (hMemBdryEdges (e_fn j)).mp hej_mem
      exact Finset.mem_sdiff.mpr ⟨hb_B, hb_nC⟩

  
  have hStage2Int : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      ∀ τ ∈ subTets t, Disjoint (zhTetFinset τ) C'₂_bis →
        ∃ b_int ∈ (zhTetFinset t \ C'₂) \ cut2epmBdryVerts K',
          fc1tCast0 b_int ∈ zhTetFinset τ := by
    intro t ht ht_ne
    obtain ⟨b₀, hb₀_mem, _⟩ := (hStar t ht ht_ne).2.2.1
    rcases Finset.mem_sdiff.mp hb₀_mem with ⟨hb₀_sd, hb₀_nB⟩
    rcases Finset.mem_sdiff.mp hb₀_sd with ⟨hb₀_t, hb₀_nC⟩
    have hKeepStage1 : ∀ (r : ℕ) (hr_r₁ : r ≤ r₁) (hr : r ≤ m_len),
        ∀ σ ∈ fc1tIterTets r [t] (e_pref r hr),
          fc1tCast0 b₀ ∈ zhTetFinset σ := by
      intro r
      induction r with
      | zero =>
        intro _ _ σ hσ
        dsimp only [fc1tIterTets] at hσ
        rw [List.mem_singleton] at hσ; subst hσ
        exact hb₀_t
      | succ r ih =>
        intro hr_r₁ hr1 σ' hσ'
        have hr : r ≤ m_len := Nat.le_of_succ_le hr1
        have hr_lt_r₁ : r < r₁ := hr_r₁
        dsimp only [fc1tIterTets, e_pref] at hσ'
        let u_r := (e_fn ⟨r, hr1⟩).1
        let b_r := (e_fn ⟨r, hr1⟩).2
        have her_mem : (u_r, b_r) ∈ cut2epmBdryCrossEdges K' C'₂ := by
          have hEq : e_fn ⟨r, hr1⟩ = (cut2epmBdryCrossEdges K' C'₂)[r]'hr_lt_r₁ := by
            dsimp only [e_fn, cut2epmCrossFn, cut2epmCrossEdges]
            exact List.getElem_append_left hr_lt_r₁
          change e_fn ⟨r, hr1⟩ ∈ _
          rw [hEq]; exact List.getElem_mem hr_lt_r₁
        obtain ⟨hu_C, _, hb_B, _⟩ := (hMemBdryEdges (u_r, b_r)).mp her_mem
        have hne_u : (fc1tCast0 b₀ : Fin (K'.n + r)) ≠ fc1tCast0 u_r :=
          fun hEq => hb₀_nC (hCast0_inj hEq ▸ hu_C)
        have hne_b : (fc1tCast0 b₀ : Fin (K'.n + r)) ≠ fc1tCast0 b_r :=
          fun hEq => hb₀_nB (hCast0_inj hEq ▸ hb_B)
        unfold fc1tBisectTets at hσ'
        rcases List.mem_flatMap.mp hσ' with ⟨σ, hσ_mem, hσ'_in⟩
        have hσ'_single : σ' ∈ fc1tBisectTets [σ] (fc1tCast0 u_r) (fc1tCast0 b_r) :=
          List.mem_flatMap.mpr ⟨σ, List.mem_singleton.mpr rfl, hσ'_in⟩
        exact hBisectKeepVert σ (fc1tCast0 b₀) (ih (Nat.le_of_succ_le hr_r₁) hr σ hσ_mem)
          hne_u hne_b σ' hσ'_single
    let P_s2 : ℕ → Prop := fun n => ∀ (hr : n ≤ m_len),
      ∀ σ ∈ fc1tIterTets n [t] (e_pref n hr),
        (∃ u ∈ C'₂, fc1tCast0 u ∈ zhTetFinset σ) ∨
        (∃ b_int ∈ (zhTetFinset t \ C'₂) \ cut2epmBdryVerts K', fc1tCast0 b_int ∈ zhTetFinset σ)
    have hBase : P_s2 r₁ :=
      fun hr_r1 σ hσ => Or.inr ⟨b₀, hb₀_mem, hKeepStage1 r₁ le_rfl hr_r1 σ hσ⟩
    have hDisjStage2 : ∀ (r : ℕ), r₁ ≤ r → P_s2 r := by
      intro r
      induction r with
      | zero =>
        intro hr₁
        have hr0 : r₁ = 0 := Nat.eq_zero_of_le_zero hr₁
        exact hr0 ▸ hBase
      | succ r ih =>
        intro hr₁
        rcases Nat.of_le_succ hr₁ with hle | heq
        · intro hr1 σ' hσ'
          have hr : r ≤ m_len := Nat.le_of_succ_le hr1
          dsimp only [fc1tIterTets, e_pref] at hσ'
          let u_r := (e_fn ⟨r, hr1⟩).1
          let b_r := (e_fn ⟨r, hr1⟩).2
          have her_int : (u_r, b_r) ∈ cut2epmIntCrossEdges K' C'₂ := by
            have hidx : r - r₁ < (cut2epmIntCrossEdges K' C'₂).length := by
              dsimp only [m_len, cut2epmCrossEdges] at hr1
              rw [List.length_append] at hr1
              dsimp only [r₁] at hle ⊢; omega
            have hEq : e_fn ⟨r, hr1⟩ = (cut2epmIntCrossEdges K' C'₂)[r - r₁]'hidx := by
              dsimp only [e_fn, cut2epmCrossFn, cut2epmCrossEdges]
              exact List.getElem_append_right hle
            change e_fn ⟨r, hr1⟩ ∈ _
            rw [hEq]; exact List.getElem_mem hidx
          obtain ⟨hu_r_C, hb_r_nC, hb_r_nB, _⟩ := (hMemIntEdges (u_r, b_r)).mp her_int
          have hub_ne : u_r ≠ b_r := fun hEq => hb_r_nC (hEq ▸ hu_r_C)
          unfold fc1tBisectTets at hσ'
          rcases List.mem_flatMap.mp hσ' with ⟨σ, hσ_mem, hσ'_in⟩
          have hσ'_single : σ' ∈ fc1tBisectTets [σ] (fc1tCast0 u_r) (fc1tCast0 b_r) :=
            List.mem_flatMap.mpr ⟨σ, List.mem_singleton.mpr rfl, hσ'_in⟩
          unfold fc1tBisectTets at hσ'_single
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hσ'_single
          by_cases hSplit : (fc1tCast0 u_r : Fin (K'.n + r)) ∈ zhTetFinset σ ∧
              fc1tCast0 b_r ∈ zhTetFinset σ
          · simp only [hSplit, and_self, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hσ'_single
            have hb_r_t : b_r ∈ zhTetFinset t :=
              ((hPrefInd r hr).2.2.2.2.2.2.1 t σ hσ_mem).1 b_r hSplit.2
            have hb_r_I : b_r ∈ (zhTetFinset t \ C'₂) \ cut2epmBdryVerts K' :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_r_t, hb_r_nC⟩, hb_r_nB⟩
            rcases hσ'_single with rfl | rfl <;> rw [hTetMap]
            · left
              refine ⟨u_r, hu_r_C, Finset.mem_image.mpr ⟨fc1tCast0 u_r, hSplit.1, ?_⟩⟩
              have hne : (fc1tCast0 u_r : Fin (K'.n + r)) ≠ fc1tCast0 b_r :=
                fun hEq => hub_ne (hCast0_inj hEq)
              simp only [fc1iRepVert, hne, ↓reduceIte]; exact Fin.ext rfl
            · right
              refine ⟨b_r, hb_r_I, Finset.mem_image.mpr ⟨fc1tCast0 b_r, hSplit.2, ?_⟩⟩
              have hne : (fc1tCast0 b_r : Fin (K'.n + r)) ≠ fc1tCast0 u_r :=
                fun hEq => hub_ne (hCast0_inj hEq).symm
              simp only [fc1iRepVert, hne, ↓reduceIte]; exact Fin.ext rfl
          · simp only [hSplit, ↓reduceIte, List.mem_singleton] at hσ'_single
            subst hσ'_single; rw [hTetMap]
            rcases ih hle hr σ hσ_mem with ⟨u, hu_C, hu_σ⟩ | ⟨b_i, hbi_I, hbi_σ⟩
            · exact Or.inl ⟨u, hu_C, Finset.mem_image_of_mem Fin.castSucc hu_σ⟩
            · exact Or.inr ⟨b_i, hbi_I, Finset.mem_image_of_mem Fin.castSucc hbi_σ⟩
        · rw [show r + 1 = r₁ from heq.symm]; exact hBase
    intro τ hτ hDisj
    rcases hDisjStage2 m_len hr₁_le le_rfl τ hτ with ⟨u, hu_C, hu_τ⟩ | hInt
    · exfalso
      exact Finset.disjoint_left.mp hDisj hu_τ (Finset.mem_image_of_mem fc1tCast0 hu_C)
    · exact hInt

  
  let c2StepSet : ∀ {α : Type} [DecidableEq α], α → α → α → List (Finset α) → List (Finset α) :=
    fun U B M L => L.flatMap (fun S =>
      if U ∈ S ∧ B ∈ S then
        [insert M (S.erase B), insert M (S.erase U)]
      else
        [S])
  let c2LinkRel : ∀ {α : Type}, List (Finset α) → α → α → Prop :=
    fun lk x y => ∃ g ∈ lk, x ∈ g ∧ y ∈ g
  let c2FinTaxBool : ∀ {k : ℕ}, Finset (Fin k) → Finset (Fin k) →
      List (Fin k × Fin k × Fin k) → List (Finset (Fin k)) → List (Finset (Fin k)) → Bool :=
    fun {k} C2_k V_lid_k triples lidCands L_k =>
      L_k.all (fun S =>
        !(decide (S ∩ V_lid_k).Nonempty) ||
        lidCands.any (fun F_k =>
          decide (F_k.card = 3 ∧ F_k ⊆ V_lid_k ∧ S ∩ V_lid_k ⊆ F_k ∧
            (L_k.filter (fun σ => decide (F_k ⊆ σ ∧ (σ ∩ C2_k).Nonempty))).length = 1 ∧
            (L_k.filter (fun σ => decide (F_k ⊆ σ ∧ Disjoint σ C2_k))).length = 1))) &&
      triples.all (fun tr =>
        let lkC := (L_k.filter (fun σ => decide (tr.2.2 ∈ σ ∧ (σ ∩ C2_k).Nonempty))).map (fun σ => σ \ {tr.2.2})
        let lkE := (L_k.filter (fun σ => decide (tr.2.2 ∈ σ ∧ Disjoint σ C2_k))).map (fun σ => σ \ {tr.2.2})
        lkC.any (fun g => decide (tr.1 ∈ g)) &&
        lkC.all (fun g₁ => (List.finRange k).all (fun x =>
          !(decide (x ∈ g₁)) ||
          lkC.any (fun g₂ => (List.finRange k).any (fun mid =>
            decide (mid ∈ g₁ ∧ mid ∈ g₂ ∧ tr.1 ∈ g₂))))) &&
        lkE.any (fun g => decide (tr.2.1 ∈ g)) &&
        lkE.all (fun g₁ => (List.finRange k).all (fun x =>
          !(decide (x ∈ g₁)) ||
          lkE.any (fun g₂ => (List.finRange k).any (fun mid =>
            decide (mid ∈ g₁ ∧ mid ∈ g₂ ∧ tr.2.1 ∈ g₂))))))

  have c2_map_step : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      {f : α → β}, Function.Injective f → ∀ (U B M : α) (L : List (Finset α)),
      (c2StepSet U B M L).map (fun S => S.image f) =
        c2StepSet (f U) (f B) (f M) (L.map (fun S => S.image f)) := by
    intro α β _ _ f hf U B M L
    dsimp only [c2StepSet]
    rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun S _ => ?_
    have hmem : (f U ∈ S.image f ∧ f B ∈ S.image f) ↔ (U ∈ S ∧ B ∈ S) := by
      rw [hf.mem_finset_image, hf.mem_finset_image]
    by_cases h : U ∈ S ∧ B ∈ S
    · have hf_mem : f U ∈ S.image f ∧ f B ∈ S.image f := hmem.mpr h
      simp only [h, hf_mem, and_self, ↓reduceIte, List.map_cons, List.map_nil,
        Finset.image_insert, Finset.image_erase hf]
    · have hf_nmem : ¬ (f U ∈ S.image f ∧ f B ∈ S.image f) := fun h' => h (hmem.mp h')
      simp only [h, hf_nmem, ↓reduceIte, List.map_cons, List.map_nil]

  have c2_spec_13 :
      c2FinTaxBool {0} {4, 5, 6} [(0, 1, 4), (0, 2, 5), (0, 3, 6)] [{4, 5, 6}]
        ([((0 : Fin 7), (1 : Fin 7), (4 : Fin 7)), (0, 2, 5), (0, 3, 6)].foldl
          (fun acc tr => c2StepSet tr.1 tr.2.1 tr.2.2 acc) [{0, 1, 2, 3}]) = true := by decide

  have c2_spec_31 :
      c2FinTaxBool {0, 1, 2} {4, 5, 6} [(0, 3, 4), (1, 3, 5), (2, 3, 6)] [{4, 5, 6}]
        ([((0 : Fin 7), (3 : Fin 7), (4 : Fin 7)), (1, 3, 5), (2, 3, 6)].foldl
          (fun acc tr => c2StepSet tr.1 tr.2.1 tr.2.2 acc) [{0, 1, 2, 3}]) = true := by decide

  have c2_spec_22 :
      c2FinTaxBool {0, 1} {4, 5, 6, 7} [(0, 2, 4), (1, 2, 5), (0, 3, 6), (1, 3, 7)] [{4, 6, 7}, {4, 5, 7}]
        ([((0 : Fin 8), (2 : Fin 8), (4 : Fin 8)), (1, 2, 5), (0, 3, 6), (1, 3, 7)].foldl
          (fun acc tr => c2StepSet tr.1 tr.2.1 tr.2.2 acc) [{0, 1, 2, 3}]) = true := by decide

  have c2_transport_tax : ∀ {k : ℕ}
      (C2_k V_lid_k : Finset (Fin k))
      (triples : List (Fin k × Fin k × Fin k))
      (lidCands : List (Finset (Fin k)))
      (L_k : List (Finset (Fin k))),
      c2FinTaxBool C2_k V_lid_k triples lidCands L_k = true →
      ∀ (f : Fin k → Fin K_bis.n), Function.Injective f →
      (∀ i : Fin k, f i ∈ C'₂_bis ↔ i ∈ C2_k) →
      (∀ i : Fin k, f i ∈ V_lid ↔ i ∈ V_lid_k) →
      let L := L_k.map (fun S => S.image f)
      (∀ S ∈ L, (S ∩ V_lid).Nonempty →
        ∃ F_lid : Finset (Fin K_bis.n),
          F_lid.card = 3 ∧ F_lid ⊆ V_lid ∧ S ∩ V_lid ⊆ F_lid ∧
          (L.filter (fun σ => decide (F_lid ⊆ σ ∧ (σ ∩ C'₂_bis).Nonempty))).length = 1 ∧
          (L.filter (fun σ => decide (F_lid ⊆ σ ∧ Disjoint σ C'₂_bis))).length = 1) ∧
      (∀ tr ∈ triples,
        let U := f tr.1; let B := f tr.2.1; let M := f tr.2.2
        let lkC := (L.filter (fun σ => decide (M ∈ σ ∧ (σ ∩ C'₂_bis).Nonempty))).map (fun σ => σ \ {M})
        let lkE := (L.filter (fun σ => decide (M ∈ σ ∧ Disjoint σ C'₂_bis))).map (fun σ => σ \ {M})
        (∃ g ∈ lkC, U ∈ g) ∧
        (∀ g₁ ∈ lkC, ∀ x ∈ g₁, Relation.ReflTransGen (c2LinkRel lkC) x U) ∧
        (∃ g ∈ lkE, B ∈ g) ∧
        (∀ g₁ ∈ lkE, ∀ x ∈ g₁, Relation.ReflTransGen (c2LinkRel lkE) x B)) := by
    intro k C2_k V_lid_k triples lidCands L_k hSpec f hf hC2 hVlid L
    dsimp only [c2FinTaxBool] at hSpec
    rcases Bool.and_eq_true_iff.mp hSpec with ⟨hSpec1, hSpec2⟩
    rw [List.all_eq_true] at hSpec1 hSpec2
    have hInterC2 : ∀ σ : Finset (Fin k), ((σ.image f) ∩ C'₂_bis).Nonempty ↔ (σ ∩ C2_k).Nonempty := by
      intro σ; constructor
      · rintro ⟨y, hy⟩
        rcases Finset.mem_inter.mp hy with ⟨hy_img, hy_C2⟩
        rcases Finset.mem_image.mp hy_img with ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_inter.mpr ⟨hi, (hC2 i).mp hy_C2⟩⟩
      · rintro ⟨i, hi⟩
        rcases Finset.mem_inter.mp hi with ⟨hi_s, hi_C2⟩
        exact ⟨f i, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f hi_s, (hC2 i).mpr hi_C2⟩⟩
    have hDisjC2 : ∀ σ : Finset (Fin k), Disjoint (σ.image f) C'₂_bis ↔ Disjoint σ C2_k := by
      intro σ; rw [Finset.disjoint_left, Finset.disjoint_left]; constructor
      · intro hD i hi hiC; exact hD (Finset.mem_image_of_mem f hi) ((hC2 i).mpr hiC)
      · intro hD y hy hyC
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact hD hi ((hC2 i).mp hyC)
    have hInterV : ∀ σ : Finset (Fin k), (σ.image f) ∩ V_lid = (σ ∩ V_lid_k).image f := by
      intro σ; ext y; simp only [Finset.mem_inter, Finset.mem_image]; constructor
      · rintro ⟨⟨i, hi, rfl⟩, hyV⟩; exact ⟨i, ⟨hi, (hVlid i).mp hyV⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hiV⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, (hVlid i).mpr hiV⟩
    refine ⟨?_, ?_⟩
    · intro S hS hSne
      rcases List.mem_map.mp hS with ⟨S_k, hSk_mem, rfl⟩
      rw [hInterV] at hSne
      have hSk_ne : (S_k ∩ V_lid_k).Nonempty := Finset.Nonempty.of_image hSne
      have hOr := hSpec1 S_k hSk_mem
      simp only [decide_eq_true hSk_ne, Bool.not_true, Bool.false_or, List.any_eq_true,
        decide_eq_true_eq] at hOr
      obtain ⟨F_k, _, hFk_card, hFk_sub, hSk_sub, hCntC, hCntE⟩ := hOr
      refine ⟨F_k.image f, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective F_k hf]; exact hFk_card
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩; exact (hVlid i).mpr (hFk_sub hi)
      · rw [hInterV]; exact Finset.image_subset_image hSk_sub
      · dsimp only [L]; rw [List.filter_map]
        have hCongr : L_k.filter ((fun σ => decide (F_k.image f ⊆ σ ∧ (σ ∩ C'₂_bis).Nonempty)) ∘ (fun S => S.image f)) =
            L_k.filter (fun σ => decide (F_k ⊆ σ ∧ (σ ∩ C2_k).Nonempty)) := by
          refine List.filter_congr fun σ _ => ?_
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            Finset.image_subset_image_iff hf, hInterC2]
        rw [List.length_map, hCongr]; exact hCntC
      · dsimp only [L]; rw [List.filter_map]
        have hCongr : L_k.filter ((fun σ => decide (F_k.image f ⊆ σ ∧ Disjoint σ C'₂_bis)) ∘ (fun S => S.image f)) =
            L_k.filter (fun σ => decide (F_k ⊆ σ ∧ Disjoint σ C2_k)) := by
          refine List.filter_congr fun σ _ => ?_
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            Finset.image_subset_image_iff hf, hDisjC2]
        rw [List.length_map, hCongr]; exact hCntE
    · intro tr htr
      have hTr := hSpec2 tr htr
      dsimp only at hTr ⊢
      rcases Bool.and_eq_true_iff.mp hTr with ⟨hTr123, hE_step_b⟩
      rcases Bool.and_eq_true_iff.mp hTr123 with ⟨hTr12, hE_ex_b⟩
      rcases Bool.and_eq_true_iff.mp hTr12 with ⟨hC_ex_b, hC_step_b⟩
      let m_k := tr.2.2
      let lkC_k := (L_k.filter (fun σ => decide (m_k ∈ σ ∧ (σ ∩ C2_k).Nonempty))).map (fun σ => σ \ {m_k})
      let lkE_k := (L_k.filter (fun σ => decide (m_k ∈ σ ∧ Disjoint σ C2_k))).map (fun σ => σ \ {m_k})
      set lkC := (L.filter (fun σ => decide (f m_k ∈ σ ∧ (σ ∩ C'₂_bis).Nonempty))).map (fun σ => σ \ {f m_k})
      set lkE := (L.filter (fun σ => decide (f m_k ∈ σ ∧ Disjoint σ C'₂_bis))).map (fun σ => σ \ {f m_k})
      have hlkC_eq : lkC = lkC_k.map (fun g => g.image f) := by
        dsimp only [lkC, lkC_k, L]; rw [List.filter_map, List.map_map, List.map_map]
        have hCongr : L_k.filter ((fun σ => decide (f m_k ∈ σ ∧ (σ ∩ C'₂_bis).Nonempty)) ∘ (fun S => S.image f)) =
            L_k.filter (fun σ => decide (m_k ∈ σ ∧ (σ ∩ C2_k).Nonempty)) := by
          refine List.filter_congr fun σ _ => ?_
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            hf.mem_finset_image, hInterC2]
        rw [hCongr]; refine List.map_congr_left fun σ _ => ?_
        dsimp only [Function.comp_apply]; rw [Finset.image_sdiff σ {m_k} hf, Finset.image_singleton]
      have hlkE_eq : lkE = lkE_k.map (fun g => g.image f) := by
        dsimp only [lkE, lkE_k, L]; rw [List.filter_map, List.map_map, List.map_map]
        have hCongr : L_k.filter ((fun σ => decide (f m_k ∈ σ ∧ Disjoint σ C'₂_bis)) ∘ (fun S => S.image f)) =
            L_k.filter (fun σ => decide (m_k ∈ σ ∧ Disjoint σ C2_k)) := by
          refine List.filter_congr fun σ _ => ?_
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
            hf.mem_finset_image, hDisjC2]
        rw [hCongr]; refine List.map_congr_left fun σ _ => ?_
        dsimp only [Function.comp_apply]; rw [Finset.image_sdiff σ {m_k} hf, Finset.image_singleton]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.any_eq_true, decide_eq_true_eq] at hC_ex_b
        rcases hC_ex_b with ⟨g, hg, hu⟩
        refine ⟨g.image f, ?_, Finset.mem_image_of_mem f hu⟩
        rw [hlkC_eq]; exact List.mem_map_of_mem hg
      · intro g₁ hg₁ x hx
        have hg₁' : g₁ ∈ lkC_k.map (fun g => g.image f) := by rwa [← hlkC_eq]
        rcases List.mem_map.mp hg₁' with ⟨g₁_k, hg₁_k, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨x_k, hx_k, rfl⟩
        rw [List.all_eq_true] at hC_step_b
        have h1 := hC_step_b g₁_k hg₁_k; rw [List.all_eq_true] at h1
        have h2 := h1 x_k (List.mem_finRange x_k)
        simp only [decide_eq_true hx_k, Bool.not_true, Bool.false_or, List.any_eq_true,
          decide_eq_true_eq] at h2
        obtain ⟨g₂_k, hg₂_k, mid_k, _, hmid1, hmid2, hu2⟩ := h2
        refine Relation.ReflTransGen.head
          ⟨g₁_k.image f, by rw [hlkC_eq]; exact List.mem_map_of_mem hg₁_k,
            Finset.mem_image_of_mem f hx_k, Finset.mem_image_of_mem f hmid1⟩
          (Relation.ReflTransGen.single
            ⟨g₂_k.image f, by rw [hlkC_eq]; exact List.mem_map_of_mem hg₂_k,
              Finset.mem_image_of_mem f hmid2, Finset.mem_image_of_mem f hu2⟩)
      · simp only [List.any_eq_true, decide_eq_true_eq] at hE_ex_b
        rcases hE_ex_b with ⟨g, hg, hb⟩
        refine ⟨g.image f, ?_, Finset.mem_image_of_mem f hb⟩
        rw [hlkE_eq]; exact List.mem_map_of_mem hg
      · intro g₁ hg₁ x hx
        have hg₁' : g₁ ∈ lkE_k.map (fun g => g.image f) := by rwa [← hlkE_eq]
        rcases List.mem_map.mp hg₁' with ⟨g₁_k, hg₁_k, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨x_k, hx_k, rfl⟩
        rw [List.all_eq_true] at hE_step_b
        have h1 := hE_step_b g₁_k hg₁_k; rw [List.all_eq_true] at h1
        have h2 := h1 x_k (List.mem_finRange x_k)
        simp only [decide_eq_true hx_k, Bool.not_true, Bool.false_or, List.any_eq_true,
          decide_eq_true_eq] at h2
        obtain ⟨g₂_k, hg₂_k, mid_k, _, hmid1, hmid2, hb2⟩ := h2
        refine Relation.ReflTransGen.head
          ⟨g₁_k.image f, by rw [hlkE_eq]; exact List.mem_map_of_mem hg₁_k,
            Finset.mem_image_of_mem f hx_k, Finset.mem_image_of_mem f hmid1⟩
          (Relation.ReflTransGen.single
            ⟨g₂_k.image f, by rw [hlkE_eq]; exact List.mem_map_of_mem hg₂_k,
              Finset.mem_image_of_mem f hmid2, Finset.mem_image_of_mem f hb2⟩)

  
  have hSubMapFold : ∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
      (subTets t).map zhTetFinset =
        ((List.finRange m_len).filter (fun j =>
          decide ((e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t))).foldl
            (fun acc j => c2StepSet (fc1tCast0 (e_fn j).1) (fc1tCast0 (e_fn j).2)
              (fc1tMidVert K'.n j) acc)
            [(zhTetFinset t).image fc1tCast0] := by
    intro t
    let idxPref : ∀ (r : ℕ), r ≤ m_len → List (Fin m_len) :=
      fun r => Nat.rec (motive := fun n => n ≤ m_len → List (Fin m_len))
        (fun _ => []) (fun k ih hk1 => ih (Nat.le_of_succ_le hk1) ++ [⟨k, hk1⟩]) r
    let emb_r : ∀ (r : ℕ) (hr : r ≤ m_len), Fin (K'.n + r) → Fin K_bis.n :=
      fun r hr => Fin.castLE (Nat.add_le_add_left hr K'.n)
    have hPrefFold : ∀ (r : ℕ) (hr : r ≤ m_len),
        ((fc1tIterTets r [t] (e_pref r hr)).map zhTetFinset).map (fun S => S.image (emb_r r hr)) =
          ((idxPref r hr).filter (fun j =>
            decide ((e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t))).foldl
              (fun acc j => c2StepSet (fc1tCast0 (e_fn j).1) (fc1tCast0 (e_fn j).2)
                (fc1tMidVert K'.n j) acc)
              [(zhTetFinset t).image fc1tCast0] := by
      intro r
      induction r with
      | zero =>
        intro hr
        dsimp only [fc1tIterTets, idxPref, List.map_cons, List.map_nil]
        have hemb0 : emb_r 0 hr = fc1tCast0 := by funext x; exact Fin.ext rfl
        rw [hemb0]; rfl
      | succ r ih =>
        intro hr1
        have hr : r ≤ m_len := Nat.le_of_succ_le hr1
        let j_cur : Fin m_len := ⟨r, hr1⟩
        let u_r := (e_fn j_cur).1
        let b_r := (e_fn j_cur).2
        let U : Fin K_bis.n := fc1tCast0 u_r
        let B : Fin K_bis.n := fc1tCast0 b_r
        let M : Fin K_bis.n := fc1tMidVert K'.n j_cur
        let a_r : Fin (K'.n + r) := fc1tCast0 u_r
        let d_r : Fin (K'.n + r) := fc1tCast0 b_r
        have hemb_inj : Function.Injective (emb_r r hr) := Fin.castLE_injective _
        have hemb_cs : ∀ k : Fin (K'.n + r), emb_r (r + 1) hr1 k.castSucc = emb_r r hr k :=
          fun _ => Fin.ext rfl
        have hemb_last : emb_r (r + 1) hr1 (Fin.last (K'.n + r)) = M := Fin.ext rfl
        have hemb_a : emb_r r hr a_r = U := Fin.ext rfl
        have hemb_d : emb_r r hr d_r = B := Fin.ext rfl
        have hRepImage : ∀ (σ : Fin (K'.n + r) × Fin (K'.n + r) × Fin (K'.n + r) × Fin (K'.n + r))
            (tgt : Fin (K'.n + r)), tgt ∈ zhTetFinset σ →
            (zhTetFinset (fc1iMapTet4 (fc1iRepVert tgt) σ)).image (emb_r (r + 1) hr1) =
              insert M (((zhTetFinset σ).image (emb_r r hr)).erase (emb_r r hr tgt)) := by
          intro σ tgt htgt
          rw [hTetMap, ← Finset.image_comp]
          ext y
          simp only [Finset.mem_image, Function.comp_apply, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨k, hk, rfl⟩
            dsimp only [fc1iRepVert]
            by_cases hkt : k = tgt
            · subst hkt; simp only [↓reduceIte, hemb_last, true_or]
            · simp only [hkt, ↓reduceIte, hemb_cs]
              exact Or.inr ⟨fun hEq => hkt (hemb_inj hEq), k, hk, rfl⟩
          · rintro (rfl | ⟨hne, k, hk, rfl⟩)
            · refine ⟨tgt, htgt, ?_⟩
              simp only [fc1iRepVert, ↓reduceIte, hemb_last]
            · have hkt : k ≠ tgt := fun hEq => hne (hEq ▸ rfl)
              refine ⟨k, hk, ?_⟩
              simp only [fc1iRepVert, hkt, ↓reduceIte, hemb_cs]
        have hLHS : ((fc1tIterTets (r + 1) [t] (e_pref (r + 1) hr1)).map zhTetFinset).map
            (fun S => S.image (emb_r (r + 1) hr1)) =
            c2StepSet U B M (((fc1tIterTets r [t] (e_pref r hr)).map zhTetFinset).map
              (fun S => S.image (emb_r r hr))) := by
          change ((fc1tBisectTets (fc1tIterTets r [t] (e_pref r hr)) a_r d_r).map zhTetFinset).map
            (fun S => S.image (emb_r (r + 1) hr1)) = _
          unfold fc1tBisectTets
          dsimp only [c2StepSet]
          rw [List.map_flatMap, List.map_flatMap, List.flatMap_map, List.flatMap_map]
          refine List.flatMap_congr fun σ _ => ?_
          have hSplitIff : (U ∈ (zhTetFinset σ).image (emb_r r hr) ∧
              B ∈ (zhTetFinset σ).image (emb_r r hr)) ↔
              (a_r ∈ zhTetFinset σ ∧ d_r ∈ zhTetFinset σ) := by
            rw [← hemb_a, ← hemb_d, hemb_inj.mem_finset_image, hemb_inj.mem_finset_image]
          by_cases h : a_r ∈ zhTetFinset σ ∧ d_r ∈ zhTetFinset σ
          · have h' : U ∈ (zhTetFinset σ).image (emb_r r hr) ∧
                B ∈ (zhTetFinset σ).image (emb_r r hr) := hSplitIff.mpr h
            simp only [h, h', and_self, ↓reduceIte, List.map_cons, List.map_nil]
            rw [hRepImage σ d_r h.2, hRepImage σ a_r h.1, hemb_d, hemb_a]
          · have h' : ¬ (U ∈ (zhTetFinset σ).image (emb_r r hr) ∧
                B ∈ (zhTetFinset σ).image (emb_r r hr)) := fun hc => h (hSplitIff.mp hc)
            simp only [h, h', ↓reduceIte, List.map_cons, List.map_nil, hTetMap, ← Finset.image_comp]
            have hcomp : emb_r (r + 1) hr1 ∘ Fin.castSucc = emb_r r hr := funext hemb_cs
            rw [hcomp]
        rw [hLHS]
        have hIdxStep : idxPref (r + 1) hr1 = idxPref r hr ++ [j_cur] := rfl
        rw [hIdxStep, List.filter_append, List.filter_cons, List.filter_nil]
        by_cases hAct : u_r ∈ zhTetFinset t ∧ b_r ∈ zhTetFinset t
        · have hDec : decide (u_r ∈ zhTetFinset t ∧ b_r ∈ zhTetFinset t) = true := decide_eq_true hAct
          change c2StepSet U B M _ =
            (((idxPref r hr).filter _ ++ if decide (u_r ∈ zhTetFinset t ∧ b_r ∈ zhTetFinset t) = true
              then [j_cur] else []).foldl _ _)
          simp only [hDec, ↓reduceIte, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih hr]
          rfl
        · have hDec : decide (u_r ∈ zhTetFinset t ∧ b_r ∈ zhTetFinset t) = false :=
            decide_eq_false hAct
          have hNoop : c2StepSet U B M (((fc1tIterTets r [t] (e_pref r hr)).map zhTetFinset).map
              (fun S => S.image (emb_r r hr))) =
              ((fc1tIterTets r [t] (e_pref r hr)).map zhTetFinset).map (fun S => S.image (emb_r r hr)) := by
            have hNone : ∀ S ∈ ((fc1tIterTets r [t] (e_pref r hr)).map zhTetFinset).map
                (fun S => S.image (emb_r r hr)), ¬ (U ∈ S ∧ B ∈ S) := by
              rintro S hS ⟨hU, hB⟩
              rcases List.mem_map.mp hS with ⟨S₀, hS₀, rfl⟩
              rcases List.mem_map.mp hS₀ with ⟨σ, hσ, rfl⟩
              rw [← hemb_a, hemb_inj.mem_finset_image] at hU
              rw [← hemb_d, hemb_inj.mem_finset_image] at hB
              have hAncStep := (hPrefInd r hr).2.2.2.2.2.2.1 t σ hσ
              exact hAct ⟨hAncStep.1 u_r hU, hAncStep.1 b_r hB⟩
            have hStepId : ∀ (L : List (Finset (Fin K_bis.n))),
                (∀ S ∈ L, ¬ (U ∈ S ∧ B ∈ S)) → c2StepSet U B M L = L := by
              intro L hN
              induction L with
              | nil => rfl
              | cons hd tl ihL =>
                have hnhd : ¬ (U ∈ hd ∧ B ∈ hd) := hN hd List.mem_cons_self
                have hntl : ∀ S ∈ tl, ¬ (U ∈ S ∧ B ∈ S) :=
                  fun S hS => hN S (List.mem_cons_of_mem hd hS)
                change (if U ∈ hd ∧ B ∈ hd then [insert M (hd.erase B), insert M (hd.erase U)] else [hd]) ++
                  c2StepSet U B M tl = hd :: tl
                simp only [hnhd, ↓reduceIte, List.singleton_append]
                exact congrArg (hd :: ·) (ihL hntl)
            exact hStepId _ hNone
          rw [hNoop, ih hr]
          change _ = (((idxPref r hr).filter _ ++
            if decide (u_r ∈ zhTetFinset t ∧ b_r ∈ zhTetFinset t) = true then [j_cur] else []).foldl _ _)
          rw [hDec]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hEmbId : emb_r m_len le_rfl = id := by funext x; exact Fin.ext rfl
    have hMapId : ∀ L : List (Finset (Fin K_bis.n)), L.map (fun S => S.image id) = L := by
      intro L; simp only [Finset.image_id, List.map_id']
    have hIdxLen : ∀ (r : ℕ) (hr : r ≤ m_len), (idxPref r hr).length = r ∧
        ∀ (i : ℕ) (hi : i < (idxPref r hr).length),
          ((idxPref r hr)[i]'hi).val = i := by
      intro r; induction r with
      | zero => intro _; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | succ r ih =>
        intro hr1
        obtain ⟨hlen, hget⟩ := ih (Nat.le_of_succ_le hr1)
        have hStep : idxPref (r + 1) hr1 = idxPref r (Nat.le_of_succ_le hr1) ++ [⟨r, hr1⟩] := rfl
        refine ⟨by rw [hStep, List.length_append, hlen]; rfl, fun i hi => ?_⟩
        by_cases hlt : i < (idxPref r (Nat.le_of_succ_le hr1)).length
        · have hEq : (idxPref (r + 1) hr1)[i]'hi = (idxPref r (Nat.le_of_succ_le hr1))[i]'hlt :=
            List.getElem_append_left hlt
          rw [hEq]; exact hget i hlt
        · have hi_lt : i < r + 1 := by
            rw [hStep, List.length_append, hlen, List.length_singleton] at hi; exact hi
          have hi_eq : i = r := by rw [hlen] at hlt; omega
          have hle : (idxPref r (Nat.le_of_succ_le hr1)).length ≤ i := Nat.le_of_not_lt hlt
          have hEq : (idxPref (r + 1) hr1)[i]'hi =
              ([⟨r, hr1⟩] : List (Fin m_len))[i - (idxPref r (Nat.le_of_succ_le hr1)).length]'(by
                rw [List.length_singleton, hlen]; omega) :=
            List.getElem_append_right hle
          rw [hEq]; simp [hi_eq, hlen]
    have hIdxFull : idxPref m_len le_rfl = List.finRange m_len := by
      obtain ⟨hlen, hget⟩ := hIdxLen m_len le_rfl
      refine List.ext_getElem (by rw [hlen, List.length_finRange]) (fun i h1 h2 => ?_)
      apply Fin.ext
      rw [hget i h1, List.getElem_finRange]
      rfl
    have hAtM := hPrefFold m_len le_rfl
    have he_m : e_pref m_len le_rfl = e_fn := by funext j; rfl
    rw [he_m, hEmbId, hMapId, hIdxFull] at hAtM
    exact hAtM

  
  have hCast_mem_C2 : ∀ x : Fin K'.n, fc1tCast0 x ∈ C'₂_bis ↔ x ∈ C'₂ :=
    fun _ => hCast0_inj.mem_finset_image
  have hMid_nmem_C2 : ∀ j : Fin m_len, fc1tMidVert K'.n j ∉ C'₂_bis := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, _, hEq⟩
    exact hCast0_ne_mid u j hEq
  have hCast_nmem_Vlid : ∀ x : Fin K'.n, (fc1tCast0 x : Fin K_bis.n) ∉ V_lid := by
    intro x hx
    have hv : K'.n ≤ (fc1tCast0 x : Fin K_bis.n).val := (Finset.mem_filter.mp hx).2
    exact Nat.not_le_of_gt x.isLt hv
  have hMid_mem_Vlid : ∀ j : Fin m_len, fc1tMidVert K'.n j ∈ V_lid := by
    intro j
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [fc1tMidVert]
    exact Nat.le_add_right K'.n j.val

  
  have hLocalTax : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      let L := (subTets t).map zhTetFinset
      (∀ S ∈ L, (S ∩ V_lid).Nonempty →
        ∃ F_lid : Finset (Fin K_bis.n),
          F_lid.card = 3 ∧ F_lid ⊆ V_lid ∧ S ∩ V_lid ⊆ F_lid ∧
          (L.filter (fun σ => decide (F_lid ⊆ σ ∧ (σ ∩ C'₂_bis).Nonempty))).length = 1 ∧
          (L.filter (fun σ => decide (F_lid ⊆ σ ∧ Disjoint σ C'₂_bis))).length = 1) ∧
      (∀ j : Fin m_len, (e_fn j).1 ∈ zhTetFinset t → (e_fn j).2 ∈ zhTetFinset t →
        let U := fc1tCast0 (e_fn j).1
        let B := fc1tCast0 (e_fn j).2
        let M := fc1tMidVert K'.n j
        let lkC := (L.filter (fun σ => decide (M ∈ σ ∧ (σ ∩ C'₂_bis).Nonempty))).map (fun σ => σ \ {M})
        let lkE := (L.filter (fun σ => decide (M ∈ σ ∧ Disjoint σ C'₂_bis))).map (fun σ => σ \ {M})
        (∃ g ∈ lkC, U ∈ g) ∧
        (∀ g₁ ∈ lkC, ∀ x ∈ g₁, Relation.ReflTransGen (c2LinkRel lkC) x U) ∧
        (∃ g ∈ lkE, B ∈ g) ∧
        (∀ g₁ ∈ lkE, ∀ x ∈ g₁, Relation.ReflTransGen (c2LinkRel lkE) x B)) := by
    intro t ht ht_ne
    let act_t := (List.finRange m_len).filter (fun j =>
      decide ((e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t))
    let U_list := (List.finRange K'.n).filter (fun u => decide (u ∈ zhTetFinset t ∧ u ∈ C'₂))
    let B_bdry := (List.finRange K'.n).filter (fun b =>
      decide (b ∈ zhTetFinset t ∧ b ∉ C'₂ ∧ b ∈ cut2epmBdryVerts K'))
    let B_int := (List.finRange K'.n).filter (fun b =>
      decide (b ∈ zhTetFinset t ∧ b ∉ C'₂ ∧ b ∉ cut2epmBdryVerts K'))
    let B_list := B_bdry ++ B_int
    let V0_list := U_list ++ B_list
    let L_verts : List (Fin K_bis.n) :=
      (V0_list.map fc1tCast0) ++ (act_t.map (fc1tMidVert K'.n))
    have hMapFinRange : (List.finRange m_len).map e_fn = cut2epmCrossEdges K' C'₂ := by
      refine List.ext_getElem (by simp [m_len]) (fun i h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
    have hStageFilter : ∀ (Q_B : Fin K'.n → Bool) (L_b : List (Fin K'.n)),
        (((L_b.filter Q_B).flatMap (fun b =>
          ((List.finRange K'.n).filter (fun u =>
            decide (u ∈ C'₂ ∧ ∃ t' ∈ K'.tets, u ∈ zhTetFinset t' ∧ b ∈ zhTetFinset t'))).map
              (fun u => (u, b)))).filter
          (fun p => decide (p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t))) =
        ((L_b.filter (fun b => decide (b ∈ zhTetFinset t) && Q_B b)).flatMap
          (fun b => U_list.map (fun u => (u, b)))) := by
      intro Q_B L_b
      induction L_b with
      | nil => rfl
      | cons b tl ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hQ : Q_B b = true
        · simp only [hQ, ↓reduceIte, List.flatMap_cons, List.filter_append, ih]
          by_cases hb : b ∈ zhTetFinset t
          · have hCond : (decide (b ∈ zhTetFinset t) && Bool.true) = true := by
              simp [decide_eq_true hb]
            simp only [hCond, ↓reduceIte, List.flatMap_cons]
            refine congrArg (· ++ _) ?_
            rw [List.filter_map]
            refine congrArg (List.map (fun u => (u, b))) ?_
            rw [List.filter_filter]
            refine List.filter_congr fun u _ => ?_
            apply Bool.eq_iff_iff.mpr
            simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨fun ⟨⟨hu_t, _⟩, hu_C, _⟩ => ⟨hu_t, hu_C⟩,
              fun ⟨hu_t, hu_C⟩ => ⟨⟨hu_t, hb⟩, hu_C, t, ht, hu_t, hb⟩⟩
          · have hCond : (decide (b ∈ zhTetFinset t) && Bool.true) = false := by
              simp [decide_eq_false hb]
            simp only [hCond, Bool.false_eq_true, ↓reduceIte]
            have hEmpty : (((List.finRange K'.n).filter (fun u =>
                decide (u ∈ C'₂ ∧ ∃ t' ∈ K'.tets, u ∈ zhTetFinset t' ∧ b ∈ zhTetFinset t'))).map
                  (fun u => (u, b))).filter
                (fun p => decide (p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t)) = [] := by
              refine List.filter_eq_nil_iff.mpr fun p hp => ?_
              rcases List.mem_map.mp hp with ⟨u, _, rfl⟩
              simp [hb]
            rw [hEmpty, List.nil_append]
        · have hQf : Q_B b = false := Bool.eq_false_iff.mpr hQ
          simp only [hQf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]
    have hActMap : act_t.map e_fn = B_list.flatMap (fun b => U_list.map (fun u => (u, b))) := by
      have h1 : act_t.map e_fn = (cut2epmCrossEdges K' C'₂).filter
          (fun p => decide (p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t)) := by
        have h2 := congrArg (List.filter
          (fun p => decide (p.1 ∈ zhTetFinset t ∧ p.2 ∈ zhTetFinset t))) hMapFinRange.symm
        rw [List.filter_map] at h2
        exact h2.symm
      rw [h1]
      unfold cut2epmCrossEdges cut2epmBdryCrossEdges cut2epmIntCrossEdges
      rw [List.filter_append, hStageFilter, hStageFilter]
      dsimp only [B_list]
      rw [List.flatMap_append]
      have hB1 : (List.finRange K'.n).filter (fun b =>
          decide (b ∈ zhTetFinset t) && decide (b ∉ C'₂ ∧ b ∈ cut2epmBdryVerts K')) = B_bdry := by
        refine List.filter_congr fun b _ => ?_
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hB2 : (List.finRange K'.n).filter (fun b =>
          decide (b ∈ zhTetFinset t) && decide (b ∉ C'₂ ∧ b ∉ cut2epmBdryVerts K')) = B_int := by
        refine List.filter_congr fun b _ => ?_
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hB1, hB2]
    have hU_nodup : U_list.Nodup := (List.nodup_finRange K'.n).filter _
    have hB_nodup : B_list.Nodup := by
      refine List.nodup_append.mpr ⟨(List.nodup_finRange K'.n).filter _,
        (List.nodup_finRange K'.n).filter _, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hx' := ( of_decide_eq_true (List.mem_filter.mp hx).2 ).2.2
      have hy' := ( of_decide_eq_true (List.mem_filter.mp hy).2 ).2.2
      exact hy' hx'
    have hU_fin : U_list.toFinset = zhTetFinset t ∩ C'₂ := by
      ext x
      simp only [U_list, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Finset.mem_inter]
    have hB_fin : B_list.toFinset = zhTetFinset t \ C'₂ := by
      ext x
      simp only [B_list, B_bdry, B_int, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_sdiff]
      constructor
      · rintro (⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩) <;> exact ⟨hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        by_cases hxB : x ∈ cut2epmBdryVerts K'
        · exact Or.inl ⟨hx1, hx2, hxB⟩
        · exact Or.inr ⟨hx1, hx2, hxB⟩
    have hV0_nodup : V0_list.Nodup := by
      refine List.nodup_append.mpr ⟨hU_nodup, hB_nodup, fun u hu b hb hub => ?_⟩
      subst hub
      have huC : u ∈ C'₂ := (Finset.mem_inter.mp (hU_fin ▸ List.mem_toFinset.mpr hu)).2
      have hbnC : u ∉ C'₂ := (Finset.mem_sdiff.mp (hB_fin ▸ List.mem_toFinset.mpr hb)).2
      exact hbnC huC
    have hV0_fin : V0_list.toFinset = zhTetFinset t := by
      dsimp only [V0_list]
      rw [List.toFinset_append, hU_fin, hB_fin]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ C'₂ <;> simp [hx]
    have hLverts_nodup : L_verts.Nodup := by
      refine List.nodup_append.mpr ⟨hV0_nodup.map hCast0_inj,
        ((List.nodup_finRange m_len).filter _).map hMid_inj, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      rcases List.mem_map.mp hq₁ with ⟨x, _, rfl⟩
      rcases List.mem_map.mp hq₂ with ⟨j, _, rfl⟩
      exact hCast0_ne_mid x j hEq
    have hU_len_eq : U_list.length = (zhTetFinset t ∩ C'₂).card := by
      rw [← hU_fin, List.toFinset_card_of_nodup hU_nodup]
    have hB_len_eq : B_list.length = (zhTetFinset t \ C'₂).card := by
      rw [← hB_fin, List.toFinset_card_of_nodup hB_nodup]
    have hLenSum : U_list.length + B_list.length = 4 := by
      rw [hU_len_eq, hB_len_eq, Finset.card_inter_add_card_sdiff, hFC1.2.2.1 t ht]
    have hU_pos : 1 ≤ U_list.length := by rw [hU_len_eq]; exact Finset.card_pos.mpr ht_ne
    have hB_pos : 1 ≤ B_list.length := by
      rw [hB_len_eq]; exact Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr (hNotSub t ht))
    have hCases : (U_list.length = 1 ∧ B_list.length = 3) ∨
        (U_list.length = 3 ∧ B_list.length = 1) ∨
        (U_list.length = 2 ∧ B_list.length = 2) := by omega
    have hActMem : ∀ j : Fin m_len,
        ((e_fn j).1 ∈ zhTetFinset t ∧ (e_fn j).2 ∈ zhTetFinset t) ↔ j ∈ act_t := by
      intro j
      simp only [act_t, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    rcases hCases with ⟨hUl, hBl⟩ | ⟨hUl, hBl⟩ | ⟨hUl, hBl⟩
    · 
      obtain ⟨u₀, hU_eq⟩ : ∃ u₀, U_list = [u₀] := by
        rcases U_list with _ | ⟨u₀, _ | _⟩ <;> simp at hUl; exact ⟨u₀, rfl⟩
      obtain ⟨b₀, b₁, b₂, hB_eq⟩ : ∃ b₀ b₁ b₂, B_list = [b₀, b₁, b₂] := by
        rcases B_list with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;> simp at hBl
        exact ⟨b₀, b₁, b₂, rfl⟩
      rw [hU_eq, hB_eq] at hActMap
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.singleton_append, List.append_nil] at hActMap
      obtain ⟨j₀, j₁, j₂, hAct_eq, hj₀, hj₁, hj₂⟩ :
          ∃ j₀ j₁ j₂, act_t = [j₀, j₁, j₂] ∧
            e_fn j₀ = (u₀, b₀) ∧ e_fn j₁ = (u₀, b₁) ∧ e_fn j₂ = (u₀, b₂) := by
        rcases h : act_t with _ | ⟨j₀, _ | ⟨j₁, _ | ⟨j₂, _ | _⟩⟩⟩ <;>
          rw [h] at hActMap <;> simp at hActMap
        exact ⟨j₀, j₁, j₂, rfl, hActMap.1, hActMap.2.1, hActMap.2.2⟩
      let vec7 : List (Fin K_bis.n) :=
        [fc1tCast0 u₀, fc1tCast0 b₀, fc1tCast0 b₁, fc1tCast0 b₂,
         fc1tMidVert K'.n j₀, fc1tMidVert K'.n j₁, fc1tMidVert K'.n j₂]
      have hLv_eq : L_verts = vec7 := by simp [L_verts, V0_list, hU_eq, hB_eq, hAct_eq, vec7]
      have hvec_nodup : vec7.Nodup := hLv_eq ▸ hLverts_nodup
      let f : Fin 7 → Fin K_bis.n := fun i => vec7[i.val]'(by simp [vec7])
      have hf : Function.Injective f := fun i₁ i₂ hEq =>
        Fin.ext ((List.Nodup.getElem_inj_iff hvec_nodup).mp hEq)
      have hu₀_C : u₀ ∈ C'₂ := by
        have hm : u₀ ∈ zhTetFinset t ∩ C'₂ := by rw [← hU_fin, hU_eq]; simp
        exact (Finset.mem_inter.mp hm).2
      have hb_nC : b₀ ∉ C'₂ ∧ b₁ ∉ C'₂ ∧ b₂ ∉ C'₂ := by
        have hm : ∀ b ∈ ([b₀, b₁, b₂] : List (Fin K'.n)), b ∉ C'₂ := by
          intro b hb
          have hb' : b ∈ zhTetFinset t \ C'₂ := by rw [← hB_fin, hB_eq]; exact List.mem_toFinset.mpr hb
          exact (Finset.mem_sdiff.mp hb').2
        exact ⟨hm b₀ (by simp), hm b₁ (by simp), hm b₂ (by simp)⟩
      have hC2_f : ∀ i : Fin 7, f i ∈ C'₂_bis ↔ i ∈ ({0} : Finset (Fin 7)) := by
        intro i
        fin_cases i <;>
          simp [f, vec7, hCast_mem_C2, hMid_nmem_C2, hu₀_C, hb_nC.1, hb_nC.2.1, hb_nC.2.2]
      have hVlid_f : ∀ i : Fin 7, f i ∈ V_lid ↔ i ∈ ({4, 5, 6} : Finset (Fin 7)) := by
        intro i
        fin_cases i <;> simp [f, vec7, hCast_nmem_Vlid, hMid_mem_Vlid]
      have hInitSet : (zhTetFinset t).image fc1tCast0 = ({0, 1, 2, 3} : Finset (Fin 7)).image f := by
        rw [← hV0_fin]
        have hV0_eq : V0_list = [u₀, b₀, b₁, b₂] := by simp [V0_list, hU_eq, hB_eq]
        rw [hV0_eq]
        ext q; simp [f, vec7]
      let L_7 := [((0 : Fin 7), (1 : Fin 7), (4 : Fin 7)), (0, 2, 5), (0, 3, 6)].foldl
        (fun acc tr => c2StepSet tr.1 tr.2.1 tr.2.2 acc) [{0, 1, 2, 3}]
      have hL_eq : (subTets t).map zhTetFinset = L_7.map (fun S => S.image f) := by
        rw [hSubMapFold t]
        change act_t.foldl _ _ = _
        rw [hAct_eq]
        simp only [L_7, List.foldl_cons, List.foldl_nil, hj₀, hj₁, hj₂]
        rw [c2_map_step hf, c2_map_step hf, c2_map_step hf, List.map_cons, List.map_nil, hInitSet]
        rfl
      obtain ⟨hTax1, hTax2⟩ := c2_transport_tax {0} {4, 5, 6}
        [(0, 1, 4), (0, 2, 5), (0, 3, 6)] [{4, 5, 6}] L_7 c2_spec_13 f hf hC2_f hVlid_f
      refine ⟨?_, ?_⟩
      · rw [hL_eq]; exact hTax1
      · intro j hj1 hj2
        have hj_mem : j ∈ [j₀, j₁, j₂] := hAct_eq ▸ (hActMem j).mp ⟨hj1, hj2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_mem
        dsimp only; rw [hL_eq]
        rcases hj_mem with rfl | rfl | rfl
        · simpa [f, vec7, hj₀] using hTax2 (0, 1, 4) (by simp)
        · simpa [f, vec7, hj₁] using hTax2 (0, 2, 5) (by simp)
        · simpa [f, vec7, hj₂] using hTax2 (0, 3, 6) (by simp)
    · 
      obtain ⟨u₀, u₁, u₂, hU_eq⟩ : ∃ u₀ u₁ u₂, U_list = [u₀, u₁, u₂] := by
        rcases U_list with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | _⟩⟩⟩ <;> simp at hUl
        exact ⟨u₀, u₁, u₂, rfl⟩
      obtain ⟨b₀, hB_eq⟩ : ∃ b₀, B_list = [b₀] := by
        rcases B_list with _ | ⟨b₀, _ | _⟩ <;> simp at hBl; exact ⟨b₀, rfl⟩
      rw [hU_eq, hB_eq] at hActMap
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil] at hActMap
      obtain ⟨j₀, j₁, j₂, hAct_eq, hj₀, hj₁, hj₂⟩ :
          ∃ j₀ j₁ j₂, act_t = [j₀, j₁, j₂] ∧
            e_fn j₀ = (u₀, b₀) ∧ e_fn j₁ = (u₁, b₀) ∧ e_fn j₂ = (u₂, b₀) := by
        rcases h : act_t with _ | ⟨j₀, _ | ⟨j₁, _ | ⟨j₂, _ | _⟩⟩⟩ <;>
          rw [h] at hActMap <;> simp at hActMap
        exact ⟨j₀, j₁, j₂, rfl, hActMap.1, hActMap.2.1, hActMap.2.2⟩
      let vec7 : List (Fin K_bis.n) :=
        [fc1tCast0 u₀, fc1tCast0 u₁, fc1tCast0 u₂, fc1tCast0 b₀,
         fc1tMidVert K'.n j₀, fc1tMidVert K'.n j₁, fc1tMidVert K'.n j₂]
      have hLv_eq : L_verts = vec7 := by simp [L_verts, V0_list, hU_eq, hB_eq, hAct_eq, vec7]
      have hvec_nodup : vec7.Nodup := hLv_eq ▸ hLverts_nodup
      let f : Fin 7 → Fin K_bis.n := fun i => vec7[i.val]'(by simp [vec7])
      have hf : Function.Injective f := fun i₁ i₂ hEq =>
        Fin.ext ((List.Nodup.getElem_inj_iff hvec_nodup).mp hEq)
      have hu_C : u₀ ∈ C'₂ ∧ u₁ ∈ C'₂ ∧ u₂ ∈ C'₂ := by
        have hm : ∀ u ∈ ([u₀, u₁, u₂] : List (Fin K'.n)), u ∈ C'₂ := by
          intro u hu
          have hu' : u ∈ zhTetFinset t ∩ C'₂ := by rw [← hU_fin, hU_eq]; exact List.mem_toFinset.mpr hu
          exact (Finset.mem_inter.mp hu').2
        exact ⟨hm u₀ (by simp), hm u₁ (by simp), hm u₂ (by simp)⟩
      have hb₀_nC : b₀ ∉ C'₂ := by
        have hm : b₀ ∈ zhTetFinset t \ C'₂ := by rw [← hB_fin, hB_eq]; simp
        exact (Finset.mem_sdiff.mp hm).2
      have hC2_f : ∀ i : Fin 7, f i ∈ C'₂_bis ↔ i ∈ ({0, 1, 2} : Finset (Fin 7)) := by
        intro i
        fin_cases i <;>
          simp [f, vec7, hCast_mem_C2, hMid_nmem_C2, hu_C.1, hu_C.2.1, hu_C.2.2, hb₀_nC]
      have hVlid_f : ∀ i : Fin 7, f i ∈ V_lid ↔ i ∈ ({4, 5, 6} : Finset (Fin 7)) := by
        intro i
        fin_cases i <;> simp [f, vec7, hCast_nmem_Vlid, hMid_mem_Vlid]
      have hInitSet : (zhTetFinset t).image fc1tCast0 = ({0, 1, 2, 3} : Finset (Fin 7)).image f := by
        rw [← hV0_fin]
        have hV0_eq : V0_list = [u₀, u₁, u₂, b₀] := by simp [V0_list, hU_eq, hB_eq]
        rw [hV0_eq]
        ext q; simp [f, vec7]
      let L_7 := [((0 : Fin 7), (3 : Fin 7), (4 : Fin 7)), (1, 3, 5), (2, 3, 6)].foldl
        (fun acc tr => c2StepSet tr.1 tr.2.1 tr.2.2 acc) [{0, 1, 2, 3}]
      have hL_eq : (subTets t).map zhTetFinset = L_7.map (fun S => S.image f) := by
        rw [hSubMapFold t]
        change act_t.foldl _ _ = _
        rw [hAct_eq]
        simp only [L_7, List.foldl_cons, List.foldl_nil, hj₀, hj₁, hj₂]
        rw [c2_map_step hf, c2_map_step hf, c2_map_step hf, List.map_cons, List.map_nil, hInitSet]
        rfl
      obtain ⟨hTax1, hTax2⟩ := c2_transport_tax {0, 1, 2} {4, 5, 6}
        [(0, 3, 4), (1, 3, 5), (2, 3, 6)] [{4, 5, 6}] L_7 c2_spec_31 f hf hC2_f hVlid_f
      refine ⟨?_, ?_⟩
      · rw [hL_eq]; exact hTax1
      · intro j hj1 hj2
        have hj_mem : j ∈ [j₀, j₁, j₂] := hAct_eq ▸ (hActMem j).mp ⟨hj1, hj2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_mem
        dsimp only; rw [hL_eq]
        rcases hj_mem with rfl | rfl | rfl
        · simpa [f, vec7, hj₀] using hTax2 (0, 3, 4) (by simp)
        · simpa [f, vec7, hj₁] using hTax2 (1, 3, 5) (by simp)
        · simpa [f, vec7, hj₂] using hTax2 (2, 3, 6) (by simp)
    · 
      obtain ⟨u₀, u₁, hU_eq⟩ : ∃ u₀ u₁, U_list = [u₀, u₁] := by
        rcases U_list with _ | ⟨u₀, _ | ⟨u₁, _ | _⟩⟩ <;> simp at hUl
        exact ⟨u₀, u₁, rfl⟩
      obtain ⟨b₀, b₁, hB_eq⟩ : ∃ b₀ b₁, B_list = [b₀, b₁] := by
        rcases B_list with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩ <;> simp at hBl
        exact ⟨b₀, b₁, rfl⟩
      rw [hU_eq, hB_eq] at hActMap
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil] at hActMap
      obtain ⟨j₀, j₁, j₂, j₃, hAct_eq, hj₀, hj₁, hj₂, hj₃⟩ :
          ∃ j₀ j₁ j₂ j₃, act_t = [j₀, j₁, j₂, j₃] ∧
            e_fn j₀ = (u₀, b₀) ∧ e_fn j₁ = (u₁, b₀) ∧
            e_fn j₂ = (u₀, b₁) ∧ e_fn j₃ = (u₁, b₁) := by
        rcases h : act_t with _ | ⟨j₀, _ | ⟨j₁, _ | ⟨j₂, _ | ⟨j₃, _ | _⟩⟩⟩⟩ <;>
          rw [h] at hActMap <;> simp at hActMap
        exact ⟨j₀, j₁, j₂, j₃, rfl, hActMap.1, hActMap.2.1, hActMap.2.2.1, hActMap.2.2.2⟩
      let vec8 : List (Fin K_bis.n) :=
        [fc1tCast0 u₀, fc1tCast0 u₁, fc1tCast0 b₀, fc1tCast0 b₁,
         fc1tMidVert K'.n j₀, fc1tMidVert K'.n j₁, fc1tMidVert K'.n j₂, fc1tMidVert K'.n j₃]
      have hLv_eq : L_verts = vec8 := by simp [L_verts, V0_list, hU_eq, hB_eq, hAct_eq, vec8]
      have hvec_nodup : vec8.Nodup := hLv_eq ▸ hLverts_nodup
      let f : Fin 8 → Fin K_bis.n := fun i => vec8[i.val]'(by simp [vec8])
      have hf : Function.Injective f := fun i₁ i₂ hEq =>
        Fin.ext ((List.Nodup.getElem_inj_iff hvec_nodup).mp hEq)
      have hu_C : u₀ ∈ C'₂ ∧ u₁ ∈ C'₂ := by
        have hm : ∀ u ∈ ([u₀, u₁] : List (Fin K'.n)), u ∈ C'₂ := by
          intro u hu
          have hu' : u ∈ zhTetFinset t ∩ C'₂ := by rw [← hU_fin, hU_eq]; exact List.mem_toFinset.mpr hu
          exact (Finset.mem_inter.mp hu').2
        exact ⟨hm u₀ (by simp), hm u₁ (by simp)⟩
      have hb_nC : b₀ ∉ C'₂ ∧ b₁ ∉ C'₂ := by
        have hm : ∀ b ∈ ([b₀, b₁] : List (Fin K'.n)), b ∉ C'₂ := by
          intro b hb
          have hb' : b ∈ zhTetFinset t \ C'₂ := by rw [← hB_fin, hB_eq]; exact List.mem_toFinset.mpr hb
          exact (Finset.mem_sdiff.mp hb').2
        exact ⟨hm b₀ (by simp), hm b₁ (by simp)⟩
      have hC2_f : ∀ i : Fin 8, f i ∈ C'₂_bis ↔ i ∈ ({0, 1} : Finset (Fin 8)) := by
        intro i
        fin_cases i <;>
          simp [f, vec8, hCast_mem_C2, hMid_nmem_C2, hu_C.1, hu_C.2, hb_nC.1, hb_nC.2]
      have hVlid_f : ∀ i : Fin 8, f i ∈ V_lid ↔ i ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by
        intro i
        fin_cases i <;> simp [f, vec8, hCast_nmem_Vlid, hMid_mem_Vlid]
      have hInitSet : (zhTetFinset t).image fc1tCast0 = ({0, 1, 2, 3} : Finset (Fin 8)).image f := by
        rw [← hV0_fin]
        have hV0_eq : V0_list = [u₀, u₁, b₀, b₁] := by simp [V0_list, hU_eq, hB_eq]
        rw [hV0_eq]
        ext q; simp [f, vec8]
      let L_8 := [((0 : Fin 8), (2 : Fin 8), (4 : Fin 8)), (1, 2, 5), (0, 3, 6), (1, 3, 7)].foldl
        (fun acc tr => c2StepSet tr.1 tr.2.1 tr.2.2 acc) [{0, 1, 2, 3}]
      have hL_eq : (subTets t).map zhTetFinset = L_8.map (fun S => S.image f) := by
        rw [hSubMapFold t]
        change act_t.foldl _ _ = _
        rw [hAct_eq]
        simp only [L_8, List.foldl_cons, List.foldl_nil, hj₀, hj₁, hj₂, hj₃]
        rw [c2_map_step hf, c2_map_step hf, c2_map_step hf, c2_map_step hf,
          List.map_cons, List.map_nil, hInitSet]
        rfl
      obtain ⟨hTax1, hTax2⟩ := c2_transport_tax {0, 1} {4, 5, 6, 7}
        [(0, 2, 4), (1, 2, 5), (0, 3, 6), (1, 3, 7)] [{4, 6, 7}, {4, 5, 7}]
        L_8 c2_spec_22 f hf hC2_f hVlid_f
      refine ⟨?_, ?_⟩
      · rw [hL_eq]; exact hTax1
      · intro j hj1 hj2
        have hj_mem : j ∈ [j₀, j₁, j₂, j₃] := hAct_eq ▸ (hActMem j).mp ⟨hj1, hj2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_mem
        dsimp only; rw [hL_eq]
        rcases hj_mem with rfl | rfl | rfl | rfl
        · simpa [f, vec8, hj₀] using hTax2 (0, 2, 4) (by simp)
        · simpa [f, vec8, hj₁] using hTax2 (1, 2, 5) (by simp)
        · simpa [f, vec8, hj₂] using hTax2 (0, 3, 6) (by simp)
        · simpa [f, vec8, hj₃] using hTax2 (1, 3, 7) (by simp)

  
  have hTets_inj_on : ∀ t₁ ∈ K'.tets, ∀ t₂ ∈ K'.tets,
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hEqSet
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
    have hi₁_map : i₁ < (K'.tets.map zhTetFinset).length := by rwa [List.length_map]
    have hi₂_map : i₂ < (K'.tets.map zhTetFinset).length := by rwa [List.length_map]
    have hMapEq : (K'.tets.map zhTetFinset)[i₁]'hi₁_map = (K'.tets.map zhTetFinset)[i₂]'hi₂_map := by
      simp only [List.getElem_map]; exact hEqSet
    have hIdxEq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hFC1.2.1).mp hMapEq
    subst hIdxEq; rfl

  have hTets_nodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hFC1.2.1

  have hLidParentUnique : ∀ (F_lid : Finset (Fin K_bis.n)),
      F_lid.card = 3 → F_lid ⊆ V_lid →
      ∀ t₁ ∈ K'.tets, ∀ σ₁ ∈ subTets t₁, F_lid ⊆ zhTetFinset σ₁ →
      ∀ t₂ ∈ K'.tets, ∀ σ₂ ∈ subTets t₂, F_lid ⊆ zhTetFinset σ₂ →
      t₁ = t₂ := by
    intro F_lid hCard hSubV t₁ ht₁ σ₁ hσ₁ hF₁ t₂ ht₂ σ₂ hσ₂ hF₂
    let J_F : Finset (Fin m_len) := Finset.univ.filter (fun j => fc1tMidVert K'.n j ∈ F_lid)
    have hF_img : F_lid = J_F.image (fc1tMidVert K'.n) := by
      ext q
      simp only [J_F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hq
        have hqV : K'.n ≤ q.val := (Finset.mem_filter.mp (hSubV hq)).2
        have hlt : q.val - K'.n < m_len := by have := q.isLt; dsimp only [K_bis, cut2epmBisMan, fc1tIterMan, m_len] at this; omega
        let j : Fin m_len := ⟨q.val - K'.n, hlt⟩
        have hqj : fc1tMidVert K'.n j = q := Fin.ext (by dsimp only [fc1tMidVert, j]; omega)
        exact ⟨j, hqj ▸ hq, hqj⟩
      · rintro ⟨j, hj, rfl⟩; exact hj
    have hJ_card : J_F.card = 3 := by
      rw [hF_img, Finset.card_image_of_injective _ hMid_inj] at hCard
      exact hCard
    let I := zhTetFinset t₁ ∩ zhTetFinset t₂
    have he_inj : Function.Injective e_fn := fun j₁ j₂ hEq =>
      Fin.ext ((List.Nodup.getElem_inj_iff hNodupCross).mp hEq)
    have hImgSub : J_F.image e_fn ⊆ (I ∩ C'₂) ×ˢ (I \ C'₂) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have hmv_F : fc1tMidVert K'.n j ∈ F_lid := (Finset.mem_filter.mp hj).2
      have h1 := (hAnc_bis t₁ σ₁ hσ₁).2 j (hF₁ hmv_F)
      have h2 := (hAnc_bis t₂ σ₂ hσ₂).2 j (hF₂ hmv_F)
      have hC := hCrossProps j
      exact Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1.1, h2.1⟩, hC.1⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h1.2, h2.2⟩, hC.2.1⟩⟩
    have hProdCard : 3 ≤ (I ∩ C'₂).card * (I \ C'₂).card := by
      have hc := Finset.card_le_card hImgSub
      rw [Finset.card_image_of_injective _ he_inj, hJ_card, Finset.card_product] at hc
      exact hc
    have hSumCard : 4 ≤ I.card := by
      rw [← Finset.card_inter_add_card_sdiff I C'₂]
      have hArith : ∀ a b : ℕ, 3 ≤ a * b → 4 ≤ a + b := by
        intro a b hab
        rcases a with _ | _ | _ | _ | a
        · simp at hab
        · simp at hab; omega
        · rw [show 2 * b = b + b by ring] at hab; omega
        · rw [show 3 * b = b + b + b by ring] at hab; omega
        · omega
      exact hArith _ _ hProdCard
    have hI_eq1 : I = zhTetFinset t₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hFC1.2.2.1 t₁ ht₁]; exact hSumCard)
    have hI_eq2 : I = zhTetFinset t₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hFC1.2.2.1 t₂ ht₂]; exact hSumCard)
    exact hTets_inj_on t₁ ht₁ t₂ ht₂ (hI_eq1.symm.trans hI_eq2)

  have hFlatMapSingle : ∀ {α β : Type} [DecidableEq α] (L : List α) (f : α → List β) (t : α),
      L.Nodup → t ∈ L → (∀ t' ∈ L, t' ≠ t → f t' = []) → L.flatMap f = f t := by
    intro α β _ L f t hNodup ht hZero
    induction L with
    | nil => cases ht
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hNodup with ⟨hhd_ntl, htl_nodup⟩
      by_cases hEq : t = hd
      · subst hEq
        rw [List.flatMap_cons]
        have htl_nil : tl.flatMap f = [] :=
          List.flatMap_eq_nil_iff.mpr fun t' ht' => hZero t' (List.mem_cons_of_mem _ ht')
            (fun h => hhd_ntl (h ▸ ht'))
        rw [htl_nil, List.append_nil]
      · have ht_tl : t ∈ tl := (List.mem_cons.mp ht).resolve_left hEq
        rw [List.flatMap_cons, hZero hd List.mem_cons_self (Ne.symm hEq), List.nil_append]
        exact ih htl_nodup ht_tl (fun t' ht' hne => hZero t' (List.mem_cons_of_mem _ ht') hne)

  
  have hLidTax_15b : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      ∀ τ ∈ subTets t, (zhTetFinset τ ∩ V_lid).Nonempty →
        ∃ F_lid : Finset (Fin K_bis.n),
          F_lid.card = 3 ∧ F_lid ⊆ V_lid ∧ zhTetFinset τ ∩ V_lid ⊆ F_lid ∧
          (K_bis.tets.filter (fun σ =>
            decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty))).length = 1 ∧
          (T_ext_raw.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ))).length = 1 := by
    intro t ht ht_ne τ hτ hτ_ne
    have hS_mem : zhTetFinset τ ∈ (subTets t).map zhTetFinset := List.mem_map_of_mem hτ
    obtain ⟨F_lid, hCard, hSubV, hSubF, hLocC, hLocE⟩ :=
      (hLocalTax t ht ht_ne).1 (zhTetFinset τ) hS_mem hτ_ne
    obtain ⟨σ_wit_S, hσ_wit_mem, hF_sub_wit⟩ : ∃ σ ∈ subTets t, F_lid ⊆ zhTetFinset σ := by
      have hne_list : (((subTets t).map zhTetFinset).filter
          (fun σ => decide (F_lid ⊆ σ ∧ (σ ∩ C'₂_bis).Nonempty))) ≠ [] := by
        intro hNil; rw [hNil] at hLocC; exact absurd hLocC (by simp)
      obtain ⟨S₀, hS₀⟩ := List.exists_mem_of_ne_nil _ hne_list
      rcases List.mem_filter.mp hS₀ with ⟨hS₀_map, hS₀_dec⟩
      rcases List.mem_map.mp hS₀_map with ⟨σ₀, hσ₀, rfl⟩
      exact ⟨σ₀, hσ₀, (of_decide_eq_true hS₀_dec).1⟩
    refine ⟨F_lid, hCard, hSubV, hSubF, ?_, ?_⟩
    · change ((fc1tIterMan K' m_len e_fn).tets.filter _).length = 1
      have he_m : e_pref m_len le_rfl = e_fn := by funext j; rfl
      rw [← he_m, hFlat_bis, he_m]
      change ((K'.tets.flatMap subTets).filter _).length = 1
      rw [List.filter_flatMap]
      have hOnlyT : K'.tets.flatMap (fun t' => (subTets t').filter (fun σ =>
          decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty))) =
          (subTets t).filter (fun σ =>
            decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty)) := by
        refine hFlatMapSingle K'.tets _ t hTets_nodup ht (fun t' ht' hne => ?_)
        refine List.filter_eq_nil_iff.mpr fun σ' hσ' hDec => hne ?_
        exact hLidParentUnique F_lid hCard hSubV t' ht' σ' hσ' (of_decide_eq_true hDec).1
          t ht σ_wit_S hσ_wit_mem hF_sub_wit
      rw [hOnlyT]
      rw [List.filter_map, List.length_map] at hLocC
      exact hLocC
    · dsimp only [T_ext_raw, cut2epmExtTetsRaw]
      rw [List.filter_filter]
      have hCongr : K_bis.tets.filter (fun σ =>
          decide (F_lid ⊆ zhTetFinset σ) && decide (Disjoint (zhTetFinset σ) C'₂_bis)) =
          K_bis.tets.filter (fun σ =>
            decide (F_lid ⊆ zhTetFinset σ ∧ Disjoint (zhTetFinset σ) C'₂_bis)) := by
        refine List.filter_congr fun σ _ => ?_
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hCongr]
      change ((fc1tIterMan K' m_len e_fn).tets.filter _).length = 1
      have he_m : e_pref m_len le_rfl = e_fn := by funext j; rfl
      rw [← he_m, hFlat_bis, he_m]
      change ((K'.tets.flatMap subTets).filter _).length = 1
      rw [List.filter_flatMap]
      have hOnlyT : K'.tets.flatMap (fun t' => (subTets t').filter (fun σ =>
          decide (F_lid ⊆ zhTetFinset σ ∧ Disjoint (zhTetFinset σ) C'₂_bis))) =
          (subTets t).filter (fun σ =>
            decide (F_lid ⊆ zhTetFinset σ ∧ Disjoint (zhTetFinset σ) C'₂_bis)) := by
        refine hFlatMapSingle K'.tets _ t hTets_nodup ht (fun t' ht' hne => ?_)
        refine List.filter_eq_nil_iff.mpr fun σ' hσ' hDec => hne ?_
        exact hLidParentUnique F_lid hCard hSubV t' ht' σ' hσ' (of_decide_eq_true hDec).1
          t ht σ_wit_S hσ_wit_mem hF_sub_wit
      rw [hOnlyT]
      rw [List.filter_map, List.length_map] at hLocE
      exact hLocE

  
  have hLidGlobal_16 : ∀ F_lid : Finset (Fin K_bis.n), F_lid.card = 3 → F_lid ⊆ V_lid →
      (∃ τ ∈ K_bis.tets, F_lid ⊆ zhTetFinset τ) →
      ¬ K_bis.isBdryFace F_lid ∧
      (K_bis.tets.filter (fun σ =>
        decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty))).length = 1 ∧
      (T_ext_raw.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ))).length = 1 := by
    rintro F_lid hCard hSubV ⟨τ, hτ_mem, hF_sub_τ⟩
    have he_m : e_pref m_len le_rfl = e_fn := by funext j; rfl
    have hτ_flat : τ ∈ K'.tets.flatMap subTets := by
      change τ ∈ (fc1tIterMan K' m_len e_fn).tets at hτ_mem
      rw [← he_m, hFlat_bis, he_m] at hτ_mem; exact hτ_mem
    rcases List.mem_flatMap.mp hτ_flat with ⟨t, ht, hτ_sub⟩
    obtain ⟨q₀, hq₀_F⟩ := Finset.card_pos.mp (by omega : 0 < F_lid.card)
    have hq₀_V : K'.n ≤ q₀.val := (Finset.mem_filter.mp (hSubV hq₀_F)).2
    have hlt : q₀.val - K'.n < m_len := by
      have := q₀.isLt; dsimp only [K_bis, cut2epmBisMan, fc1tIterMan, m_len] at this; omega
    let j₀ : Fin m_len := ⟨q₀.val - K'.n, hlt⟩
    have hq₀_eq : fc1tMidVert K'.n j₀ = q₀ := Fin.ext (by dsimp only [fc1tMidVert, j₀]; omega)
    have hu₀_t : (e_fn j₀).1 ∈ zhTetFinset t :=
      (hAnc_bis t τ hτ_sub).2 j₀ (hq₀_eq ▸ hF_sub_τ hq₀_F) |>.1
    have ht_ne : (zhTetFinset t ∩ C'₂).Nonempty :=
      ⟨(e_fn j₀).1, Finset.mem_inter.mpr ⟨hu₀_t, (hCrossProps j₀).1⟩⟩
    have hτ_V_ne : (zhTetFinset τ ∩ V_lid).Nonempty :=
      ⟨q₀, Finset.mem_inter.mpr ⟨hF_sub_τ hq₀_F, hSubV hq₀_F⟩⟩
    obtain ⟨F', hF'_card, _, hSubF', hCntC, hCntE⟩ := hLidTax_15b t ht ht_ne τ hτ_sub hτ_V_ne
    have hFF' : F_lid = F' := Finset.eq_of_subset_of_card_le
      (fun x hx => hSubF' (Finset.mem_inter.mpr ⟨hF_sub_τ hx, hSubV hx⟩))
      (by rw [hF'_card, hCard])
    subst hFF'
    refine ⟨?_, hCntC, hCntE⟩
    intro hBdry
    have hTot1 : (K_bis.tets.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ))).length = 1 := hBdry.2
    have hCntE' : (K_bis.tets.filter (fun σ =>
        decide (F_lid ⊆ zhTetFinset σ ∧ Disjoint (zhTetFinset σ) C'₂_bis))).length = 1 := by
      dsimp only [T_ext_raw, cut2epmExtTetsRaw] at hCntE
      rw [List.filter_filter] at hCntE
      have hCongr : K_bis.tets.filter (fun σ =>
          decide (F_lid ⊆ zhTetFinset σ) && decide (Disjoint (zhTetFinset σ) C'₂_bis)) =
          K_bis.tets.filter (fun σ =>
            decide (F_lid ⊆ zhTetFinset σ ∧ Disjoint (zhTetFinset σ) C'₂_bis)) := by
        refine List.filter_congr fun σ _ => ?_
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
      rwa [hCongr] at hCntE
    have hSplitLen : ∀ L : List (Fin K_bis.n × Fin K_bis.n × Fin K_bis.n × Fin K_bis.n),
        (L.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ))).length =
        (L.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ ∧ (zhTetFinset σ ∩ C'₂_bis).Nonempty))).length +
        (L.filter (fun σ => decide (F_lid ⊆ zhTetFinset σ ∧ Disjoint (zhTetFinset σ) C'₂_bis))).length := by
      intro L; induction L with
      | nil => rfl
      | cons σ tl ih =>
        simp only [List.filter_cons]
        by_cases hF : F_lid ⊆ zhTetFinset σ
        · by_cases hD : Disjoint (zhTetFinset σ) C'₂_bis
          · have hnN : ¬ (zhTetFinset σ ∩ C'₂_bis).Nonempty :=
              Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hD)
            simp only [hF, hD, hnN, and_self, and_false, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]; omega
          · have hN : (zhTetFinset σ ∩ C'₂_bis).Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr (fun hE => hD (Finset.disjoint_iff_inter_eq_empty.mpr hE))
            simp only [hF, hD, hN, and_self, and_false, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]; omega
        · simp only [hF, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    have h12 := hSplitLen K_bis.tets
    rw [hTot1, hCntC, hCntE'] at h12
    omega

  
  have hLinkSymm : ∀ (lk : List (Finset (Fin K_bis.n))) {x y : Fin K_bis.n},
      Relation.ReflTransGen (c2LinkRel lk) x y →
      Relation.ReflTransGen (c2LinkRel lk) y x := by
    intro lk x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨g, hg, ha, hb⟩
      exact Relation.ReflTransGen.head ⟨g, hg, hb, ha⟩ ih

  have hLinkMono : ∀ {lk₁ lk₂ : List (Finset (Fin K_bis.n))}, lk₁ ⊆ lk₂ →
      ∀ {x y : Fin K_bis.n},
      Relation.ReflTransGen (c2LinkRel lk₁) x y →
      Relation.ReflTransGen (c2LinkRel lk₂) x y := by
    intro lk₁ lk₂ hSub x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨g, hg, ha, hb⟩
      exact ih.tail ⟨g, hSub hg, ha, hb⟩

  have hMidLinks_14 : ∀ j : Fin m_len,
      let mv := fc1tMidVert K'.n j
      let lkCol := (K_bis.tets.filter (fun τ =>
        decide (mv ∈ zhTetFinset τ ∧ (zhTetFinset τ ∩ C'₂_bis).Nonempty))).map
          (fun τ => zhTetFinset τ \ {mv})
      let lkExt := (T_ext_raw.filter (fun τ => decide (mv ∈ zhTetFinset τ))).map
          (fun τ => zhTetFinset τ \ {mv})
      lkCol ≠ [] ∧ lkExt ≠ [] ∧
      IsSimpleGraphConn (surf2Verts K_bis.n lkCol) lkCol ∧
      IsSimpleGraphConn (surf2Verts K_bis.n lkExt) lkExt := by
    intro j
    let u := (e_fn j).1
    let b := (e_fn j).2
    let mv := fc1tMidVert K'.n j
    let lkCol := (K_bis.tets.filter (fun τ =>
      decide (mv ∈ zhTetFinset τ ∧ (zhTetFinset τ ∩ C'₂_bis).Nonempty))).map
        (fun τ => zhTetFinset τ \ {mv})
    let lkExt := (T_ext_raw.filter (fun τ => decide (mv ∈ zhTetFinset τ))).map
        (fun τ => zhTetFinset τ \ {mv})
    obtain ⟨hu_C, _, _, ⟨t_wit, ht_wit, hu_wit, hb_wit⟩, _⟩ := hCrossProps j
    have he_m : e_pref m_len le_rfl = e_fn := by funext s; rfl
    have hSubInBis : ∀ t ∈ K'.tets, ∀ τ ∈ subTets t, τ ∈ K_bis.tets := by
      intro t ht τ hτ
      change τ ∈ (fc1tIterMan K' m_len e_fn).tets
      rw [← he_m, hFlat_bis, he_m]
      exact List.mem_flatMap.mpr ⟨t, ht, hτ⟩
    have hSubCol : ∀ t ∈ K'.tets,
        (((subTets t).map zhTetFinset).filter
          (fun σ => decide (mv ∈ σ ∧ (σ ∩ C'₂_bis).Nonempty))).map (fun σ => σ \ {mv}) ⊆ lkCol := by
      intro t ht g hg
      rcases List.mem_map.mp hg with ⟨S, hS_f, rfl⟩
      rcases List.mem_filter.mp hS_f with ⟨hS_m, hS_d⟩
      rcases List.mem_map.mp hS_m with ⟨τ, hτ_sub, rfl⟩
      exact List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨hSubInBis t ht τ hτ_sub, hS_d⟩, rfl⟩
    have hSubExt : ∀ t ∈ K'.tets,
        (((subTets t).map zhTetFinset).filter
          (fun σ => decide (mv ∈ σ ∧ Disjoint σ C'₂_bis))).map (fun σ => σ \ {mv}) ⊆ lkExt := by
      intro t ht g hg
      rcases List.mem_map.mp hg with ⟨S, hS_f, rfl⟩
      rcases List.mem_filter.mp hS_f with ⟨hS_m, hS_d⟩
      rcases List.mem_map.mp hS_m with ⟨τ, hτ_sub, rfl⟩
      have hDecs := of_decide_eq_true hS_d
      refine List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨?_, decide_eq_true hDecs.1⟩, rfl⟩
      exact List.mem_filter.mpr ⟨hSubInBis t ht τ hτ_sub, decide_eq_true hDecs.2⟩
    have ht_wit_ne : (zhTetFinset t_wit ∩ C'₂).Nonempty :=
      ⟨u, Finset.mem_inter.mpr ⟨hu_wit, hu_C⟩⟩
    obtain ⟨⟨gC_wit, hgC_wit, hU_gC⟩, _, ⟨gE_wit, hgE_wit, hB_gE⟩, _⟩ :=
      (hLocalTax t_wit ht_wit ht_wit_ne).2 j hu_wit hb_wit
    have hgC_in : gC_wit ∈ lkCol := hSubCol t_wit ht_wit hgC_wit
    have hgE_in : gE_wit ∈ lkExt := hSubExt t_wit ht_wit hgE_wit
    have hHubCol : ∀ x ∈ surf2Verts K_bis.n lkCol,
        Relation.ReflTransGen (c2LinkRel lkCol) x (fc1tCast0 u) := by
      intro x hx
      obtain ⟨g, hg_col, hx_g⟩ := (Finset.mem_filter.mp hx).2
      rcases List.mem_map.mp hg_col with ⟨τ, hτ_f, rfl⟩
      rcases List.mem_filter.mp hτ_f with ⟨hτ_mem, hτ_dec⟩
      have hmv_τ : mv ∈ zhTetFinset τ := (of_decide_eq_true hτ_dec).1
      have hC_τ : (zhTetFinset τ ∩ C'₂_bis).Nonempty := (of_decide_eq_true hτ_dec).2
      have hτ_flat : τ ∈ K'.tets.flatMap subTets := by
        change τ ∈ (fc1tIterMan K' m_len e_fn).tets at hτ_mem
        rw [← he_m, hFlat_bis, he_m] at hτ_mem; exact hτ_mem
      rcases List.mem_flatMap.mp hτ_flat with ⟨t, ht, hτ_sub⟩
      obtain ⟨hu_t, hb_t⟩ := (hAnc_bis t τ hτ_sub).2 j hmv_τ
      have ht_ne : (zhTetFinset t ∩ C'₂).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hu_t, hu_C⟩⟩
      have hg_loc : zhTetFinset τ \ {mv} ∈
          (((subTets t).map zhTetFinset).filter
            (fun σ => decide (mv ∈ σ ∧ (σ ∩ C'₂_bis).Nonempty))).map (fun σ => σ \ {mv}) :=
        List.mem_map.mpr ⟨zhTetFinset τ,
          List.mem_filter.mpr ⟨List.mem_map_of_mem hτ_sub, decide_eq_true ⟨hmv_τ, hC_τ⟩⟩, rfl⟩
      have hPathLoc := (hLocalTax t ht ht_ne).2 j hu_t hb_t |>.2.1 _ hg_loc x hx_g
      exact hLinkMono (hSubCol t ht) hPathLoc
    have hHubExt : ∀ x ∈ surf2Verts K_bis.n lkExt,
        Relation.ReflTransGen (c2LinkRel lkExt) x (fc1tCast0 b) := by
      intro x hx
      obtain ⟨g, hg_ext, hx_g⟩ := (Finset.mem_filter.mp hx).2
      rcases List.mem_map.mp hg_ext with ⟨τ, hτ_f, rfl⟩
      rcases List.mem_filter.mp hτ_f with ⟨hτ_ext, hτ_dec⟩
      rcases List.mem_filter.mp hτ_ext with ⟨hτ_mem, hτ_disj_dec⟩
      have hmv_τ : mv ∈ zhTetFinset τ := of_decide_eq_true hτ_dec
      have hD_τ : Disjoint (zhTetFinset τ) C'₂_bis := of_decide_eq_true hτ_disj_dec
      have hτ_flat : τ ∈ K'.tets.flatMap subTets := by
        change τ ∈ (fc1tIterMan K' m_len e_fn).tets at hτ_mem
        rw [← he_m, hFlat_bis, he_m] at hτ_mem; exact hτ_mem
      rcases List.mem_flatMap.mp hτ_flat with ⟨t, ht, hτ_sub⟩
      obtain ⟨hu_t, hb_t⟩ := (hAnc_bis t τ hτ_sub).2 j hmv_τ
      have ht_ne : (zhTetFinset t ∩ C'₂).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hu_t, hu_C⟩⟩
      have hg_loc : zhTetFinset τ \ {mv} ∈
          (((subTets t).map zhTetFinset).filter
            (fun σ => decide (mv ∈ σ ∧ Disjoint σ C'₂_bis))).map (fun σ => σ \ {mv}) :=
        List.mem_map.mpr ⟨zhTetFinset τ,
          List.mem_filter.mpr ⟨List.mem_map_of_mem hτ_sub, decide_eq_true ⟨hmv_τ, hD_τ⟩⟩, rfl⟩
      have hPathLoc := (hLocalTax t ht ht_ne).2 j hu_t hb_t |>.2.2.2 _ hg_loc x hx_g
      exact hLinkMono (hSubExt t ht) hPathLoc
    refine ⟨List.ne_nil_of_mem hgC_in, List.ne_nil_of_mem hgE_in, ?_, ?_⟩
    · refine ⟨⟨fc1tCast0 u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, gC_wit, hgC_in, hU_gC⟩⟩, ?_⟩
      intro x hx y hy
      exact (hHubCol x hx).trans (hLinkSymm lkCol (hHubCol y hy))
    · refine ⟨⟨fc1tCast0 b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, gE_wit, hgE_in, hB_gE⟩⟩, ?_⟩
      intro x hx y hy
      exact (hHubExt x hx).trans (hLinkSymm lkExt (hHubExt y hy))

  
  have hVertCases : ∀ q : Fin K_bis.n,
      (∃ x : Fin K'.n, q = fc1tCast0 x) ∨ (∃ j : Fin m_len, q = fc1tMidVert K'.n j) := by
    intro q
    by_cases hlt : q.val < K'.n
    · exact Or.inl ⟨⟨q.val, hlt⟩, Fin.ext rfl⟩
    · have hj_lt : q.val - K'.n < m_len := by
        have hq_lt := q.isLt
        dsimp only [K_bis, cut2epmBisMan, fc1tIterMan, m_len] at hq_lt
        omega
      exact Or.inr ⟨⟨q.val - K'.n, hj_lt⟩, Fin.ext (by dsimp only [fc1tMidVert]; omega)⟩

  have hDisj_CO : Disjoint C'₂_bis V_off := by
    rw [Finset.disjoint_left]
    intro q hC hO
    rcases Finset.mem_image.mp hC with ⟨u, hu_C, rfl⟩
    rcases Finset.mem_image.mp hO with ⟨b, hb_O, hEq⟩
    have hub : b = u := hCast0_inj hEq
    exact (Finset.mem_sdiff.mp hb_O).2 (hub ▸ hu_C)

  have hDisj_CL : Disjoint C'₂_bis V_lid := by
    rw [Finset.disjoint_left]
    intro q hC hL
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    exact hCast_nmem_Vlid u hL

  have hDisj_OL : Disjoint V_off V_lid := by
    rw [Finset.disjoint_left]
    intro q hO hL
    rcases Finset.mem_image.mp hO with ⟨b, _, rfl⟩
    exact hCast_nmem_Vlid b hL

  have hPartUniv : C'₂_bis ∪ V_off ∪ V_lid = Finset.univ := by
    ext q
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases hVertCases q with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · by_cases hx : x ∈ C'₂
      · exact Or.inl (Or.inl (Finset.mem_image_of_mem fc1tCast0 hx))
      · exact Or.inl (Or.inr (Finset.mem_image_of_mem fc1tCast0
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)))
    · exact Or.inr (hMid_mem_Vlid j)

  have hExtVertsEq : cut2epmExtVerts K' C'₂ = V_off ∪ V_lid := by
    ext q
    simp only [cut2epmExtVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨τ, hτ_ext, hq_τ⟩
      rcases List.mem_filter.mp hτ_ext with ⟨_, hDisj_dec⟩
      have hDisj : Disjoint (zhTetFinset τ) C'₂_bis := of_decide_eq_true hDisj_dec
      have hq_univ : q ∈ C'₂_bis ∪ V_off ∪ V_lid := hPartUniv.symm ▸ Finset.mem_univ q
      simp only [Finset.mem_union] at hq_univ
      rcases hq_univ with (hq_C | hq_O) | hq_L
      · exact absurd hq_C (Finset.disjoint_left.mp hDisj hq_τ)
      · exact Or.inl hq_O
      · exact Or.inr hq_L
    · rintro (hq_O | hq_L)
      · obtain ⟨τ, hτ_mem, hq_τ⟩ := hFC1_bis.2.2.2.1 q
        have hNotCol : ¬ (zhTetFinset τ ∩ C'₂_bis).Nonempty :=
          fun hCol => hNoMix τ hτ_mem ⟨hCol, ⟨q, Finset.mem_inter.mpr ⟨hq_τ, hq_O⟩⟩⟩
        have hDisj : Disjoint (zhTetFinset τ) C'₂_bis :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hNotCol)
        exact ⟨τ, List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hDisj⟩, hq_τ⟩
      · rcases hVertCases q with ⟨x, rfl⟩ | ⟨j, rfl⟩
        · exact absurd hq_L (hCast_nmem_Vlid x)
        · have hne_ext := (hMidLinks_14 j).2.1
          have hne_filt : T_ext_raw.filter (fun τ => decide (fc1tMidVert K'.n j ∈ zhTetFinset τ)) ≠ [] := by
            intro hNil; apply hne_ext; rw [hNil, List.map_nil]
          obtain ⟨τ, hτ_f⟩ := List.exists_mem_of_ne_nil _ hne_filt
          rcases List.mem_filter.mp hτ_f with ⟨hτ_ext, hDec⟩
          exact ⟨τ, hτ_ext, of_decide_eq_true hDec⟩

  
  have hPiSingleCast : ∀ x : Fin K'.n,
      π_tot (Pi.single (fc1tCast0 x) 1) = Pi.single x 1 := by
    intro x
    let e_x : Fin K_bis.n → ℝ := Pi.single (fc1tCast0 x) 1
    let e'_x : Fin K'.n → ℝ := Pi.single x 1
    funext i
    have hSumZero : (∑ j : Fin m_len,
        e_x (fc1tMidVert K'.n j) *
          (if i = (e_fn j).1 then 1 - lam_fn j
           else if i = (e_fn j).2 then lam_fn j else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [e_x]
      rw [Pi.single_eq_of_ne (hCast0_ne_mid x j).symm, zero_mul]
    change e_x (fc1tCast0 i) +
      (∑ j : Fin m_len,
        e_x (fc1tMidVert K'.n j) *
          (if i = (e_fn j).1 then 1 - lam_fn j
           else if i = (e_fn j).2 then lam_fn j else 0)) = e'_x i
    rw [hSumZero, add_zero]
    dsimp only [e_x, e'_x]
    by_cases hix : i = x
    · subst hix; simp only [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h => hix (hCast0_inj h)), Pi.single_eq_of_ne hix]

  have hPiSingleMid : ∀ j : Fin m_len,
      π_tot (Pi.single (fc1tMidVert K'.n j) 1) =
        fun i => if i = (e_fn j).1 then 1 - lam_fn j
                 else if i = (e_fn j).2 then lam_fn j else 0 := by
    intro j
    let e_j : Fin K_bis.n → ℝ := Pi.single (fc1tMidVert K'.n j) 1
    funext i
    change e_j (fc1tCast0 i) +
      (∑ s : Fin m_len,
        e_j (fc1tMidVert K'.n s) *
          (if i = (e_fn s).1 then 1 - lam_fn s
           else if i = (e_fn s).2 then lam_fn s else 0)) = _
    dsimp only [e_j]
    rw [Pi.single_eq_of_ne (hCast0_ne_mid i j), zero_add,
      Finset.sum_eq_single j
        (fun s _ hs => by rw [Pi.single_eq_of_ne (fun h => hs (hMid_inj h)), zero_mul])
        (fun hj => absurd (Finset.mem_univ j) hj),
      Pi.single_eq_same, one_mul]

  have hMidHeight_14 : ∀ j : Fin m_len,
      let b := (e_fn j).2
      let mv := fc1tMidVert K'.n j
      (∑ i : Fin K'.n, π_tot (Pi.single mv 1) i * h' i) =
        (if c₁ < h' b then c₁ + δ else c₁ - δ) := by
    intro j
    obtain ⟨hu_C, hb_nC, hub_ne, ⟨t_wit, ht_wit, hu_wit, hb_wit⟩, _⟩ := hCrossProps j
    let u := (e_fn j).1
    let b := (e_fn j).2
    let lam := lam_fn j
    have hub' : u ≠ b := hub_ne
    dsimp only
    rw [hPiSingleMid j]
    change (∑ i : Fin K'.n,
      (if i = u then 1 - lam else if i = b then lam else 0) * h' i) =
      (if c₁ < h' b then c₁ + δ else c₁ - δ)
    have hSplit : ∀ i : Fin K'.n,
        (if i = u then 1 - lam else if i = b then lam else 0) * h' i =
          (if i = u then (1 - lam) * h' u else 0) + (if i = b then lam * h' b else 0) := by
      intro i
      by_cases hiu : i = u
      · subst hiu; simp [hub']
      · by_cases hib : i = b
        · subst hib; simp [hiu]
        · simp [hiu, hib]
    simp_rw [hSplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, hh'_C2 u hu_C]
    have ht_ne : (zhTetFinset t_wit ∩ C'₂).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hu_wit, hu_C⟩⟩
    have hb_sd : b ∈ zhTetFinset t_wit \ C'₂ := Finset.mem_sdiff.mpr ⟨hb_wit, hb_nC⟩
    have hGap : 3 * δ ≤ |h' b - c₁| := (hStar t_wit ht_wit ht_ne).1 b hb_sd
    have hAbsPos : 0 < |h' b - c₁| := by linarith
    by_cases hlt : c₁ < h' b
    · simp only [hlt, ↓reduceIte]
      have hAbs : |h' b - c₁| = h' b - c₁ := abs_of_pos (sub_pos.mpr hlt)
      have hNe : h' b - c₁ ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      have hlam_eq : lam * (h' b - c₁) = δ := by
        dsimp only [lam, lam_fn, cut2epmLamFn]
        change (δ / |h' b - c₁|) * (h' b - c₁) = δ
        rw [hAbs, div_mul_cancel₀ δ hNe]
      linarith
    · simp only [hlt, ↓reduceIte]
      have hne_val : h' b ≠ c₁ := fun hEq => by rw [hEq, sub_self, abs_zero] at hAbsPos; linarith
      have hlt' : h' b < c₁ := lt_of_le_of_ne (le_of_not_gt hlt) hne_val
      have hAbs : |h' b - c₁| = -(h' b - c₁) := abs_of_neg (sub_neg.mpr hlt')
      have hNe : h' b - c₁ ≠ 0 := ne_of_lt (sub_neg.mpr hlt')
      have hlam_eq : lam * (h' b - c₁) = -δ := by
        dsimp only [lam, lam_fn, cut2epmLamFn]
        change (δ / |h' b - c₁|) * (h' b - c₁) = -δ
        rw [hAbs]
        field_simp [hNe]
      linarith

  have hMidBdry_14 : ∀ j : Fin m_len,
      let b := (e_fn j).2
      let mv := fc1tMidVert K'.n j
      (∃ F, K_bis.isBdryFace F ∧ mv ∈ F) ↔ b ∈ cut2epmBdryVerts K' := by
    intro j
    let u := (e_fn j).1
    let b := (e_fn j).2
    let mv := fc1tMidVert K'.n j
    let lam := lam_fn j
    obtain ⟨hu_C, hb_nC, hub_ne, ⟨t_wit, ht_wit, hu_wit, hb_wit⟩, hlam⟩ := hCrossProps j
    have hPiSimp : ∀ {N : ℕ} (v : Fin N) (S : Finset (Fin N)),
        v ∈ S → (Pi.single v (1 : ℝ) : Fin N → ℝ) ∈ zhSimplexCarrier N S := by
      intro N v S hv
      let ev : Fin N → ℝ := Pi.single v 1
      change (∀ i, 0 ≤ ev i) ∧ (∑ i, ev i = 1) ∧ (∀ i, i ∉ S → ev i = 0)
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · dsimp only [ev]
        by_cases hiv : i = v
        · subst hiv; simp
        · rw [Pi.single_eq_of_ne hiv]
      · dsimp only [ev]
        rw [Finset.sum_eq_single v (fun i _ hiv => by rw [Pi.single_eq_of_ne hiv])
          (fun hv' => absurd (Finset.mem_univ v) hv'), Pi.single_eq_same]
      · dsimp only [ev]
        rw [Pi.single_eq_of_ne (fun (h : i = v) => hi (h ▸ hv))]
    have hmv_carr : Pi.single mv (1 : ℝ) ∈ K_bis.carrier := by
      obtain ⟨τ, hτ, hmv_τ⟩ := hFC1_bis.2.2.2.1 mv
      exact ⟨τ, hτ, hPiSimp mv (zhTetFinset τ) hmv_τ⟩
    have hπ_m : π_pref m_len le_rfl = ⇑π_tot := by funext w i; rfl
    have hBdryEq : π_tot (Pi.single mv 1) ∈ K'.bdryCarrier ↔ Pi.single mv 1 ∈ K_bis.bdryCarrier := by
      have hB := hBdryCarr_bis (Pi.single mv 1) hmv_carr
      rwa [hπ_m] at hB
    dsimp only
    constructor
    · rintro ⟨F, hF_bdry, hmv_F⟩
      have hInBdry : Pi.single mv (1 : ℝ) ∈ K_bis.bdryCarrier :=
        ⟨F, hF_bdry, hPiSimp mv F hmv_F⟩
      obtain ⟨f_b, hf_bdry, hz_simp⟩ := hBdryEq.mpr hInBdry
      simp only [cut2epmBdryVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨f_b, hf_bdry, ?_⟩
      by_contra hb_nf
      have hzb0 : π_tot (Pi.single mv 1) b = 0 := hz_simp.2.2 b hb_nf
      rw [hPiSingleMid j] at hzb0
      change (if b = (e_fn j).1 then 1 - lam_fn j else if b = (e_fn j).2 then lam_fn j else 0) = 0 at hzb0
      dsimp only [b] at hzb0
      simp only [hub_ne.symm, ↓reduceIte] at hzb0
      linarith [hlam.1]
    · intro hb_B
      have ht_ne : (zhTetFinset t_wit ∩ C'₂).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hu_wit, hu_C⟩⟩
      have hb_mem : b ∈ (zhTetFinset t_wit \ C'₂) ∩ cut2epmBdryVerts K' :=
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_wit, hb_nC⟩, hb_B⟩
      obtain ⟨f_b, hf_bdry, hSub_fb⟩ := (hStar t_wit ht_wit ht_ne).2.2.2 b hb_mem
      have hu_fb : u ∈ f_b := hSub_fb (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu_wit, hu_C⟩))
      have hb_fb : b ∈ f_b := hSub_fb (Finset.mem_union_right _ (Finset.mem_singleton_self b))
      have hz_in : π_tot (Pi.single mv 1) ∈ K'.bdryCarrier := by
        have hub' : u ≠ b := hub_ne
        refine ⟨f_b, hf_bdry, ?_, ?_, ?_⟩
        · intro i
          change (π_tot (Pi.single (fc1tMidVert K'.n j) 1)) i ≥ 0
          rw [hPiSingleMid j]
          change 0 ≤ (if i = u then 1 - lam else if i = b then lam else 0)
          by_cases hiu : i = u
          · subst hiu; simp only [↓reduceIte]; linarith [hlam.2]
          · by_cases hib : i = b
            · subst hib; simp only [hiu, ↓reduceIte]; linarith [hlam.1]
            · simp only [hiu, hib, ↓reduceIte, le_refl]
        · change (∑ i : Fin K'.n, (π_tot (Pi.single (fc1tMidVert K'.n j) 1)) i) = 1
          rw [hPiSingleMid j]
          change (∑ i : Fin K'.n, (if i = u then 1 - lam else if i = b then lam else 0)) = 1
          have hSplit : ∀ i : Fin K'.n,
              (if i = u then 1 - lam else if i = b then lam else 0) =
                (if i = u then 1 - lam else 0) + (if i = b then lam else 0) := by
            intro i
            by_cases hiu : i = u
            · subst hiu; simp [hub']
            · by_cases hib : i = b
              · subst hib; simp [hiu]
              · simp [hiu, hib]
          simp_rw [hSplit]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]; ring
        · intro i hi_nf
          change (π_tot (Pi.single (fc1tMidVert K'.n j) 1)) i = 0
          rw [hPiSingleMid j]
          change (if i = u then 1 - lam else if i = b then lam else 0) = 0
          have hiu : i ≠ u := fun h => hi_nf (h ▸ hu_fb)
          have hib : i ≠ b := fun h => hi_nf (h ▸ hb_fb)
          simp only [hiu, hib, ↓reduceIte]
      obtain ⟨F, hF_bdry, hmv_simp⟩ := hBdryEq.mp hz_in
      refine ⟨F, hF_bdry, ?_⟩
      by_contra hmv_nF
      have h10 : (Pi.single mv (1 : ℝ) : Fin K_bis.n → ℝ) mv = 0 := hmv_simp.2.2 mv hmv_nF
      rw [Pi.single_eq_same] at h10
      norm_num at h10

  
  have hHypBounds_15c : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      ∀ τ ∈ subTets t, ∀ w ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ),
        ((zhTetFinset τ ∩ C'₂_bis).Nonempty →
          |(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| ≤ δ ∧
          (|(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| = δ ↔
            w ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ ∩ V_lid))) ∧
        (Disjoint (zhTetFinset τ) C'₂_bis →
          δ ≤ |(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| ∧
          (|(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| = δ ↔
            w ∈ zhSimplexCarrier K_bis.n (zhTetFinset τ ∩ V_lid))) := by
    intro t ht ht_ne τ hτ w hw
    let H_vert : Fin K_bis.n → ℝ := fun q => ∑ i : Fin K'.n, π_tot (Pi.single q 1) i * h' i
    have hw_decomp : w = ∑ q : Fin K_bis.n, w q • Pi.single q (1 : ℝ) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k
        (fun q _ hqk => by rw [Pi.single_eq_of_ne (Ne.symm hqk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk),
        Pi.single_eq_same, mul_one]
    have hLin : (∑ i : Fin K'.n, π_tot w i * h' i) - c₁ =
        ∑ q ∈ zhTetFinset τ, w q * (H_vert q - c₁) := by
      have hπw : π_tot w = ∑ q : Fin K_bis.n, w q • π_tot (Pi.single q 1) := by
        conv_lhs => rw [hw_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => map_smul π_tot (w q) _
      have hSum1 : ∑ i : Fin K'.n, π_tot w i * h' i = ∑ q : Fin K_bis.n, w q * H_vert q := by
        rw [hπw]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [H_vert, Finset.mul_sum, mul_assoc]
      have hSumW_τ : ∑ q ∈ zhTetFinset τ, w q = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hw.2.2 q hq)]
        exact hw.2.1
      have hSum2 : ∑ q : Fin K_bis.n, w q * H_vert q = ∑ q ∈ zhTetFinset τ, w q * H_vert q := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
        rw [hw.2.2 q hq, zero_mul]
      calc (∑ i : Fin K'.n, π_tot w i * h' i) - c₁
          = (∑ q ∈ zhTetFinset τ, w q * H_vert q) - (∑ q ∈ zhTetFinset τ, w q) * c₁ := by
              rw [hSum1, hSum2, hSumW_τ, one_mul]
        _ = ∑ q ∈ zhTetFinset τ, w q * (H_vert q - c₁) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun q _ => by ring
    obtain ⟨ε, hε_abs, hε_sq, hε_off, hε_mid⟩ :
        ∃ ε : ℝ, |ε| = 1 ∧ ε * ε = 1 ∧
          (∀ b ∈ zhTetFinset t \ C'₂, ε * (h' b - c₁) = |h' b - c₁|) ∧
          (∀ b ∈ zhTetFinset t \ C'₂, (if c₁ < h' b then c₁ + δ else c₁ - δ) - c₁ = ε * δ) := by
      rcases (hStar t ht ht_ne).2.1 with hBelow | hAbove
      · refine ⟨-1, by norm_num, by ring, fun b hb => ?_, fun b hb => ?_⟩
        · rw [abs_of_neg (sub_neg.mpr (hBelow b hb))]; ring
        · have hnlt : ¬ (c₁ < h' b) := not_lt_of_gt (hBelow b hb)
          simp only [hnlt, ↓reduceIte]; ring
      · refine ⟨1, by norm_num, by ring, fun b hb => ?_, fun b hb => ?_⟩
        · rw [abs_of_pos (sub_pos.mpr (hAbove b hb))]; ring
        · simp only [hAbove b hb, ↓reduceIte]; ring
    let d : Fin K_bis.n → ℝ := fun q => ε * (H_vert q - c₁)
    have hd_C2 : ∀ q ∈ zhTetFinset τ, q ∈ C'₂_bis → d q = 0 := by
      intro q _ hqC
      rcases Finset.mem_image.mp hqC with ⟨u, hu_C, rfl⟩
      dsimp only [d, H_vert]
      rw [hPiSingleCast u, Finset.sum_eq_single u
        (fun i _ hiu => by rw [Pi.single_eq_of_ne hiu, zero_mul])
        (fun hu => absurd (Finset.mem_univ u) hu),
        Pi.single_eq_same, one_mul, hh'_C2 u hu_C, sub_self, mul_zero]
    have hd_lid : ∀ q ∈ zhTetFinset τ, q ∈ V_lid → d q = δ := by
      intro q hq_τ hq_L
      rcases hVertCases q with ⟨x, rfl⟩ | ⟨j, rfl⟩
      · exact absurd hq_L (hCast_nmem_Vlid x)
      · have hb_t : (e_fn j).2 ∈ zhTetFinset t := (hAnc_bis t τ hτ).2 j hq_τ |>.2
        have hb_sd : (e_fn j).2 ∈ zhTetFinset t \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨hb_t, (hCrossProps j).2.1⟩
        dsimp only [d, H_vert]
        rw [hMidHeight_14 j, hε_mid _ hb_sd, ← mul_assoc, hε_sq, one_mul]
    have hd_off : ∀ q ∈ zhTetFinset τ, q ∈ V_off → 3 * δ ≤ d q := by
      intro q hq_τ hq_O
      rcases Finset.mem_image.mp hq_O with ⟨b, hb_O, rfl⟩
      have hb_t : b ∈ zhTetFinset t := (hAnc_bis t τ hτ).1 b hq_τ
      have hb_sd : b ∈ zhTetFinset t \ C'₂ :=
        Finset.mem_sdiff.mpr ⟨hb_t, (Finset.mem_sdiff.mp hb_O).2⟩
      dsimp only [d, H_vert]
      rw [hPiSingleCast b, Finset.sum_eq_single b
        (fun i _ hib => by rw [Pi.single_eq_of_ne hib, zero_mul])
        (fun hb => absurd (Finset.mem_univ b) hb),
        Pi.single_eq_same, one_mul, hε_off b hb_sd]
      exact (hStar t ht ht_ne).1 b hb_sd
    have hd_nonneg : ∀ q ∈ zhTetFinset τ, 0 ≤ d q := by
      intro q hq_τ
      have hq_u : q ∈ C'₂_bis ∪ V_off ∪ V_lid := hPartUniv.symm ▸ Finset.mem_univ q
      simp only [Finset.mem_union] at hq_u
      rcases hq_u with (hq_C | hq_O) | hq_L
      · rw [hd_C2 q hq_τ hq_C]
      · linarith [hd_off q hq_τ hq_O]
      · rw [hd_lid q hq_τ hq_L]; exact le_of_lt hδ
    let S_val : ℝ := ∑ q ∈ zhTetFinset τ, w q * d q
    have hS_nonneg : 0 ≤ S_val :=
      Finset.sum_nonneg fun q hq => mul_nonneg (hw.1 q) (hd_nonneg q hq)
    have hAbsEq : |(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| = S_val := by
      calc |(∑ i : Fin K'.n, π_tot w i * h' i) - c₁|
          = |ε| * |(∑ i : Fin K'.n, π_tot w i * h' i) - c₁| := by rw [hε_abs, one_mul]
        _ = |ε * ((∑ i : Fin K'.n, π_tot w i * h' i) - c₁)| := (abs_mul _ _).symm
        _ = |S_val| := by
            congr 1
            rw [hLin, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by dsimp only [d]; ring
        _ = S_val := abs_of_nonneg hS_nonneg
    have hSumW_τ : ∑ q ∈ zhTetFinset τ, w q = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hw.2.2 q hq)]
      exact hw.2.1
    rw [hAbsEq]
    refine ⟨?_, ?_⟩
    · intro hCol
      have hDisjOff : Disjoint (zhTetFinset τ) V_off := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        refine Finset.not_nonempty_iff_eq_empty.mp fun hOff => ?_
        exact hNoMix τ (by
          change τ ∈ (fc1tIterMan K' m_len e_fn).tets
          have he_m : e_pref m_len le_rfl = e_fn := by funext s; rfl
          rw [← he_m, hFlat_bis, he_m]; exact List.mem_flatMap.mpr ⟨t, ht, hτ⟩) ⟨hCol, hOff⟩
      have hd_le_δ : ∀ q ∈ zhTetFinset τ, d q ≤ δ := by
        intro q hq_τ
        have hq_u : q ∈ C'₂_bis ∪ V_off ∪ V_lid := hPartUniv.symm ▸ Finset.mem_univ q
        simp only [Finset.mem_union] at hq_u
        rcases hq_u with (hq_C | hq_O) | hq_L
        · rw [hd_C2 q hq_τ hq_C]; exact le_of_lt hδ
        · exact absurd hq_O (Finset.disjoint_left.mp hDisjOff hq_τ)
        · rw [hd_lid q hq_τ hq_L]
      have hDiff : δ - S_val = ∑ q ∈ zhTetFinset τ, w q * (δ - d q) := by
        calc δ - S_val
            = (∑ q ∈ zhTetFinset τ, w q) * δ - ∑ q ∈ zhTetFinset τ, w q * d q := by
                rw [hSumW_τ, one_mul]
          _ = ∑ q ∈ zhTetFinset τ, w q * (δ - d q) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun q _ => by ring
      have hTermNonneg : ∀ q ∈ zhTetFinset τ, 0 ≤ w q * (δ - d q) :=
        fun q hq => mul_nonneg (hw.1 q) (sub_nonneg.mpr (hd_le_δ q hq))
      refine ⟨by linarith [Finset.sum_nonneg hTermNonneg], ?_⟩
      have hZeroIff : S_val = δ ↔ δ - S_val = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
      rw [hZeroIff, hDiff, Finset.sum_eq_zero_iff_of_nonneg hTermNonneg]
      constructor
      · intro hAllZero
        refine ⟨hw.1, hw.2.1, fun q hq_not => ?_⟩
        by_cases hq_τ : q ∈ zhTetFinset τ
        · have hq_nL : q ∉ V_lid := fun hL => hq_not (Finset.mem_inter.mpr ⟨hq_τ, hL⟩)
          have hq_u : q ∈ C'₂_bis ∪ V_off ∪ V_lid := hPartUniv.symm ▸ Finset.mem_univ q
          simp only [Finset.mem_union] at hq_u
          have hq_C : q ∈ C'₂_bis := by
            rcases hq_u with (hC | hO) | hL
            · exact hC
            · exact absurd hO (Finset.disjoint_left.mp hDisjOff hq_τ)
            · exact absurd hL hq_nL
          have hz := hAllZero q hq_τ
          rw [hd_C2 q hq_τ hq_C, sub_zero] at hz
          exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hδ)
        · exact hw.2.2 q hq_τ
      · intro hw_lid q hq_τ
        by_cases hq_L : q ∈ V_lid
        · rw [hd_lid q hq_τ hq_L, sub_self, mul_zero]
        · have hq_not : q ∉ zhTetFinset τ ∩ V_lid :=
            fun hm => hq_L (Finset.mem_inter.mp hm).2
          rw [hw_lid.2.2 q hq_not, zero_mul]
    · intro hDisjC
      have hd_ge_δ : ∀ q ∈ zhTetFinset τ, δ ≤ d q := by
        intro q hq_τ
        have hq_u : q ∈ C'₂_bis ∪ V_off ∪ V_lid := hPartUniv.symm ▸ Finset.mem_univ q
        simp only [Finset.mem_union] at hq_u
        rcases hq_u with (hq_C | hq_O) | hq_L
        · exact absurd hq_C (Finset.disjoint_left.mp hDisjC hq_τ)
        · linarith [hd_off q hq_τ hq_O]
        · rw [hd_lid q hq_τ hq_L]
      have hDiff : S_val - δ = ∑ q ∈ zhTetFinset τ, w q * (d q - δ) := by
        calc S_val - δ
            = (∑ q ∈ zhTetFinset τ, w q * d q) - (∑ q ∈ zhTetFinset τ, w q) * δ := by
                rw [hSumW_τ, one_mul]
          _ = ∑ q ∈ zhTetFinset τ, w q * (d q - δ) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun q _ => by ring
      have hTermNonneg : ∀ q ∈ zhTetFinset τ, 0 ≤ w q * (d q - δ) :=
        fun q hq => mul_nonneg (hw.1 q) (sub_nonneg.mpr (hd_ge_δ q hq))
      refine ⟨by linarith [Finset.sum_nonneg hTermNonneg], ?_⟩
      have hZeroIff : S_val = δ ↔ S_val - δ = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
      rw [hZeroIff, hDiff, Finset.sum_eq_zero_iff_of_nonneg hTermNonneg]
      constructor
      · intro hAllZero
        refine ⟨hw.1, hw.2.1, fun q hq_not => ?_⟩
        by_cases hq_τ : q ∈ zhTetFinset τ
        · have hq_nL : q ∉ V_lid := fun hL => hq_not (Finset.mem_inter.mpr ⟨hq_τ, hL⟩)
          have hq_u : q ∈ C'₂_bis ∪ V_off ∪ V_lid := hPartUniv.symm ▸ Finset.mem_univ q
          simp only [Finset.mem_union] at hq_u
          have hq_O : q ∈ V_off := by
            rcases hq_u with (hC | hO) | hL
            · exact absurd hC (Finset.disjoint_left.mp hDisjC hq_τ)
            · exact hO
            · exact absurd hL hq_nL
          have hz := hAllZero q hq_τ
          have hpos : 0 < d q - δ := by linarith [hd_off q hq_τ hq_O]
          exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hpos)
        · exact hw.2.2 q hq_τ
      · intro hw_lid q hq_τ
        by_cases hq_L : q ∈ V_lid
        · rw [hd_lid q hq_τ hq_L, sub_self, mul_zero]
        · have hq_not : q ∉ zhTetFinset τ ∩ V_lid :=
            fun hm => hq_L (Finset.mem_inter.mp hm).2
          rw [hw_lid.2.2 q hq_not, zero_mul]

  
  refine ⟨hFC1_bis, hσ_tot_ex, hBdryCarr_bis, hFlat_bis, hSimpCov_bis, hDisjSub_bis,
    hDisj_CO, hDisj_CL, hDisj_OL, hPartUniv, hExtVertsEq,
    hNoMix, hStage1, ?_, ?_, hLidGlobal_16⟩
  · intro j
    obtain ⟨hu_C, hb_nC, _⟩ := hCrossProps j
    exact ⟨hu_C, hb_nC, hMidHeight_14 j, hMidBdry_14 j, hMidLinks_14 j⟩
  · intro t ht ht_ne
    exact ⟨hStage2Int t ht ht_ne, hLidTax_15b t ht ht_ne, hHypBounds_15c t ht ht_ne⟩


theorem cut2epm_oriented_surf2_cap_and_disk_split : (∀ (N : ℕ) (C : Finset (Fin N)) (trisC : List (Finset (Fin N))),
      FC1EDCoherentOriSurf2 N C trisC →
      let chi : ℤ := (C.card : ℤ) - ((surf2Edges N trisC).card : ℤ) + (trisC.length : ℤ)
      Even chi ∧ chi ≤ 2) →
    ∀ (N : ℕ) (ori₁ ori₂ : List (Fin N × Fin N × Fin N)),
      let T₁ := ori₁.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
      let T₂ := ori₂.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
      IsCut2EPMSurf2OpenOrientPatch N ori₁ →
      IsCut2EPMSurf2OpenOrientPatch N ori₂ →
      (((surf2Verts N T₁).card : ℤ) - ((surf2Edges N T₁).card : ℤ) + (T₁.length : ℤ)) +
      (((surf2Verts N T₂).card : ℤ) - ((surf2Edges N T₂).card : ℤ) + (T₂.length : ℤ)) = 2 →
      IsCombDisk2 N T₁ ∧ IsCombDisk2 N T₂ :=
by
  intro hClosed N ori₁ ori₂ T₁ T₂ hori₁ hori₂ hChiSum
  have hFilterAnd : ∀ {α : Type} (l : List α) (p q r : α → Bool),
      (∀ x ∈ l, (p x = true ∧ q x = true) ↔ r x = true) →
      (l.filter p).filter q = l.filter r := by
    intro α l p q r h
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hx := h x List.mem_cons_self
      cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
        simp [List.filter, hp, hq, hr, ih'] at hx ⊢
  have hLkEdgeMult : ∀ {M : ℕ} (tris : List (Finset (Fin M))) (w u : Fin M),
      u ≠ w →
      (((tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})).filter
        (fun s => decide (u ∈ s))).length =
        (tris.filter (fun f => decide (({w, u} : Finset (Fin M)) ⊆ f))).length := by
    intro M tris w u huw
    rw [List.filter_map, List.length_map]
    congr 1
    refine hFilterAnd tris _ _ _ fun f _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hu, _⟩ z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hw
      · rw [Finset.mem_singleton.mp hz']; exact hu
    · intro hsub
      exact ⟨hsub (Finset.mem_insert_self w {u}),
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huw⟩
  have hNodupFilterEq : ∀ {α : Type} [DecidableEq α] (l : List α) (a : α),
      l.Nodup → (l.filter (fun x => decide (a = x))).length = if a ∈ l then 1 else 0 := by
    intro α _ l a hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      by_cases hax : a = x
      · subst hax
        have hxs0 : (xs.filter (fun y => decide (a = y))).length = 0 := by
          rw [ih hxs_nd]; simp [hx_not]
        simp [List.filter, hxs0]
      · simp [List.filter, hax, ih hxs_nd]
  have hRTG_symm_rel : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) →
      ∀ {a b : α}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hSymm a b h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hSymm _ _ hstep) ih
  have hRTG_mono : ∀ {α : Type} {R₁ R₂ : α → α → Prop},
      (∀ x y, R₁ x y → R₂ x y) →
      ∀ {a b : α}, Relation.ReflTransGen R₁ a b → Relation.ReflTransGen R₂ a b := by
    intro α R₁ R₂ hImp a b h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hImp _ _ hstep)
  have hPushConn : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂)
      (V : Finset (Fin n₁)) (E : List (Finset (Fin n₁))),
      IsSimpleGraphConn V E →
      IsSimpleGraphConn (V.image φ) (E.map (fun s => s.image φ)) := by
    intro n₁ n₂ φ V E ⟨hV_ne, hWalk⟩
    refine ⟨hV_ne.image φ, fun u' hu' v' hv' => ?_⟩
    rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
    have hw := hWalk u hu v hv
    clear hu' hv' hu hv
    induction hw with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨s, hs, ha, hb⟩
      exact Relation.ReflTransGen.tail ih
        ⟨s.image φ, List.mem_map_of_mem hs,
         Finset.mem_image_of_mem φ ha, Finset.mem_image_of_mem φ hb⟩

  have hSinglePatchBound : ∀ (ori : List (Fin N × Fin N × Fin N)),
      IsCut2EPMSurf2OpenOrientPatch N ori →
      let T := ori.map (fun q => ({q.1, q.2.1, q.2.2} : Finset (Fin N)))
      ∃ c : ℕ, 1 ≤ c ∧
        (((surf2Verts N T).card : ℤ) - ((surf2Edges N T).card : ℤ) + (T.length : ℤ)) + (c : ℤ) ≤ 2 ∧
        (c = 1 → ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N T, u ∈ e) →
          ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N T, v ∈ e) →
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N T, a ∈ e ∧ b ∈ e) u v) := by
    intro ori hori
    dsimp only
    let triSet : (Fin N × Fin N × Fin N) → Finset (Fin N) := fun q => {q.1, q.2.1, q.2.2}
    let T : List (Finset (Fin N)) := ori.map triSet
    obtain ⟨hT_ne, hT_nd, hT_card3, hNoDupOri, hMultT, hLkT, hConnT, hEb_ne⟩ := hori
    let C : Finset (Fin N) := surf2Verts N T
    let E_b : Finset (Finset (Fin N)) := surf2BdryEdges N T
    let V_b : Finset (Fin N) := E_b.biUnion id

    
    have hTrisSubC : ∀ f ∈ T, f ⊆ C := by
      intro f hf x hxf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hxf⟩
    have hEb_spec : ∀ e ∈ E_b,
        e.card = 2 ∧ e ⊆ C ∧ (∃ f ∈ T, e ⊆ f) ∧
        (T.filter (fun f => decide (e ⊆ f))).length = 1 := by
      intro e he
      obtain ⟨he_surf, hlen1⟩ := Finset.mem_filter.mp he
      obtain ⟨he2, f, hf, hef⟩ := (Finset.mem_filter.mp he_surf).2
      exact ⟨he2, Finset.Subset.trans hef (hTrisSubC f hf), ⟨f, hf, hef⟩, hlen1⟩
    have hMemVb : ∀ v : Fin N, v ∈ V_b ↔ ∃ e ∈ E_b, v ∈ e := by
      intro v
      simp only [V_b, Finset.mem_biUnion, id_eq]
    have hVb_sub_C : V_b ⊆ C := by
      intro v hv
      rcases (hMemVb v).mp hv with ⟨e, he, hve⟩
      exact (hEb_spec e he).2.1 hve
    have hBdryCard2 : ∀ v ∈ V_b, (E_b.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv_vb
      have hvC : v ∈ C := hVb_sub_C hv_vb
      let lkE := (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkV := Finset.univ.filter (fun u => ∃ s ∈ lkE, u ∈ s)
      let bdryLk := lkV.filter (fun u => (lkE.filter (fun s => decide (u ∈ s))).length = 1)
      have hCardBdryLk : bdryLk.card = 2 := ((hLkT v hvC).2.1 ((hMemVb v).mp hv_vb)).1
      have hBij : (E_b.filter (fun e => v ∈ e)).card = bdryLk.card := by
        symm
        refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin N))) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hu_lkV, hu_len1⟩ := Finset.mem_filter.mp hu
          rcases (Finset.mem_filter.mp hu_lkV).2 with ⟨s, hs_lkE, hus⟩
          rcases List.mem_map.mp hs_lkE with ⟨f, hf_fil, rfl⟩
          have hf_T : f ∈ T := (List.mem_filter.mp hf_fil).1
          have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
          have huf : u ∈ f := (Finset.mem_sdiff.mp hus).1
          have huv : u ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hus).2
          have he_sub : ({v, u} : Finset (Fin N)) ⊆ f := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvf
            · rw [Finset.mem_singleton.mp hz']; exact huf
          have he_surf : ({v, u} : Finset (Fin N)) ∈ surf2Edges N T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, f, hf_T, he_sub⟩
          have hlen_eq : (T.filter (fun g => decide (({v, u} : Finset (Fin N)) ⊆ g))).length = 1 := by
            rw [← hLkEdgeMult T v u huv]; exact hu_len1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he_surf, hlen_eq⟩, by simp⟩
        · intro u₁ hu₁ u₂ _ hEq
          obtain ⟨hu₁_lkV, _⟩ := Finset.mem_filter.mp hu₁
          rcases (Finset.mem_filter.mp hu₁_lkV).2 with ⟨s, hs_lkE, hus⟩
          rcases List.mem_map.mp hs_lkE with ⟨f, _, rfl⟩
          have hu₁v : u₁ ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hus).2
          have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by rw [← hEq]; simp
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact absurd rfl hu₁v
          · exact Finset.mem_singleton.mp h2
        · intro e he_fil
          obtain ⟨he_b, hve⟩ := Finset.mem_filter.mp he_fil
          obtain ⟨he2, _, ⟨f, hf_T, hef⟩, hlen1⟩ := hEb_spec e he_b
          rcases Finset.card_eq_two.mp he2 with ⟨a, b, hab, rfl⟩
          rcases Finset.mem_insert.mp hve with rfl | hvb
          · refine ⟨b, ?_, rfl⟩
            have hs_mem : f \ {v} ∈ lkE :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_T, decide_eq_true (hef (by simp))⟩)
            have hb_s : b ∈ f \ {v} :=
              Finset.mem_sdiff.mpr ⟨hef (by simp), mt Finset.mem_singleton.mp hab.symm⟩
            have hb_lkV : b ∈ lkV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs_mem, hb_s⟩
            refine Finset.mem_filter.mpr ⟨hb_lkV, ?_⟩
            rw [hLkEdgeMult T v b hab.symm]
            exact hlen1
          · have hvb' : v = b := Finset.mem_singleton.mp hvb
            subst hvb'
            have hpair : ({v, a} : Finset (Fin N)) = {a, v} := Finset.pair_comm v a
            refine ⟨a, ?_, hpair⟩
            have hs_mem : f \ {v} ∈ lkE :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf_T, decide_eq_true (hef (by simp))⟩)
            have ha_s : a ∈ f \ {v} :=
              Finset.mem_sdiff.mpr ⟨hef (by simp), mt Finset.mem_singleton.mp hab⟩
            have ha_lkV : a ∈ lkV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs_mem, ha_s⟩
            refine Finset.mem_filter.mpr ⟨ha_lkV, ?_⟩
            rw [hLkEdgeMult T v a hab, hpair]
            exact hlen1
      rw [hBij, hCardBdryLk]

    let R_b : Fin N → Fin N → Prop := fun a b => ∃ e ∈ E_b, a ∈ e ∧ b ∈ e
    have hRb_symm : ∀ a b : Fin N, R_b a b → R_b b a :=
      fun _ _ ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩
    let compOf : Fin N → Finset (Fin N) := fun v =>
      @Finset.filter (Fin N) (fun u => Relation.ReflTransGen R_b v u)
        (fun _ => Classical.propDecidable _) V_b
    have hMemCompOf : ∀ v u : Fin N, u ∈ compOf v ↔ u ∈ V_b ∧ Relation.ReflTransGen R_b v u :=
      fun v u => @Finset.mem_filter (Fin N) (fun u => Relation.ReflTransGen R_b v u)
        (fun _ => Classical.propDecidable _) V_b u
    have hSelfCompOf : ∀ v ∈ V_b, v ∈ compOf v :=
      fun v hv => (hMemCompOf v v).mpr ⟨hv, .refl⟩
    have hCompOfEq : ∀ {v₁ v₂ : Fin N}, Relation.ReflTransGen R_b v₁ v₂ → compOf v₁ = compOf v₂ := by
      intro v₁ v₂ h12
      ext u
      rw [hMemCompOf, hMemCompOf]
      exact ⟨fun ⟨hu, h1u⟩ => ⟨hu, (hRTG_symm_rel hRb_symm h12).trans h1u⟩,
             fun ⟨hu, h2u⟩ => ⟨hu, h12.trans h2u⟩⟩
    let comps : Finset (Finset (Fin N)) := V_b.image compOf
    let compList : List (Finset (Fin N)) := comps.toList
    let c : ℕ := compList.length
    let K : Fin c → Finset (Fin N) := fun r => compList[r.val]'r.isLt
    let L_b : Fin c → List (Finset (Fin N)) := fun r =>
      E_b.toList.filter (fun e => decide (e ⊆ K r))

    have hc_ge1 : 1 ≤ c := by
      obtain ⟨e₀, he₀⟩ := hEb_ne
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [(hEb_spec e₀ he₀).1]; omega)
      have hv₀_vb : v₀ ∈ V_b := (hMemVb v₀).mpr ⟨e₀, he₀, hv₀⟩
      have hc_eq : c = comps.card := Finset.length_toList comps
      have hpos : 0 < comps.card := Finset.card_pos.mpr ⟨compOf v₀, Finset.mem_image_of_mem compOf hv₀_vb⟩
      omega
    have hKr_rep : ∀ r : Fin c, ∃ v_r ∈ V_b, K r = compOf v_r := by
      intro r
      have hmem : K r ∈ comps := Finset.mem_toList.mp (List.getElem_mem r.isLt)
      rcases Finset.mem_image.mp hmem with ⟨v_r, hv_r, heq⟩
      exact ⟨v_r, hv_r, heq.symm⟩
    have hKr_ne : ∀ r : Fin c, (K r).Nonempty := by
      intro r
      obtain ⟨v_r, hv_r, hEq⟩ := hKr_rep r
      exact ⟨v_r, hEq ▸ hSelfCompOf v_r hv_r⟩
    have hKr_sub_Vb : ∀ r : Fin c, K r ⊆ V_b := by
      intro r u hu
      obtain ⟨v_r, _, hEq⟩ := hKr_rep r
      exact ((hMemCompOf v_r u).mp (hEq ▸ hu)).1
    have hKr_sub_C : ∀ r : Fin c, K r ⊆ C :=
      fun r => Finset.Subset.trans (hKr_sub_Vb r) hVb_sub_C
    have hKr_disj : ∀ r₁ r₂ : Fin c, r₁ ≠ r₂ → Disjoint (K r₁) (K r₂) := by
      intro r₁ r₂ hr_ne
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨v₁, _, hEq₁⟩ := hKr_rep r₁
      obtain ⟨v₂, _, hEq₂⟩ := hKr_rep r₂
      have hw₁ : Relation.ReflTransGen R_b v₁ z := ((hMemCompOf v₁ z).mp (hEq₁ ▸ hz₁)).2
      have hw₂ : Relation.ReflTransGen R_b v₂ z := ((hMemCompOf v₂ z).mp (hEq₂ ▸ hz₂)).2
      have hK_eq : K r₁ = K r₂ := by
        rw [hEq₁, hEq₂]
        exact hCompOfEq (hw₁.trans (hRTG_symm_rel hRb_symm hw₂))
      have hnd : compList.Nodup := Finset.nodup_toList comps
      exact hr_ne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hK_eq))
    have hBiUnion_K : (Finset.univ : Finset (Fin c)).biUnion K = V_b := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hvr⟩
        exact hKr_sub_Vb r hvr
      · intro hv
        have hmem_l : compOf v ∈ compList :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem compOf hv)
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem_l
        refine ⟨⟨i, hi⟩, ?_⟩
        dsimp only [K]
        rw [hget]
        exact hSelfCompOf v hv
    have hEdgeTrap : ∀ (e : Finset (Fin N)), e ∈ E_b → ∀ (r : Fin c) (x : Fin N),
        x ∈ e → x ∈ K r → e ⊆ K r := by
      intro e he r x hxe hxKr y hye
      obtain ⟨v_r, _, hEq⟩ := hKr_rep r
      have hw_x : Relation.ReflTransGen R_b v_r x := ((hMemCompOf v_r x).mp (hEq ▸ hxKr)).2
      have hy_vb : y ∈ V_b := (hMemVb y).mpr ⟨e, he, hye⟩
      have hw_y : Relation.ReflTransGen R_b v_r y := hw_x.tail ⟨e, he, hxe, hye⟩
      rw [hEq]
      exact (hMemCompOf v_r y).mpr ⟨hy_vb, hw_y⟩
    have hLb_nd : ∀ r : Fin c, (L_b r).Nodup :=
      fun r => (Finset.nodup_toList E_b).filter _
    have hLb_iff : ∀ (r : Fin c) (e : Finset (Fin N)), e ∈ L_b r ↔ (e ∈ E_b ∧ e ⊆ K r) := by
      intro r e
      simp only [L_b, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
    have hEb_uniq : ∀ e ∈ E_b, ∃ r₀ : Fin c, ∀ r : Fin c, e ∈ L_b r ↔ r = r₀ := by
      intro e he
      obtain ⟨x, hxe⟩ := Finset.card_pos.mp (by rw [(hEb_spec e he).1]; omega)
      have hx_bi : x ∈ (Finset.univ : Finset (Fin c)).biUnion K := by
        rw [hBiUnion_K]; exact (hMemVb x).mpr ⟨e, he, hxe⟩
      rcases Finset.mem_biUnion.mp hx_bi with ⟨r₀, _, hx_r0⟩
      have he_sub0 : e ⊆ K r₀ := hEdgeTrap e he r₀ x hxe hx_r0
      refine ⟨r₀, fun r => ?_⟩
      rw [hLb_iff]
      constructor
      · rintro ⟨_, he_sub⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hKr_disj r r₀ hne) (he_sub hxe) (he_sub0 hxe)
      · rintro rfl
        exact ⟨he, he_sub0⟩
    have hConn_Lb : ∀ r : Fin c, IsSimpleGraphConn (K r) (L_b r) := by
      intro r
      obtain ⟨v_r, hv_r, hEq⟩ := hKr_rep r
      have hvr_Kr : v_r ∈ K r := hEq ▸ hSelfCompOf v_r hv_r
      let S_r : Fin N → Fin N → Prop := fun a b => ∃ e ∈ L_b r, a ∈ e ∧ b ∈ e
      have hSr_symm : ∀ a b, S_r a b → S_r b a := fun _ _ ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩
      have hWalkFromRep : ∀ {u : Fin N}, Relation.ReflTransGen R_b v_r u →
          u ∈ K r ∧ Relation.ReflTransGen S_r v_r u := by
        intro u hw
        induction hw with
        | refl => exact ⟨hvr_Kr, .refl⟩
        | tail _ hstep ih =>
          rcases hstep with ⟨e, he_b, hxe, hye⟩
          have he_sub : e ⊆ K r := hEdgeTrap e he_b r _ hxe ih.1
          have he_Lb : e ∈ L_b r := (hLb_iff r e).mpr ⟨he_b, he_sub⟩
          exact ⟨he_sub hye, ih.2.tail ⟨e, he_Lb, hxe, hye⟩⟩
      refine ⟨hKr_ne r, fun a ha b hb => ?_⟩
      have hwa : Relation.ReflTransGen R_b v_r a := ((hMemCompOf v_r a).mp (hEq ▸ ha)).2
      have hwb : Relation.ReflTransGen R_b v_r b := ((hMemCompOf v_r b).mp (hEq ▸ hb)).2
      exact (hRTG_symm_rel hSr_symm (hWalkFromRep hwa).2).trans (hWalkFromRep hwb).2
    have hDeg_Lb : ∀ (r : Fin c), ∀ v ∈ K r,
        ((L_b r).filter (fun e => decide (v ∈ e))).length = 2 := by
      intro r v hvKr
      have hnd_f : ((L_b r).filter (fun e => decide (v ∈ e))).Nodup := (hLb_nd r).filter _
      have hFinEq : ((L_b r).filter (fun e => decide (v ∈ e))).toFinset =
          E_b.filter (fun e => v ∈ e) := by
        ext e
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hLb_iff,
          Finset.mem_filter]
        exact ⟨fun ⟨⟨heb, _⟩, hve⟩ => ⟨heb, hve⟩,
               fun ⟨heb, hve⟩ => ⟨⟨heb, hEdgeTrap e heb r v hve hvKr⟩, hve⟩⟩
      rw [← List.toFinset_card_of_nodup hnd_f, hFinEq]
      exact hBdryCard2 v (hKr_sub_Vb r hvKr)
    have hLen_Lb : ∀ r : Fin c, (L_b r).length = (K r).card := by
      intro r
      have hDbl : ∀ L : List (Finset (Fin N)),
          (∀ e ∈ L, e.card = 2 ∧ e ⊆ K r) →
          (∑ v ∈ K r, (L.filter (fun e => decide (v ∈ e))).length) = 2 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons e es ih =>
          obtain ⟨he2, he_sub⟩ := hL e List.mem_cons_self
          have ih' := ih (fun s hs => hL s (List.mem_cons_of_mem e hs))
          have hStep : ∀ v ∈ K r,
              ((e :: es).filter (fun s => decide (v ∈ s))).length =
                (if v ∈ e then 1 else 0) + (es.filter (fun s => decide (v ∈ s))).length := by
            intro v _
            by_cases hve : v ∈ e
            · simp [List.filter, hve]; omega
            · simp [List.filter, hve]
          calc (∑ v ∈ K r, ((e :: es).filter (fun s => decide (v ∈ s))).length)
              = ∑ v ∈ K r, ((if v ∈ e then 1 else 0) +
                  (es.filter (fun s => decide (v ∈ s))).length) :=
                Finset.sum_congr rfl hStep
            _ = (∑ v ∈ K r, if v ∈ e then 1 else 0) +
                (∑ v ∈ K r, (es.filter (fun s => decide (v ∈ s))).length) :=
                Finset.sum_add_distrib
            _ = ((K r).filter (fun v => v ∈ e)).card + 2 * es.length := by
                rw [Finset.sum_boole, Nat.cast_id, ih']
            _ = e.card + 2 * es.length := by
                have hfeq : (K r).filter (fun v => v ∈ e) = e := by
                  ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨he_sub h, h⟩⟩
                rw [hfeq]
            _ = 2 * (e :: es).length := by rw [he2, List.length_cons]; omega
      have hSum2 : (∑ v ∈ K r, ((L_b r).filter (fun e => decide (v ∈ e))).length) = 2 * (K r).card := by
        calc (∑ v ∈ K r, ((L_b r).filter (fun e => decide (v ∈ e))).length)
            = ∑ _v ∈ K r, 2 := Finset.sum_congr rfl (hDeg_Lb r)
          _ = 2 * (K r).card := by simp [Nat.mul_comm]
      have hSpec : ∀ e ∈ L_b r, e.card = 2 ∧ e ⊆ K r := fun e he =>
        ⟨(hEb_spec e ((hLb_iff r e).mp he).1).1, ((hLb_iff r e).mp he).2⟩
      have hEq2 := hSum2.symm.trans (hDbl (L_b r) hSpec)
      omega
    have hSingleConn : c = 1 → ∀ u : Fin N, (∃ e ∈ E_b, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ E_b, v ∈ e) → Relation.ReflTransGen R_b u v := by
      intro hc1 u hu v hv
      have hu_vb : u ∈ V_b := (hMemVb u).mpr hu
      have hv_vb : v ∈ V_b := (hMemVb v).mpr hv
      have hcard1 : comps.card = 1 := by
        have hc_eq : c = comps.card := Finset.length_toList comps
        omega
      obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp hcard1
      have hcu : compOf u = K₀ := Finset.mem_singleton.mp (hK₀ ▸ Finset.mem_image_of_mem compOf hu_vb)
      have hcv : compOf v = K₀ := Finset.mem_singleton.mp (hK₀ ▸ Finset.mem_image_of_mem compOf hv_vb)
      have hv_in_u : v ∈ compOf u := by
        rw [hcu, ← hcv]
        exact hSelfCompOf v hv_vb
      exact ((hMemCompOf u v).mp hv_in_u).2

    
    let old : Fin N → Fin (N + c) := Fin.castAdd c
    let ap : Fin c → Fin (N + c) := Fin.natAdd N
    have hold_inj : Function.Injective old := Fin.castAdd_injective N c
    have hap_inj : Function.Injective ap := Fin.natAdd_injective c N
    have hold_ne_ap : ∀ (x : Fin N) (r : Fin c), old x ≠ ap r := by
      intro x r hEq
      have hval := congrArg Fin.val hEq
      dsimp only [old, ap] at hval
      rw [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have hap_not_img : ∀ (r : Fin c) (s : Finset (Fin N)), ap r ∉ s.image old := by
      intro r s hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      exact hold_ne_ap x r hx
    have hFinCases : ∀ w : Fin (N + c), (∃ x : Fin N, w = old x) ∨ (∃ r : Fin c, w = ap r) := by
      intro w
      by_cases hw : w.val < N
      · refine Or.inl ⟨⟨w.val, hw⟩, Fin.ext ?_⟩
        dsimp only [old]
        rw [Fin.val_castAdd]
      · refine Or.inr ⟨⟨w.val - N, by omega⟩, Fin.ext ?_⟩
        dsimp only [ap]
        rw [Fin.val_natAdd]
        dsimp only
        omega

    let C_hat : Finset (Fin (N + c)) := C.image old ∪ Finset.univ.image ap
    let tris_old : List (Finset (Fin (N + c))) := T.map (fun f => f.image old)
    let coneAt : Fin c → List (Finset (Fin (N + c))) :=
      fun r => (L_b r).map (fun e => insert (ap r) (e.image old))
    let tris_cone : List (Finset (Fin (N + c))) := (List.finRange c).flatMap coneAt
    let tris_hat : List (Finset (Fin (N + c))) := tris_old ++ tris_cone

    have hConeInj : ∀ r : Fin c,
        Function.Injective (fun e : Finset (Fin N) => insert (ap r) (e.image old)) := by
      intro r e₁ e₂ hEq
      dsimp only at hEq
      have hImgEq : e₁.image old = e₂.image old := by
        calc e₁.image old = (insert (ap r) (e₁.image old)).erase (ap r) :=
              (Finset.erase_insert (hap_not_img r e₁)).symm
          _ = (insert (ap r) (e₂.image old)).erase (ap r) := by rw [hEq]
          _ = e₂.image old := Finset.erase_insert (hap_not_img r e₂)
      exact Finset.image_injective hold_inj hImgEq
    have hSig_old : ∀ f' ∈ tris_old, ∀ r : Fin c, ap r ∉ f' := by
      intro f' hf' r
      rcases List.mem_map.mp hf' with ⟨f, _, rfl⟩
      exact hap_not_img r f
    have hSig_cone : ∀ (r : Fin c), ∀ f' ∈ coneAt r, ∀ r' : Fin c, ap r' ∈ f' ↔ r' = r := by
      intro r f' hf' r'
      rcases List.mem_map.mp hf' with ⟨e, _, rfl⟩
      rw [Finset.mem_insert]
      exact ⟨fun h => h.elim (fun hEq => hap_inj hEq) (fun hm => absurd hm (hap_not_img r' e)),
             fun h => Or.inl (congrArg ap h)⟩
    have hMemTrisCone : ∀ {f' : Finset (Fin (N + c))},
        f' ∈ tris_cone ↔ ∃ r : Fin c, f' ∈ coneAt r := by
      intro f'
      simp only [tris_cone, List.mem_flatMap, List.mem_finRange, true_and]
    have hConeInHat : ∀ (r : Fin c) {f' : Finset (Fin (N + c))},
        f' ∈ coneAt r → f' ∈ tris_hat := by
      intro r f' hf'
      exact List.mem_append_right _ (hMemTrisCone.mpr ⟨r, hf'⟩)
    have htris_old_nd : tris_old.Nodup :=
      List.Nodup.map (Finset.image_injective hold_inj) hT_nd
    have htris_cone_nd : tris_cone.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun r _ => List.Nodup.map (hConeInj r) (hLb_nd r), ?_⟩
      refine (List.nodup_finRange c).imp fun {r₁ r₂} hne f' hf₁ hf₂ => ?_
      exact hne (((hSig_cone r₂ f' hf₂ r₁).mp ((hSig_cone r₁ f' hf₁ r₁).mpr rfl)))
    have htris_hat_nd : tris_hat.Nodup := by
      refine List.nodup_append.mpr ⟨htris_old_nd, htris_cone_nd, ?_⟩
      intro f' hf_old _ hf_cone hEq
      subst hEq
      obtain ⟨r, hfr⟩ := hMemTrisCone.mp hf_cone
      exact hSig_old f' hf_old r ((hSig_cone r f' hfr r).mpr rfl)
    have htris_hat_ne : tris_hat ≠ [] := by
      intro hnil
      obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil T hT_ne
      have hm : f₀.image old ∈ tris_hat := List.mem_append_left _ (List.mem_map_of_mem hf₀)
      rw [hnil] at hm
      exact List.not_mem_nil hm
    have htris_hat_card3 : ∀ f' ∈ tris_hat, f'.card = 3 := by
      intro f' hf'
      rcases List.mem_append.mp hf' with hf_old | hf_cone
      · rcases List.mem_map.mp hf_old with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injective f hold_inj, hT_card3 f hf]
      · obtain ⟨r, hfr⟩ := hMemTrisCone.mp hf_cone
        rcases List.mem_map.mp hfr with ⟨e, he, rfl⟩
        rw [Finset.card_insert_of_notMem (hap_not_img r e),
            Finset.card_image_of_injective e hold_inj,
            (hEb_spec e ((hLb_iff r e).mp he).1).1]
    have hExEdgeKr : ∀ (r : Fin c) (v : Fin N), v ∈ K r → ∃ e ∈ L_b r, v ∈ e := by
      intro r v hv
      have hpos : 0 < ((L_b r).filter (fun e => decide (v ∈ e))).length := by
        rw [hDeg_Lb r v hv]; omega
      obtain ⟨e, he_fil⟩ := List.exists_mem_of_length_pos hpos
      exact ⟨e, (List.mem_filter.mp he_fil).1, of_decide_eq_true (List.mem_filter.mp he_fil).2⟩
    have hVerts_hat : surf2Verts (N + c) tris_hat = C_hat := by
      ext w
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, C_hat,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨f', hf', hwf'⟩
        rcases List.mem_append.mp hf' with hf_old | hf_cone
        · rcases List.mem_map.mp hf_old with ⟨f, hf, rfl⟩
          rcases Finset.mem_image.mp hwf' with ⟨x, hxf, rfl⟩
          exact Or.inl ⟨x, hTrisSubC f hf hxf, rfl⟩
        · obtain ⟨r, hfr⟩ := hMemTrisCone.mp hf_cone
          rcases List.mem_map.mp hfr with ⟨e, he, rfl⟩
          rcases Finset.mem_insert.mp hwf' with rfl | hmem
          · exact Or.inr ⟨r, rfl⟩
          · rcases Finset.mem_image.mp hmem with ⟨x, hxe, rfl⟩
            exact Or.inl ⟨x, hKr_sub_C r (((hLb_iff r e).mp he).2 hxe), rfl⟩
      · rintro (⟨x, hxC, rfl⟩ | ⟨r, rfl⟩)
        · rcases (Finset.mem_filter.mp hxC).2 with ⟨f, hf, hxf⟩
          exact ⟨f.image old, List.mem_append_left _ (List.mem_map_of_mem hf),
            Finset.mem_image_of_mem old hxf⟩
        · obtain ⟨v₀, hv₀⟩ := hKr_ne r
          obtain ⟨e₀, he₀, _⟩ := hExEdgeKr r v₀ hv₀
          exact ⟨insert (ap r) (e₀.image old), hConeInHat r (List.mem_map_of_mem he₀),
            Finset.mem_insert_self _ _⟩
    have hChat_ne : C_hat.Nonempty :=
      ⟨ap ⟨0, by omega⟩, Finset.mem_union_right _ (Finset.mem_image_of_mem ap (Finset.mem_univ _))⟩

    let E_old : Finset (Finset (Fin (N + c))) := (surf2Edges N T).image (fun e => e.image old)
    let E_rad_at : Fin c → Finset (Finset (Fin (N + c))) :=
      fun r => (K r).image (fun v => ({ap r, old v} : Finset (Fin (N + c))))
    let E_rad : Finset (Finset (Fin (N + c))) := (Finset.univ : Finset (Fin c)).biUnion E_rad_at

    have hEdges_hat_eq : surf2Edges (N + c) tris_hat = E_old ∪ E_rad := by
      ext e'
      simp only [Finset.mem_union]
      constructor
      · intro he'_surf
        obtain ⟨he'2, f', hf', he'f'⟩ := (Finset.mem_filter.mp he'_surf).2
        by_cases hex_ap : ∃ r : Fin c, ap r ∈ e'
        · right
          obtain ⟨r, hap_e'⟩ := hex_ap
          have hap_f' : ap r ∈ f' := he'f' hap_e'
          have hf'_cone : f' ∈ coneAt r := by
            rcases List.mem_append.mp hf' with hf_old | hf_cone
            · exact absurd hap_f' (hSig_old f' hf_old r)
            · obtain ⟨r₁, hfr₁⟩ := hMemTrisCone.mp hf_cone
              have hr_eq : r = r₁ := (hSig_cone r₁ f' hfr₁ r).mp hap_f'
              rwa [hr_eq]
          rcases List.mem_map.mp hf'_cone with ⟨e, he_Lb, rfl⟩
          have hsd1 : (e' \ {ap r}).card = 1 := by
            have hU := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hap_e')
            have hCard := Finset.card_union_of_disjoint
              (Finset.sdiff_disjoint : Disjoint (e' \ {ap r}) {ap r})
            rw [hU, he'2, Finset.card_singleton] at hCard; omega
          obtain ⟨w, hw_sd⟩ := Finset.card_pos.mp (by omega : 0 < (e' \ {ap r}).card)
          have hwe' : w ∈ e' := (Finset.mem_sdiff.mp hw_sd).1
          have hw_ne : w ≠ ap r := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hw_sd).2
          have hw_img : w ∈ e.image old := by
            rcases Finset.mem_insert.mp (he'f' hwe') with rfl | hm
            · exact absurd rfl hw_ne
            · exact hm
          rcases Finset.mem_image.mp hw_img with ⟨v, hve, rfl⟩
          have he'_pair : e' = {ap r, old v} := by
            symm
            refine Finset.eq_of_subset_of_card_le ?_
              (by rw [he'2, Finset.card_pair (hold_ne_ap v r).symm])
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hap_e'
            · rw [Finset.mem_singleton.mp hz']; exact hwe'
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
            Finset.mem_image.mpr ⟨v, ((hLb_iff r e).mp he_Lb).2 hve, he'_pair.symm⟩⟩
        · left
          let e₀ : Finset (Fin N) := Finset.univ.filter (fun x => old x ∈ e')
          have he₀_img : e₀.image old = e' := by
            ext w
            simp only [e₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hw
              rcases hFinCases w with ⟨x, rfl⟩ | ⟨r, rfl⟩
              · exact ⟨x, hw, rfl⟩
              · exact absurd ⟨r, hw⟩ hex_ap
          have he₀_card2 : e₀.card = 2 := by
            have hc := Finset.card_image_of_injective e₀ hold_inj
            rw [he₀_img, he'2] at hc; exact hc.symm
          have he₀_surf : e₀ ∈ surf2Edges N T := by
            rcases List.mem_append.mp hf' with hf_old | hf_cone
            · rcases List.mem_map.mp hf_old with ⟨f, hf, rfl⟩
              rw [← he₀_img, Finset.image_subset_image_iff hold_inj] at he'f'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀_card2, f, hf, he'f'⟩
            · obtain ⟨r, hfr⟩ := hMemTrisCone.mp hf_cone
              rcases List.mem_map.mp hfr with ⟨e, he_Lb, rfl⟩
              have hsub_img : e₀.image old ⊆ e.image old := by
                rw [he₀_img]; intro w hw
                rcases Finset.mem_insert.mp (he'f' hw) with rfl | hm
                · exact absurd ⟨r, hw⟩ hex_ap
                · exact hm
              have hsub : e₀ ⊆ e := (Finset.image_subset_image_iff hold_inj).mp hsub_img
              have heb : e ∈ E_b := ((hLb_iff r e).mp he_Lb).1
              have heq_e : e₀ = e := Finset.eq_of_subset_of_card_le hsub
                (by rw [(hEb_spec e heb).1, he₀_card2])
              rw [heq_e]; exact (Finset.mem_filter.mp heb).1
          exact Finset.mem_image.mpr ⟨e₀, he₀_surf, he₀_img⟩
      · rintro (he_old | he_rad)
        · rcases Finset.mem_image.mp he_old with ⟨e₀, he₀_surf, rfl⟩
          obtain ⟨he₀2, f, hf, he₀f⟩ := (Finset.mem_filter.mp he₀_surf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Finset.card_image_of_injective e₀ hold_inj, he₀2],
            f.image old, List.mem_append_left _ (List.mem_map_of_mem hf),
            Finset.image_subset_image he₀f⟩
        · rcases Finset.mem_biUnion.mp he_rad with ⟨r, _, he_at⟩
          rcases Finset.mem_image.mp he_at with ⟨v, hv_Kr, rfl⟩
          obtain ⟨e, he_Lb, hve⟩ := hExEdgeKr r v hv_Kr
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (hold_ne_ap v r).symm,
            insert (ap r) (e.image old), hConeInHat r (List.mem_map_of_mem he_Lb), ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hz']
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve)

    have hFilterHatLen : ∀ (p : Finset (Fin (N + c)) → Bool),
        (tris_hat.filter p).length =
          (tris_old.filter p).length + ∑ r : Fin c, ((coneAt r).filter p).length := by
      intro p
      dsimp only [tris_hat, tris_cone]
      rw [List.filter_append, List.length_append, List.filter_flatMap, List.length_flatMap,
          ← Fin.sum_univ_def]

    have hEdge2_hat : ∀ e' ∈ surf2Edges (N + c) tris_hat,
        (tris_hat.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'_surf
      rw [hEdges_hat_eq] at he'_surf
      rw [hFilterHatLen]
      rcases Finset.mem_union.mp he'_surf with he_old | he_rad
      · rcases Finset.mem_image.mp he_old with ⟨e₀, he₀_surf, rfl⟩
        have he₀2 : e₀.card = 2 := (Finset.mem_filter.mp he₀_surf).2.1
        have hLenOld : (tris_old.filter (fun f' => decide (e₀.image old ⊆ f'))).length =
            (T.filter (fun f => decide (e₀ ⊆ f))).length := by
          dsimp only [tris_old]
          rw [List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr fun f _ => ?_
          exact decide_eq_decide.mpr (Finset.image_subset_image_iff hold_inj)
        have hConeSub : ∀ r : Fin c,
            ((coneAt r).filter (fun f' => decide (e₀.image old ⊆ f'))).length =
              if e₀ ∈ L_b r then 1 else 0 := by
          intro r
          dsimp only [coneAt]
          rw [List.filter_map, List.length_map, ← hNodupFilterEq (L_b r) e₀ (hLb_nd r)]
          congr 1
          refine List.filter_congr fun e he => decide_eq_decide.mpr ?_
          constructor
          · intro hsub
            have hsub' : e₀.image old ⊆ e.image old := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
              rcases Finset.mem_insert.mp (hsub hw) with hEq | hm
              · exact absurd hEq (hold_ne_ap x r)
              · exact hm
            exact Finset.eq_of_subset_of_card_le
              ((Finset.image_subset_image_iff hold_inj).mp hsub')
              (by rw [(hEb_spec e ((hLb_iff r e).mp he).1).1, he₀2])
          · rintro rfl
            exact Finset.subset_insert _ _
        rw [hLenOld, Finset.sum_congr rfl fun r _ => hConeSub r]
        by_cases heb : e₀ ∈ E_b
        · have h1 : (T.filter (fun f => decide (e₀ ⊆ f))).length = 1 :=
            (Finset.mem_filter.mp heb).2
          obtain ⟨r₀, hr₀_iff⟩ := hEb_uniq e₀ heb
          have hsum1 : (∑ r : Fin c, if e₀ ∈ L_b r then 1 else 0) = 1 := by
            calc (∑ r : Fin c, if e₀ ∈ L_b r then 1 else 0)
                = ∑ r : Fin c, if r = r₀ then 1 else 0 :=
                  Finset.sum_congr rfl fun r _ => by simp only [hr₀_iff r]
              _ = 1 := by simp
          rw [h1, hsum1]
        · have h2 : (T.filter (fun f => decide (e₀ ⊆ f))).length = 2 := by
            rcases hMultT e₀ he₀_surf with h1 | h2
            · exact absurd (Finset.mem_filter.mpr ⟨he₀_surf, h1⟩) heb
            · exact h2
          have hsum0 : (∑ r : Fin c, if e₀ ∈ L_b r then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            have hnot : e₀ ∉ L_b r := fun hm => heb ((hLb_iff r e₀).mp hm).1
            simp [hnot]
          rw [h2, hsum0]
      · rcases Finset.mem_biUnion.mp he_rad with ⟨r₀, _, he_at⟩
        rcases Finset.mem_image.mp he_at with ⟨v, hv_Kr0, rfl⟩
        have h0_old : (tris_old.filter (fun f' => decide (({ap r₀, old v} : Finset _) ⊆ f'))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro f' hf' hdec
          exact hSig_old f' hf' r₀ ((of_decide_eq_true hdec) (by simp))
        have hSumCone : (∑ r : Fin c,
            ((coneAt r).filter (fun f' => decide (({ap r₀, old v} : Finset _) ⊆ f'))).length) = 2 := by
          rw [Finset.sum_eq_single r₀]
          · dsimp only [coneAt]
            rw [List.filter_map, List.length_map]
            refine Eq.trans ?_ (hDeg_Lb r₀ v hv_Kr0)
            congr 1
            refine List.filter_congr fun e _ => decide_eq_decide.mpr ?_
            constructor
            · intro hsub
              have hm : old v ∈ insert (ap r₀) (e.image old) := hsub (by simp)
              rcases Finset.mem_insert.mp hm with hEq | himg
              · exact absurd hEq (hold_ne_ap v r₀)
              · rcases Finset.mem_image.mp himg with ⟨u, hue, hu_eq⟩
                rwa [← hold_inj hu_eq]
            · intro hve z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hz']
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve)
          · intro r _ hr_ne
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f' hf' hdec
            exact hr_ne.symm ((hSig_cone r f' hf' r₀).mp ((of_decide_eq_true hdec) (by simp)))
          · intro h_abs
            exact absurd (Finset.mem_univ r₀) h_abs
        rw [h0_old, hSumCone]

    have hLk_hat : ∀ w ∈ surf2Verts (N + c) tris_hat,
        let lkEdges := (tris_hat.filter (fun f' => decide (w ∈ f'))).map (fun f' => f' \ {w})
        let lkVerts := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges, u' ∈ s')
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u' ∈ lkVerts, (lkEdges.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
      intro w hw_s
      dsimp only
      let lkEdges := (tris_hat.filter (fun f' => decide (w ∈ f'))).map (fun f' => f' \ {w})
      let lkVerts := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges, u' ∈ s')
      have hDeg2 : ∀ u' ∈ lkVerts, (lkEdges.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
        intro u' hu'
        rcases (Finset.mem_filter.mp hu').2 with ⟨s', hs'_lk, hu's'⟩
        rcases List.mem_map.mp hs'_lk with ⟨f', hf'_fil, rfl⟩
        have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
        have hwf' : w ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
        have hu'f' : u' ∈ f' := (Finset.mem_sdiff.mp hu's').1
        have hu'w : u' ≠ w := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu's').2
        have he'_surf : ({w, u'} : Finset (Fin (N + c))) ∈ surf2Edges (N + c) tris_hat := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu'w.symm, f', hf'_mem, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hwf'
          · rw [Finset.mem_singleton.mp hz']; exact hu'f'
        dsimp only [lkEdges]
        rw [hLkEdgeMult tris_hat w u' hu'w]
        exact hEdge2_hat {w, u'} he'_surf
      refine ⟨?_, hDeg2⟩
      change IsSimpleGraphConn lkVerts lkEdges
      have hw_Chat : w ∈ C_hat := hVerts_hat ▸ hw_s
      rcases Finset.mem_union.mp hw_Chat with hw_old | hw_ap
      · rcases Finset.mem_image.mp hw_old with ⟨v, hvC, rfl⟩
        let lkE_v := (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkV_v := Finset.univ.filter (fun u => ∃ s ∈ lkE_v, u ∈ s)
        have hSubLkOld : ∀ s ∈ lkE_v, s.image old ∈ lkEdges := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_fil, rfl⟩
          have hf_mem : f ∈ T := (List.mem_filter.mp hf_fil).1
          have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_fil).2
          have hf'_mem : f.image old ∈ tris_hat := List.mem_append_left _ (List.mem_map_of_mem hf_mem)
          have hsdiff_eq : (f.image old) \ {old v} = (f \ {v}).image old := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
            exact ⟨fun ⟨⟨x, hxf, hxz⟩, hne⟩ => ⟨x, ⟨hxf, fun hxv => hne (hxz ▸ congrArg old hxv)⟩, hxz⟩,
                   fun ⟨x, ⟨hxf, hxv⟩, hxz⟩ => ⟨⟨x, hxf, hxz⟩, fun hEq => hxv (hold_inj (hxz.trans hEq))⟩⟩
          rw [← hsdiff_eq]
          exact List.mem_map_of_mem
            (List.mem_filter.mpr ⟨hf'_mem, decide_eq_true (Finset.mem_image_of_mem old hvf)⟩)
        have hOldWalk : ∀ u₁ ∈ lkV_v, ∀ u₂ ∈ lkV_v,
            Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s')
              (old u₁) (old u₂) := by
          intro u₁ hu₁ u₂ hu₂
          have hw_push := (hPushConn old lkV_v lkE_v (hLkT v hvC).1).2
            (old u₁) (Finset.mem_image_of_mem old hu₁)
            (old u₂) (Finset.mem_image_of_mem old hu₂)
          refine hRTG_mono (fun a b hstep => ?_) hw_push
          rcases hstep with ⟨s', hs', ha, hb⟩
          rcases List.mem_map.mp hs' with ⟨s, hs, rfl⟩
          exact ⟨s.image old, hSubLkOld s hs, ha, hb⟩
        have hOldInLkV : ∀ u ∈ lkV_v, old u ∈ lkVerts := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.image old, hSubLkOld s hs,
            Finset.mem_image_of_mem old hus⟩
        have hEbInLkV : ∀ e ∈ E_b, v ∈ e → ∀ u ∈ e, u ≠ v → u ∈ lkV_v := by
          intro e heb hve u hue huv
          obtain ⟨_, _, ⟨f, hf, hef⟩, _⟩ := hEb_spec e heb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
            List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true (hef hve)⟩),
            Finset.mem_sdiff.mpr ⟨hef hue, mt Finset.mem_singleton.mp huv⟩⟩
        have hLkSymm : ∀ a b,
            Relation.ReflTransGen (fun x y => ∃ s' ∈ lkEdges, x ∈ s' ∧ y ∈ s') a b →
            Relation.ReflTransGen (fun x y => ∃ s' ∈ lkEdges, x ∈ s' ∧ y ∈ s') b a :=
          fun _ _ => hRTG_symm_rel (fun _ _ ⟨s', hs', hx, hy⟩ => ⟨s', hs', hy, hx⟩)
        by_cases hv_vb : v ∈ V_b
        · have hv_bi : v ∈ (Finset.univ : Finset (Fin c)).biUnion K := hBiUnion_K.symm ▸ hv_vb
          rcases Finset.mem_biUnion.mp hv_bi with ⟨r₀, _, hv_Kr0⟩
          obtain ⟨e₀, he₀_Lb, hve₀⟩ := hExEdgeKr r₀ v hv_Kr0
          have he₀_b : e₀ ∈ E_b := ((hLb_iff r₀ e₀).mp he₀_Lb).1
          have hsd1 : (e₀ \ {v}).card = 1 := by
            have hU := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hve₀)
            have hCard := Finset.card_union_of_disjoint
              (Finset.sdiff_disjoint : Disjoint (e₀ \ {v}) {v})
            rw [hU, (hEb_spec e₀ he₀_b).1, Finset.card_singleton] at hCard; omega
          obtain ⟨u₀, hu₀_sd⟩ := Finset.card_pos.mp (by omega : 0 < (e₀ \ {v}).card)
          have hu₀_e₀ : u₀ ∈ e₀ := (Finset.mem_sdiff.mp hu₀_sd).1
          have hu₀_ne : u₀ ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu₀_sd).2
          have hu₀_lkV : u₀ ∈ lkV_v := hEbInLkV e₀ he₀_b hve₀ u₀ hu₀_e₀ hu₀_ne
          have hap_step : Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s')
              (ap r₀) (old u₀) := by
            let f'₀ := insert (ap r₀) (e₀.image old)
            have hf'₀_mem : f'₀ ∈ tris_hat := hConeInHat r₀ (List.mem_map_of_mem he₀_Lb)
            have hs'₀_mem : f'₀ \ {old v} ∈ lkEdges :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨hf'₀_mem, decide_eq_true
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hve₀))⟩)
            exact Relation.ReflTransGen.single ⟨f'₀ \ {old v}, hs'₀_mem,
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
                mt Finset.mem_singleton.mp (hold_ne_ap v r₀).symm⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hu₀_e₀),
                mt Finset.mem_singleton.mp (fun h => hu₀_ne (hold_inj h))⟩⟩
          have hToHub : ∀ z ∈ lkVerts,
              Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s') z (old u₀) := by
            intro z hz
            rcases (Finset.mem_filter.mp hz).2 with ⟨s', hs'_lk, hzs'⟩
            rcases List.mem_map.mp hs'_lk with ⟨f', hf'_fil, rfl⟩
            have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
            have hvf' : old v ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
            have hzf' : z ∈ f' := (Finset.mem_sdiff.mp hzs').1
            have hzv : z ≠ old v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hzs').2
            rcases List.mem_append.mp hf'_mem with hf_old | hf_cone
            · rcases List.mem_map.mp hf_old with ⟨f, hf, rfl⟩
              rcases Finset.mem_image.mp hvf' with ⟨v', hv'f, hv'_eq⟩
              have hvf : v ∈ f := hold_inj hv'_eq ▸ hv'f
              rcases Finset.mem_image.mp hzf' with ⟨u, huf, rfl⟩
              have huv : u ≠ v := fun h => hzv (congrArg old h)
              have hu_lkV : u ∈ lkV_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
                List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩),
                Finset.mem_sdiff.mpr ⟨huf, mt Finset.mem_singleton.mp huv⟩⟩
              exact hOldWalk u hu_lkV u₀ hu₀_lkV
            · obtain ⟨r, hfr⟩ := hMemTrisCone.mp hf_cone
              rcases List.mem_map.mp hfr with ⟨e, he_Lb, rfl⟩
              have hve : v ∈ e := by
                rcases Finset.mem_insert.mp hvf' with hEq | himg
                · exact absurd hEq (hold_ne_ap v r)
                · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                  exact hold_inj hv'_eq ▸ hv'e
              have hr_eq : r = r₀ := by
                by_contra hne
                exact Finset.disjoint_left.mp (hKr_disj r r₀ hne)
                  (((hLb_iff r e).mp he_Lb).2 hve) hv_Kr0
              subst hr_eq
              rcases Finset.mem_insert.mp hzf' with rfl | himg
              · exact hap_step
              · rcases Finset.mem_image.mp himg with ⟨u, hue, rfl⟩
                have huv : u ≠ v := fun h => hzv (congrArg old h)
                exact hOldWalk u (hEbInLkV e ((hLb_iff r e).mp he_Lb).1 hve u hue huv) u₀ hu₀_lkV
          exact ⟨⟨old u₀, hOldInLkV u₀ hu₀_lkV⟩, fun a ha b hb =>
            (hToHub a ha).trans (hLkSymm _ _ (hToHub b hb))⟩
        · obtain ⟨u₀, hu₀_lkV⟩ := (hLkT v hvC).1.1
          have hToHub : ∀ z ∈ lkVerts,
              Relation.ReflTransGen (fun a b => ∃ s' ∈ lkEdges, a ∈ s' ∧ b ∈ s') z (old u₀) := by
            intro z hz
            rcases (Finset.mem_filter.mp hz).2 with ⟨s', hs'_lk, hzs'⟩
            rcases List.mem_map.mp hs'_lk with ⟨f', hf'_fil, rfl⟩
            have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
            have hvf' : old v ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
            have hzf' : z ∈ f' := (Finset.mem_sdiff.mp hzs').1
            have hzv : z ≠ old v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hzs').2
            rcases List.mem_append.mp hf'_mem with hf_old | hf_cone
            · rcases List.mem_map.mp hf_old with ⟨f, hf, rfl⟩
              rcases Finset.mem_image.mp hvf' with ⟨v', hv'f, hv'_eq⟩
              have hvf : v ∈ f := hold_inj hv'_eq ▸ hv'f
              rcases Finset.mem_image.mp hzf' with ⟨u, huf, rfl⟩
              have huv : u ≠ v := fun h => hzv (congrArg old h)
              have hu_lkV : u ∈ lkV_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v},
                List.mem_map_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hvf⟩),
                Finset.mem_sdiff.mpr ⟨huf, mt Finset.mem_singleton.mp huv⟩⟩
              exact hOldWalk u hu_lkV u₀ hu₀_lkV
            · obtain ⟨r, hfr⟩ := hMemTrisCone.mp hf_cone
              rcases List.mem_map.mp hfr with ⟨e, he_Lb, rfl⟩
              exfalso
              rcases Finset.mem_insert.mp hvf' with hEq | himg
              · exact hold_ne_ap v r hEq
              · rcases Finset.mem_image.mp himg with ⟨v', hv'e, hv'_eq⟩
                exact hv_vb (hKr_sub_Vb r (((hLb_iff r e).mp he_Lb).2 (hold_inj hv'_eq ▸ hv'e)))
          exact ⟨⟨old u₀, hOldInLkV u₀ hu₀_lkV⟩, fun a ha b hb =>
            (hToHub a ha).trans (hLkSymm _ _ (hToHub b hb))⟩
      · rcases Finset.mem_image.mp hw_ap with ⟨r, _, rfl⟩
        have hMemLk_ap : ∀ s' : Finset (Fin (N + c)),
            s' ∈ lkEdges ↔ ∃ e ∈ L_b r, s' = e.image old := by
          intro s'
          dsimp only [lkEdges]
          rw [List.mem_map]
          constructor
          · rintro ⟨f', hf'_fil, rfl⟩
            have hf'_mem : f' ∈ tris_hat := (List.mem_filter.mp hf'_fil).1
            have hap_f' : ap r ∈ f' := of_decide_eq_true (List.mem_filter.mp hf'_fil).2
            have hf'_cone : f' ∈ coneAt r := by
              rcases List.mem_append.mp hf'_mem with hf_old | hf_cone
              · exact absurd hap_f' (hSig_old f' hf_old r)
              · obtain ⟨r₁, hfr₁⟩ := hMemTrisCone.mp hf_cone
                have hr_eq : r = r₁ := (hSig_cone r₁ f' hfr₁ r).mp hap_f'
                rwa [hr_eq]
            rcases List.mem_map.mp hf'_cone with ⟨e, he_Lb, rfl⟩
            refine ⟨e, he_Lb, ?_⟩
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, hne⟩ => h1.elim (fun hEq => absurd hEq hne) id,
                   fun hz => ⟨Or.inr hz, fun hEq => hap_not_img r e (hEq ▸ hz)⟩⟩
          · rintro ⟨e, he_Lb, rfl⟩
            refine ⟨insert (ap r) (e.image old),
              List.mem_filter.mpr ⟨hConeInHat r (List.mem_map_of_mem he_Lb),
                decide_eq_true (Finset.mem_insert_self _ _)⟩, ?_⟩
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, hne⟩ => h1.elim (fun hEq => absurd hEq hne) id,
                   fun hz => ⟨Or.inr hz, fun hEq => hap_not_img r e (hEq ▸ hz)⟩⟩
        have hLkVerts_ap : lkVerts = (K r).image old := by
          ext z
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hMemLk_ap,
            Finset.mem_image]
          constructor
          · rintro ⟨s', ⟨e, he_Lb, rfl⟩, hzs'⟩
            rcases Finset.mem_image.mp hzs' with ⟨x, hxe, rfl⟩
            exact ⟨x, ((hLb_iff r e).mp he_Lb).2 hxe, rfl⟩
          · rintro ⟨x, hx_Kr, rfl⟩
            obtain ⟨e, he_Lb, hxe⟩ := hExEdgeKr r x hx_Kr
            exact ⟨e.image old, ⟨e, he_Lb, rfl⟩, Finset.mem_image_of_mem old hxe⟩
        rw [hLkVerts_ap]
        have hPush := hPushConn old (K r) (L_b r) (hConn_Lb r)
        refine ⟨hPush.1, fun a ha b hb => ?_⟩
        refine hRTG_mono (fun x y hstep => ?_) (hPush.2 a ha b hb)
        rcases hstep with ⟨s', hs', hx, hy⟩
        rcases List.mem_map.mp hs' with ⟨e, he_Lb, rfl⟩
        exact ⟨e.image old, (hMemLk_ap _).mpr ⟨e, he_Lb, rfl⟩, hx, hy⟩

    have hClosed_hat : IsClosedCombSurf2 (N + c) tris_hat :=
      ⟨htris_hat_ne, htris_hat_nd, htris_hat_card3, hEdge2_hat, hLk_hat⟩

    have hConn_hat : IsSimpleGraphConn C_hat tris_hat := by
      let r₀ : Fin c := ⟨0, by omega⟩
      obtain ⟨x₀, hx₀_Kr0⟩ := hKr_ne r₀
      have hx₀C : x₀ ∈ C := hKr_sub_C r₀ hx₀_Kr0
      have hOldConn : ∀ u₁ ∈ C, ∀ u₂ ∈ C,
          Relation.ReflTransGen (fun a b => ∃ f' ∈ tris_hat, a ∈ f' ∧ b ∈ f')
            (old u₁) (old u₂) := by
        intro u₁ hu₁ u₂ hu₂
        have hw := (hPushConn old C T hConnT).2
          (old u₁) (Finset.mem_image_of_mem old hu₁)
          (old u₂) (Finset.mem_image_of_mem old hu₂)
        refine hRTG_mono (fun a b hstep => ?_) hw
        rcases hstep with ⟨f', hf', ha, hb⟩
        exact ⟨f', List.mem_append_left _ hf', ha, hb⟩
      have hToX0 : ∀ z ∈ C_hat,
          Relation.ReflTransGen (fun a b => ∃ f' ∈ tris_hat, a ∈ f' ∧ b ∈ f') z (old x₀) := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz_old | hz_ap
        · rcases Finset.mem_image.mp hz_old with ⟨u, huC, rfl⟩
          exact hOldConn u huC x₀ hx₀C
        · rcases Finset.mem_image.mp hz_ap with ⟨r, _, rfl⟩
          obtain ⟨y_r, hy_Kr⟩ := hKr_ne r
          obtain ⟨e_r, he_Lb, hye⟩ := hExEdgeKr r y_r hy_Kr
          have hStep : Relation.ReflTransGen (fun a b => ∃ f' ∈ tris_hat, a ∈ f' ∧ b ∈ f')
              (ap r) (old y_r) :=
            Relation.ReflTransGen.single
              ⟨insert (ap r) (e_r.image old), hConeInHat r (List.mem_map_of_mem he_Lb),
               Finset.mem_insert_self _ _,
               Finset.mem_insert_of_mem (Finset.mem_image_of_mem old hye)⟩
          exact hStep.trans (hOldConn y_r (hKr_sub_C r hy_Kr) x₀ hx₀C)
      exact ⟨hChat_ne, fun a ha b hb =>
        (hToX0 a ha).trans
          (hRTG_symm_rel (fun _ _ ⟨f', hf', hx, hy⟩ => ⟨f', hf', hy, hx⟩) (hToX0 b hb))⟩

    have hChat_card : C_hat.card = C.card + c := by
      have hDisj_C : Disjoint (C.image old) (Finset.univ.image ap) := by
        rw [Finset.disjoint_left]
        intro z hz_old hz_ap
        rcases Finset.mem_image.mp hz_old with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hz_ap with ⟨r, _, hEq⟩
        exact hold_ne_ap x r hEq.symm
      dsimp only [C_hat]
      rw [Finset.card_union_of_disjoint hDisj_C,
          Finset.card_image_of_injective C hold_inj,
          Finset.card_image_of_injective Finset.univ hap_inj,
          Finset.card_fin]
    have hEdges_hat_card :
        (surf2Edges (N + c) tris_hat).card =
          (surf2Edges N T).card + ∑ r : Fin c, (K r).card := by
      have hDisj_old_rad : Disjoint E_old E_rad := by
        rw [Finset.disjoint_left]
        intro e' he_old he_rad
        rcases Finset.mem_image.mp he_old with ⟨e₀, _, rfl⟩
        rcases Finset.mem_biUnion.mp he_rad with ⟨r, _, he_at⟩
        rcases Finset.mem_image.mp he_at with ⟨v, _, hEq⟩
        exact hap_not_img r e₀ (hEq ▸ Finset.mem_insert_self _ _)
      have hRadPairDisj : (↑(Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint E_rad_at := by
        intro r₁ _ r₂ _ hne
        change Disjoint (E_rad_at r₁) (E_rad_at r₂)
        rw [Finset.disjoint_left]
        intro e' he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨v₂, _, hEq⟩
        have hm : ap r₁ ∈ ({ap r₂, old v₂} : Finset _) := hEq ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact hne (hap_inj h1)
        · exact hold_ne_ap v₂ r₁ (Finset.mem_singleton.mp h2).symm
      have hRadInj : ∀ r : Fin c,
          Function.Injective (fun v : Fin N => ({ap r, old v} : Finset (Fin (N + c)))) := by
        intro r v₁ v₂ hEq
        dsimp only at hEq
        have hm : old v₁ ∈ ({ap r, old v₂} : Finset _) := by rw [← hEq]; simp
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact absurd h1 (hold_ne_ap v₁ r)
        · exact hold_inj (Finset.mem_singleton.mp h2)
      rw [hEdges_hat_eq, Finset.card_union_of_disjoint hDisj_old_rad,
          Finset.card_image_of_injective _ (Finset.image_injective hold_inj),
          Finset.card_biUnion hRadPairDisj]
      congr 1
      exact Finset.sum_congr rfl fun r _ => Finset.card_image_of_injective (K r) (hRadInj r)
    have hTris_hat_len : tris_hat.length = T.length + ∑ r : Fin c, (K r).card := by
      dsimp only [tris_hat, tris_old, tris_cone]
      rw [List.length_append, List.length_map, List.length_flatMap, ← Fin.sum_univ_def]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [coneAt]
      rw [List.length_map, hLen_Lb r]
    have hChi_hat :
        ((C_hat.card : ℤ) - ((surf2Edges (N + c) tris_hat).card : ℤ) + (tris_hat.length : ℤ)) =
          ((C.card : ℤ) - ((surf2Edges N T).card : ℤ) + (T.length : ℤ)) + (c : ℤ) := by
      rw [hChat_card, hEdges_hat_card, hTris_hat_len]
      push_cast
      ring

    
    have hori_nd : ori.Nodup := List.Nodup.of_map triSet hT_nd
    have hq_dist : ∀ q ∈ ori, q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1 := by
      intro q hq
      have hc3 : (triSet q).card = 3 := hT_card3 (triSet q) (List.mem_map_of_mem hq)
      refine ⟨?_, ?_, ?_⟩ <;> intro hEq
      · dsimp only [triSet] at hc3
        rw [hEq, Finset.insert_eq_of_mem (by simp)] at hc3
        have := @Finset.card_le_two _ _ q.2.1 q.2.2; omega
      · dsimp only [triSet] at hc3
        rw [hEq, Finset.pair_eq_singleton] at hc3
        have := @Finset.card_le_two _ _ q.1 q.2.2; omega
      · have hsub2 : triSet q = {q.1, q.2.1} := by
          dsimp only [triSet]; rw [hEq]; ext w; simp; tauto
        rw [hsub2] at hc3
        have := @Finset.card_le_two _ _ q.1 q.2.1; omega
    have hDirSub : ∀ q ∈ ori, ∀ x y : Fin N,
        fc1edTriHasDirEdge q x y = true → x ≠ y ∧ x ∈ triSet q ∧ y ∈ triSet q := by
      intro q hq x y hdir
      obtain ⟨h12, h23, h31⟩ := hq_dist q hq
      rcases of_decide_eq_true hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h12, by simp [triSet], by simp [triSet]⟩
      · exact ⟨h23, by simp [triSet], by simp [triSet]⟩
      · exact ⟨h31, by simp [triSet], by simp [triSet]⟩
    have hDirFlip : ∀ q ∈ ori, ∀ x y : Fin N,
        x ≠ y → x ∈ triSet q → y ∈ triSet q →
        fc1edTriHasDirEdge q y x = ! fc1edTriHasDirEdge q x y := by
      intro q hq x y hxy hx hy
      obtain ⟨h12, h23, h31⟩ := hq_dist q hq
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · unfold fc1edTriHasDirEdge; simp [h12, h12.symm, h23, h31.symm]
      · unfold fc1edTriHasDirEdge; simp [h12, h23.symm, h31, h31.symm]
      · unfold fc1edTriHasDirEdge; simp [h12, h12.symm, h23, h31.symm]
      · exact absurd rfl hxy
      · unfold fc1edTriHasDirEdge; simp [h12.symm, h23, h23.symm, h31]
      · unfold fc1edTriHasDirEdge; simp [h12, h23.symm, h31, h31.symm]
      · unfold fc1edTriHasDirEdge; simp [h12.symm, h23, h23.symm, h31]
      · exact absurd rfl hxy
    have hFilOriLen : ∀ e : Finset (Fin N),
        (ori.filter (fun q => decide (e ⊆ triSet q))).length =
          (T.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      change (ori.filter ((fun f => decide (e ⊆ f)) ∘ triSet)).length = _
      rw [← List.length_map (f := triSet), ← List.filter_map]
    have hExBdryPair : ∀ (e : Finset (Fin N)), e ∈ E_b →
        ∃ p : Fin N × Fin N,
          p.1 ≠ p.2 ∧
          ({p.1, p.2} : Finset (Fin N)) = e ∧
          (∃ q ∈ ori, fc1edTriHasDirEdge q p.1 p.2 = true) ∧
          (∀ q ∈ ori, ∀ x y : Fin N,
            ({x, y} : Finset (Fin N)) = e → fc1edTriHasDirEdge q x y = true →
            x = p.1 ∧ y = p.2) := by
      intro e heb
      obtain ⟨he2, _, _, hlen1⟩ := hEb_spec e heb
      have hlen_ori : (ori.filter (fun q => decide (e ⊆ triSet q))).length = 1 := by
        rw [hFilOriLen e]; exact hlen1
      rcases hfl : ori.filter (fun q => decide (e ⊆ triSet q)) with _ | ⟨q₀, _ | _⟩
      · rw [hfl] at hlen_ori; simp at hlen_ori
      · have hq₀_fl : q₀ ∈ ori.filter (fun q => decide (e ⊆ triSet q)) := by
          rw [hfl]; simp
        have hq₀ : q₀ ∈ ori := (List.mem_filter.mp hq₀_fl).1
        have he_q₀ : e ⊆ triSet q₀ := of_decide_eq_true (List.mem_filter.mp hq₀_fl).2
        have hOnlyQ₀ : ∀ q ∈ ori, e ⊆ triSet q → q = q₀ := by
          intro q hq heq
          have hm : q ∈ ori.filter (fun z => decide (e ⊆ triSet z)) :=
            List.mem_filter.mpr ⟨hq, decide_eq_true heq⟩
          rw [hfl] at hm; simpa using hm
        rcases Finset.card_eq_two.mp he2 with ⟨a, b, hab, he_ab⟩
        have ha_q₀ : a ∈ triSet q₀ := he_q₀ (he_ab ▸ by simp)
        have hb_q₀ : b ∈ triSet q₀ := he_q₀ (he_ab ▸ by simp)
        by_cases hab_dir : fc1edTriHasDirEdge q₀ a b = true
        · refine ⟨(a, b), hab, he_ab.symm, ⟨q₀, hq₀, hab_dir⟩, ?_⟩
          intro q hq x y hxy_e hxy_dir
          obtain ⟨hxy_ne, hx_q, hy_q⟩ := hDirSub q hq x y hxy_dir
          have he_sub_q : e ⊆ triSet q := by
            rw [← hxy_e]; intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_q
            · rw [Finset.mem_singleton.mp hz']; exact hy_q
          have hq_eq : q = q₀ := hOnlyQ₀ q hq he_sub_q
          subst hq_eq
          have hx_mem : x ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          have hy_mem : y ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          rcases Finset.mem_insert.mp hx_mem with rfl | hxb
          · rcases Finset.mem_insert.mp hy_mem with rfl | hyb
            · exact absurd rfl hxy_ne
            · exact ⟨rfl, Finset.mem_singleton.mp hyb⟩
          · have hxb' : x = b := Finset.mem_singleton.mp hxb
            subst hxb'
            rcases Finset.mem_insert.mp hy_mem with hy_eq | hyb
            · subst hy_eq
              exfalso
              have hflip := hDirFlip q hq y x hab ha_q₀ hb_q₀
              rw [hab_dir, hxy_dir] at hflip
              simp at hflip
            · exact absurd (Finset.mem_singleton.mp hyb).symm hxy_ne
        · have hba_dir : fc1edTriHasDirEdge q₀ b a = true := by
            rw [hDirFlip q₀ hq₀ a b hab ha_q₀ hb_q₀, Bool.eq_false_iff.mpr hab_dir]
            rfl
          have he_ba : ({b, a} : Finset (Fin N)) = e := (Finset.pair_comm b a).trans he_ab.symm
          refine ⟨(b, a), hab.symm, he_ba, ⟨q₀, hq₀, hba_dir⟩, ?_⟩
          intro q hq x y hxy_e hxy_dir
          obtain ⟨hxy_ne, hx_q, hy_q⟩ := hDirSub q hq x y hxy_dir
          have he_sub_q : e ⊆ triSet q := by
            rw [← hxy_e]; intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx_q
            · rw [Finset.mem_singleton.mp hz']; exact hy_q
          have hq_eq : q = q₀ := hOnlyQ₀ q hq he_sub_q
          subst hq_eq
          have hx_mem : x ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          have hy_mem : y ∈ ({a, b} : Finset (Fin N)) := by rw [← he_ab, ← hxy_e]; simp
          rcases Finset.mem_insert.mp hx_mem with rfl | hxb
          · rcases Finset.mem_insert.mp hy_mem with rfl | hyb
            · exact absurd rfl hxy_ne
            · have hyb' : y = b := Finset.mem_singleton.mp hyb
              subst hyb'
              exact absurd hxy_dir hab_dir
          · have hxb' : x = b := Finset.mem_singleton.mp hxb
            subst hxb'
            rcases Finset.mem_insert.mp hy_mem with rfl | hyb
            · exact ⟨rfl, rfl⟩
            · exact absurd (Finset.mem_singleton.mp hyb).symm hxy_ne
      · rw [hfl] at hlen_ori; simp at hlen_ori
    let bdryPair : (e : Finset (Fin N)) → e ∈ E_b → Fin N × Fin N :=
      fun e he => Classical.choose (hExBdryPair e he)
    let src : (e : Finset (Fin N)) → e ∈ E_b → Fin N := fun e he => (bdryPair e he).1
    let dst : (e : Finset (Fin N)) → e ∈ E_b → Fin N := fun e he => (bdryPair e he).2
    have hPairSpec : ∀ (e : Finset (Fin N)) (he : e ∈ E_b),
        src e he ≠ dst e he ∧
        ({src e he, dst e he} : Finset (Fin N)) = e ∧
        (∃ q ∈ ori, fc1edTriHasDirEdge q (src e he) (dst e he) = true) ∧
        (∀ q ∈ ori, ∀ x y : Fin N,
          ({x, y} : Finset (Fin N)) = e → fc1edTriHasDirEdge q x y = true →
          x = src e he ∧ y = dst e he) :=
      fun e he => Classical.choose_spec (hExBdryPair e he)

    have hFlowUniq : ∀ v ∈ V_b,
        (∀ (e_a : Finset (Fin N)) (he_a : e_a ∈ E_b)
           (e_b : Finset (Fin N)) (he_b : e_b ∈ E_b),
           dst e_a he_a = v → dst e_b he_b = v → e_a = e_b) ∧
        (∀ (e_a : Finset (Fin N)) (he_a : e_a ∈ E_b)
           (e_b : Finset (Fin N)) (he_b : e_b ∈ E_b),
           src e_a he_a = v → src e_b he_b = v → e_a = e_b) := by
      intro v hv_vb
      let F : (Fin N × Fin N × Fin N) → Fin N → ℤ := fun q u =>
        (if fc1edTriHasDirEdge q v u = true then 1 else 0) -
        (if fc1edTriHasDirEdge q u v = true then 1 else 0)
      have hSingleIndicator : ∀ (u₀ : Fin N), u₀ ≠ v →
          ∀ (P : Fin N → Prop) [DecidablePred P],
          (∀ u : Fin N, P u ↔ u = u₀) →
          (∑ u ∈ Finset.univ \ {v}, if P u then (1 : ℤ) else 0) = 1 := by
        intro u₀ hu₀v P _ hP
        rw [Finset.sum_boole]
        have hfeq : (Finset.univ \ {v}).filter P = {u₀} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_singleton, hP u]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hu₀v, h⟩⟩
        rw [hfeq, Finset.card_singleton]
        rfl
      have hRowZero : ∀ q ∈ ori.toFinset, (∑ u ∈ Finset.univ \ {v}, F q u) = 0 := by
        intro q hq_fin
        have hq : q ∈ ori := List.mem_toFinset.mp hq_fin
        obtain ⟨h12, h23, h31⟩ := hq_dist q hq
        by_cases hvq : v ∈ triSet q
        · have hExOutIn : ∃ u_out u_in : Fin N,
              u_out ≠ v ∧ u_in ≠ v ∧
              (∀ u : Fin N, fc1edTriHasDirEdge q v u = true ↔ u = u_out) ∧
              (∀ u : Fin N, fc1edTriHasDirEdge q u v = true ↔ u = u_in) := by
            simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at hvq
            rcases hvq with rfl | rfl | rfl
            · refine ⟨q.2.1, q.2.2, h12.symm, h31, fun u => ?_, fun u => ?_⟩
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact h2
                  · exact absurd h1 h12
                  · exact absurd h1 h31.symm
                · rintro rfl; exact decide_eq_true (Or.inl ⟨rfl, rfl⟩)
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact absurd h2 h12
                  · exact absurd h2 h31.symm
                  · exact h1
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inr ⟨rfl, rfl⟩))
            · refine ⟨q.2.2, q.1, h23.symm, h12, fun u => ?_, fun u => ?_⟩
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact absurd h1 h12.symm
                  · exact h2
                  · exact absurd h1 h23
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact h1
                  · exact absurd h2 h23
                  · exact absurd h2 h12.symm
                · rintro rfl; exact decide_eq_true (Or.inl ⟨rfl, rfl⟩)
            · refine ⟨q.1, q.2.1, h31.symm, h23, fun u => ?_, fun u => ?_⟩
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h1 h31
                  · exact absurd h1 h23.symm
                  · exact h2
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · constructor
                · intro hd
                  rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h2 h23.symm
                  · exact h1
                  · exact absurd h2 h31
                · rintro rfl; exact decide_eq_true (Or.inr (Or.inl ⟨rfl, rfl⟩))
          obtain ⟨u_out, u_in, hu_out, hu_in, hOutIff, hInIff⟩ := hExOutIn
          dsimp only [F]
          rw [Finset.sum_sub_distrib,
              hSingleIndicator u_out hu_out _ hOutIff,
              hSingleIndicator u_in hu_in _ hInIff,
              sub_self]
        · refine Finset.sum_eq_zero fun u _ => ?_
          have h1 : fc1edTriHasDirEdge q v u ≠ true := fun hd => hvq (hDirSub q hq v u hd).2.1
          have h2 : fc1edTriHasDirEdge q u v ≠ true := fun hd => hvq (hDirSub q hq u v hd).2.2
          dsimp only [F]
          simp [h1, h2]
      let S_v : Fin N → ℤ := fun u => ∑ q ∈ ori.toFinset, F q u
      have hColSumZero : (∑ u ∈ Finset.univ \ {v}, S_v u) = 0 := by
        dsimp only [S_v]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero hRowZero
      have hSv_eval : ∀ u ∈ Finset.univ \ {v},
          let e_u : Finset (Fin N) := {v, u}
          (e_u ∉ E_b → S_v u = 0) ∧
          (∀ he_u : e_u ∈ E_b,
            (dst e_u he_u = v → S_v u = -1) ∧
            (src e_u he_u = v → S_v u = 1)) := by
        intro u hu_sd
        have huv : u ≠ v := mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu_sd).2
        let e_u : Finset (Fin N) := {v, u}
        have hSv_fil : S_v u =
            ∑ q ∈ (ori.filter (fun q => decide (e_u ⊆ triSet q))).toFinset, F q u := by
          have hFinEq : (ori.filter (fun q => decide (e_u ⊆ triSet q))).toFinset =
              ori.toFinset.filter (fun q => e_u ⊆ triSet q) := by
            ext q; simp
          rw [hFinEq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q hq_fin => ?_
          have hq : q ∈ ori := List.mem_toFinset.mp hq_fin
          by_cases hsub : e_u ⊆ triSet q
          · simp [hsub]
          · have h1 : fc1edTriHasDirEdge q v u ≠ true := fun hd => hsub (by
              obtain ⟨_, hvq, huq⟩ := hDirSub q hq v u hd
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvq
              · rw [Finset.mem_singleton.mp hz']; exact huq)
            have h2 : fc1edTriHasDirEdge q u v ≠ true := fun hd => hsub (by
              obtain ⟨_, huq, hvq⟩ := hDirSub q hq u v hd
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hvq
              · rw [Finset.mem_singleton.mp hz']; exact huq)
            simp [hsub, F, h1, h2]
        refine ⟨?_, ?_⟩
        · intro hnot_eb
          by_cases he_surf : e_u ∈ surf2Edges N T
          · have hlen2 : (ori.filter (fun q => decide (e_u ⊆ triSet q))).length = 2 := by
              rw [hFilOriLen e_u]
              rcases hMultT e_u he_surf with h1 | h2
              · exact absurd (Finset.mem_filter.mpr ⟨he_surf, h1⟩) hnot_eb
              · exact h2
            rcases hfl : ori.filter (fun q => decide (e_u ⊆ triSet q)) with
              _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩
            · rw [hfl] at hlen2; simp at hlen2
            · rw [hfl] at hlen2; simp at hlen2
            · have hnd_fl := hori_nd.filter (fun q => decide (e_u ⊆ triSet q))
              rw [hfl] at hnd_fl
              have hq12 : q₁ ≠ q₂ := fun h => (List.nodup_cons.mp hnd_fl).1 (by simp [h])
              have hq₁_fl : q₁ ∈ ori.filter (fun q => decide (e_u ⊆ triSet q)) := by rw [hfl]; simp
              have hq₂_fl : q₂ ∈ ori.filter (fun q => decide (e_u ⊆ triSet q)) := by rw [hfl]; simp
              have hq₁ : q₁ ∈ ori := (List.mem_filter.mp hq₁_fl).1
              have he_q₁ : e_u ⊆ triSet q₁ := of_decide_eq_true (List.mem_filter.mp hq₁_fl).2
              have hq₂ : q₂ ∈ ori := (List.mem_filter.mp hq₂_fl).1
              have he_q₂ : e_u ⊆ triSet q₂ := of_decide_eq_true (List.mem_filter.mp hq₂_fl).2
              have htf_pair : ([q₁, q₂] : List _).toFinset = {q₁, q₂} := by ext z; simp
              rw [hSv_fil, hfl, htf_pair, Finset.sum_pair hq12]
              have hfl1 := hDirFlip q₁ hq₁ v u huv.symm
                (he_q₁ (by simp [e_u])) (he_q₁ (by simp [e_u]))
              have hfl2 := hDirFlip q₂ hq₂ v u huv.symm
                (he_q₂ (by simp [e_u])) (he_q₂ (by simp [e_u]))
              dsimp only [F]
              rw [hfl1, hfl2]
              cases hb1 : fc1edTriHasDirEdge q₁ v u <;>
                cases hb2 : fc1edTriHasDirEdge q₂ v u
              · exfalso
                rw [hb1] at hfl1; rw [hb2] at hfl2
                exact hNoDupOri q₁ hq₁ q₂ hq₂ hq12 u v ⟨hfl1, hfl2⟩
              · simp
              · simp
              · exfalso
                exact hNoDupOri q₁ hq₁ q₂ hq₂ hq12 v u ⟨hb1, hb2⟩
            · rw [hfl] at hlen2; simp at hlen2
          · have hnil : ori.filter (fun q => decide (e_u ⊆ triSet q)) = [] := by
              rw [← List.length_eq_zero_iff, hFilOriLen e_u, List.length_eq_zero_iff,
                  List.filter_eq_nil_iff]
              intro f hf hdec
              exact he_surf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.card_pair huv.symm, f, hf, of_decide_eq_true hdec⟩)
            rw [hSv_fil, hnil]; simp
        · intro he_u
          have hlen1 : (ori.filter (fun q => decide (e_u ⊆ triSet q))).length = 1 := by
            rw [hFilOriLen e_u]; exact (hEb_spec e_u he_u).2.2.2
          rcases hfl : ori.filter (fun q => decide (e_u ⊆ triSet q)) with _ | ⟨q₀, _ | _⟩
          · rw [hfl] at hlen1; simp at hlen1
          · have hq₀_fl : q₀ ∈ ori.filter (fun q => decide (e_u ⊆ triSet q)) := by rw [hfl]; simp
            have hq₀ : q₀ ∈ ori := (List.mem_filter.mp hq₀_fl).1
            have he_q₀ : e_u ⊆ triSet q₀ := of_decide_eq_true (List.mem_filter.mp hq₀_fl).2
            have hOnlyQ₀ : ∀ q ∈ ori, e_u ⊆ triSet q → q = q₀ := by
              intro q hq heq
              have hm : q ∈ ori.filter (fun z => decide (e_u ⊆ triSet z)) :=
                List.mem_filter.mpr ⟨hq, decide_eq_true heq⟩
              rw [hfl] at hm; simpa using hm
            obtain ⟨hsd_ne, hsd_eq, ⟨q_p, hq_p, hdir_p⟩, _⟩ := hPairSpec e_u he_u
            have hqp_eq : q_p = q₀ := by
              apply hOnlyQ₀ q_p hq_p
              rw [← hsd_eq]; intro z hz
              obtain ⟨_, h1, h2⟩ := hDirSub q_p hq_p _ _ hdir_p
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact h1
              · rw [Finset.mem_singleton.mp hz']; exact h2
            subst hqp_eq
            have htf_one : ([q_p] : List _).toFinset = {q_p} := by ext z; simp
            rw [hSv_fil, hfl, htf_one, Finset.sum_singleton]
            have hfl0 := hDirFlip q_p hq_p v u huv.symm
              (he_q₀ (by simp [e_u])) (he_q₀ (by simp [e_u]))
            refine ⟨?_, ?_⟩
            · intro hdst_v
              have hsrc_u : src e_u he_u = u := by
                have hm : src e_u he_u ∈ ({src e_u he_u, dst e_u he_u} : Finset (Fin N)) := by simp
                rw [hsd_eq] at hm
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact absurd (h1.trans hdst_v.symm) hsd_ne
                · exact Finset.mem_singleton.mp h2
              rw [hsrc_u, hdst_v] at hdir_p
              have hvu_f : fc1edTriHasDirEdge q_p v u = false := by
                cases hb : fc1edTriHasDirEdge q_p v u
                · rfl
                · rw [hb] at hfl0; rw [hdir_p] at hfl0; simp at hfl0
              dsimp only [F]; rw [hvu_f, hdir_p]; simp
            · intro hsrc_v
              have hdst_u : dst e_u he_u = u := by
                have hm : dst e_u he_u ∈ ({src e_u he_u, dst e_u he_u} : Finset (Fin N)) := by simp
                rw [hsd_eq] at hm
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact absurd (hsrc_v.trans h1.symm) hsd_ne
                · exact Finset.mem_singleton.mp h2
              rw [hsrc_v, hdst_u] at hdir_p
              have huv_f : fc1edTriHasDirEdge q_p u v = false := by
                rw [hfl0, hdir_p]; rfl
              dsimp only [F]; rw [hdir_p, huv_f]; simp
          · rw [hfl] at hlen1; simp at hlen1
      rcases Finset.card_eq_two.mp (hBdryCard2 v hv_vb) with ⟨e₁, e₂, he12, hEbPair⟩
      have he₁_fil : e₁ ∈ E_b.filter (fun e => v ∈ e) := by rw [hEbPair]; simp
      have he₂_fil : e₂ ∈ E_b.filter (fun e => v ∈ e) := by rw [hEbPair]; simp
      obtain ⟨he₁_b, hv_e₁⟩ := Finset.mem_filter.mp he₁_fil
      obtain ⟨he₂_b, hv_e₂⟩ := Finset.mem_filter.mp he₂_fil
      have hExOther : ∀ (e : Finset (Fin N)), e ∈ E_b → v ∈ e →
          ∃ u : Fin N, u ≠ v ∧ e = {v, u} := by
        intro e heb hve
        rcases Finset.card_eq_two.mp (hEb_spec e heb).1 with ⟨a, b, hab, rfl⟩
        rcases Finset.mem_insert.mp hve with rfl | hvb
        · exact ⟨b, hab.symm, rfl⟩
        · have hvb' : v = b := Finset.mem_singleton.mp hvb
          subst hvb'
          exact ⟨a, hab, Finset.pair_comm a v⟩
      obtain ⟨u₁, hu₁_ne, he₁_eq⟩ := hExOther e₁ he₁_b hv_e₁
      obtain ⟨u₂, hu₂_ne, he₂_eq⟩ := hExOther e₂ he₂_b hv_e₂
      have hu12 : u₁ ≠ u₂ := fun h => he12 (by rw [he₁_eq, he₂_eq, h])
      have hu₁_mem : u₁ ∈ Finset.univ \ {v} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt Finset.mem_singleton.mp hu₁_ne⟩
      have hu₂_mem : u₂ ∈ Finset.univ \ {v} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt Finset.mem_singleton.mp hu₂_ne⟩
      have hu₂_er : u₂ ∈ (Finset.univ \ {v}).erase u₁ :=
        Finset.mem_erase.mpr ⟨hu12.symm, hu₂_mem⟩
      have hRestZero : (∑ u ∈ ((Finset.univ \ {v}).erase u₁).erase u₂, S_v u) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu_ne2 : u ≠ u₂ := (Finset.mem_erase.mp hu).1
        have hu_er1 := (Finset.mem_erase.mp hu).2
        have hu_ne1 : u ≠ u₁ := (Finset.mem_erase.mp hu_er1).1
        have hu_sd := (Finset.mem_erase.mp hu_er1).2
        refine (hSv_eval u hu_sd).1 (fun heb_u => ?_)
        have hm : ({v, u} : Finset (Fin N)) ∈ E_b.filter (fun e => v ∈ e) :=
          Finset.mem_filter.mpr ⟨heb_u, by simp⟩
        rw [hEbPair] at hm
        rcases Finset.mem_insert.mp hm with hEq1 | hEq2
        · rw [he₁_eq] at hEq1
          have hmem : u ∈ ({v, u₁} : Finset (Fin N)) := by rw [← hEq1]; simp
          rcases Finset.mem_insert.mp hmem with rfl | h1
          · exact mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu_sd).2 rfl
          · exact hu_ne1 (Finset.mem_singleton.mp h1)
        · have hEq2' : ({v, u} : Finset (Fin N)) = e₂ := Finset.mem_singleton.mp hEq2
          rw [he₂_eq] at hEq2'
          have hmem : u ∈ ({v, u₂} : Finset (Fin N)) := by rw [← hEq2']; simp
          rcases Finset.mem_insert.mp hmem with rfl | h2
          · exact mt Finset.mem_singleton.mpr (Finset.mem_sdiff.mp hu_sd).2 rfl
          · exact hu_ne2 (Finset.mem_singleton.mp h2)
      have hSum12 : S_v u₁ + S_v u₂ = 0 := by
        have hSp1 := (Finset.add_sum_erase (Finset.univ \ {v}) S_v hu₁_mem).symm
        have hSp2 := (Finset.add_sum_erase ((Finset.univ \ {v}).erase u₁) S_v hu₂_er).symm
        rw [hColSumZero, hSp2, hRestZero] at hSp1
        omega
      have hPairMatch : ∀ (e_a e_b : Finset (Fin N)),
          e_a ≠ e_b → e_a ∈ E_b → v ∈ e_a → e_b ∈ E_b → v ∈ e_b →
          (e₁ = e_a ∨ e₁ = e_b) ∧ (e₂ = e_a ∨ e₂ = e_b) := by
        intro e_a e_b hne ha_b hva hb_b hvb
        have hTwo : ({e_a, e_b} : Finset _) = {e₁, e₂} := by
          refine Finset.eq_of_subset_of_card_le ?_
            (by rw [Finset.card_pair hne, Finset.card_pair he12])
          intro e he_ab
          rw [← hEbPair]
          rcases Finset.mem_insert.mp he_ab with rfl | he_s
          · exact Finset.mem_filter.mpr ⟨ha_b, hva⟩
          · rw [Finset.mem_singleton.mp he_s]; exact Finset.mem_filter.mpr ⟨hb_b, hvb⟩
        have hm1 : e₁ ∈ ({e_a, e_b} : Finset _) := by rw [hTwo]; simp
        have hm2 : e₂ ∈ ({e_a, e_b} : Finset _) := by rw [hTwo]; simp
        exact ⟨by simpa using hm1, by simpa using hm2⟩
      refine ⟨?_, ?_⟩
      · intro e_a he_a e_b he_b hda hdb
        by_contra hne
        have hva : v ∈ e_a := by rw [← (hPairSpec e_a he_a).2.1, ← hda]; simp
        have hvb : v ∈ e_b := by rw [← (hPairSpec e_b he_b).2.1, ← hdb]; simp
        obtain ⟨hm1, hm2⟩ := hPairMatch e_a e_b hne he_a hva he_b hvb
        have hd1 : dst {v, u₁} (he₁_eq ▸ he₁_b) = v := by
          rcases hm1 with rfl | rfl
          · subst he₁_eq; exact hda
          · subst he₁_eq; exact hdb
        have hd2 : dst {v, u₂} (he₂_eq ▸ he₂_b) = v := by
          rcases hm2 with rfl | rfl
          · subst he₂_eq; exact hda
          · subst he₂_eq; exact hdb
        have hs1 : S_v u₁ = -1 := ((hSv_eval u₁ hu₁_mem).2 (he₁_eq ▸ he₁_b)).1 hd1
        have hs2 : S_v u₂ = -1 := ((hSv_eval u₂ hu₂_mem).2 (he₂_eq ▸ he₂_b)).1 hd2
        omega
      · intro e_a he_a e_b he_b hsa hsb
        by_contra hne
        have hva : v ∈ e_a := by rw [← (hPairSpec e_a he_a).2.1, ← hsa]; simp
        have hvb : v ∈ e_b := by rw [← (hPairSpec e_b he_b).2.1, ← hsb]; simp
        obtain ⟨hm1, hm2⟩ := hPairMatch e_a e_b hne he_a hva he_b hvb
        have hs1_eq : src {v, u₁} (he₁_eq ▸ he₁_b) = v := by
          rcases hm1 with rfl | rfl
          · subst he₁_eq; exact hsa
          · subst he₁_eq; exact hsb
        have hs2_eq : src {v, u₂} (he₂_eq ▸ he₂_b) = v := by
          rcases hm2 with rfl | rfl
          · subst he₂_eq; exact hsa
          · subst he₂_eq; exact hsb
        have hs1 : S_v u₁ = 1 := ((hSv_eval u₁ hu₁_mem).2 (he₁_eq ▸ he₁_b)).2 hs1_eq
        have hs2 : S_v u₂ = 1 := ((hSv_eval u₂ hu₂_mem).2 (he₂_eq ▸ he₂_b)).2 hs2_eq
        omega

    let coneTri : Fin c → (e : Finset (Fin N)) → e ∈ E_b →
        Fin (N + c) × Fin (N + c) × Fin (N + c) :=
      fun r e hb => (ap r, old (dst e hb), old (src e hb))
    let ori_old : List (Fin (N + c) × Fin (N + c) × Fin (N + c)) :=
      ori.map (fun q => (old q.1, old q.2.1, old q.2.2))
    let oriConeAt : Fin c → List (Fin (N + c) × Fin (N + c) × Fin (N + c)) :=
      fun r => (L_b r).attach.map (fun ⟨e, he⟩ => coneTri r e ((hLb_iff r e).mp he).1)
    let ori_cone : List (Fin (N + c) × Fin (N + c) × Fin (N + c)) :=
      (List.finRange c).flatMap oriConeAt
    let oriTris_hat : List (Fin (N + c) × Fin (N + c) × Fin (N + c)) :=
      ori_old ++ ori_cone

    have hMap_hat :
        oriTris_hat.map (fun P => ({P.1, P.2.1, P.2.2} : Finset (Fin (N + c)))) = tris_hat := by
      dsimp only [oriTris_hat, tris_hat, ori_old, tris_old, ori_cone, tris_cone]
      rw [List.map_append]
      congr 1
      · dsimp only [T]
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun q _ => ?_
        ext z; simp [triSet, Function.comp_apply]
      · rw [List.map_flatMap]
        have hEachR : ∀ r : Fin c,
            List.map (fun P => ({P.1, P.2.1, P.2.2} : Finset (Fin (N + c)))) (oriConeAt r) =
              coneAt r := by
          intro r
          dsimp only [oriConeAt, coneAt]
          rw [List.map_map]
          have hConeSet : ∀ (e : Finset (Fin N)) (hb : e ∈ E_b),
              ({(coneTri r e hb).1, (coneTri r e hb).2.1, (coneTri r e hb).2.2} :
                Finset (Fin (N + c))) = insert (ap r) (e.image old) := by
            intro e hb
            dsimp only [coneTri]
            have hed : ({dst e hb, src e hb} : Finset (Fin N)) = e :=
              (Finset.pair_comm (dst e hb) (src e hb)).trans (hPairSpec e hb).2.1
            calc ({ap r, old (dst e hb), old (src e hb)} : Finset (Fin (N + c)))
                = insert (ap r) (({dst e hb, src e hb} : Finset (Fin N)).image old) := by ext z; simp
              _ = insert (ap r) (e.image old) := by rw [hed]
          calc List.map _ (L_b r).attach
              = List.map ((fun e => insert (ap r) (e.image old)) ∘ Subtype.val) (L_b r).attach :=
                List.map_congr_left fun ⟨e, he⟩ _ => hConeSet e ((hLb_iff r e).mp he).1
            _ = (L_b r).map (fun e => insert (ap r) (e.image old)) := by
                rw [← List.map_map]
                congr 1
                exact List.unattach_attach
        congr 1
        funext r
        exact hEachR r

    have hMemOriCone : ∀ {P : Fin (N + c) × Fin (N + c) × Fin (N + c)},
        P ∈ ori_cone → ∃ (r : Fin c) (e : Finset (Fin N)) (hb : e ∈ E_b),
          e ⊆ K r ∧ P = coneTri r e hb := by
      intro P hP
      simp only [ori_cone, oriConeAt, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.mem_attach] at hP
      rcases hP with ⟨r, ⟨e, he⟩, rfl⟩
      exact ⟨r, e, ((hLb_iff r e).mp he).1, ((hLb_iff r e).mp he).2, rfl⟩

    have hNoDupDir_hat : ∀ P₁ ∈ oriTris_hat, ∀ P₂ ∈ oriTris_hat, P₁ ≠ P₂ →
        ∀ X_u X_v : Fin (N + c),
          ¬ (fc1edTriHasDirEdge P₁ X_u X_v = true ∧ fc1edTriHasDirEdge P₂ X_u X_v = true) := by
      rintro P₁ hP₁ P₂ hP₂ hP12 X_u X_v ⟨hdir₁, hdir₂⟩
      have hOldOld_dir : ∀ {q : Fin N × Fin N × Fin N} {u v : Fin N},
          fc1edTriHasDirEdge (old q.1, old q.2.1, old q.2.2) (old u) (old v) = true →
          fc1edTriHasDirEdge q u v = true := by
        intro q u v hd
        rcases of_decide_eq_true hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact decide_eq_true (Or.inl ⟨hold_inj h1, hold_inj h2⟩)
        · exact decide_eq_true (Or.inr (Or.inl ⟨hold_inj h1, hold_inj h2⟩))
        · exact decide_eq_true (Or.inr (Or.inr ⟨hold_inj h1, hold_inj h2⟩))
      have hOldNoAp : ∀ {P : Fin (N + c) × Fin (N + c) × Fin (N + c)}, P ∈ ori_old →
          ∀ (r : Fin c) (w : Fin (N + c)),
            fc1edTriHasDirEdge P (ap r) w ≠ true ∧ fc1edTriHasDirEdge P w (ap r) ≠ true := by
        intro P hP r w
        rcases List.mem_map.mp hP with ⟨q, _, rfl⟩
        refine ⟨fun hd => ?_, fun hd => ?_⟩
        · rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact hold_ne_ap _ r h1.symm
        · rcases of_decide_eq_true hd with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
            exact hold_ne_ap _ r h2.symm
      have hConeOldOld : ∀ (r : Fin c) (e : Finset (Fin N)) (hb : e ∈ E_b) (u v : Fin N),
          fc1edTriHasDirEdge (coneTri r e hb) (old u) (old v) = true →
          dst e hb = u ∧ src e hb = v ∧ e = {u, v} := by
        intro r e hb u v hd
        dsimp only [coneTri] at hd
        rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact absurd h1 (hold_ne_ap u r)
        · have hdu : dst e hb = u := (hold_inj h1).symm
          have hsv : src e hb = v := (hold_inj h2).symm
          refine ⟨hdu, hsv, ?_⟩
          rw [← (hPairSpec e hb).2.1, hdu, hsv, Finset.pair_comm]
        · exact absurd h2 (hold_ne_ap v r)
      have hRefuteOldVsCone : ∀ (q : Fin N × Fin N × Fin N), q ∈ ori →
          ∀ (e : Finset (Fin N)) (hb : e ∈ E_b) (u v : Fin N),
          fc1edTriHasDirEdge q u v = true →
          dst e hb = u → e = {u, v} → False := by
        intro q hq e hb u v hq_dir hdu he_uv
        obtain ⟨hsd_ne, _, _, hUniq⟩ := hPairSpec e hb
        obtain ⟨hu_src, _⟩ := hUniq q hq u v he_uv.symm hq_dir
        exact hsd_ne (hu_src.symm.trans hdu.symm)
      rcases hFinCases X_u with ⟨u, rfl⟩ | ⟨r_u, rfl⟩
      · rcases hFinCases X_v with ⟨v, rfl⟩ | ⟨r_v, rfl⟩
        · 
          rcases List.mem_append.mp hP₁ with h1_old | h1_cone <;>
            rcases List.mem_append.mp hP₂ with h2_old | h2_cone
          · rcases List.mem_map.mp h1_old with ⟨q₁, hq₁, rfl⟩
            rcases List.mem_map.mp h2_old with ⟨q₂, hq₂, rfl⟩
            have hq12 : q₁ ≠ q₂ := fun h => hP12 (by rw [h])
            exact hNoDupOri q₁ hq₁ q₂ hq₂ hq12 u v ⟨hOldOld_dir hdir₁, hOldOld_dir hdir₂⟩
          · rcases List.mem_map.mp h1_old with ⟨q₁, hq₁, rfl⟩
            obtain ⟨r₂, e₂, hb₂, _, rfl⟩ := hMemOriCone h2_cone
            obtain ⟨hd2, _, he2_eq⟩ := hConeOldOld r₂ e₂ hb₂ u v hdir₂
            exact hRefuteOldVsCone q₁ hq₁ e₂ hb₂ u v (hOldOld_dir hdir₁) hd2 he2_eq
          · obtain ⟨r₁, e₁, hb₁, _, rfl⟩ := hMemOriCone h1_cone
            rcases List.mem_map.mp h2_old with ⟨q₂, hq₂, rfl⟩
            obtain ⟨hd1, _, he1_eq⟩ := hConeOldOld r₁ e₁ hb₁ u v hdir₁
            exact hRefuteOldVsCone q₂ hq₂ e₁ hb₁ u v (hOldOld_dir hdir₂) hd1 he1_eq
          · obtain ⟨r₁, e₁, hb₁, hsub₁, rfl⟩ := hMemOriCone h1_cone
            obtain ⟨r₂, e₂, hb₂, hsub₂, rfl⟩ := hMemOriCone h2_cone
            obtain ⟨_, _, he1_eq⟩ := hConeOldOld r₁ e₁ hb₁ u v hdir₁
            obtain ⟨_, _, he2_eq⟩ := hConeOldOld r₂ e₂ hb₂ u v hdir₂
            have he_eq : e₁ = e₂ := he1_eq.trans he2_eq.symm
            have hu_e₁ : u ∈ e₁ := he1_eq ▸ Finset.mem_insert_self u {v}
            have hr_eq : r₁ = r₂ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hKr_disj r₁ r₂ hne)
                (hsub₁ hu_e₁) (hsub₂ (he_eq ▸ hu_e₁))
            subst hr_eq; subst he_eq
            exact hP12 rfl
        · 
          have h1_cone : P₁ ∈ ori_cone :=
            (List.mem_append.mp hP₁).elim
              (fun h => absurd hdir₁ (hOldNoAp h r_v (old u)).2) id
          have h2_cone : P₂ ∈ ori_cone :=
            (List.mem_append.mp hP₂).elim
              (fun h => absurd hdir₂ (hOldNoAp h r_v (old u)).2) id
          obtain ⟨r₁, e₁, hb₁, _, rfl⟩ := hMemOriCone h1_cone
          obtain ⟨r₂, e₂, hb₂, _, rfl⟩ := hMemOriCone h2_cone
          have hExt : ∀ (r : Fin c) (e : Finset (Fin N)) (hb : e ∈ E_b),
              fc1edTriHasDirEdge (coneTri r e hb) (old u) (ap r_v) = true →
              r = r_v ∧ src e hb = u := by
            intro r e hb hd
            dsimp only [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact absurd h1 (hold_ne_ap u r)
            · exact absurd h2.symm (hold_ne_ap _ r_v)
            · exact ⟨(hap_inj h2).symm, (hold_inj h1).symm⟩
          obtain ⟨rfl, hs1⟩ := hExt r₁ e₁ hb₁ hdir₁
          obtain ⟨hr2, hs2⟩ := hExt r₂ e₂ hb₂ hdir₂
          subst hr2
          have hu_e₁ : u ∈ e₁ := by rw [← (hPairSpec e₁ hb₁).2.1, ← hs1]; simp
          have hu_vb : u ∈ V_b := (hMemVb u).mpr ⟨e₁, hb₁, hu_e₁⟩
          have he_eq : e₁ = e₂ := (hFlowUniq u hu_vb).2 e₁ hb₁ e₂ hb₂ hs1 hs2
          subst he_eq
          exact hP12 rfl
      · rcases hFinCases X_v with ⟨v, rfl⟩ | ⟨r_v, rfl⟩
        · 
          have h1_cone : P₁ ∈ ori_cone :=
            (List.mem_append.mp hP₁).elim
              (fun h => absurd hdir₁ (hOldNoAp h r_u (old v)).1) id
          have h2_cone : P₂ ∈ ori_cone :=
            (List.mem_append.mp hP₂).elim
              (fun h => absurd hdir₂ (hOldNoAp h r_u (old v)).1) id
          obtain ⟨r₁, e₁, hb₁, _, rfl⟩ := hMemOriCone h1_cone
          obtain ⟨r₂, e₂, hb₂, _, rfl⟩ := hMemOriCone h2_cone
          have hExt : ∀ (r : Fin c) (e : Finset (Fin N)) (hb : e ∈ E_b),
              fc1edTriHasDirEdge (coneTri r e hb) (ap r_u) (old v) = true →
              r = r_u ∧ dst e hb = v := by
            intro r e hb hd
            dsimp only [coneTri] at hd
            rcases of_decide_eq_true hd with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact ⟨(hap_inj h1).symm, (hold_inj h2).symm⟩
            · exact absurd h1.symm (hold_ne_ap _ r_u)
            · exact absurd h1.symm (hold_ne_ap _ r_u)
          obtain ⟨rfl, hd1⟩ := hExt r₁ e₁ hb₁ hdir₁
          obtain ⟨hr2, hd2⟩ := hExt r₂ e₂ hb₂ hdir₂
          subst hr2
          have hv_e₁ : v ∈ e₁ := by rw [← (hPairSpec e₁ hb₁).2.1, ← hd1]; simp
          have hv_vb : v ∈ V_b := (hMemVb v).mpr ⟨e₁, hb₁, hv_e₁⟩
          have he_eq : e₁ = e₂ := (hFlowUniq v hv_vb).1 e₁ hb₁ e₂ hb₂ hd1 hd2
          subst he_eq
          exact hP12 rfl
        · 
          rcases List.mem_append.mp hP₁ with h1_old | h1_cone
          · exact (hOldNoAp h1_old r_u (ap r_v)).1 hdir₁
          · obtain ⟨r₁, e₁, hb₁, _, rfl⟩ := hMemOriCone h1_cone
            dsimp only [coneTri] at hdir₁
            rcases of_decide_eq_true hdir₁ with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hold_ne_ap _ r_v h2.symm
            · exact hold_ne_ap _ r_u h1.symm
            · exact hold_ne_ap _ r_u h1.symm

    have hCoh : FC1EDCoherentOriSurf2 (N + c) C_hat tris_hat :=
      ⟨hChat_ne, hClosed_hat, hVerts_hat, hConn_hat, ⟨oriTris_hat, hMap_hat, hNoDupDir_hat⟩⟩
    have hLe2 := (hClosed (N + c) C_hat tris_hat hCoh).2
    rw [hChi_hat] at hLe2
    exact ⟨c, hc_ge1, hLe2, hSingleConn⟩

  
  obtain ⟨c₁, hc₁_ge, hchi₁_le, hConn₁⟩ := hSinglePatchBound ori₁ hori₁
  obtain ⟨c₂, hc₂_ge, hchi₂_le, hConn₂⟩ := hSinglePatchBound ori₂ hori₂
  change (((surf2Verts N T₁).card : ℤ) - ((surf2Edges N T₁).card : ℤ) + (T₁.length : ℤ)) +
      (c₁ : ℤ) ≤ 2 at hchi₁_le
  change (((surf2Verts N T₂).card : ℤ) - ((surf2Edges N T₂).card : ℤ) + (T₂.length : ℤ)) +
      (c₂ : ℤ) ≤ 2 at hchi₂_le
  have hc₁_eq1 : c₁ = 1 := by omega
  have hc₂_eq1 : c₂ = 1 := by omega
  have hchi₁_eq1 :
      ((surf2Verts N T₁).card : ℤ) - ((surf2Edges N T₁).card : ℤ) + (T₁.length : ℤ) = 1 := by omega
  have hchi₂_eq1 :
      ((surf2Verts N T₂).card : ℤ) - ((surf2Edges N T₂).card : ℤ) + (T₂.length : ℤ) = 1 := by omega
  refine ⟨⟨hori₁.1, hori₁.2.1, hori₁.2.2.1, hori₁.2.2.2.2.1, hori₁.2.2.2.2.2.1,
           hori₁.2.2.2.2.2.2.1, hori₁.2.2.2.2.2.2.2, hConn₁ hc₁_eq1, hchi₁_eq1⟩,
          ⟨hori₂.1, hori₂.2.1, hori₂.2.2.1, hori₂.2.2.2.2.1, hori₂.2.2.2.2.2.1,
           hori₂.2.2.2.2.2.2.1, hori₂.2.2.2.2.2.2.2, hConn₂ hc₂_eq1, hchi₂_eq1⟩⟩

