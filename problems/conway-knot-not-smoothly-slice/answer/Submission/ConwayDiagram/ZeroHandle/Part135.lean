import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part134

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epzli_corner_outside_and_facets : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
       let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
       ∀ (u : Fin N₂) (a : Fin C_ann.card),
         a ∉ cyc_m →
         a ∉ cyc_p →
         (∀ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b → vAnn a ∉ f_b) →
         ι_surf (Pi.single u 1) = Pi.single a 1 →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         let V_lk := surf2Verts K'.n lkTris
         let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
         ∃ V₀ F₀ d₁ : ℕ,
           F₀ + 4 = 2 * V₀ ∧
           d₁ ≤ V₀ ∧
           2 * d₁ ≤ F₀ ∧
           lkTris.length = (F₀ - 2 * d₁) + 2 * d₂ ∧
           (V_lk \ C'₂).card = V₀ - d₁ ∧
           (∀ q ∈ V_lk \ C'₂, ∃ q' ∈ V_lk ∩ C'₂,
             Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q')) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
  intro K' C'₂ vAnn u a ha_m ha_p hno_bdry hcorner v lkTris V_lk d₂

  have hFinRange_filter_unique : ∀ {m : ℕ} (p : Fin m → Bool) (k₀ : Fin m),
      (∀ k : Fin m, p k = true ↔ k = k₀) → ((List.finRange m).filter p).length = 1 := by
    intro m p k₀ hp
    have hnd : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter p
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : ((List.finRange m).filter p).toFinset = {k₀} := by ext k; simp [hp]
    rw [hset, Finset.card_singleton]

  
  rcases hPrep with ⟨hPropSlice, _, _, hCann_sub_X0, hAnn1, hF_ann_iff,
    _, _, _, _, _, _, _, h_h1_eq, _, hTwoSided, _, hStarDisj, _⟩
  rcases hPropSlice with ⟨_, _, _, _, _, hManK1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hTetNotSubX0, hEdgeFullX0, _⟩
  rcases hManK1 with ⟨_, hK1_map_nodup, hK1_card4, _, hK1_codim1, _, hK1_links⟩
  rcases hAnn1 with ⟨_, _, hF1_nodup, hTri1_ne, _, _, _, _, _, _, _, _, _, _, _, hAnn1_lk, _⟩
  rcases hRef with ⟨hAnn2, _, _, hCornerUnique, _, hChainEx, _⟩
  have hF2_nodup : (tris₂.map dTriFinset).Nodup := hAnn2.2.2.1
  rcases hPatch with ⟨hPatchPart, _, hPatchChain, _⟩
  have hCarrTet := hCarr.2.2.2
  have hK'_map_nodup : (K'.tets.map zhTetFinset).Nodup := hBase.2.1

  
  let v₀ : Fin K₁.n := vAnn a
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann := fun i => (C_ann.equivFin.symm i).2
  have hvAnn_inj : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective
  have hvAnn_equiv : ∀ (z : Fin K₁.n) (hz : z ∈ C_ann),
      vAnn (C_ann.equivFin ⟨z, hz⟩) = z := by
    intro z hz
    dsimp only [vAnn]
    rw [Equiv.symm_apply_apply]
  have hequiv_vAnn : ∀ i : Fin C_ann.card,
      C_ann.equivFin ⟨vAnn i, hvAnn_mem i⟩ = i := by
    intro i
    exact C_ann.equivFin.apply_symm_apply i
  have hv0_Cann : v₀ ∈ C_ann := hvAnn_mem a
  have hv0_X0 : v₀ ∈ X₀_1 := hCann_sub_X0 hv0_Cann

  have hK1_nodup : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hK1_map_nodup
  have htris_ann_nodup : tris_ann.Nodup := List.Nodup.of_map dTriFinset hF1_nodup
  have hdTri1_inj : ∀ σ₁ ∈ tris_ann, ∀ σ₂ ∈ tris_ann,
      dTriFinset σ₁ = dTriFinset σ₂ → σ₁ = σ₂ :=
    (List.nodup_map_iff_inj_on htris_ann_nodup).mp hF1_nodup
  have htris2_nodup : tris₂.Nodup := List.Nodup.of_map dTriFinset hF2_nodup
  have hdTri1_card3 : ∀ σ ∈ tris_ann, (dTriFinset σ).card = 3 := by
    intro σ hσ
    rcases hTri1_ne σ hσ with ⟨h12, h23, h31⟩
    dsimp only [dTriFinset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h31.symm]

  have hTetCapLe3 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
    intro t₁ ht₁
    by_contra hgt
    have hcard4 : (zhTetFinset t₁).card = 4 := hK1_card4 t₁ ht₁
    have heq : zhTetFinset t₁ ∩ C_ann = zhTetFinset t₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsubC : zhTetFinset t₁ ⊆ C_ann := by
      rw [← heq]; exact Finset.inter_subset_right
    exact hTetNotSubX0 t₁ ht₁ (Finset.Subset.trans hsubC hCann_sub_X0)

  
  let T_v0 := K₁.tets.filter (fun t₁ => decide (v₀ ∈ zhTetFinset t₁))
  let lkK := T_v0.map (fun t₁ => zhTetFinset t₁ \ {v₀})
  let VK₀ := surf2Verts K₁.n lkK
  let V₀ : ℕ := VK₀.card
  let F₀ : ℕ := T_v0.length
  let d₁ : ℕ := (tris_ann.filter (fun σ => decide (a ∈ dTriFinset σ))).length
  let S_a : Finset (CombTri C_ann.card) :=
    (tris_ann.filter (fun σ => decide (a ∈ dTriFinset σ))).toFinset

  have hTv0_nodup : T_v0.Nodup := hK1_nodup.filter _
  have hTv0_card : T_v0.toFinset.card = F₀ := List.toFinset_card_of_nodup hTv0_nodup
  have hSa_card : S_a.card = d₁ :=
    List.toFinset_card_of_nodup (htris_ann_nodup.filter _)
  have hlkK_len : lkK.length = F₀ := List.length_map _

  
  
  
  obtain ⟨hlkK_closed, hlkK_conn, hlkK_euler⟩ := (hK1_links v₀).1 hno_bdry
  rcases hlkK_closed with ⟨_, hlkK_nodup, hlkK_card3, hlkK_edge2, _⟩
  let E₀ : ℕ := (surf2Edges K₁.n lkK).card
  have hTwoE_eq_ThreeF : 2 * E₀ = 3 * F₀ := by
    have hsum1 : (∑ g ∈ lkK.toFinset,
        ((surf2Edges K₁.n lkK).filter (fun e => e ⊆ g)).card) = 3 * F₀ := by
      have hterm : ∀ g ∈ lkK.toFinset,
          ((surf2Edges K₁.n lkK).filter (fun e => e ⊆ g)).card = 3 := by
        intro g hg_tf
        have hg : g ∈ lkK := List.mem_toFinset.mp hg_tf
        have hgeq : (surf2Edges K₁.n lkK).filter (fun e => e ⊆ g) = g.powersetCard 2 := by
          ext e
          simp only [Finset.mem_filter, surf2Edges, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨he2, _⟩, heg⟩; exact ⟨heg, he2⟩
          · rintro ⟨heg, he2⟩; exact ⟨⟨he2, g, hg, heg⟩, heg⟩
        rw [hgeq, Finset.card_powersetCard, hlkK_card3 g hg]
        decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hlkK_nodup, hlkK_len, Nat.mul_comm]
    have hsum2 : (∑ g ∈ lkK.toFinset,
        ((surf2Edges K₁.n lkK).filter (fun e => e ⊆ g)).card) = 2 * E₀ := by
      have hswap : (∑ g ∈ lkK.toFinset,
          ((surf2Edges K₁.n lkK).filter (fun e => e ⊆ g)).card) =
          ∑ e ∈ surf2Edges K₁.n lkK,
            (lkK.toFinset.filter (fun g => e ⊆ g)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hterm2 : ∀ e ∈ surf2Edges K₁.n lkK,
          (lkK.toFinset.filter (fun g => e ⊆ g)).card = 2 := by
        intro e he
        have hfeq : lkK.toFinset.filter (fun g => e ⊆ g) =
            (lkK.filter (fun g => decide (e ⊆ g))).toFinset := by
          ext g; simp
        rw [hfeq, List.toFinset_card_of_nodup (hlkK_nodup.filter _)]
        exact hlkK_edge2 e he
      rw [Finset.sum_congr rfl hterm2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  have hEuler0 : F₀ + 4 = 2 * V₀ := by
    have heul : (V₀ : ℤ) - (E₀ : ℤ) + (lkK.length : ℤ) = 2 := hlkK_euler
    rw [hlkK_len] at heul
    omega

  
  
  
  let F₁_std := tris_ann.map dTriFinset
  let lkE₁ := (F₁_std.filter (fun f => decide (a ∈ f))).map (fun f => f \ {a})
  let lkV₁ := Finset.univ.filter (fun b : Fin C_ann.card => ∃ s ∈ lkE₁, b ∈ s)
  have hlk1_spec := hAnn1_lk a
  have hlkV1_conn : IsSimpleGraphConn lkV₁ lkE₁ := hlk1_spec.1
  have hlkV1_deg2 : ∀ b ∈ lkV₁, (lkE₁.filter (fun s => decide (b ∈ s))).length = 2 :=
    hlk1_spec.2.2 ⟨ha_m, ha_p⟩
  have hlkE1_len : lkE₁.length = d₁ := by
    dsimp only [lkE₁, F₁_std, d₁]
    rw [List.length_map, List.filter_map, List.length_map]
    rfl
  have hlkE1_nodup : lkE₁.Nodup := by
    refine (hF1_nodup.filter _).map_on ?_
    intro f₁ hf₁ f₂ hf₂ heq
    have ha1 : a ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have ha2 : a ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    calc f₁ = insert a (f₁ \ {a}) := by ext x; simp [ha1]
      _ = insert a (f₂ \ {a}) := by rw [heq]
      _ = f₂ := by ext x; simp [ha2]
  have hlkE1_card2 : ∀ s ∈ lkE₁, s.card = 2 ∧ s ⊆ lkV₁ := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_mem, ha_dec⟩
    have ha_f : a ∈ f := of_decide_eq_true ha_dec
    rcases List.mem_map.mp hf_mem with ⟨σ, hσ, rfl⟩
    have hc3 : (dTriFinset σ).card = 3 := hdTri1_card3 σ hσ
    have hsub_a : ({a} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ :=
      Finset.singleton_subset_iff.mpr ha_f
    refine ⟨by rw [Finset.card_sdiff_of_subset hsub_a, hc3, Finset.card_singleton], ?_⟩
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, dTriFinset σ \ {a}, hs, hb⟩
  have hlkV1_card : lkV₁.card = d₁ := by
    have hsum1 : (∑ s ∈ lkE₁.toFinset, (lkV₁.filter (fun b => b ∈ s)).card) = 2 * d₁ := by
      have hterm : ∀ s ∈ lkE₁.toFinset, (lkV₁.filter (fun b => b ∈ s)).card = 2 := by
        intro s hs_tf
        have hs : s ∈ lkE₁ := List.mem_toFinset.mp hs_tf
        rcases hlkE1_card2 s hs with ⟨hc2, hsub⟩
        have hfeq : lkV₁.filter (fun b => b ∈ s) = s := by
          ext b
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hb => ⟨hsub hb, hb⟩⟩
        rw [hfeq, hc2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hlkE1_nodup, hlkE1_len, Nat.mul_comm]
    have hsum2 : (∑ s ∈ lkE₁.toFinset, (lkV₁.filter (fun b => b ∈ s)).card) =
        2 * lkV₁.card := by
      have hswap : (∑ s ∈ lkE₁.toFinset, (lkV₁.filter (fun b => b ∈ s)).card) =
          ∑ b ∈ lkV₁, (lkE₁.toFinset.filter (fun s => b ∈ s)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hterm2 : ∀ b ∈ lkV₁, (lkE₁.toFinset.filter (fun s => b ∈ s)).card = 2 := by
        intro b hb
        have hfeq : lkE₁.toFinset.filter (fun s => b ∈ s) =
            (lkE₁.filter (fun s => decide (b ∈ s))).toFinset := by
          ext s; simp
        rw [hfeq, List.toFinset_card_of_nodup (hlkE1_nodup.filter _)]
        exact hlkV1_deg2 b hb
      rw [Finset.sum_congr rfl hterm2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    omega

  have hf_of_sigma_mem : ∀ σ ∈ tris_ann,
      let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
      f_σ = (dTriFinset σ).image vAnn ∧
      f_σ.card = 3 ∧
      f_σ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) ∧
      f_σ ∈ fc1SurfTris K₁ X₀_1 := by
    intro σ hσ
    dsimp only
    have himg : ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) =
        (dTriFinset σ).image vAnn := by
      ext z; simp [dTriFinset]
    have hc3 : ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)).card = 3 := by
      rw [himg, Finset.card_image_of_injective _ hvAnn_inj, hdTri1_card3 σ hσ]
    have hmem_Fann : ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) ∈
        (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      (hF_ann_iff _).mpr ⟨σ, hσ, rfl⟩
    exact ⟨himg, hc3, hmem_Fann, (List.mem_filter.mp hmem_Fann).1⟩

  have hVK0_inter_Cann : VK₀ ∩ C_ann = lkV₁.image vAnn := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨hz_VK, hz_C⟩
      let b : Fin C_ann.card := C_ann.equivFin ⟨z, hz_C⟩
      have hvb : vAnn b = z := hvAnn_equiv z hz_C
      refine ⟨b, ?_, hvb⟩
      rcases (Finset.mem_filter.mp hz_VK).2 with ⟨g, hg_lk, hz_g⟩
      rcases List.mem_map.mp hg_lk with ⟨t₁, ht₁_filt, rfl⟩
      rcases List.mem_filter.mp ht₁_filt with ⟨ht₁_mem, hv0_dec⟩
      have hv0_t1 : v₀ ∈ zhTetFinset t₁ := of_decide_eq_true hv0_dec
      rcases Finset.mem_sdiff.mp hz_g with ⟨hz_t1, hz_ne_v0⟩
      have hzv_ne : v₀ ≠ z := fun h => hz_ne_v0 (Finset.mem_singleton.mpr h.symm)
      have hba_ne : b ≠ a := fun h => hzv_ne (by rw [← hvb, h])
      have he_card2 : ({v₀, z} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hzv_ne
      have he_sub_X0 : ({v₀, z} : Finset (Fin K₁.n)) ⊆ X₀_1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv0_X0
        · rw [Finset.mem_singleton.mp hx']; exact hCann_sub_X0 hz_C
      have he_sub_t1 : ({v₀, z} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv0_t1
        · rw [Finset.mem_singleton.mp hx']; exact hz_t1
      have he_edge := hEdgeFullX0 {v₀, z} he_card2 he_sub_X0 ⟨t₁, ht₁_mem, he_sub_t1⟩
      rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_surf, he_sub_f⟩
      rcases List.mem_filter.mp hf_surf with ⟨hf_pow_list, hf_tet_dec⟩
      have hf_sub_X0 : f ⊆ X₀_1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow_list)).1
      rcases of_decide_eq_true hf_tet_dec with ⟨t_f, ht_f_mem, hf_sub_tf⟩
      have hv0_tf : v₀ ∈ zhTetFinset t_f ∩ C_ann :=
        Finset.mem_inter.mpr ⟨hf_sub_tf (he_sub_f (Finset.mem_insert_self v₀ {z})), hv0_Cann⟩
      have hstar_tf := hStarDisj t_f ht_f_mem ⟨v₀, hv0_tf⟩
      have hf_sub_Cann : f ⊆ C_ann := by
        intro x hx
        have hx_inter : x ∈ zhTetFinset t_f ∩ X₀_1 :=
          Finset.mem_inter.mpr ⟨hf_sub_tf hx, hf_sub_X0 hx⟩
        rw [hstar_tf] at hx_inter
        exact (Finset.mem_inter.mp hx_inter).2
      have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f' => decide (f' ⊆ C_ann)) :=
        List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_sub_Cann⟩
      rcases (hF_ann_iff f).mp hf_Fann with ⟨σ, hσ_mem, rfl⟩
      have himg_σ := (hf_of_sigma_mem σ hσ_mem).1
      have ha_σ : a ∈ dTriFinset σ := by
        have hv0_in : vAnn a ∈ (dTriFinset σ).image vAnn := by
          rw [← himg_σ]; exact he_sub_f (Finset.mem_insert_self v₀ {z})
        rcases Finset.mem_image.mp hv0_in with ⟨j, hj, hj_eq⟩
        exact hvAnn_inj hj_eq ▸ hj
      have hb_σ : b ∈ dTriFinset σ := by
        have hvb_in : vAnn b ∈ (dTriFinset σ).image vAnn := by
          rw [← himg_σ, hvb]; exact he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
        rcases Finset.mem_image.mp hvb_in with ⟨j, hj, hj_eq⟩
        exact hvAnn_inj hj_eq ▸ hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, dTriFinset σ \ {a}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨dTriFinset σ,
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨σ, hσ_mem, rfl⟩, decide_eq_true ha_σ⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hb_σ, Finset.notMem_singleton.mpr hba_ne⟩
    · rintro ⟨b, hb_lkV1, rfl⟩
      refine ⟨?_, hvAnn_mem b⟩
      rcases (Finset.mem_filter.mp hb_lkV1).2 with ⟨s, hs_lkE1, hb_s⟩
      rcases List.mem_map.mp hs_lkE1 with ⟨f_std, hf_filt, rfl⟩
      rcases List.mem_filter.mp hf_filt with ⟨hf_map, ha_dec⟩
      have ha_σ : a ∈ f_std := of_decide_eq_true ha_dec
      rcases List.mem_map.mp hf_map with ⟨σ, hσ_mem, rfl⟩
      rcases Finset.mem_sdiff.mp hb_s with ⟨hb_σ, hb_ne_a⟩
      have hba_ne : b ≠ a := Finset.notMem_singleton.mp hb_ne_a
      obtain ⟨himg_σ, _, _, hf_σ_surf⟩ := hf_of_sigma_mem σ hσ_mem
      obtain ⟨_, _, ⟨t_pos, ht_pos_mem, hf_sub_tpos, _⟩⟩ := hTwoSided _ hf_σ_surf
      have hv0_tpos : v₀ ∈ zhTetFinset t_pos := by
        apply hf_sub_tpos
        rw [himg_σ]
        exact Finset.mem_image_of_mem vAnn ha_σ
      have hvb_tpos : vAnn b ∈ zhTetFinset t_pos := by
        apply hf_sub_tpos
        rw [himg_σ]
        exact Finset.mem_image_of_mem vAnn hb_σ
      have hvb_ne_v0 : vAnn b ≠ v₀ := fun h => hba_ne (hvAnn_inj h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ (vAnn b), zhTetFinset t_pos \ {v₀}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t_pos,
          List.mem_filter.mpr ⟨ht_pos_mem, decide_eq_true hv0_tpos⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hvb_tpos, Finset.notMem_singleton.mpr hvb_ne_v0⟩

  have hVK0_inter_card : (VK₀ ∩ C_ann).card = d₁ := by
    rw [hVK0_inter_Cann, Finset.card_image_of_injective _ hvAnn_inj, hlkV1_card]
  have hVK0_inter_ne : (VK₀ ∩ C_ann).Nonempty := by
    rw [hVK0_inter_Cann]
    exact hlkV1_conn.1.image vAnn
  have hd1_le_V0 : d₁ ≤ V₀ := by
    rw [← hVK0_inter_card]
    exact Finset.card_le_card Finset.inter_subset_left
  have hVK0_out_card : (VK₀ \ C_ann).card = V₀ - d₁ := by
    have hadd := Finset.card_sdiff_add_card_inter VK₀ C_ann
    rw [hVK0_inter_card] at hadd
    dsimp only [V₀]
    omega

  
  
  
  let T3_of : CombTri C_ann.card → Finset (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    fun σ => K₁.tets.toFinset.filter (fun t₁ =>
      ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁)

  have hT3_props : ∀ σ ∈ S_a,
      (T3_of σ).card = 2 ∧
      T3_of σ ⊆ T_v0.toFinset ∧
      ∀ t₁ ∈ T3_of σ, zhTetFinset t₁ ∩ C_ann = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
    intro σ hσ_Sa
    rcases List.mem_filter.mp (List.mem_toFinset.mp hσ_Sa) with ⟨hσ_mem, ha_dec⟩
    have ha_σ : a ∈ dTriFinset σ := of_decide_eq_true ha_dec
    obtain ⟨himg_σ, hc3_σ, _, hf_σ_surf⟩ := hf_of_sigma_mem σ hσ_mem
    let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
    have hv0_fσ : v₀ ∈ f_σ := by
      dsimp only [v₀, f_σ]; rw [himg_σ]; exact Finset.mem_image_of_mem vAnn ha_σ
    have hfσ_sub_Cann : f_σ ⊆ C_ann := by
      intro x hx; dsimp only [f_σ] at hx; rw [himg_σ] at hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hvAnn_mem j
    obtain ⟨_, ⟨t_neg, ht_neg, hf_tneg, h_lt_neg⟩, ⟨t_pos, ht_pos, hf_tpos, h_gt_pos⟩⟩ :=
      hTwoSided f_σ hf_σ_surf
    have ht_neg_T3 : t_neg ∈ T3_of σ :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_neg, hf_tneg⟩
    have ht_pos_T3 : t_pos ∈ T3_of σ :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_pos, hf_tpos⟩
    have hneg_ne_pos : t_neg ≠ t_pos := by
      intro heq_t
      have hcard_sdiff : (zhTetFinset t_neg \ f_σ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hf_tneg, hK1_card4 t_neg ht_neg, hc3_σ]
      rcases Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_neg \ f_σ).card) with ⟨w_n, hw_n⟩
      have hlt : h_1 w_n < c₁ := h_lt_neg w_n hw_n
      have hw_tpos : w_n ∈ zhTetFinset t_pos := by
        rw [← heq_t]; exact (Finset.mem_sdiff.mp hw_n).1
      by_cases hw_f : w_n ∈ f_σ
      · have heq_c1 : h_1 w_n = c₁ := h_h1_eq w_n (hCann_sub_X0 (hfσ_sub_Cann hw_f))
        linarith
      · have hgt : c₁ < h_1 w_n := h_gt_pos w_n (Finset.mem_sdiff.mpr ⟨hw_tpos, hw_f⟩)
        linarith
    have hpair_sub : ({t_neg, t_pos} : Finset _) ⊆ T3_of σ := by
      intro t₁ ht₁
      rcases Finset.mem_insert.mp ht₁ with rfl | ht₁'
      · exact ht_neg_T3
      · rw [Finset.mem_singleton.mp ht₁']; exact ht_pos_T3
    have hge2 : 2 ≤ (T3_of σ).card := by
      have hcp := Finset.card_pair hneg_ne_pos
      have hle := Finset.card_le_card hpair_sub
      omega
    have hT3_eq_filt : T3_of σ =
        (K₁.tets.filter (fun t₁ => decide (f_σ ⊆ zhTetFinset t₁))).toFinset := by
      ext t₁; simp [T3_of, f_σ]
    have hcodim := hK1_codim1 f_σ hc3_σ ⟨t_pos, ht_pos, hf_tpos⟩
    have hle2 : (T3_of σ).card ≤ 2 := by
      rw [hT3_eq_filt, List.toFinset_card_of_nodup (hK1_nodup.filter _)]
      omega
    refine ⟨by omega, ?_, ?_⟩
    · intro t₁ ht₁
      rcases Finset.mem_filter.mp ht₁ with ⟨ht₁_tf, hf_sub_t1⟩
      exact List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_toFinset.mp ht₁_tf, decide_eq_true (hf_sub_t1 hv0_fσ)⟩)
    · intro t₁ ht₁
      rcases Finset.mem_filter.mp ht₁ with ⟨ht₁_tf, hf_sub_t1⟩
      have ht₁_mem : t₁ ∈ K₁.tets := List.mem_toFinset.mp ht₁_tf
      have hsub_inter : f_σ ⊆ zhTetFinset t₁ ∩ C_ann :=
        Finset.subset_inter hf_sub_t1 hfσ_sub_Cann
      have hle3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := hTetCapLe3 t₁ ht₁_mem
      exact (Finset.eq_of_subset_of_card_le hsub_inter (by rw [hc3_σ]; exact hle3)).symm

  have hT3_disj : (S_a : Set (CombTri C_ann.card)).PairwiseDisjoint T3_of := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    change Disjoint (T3_of σ₁) (T3_of σ₂)
    rw [Finset.disjoint_left]
    intro t₁ ht₁_1 ht₁_2
    have heq1 := (hT3_props σ₁ hσ₁).2.2 t₁ ht₁_1
    have heq2 := (hT3_props σ₂ hσ₂).2.2 t₁ ht₁_2
    have hf_eq : ({vAnn σ₁.1, vAnn σ₁.2.1, vAnn σ₁.2.2} : Finset (Fin K₁.n)) =
        {vAnn σ₂.1, vAnn σ₂.2.1, vAnn σ₂.2.2} := heq1.symm.trans heq2
    have hσ1_mem : σ₁ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₁)).1
    have hσ2_mem : σ₂ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₂)).1
    rw [(hf_of_sigma_mem σ₁ hσ1_mem).1, (hf_of_sigma_mem σ₂ hσ2_mem).1] at hf_eq
    have hd_eq : dTriFinset σ₁ = dTriFinset σ₂ := by
      ext j
      constructor
      · intro hj
        have hvj : vAnn j ∈ (dTriFinset σ₂).image vAnn := by
          rw [← hf_eq]; exact Finset.mem_image_of_mem vAnn hj
        rcases Finset.mem_image.mp hvj with ⟨j', hj', hjeq⟩
        exact hvAnn_inj hjeq ▸ hj'
      · intro hj
        have hvj : vAnn j ∈ (dTriFinset σ₁).image vAnn := by
          rw [hf_eq]; exact Finset.mem_image_of_mem vAnn hj
        rcases Finset.mem_image.mp hvj with ⟨j', hj', hjeq⟩
        exact hvAnn_inj hjeq ▸ hj'
    exact hne (hdTri1_inj σ₁ hσ1_mem σ₂ hσ2_mem hd_eq)

  have hT3_biUnion_sub : S_a.biUnion T3_of ⊆ T_v0.toFinset := by
    intro t₁ ht₁
    rcases Finset.mem_biUnion.mp ht₁ with ⟨σ, hσ, ht₁_σ⟩
    exact (hT3_props σ hσ).2.1 ht₁_σ

  have hT3_biUnion_card : (S_a.biUnion T3_of).card = 2 * d₁ := by
    rw [Finset.card_biUnion hT3_disj]
    have hterm : ∀ σ ∈ S_a, (T3_of σ).card = 2 := fun σ hσ => (hT3_props σ hσ).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hSa_card, Nat.mul_comm]

  have h2d1_le_F0 : 2 * d₁ ≤ F₀ := by
    rw [← hT3_biUnion_card, ← hTv0_card]
    exact Finset.card_le_card hT3_biUnion_sub

  have hNonCollar_card : (T_v0.toFinset \ S_a.biUnion T3_of).card = F₀ - 2 * d₁ := by
    rw [Finset.card_sdiff_of_subset hT3_biUnion_sub, hTv0_card, hT3_biUnion_card]

  have hCap3_gives_sigma : ∀ t₁ ∈ K₁.tets, v₀ ∈ zhTetFinset t₁ →
      (zhTetFinset t₁ ∩ C_ann).card = 3 →
      ∃ σ ∈ S_a, t₁ ∈ T3_of σ := by
    intro t₁ ht₁ hv0_t1 hc3
    let f : Finset (Fin K₁.n) := zhTetFinset t₁ ∩ C_ann
    have hf_sub_Cann : f ⊆ C_ann := Finset.inter_subset_right
    have hf_sub_X0 : f ⊆ X₀_1 := Finset.Subset.trans hf_sub_Cann hCann_sub_X0
    have hf_sub_t1 : f ⊆ zhTetFinset t₁ := Finset.inter_subset_left
    have hf_pow : f ∈ (X₀_1.powersetCard 3).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf_sub_X0, hc3⟩)
    have hf_surf : f ∈ fc1SurfTris K₁ X₀_1 :=
      List.mem_filter.mpr ⟨hf_pow, decide_eq_true ⟨t₁, ht₁, hf_sub_t1⟩⟩
    have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f' => decide (f' ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_sub_Cann⟩
    rcases (hF_ann_iff f).mp hf_Fann with ⟨σ, hσ_mem, hf_eq⟩
    have hv0_f : vAnn a ∈ (dTriFinset σ).image vAnn := by
      rw [← (hf_of_sigma_mem σ hσ_mem).1, ← hf_eq]
      exact Finset.mem_inter.mpr ⟨hv0_t1, hv0_Cann⟩
    rcases Finset.mem_image.mp hv0_f with ⟨j, hj, hjeq⟩
    have ha_σ : a ∈ dTriFinset σ := hvAnn_inj hjeq ▸ hj
    have hσ_Sa : σ ∈ S_a :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hσ_mem, decide_eq_true ha_σ⟩)
    refine ⟨σ, hσ_Sa, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht₁, ?_⟩⟩
    rw [← hf_eq]; exact hf_sub_t1

  have hNonCollar_cap12 : ∀ t₁ ∈ T_v0.toFinset \ S_a.biUnion T3_of,
      (zhTetFinset t₁ ∩ C_ann).card = 1 ∨ (zhTetFinset t₁ ∩ C_ann).card = 2 := by
    intro t₁ ht₁_sdiff
    rcases Finset.mem_sdiff.mp ht₁_sdiff with ⟨ht₁_Tv0, ht₁_not_bi⟩
    rcases List.mem_filter.mp (List.mem_toFinset.mp ht₁_Tv0) with ⟨ht₁_mem, hv0_dec⟩
    have hv0_t1 : v₀ ∈ zhTetFinset t₁ := of_decide_eq_true hv0_dec
    have hge1 : 1 ≤ (zhTetFinset t₁ ∩ C_ann).card :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv0_t1, hv0_Cann⟩⟩
    have hle3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := hTetCapLe3 t₁ ht₁_mem
    have hne3 : (zhTetFinset t₁ ∩ C_ann).card ≠ 3 := by
      intro hc3
      rcases hCap3_gives_sigma t₁ ht₁_mem hv0_t1 hc3 with ⟨σ, hσ_Sa, ht₁_T3⟩
      exact ht₁_not_bi (Finset.mem_biUnion.mpr ⟨σ, hσ_Sa, ht₁_T3⟩)
    omega

  
  
  
  let F_patch : CombTri C_ann.card → Finset (CombTri N₂) := fun σ =>
    ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).toFinset
  let F_all : Finset (CombTri N₂) :=
    (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).toFinset

  have hPatchTris_sub : ∀ σ, (cut2epPatchTris σ tris₂ ι_surf).Nodup := by
    intro σ
    unfold cut2epPatchTris
    exact htris2_nodup.filter _
  have hFpatch_card : ∀ σ,
      (F_patch σ).card =
        ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length :=
    fun σ => List.toFinset_card_of_nodup ((hPatchTris_sub σ).filter _)
  have hFall_card : F_all.card = d₂ :=
    List.toFinset_card_of_nodup (htris2_nodup.filter _)
  have hFpatch_disj : (S_a : Set (CombTri C_ann.card)).PairwiseDisjoint F_patch := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    change Disjoint (F_patch σ₁) (F_patch σ₂)
    rw [Finset.disjoint_left]
    intro τ hτ₁ hτ₂
    have hσ1_mem : σ₁ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₁)).1
    have hσ2_mem : σ₂ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₂)).1
    have hp1 : τ ∈ cut2epPatchTris σ₁ tris₂ ι_surf :=
      (List.mem_filter.mp (List.mem_toFinset.mp hτ₁)).1
    have hp2 : τ ∈ cut2epPatchTris σ₂ tris₂ ι_surf :=
      (List.mem_filter.mp (List.mem_toFinset.mp hτ₂)).1
    have hτ_tris2 : τ ∈ tris₂ := by
      unfold cut2epPatchTris at hp1
      exact (List.mem_filter.mp hp1).1
    obtain ⟨σ₀, _, huniq⟩ := hPatchPart τ hτ_tris2
    have heq1 : σ₁ = σ₀ := huniq σ₁ ⟨hσ1_mem, hp1⟩
    have heq2 : σ₂ = σ₀ := huniq σ₂ ⟨hσ2_mem, hp2⟩
    exact hne (heq1.trans heq2.symm)
  have hFpatch_biUnion : S_a.biUnion F_patch = F_all := by
    ext τ
    simp only [Finset.mem_biUnion, F_patch, F_all, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨σ, _, ⟨hp, hu_dec⟩⟩
      unfold cut2epPatchTris at hp
      exact ⟨(List.mem_filter.mp hp).1, hu_dec⟩
    · rintro ⟨hτ_tris2, hu_dec⟩
      have hu_τ : u ∈ dTriFinset τ := of_decide_eq_true hu_dec
      obtain ⟨σ, ⟨hσ_mem, hp⟩, _⟩ := hPatchPart τ hτ_tris2
      have hp_unfold := hp
      unfold cut2epPatchTris at hp_unfold
      have hcarr_all := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hp_unfold).2
      have hcarr_u : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
        convert hcarr_all u hu_τ
      rw [hcorner] at hcarr_u
      have ha_σ : a ∈ dTriFinset σ := by
        by_contra ha_not
        have hzero : (Pi.single a (1 : ℝ) : Fin C_ann.card → ℝ) a = 0 := hcarr_u.2.2 a ha_not
        simp at hzero
      exact ⟨σ, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hσ_mem, decide_eq_true ha_σ⟩),
        ⟨hp, hu_dec⟩⟩
  have hFanDegreeSum :
      (∑ σ ∈ S_a,
        ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length) =
        d₂ := by
    have hbi := Finset.card_biUnion hFpatch_disj
    rw [hFpatch_biUnion, hFall_card] at hbi
    simpa only [hFpatch_card] using hbi.symm

  
  
  
  let emit : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
    cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1tpzPi C_ann N₂ ι_surf

  have hv_eq_vMap : v = vMap u := rfl
  have hvMap_inj : Function.Injective vMap := Fin.natAdd_injective _ _
  have hemb_out_inj : Function.Injective emb_out := by
    intro x y hxy
    have h1 : (emb_out x).val = (emb_out y).val := congrArg Fin.val hxy
    have hval : ((fc1tpzOutFinset C_ann).equivFin
        ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩).val =
      ((fc1tpzOutFinset C_ann).equivFin
        ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩).val := h1
    have heq_sub := (fc1tpzOutFinset C_ann).equivFin.injective (Fin.ext hval)
    exact Subtype.ext (Subtype.mk.inj heq_sub)
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (z : Fin N₂),
      emb_out x ≠ vMap z := by
    intro x z h
    have hlt : (emb_out x).val < fc1tpzNOut C_ann := by
      dsimp only [emb_out, fc1tpzEmbOut]
      exact Fin.castAdd_lt N₂ _
    have hge : fc1tpzNOut C_ann ≤ (vMap z).val := by simp [vMap, fc1tpzVMap]
    rw [h] at hlt
    omega
  have hemb_not_C'2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, hz⟩
    exact hemb_ne_vMap x z hz.symm
  have hv_in_C'2 : v ∈ C'₂ := Finset.mem_image_of_mem (fc1tpzVMap C_ann N₂) (Finset.mem_univ u)

  have hK'_nodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hK'_map_nodup
  have hSingleParent : ∀ {t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t₁ ∈ K₁.tets → t₂ ∈ K₁.tets → t' ∈ emit t₁ → t' ∈ emit t₂ → t₁ = t₂ := by
    intro t₁ t₂ t' ht₁ ht₂ he₁ he₂
    have hflat_nd : (K₁.tets.flatMap emit).Nodup := hK'_nodup
    obtain ⟨_, hpw⟩ := List.nodup_flatMap.mp hflat_nd
    rw [List.mem_iff_getElem] at ht₁ ht₂
    rcases ht₁ with ⟨i₁, hi₁, rfl⟩
    rcases ht₂ with ⟨i₂, hi₂, rfl⟩
    by_cases hij : i₁ = i₂
    · subst hij; rfl
    · exfalso
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exact (List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt) he₁ he₂
      · exact hij heq
      · exact (List.pairwise_iff_getElem.mp hpw i₂ i₁ hi₂ hi₁ hgt) he₂ he₁

  have hEmitOffAndCarrier : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t₁ ∈ K₁.tets → t' ∈ emit t₁ →
      zhTetFinset t' \ C'₂ =
        (zhTetFinset t₁ \ C_ann).attach.image
          (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) ∧
      π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
    intro t₁ t' ht₁ ht'_emit
    have ht'_mem : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩
    obtain ⟨t_p, ht_p, ht'_p, _, hoff, hpi⟩ := hCarrTet t' ht'_mem
    have heq_t : t₁ = t_p := hSingleParent ht₁ ht_p ht'_emit ht'_p
    subst heq_t
    exact ⟨hoff, hpi⟩

  have hPi_v : π (Pi.single v 1) = Pi.single v₀ 1 := by
    change (fc1tpzPi C_ann N₂ ι_surf) (Pi.single (fc1tpzVMap C_ann N₂ u) 1) = Pi.single v₀ 1
    dsimp only [fc1tpzPi, fc1tpzVMap]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec]
    rw [Fin.addCases_right, hcorner]
    ext j
    dsimp [fc1tEmbedSub]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp [v₀, vAnn]
    · intro b _ hba
      rw [Pi.single_eq_of_ne hba, zero_mul]
    · intro ha_abs
      exact False.elim (ha_abs (Finset.mem_univ a))

  have hSingle_in_carrier : ∀ {m : ℕ} (q : Fin m) (s : Finset (Fin m)),
      q ∈ s → Pi.single q (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m q s hq
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases hi : i = q <;> simp [Pi.single, hi]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hiq; simp [Pi.single, hiq]
      · intro hq_abs; exact False.elim (hq_abs (Finset.mem_univ q))
    · intro i hi_not
      by_cases hiq : i = q
      · subst hiq; exact False.elim (hi_not hq)
      · simp [Pi.single, hiq]

  have hMem_of_single_in_carrier : ∀ {m : ℕ} (q : Fin m) (s : Finset (Fin m)),
      Pi.single q (1 : ℝ) ∈ zhSimplexCarrier m s → q ∈ s := by
    intro m q s hcarr
    by_contra hq_not
    have hzero : (Pi.single q (1 : ℝ) : Fin m → ℝ) q = 0 := hcarr.2.2 q hq_not
    simp at hzero

  have hv_imp_v0 : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t₁ ∈ K₁.tets → t' ∈ emit t₁ → v ∈ zhTetFinset t' → v₀ ∈ zhTetFinset t₁ := by
    intro t₁ t' ht₁ ht'_emit hv_t'
    have hpi := (hEmitOffAndCarrier ht₁ ht'_emit).2
    have himg : π (Pi.single v 1) ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      hpi ⟨Pi.single v 1, hSingle_in_carrier v (zhTetFinset t') hv_t', rfl⟩
    rw [hPi_v] at himg
    exact hMem_of_single_in_carrier v₀ (zhTetFinset t₁) himg

  have hNonIncidentZero : ∀ t₁ ∈ K₁.tets, v₀ ∉ zhTetFinset t₁ →
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = 0 := by
    intro t₁ ht₁ hv0_not
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t' ht'_emit hv_dec
    exact hv0_not (hv_imp_v0 ht₁ ht'_emit (of_decide_eq_true hv_dec))

  have hOffMemLk : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t₁ ∈ K₁.tets → t' ∈ emit t₁ → v ∈ zhTetFinset t' →
      let g := zhTetFinset t' \ {v}
      g ∈ lkTris ∧
      ∀ (w : Fin K₁.n) (_hw_t1 : w ∈ zhTetFinset t₁) (hw_out : w ∉ C_ann),
        emb_out ⟨w, hw_out⟩ ∈ g := by
    intro t₁ t' ht₁ ht'_emit hv_t'
    dsimp only
    have ht'_K' : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩
    have hg_lk : zhTetFinset t' \ {v} ∈ lkTris :=
      List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K', decide_eq_true hv_t'⟩, rfl⟩
    refine ⟨hg_lk, ?_⟩
    intro w hw_t1 hw_out
    have hoff := (hEmitOffAndCarrier ht₁ ht'_emit).1
    have hw_sdiff : w ∈ zhTetFinset t₁ \ C_ann := Finset.mem_sdiff.mpr ⟨hw_t1, hw_out⟩
    have hemb_sdiff : emb_out ⟨w, hw_out⟩ ∈ zhTetFinset t' \ C'₂ := by
      rw [hoff]
      exact Finset.mem_image.mpr ⟨⟨w, hw_sdiff⟩, Finset.mem_attach _ _, rfl⟩
    have hemb_t' : emb_out ⟨w, hw_out⟩ ∈ zhTetFinset t' := (Finset.mem_sdiff.mp hemb_sdiff).1
    have hemb_ne_v : emb_out ⟨w, hw_out⟩ ≠ v := fun heq =>
      hemb_not_C'2 ⟨w, hw_out⟩ (heq ▸ hv_in_C'2)
    exact Finset.mem_sdiff.mpr ⟨hemb_t', Finset.notMem_singleton.mpr hemb_ne_v⟩

  
  
  
  have hMapVOpt_some : ∀ z : Fin K₁.n,
      ∃ q : Fin (fc1tpzNOut C_ann + N₂),
        fc1tpzMapVOpt C_ann N₂ ι_surf z = some q ∧ (z = v₀ → (q : Fin K'.n) = v) := by
    intro z
    by_cases hz : z ∈ C_ann
    · let j : Fin C_ann.card := C_ann.equivFin ⟨z, hz⟩
      obtain ⟨u_j, hu_j_eq, hu_j_uniq⟩ := hCornerUnique j
      let p_j : Fin N₂ → Bool := fun u' =>
        @decide (ι_surf (Pi.single u' 1) = Pi.single j 1) (Classical.propDecidable _)
      have hp_iff : ∀ u' : Fin N₂, p_j u' = true ↔ ι_surf (Pi.single u' 1) = Pi.single j 1 :=
        fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)
      have hfind_eq : (List.finRange N₂).find? p_j = some u_j := by
        have hisSome : ((List.finRange N₂).find? p_j).isSome := by
          rw [List.find?_isSome]
          exact ⟨u_j, List.mem_finRange u_j, (hp_iff u_j).mpr hu_j_eq⟩
        rcases hfind : (List.finRange N₂).find? p_j with _ | u'
        · rw [hfind] at hisSome; simp at hisSome
        · have hu'_eq : ι_surf (Pi.single u' 1) = Pi.single j 1 :=
            (hp_iff u').mp (List.find?_some (p := p_j) hfind)
          exact congrArg some (hu_j_uniq u' hu'_eq)
      refine ⟨fc1tpzVMap C_ann N₂ u_j, ?_, ?_⟩
      · unfold fc1tpzMapVOpt
        rw [dite_cond_eq_true (eq_true hz)]
        have hp_eq : (letI := Classical.propDecidable;
            fun u' : Fin N₂ => decide (ι_surf (Pi.single u' 1) =
              Pi.single (C_ann.equivFin ⟨z, hz⟩) 1)) = p_j := by
          funext u'; dsimp only [p_j, j]; congr <;> exact Subsingleton.elim _ _
        rw [hp_eq, hfind_eq]
        rfl
      · intro hzv0
        subst hzv0
        have hja : j = a := hequiv_vAnn a
        have hu_eq : u = u_j := hu_j_uniq u (by rw [hja]; exact hcorner)
        dsimp only [v]
        rw [← hu_eq]
    · refine ⟨fc1tpzEmbOut C_ann N₂ ⟨z, hz⟩, ?_, ?_⟩
      · unfold fc1tpzMapVOpt
        rw [dite_cond_eq_false (eq_false hz)]
      · intro hzv0
        exact False.elim (hz (hzv0 ▸ hv0_Cann))

  let inC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Fin C_ann.card) :=
    fun t₁ => @List.filter _ (fun i : Fin C_ann.card =>
      @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))
      (List.finRange C_ann.card)
  let outC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List {w : Fin K₁.n // w ∉ C_ann} :=
    fun t₁ => (List.finRange K₁.n).filterMap (fun w =>
      @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
        (fun hw => some ⟨w, hw.2⟩) (fun _ => none))

  have hinC_spec : ∀ t₁ ∈ K₁.tets,
      List.Pairwise (· < ·) (inC_of t₁) ∧
      (∀ i : Fin C_ann.card, i ∈ inC_of t₁ ↔ vAnn i ∈ zhTetFinset t₁) ∧
      (inC_of t₁).length = (zhTetFinset t₁ ∩ C_ann).card := by
    intro t₁ _
    have hpw : List.Pairwise (· < ·) (inC_of t₁) := (List.pairwise_lt_finRange C_ann.card).filter _
    have hnd : (inC_of t₁).Nodup := (List.nodup_finRange C_ann.card).filter _
    have hm : ∀ i : Fin C_ann.card, i ∈ inC_of t₁ ↔ vAnn i ∈ zhTetFinset t₁ := by
      intro i
      simp [inC_of, vAnn]
    refine ⟨hpw, hm, ?_⟩
    rw [← List.toFinset_card_of_nodup hnd]
    have hbij : (inC_of t₁).toFinset =
        (zhTetFinset t₁ ∩ C_ann).attach.image
          (fun x => C_ann.equivFin ⟨x.1, (Finset.mem_inter.mp x.2).2⟩) := by
      ext i
      simp only [List.mem_toFinset, hm, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hi
        exact ⟨vAnn i, Finset.mem_inter.mpr ⟨hi, hvAnn_mem i⟩, hequiv_vAnn i⟩
      · rintro ⟨w, hw, rfl⟩
        rw [hvAnn_equiv w (Finset.mem_inter.mp hw).2]
        exact (Finset.mem_inter.mp hw).1
    rw [hbij, Finset.card_image_of_injective, Finset.card_attach]
    intro x y hxy
    have hsub := C_ann.equivFin.injective hxy
    exact Subtype.ext (Subtype.mk.inj hsub)

  have houtC_len : ∀ t₁ ∈ K₁.tets,
      (outC_of t₁).length = 4 - (zhTetFinset t₁ ∩ C_ann).card := by
    intro t₁ ht₁
    have hnd : (outC_of t₁).Nodup := by
      refine (List.nodup_finRange K₁.n).filterMap ?_
      intro w₁ w₂ z hz₁ hz₂
      by_cases h1 : w₁ ∈ zhTetFinset t₁ ∧ w₁ ∉ C_ann <;>
        by_cases h2 : w₂ ∈ zhTetFinset t₁ ∧ w₂ ∉ C_ann
      · rw [dite_cond_eq_true (eq_true h1)] at hz₁
        rw [dite_cond_eq_true (eq_true h2)] at hz₂
        simp only [Option.mem_def, Option.some.injEq] at hz₁ hz₂
        exact congrArg Subtype.val (hz₁.trans hz₂.symm)
      · rw [dite_cond_eq_false (eq_false h2)] at hz₂; simp at hz₂
      · rw [dite_cond_eq_false (eq_false h1)] at hz₁; simp at hz₁
      · rw [dite_cond_eq_false (eq_false h1)] at hz₁; simp at hz₁
    rw [← List.toFinset_card_of_nodup hnd]
    have hbij : (outC_of t₁).toFinset =
        (zhTetFinset t₁ \ C_ann).attach.image
          (fun x => (⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ : {w : Fin K₁.n // w ∉ C_ann})) := by
      ext z
      simp only [outC_of, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨w, hw_opt⟩
        by_cases hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann
        · rw [dite_cond_eq_true (eq_true hw)] at hw_opt
          simp only [Option.some.injEq] at hw_opt
          subst hw_opt
          exact ⟨w, Finset.mem_sdiff.mpr hw, rfl⟩
        · rw [dite_cond_eq_false (eq_false hw)] at hw_opt; simp at hw_opt
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann := Finset.mem_sdiff.mp hw
        exact ⟨w, by rw [dite_cond_eq_true (eq_true hw')]⟩
    rw [hbij, Finset.card_image_of_injective, Finset.card_attach]
    · have hadd := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
      have hc4 := hK1_card4 t₁ ht₁
      omega
    · intro x y hxy
      exact Subtype.ext (Subtype.mk.inj hxy)

  
  have hArm1 : ∀ t₁ ∈ K₁.tets, v₀ ∈ zhTetFinset t₁ →
      (zhTetFinset t₁ ∩ C_ann).card = 1 →
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = 1 ∧
      ∃ t' ∈ emit t₁, v ∈ zhTetFinset t' := by
    intro t₁ ht₁ hv0_t1 hcap1
    obtain ⟨_, _, hin_len⟩ := hinC_spec t₁ ht₁
    have hout_len := houtC_len t₁ ht₁
    rw [hcap1] at hin_len hout_len
    rcases hin_eq : inC_of t₁ with _ | ⟨i₀, _ | _⟩
    · simp [hin_eq] at hin_len
    · rcases hout_eq : outC_of t₁ with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
      · simp [hout_eq] at hout_len
      · simp [hout_eq] at hout_len
      · simp [hout_eq] at hout_len
      · obtain ⟨q₀, hq₀, hvq₀⟩ := hMapVOpt_some t₁.1
        obtain ⟨q₁, hq₁, hvq₁⟩ := hMapVOpt_some t₁.2.1
        obtain ⟨q₂, hq₂, hvq₂⟩ := hMapVOpt_some t₁.2.2.1
        obtain ⟨q₃, hq₃, hvq₃⟩ := hMapVOpt_some t₁.2.2.2
        let q₀' : Fin K'.n := q₀
        let q₁' : Fin K'.n := q₁
        let q₂' : Fin K'.n := q₂
        let q₃' : Fin K'.n := q₃
        let t'_q : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n := (q₀', q₁', q₂', q₃')
        have hemit_eq : emit t₁ = [t'_q] := by
          dsimp only [emit]
          unfold cut2epzEmitTet
          dsimp only
          have hin_raw : @List.filter _ (fun i : Fin C_ann.card =>
              @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))
              (List.finRange C_ann.card) = [i₀] := hin_eq
          have hout_raw : (List.finRange K₁.n).filterMap (fun w =>
              @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
                (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = [x₀, x₁, x₂] := hout_eq
          rw [hin_raw, hout_raw]
          dsimp only
          rw [hq₀, hq₁, hq₂, hq₃]
          rfl
        have hv_in_q : v ∈ zhTetFinset t'_q := by
          dsimp only [t'_q, zhTetFinset] at hv0_t1 ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_t1 ⊢
          rcases hv0_t1 with h0 | h1 | h2 | h3
          · exact Or.inl (hvq₀ h0.symm).symm
          · exact Or.inr (Or.inl (hvq₁ h1.symm).symm)
          · exact Or.inr (Or.inr (Or.inl (hvq₂ h2.symm).symm))
          · exact Or.inr (Or.inr (Or.inr (hvq₃ h3.symm).symm))
        rw [hemit_eq]
        exact ⟨by simp [hv_in_q], t'_q, List.mem_singleton_self _, hv_in_q⟩
      · simp [hout_eq] at hout_len
    · simp [hin_eq] at hin_len

  
  have hArm2 : ∀ t₁ ∈ K₁.tets, v₀ ∈ zhTetFinset t₁ →
      (zhTetFinset t₁ ∩ C_ann).card = 2 →
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = 1 ∧
      ∃ t' ∈ emit t₁, v ∈ zhTetFinset t' ∧
        ∃ q' ∈ C'₂, q' ∈ zhTetFinset t' \ {v} := by
    intro t₁ ht₁ hv0_t1 hcap2
    obtain ⟨hpw_in, hm_in, hin_len⟩ := hinC_spec t₁ ht₁
    have hout_len := houtC_len t₁ ht₁
    rw [hcap2] at hin_len hout_len
    rcases hin_eq : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | _⟩⟩
    · simp [hin_eq] at hin_len
    · simp [hin_eq] at hin_len
    · rcases hout_eq : outC_of t₁ with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
      · simp [hout_eq] at hout_len
      · simp [hout_eq] at hout_len
      · rw [hin_eq] at hpw_in
        have hi01_lt : i₀ < i₁ := (List.pairwise_cons.mp hpw_in).1 i₁ (by simp)
        have hi01_ne : i₀ ≠ i₁ := ne_of_lt hi01_lt
        have ha_in_pair : a = i₀ ∨ a = i₁ := by
          have ha_mem : a ∈ inC_of t₁ := (hm_in a).mpr hv0_t1
          rw [hin_eq] at ha_mem
          simpa using ha_mem
        have hvi0_t1 : vAnn i₀ ∈ zhTetFinset t₁ := (hm_in i₀).mp (by rw [hin_eq]; simp)
        have hvi1_t1 : vAnn i₁ ∈ zhTetFinset t₁ := (hm_in i₁).mp (by rw [hin_eq]; simp)
        
        have hdir_i01 : (i₀, i₁) ∈ combDirEdges tris_ann ∨ (i₁, i₀) ∈ combDirEdges tris_ann := by
          have hvi_ne : vAnn i₀ ≠ vAnn i₁ := fun h => hi01_ne (hvAnn_inj h)
          have he_card2 : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)).card = 2 :=
            Finset.card_pair hvi_ne
          have he_sub_X0 : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) ⊆ X₀_1 := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hCann_sub_X0 (hvAnn_mem i₀)
            · rw [Finset.mem_singleton.mp hz']; exact hCann_sub_X0 (hvAnn_mem i₁)
          have he_sub_t1 : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hvi0_t1
            · rw [Finset.mem_singleton.mp hz']; exact hvi1_t1
          have he_edge := hEdgeFullX0 _ he_card2 he_sub_X0 ⟨t₁, ht₁, he_sub_t1⟩
          rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_surf, he_sub_f⟩
          rcases List.mem_filter.mp hf_surf with ⟨hf_pow_list, hf_tet_dec⟩
          have hf_sub_X0 : f ⊆ X₀_1 :=
            (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow_list)).1
          rcases of_decide_eq_true hf_tet_dec with ⟨t_f, ht_f, hf_sub_tf⟩
          have hvi0_tf : vAnn i₀ ∈ zhTetFinset t_f ∩ C_ann :=
            Finset.mem_inter.mpr ⟨hf_sub_tf (he_sub_f (Finset.mem_insert_self _ _)), hvAnn_mem i₀⟩
          have hstar_tf := hStarDisj t_f ht_f ⟨vAnn i₀, hvi0_tf⟩
          have hf_sub_Cann : f ⊆ C_ann := by
            intro z hz
            have hz_inter : z ∈ zhTetFinset t_f ∩ X₀_1 :=
              Finset.mem_inter.mpr ⟨hf_sub_tf hz, hf_sub_X0 hz⟩
            rw [hstar_tf] at hz_inter
            exact (Finset.mem_inter.mp hz_inter).2
          have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f' => decide (f' ⊆ C_ann)) :=
            List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_sub_Cann⟩
          rcases (hF_ann_iff f).mp hf_Fann with ⟨σ, hσ_mem, rfl⟩
          have himg_σ := (hf_of_sigma_mem σ hσ_mem).1
          have hi0_σ : i₀ ∈ dTriFinset σ := by
            have hv0_in : vAnn i₀ ∈ (dTriFinset σ).image vAnn := by
              rw [← himg_σ]; exact he_sub_f (Finset.mem_insert_self _ _)
            rcases Finset.mem_image.mp hv0_in with ⟨j, hj, hjeq⟩
            exact hvAnn_inj hjeq ▸ hj
          have hi1_σ : i₁ ∈ dTriFinset σ := by
            have hv1_in : vAnn i₁ ∈ (dTriFinset σ).image vAnn := by
              rw [← himg_σ]; exact he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            rcases Finset.mem_image.mp hv1_in with ⟨j, hj, hjeq⟩
            exact hvAnn_inj hjeq ▸ hj
          dsimp only [dTriFinset] at hi0_σ hi1_σ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi0_σ hi1_σ
          have hmem_dir : ∀ x y : Fin C_ann.card,
              (x, y) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
              (x, y) ∈ combDirEdges tris_ann := by
            intro x y hxy
            exact List.mem_flatMap.mpr ⟨σ, hσ_mem, hxy⟩
          rcases hi0_σ with rfl | rfl | rfl <;> rcases hi1_σ with h1 | h1 | h1
          · exact False.elim (hi01_ne h1.symm)
          · rw [h1]; exact Or.inl (hmem_dir _ _ (by simp))
          · rw [h1]; exact Or.inr (hmem_dir _ _ (by simp))
          · rw [h1]; exact Or.inr (hmem_dir _ _ (by simp))
          · exact False.elim (hi01_ne h1.symm)
          · rw [h1]; exact Or.inl (hmem_dir _ _ (by simp))
          · rw [h1]; exact Or.inl (hmem_dir _ _ (by simp))
          · rw [h1]; exact Or.inr (hmem_dir _ _ (by simp))
          · exact False.elim (hi01_ne h1.symm)
        
        let ch := cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁
        have hch_spec : 2 ≤ ch.length ∧ ch.Nodup ∧
            (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single i₀ 1) ∧
            (∀ hL : ch.length - 1 < ch.length,
              ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single i₁ 1) := by
          dsimp only [ch]
          unfold cut2epzChCan
          dsimp only
          split_ifs with h
          · have hspec := Classical.choose_spec h
            refine ⟨hspec.1, hspec.2.1, fun h0 => ?_, fun hL => ?_⟩
            · convert hspec.2.2.1 h0
            · convert hspec.2.2.2.1 hL
          · exfalso
            apply h
            convert hChainEx i₀ i₁ hdir_i01
        rcases hch_spec with ⟨hch_len2, hch_nodup, hch_first, hch_last⟩
        let va := (C_ann.equivFin.symm i₀).1
        let vb := (C_ann.equivFin.symm i₁).1
        let w₀ := if zhTetHasOrientedFace t₁ x_b.1 va vb then x_a else x_b
        let w₁ := if zhTetHasOrientedFace t₁ x_b.1 va vb then x_b else x_a
        let segTet : Fin (ch.length - 1) → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n := fun k =>
          (emb_out w₀, emb_out w₁,
           vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
           vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
        have hemit_raw : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
            (List.finRange (ch.length - 1)).map (fun k =>
              (fc1tpzEmbOut C_ann N₂ w₀, fc1tpzEmbOut C_ann N₂ w₁,
               fc1tpzVMap C_ann N₂ (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
               fc1tpzVMap C_ann N₂ (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) := by
          unfold cut2epzEmitTet
          dsimp only
          have hin_raw : @List.filter _ (fun i : Fin C_ann.card =>
              @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))
              (List.finRange C_ann.card) = [i₀, i₁] := hin_eq
          have hout_raw : (List.finRange K₁.n).filterMap (fun w =>
              @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
                (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = [x_a, x_b] := hout_eq
          rw [hin_raw, hout_raw]
          dsimp only [ch, va, vb, w₀, w₁]
          congr 1
          funext k
          by_cases hfo : zhTetHasOrientedFace t₁ x_b.1 (C_ann.equivFin.symm i₀).1
              (C_ann.equivFin.symm i₁).1 = true
          · rw [if_pos hfo, if_pos hfo, if_pos hfo, if_pos hfo]
          · rw [if_neg hfo, if_neg hfo, if_neg hfo, if_neg hfo]
        have hemit_eq : emit t₁ = (List.finRange (ch.length - 1)).map segTet := hemit_raw
        have hv_seg_iff : ∀ k : Fin (ch.length - 1),
            v ∈ zhTetFinset (segTet k) ↔
              (u = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ∨
               u = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)) := by
          intro k
          rw [hv_eq_vMap]
          dsimp only [segTet, zhTetFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | h | h | h)
            · exact False.elim (hemb_ne_vMap w₀ u h.symm)
            · exact False.elim (hemb_ne_vMap w₁ u h.symm)
            · exact Or.inl (hvMap_inj h)
            · exact Or.inr (hvMap_inj h)
          · rintro (h | h)
            · exact Or.inr (Or.inr (Or.inl (congrArg vMap h)))
            · exact Or.inr (Or.inr (Or.inr (congrArg vMap h)))
        rcases ha_in_pair with rfl | rfl
        · 
          have h0_lt : 0 < ch.length := by omega
          have h1_lt : 1 < ch.length := by omega
          have hch0_eq_u : ch[0]'h0_lt = u := by
            obtain ⟨_, _, huniq⟩ := hCornerUnique a
            exact (huniq (ch[0]'h0_lt) (hch_first h0_lt)).trans (huniq u hcorner).symm
          let k₀ : Fin (ch.length - 1) := ⟨0, by omega⟩
          have hk_unique : ∀ k : Fin (ch.length - 1),
              decide (v ∈ zhTetFinset (segTet k)) = true ↔ k = k₀ := by
            intro k
            rw [decide_eq_true_eq, hv_seg_iff k]
            constructor
            · rintro (hu0 | hu1)
              · have hidx := (hch_nodup.getElem_inj_iff
                  (i := k.val) (j := 0) (hi := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  (hj := h0_lt)).mp (hu0.symm.trans hch0_eq_u.symm)
                exact Fin.ext hidx
              · have hidx := (hch_nodup.getElem_inj_iff
                  (i := k.val + 1) (j := 0) (hi := Nat.add_lt_of_lt_sub k.isLt)
                  (hj := h0_lt)).mp (hu1.symm.trans hch0_eq_u.symm)
                omega
            · rintro rfl
              exact Or.inl hch0_eq_u.symm
          have hlen1 : ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = 1 := by
            rw [hemit_eq, List.filter_map, List.length_map]
            exact hFinRange_filter_unique _ k₀ hk_unique
          let z' : Fin N₂ := ch[1]'h1_lt
          have hz'_ne_u : z' ≠ u := by
            intro heq
            have hidx := (hch_nodup.getElem_inj_iff (i := 1) (j := 0) (hi := h1_lt) (hj := h0_lt)).mp
              (heq.trans hch0_eq_u.symm)
            omega
          refine ⟨hlen1, segTet k₀, ?_, ?_, vMap z', ?_, ?_⟩
          · rw [hemit_eq]; exact List.mem_map_of_mem (List.mem_finRange k₀)
          · exact (hv_seg_iff k₀).mpr (Or.inl hch0_eq_u.symm)
          · exact Finset.mem_image_of_mem vMap (Finset.mem_univ z')
          · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
            · dsimp only [segTet, k₀, zhTetFinset, z']
              simp
            · exact Finset.notMem_singleton.mpr (fun h => hz'_ne_u (hvMap_inj h))
        · 
          have hL_lt : ch.length - 1 < ch.length := by omega
          have hLm2_lt : ch.length - 2 < ch.length := by omega
          have hchL_eq_u : ch[ch.length - 1]'hL_lt = u := by
            obtain ⟨_, _, huniq⟩ := hCornerUnique a
            exact (huniq (ch[ch.length - 1]'hL_lt) (hch_last hL_lt)).trans (huniq u hcorner).symm
          let k₀ : Fin (ch.length - 1) := ⟨ch.length - 2, by omega⟩
          have hk_unique : ∀ k : Fin (ch.length - 1),
              decide (v ∈ zhTetFinset (segTet k)) = true ↔ k = k₀ := by
            intro k
            rw [decide_eq_true_eq, hv_seg_iff k]
            constructor
            · rintro (hu0 | hu1)
              · have hidx := (hch_nodup.getElem_inj_iff
                  (i := k.val) (j := ch.length - 1)
                  (hi := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
                  (hj := hL_lt)).mp (hu0.symm.trans hchL_eq_u.symm)
                have hklt := k.isLt
                omega
              · have hidx := (hch_nodup.getElem_inj_iff
                  (i := k.val + 1) (j := ch.length - 1)
                  (hi := Nat.add_lt_of_lt_sub k.isLt)
                  (hj := hL_lt)).mp (hu1.symm.trans hchL_eq_u.symm)
                apply Fin.ext
                dsimp only [k₀]
                omega
            · rintro rfl
              right
              have hidx_eq : ch.length - 2 + 1 = ch.length - 1 := by omega
              simpa [k₀, hidx_eq] using hchL_eq_u.symm
          have hlen1 : ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length = 1 := by
            rw [hemit_eq, List.filter_map, List.length_map]
            exact hFinRange_filter_unique _ k₀ hk_unique
          let z' : Fin N₂ := ch[ch.length - 2]'hLm2_lt
          have hz'_ne_u : z' ≠ u := by
            intro heq
            have hidx := (hch_nodup.getElem_inj_iff
              (i := ch.length - 2) (j := ch.length - 1) (hi := hLm2_lt) (hj := hL_lt)).mp
              (heq.trans hchL_eq_u.symm)
            omega
          refine ⟨hlen1, segTet k₀, ?_, ?_, vMap z', ?_, ?_⟩
          · rw [hemit_eq]; exact List.mem_map_of_mem (List.mem_finRange k₀)
          · apply (hv_seg_iff k₀).mpr; right
            have hidx_eq : ch.length - 2 + 1 = ch.length - 1 := by omega
            simpa [k₀, hidx_eq] using hchL_eq_u.symm
          · exact Finset.mem_image_of_mem vMap (Finset.mem_univ z')
          · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
            · dsimp only [segTet, k₀, zhTetFinset, z']
              simp
            · exact Finset.notMem_singleton.mpr (fun h => hz'_ne_u (hvMap_inj h))
      · simp [hout_eq] at hout_len
    · simp [hin_eq] at hin_len

  
  have hArm3 : ∀ σ ∈ S_a, ∀ t₁ ∈ T3_of σ,
      ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length =
        ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length ∧
      ∃ t' ∈ emit t₁, v ∈ zhTetFinset t' ∧
        ∃ q' ∈ C'₂, q' ∈ zhTetFinset t' \ {v} := by
    intro σ hσ_Sa t₁ ht₁_T3
    rcases List.mem_filter.mp (List.mem_toFinset.mp hσ_Sa) with ⟨hσ_mem, ha_dec⟩
    have ha_σ : a ∈ dTriFinset σ := of_decide_eq_true ha_dec
    have ht₁_mem : t₁ ∈ K₁.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht₁_T3).1
    have hcap_eq : zhTetFinset t₁ ∩ C_ann = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} :=
      (hT3_props σ hσ_Sa).2.2 t₁ ht₁_T3
    have hcap3 : (zhTetFinset t₁ ∩ C_ann).card = 3 := by
      rw [hcap_eq]; exact (hf_of_sigma_mem σ hσ_mem).2.1
    obtain ⟨_, hm_in, hin_len⟩ := hinC_spec t₁ ht₁_mem
    have hout_len := houtC_len t₁ ht₁_mem
    rw [hcap3] at hin_len hout_len
    rcases hin_eq : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
    · simp [hin_eq] at hin_len
    · simp [hin_eq] at hin_len
    · simp [hin_eq] at hin_len
    · rcases hout_eq : outC_of t₁ with _ | ⟨w_out, _ | _⟩
      · simp [hout_eq] at hout_len
      · have hdTri_eq_set : dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) := by
          ext j
          have hj_in : j ∈ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) ↔ j ∈ inC_of t₁ := by
            rw [hin_eq]; simp
          rw [hj_in, hm_in j]
          constructor
          · intro hj_σ
            have hvj : vAnn j ∈ zhTetFinset t₁ ∩ C_ann := by
              rw [hcap_eq, (hf_of_sigma_mem σ hσ_mem).1]
              exact Finset.mem_image_of_mem vAnn hj_σ
            exact (Finset.mem_inter.mp hvj).1
          · intro hvj_t1
            have hvj_cap : vAnn j ∈ (dTriFinset σ).image vAnn := by
              rw [← (hf_of_sigma_mem σ hσ_mem).1, ← hcap_eq]
              exact Finset.mem_inter.mpr ⟨hvj_t1, hvAnn_mem j⟩
            rcases Finset.mem_image.mp hvj_cap with ⟨j', hj', hjeq⟩
            exact hvAnn_inj hjeq ▸ hj'
        let p_σ : CombTri C_ann.card → Bool := fun σ' =>
          @decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
            (Classical.propDecidable _)
        have hp_σ_iff : ∀ σ', p_σ σ' = true ↔ dTriFinset σ' = {i₀, i₁, i₂} :=
          fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)
        have hfind_σ : tris_ann.find? p_σ = some σ := by
          have hisSome : (tris_ann.find? p_σ).isSome := by
            rw [List.find?_isSome]
            exact ⟨σ, hσ_mem, (hp_σ_iff σ).mpr hdTri_eq_set⟩
          rcases hfind : tris_ann.find? p_σ with _ | σ'
          · rw [hfind] at hisSome; simp at hisSome
          · have hσ'_mem : σ' ∈ tris_ann := List.mem_of_find?_eq_some hfind
            have hσ'_eq : dTriFinset σ' = {i₀, i₁, i₂} :=
              (hp_σ_iff σ').mp (List.find?_some (p := p_σ) hfind)
            exact congrArg some (hdTri1_inj σ' hσ'_mem σ hσ_mem (hσ'_eq.trans hdTri_eq_set.symm))
        let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
        let patchTet : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n := fun τ =>
          if posOri then
            (emb_out w_out, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w_out, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
        have hemit_raw : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
            (cut2epPatchTris σ tris₂ ι_surf).map (fun τ =>
              if posOri then
                (fc1tpzEmbOut C_ann N₂ w_out, fc1tpzVMap C_ann N₂ τ.1,
                 fc1tpzVMap C_ann N₂ τ.2.1, fc1tpzVMap C_ann N₂ τ.2.2)
              else
                (fc1tpzEmbOut C_ann N₂ w_out, fc1tpzVMap C_ann N₂ τ.1,
                 fc1tpzVMap C_ann N₂ τ.2.2, fc1tpzVMap C_ann N₂ τ.2.1)) := by
          unfold cut2epzEmitTet
          dsimp only
          have hin_raw : @List.filter _ (fun i : Fin C_ann.card =>
              @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))
              (List.finRange C_ann.card) = [i₀, i₁, i₂] := hin_eq
          have hout_raw : (List.finRange K₁.n).filterMap (fun w =>
              @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
                (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = [w_out] := hout_eq
          rw [hin_raw, hout_raw]
          dsimp only
          have hp_σ_eq : (letI := Classical.propDecidable;
              fun σ' : CombTri C_ann.card =>
                decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))) = p_σ := by
            funext σ'; dsimp only [p_σ]; congr <;> exact Subsingleton.elim _ _
          rw [hp_σ_eq, hfind_σ]
          dsimp only [posOri, vAnn]
          congr 1
          funext τ
          by_cases hpo : zhTetHasOrientedFace t₁ (C_ann.equivFin.symm σ.1).1
              (C_ann.equivFin.symm σ.2.1).1 (C_ann.equivFin.symm σ.2.2).1 = true
          · rw [if_pos hpo, if_pos hpo]
          · rw [if_neg hpo, if_neg hpo]
        have hemit_eq : emit t₁ = (cut2epPatchTris σ tris₂ ι_surf).map patchTet := hemit_raw
        have hpatch_tet_set : ∀ τ : CombTri N₂,
            zhTetFinset (patchTet τ) = {emb_out w_out, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
          intro τ
          dsimp only [patchTet]
          by_cases hpo : posOri = true
          · rw [if_pos hpo]; rfl
          · rw [if_neg hpo]
            dsimp only [zhTetFinset]
            ext q
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h | h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
            · rintro (h | h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl h))
        have hv_patch_iff : ∀ τ : CombTri N₂,
            v ∈ zhTetFinset (patchTet τ) ↔ u ∈ dTriFinset τ := by
          intro τ
          rw [hpatch_tet_set τ, hv_eq_vMap]
          dsimp only [dTriFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | h | h | h)
            · exact False.elim (hemb_ne_vMap w_out u h.symm)
            · exact Or.inl (hvMap_inj h)
            · exact Or.inr (Or.inl (hvMap_inj h))
            · exact Or.inr (Or.inr (hvMap_inj h))
          · rintro (h | h | h)
            · exact Or.inr (Or.inl (congrArg vMap h))
            · exact Or.inr (Or.inr (Or.inl (congrArg vMap h)))
            · exact Or.inr (Or.inr (Or.inr (congrArg vMap h)))
        have hlen_eq :
            ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length =
              ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
          rw [hemit_eq, List.filter_map, List.length_map]
          congr 2
          ext τ
          simp [hv_patch_iff τ]
        
        let b_σ : Fin C_ann.card :=
          if a = σ.1 then σ.2.1 else if a = σ.2.1 then σ.2.2 else σ.1
        have hab_in_σ : (a, b_σ) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
          dsimp only [dTriFinset] at ha_σ
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_σ
          rcases hTri1_ne σ hσ_mem with ⟨h12, h23, _⟩
          rcases ha_σ with h1 | h2 | h3
          · subst h1; simp [b_σ]
          · subst h2; simp [b_σ, h12.symm]
          · subst h3; simp [b_σ, h23.symm, (hTri1_ne σ hσ_mem).2.2]
        have hdir_abσ : (a, b_σ) ∈ combDirEdges tris_ann :=
          List.mem_flatMap.mpr ⟨σ, hσ_mem, hab_in_σ⟩
        obtain ⟨ch, hch_len2, hch_nodup, hch_first, _, hch_step, hch_carr, _⟩ :=
          hChainEx a b_σ (Or.inl hdir_abσ)
        have hpatch_ab := (hPatchChain a b_σ (Or.inl hdir_abσ) ch hch_len2 hch_nodup
          hch_step hch_carr).2 hdir_abσ σ hσ_mem hab_in_σ
        have h01_lt : 0 + 1 < ch.length := by omega
        obtain ⟨τ₀, ⟨hτ₀_patch, hpair_sub_τ₀, _⟩, _⟩ := hpatch_ab.1 0 h01_lt
        have h0_lt : 0 < ch.length := by omega
        have hch0_eq_u : ch[0]'h0_lt = u := by
          obtain ⟨_, _, huniq⟩ := hCornerUnique a
          exact (huniq (ch[0]'h0_lt) (hch_first h0_lt)).trans (huniq u hcorner).symm
        let z' : Fin N₂ := ch[1]'h01_lt
        have hz'_ne_u : z' ≠ u := by
          intro heq
          have hidx := (hch_nodup.getElem_inj_iff (i := 1) (j := 0) (hi := h01_lt) (hj := h0_lt)).mp
            (heq.trans hch0_eq_u.symm)
          omega
        have hu_τ₀ : u ∈ dTriFinset τ₀ := by
          rw [← hch0_eq_u]
          exact hpair_sub_τ₀ (Finset.mem_insert_self _ _)
        have hz'_τ₀ : z' ∈ dTriFinset τ₀ :=
          hpair_sub_τ₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        refine ⟨hlen_eq, patchTet τ₀, ?_, (hv_patch_iff τ₀).mpr hu_τ₀, vMap z', ?_, ?_⟩
        · rw [hemit_eq]; exact List.mem_map_of_mem hτ₀_patch
        · exact Finset.mem_image_of_mem vMap (Finset.mem_univ z')
        · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [hpatch_tet_set τ₀]
            dsimp only [dTriFinset] at hz'_τ₀
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'_τ₀ ⊢
            rcases hz'_τ₀ with h | h | h
            · exact Or.inr (Or.inl (congrArg vMap h))
            · exact Or.inr (Or.inr (Or.inl (congrArg vMap h)))
            · exact Or.inr (Or.inr (Or.inr (congrArg vMap h)))
          · exact Finset.notMem_singleton.mpr (fun h => hz'_ne_u (hvMap_inj h))
      · simp [hout_eq] at hout_len
    · simp [hin_eq] at hin_len

  
  
  
  have hBridgeOutOut : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {w₁ w₂ : Fin K₁.n} (ht₁ : t₁ ∈ K₁.tets) (_hv0_t1 : v₀ ∈ zhTetFinset t₁)
      (_hw₁_t1 : w₁ ∈ zhTetFinset t₁) (hw₁_out : w₁ ∉ C_ann)
      (_hw₂_t1 : w₂ ∈ zhTetFinset t₁) (hw₂_out : w₂ ∉ C_ann) (_hne : w₁ ≠ w₂),
      ∃ g ∈ lkTris, emb_out ⟨w₁, hw₁_out⟩ ∈ g ∧ emb_out ⟨w₂, hw₂_out⟩ ∈ g := by
    intro t₁ w₁ w₂ ht₁ hv0_t1 hw₁_t1 hw₁_out hw₂_t1 hw₂_out hne
    have hpair_out : ({w₁, w₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ \ C_ann := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_sdiff.mpr ⟨hw₁_t1, hw₁_out⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_sdiff.mpr ⟨hw₂_t1, hw₂_out⟩
    have hout_ge2 : 2 ≤ (zhTetFinset t₁ \ C_ann).card := by
      have hcp := Finset.card_pair hne
      have hle := Finset.card_le_card hpair_out
      omega
    have hadd := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
    have hc4 := hK1_card4 t₁ ht₁
    have hcap_ge1 : 1 ≤ (zhTetFinset t₁ ∩ C_ann).card :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv0_t1, hv0_Cann⟩⟩
    have hcap12 : (zhTetFinset t₁ ∩ C_ann).card = 1 ∨ (zhTetFinset t₁ ∩ C_ann).card = 2 := by
      omega
    rcases hcap12 with hc1 | hc2
    · obtain ⟨_, t', ht'_emit, hv_t'⟩ := hArm1 t₁ ht₁ hv0_t1 hc1
      obtain ⟨hg_lk, hoff_mem⟩ := hOffMemLk ht₁ ht'_emit hv_t'
      exact ⟨zhTetFinset t' \ {v}, hg_lk, hoff_mem w₁ hw₁_t1 hw₁_out, hoff_mem w₂ hw₂_t1 hw₂_out⟩
    · obtain ⟨_, t', ht'_emit, hv_t', _⟩ := hArm2 t₁ ht₁ hv0_t1 hc2
      obtain ⟨hg_lk, hoff_mem⟩ := hOffMemLk ht₁ ht'_emit hv_t'
      exact ⟨zhTetFinset t' \ {v}, hg_lk, hoff_mem w₁ hw₁_t1 hw₁_out, hoff_mem w₂ hw₂_t1 hw₂_out⟩

  have hBridgeOutEq : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      {y w : Fin K₁.n} (ht₁ : t₁ ∈ K₁.tets) (_hv0_t1 : v₀ ∈ zhTetFinset t₁)
      (_hy_t1 : y ∈ zhTetFinset t₁) (_hy_in : y ∈ C_ann) (_hy_ne : y ≠ v₀)
      (_hw_t1 : w ∈ zhTetFinset t₁) (hw_out : w ∉ C_ann),
      ∃ q' ∈ V_lk ∩ C'₂, ∃ g ∈ lkTris, emb_out ⟨w, hw_out⟩ ∈ g ∧ q' ∈ g := by
    intro t₁ y w ht₁ hv0_t1 hy_t1 hy_in hy_ne hw_t1 hw_out
    have hpair_in : ({v₀, y} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∩ C_ann := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨hv0_t1, hv0_Cann⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hy_t1, hy_in⟩
    have hcap_ge2 : 2 ≤ (zhTetFinset t₁ ∩ C_ann).card := by
      have hcp := Finset.card_pair hy_ne.symm
      have hle := Finset.card_le_card hpair_in
      omega
    have hle3 := hTetCapLe3 t₁ ht₁
    have hcap23 : (zhTetFinset t₁ ∩ C_ann).card = 2 ∨ (zhTetFinset t₁ ∩ C_ann).card = 3 := by
      omega
    rcases hcap23 with hc2 | hc3
    · obtain ⟨_, t', ht'_emit, hv_t', q', hq'_C'2, hq'_g⟩ := hArm2 t₁ ht₁ hv0_t1 hc2
      obtain ⟨hg_lk, hoff_mem⟩ := hOffMemLk ht₁ ht'_emit hv_t'
      have hq'_Vlk : q' ∈ V_lk :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q', zhTetFinset t' \ {v}, hg_lk, hq'_g⟩
      exact ⟨q', Finset.mem_inter.mpr ⟨hq'_Vlk, hq'_C'2⟩,
        zhTetFinset t' \ {v}, hg_lk, hoff_mem w hw_t1 hw_out, hq'_g⟩
    · obtain ⟨σ, hσ_Sa, ht₁_T3⟩ := hCap3_gives_sigma t₁ ht₁ hv0_t1 hc3
      obtain ⟨_, t', ht'_emit, hv_t', q', hq'_C'2, hq'_g⟩ := hArm3 σ hσ_Sa t₁ ht₁_T3
      obtain ⟨hg_lk, hoff_mem⟩ := hOffMemLk ht₁ ht'_emit hv_t'
      have hq'_Vlk : q' ∈ V_lk :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ q', zhTetFinset t' \ {v}, hg_lk, hq'_g⟩
      exact ⟨q', Finset.mem_inter.mpr ⟨hq'_Vlk, hq'_C'2⟩,
        zhTetFinset t' \ {v}, hg_lk, hoff_mem w hw_t1 hw_out, hq'_g⟩

  
  
  
  let S_out : Finset (Fin K'.n) :=
    (VK₀ \ C_ann).attach.image (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩)

  have hVlk_sdiff_eq : V_lk \ C'₂ = S_out := by
    ext q
    dsimp only [S_out]
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨hq_Vlk, hq_not_C'2⟩
      rcases (Finset.mem_filter.mp hq_Vlk).2 with ⟨g, hg_lk, hq_g⟩
      rcases List.mem_map.mp hg_lk with ⟨t', ht'_filt, rfl⟩
      rcases List.mem_filter.mp ht'_filt with ⟨ht'_K', hv_dec⟩
      have hv_t' : v ∈ zhTetFinset t' := of_decide_eq_true hv_dec
      have hq_t' : q ∈ zhTetFinset t' := (Finset.mem_sdiff.mp hq_g).1
      rcases List.mem_flatMap.mp ht'_K' with ⟨t₁, ht₁, ht'_emit⟩
      have hv0_t1 : v₀ ∈ zhTetFinset t₁ := hv_imp_v0 ht₁ ht'_emit hv_t'
      have hoff := (hEmitOffAndCarrier ht₁ ht'_emit).1
      have hq_off : q ∈ (zhTetFinset t₁ \ C_ann).attach.image
          (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) := by
        rw [← hoff]; exact Finset.mem_sdiff.mpr ⟨hq_t', hq_not_C'2⟩
      rcases Finset.mem_image.mp hq_off with ⟨⟨w, hw_sdiff⟩, _, rfl⟩
      rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hw_t1, hw_out⟩
      have hw_ne_v0 : w ≠ v₀ := fun heq => hw_out (heq ▸ hv0_Cann)
      have hw_VK0 : w ∈ VK₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, zhTetFinset t₁ \ {v₀}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv0_t1⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hw_t1, Finset.notMem_singleton.mpr hw_ne_v0⟩
      exact ⟨w, ⟨hw_VK0, hw_out⟩, rfl⟩
    · rintro ⟨w, ⟨hw_VK0, hw_out⟩, rfl⟩
      refine ⟨?_, hemb_not_C'2 ⟨w, hw_out⟩⟩
      rcases (Finset.mem_filter.mp hw_VK0).2 with ⟨g₀, hg₀_lk, hw_g₀⟩
      rcases List.mem_map.mp hg₀_lk with ⟨t₁, ht₁_filt, rfl⟩
      rcases List.mem_filter.mp ht₁_filt with ⟨ht₁, hv0_dec⟩
      have hv0_t1 : v₀ ∈ zhTetFinset t₁ := of_decide_eq_true hv0_dec
      have hw_t1 : w ∈ zhTetFinset t₁ := (Finset.mem_sdiff.mp hw_g₀).1
      by_cases hc1 : (zhTetFinset t₁ ∩ C_ann).card = 1
      · obtain ⟨_, t', ht'_emit, hv_t'⟩ := hArm1 t₁ ht₁ hv0_t1 hc1
        obtain ⟨hg_lk, hoff_mem⟩ := hOffMemLk ht₁ ht'_emit hv_t'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t' \ {v},
          hg_lk, hoff_mem w hw_t1 hw_out⟩
      · have hge1 : 1 ≤ (zhTetFinset t₁ ∩ C_ann).card :=
          Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv0_t1, hv0_Cann⟩⟩
        have hgt1 : 1 < ((zhTetFinset t₁ ∩ C_ann).erase v₀).card + 1 := by
          have her := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hv0_t1, hv0_Cann⟩)
          omega
        rcases Finset.card_pos.mp (by omega : 0 < ((zhTetFinset t₁ ∩ C_ann).erase v₀).card)
          with ⟨y, hy_er⟩
        rcases Finset.mem_erase.mp hy_er with ⟨hy_ne, hy_cap⟩
        rcases Finset.mem_inter.mp hy_cap with ⟨hy_t1, hy_in⟩
        obtain ⟨_, _, g, hg_lk, hw_g, _⟩ := hBridgeOutEq ht₁ hv0_t1 hy_t1 hy_in hy_ne hw_t1 hw_out
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hw_g⟩

  have hOutCard : (V_lk \ C'₂).card = V₀ - d₁ := by
    rw [hVlk_sdiff_eq]
    dsimp only [S_out]
    rw [Finset.card_image_of_injective, Finset.card_attach, hVK0_out_card]
    intro x y hxy
    have hsub := hemb_out_inj hxy
    exact Subtype.ext (Subtype.mk.inj hsub)

  
  
  
  let cnt_v : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → ℕ :=
    fun t₁ => ((emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))).length

  have hlkTris_len : lkTris.length = (F₀ - 2 * d₁) + 2 * d₂ := by
    have hlen_flat : lkTris.length = (K₁.tets.map cnt_v).sum := by
      dsimp only [lkTris, K', cut2epzMan, cnt_v, emit]
      rw [List.length_map, List.filter_flatMap, List.length_flatMap]
    rw [hlen_flat, ← List.sum_toFinset cnt_v hK1_nodup]
    have hTv0_sub_K1 : T_v0.toFinset ⊆ K₁.tets.toFinset := by
      intro t₁ ht₁
      exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
    rw [← Finset.sum_sdiff hTv0_sub_K1]
    have hsum_compl_zero : (∑ t₁ ∈ K₁.tets.toFinset \ T_v0.toFinset, cnt_v t₁) = 0 := by
      apply Finset.sum_eq_zero
      intro t₁ ht₁_sdiff
      rcases Finset.mem_sdiff.mp ht₁_sdiff with ⟨ht₁_K1, ht₁_not_Tv0⟩
      have ht₁_mem : t₁ ∈ K₁.tets := List.mem_toFinset.mp ht₁_K1
      have hv0_not : v₀ ∉ zhTetFinset t₁ := fun hv0 =>
        ht₁_not_Tv0 (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₁_mem, decide_eq_true hv0⟩))
      exact hNonIncidentZero t₁ ht₁_mem hv0_not
    rw [hsum_compl_zero, zero_add, ← Finset.sum_sdiff hT3_biUnion_sub]
    have hsum_noncollar :
        (∑ t₁ ∈ T_v0.toFinset \ S_a.biUnion T3_of, cnt_v t₁) = F₀ - 2 * d₁ := by
      have hterm1 : ∀ t₁ ∈ T_v0.toFinset \ S_a.biUnion T3_of, cnt_v t₁ = 1 := by
        intro t₁ ht₁_nc
        have ht₁_Tv0 := (Finset.mem_sdiff.mp ht₁_nc).1
        rcases List.mem_filter.mp (List.mem_toFinset.mp ht₁_Tv0) with ⟨ht₁_mem, hv0_dec⟩
        have hv0_t1 : v₀ ∈ zhTetFinset t₁ := of_decide_eq_true hv0_dec
        rcases hNonCollar_cap12 t₁ ht₁_nc with hc1 | hc2
        · exact (hArm1 t₁ ht₁_mem hv0_t1 hc1).1
        · exact (hArm2 t₁ ht₁_mem hv0_t1 hc2).1
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const, smul_eq_mul, mul_one, hNonCollar_card]
    have hsum_collar : (∑ t₁ ∈ S_a.biUnion T3_of, cnt_v t₁) = 2 * d₂ := by
      rw [Finset.sum_biUnion hT3_disj]
      have hterm_col : ∀ σ ∈ S_a,
          (∑ t₁ ∈ T3_of σ, cnt_v t₁) =
            2 * ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
        intro σ hσ_Sa
        have hterm_t1 : ∀ t₁ ∈ T3_of σ,
            cnt_v t₁ =
              ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length :=
          fun t₁ ht₁ => (hArm3 σ hσ_Sa t₁ ht₁).1
        rw [Finset.sum_congr rfl hterm_t1, Finset.sum_const, smul_eq_mul, (hT3_props σ hσ_Sa).1]
      rw [Finset.sum_congr rfl hterm_col, ← Finset.mul_sum, hFanDegreeSum]
    rw [hsum_noncollar, hsum_collar]

  let R_lk : Fin K'.n → Fin K'.n → Prop := fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g
  let R_K : Fin K₁.n → Fin K₁.n → Prop := fun x y => ∃ g₀ ∈ lkK, x ∈ g₀ ∧ y ∈ g₀

  have hWalkLift : ∀ {x z : Fin K₁.n},
      Relation.ReflTransGen R_K x z → z ∈ C_ann →
      ∀ (hx_out : x ∉ C_ann),
      ∃ q' ∈ V_lk ∩ C'₂, Relation.ReflTransGen R_lk (emb_out ⟨x, hx_out⟩) q' := by
    intro x z hwalk hz_in
    induction hwalk using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hx_out
      exact False.elim (hx_out hz_in)
    | @head a_cur b_next hab hbz ih =>
      intro ha_out
      rcases hab with ⟨g₀, hg₀_lk, ha_g₀, hb_g₀⟩
      rcases List.mem_map.mp hg₀_lk with ⟨t₁, ht₁_filt, rfl⟩
      rcases List.mem_filter.mp ht₁_filt with ⟨ht₁, hv0_dec⟩
      have hv0_t1 : v₀ ∈ zhTetFinset t₁ := of_decide_eq_true hv0_dec
      rcases Finset.mem_sdiff.mp ha_g₀ with ⟨ha_t1, _⟩
      rcases Finset.mem_sdiff.mp hb_g₀ with ⟨hb_t1, hb_ne_v0⟩
      have hb_ne : b_next ≠ v₀ := Finset.notMem_singleton.mp hb_ne_v0
      by_cases hb_in : b_next ∈ C_ann
      · obtain ⟨q', hq'_mem, g, hg_lk, ha_g, hq'_g⟩ :=
          hBridgeOutEq ht₁ hv0_t1 hb_t1 hb_in hb_ne ha_t1 ha_out
        exact ⟨q', hq'_mem, Relation.ReflTransGen.single ⟨g, hg_lk, ha_g, hq'_g⟩⟩
      · obtain ⟨q', hq'_mem, htail⟩ := ih hb_in
        by_cases hab_eq : a_cur = b_next
        · subst hab_eq
          exact ⟨q', hq'_mem, htail⟩
        · obtain ⟨g, hg_lk, ha_g, hb_g⟩ :=
            hBridgeOutOut ht₁ hv0_t1 ha_t1 ha_out hb_t1 hb_in hab_eq
          exact ⟨q', hq'_mem, Relation.ReflTransGen.head ⟨g, hg_lk, ha_g, hb_g⟩ htail⟩

  have hReachOut : ∀ q ∈ V_lk \ C'₂, ∃ q' ∈ V_lk ∩ C'₂, Relation.ReflTransGen R_lk q q' := by
    intro q hq_sdiff
    rw [hVlk_sdiff_eq] at hq_sdiff
    rcases Finset.mem_image.mp hq_sdiff with ⟨⟨w, hw_sdiff⟩, _, rfl⟩
    rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hw_VK0, hw_out⟩
    rcases hVK0_inter_ne with ⟨z_base, hz_inter⟩
    rcases Finset.mem_inter.mp hz_inter with ⟨hz_VK0, hz_in⟩
    have hwalk : Relation.ReflTransGen R_K w z_base :=
      hlkK_conn.2 w hw_VK0 z_base hz_VK0
    exact hWalkLift hwalk hz_in hw_out

  exact ⟨V₀, F₀, d₁, hEuler0, hd1_le_V0, h2d1_le_F0, hlkTris_len, hOutCard, hReachOut⟩


theorem cut2epzl_ann_int_vert_links : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       ∀ u : Fin N₂, u ∉ cyc₂_m → u ∉ cyc₂_p →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
         lkTris.length + 4 = 2 * (surf2Verts K'.n lkTris).card) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
    K' u hu_m hu_p v lkTris
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
  let V_lk : Finset (Fin K'.n) := surf2Verts K'.n lkTris
  let d₂ : ℕ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
  let R_lk : Fin K'.n → Fin K'.n → Prop := fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g
  have hR_symm : ∀ {x y : Fin K'.n}, R_lk x y → R_lk y x := by
    rintro x y ⟨g, hg, hx, hy⟩
    exact ⟨g, hg, hy, hx⟩
  have hSymm : ∀ {x y : Fin K'.n},
      Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_lk y x := by
    intro x y hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a c hstep _ ih => exact Relation.ReflTransGen.tail ih (hR_symm hstep)
  have hPart : (V_lk \ C'₂).card + (V_lk ∩ C'₂).card = V_lk.card :=
    Finset.card_sdiff_add_card_inter V_lk C'₂
  obtain ⟨hTri, hRingNe, hRingCard, hRingConn⟩ :=
    cut2epzli_ann_ring_and_trichotomy
      W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
      g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
      C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
      hPrep hRef hPatch hBase u hu_m hu_p
  have hRingCard' : (V_lk ∩ C'₂).card = d₂ := hRingCard
  have hComb : lkTris.length + 4 = 2 * V_lk.card ∧
      ∀ q ∈ V_lk \ C'₂, ∃ q' ∈ V_lk ∩ C'₂, Relation.ReflTransGen R_lk q q' := by
    rcases hTri with ⟨σ, hσ_mem, hσ_pos⟩ |
      ⟨a, b, hab, hdir_ab, hdir_ba, hno_bdry, hpos_a, hpos_b, hcarr_ab⟩ |
      ⟨a, ha_m, ha_p, hno_bdry, hcorner⟩
    · obtain ⟨hLen, hOutCard, hAdj⟩ :=
        cut2epzli_patch_int_outside_and_facets
          W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
          g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
          C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
          N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
          hPrep hRef hPatch hCarr hBase u σ hσ_mem hσ_pos
      have hLen' : lkTris.length = 2 * d₂ := hLen
      have hOutCard' : (V_lk \ C'₂).card = 2 := hOutCard
      refine ⟨by omega, ?_⟩
      intro q hq
      obtain ⟨q', hq', g, hg, hqg, hq'g⟩ := hAdj q hq
      exact ⟨q', hq', Relation.ReflTransGen.single ⟨g, hg, hqg, hq'g⟩⟩
    · obtain ⟨m_E, hm4, hLen, hOutCard, hAdj⟩ :=
        cut2epzli_chain_int_outside_and_facets
          W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
          g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
          C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
          N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
          hPrep hRef hPatch hCarr hBase u a b hab hdir_ab hdir_ba hno_bdry hpos_a hpos_b hcarr_ab
      have hLen' : lkTris.length = 2 * d₂ + 2 * (m_E - 4) := hLen
      have hOutCard' : (V_lk \ C'₂).card = m_E - 2 := hOutCard
      refine ⟨by omega, ?_⟩
      intro q hq
      obtain ⟨q', hq', g, hg, hqg, hq'g⟩ := hAdj q hq
      exact ⟨q', hq', Relation.ReflTransGen.single ⟨g, hg, hqg, hq'g⟩⟩
    · obtain ⟨V₀, F₀, d₁, hEuler0, hd1_V0, hd1_F0, hLen, hOutCard, hReachOut⟩ :=
        cut2epzli_corner_outside_and_facets
          W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
          g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
          C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
          N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
          hPrep hRef hPatch hCarr hBase u a ha_m ha_p hno_bdry hcorner
      have hLen' : lkTris.length = (F₀ - 2 * d₁) + 2 * d₂ := hLen
      have hOutCard' : (V_lk \ C'₂).card = V₀ - d₁ := hOutCard
      exact ⟨by omega, hReachOut⟩
  obtain ⟨hEuler, hReachOut⟩ := hComb
  have hV_ne : V_lk.Nonempty := by
    rcases hRingNe with ⟨q₀, hq₀⟩
    exact ⟨q₀, (Finset.mem_inter.mp hq₀).1⟩
  have hReachAll : ∀ x ∈ V_lk, ∃ qx ∈ V_lk ∩ C'₂, Relation.ReflTransGen R_lk x qx := by
    intro x hx
    by_cases hxC : x ∈ C'₂
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, hxC⟩, Relation.ReflTransGen.refl⟩
    · exact hReachOut x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)
  refine ⟨⟨hV_ne, ?_⟩, hEuler⟩
  intro x hx y hy
  obtain ⟨qx, hqx, h_x_qx⟩ := hReachAll x hx
  obtain ⟨qy, hqy, h_y_qy⟩ := hReachAll y hy
  exact Relation.ReflTransGen.trans h_x_qx
    (Relation.ReflTransGen.trans (hRingConn qx hqx qy hqy) (hSymm h_y_qy))


theorem cut2epzlb_equator_and_supp_dichotomy : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
       let F₁_std := tris_ann.map dTriFinset
       let F₂_std := tris₂.map dTriFinset
       ∀ u : Fin N₂, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let d₂ := (F₂_std.filter (fun f => decide (u ∈ f))).length
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         (1 ≤ d₂ ∧
          (surf2Verts K'.n lkTris ∩ C'₂).card = d₂ + 1 ∧
          ∀ q₁ ∈ surf2Verts K'.n lkTris ∩ C'₂,
            ∀ q₂ ∈ surf2Verts K'.n lkTris ∩ C'₂,
              Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q₁ q₂) ∧
         ((∃ a : Fin C_ann.card, (a ∈ cyc_m ∨ a ∈ cyc_p) ∧
             ι_surf (Pi.single u 1) = Pi.single a 1) ∨
          (∃ a b : Fin C_ann.card, a < b ∧
             ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std ∧
             ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
             0 < ι_surf (Pi.single u 1) a ∧
             0 < ι_surf (Pi.single u 1) b ∧
             ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}))) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch _hCarr
    K' C'₂ F₁_std F₂_std u hu v d₂ lkTris
  
  rcases hPrep with ⟨hProper, _, _, hSubX0, hOri₁, hFann_iff,
    _, _, _, _, _, _, _, hh1_X0, _, hSurfCones_full, _, hTetInterEq, _⟩
  rcases hProper with ⟨_, _, _, _, _, hFC1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hEdgeInSurf, _⟩
  have hCard4 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 := hFC1.2.2.1
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  have hInj_vAnn : Function.Injective vAnn :=
    fun _ _ h => C_ann.equivFin.symm.injective (Subtype.ext h)
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hConePos : ∀ σ ∈ tris_ann,
      let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
      ∃ t_pos ∈ K₁.tets, f_σ ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ f_σ, w ∉ C_ann := by
    intro σ hσ
    let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
    have hf_Fann : f_σ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      (hFann_iff f_σ).mpr ⟨σ, hσ, rfl⟩
    have hf_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf_Fann).1
    obtain ⟨t_pos, ht_pos, hf_sub, hgt⟩ := (hSurfCones_full f_σ hf_surf).2.2
    refine ⟨t_pos, ht_pos, hf_sub, fun w hw hw_C => ?_⟩
    have hw_eq : h_1 w = c₁ := hh1_X0 w (hSubX0 hw_C)
    linarith [hgt w hw]
  have hCoarseEdge : ∀ a' b' : Fin C_ann.card, a' < b' →
      (∃ t₁ ∈ K₁.tets, vAnn a' ∈ zhTetFinset t₁ ∧ vAnn b' ∈ zhTetFinset t₁) →
      ((a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann) := by
    rintro a' b' ha'b' ⟨t₁, ht₁, hva'_t₁, hvb'_t₁⟩
    have hab_ne : a' ≠ b' := ne_of_lt ha'b'
    have hvab_ne : vAnn a' ≠ vAnn b' := fun hEq => hab_ne (hInj_vAnn hEq)
    let e₁ : Finset (Fin K₁.n) := {vAnn a', vAnn b'}
    have he₁_card : e₁.card = 2 := Finset.card_pair hvab_ne
    have he₁_X0 : e₁ ⊆ X₀_1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hSubX0 (hvAnn_mem a')
      · rw [Finset.mem_singleton.mp hx']
        exact hSubX0 (hvAnn_mem b')
    have he₁_t₁ : e₁ ⊆ zhTetFinset t₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hva'_t₁
      · rw [Finset.mem_singleton.mp hx']
        exact hvb'_t₁
    have he₁_surf : e₁ ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeInSurf e₁ he₁_card he₁_X0 ⟨t₁, ht₁, he₁_t₁⟩
    rcases Finset.mem_filter.mp he₁_surf with ⟨_, _, ⟨f₁, hf₁_surf, he₁_f₁⟩⟩
    have hf₁_raw := List.mem_filter.mp hf₁_surf
    have hf₁_X0 : f₁ ⊆ X₀_1 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf₁_raw.1)).1
    obtain ⟨t_f, ht_f, hf₁_tf⟩ := of_decide_eq_true hf₁_raw.2
    have hva'_f₁ : vAnn a' ∈ f₁ := he₁_f₁ (Finset.mem_insert_self _ _)
    have hvb'_f₁ : vAnn b' ∈ f₁ :=
      he₁_f₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne_inter : (zhTetFinset t_f ∩ C_ann).Nonempty :=
      ⟨vAnn a', Finset.mem_inter.mpr ⟨hf₁_tf hva'_f₁, hvAnn_mem a'⟩⟩
    have hinter_eq := hTetInterEq t_f ht_f hne_inter
    have hf₁_Cann : f₁ ⊆ C_ann := by
      intro w hw
      have hw_int : w ∈ zhTetFinset t_f ∩ X₀_1 := Finset.mem_inter.mpr ⟨hf₁_tf hw, hf₁_X0 hw⟩
      rw [hinter_eq] at hw_int
      exact (Finset.mem_inter.mp hw_int).2
    have hf₁_Fann : f₁ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      List.mem_filter.mpr ⟨hf₁_surf, decide_eq_true hf₁_Cann⟩
    obtain ⟨σ, hσ, hf₁_eq⟩ := (hFann_iff f₁).mp hf₁_Fann
    rw [hf₁_eq] at hva'_f₁ hvb'_f₁
    have mem3 : ∀ c : Fin C_ann.card,
        vAnn c ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) →
        c = σ.1 ∨ c = σ.2.1 ∨ c = σ.2.2 := by
      intro c hc
      rcases Finset.mem_insert.mp hc with h1 | hc1
      · exact Or.inl (hInj_vAnn h1)
      · rcases Finset.mem_insert.mp hc1 with h2 | hc2
        · exact Or.inr (Or.inl (hInj_vAnn h2))
        · exact Or.inr (Or.inr (hInj_vAnn (Finset.mem_singleton.mp hc2)))
    have ha'_3 := mem3 a' hva'_f₁
    have hb'_3 := mem3 b' hvb'_f₁
    rcases ha'_3 with rfl | rfl | rfl <;> rcases hb'_3 with h_b | h_b | h_b
    · exact absurd h_b.symm hab_ne
    · rw [h_b]; left; exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · rw [h_b]; right; exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · rw [h_b]; right; exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · exact absurd h_b.symm hab_ne
    · rw [h_b]; left; exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · rw [h_b]; left; exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · rw [h_b]; right; exact List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩
    · exact absurd h_b.symm hab_ne

  
  let lkE₂ := (F₂_std.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
  let lkV₂ := Finset.univ.filter (fun z : Fin N₂ => ∃ s ∈ lkE₂, z ∈ s)
  rcases hRef.1 with ⟨_, _, hNodup₂, hDist₂, hVerts₂, _, _, _, _, _, _, _, _, _, _, hLink₂, _⟩
  obtain ⟨hConn_lkV₂, hBdry₂, _⟩ := hLink₂ u
  obtain ⟨hDeg1_card, hDeg12⟩ := hBdry₂ hu
  have hCard3_F₂ : ∀ f ∈ F₂_std, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    obtain ⟨h12, h23, h31⟩ := hDist₂ τ hτ
    dsimp only [dTriFinset]
    have hnot1 : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin N₂)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h31.symm⟩
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair h23]
  have hd₂ : 1 ≤ d₂ := by
    have hu_verts : u ∈ surf2Verts N₂ F₂_std := by
      rw [hVerts₂]
      exact Finset.mem_univ u
    rcases Finset.mem_filter.mp hu_verts with ⟨_, f₀, hf₀, hu_f₀⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true hu_f₀⟩)
  have hlkE₂_len : lkE₂.length = d₂ := List.length_map _
  have hlkE₂_nodup : lkE₂.Nodup := by
    refine (hNodup₂.filter _).map_on ?_
    intro f₁ hf₁ f₂ hf₂ hEq
    have hu₁ : ({u} : Finset (Fin N₂)) ⊆ f₁ :=
      Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp hf₁).2)
    have hu₂ : ({u} : Finset (Fin N₂)) ⊆ f₂ :=
      Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp hf₂).2)
    calc f₁ = (f₁ \ {u}) ∪ {u} := (Finset.sdiff_union_of_subset hu₁).symm
      _ = (f₂ \ {u}) ∪ {u} := by rw [hEq]
      _ = f₂ := Finset.sdiff_union_of_subset hu₂
  have hMem_lkE₂ : ∀ s ∈ lkE₂, ∃ τ ∈ tris₂, u ∈ dTriFinset τ ∧ s = dTriFinset τ \ {u} := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hu_b⟩
    rcases List.mem_map.mp hf_mem with ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, of_decide_eq_true hu_b, rfl⟩
  have hlkE₂_card_sub : ∀ s ∈ lkE₂, s.card = 2 ∧ s ⊆ lkV₂ := by
    intro s hs
    obtain ⟨τ, hτ, hu_τ, rfl⟩ := hMem_lkE₂ s hs
    have hf_mem : dTriFinset τ ∈ F₂_std := List.mem_map.mpr ⟨τ, hτ, rfl⟩
    have hcard : (dTriFinset τ \ {u}).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu_τ),
        hCard3_F₂ _ hf_mem, Finset.card_singleton]
    refine ⟨hcard, fun z hz => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, _, hs, hz⟩
  have hMem_lkV₂ : ∀ z : Fin N₂,
      z ∈ lkV₂ ↔ (z ≠ u ∧ ∃ τ ∈ tris₂, u ∈ dTriFinset τ ∧ z ∈ dTriFinset τ) := by
    intro z
    simp only [lkV₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, hz_s⟩
      obtain ⟨τ, hτ, hu_τ, rfl⟩ := hMem_lkE₂ s hs
      rcases Finset.mem_sdiff.mp hz_s with ⟨hz_τ, hz_ne⟩
      exact ⟨Finset.mem_singleton.not.mp hz_ne, τ, hτ, hu_τ, hz_τ⟩
    · rintro ⟨hz_ne, τ, hτ, hu_τ, hz_τ⟩
      have hf_filt : dTriFinset τ ∈ F₂_std.filter (fun f => decide (u ∈ f)) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨τ, hτ, rfl⟩, decide_eq_true hu_τ⟩
      refine ⟨dTriFinset τ \ {u}, List.mem_map.mpr ⟨_, hf_filt, rfl⟩, ?_⟩
      exact Finset.mem_sdiff.mpr ⟨hz_τ, Finset.mem_singleton.not.mpr hz_ne⟩
  have hCard_lkV₂ : lkV₂.card = d₂ + 1 := by
    let S_inc : ℕ := ∑ s ∈ lkE₂.toFinset, ∑ z ∈ lkV₂, (if z ∈ s then (1 : ℕ) else 0)
    have hRow : S_inc = 2 * d₂ := by
      dsimp only [S_inc]
      have hEach : ∀ s ∈ lkE₂.toFinset,
          (∑ z ∈ lkV₂, (if z ∈ s then (1 : ℕ) else 0)) = 2 := by
        intro s hs_tf
        obtain ⟨hs_card, hs_sub⟩ := hlkE₂_card_sub s (List.mem_toFinset.mp hs_tf)
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : lkV₂.filter (fun z => z ∈ s) = s := by
          ext z
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hz => ⟨hs_sub hz, hz⟩⟩
        rw [hFiltEq, hs_card]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hlkE₂_nodup, hlkE₂_len, mul_comm]
    have hCol : S_inc + 2 = 2 * lkV₂.card := by
      have hSwap : S_inc = ∑ z ∈ lkV₂,
          (lkE₂.filter (fun s => decide (z ∈ s))).length := by
        dsimp only [S_inc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : lkE₂.toFinset.filter (fun s => z ∈ s) =
            (lkE₂.filter (fun s => decide (z ∈ s))).toFinset := by
          ext s
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [hFiltEq, List.toFinset_card_of_nodup (hlkE₂_nodup.filter _)]
      have h2_sum : (2 : ℕ) = ∑ z ∈ lkV₂,
          (if (lkE₂.filter (fun s => decide (z ∈ s))).length = 1 then (1 : ℕ) else 0) := by
        rw [Finset.sum_boole]
        norm_cast
        exact hDeg1_card.symm
      have hTwo : ∀ z ∈ lkV₂,
          (lkE₂.filter (fun s => decide (z ∈ s))).length +
            (if (lkE₂.filter (fun s => decide (z ∈ s))).length = 1 then 1 else 0) = 2 := by
        intro z hz
        have h12 : (lkE₂.filter (fun s => decide (z ∈ s))).length = 1 ∨
            (lkE₂.filter (fun s => decide (z ∈ s))).length = 2 := hDeg12 z hz
        rcases h12 with h1 | h2
        · rw [h1]; rfl
        · rw [h2]; rfl
      calc S_inc + 2
          = (∑ z ∈ lkV₂, (lkE₂.filter (fun s => decide (z ∈ s))).length) +
              (∑ z ∈ lkV₂,
                if (lkE₂.filter (fun s => decide (z ∈ s))).length = 1 then 1 else 0) := by
              rw [hSwap, ← h2_sum]
        _ = ∑ z ∈ lkV₂,
              ((lkE₂.filter (fun s => decide (z ∈ s))).length +
                if (lkE₂.filter (fun s => decide (z ∈ s))).length = 1 then 1 else 0) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ _z ∈ lkV₂, 2 := Finset.sum_congr rfl hTwo
        _ = 2 * lkV₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

  
  rcases hOri₁ with ⟨_, _, hNodup₁, hDist₁, _, _, hLen_m, hLen_p, hNod_m, hNod_p, _, _,
    hBdryDir_in, _, hBdryEdges₁_iff, _, _⟩
  rcases hRef with ⟨_, _, _, _, _, hRefCh, hRefCyc_m, hRefCyc_p⟩
  have hDich :
      (∃ a : Fin C_ann.card, (a ∈ cyc_m ∨ a ∈ cyc_p) ∧
          ι_surf (Pi.single u 1) = Pi.single a 1) ∨
      (∃ a b : Fin C_ann.card, a < b ∧
          ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std ∧
          ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) ∧
          0 < ι_surf (Pi.single u 1) a ∧
          0 < ι_surf (Pi.single u 1) b ∧
          ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) := by
    let bdryDir := cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap
    have hCycStep : ∀ (cyc : List (Fin C_ann.card)),
        3 ≤ cyc.length → cyc.Nodup → ∀ i : Fin cyc.length,
        let j := (i.val + 1) % cyc.length
        have hj : j < cyc.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        cyc[i.val]'i.isLt ≠ cyc[j]'hj ∧
        (cyc[i.val]'i.isLt, cyc[j]'hj) ∈ cut2eCycleDirEdges cyc := by
      intro cyc hlen hnod i j hj
      have hij_ne : i.val ≠ j := by
        dsimp only [j]
        by_cases hlt : i.val + 1 < cyc.length
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq : i.val + 1 = cyc.length := by have := i.isLt; omega
          rw [heq, Nat.mod_self]; omega
      refine ⟨fun hEq => hij_ne ((hnod.getElem_inj_iff).mp hEq), ?_⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hSeg : ∃ (c₀ c₁' : Fin C_ann.card) (α : ℝ) (d : Fin C_ann.card × Fin C_ann.card),
        c₀ ≠ c₁' ∧
        (c₀ ∈ cyc_m ∨ c₀ ∈ cyc_p) ∧
        (c₁' ∈ cyc_m ∨ c₁' ∈ cyc_p) ∧
        d ∈ bdryDir ∧
        ({c₀, c₁'} : Finset (Fin C_ann.card)) = {d.1, d.2} ∧
        (d = (c₀, c₁') ∨ d = (c₁', c₀)) ∧
        α ∈ Set.Icc (0 : ℝ) 1 ∧
        ι_surf (Pi.single u 1) =
          (1 - α) • Pi.single c₀ (1 : ℝ) + α • Pi.single c₁' (1 : ℝ) := by
      rcases hu with hum | hup
      · obtain ⟨i, α, hα, hu_eq, _⟩ := hRefCyc_m u hum
        obtain ⟨hc_ne, hd_mem⟩ := hCycStep cyc_m hLen_m hNod_m i
        let c₀ := cyc_m[i.val]'i.isLt
        let c₁' := cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        refine ⟨c₀, c₁', α, (c₁', c₀), hc_ne,
          Or.inl (List.getElem_mem _), Or.inl (List.getElem_mem _),
          List.mem_append_right _ (List.mem_map.mpr ⟨(c₀, c₁'), hd_mem, rfl⟩),
          Finset.pair_comm c₀ c₁', Or.inr rfl, hα, hu_eq⟩
      · obtain ⟨i, α, hα, hu_eq, _⟩ := hRefCyc_p u hup
        obtain ⟨hc_ne, hd_mem⟩ := hCycStep cyc_p hLen_p hNod_p i
        let c₀ := cyc_p[i.val]'i.isLt
        let c₁' := cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        refine ⟨c₀, c₁', α, (c₀, c₁'), hc_ne,
          Or.inr (List.getElem_mem _), Or.inr (List.getElem_mem _),
          List.mem_append_left _ hd_mem, rfl, Or.inl rfl, hα, hu_eq⟩
    obtain ⟨c₀, c₁', α, d, hc_ne, hc₀_bdry, hc₁_bdry, hd_bdry, hpair_d, hd_or,
      ⟨hα0, hα1⟩, hu_comb⟩ := hSeg
    by_cases hα_zero : α = 0
    · left
      refine ⟨c₀, hc₀_bdry, ?_⟩
      rw [hu_comb, hα_zero]
      simp
    · by_cases hα_one : α = 1
      · left
        refine ⟨c₁', hc₁_bdry, ?_⟩
        rw [hu_comb, hα_one]
        simp
      · right
        have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
        have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_one
        have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
        have hSumSingle : ∀ c : Fin C_ann.card,
            (∑ j : Fin C_ann.card, (Pi.single c (1 : ℝ) : Fin C_ann.card → ℝ) j) = 1 := by
          intro c
          rw [Finset.sum_eq_single c (fun j _ hj => Pi.single_eq_of_ne hj 1)
            (fun hc => absurd (Finset.mem_univ c) hc), Pi.single_eq_same]
        have hSingleNonneg : ∀ (c j : Fin C_ann.card),
            0 ≤ (Pi.single c (1 : ℝ) : Fin C_ann.card → ℝ) j := by
          intro c j
          by_cases hj : j = c <;> simp [hj]
        have hp_c₀ : ι_surf (Pi.single u 1) c₀ = 1 - α := by
          rw [hu_comb]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hc_ne]
        have hp_c₁ : ι_surf (Pi.single u 1) c₁' = α := by
          rw [hu_comb]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hc_ne.symm]
        have hp_carr : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {c₀, c₁'} := by
          refine ⟨?_, ?_, ?_⟩
          · intro j
            rw [hu_comb]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_nonneg (mul_nonneg (le_of_lt h1α_pos) (hSingleNonneg c₀ j))
              (mul_nonneg hα0 (hSingleNonneg c₁' j))
          · rw [hu_comb]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSumSingle]
            ring
          · intro j hj_not
            rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
            rw [hu_comb]
            simp [Pi.single_eq_of_ne hj_not.1, Pi.single_eq_of_ne hj_not.2]
        have he_bdry : ({c₀, c₁'} : Finset (Fin C_ann.card)) ∈
            surf2BdryEdges C_ann.card F₁_std :=
          (hBdryEdges₁_iff {c₀, c₁'}).mpr ⟨d, hd_bdry, hpair_d⟩
        have hd_in_comb : d ∈ combDirEdges tris_ann := (hBdryDir_in d hd_bdry).1
        have hdir_or : (c₀, c₁') ∈ combDirEdges tris_ann ∨
            (c₁', c₀) ∈ combDirEdges tris_ann := by
          rcases hd_or with rfl | rfl
          · exact Or.inl hd_in_comb
          · exact Or.inr hd_in_comb
        rcases lt_or_gt_of_ne hc_ne with hlt | hgt
        · exact ⟨c₀, c₁', hlt, he_bdry, hdir_or, hp_c₀ ▸ h1α_pos, hp_c₁ ▸ hα_pos, hp_carr⟩
        · refine ⟨c₁', c₀, hgt, ?_, hdir_or.symm, hp_c₁ ▸ hα_pos, hp_c₀ ▸ h1α_pos, ?_⟩
          · rwa [Finset.pair_comm]
          · rwa [Finset.pair_comm]

  
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  have hInj_vMap : Function.Injective vMap := Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hDisj_emb_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (y : Fin N₂),
      emb_out x ≠ vMap y := by
    intro x y hEq
    have h1 : (fc1tpzEmbOut C_ann N₂ x).val < fc1tpzNOut C_ann :=
      Fin.castAdd_lt N₂ ((fc1tpzOutFinset C_ann).equivFin
        ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩)
    have h2 : (fc1tpzVMap C_ann N₂ y).val = fc1tpzNOut C_ann + y.val := Fin.val_natAdd _ y
    have hval : (fc1tpzEmbOut C_ann N₂ x).val = (fc1tpzVMap C_ann N₂ y).val :=
      congrArg Fin.val hEq
    omega
  have hPiEq : ∀ {m : ℕ} (d₁ d₂ : DecidableEq (Fin m)) (i : Fin m) (r : ℝ),
      @Pi.single (Fin m) (fun _ => ℝ) _ d₁ i r =
        @Pi.single (Fin m) (fun _ => ℝ) _ d₂ i r := by
    intro m d₁ d₂ i r
    rcases Subsingleton.elim d₁ d₂ with rfl
    rfl
  have hInsEq : ∀ {m : ℕ} (d₁ d₂ : DecidableEq (Fin m)) (x : Fin m) (s : Finset (Fin m)),
      @insert (Fin m) (Finset (Fin m)) (@Finset.instInsert _ d₁) x s =
        @insert (Fin m) (Finset (Fin m)) (@Finset.instInsert _ d₂) x s := by
    intro m d₁ d₂ x s
    rcases Subsingleton.elim d₁ d₂ with rfl
    rfl
  have hChSpec : ∀ (a b : Fin C_ann.card),
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        ι_surf (Pi.single (ch[k]'(Nat.lt_of_succ_lt hk)) 1) b <
          ι_surf (Pi.single (ch[k + 1]'hk) 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann →
          (ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk) ∈ combDirEdges tris₂)) ∧
      (∀ y : Fin N₂, ι_surf (Pi.single y 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ y ∈ ch) := by
    intro a b hab
    dsimp only [cut2epzChCan]
    split_ifs with hEx_cl
    · obtain ⟨h2, hnod, _, _, hstep, hcarr, _⟩ := Classical.choose_spec hEx_cl
      refine ⟨h2, hnod, ?_, ?_⟩
      · simpa only [hPiEq (fun x y => Classical.propDecidable (x = y)) (instDecidableEqFin N₂)]
          using hstep
      · simpa only [hPiEq (fun x y => Classical.propDecidable (x = y)) (instDecidableEqFin N₂),
          hInsEq (fun x y => Classical.propDecidable (x = y)) (instDecidableEqFin C_ann.card)]
          using hcarr
    · exfalso
      apply hEx_cl
      simpa only [hPiEq (instDecidableEqFin N₂) (fun x y => Classical.propDecidable (x = y)),
        hPiEq (instDecidableEqFin C_ann.card) (fun x y => Classical.propDecidable (x = y)),
        hInsEq (instDecidableEqFin N₂) (fun x y => Classical.propDecidable (x = y)),
        hInsEq (instDecidableEqFin C_ann.card) (fun x y => Classical.propDecidable (x = y))]
        using hRefCh a b hab
  
  have hLiftTri : ∀ τ ∈ tris₂, u ∈ dTriFinset τ →
      ∃ g ∈ lkTris, (dTriFinset τ \ {u}).image vMap ⊆ g := by
    intro τ hτ hu_τ
    obtain ⟨σ, ⟨hσ, hτ_patch⟩, _⟩ := hPatch.1 τ hτ
    let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
    have hf_σ_img : f_σ = (dTriFinset σ).image vAnn := by
      ext w
      simp [f_σ, dTriFinset]
    have hcard_σ : (dTriFinset σ).card = 3 := by
      obtain ⟨h12, h23, h31⟩ := hDist₁ σ hσ
      dsimp only [dTriFinset]
      have hnot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin C_ann.card)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h12, h31.symm⟩
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair h23]
    have hcard_fσ : f_σ.card = 3 := by
      rw [hf_σ_img, Finset.card_image_of_injective _ hInj_vAnn, hcard_σ]
    obtain ⟨t_pos, ht_pos, hf_sub, hout_not_Cann⟩ := hConePos σ hσ
    change f_σ ⊆ zhTetFinset t_pos at hf_sub
    change ∀ w ∈ zhTetFinset t_pos \ f_σ, w ∉ C_ann at hout_not_Cann
    have hsdiff_card : (zhTetFinset t_pos \ f_σ).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hCard4 t_pos ht_pos, hcard_fσ]
    obtain ⟨w_pos, hw_pos_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_pos_sdiff : w_pos ∈ zhTetFinset t_pos \ f_σ := by
      rw [hw_pos_eq]
      exact Finset.mem_singleton_self w_pos
    have hw_pos_tpos : w_pos ∈ zhTetFinset t_pos := (Finset.mem_sdiff.mp hw_pos_sdiff).1
    have hw_pos_not_Cann : w_pos ∉ C_ann := hout_not_Cann w_pos hw_pos_sdiff
    have hin_iff : ∀ i : Fin C_ann.card, vAnn i ∈ zhTetFinset t_pos ↔ i ∈ dTriFinset σ := by
      intro i
      constructor
      · intro hi_tpos
        by_contra hi_not
        have hnot_f : vAnn i ∉ f_σ := by
          rw [hf_σ_img, Finset.mem_image]
          rintro ⟨j, hj, hEq⟩
          exact hi_not (hInj_vAnn hEq ▸ hj)
        exact hout_not_Cann (vAnn i) (Finset.mem_sdiff.mpr ⟨hi_tpos, hnot_f⟩) (hvAnn_mem i)
      · intro hi_σ
        apply hf_sub
        rw [hf_σ_img]
        exact Finset.mem_image_of_mem vAnn hi_σ
    have hout_iff : ∀ w : Fin K₁.n, (w ∈ zhTetFinset t_pos ∧ w ∉ C_ann) ↔ w = w_pos := by
      intro w
      constructor
      · rintro ⟨hw_t, hw_nc⟩
        have hw_nf : w ∉ f_σ := by
          rw [hf_σ_img, Finset.mem_image]
          rintro ⟨j, _, rfl⟩
          exact hw_nc (hvAnn_mem j)
        have hw_sd : w ∈ zhTetFinset t_pos \ f_σ := Finset.mem_sdiff.mpr ⟨hw_t, hw_nf⟩
        rw [hw_pos_eq] at hw_sd
        exact Finset.mem_singleton.mp hw_sd
      · rintro rfl
        exact ⟨hw_pos_tpos, hw_pos_not_Cann⟩
    let inC : List (Fin C_ann.card) :=
      (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t_pos) (Classical.propDecidable _))
    let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
      (List.finRange K₁.n).filterMap (fun w =>
        @dite _ (w ∈ zhTetFinset t_pos ∧ w ∉ C_ann) (Classical.propDecidable _)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
    have hinC_nodup : inC.Nodup := (List.nodup_finRange C_ann.card).filter _
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ i ∈ dTriFinset σ := by
      intro i
      simp only [inC, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hin_iff i
    have hinC_tf : inC.toFinset = dTriFinset σ := by
      ext i
      simp only [List.mem_toFinset, hinC_mem]
    have hinC_len : inC.length = 3 := by
      rw [← List.toFinset_card_of_nodup hinC_nodup, hinC_tf, hcard_σ]
    rcases hinC_eq : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
    · simp [hinC_eq] at hinC_len
    · simp [hinC_eq] at hinC_len
    · simp [hinC_eq] at hinC_len
    · let x_pos : {w : Fin K₁.n // w ∉ C_ann} := ⟨w_pos, hw_pos_not_Cann⟩
      have houtC_nodup : outC.Nodup := by
        refine (List.nodup_finRange K₁.n).filterMap ?_
        intro w₁ w₂ y hy₁ hy₂
        split_ifs at hy₁ with hw₁
        · split_ifs at hy₂ with hw₂
          · simp only [Option.mem_def, Option.some.injEq] at hy₁ hy₂
            exact (congrArg Subtype.val hy₁).trans (congrArg Subtype.val hy₂).symm
          · simp at hy₂
        · simp at hy₁
      have hx_pos_mem : x_pos ∈ outC := by
        refine List.mem_filterMap.mpr ⟨w_pos, List.mem_finRange w_pos, ?_⟩
        split_ifs with h
        · rfl
        · exact absurd ⟨hw_pos_tpos, hw_pos_not_Cann⟩ h
      have houtC_only : ∀ y ∈ outC, y = x_pos := by
        intro y hy
        rcases List.mem_filterMap.mp hy with ⟨w, _, hw_opt⟩
        split_ifs at hw_opt with hw
        rw [Option.some.injEq] at hw_opt
        rw [← hw_opt]
        exact Subtype.ext ((hout_iff w).mp hw)
      have houtC_eq : outC = [x_pos] := by
        rcases h_oc : outC with _ | ⟨y₀, _ | ⟨y₁, tl_o⟩⟩
        · rw [h_oc] at hx_pos_mem; simp at hx_pos_mem
        · rw [houtC_only y₀ (by rw [h_oc]; simp)]
        · exfalso
          have hy₀ : y₀ = x_pos := houtC_only y₀ (by rw [h_oc]; simp)
          have hy₁ : y₁ = x_pos := houtC_only y₁ (by rw [h_oc]; simp)
          rw [h_oc, List.nodup_cons] at houtC_nodup
          exact houtC_nodup.1 (by rw [hy₀, hy₁]; simp)
      have hset_i012 : ∀ (dEq : DecidableEq (Fin C_ann.card)),
          dTriFinset σ = @insert _ _ (@Finset.instInsert _ dEq) i₀
            (@insert _ _ (@Finset.instInsert _ dEq) i₁ {i₂}) := by
        intro dEq
        ext x
        rw [← hinC_mem x, hinC_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          @Finset.mem_insert _ dEq, Finset.mem_singleton]
      let posOri := zhTetHasOrientedFace t_pos (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let t'_τ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n :=
        if posOri then
          (emb_out x_pos, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        else
          (emb_out x_pos, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have ht'_emit : t'_τ ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t_pos := by
        dsimp only [cut2epzEmitTet]
        have hinC_eq' : (List.finRange C_ann.card).filter (fun i =>
            @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t_pos) (Classical.propDecidable _)) =
            [i₀, i₁, i₂] := hinC_eq
        have houtC_eq' : (List.finRange K₁.n).filterMap (fun w =>
            @dite _ (w ∈ zhTetFinset t_pos ∧ w ∉ C_ann) (Classical.propDecidable _)
              (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = [x_pos] := houtC_eq
        rw [hinC_eq', houtC_eq']
        dsimp only
        rcases hfind : tris_ann.find? (fun σ' =>
            @decide (dTriFinset σ' = _) (Classical.propDecidable _)) with _ | σ'
        · exfalso
          have hnone := List.find?_eq_none.mp hfind σ hσ
          exact hnone (@decide_eq_true _ (Classical.propDecidable _) (hset_i012 _))
        · have hσ'_mem : σ' ∈ tris_ann := List.mem_of_find?_eq_some hfind
          have hσ'_eq_set : dTriFinset σ' = dTriFinset σ := by
            have hpred := List.find?_some hfind
            have hs := @of_decide_eq_true _ (Classical.propDecidable _) hpred
            exact hs.trans (hset_i012 _).symm
          have hAnn_nodup : tris_ann.Nodup := List.Nodup.of_map dTriFinset hNodup₁
          have hσ'_eq : σ' = σ :=
            (List.nodup_map_iff_inj_on hAnn_nodup).mp hNodup₁ σ' hσ'_mem σ hσ hσ'_eq_set
          rw [hσ'_eq]
          refine List.mem_map.mpr ⟨τ, hτ_patch, ?_⟩
          dsimp only [t'_τ, posOri, emb_out, vMap, vAnn]
          split_ifs <;> rfl
      have ht'_K' : t'_τ ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨t_pos, ht_pos, ht'_emit⟩
      have htet_τ : ∀ y : Fin N₂, y ∈ dTriFinset τ → vMap y ∈ zhTetFinset t'_τ := by
        intro y hy
        dsimp only [dTriFinset] at hy
        dsimp only [t'_τ]
        split_ifs <;>
        · dsimp only [zhTetFinset]
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · simp
          · rcases Finset.mem_insert.mp hy2 with rfl | hy3
            · simp
            · rw [Finset.mem_singleton.mp hy3]; simp
      have hv_in_t' : v ∈ zhTetFinset t'_τ := htet_τ u hu_τ
      refine ⟨zhTetFinset t'_τ \ {v},
        List.mem_map.mpr ⟨t'_τ, List.mem_filter.mpr ⟨ht'_K', decide_eq_true hv_in_t'⟩, rfl⟩, ?_⟩
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨y, hy_sd, rfl⟩
      rcases Finset.mem_sdiff.mp hy_sd with ⟨hy_τ, hy_ne⟩
      refine Finset.mem_sdiff.mpr ⟨htet_τ y hy_τ, ?_⟩
      rw [Finset.mem_singleton]
      intro hEq
      exact Finset.mem_singleton.not.mp hy_ne (hInj_vMap hEq)
    · simp [hinC_eq] at hinC_len

  
  have hConvVert : ∀ z : Fin N₂, vMap z ∈ surf2Verts K'.n lkTris →
      z ≠ u ∧ ∃ τ ∈ tris₂, u ∈ dTriFinset τ ∧ z ∈ dTriFinset τ := by
    intro z hz_lk
    rcases Finset.mem_filter.mp hz_lk with ⟨_, g, hg_lk, hz_g⟩
    rcases List.mem_map.mp hg_lk with ⟨t', ht'_filt, rfl⟩
    rcases List.mem_filter.mp ht'_filt with ⟨ht'_K', hv_b⟩
    have hv_t' : vMap u ∈ zhTetFinset t' := of_decide_eq_true hv_b
    rcases Finset.mem_sdiff.mp hz_g with ⟨hz_t', hz_ne_v⟩
    have hzu_ne : z ≠ u := fun hEq => Finset.mem_singleton.not.mp hz_ne_v (congrArg vMap hEq)
    refine ⟨hzu_ne, ?_⟩
    rcases List.mem_flatMap.mp ht'_K' with ⟨t₁, ht₁, ht'_emit_raw⟩
    let t'₀ : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
        Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) := t'
    have ht'_emit : t'₀ ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ := ht'_emit_raw
    have hv_t'₀ : fc1tpzVMap C_ann N₂ u ∈ zhTetFinset t'₀ := hv_t'
    have hz_t'₀ : fc1tpzVMap C_ann N₂ z ∈ zhTetFinset t'₀ := hz_t'
    let inC : List (Fin C_ann.card) :=
      (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))
    have hMapV_inC : ∀ (w : Fin K₁.n) (y : Fin N₂),
        w ∈ zhTetFinset t₁ →
        fc1tpzMapVOpt C_ann N₂ ι_surf w = some (fc1tpzVMap C_ann N₂ y) →
        ∃ hw : w ∈ C_ann, C_ann.equivFin ⟨w, hw⟩ ∈ inC := by
      intro w y hw_t₁ hopt
      dsimp only [fc1tpzMapVOpt] at hopt
      split_ifs at hopt with hw
      · refine ⟨hw, List.mem_filter.mpr ⟨List.mem_finRange _,
          @decide_eq_true _ (Classical.propDecidable _) ?_⟩⟩
        simp only [Equiv.symm_apply_apply]
        exact hw_t₁
      · exact absurd (Option.some.inj hopt) (hDisj_emb_vMap ⟨w, hw⟩ y)
    have hFourSlot : ∀ {q₀ q₁ q₂ q₃ : Fin (fc1tpzNOut C_ann + N₂)},
        fc1tpzMapVOpt C_ann N₂ ι_surf t₁.1 = some q₀ →
        fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.1 = some q₁ →
        fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.1 = some q₂ →
        fc1tpzMapVOpt C_ann N₂ ι_surf t₁.2.2.2 = some q₃ →
        ∀ y : Fin N₂, fc1tpzVMap C_ann N₂ y ∈ ({q₀, q₁, q₂, q₃} : Finset _) →
        ∃ w ∈ zhTetFinset t₁, fc1tpzMapVOpt C_ann N₂ ι_surf w = some (fc1tpzVMap C_ann N₂ y) := by
      intro q₀ q₁ q₂ q₃ h0 h1 h2 h3 y hy
      rcases Finset.mem_insert.mp hy with hEq | hy1
      · exact ⟨t₁.1, by simp [zhTetFinset], hEq ▸ h0⟩
      · rcases Finset.mem_insert.mp hy1 with hEq | hy2
        · exact ⟨t₁.2.1, by simp [zhTetFinset], hEq ▸ h1⟩
        · rcases Finset.mem_insert.mp hy2 with hEq | hy3
          · exact ⟨t₁.2.2.1, by simp [zhTetFinset], hEq ▸ h2⟩
          · rw [Finset.mem_singleton] at hy3
            exact ⟨t₁.2.2.2, by simp [zhTetFinset], hy3 ▸ h3⟩
    dsimp only [cut2epzEmitTet] at ht'_emit
    have hinC_pw : inC.Pairwise (· < ·) := (List.pairwise_lt_finRange C_ann.card).filter _
    have hinC_sub : ∀ i ∈ inC, vAnn i ∈ zhTetFinset t₁ := by
      intro i hi
      have hpred : @decide (vAnn i ∈ zhTetFinset t₁) (Classical.propDecidable _) = true :=
        (List.mem_filter.mp hi).2
      exact @of_decide_eq_true _ (Classical.propDecidable _) hpred
    split at ht'_emit
    · 
      rename_i x₀ x₁ x₂ x₃ hinC_nil _
      have hinC_nil' : inC = [] := hinC_nil
      split at ht'_emit
      · rename_i q₀ q₁ q₂ q₃ h0 h1 h2 h3
        rw [List.mem_singleton] at ht'_emit
        rw [ht'_emit] at hv_t'₀
        obtain ⟨w_u, hw_u_t₁, hw_u_opt⟩ := hFourSlot h0 h1 h2 h3 u hv_t'₀
        obtain ⟨hw_u_C, hmem_inC⟩ := hMapV_inC w_u u hw_u_t₁ hw_u_opt
        rw [hinC_nil'] at hmem_inC
        simp at hmem_inC
      · simp at ht'_emit
    · 
      rename_i a₀ x₀ x₁ x₂ hinC_one _
      have hinC_one' : inC = [a₀] := hinC_one
      split at ht'_emit
      · rename_i q₀ q₁ q₂ q₃ h0 h1 h2 h3
        rw [List.mem_singleton] at ht'_emit
        rw [ht'_emit] at hv_t'₀ hz_t'₀
        obtain ⟨w_u, hw_u_t₁, hw_u_opt⟩ := hFourSlot h0 h1 h2 h3 u hv_t'₀
        obtain ⟨w_z, hw_z_t₁, hw_z_opt⟩ := hFourSlot h0 h1 h2 h3 z hz_t'₀
        obtain ⟨hw_u_C, hu_inC⟩ := hMapV_inC w_u u hw_u_t₁ hw_u_opt
        obtain ⟨hw_z_C, hz_inC⟩ := hMapV_inC w_z z hw_z_t₁ hw_z_opt
        rw [hinC_one', List.mem_singleton] at hu_inC hz_inC
        have hwu_eq : w_u = vAnn a₀ := by
          rw [← hu_inC]; simp [vAnn]
        have hwz_eq : w_z = vAnn a₀ := by
          rw [← hz_inC]; simp [vAnn]
        rw [hwu_eq] at hw_u_opt
        rw [hwz_eq, hw_u_opt, Option.some.injEq] at hw_z_opt
        exact absurd (hInj_vMap hw_z_opt).symm hzu_ne
      · simp at ht'_emit
    · 
      rename_i a' b' x_a x_b hinC_two _
      have hinC_two' : inC = [a', b'] := hinC_two
      have ha'b' : a' < b' := by
        rw [hinC_two', List.pairwise_cons] at hinC_pw
        exact hinC_pw.1 b' (by simp)
      have hva' : vAnn a' ∈ zhTetFinset t₁ := hinC_sub a' (by rw [hinC_two']; simp)
      have hvb' : vAnn b' ∈ zhTetFinset t₁ := hinC_sub b' (by rw [hinC_two']; simp)
      have hab_dir : (a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann :=
        hCoarseEdge a' b' ha'b' ⟨t₁, ht₁, hva', hvb'⟩
      rcases List.mem_map.mp ht'_emit with ⟨k, _, hk_eq⟩
      rw [← hk_eq] at hv_t'₀ hz_t'₀
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      have hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
      have hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
      let u₀ := ch[k.val]'hk0
      let u₁ := ch[k.val + 1]'hk1
      have hmem_pair : ∀ {x₀' x₁' : {w : Fin K₁.n // w ∉ C_ann}} (y : Fin N₂),
          fc1tpzVMap C_ann N₂ y ∈
            zhTetFinset (fc1tpzEmbOut C_ann N₂ x₀', fc1tpzEmbOut C_ann N₂ x₁',
              fc1tpzVMap C_ann N₂ u₀, fc1tpzVMap C_ann N₂ u₁) →
          y = u₀ ∨ y = u₁ := by
        intro x₀' x₁' y hy
        dsimp only [zhTetFinset] at hy
        rcases Finset.mem_insert.mp hy with hEq | hy1
        · exact absurd hEq.symm (hDisj_emb_vMap x₀' y)
        · rcases Finset.mem_insert.mp hy1 with hEq | hy2
          · exact absurd hEq.symm (hDisj_emb_vMap x₁' y)
          · rcases Finset.mem_insert.mp hy2 with hEq | hy3
            · exact Or.inl (hInj_vMap hEq)
            · exact Or.inr (hInj_vMap (Finset.mem_singleton.mp hy3))
      have hu_01 : u = u₀ ∨ u = u₁ := hmem_pair u hv_t'₀
      have hz_01 : z = u₀ ∨ z = u₁ := hmem_pair z hz_t'₀
      have hDirEdge₂ : (u₀, u₁) ∈ combDirEdges tris₂ ∨ (u₁, u₀) ∈ combDirEdges tris₂ := by
        obtain ⟨hch2, hch_nod, hch_step, hch_carr⟩ := hChSpec a' b' hab_dir
        rcases hab_dir with hab_fwd | hab_rev
        · exact Or.inl ((hch_step k.val hk1).2 hab_fwd)
        · let ch_rev := cut2epzChCan tris_ann tris₂ ι_surf b' a'
          obtain ⟨hrev2, hrev_nod, hrev_step, hrev_carr⟩ := hChSpec b' a' (Or.inl hab_rev)
          have hrev_eq : ch_rev = ch.reverse :=
            (hPatch.2.2.1 a' b' (Or.inr hab_rev) ch hch2 hch_nod hch_step hch_carr).1
              ch_rev hrev2 hrev_nod (fun r hr => (hrev_step r hr).1) hrev_carr
          have hGetEq : ∀ {l₁ l₂ : List (Fin N₂)} (hl : l₁ = l₂) (idx : ℕ)
              (hidx : idx < l₁.length), l₁[idx]'hidx = l₂[idx]'(hl ▸ hidx) := by
            rintro l₁ _ rfl idx hidx; rfl
          have hlen_rev : ch_rev.length = ch.length := by
            rw [hrev_eq, List.length_reverse]
          let r : ℕ := ch.length - 2 - k.val
          have hr1 : r + 1 < ch_rev.length := by
            rw [hlen_rev]; dsimp only [r]; omega
          have hstep_r : (ch_rev[r]'(Nat.lt_of_succ_lt hr1), ch_rev[r + 1]'hr1) ∈
              combDirEdges tris₂ :=
            (hrev_step r hr1).2 hab_rev
          have hr_eq0 : ch_rev[r]'(Nat.lt_of_succ_lt hr1) = u₁ := by
            rw [hGetEq hrev_eq, List.getElem_reverse]
            dsimp only [u₁]
            congr 1
            dsimp only [r]; omega
          have hr_eq1 : ch_rev[r + 1]'hr1 = u₀ := by
            rw [hGetEq hrev_eq, List.getElem_reverse]
            dsimp only [u₀]
            congr 1
            dsimp only [r]; omega
          rw [hr_eq0, hr_eq1] at hstep_r
          exact Or.inr hstep_r
      have hFromDir : ∀ x y : Fin N₂, (x, y) ∈ combDirEdges tris₂ →
          ∃ τ ∈ tris₂, x ∈ dTriFinset τ ∧ y ∈ dTriFinset τ := by
        intro x y hxy
        rcases List.mem_flatMap.mp hxy with ⟨τ, hτ, hmem3⟩
        refine ⟨τ, hτ, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem3
        dsimp only [dTriFinset]
        rcases hmem3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      obtain ⟨τ, hτ, hu₀_τ, hu₁_τ⟩ :=
        hDirEdge₂.elim (hFromDir u₀ u₁) (fun h => by
          obtain ⟨τ, hτ, h1, h0⟩ := hFromDir u₁ u₀ h
          exact ⟨τ, hτ, h0, h1⟩)
      refine ⟨τ, hτ, ?_, ?_⟩
      · rcases hu_01 with rfl | rfl <;> assumption
      · rcases hz_01 with rfl | rfl <;> assumption
    · 
      rename_i i₀ i₁ i₂ w _ _
      split at ht'_emit
      · rename_i σ _
        rcases List.mem_map.mp ht'_emit with ⟨τ, hτ_patch, ht'_eq⟩
        have hτ : τ ∈ tris₂ := (List.mem_filter.mp hτ_patch).1
        rw [← ht'_eq] at hv_t'₀ hz_t'₀
        have hmem_tri : ∀ y : Fin N₂,
            fc1tpzVMap C_ann N₂ y ∈ zhTetFinset
              (@ite _ (zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2) = true)
                (Classical.propDecidable _)
                (fc1tpzEmbOut C_ann N₂ w, fc1tpzVMap C_ann N₂ τ.1,
                 fc1tpzVMap C_ann N₂ τ.2.1, fc1tpzVMap C_ann N₂ τ.2.2)
                (fc1tpzEmbOut C_ann N₂ w, fc1tpzVMap C_ann N₂ τ.1,
                 fc1tpzVMap C_ann N₂ τ.2.2, fc1tpzVMap C_ann N₂ τ.2.1)) →
            y ∈ dTriFinset τ := by
          intro y hy
          split_ifs at hy <;>
          · dsimp only [zhTetFinset] at hy
            dsimp only [dTriFinset]
            rcases Finset.mem_insert.mp hy with hEq | hy1
            · exact absurd hEq.symm (hDisj_emb_vMap w y)
            · rcases Finset.mem_insert.mp hy1 with hEq | hy2
              · rw [hInj_vMap hEq]; simp
              · rcases Finset.mem_insert.mp hy2 with hEq | hy3
                · rw [hInj_vMap hEq]; simp
                · rw [hInj_vMap (Finset.mem_singleton.mp hy3)]; simp
        exact ⟨τ, hτ, hmem_tri u hv_t'₀, hmem_tri z hz_t'₀⟩
      · simp at ht'_emit
    · 
      simp at ht'_emit

  
  have hEqSet : surf2Verts K'.n lkTris ∩ C'₂ = lkV₂.image vMap := by
    ext q
    rw [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨hq_lk, hq_C2⟩
      rcases Finset.mem_image.mp hq_C2 with ⟨z, _, rfl⟩
      exact ⟨z, (hMem_lkV₂ z).mpr (hConvVert z hq_lk), rfl⟩
    · rintro ⟨z, hz_lkV₂, rfl⟩
      obtain ⟨hz_ne, τ, hτ, hu_τ, hz_τ⟩ := (hMem_lkV₂ z).mp hz_lkV₂
      obtain ⟨g, hg_lk, hg_sub⟩ := hLiftTri τ hτ hu_τ
      have hz_sd : z ∈ dTriFinset τ \ {u} :=
        Finset.mem_sdiff.mpr ⟨hz_τ, Finset.mem_singleton.not.mpr hz_ne⟩
      have hvz_g : vMap z ∈ g := hg_sub (Finset.mem_image_of_mem vMap hz_sd)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hvz_g⟩,
        Finset.mem_image_of_mem vMap (Finset.mem_univ z)⟩
  have hEqCard : (surf2Verts K'.n lkTris ∩ C'₂).card = d₂ + 1 := by
    rw [hEqSet, Finset.card_image_of_injective lkV₂ hInj_vMap, hCard_lkV₂]
  have hEqConn : ∀ q₁ ∈ surf2Verts K'.n lkTris ∩ C'₂,
      ∀ q₂ ∈ surf2Verts K'.n lkTris ∩ C'₂,
        Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q₁ q₂ := by
    let R₂ : Fin N₂ → Fin N₂ → Prop := fun x y => ∃ s ∈ lkE₂, x ∈ s ∧ y ∈ s
    let R_lk : Fin K'.n → Fin K'.n → Prop := fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g
    have hStepLift : ∀ x y : Fin N₂, R₂ x y → R_lk (vMap x) (vMap y) := by
      rintro x y ⟨s, hs, hx_s, hy_s⟩
      obtain ⟨τ, hτ, hu_τ, rfl⟩ := hMem_lkE₂ s hs
      obtain ⟨g, hg_lk, hg_sub⟩ := hLiftTri τ hτ hu_τ
      exact ⟨g, hg_lk,
        hg_sub (Finset.mem_image_of_mem vMap hx_s),
        hg_sub (Finset.mem_image_of_mem vMap hy_s)⟩
    intro q₁ hq₁ q₂ hq₂
    rw [hEqSet] at hq₁ hq₂
    rcases Finset.mem_image.mp hq₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨z₂, hz₂, rfl⟩
    have hPath₂ : Relation.ReflTransGen R₂ z₁ z₂ := hConn_lkV₂.2 z₁ hz₁ z₂ hz₂
    clear hq₁ hq₂ hz₁ hz₂
    induction hPath₂ with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih => exact Relation.ReflTransGen.tail ih (hStepLift a b hab)
  exact ⟨⟨hd₂, hEqCard, hEqConn⟩, hDich⟩


theorem cut2epzlb_chain_int_stratum : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
       let F₁_std := tris_ann.map dTriFinset
       let F₂_std := tris₂.map dTriFinset
       let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
       ∀ (u : Fin N₂) (a b : Fin C_ann.card),
         a < b →
         ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std →
         ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
         0 < ι_surf (Pi.single u 1) a →
         0 < ι_surf (Pi.single u 1) b →
         ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let d₂ := (F₂_std.filter (fun f => decide (u ∈ f))).length
         let m_E := (K₁.tets.filter (fun t₁ =>
           decide (({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).length
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         2 ≤ m_E ∧
         (surf2Verts K'.n lkTris \ C'₂).card = m_E ∧
         (∀ q ∈ surf2Verts K'.n lkTris \ C'₂,
           ∃ q' ∈ surf2Verts K'.n lkTris ∩ C'₂,
             Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q') ∧
         lkTris.length = 2 * d₂ + 2 * (m_E - 2) ∧
         (surf2BdryEdges K'.n lkTris).card = 4 ∧
         (∀ q₁ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₁ ∈ e) →
           ∀ q₂ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₂ ∈ e) →
             Relation.ReflTransGen
               (fun x y => ∃ e ∈ surf2BdryEdges K'.n lkTris, x ∈ e ∧ y ∈ e) q₁ q₂)) :=
by
  
  
  
  have hS3 :
      ∀ {N₁ : ℕ} (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
        (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
        (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ)) (pFund : Fin N₂ → ℝ × ℝ),
        IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
        IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
          N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
        IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
        ∀ (u : Fin N₂) (a b : Fin N₁) (σ : CombTri N₁),
          a < b →
          σ ∈ tris_ann →
          ({a, b} : Finset (Fin N₁)) ⊆ dTriFinset σ →
          (∀ σ' ∈ tris_ann, ({a, b} : Finset (Fin N₁)) ⊆ dTriFinset σ' → σ' = σ) →
          ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
          0 < ι_surf (Pi.single u 1) a →
          0 < ι_surf (Pi.single u 1) b →
          ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a, b} →
          let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
          let F₂_std := tris₂.map dTriFinset
          let d₂ := (F₂_std.filter (fun f => decide (u ∈ f))).length
          ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length = d₂ ∧
          (∃ k₀ : ℕ,
            0 < k₀ ∧
            k₀ + 1 < ch.length ∧
            ch.Nodup ∧
            (∀ hk₀ : k₀ < ch.length, ch[k₀]'hk₀ = u) ∧
            (∀ hk1 : k₀ + 1 < ch.length,
              ∃ τ₀ ∈ cut2epPatchTris σ tris₂ ι_surf,
                ({u, ch[k₀ + 1]'hk1} : Finset (Fin N₂)) ⊆ dTriFinset τ₀)) ∧
          (∀ a' b' : Fin N₁, a' < b' →
            ∀ k : ℕ, ∀ hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a' b').length,
              let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
              (u = ch'[k]'(Nat.lt_of_succ_lt hk) ∨ u = ch'[k + 1]'hk) →
              a' = a ∧ b' = b) := by
    intro N₁ tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
      _hAnn hRef hPatch u a b σ hab_lt hσ_mem hab_σ hσ_uniq hab_dir ha_pos hb_pos hu_carr
      ch F₂_std d₂
    have hDec1 : (fun i j : Fin N₁ => Classical.propDecidable (i = j)) = instDecidableEqFin N₁ :=
      Subsingleton.elim _ _
    have hDec2 : (fun i j : Fin N₂ => Classical.propDecidable (i = j)) = instDecidableEqFin N₂ :=
      Subsingleton.elim _ _
    have hPatch_mem_iff : ∀ (σ' : CombTri N₁) (τ : CombTri N₂),
        τ ∈ cut2epPatchTris σ' tris₂ ι_surf ↔
          (τ ∈ tris₂ ∧ ∀ z ∈ dTriFinset τ, ι_surf (Pi.single z 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ')) := by
      intro σ' τ
      unfold cut2epPatchTris
      rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _), hDec2]
    have hPatchDeg :
        ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length = d₂ := by
      have hd₂_eq : d₂ = (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
        dsimp only [d₂, F₂_std]
        rw [List.filter_map, List.length_map]
        rfl
      rw [hd₂_eq]
      unfold cut2epPatchTris
      rw [List.filter_filter]
      congr 1
      refine List.filter_congr fun τ hτ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [hDec2]
      constructor
      · exact fun h => h.1
      · intro hu_τ
        refine ⟨hu_τ, ?_⟩
        obtain ⟨σ', ⟨hσ'_mem, hτ_σ'⟩, _⟩ := hPatch.1 τ hτ
        have hτ_props := (hPatch_mem_iff σ' τ).mp hτ_σ'
        have hu_σ' : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ') :=
          hτ_props.2 u hu_τ
        have ha_σ' : a ∈ dTriFinset σ' := by
          by_contra hna
          have h0 := hu_σ'.2.2 a hna
          linarith
        have hb_σ' : b ∈ dTriFinset σ' := by
          by_contra hnb
          have h0 := hu_σ'.2.2 b hnb
          linarith
        have hab_σ' : ({a, b} : Finset (Fin N₁)) ⊆ dTriFinset σ' := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha_σ'
          · rw [Finset.mem_singleton.mp hx']
            exact hb_σ'
        have hEq_σ : σ' = σ := hσ_uniq σ' hσ'_mem hab_σ'
        rw [← hEq_σ]
        exact hτ_props.2
    have hChCan_props : ∀ x y : Fin N₁,
        ((x, y) ∈ combDirEdges tris_ann ∨ (y, x) ∈ combDirEdges tris_ann) →
        let c_xy := cut2epzChCan tris_ann tris₂ ι_surf x y
        2 ≤ c_xy.length ∧
        c_xy.Nodup ∧
        (∀ h0 : 0 < c_xy.length, ι_surf (Pi.single (c_xy[0]'h0) 1) = Pi.single x 1) ∧
        (∀ hL : c_xy.length - 1 < c_xy.length,
          ι_surf (Pi.single (c_xy[c_xy.length - 1]'hL) 1) = Pi.single y 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < c_xy.length,
          ι_surf (Pi.single (c_xy[k]'(Nat.lt_of_succ_lt hk)) 1) y <
            ι_surf (Pi.single (c_xy[k + 1]'hk) 1) y ∧
          ((x, y) ∈ combDirEdges tris_ann →
            (c_xy[k]'(Nat.lt_of_succ_lt hk), c_xy[k + 1]'hk) ∈ combDirEdges tris₂)) ∧
        (∀ z : Fin N₂, ι_surf (Pi.single z 1) ∈ zhSimplexCarrier N₁ {x, y} ↔ z ∈ c_xy) := by
      intro x y hxy_dir
      have hEx_std := hRef.2.2.2.2.2.1 x y hxy_dir
      dsimp only at hEx_std
      dsimp only [cut2epzChCan]
      rw [hDec1, hDec2]
      rw [dif_pos hEx_std]
      have hSpec := Classical.choose_spec hEx_std
      exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2.1⟩
    obtain ⟨hch_len2, hch_nodup, hch_0, hch_last, hch_mono, hch_mem⟩ :=
      hChCan_props a b hab_dir
    have hu_in_ch : u ∈ ch := (hch_mem u).mp hu_carr
    obtain ⟨k₀, hk₀_in, hk₀_eq⟩ := List.mem_iff_getElem.mp hu_in_ch
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hk₀_pos : 0 < k₀ := by
      by_contra hk0_le
      have hk0_z : k₀ = 0 := by omega
      subst hk0_z
      have h0_lt : 0 < ch.length := hk₀_in
      have hEnd := hch_0 h0_lt
      rw [hk₀_eq] at hEnd
      have hb0 : ι_surf (Pi.single u 1) b = 0 := by
        rw [hEnd, Pi.single_eq_of_ne hab_ne.symm]
      linarith
    have hk₀_lt1 : k₀ + 1 < ch.length := by
      by_contra hk_ge
      have hk_last : k₀ = ch.length - 1 := by omega
      have hL_lt : ch.length - 1 < ch.length := by omega
      have hEnd := hch_last hL_lt
      have hk_eq_u : ch[ch.length - 1]'hL_lt = u := by
        simp only [← hk_last]
        exact hk₀_eq
      rw [hk_eq_u] at hEnd
      have ha0 : ι_surf (Pi.single u 1) a = 0 := by
        rw [hEnd, Pi.single_eq_of_ne hab_ne]
      linarith
    have hDir_or_rev :
        (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
        (b, a) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
      have ha_in : a ∈ dTriFinset σ := hab_σ (Finset.mem_insert_self a {b})
      have hb_in : b ∈ dTriFinset σ :=
        hab_σ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b)))
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
      rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
      · exact absurd rfl hab_ne
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact absurd rfl hab_ne
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact absurd rfl hab_ne
    have hHub : ∀ hk1 : k₀ + 1 < ch.length,
        ∃ τ₀ ∈ cut2epPatchTris σ tris₂ ι_surf,
          ({u, ch[k₀ + 1]'hk1} : Finset (Fin N₂)) ⊆ dTriFinset τ₀ := by
      intro hk1
      rcases hDir_or_rev with hFwd | hRev
      · have hab_in_dir : (a, b) ∈ combDirEdges tris_ann :=
          List.mem_flatMap.mpr ⟨σ, hσ_mem, hFwd⟩
        have hPatchChain :=
          ((hPatch.2.2.1 a b hab_dir ch hch_len2 hch_nodup hch_mono hch_mem).2 hab_in_dir σ hσ_mem hFwd).1
            k₀ hk1
        obtain ⟨τ₀, ⟨hτ₀_mem, hτ₀_sub, _⟩, _⟩ := hPatchChain
        refine ⟨τ₀, hτ₀_mem, ?_⟩
        simpa only [hk₀_eq] using hτ₀_sub
      · have hba_in_dir : (b, a) ∈ combDirEdges tris_ann :=
          List.mem_flatMap.mpr ⟨σ, hσ_mem, hRev⟩
        let ch_rev := cut2epzChCan tris_ann tris₂ ι_surf b a
        obtain ⟨hrev_len2, hrev_nodup, _, _, hrev_mono, hrev_mem⟩ :=
          hChCan_props b a (Or.inl hba_in_dir)
        have hEq_rev : ch_rev = ch.reverse :=
          (hPatch.2.2.1 a b hab_dir ch hch_len2 hch_nodup hch_mono hch_mem).1
            ch_rev hrev_len2 hrev_nodup (fun k hk => (hrev_mono k hk).1) hrev_mem
        have hlen_rev : ch_rev.length = ch.length := by
          rw [hEq_rev, List.length_reverse]
        let k_rev : ℕ := ch.length - 2 - k₀
        have hk_rev_lt : k_rev + 1 < ch_rev.length := by
          rw [hlen_rev]
          omega
        have hPatchChain_rev :=
          ((hPatch.2.2.1 b a (Or.inl hba_in_dir) ch_rev hrev_len2 hrev_nodup hrev_mono hrev_mem).2
            hba_in_dir σ hσ_mem hRev).1 k_rev hk_rev_lt
        obtain ⟨τ₀, ⟨hτ₀_mem, hτ₀_sub, _⟩, _⟩ := hPatchChain_rev
        have hget0 : ch_rev[k_rev]'(Nat.lt_of_succ_lt hk_rev_lt) = ch[k₀ + 1]'hk1 := by
          simp only [hEq_rev, List.getElem_reverse]
          congr 1
          dsimp only [k_rev]
          omega
        have hget1 : ch_rev[k_rev + 1]'hk_rev_lt = u := by
          have htmp : ch_rev[k_rev + 1]'hk_rev_lt = ch[k₀]'hk₀_in := by
            simp only [hEq_rev, List.getElem_reverse]
            congr 1
            dsimp only [k_rev]
            omega
          exact htmp.trans hk₀_eq
        rw [hget0, hget1, Finset.pair_comm] at hτ₀_sub
        exact ⟨τ₀, hτ₀_mem, hτ₀_sub⟩
    have hPin : ∀ a' b' : Fin N₁, a' < b' →
        ∀ k : ℕ, ∀ hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a' b').length,
          let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
          (u = ch'[k]'(Nat.lt_of_succ_lt hk) ∨ u = ch'[k + 1]'hk) →
          a' = a ∧ b' = b := by
      intro a' b' hab'_lt k hk ch' hu_end
      have hlen_pos : 0 < ch'.length := by
        dsimp only [ch']
        omega
      have hu_mem_ch' : u ∈ ch' := by
        rcases hu_end with rfl | rfl
        · exact List.getElem_mem (Nat.lt_of_succ_lt hk)
        · exact List.getElem_mem hk
      have hu_carr' : ι_surf (Pi.single u 1) ∈ zhSimplexCarrier N₁ {a', b'} := by
        dsimp only [ch', cut2epzChCan] at hlen_pos hu_mem_ch'
        rw [hDec1, hDec2] at hlen_pos hu_mem_ch'
        split_ifs at hlen_pos hu_mem_ch' with hEx'
        · have hSpec' := Classical.choose_spec hEx'
          exact (hSpec'.2.2.2.2.2.1 u).mpr hu_mem_ch'
        · simp at hlen_pos
      have ha_in' : a ∈ ({a', b'} : Finset (Fin N₁)) := by
        by_contra hna
        have h0 := hu_carr'.2.2 a hna
        linarith
      have hb_in' : b ∈ ({a', b'} : Finset (Fin N₁)) := by
        by_contra hnb
        have h0 := hu_carr'.2.2 b hnb
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in' hb_in'
      rcases ha_in' with rfl | rfl <;> rcases hb_in' with rfl | rfl
      · exact absurd rfl (ne_of_lt hab_lt)
      · exact ⟨rfl, rfl⟩
      · exact absurd (lt_trans hab_lt hab'_lt) (lt_irrefl a)
      · exact absurd rfl (ne_of_lt hab_lt)
    exact ⟨hPatchDeg, ⟨k₀, hk₀_pos, hk₀_lt1, hch_nodup, fun _ => hk₀_eq, hHub⟩, hPin⟩
  
  
  
  have hS5 :
      ∀ (K₁ : ZHCombMan3) (C_ann : Finset (Fin K₁.n))
        (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
        (cyc₂_m cyc₂_p : List (Fin N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)),
        IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
        (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
         let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
         ∀ (u : Fin N₂) (a b : Fin C_ann.card) (w₁ w₂ : Fin K₁.n) (k₀ : ℕ),
           a < b →
           0 < ι_surf (Pi.single u 1) a →
           0 < ι_surf (Pi.single u 1) b →
           w₁ ∉ C_ann →
           w₂ ∉ C_ann →
           w₁ ≠ w₂ →
           (∀ w : Fin K₁.n, (w ∉ C_ann ∧ K₁.isBdryFace {w, vAnn a, vAnn b}) ↔ (w = w₁ ∨ w = w₂)) →
           let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
           0 < k₀ →
           k₀ + 1 < ch.length →
           ch.Nodup →
           (∀ hk₀ : k₀ < ch.length, ch[k₀]'hk₀ = u) →
           (∀ a' b' : Fin C_ann.card, a' < b' →
             ∀ k : ℕ, ∀ hk : k + 1 < (cut2epzChCan tris_ann tris₂ ι_surf a' b').length,
               let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
               (u = ch'[k]'(Nat.lt_of_succ_lt hk) ∨ u = ch'[k + 1]'hk) →
               a' = a ∧ b' = b) →
           let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
           let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
             (fun t' => zhTetFinset t' \ {v})
           (surf2BdryEdges K'.n lkTris).card = 4 ∧
           (∀ q₁ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₁ ∈ e) →
             ∀ q₂ : Fin K'.n, (∃ e ∈ surf2BdryEdges K'.n lkTris, q₂ ∈ e) →
               Relation.ReflTransGen
                 (fun x y => ∃ e ∈ surf2BdryEdges K'.n lkTris, x ∈ e ∧ y ∈ e) q₁ q₂)) := by
    intro K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf hBase
    have hBdry_iff := hBase.2.2.2.2.2.2.1
    dsimp only [IsCut2EPZBaseComplexSpec, cut2epzMan] at hBdry_iff ⊢
    intro u a b w₁ w₂ k₀ hab_lt ha_pos hb_pos hw₁_out hw₂_out hw_ne hBdryW_iff
      hk₀_pos hk₀_lt hch_nodup hch_u hPin
    let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    change k₀ + 1 < ch.length at hk₀_lt
    let vMap := fc1tpzVMap C_ann N₂
    let emb_out := fc1tpzEmbOut C_ann N₂
    let v := vMap u
    let lkTris := ((K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf)).filter
      (fun t' => decide (v ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v})
    have hlk_not_v : ∀ g ∈ lkTris, v ∉ g := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨t', _, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false, not_false_eq_true]
    have hMult_eq : ∀ e : Finset (Fin (fc1tpzNOut C_ann + N₂)), v ∉ e →
        (lkTris.filter (fun g => decide (e ⊆ g))).length =
          ((K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf)).filter
            (fun t' => decide (insert v e ⊆ zhTetFinset t'))).length := by
      intro e hv_not
      dsimp only [lkTris]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t' _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨he_sub, hv_in⟩
        exact Finset.insert_subset_iff.mpr ⟨hv_in, fun x hx => (Finset.mem_sdiff.mp (he_sub hx)).1⟩
      · intro hins
        rcases Finset.insert_subset_iff.mp hins with ⟨hv_in, he_sub⟩
        refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨he_sub hx, ?_⟩, hv_in⟩
        rw [Finset.mem_singleton]
        rintro rfl
        exact hv_not hx
    have hBdryEdges_iff : ∀ e : Finset (Fin (fc1tpzNOut C_ann + N₂)),
        e ∈ surf2BdryEdges (fc1tpzNOut C_ann + N₂) lkTris ↔
          (e.card = 2 ∧ v ∉ e ∧
            ({ n := fc1tpzNOut C_ann + N₂,
               tets := K₁.tets.flatMap (cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf) } :
              ZHCombMan3).isBdryFace (insert v e)) := by
      intro e
      constructor
      · intro he
        rcases Finset.mem_filter.mp he with ⟨he_edge, hlen1⟩
        rcases Finset.mem_filter.mp he_edge with ⟨_, he_card, g, hg_mem, he_sub⟩
        have hv_not_e : v ∉ e := fun hve => hlk_not_v g hg_mem (he_sub hve)
        have hcard_ins : (insert v e).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_not_e, he_card]
        rw [hMult_eq e hv_not_e] at hlen1
        exact ⟨he_card, hv_not_e, hcard_ins, hlen1⟩
      · rintro ⟨he_card, hv_not_e, _, hlen1⟩
        have hlen1' : (lkTris.filter (fun g => decide (e ⊆ g))).length = 1 := by
          rw [hMult_eq e hv_not_e]
          exact hlen1
        have hpos : 0 < (lkTris.filter (fun g => decide (e ⊆ g))).length := by omega
        obtain ⟨g, hg_filt⟩ := List.exists_mem_of_length_pos hpos
        rcases List.mem_filter.mp hg_filt with ⟨hg_mem, he_sub_b⟩
        have he_edge : e ∈ surf2Edges (fc1tpzNOut C_ann + N₂) lkTris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, g, hg_mem, of_decide_eq_true he_sub_b⟩
        exact Finset.mem_filter.mpr ⟨he_edge, hlen1'⟩
    have hEmb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (z : Fin N₂), emb_out x ≠ vMap z := by
      intro x z hEq
      have h1 : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
      have h2 : (vMap z).val = fc1tpzNOut C_ann + z.val := Fin.val_natAdd (fc1tpzNOut C_ann) z
      rw [hEq] at h1
      omega
    have hvMap_inj : Function.Injective vMap := by
      intro z₁ z₂ hEq
      have hval := congrArg Fin.val hEq
      dsimp only [vMap, fc1tpzVMap] at hval
      rw [Fin.val_natAdd, Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
    have hemb_inj : Function.Injective emb_out := by
      intro x₁' x₂' hEq
      have h1 := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
      have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
      exact Subtype.ext (Subtype.mk.inj h2)
    have hk_m1 : k₀ - 1 < ch.length := by omega
    have hk_0 : k₀ < ch.length := by omega
    let x₁ : Fin (fc1tpzNOut C_ann + N₂) := emb_out ⟨w₁, hw₁_out⟩
    let x₂ : Fin (fc1tpzNOut C_ann + N₂) := emb_out ⟨w₂, hw₂_out⟩
    let y₁ : Fin (fc1tpzNOut C_ann + N₂) := vMap (ch[k₀ - 1]'hk_m1)
    let y₂ : Fin (fc1tpzNOut C_ann + N₂) := vMap (ch[k₀ + 1]'hk₀_lt)
    have hx_ne : x₁ ≠ x₂ := fun h => hw_ne (congrArg Subtype.val (hemb_inj h))
    have hy_ne : y₁ ≠ y₂ := by
      intro h
      have hidx := (hch_nodup.getElem_inj_iff (i := k₀ - 1) (j := k₀ + 1) (hi := hk_m1) (hj := hk₀_lt)).mp
        (hvMap_inj h)
      omega
    have hy₁_ne_v : y₁ ≠ v := by
      intro h
      have heq_u : ch[k₀ - 1]'hk_m1 = ch[k₀]'hk_0 := (hvMap_inj h).trans (hch_u hk_0).symm
      have hidx := (hch_nodup.getElem_inj_iff (i := k₀ - 1) (j := k₀) (hi := hk_m1) (hj := hk_0)).mp heq_u
      omega
    have hy₂_ne_v : y₂ ≠ v := by
      intro h
      have heq_u : ch[k₀ + 1]'hk₀_lt = ch[k₀]'hk_0 := (hvMap_inj h).trans (hch_u hk_0).symm
      have hidx := (hch_nodup.getElem_inj_iff (i := k₀ + 1) (j := k₀) (hi := hk₀_lt) (hj := hk_0)).mp heq_u
      omega
    have hMem_mk : ∀ (w : Fin K₁.n) (hw : w ∉ C_ann), (w = w₁ ∨ w = w₂) →
        ({emb_out ⟨w, hw⟩, y₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ∈
          surf2BdryEdges (fc1tpzNOut C_ann + N₂) lkTris ∧
        ({emb_out ⟨w, hw⟩, y₂} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ∈
          surf2BdryEdges (fc1tpzNOut C_ann + N₂) lkTris := by
      intro w hw hw_or
      have hw_bdry : K₁.isBdryFace {w, vAnn a, vAnn b} := ((hBdryW_iff w).mpr hw_or).2
      constructor
      · rw [hBdryEdges_iff]
        have hcard2 : ({emb_out ⟨w, hw⟩, y₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))).card = 2 :=
          Finset.card_pair (hEmb_ne_vMap ⟨w, hw⟩ _)
        have hv_not : v ∉ ({emb_out ⟨w, hw⟩, y₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hEmb_ne_vMap ⟨w, hw⟩ u).symm, hy₁_ne_v.symm⟩
        refine ⟨hcard2, hv_not, ?_⟩
        have hk1' : (k₀ - 1) + 1 < ch.length := by omega
        have hSetEq : insert v ({emb_out ⟨w, hw⟩, y₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) =
            {emb_out ⟨w, hw⟩, vMap (ch[k₀ - 1]'(Nat.lt_of_succ_lt hk1')), vMap (ch[(k₀ - 1) + 1]'hk1')} := by
          have h_u_eq : ch[(k₀ - 1) + 1]'hk1' = u := by
            have hsub : (k₀ - 1) + 1 = k₀ := by omega
            simpa only [hsub] using hch_u hk_0
          rw [h_u_eq]
          apply Finset.ext; intro q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₁],
                 fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₁]⟩
        rw [hSetEq, hBdry_iff]
        exact Or.inr (Or.inr ⟨w, hw, a, b, k₀ - 1, hk1', hab_lt, hw_bdry, rfl⟩)
      · rw [hBdryEdges_iff]
        have hcard2 : ({emb_out ⟨w, hw⟩, y₂} : Finset (Fin (fc1tpzNOut C_ann + N₂))).card = 2 :=
          Finset.card_pair (hEmb_ne_vMap ⟨w, hw⟩ _)
        have hv_not : v ∉ ({emb_out ⟨w, hw⟩, y₂} : Finset (Fin (fc1tpzNOut C_ann + N₂))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hEmb_ne_vMap ⟨w, hw⟩ u).symm, hy₂_ne_v.symm⟩
        refine ⟨hcard2, hv_not, ?_⟩
        have hSetEq : insert v ({emb_out ⟨w, hw⟩, y₂} : Finset (Fin (fc1tpzNOut C_ann + N₂))) =
            {emb_out ⟨w, hw⟩, vMap (ch[k₀]'(Nat.lt_of_succ_lt hk₀_lt)), vMap (ch[k₀ + 1]'hk₀_lt)} := by
          rw [hch_u (Nat.lt_of_succ_lt hk₀_lt)]
          apply Finset.ext; intro q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₂],
                 fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₂]⟩
        rw [hSetEq, hBdry_iff]
        exact Or.inr (Or.inr ⟨w, hw, a, b, k₀, hk₀_lt, hab_lt, hw_bdry, rfl⟩)
    let B4 : Finset (Finset (Fin (fc1tpzNOut C_ann + N₂))) := {{x₁, y₁}, {x₁, y₂}, {x₂, y₁}, {x₂, y₂}}
    have hBdry_eq_B4 : surf2BdryEdges (fc1tpzNOut C_ann + N₂) lkTris = B4 := by
      apply Finset.ext; intro e
      simp only [B4, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        obtain ⟨_, hv_not_e, hf_bdry⟩ := (hBdryEdges_iff e).mp he
        rcases (hBdry_iff (insert v e)).mp hf_bdry with hB0 | hB1 | hB2
        · obtain ⟨f₁, hf_disj, _, hEq⟩ := hB0
          have hv_in : v ∈ insert v e := Finset.mem_insert_self v e
          rw [hEq] at hv_in
          rcases Finset.mem_image.mp hv_in with ⟨z, _, hz_eq⟩
          exact absurd hz_eq (hEmb_ne_vMap ⟨z.1, hf_disj z.1 z.2⟩ u)
        · obtain ⟨w₀, w₁', hw₀, hw₁', a', u', _, _, hu'_single, hEq⟩ := hB1
          have hv_in : v ∈ insert v e := Finset.mem_insert_self v e
          rw [hEq] at hv_in
          rcases Finset.mem_insert.mp hv_in with hv0 | hv_rest
          · exact absurd hv0.symm (hEmb_ne_vMap ⟨w₀, hw₀⟩ u)
          · rcases Finset.mem_insert.mp hv_rest with hv1 | hv2
            · exact absurd hv1.symm (hEmb_ne_vMap ⟨w₁', hw₁'⟩ u)
            · have hvu' : v = vMap u' := Finset.mem_singleton.mp hv2
              have hu_eq : u = u' := hvMap_inj hvu'
              subst hu_eq
              by_cases ha_eq : a = a'
              · subst ha_eq
                have hb_ne : b ≠ a := ne_of_gt hab_lt
                have hb0 : ι_surf (Pi.single u 1) b = 0 := by
                  rw [hu'_single, Pi.single_eq_of_ne hb_ne]
                linarith
              · have ha0 : ι_surf (Pi.single u 1) a = 0 := by
                  rw [hu'_single, Pi.single_eq_of_ne ha_eq]
                linarith
        · obtain ⟨w, hw, a', b', k, hk, hab'_lt, hw_bdry, hEq⟩ := hB2
          have hv_in : v ∈ insert v e := Finset.mem_insert_self v e
          rw [hEq] at hv_in
          have hv_tri : v = emb_out ⟨w, hw⟩ ∨
              v = vMap ((cut2epzChCan tris_ann tris₂ ι_surf a' b')[k]'(Nat.lt_of_succ_lt hk)) ∨
              v = vMap ((cut2epzChCan tris_ann tris₂ ι_surf a' b')[k + 1]'hk) := by
            rcases Finset.mem_insert.mp hv_in with h0 | hrest
            · exact Or.inl h0
            · rcases Finset.mem_insert.mp hrest with h1 | h2
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_singleton.mp h2))
          rcases hv_tri with hvw | hvk0 | hvk1
          · exact absurd hvw.symm (hEmb_ne_vMap ⟨w, hw⟩ u)
          · have hu_k0 : u = (cut2epzChCan tris_ann tris₂ ι_surf a' b')[k]'(Nat.lt_of_succ_lt hk) :=
              hvMap_inj hvk0
            obtain ⟨rfl, rfl⟩ := hPin a' b' hab'_lt k hk (Or.inl hu_k0)
            have hk_eq : k = k₀ :=
              (hch_nodup.getElem_inj_iff (i := k) (j := k₀)
                (hi := Nat.lt_of_succ_lt hk) (hj := hk_0)).mp (hu_k0.symm.trans (hch_u hk_0).symm)
            subst k
            have hEq' : insert v e =
                ({emb_out ⟨w, hw⟩, vMap (ch[k₀]'(Nat.lt_of_succ_lt hk)), vMap (ch[k₀ + 1]'hk)} :
                  Finset (Fin (fc1tpzNOut C_ann + N₂))) := hEq
            have hInsEq : insert v e = insert v ({emb_out ⟨w, hw⟩, y₂} : Finset _) := by
              rw [hEq', hch_u (Nat.lt_of_succ_lt hk)]
              apply Finset.ext; intro q
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₂],
                     fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₂]⟩
            have hv_not_rhs : v ∉ ({emb_out ⟨w, hw⟩, y₂} : Finset _) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨(hEmb_ne_vMap ⟨w, hw⟩ u).symm, hy₂_ne_v.symm⟩
            have he_eq : e = {emb_out ⟨w, hw⟩, y₂} := by
              calc e = (insert v e).erase v := (Finset.erase_insert hv_not_e).symm
                _ = (insert v ({emb_out ⟨w, hw⟩, y₂} : Finset _)).erase v := by rw [hInsEq]
                _ = {emb_out ⟨w, hw⟩, y₂} := Finset.erase_insert hv_not_rhs
            rcases (hBdryW_iff w).mp ⟨hw, hw_bdry⟩ with rfl | rfl
            · exact Or.inr (Or.inl he_eq)
            · exact Or.inr (Or.inr (Or.inr he_eq))
          · have hu_k1 : u = (cut2epzChCan tris_ann tris₂ ι_surf a' b')[k + 1]'hk :=
              hvMap_inj hvk1
            obtain ⟨rfl, rfl⟩ := hPin a' b' hab'_lt k hk (Or.inr hu_k1)
            have hk1_eq : k + 1 = k₀ :=
              (hch_nodup.getElem_inj_iff (i := k + 1) (j := k₀)
                (hi := hk) (hj := hk_0)).mp (hu_k1.symm.trans (hch_u hk_0).symm)
            have hk_eq : k = k₀ - 1 := by omega
            subst hk_eq
            have h_u_k1 : ch[(k₀ - 1) + 1]'hk = u := hu_k1.symm
            have hEq' : insert v e =
                ({emb_out ⟨w, hw⟩, vMap (ch[k₀ - 1]'(Nat.lt_of_succ_lt hk)), vMap (ch[(k₀ - 1) + 1]'hk)} :
                  Finset (Fin (fc1tpzNOut C_ann + N₂))) := hEq
            have hInsEq : insert v e = insert v ({emb_out ⟨w, hw⟩, y₁} : Finset _) := by
              rw [hEq', h_u_k1]
              apply Finset.ext; intro q
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₁],
                     fun hq => by rcases hq with rfl | rfl | rfl <;> simp [v, y₁]⟩
            have hv_not_rhs : v ∉ ({emb_out ⟨w, hw⟩, y₁} : Finset _) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨(hEmb_ne_vMap ⟨w, hw⟩ u).symm, hy₁_ne_v.symm⟩
            have he_eq : e = {emb_out ⟨w, hw⟩, y₁} := by
              calc e = (insert v e).erase v := (Finset.erase_insert hv_not_e).symm
                _ = (insert v ({emb_out ⟨w, hw⟩, y₁} : Finset _)).erase v := by rw [hInsEq]
                _ = {emb_out ⟨w, hw⟩, y₁} := Finset.erase_insert hv_not_rhs
            rcases (hBdryW_iff w).mp ⟨hw, hw_bdry⟩ with rfl | rfl
            · exact Or.inl he_eq
            · exact Or.inr (Or.inr (Or.inl he_eq))
      · rintro (rfl | rfl | rfl | rfl)
        · exact (hMem_mk w₁ hw₁_out (Or.inl rfl)).1
        · exact (hMem_mk w₁ hw₁_out (Or.inl rfl)).2
        · exact (hMem_mk w₂ hw₂_out (Or.inr rfl)).1
        · exact (hMem_mk w₂ hw₂_out (Or.inr rfl)).2
    have hPair_eq_iff : ∀ (xi xi' yj yj' : Fin (fc1tpzNOut C_ann + N₂)),
        (∀ z : Fin N₂, xi ≠ vMap z) →
        (∃ z : Fin N₂, yj = vMap z) →
        (∃ z' : Fin N₂, yj' = vMap z') →
        ({xi, yj} : Finset _) = {xi', yj'} → xi = xi' ∧ yj = yj' := by
      intro xi xi' yj yj' hxi_out ⟨z, hyj⟩ ⟨z', hyj'⟩ hEq
      have hxi_in : xi ∈ ({xi', yj'} : Finset _) := by
        rw [← hEq]
        exact Finset.mem_insert_self xi {yj}
      have hyj_in : yj ∈ ({xi', yj'} : Finset _) := by
        rw [← hEq]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self yj))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi_in hyj_in
      have hxi_eq : xi = xi' := by
        rcases hxi_in with h1 | h2
        · exact h1
        · rw [hyj'] at h2
          exact absurd h2 (hxi_out z')
      subst hxi_eq
      refine ⟨rfl, ?_⟩
      rcases hyj_in with h1 | h2
      · rw [hyj] at h1
        exact absurd h1.symm (hxi_out z)
      · exact h2
    have hB4_card : B4.card = 4 := by
      dsimp only [B4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · intro h
        rw [Finset.mem_singleton] at h
        exact hy_ne (hPair_eq_iff x₂ x₂ y₁ y₂ (hEmb_ne_vMap ⟨w₂, hw₂_out⟩) ⟨_, rfl⟩ ⟨_, rfl⟩ h).2
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hx_ne (hPair_eq_iff x₁ x₂ y₂ y₁ (hEmb_ne_vMap ⟨w₁, hw₁_out⟩) ⟨_, rfl⟩ ⟨_, rfl⟩ h).1,
               fun h => hx_ne (hPair_eq_iff x₁ x₂ y₂ y₂ (hEmb_ne_vMap ⟨w₁, hw₁_out⟩) ⟨_, rfl⟩ ⟨_, rfl⟩ h).1⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hy_ne (hPair_eq_iff x₁ x₁ y₁ y₂ (hEmb_ne_vMap ⟨w₁, hw₁_out⟩) ⟨_, rfl⟩ ⟨_, rfl⟩ h).2,
               fun h => hx_ne (hPair_eq_iff x₁ x₂ y₁ y₁ (hEmb_ne_vMap ⟨w₁, hw₁_out⟩) ⟨_, rfl⟩ ⟨_, rfl⟩ h).1,
               fun h => hx_ne (hPair_eq_iff x₁ x₂ y₁ y₂ (hEmb_ne_vMap ⟨w₁, hw₁_out⟩) ⟨_, rfl⟩ ⟨_, rfl⟩ h).1⟩
    rw [hBdry_eq_B4]
    refine ⟨hB4_card, ?_⟩
    let R_B : Fin (fc1tpzNOut C_ann + N₂) → Fin (fc1tpzNOut C_ann + N₂) → Prop :=
      fun p q => ∃ e ∈ B4, p ∈ e ∧ q ∈ e
    have hSymm : ∀ {p q : Fin (fc1tpzNOut C_ann + N₂)},
        Relation.ReflTransGen R_B p q → Relation.ReflTransGen R_B q p := by
      intro p q hpq
      induction hpq using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a_w b_w hab _ ih =>
        rcases hab with ⟨e, he, ha_e, hb_e⟩
        exact Relation.ReflTransGen.tail ih ⟨e, he, hb_e, ha_e⟩
    have hFrom_x1 : ∀ q : Fin (fc1tpzNOut C_ann + N₂),
        (∃ e ∈ B4, q ∈ e) → Relation.ReflTransGen R_B x₁ q := by
      rintro q ⟨e, he_B4, hq_e⟩
      simp only [B4, Finset.mem_insert, Finset.mem_singleton] at he_B4
      have hq4 : q = x₁ ∨ q = x₂ ∨ q = y₁ ∨ q = y₂ := by
        rcases he_B4 with rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_e <;>
          rcases hq_e with rfl | rfl <;> simp
      have he11 : ({x₁, y₁} : Finset _) ∈ B4 := by simp [B4]
      have he12 : ({x₁, y₂} : Finset _) ∈ B4 := by simp [B4]
      have he21 : ({x₂, y₁} : Finset _) ∈ B4 := by simp [B4]
      rcases hq4 with rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (b := y₁)
          ⟨{x₁, y₁}, he11, by simp, by simp⟩
          (Relation.ReflTransGen.single ⟨{x₂, y₁}, he21, by simp, by simp⟩)
      · exact Relation.ReflTransGen.single ⟨{x₁, y₁}, he11, by simp, by simp⟩
      · exact Relation.ReflTransGen.single ⟨{x₁, y₂}, he12, by simp, by simp⟩
    intro q₁ hq₁ q₂ hq₂
    exact Relation.ReflTransGen.trans (hSymm (hFrom_x1 q₁ hq₁)) (hFrom_x1 q₂ hq₂)
  
  
  
  have hS2 :
      ∀ (K₁ : ZHCombMan3) (c₁ : ℝ) (X₀_1 C_ann : Finset (Fin K₁.n))
        (h_1 : Fin K₁.n → ℝ) (tris_ann : List (CombTri C_ann.card))
        (cyc_m cyc_p : List (Fin C_ann.card)),
        IsFC1CombMan3 K₁ →
        C_ann ⊆ X₀_1 →
        IsCut2EOriAnnulus2 C_ann.card tris_ann cyc_m cyc_p →
        (let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
         ∀ f : Finset (Fin K₁.n),
           f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) ↔
             ∃ τ ∈ tris_ann, f = {vAnn τ.1, vAnn τ.2.1, vAnn τ.2.2}) →
        (∀ t ∈ K₁.tets, ¬ (zhTetFinset t ⊆ X₀_1)) →
        (∀ e : Finset (Fin K₁.n), e.card = 2 → e ⊆ X₀_1 →
          ((∃ f_b : Finset (Fin K₁.n), K₁.isBdryFace f_b ∧ e ⊆ f_b) ↔
            e ∈ surf2BdryEdges K₁.n (fc1SurfTris K₁ X₀_1))) →
        (∀ f ∈ fc1SurfTris K₁ X₀_1,
          ¬ K₁.isBdryFace f ∧
          (∃ t_neg ∈ K₁.tets, f ⊆ zhTetFinset t_neg ∧ ∀ v ∈ zhTetFinset t_neg \ f, h_1 v < c₁) ∧
          (∃ t_pos ∈ K₁.tets, f ⊆ zhTetFinset t_pos ∧ ∀ v ∈ zhTetFinset t_pos \ f, c₁ < h_1 v)) →
        (∀ t ∈ K₁.tets, (zhTetFinset t ∩ C_ann).Nonempty →
          zhTetFinset t ∩ X₀_1 = zhTetFinset t ∩ C_ann) →
        (let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
         let F₁_std := tris_ann.map dTriFinset
         ∀ a b : Fin C_ann.card,
           a < b →
           ({a, b} : Finset (Fin C_ann.card)) ∈ surf2BdryEdges C_ann.card F₁_std →
           let va := vAnn a
           let vb := vAnn b
           let T_ab := K₁.tets.filter (fun t₁ =>
             decide (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))
           let m_E := T_ab.length
           let W_out : Finset (Fin K₁.n) := Finset.univ.filter
             (fun w => w ∉ C_ann ∧ ∃ t₁ ∈ T_ab, w ∈ zhTetFinset t₁)
           2 ≤ m_E ∧
           W_out.card = m_E ∧
           (∃ σ ∈ tris_ann,
             ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ ∧
             (∀ σ' ∈ tris_ann, ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ' → σ' = σ) ∧
             ∃ t_neg ∈ T_ab, ∃ t_pos ∈ T_ab,
               t_neg ≠ t_pos ∧
               zhTetFinset t_neg ∩ C_ann = (dTriFinset σ).image vAnn ∧
               zhTetFinset t_pos ∩ C_ann = (dTriFinset σ).image vAnn ∧
               (∀ t₁ ∈ T_ab, t₁ ≠ t_neg → t₁ ≠ t_pos → zhTetFinset t₁ ∩ C_ann = {va, vb})) ∧
           (∃ w₁ w₂ : Fin K₁.n,
             w₁ ∉ C_ann ∧ w₂ ∉ C_ann ∧ w₁ ≠ w₂ ∧
             ∀ w : Fin K₁.n,
               (w ∉ C_ann ∧ K₁.isBdryFace {w, va, vb}) ↔ (w = w₁ ∨ w = w₂))) := by
    intro K₁ c₁ X₀_1 C_ann h_1 tris_ann cyc_m cyc_p
      hMan1 hCann_sub hAnn hFann_iff hNotSub_X0 hBdrySlice_iff hFlank_X0 hStar_disj
      vAnn F₁_std a b hab_lt hab_bdry va vb T_ab m_E W_out
    have hvAnn_inj : Function.Injective vAnn := fun i j h =>
      C_ann.equivFin.symm.injective (Subtype.ext h)
    have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann := fun i =>
      (C_ann.equivFin.symm i).2
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hva_ne_vb : va ≠ vb := fun h => hab_ne (hvAnn_inj h)
    have hpair_ab_card : ({a, b} : Finset (Fin C_ann.card)).card = 2 := Finset.card_pair hab_ne
    have hpair_vab_card : ({va, vb} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hva_ne_vb
    have hNodup_K1_map : (K₁.tets.map zhTetFinset).Nodup := hMan1.2.1
    have hNodup_K1 : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K1_map
    have hTets_inj : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
      (List.nodup_map_iff_inj_on hNodup_K1).mp hNodup_K1_map
    have hCard4_K1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hMan1.2.2.1
    have hFace_mult_K1 := hMan1.2.2.2.2.1
    have hNodup_F1 : F₁_std.Nodup := hAnn.2.2.1
    have hNodup_tris_ann : tris_ann.Nodup := List.Nodup.of_map dTriFinset hNodup_F1
    have hdTri_inj : ∀ σ₁ ∈ tris_ann, ∀ σ₂ ∈ tris_ann, dTriFinset σ₁ = dTriFinset σ₂ → σ₁ = σ₂ :=
      (List.nodup_map_iff_inj_on hNodup_tris_ann).mp hNodup_F1
    have hdTri_card3 : ∀ τ ∈ tris_ann, (dTriFinset τ).card = 3 := by
      intro τ hτ
      obtain ⟨h12, h23, h31⟩ := hAnn.2.2.2.1 τ hτ
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h31.symm⟩
    rcases Finset.mem_filter.mp hab_bdry with ⟨_, hlen1_F1⟩
    obtain ⟨f₀_ann, hf₀_filt⟩ :=
      List.exists_mem_of_length_pos (by omega : 0 < (F₁_std.filter (fun f => decide ({a, b} ⊆ f))).length)
    rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_F1, hab_f₀_b⟩
    rcases List.mem_map.mp hf₀_F1 with ⟨σ, hσ_mem, rfl⟩
    have hab_σ : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ := of_decide_eq_true hab_f₀_b
    have hσ_uniq : ∀ σ' ∈ tris_ann, ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ' → σ' = σ := by
      intro σ' hσ'_mem hab_σ'
      let L_ab := F₁_std.filter (fun f => decide (({a, b} : Finset (Fin C_ann.card)) ⊆ f))
      have hL_nodup : L_ab.Nodup := hNodup_F1.filter _
      have hL_card : L_ab.toFinset.card = 1 := by
        rw [List.toFinset_card_of_nodup hL_nodup]
        exact hlen1_F1
      obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.mp hL_card
      have h1 : dTriFinset σ ∈ L_ab.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨σ, hσ_mem, rfl⟩, decide_eq_true hab_σ⟩)
      have h2 : dTriFinset σ' ∈ L_ab.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨σ', hσ'_mem, rfl⟩, decide_eq_true hab_σ'⟩)
      rw [hg₀, Finset.mem_singleton] at h1 h2
      exact hdTri_inj σ' hσ'_mem σ hσ_mem (h2.trans h1.symm)
    let f_σ : Finset (Fin K₁.n) := (dTriFinset σ).image vAnn
    have hf_σ_triple : f_σ = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
      simp [f_σ, dTriFinset]
    have hf_σ_card : f_σ.card = 3 := by
      rw [Finset.card_image_of_injective _ hvAnn_inj]
      exact hdTri_card3 σ hσ_mem
    have hf_σ_sub_Cann : f_σ ⊆ C_ann := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hvAnn_mem i
    have hf_σ_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 := by
      have hFann_mem : f_σ ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
        (hFann_iff f_σ).mpr ⟨σ, hσ_mem, hf_σ_triple⟩
      exact (List.mem_filter.mp hFann_mem).1
    have hvab_sub_fσ : ({va, vb} : Finset (Fin K₁.n)) ⊆ f_σ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_image_of_mem vAnn (hab_σ (Finset.mem_insert_self a {b}))
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_image_of_mem vAnn
          (hab_σ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b))))
    have hf_σ_uniq_surf : ∀ f ∈ fc1SurfTris K₁ X₀_1,
        ({va, vb} : Finset (Fin K₁.n)) ⊆ f → f = f_σ := by
      intro f hf_surf hvab_f
      have hmem := List.mem_filter.mp hf_surf
      have hf_X0 : f ⊆ X₀_1 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hmem.1)).1
      obtain ⟨t, ht_mem, hf_sub_t⟩ := of_decide_eq_true hmem.2
      have hva_f : va ∈ f := hvab_f (Finset.mem_insert_self va {vb})
      have hne_inter : (zhTetFinset t ∩ C_ann).Nonempty :=
        ⟨va, Finset.mem_inter.mpr ⟨hf_sub_t hva_f, hvAnn_mem a⟩⟩
      have hf_sub_Cann : f ⊆ C_ann := by
        intro x hx
        have hx_X0 : x ∈ zhTetFinset t ∩ X₀_1 := Finset.mem_inter.mpr ⟨hf_sub_t hx, hf_X0 hx⟩
        rw [hStar_disj t ht_mem hne_inter] at hx_X0
        exact (Finset.mem_inter.mp hx_X0).2
      have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun g => decide (g ⊆ C_ann)) :=
        List.mem_filter.mpr ⟨hf_surf, decide_eq_true hf_sub_Cann⟩
      obtain ⟨σ', hσ'_mem, hf_eq⟩ := (hFann_iff f).mp hf_Fann
      have hf_img : f = (dTriFinset σ').image vAnn := by
        rw [hf_eq]
        simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
        rfl
      have hab_σ' : ({a, b} : Finset (Fin C_ann.card)) ⊆ dTriFinset σ' := by
        intro i hi
        have hvi_f : vAnn i ∈ f := by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hva_f
          · rw [Finset.mem_singleton.mp hi']
            exact hvab_f (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self vb)))
        rw [hf_img] at hvi_f
        rcases Finset.mem_image.mp hvi_f with ⟨j, hj_mem, hj_eq⟩
        rw [← hvAnn_inj hj_eq]
        exact hj_mem
      have hEq_σ : σ' = σ := hσ_uniq σ' hσ'_mem hab_σ'
      subst hEq_σ
      exact hf_img
    have hvab_bdry_surf : ({va, vb} : Finset (Fin K₁.n)) ∈ surf2BdryEdges K₁.n (fc1SurfTris K₁ X₀_1) := by
      have hNodup_surf : (fc1SurfTris K₁ X₀_1).Nodup :=
        (Finset.nodup_toList _).filter _
      let M_ab := (fc1SurfTris K₁ X₀_1).filter
        (fun f => decide (({va, vb} : Finset (Fin K₁.n)) ⊆ f))
      have hM_tf : M_ab.toFinset = {f_σ} := by
        apply Finset.ext; intro f
        simp only [M_ab, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun ⟨hf1, hf2⟩ => hf_σ_uniq_surf f hf1 hf2, fun h => h ▸ ⟨hf_σ_surf, hvab_sub_fσ⟩⟩
      have hM_len1 : M_ab.length = 1 := by
        rw [← List.toFinset_card_of_nodup (hNodup_surf.filter _), hM_tf, Finset.card_singleton]
      have hvab_edge : ({va, vb} : Finset (Fin K₁.n)) ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair_vab_card, f_σ, hf_σ_surf, hvab_sub_fσ⟩
      exact Finset.mem_filter.mpr ⟨hvab_edge, hM_len1⟩
    have hvab_X0 : ({va, vb} : Finset (Fin K₁.n)) ⊆ X₀_1 :=
      fun x hx => hCann_sub (hf_σ_sub_Cann (hvab_sub_fσ hx))
    obtain ⟨f_b0, hf_b0, hvab_fb0⟩ :=
      (hBdrySlice_iff {va, vb} hpair_vab_card hvab_X0).mpr hvab_bdry_surf
    obtain ⟨_, ⟨t_neg, ht_neg_K1, hfσ_tneg, hlt_neg⟩, ⟨t_pos, ht_pos_K1, hfσ_tpos, hgt_pos⟩⟩ :=
      hFlank_X0 f_σ hf_σ_surf
    have ht_ne : t_neg ≠ t_pos := by
      intro hEq
      have hsdiff_card : (zhTetFinset t_neg \ f_σ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hfσ_tneg,
          hCard4_K1 t_neg ht_neg_K1, hf_σ_card]
      obtain ⟨w_neg, hw_neg⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_neg \ f_σ).card)
      have h1 := hlt_neg w_neg hw_neg
      have h2 := hgt_pos w_neg (hEq ▸ hw_neg)
      linarith
    have ht_neg_Tab : t_neg ∈ T_ab :=
      List.mem_filter.mpr ⟨ht_neg_K1, decide_eq_true (Finset.Subset.trans hvab_sub_fσ hfσ_tneg)⟩
    have ht_pos_Tab : t_pos ∈ T_ab :=
      List.mem_filter.mpr ⟨ht_pos_K1, decide_eq_true (Finset.Subset.trans hvab_sub_fσ hfσ_tpos)⟩
    have hNodup_Tab : T_ab.Nodup := hNodup_K1.filter _
    have hmE_ge2 : 2 ≤ m_E := by
      have hsub2 : ({t_neg, t_pos} : Finset _) ⊆ T_ab.toFinset := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact List.mem_toFinset.mpr ht_neg_Tab
        · rw [Finset.mem_singleton.mp ht']
          exact List.mem_toFinset.mpr ht_pos_Tab
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_pair ht_ne, List.toFinset_card_of_nodup hNodup_Tab] at hle
      exact hle
    have hCap3 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
      intro t₁ ht₁
      by_contra hgt
      have hge4 : (zhTetFinset t₁).card ≤ (zhTetFinset t₁ ∩ C_ann).card := by
        rw [hCard4_K1 t₁ ht₁]
        omega
      have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hge4
      apply hNotSub_X0 t₁ ht₁
      intro x hx
      rw [← hEq] at hx
      exact hCann_sub (Finset.mem_inter.mp hx).2
    have hInt_neg : zhTetFinset t_neg ∩ C_ann = f_σ := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.subset_inter hfσ_tneg hf_σ_sub_Cann) ?_).symm
      rw [hf_σ_card]
      exact hCap3 t_neg ht_neg_K1
    have hInt_pos : zhTetFinset t_pos ∩ C_ann = f_σ := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.subset_inter hfσ_tpos hf_σ_sub_Cann) ?_).symm
      rw [hf_σ_card]
      exact hCap3 t_pos ht_pos_K1
    have hInt_c2 : ∀ t₁ ∈ T_ab, t₁ ≠ t_neg → t₁ ≠ t_pos →
        zhTetFinset t₁ ∩ C_ann = {va, vb} := by
      intro t₁ ht₁_Tab hne_neg hne_pos
      rcases List.mem_filter.mp ht₁_Tab with ⟨ht₁_K1, hvab_t₁_b⟩
      have hvab_t₁ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := of_decide_eq_true hvab_t₁_b
      have hvab_Cann : ({va, vb} : Finset (Fin K₁.n)) ⊆ C_ann := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hvAnn_mem a
        · rw [Finset.mem_singleton.mp hx']
          exact hvAnn_mem b
      have hsub_pair : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∩ C_ann :=
        Finset.subset_inter hvab_t₁ hvab_Cann
      suffices hle2 : (zhTetFinset t₁ ∩ C_ann).card ≤ 2 by
        refine (Finset.eq_of_subset_of_card_le hsub_pair ?_).symm
        rw [hpair_vab_card]
        exact hle2
      by_contra hgt2
      have hcard3 : (zhTetFinset t₁ ∩ C_ann).card = 3 := by
        have := hCap3 t₁ ht₁_K1
        omega
      let f₁ := zhTetFinset t₁ ∩ C_ann
      have hf₁_X0 : f₁ ⊆ X₀_1 := fun x hx => hCann_sub (Finset.mem_inter.mp hx).2
      have hf₁_t₁ : f₁ ⊆ zhTetFinset t₁ := Finset.inter_subset_left
      have hf₁_surf : f₁ ∈ fc1SurfTris K₁ X₀_1 :=
        List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf₁_X0, hcard3⟩),
          decide_eq_true ⟨t₁, ht₁_K1, hf₁_t₁⟩⟩
      have hf₁_eq : f₁ = f_σ := hf_σ_uniq_surf f₁ hf₁_surf hsub_pair
      have hfσ_t₁ : f_σ ⊆ zhTetFinset t₁ := hf₁_eq ▸ hf₁_t₁
      let F_fσ := K₁.tets.filter (fun t => decide (f_σ ⊆ zhTetFinset t))
      have hsub3 : ({t₁, t_neg, t_pos} : Finset _) ⊆ F_fσ.toFinset := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₁_K1, decide_eq_true hfσ_t₁⟩)
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_neg_K1, decide_eq_true hfσ_tneg⟩)
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_pos_K1, decide_eq_true hfσ_tpos⟩)
      have hcard_3 : ({t₁, t_neg, t_pos} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair ht_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_neg, hne_pos⟩
      have hge3 : 3 ≤ F_fσ.length := by
        rw [← List.toFinset_card_of_nodup (hNodup_K1.filter _), ← hcard_3]
        exact Finset.card_le_card hsub3
      have hmult12 := hFace_mult_K1 f_σ hf_σ_card ⟨t_pos, ht_pos_K1, hfσ_tpos⟩
      dsimp only [F_fσ] at hge3
      omega
    have hva_fb0 : va ∈ f_b0 := hvab_fb0 (Finset.mem_insert_self va {vb})
    have hvb_fb0 : vb ∈ f_b0 :=
      hvab_fb0 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self vb)))
    let lkK₁_va := (K₁.tets.filter (fun t₁ => decide (va ∈ zhTetFinset t₁))).map
      (fun t₁ => zhTetFinset t₁ \ {va})
    obtain ⟨hDisk_va, hBdry_va_iff, _⟩ := (hMan1.2.2.2.2.2.2 va).2 ⟨f_b0, hf_b0, hva_fb0⟩
    let e_b0 : Finset (Fin K₁.n) := f_b0 \ {va}
    have he_b0_card : e_b0.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hva_fb0),
        hf_b0.1, Finset.card_singleton]
    have hva_not_eb0 : va ∉ e_b0 := by
      simp [e_b0]
    have hins_eb0 : insert va e_b0 = f_b0 := by
      dsimp only [e_b0]
      rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hva_fb0]
    have he_b0_bdry : e_b0 ∈ surf2BdryEdges K₁.n lkK₁_va :=
      (hBdry_va_iff e_b0).mpr ⟨he_b0_card, hva_not_eb0, hins_eb0 ▸ hf_b0⟩
    have hvb_eb0 : vb ∈ e_b0 :=
      Finset.mem_sdiff.mpr ⟨hvb_fb0, Finset.notMem_singleton.mpr hva_ne_vb.symm⟩
    have hvb_verts_va : vb ∈ surf2Verts K₁.n lkK₁_va := by
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp he_b0_bdry).1 with ⟨_, _, g, hg_mem, he_sub_g⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ vb, g, hg_mem, he_sub_g hvb_eb0⟩
    let lkK₁_ab : List (Finset (Fin K₁.n)) := T_ab.map (fun t₁ => zhTetFinset t₁ \ {va, vb})
    have hlk_ab_eq :
        (lkK₁_va.filter (fun g => decide (vb ∈ g))).map (fun g => g \ {vb}) = lkK₁_ab := by
      dsimp only [lkK₁_va, lkK₁_ab, T_ab]
      rw [List.filter_map, List.map_map, List.filter_filter]
      have hFilt :
          K₁.tets.filter (fun a_1 => (decide (vb ∈ zhTetFinset a_1 \ {va}) && decide (va ∈ zhTetFinset a_1))) =
          K₁.tets.filter (fun t₁ => decide (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁)) := by
        refine List.filter_congr fun t₁ _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hvb_t, _⟩, hva_t⟩ x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hva_t
          · rw [Finset.mem_singleton.mp hx']
            exact hvb_t
        · intro hsub
          exact ⟨⟨hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self vb))), hva_ne_vb.symm⟩,
            hsub (Finset.mem_insert_self va {vb})⟩
      simp only [Function.comp_def]
      rw [hFilt]
      refine List.map_congr_left fun t₁ _ => ?_
      apply Finset.ext; intro x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun ⟨⟨hx, hxa⟩, hxb⟩ => ⟨hx, hxa, hxb⟩, fun ⟨hx, hxa, hxb⟩ => ⟨⟨hx, hxa⟩, hxb⟩⟩
    have hlk_ab_nodup : lkK₁_ab.Nodup := by
      refine List.Nodup.map_on ?_ hNodup_Tab
      intro t₁ ht₁ t₂ ht₂ hEq
      rcases List.mem_filter.mp ht₁ with ⟨ht₁_K1, hvab₁_b⟩
      rcases List.mem_filter.mp ht₂ with ⟨ht₂_K1, hvab₂_b⟩
      have hvab₁ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := of_decide_eq_true hvab₁_b
      have hvab₂ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₂ := of_decide_eq_true hvab₂_b
      have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
        calc zhTetFinset t₁ = zhTetFinset t₁ \ {va, vb} ∪ {va, vb} :=
              (Finset.sdiff_union_of_subset hvab₁).symm
          _ = zhTetFinset t₂ \ {va, vb} ∪ {va, vb} := by rw [hEq]
          _ = zhTetFinset t₂ := Finset.sdiff_union_of_subset hvab₂
      exact hTets_inj t₁ ht₁_K1 t₂ ht₂_K1 hSetEq
    have hlk_ab_card2 : ∀ s ∈ lkK₁_ab, s.card = 2 := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨t₁, ht₁_Tab, rfl⟩
      rcases List.mem_filter.mp ht₁_Tab with ⟨ht₁_K1, hvab₁_b⟩
      have hvab₁ : ({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := of_decide_eq_true hvab₁_b
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hvab₁, hCard4_K1 t₁ ht₁_K1, hpair_vab_card]
    let VK₁_ab : Finset (Fin K₁.n) := Finset.univ.filter (fun z => ∃ s ∈ lkK₁_ab, z ∈ s)
    let deg_ab : Fin K₁.n → ℕ := fun z => (lkK₁_ab.filter (fun s => decide (z ∈ s))).length
    let Bdry_W : Finset (Fin K₁.n) := VK₁_ab.filter (fun z => deg_ab z = 1)
    have hDisk_vb := (hDisk_va.2.2.2.2.1 vb hvb_verts_va).2.1 ⟨e_b0, he_b0_bdry, hvb_eb0⟩
    rw [hlk_ab_eq] at hDisk_vb
    obtain ⟨hBdryW_card2, hdeg_1_or_2⟩ := hDisk_vb
    have hVK₁_card : VK₁_ab.card = m_E + 1 := by
      let T_inc : ℕ := ∑ s ∈ lkK₁_ab.toFinset, ∑ z ∈ VK₁_ab, (if z ∈ s then (1 : ℕ) else 0)
      have hRow : T_inc = 2 * m_E := by
        dsimp only [T_inc]
        have hEach : ∀ s ∈ lkK₁_ab.toFinset,
            (∑ z ∈ VK₁_ab, (if z ∈ s then (1 : ℕ) else 0)) = 2 := by
          intro s hs_tf
          have hs_mem : s ∈ lkK₁_ab := List.mem_toFinset.mp hs_tf
          rw [Finset.sum_boole]
          norm_cast
          have hFiltEq : VK₁_ab.filter (fun z => z ∈ s) = s := by
            apply Finset.ext; intro z
            simp only [VK₁_ab, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun hz => ⟨⟨s, hs_mem, hz⟩, hz⟩⟩
          rw [hFiltEq, hlk_ab_card2 s hs_mem]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hlk_ab_nodup]
        dsimp only [lkK₁_ab, m_E]
        rw [List.length_map]
        omega
      have hCol : T_inc + Bdry_W.card = 2 * VK₁_ab.card := by
        have hT_comm : T_inc = ∑ z ∈ VK₁_ab, deg_ab z := by
          dsimp only [T_inc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_boole]
          norm_cast
          have htf_filt : lkK₁_ab.toFinset.filter (fun s => z ∈ s) =
              (lkK₁_ab.filter (fun s => decide (z ∈ s))).toFinset := by
            apply Finset.ext; intro s
            simp [List.mem_toFinset]
          rw [htf_filt, List.toFinset_card_of_nodup (hlk_ab_nodup.filter _)]
        have hB_sum : Bdry_W.card = ∑ z ∈ VK₁_ab, (if deg_ab z = 1 then (1 : ℕ) else 0) := by
          dsimp only [Bdry_W]
          rw [Finset.sum_boole]
          norm_cast
        rw [hT_comm, hB_sum, ← Finset.sum_add_distrib]
        have hEach2 : ∀ z ∈ VK₁_ab, deg_ab z + (if deg_ab z = 1 then (1 : ℕ) else 0) = 2 := by
          intro z hz
          have hz12 : deg_ab z = 1 ∨ deg_ab z = 2 := hdeg_1_or_2 z hz
          rcases hz12 with h1 | h2
          · rw [h1]; simp
          · rw [h2]; simp
        rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul]
        omega
      have hBdryW_eq : Bdry_W.card = 2 := hBdryW_card2
      omega
    have hsdiff_σ_card : (dTriFinset σ \ {a, b}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hab_σ, hdTri_card3 σ hσ_mem, hpair_ab_card]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsdiff_σ_card
    have hc_mem_sdiff : c ∈ dTriFinset σ \ {a, b} := by
      rw [hc_eq]; exact Finset.mem_singleton_self c
    rcases Finset.mem_sdiff.mp hc_mem_sdiff with ⟨hc_σ, hc_not_ab⟩
    let vc : Fin K₁.n := vAnn c
    have hvc_fσ : vc ∈ f_σ := Finset.mem_image_of_mem vAnn hc_σ
    have hvc_not_vab : vc ∉ ({va, vb} : Finset (Fin K₁.n)) := by
      intro h
      apply hc_not_ab
      rcases Finset.mem_insert.mp h with h1 | h2
      · rw [hvAnn_inj h1]
        exact Finset.mem_insert_self a {b}
      · rw [Finset.mem_singleton] at h2
        rw [hvAnn_inj h2]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b))
    have hVK₁_inter_Cann : VK₁_ab ∩ C_ann = {vc} := by
      apply Finset.ext; intro z
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz_VK, hz_Cann⟩
        rcases Finset.mem_filter.mp hz_VK with ⟨_, s, hs_lk, hz_s⟩
        rcases List.mem_map.mp hs_lk with ⟨t₁, ht₁_Tab, rfl⟩
        rcases Finset.mem_sdiff.mp hz_s with ⟨hz_t₁, hz_not_vab⟩
        have hz_int : z ∈ zhTetFinset t₁ ∩ C_ann := Finset.mem_inter.mpr ⟨hz_t₁, hz_Cann⟩
        have hz_fσ : z ∈ f_σ := by
          by_cases hneg : t₁ = t_neg
          · subst hneg; rwa [← hInt_neg]
          · by_cases hpos : t₁ = t_pos
            · subst hpos; rwa [← hInt_pos]
            · rw [hInt_c2 t₁ ht₁_Tab hneg hpos] at hz_int
              exact absurd hz_int hz_not_vab
        rcases Finset.mem_image.mp hz_fσ with ⟨c', hc'_σ, rfl⟩
        have hc'_not_ab : c' ∉ ({a, b} : Finset (Fin C_ann.card)) := by
          intro hc'_ab
          apply hz_not_vab
          rcases Finset.mem_insert.mp hc'_ab with rfl | hc'_b
          · exact Finset.mem_insert_self va {vb}
          · rw [Finset.mem_singleton.mp hc'_b]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self vb))
        have hc'_in : c' ∈ dTriFinset σ \ {a, b} := Finset.mem_sdiff.mpr ⟨hc'_σ, hc'_not_ab⟩
        rw [hc_eq, Finset.mem_singleton] at hc'_in
        rw [hc'_in]
      · rintro rfl
        refine ⟨?_, hvAnn_mem c⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ vc, zhTetFinset t_pos \ {va, vb}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨t_pos, ht_pos_Tab, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hfσ_tpos hvc_fσ, hvc_not_vab⟩
    have hVK₁_sdiff_eq_Wout : VK₁_ab \ C_ann = W_out := by
      apply Finset.ext; intro w
      simp only [VK₁_ab, W_out, lkK₁_ab, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, List.mem_map]
      constructor
      · rintro ⟨⟨_, ⟨t₁, ht₁_Tab, rfl⟩, hw_sdiff⟩, hw_not_C⟩
        exact ⟨hw_not_C, t₁, ht₁_Tab, (Finset.mem_sdiff.mp hw_sdiff).1⟩
      · rintro ⟨hw_not_C, t₁, ht₁_Tab, hw_t₁⟩
        have hw_not_vab : w ∉ ({va, vb} : Finset (Fin K₁.n)) := by
          intro hw_vab
          apply hw_not_C
          rcases Finset.mem_insert.mp hw_vab with rfl | hw_b
          · exact hvAnn_mem a
          · rw [Finset.mem_singleton.mp hw_b]
            exact hvAnn_mem b
        exact ⟨⟨zhTetFinset t₁ \ {va, vb}, ⟨t₁, ht₁_Tab, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hw_t₁, hw_not_vab⟩⟩, hw_not_C⟩
    have hWout_card : W_out.card = m_E := by
      have hsum := Finset.card_sdiff_add_card_inter VK₁_ab C_ann
      rw [hVK₁_sdiff_eq_Wout, hVK₁_inter_Cann, Finset.card_singleton, hVK₁_card] at hsum
      omega
    have hvc_not_BdryW : vc ∉ Bdry_W := by
      intro hvc_B
      have hdeg1 : deg_ab vc = 1 := (Finset.mem_filter.mp hvc_B).2
      let s_neg := zhTetFinset t_neg \ {va, vb}
      let s_pos := zhTetFinset t_pos \ {va, vb}
      have hs_ne : s_neg ≠ s_pos := by
        intro hEq
        have hSetEq : zhTetFinset t_neg = zhTetFinset t_pos := by
          calc zhTetFinset t_neg = s_neg ∪ {va, vb} :=
                (Finset.sdiff_union_of_subset (Finset.Subset.trans hvab_sub_fσ hfσ_tneg)).symm
            _ = s_pos ∪ {va, vb} := by rw [hEq]
            _ = zhTetFinset t_pos :=
                Finset.sdiff_union_of_subset (Finset.Subset.trans hvab_sub_fσ hfσ_tpos)
        exact ht_ne (hTets_inj t_neg ht_neg_K1 t_pos ht_pos_K1 hSetEq)
      let L_vc := lkK₁_ab.filter (fun s => decide (vc ∈ s))
      have hsub2 : ({s_neg, s_pos} : Finset _) ⊆ L_vc.toFinset := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨t_neg, ht_neg_Tab, rfl⟩,
             decide_eq_true (Finset.mem_sdiff.mpr ⟨hfσ_tneg hvc_fσ, hvc_not_vab⟩)⟩)
        · rw [Finset.mem_singleton.mp hs']
          exact List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨t_pos, ht_pos_Tab, rfl⟩,
             decide_eq_true (Finset.mem_sdiff.mpr ⟨hfσ_tpos hvc_fσ, hvc_not_vab⟩)⟩)
      have hge2 : 2 ≤ deg_ab vc := by
        dsimp only [deg_ab]
        rw [← List.toFinset_card_of_nodup (hlk_ab_nodup.filter _), ← Finset.card_pair hs_ne]
        exact Finset.card_le_card hsub2
      omega
    have hBdryW_not_Cann : ∀ z ∈ Bdry_W, z ∉ C_ann := by
      intro z hz hCann
      have hz_VK : z ∈ VK₁_ab := (Finset.mem_filter.mp hz).1
      have hz_vc : z ∈ VK₁_ab ∩ C_ann := Finset.mem_inter.mpr ⟨hz_VK, hCann⟩
      rw [hVK₁_inter_Cann, Finset.mem_singleton] at hz_vc
      subst hz_vc
      exact hvc_not_BdryW hz
    have hDeg_eq_mult : ∀ w : Fin K₁.n, w ∉ C_ann →
        (K₁.tets.filter (fun t₁ => decide (({w, va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))).length =
          deg_ab w := by
      intro w hw_out
      have hw_ne_va : w ≠ va := fun h => hw_out (h ▸ hvAnn_mem a)
      have hw_ne_vb : w ≠ vb := fun h => hw_out (h ▸ hvAnn_mem b)
      dsimp only [deg_ab, lkK₁_ab, T_ab]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t₁ _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro hsub
        exact ⟨⟨hsub (Finset.mem_insert_self w {va, vb}), hw_ne_va, hw_ne_vb⟩,
          fun x hx => hsub (Finset.mem_insert_of_mem hx)⟩
      · rintro ⟨⟨hw_t, _, _⟩, hvab_t⟩ x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hw_t
        · exact hvab_t hx'
    change Bdry_W.card = 2 at hBdryW_card2
    obtain ⟨w₁, w₂, hw_ne, hBdryW_eq⟩ := Finset.card_eq_two.mp hBdryW_card2
    have hw₁_B : w₁ ∈ Bdry_W := by rw [hBdryW_eq]; simp
    have hw₂_B : w₂ ∈ Bdry_W := by rw [hBdryW_eq]; simp
    have hw₁_out : w₁ ∉ C_ann := hBdryW_not_Cann w₁ hw₁_B
    have hw₂_out : w₂ ∉ C_ann := hBdryW_not_Cann w₂ hw₂_B
    have hBdryW_char : ∀ w : Fin K₁.n,
        (w ∉ C_ann ∧ K₁.isBdryFace {w, va, vb}) ↔ (w = w₁ ∨ w = w₂) := by
      intro w
      rw [← Finset.mem_singleton (a := w₂), ← Finset.mem_insert, ← hBdryW_eq]
      constructor
      · rintro ⟨hw_out, _, hmult1⟩
        rw [hDeg_eq_mult w hw_out] at hmult1
        dsimp only [deg_ab] at hmult1
        obtain ⟨s, hs_filt⟩ :=
          List.exists_mem_of_length_pos (by omega : 0 < (lkK₁_ab.filter (fun s => decide (w ∈ s))).length)
        rcases List.mem_filter.mp hs_filt with ⟨hs_lk, hw_s_b⟩
        have hw_VK : w ∈ VK₁_ab :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs_lk, of_decide_eq_true hw_s_b⟩
        exact Finset.mem_filter.mpr ⟨hw_VK, hmult1⟩
      · intro hw_B
        have hw_out : w ∉ C_ann := hBdryW_not_Cann w hw_B
        have hdeg1 : deg_ab w = 1 := (Finset.mem_filter.mp hw_B).2
        have hw_ne_va : w ≠ va := fun h => hw_out (h ▸ hvAnn_mem a)
        have hw_ne_vb : w ≠ vb := fun h => hw_out (h ▸ hvAnn_mem b)
        have hcard3 : ({w, va, vb} : Finset (Fin K₁.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, hpair_vab_card]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hw_ne_va, hw_ne_vb⟩
        refine ⟨hw_out, hcard3, ?_⟩
        rw [hDeg_eq_mult w hw_out]
        exact hdeg1
    exact ⟨hmE_ge2, hWout_card,
      ⟨σ, hσ_mem, hab_σ, hσ_uniq, t_neg, ht_neg_Tab, t_pos, ht_pos_Tab,
       ht_ne, hInt_neg, hInt_pos, hInt_c2⟩,
      ⟨w₁, w₂, hw₁_out, hw₂_out, hw_ne, hBdryW_char⟩⟩
  
  
  
  have hS4 :
      ∀ (K₁ : ZHCombMan3) (X₀_1 C_ann : Finset (Fin K₁.n))
        (tris_ann : List (CombTri C_ann.card)) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
        (cyc₂_m cyc₂_p : List (Fin N₂))
        (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ)),
        (K₁.tets.map zhTetFinset).Nodup →
        (∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4) →
        (tris_ann.map dTriFinset).Nodup →
        (∀ τ ∈ tris_ann, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
        IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
        IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
        (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
         let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
         let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
         ∀ (u : Fin N₂) (a b : Fin C_ann.card) (σ : CombTri C_ann.card)
           (t_neg t_pos : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (k₀ d₂ : ℕ),
           a < b →
           0 < ι_surf (Pi.single u 1) a →
           0 < ι_surf (Pi.single u 1) b →
           σ ∈ tris_ann →
           let va := vAnn a
           let vb := vAnn b
           let T_ab := K₁.tets.filter (fun t₁ =>
             decide (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))
           let m_E := T_ab.length
           let W_out : Finset (Fin K₁.n) := Finset.univ.filter
             (fun w => w ∉ C_ann ∧ ∃ t₁ ∈ T_ab, w ∈ zhTetFinset t₁)
           let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
           t_neg ∈ T_ab →
           t_pos ∈ T_ab →
           t_neg ≠ t_pos →
           zhTetFinset t_neg ∩ C_ann = (dTriFinset σ).image vAnn →
           zhTetFinset t_pos ∩ C_ann = (dTriFinset σ).image vAnn →
           (∀ t₁ ∈ T_ab, t₁ ≠ t_neg → t₁ ≠ t_pos → zhTetFinset t₁ ∩ C_ann = {va, vb}) →
           W_out.card = m_E →
           ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length = d₂ →
           0 < k₀ →
           k₀ + 1 < ch.length →
           ch.Nodup →
           (∀ hk₀ : k₀ < ch.length, ch[k₀]'hk₀ = u) →
           (∀ hk1 : k₀ + 1 < ch.length,
             ∃ τ₀ ∈ cut2epPatchTris σ tris₂ ι_surf,
               ({u, ch[k₀ + 1]'hk1} : Finset (Fin N₂)) ⊆ dTriFinset τ₀) →
           let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
           let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
             (fun t' => zhTetFinset t' \ {v})
           (surf2Verts K'.n lkTris \ C'₂).card = m_E ∧
           (∀ q ∈ surf2Verts K'.n lkTris \ C'₂,
             ∃ q' ∈ surf2Verts K'.n lkTris ∩ C'₂,
               Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q') ∧
           lkTris.length = 2 * d₂ + 2 * (m_E - 2)) := by
    intro K₁ X₀_1 C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf
      hNodup_K1_map hCard4_K1 hNodup_F1 hTri_distinct hCarr hBase
    have hCarr_4 := hCarr.2.2.2
    have hBase_2 := hBase.2.1
    dsimp only [IsCut2EPZCarrierSpec, cut2epzMan] at hCarr_4
    dsimp only [IsCut2EPZBaseComplexSpec, cut2epzMan] at hBase_2
    dsimp only [cut2epzMan]
    intro u a b σ t_neg t_pos k₀ d₂ hab_lt ha_pos hb_pos hσ_mem
      ht_neg_Tab ht_pos_Tab ht_ne hInt_neg hInt_pos hInt_c2
      hWout_card hPatchDeg hk₀_pos hk₀_lt hch_nodup hch_u hHub_τ₀
    let emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
    let vMap := fc1tpzVMap C_ann N₂
    let emb_out := fc1tpzEmbOut C_ann N₂
    let π := fc1tpzPi C_ann N₂ ι_surf
    let C'₂ : Finset (Fin (fc1tpzNOut C_ann + N₂)) := Finset.univ.image vMap
    let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
    let va := vAnn a
    let vb := vAnn b
    let T_ab := K₁.tets.filter (fun t₁ =>
      decide (({va, vb} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁))
    let m_E := T_ab.length
    let W_out : Finset (Fin K₁.n) := Finset.univ.filter
      (fun w => w ∉ C_ann ∧ ∃ t₁ ∈ T_ab, w ∈ zhTetFinset t₁)
    let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
    change k₀ + 1 < ch.length at hk₀_lt
    let v := vMap u
    let lkTris := ((K₁.tets.flatMap emit).filter
      (fun t' => decide (v ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v})
    have hvAnn_inj : Function.Injective vAnn := fun i j h =>
      C_ann.equivFin.symm.injective (Subtype.ext h)
    have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann := fun i =>
      (C_ann.equivFin.symm i).2
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hva_ne_vb : va ≠ vb := fun h => hab_ne (hvAnn_inj h)
    have hEmb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (z : Fin N₂), emb_out x ≠ vMap z := by
      intro x z hEq
      have h1 : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
      have h2 : (vMap z).val = fc1tpzNOut C_ann + z.val := Fin.val_natAdd (fc1tpzNOut C_ann) z
      rw [hEq] at h1
      omega
    have hEmb_not_C2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, _, hz_eq⟩
      exact hEmb_ne_vMap x z hz_eq.symm
    have hvMap_inj : Function.Injective vMap := by
      intro z₁ z₂ hEq
      have hval := congrArg Fin.val hEq
      dsimp only [vMap, fc1tpzVMap] at hval
      rw [Fin.val_natAdd, Fin.val_natAdd] at hval
      exact Fin.ext (by omega)
    have hemb_inj : Function.Injective emb_out := by
      intro x₁' x₂' hEq
      have h1 := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
      have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
      exact Subtype.ext (Subtype.mk.inj h2)
    have hNodup_K1 : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hNodup_K1_map
    have hNodup_K' : (K₁.tets.flatMap emit).Nodup := List.Nodup.of_map zhTetFinset hBase_2
    have hEmit_uniq : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, ∀ t' ∈ emit t₁, t' ∈ emit t₂ → t₁ = t₂ := by
      obtain ⟨_, hPairDisj⟩ := List.nodup_flatMap.mp hNodup_K'
      intro t₁ ht₁ t₂ ht₂ t' ht'1 ht'2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht₁
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht₂
      by_cases hij : i = j
      · subst hij; rfl
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hDisj := List.pairwise_iff_getElem.mp hPairDisj i j hi hj hlt
          exact absurd ht'2 (hDisj ht'1)
        · have hDisj := List.pairwise_iff_getElem.mp hPairDisj j i hj hi hgt
          exact absurd ht'1 (hDisj ht'2)
    have hPi_v_eval : ∀ i : Fin C_ann.card,
        π (Pi.single v (1 : ℝ)) (vAnn i) = ι_surf (Pi.single u 1) i := by
      intro i
      dsimp only [π, fc1tpzPi, v, vMap, fc1tpzVMap]
      rw [Fintype.linearCombination_apply_single, one_smul]
      dsimp only [fc1tpzVertVec]
      rw [Fin.addCases_right]
      dsimp only [fc1tEmbedSub, LinearMap.coe_mk, AddHom.coe_mk, vAnn]
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      · intro j _ hji
        have hne_v : (C_ann.equivFin.symm i).1 ≠ (C_ann.equivFin.symm j).1 :=
          fun h => hji.symm (hvAnn_inj h)
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne_v, mul_zero]
      · intro hi_univ
        exact absurd (Finset.mem_univ i) hi_univ
    have hv_carr_t' : ∀ t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂),
        v ∈ zhTetFinset t' →
        Pi.single v (1 : ℝ) ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t') := by
      intro t' hv_t'
      refine ⟨fun q => ?_, ?_, fun q hq_not => ?_⟩
      · by_cases hqv : q = v
        · subst hqv; rw [Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne hqv]
      · rw [Finset.sum_eq_single v]
        · rw [Pi.single_eq_same]
        · intro q _ hqv; rw [Pi.single_eq_of_ne hqv]
        · intro hv_u; exact absurd (Finset.mem_univ v) hv_u
      · have hqv : q ≠ v := fun h => hq_not (h ▸ hv_t')
        rw [Pi.single_eq_of_ne hqv]
    have hv_implies_Tab : ∀ t₁ ∈ K₁.tets,
        ∀ t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂),
        v ∈ zhTetFinset t' →
        π '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t₁) →
        t₁ ∈ T_ab := by
      intro t₁ ht₁ t' hv_t' hImgSub
      have hPi_mem : π (Pi.single v (1 : ℝ)) ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
        hImgSub ⟨Pi.single v 1, hv_carr_t' t' hv_t', rfl⟩
      have hva_t₁ : va ∈ zhTetFinset t₁ := by
        by_contra hna
        have h0 := hPi_mem.2.2 va hna
        rw [hPi_v_eval a] at h0
        linarith
      have hvb_t₁ : vb ∈ zhTetFinset t₁ := by
        by_contra hnb
        have h0 := hPi_mem.2.2 vb hnb
        rw [hPi_v_eval b] at h0
        linarith
      refine List.mem_filter.mpr ⟨ht₁, decide_eq_true ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hva_t₁
      · rw [Finset.mem_singleton.mp hx']
        exact hvb_t₁
    let emit_v : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List _ :=
      fun t₁ => (emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))
    have hEmit_v_zero : ∀ t₁ ∈ K₁.tets, t₁ ∉ T_ab.toFinset → (emit_v t₁).length = 0 := by
      intro t₁ ht₁ ht₁_not
      by_contra hne0
      obtain ⟨t', ht'_filt⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne0)
      rcases List.mem_filter.mp ht'_filt with ⟨ht'_emit, hv_t'_b⟩
      have ht'_K' : t' ∈ K₁.tets.flatMap emit := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩
      obtain ⟨t₂, ht₂_K1, ht'_emit2, _, _, hImg2⟩ := hCarr_4 t' ht'_K'
      have hEq12 : t₁ = t₂ := hEmit_uniq t₁ ht₁ t₂ ht₂_K1 t' ht'_emit ht'_emit2
      subst hEq12
      exact ht₁_not (List.mem_toFinset.mpr (hv_implies_Tab t₁ ht₁ t' (of_decide_eq_true hv_t'_b) hImg2))
    let inC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List (Fin C_ann.card) :=
      fun t₁ => (List.finRange C_ann.card).filter (fun i =>
        @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _))
    let outC_of : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List {w : Fin K₁.n // w ∉ C_ann} :=
      fun t₁ => (List.finRange K₁.n).filterMap (fun w =>
        @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
          (fun hw => some ⟨w, hw.2⟩) (fun _ => none))
    have hinC_props : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
        (inC_of t₁).Nodup ∧
        (inC_of t₁).Pairwise (· < ·) ∧
        (∀ i : Fin C_ann.card, i ∈ inC_of t₁ ↔ vAnn i ∈ zhTetFinset t₁ ∩ C_ann) := by
      intro t₁
      refine ⟨(List.nodup_finRange _).filter _,
              List.Pairwise.filter _ (List.pairwise_lt_finRange _), ?_⟩
      intro i
      simp only [inC_of, List.mem_filter, List.mem_finRange, true_and,
        @decide_eq_true_eq _ (Classical.propDecidable _), Finset.mem_inter]
      exact ⟨fun h => ⟨h, hvAnn_mem i⟩, fun h => h.1⟩
    have houtC_props : ∀ t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
        (outC_of t₁).Nodup ∧
        (∀ x : {w : Fin K₁.n // w ∉ C_ann}, x ∈ outC_of t₁ ↔ x.1 ∈ zhTetFinset t₁ \ C_ann) ∧
        (outC_of t₁).length = (zhTetFinset t₁ \ C_ann).card := by
      intro t₁
      have hnd : (outC_of t₁).Nodup := by
        refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
        intro w₁ w₂ z h1 h2
        split_ifs at h1 h2 with hw1 hw2
        · rw [Option.mem_some_iff] at h1 h2
          exact Subtype.mk.inj (h1.trans h2.symm)
        · simp at h2
        · simp at h1
        · simp at h1
      have hmem : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, x ∈ outC_of t₁ ↔ x.1 ∈ zhTetFinset t₁ \ C_ann := by
        intro x
        simp only [outC_of, List.mem_filterMap, List.mem_finRange, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨w, h_dite⟩
          split_ifs at h_dite with hw
          have hwx : w = x.1 := congrArg Subtype.val (Option.some.inj h_dite)
          rw [← hwx]
          exact hw
        · rintro ⟨hx_t, hx_not⟩
          refine ⟨x.1, ?_⟩
          rw [dif_pos ⟨hx_t, hx_not⟩]
      have hlen : (outC_of t₁).length = (zhTetFinset t₁ \ C_ann).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        have htf_eq : (outC_of t₁).toFinset =
            (zhTetFinset t₁ \ C_ann).attach.image
              (fun z => (⟨z.1, (Finset.mem_sdiff.mp z.2).2⟩ : {w : Fin K₁.n // w ∉ C_ann})) := by
          apply Finset.ext; intro x
          simp only [List.mem_toFinset, hmem, Finset.mem_image, Finset.mem_attach, true_and]
          exact ⟨fun hx => ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, x.2⟩⟩, Subtype.ext rfl⟩,
                 fun ⟨z, hz⟩ => hz ▸ z.2⟩
        rw [htf_eq, Finset.card_image_of_injective, Finset.card_attach]
        intro z₁ z₂ hz
        exact Subtype.ext (Subtype.mk.inj hz)
      exact ⟨hnd, hmem, hlen⟩
    have hk_0 : k₀ < ch.length := by omega
    let u_next : Fin N₂ := ch[k₀ + 1]'hk₀_lt
    let q_star : Fin (fc1tpzNOut C_ann + N₂) := vMap u_next
    have hu_ne_next : u ≠ u_next := by
      intro hEq
      have hidx := (hch_nodup.getElem_inj_iff (i := k₀) (j := k₀ + 1) (hi := hk_0) (hj := hk₀_lt)).mp
        ((hch_u hk_0).trans hEq)
      omega
    have hq_star_ne_v : q_star ≠ v := fun h => hu_ne_next (hvMap_inj h).symm
    have hq_star_C2 : q_star ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u_next)
    have hdTri_σ_card : (dTriFinset σ).card = 3 := by
      obtain ⟨h12, h23, h31⟩ := hTri_distinct σ hσ_mem
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h31.symm⟩
    have hNodup_tris_ann : tris_ann.Nodup := List.Nodup.of_map dTriFinset hNodup_F1
    have hdTri_inj : ∀ σ₁ ∈ tris_ann, ∀ σ₂ ∈ tris_ann, dTriFinset σ₁ = dTriFinset σ₂ → σ₁ = σ₂ :=
      (List.nodup_map_iff_inj_on hNodup_tris_ann).mp hNodup_F1
    have hFlank_emit : ∀ t₁ ∈ T_ab, zhTetFinset t₁ ∩ C_ann = (dTriFinset σ).image vAnn →
        (emit_v t₁).length = d₂ ∧
        (q_star ∈ surf2Verts (fc1tpzNOut C_ann + N₂) lkTris) ∧
        (∀ (w : Fin K₁.n) (hw : w ∉ C_ann), w ∈ zhTetFinset t₁ →
          ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ q_star ∈ g) := by
      intro t₁ ht₁_Tab hInt_σ
      have ht₁_K1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_Tab).1
      obtain ⟨hin_nd, _, hin_mem⟩ := hinC_props t₁
      obtain ⟨_, hout_mem, hout_len⟩ := houtC_props t₁
      have hin_tf : (inC_of t₁).toFinset = dTriFinset σ := by
        apply Finset.ext; intro i
        rw [List.mem_toFinset, hin_mem i, hInt_σ]
        simp only [Finset.mem_image]
        exact ⟨fun ⟨j, hj, hEq⟩ => hvAnn_inj hEq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      have hin_len : (inC_of t₁).length = 3 := by
        rw [← List.toFinset_card_of_nodup hin_nd, hin_tf, hdTri_σ_card]
      have hout_len1 : (outC_of t₁).length = 1 := by
        rw [hout_len]
        have hsum := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
        rw [hCard4_K1 t₁ ht₁_K1, hInt_σ, Finset.card_image_of_injective _ hvAnn_inj, hdTri_σ_card] at hsum
        omega
      rcases h_in : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩
      · simp [h_in] at hin_len
      · simp [h_in] at hin_len
      · simp [h_in] at hin_len
      · rcases h_out : outC_of t₁ with _ | ⟨w_out, _ | ⟨w₂', tl_out⟩⟩
        · simp [h_out] at hout_len1
        · have hTriple_eq : ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) = dTriFinset σ := by
            rw [← hin_tf, h_in]
            simp
          let pred_find : CombTri C_ann.card → Bool := fun σ' =>
            @decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
              (Classical.propDecidable _)
          have hFind_isSome : (tris_ann.find? pred_find).isSome := by
            rw [List.find?_isSome]
            refine ⟨σ, hσ_mem, ?_⟩
            dsimp only [pred_find]
            rw [@decide_eq_true_eq _ (Classical.propDecidable _), hTriple_eq]
          rcases hFind_eq : tris_ann.find? pred_find with _ | σ_f
          · rw [hFind_eq] at hFind_isSome; simp at hFind_isSome
          · have hσ_f_mem : σ_f ∈ tris_ann := List.mem_of_find?_eq_some hFind_eq
            have hσ_f_pred : pred_find σ_f = true := List.find?_some hFind_eq
            dsimp only [pred_find] at hσ_f_pred
            rw [@decide_eq_true_eq _ (Classical.propDecidable _), hTriple_eq] at hσ_f_pred
            have hσ_f_eq : σ_f = σ := hdTri_inj σ_f hσ_f_mem σ hσ_mem hσ_f_pred
            rw [hσ_f_eq] at hFind_eq
            let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
            let mk_t3 : CombTri N₂ → _ := fun τ =>
              if posOri then
                (emb_out w_out, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
              else
                (emb_out w_out, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
            have hEmit_eq : emit t₁ = (cut2epPatchTris σ tris₂ ι_surf).map mk_t3 := by
              dsimp only [emit, cut2epzEmitTet]
              rw [show (List.finRange C_ann.card).filter (fun i =>
                    @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) =
                    [i₀, i₁, i₂] from h_in,
                  show (List.finRange K₁.n).filterMap (fun w =>
                    @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
                      (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) =
                    [w_out] from h_out]
              dsimp only
              rw [Subsingleton.elim (fun i j : Fin C_ann.card => Classical.propDecidable (i = j))
                    (instDecidableEqFin C_ann.card)]
              rw [show tris_ann.find? pred_find = some σ from hFind_eq]
              dsimp only
              congr 1
              funext τ
              by_cases hOri : posOri = true <;> simp [mk_t3, posOri, vAnn, emb_out, vMap, hOri]
            have hzh_mk3 : ∀ τ : CombTri N₂,
                zhTetFinset (mk_t3 τ) = {emb_out w_out, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
              intro τ
              dsimp only [mk_t3]
              cases posOri
              · apply Finset.ext; intro q
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                       fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
              · rfl
            have hv_mk3_iff : ∀ τ : CombTri N₂, v ∈ zhTetFinset (mk_t3 τ) ↔ u ∈ dTriFinset τ := by
              intro τ
              rw [hzh_mk3 τ]
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (h0 | h1 | h2 | h3)
                · exact absurd h0.symm (hEmb_ne_vMap w_out u)
                · exact Or.inl (hvMap_inj h1)
                · exact Or.inr (Or.inl (hvMap_inj h2))
                · exact Or.inr (Or.inr (hvMap_inj h3))
              · rintro (rfl | rfl | rfl)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
            have hLen_d2 : (emit_v t₁).length = d₂ := by
              dsimp only [emit_v]
              rw [hEmit_eq, List.filter_map, List.length_map, ← hPatchDeg]
              congr 1
              refine List.filter_congr fun τ _ => ?_
              rw [Bool.eq_iff_iff]
              simp only [Function.comp_apply, decide_eq_true_eq]
              exact hv_mk3_iff τ
            obtain ⟨τ₀, hτ₀_mem, hτ₀_sub⟩ := hHub_τ₀ hk₀_lt
            let t'_τ₀ := mk_t3 τ₀
            have ht'_τ₀_K' : t'_τ₀ ∈ K₁.tets.flatMap emit :=
              List.mem_flatMap.mpr ⟨t₁, ht₁_K1, hEmit_eq ▸ List.mem_map.mpr ⟨τ₀, hτ₀_mem, rfl⟩⟩
            have hu_τ₀ : u ∈ dTriFinset τ₀ := hτ₀_sub (Finset.mem_insert_self u {u_next})
            have hunext_τ₀ : u_next ∈ dTriFinset τ₀ :=
              hτ₀_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self u_next)))
            have hv_t'τ₀ : v ∈ zhTetFinset t'_τ₀ := (hv_mk3_iff τ₀).mpr hu_τ₀
            let g_τ₀ := zhTetFinset t'_τ₀ \ {v}
            have hg_τ₀_lk : g_τ₀ ∈ lkTris :=
              List.mem_map.mpr ⟨t'_τ₀, List.mem_filter.mpr ⟨ht'_τ₀_K', decide_eq_true hv_t'τ₀⟩, rfl⟩
            have hqstar_gτ₀ : q_star ∈ g_τ₀ := by
              refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hq_star_ne_v⟩
              rw [hzh_mk3 τ₀]
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hunext_τ₀ ⊢
              rcases hunext_τ₀ with h1 | h2 | h3
              · exact Or.inr (Or.inl (congrArg vMap h1))
              · exact Or.inr (Or.inr (Or.inl (congrArg vMap h2)))
              · exact Or.inr (Or.inr (Or.inr (congrArg vMap h3)))
            have hqstar_verts : q_star ∈ surf2Verts (fc1tpzNOut C_ann + N₂) lkTris :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ q_star, g_τ₀, hg_τ₀_lk, hqstar_gτ₀⟩
            refine ⟨hLen_d2, hqstar_verts, ?_⟩
            intro w hw hw_t₁
            have hw_in_out : (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC_of t₁ :=
              (hout_mem ⟨w, hw⟩).mpr (Finset.mem_sdiff.mpr ⟨hw_t₁, hw⟩)
            rw [h_out, List.mem_singleton] at hw_in_out
            refine ⟨g_τ₀, hg_τ₀_lk, ?_, hqstar_gτ₀⟩
            rw [hw_in_out]
            refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr (hEmb_ne_vMap w_out u)⟩
            rw [hzh_mk3 τ₀]
            exact Finset.mem_insert_self (emb_out w_out) _
        · simp [h_out] at hout_len1
      · simp [h_in] at hin_len
    have hC2_emit : ∀ t₁ ∈ T_ab, t₁ ≠ t_neg → t₁ ≠ t_pos →
        (emit_v t₁).length = 2 ∧
        (∀ (w : Fin K₁.n) (hw : w ∉ C_ann), w ∈ zhTetFinset t₁ →
          ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ q_star ∈ g) := by
      intro t₁ ht₁_Tab hne_neg hne_pos
      have ht₁_K1 : t₁ ∈ K₁.tets := (List.mem_filter.mp ht₁_Tab).1
      have hInt_2 := hInt_c2 t₁ ht₁_Tab hne_neg hne_pos
      obtain ⟨hin_nd, hin_lt, hin_mem⟩ := hinC_props t₁
      obtain ⟨_, hout_mem, hout_len⟩ := houtC_props t₁
      have hin_tf : (inC_of t₁).toFinset = {a, b} := by
        apply Finset.ext; intro i
        rw [List.mem_toFinset, hin_mem i, hInt_2]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h1 | h2; exact Or.inl (hvAnn_inj h1); exact Or.inr (hvAnn_inj h2),
               fun h => by
                 rcases h with rfl | rfl
                 · exact Or.inl rfl
                 · exact Or.inr rfl⟩
      have hin_len : (inC_of t₁).length = 2 := by
        rw [← List.toFinset_card_of_nodup hin_nd, hin_tf, Finset.card_pair hab_ne]
      have hout_len2 : (outC_of t₁).length = 2 := by
        rw [hout_len]
        have hsum := Finset.card_sdiff_add_card_inter (zhTetFinset t₁) C_ann
        rw [hCard4_K1 t₁ ht₁_K1, hInt_2, Finset.card_pair hva_ne_vb] at hsum
        omega
      rcases h_in : inC_of t₁ with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, tl_in⟩⟩⟩
      · simp [h_in] at hin_len
      · simp [h_in] at hin_len
      · rcases h_out : outC_of t₁ with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨x_c, tl_out⟩⟩⟩
        · simp [h_out] at hout_len2
        · simp [h_out] at hout_len2
        · rw [h_in] at hin_lt hin_tf
          have hi01_lt : i₀ < i₁ := (List.pairwise_cons.mp hin_lt).1 i₁ (by simp)
          have hi0_mem : i₀ ∈ ({a, b} : Finset (Fin C_ann.card)) := by rw [← hin_tf]; simp
          have hi1_mem : i₁ ∈ ({a, b} : Finset (Fin C_ann.card)) := by rw [← hin_tf]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi0_mem hi1_mem
          have hi_ab : i₀ = a ∧ i₁ = b := by
            rcases hi0_mem with h0a | h0b <;> rcases hi1_mem with h1a | h1b
            · rw [h0a, h1a] at hi01_lt; exact absurd hi01_lt (lt_irrefl a)
            · exact ⟨h0a, h1b⟩
            · rw [h0b, h1a] at hi01_lt; exact absurd (lt_trans hab_lt hi01_lt) (lt_irrefl a)
            · rw [h0b, h1b] at hi01_lt; exact absurd hi01_lt (lt_irrefl b)
          rw [hi_ab.1, hi_ab.2] at h_in
          let w₀ := if zhTetHasOrientedFace t₁ x_b.1 va vb then x_a else x_b
          let w₁ := if zhTetHasOrientedFace t₁ x_b.1 va vb then x_b else x_a
          let mk_t2 : Fin (ch.length - 1) → _ := fun k =>
            (emb_out w₀, emb_out w₁,
             vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
          have hEmit_eq : emit t₁ = (List.finRange (ch.length - 1)).map mk_t2 := by
            dsimp only [emit, cut2epzEmitTet]
            rw [show (List.finRange C_ann.card).filter (fun i =>
                  @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) =
                  [a, b] from h_in,
                show (List.finRange K₁.n).filterMap (fun w =>
                  @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
                    (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) =
                  [x_a, x_b] from h_out]
            dsimp only [mk_t2, ch, emb_out, vMap]
            congr 1
            funext k
            by_cases hOri : zhTetHasOrientedFace t₁ x_b.1 va vb = true <;>
              simp [w₀, w₁, va, vb, vAnn, hOri]
          have hk_prev_lt : k₀ - 1 < ch.length - 1 := by omega
          have hk_cur_lt : k₀ < ch.length - 1 := by omega
          let k_prev : Fin (ch.length - 1) := ⟨k₀ - 1, hk_prev_lt⟩
          let k_cur : Fin (ch.length - 1) := ⟨k₀, hk_cur_lt⟩
          have hk_ne : k_prev ≠ k_cur := by
            intro h; have := congrArg Fin.val h; dsimp [k_prev, k_cur] at this; omega
          have hv_mk2_iff : ∀ k : Fin (ch.length - 1),
              v ∈ zhTetFinset (mk_t2 k) ↔ (k = k_prev ∨ k = k_cur) := by
            intro k
            dsimp only [mk_t2, zhTetFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h0 | h1 | h2 | h3)
              · exact absurd h0.symm (hEmb_ne_vMap w₀ u)
              · exact absurd h1.symm (hEmb_ne_vMap w₁ u)
              · have hu_eq : ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) = ch[k₀]'hk_0 :=
                  (hvMap_inj h2).symm.trans (hch_u hk_0).symm
                have hval := (hch_nodup.getElem_inj_iff
                  (hi := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) (hj := hk_0)).mp hu_eq
                exact Or.inr (Fin.ext hval)
              · have hu_eq : ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) = ch[k₀]'hk_0 :=
                  (hvMap_inj h3).symm.trans (hch_u hk_0).symm
                have hval := (hch_nodup.getElem_inj_iff
                  (hi := Nat.add_lt_of_lt_sub k.isLt) (hj := hk_0)).mp hu_eq
                exact Or.inl (Fin.ext (by dsimp only [k_prev]; omega))
            · rintro (rfl | rfl)
              · refine Or.inr (Or.inr (Or.inr ?_))
                have htmp : ch[k_prev.val + 1]'(Nat.add_lt_of_lt_sub k_prev.isLt) = ch[k₀]'hk_0 := by
                  congr 1
                  dsimp only [k_prev]
                  omega
                exact congrArg vMap (htmp.trans (hch_u hk_0)).symm
              · refine Or.inr (Or.inr (Or.inl ?_))
                exact congrArg vMap (hch_u _).symm
          have hLen_2 : (emit_v t₁).length = 2 := by
            dsimp only [emit_v]
            rw [hEmit_eq, List.filter_map, List.length_map]
            let L_k := (List.finRange (ch.length - 1)).filter
              ((fun t' => decide (v ∈ zhTetFinset t')) ∘ mk_t2)
            have hLk_nd : L_k.Nodup := (List.nodup_finRange _).filter _
            have hLk_tf : L_k.toFinset = {k_prev, k_cur} := by
              apply Finset.ext; intro k
              simp only [L_k, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                Function.comp_apply, decide_eq_true_eq, hv_mk2_iff,
                Finset.mem_insert, Finset.mem_singleton]
            rw [← List.toFinset_card_of_nodup hLk_nd, hLk_tf, Finset.card_pair hk_ne]
          let t'_cur := mk_t2 k_cur
          have ht'_cur_K' : t'_cur ∈ K₁.tets.flatMap emit :=
            List.mem_flatMap.mpr ⟨t₁, ht₁_K1,
              hEmit_eq ▸ List.mem_map.mpr ⟨k_cur, List.mem_finRange k_cur, rfl⟩⟩
          have hv_t'cur : v ∈ zhTetFinset t'_cur := (hv_mk2_iff k_cur).mpr (Or.inr rfl)
          let g_cur := zhTetFinset t'_cur \ {v}
          have hg_cur_lk : g_cur ∈ lkTris :=
            List.mem_map.mpr ⟨t'_cur, List.mem_filter.mpr ⟨ht'_cur_K', decide_eq_true hv_t'cur⟩, rfl⟩
          have hqstar_gcur : q_star ∈ g_cur := by
            refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hq_star_ne_v⟩
            dsimp only [t'_cur, mk_t2, k_cur, q_star, u_next, zhTetFinset]
            simp
          refine ⟨hLen_2, ?_⟩
          intro w hw hw_t₁
          have hw_in_out : (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC_of t₁ :=
            (hout_mem ⟨w, hw⟩).mpr (Finset.mem_sdiff.mpr ⟨hw_t₁, hw⟩)
          rw [h_out] at hw_in_out
          have hw_w01 : (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) = w₀ ∨
              (⟨w, hw⟩ : {w : Fin K₁.n // w ∉ C_ann}) = w₁ := by
            dsimp only [w₀, w₁]
            cases zhTetHasOrientedFace t₁ x_b.1 va vb <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_in_out <;>
              rcases hw_in_out with rfl | rfl <;> simp
          refine ⟨g_cur, hg_cur_lk, ?_, hqstar_gcur⟩
          refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr (hEmb_ne_vMap ⟨w, hw⟩ u)⟩
          dsimp only [g_cur, t'_cur, mk_t2, zhTetFinset]
          rcases hw_w01 with h0 | h1
          · rw [h0]; simp
          · rw [h1]; simp
        · simp [h_out] at hout_len2
      · simp [h_in] at hin_len
    obtain ⟨hLen_neg, _, hAdj_neg⟩ := hFlank_emit t_neg ht_neg_Tab hInt_neg
    obtain ⟨hLen_pos, hqstar_verts, hAdj_pos⟩ := hFlank_emit t_pos ht_pos_Tab hInt_pos
    have hqstar_eq_mem : q_star ∈ surf2Verts (fc1tpzNOut C_ann + N₂) lkTris ∩ C'₂ :=
      Finset.mem_inter.mpr ⟨hqstar_verts, hq_star_C2⟩
    have hAdj_all_Tab : ∀ t₁ ∈ T_ab, ∀ (w : Fin K₁.n) (hw : w ∉ C_ann), w ∈ zhTetFinset t₁ →
        ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ q_star ∈ g := by
      intro t₁ ht₁ w hw hw_t₁
      by_cases h1 : t₁ = t_neg
      · subst h1; exact hAdj_neg w hw hw_t₁
      · by_cases h2 : t₁ = t_pos
        · subst h2; exact hAdj_pos w hw hw_t₁
        · exact (hC2_emit t₁ ht₁ h1 h2).2 w hw hw_t₁
    have hOff_eq_img :
        surf2Verts (fc1tpzNOut C_ann + N₂) lkTris \ C'₂ =
          W_out.attach.image (fun x => emb_out ⟨x.1, (Finset.mem_filter.mp x.2).2.1⟩) := by
      apply Finset.ext; intro q
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨hq_V, hq_not_C2⟩
        rcases Finset.mem_filter.mp hq_V with ⟨_, g, hg_lk, hq_g⟩
        rcases List.mem_map.mp hg_lk with ⟨t', ht'_filt, rfl⟩
        rcases List.mem_filter.mp ht'_filt with ⟨ht'_K', hv_t'_b⟩
        have hv_t' : v ∈ zhTetFinset t' := of_decide_eq_true hv_t'_b
        obtain ⟨t₁, ht₁_K1, _, _, hOff_t', hImg_t'⟩ := hCarr_4 t' ht'_K'
        have ht₁_Tab : t₁ ∈ T_ab := hv_implies_Tab t₁ ht₁_K1 t' hv_t' hImg_t'
        have hq_t'_off : q ∈ zhTetFinset t' \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq_g).1, hq_not_C2⟩
        have hq_img : q ∈ (zhTetFinset t₁ \ C_ann).attach.image
            (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) :=
          Eq.mp (congrArg (q ∈ ·) hOff_t') hq_t'_off
        rcases Finset.mem_image.mp hq_img with ⟨z, _, hq_eq⟩
        rcases Finset.mem_sdiff.mp z.2 with ⟨hz_t₁, hz_not_C⟩
        have hz_Wout : z.1 ∈ W_out :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, hz_not_C, t₁, ht₁_Tab, hz_t₁⟩
        exact ⟨⟨z.1, hz_Wout⟩, hq_eq⟩
      · rintro ⟨x, rfl⟩
        rcases Finset.mem_filter.mp x.2 with ⟨_, hx_not_C, t₁, ht₁_Tab, hx_t₁⟩
        obtain ⟨g, hg_lk, hx_g, _⟩ := hAdj_all_Tab t₁ ht₁_Tab x.1 hx_not_C hx_t₁
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hx_g⟩,
               hEmb_not_C2 ⟨x.1, hx_not_C⟩⟩
    have hOutCard : (surf2Verts (fc1tpzNOut C_ann + N₂) lkTris \ C'₂).card = m_E := by
      rw [hOff_eq_img, Finset.card_image_of_injective, Finset.card_attach, hWout_card]
      intro x₁' x₂' hEq
      exact Subtype.ext (Subtype.mk.inj (hemb_inj hEq))
    have hReach : ∀ q ∈ surf2Verts (fc1tpzNOut C_ann + N₂) lkTris \ C'₂,
        ∃ q' ∈ surf2Verts (fc1tpzNOut C_ann + N₂) lkTris ∩ C'₂,
          Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q' := by
      intro q hq
      rw [hOff_eq_img] at hq
      rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
      rcases Finset.mem_filter.mp x.2 with ⟨_, hx_not_C, t₁, ht₁_Tab, hx_t₁⟩
      obtain ⟨g, hg_lk, hx_g, hqstar_g⟩ := hAdj_all_Tab t₁ ht₁_Tab x.1 hx_not_C hx_t₁
      exact ⟨q_star, hqstar_eq_mem, Relation.ReflTransGen.single ⟨g, hg_lk, hx_g, hqstar_g⟩⟩
    have hNodup_Tab : T_ab.Nodup := hNodup_K1.filter _
    have hSub_flank : ({t_neg, t_pos} : Finset _) ⊆ T_ab.toFinset := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact List.mem_toFinset.mpr ht_neg_Tab
      · rw [Finset.mem_singleton.mp ht']
        exact List.mem_toFinset.mpr ht_pos_Tab
    have hLen_total : lkTris.length = 2 * d₂ + 2 * (m_E - 2) := by
      dsimp only [lkTris]
      rw [List.length_map]
      have hFlat : ((K₁.tets.flatMap emit).filter (fun t' => decide (v ∈ zhTetFinset t'))).length =
          (K₁.tets.map (fun t₁ => (emit_v t₁).length)).sum := by
        rw [List.filter_flatMap, List.length_flatMap]
      rw [hFlat, ← List.sum_toFinset _ hNodup_K1]
      have hSub_Tab : T_ab.toFinset ⊆ K₁.tets.toFinset := by
        intro t ht
        exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
      rw [← Finset.sum_subset hSub_Tab (fun t ht hnot => hEmit_v_zero t (List.mem_toFinset.mp ht) hnot)]
      rw [← Finset.sum_sdiff hSub_flank]
      have hSum_c2 : ∑ t₁ ∈ T_ab.toFinset \ {t_neg, t_pos}, (emit_v t₁).length = (m_E - 2) * 2 := by
        have hEach2 : ∀ t₁ ∈ T_ab.toFinset \ {t_neg, t_pos}, (emit_v t₁).length = 2 := by
          intro t₁ ht₁
          rcases Finset.mem_sdiff.mp ht₁ with ⟨ht₁_tf, ht₁_not2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₁_not2
          exact (hC2_emit t₁ (List.mem_toFinset.mp ht₁_tf) ht₁_not2.1 ht₁_not2.2).1
        rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hSub_flank,
          List.toFinset_card_of_nodup hNodup_Tab, Finset.card_pair ht_ne]
      have hSum_flank : ∑ t₁ ∈ ({t_neg, t_pos} : Finset _), (emit_v t₁).length = d₂ + d₂ := by
        rw [Finset.sum_pair ht_ne, hLen_neg, hLen_pos]
      rw [hSum_c2, hSum_flank]
      omega
    exact ⟨hOutCard, hReach, hLen_total⟩
  
  
  
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
    K' C'₂ F₁_std F₂_std vAnn
    u a b hab_lt hab_bdry hab_dir ha_pos hb_pos hu_carr
    v d₂ m_E lkTris
  obtain ⟨hProper, _hs2, _hCann_comp, hCann_sub, hAnn, hFann_iff,
    _hCyc_m_T, _hCyc_p_T, _hInt_not_bdry, _hzm_per, _hzp_per,
    _hzm_seg, _hzp_seg, _hh1_X0, _hh1_star, hFlank_X0,
    _hSubdiv0, hStar_disj, _hSph_rest⟩ := hPrep
  obtain ⟨_hr2_lo, _hr2_r3, _hr3_hi, _hc1_lo, _hc1_hi,
    hMan1,
    _hPreconn, _hInj_K1, _hImg_K1,
    _hCl_m, _hCl_p, _hCl_S,
    _hDisj_mp, _hDisj_mS, _hDisj_pS,
    _hBdry_eq, _hImg_m, _hImg_p, _hShell12, _hSub_M1, _hSafe_a,
    _hCont_psi, _hCont_y2, _hy2_phi1, _hHomot_G, _hSlab_m, _hSlab_p,
    _hPsi_zero, _hAff_lm, _hIncomp, _hSurfVerts_X0, _hPsi_c1_iff,
    hNotSub_X0, _hFullEdge_X0, _hVertBdry_X0, hBdrySlice_iff, _hProper_rest⟩ := hProper
  obtain ⟨hmE_ge2, hWout_card,
    ⟨σ, hσ_mem, hab_σ, hσ_uniq, t_neg, ht_neg_Tab, t_pos, ht_pos_Tab,
     ht_ne, hInt_neg, hInt_pos, hInt_c2⟩,
    ⟨w₁, w₂, hw₁_out, hw₂_out, hw_ne, hBdryW_iff⟩⟩ :=
    hS2 K₁ c₁ X₀_1 C_ann h_1 tris_ann cyc_m cyc_p
      hMan1 hCann_sub hAnn hFann_iff hNotSub_X0 hBdrySlice_iff hFlank_X0 hStar_disj
      a b hab_lt hab_bdry
  obtain ⟨hPatchDeg, ⟨k₀, hk₀_pos, hk₀_lt, hch_nodup, hch_u, hHub_τ₀⟩, hPin⟩ :=
    hS3 tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
      hAnn hRef hPatch u a b σ hab_lt hσ_mem hab_σ hσ_uniq hab_dir ha_pos hb_pos hu_carr
  obtain ⟨hOutCard, hReach, hLen⟩ :=
    hS4 K₁ X₀_1 C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf
      hMan1.2.1 hMan1.2.2.1 hAnn.2.2.1 hAnn.2.2.2.1 hCarr hBase
      u a b σ t_neg t_pos k₀ d₂ hab_lt ha_pos hb_pos hσ_mem
      ht_neg_Tab ht_pos_Tab ht_ne hInt_neg hInt_pos hInt_c2
      hWout_card hPatchDeg hk₀_pos hk₀_lt hch_nodup hch_u hHub_τ₀
  obtain ⟨hBdryCard, hBdryWalk⟩ :=
    hS5 K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf hBase
      u a b w₁ w₂ k₀ hab_lt ha_pos hb_pos hw₁_out hw₂_out hw_ne hBdryW_iff
      hk₀_pos hk₀_lt hch_nodup hch_u hPin
  exact ⟨hmE_ge2, hOutCard, hReach, hLen, hBdryCard, hBdryWalk⟩


theorem cut2epzlb_corner_vol_and_reach : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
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
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBaseComplexSpec K₁ C_ann tris_ann N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      (let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
       let C'₂ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C_ann N₂)
       let F₁_std := tris_ann.map dTriFinset
       let F₂_std := tris₂.map dTriFinset
       ∀ (u : Fin N₂) (a : Fin C_ann.card),
         (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
         (a ∈ cyc_m ∨ a ∈ cyc_p) →
         ι_surf (Pi.single u 1) = Pi.single a 1 →
         let v : Fin K'.n := fc1tpzVMap C_ann N₂ u
         let v₀ : Fin K₁.n := (C_ann.equivFin.symm a).1
         let d₁ := (F₁_std.filter (fun f => decide (a ∈ f))).length
         let d₂ := (F₂_std.filter (fun f => decide (u ∈ f))).length
         let lkK₁ := (K₁.tets.filter (fun t₁ => decide (v₀ ∈ zhTetFinset t₁))).map
           (fun t₁ => zhTetFinset t₁ \ {v₀})
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         IsCombDisk2 K₁.n lkK₁ ∧
         d₁ + 1 ≤ (surf2Verts K₁.n lkK₁).card ∧
         2 * d₁ ≤ lkK₁.length ∧
         (surf2Verts K'.n lkTris \ C'₂).card = (surf2Verts K₁.n lkK₁).card - (d₁ + 1) ∧
         (∀ q ∈ surf2Verts K'.n lkTris \ C'₂,
           ∃ q' ∈ surf2Verts K'.n lkTris ∩ C'₂,
             Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q') ∧
         lkTris.length = (lkK₁.length - 2 * d₁) + 2 * d₂) :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 C_ann tris_ann cyc_m cyc_p
    z_m z_p m_sph S_sph ι_sph N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch hCarr hBase
    K' C'₂ F₁_std F₂_std u a hu_bdry ha_bdry hu_eq_a v v₀ d₁ d₂ lkK₁ lkTris
  
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin K'.n := fc1tpzEmbOut C_ann N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C_ann N₂
  let mapVOpt : Fin K₁.n → Option (Fin K'.n) := fc1tpzMapVOpt C_ann N₂ ι_surf
  let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1tpzPi C_ann N₂ ι_surf
  let emit : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
    cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  let em_v : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
    fun t₁ => (emit t₁).filter (fun t' => decide (v ∈ zhTetFinset t'))
  let F_ann := (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
  have hvAnn_inj : Function.Injective vAnn := by
    intro i j hij
    exact C_ann.equivFin.symm.injective (Subtype.ext hij)
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvAnn_equiv : ∀ (z : Fin K₁.n) (hz : z ∈ C_ann),
      vAnn (C_ann.equivFin ⟨z, hz⟩) = z := by
    intro z hz
    simp [vAnn]
  have hv₀_eq : v₀ = vAnn a := rfl
  have hv₀_C : v₀ ∈ C_ann := hvAnn_mem a
  have hemb_inj : Function.Injective emb_out := by
    intro x y hxy
    have h1 := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hxy
    have h2 := (fc1tpzOutFinset C_ann).equivFin.injective h1
    exact Subtype.ext (Subtype.mk.inj h2)
  have hvMap_inj : Function.Injective vMap := Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u' : Fin N₂),
      emb_out x ≠ vMap u' := by
    intro x u' h
    have h1 : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt _ _
    have h2 : (vMap u').val = fc1tpzNOut C_ann + u'.val := Fin.val_natAdd _ _
    have hval : (emb_out x).val = (vMap u').val := congrArg Fin.val h
    omega
  have hemb_not_C'2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
    intro x hx
    obtain ⟨u', _, hEq⟩ := Finset.mem_image.mp hx
    exact hemb_ne_vMap x u' hEq.symm
  have hv_C'2 : v ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  obtain ⟨hSlice, -, -, hCann_X0, hOri₁, hF_ann_iff, hCyc_m_T, hCyc_p_T,
    -, -, -, -, -, -, -, hTwoSided, -, hStarDisj, -⟩ := hPrep
  obtain ⟨-, -, -, -, -, hFC1_K₁, -, -, -, -, -, -, -, -, -, hBdry_K₁,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNotSub_X0, hIndEdge, -⟩ := hSlice
  obtain ⟨-, hTets₁_map_nodup, hCard4_K₁, -, hFaceLen12_K₁, -, hVertLinks_K₁⟩ := hFC1_K₁
  have hTets₁_nodup : K₁.tets.Nodup := List.Nodup.of_map zhTetFinset hTets₁_map_nodup
  obtain ⟨-, -, hF1_nodup, hTri_distinct₁, hSurfVerts₁,
    -, -, -, -, -, -, -, -, -, -, hLk₁, -⟩ := hOri₁
  have hTris₁_nodup : tris_ann.Nodup := List.Nodup.of_map dTriFinset hF1_nodup
  obtain ⟨hOri₂, -, -, hUniqueCorner, -, hChEx, -⟩ := hRef
  obtain ⟨-, -, hF2_nodup, -⟩ := hOri₂
  have hTris₂_nodup : tris₂.Nodup := List.Nodup.of_map dTriFinset hF2_nodup

  
  have hDisk₁ : IsCombDisk2 K₁.n lkK₁ := by
    have hv₀_bdry_carr : Pi.single v₀ 1 ∈ K₁.bdryCarrier := by
      rw [hBdry_K₁]
      rcases ha_bdry with ha_m | ha_p
      · exact Or.inl (Or.inl (hCyc_m_T a ha_m))
      · exact Or.inl (Or.inr (hCyc_p_T a ha_p))
    obtain ⟨f_b, hf_b, hv₀_simp⟩ := hv₀_bdry_carr
    have hv₀_in_fb : v₀ ∈ f_b := by
      by_contra hv₀_not
      have h0 := hv₀_simp.2.2 v₀ hv₀_not
      simp [Pi.single_eq_same] at h0
    exact ((hVertLinks_K₁ v₀).2 ⟨f_b, hf_b, hv₀_in_fb⟩).1

  
  have hdTri_card3 : ∀ σ ∈ tris_ann, (dTriFinset σ).card = 3 := by
    intro σ hσ
    obtain ⟨h12, h23, h31⟩ := hTri_distinct₁ σ hσ
    have h1_out : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin C_ann.card)) := by
      simp [h12, h31.symm]
    have h2_out : σ.2.1 ∉ ({σ.2.2} : Finset (Fin C_ann.card)) := by
      simp [h23]
    simp [dTriFinset, h1_out, h2_out]
  have hF1_card3 : ∀ f ∈ F₁_std, f.card = 3 := by
    intro f hf
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hf
    exact hdTri_card3 σ hσ
  let lkE₁ := (F₁_std.filter (fun f => decide (a ∈ f))).map (fun f => f \ {a})
  let lkV₁ := Finset.univ.filter (fun b : Fin C_ann.card => ∃ s ∈ lkE₁, b ∈ s)
  have hlkE₁_len : lkE₁.length = d₁ := List.length_map _
  have hlkE₁_nodup : lkE₁.Nodup := by
    have hSub_nd : (F₁_std.filter (fun f => decide (a ∈ f))).Nodup := hF1_nodup.filter _
    rw [List.nodup_map_iff_inj_on hSub_nd]
    intro f₁ hf₁ f₂ hf₂ hEq
    have ha₁ : a ∈ f₁ := by
      have := (List.mem_filter.mp hf₁).2
      exact decide_eq_true_eq.mp this
    have ha₂ : a ∈ f₂ := by
      have := (List.mem_filter.mp hf₂).2
      exact decide_eq_true_eq.mp this
    ext x
    by_cases hxa : x = a
    · subst hxa; exact ⟨fun _ => ha₂, fun _ => ha₁⟩
    · have hx_iff : x ∈ f₁ \ {a} ↔ x ∈ f₂ \ {a} := by rw [hEq]
      simpa [Finset.mem_sdiff, Finset.mem_singleton, hxa] using hx_iff
  have hlkE₁_props : ∀ s ∈ lkE₁, s.card = 2 ∧ s ⊆ lkV₁ := by
    intro s hs
    obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hf_in, ha_dec⟩ := List.mem_filter.mp hf_filt
    have ha_f : a ∈ f := decide_eq_true_eq.mp ha_dec
    have hf3 : f.card = 3 := hF1_card3 f hf_in
    refine ⟨?_, ?_⟩
    · have hsub : ({a} : Finset (Fin C_ann.card)) ⊆ f := Finset.singleton_subset_iff.mpr ha_f
      rw [Finset.card_sdiff_of_subset hsub, hf3, Finset.card_singleton]
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, f \ {a}, hs, hb⟩
  have hLk₁_at_a := (hLk₁ a).2.1 ha_bdry
  have hlkV₁_card : lkV₁.card = d₁ + 1 := by
    let k₁ := (lkV₁.filter (fun b =>
      (lkE₁.filter (fun s => decide (b ∈ s))).length = 1)).card
    have hk₁_eq2 : k₁ = 2 := hLk₁_at_a.1
    let T_inc : ℕ := ∑ s ∈ lkE₁.toFinset, ∑ b ∈ lkV₁, (if b ∈ s then (1 : ℕ) else 0)
    have hT_row : T_inc = 2 * d₁ := by
      dsimp only [T_inc]
      have hEach : ∀ s ∈ lkE₁.toFinset,
          (∑ b ∈ lkV₁, (if b ∈ s then (1 : ℕ) else 0)) = 2 := by
        intro s hs_tf
        obtain ⟨hs_card, hs_sub⟩ := hlkE₁_props s (List.mem_toFinset.mp hs_tf)
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : lkV₁.filter (fun b => b ∈ s) = s := by
          ext b
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hb => ⟨hs_sub hb, hb⟩⟩
        rw [hFiltEq, hs_card]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul,
        List.toFinset_card_of_nodup hlkE₁_nodup, hlkE₁_len, mul_comm]
    have hT_col : T_inc + k₁ = 2 * lkV₁.card := by
      have hSwap : T_inc = ∑ b ∈ lkV₁,
          (lkE₁.filter (fun s => decide (b ∈ s))).length := by
        dsimp only [T_inc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_boole]
        norm_cast
        have hFiltEq : lkE₁.toFinset.filter (fun s => b ∈ s) =
            (lkE₁.filter (fun s => decide (b ∈ s))).toFinset := by
          ext s
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [hFiltEq, List.toFinset_card_of_nodup (hlkE₁_nodup.filter _)]
      have hk₁_sum : k₁ = ∑ b ∈ lkV₁,
          (if (lkE₁.filter (fun s => decide (b ∈ s))).length = 1 then (1 : ℕ) else 0) := by
        rw [Finset.sum_boole]
        rfl
      rw [hSwap, hk₁_sum, ← Finset.sum_add_distrib]
      have hTwo : ∀ b ∈ lkV₁,
          (lkE₁.filter (fun s => decide (b ∈ s))).length +
            (if (lkE₁.filter (fun s => decide (b ∈ s))).length = 1 then 1 else 0) = 2 := by
        intro b hb
        have hb_deg := hLk₁_at_a.2 b hb
        change (lkE₁.filter (fun s => decide (b ∈ s))).length = 1 ∨
          (lkE₁.filter (fun s => decide (b ∈ s))).length = 2 at hb_deg
        rcases hb_deg with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [Finset.sum_congr rfl hTwo, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hImg_dTri : ∀ σ : CombTri C_ann.card,
      (dTriFinset σ).image vAnn = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
    intro σ
    ext z
    simp [dTriFinset]
  have hSurf_sigma_mem : ∀ σ ∈ tris_ann,
      (dTriFinset σ).image vAnn ∈ fc1SurfTris K₁ X₀_1 := by
    intro σ hσ
    have hf_ann : (dTriFinset σ).image vAnn ∈ F_ann := by
      rw [hImg_dTri σ]
      exact (hF_ann_iff _).mpr ⟨σ, hσ, rfl⟩
    exact (List.mem_filter.mp hf_ann).1
  have hInter_lkK₁_Cann : surf2Verts K₁.n lkK₁ ∩ C_ann = lkV₁.image vAnn := by
    ext z
    simp only [Finset.mem_inter, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨g₁, hg₁, hz_g₁⟩, hz_C⟩
      obtain ⟨t₁, ht₁_filt, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨ht₁_in, hv₀_dec⟩ := List.mem_filter.mp ht₁_filt
      have hv₀_t₁ : v₀ ∈ zhTetFinset t₁ := decide_eq_true_eq.mp hv₀_dec
      obtain ⟨hz_t₁, hz_ne_v₀⟩ := Finset.mem_sdiff.mp hz_g₁
      have hv₀_ne_z : v₀ ≠ z := fun h => hz_ne_v₀ (Finset.mem_singleton.mpr h.symm)
      let b : Fin C_ann.card := C_ann.equivFin ⟨z, hz_C⟩
      have hvb : vAnn b = z := hvAnn_equiv z hz_C
      have hb_ne_a : b ≠ a := fun h => hv₀_ne_z (by rw [hv₀_eq, ← h, hvb])
      have he_card : ({v₀, z} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hv₀_ne_z
      have he_X0 : ({v₀, z} : Finset (Fin K₁.n)) ⊆ X₀_1 := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw1
        · exact hCann_X0 hv₀_C
        · rw [Finset.mem_singleton.mp hw1]; exact hCann_X0 hz_C
      have he_t₁ : ({v₀, z} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw1
        · exact hv₀_t₁
        · rw [Finset.mem_singleton.mp hw1]; exact hz_t₁
      have he_surf := hIndEdge {v₀, z} he_card he_X0 ⟨t₁, ht₁_in, he_t₁⟩
      obtain ⟨_, _, f₁, hf₁_surf, he_sub_f₁⟩ := Finset.mem_filter.mp he_surf
      have hf₁_pow := (List.mem_filter.mp hf₁_surf).1
      have hf₁_X0 : f₁ ⊆ X₀_1 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf₁_pow)).1
      have hf₁_ex_dec := (List.mem_filter.mp hf₁_surf).2
      obtain ⟨t_f, ht_f_in, hf₁_sub_tf⟩ := decide_eq_true_eq.mp hf₁_ex_dec
      have hv₀_f₁ : v₀ ∈ f₁ := he_sub_f₁ (Finset.mem_insert_self v₀ {z})
      have hz_f₁ : z ∈ f₁ := he_sub_f₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have hf₁_sub_C : f₁ ⊆ C_ann := by
        have htf_nonempty : (zhTetFinset t_f ∩ C_ann).Nonempty :=
          ⟨v₀, Finset.mem_inter.mpr ⟨hf₁_sub_tf hv₀_f₁, hv₀_C⟩⟩
        have hEq_inter := hStarDisj t_f ht_f_in htf_nonempty
        intro w hw
        have hw_inter : w ∈ zhTetFinset t_f ∩ X₀_1 :=
          Finset.mem_inter.mpr ⟨hf₁_sub_tf hw, hf₁_X0 hw⟩
        rw [hEq_inter] at hw_inter
        exact (Finset.mem_inter.mp hw_inter).2
      have hf₁_Fann : f₁ ∈ F_ann :=
        List.mem_filter.mpr ⟨hf₁_surf, decide_eq_true hf₁_sub_C⟩
      obtain ⟨σ, hσ_in, hf₁_eq⟩ := (hF_ann_iff f₁).mp hf₁_Fann
      rw [← hImg_dTri σ] at hf₁_eq
      have ha_σ : a ∈ dTriFinset σ := by
        rw [hv₀_eq, hf₁_eq] at hv₀_f₁
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hv₀_f₁
        rwa [hvAnn_inj hj_eq] at hj
      have hb_σ : b ∈ dTriFinset σ := by
        rw [← hvb, hf₁_eq] at hz_f₁
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hz_f₁
        rwa [hvAnn_inj hj_eq] at hj
      refine ⟨b, ?_, hvb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, dTriFinset σ \ {a}, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨dTriFinset σ,
          List.mem_filter.mpr ⟨List.mem_map_of_mem hσ_in, decide_eq_true ha_σ⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hb_σ, Finset.mem_singleton.not.mpr hb_ne_a⟩
    · rintro ⟨b, hb_lkV, rfl⟩
      obtain ⟨_, s, hs_lkE, hb_s⟩ := Finset.mem_filter.mp hb_lkV
      obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs_lkE
      obtain ⟨hf_F1, ha_dec⟩ := List.mem_filter.mp hf_filt
      have ha_f : a ∈ f := decide_eq_true_eq.mp ha_dec
      obtain ⟨hb_f, hb_not_a⟩ := Finset.mem_sdiff.mp hb_s
      have hb_ne_a : b ≠ a := Finset.mem_singleton.not.mp hb_not_a
      obtain ⟨σ, hσ_in, rfl⟩ := List.mem_map.mp hf_F1
      let f_σ := (dTriFinset σ).image vAnn
      have hf_σ_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 := hSurf_sigma_mem σ hσ_in
      obtain ⟨_, _, t_pos, ht_pos_in, hf_σ_sub, _⟩ := hTwoSided f_σ hf_σ_surf
      have hv₀_tpos : v₀ ∈ zhTetFinset t_pos :=
        hf_σ_sub (Finset.mem_image_of_mem vAnn ha_f)
      have hvb_tpos : vAnn b ∈ zhTetFinset t_pos :=
        hf_σ_sub (Finset.mem_image_of_mem vAnn hb_f)
      have hvb_ne_v₀ : vAnn b ≠ v₀ := fun h => hb_ne_a (hvAnn_inj h)
      refine ⟨⟨zhTetFinset t_pos \ {v₀}, ?_, ?_⟩, hvAnn_mem b⟩
      · exact List.mem_map.mpr ⟨t_pos,
          List.mem_filter.mpr ⟨ht_pos_in, decide_eq_true hv₀_tpos⟩, rfl⟩
      · exact Finset.mem_sdiff.mpr ⟨hvb_tpos, Finset.mem_singleton.not.mpr hvb_ne_v₀⟩
  have hInter_lkK₁_card : (surf2Verts K₁.n lkK₁ ∩ C_ann).card = d₁ + 1 := by
    rw [hInter_lkK₁_Cann, Finset.card_image_of_injective _ hvAnn_inj, hlkV₁_card]
  have hSdiff_add_lkK₁ := Finset.card_sdiff_add_card_inter (surf2Verts K₁.n lkK₁) C_ann
  have hVertBound₁ : d₁ + 1 ≤ (surf2Verts K₁.n lkK₁).card := by omega
  have hOutCap_card₁ : (surf2Verts K₁.n lkK₁ \ C_ann).card =
      (surf2Verts K₁.n lkK₁).card - (d₁ + 1) := by omega

  
  have hCardLe3 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by
    intro t₁ ht₁
    by_contra hGt
    have hGe4 : 4 ≤ (zhTetFinset t₁ ∩ C_ann).card := by omega
    have hEq_tet : zhTetFinset t₁ ∩ C_ann = zhTetFinset t₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hCard4_K₁ t₁ ht₁]; exact hGe4)
    have hSub_X0 : zhTetFinset t₁ ⊆ X₀_1 := by
      rw [← hEq_tet]
      exact Finset.Subset.trans Finset.inter_subset_right hCann_X0
    exact hNotSub_X0 t₁ ht₁ hSub_X0
  have hTri3 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁ ∩ C_ann).card = 3 →
      ∃ σ ∈ tris_ann, zhTetFinset t₁ ∩ C_ann = (dTriFinset σ).image vAnn := by
    intro t₁ ht₁ hCard3
    let f₁ := zhTetFinset t₁ ∩ C_ann
    have hf₁_X0 : f₁ ⊆ X₀_1 := Finset.Subset.trans Finset.inter_subset_right hCann_X0
    have hf₁_pow : f₁ ∈ (X₀_1.powersetCard 3).toList :=
      Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨hf₁_X0, hCard3⟩)
    have hf₁_surf : f₁ ∈ fc1SurfTris K₁ X₀_1 :=
      List.mem_filter.mpr ⟨hf₁_pow, decide_eq_true ⟨t₁, ht₁, Finset.inter_subset_left⟩⟩
    have hf₁_Fann : f₁ ∈ F_ann :=
      List.mem_filter.mpr ⟨hf₁_surf, decide_eq_true Finset.inter_subset_right⟩
    obtain ⟨σ, hσ_in, hf₁_eq⟩ := (hF_ann_iff f₁).mp hf₁_Fann
    exact ⟨σ, hσ_in, hf₁_eq.trans (hImg_dTri σ).symm⟩
  have hEdge_coarse : ∀ t₁ ∈ K₁.tets, ∀ i₀ i₁ : Fin C_ann.card, i₀ ≠ i₁ →
      ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      ((i₀, i₁) ∈ combDirEdges tris_ann ∨ (i₁, i₀) ∈ combDirEdges tris_ann) := by
    intro t₁ ht₁ i₀ i₁ hi₀_ne hSub_t₁
    have hvi_ne : vAnn i₀ ≠ vAnn i₁ := fun h => hi₀_ne (hvAnn_inj h)
    have he_card : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hvi_ne
    have he_X0 : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) ⊆ X₀_1 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw1
      · exact hCann_X0 (hvAnn_mem i₀)
      · rw [Finset.mem_singleton.mp hw1]; exact hCann_X0 (hvAnn_mem i₁)
    have he_surf := hIndEdge {vAnn i₀, vAnn i₁} he_card he_X0 ⟨t₁, ht₁, hSub_t₁⟩
    obtain ⟨_, _, f₁, hf₁_surf, he_sub_f₁⟩ := Finset.mem_filter.mp he_surf
    have hf₁_pow := (List.mem_filter.mp hf₁_surf).1
    have hf₁_X0 : f₁ ⊆ X₀_1 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf₁_pow)).1
    obtain ⟨t_f, ht_f_in, hf₁_sub_tf⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hf₁_surf).2
    have hvi₀_f₁ : vAnn i₀ ∈ f₁ := he_sub_f₁ (Finset.mem_insert_self _ _)
    have hvi₁_f₁ : vAnn i₁ ∈ f₁ :=
      he_sub_f₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hf₁_sub_C : f₁ ⊆ C_ann := by
      have htf_ne : (zhTetFinset t_f ∩ C_ann).Nonempty :=
        ⟨vAnn i₀, Finset.mem_inter.mpr ⟨hf₁_sub_tf hvi₀_f₁, hvAnn_mem i₀⟩⟩
      have hEq_inter := hStarDisj t_f ht_f_in htf_ne
      intro w hw
      have hw_inter : w ∈ zhTetFinset t_f ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf₁_sub_tf hw, hf₁_X0 hw⟩
      rw [hEq_inter] at hw_inter
      exact (Finset.mem_inter.mp hw_inter).2
    obtain ⟨σ, hσ_in, hf₁_eq⟩ := (hF_ann_iff f₁).mp
      (List.mem_filter.mpr ⟨hf₁_surf, decide_eq_true hf₁_sub_C⟩)
    rw [← hImg_dTri σ] at hf₁_eq
    have hi₀_σ : i₀ ∈ dTriFinset σ := by
      rw [hf₁_eq] at hvi₀_f₁
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hvi₀_f₁
      rwa [hvAnn_inj hj_eq] at hj
    have hi₁_σ : i₁ ∈ dTriFinset σ := by
      rw [hf₁_eq] at hvi₁_f₁
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hvi₁_f₁
      rwa [hvAnn_inj hj_eq] at hj
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi₀_σ hi₁_σ
    rcases hi₀_σ with rfl | rfl | rfl <;> rcases hi₁_σ with h | h | h
    · exact absurd h.symm hi₀_ne
    · left; exact List.mem_flatMap.mpr ⟨σ, hσ_in, by simp [h]⟩
    · right; exact List.mem_flatMap.mpr ⟨σ, hσ_in, by simp [h]⟩
    · right; exact List.mem_flatMap.mpr ⟨σ, hσ_in, by simp [h]⟩
    · exact absurd h.symm hi₀_ne
    · left; exact List.mem_flatMap.mpr ⟨σ, hσ_in, by simp [h]⟩
    · left; exact List.mem_flatMap.mpr ⟨σ, hσ_in, by simp [h]⟩
    · right; exact List.mem_flatMap.mpr ⟨σ, hσ_in, by simp [h]⟩
    · exact absurd h.symm hi₀_ne
  let T_v₀_list := K₁.tets.filter (fun t₁ => decide (v₀ ∈ zhTetFinset t₁))
  let T_v₀ : Finset (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) := T_v₀_list.toFinset
  have hTv₀_card : T_v₀.card = lkK₁.length := by
    dsimp only [T_v₀, T_v₀_list, lkK₁]
    rw [List.length_map, List.toFinset_card_of_nodup (hTets₁_nodup.filter _)]
  let S_a : Finset (CombTri C_ann.card) :=
    (tris_ann.filter (fun σ => decide (a ∈ dTriFinset σ))).toFinset
  have hSa_card : S_a.card = d₁ := by
    dsimp only [S_a, d₁, F₁_std]
    rw [List.toFinset_card_of_nodup (hTris₁_nodup.filter _), List.filter_map, List.length_map]
    rfl
  let T_3 := T_v₀.filter (fun t₁ => (zhTetFinset t₁ ∩ C_ann).card = 3)
  let T_12 := T_v₀.filter (fun t₁ => (zhTetFinset t₁ ∩ C_ann).card ≠ 3)
  let fib_3 : CombTri C_ann.card → Finset (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) :=
    fun σ => T_v₀.filter (fun t₁ => zhTetFinset t₁ ∩ C_ann = (dTriFinset σ).image vAnn)
  have hT3_eq_biUnion : T_3 = S_a.biUnion fib_3 := by
    ext t₁
    simp only [T_3, S_a, fib_3, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨ht₁_Tv, hCard3⟩
      have ht₁_in : t₁ ∈ K₁.tets := (List.mem_filter.mp (List.mem_toFinset.mp ht₁_Tv)).1
      have hv₀_t₁ : v₀ ∈ zhTetFinset t₁ :=
        decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp ht₁_Tv)).2
      obtain ⟨σ, hσ_in, hInter_eq⟩ := hTri3 t₁ ht₁_in hCard3
      have ha_σ : a ∈ dTriFinset σ := by
        have hv₀_img : v₀ ∈ (dTriFinset σ).image vAnn := by
          rw [← hInter_eq]
          exact Finset.mem_inter.mpr ⟨hv₀_t₁, hv₀_C⟩
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hv₀_img
        rwa [hvAnn_inj hj_eq] at hj
      exact ⟨σ, ⟨hσ_in, ha_σ⟩, ht₁_Tv, hInter_eq⟩
    · rintro ⟨σ, ⟨hσ_in, _⟩, ht₁_Tv, hInter_eq⟩
      refine ⟨ht₁_Tv, ?_⟩
      rw [hInter_eq, Finset.card_image_of_injective _ hvAnn_inj, hdTri_card3 σ hσ_in]
  have hFib3_disj : (S_a : Set (CombTri C_ann.card)).PairwiseDisjoint fib_3 := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    change Disjoint (fib_3 σ₁) (fib_3 σ₂)
    rw [Finset.disjoint_left]
    intro t₁ ht₁_1 ht₁_2
    have hEq1 : zhTetFinset t₁ ∩ C_ann = (dTriFinset σ₁).image vAnn :=
      (Finset.mem_filter.mp ht₁_1).2
    have hEq2 : zhTetFinset t₁ ∩ C_ann = (dTriFinset σ₂).image vAnn :=
      (Finset.mem_filter.mp ht₁_2).2
    have hImg_eq : (dTriFinset σ₁).image vAnn = (dTriFinset σ₂).image vAnn :=
      hEq1.symm.trans hEq2
    have hdTri_eq : dTriFinset σ₁ = dTriFinset σ₂ := by
      ext i
      constructor
      · intro hi
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (hImg_eq ▸ Finset.mem_image_of_mem vAnn hi)
        rwa [hvAnn_inj hj_eq] at hj
      · intro hi
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (hImg_eq.symm ▸ Finset.mem_image_of_mem vAnn hi)
        rwa [hvAnn_inj hj_eq] at hj
    have hσ₁_in : σ₁ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₁)).1
    have hσ₂_in : σ₂ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₂)).1
    obtain ⟨idx₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hσ₁_in
    obtain ⟨idx₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hσ₂_in
    have hMap_eq : (tris_ann.map dTriFinset)[idx₁]'(by simpa using hi₁) =
        (tris_ann.map dTriFinset)[idx₂]'(by simpa using hi₂) := by
      simpa using hdTri_eq
    have hIdx_eq : idx₁ = idx₂ := hF1_nodup.getElem_inj_iff.mp hMap_eq
    subst hIdx_eq
    exact hne rfl
  have hFib3_card2 : ∀ σ ∈ S_a, (fib_3 σ).card = 2 := by
    intro σ hσ_Sa
    obtain ⟨hσ_in, ha_σ⟩ := List.mem_filter.mp (List.mem_toFinset.mp hσ_Sa)
    have ha_σ' : a ∈ dTriFinset σ := decide_eq_true_eq.mp ha_σ
    let f_σ := (dTriFinset σ).image vAnn
    have hf_σ_card3 : f_σ.card = 3 := by
      rw [Finset.card_image_of_injective _ hvAnn_inj, hdTri_card3 σ hσ_in]
    have hv₀_fσ : v₀ ∈ f_σ := Finset.mem_image_of_mem vAnn ha_σ'
    have hf_σ_sub_C : f_σ ⊆ C_ann := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hvAnn_mem i
    have hFib_eq_face : fib_3 σ =
        (K₁.tets.filter (fun t₁ => decide (f_σ ⊆ zhTetFinset t₁))).toFinset := by
      ext t₁
      simp only [fib_3, T_v₀, T_v₀_list, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨ht₁_in, _⟩, hInter_eq⟩
        refine ⟨ht₁_in, ?_⟩
        dsimp only [f_σ]
        rw [← hInter_eq]
        exact Finset.inter_subset_left
      · rintro ⟨ht₁_in, hf_sub_t₁⟩
        refine ⟨⟨ht₁_in, hf_sub_t₁ hv₀_fσ⟩, ?_⟩
        exact (Finset.eq_of_subset_of_card_le
          (Finset.subset_inter hf_sub_t₁ hf_σ_sub_C)
          (by rw [hf_σ_card3]; exact hCardLe3 t₁ ht₁_in)).symm
    have hf_σ_surf : f_σ ∈ fc1SurfTris K₁ X₀_1 := hSurf_sigma_mem σ hσ_in
    obtain ⟨hNotBdry, _, t_pos, ht_pos_in, hf_sub_pos, _⟩ := hTwoSided f_σ hf_σ_surf
    have hLen_12 := hFaceLen12_K₁ f_σ hf_σ_card3 ⟨t_pos, ht_pos_in, hf_sub_pos⟩
    have hLen_ne1 : (K₁.tets.filter (fun t₁ => decide (f_σ ⊆ zhTetFinset t₁))).length ≠ 1 := by
      intro h1
      exact hNotBdry ⟨hf_σ_card3, h1⟩
    have hLen_eq2 : (K₁.tets.filter (fun t₁ => decide (f_σ ⊆ zhTetFinset t₁))).length = 2 := by
      rcases hLen_12 with h1 | h2
      · exact absurd h1 hLen_ne1
      · exact h2
    rw [hFib_eq_face, List.toFinset_card_of_nodup (hTets₁_nodup.filter _), hLen_eq2]
  have hT3_card : T_3.card = 2 * d₁ := by
    rw [hT3_eq_biUnion, Finset.card_biUnion hFib3_disj,
      Finset.sum_congr rfl hFib3_card2, Finset.sum_const, smul_eq_mul, hSa_card, mul_comm]
  have hDisj_T12_T3 : Disjoint T_12 T_3 := by
    rw [Finset.disjoint_left]
    intro t₁ ht₁_12 ht₁_3
    exact (Finset.mem_filter.mp ht₁_12).2 (Finset.mem_filter.mp ht₁_3).2
  have hUnion_T12_T3 : T_12 ∪ T_3 = T_v₀ := by
    ext t₁
    simp only [T_12, T_3, Finset.mem_union, Finset.mem_filter]
    by_cases hc : (zhTetFinset t₁ ∩ C_ann).card = 3 <;> simp [hc]
  have hCard_T12_add_T3 : T_12.card + T_3.card = lkK₁.length := by
    rw [← Finset.card_union_of_disjoint hDisj_T12_T3, hUnion_T12_T3, hTv₀_card]
  have hVolBound₁ : 2 * d₁ ≤ lkK₁.length := by omega
  have hT12_card : T_12.card = lkK₁.length - 2 * d₁ := by omega

  
  have hKtets_nodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hBase.2.1
  have hEmit_pairwise_disj : K₁.tets.Pairwise (Function.onFun List.Disjoint emit) :=
    (List.nodup_flatMap.mp hKtets_nodup).2
  have hUniqueParent : ∀ t₁ ∈ K₁.tets, ∀ t' ∈ emit t₁,
      zhTetFinset t' \ C'₂ =
        (zhTetFinset t₁ \ C_ann).attach.image
          (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) ∧
      π '' zhSimplexCarrier K'.n (zhTetFinset t') ⊆ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
    intro t₁ ht₁ t' ht'₁
    have ht'_K : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'₁⟩
    obtain ⟨t₂, ht₂, ht'₂, _, hOff_t₂, hCarr_t₂⟩ := hCarr.2.2.2 t' ht'_K
    have ht_eq : t₂ = t₁ := by
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        exact (List.pairwise_iff_getElem.mp hEmit_pairwise_disj i₁ i₂ hi₁ hi₂ hlt) ht'₁ ht'₂
      · rfl
      · exfalso
        exact (List.pairwise_iff_getElem.mp hEmit_pairwise_disj i₂ i₁ hi₂ hi₁ hgt) ht'₂ ht'₁
    subst ht_eq
    exact ⟨hOff_t₂, hCarr_t₂⟩
  have hPi_v_raw :
      fc1tpzPi C_ann N₂ ι_surf (Pi.single (fc1tpzVMap C_ann N₂ u) 1) = Pi.single v₀ 1 := by
    unfold fc1tpzPi
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold fc1tpzVertVec fc1tpzVMap
    rw [Fin.addCases_right, hu_eq_a]
    unfold fc1tEmbedSub
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single a]
    · simp [Pi.single_eq_same, v₀]
    · intro b _ hba
      simp [Pi.single_eq_of_ne hba]
    · intro ha_not
      exact absurd (Finset.mem_univ a) ha_not
  have hPi_v : π (Pi.single v 1) = Pi.single v₀ 1 := hPi_v_raw
  have hNonStar_empty : ∀ t₁ ∈ K₁.tets, v₀ ∉ zhTetFinset t₁ → em_v t₁ = [] := by
    intro t₁ ht₁ hv₀_not
    dsimp only [em_v]
    rw [List.filter_eq_nil_iff]
    intro t' ht'₁ hv_dec
    have hv_t' : v ∈ zhTetFinset t' := decide_eq_true_eq.mp hv_dec
    have hv_simp' : Pi.single v 1 ∈ zhSimplexCarrier K'.n (zhTetFinset t') := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hiv : i = v <;> simp [hiv]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro i _ hiv; simp [Pi.single_eq_of_ne hiv]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro i hi_not
        have hiv : i ≠ v := fun h => hi_not (h ▸ hv_t')
        simp [Pi.single_eq_of_ne hiv]
    have hCarr_sub := (hUniqueParent t₁ ht₁ t' ht'₁).2
    have hv₀_simp : Pi.single v₀ 1 ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) :=
      hCarr_sub ⟨Pi.single v 1, hv_simp', hPi_v⟩
    have h0 := hv₀_simp.2.2 v₀ hv₀_not
    simp [Pi.single_eq_same] at h0
  have hMapVOpt_v₀_raw :
      fc1tpzMapVOpt C_ann N₂ ι_surf v₀ = some (fc1tpzVMap C_ann N₂ u) := by
    unfold fc1tpzMapVOpt
    split_ifs
    have heq_a : C_ann.equivFin ⟨v₀, hv₀_C⟩ = a := by simp [v₀]
    rcases h_find : (List.finRange N₂).find? _ with _ | u'
    · exfalso
      have h_none := List.find?_eq_none.mp h_find u (List.mem_finRange u)
      rw [Bool.not_eq_true, @decide_eq_false_iff_not _ (Classical.propDecidable _), heq_a] at h_none
      apply h_none
      convert hu_eq_a using 2; congr!
    · rw [Option.map_some]
      have hu'_pred := List.find?_some h_find
      rw [@decide_eq_true_eq _ (Classical.propDecidable _), heq_a] at hu'_pred
      have hu'_std : ι_surf (Pi.single u' 1) = Pi.single a 1 := by
        convert hu'_pred using 2; congr!
      have hu'_eq_u : u' = u := (hUniqueCorner a).unique hu'_std hu_eq_a
      rw [hu'_eq_u]
  have hMapVOpt_v₀ : mapVOpt v₀ = some v := hMapVOpt_v₀_raw
  have hMapVOpt_out : ∀ (w : Fin K₁.n) (hw : w ∉ C_ann),
      mapVOpt w = some (emb_out ⟨w, hw⟩) := by
    intro w hw
    dsimp only [mapVOpt, emb_out, K', cut2epzMan]
    unfold fc1tpzMapVOpt
    split_ifs
    rfl
  have hCh_spec : ∀ i₀ i₁ : Fin C_ann.card,
      ((i₀, i₁) ∈ combDirEdges tris_ann ∨ (i₁, i₀) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single i₀ 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single i₁ 1) := by
    intro i₀ i₁ hDir
    dsimp only []
    unfold cut2epzChCan
    simp only []
    split_ifs with h
    · have hSpec := Classical.choose_spec h
      refine ⟨hSpec.1, hSpec.2.1, ?_, ?_⟩
      · intro h0
        convert hSpec.2.2.1 h0 using 2; congr!
      · intro hL
        convert hSpec.2.2.2.1 hL using 2; congr!
    · exfalso
      apply h
      convert hChEx i₀ i₁ hDir using 1
      congr!
  have hEmit_cases : ∀ t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
      (zhTetFinset t).card = 4 →
      (∃ i₀ : Fin C_ann.card,
        (zhTetFinset t ∩ C_ann).card = 1 ∧
        vAnn i₀ ∈ zhTetFinset t ∧
        (∀ z ∈ zhTetFinset t, z = vAnn i₀ ∨ z ∉ C_ann) ∧
        emit t =
          match mapVOpt t.1, mapVOpt t.2.1, mapVOpt t.2.2.1, mapVOpt t.2.2.2 with
          | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
          | _, _, _, _ => []) ∨
      ((zhTetFinset t ∩ C_ann).card = 0) ∨
      (∃ (i₀ i₁ : Fin C_ann.card) (w₀ w₁ : {w : Fin K₁.n // w ∉ C_ann}),
        (zhTetFinset t ∩ C_ann).card = 2 ∧
        i₀ ≠ i₁ ∧
        vAnn i₀ ∈ zhTetFinset t ∧
        vAnn i₁ ∈ zhTetFinset t ∧
        emit t = (List.finRange ((cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁).length - 1)).map
          (fun k =>
            (emb_out w₀, emb_out w₁,
             vMap ((cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁)[k.val]'
               (Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap ((cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁)[k.val + 1]'
               (Nat.add_lt_of_lt_sub k.isLt))))) ∨
      (∃ (i₀ i₁ i₂ : Fin C_ann.card) (w_sub : {w : Fin K₁.n // w ∉ C_ann}),
        (zhTetFinset t ∩ C_ann).card = 3 ∧
        (∀ i : Fin C_ann.card,
          i ∈ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) ↔ vAnn i ∈ zhTetFinset t) ∧
        emit t =
          match tris_ann.find? (fun σ =>
            @decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
              (Classical.propDecidable _)) with
          | some σ =>
              let posOri := zhTetHasOrientedFace t (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
              (cut2epPatchTris σ tris₂ ι_surf).map (fun τ =>
                if posOri then
                  (emb_out w_sub, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
                else
                  (emb_out w_sub, vMap τ.1, vMap τ.2.2, vMap τ.2.1))
          | none => []) ∨
      (4 ≤ (zhTetFinset t ∩ C_ann).card) := by
    intro t hCard4
    let inC : List (Fin C_ann.card) :=
      (List.finRange C_ann.card).filter (fun i =>
        decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t))
    let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
      (List.finRange K₁.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)
    have hinC_nodup : inC.Nodup := (List.nodup_finRange C_ann.card).filter _
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ vAnn i ∈ zhTetFinset t := by
      intro i
      simp only [inC, vAnn, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    have hinC_len : inC.length = (zhTetFinset t ∩ C_ann).card := by
      rw [← List.toFinset_card_of_nodup hinC_nodup]
      have hImg : inC.toFinset.image vAnn = zhTetFinset t ∩ C_ann := by
        ext z
        simp only [Finset.mem_image, List.mem_toFinset, hinC_mem, Finset.mem_inter]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hi, hvAnn_mem i⟩
        · rintro ⟨hz_t, hz_C⟩
          refine ⟨C_ann.equivFin ⟨z, hz_C⟩, ?_, hvAnn_equiv z hz_C⟩
          rwa [hvAnn_equiv z hz_C]
      rw [← hImg, Finset.card_image_of_injective _ hvAnn_inj]
    have houtC_nodup : outC.Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
      intro w₁ w₂ x hx₁ hx₂
      split_ifs at hx₁ with h1
      · split_ifs at hx₂ with h2
        · cases hx₁; cases hx₂; rfl
        · simp at hx₂
      · simp at hx₁
    have houtC_len : outC.length = (zhTetFinset t \ C_ann).card := by
      rw [← List.toFinset_card_of_nodup houtC_nodup]
      have hImg : outC.toFinset.image Subtype.val = zhTetFinset t \ C_ann := by
        ext z
        simp only [Finset.mem_image, List.mem_toFinset, outC, List.mem_filterMap,
          List.mem_finRange, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨x, ⟨w, hw⟩, rfl⟩
          split_ifs at hw with h
          cases hw; exact h
        · rintro ⟨hz_t, hz_notC⟩
          refine ⟨⟨z, hz_notC⟩, ⟨z, ?_⟩, rfl⟩
          split_ifs with h
          · rfl
          · exact absurd ⟨hz_t, hz_notC⟩ h
      rw [← hImg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hSum : outC.length + inC.length = 4 := by
      rw [houtC_len, hinC_len, Finset.card_sdiff_add_card_inter, hCard4]
    have hInC_eq_cls :
        (letI := Classical.propDecidable
         (List.finRange C_ann.card).filter (fun i =>
           decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t))) = inC := by
      refine List.filter_congr fun i _ => ?_
      simp
    have hOutC_eq_cls :
        (letI := Classical.propDecidable
         (List.finRange K₁.n).filterMap (fun w =>
           if hw : w ∈ zhTetFinset t ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) = outC := by
      congr 1; ext w; split_ifs <;> rfl
    rcases h_inC : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
    · right; left
      rw [← hinC_len, h_inC]; rfl
    · have hO3 : outC.length = 3 := by simp [h_inC] at hSum; omega
      rcases h_outC : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
      · simp [h_outC] at hO3
      · simp [h_outC] at hO3
      · simp [h_outC] at hO3
      swap
      · simp [h_outC] at hO3
      left
      refine ⟨i₀, by rw [← hinC_len, h_inC]; rfl,
        (hinC_mem i₀).mp (by simp [h_inC]), ?_, ?_⟩
      · intro z hz_t
        by_cases hz_C : z ∈ C_ann
        · left
          let idx := C_ann.equivFin ⟨z, hz_C⟩
          have hv_idx : vAnn idx = z := hvAnn_equiv z hz_C
          have hidx_in : idx ∈ inC := (hinC_mem idx).mpr (hv_idx ▸ hz_t)
          rw [h_inC, List.mem_singleton] at hidx_in
          rw [← hv_idx, hidx_in]
        · exact Or.inr hz_C
      · dsimp only [emit, mapVOpt, K', cut2epzMan]
        unfold cut2epzEmitTet
        rw [show (letI := Classical.propDecidable; (List.finRange C_ann.card).filter _) = [i₀] from
              hInC_eq_cls.trans h_inC,
            show (letI := Classical.propDecidable; (List.finRange K₁.n).filterMap _) =
              [x₀, x₁, x₂] from hOutC_eq_cls.trans h_outC]
        simp only []
        rcases fc1tpzMapVOpt C_ann N₂ ι_surf t.1 with _ | q₀ <;>
        rcases fc1tpzMapVOpt C_ann N₂ ι_surf t.2.1 with _ | q₁ <;>
        rcases fc1tpzMapVOpt C_ann N₂ ι_surf t.2.2.1 with _ | q₂ <;>
        rcases fc1tpzMapVOpt C_ann N₂ ι_surf t.2.2.2 with _ | q₃ <;> rfl
    · have hO2 : outC.length = 2 := by simp [h_inC] at hSum; omega
      rcases h_outC : outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
      · simp [h_outC] at hO2
      · simp [h_outC] at hO2
      swap
      · simp [h_outC] at hO2
      right; right; left
      have hi₀_ne : i₀ ≠ i₁ := by
        rw [h_inC, List.nodup_cons] at hinC_nodup
        exact List.ne_of_not_mem_cons hinC_nodup.1
      let w₀ := if zhTetHasOrientedFace t x_b.1 (vAnn i₀) (vAnn i₁) then x_a else x_b
      let w₁ := if zhTetHasOrientedFace t x_b.1 (vAnn i₀) (vAnn i₁) then x_b else x_a
      refine ⟨i₀, i₁, w₀, w₁, by rw [← hinC_len, h_inC]; rfl, hi₀_ne,
        (hinC_mem i₀).mp (by simp [h_inC]), (hinC_mem i₁).mp (by simp [h_inC]), ?_⟩
      dsimp only [emit, emb_out, vMap, w₀, w₁, vAnn, K', cut2epzMan]
      unfold cut2epzEmitTet
      rw [show (letI := Classical.propDecidable; (List.finRange C_ann.card).filter _) =
            [i₀, i₁] from hInC_eq_cls.trans h_inC,
          show (letI := Classical.propDecidable; (List.finRange K₁.n).filterMap _) =
            [x_a, x_b] from hOutC_eq_cls.trans h_outC]
      simp only []
      congr!
    · have hO1 : outC.length = 1 := by simp [h_inC] at hSum; omega
      rcases h_outC : outC with _ | ⟨w_sub, _ | _⟩
      · simp [h_outC] at hO1
      swap
      · simp [h_outC] at hO1
      right; right; right; left
      refine ⟨i₀, i₁, i₂, w_sub, by rw [← hinC_len, h_inC]; rfl, ?_, ?_⟩
      · intro i
        rw [← hinC_mem i, h_inC]
        simp
      · dsimp only [emit, emb_out, vMap, vAnn, K', cut2epzMan]
        unfold cut2epzEmitTet
        rw [show (letI := Classical.propDecidable; (List.finRange C_ann.card).filter _) =
              [i₀, i₁, i₂] from hInC_eq_cls.trans h_inC,
            show (letI := Classical.propDecidable; (List.finRange K₁.n).filterMap _) =
              [w_sub] from hOutC_eq_cls.trans h_outC]
        simp only []
        have hFind_eq_cls :
            (letI := Classical.propDecidable
             tris_ann.find? (fun σ =>
               decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card))))) =
            tris_ann.find? (fun σ =>
              @decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
                (Classical.propDecidable _)) := by
          congr!
        rw [show tris_ann.find? _ = _ from hFind_eq_cls]
        rcases tris_ann.find? (fun σ =>
          @decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
            (Classical.propDecidable _)) with _ | σ
        · rfl
        · dsimp only []
          congr!
    · right; right; right; right
      rw [← hinC_len, h_inC]
      simp
  have hStencil_c12 : ∀ t₁ ∈ K₁.tets,
      v₀ ∈ zhTetFinset t₁ →
      (zhTetFinset t₁ ∩ C_ann).card ≠ 3 →
      (em_v t₁).length = 1 ∧
      (2 ≤ (zhTetFinset t₁ ∩ C_ann).card →
        ∀ t' ∈ em_v t₁, ((zhTetFinset t' \ {v}) ∩ C'₂).Nonempty) := by
    intro t₁ ht₁ hv₀_t hNe3
    have hCard4 := hCard4_K₁ t₁ ht₁
    have hLe3 := hCardLe3 t₁ ht₁
    have hPos_inter : 1 ≤ (zhTetFinset t₁ ∩ C_ann).card :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C⟩⟩
    rcases hEmit_cases t₁ hCard4 with
      ⟨i₀, hC1, _, hVert_cases, hMatch_emit⟩ | hC0 |
      ⟨i₀, i₁, w₀, w₁, hC2, hi₀_ne_i₁, hvi₀_t, hvi₁_t, hemit_eq⟩ |
      ⟨_, _, _, _, hC3, _, _⟩ | hC4
    · have ha_eq_i₀ : a = i₀ := by
        rcases hVert_cases v₀ hv₀_t with hEq | hNotC
        · exact hvAnn_inj hEq
        · exact absurd hv₀_C hNotC
      subst ha_eq_i₀
      have hOpt_mem : ∀ z ∈ zhTetFinset t₁,
          ∃ q : Fin K'.n,
            mapVOpt z = some q ∧ (z = v₀ → q = v) := by
        intro z hz_t
        rcases hVert_cases z hz_t with rfl | hz_notC
        · exact ⟨v, hMapVOpt_v₀, fun _ => rfl⟩
        · exact ⟨emb_out ⟨z, hz_notC⟩, hMapVOpt_out z hz_notC,
            fun h => absurd (h ▸ hv₀_C) hz_notC⟩
      obtain ⟨q₀, hq₀, hv₀_q₀⟩ := hOpt_mem t₁.1 (by simp [zhTetFinset])
      obtain ⟨q₁, hq₁, hv₀_q₁⟩ := hOpt_mem t₁.2.1 (by simp [zhTetFinset])
      obtain ⟨q₂, hq₂, hv₀_q₂⟩ := hOpt_mem t₁.2.2.1 (by simp [zhTetFinset])
      obtain ⟨q₃, hq₃, hv₀_q₃⟩ := hOpt_mem t₁.2.2.2 (by simp [zhTetFinset])
      rw [hq₀, hq₁, hq₂, hq₃] at hMatch_emit
      have hv_in_tet' : v ∈ zhTetFinset (q₀, q₁, q₂, q₃) := by
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₀_t ⊢
        rcases hv₀_t with h | h | h | h
        · exact Or.inl (hv₀_q₀ h.symm).symm
        · exact Or.inr (Or.inl (hv₀_q₁ h.symm).symm)
        · exact Or.inr (Or.inr (Or.inl (hv₀_q₂ h.symm).symm))
        · exact Or.inr (Or.inr (Or.inr (hv₀_q₃ h.symm).symm))
      constructor
      · dsimp only [em_v]
        rw [hMatch_emit]
        simp only [List.filter, decide_eq_true hv_in_tet', List.length_singleton]
      · omega
    · omega
    · have hSub_i₀i₁ : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hvi₀_t
        · rw [Finset.mem_singleton.mp hz1]; exact hvi₁_t
      have ha_cases : a = i₀ ∨ a = i₁ := by
        have hEq_set : ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) = zhTetFinset t₁ ∩ C_ann := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact Finset.mem_inter.mpr ⟨hvi₀_t, hvAnn_mem i₀⟩
            · rw [Finset.mem_singleton.mp hz1]
              exact Finset.mem_inter.mpr ⟨hvi₁_t, hvAnn_mem i₁⟩
          · rw [hC2, Finset.card_pair (fun h => hi₀_ne_i₁ (hvAnn_inj h))]
        have hv₀_pair : v₀ ∈ ({vAnn i₀, vAnn i₁} : Finset (Fin K₁.n)) := by
          rw [hEq_set]
          exact Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C⟩
        rcases Finset.mem_insert.mp hv₀_pair with h | h
        · exact Or.inl (hvAnn_inj h)
        · exact Or.inr (hvAnn_inj (Finset.mem_singleton.mp h))
      have hDir := hEdge_coarse t₁ ht₁ i₀ i₁ hi₀_ne_i₁ hSub_i₀i₁
      obtain ⟨hCh2, hCh_nodup, hCh_0, hCh_L⟩ := hCh_spec i₀ i₁ hDir
      set ch := cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁ with hch_def
      let tet_k : Fin (ch.length - 1) → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n := fun k =>
        (emb_out w₀, emb_out w₁,
         vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
         vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
      have hv_mem_tet_k : ∀ k : Fin (ch.length - 1),
          v ∈ zhTetFinset (tet_k k) ↔
            u = ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) ∨
            u = ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) := by
        intro k
        simp only [tet_k, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h)
          · exact absurd h.symm (hemb_ne_vMap w₀ u)
          · exact absurd h.symm (hemb_ne_vMap w₁ u)
          · exact Or.inl (hvMap_inj h)
          · exact Or.inr (hvMap_inj h)
        · rintro (h | h)
          · exact Or.inr (Or.inr (Or.inl (congrArg vMap h)))
          · exact Or.inr (Or.inr (Or.inr (congrArg vMap h)))
      have hex_unique_k : ∃ k_star : Fin (ch.length - 1),
          (∀ k : Fin (ch.length - 1), v ∈ zhTetFinset (tet_k k) ↔ k = k_star) ∧
          ((zhTetFinset (tet_k k_star) \ {v}) ∩ C'₂).Nonempty := by
        rcases ha_cases with rfl | rfl
        · have h0 : 0 < ch.length := by omega
          have hch0_u : ch[0]'h0 = u :=
            (hUniqueCorner a).unique (hCh_0 h0) hu_eq_a
          let k_star : Fin (ch.length - 1) := ⟨0, by omega⟩
          refine ⟨k_star, ?_, ?_⟩
          · intro k
            rw [hv_mem_tet_k, ← hch0_u]
            rw [hCh_nodup.getElem_inj_iff, hCh_nodup.getElem_inj_iff]
            constructor
            · rintro (h | h)
              · exact Fin.ext h.symm
              · omega
            · intro hk
              left; exact (congrArg Fin.val hk).symm
          · have h1_lt : 1 < ch.length := by omega
            have hu1_ne : ch[1]'h1_lt ≠ u := by
              rw [← hch0_u]
              intro hEq
              have := (hCh_nodup.getElem_inj_iff (i := 1) (j := 0)).mp hEq
              omega
            refine ⟨vMap (ch[1]'h1_lt), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
            · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
              · simp [tet_k, k_star, zhTetFinset]
              · rw [Finset.mem_singleton]
                intro hEq
                exact hu1_ne (hvMap_inj hEq)
            · exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
        · have hL : ch.length - 1 < ch.length := by omega
          have hchL_u : ch[ch.length - 1]'hL = u :=
            (hUniqueCorner a).unique (hCh_L hL) hu_eq_a
          let k_star : Fin (ch.length - 1) := ⟨ch.length - 2, by omega⟩
          refine ⟨k_star, ?_, ?_⟩
          · intro k
            have hk_lt : k.val < ch.length - 1 := k.isLt
            rw [hv_mem_tet_k, ← hchL_u]
            rw [hCh_nodup.getElem_inj_iff, hCh_nodup.getElem_inj_iff]
            constructor
            · rintro (h | h)
              · omega
              · apply Fin.ext; dsimp [k_star]; omega
            · intro hk
              right; have := congrArg Fin.val hk; dsimp [k_star] at this; omega
          · have hm2_lt : ch.length - 2 < ch.length := by omega
            have hum2_ne : ch[ch.length - 2]'hm2_lt ≠ u := by
              rw [← hchL_u]
              intro hEq
              have := (hCh_nodup.getElem_inj_iff (i := ch.length - 2) (j := ch.length - 1)).mp hEq
              omega
            refine ⟨vMap (ch[ch.length - 2]'hm2_lt), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
            · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
              · simp [tet_k, k_star, zhTetFinset]
              · rw [Finset.mem_singleton]
                intro hEq
                exact hum2_ne (hvMap_inj hEq)
            · exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
      obtain ⟨k_star, hk_star_iff, hk_star_hit⟩ := hex_unique_k
      have hem_eq : em_v t₁ = [tet_k k_star] := by
        dsimp only [em_v]
        rw [hemit_eq, List.filter_map]
        have hFilt_fin : (List.finRange (ch.length - 1)).filter
            ((fun t' => decide (v ∈ zhTetFinset t')) ∘ tet_k) = [k_star] := by
          have hSub : (List.finRange (ch.length - 1)).filter
              ((fun t' => decide (v ∈ zhTetFinset t')) ∘ tet_k) =
              (List.finRange (ch.length - 1)).filter (fun k => decide (k = k_star)) := by
            refine List.filter_congr fun k _ => ?_
            simp only [Function.comp_apply, decide_eq_decide]
            exact hk_star_iff k
          rw [hSub]
          have hnd : ((List.finRange (ch.length - 1)).filter (fun k => decide (k = k_star))).Nodup :=
            (List.nodup_finRange _).filter _
          have hmem : ∀ k,
              k ∈ (List.finRange (ch.length - 1)).filter (fun k => decide (k = k_star)) ↔
                k = k_star := by
            intro k
            simp [List.mem_finRange]
          rcases hL_filt :
              (List.finRange (ch.length - 1)).filter (fun k => decide (k = k_star)) with
            _ | ⟨x, _ | ⟨y, tl⟩⟩
          · exfalso; have := (hmem k_star).mpr rfl; simp [hL_filt] at this
          · have hx : x = k_star := (hmem x).mp (by simp [hL_filt])
            rw [hx]
          · exfalso
            have hx : x = k_star := (hmem x).mp (by simp [hL_filt])
            have hy : y = k_star := (hmem y).mp (by simp [hL_filt])
            rw [hL_filt, List.nodup_cons] at hnd
            exact hnd.1 (by simp [hx, hy])
        rw [hFilt_fin]
        rfl
      refine ⟨by rw [hem_eq]; rfl, ?_⟩
      intro _ t' ht'
      rw [hem_eq, List.mem_singleton] at ht'
      rwa [ht']
    · omega
    · omega
  have hEx_patch_bdry : ∀ σ ∈ S_a,
      ∃ τ₀ ∈ cut2epPatchTris σ tris₂ ι_surf,
        ∃ u₁ ∈ dTriFinset τ₀, u ∈ dTriFinset τ₀ ∧ u₁ ≠ u := by
    intro σ hσ_Sa
    obtain ⟨hσ_in, ha_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hσ_Sa)
    have ha_σ : a ∈ dTriFinset σ := decide_eq_true_eq.mp ha_dec
    have hEx_bnext : ∃ b_next : Fin C_ann.card,
        (a, b_next) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_σ
      rcases ha_σ with rfl | rfl | rfl
      · exact ⟨σ.2.1, by simp⟩
      · exact ⟨σ.2.2, by simp⟩
      · exact ⟨σ.1, by simp⟩
    obtain ⟨b_next, hab_in_σ⟩ := hEx_bnext
    have hab_dir : (a, b_next) ∈ combDirEdges tris_ann :=
      List.mem_flatMap.mpr ⟨σ, hσ_in, hab_in_σ⟩
    obtain ⟨ch, hCh2, hCh_nodup, hCh_0, _, hCh_step, hCh_iff, _⟩ :=
      hChEx a b_next (Or.inl hab_dir)
    have h0 : 0 < ch.length := by omega
    have h1 : 1 < ch.length := by omega
    have hch0_u : ch[0]'h0 = u := (hUniqueCorner a).unique (hCh_0 h0) hu_eq_a
    have hch1_ne_u : ch[1]'h1 ≠ u := by
      rw [← hch0_u]
      intro hEq
      have := (hCh_nodup.getElem_inj_iff (i := 1) (j := 0)).mp hEq
      omega
    have hPatch_edge :=
      ((hPatch.2.2.1 a b_next (Or.inl hab_dir) ch hCh2 hCh_nodup hCh_step hCh_iff).2
        hab_dir σ hσ_in hab_in_σ).1 0 h1
    obtain ⟨τ₀, ⟨hτ₀_in, hPair_sub, _⟩, _⟩ := hPatch_edge
    refine ⟨τ₀, hτ₀_in, ch[1]'h1, ?_, ?_, hch1_ne_u⟩
    · exact hPair_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rw [← hch0_u]
      exact hPair_sub (Finset.mem_insert_self _ _)
  have hStencil_c3 : ∀ σ ∈ S_a, ∀ t₁ ∈ fib_3 σ,
      (em_v t₁).length =
        ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length ∧
      ∃ t' ∈ em_v t₁, ((zhTetFinset t' \ {v}) ∩ C'₂).Nonempty := by
    intro σ hσ_Sa t₁ ht₁_fib
    obtain ⟨ht₁_Tv, hInter_σ⟩ := Finset.mem_filter.mp ht₁_fib
    have ht₁_in : t₁ ∈ K₁.tets := (List.mem_filter.mp (List.mem_toFinset.mp ht₁_Tv)).1
    have hσ_in : σ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ_Sa)).1
    have hCard4 := hCard4_K₁ t₁ ht₁_in
    have hCard3_σ := hdTri_card3 σ hσ_in
    have hCard_inter3 : (zhTetFinset t₁ ∩ C_ann).card = 3 := by
      rw [hInter_σ, Finset.card_image_of_injective _ hvAnn_inj, hCard3_σ]
    rcases hEmit_cases t₁ hCard4 with
      ⟨_, hC1, _⟩ | hC0 | ⟨_, _, _, _, hC2, _⟩ |
      ⟨i₀, i₁, i₂, w_sub, _, hMem_i012, hemit_match⟩ | hC4
    · omega
    · omega
    · omega
    swap
    · omega
    have hdTri_eq : dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) := by
      ext i
      rw [hMem_i012 i]
      constructor
      · intro hi_σ
        have hv_mem : vAnn i ∈ zhTetFinset t₁ ∩ C_ann := by
          rw [hInter_σ]
          exact Finset.mem_image_of_mem vAnn hi_σ
        exact (Finset.mem_inter.mp hv_mem).1
      · intro hv_t
        have hv_mem : vAnn i ∈ (dTriFinset σ).image vAnn := by
          rw [← hInter_σ]
          exact Finset.mem_inter.mpr ⟨hv_t, hvAnn_mem i⟩
        obtain ⟨j, hj_σ, hj_eq⟩ := Finset.mem_image.mp hv_mem
        rwa [hvAnn_inj hj_eq] at hj_σ
    let p_find : CombTri C_ann.card → Bool := fun σ' =>
      @decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
        (Classical.propDecidable _)
    have hFind_σ : tris_ann.find? p_find = some σ := by
      have hIsSome : (tris_ann.find? p_find).isSome = true := by
        rw [List.find?_isSome]
        refine ⟨σ, hσ_in, ?_⟩
        dsimp only [p_find]
        rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        exact hdTri_eq
      obtain ⟨σ', hσ'_some⟩ := Option.isSome_iff_exists.mp hIsSome
      rw [hσ'_some]
      have hσ'_mem : σ' ∈ tris_ann := List.mem_of_find?_eq_some hσ'_some
      have hσ'_pred : p_find σ' = true := List.find?_some hσ'_some
      dsimp only [p_find] at hσ'_pred
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hσ'_pred
      have hSet_eq : dTriFinset σ' = dTriFinset σ := hσ'_pred.trans hdTri_eq.symm
      obtain ⟨idx₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hσ'_mem
      obtain ⟨idx₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hσ_in
      have hMap_eq : (tris_ann.map dTriFinset)[idx₁]'(by simpa using hi₁) =
          (tris_ann.map dTriFinset)[idx₂]'(by simpa using hi₂) := by
        simpa using hSet_eq
      have hIdx_eq : idx₁ = idx₂ := hF1_nodup.getElem_inj_iff.mp hMap_eq
      subst hIdx_eq
      rfl
    set posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
    let f_τ : CombTri N₂ → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n := fun τ =>
      if posOri then
        (emb_out w_sub, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
      else
        (emb_out w_sub, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
    have hemit_eq : emit t₁ = (cut2epPatchTris σ tris₂ ι_surf).map f_τ := by
      change emit t₁ = _ at hemit_match
      rw [show (tris_ann.find? fun σ =>
            @decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
              (Classical.propDecidable _)) = some σ from hFind_σ] at hemit_match
      exact hemit_match
    have hzh_fτ : ∀ τ : CombTri N₂,
        zhTetFinset (f_τ τ) = insert (emb_out w_sub) ((dTriFinset τ).image vMap) := by
      intro τ
      dsimp only [f_τ, dTriFinset, zhTetFinset]
      rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      split_ifs
      · rfl
      · rw [Finset.pair_comm (vMap τ.2.2) (vMap τ.2.1)]
    have hv_fτ : ∀ τ : CombTri N₂, v ∈ zhTetFinset (f_τ τ) ↔ u ∈ dTriFinset τ := by
      intro τ
      rw [hzh_fτ, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (h | ⟨u', hu', hEq⟩)
        · exact absurd h.symm (hemb_ne_vMap w_sub u)
        · rwa [hvMap_inj hEq] at hu'
      · intro hu_τ
        exact Or.inr ⟨u, hu_τ, rfl⟩
    constructor
    · dsimp only [em_v]
      rw [hemit_eq, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun τ _ => ?_
      simp only [Function.comp_apply, decide_eq_decide]
      exact hv_fτ τ
    · obtain ⟨τ₀, hτ₀_in, u₁, hu₁_in, hu_in_τ₀, hu₁_ne_u⟩ := hEx_patch_bdry σ hσ_Sa
      refine ⟨f_τ τ₀, ?_, ?_⟩
      · dsimp only [em_v]
        rw [hemit_eq, List.mem_filter]
        exact ⟨List.mem_map_of_mem hτ₀_in, decide_eq_true ((hv_fτ τ₀).mpr hu_in_τ₀)⟩
      · refine ⟨vMap u₁, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [hzh_fτ]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem vMap hu₁_in)
          · rw [Finset.mem_singleton]
            intro hEq
            exact hu₁_ne_u (hvMap_inj hEq)
        · exact Finset.mem_image_of_mem vMap (Finset.mem_univ u₁)
  let U_2 : Finset (CombTri N₂) := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).toFinset
  have hU2_card : U_2.card = d₂ := by
    dsimp only [U_2, d₂, F₂_std]
    rw [List.toFinset_card_of_nodup (hTris₂_nodup.filter _), List.filter_map, List.length_map]
    rfl
  let P_u : CombTri C_ann.card → Finset (CombTri N₂) := fun σ =>
    ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).toFinset
  have hPu_card : ∀ σ : CombTri C_ann.card,
      (P_u σ).card =
        ((cut2epPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
    intro σ
    have hSub_nd : (cut2epPatchTris σ tris₂ ι_surf).Nodup := by
      unfold cut2epPatchTris
      exact hTris₂_nodup.filter _
    exact List.toFinset_card_of_nodup (hSub_nd.filter _)
  have hPatch_mem_props : ∀ (σ : CombTri C_ann.card) (τ : CombTri N₂),
      τ ∈ cut2epPatchTris σ tris₂ ι_surf →
      τ ∈ tris₂ ∧
      ∀ u' ∈ dTriFinset τ, ι_surf (Pi.single u' 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
    intro σ τ hτ
    unfold cut2epPatchTris at hτ
    obtain ⟨hτ_in, hτ_dec⟩ := List.mem_filter.mp hτ
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hτ_dec
    refine ⟨hτ_in, fun u' hu' => ?_⟩
    convert hτ_dec u' hu' using 2
    congr!
  have hU2_eq_biUnion : U_2 = S_a.biUnion P_u := by
    ext τ
    simp only [U_2, S_a, P_u, Finset.mem_biUnion, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hτ_in, hu_τ⟩
      obtain ⟨σ, ⟨hσ_in, hτ_patch⟩, _⟩ := hPatch.1 τ hτ_in
      have ha_simp := (hPatch_mem_props σ τ hτ_patch).2 u hu_τ
      rw [hu_eq_a] at ha_simp
      have ha_σ : a ∈ dTriFinset σ := by
        by_contra ha_not
        have h0 := ha_simp.2.2 a ha_not
        simp [Pi.single_eq_same] at h0
      exact ⟨σ, ⟨hσ_in, ha_σ⟩, hτ_patch, hu_τ⟩
    · rintro ⟨σ, _, hτ_patch, hu_τ⟩
      exact ⟨(hPatch_mem_props σ τ hτ_patch).1, hu_τ⟩
  have hPu_disj : (S_a : Set (CombTri C_ann.card)).PairwiseDisjoint P_u := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    change Disjoint (P_u σ₁) (P_u σ₂)
    rw [Finset.disjoint_left]
    intro τ hτ₁ hτ₂
    have hσ₁_in : σ₁ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₁)).1
    have hσ₂_in : σ₂ ∈ tris_ann := (List.mem_filter.mp (List.mem_toFinset.mp hσ₂)).1
    have hτ_p1 : τ ∈ cut2epPatchTris σ₁ tris₂ ι_surf :=
      (List.mem_filter.mp (List.mem_toFinset.mp hτ₁)).1
    have hτ_p2 : τ ∈ cut2epPatchTris σ₂ tris₂ ι_surf :=
      (List.mem_filter.mp (List.mem_toFinset.mp hτ₂)).1
    have hτ_in : τ ∈ tris₂ := (hPatch_mem_props σ₁ τ hτ_p1).1
    exact hne ((hPatch.1 τ hτ_in).unique ⟨hσ₁_in, hτ_p1⟩ ⟨hσ₂_in, hτ_p2⟩)
  have hSum_Pu : ∑ σ ∈ S_a, (P_u σ).card = d₂ := by
    rw [← Finset.card_biUnion hPu_disj, ← hU2_eq_biUnion, hU2_card]
  have hLkTris_len : lkTris.length = (lkK₁.length - 2 * d₁) + 2 * d₂ := by
    have hFlat_len : lkTris.length = ∑ t₁ ∈ K₁.tets.toFinset, (em_v t₁).length := by
      dsimp only [lkTris, K', cut2epzMan, em_v, emit]
      rw [List.length_map, List.filter_flatMap, List.length_flatMap,
        ← List.sum_toFinset _ hTets₁_nodup]
    have hSub_Tv₀ : T_v₀ ⊆ K₁.tets.toFinset := by
      intro t₁ ht₁
      exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht₁)).1
    have hZero_off : ∀ t₁ ∈ K₁.tets.toFinset, t₁ ∉ T_v₀ → (em_v t₁).length = 0 := by
      intro t₁ ht₁ ht₁_not
      have ht₁_in : t₁ ∈ K₁.tets := List.mem_toFinset.mp ht₁
      have hv₀_not : v₀ ∉ zhTetFinset t₁ := by
        intro hv₀_in
        exact ht₁_not (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₁_in, decide_eq_true hv₀_in⟩))
      rw [hNonStar_empty t₁ ht₁_in hv₀_not]; rfl
    rw [hFlat_len, ← Finset.sum_subset hSub_Tv₀ hZero_off, ← hUnion_T12_T3,
      Finset.sum_union hDisj_T12_T3]
    have hSum_T12 : ∑ t₁ ∈ T_12, (em_v t₁).length = lkK₁.length - 2 * d₁ := by
      have hOne : ∀ t₁ ∈ T_12, (em_v t₁).length = 1 := by
        intro t₁ ht₁
        obtain ⟨ht₁_Tv, hNe3⟩ := Finset.mem_filter.mp ht₁
        obtain ⟨ht₁_in, hv₀_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht₁_Tv)
        exact (hStencil_c12 t₁ ht₁_in (decide_eq_true_eq.mp hv₀_dec) hNe3).1
      rw [Finset.sum_congr rfl hOne, Finset.sum_const, smul_eq_mul, mul_one, hT12_card]
    have hSum_T3 : ∑ t₁ ∈ T_3, (em_v t₁).length = 2 * d₂ := by
      rw [hT3_eq_biUnion, Finset.sum_biUnion hFib3_disj]
      have hInner : ∀ σ ∈ S_a, ∑ t₁ ∈ fib_3 σ, (em_v t₁).length = 2 * (P_u σ).card := by
        intro σ hσ_Sa
        have hConst : ∀ t₁ ∈ fib_3 σ, (em_v t₁).length = (P_u σ).card := by
          intro t₁ ht₁_fib
          rw [(hStencil_c3 σ hσ_Sa t₁ ht₁_fib).1, hPu_card σ]
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, smul_eq_mul, hFib3_card2 σ hσ_Sa]
      rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum, hSum_Pu]
    rw [hSum_T12, hSum_T3]

  
  let liftOut : Finset (Fin K₁.n) → Finset (Fin K'.n) := fun A =>
    (A \ C_ann).attach.image (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩)
  have hMem_liftOut : ∀ (A : Finset (Fin K₁.n)) (q : Fin K'.n),
      q ∈ liftOut A ↔ ∃ (z : Fin K₁.n) (hz : z ∉ C_ann), z ∈ A ∧ q = emb_out ⟨z, hz⟩ := by
    intro A q
    simp only [liftOut, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨z, hz_sdiff, rfl⟩
      obtain ⟨hz_A, hz_notC⟩ := Finset.mem_sdiff.mp hz_sdiff
      exact ⟨z, hz_notC, hz_A, rfl⟩
    · rintro ⟨z, hz_notC, hz_A, rfl⟩
      exact ⟨z, Finset.mem_sdiff.mpr ⟨hz_A, hz_notC⟩, rfl⟩
  have hSdiff_v : ∀ S' : Finset (Fin K'.n), (S' \ {v}) \ C'₂ = S' \ C'₂ := by
    intro S'
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hqS, _⟩, hqC⟩ => ⟨hqS, hqC⟩,
      fun ⟨hqS, hqC⟩ => ⟨⟨hqS, fun h => hqC (h ▸ hv_C'2)⟩, hqC⟩⟩
  have hSdiff_v₀ : ∀ S₁ : Finset (Fin K₁.n), (S₁ \ {v₀}) \ C_ann = S₁ \ C_ann := by
    intro S₁
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hzS, _⟩, hzC⟩ => ⟨hzS, hzC⟩,
      fun ⟨hzS, hzC⟩ => ⟨⟨hzS, fun h => hzC (h ▸ hv₀_C)⟩, hzC⟩⟩
  have hLiftOut_sdiff_v₀ : ∀ S₁ : Finset (Fin K₁.n), liftOut (S₁ \ {v₀}) = liftOut S₁ := by
    intro S₁
    ext q
    rw [hMem_liftOut, hMem_liftOut]
    constructor
    · rintro ⟨z, hz_notC, hz_sdiff, rfl⟩
      exact ⟨z, hz_notC, (Finset.mem_sdiff.mp hz_sdiff).1, rfl⟩
    · rintro ⟨z, hz_notC, hz_S₁, rfl⟩
      refine ⟨z, hz_notC, Finset.mem_sdiff.mpr ⟨hz_S₁, ?_⟩, rfl⟩
      rw [Finset.mem_singleton]
      exact fun h => hz_notC (h ▸ hv₀_C)
  have hFwd_lk : ∀ g' ∈ lkTris, ∃ g₁ ∈ lkK₁, g' \ C'₂ = liftOut g₁ := by
    intro g' hg'
    obtain ⟨t', ht'_filt, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨ht'_K, hv_dec⟩ := List.mem_filter.mp ht'_filt
    obtain ⟨t₁, ht₁_in, ht'_emit⟩ := List.mem_flatMap.mp ht'_K
    have ht'_emv : t' ∈ em_v t₁ := List.mem_filter.mpr ⟨ht'_emit, hv_dec⟩
    have hv₀_t₁ : v₀ ∈ zhTetFinset t₁ := by
      by_contra hv₀_not
      rw [hNonStar_empty t₁ ht₁_in hv₀_not] at ht'_emv
      simp at ht'_emv
    refine ⟨zhTetFinset t₁ \ {v₀},
      List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁_in, decide_eq_true hv₀_t₁⟩, rfl⟩, ?_⟩
    rw [hSdiff_v, (hUniqueParent t₁ ht₁_in t' ht'_emit).1, hLiftOut_sdiff_v₀]
  have hBwd_lk : ∀ g₁ ∈ lkK₁,
      ∃ g' ∈ lkTris, g' \ C'₂ = liftOut g₁ ∧
        ((g₁ ∩ C_ann).Nonempty → (g' ∩ C'₂).Nonempty) := by
    intro g₁ hg₁
    obtain ⟨t₁, ht₁_filt, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨ht₁_in, hv₀_dec⟩ := List.mem_filter.mp ht₁_filt
    have hv₀_t₁ : v₀ ∈ zhTetFinset t₁ := decide_eq_true_eq.mp hv₀_dec
    by_cases hC3 : (zhTetFinset t₁ ∩ C_ann).card = 3
    · obtain ⟨σ, hσ_in, hInter_eq⟩ := hTri3 t₁ ht₁_in hC3
      have ha_σ : a ∈ dTriFinset σ := by
        have hv₀_img : v₀ ∈ (dTriFinset σ).image vAnn := by
          rw [← hInter_eq]
          exact Finset.mem_inter.mpr ⟨hv₀_t₁, hv₀_C⟩
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hv₀_img
        rwa [hvAnn_inj hj_eq] at hj
      have hσ_Sa : σ ∈ S_a :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hσ_in, decide_eq_true ha_σ⟩)
      have ht₁_fib : t₁ ∈ fib_3 σ :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht₁_filt, hInter_eq⟩
      obtain ⟨t', ht'_emv, ht'_hit⟩ := (hStencil_c3 σ hσ_Sa t₁ ht₁_fib).2
      obtain ⟨ht'_emit, hv_dec⟩ := List.mem_filter.mp ht'_emv
      have ht'_K : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁_in, ht'_emit⟩
      refine ⟨zhTetFinset t' \ {v},
        List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K, hv_dec⟩, rfl⟩, ?_, fun _ => ht'_hit⟩
      rw [hSdiff_v, (hUniqueParent t₁ ht₁_in t' ht'_emit).1, hLiftOut_sdiff_v₀]
    · obtain ⟨hLen1, hHit12⟩ := hStencil_c12 t₁ ht₁_in hv₀_t₁ hC3
      have hEm_nonempty : em_v t₁ ≠ [] := by intro h; simp [h] at hLen1
      obtain ⟨t', ht'_emv⟩ := List.exists_mem_of_ne_nil (em_v t₁) hEm_nonempty
      obtain ⟨ht'_emit, hv_dec⟩ := List.mem_filter.mp ht'_emv
      have ht'_K : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁_in, ht'_emit⟩
      refine ⟨zhTetFinset t' \ {v},
        List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨ht'_K, hv_dec⟩, rfl⟩, ?_, ?_⟩
      · rw [hSdiff_v, (hUniqueParent t₁ ht₁_in t' ht'_emit).1, hLiftOut_sdiff_v₀]
      · rintro ⟨z, hz_inter⟩
        obtain ⟨hz_sdiff, hz_C⟩ := Finset.mem_inter.mp hz_inter
        obtain ⟨hz_t₁, hz_not_v₀⟩ := Finset.mem_sdiff.mp hz_sdiff
        have hv₀_ne_z : v₀ ≠ z := fun h => hz_not_v₀ (Finset.mem_singleton.mpr h.symm)
        have hGe2 : 2 ≤ (zhTetFinset t₁ ∩ C_ann).card := by
          have hSub : ({v₀, z} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∩ C_ann := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw1
            · exact Finset.mem_inter.mpr ⟨hv₀_t₁, hv₀_C⟩
            · rw [Finset.mem_singleton.mp hw1]
              exact Finset.mem_inter.mpr ⟨hz_t₁, hz_C⟩
          have h2 := Finset.card_le_card hSub
          rwa [Finset.card_pair hv₀_ne_z] at h2
        exact hHit12 hGe2 t' ht'_emv
  have hSurfOut_eq : surf2Verts K'.n lkTris \ C'₂ = liftOut (surf2Verts K₁.n lkK₁) := by
    ext q
    rw [hMem_liftOut]
    simp only [Finset.mem_sdiff, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨g', hg', hq_g'⟩, hq_notC'⟩
      obtain ⟨g₁, hg₁, hg'_off⟩ := hFwd_lk g' hg'
      have hq_lift : q ∈ liftOut g₁ := by
        rw [← hg'_off]
        exact Finset.mem_sdiff.mpr ⟨hq_g', hq_notC'⟩
      obtain ⟨z, hz_notC, hz_g₁, rfl⟩ := (hMem_liftOut g₁ q).mp hq_lift
      exact ⟨z, hz_notC, ⟨g₁, hg₁, hz_g₁⟩, rfl⟩
    · rintro ⟨z, hz_notC, ⟨g₁, hg₁, hz_g₁⟩, rfl⟩
      obtain ⟨g', hg', hg'_off, _⟩ := hBwd_lk g₁ hg₁
      have hq_sdiff : emb_out ⟨z, hz_notC⟩ ∈ g' \ C'₂ := by
        rw [hg'_off, hMem_liftOut]
        exact ⟨z, hz_notC, hz_g₁, rfl⟩
      exact ⟨⟨g', hg', (Finset.mem_sdiff.mp hq_sdiff).1⟩, hemb_not_C'2 ⟨z, hz_notC⟩⟩
  have hSurfOut_card :
      (surf2Verts K'.n lkTris \ C'₂).card = (surf2Verts K₁.n lkK₁).card - (d₁ + 1) := by
    rw [hSurfOut_eq]
    dsimp only [liftOut]
    have hInj_att : Function.Injective
        (fun x : {w // w ∈ surf2Verts K₁.n lkK₁ \ C_ann} =>
          emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) := by
      intro x y hxy
      have hsub := hemb_inj hxy
      exact Subtype.ext (Subtype.mk.inj hsub)
    rw [Finset.card_image_of_injective _ hInj_att, Finset.card_attach, hOutCap_card₁]
  have hReach : ∀ q ∈ surf2Verts K'.n lkTris \ C'₂,
      ∃ q' ∈ surf2Verts K'.n lkTris ∩ C'₂,
        Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q' := by
    let R₁ : Fin K₁.n → Fin K₁.n → Prop := fun x y => ∃ g₁ ∈ lkK₁, x ∈ g₁ ∧ y ∈ g₁
    let R' : Fin K'.n → Fin K'.n → Prop := fun x y => ∃ g' ∈ lkTris, x ∈ g' ∧ y ∈ g'
    let P_reach : Fin K₁.n → Prop := fun z =>
      ∀ hz : z ∉ C_ann,
        ∃ q' ∈ surf2Verts K'.n lkTris ∩ C'₂, Relation.ReflTransGen R' (emb_out ⟨z, hz⟩) q'
    have hStep_bwd : ∀ z₁ z₂ : Fin K₁.n, R₁ z₁ z₂ → P_reach z₂ → P_reach z₁ := by
      intro z₁ z₂ ⟨g₁, hg₁, hz₁_g₁, hz₂_g₁⟩ hPz₂ hz₁_notC
      obtain ⟨g', hg', hg'_off, hg'_hit⟩ := hBwd_lk g₁ hg₁
      have hz₁_g' : emb_out ⟨z₁, hz₁_notC⟩ ∈ g' := by
        have hmem : emb_out ⟨z₁, hz₁_notC⟩ ∈ g' \ C'₂ := by
          rw [hg'_off, hMem_liftOut]
          exact ⟨z₁, hz₁_notC, hz₁_g₁, rfl⟩
        exact (Finset.mem_sdiff.mp hmem).1
      by_cases hz₂_C : z₂ ∈ C_ann
      · obtain ⟨q', hq'_inter⟩ := hg'_hit ⟨z₂, Finset.mem_inter.mpr ⟨hz₂_g₁, hz₂_C⟩⟩
        obtain ⟨hq'_g', hq'_C'⟩ := Finset.mem_inter.mp hq'_inter
        have hq'_surf : q' ∈ surf2Verts K'.n lkTris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ q', g', hg', hq'_g'⟩
        exact ⟨q', Finset.mem_inter.mpr ⟨hq'_surf, hq'_C'⟩,
          Relation.ReflTransGen.single ⟨g', hg', hz₁_g', hq'_g'⟩⟩
      · have hz₂_g' : emb_out ⟨z₂, hz₂_C⟩ ∈ g' := by
          have hmem : emb_out ⟨z₂, hz₂_C⟩ ∈ g' \ C'₂ := by
            rw [hg'_off, hMem_liftOut]
            exact ⟨z₂, hz₂_C, hz₂_g₁, rfl⟩
          exact (Finset.mem_sdiff.mp hmem).1
        obtain ⟨q', hq'_mem, hWalk'⟩ := hPz₂ hz₂_C
        exact ⟨q', hq'_mem, Relation.ReflTransGen.head ⟨g', hg', hz₁_g', hz₂_g'⟩ hWalk'⟩
    have hWalk_transfer : ∀ z z_base : Fin K₁.n,
        Relation.ReflTransGen R₁ z z_base → z_base ∈ C_ann → P_reach z := by
      intro z z_base hWalk
      induction hWalk using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hz_base_C hz_notC
        exact absurd hz_base_C hz_notC
      | @head x y hstep _ ih =>
        intro hz_base_C
        exact hStep_bwd x y hstep (ih hz_base_C)
    have hInter_pos : 0 < (surf2Verts K₁.n lkK₁ ∩ C_ann).card := by omega
    obtain ⟨z_base, hz_base_inter⟩ := Finset.card_pos.mp hInter_pos
    obtain ⟨hz_base_surf, hz_base_C⟩ := Finset.mem_inter.mp hz_base_inter
    have hConn_lkK₁ := hDisk₁.2.2.2.2.2.1.2
    intro q hq_out
    rw [hSurfOut_eq, hMem_liftOut] at hq_out
    obtain ⟨z, hz_notC, hz_surf, rfl⟩ := hq_out
    have hWalk₁ := hConn_lkK₁ z hz_surf z_base hz_base_surf
    exact hWalk_transfer z z_base hWalk₁ hz_base_C hz_notC

  exact ⟨hDisk₁, hVertBound₁, hVolBound₁, hSurfOut_card, hReach, hLkTris_len⟩

