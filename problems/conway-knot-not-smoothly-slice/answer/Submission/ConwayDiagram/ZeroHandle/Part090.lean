import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part087
import Submission.ConwayDiagram.ZeroHandle.Part088
import Submission.ConwayDiagram.ZeroHandle.Part089

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tpzvt_corner_outside_and_facets : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       let C'₁ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C₁ N₂)
       ∀ (u : Fin N₂) (a : Fin C₁.card),
         ι_surf (Pi.single u 1) = Pi.single a 1 →
         (let v := fc1tpzVMap C₁ N₂ u
          let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
            (fun t' => zhTetFinset t' \ {v})
          let V_lk := surf2Verts K'.n lkTris
          let d₂ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
          ∃ V₀ F₀ d₁ : ℕ,
            F₀ + 4 = 2 * V₀ ∧
            d₁ ≤ V₀ ∧
            2 * d₁ ≤ F₀ ∧
            lkTris.length = (F₀ - 2 * d₁) + 2 * d₂ ∧
            (V_lk \ C'₁).card = V₀ - d₁ ∧
            (∀ q ∈ V_lk \ C'₁, ∃ q' ∈ V_lk ∩ C'₁,
              Relation.ReflTransGen (fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g) q q'))) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch K' C'₁ u a hCorner v lkTris V_lk d₂
  obtain ⟨hCombK, _, _, _, _, _, _, _, _, _, _, hNoSubX0, _, hStarX0,
    hSigZero, _, _, hSurfSides, _, _, _⟩ := id hState
  obtain ⟨_, hKTetsMapNodup, hKCard4, hKVertSurj, hKFaceMult, _, hKLinks⟩ := id hCombK
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodupOri1, hF1_iff, hPosTet1,
    _, _, hFullE1, hFullF1, _, _⟩ := id hSel
  obtain ⟨hOri2, _, _, _, hCornerUniq, _, hEdgeChain⟩ := id hRef
  obtain ⟨hPatchUniq, _, hPatchBdry⟩ := id hPatch

  
  have hInstFin : ∀ m : ℕ,
      (fun x y : Fin m => Classical.propDecidable (x = y)) = instDecidableEqFin m :=
    fun _ => Subsingleton.elim _ _
  have hSingleClassEq : ∀ {m : ℕ} (x : Fin m) (r : ℝ),
      @Pi.single (Fin m) (fun _ => ℝ) _ (fun x₁ x₂ => Classical.propDecidable (x₁ = x₂)) x r =
        Pi.single x r := by
    intro m x r
    rw [hInstFin m]

  let N' : ℕ := fc1tpzNOut C₁ + N₂
  let F₁ : List (Finset (Fin K.n)) := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  let v₀ : Fin K.n := vOf a
  let T_v0 : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
    K.tets.filter (fun t => decide (v₀ ∈ zhTetFinset t))
  let lkK : List (Finset (Fin K.n)) := T_v0.map (fun t => zhTetFinset t \ {v₀})
  let VK₀ : Finset (Fin K.n) := surf2Verts K.n lkK
  let V₀ : ℕ := VK₀.card
  let F₀ : ℕ := T_v0.length
  let d₁ : ℕ := (tris_ori.filter (fun σ => decide (a ∈ dTriFinset σ))).length
  let S_a : Finset (CombTri C₁.card) :=
    (tris_ori.filter (fun σ => decide (a ∈ dTriFinset σ))).toFinset
  let fOf : CombTri C₁.card → Finset (Fin K.n) := fun σ => {vOf σ.1, vOf σ.2.1, vOf σ.2.2}
  let T3_of : CombTri C₁.card → Finset (Fin K.n × Fin K.n × Fin K.n × Fin K.n) :=
    fun σ => K.tets.toFinset.filter (fun t => fOf σ ⊆ zhTetFinset t)
  let vMap : Fin N₂ → Fin N' := fc1tpzVMap C₁ N₂
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin N' := fc1tpzEmbOut C₁ N₂
  let C'₁₀ : Finset (Fin N') := Finset.univ.image vMap
  let V_lk₀ : Finset (Fin N') := surf2Verts N' lkTris

  
  have hvOf_inj : Function.Injective vOf :=
    fun i j hij => C₁.equivFin.symm.injective (Subtype.ext hij)
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ :=
    fun i => (C₁.equivFin.symm i).2
  have hv₀_C1 : v₀ ∈ C₁ := hvOf_mem a
  have hv₀_X0 : v₀ ∈ X₀ := hC1_sub_X0 hv₀_C1
  have hKTetsNodup : K.tets.Nodup := List.Nodup.of_map zhTetFinset hKTetsMapNodup
  have hTv0_nodup : T_v0.Nodup := hKTetsNodup.filter _

  
  have hInt_v₀ : ∀ f : Finset (Fin K.n), K.isBdryFace f → v₀ ∉ f := by
    obtain ⟨t_init, ht_init, hv₀_t⟩ := hKVertSurj v₀
    have hne : (zhTetFinset t_init ∩ X₀).Nonempty :=
      ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t, hv₀_X0⟩⟩
    exact (hStarX0 t_init ht_init hne).2 v₀ hv₀_t
  obtain ⟨hLkClosed, hLkConn, hLkEuler⟩ := (hKLinks v₀).1 hInt_v₀
  have hEuler0 : F₀ + 4 = 2 * V₀ := by
    obtain ⟨_, hLkNodup, hLkCard3, hLkEdgeMult2, _⟩ := hLkClosed
    have hDoubleCount : 2 * (surf2Edges K.n lkK).card = 3 * lkK.length := by
      have hRow : ∀ g ∈ lkK.toFinset,
          (∑ e ∈ surf2Edges K.n lkK, if e ⊆ g then (1 : ℕ) else 0) = 3 := by
        intro g hg
        have hg_mem : g ∈ lkK := List.mem_toFinset.mp hg
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : (surf2Edges K.n lkK).filter (fun e => e ⊆ g) = g.powersetCard 2 := by
          ext e
          simp only [Finset.mem_filter, surf2Edges, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hc2, _⟩, hsub⟩ => ⟨hsub, hc2⟩,
                 fun ⟨hsub, hc2⟩ => ⟨⟨hc2, g, hg_mem, hsub⟩, hsub⟩⟩
        rw [hEq, Finset.card_powersetCard, hLkCard3 g hg_mem]
        rfl
      have hCol : ∀ e ∈ surf2Edges K.n lkK,
          (∑ g ∈ lkK.toFinset, if e ⊆ g then (1 : ℕ) else 0) = 2 := by
        intro e he
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : lkK.toFinset.filter (fun g => e ⊆ g) =
            (lkK.filter (fun g => decide (e ⊆ g))).toFinset := by
          ext g
          simp
        rw [hEq, List.toFinset_card_of_nodup (hLkNodup.filter _)]
        exact hLkEdgeMult2 e he
      have hSum1 : (∑ g ∈ lkK.toFinset, ∑ e ∈ surf2Edges K.n lkK,
          if e ⊆ g then (1 : ℕ) else 0) = 3 * lkK.length := by
        rw [Finset.sum_congr rfl hRow, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hLkNodup]
        ring
      have hSum2 : (∑ g ∈ lkK.toFinset, ∑ e ∈ surf2Edges K.n lkK,
          if e ⊆ g then (1 : ℕ) else 0) = 2 * (surf2Edges K.n lkK).card := by
        rw [Finset.sum_comm, Finset.sum_congr rfl hCol, Finset.sum_const, smul_eq_mul]
        ring
      omega
    have hLkLen : lkK.length = F₀ := List.length_map _
    have hEuler' : (V₀ : ℤ) - ((surf2Edges K.n lkK).card : ℤ) + (lkK.length : ℤ) = 2 := hLkEuler
    omega

  
  obtain ⟨_, _, hTrisOriNodup, hTrisOriDist, _, hDirSymm1, hLinkOri1, _⟩ := id hOri1
  obtain ⟨us₁, hus₁_nodup, ha_not_us₁, hus₁_len3, hPerm₁⟩ := hLinkOri1 a
  have hCombArrowsLen : ∀ (L : List (CombTri C₁.card)),
      (combLinkArrows L a).length = (L.filter (fun σ => decide (a ∈ dTriFinset σ))).length := by
    intro L
    induction L with
    | nil => rfl
    | cons σ tl ih =>
      unfold combLinkArrows at ih ⊢
      rw [List.filterMap_cons, List.filter_cons]
      by_cases h1 : a = σ.1
      · have ha_mem : a ∈ dTriFinset σ := by simp [dTriFinset, h1]
        rw [if_pos h1, decide_eq_true ha_mem]
        simp only [ite_true, List.length_cons]
        rw [ih]
      · by_cases h2 : a = σ.2.1
        · have ha_mem : a ∈ dTriFinset σ := by simp [dTriFinset, h2]
          rw [if_neg h1, if_pos h2, decide_eq_true ha_mem]
          simp only [ite_true, List.length_cons]
          rw [ih]
        · by_cases h3 : a = σ.2.2
          · have ha_mem : a ∈ dTriFinset σ := by simp [dTriFinset, h3]
            rw [if_neg h1, if_neg h2, if_pos h3, decide_eq_true ha_mem]
            simp only [ite_true, List.length_cons]
            rw [ih]
          · have ha_not : a ∉ dTriFinset σ := by simp [dTriFinset, h1, h2, h3]
            rw [if_neg h1, if_neg h2, if_neg h3, decide_eq_false ha_not]
            simp only [Bool.false_eq_true, ite_false]
            exact ih
  have hus₁_len : us₁.length = d₁ := by
    have h1 := hPerm₁.length_eq
    rw [List.length_map, List.length_finRange, hCombArrowsLen] at h1
    exact h1.symm
  have hfOf_eq_img : ∀ σ : CombTri C₁.card, fOf σ = (dTriFinset σ).image vOf := by
    intro σ
    ext z
    simp [fOf, dTriFinset]
  have hVK0_inter : VK₀ ∩ C₁ = us₁.toFinset.image vOf := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨hz_VK, hz_C1⟩
      let b : Fin C₁.card := C₁.equivFin ⟨z, hz_C1⟩
      have hb_vOf : vOf b = z := by
        dsimp only [vOf, b]
        exact congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨z, hz_C1⟩)
      refine ⟨b, ?_, hb_vOf⟩
      obtain ⟨g, hg, hz_g⟩ := (Finset.mem_filter.mp hz_VK).2
      rcases List.mem_map.mp hg with ⟨t, ht_v0, rfl⟩
      obtain ⟨ht, hv₀_dec⟩ := List.mem_filter.mp ht_v0
      have hv₀_t : v₀ ∈ zhTetFinset t := of_decide_eq_true hv₀_dec
      obtain ⟨hz_t, hz_ne_s⟩ := Finset.mem_sdiff.mp hz_g
      have hzv₀_ne : z ≠ v₀ := Finset.notMem_singleton.mp hz_ne_s
      have hba_ne : b ≠ a := fun h => hzv₀_ne (by rw [← hb_vOf, h])
      have he_card : ({v₀, z} : Finset (Fin K.n)).card = 2 := Finset.card_pair hzv₀_ne.symm
      have he_sub_C1 : ({v₀, z} : Finset (Fin K.n)) ⊆ C₁ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv₀_C1
        · exact (Finset.mem_singleton.mp hx') ▸ hz_C1
      have he_sub_t : ({v₀, z} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv₀_t
        · exact (Finset.mem_singleton.mp hx') ▸ hz_t
      have he_edge : ({v₀, z} : Finset (Fin K.n)) ∈ surf2Edges K.n F₁ :=
        hFullE1 {v₀, z} he_card he_sub_C1 ⟨t, ht, he_sub_t⟩
      obtain ⟨_, f, hf_F1, he_sub_f⟩ := (Finset.mem_filter.mp he_edge).2
      obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF1_iff f).mp hf_F1
      have hf_eq' : f = fOf σ := hf_eq
      have ha_f : vOf a ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
        change vOf a ∈ fOf σ
        rw [← hf_eq']
        exact he_sub_f (Finset.mem_insert_self v₀ {z})
      have hb_f : vOf b ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
        change vOf b ∈ fOf σ
        rw [hb_vOf, ← hf_eq']
        exact he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
      have ha_σ : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_f
        rcases ha_f with h | h | h
        · exact Or.inl (hvOf_inj h)
        · exact Or.inr (Or.inl (hvOf_inj h))
        · exact Or.inr (Or.inr (hvOf_inj h))
      have hb_σ : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_f
        rcases hb_f with h | h | h
        · exact Or.inl (hvOf_inj h)
        · exact Or.inr (Or.inl (hvOf_inj h))
        · exact Or.inr (Or.inr (hvOf_inj h))
      obtain ⟨hd12, hd23, hd31⟩ := hTrisOriDist σ hσ_mem
      have hArrow : ∃ p ∈ combLinkArrows tris_ori a, b = p.1 ∨ b = p.2 := by
        rcases ha_σ with ha_eq | ha_eq | ha_eq
        · refine ⟨(σ.2.1, σ.2.2), List.mem_filterMap.mpr ⟨σ, hσ_mem, by simp [ha_eq]⟩, ?_⟩
          rcases hb_σ with hb_eq | hb_eq | hb_eq
          · exact absurd (hb_eq.trans ha_eq.symm) hba_ne
          · exact Or.inl hb_eq
          · exact Or.inr hb_eq
        · refine ⟨(σ.2.2, σ.1),
            List.mem_filterMap.mpr ⟨σ, hσ_mem, by simp [ha_eq, hd12.symm]⟩, ?_⟩
          rcases hb_σ with hb_eq | hb_eq | hb_eq
          · exact Or.inr hb_eq
          · exact absurd (hb_eq.trans ha_eq.symm) hba_ne
          · exact Or.inl hb_eq
        · refine ⟨(σ.1, σ.2.1),
            List.mem_filterMap.mpr ⟨σ, hσ_mem, by simp [ha_eq, hd31, hd23.symm]⟩, ?_⟩
          rcases hb_σ with hb_eq | hb_eq | hb_eq
          · exact Or.inl hb_eq
          · exact Or.inr hb_eq
          · exact absurd (hb_eq.trans ha_eq.symm) hba_ne
      obtain ⟨p, hp_mem, hb_p⟩ := hArrow
      have hp_cyc := hPerm₁.mem_iff.mp hp_mem
      rcases List.mem_map.mp hp_cyc with ⟨idx, _, hp_eq⟩
      rw [← hp_eq] at hb_p
      rcases hb_p with hb_eq | hb_eq
      · rw [hb_eq]; exact List.getElem_mem idx.isLt
      · rw [hb_eq]; exact List.getElem_mem _
    · rintro ⟨b, hb_us₁, rfl⟩
      refine ⟨?_, hvOf_mem b⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb_us₁
      let idx : Fin us₁.length := ⟨k, hk⟩
      let p := (us₁[idx.val]'idx.isLt,
        us₁[(idx.val + 1) % us₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)))
      have hp_cyc : p ∈ (List.finRange us₁.length).map (fun i =>
          (us₁[i.val]'i.isLt,
           us₁[(i.val + 1) % us₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
        List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
      have hp_arr : p ∈ combLinkArrows tris_ori a := hPerm₁.mem_iff.mpr hp_cyc
      obtain ⟨σ, hσ_mem, hσ_opt⟩ := List.mem_filterMap.mp hp_arr
      have hab_σ : a ∈ dTriFinset σ ∧ us₁[k]'hk ∈ dTriFinset σ := by
        dsimp only [p, idx] at hσ_opt
        split_ifs at hσ_opt with h1 h2 h3
        · injection hσ_opt with hp_eq
          have hb_eq : σ.2.1 = us₁[k] := congrArg Prod.fst hp_eq
          exact ⟨by simp [dTriFinset, h1], by simp [dTriFinset, ← hb_eq]⟩
        · injection hσ_opt with hp_eq
          have hb_eq : σ.2.2 = us₁[k] := congrArg Prod.fst hp_eq
          exact ⟨by simp [dTriFinset, h2], by simp [dTriFinset, ← hb_eq]⟩
        · injection hσ_opt with hp_eq
          have hb_eq : σ.1 = us₁[k] := congrArg Prod.fst hp_eq
          exact ⟨by simp [dTriFinset, h3], by simp [dTriFinset, ← hb_eq]⟩
      have hba_ne : us₁[k]'hk ≠ a := fun h => ha_not_us₁ (h ▸ hb_us₁)
      have hvba_ne : vOf (us₁[k]'hk) ≠ v₀ := fun h => hba_ne (hvOf_inj h)
      obtain ⟨t_pos, ht_pos, hf_sub, _, _⟩ := hPosTet1 σ hσ_mem
      have hf_sub' : fOf σ ⊆ zhTetFinset t_pos := hf_sub
      have ha_f : v₀ ∈ fOf σ := by
        rw [hfOf_eq_img]
        exact Finset.mem_image_of_mem vOf hab_σ.1
      have hb_f : vOf (us₁[k]'hk) ∈ fOf σ := by
        rw [hfOf_eq_img]
        exact Finset.mem_image_of_mem vOf hab_σ.2
      have ht_Tv0 : t_pos ∈ T_v0 :=
        List.mem_filter.mpr ⟨ht_pos, decide_eq_true (hf_sub' ha_f)⟩
      have hg_lkK : zhTetFinset t_pos \ {v₀} ∈ lkK :=
        List.mem_map.mpr ⟨t_pos, ht_Tv0, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zhTetFinset t_pos \ {v₀}, hg_lkK,
        Finset.mem_sdiff.mpr ⟨hf_sub' hb_f, Finset.notMem_singleton.mpr hvba_ne⟩⟩
  have hVK0_inter_card : (VK₀ ∩ C₁).card = d₁ := by
    rw [hVK0_inter, Finset.card_image_of_injective _ hvOf_inj,
      List.toFinset_card_of_nodup hus₁_nodup, hus₁_len]
  have hVK0_inter_ne : (VK₀ ∩ C₁).Nonempty := by
    rw [← Finset.card_pos, hVK0_inter_card, ← hus₁_len]
    omega
  have hVK0_split : (VK₀ \ C₁).card + (VK₀ ∩ C₁).card = V₀ :=
    Finset.card_sdiff_add_card_inter VK₀ C₁
  have hd1_le_V0 : d₁ ≤ V₀ := by omega
  have hVK0_sdiff_card : (VK₀ \ C₁).card = V₀ - d₁ := by omega

  
  have hCardInterLe3 : ∀ t ∈ K.tets, (zhTetFinset t ∩ C₁).card ≤ 3 := by
    intro t ht
    by_contra hlt
    have hge4 : 4 ≤ (zhTetFinset t ∩ C₁).card := by omega
    have hEq : zhTetFinset t ∩ C₁ = zhTetFinset t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hKCard4 t ht]; exact hge4)
    apply hNoSubX0 t ht
    intro z hz
    rw [← hEq] at hz
    exact hC1_sub_X0 (Finset.mem_inter.mp hz).2
  have hSa_card : S_a.card = d₁ :=
    List.toFinset_card_of_nodup (hTrisOriNodup.filter _)
  have hT3_props : ∀ σ ∈ S_a,
      (T3_of σ).card = 2 ∧
      T3_of σ ⊆ T_v0.toFinset ∧
      ∀ t ∈ T3_of σ, zhTetFinset t ∩ C₁ = fOf σ := by
    intro σ hσ_Sa
    obtain ⟨hσ_mem, ha_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hσ_Sa)
    have ha_σ : a ∈ dTriFinset σ := of_decide_eq_true ha_dec
    obtain ⟨hd12, hd23, hd31⟩ := hTrisOriDist σ hσ_mem
    have hdTri_card3 : (dTriFinset σ).card = 3 := by
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem (by simp [hd12, hd31.symm]),
        Finset.card_pair hd23]
    have hf_card3 : (fOf σ).card = 3 := by
      rw [hfOf_eq_img, Finset.card_image_of_injective _ hvOf_inj, hdTri_card3]
    have hf_sub_C1 : fOf σ ⊆ C₁ := by
      rw [hfOf_eq_img]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      exact hvOf_mem i
    have hv₀_f : v₀ ∈ fOf σ := by
      rw [hfOf_eq_img]
      exact Finset.mem_image_of_mem vOf ha_σ
    have hf_F1 : fOf σ ∈ F₁ := (hF1_iff (fOf σ)).mpr ⟨σ, hσ_mem, rfl⟩
    have hf_surf : fOf σ ∈ fc1SurfTris K X₀ := (List.mem_filter.mp hf_F1).1
    obtain ⟨⟨t_neg, ht_neg, hf_neg, hsig_neg⟩, ⟨t_pos, ht_pos, hf_pos, hsig_pos⟩⟩ :=
      hSurfSides (fOf σ) hf_surf
    have ht_ne : t_neg ≠ t_pos := by
      intro hEq
      have hSdiff_card : (zhTetFinset t_neg \ fOf σ).card = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hf_neg
        rw [hKCard4 t_neg ht_neg, hf_card3] at h1
        omega
      obtain ⟨w_neg, hw_neg⟩ := Finset.card_pos.mp (by omega : 0 < (zhTetFinset t_neg \ fOf σ).card)
      have hs1 : σ_side w_neg = -1 := hsig_neg w_neg hw_neg
      have hw_pos : w_neg ∈ zhTetFinset t_pos \ fOf σ := hEq ▸ hw_neg
      have hs2 : σ_side w_neg = 1 := hsig_pos w_neg hw_pos
      omega
    have ht_neg_mem : t_neg ∈ T3_of σ :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_neg, hf_neg⟩
    have ht_pos_mem : t_pos ∈ T3_of σ :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_pos, hf_pos⟩
    have hge2 : 2 ≤ (T3_of σ).card := by
      have hsub : ({t_neg, t_pos} : Finset _) ⊆ T3_of σ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ht_neg_mem
        · exact (Finset.mem_singleton.mp hx') ▸ ht_pos_mem
      have hc2 : ({t_neg, t_pos} : Finset _).card = 2 := Finset.card_pair ht_ne
      exact hc2 ▸ Finset.card_le_card hsub
    have hT3_eq_flt : T3_of σ =
        (K.tets.filter (fun t => decide (fOf σ ⊆ zhTetFinset t))).toFinset := by
      ext t
      simp [T3_of]
    have hle2 : (T3_of σ).card ≤ 2 := by
      rw [hT3_eq_flt, List.toFinset_card_of_nodup (hKTetsNodup.filter _)]
      rcases hKFaceMult (fOf σ) hf_card3 ⟨t_pos, ht_pos, hf_pos⟩ with h1 | h2 <;> omega
    refine ⟨by omega, ?_, ?_⟩
    · intro t ht_T3
      obtain ⟨ht_K_fin, hf_sub_t⟩ := Finset.mem_filter.mp ht_T3
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_toFinset.mp ht_K_fin, decide_eq_true (hf_sub_t hv₀_f)⟩)
    · intro t ht_T3
      obtain ⟨ht_K_fin, hf_sub_t⟩ := Finset.mem_filter.mp ht_T3
      have ht_K : t ∈ K.tets := List.mem_toFinset.mp ht_K_fin
      have hsub_inter : fOf σ ⊆ zhTetFinset t ∩ C₁ :=
        Finset.subset_inter hf_sub_t hf_sub_C1
      exact (Finset.eq_of_subset_of_card_le hsub_inter
        (by rw [hf_card3]; exact hCardInterLe3 t ht_K)).symm
  have hT3_disj : (S_a : Set (CombTri C₁.card)).PairwiseDisjoint T3_of := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    change Disjoint (T3_of σ₁) (T3_of σ₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hEq_f : fOf σ₁ = fOf σ₂ :=
      ((hT3_props σ₁ hσ₁).2.2 t ht₁).symm.trans ((hT3_props σ₂ hσ₂).2.2 t ht₂)
    rw [hfOf_eq_img, hfOf_eq_img] at hEq_f
    have hEq_d : dTriFinset σ₁ = dTriFinset σ₂ := Finset.image_injective hvOf_inj hEq_f
    have hσ₁_mem : σ₁ ∈ tris_ori := (List.mem_filter.mp (List.mem_toFinset.mp hσ₁)).1
    have hσ₂_mem : σ₂ ∈ tris_ori := (List.mem_filter.mp (List.mem_toFinset.mp hσ₂)).1
    exact hne (List.inj_on_of_nodup_map hNodupOri1 hσ₁_mem hσ₂_mem hEq_d)
  have hBiSub : S_a.biUnion T3_of ⊆ T_v0.toFinset := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨σ, hσ, ht_σ⟩
    exact (hT3_props σ hσ).2.1 ht_σ
  have hBiCard : (S_a.biUnion T3_of).card = 2 * d₁ := by
    rw [Finset.card_biUnion hT3_disj]
    have hcongr : ∀ σ ∈ S_a, (T3_of σ).card = 2 := fun σ hσ => (hT3_props σ hσ).1
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, hSa_card]
    ring
  have hTv0_card : T_v0.toFinset.card = F₀ := List.toFinset_card_of_nodup hTv0_nodup
  have hd1_le_F0 : 2 * d₁ ≤ F₀ := by
    have hle := Finset.card_le_card hBiSub
    omega
  have hRemCard : (T_v0.toFinset \ S_a.biUnion T3_of).card = F₀ - 2 * d₁ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hBiSub
    omega
  have hRemC12 : ∀ t ∈ T_v0.toFinset \ S_a.biUnion T3_of,
      (zhTetFinset t ∩ C₁).card = 1 ∨ (zhTetFinset t ∩ C₁).card = 2 := by
    intro t ht_rem
    obtain ⟨ht_Tv0_fin, ht_not_bi⟩ := Finset.mem_sdiff.mp ht_rem
    obtain ⟨ht_K, hv₀_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht_Tv0_fin)
    have hv₀_t : v₀ ∈ zhTetFinset t := of_decide_eq_true hv₀_dec
    have hge1 : 1 ≤ (zhTetFinset t ∩ C₁).card :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C1⟩⟩
    have hle3 : (zhTetFinset t ∩ C₁).card ≤ 3 := hCardInterLe3 t ht_K
    by_cases hc3 : (zhTetFinset t ∩ C₁).card = 3
    · exfalso
      let f := zhTetFinset t ∩ C₁
      have hf_F1 : f ∈ F₁ :=
        hFullF1 f hc3 Finset.inter_subset_right ⟨t, ht_K, Finset.inter_subset_left⟩
      obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF1_iff f).mp hf_F1
      have hf_eq' : f = fOf σ := hf_eq
      have hv₀_f : vOf a ∈ fOf σ := by
        rw [← hf_eq']
        exact Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C1⟩
      rw [hfOf_eq_img] at hv₀_f
      rcases Finset.mem_image.mp hv₀_f with ⟨i, hi_σ, hi_eq⟩
      have ha_σ : a ∈ dTriFinset σ := (hvOf_inj hi_eq) ▸ hi_σ
      have hσ_Sa : σ ∈ S_a :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hσ_mem, decide_eq_true ha_σ⟩)
      have hf_sub_t : fOf σ ⊆ zhTetFinset t := by
        rw [← hf_eq']
        exact Finset.inter_subset_left
      have ht_T3 : t ∈ T3_of σ :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht_K, hf_sub_t⟩
      exact ht_not_bi (Finset.mem_biUnion.mpr ⟨σ, hσ_Sa, ht_T3⟩)
    · omega

  
  have hTris2Nodup : tris₂.Nodup := hOri2.2.2.1
  have hPatchDegSum : ∑ σ ∈ S_a,
      ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length = d₂ := by
    let F_all : Finset (CombTri N₂) :=
      (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).toFinset
    let F_pat : CombTri C₁.card → Finset (CombTri N₂) := fun σ =>
      ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).toFinset
    have hFall_card : F_all.card = d₂ :=
      List.toFinset_card_of_nodup (hTris2Nodup.filter _)
    have hFpat_card : ∀ σ : CombTri C₁.card, (F_pat σ).card =
        ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
      intro σ
      have hPatNodup : (fc1tpPatchTris σ tris₂ ι_surf).Nodup := by
        unfold fc1tpPatchTris
        exact hTris2Nodup.filter _
      exact List.toFinset_card_of_nodup (hPatNodup.filter _)
    have hPatDisj : (S_a : Set (CombTri C₁.card)).PairwiseDisjoint F_pat := by
      intro σ₁ hσ₁ σ₂ hσ₂ hne
      change Disjoint (F_pat σ₁) (F_pat σ₂)
      rw [Finset.disjoint_left]
      intro τ hτ₁ hτ₂
      have hσ₁_mem : σ₁ ∈ tris_ori := (List.mem_filter.mp (List.mem_toFinset.mp hσ₁)).1
      have hσ₂_mem : σ₂ ∈ tris_ori := (List.mem_filter.mp (List.mem_toFinset.mp hσ₂)).1
      have hτ_p1 : τ ∈ fc1tpPatchTris σ₁ tris₂ ι_surf :=
        (List.mem_filter.mp (List.mem_toFinset.mp hτ₁)).1
      have hτ_p2 : τ ∈ fc1tpPatchTris σ₂ tris₂ ι_surf :=
        (List.mem_filter.mp (List.mem_toFinset.mp hτ₂)).1
      have hτ_mem : τ ∈ tris₂ := by
        unfold fc1tpPatchTris at hτ_p1
        exact (List.mem_filter.mp hτ_p1).1
      obtain ⟨_, _, hUniq⟩ := hPatchUniq τ hτ_mem
      exact hne ((hUniq σ₁ ⟨hσ₁_mem, hτ_p1⟩).trans (hUniq σ₂ ⟨hσ₂_mem, hτ_p2⟩).symm)
    have hBiEq : S_a.biUnion F_pat = F_all := by
      ext τ
      simp only [Finset.mem_biUnion, F_pat, F_all, List.mem_toFinset, List.mem_filter]
      constructor
      · rintro ⟨σ, _, hτ_pat, hu_dec⟩
        unfold fc1tpPatchTris at hτ_pat
        exact ⟨(List.mem_filter.mp hτ_pat).1, hu_dec⟩
      · rintro ⟨hτ_mem, hu_dec⟩
        have hu_τ : u ∈ dTriFinset τ := of_decide_eq_true hu_dec
        obtain ⟨σ, ⟨hσ_mem, hτ_pat⟩, _⟩ := hPatchUniq τ hτ_mem
        have hCarr : ∀ u' ∈ dTriFinset τ,
            ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card (dTriFinset σ) := by
          unfold fc1tpPatchTris at hτ_pat
          have hDec := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hτ_pat).2
          rwa [hInstFin N₂] at hDec
        have hSingleCarr : Pi.single a (1 : ℝ) ∈ simplexCarrier C₁.card (dTriFinset σ) := by
          rw [← hCorner]
          exact hCarr u hu_τ
        have ha_σ : a ∈ dTriFinset σ := by
          by_contra ha_not
          have h0 := hSingleCarr.2.2 a ha_not
          rw [Pi.single_eq_same] at h0
          norm_num at h0
        refine ⟨σ, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hσ_mem, decide_eq_true ha_σ⟩),
          hτ_pat, hu_dec⟩
    calc ∑ σ ∈ S_a,
          ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length
        = ∑ σ ∈ S_a, (F_pat σ).card := Finset.sum_congr rfl (fun σ _ => (hFpat_card σ).symm)
      _ = (S_a.biUnion F_pat).card := (Finset.card_biUnion hPatDisj).symm
      _ = F_all.card := by rw [hBiEq]
      _ = d₂ := hFall_card

  
  have hDisj_EV : ∀ (x : {w : Fin K.n // w ∉ C₁}) (u' : Fin N₂), emb_out x ≠ vMap u' := by
    intro x u' hEq
    have h1 : (emb_out x).val < fc1tpzNOut C₁ := Fin.castAdd_lt N₂ _
    have h2 : (vMap u').val = fc1tpzNOut C₁ + u'.val := Fin.val_natAdd (fc1tpzNOut C₁) u'
    have hVal : (emb_out x).val = (vMap u').val := congrArg Fin.val hEq
    omega
  have hEmbNotC'1 : ∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u', _, hu'_eq⟩
    exact hDisj_EV x u' hu'_eq.symm
  have hVMapMemC'1 : ∀ u' : Fin N₂, vMap u' ∈ C'₁₀ :=
    fun u' => Finset.mem_image_of_mem vMap (Finset.mem_univ u')
  have hInj_vMap : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C₁)
  have hInj_emb : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 := Fin.castAdd_injective (fc1tpzNOut C₁) N₂ hEq
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    have hval : x₁.1 = x₂.1 := congrArg (Subtype.val : ↥(fc1tpzOutFinset C₁) → Fin K.n) h2
    exact Subtype.ext hval

  
  have hFindCorner : ∀ (i : Fin C₁.card) (u_i : Fin N₂),
      ι_surf (Pi.single u_i 1) = Pi.single i 1 →
      (letI := Classical.propDecidable
       (List.finRange N₂).find? (fun u' =>
         decide (ι_surf (Pi.single u' 1) = Pi.single i 1))) =
        some u_i := by
    intro i u_i hu_i
    let p_fn : Fin N₂ → Bool := fun u' =>
      letI := Classical.propDecidable
      decide (ι_surf (Pi.single u' 1) = Pi.single i 1)
    change (List.finRange N₂).find? p_fn = some u_i
    cases hF : (List.finRange N₂).find? p_fn with
    | none =>
      exfalso
      have hFalse := List.find?_eq_none.mp hF u_i (List.mem_finRange u_i)
      have hp_true : p_fn u_i = true := by
        dsimp only [p_fn]
        rw [hInstFin N₂, hInstFin C₁.card]
        exact @decide_eq_true _ (Classical.propDecidable _) hu_i
      exact hFalse hp_true
    | some u_f =>
      have hpf : p_fn u_f = true := List.find?_some hF
      dsimp only [p_fn] at hpf
      rw [hInstFin N₂, hInstFin C₁.card] at hpf
      have hu_f : ι_surf (Pi.single u_f 1) = Pi.single i 1 :=
        @of_decide_eq_true _ (Classical.propDecidable _) hpf
      obtain ⟨_, _, hUniq⟩ := hCornerUniq i
      have hEq : u_f = u_i := (hUniq u_f hu_f).trans (hUniq u_i hu_i).symm
      exact congrArg some hEq
  have hMapVOpt_tot : ∀ z : Fin K.n, ∃ q : Fin N', fc1tpzMapVOpt C₁ N₂ ι_surf z = some q := by
    intro z
    unfold fc1tpzMapVOpt
    by_cases hz : z ∈ C₁
    · rw [dif_pos hz]
      obtain ⟨u_z, hu_z, _⟩ := hCornerUniq (C₁.equivFin ⟨z, hz⟩)
      rw [hFindCorner (C₁.equivFin ⟨z, hz⟩) u_z hu_z]
      exact ⟨vMap u_z, rfl⟩
    · rw [dif_neg hz]
      exact ⟨emb_out ⟨z, hz⟩, rfl⟩
  have hMapVOpt_v0 : fc1tpzMapVOpt C₁ N₂ ι_surf v₀ = some v := by
    unfold fc1tpzMapVOpt
    rw [dif_pos hv₀_C1]
    have ha_eq : C₁.equivFin ⟨v₀, hv₀_C1⟩ = a := by
      have hsub : (⟨v₀, hv₀_C1⟩ : ↥C₁) = C₁.equivFin.symm a := Subtype.ext rfl
      rw [hsub, C₁.equivFin.apply_symm_apply]
    rw [ha_eq, hFindCorner a u hCorner]
    rfl
  have hMapVOpt_out : ∀ (z : Fin K.n) (hz : z ∉ C₁),
      fc1tpzMapVOpt C₁ N₂ ι_surf z = some (emb_out ⟨z, hz⟩) := by
    intro z hz
    unfold fc1tpzMapVOpt
    rw [dif_neg hz]
  have hMapVOpt_inv : ∀ (z : Fin K.n) (q : Fin N'),
      fc1tpzMapVOpt C₁ N₂ ι_surf z = some q →
      (q = v ↔ z = v₀) ∧ (q ∉ C'₁₀ → ∃ hz : z ∉ C₁, q = emb_out ⟨z, hz⟩) := by
    intro z q hOpt
    unfold fc1tpzMapVOpt at hOpt
    by_cases hz : z ∈ C₁
    · rw [dif_pos hz] at hOpt
      obtain ⟨u_z, hu_z, _⟩ := hCornerUniq (C₁.equivFin ⟨z, hz⟩)
      rw [hFindCorner (C₁.equivFin ⟨z, hz⟩) u_z hu_z] at hOpt
      injection hOpt with hq_eq
      have hq_eq' : q = vMap u_z := hq_eq.symm
      refine ⟨?_, fun hnot => absurd (hq_eq' ▸ hVMapMemC'1 u_z) hnot⟩
      constructor
      · intro hqv
        have huz_u : u_z = u := hInj_vMap (hq_eq'.symm.trans hqv)
        rw [huz_u, hCorner] at hu_z
        have hIdx : C₁.equivFin ⟨z, hz⟩ = a := by
          by_contra hne
          have h1 := congrFun hu_z a
          rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1
          norm_num at h1
        have hSub : (⟨z, hz⟩ : ↥C₁) = C₁.equivFin.symm a := by
          rw [← hIdx, C₁.equivFin.symm_apply_apply]
        exact congrArg Subtype.val hSub
      · rintro rfl
        have ha_eq : C₁.equivFin ⟨v₀, hv₀_C1⟩ = a := by
          have hsub : (⟨v₀, hv₀_C1⟩ : ↥C₁) = C₁.equivFin.symm a := Subtype.ext rfl
          rw [hsub, C₁.equivFin.apply_symm_apply]
        rw [ha_eq] at hu_z
        obtain ⟨_, _, hUniq⟩ := hCornerUniq a
        have huz_u : u_z = u := (hUniq u_z hu_z).trans (hUniq u hCorner).symm
        exact hq_eq'.trans (congrArg vMap huz_u)
    · rw [dif_neg hz] at hOpt
      injection hOpt with hq_eq
      have hq_eq' : q = emb_out ⟨z, hz⟩ := hq_eq.symm
      refine ⟨?_, fun _ => ⟨hz, hq_eq'⟩⟩
      constructor
      · intro hqv
        exact absurd (hq_eq'.symm.trans hqv) (hDisj_EV ⟨z, hz⟩ u)
      · rintro rfl
        exact absurd hv₀_C1 hz

  
  have hPairClassEq : ∀ {m : ℕ} (x y : Fin m),
      (letI := Classical.propDecidable; ({x, y} : Finset (Fin m))) = ({x, y} : Finset (Fin m)) := by
    intro m x y; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hTripleClassEq : ∀ {m : ℕ} (x y z : Fin m),
      (letI := Classical.propDecidable; ({x, y, z} : Finset (Fin m))) =
        ({x, y, z} : Finset (Fin m)) := by
    intro m x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]

  
  have hChCanSpec : ∀ (i₀ i₁ : Fin C₁.card), (i₀, i₁) ∈ combDirEdges tris_ori →
      let ch := fc1tpzChCan tris₂ ι_surf i₀ i₁
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single i₀ 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single i₁ 1) := by
    intro i₀ i₁ hDir
    obtain ⟨ch₀, hlen2, hnodup, h0, hL, hstep, hiff, hedge⟩ := hEdgeChain i₀ i₁ hDir
    have hEx : ∃ ch : List (Fin N₂),
        letI := Classical.propDecidable
        let F₂_std := tris₂.map dTriFinset
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single i₀ 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single i₁ 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ι_surf (Pi.single u₀ 1) i₁ < ι_surf (Pi.single u₁ 1) i₁ ∧
          (u₀, u₁) ∈ combDirEdges tris₂) ∧
        (∀ u' : Fin N₂, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {i₀, i₁} ↔ u' ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ F₂_std,
          (∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {i₀, i₁}) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
      refine ⟨ch₀, hlen2, hnodup, ?_, ?_, ?_, ?_, ?_⟩
      · intro hpos
        rw [hInstFin N₂, hInstFin C₁.card]
        exact h0 hpos
      · intro hlast
        rw [hInstFin N₂, hInstFin C₁.card]
        exact hL hlast
      · intro k hk
        dsimp only
        rw [hInstFin N₂]
        exact hstep k hk
      · intro u'
        rw [hInstFin N₂, hPairClassEq i₀ i₁]
        exact hiff u'
      · intro e he hsub
        have hsub' : ∀ u' ∈ e, ι_surf (Pi.single u' 1) ∈ simplexCarrier C₁.card {i₀, i₁} := by
          intro u' hu'
          have h1 := hsub u' hu'
          rwa [hInstFin N₂, hPairClassEq i₀ i₁] at h1
        obtain ⟨k, hk, he_eq⟩ := hedge e he hsub'
        refine ⟨k, hk, ?_⟩
        rw [hPairClassEq]
        exact he_eq
    have hEqCh : fc1tpzChCan tris₂ ι_surf i₀ i₁ = Classical.choose hEx := by
      unfold fc1tpzChCan
      exact dif_pos hEx
    have hSpec := Classical.choose_spec hEx
    let ch_c := Classical.choose hEx
    have hSpec_len : 2 ≤ ch_c.length := hSpec.1
    have hSpec_nodup : ch_c.Nodup := hSpec.2.1
    have hSpec_0 : ∀ hpos : 0 < ch_c.length,
        ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun x₁ x₂ => Classical.propDecidable (x₁ = x₂)) (ch_c[0]'hpos) 1) =
        @Pi.single (Fin C₁.card) (fun _ => ℝ) _
          (fun x₁ x₂ => Classical.propDecidable (x₁ = x₂)) i₀ 1 := hSpec.2.2.1
    have hSpec_L : ∀ hlast : ch_c.length - 1 < ch_c.length,
        ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
          (fun x₁ x₂ => Classical.propDecidable (x₁ = x₂)) (ch_c[ch_c.length - 1]'hlast) 1) =
        @Pi.single (Fin C₁.card) (fun _ => ℝ) _
          (fun x₁ x₂ => Classical.propDecidable (x₁ = x₂)) i₁ 1 := hSpec.2.2.2.1
    dsimp only
    rw [hEqCh]
    refine ⟨hSpec_len, hSpec_nodup, ?_, ?_⟩
    · intro hpos
      have h1 := hSpec_0 hpos
      rwa [hSingleClassEq, hSingleClassEq] at h1
    · intro hlast
      have h1 := hSpec_L hlast
      rwa [hSingleClassEq, hSingleClassEq] at h1

  
  
  have hCoarseEdgeDir : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n), t ∈ K.tets →
      ∀ (i₀ i₁ : Fin C₁.card), i₀ < i₁ →
        vOf i₀ ∈ zhTetFinset t → vOf i₁ ∈ zhTetFinset t →
        (i₀, i₁) ∈ combDirEdges tris_ori := by
    intro t ht i₀ i₁ hlt hi₀_t hi₁_t
    have hij_ne : i₀ ≠ i₁ := ne_of_lt hlt
    have hv_ne : vOf i₀ ≠ vOf i₁ := fun h => hij_ne (hvOf_inj h)
    have he_card : ({vOf i₀, vOf i₁} : Finset (Fin K.n)).card = 2 := Finset.card_pair hv_ne
    have he_sub_C1 : ({vOf i₀, vOf i₁} : Finset (Fin K.n)) ⊆ C₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvOf_mem i₀
      · exact (Finset.mem_singleton.mp hz') ▸ hvOf_mem i₁
    have he_sub_t : ({vOf i₀, vOf i₁} : Finset (Fin K.n)) ⊆ zhTetFinset t := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hi₀_t
      · exact (Finset.mem_singleton.mp hz') ▸ hi₁_t
    have he_edge := hFullE1 {vOf i₀, vOf i₁} he_card he_sub_C1 ⟨t, ht, he_sub_t⟩
    obtain ⟨_, f, hf_F1, he_sub_f⟩ := (Finset.mem_filter.mp he_edge).2
    obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF1_iff f).mp hf_F1
    have hf_eq' : f = fOf σ := hf_eq
    have hi₀_f : vOf i₀ ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
      change vOf i₀ ∈ fOf σ
      rw [← hf_eq']
      exact he_sub_f (Finset.mem_insert_self _ _)
    have hi₁_f : vOf i₁ ∈ ({vOf σ.1, vOf σ.2.1, vOf σ.2.2} : Finset (Fin K.n)) := by
      change vOf i₁ ∈ fOf σ
      rw [← hf_eq']
      exact he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hi₀_σ : i₀ = σ.1 ∨ i₀ = σ.2.1 ∨ i₀ = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀_f
      rcases hi₀_f with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))
    have hi₁_σ : i₁ = σ.1 ∨ i₁ = σ.2.1 ∨ i₁ = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁_f
      rcases hi₁_f with h | h | h
      · exact Or.inl (hvOf_inj h)
      · exact Or.inr (Or.inl (hvOf_inj h))
      · exact Or.inr (Or.inr (hvOf_inj h))
    have hInOrRev : (i₀, i₁) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
        (i₁, i₀) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
      rcases hi₀_σ with rfl | rfl | rfl <;> rcases hi₁_σ with rfl | rfl | rfl
      · exact absurd rfl hij_ne
      · left; simp
      · right; simp
      · right; simp
      · exact absurd rfl hij_ne
      · left; simp
      · left; simp
      · right; simp
      · exact absurd rfl hij_ne
    rcases hInOrRev with hFwd | hRev
    · exact List.mem_flatMap.mpr ⟨σ, hσ_mem, hFwd⟩
    · exact hDirSymm1 (i₁, i₀) (List.mem_flatMap.mpr ⟨σ, hσ_mem, hRev⟩)

  
  let inC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List (Fin C₁.card) := fun t =>
    letI := Classical.propDecidable
    (List.finRange C₁.card).filter (fun i =>
      decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
  let outC_of : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → List {w : Fin K.n // w ∉ C₁} := fun t =>
    letI := Classical.propDecidable
    (List.finRange K.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)
  have hinC_mem : ∀ t (i : Fin C₁.card), i ∈ inC_of t ↔ vOf i ∈ zhTetFinset t := by
    intro t i
    simp only [inC_of, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
           @decide_eq_true _ (Classical.propDecidable _)⟩
  have hinC_pw : ∀ t, List.Pairwise (· < ·) (inC_of t) :=
    fun _ => (List.pairwise_lt_finRange C₁.card).filter _
  have hinC_nodup : ∀ t, (inC_of t).Nodup :=
    fun _ => (List.nodup_finRange C₁.card).filter _
  have hinC_img : ∀ t, (inC_of t).toFinset.image vOf = zhTetFinset t ∩ C₁ := by
    intro t
    ext z
    simp only [Finset.mem_image, List.mem_toFinset, hinC_mem, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi_t, rfl⟩
      exact ⟨hi_t, hvOf_mem i⟩
    · rintro ⟨hz_t, hz_C1⟩
      let i := C₁.equivFin ⟨z, hz_C1⟩
      have hi_eq : vOf i = z := congrArg Subtype.val (C₁.equivFin.symm_apply_apply ⟨z, hz_C1⟩)
      exact ⟨i, hi_eq.symm ▸ hz_t, hi_eq⟩
  have hinC_len : ∀ t, (inC_of t).length = (zhTetFinset t ∩ C₁).card := by
    intro t
    rw [← hinC_img t, Finset.card_image_of_injective _ hvOf_inj,
      List.toFinset_card_of_nodup (hinC_nodup t)]
  have houtC_mem : ∀ t (x : {w : Fin K.n // w ∉ C₁}), x ∈ outC_of t ↔ x.1 ∈ zhTetFinset t := by
    intro t x
    simp only [outC_of, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, hw_opt⟩
      by_cases hw : w ∈ zhTetFinset t ∧ w ∉ C₁
      · rw [dif_pos hw] at hw_opt
        injection hw_opt with hx_eq
        rw [← hx_eq]
        exact hw.1
      · rw [dif_neg hw] at hw_opt
        cases hw_opt
    · intro hx_t
      refine ⟨x.1, ?_⟩
      rw [dif_pos ⟨hx_t, x.2⟩]
  have houtC_nodup : ∀ t, (outC_of t).Nodup := by
    intro t
    refine List.Nodup.filterMap ?_ (List.nodup_finRange K.n)
    intro w₁ w₂ y h₁ h₂
    by_cases hw₁ : w₁ ∈ zhTetFinset t ∧ w₁ ∉ C₁
    · rw [dif_pos hw₁] at h₁
      by_cases hw₂ : w₂ ∈ zhTetFinset t ∧ w₂ ∉ C₁
      · rw [dif_pos hw₂] at h₂
        rw [Option.mem_def] at h₁ h₂
        injection h₁ with hy₁
        injection h₂ with hy₂
        exact congrArg Subtype.val (hy₁.trans hy₂.symm)
      · rw [dif_neg hw₂] at h₂
        cases h₂
    · rw [dif_neg hw₁] at h₁
      cases h₁
  have houtC_img : ∀ t, (outC_of t).toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
    intro t
    ext z
    simp only [Finset.mem_image, List.mem_toFinset, houtC_mem, Finset.mem_sdiff]
    exact ⟨fun ⟨x, hx_t, hval⟩ => ⟨hval ▸ hx_t, hval ▸ x.2⟩,
           fun ⟨hz_t, hz_not⟩ => ⟨⟨z, hz_not⟩, hz_t, rfl⟩⟩
  have houtC_len : ∀ t ∈ K.tets, (outC_of t).length + (inC_of t).length = 4 := by
    intro t ht
    have h1 : (outC_of t).length = (zhTetFinset t \ C₁).card := by
      rw [← houtC_img t, Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup (houtC_nodup t)]
    rw [h1, hinC_len t, Finset.card_sdiff_add_card_inter, hKCard4 t ht]

  
  let emit_v : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) →
      List (Fin N' × Fin N' × Fin N' × Fin N') := fun t =>
    (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter (fun t' => decide (v ∈ zhTetFinset t'))

  
  have hEmitArm0 : ∀ t x₀ x₁ x₂ x₃,
      inC_of t = [] → outC_of t = [x₀, x₁, x₂, x₃] →
      fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        (match fc1tpzMapVOpt C₁ N₂ ι_surf t.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1,
               fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
         | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
         | _, _, _, _ => []) := by
    intro t x₀ x₁ x₂ x₃ hin hout
    unfold fc1tpzEmitTet
    dsimp only [inC_of] at hin
    dsimp only [outC_of] at hout
    dsimp only
    rw [hin, hout]
    dsimp only
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.1 <;>
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 <;>
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 <;>
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 <;> rfl
  have hEmitArm1 : ∀ t i₀ x₀ x₁ x₂,
      inC_of t = [i₀] → outC_of t = [x₀, x₁, x₂] →
      fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        (match fc1tpzMapVOpt C₁ N₂ ι_surf t.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1,
               fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1, fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 with
         | some q₀, some q₁, some q₂, some q₃ => [(q₀, q₁, q₂, q₃)]
         | _, _, _, _ => []) := by
    intro t i₀ x₀ x₁ x₂ hin hout
    unfold fc1tpzEmitTet
    dsimp only [inC_of] at hin
    dsimp only [outC_of] at hout
    dsimp only
    rw [hin, hout]
    dsimp only
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.1 <;>
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.1 <;>
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.1 <;>
    cases fc1tpzMapVOpt C₁ N₂ ι_surf t.2.2.2 <;> rfl
  have hEmitArm2 : ∀ t i₀ i₁ x_a x_b,
      inC_of t = [i₀, i₁] → outC_of t = [x_a, x_b] →
      fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        (letI := Classical.propDecidable
         let va := (C₁.equivFin.symm i₀).1
         let vb := (C₁.equivFin.symm i₁).1
         let w₀ := if zhTetHasOrientedFace t x_b.1 va vb then x_a else x_b
         let w₁ := if zhTetHasOrientedFace t x_b.1 va vb then x_b else x_a
         let ch := fc1tpzChCan tris₂ ι_surf i₀ i₁
         (List.finRange (ch.length - 1)).map (fun k =>
           let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
           let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
           (fc1tpzEmbOut C₁ N₂ w₀, fc1tpzEmbOut C₁ N₂ w₁,
            fc1tpzVMap C₁ N₂ u₀, fc1tpzVMap C₁ N₂ u₁))) := by
    intro t i₀ i₁ x_a x_b hin hout
    unfold fc1tpzEmitTet
    dsimp only [inC_of] at hin
    dsimp only [outC_of] at hout
    dsimp only
    rw [hin, hout]
  have hEmitArm3 : ∀ t i₀ i₁ i₂ w_sub,
      inC_of t = [i₀, i₁, i₂] → outC_of t = [w_sub] →
      fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        (letI := Classical.propDecidable
         match tris_ori.find? (fun σ =>
           decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with
         | some σ =>
             let v₀ := (C₁.equivFin.symm σ.1).1
             let v₁ := (C₁.equivFin.symm σ.2.1).1
             let v₂ := (C₁.equivFin.symm σ.2.2).1
             let posOri := zhTetHasOrientedFace t v₀ v₁ v₂
             (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
               if posOri then
                 (fc1tpzEmbOut C₁ N₂ w_sub, fc1tpzVMap C₁ N₂ τ.1,
                  fc1tpzVMap C₁ N₂ τ.2.1, fc1tpzVMap C₁ N₂ τ.2.2)
               else
                 (fc1tpzEmbOut C₁ N₂ w_sub, fc1tpzVMap C₁ N₂ τ.1,
                  fc1tpzVMap C₁ N₂ τ.2.2, fc1tpzVMap C₁ N₂ τ.2.1))
         | none => []) := by
    intro t i₀ i₁ i₂ w_sub hin hout
    unfold fc1tpzEmitTet
    dsimp only [inC_of] at hin
    dsimp only [outC_of] at hout
    dsimp only
    rw [hin, hout]
    dsimp only
    cases (letI := Classical.propDecidable;
      tris_ori.find? (fun σ =>
        decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card))))) <;> rfl

  
  have hEmitSupportAndOut : ∀ t ∈ K.tets,
      ∀ t' ∈ fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t,
        (v₀ ∉ zhTetFinset t → v ∉ zhTetFinset t') ∧
        (∀ q ∈ zhTetFinset t', q ∉ C'₁₀ →
          ∃ (w : Fin K.n) (hw : w ∉ C₁), w ∈ zhTetFinset t ∧ q = emb_out ⟨w, hw⟩) := by
    intro t ht t' ht'
    have hle3 : (inC_of t).length ≤ 3 := by
      rw [hinC_len t]
      exact hCardInterLe3 t ht
    have hsum4 := houtC_len t ht
    rcases hin : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl_in⟩⟩⟩⟩
    · 
      rw [hin] at hsum4
      rcases hout : outC_of t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | tl_out⟩⟩⟩⟩ <;>
        (rw [hout] at hsum4; try simp at hsum4; try omega)
      obtain ⟨q₀, hq₀⟩ := hMapVOpt_tot t.1
      obtain ⟨q₁, hq₁⟩ := hMapVOpt_tot t.2.1
      obtain ⟨q₂, hq₂⟩ := hMapVOpt_tot t.2.2.1
      obtain ⟨q₃, hq₃⟩ := hMapVOpt_tot t.2.2.2
      rw [hEmitArm0 t x₀ x₁ x₂ x₃ hin hout, hq₀, hq₁, hq₂, hq₃] at ht'
      dsimp only at ht'
      rcases List.mem_singleton.mp ht' with rfl
      have hMem4 : ∀ q ∈ zhTetFinset (q₀, q₁, q₂, q₃),
          ∃ z ∈ zhTetFinset t, fc1tpzMapVOpt C₁ N₂ ι_surf z = some q := by
        intro q hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨t.1, by simp [zhTetFinset], hq₀⟩
        · exact ⟨t.2.1, by simp [zhTetFinset], hq₁⟩
        · exact ⟨t.2.2.1, by simp [zhTetFinset], hq₂⟩
        · exact ⟨t.2.2.2, by simp [zhTetFinset], hq₃⟩
      refine ⟨fun hv₀_nt hv_t' => ?_, fun q hq hq_not => ?_⟩
      · obtain ⟨z, hz_t, hz_opt⟩ := hMem4 v hv_t'
        exact hv₀_nt (((hMapVOpt_inv z v hz_opt).1.mp rfl) ▸ hz_t)
      · obtain ⟨z, hz_t, hz_opt⟩ := hMem4 q hq
        obtain ⟨hz_not, hq_eq⟩ := (hMapVOpt_inv z q hz_opt).2 hq_not
        exact ⟨z, hz_not, hz_t, hq_eq⟩
    · 
      rw [hin] at hsum4
      rcases hout : outC_of t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | tl_out⟩⟩⟩ <;>
        (rw [hout] at hsum4; try simp at hsum4; try omega)
      obtain ⟨q₀, hq₀⟩ := hMapVOpt_tot t.1
      obtain ⟨q₁, hq₁⟩ := hMapVOpt_tot t.2.1
      obtain ⟨q₂, hq₂⟩ := hMapVOpt_tot t.2.2.1
      obtain ⟨q₃, hq₃⟩ := hMapVOpt_tot t.2.2.2
      rw [hEmitArm1 t i₀ x₀ x₁ x₂ hin hout, hq₀, hq₁, hq₂, hq₃] at ht'
      dsimp only at ht'
      rcases List.mem_singleton.mp ht' with rfl
      have hMem4 : ∀ q ∈ zhTetFinset (q₀, q₁, q₂, q₃),
          ∃ z ∈ zhTetFinset t, fc1tpzMapVOpt C₁ N₂ ι_surf z = some q := by
        intro q hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨t.1, by simp [zhTetFinset], hq₀⟩
        · exact ⟨t.2.1, by simp [zhTetFinset], hq₁⟩
        · exact ⟨t.2.2.1, by simp [zhTetFinset], hq₂⟩
        · exact ⟨t.2.2.2, by simp [zhTetFinset], hq₃⟩
      refine ⟨fun hv₀_nt hv_t' => ?_, fun q hq hq_not => ?_⟩
      · obtain ⟨z, hz_t, hz_opt⟩ := hMem4 v hv_t'
        exact hv₀_nt (((hMapVOpt_inv z v hz_opt).1.mp rfl) ▸ hz_t)
      · obtain ⟨z, hz_t, hz_opt⟩ := hMem4 q hq
        obtain ⟨hz_not, hq_eq⟩ := (hMapVOpt_inv z q hz_opt).2 hq_not
        exact ⟨z, hz_not, hz_t, hq_eq⟩
    · 
      rw [hin] at hsum4
      rcases hout : outC_of t with _ | ⟨x_a, _ | ⟨x_b, _ | tl_out⟩⟩ <;>
        (rw [hout] at hsum4; try simp at hsum4; try omega)
      rw [hEmitArm2 t i₀ i₁ x_a x_b hin hout] at ht'
      dsimp only at ht'
      rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
      have hxa_t : x_a.1 ∈ zhTetFinset t := (houtC_mem t x_a).mp (by rw [hout]; simp)
      have hxb_t : x_b.1 ∈ zhTetFinset t := (houtC_mem t x_b).mp (by rw [hout]; simp)
      refine ⟨fun hv₀_nt hv_t' => ?_, fun q hq hq_not => ?_⟩
      · have ha_not_in : a ∉ ([i₀, i₁] : List (Fin C₁.card)) := by
          rw [← hin]
          exact fun ha_in => hv₀_nt ((hinC_mem t a).mp ha_in)
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t'
        have hu_ch : u ∈ fc1tpzChCan tris₂ ι_surf i₀ i₁ := by
          rcases hv_t' with hE | hE | hV0 | hV1
          · exact absurd hE.symm (hDisj_EV _ u)
          · exact absurd hE.symm (hDisj_EV _ u)
          · exact (hInj_vMap hV0.symm) ▸ List.getElem_mem _
          · exact (hInj_vMap hV1.symm) ▸ List.getElem_mem _
        unfold fc1tpzChCan at hu_ch
        dsimp only at hu_ch
        split_ifs at hu_ch with hEx
        · have hSpec := Classical.choose_spec hEx
          have hSimp := (hSpec.2.2.2.2.2.1 u).mpr hu_ch
          rw [hInstFin N₂, hCorner, hPairClassEq i₀ i₁] at hSimp
          have ha_mem_pair : a ∈ ({i₀, i₁} : Finset (Fin C₁.card)) := by
            by_contra ha_np
            have h0 := hSimp.2.2 a ha_np
            rw [Pi.single_eq_same] at h0
            norm_num at h0
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem_pair
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_not_in
          tauto
        · cases hu_ch
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · by_cases hOri : zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm i₀).1 (C₁.equivFin.symm i₁).1 = true
          · rw [if_pos hOri]; exact ⟨x_a.1, x_a.2, hxa_t, rfl⟩
          · rw [if_neg hOri]; exact ⟨x_b.1, x_b.2, hxb_t, rfl⟩
        · by_cases hOri : zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm i₀).1 (C₁.equivFin.symm i₁).1 = true
          · rw [if_pos hOri]; exact ⟨x_b.1, x_b.2, hxb_t, rfl⟩
          · rw [if_neg hOri]; exact ⟨x_a.1, x_a.2, hxa_t, rfl⟩
        · exact absurd (hVMapMemC'1 _) hq_not
        · exact absurd (hVMapMemC'1 _) hq_not
    · 
      rw [hin] at hsum4
      rcases hout : outC_of t with _ | ⟨w_sub, _ | tl_out⟩ <;>
        (rw [hout] at hsum4; try simp at hsum4; try omega)
      rw [hEmitArm3 t i₀ i₁ i₂ w_sub hin hout] at ht'
      dsimp only at ht'
      let pFind : CombTri C₁.card → Bool := fun σ =>
        letI := Classical.propDecidable
        decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
      cases hFind : tris_ori.find? pFind with
      | none =>
        change t' ∈ (match tris_ori.find? pFind with | some _ => _ | none => []) at ht'
        rw [hFind] at ht'
        cases ht'
      | some σ =>
        change t' ∈ (match tris_ori.find? pFind with | some _ => _ | none => []) at ht'
        rw [hFind] at ht'
        dsimp only at ht'
        rcases List.mem_map.mp ht' with ⟨τ, hτ_pat, rfl⟩
        have hw_t : w_sub.1 ∈ zhTetFinset t := (houtC_mem t w_sub).mp (by rw [hout]; simp)
        let bOri3 := zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
          (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1
        have hTetSet : zhTetFinset (letI := Classical.propDecidable;
            if bOri3 then
              (emb_out w_sub, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            else
              (emb_out w_sub, vMap τ.1, vMap τ.2.2, vMap τ.2.1)) =
              insert (emb_out w_sub) ((dTriFinset τ).image vMap) := by
          by_cases hb : bOri3 = true
          · rw [if_pos hb]; ext z; simp [zhTetFinset, dTriFinset]
          · rw [if_neg hb]; ext z; simp [zhTetFinset, dTriFinset]; tauto
        refine ⟨fun hv₀_nt hv_t' => ?_, fun q hq hq_not => ?_⟩
        · rw [hTetSet] at hv_t'
          rcases Finset.mem_insert.mp hv_t' with hE | hImg
          · exact hDisj_EV w_sub u hE.symm
          · rcases Finset.mem_image.mp hImg with ⟨u', hu'_τ, hu'_eq⟩
            have hu_τ : u ∈ dTriFinset τ := (hInj_vMap hu'_eq) ▸ hu'_τ
            unfold fc1tpPatchTris at hτ_pat
            have hDec := @of_decide_eq_true _ (Classical.propDecidable _)
              (List.mem_filter.mp hτ_pat).2
            rw [hInstFin N₂] at hDec
            have hCarr := hDec u hu_τ
            rw [hCorner] at hCarr
            have ha_σ : a ∈ dTriFinset σ := by
              by_contra ha_not
              have h0 := hCarr.2.2 a ha_not
              rw [Pi.single_eq_same] at h0
              norm_num at h0
            have hd_eq : dTriFinset σ = {i₀, i₁, i₂} := by
              have hpf : pFind σ = true := List.find?_some hFind
              dsimp only [pFind] at hpf
              have h1 := @of_decide_eq_true _ (Classical.propDecidable _) hpf
              rwa [hTripleClassEq] at h1
            rw [hd_eq] at ha_σ
            have ha_in : a ∈ inC_of t := by
              rw [hin]
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_σ
              simpa using ha_σ
            exact hv₀_nt ((hinC_mem t a).mp ha_in)
        · rw [hTetSet] at hq
          rcases Finset.mem_insert.mp hq with rfl | hImg
          · exact ⟨w_sub.1, w_sub.2, hw_t, rfl⟩
          · rcases Finset.mem_image.mp hImg with ⟨u', _, rfl⟩
            exact absurd (hVMapMemC'1 u') hq_not
    · 
      rw [hin] at hle3
      simp at hle3
      omega

  have hEmitLen0 : ∀ t ∈ K.tets, v₀ ∉ zhTetFinset t → (emit_v t).length = 0 := by
    intro t ht hv₀_nt
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t' ht'
    simp only [decide_eq_true_eq]
    exact (hEmitSupportAndOut t ht t' ht').1 hv₀_nt

  
  have hCaseC1 : ∀ t ∈ K.tets, v₀ ∈ zhTetFinset t → (zhTetFinset t ∩ C₁).card = 1 →
      (emit_v t).length = 1 ∧
      ∀ (w₁ w₂ : Fin K.n) (hw₁ : w₁ ∉ C₁) (hw₂ : w₂ ∉ C₁),
        w₁ ∈ zhTetFinset t → w₂ ∈ zhTetFinset t →
        ∃ g ∈ lkTris, emb_out ⟨w₁, hw₁⟩ ∈ g ∧ emb_out ⟨w₂, hw₂⟩ ∈ g := by
    intro t ht hv₀_t hc1
    have hlen1 : (inC_of t).length = 1 := by rw [hinC_len t, hc1]
    have hsum4 := houtC_len t ht
    rcases hin : inC_of t with _ | ⟨i₀, _ | ⟨_, _⟩⟩ <;>
      (rw [hin] at hlen1 hsum4; try simp at hlen1; try omega)
    rcases hout : outC_of t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨_, _⟩⟩⟩⟩ <;>
      (rw [hout] at hsum4; try simp at hsum4; try omega)
    obtain ⟨q₀, hq₀⟩ := hMapVOpt_tot t.1
    obtain ⟨q₁, hq₁⟩ := hMapVOpt_tot t.2.1
    obtain ⟨q₂, hq₂⟩ := hMapVOpt_tot t.2.2.1
    obtain ⟨q₃, hq₃⟩ := hMapVOpt_tot t.2.2.2
    have hEmitEq : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t = [(q₀, q₁, q₂, q₃)] := by
      rw [hEmitArm1 t i₀ x₀ x₁ x₂ hin hout, hq₀, hq₁, hq₂, hq₃]
    have hImgMem : ∀ (z : Fin K.n) (q : Fin N'),
        z ∈ zhTetFinset t → fc1tpzMapVOpt C₁ N₂ ι_surf z = some q →
        q ∈ zhTetFinset (q₀, q₁, q₂, q₃) := by
      intro z q hz_t hz_opt
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz_t ⊢
      rcases hz_t with rfl | rfl | rfl | rfl
      · rw [hq₀] at hz_opt; injection hz_opt with h; exact Or.inl h.symm
      · rw [hq₁] at hz_opt; injection hz_opt with h; exact Or.inr (Or.inl h.symm)
      · rw [hq₂] at hz_opt; injection hz_opt with h; exact Or.inr (Or.inr (Or.inl h.symm))
      · rw [hq₃] at hz_opt; injection hz_opt with h; exact Or.inr (Or.inr (Or.inr h.symm))
    have hv_in : v ∈ zhTetFinset (q₀, q₁, q₂, q₃) := hImgMem v₀ v hv₀_t hMapVOpt_v0
    refine ⟨?_, fun w₁ w₂ hw₁ hw₂ hw₁_t hw₂_t => ?_⟩
    · dsimp only [emit_v]
      rw [hEmitEq]
      simp [hv_in]
    · have ht'_K' : (q₀, q₁, q₂, q₃) ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨t, ht, by rw [hEmitEq]; simp⟩
      have hg_lk : zhTetFinset (q₀, q₁, q₂, q₃) \ {v} ∈ lkTris :=
        List.mem_map.mpr ⟨(q₀, q₁, q₂, q₃),
          List.mem_filter.mpr ⟨ht'_K', decide_eq_true hv_in⟩, rfl⟩
      refine ⟨zhTetFinset (q₀, q₁, q₂, q₃) \ {v}, hg_lk,
        Finset.mem_sdiff.mpr ⟨hImgMem w₁ _ hw₁_t (hMapVOpt_out w₁ hw₁),
          Finset.notMem_singleton.mpr (hDisj_EV ⟨w₁, hw₁⟩ u)⟩,
        Finset.mem_sdiff.mpr ⟨hImgMem w₂ _ hw₂_t (hMapVOpt_out w₂ hw₂),
          Finset.notMem_singleton.mpr (hDisj_EV ⟨w₂, hw₂⟩ u)⟩⟩

  
  have hCaseC2 : ∀ t ∈ K.tets, v₀ ∈ zhTetFinset t → (zhTetFinset t ∩ C₁).card = 2 →
      (emit_v t).length = 1 ∧
      (∀ (w₁ w₂ : Fin K.n) (hw₁ : w₁ ∉ C₁) (hw₂ : w₂ ∉ C₁),
        w₁ ∈ zhTetFinset t → w₂ ∈ zhTetFinset t → w₁ ≠ w₂ →
        ∃ g ∈ lkTris, emb_out ⟨w₁, hw₁⟩ ∈ g ∧ emb_out ⟨w₂, hw₂⟩ ∈ g) ∧
      (∀ (w : Fin K.n) (hw : w ∉ C₁), w ∈ zhTetFinset t →
        ∃ q' ∈ V_lk₀ ∩ C'₁₀, ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ q' ∈ g) := by
    intro t ht hv₀_t hc2
    have hlen2 : (inC_of t).length = 2 := by rw [hinC_len t, hc2]
    have hsum4 := houtC_len t ht
    have hpw := hinC_pw t
    rcases hin : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨_, _⟩⟩⟩ <;>
      (rw [hin] at hlen2 hsum4 hpw; try simp at hlen2; try omega)
    rcases hout : outC_of t with _ | ⟨x_a, _ | ⟨x_b, _ | ⟨_, _⟩⟩⟩ <;>
      (rw [hout] at hsum4; try simp at hsum4; try omega)
    have hlt_01 : i₀ < i₁ := (List.pairwise_cons.mp hpw).1 i₁ (List.mem_singleton.mpr rfl)
    have hi₀_t : vOf i₀ ∈ zhTetFinset t := (hinC_mem t i₀).mp (by rw [hin]; simp)
    have hi₁_t : vOf i₁ ∈ zhTetFinset t := (hinC_mem t i₁).mp (by rw [hin]; simp)
    have hDir : (i₀, i₁) ∈ combDirEdges tris_ori :=
      hCoarseEdgeDir t ht i₀ i₁ hlt_01 hi₀_t hi₁_t
    obtain ⟨hChLen2, hChNodup, hCh0, hChLast⟩ := hChCanSpec i₀ i₁ hDir
    let ch := fc1tpzChCan tris₂ ι_surf i₀ i₁
    have hChLen2' : 2 ≤ ch.length := hChLen2
    let bOri := zhTetHasOrientedFace t x_b.1 (C₁.equivFin.symm i₀).1 (C₁.equivFin.symm i₁).1
    let w0_t := (letI := Classical.propDecidable; if bOri then x_a else x_b)
    let w1_t := (letI := Classical.propDecidable; if bOri then x_b else x_a)
    let mkTet2 : Fin (ch.length - 1) →
        Fin N' × Fin N' × Fin N' × Fin N' := fun k =>
      (emb_out w0_t, emb_out w1_t,
       vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
       vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
    have hEmitEq : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        (List.finRange (ch.length - 1)).map mkTet2 :=
      hEmitArm2 t i₀ i₁ x_a x_b hin hout
    have ha_in : a = i₀ ∨ a = i₁ := by
      have ha_mem : a ∈ inC_of t := (hinC_mem t a).mpr hv₀_t
      rw [hin] at ha_mem
      simpa using ha_mem
    have hv_iff : ∀ k : Fin (ch.length - 1),
        v ∈ zhTetFinset (mkTet2 k) ↔
          (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)) = u ∨
           ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt) = u) := by
      intro k
      simp only [mkTet2, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact absurd h.symm (hDisj_EV _ u)
        · exact absurd h.symm (hDisj_EV _ u)
        · exact Or.inl (hInj_vMap h).symm
        · exact Or.inr (hInj_vMap h).symm
      · rintro (h | h)
        · exact Or.inr (Or.inr (Or.inl (congrArg vMap h.symm)))
        · exact Or.inr (Or.inr (Or.inr (congrArg vMap h.symm)))
    have hUniqK : ∃ (k₀ : Fin (ch.length - 1)) (z' : Fin N₂),
        z' ≠ u ∧
        (∀ k : Fin (ch.length - 1), v ∈ zhTetFinset (mkTet2 k) ↔ k = k₀) ∧
        vMap z' ∈ zhTetFinset (mkTet2 k₀) := by
      rcases ha_in with ha_eq | ha_eq
      · 
        have hu_0 : ch[0]'(by omega) = u := by
          obtain ⟨_, _, hUniq⟩ := hCornerUniq i₀
          have hCorner' : ι_surf (Pi.single u 1) = Pi.single i₀ 1 := ha_eq ▸ hCorner
          exact (hUniq _ (hCh0 (by omega))).trans (hUniq u hCorner').symm
        let k₀ : Fin (ch.length - 1) := ⟨0, by omega⟩
        let z' : Fin N₂ := ch[1]'(by omega)
        have hz'_ne : z' ≠ u := by
          intro hEq
          rw [← hu_0] at hEq
          have hIdx := (hChNodup.getElem_inj_iff).mp hEq
          omega
        refine ⟨k₀, z', hz'_ne, fun k => ?_, ?_⟩
        · rw [hv_iff k]
          constructor
          · rintro (h0 | h1)
            · rw [← hu_0] at h0
              exact Fin.ext ((hChNodup.getElem_inj_iff).mp h0)
            · rw [← hu_0] at h1
              have hIdx := (hChNodup.getElem_inj_iff).mp h1
              omega
          · rintro rfl
            exact Or.inl hu_0
        · simp [mkTet2, k₀, z', zhTetFinset]
      · 
        have hu_L : ch[ch.length - 1]'(by omega) = u := by
          obtain ⟨_, _, hUniq⟩ := hCornerUniq i₁
          have hCorner' : ι_surf (Pi.single u 1) = Pi.single i₁ 1 := ha_eq ▸ hCorner
          exact (hUniq _ (hChLast (by omega))).trans (hUniq u hCorner').symm
        let k₀ : Fin (ch.length - 1) := ⟨ch.length - 2, by omega⟩
        let z' : Fin N₂ := ch[ch.length - 2]'(by omega)
        have hz'_ne : z' ≠ u := by
          intro hEq
          rw [← hu_L] at hEq
          have hIdx := (hChNodup.getElem_inj_iff).mp hEq
          omega
        refine ⟨k₀, z', hz'_ne, fun k => ?_, ?_⟩
        · rw [hv_iff k]
          constructor
          · rintro (h0 | h1)
            · rw [← hu_L] at h0
              have hIdx := (hChNodup.getElem_inj_iff).mp h0
              have hk_lt := k.isLt
              omega
            · rw [← hu_L] at h1
              have hIdx := (hChNodup.getElem_inj_iff).mp h1
              exact Fin.ext (by dsimp [k₀]; omega)
          · rintro rfl
            right
            have hIdxEq : k₀.val + 1 = ch.length - 1 := by dsimp [k₀]; omega
            simp only [hIdxEq]
            exact hu_L
        · simp [mkTet2, k₀, z', zhTetFinset]
    obtain ⟨k₀, z', hz'_ne, hk₀_iff, hz'_mem⟩ := hUniqK
    have hv_k₀ : v ∈ zhTetFinset (mkTet2 k₀) := (hk₀_iff k₀).mpr rfl
    have ht'₀_K' : mkTet2 k₀ ∈ K'.tets :=
      List.mem_flatMap.mpr ⟨t, ht, by rw [hEmitEq]; exact List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩⟩
    have hg₀_lk : zhTetFinset (mkTet2 k₀) \ {v} ∈ lkTris :=
      List.mem_map.mpr ⟨mkTet2 k₀, List.mem_filter.mpr ⟨ht'₀_K', decide_eq_true hv_k₀⟩, rfl⟩
    have hout_mem_pair : ∀ (w : Fin K.n) (hw : w ∉ C₁), w ∈ zhTetFinset t →
        emb_out ⟨w, hw⟩ ∈ zhTetFinset (mkTet2 k₀) \ {v} := by
      intro w hw hw_t
      have hw_out : (⟨w, hw⟩ : {z // z ∉ C₁}) ∈ [x_a, x_b] := by
        rw [← hout]
        exact (houtC_mem t ⟨w, hw⟩).mpr hw_t
      have hw_tilde : (⟨w, hw⟩ : {z // z ∉ C₁}) = w0_t ∨ (⟨w, hw⟩ : {z // z ∉ C₁}) = w1_t := by
        dsimp only [w0_t, w1_t]
        rcases List.mem_cons.mp hw_out with hx_eq | h_tl
        · rw [hx_eq]
          by_cases hb : bOri = true
          · left; rw [if_pos hb]
          · right; rw [if_neg hb]
        · have hx_eq : (⟨w, hw⟩ : {z // z ∉ C₁}) = x_b := List.mem_singleton.mp h_tl
          rw [hx_eq]
          by_cases hb : bOri = true
          · right; rw [if_pos hb]
          · left; rw [if_neg hb]
      refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr (hDisj_EV ⟨w, hw⟩ u)⟩
      rcases hw_tilde with hEq | hEq
      · rw [hEq]; simp [mkTet2, zhTetFinset]
      · rw [hEq]; simp [mkTet2, zhTetFinset]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [emit_v]
      rw [hEmitEq, List.filter_map, List.length_map]
      have hFltEq : (List.finRange (ch.length - 1)).filter
          ((fun t' => decide (v ∈ zhTetFinset t')) ∘ mkTet2) =
          (List.finRange (ch.length - 1)).filter (fun k => decide (k = k₀)) := by
        refine List.filter_congr fun k _ => ?_
        simp [Function.comp_apply, hk₀_iff k]
      rw [hFltEq]
      have hNodupFlt := (List.nodup_finRange (ch.length - 1)).filter (fun k => decide (k = k₀))
      rw [← List.toFinset_card_of_nodup hNodupFlt]
      have hSetEq : ((List.finRange (ch.length - 1)).filter (fun k => decide (k = k₀))).toFinset =
          {k₀} := by
        ext k
        simp
      rw [hSetEq, Finset.card_singleton]
    · intro w₁ w₂ hw₁ hw₂ hw₁_t hw₂_t _
      exact ⟨zhTetFinset (mkTet2 k₀) \ {v}, hg₀_lk,
        hout_mem_pair w₁ hw₁ hw₁_t, hout_mem_pair w₂ hw₂ hw₂_t⟩
    · intro w hw hw_t
      have hvz'_ne : vMap z' ≠ v := fun h => hz'_ne (hInj_vMap h)
      have hz'_in_g : vMap z' ∈ zhTetFinset (mkTet2 k₀) \ {v} :=
        Finset.mem_sdiff.mpr ⟨hz'_mem, Finset.notMem_singleton.mpr hvz'_ne⟩
      have hq'_Vlk : vMap z' ∈ V_lk₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hg₀_lk, hz'_in_g⟩
      exact ⟨vMap z', Finset.mem_inter.mpr ⟨hq'_Vlk, hVMapMemC'1 z'⟩,
        zhTetFinset (mkTet2 k₀) \ {v}, hg₀_lk, hout_mem_pair w hw hw_t, hz'_in_g⟩

  
  have hCaseC3 : ∀ t ∈ K.tets, ∀ σ ∈ tris_ori,
      zhTetFinset t ∩ C₁ = fOf σ →
      (emit_v t).length =
        ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length ∧
      (v₀ ∈ zhTetFinset t →
        ∀ (w : Fin K.n) (hw : w ∉ C₁), w ∈ zhTetFinset t →
          ∃ q' ∈ V_lk₀ ∩ C'₁₀, ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ q' ∈ g) := by
    intro t ht σ hσ_mem hInterEq
    obtain ⟨hd12, hd23, hd31⟩ := hTrisOriDist σ hσ_mem
    have hdTri_card3 : (dTriFinset σ).card = 3 := by
      dsimp only [dTriFinset]
      rw [Finset.card_insert_of_notMem (by simp [hd12, hd31.symm]), Finset.card_pair hd23]
    have hc3 : (zhTetFinset t ∩ C₁).card = 3 := by
      rw [hInterEq, hfOf_eq_img, Finset.card_image_of_injective _ hvOf_inj, hdTri_card3]
    have hlen3 : (inC_of t).length = 3 := by rw [hinC_len t, hc3]
    have hsum4 := houtC_len t ht
    rcases hin : inC_of t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨_, _⟩⟩⟩⟩ <;>
      (rw [hin] at hlen3 hsum4; try simp at hlen3; try omega)
    rcases hout : outC_of t with _ | ⟨w_sub, _ | ⟨_, _⟩⟩ <;>
      (rw [hout] at hsum4; try simp at hsum4; try omega)
    have hdTri_eq : dTriFinset σ = {i₀, i₁, i₂} := by
      have h1 : (inC_of t).toFinset.image vOf = (dTriFinset σ).image vOf := by
        rw [hinC_img t, hInterEq, hfOf_eq_img]
      have h2 : (inC_of t).toFinset = dTriFinset σ := Finset.image_injective hvOf_inj h1
      rw [← h2, hin]
      ext x; simp
    let pFind : CombTri C₁.card → Bool := fun σ' =>
      letI := Classical.propDecidable
      decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
    have hFindEq : tris_ori.find? pFind = some σ := by
      cases hF : tris_ori.find? pFind with
      | none =>
        exfalso
        have hFalse := List.find?_eq_none.mp hF σ hσ_mem
        have hdTri_eq' : dTriFinset σ =
            (letI := Classical.propDecidable; ({i₀, i₁, i₂} : Finset _)) := by
          rw [hTripleClassEq]
          exact hdTri_eq
        exact hFalse (@decide_eq_true _ (Classical.propDecidable _) hdTri_eq')
      | some σ' =>
        have hσ'_mem : σ' ∈ tris_ori := List.mem_of_find?_eq_some hF
        have hpf : pFind σ' = true := List.find?_some hF
        dsimp only [pFind] at hpf
        have hd' : dTriFinset σ' = {i₀, i₁, i₂} := by
          have h1 := @of_decide_eq_true _ (Classical.propDecidable _) hpf
          rwa [hTripleClassEq] at h1
        have hEqσ : σ' = σ :=
          List.inj_on_of_nodup_map hNodupOri1 hσ'_mem hσ_mem (hd'.trans hdTri_eq.symm)
        exact congrArg some hEqσ
    let posOri := zhTetHasOrientedFace t (C₁.equivFin.symm σ.1).1
      (C₁.equivFin.symm σ.2.1).1 (C₁.equivFin.symm σ.2.2).1
    let mkTet3 : CombTri N₂ → Fin N' × Fin N' × Fin N' × Fin N' := fun τ =>
      letI := Classical.propDecidable
      if posOri then
        (emb_out w_sub, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
      else
        (emb_out w_sub, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
    have hEmitEq : fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t =
        (fc1tpPatchTris σ tris₂ ι_surf).map mkTet3 := by
      rw [hEmitArm3 t i₀ i₁ i₂ w_sub hin hout]
      dsimp only
      change (match tris_ori.find? pFind with | some _ => _ | none => []) = _
      rw [hFindEq]
    have hTet3Set : ∀ τ : CombTri N₂,
        zhTetFinset (mkTet3 τ) = insert (emb_out w_sub) ((dTriFinset τ).image vMap) := by
      intro τ
      dsimp only [mkTet3]
      by_cases hb : posOri = true
      · rw [if_pos hb]; ext z; simp [zhTetFinset, dTriFinset]
      · rw [if_neg hb]; ext z; simp [zhTetFinset, dTriFinset]; tauto
    have hv_iff3 : ∀ τ : CombTri N₂, v ∈ zhTetFinset (mkTet3 τ) ↔ u ∈ dTriFinset τ := by
      intro τ
      rw [hTet3Set τ, Finset.mem_insert]
      constructor
      · rintro (hE | hImg)
        · exact absurd hE.symm (hDisj_EV w_sub u)
        · rcases Finset.mem_image.mp hImg with ⟨u', hu'_τ, hu'_eq⟩
          exact (hInj_vMap hu'_eq) ▸ hu'_τ
      · intro hu_τ
        exact Or.inr (Finset.mem_image_of_mem vMap hu_τ)
    refine ⟨?_, fun hv₀_t w hw hw_t => ?_⟩
    · dsimp only [emit_v]
      rw [hEmitEq, List.filter_map, List.length_map]
      refine congrArg List.length (List.filter_congr fun τ _ => ?_)
      simp [Function.comp_apply, hv_iff3 τ]
    · have hw_eq : (⟨w, hw⟩ : {z // z ∉ C₁}) = w_sub := by
        have hw_in : (⟨w, hw⟩ : {z // z ∉ C₁}) ∈ outC_of t := (houtC_mem t ⟨w, hw⟩).mpr hw_t
        rw [hout] at hw_in
        exact List.mem_singleton.mp hw_in
      have ha_σ : a ∈ dTriFinset σ := by
        have hv₀_f : vOf a ∈ (dTriFinset σ).image vOf := by
          rw [← hfOf_eq_img, ← hInterEq]
          exact Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C1⟩
        rcases Finset.mem_image.mp hv₀_f with ⟨i, hi_σ, hi_eq⟩
        exact (hvOf_inj hi_eq) ▸ hi_σ
      let b_σ : Fin C₁.card := if a = σ.1 then σ.2.1 else if a = σ.2.1 then σ.2.2 else σ.1
      have hab_tri : (a, b_σ) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
        dsimp only [b_σ]
        by_cases h1 : a = σ.1
        · rw [if_pos h1, h1]; simp
        · by_cases h2 : a = σ.2.1
          · rw [if_neg h1, if_pos h2, h2]; simp
          · have h3 : a = σ.2.2 := by
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_σ
              tauto
            rw [if_neg h1, if_neg h2, h3]; simp
      have hDir_ab : (a, b_σ) ∈ combDirEdges tris_ori :=
        List.mem_flatMap.mpr ⟨σ, hσ_mem, hab_tri⟩
      obtain ⟨ch, hch_len2, hch_nodup, hch0, _, hch_step, hch_iff, _⟩ :=
        hEdgeChain a b_σ hDir_ab
      have hu_ch0 : ch[0]'(by omega) = u := by
        obtain ⟨_, _, hUniq⟩ := hCornerUniq a
        exact (hUniq _ (hch0 (by omega))).trans (hUniq u hCorner).symm
      let z' : Fin N₂ := ch[1]'(by omega)
      have hz'_ne : z' ≠ u := by
        intro hEq
        rw [← hu_ch0] at hEq
        have hIdx := (hch_nodup.getElem_inj_iff).mp hEq
        omega
      have hBdrySpec :=
        (hPatchBdry a b_σ hDir_ab ch hch_len2 hch_nodup hch_step hch_iff).2 σ hσ_mem hab_tri
      obtain ⟨τ₀, ⟨hτ₀_pat, hpair_sub, _⟩, _⟩ := hBdrySpec.1 0 (by omega)
      have hu_τ₀ : u ∈ dTriFinset τ₀ := by
        rw [← hu_ch0]
        exact hpair_sub (Finset.mem_insert_self _ _)
      have hz'_τ₀ : z' ∈ dTriFinset τ₀ :=
        hpair_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have ht'₀_K' : mkTet3 τ₀ ∈ K'.tets :=
        List.mem_flatMap.mpr ⟨t, ht, by rw [hEmitEq]; exact List.mem_map.mpr ⟨τ₀, hτ₀_pat, rfl⟩⟩
      have hv_t'₀ : v ∈ zhTetFinset (mkTet3 τ₀) := (hv_iff3 τ₀).mpr hu_τ₀
      have hg₀_lk : zhTetFinset (mkTet3 τ₀) \ {v} ∈ lkTris :=
        List.mem_map.mpr ⟨mkTet3 τ₀, List.mem_filter.mpr ⟨ht'₀_K', decide_eq_true hv_t'₀⟩, rfl⟩
      have hw_in_g : emb_out ⟨w, hw⟩ ∈ zhTetFinset (mkTet3 τ₀) \ {v} := by
        rw [hw_eq, hTet3Set τ₀]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
          Finset.notMem_singleton.mpr (hDisj_EV w_sub u)⟩
      have hvz'_ne : vMap z' ≠ v := fun h => hz'_ne (hInj_vMap h)
      have hz'_in_g : vMap z' ∈ zhTetFinset (mkTet3 τ₀) \ {v} := by
        rw [hTet3Set τ₀]
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem vMap hz'_τ₀),
           Finset.notMem_singleton.mpr hvz'_ne⟩
      have hq'_Vlk : vMap z' ∈ V_lk₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hg₀_lk, hz'_in_g⟩
      exact ⟨vMap z', Finset.mem_inter.mpr ⟨hq'_Vlk, hVMapMemC'1 z'⟩,
        zhTetFinset (mkTet3 τ₀) \ {v}, hg₀_lk, hw_in_g, hz'_in_g⟩

  
  have hBridgeOutOut : ∀ t ∈ K.tets, v₀ ∈ zhTetFinset t →
      ∀ (w₁ w₂ : Fin K.n) (hw₁ : w₁ ∉ C₁) (hw₂ : w₂ ∉ C₁),
        w₁ ∈ zhTetFinset t → w₂ ∈ zhTetFinset t → w₁ ≠ w₂ →
        ∃ g ∈ lkTris, emb_out ⟨w₁, hw₁⟩ ∈ g ∧ emb_out ⟨w₂, hw₂⟩ ∈ g := by
    intro t ht hv₀_t w₁ w₂ hw₁ hw₂ hw₁_t hw₂_t hw_ne
    have hge2_out : 2 ≤ (zhTetFinset t \ C₁).card := by
      have hsub : ({w₁, w₂} : Finset (Fin K.n)) ⊆ zhTetFinset t \ C₁ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_sdiff.mpr ⟨hw₁_t, hw₁⟩
        · exact (Finset.mem_singleton.mp hz') ▸ Finset.mem_sdiff.mpr ⟨hw₂_t, hw₂⟩
      exact (Finset.card_pair hw_ne) ▸ Finset.card_le_card hsub
    have hge1_in : 1 ≤ (zhTetFinset t ∩ C₁).card :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C1⟩⟩
    have hsum : (zhTetFinset t \ C₁).card + (zhTetFinset t ∩ C₁).card = 4 := by
      rw [Finset.card_sdiff_add_card_inter, hKCard4 t ht]
    have hc12 : (zhTetFinset t ∩ C₁).card = 1 ∨ (zhTetFinset t ∩ C₁).card = 2 := by omega
    rcases hc12 with hc1 | hc2
    · exact (hCaseC1 t ht hv₀_t hc1).2 w₁ w₂ hw₁ hw₂ hw₁_t hw₂_t
    · exact (hCaseC2 t ht hv₀_t hc2).2.1 w₁ w₂ hw₁ hw₂ hw₁_t hw₂_t hw_ne

  have hBridgeOutTorus : ∀ t ∈ K.tets, v₀ ∈ zhTetFinset t →
      ∀ y ∈ zhTetFinset t ∩ C₁, y ≠ v₀ →
      ∀ (w : Fin K.n) (hw : w ∉ C₁), w ∈ zhTetFinset t →
        ∃ q' ∈ V_lk₀ ∩ C'₁₀, ∃ g ∈ lkTris, emb_out ⟨w, hw⟩ ∈ g ∧ q' ∈ g := by
    intro t ht hv₀_t y hy_in hyv₀_ne w hw hw_t
    have hge2_in : 2 ≤ (zhTetFinset t ∩ C₁).card := by
      have hsub : ({v₀, y} : Finset (Fin K.n)) ⊆ zhTetFinset t ∩ C₁ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C1⟩
        · exact (Finset.mem_singleton.mp hz') ▸ hy_in
      exact (Finset.card_pair hyv₀_ne.symm) ▸ Finset.card_le_card hsub
    have hle3_in : (zhTetFinset t ∩ C₁).card ≤ 3 := hCardInterLe3 t ht
    have hc23 : (zhTetFinset t ∩ C₁).card = 2 ∨ (zhTetFinset t ∩ C₁).card = 3 := by omega
    rcases hc23 with hc2 | hc3
    · exact (hCaseC2 t ht hv₀_t hc2).2.2 w hw hw_t
    · have hf_F1 : zhTetFinset t ∩ C₁ ∈ F₁ :=
        hFullF1 _ hc3 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
      obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF1_iff _).mp hf_F1
      exact (hCaseC3 t ht σ hσ_mem hf_eq).2 hv₀_t w hw hw_t

  
  let S_out : Finset (Fin N') :=
    (VK₀ \ C₁).attach.image (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩)
  have hVlkOutEq : V_lk₀ \ C'₁₀ = S_out := by
    ext q
    simp only [S_out, Finset.mem_sdiff, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨hq_Vlk, hq_not_C'1⟩
      obtain ⟨g, hg_lk, hq_g⟩ := (Finset.mem_filter.mp hq_Vlk).2
      rcases List.mem_map.mp hg_lk with ⟨t', ht'_flt, rfl⟩
      obtain ⟨ht'_K', hv_dec⟩ := List.mem_filter.mp ht'_flt
      have hv_t' : v ∈ zhTetFinset t' := of_decide_eq_true hv_dec
      obtain ⟨hq_t', _⟩ := Finset.mem_sdiff.mp hq_g
      obtain ⟨t, ht_K, ht'_emit⟩ := List.mem_flatMap.mp ht'_K'
      obtain ⟨hSupp, hOutOrig⟩ := hEmitSupportAndOut t ht_K t' ht'_emit
      have hv₀_t : v₀ ∈ zhTetFinset t := by
        by_contra hv₀_nt
        exact hSupp hv₀_nt hv_t'
      obtain ⟨w, hw_not_C1, hw_t, rfl⟩ := hOutOrig q hq_t' hq_not_C'1
      have hwv₀_ne : w ≠ v₀ := fun h => hw_not_C1 (h ▸ hv₀_C1)
      have hw_VK0 : w ∈ VK₀ := by
        have ht_Tv0 : t ∈ T_v0 := List.mem_filter.mpr ⟨ht_K, decide_eq_true hv₀_t⟩
        have hg0_lkK : zhTetFinset t \ {v₀} ∈ lkK := List.mem_map.mpr ⟨t, ht_Tv0, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hg0_lkK,
          Finset.mem_sdiff.mpr ⟨hw_t, Finset.notMem_singleton.mpr hwv₀_ne⟩⟩
      exact ⟨w, ⟨hw_VK0, hw_not_C1⟩, rfl⟩
    · rintro ⟨w, ⟨hw_VK0, hw_not_C1⟩, rfl⟩
      refine ⟨?_, hEmbNotC'1 ⟨w, hw_not_C1⟩⟩
      obtain ⟨g₀, hg₀_lkK, hw_g₀⟩ := (Finset.mem_filter.mp hw_VK0).2
      rcases List.mem_map.mp hg₀_lkK with ⟨t, ht_Tv0, rfl⟩
      obtain ⟨ht_K, hv₀_dec⟩ := List.mem_filter.mp ht_Tv0
      have hv₀_t : v₀ ∈ zhTetFinset t := of_decide_eq_true hv₀_dec
      have hw_t : w ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw_g₀).1
      by_cases hc1 : (zhTetFinset t ∩ C₁).card = 1
      · have hout3 : (zhTetFinset t \ C₁).card = 3 := by
          have h1 := Finset.card_sdiff_add_card_inter (zhTetFinset t) C₁
          rw [hKCard4 t ht_K, hc1] at h1
          omega
        have herase_pos : 0 < ((zhTetFinset t \ C₁).erase w).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hw_t, hw_not_C1⟩), hout3]
          omega
        obtain ⟨w₂, hw₂_er⟩ := Finset.card_pos.mp herase_pos
        obtain ⟨hw₂_ne, hw₂_sd⟩ := Finset.mem_erase.mp hw₂_er
        obtain ⟨hw₂_t, hw₂_not⟩ := Finset.mem_sdiff.mp hw₂_sd
        obtain ⟨g, hg_lk, hw_g, _⟩ :=
          hBridgeOutOut t ht_K hv₀_t w w₂ hw_not_C1 hw₂_not hw_t hw₂_t hw₂_ne.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hw_g⟩
      · have hge1 : 1 ≤ (zhTetFinset t ∩ C₁).card :=
          Finset.card_pos.mpr ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C1⟩⟩
        have herase_pos : 0 < ((zhTetFinset t ∩ C₁).erase v₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hv₀_t, hv₀_C1⟩)]
          omega
        obtain ⟨y, hy_er⟩ := Finset.card_pos.mp herase_pos
        obtain ⟨hy_ne, hy_in⟩ := Finset.mem_erase.mp hy_er
        obtain ⟨_, _, g, hg_lk, hw_g, _⟩ :=
          hBridgeOutTorus t ht_K hv₀_t y hy_in hy_ne w hw_not_C1 hw_t
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_lk, hw_g⟩

  have hOutCard₀ : (V_lk₀ \ C'₁₀).card = V₀ - d₁ := by
    rw [hVlkOutEq]
    have hInjAttach : Function.Injective
        (fun x : {z // z ∈ VK₀ \ C₁} => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) := by
      intro x₁ x₂ hEq
      have hSub := hInj_emb hEq
      have hVal : x₁.1 = x₂.1 := congrArg (Subtype.val : {w // w ∉ C₁} → Fin K.n) hSub
      exact Subtype.ext hVal
    rw [Finset.card_image_of_injective _ hInjAttach, Finset.card_attach, hVK0_sdiff_card]

  
  have hLkTrisLen : lkTris.length = (F₀ - 2 * d₁) + 2 * d₂ := by
    let f_cnt : (Fin K.n × Fin K.n × Fin K.n × Fin K.n) → ℕ := fun t => (emit_v t).length
    have hLen1 : lkTris.length = ∑ t ∈ K.tets.toFinset, f_cnt t := by
      dsimp only [lkTris, K', fc1tpzMan, f_cnt, emit_v]
      have hIndSum : ∀ (L : List (Fin K.n × Fin K.n × Fin K.n × Fin K.n)), L.Nodup →
          ((L.flatMap (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf)).filter
            (fun t' => decide (v ∈ zhTetFinset t'))).length =
          ∑ t ∈ L.toFinset,
            ((fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t).filter
              (fun t' => decide (v ∈ zhTetFinset t'))).length := by
        intro L hL
        induction L with
        | nil => simp
        | cons hd tl ih =>
          obtain ⟨hhd_not, htl_nodup⟩ := List.nodup_cons.mp hL
          have hhd_not_fin : hd ∉ tl.toFinset := by simpa using hhd_not
          simp [List.flatMap_cons, List.filter_append, List.toFinset_cons,
            Finset.sum_insert hhd_not_fin, ih htl_nodup]
      rw [List.length_map, hIndSum K.tets hKTetsNodup]
    have hSub_Tv0 : T_v0.toFinset ⊆ K.tets.toFinset := by
      intro t ht
      exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
    have hSumOut0 : ∑ t ∈ K.tets.toFinset \ T_v0.toFinset, f_cnt t = 0 := by
      refine Finset.sum_eq_zero fun t ht_sd => ?_
      obtain ⟨ht_K_fin, ht_not_Tv0⟩ := Finset.mem_sdiff.mp ht_sd
      have ht_K : t ∈ K.tets := List.mem_toFinset.mp ht_K_fin
      have hv₀_nt : v₀ ∉ zhTetFinset t := fun hv₀_t =>
        ht_not_Tv0 (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_K, decide_eq_true hv₀_t⟩))
      exact hEmitLen0 t ht_K hv₀_nt
    have hSumRem : ∑ t ∈ T_v0.toFinset \ S_a.biUnion T3_of, f_cnt t = F₀ - 2 * d₁ := by
      have hOne : ∀ t ∈ T_v0.toFinset \ S_a.biUnion T3_of, f_cnt t = 1 := by
        intro t ht_rem
        have ht_Tv0 : t ∈ T_v0 := List.mem_toFinset.mp (Finset.mem_sdiff.mp ht_rem).1
        obtain ⟨ht_K, hv₀_dec⟩ := List.mem_filter.mp ht_Tv0
        have hv₀_t : v₀ ∈ zhTetFinset t := of_decide_eq_true hv₀_dec
        rcases hRemC12 t ht_rem with hc1 | hc2
        · exact (hCaseC1 t ht_K hv₀_t hc1).1
        · exact (hCaseC2 t ht_K hv₀_t hc2).1
      rw [Finset.sum_congr rfl hOne, Finset.sum_const, smul_eq_mul, mul_one, hRemCard]
    have hSumBi : ∑ t ∈ S_a.biUnion T3_of, f_cnt t = 2 * d₂ := by
      rw [Finset.sum_biUnion hT3_disj]
      have hInner : ∀ σ ∈ S_a, ∑ t ∈ T3_of σ, f_cnt t =
          2 * ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
        intro σ hσ_Sa
        have hσ_mem : σ ∈ tris_ori := (List.mem_filter.mp (List.mem_toFinset.mp hσ_Sa)).1
        obtain ⟨hCard2, _, hEqF⟩ := hT3_props σ hσ_Sa
        have hConst : ∀ t ∈ T3_of σ, f_cnt t =
            ((fc1tpPatchTris σ tris₂ ι_surf).filter (fun τ => decide (u ∈ dTriFinset τ))).length := by
          intro t ht_σ
          have ht_K : t ∈ K.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht_σ).1
          exact (hCaseC3 t ht_K σ hσ_mem (hEqF t ht_σ)).1
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, smul_eq_mul, hCard2]
      rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum, hPatchDegSum]
    rw [hLen1, ← Finset.sum_sdiff hSub_Tv0, hSumOut0, zero_add,
      ← Finset.sum_sdiff hBiSub, hSumRem, hSumBi]

  
  let R_K : Fin K.n → Fin K.n → Prop := fun x y => ∃ g₀ ∈ lkK, x ∈ g₀ ∧ y ∈ g₀
  let R_lk : Fin N' → Fin N' → Prop := fun x' y' => ∃ g ∈ lkTris, x' ∈ g ∧ y' ∈ g
  have hReachOut₀ : ∀ q ∈ V_lk₀ \ C'₁₀, ∃ q' ∈ V_lk₀ ∩ C'₁₀, Relation.ReflTransGen R_lk q q' := by
    intro q hq_out
    rw [hVlkOutEq] at hq_out
    rcases Finset.mem_image.mp hq_out with ⟨⟨w, hw_sdiff⟩, _, rfl⟩
    obtain ⟨hw_VK0, hw_not_C1⟩ := Finset.mem_sdiff.mp hw_sdiff
    obtain ⟨z_base, hz_inter⟩ := hVK0_inter_ne
    obtain ⟨hz_VK0, hz_C1⟩ := Finset.mem_inter.mp hz_inter
    have hWalk : Relation.ReflTransGen R_K w z_base :=
      hLkConn.2 w hw_VK0 z_base hz_VK0
    have hInd : ∀ {x : Fin K.n}, Relation.ReflTransGen R_K x z_base →
        ∀ hx : x ∉ C₁, ∃ q' ∈ V_lk₀ ∩ C'₁₀, Relation.ReflTransGen R_lk (emb_out ⟨x, hx⟩) q' := by
      intro x hx_walk
      refine Relation.ReflTransGen.head_induction_on hx_walk ?_ ?_
      · intro hx_not
        exact absurd hz_C1 hx_not
      · intro x₀ y₀ hstep _ ih hx₀_not
        rcases hstep with ⟨g₀, hg₀_lkK, hx₀_g₀, hy₀_g₀⟩
        rcases List.mem_map.mp hg₀_lkK with ⟨t, ht_Tv0, rfl⟩
        obtain ⟨ht_K, hv₀_dec⟩ := List.mem_filter.mp ht_Tv0
        have hv₀_t : v₀ ∈ zhTetFinset t := of_decide_eq_true hv₀_dec
        obtain ⟨hx₀_t, _⟩ := Finset.mem_sdiff.mp hx₀_g₀
        obtain ⟨hy₀_t, hy₀_ne_s⟩ := Finset.mem_sdiff.mp hy₀_g₀
        have hy₀_ne_v₀ : y₀ ≠ v₀ := Finset.notMem_singleton.mp hy₀_ne_s
        by_cases hy₀_C1 : y₀ ∈ C₁
        · obtain ⟨q', hq', g, hg_lk, hx_g, hq'_g⟩ :=
            hBridgeOutTorus t ht_K hv₀_t y₀ (Finset.mem_inter.mpr ⟨hy₀_t, hy₀_C1⟩)
              hy₀_ne_v₀ x₀ hx₀_not hx₀_t
          exact ⟨q', hq', Relation.ReflTransGen.single ⟨g, hg_lk, hx_g, hq'_g⟩⟩
        · obtain ⟨q', hq', hPath⟩ := ih hy₀_C1
          by_cases hxy_eq : x₀ = y₀
          · subst hxy_eq
            exact ⟨q', hq', hPath⟩
          · obtain ⟨g, hg_lk, hx_g, hy_g⟩ :=
              hBridgeOutOut t ht_K hv₀_t x₀ y₀ hx₀_not hy₀_C1 hx₀_t hy₀_t hxy_eq
            exact ⟨q', hq', Relation.ReflTransGen.head ⟨g, hg_lk, hx_g, hy_g⟩ hPath⟩
    exact hInd hWalk hw_not_C1

  exact ⟨V₀, F₀, d₁, hEuler0, hd1_le_V0, hd1_le_F0, hLkTrisLen, hOutCard₀, hReachOut₀⟩


theorem fc1tpzv_torus_vert_links : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZCarrierSpec K X₀ C₁ tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZBaseComplexSpec K C₁ tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       ∀ u : Fin N₂,
         let v := fc1tpzVMap C₁ N₂ u
         let lkTris := (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map
           (fun t' => zhTetFinset t' \ {v})
         IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
         lkTris.length + 4 = 2 * (surf2Verts K'.n lkTris).card) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch _hCarr _hBase K' u v lkTris
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image (fc1tpzVMap C₁ N₂)
  let V_lk : Finset (Fin K'.n) := surf2Verts K'.n lkTris
  let d₂ : ℕ := (tris₂.filter (fun τ => decide (u ∈ dTriFinset τ))).length
  let R_lk : Fin K'.n → Fin K'.n → Prop := fun x y => ∃ g ∈ lkTris, x ∈ g ∧ y ∈ g
  have hR_symm : ∀ {x y : Fin K'.n}, R_lk x y → R_lk y x := by
    rintro x y ⟨g, hg, hx, hy⟩
    exact ⟨g, hg, hy, hx⟩
  have hRT_symm : ∀ {x y : Fin K'.n},
      Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_lk y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head (hR_symm hbc)
  obtain ⟨hTri, hRing_ne, hRing_card, hRing_conn⟩ :=
    fc1tpzvt_torus_ring_and_trichotomy W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch u
  have hRing_card' : (V_lk ∩ C'₁).card = d₂ := hRing_card
  have hCardSplit : (V_lk \ C'₁).card + (V_lk ∩ C'₁).card = V_lk.card :=
    Finset.card_sdiff_add_card_inter V_lk C'₁
  have hOutAndFV :
      (lkTris.length + 4 = 2 * V_lk.card) ∧
      (∀ q ∈ V_lk \ C'₁, ∃ q' ∈ V_lk ∩ C'₁, Relation.ReflTransGen R_lk q q') := by
    rcases hTri with ⟨σ, hσ, hPos⟩ | ⟨a, b, hab, hEdge, hPa, hPb, hSimp⟩ | ⟨a, hCorner⟩
    · obtain ⟨hLen, hOutCard, hStep⟩ :=
        fc1tpzvt_patch_int_outside_and_facets W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
          C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch u σ hσ hPos
      have hLen' : lkTris.length = 2 * d₂ := hLen
      have hOutCard' : (V_lk \ C'₁).card = 2 := hOutCard
      refine ⟨by omega, fun q hq => ?_⟩
      obtain ⟨q', hq', g, hg, hq_g, hq'_g⟩ := hStep q hq
      exact ⟨q', hq', Relation.ReflTransGen.single ⟨g, hg, hq_g, hq'_g⟩⟩
    · obtain ⟨m, hm4, hLen, hOutCard, hStep⟩ :=
        fc1tpzvt_chain_int_outside_and_facets W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
          C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch u a b hab hEdge hPa hPb hSimp
      have hLen' : lkTris.length = 2 * d₂ + 2 * (m - 4) := hLen
      have hOutCard' : (V_lk \ C'₁).card = m - 2 := hOutCard
      refine ⟨by omega, fun q hq => ?_⟩
      obtain ⟨q', hq', g, hg, hq_g, hq'_g⟩ := hStep q hq
      exact ⟨q', hq', Relation.ReflTransGen.single ⟨g, hg, hq_g, hq'_g⟩⟩
    · obtain ⟨V₀, F₀, d₁, hEuler0, hd1V, hd1F, hLen, hOutCard, hReachOut⟩ :=
        fc1tpzvt_corner_outside_and_facets W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
          C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch u a hCorner
      have hLen' : lkTris.length = (F₀ - 2 * d₁) + 2 * d₂ := hLen
      have hOutCard' : (V_lk \ C'₁).card = V₀ - d₁ := hOutCard
      exact ⟨by omega, hReachOut⟩
  obtain ⟨hFV, hReachOut⟩ := hOutAndFV
  have hReachAll : ∀ x ∈ V_lk, ∃ qx ∈ V_lk ∩ C'₁, Relation.ReflTransGen R_lk x qx := by
    intro x hx
    by_cases hxC : x ∈ C'₁
    · exact ⟨x, Finset.mem_inter.mpr ⟨hx, hxC⟩, Relation.ReflTransGen.refl⟩
    · exact hReachOut x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)
  refine ⟨⟨hRing_ne.mono Finset.inter_subset_left, ?_⟩, hFV⟩
  intro x hx y hy
  obtain ⟨qx, hqx, hxx⟩ := hReachAll x hx
  obtain ⟨qy, hqy, hyy⟩ := hReachAll y hy
  exact hxx.trans ((hRing_conn qx hqx qy hqy).trans (hRT_symm hyy))


theorem fc1tpz_vertex_and_edge_links : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZCarrierSpec K X₀ C₁ tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZBaseComplexSpec K C₁ tris_ori N₂ tris₂ ι_surf →
      IsFC1CombMan3 (fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch hCarr hBase
  let K' : ZHCombMan3 := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  obtain ⟨hTetsNe, hNodupTets, hCard4, hVertSurj, hFaceMult, hOriCoh, _⟩ := id hBase
  refine ⟨hTetsNe, hNodupTets, hCard4, hVertSurj, hFaceMult, hOriCoh, ?_⟩
  intro v
  dsimp only
  let lkTris : List (Finset (Fin K'.n)) :=
    (K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))).map (fun t' => zhTetFinset t' \ {v})
  constructor
  · intro hInt
    have hConnAndFV :
        IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
        lkTris.length + 4 = 2 * (surf2Verts K'.n lkTris).card := by
      by_cases hv : v.val < fc1tpzNOut C₁
      · let j : Fin (fc1tpzOutFinset C₁).card := ⟨v.val, hv⟩
        let y := (fc1tpzOutFinset C₁).equivFin.symm j
        have hy_not : y.1 ∉ C₁ := (Finset.mem_sdiff.mp y.2).2
        let x : {w : Fin K.n // w ∉ C₁} := ⟨y.1, hy_not⟩
        have hv_eq : v = fc1tpzEmbOut C₁ N₂ x := by
          apply Fin.ext
          have hx_eq :
              (⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩ :
                ↥(fc1tpzOutFinset C₁)) = y := Subtype.ext rfl
          have hj_eq : (fc1tpzOutFinset C₁).equivFin y = j :=
            (fc1tpzOutFinset C₁).equivFin.apply_symm_apply j
          change v.val = (Fin.castAdd N₂ ((fc1tpzOutFinset C₁).equivFin
            ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩)).val
          rw [hx_eq, hj_eq, Fin.val_castAdd]
        dsimp only [lkTris]
        rw [hv_eq]
        exact fc1tpzv_outside_int_vert_links W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
          C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hCarr hBase x
          (by rw [← hv_eq]; exact hInt)
      · have hv_lt : v.val < fc1tpzNOut C₁ + N₂ := v.isLt
        let u : Fin N₂ := ⟨v.val - fc1tpzNOut C₁, by omega⟩
        have hv_eq : v = fc1tpzVMap C₁ N₂ u := by
          apply Fin.ext
          change v.val = (Fin.natAdd (fc1tpzNOut C₁) u).val
          rw [Fin.val_natAdd]
          dsimp only [u]
          omega
        dsimp only [lkTris]
        rw [hv_eq]
        exact fc1tpzv_torus_vert_links W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
          C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hCarr hBase u
    obtain ⟨hConn2D, hFV⟩ := hConnAndFV
    have hLkNe : lkTris ≠ [] := by
      obtain ⟨t'₀, ht'₀, hv₀⟩ := hVertSurj v
      intro hNil
      have hMem : zhTetFinset t'₀ \ {v} ∈ lkTris :=
        List.mem_map.mpr ⟨t'₀, List.mem_filter.mpr ⟨ht'₀, decide_eq_true hv₀⟩, rfl⟩
      rw [hNil] at hMem
      cases hMem
    have hLkNodup : lkTris.Nodup := by
      let L_v := K'.tets.filter (fun t' => decide (v ∈ zhTetFinset t'))
      have hLv_nodup : (L_v.map zhTetFinset).Nodup :=
        hNodupTets.sublist (List.Sublist.map zhTetFinset List.filter_sublist)
      have hEqMap : lkTris = (L_v.map zhTetFinset).map (fun S => S \ {v}) := by
        dsimp only [lkTris, L_v]
        rw [List.map_map]
        rfl
      rw [hEqMap]
      refine hLv_nodup.map_on ?_
      intro S₁ hS₁ S₂ hS₂ hEq
      rcases List.mem_map.mp hS₁ with ⟨t'₁, ht'₁, rfl⟩
      rcases List.mem_map.mp hS₂ with ⟨t'₂, ht'₂, rfl⟩
      have hv₁ : ({v} : Finset (Fin K'.n)) ⊆ zhTetFinset t'₁ :=
        Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp ht'₁).2)
      have hv₂ : ({v} : Finset (Fin K'.n)) ⊆ zhTetFinset t'₂ :=
        Finset.singleton_subset_iff.mpr (of_decide_eq_true (List.mem_filter.mp ht'₂).2)
      calc zhTetFinset t'₁
          = zhTetFinset t'₁ \ {v} ∪ {v} := (Finset.sdiff_union_of_subset hv₁).symm
        _ = zhTetFinset t'₂ \ {v} ∪ {v} := by rw [hEq]
        _ = zhTetFinset t'₂ := Finset.sdiff_union_of_subset hv₂
    have hLkCard3 : ∀ g ∈ lkTris, g.card = 3 := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨t', ht'_flt, rfl⟩
      obtain ⟨ht', hv_dec⟩ := List.mem_filter.mp ht'_flt
      have hv_mem : v ∈ zhTetFinset t' := of_decide_eq_true hv_dec
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_mem, hCard4 t' ht']
    have hLkEdgeMult2 : ∀ e ∈ surf2Edges K'.n lkTris,
        (lkTris.filter (fun g => decide (e ⊆ g))).length = 2 := by
      intro e he
      have he_pair : e.card = 2 ∧ ∃ f ∈ lkTris, e ⊆ f := (Finset.mem_filter.mp he).2
      rcases he_pair with ⟨he_card, g₀, hg₀, he_sub_g₀⟩
      rcases List.mem_map.mp hg₀ with ⟨t'₀, ht'₀_flt, rfl⟩
      obtain ⟨ht'₀, hv₀_dec⟩ := List.mem_filter.mp ht'₀_flt
      have hv₀ : v ∈ zhTetFinset t'₀ := of_decide_eq_true hv₀_dec
      have hv_not_e : v ∉ e := by
        intro hve
        exact (Finset.mem_sdiff.mp (he_sub_g₀ hve)).2 (Finset.mem_singleton_self v)
      have hf_card : (insert v e).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_e, he_card]
      have hf_sub₀ : insert v e ⊆ zhTetFinset t'₀ :=
        Finset.insert_subset_iff.mpr ⟨hv₀, he_sub_g₀.trans Finset.sdiff_subset⟩
      have hLenEq : (lkTris.filter (fun g => decide (e ⊆ g))).length =
          (K'.tets.filter (fun t' => decide (insert v e ⊆ zhTetFinset t'))).length := by
        dsimp only [lkTris]
        rw [List.filter_map, List.length_map, List.filter_filter]
        refine congrArg List.length (List.filter_congr fun t' _ => ?_)
        dsimp only [Function.comp_apply]
        by_cases hSub : insert v e ⊆ zhTetFinset t'
        · have hv_t : v ∈ zhTetFinset t' := hSub (Finset.mem_insert_self v e)
          have he_t : e ⊆ zhTetFinset t' \ {v} := by
            intro x hx
            exact Finset.mem_sdiff.mpr
              ⟨hSub (Finset.mem_insert_of_mem hx),
               fun hxv => hv_not_e (Finset.mem_singleton.mp hxv ▸ hx)⟩
          simp [hSub, hv_t, he_t]
        · by_cases he_t : e ⊆ zhTetFinset t' \ {v}
          · have hv_nt : v ∉ zhTetFinset t' := fun hv_t =>
              hSub (Finset.insert_subset_iff.mpr ⟨hv_t, he_t.trans Finset.sdiff_subset⟩)
            simp [hSub, he_t, hv_nt]
          · simp [hSub, he_t]
      rw [hLenEq]
      rcases hFaceMult (insert v e) hf_card ⟨t'₀, ht'₀, hf_sub₀⟩ with h1 | h2
      · exfalso
        exact hInt (insert v e) ⟨hf_card, h1⟩ (Finset.mem_insert_self v e)
      · exact h2
    have hLk1D : ∀ z ∈ surf2Verts K'.n lkTris,
        let lkEdges := (lkTris.filter (fun g => decide (z ∈ g))).map (fun g => g \ {z})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ q ∈ lkVerts, (lkEdges.filter (fun s => decide (q ∈ s))).length = 2 := by
      intro z hz
      dsimp only
      obtain ⟨g₀, hg₀, hz_g₀⟩ := (Finset.mem_filter.mp hz).2
      rcases List.mem_map.mp hg₀ with ⟨t'₀, ht'₀_flt, rfl⟩
      obtain ⟨ht'₀, hv₀_dec⟩ := List.mem_filter.mp ht'₀_flt
      have hv₀ : v ∈ zhTetFinset t'₀ := of_decide_eq_true hv₀_dec
      have hz_mem₀ : z ∈ zhTetFinset t'₀ := (Finset.mem_sdiff.mp hz_g₀).1
      have hzv_ne : z ≠ v := fun h =>
        (Finset.mem_sdiff.mp hz_g₀).2 (h ▸ Finset.mem_singleton_self v)
      have hvz_ne : v ≠ z := hzv_ne.symm
      have hvz_sub₀ : ({v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t'₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hx'
        · exact hxv.symm ▸ hv₀
        · exact (Finset.mem_singleton.mp hx').symm ▸ hz_mem₀
      have hNoBdry_vz : ∀ f' : Finset (Fin K'.n), K'.isBdryFace f' →
          ¬ (({v, z} : Finset (Fin K'.n)) ⊆ f') := by
        intro f' hf' hsub
        exact hInt f' hf' (hsub (Finset.mem_insert_self v {z}))
      let lkE_vz := (K'.tets.filter (fun t' =>
        decide (({v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {v, z})
      have hEdgesEq : (lkTris.filter (fun g => decide (z ∈ g))).map (fun g => g \ {z}) = lkE_vz := by
        dsimp only [lkTris, lkE_vz]
        rw [List.filter_map, List.filter_filter, List.map_map]
        dsimp only [Function.comp_def]
        have hFltEq : K'.tets.filter (fun a =>
            decide (z ∈ zhTetFinset a \ {v}) && decide (v ∈ zhTetFinset a)) =
            K'.tets.filter (fun t' => decide (({v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t')) := by
          refine List.filter_congr fun t' _ => ?_
          by_cases hSub : ({v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t'
          · have hv_t : v ∈ zhTetFinset t' := hSub (Finset.mem_insert_self v {z})
            have hz_t : z ∈ zhTetFinset t' \ {v} :=
              Finset.mem_sdiff.mpr ⟨hSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)),
                fun h => hzv_ne (Finset.mem_singleton.mp h)⟩
            simp [hSub, hv_t, hz_t]
          · by_cases hz_t : z ∈ zhTetFinset t' \ {v}
            · have hv_nt : v ∉ zhTetFinset t' := by
                intro hv_t
                apply hSub
                intro x hx
                rcases Finset.mem_insert.mp hx with hxv | hx'
                · exact hxv.symm ▸ hv_t
                · exact (Finset.mem_singleton.mp hx').symm ▸ (Finset.mem_sdiff.mp hz_t).1
              simp [hSub, hz_t, hv_nt]
            · simp [hSub, hz_t]
        rw [hFltEq]
        refine List.map_congr_left fun t' _ => ?_
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hEdgesEq]
      refine ⟨fc1tpzv_int_edge_link_conn W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
        C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hCarr hBase
        v z hvz_ne ⟨t'₀, ht'₀, hvz_sub₀⟩ hNoBdry_vz, ?_⟩
      intro q hq
      obtain ⟨s, hs, hq_s⟩ := (Finset.mem_filter.mp hq).2
      rcases List.mem_map.mp hs with ⟨t'₁, ht'₁_flt, rfl⟩
      obtain ⟨ht'₁, hvz₁_dec⟩ := List.mem_filter.mp ht'₁_flt
      have hvz₁ : ({v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t'₁ := of_decide_eq_true hvz₁_dec
      obtain ⟨hq_t₁, hq_not_vz⟩ := Finset.mem_sdiff.mp hq_s
      have hqv_ne : q ≠ v := by
        rintro rfl
        exact hq_not_vz (Finset.mem_insert_self q {z})
      have hqz_ne : q ≠ z := by
        rintro rfl
        exact hq_not_vz (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      have hv_not_zq : v ∉ ({z, q} : Finset (Fin K'.n)) := by
        intro hv_zq
        rcases Finset.mem_insert.mp hv_zq with hvz | hvq
        · exact hvz_ne hvz
        · exact hqv_ne (Finset.mem_singleton.mp hvq).symm
      have hvzq_card : ({v, z, q} : Finset (Fin K'.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not_zq, Finset.card_pair hqz_ne.symm]
      have hvzq_sub₁ : ({v, z, q} : Finset (Fin K'.n)) ⊆ zhTetFinset t'₁ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxv | hx'
        · exact hxv.symm ▸ hvz₁ (Finset.mem_insert_self v {z})
        · rcases Finset.mem_insert.mp hx' with hxz | hx''
          · exact hxz.symm ▸ hvz₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
          · exact (Finset.mem_singleton.mp hx'').symm ▸ hq_t₁
      have hDegEq : (lkE_vz.filter (fun s => decide (q ∈ s))).length =
          (K'.tets.filter (fun t' => decide (({v, z, q} : Finset (Fin K'.n)) ⊆ zhTetFinset t'))).length := by
        dsimp only [lkE_vz]
        rw [List.filter_map, List.length_map, List.filter_filter]
        refine congrArg List.length (List.filter_congr fun t' _ => ?_)
        dsimp only [Function.comp_apply]
        by_cases hSub : ({v, z, q} : Finset (Fin K'.n)) ⊆ zhTetFinset t'
        · have hvz_t : ({v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t' := by
            intro x hx
            rcases Finset.mem_insert.mp hx with hxv | hx'
            · exact hxv.symm ▸ hSub (Finset.mem_insert_self v {z, q})
            · exact (Finset.mem_singleton.mp hx').symm ▸
                hSub (Finset.mem_insert_of_mem (Finset.mem_insert_self z {q}))
          have hq_t : q ∈ zhTetFinset t' \ {v, z} :=
            Finset.mem_sdiff.mpr
              ⟨hSub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))),
               hq_not_vz⟩
          simp [hSub, hvz_t, hq_t]
        · by_cases hq_t : q ∈ zhTetFinset t' \ {v, z}
          · have hvz_nt : ¬ (({v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t') := by
              intro hvz_t
              apply hSub
              intro x hx
              rcases Finset.mem_insert.mp hx with hxv | hx'
              · exact hxv.symm ▸ hvz_t (Finset.mem_insert_self v {z})
              · rcases Finset.mem_insert.mp hx' with hxz | hx''
                · exact hxz.symm ▸ hvz_t (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
                · exact (Finset.mem_singleton.mp hx'').symm ▸ (Finset.mem_sdiff.mp hq_t).1
            simp [hSub, hq_t, hvz_nt]
          · simp [hSub, hq_t]
      rw [hDegEq]
      rcases hFaceMult {v, z, q} hvzq_card ⟨t'₁, ht'₁, hvzq_sub₁⟩ with h1 | h2
      · exfalso
        exact hInt {v, z, q} ⟨hvzq_card, h1⟩ (Finset.mem_insert_self v {z, q})
      · exact h2
    have hDoubleCount : 2 * (surf2Edges K'.n lkTris).card = 3 * lkTris.length := by
      have hRow : ∀ g ∈ lkTris.toFinset,
          (∑ e ∈ surf2Edges K'.n lkTris, if e ⊆ g then (1 : ℕ) else 0) = 3 := by
        intro g hg
        have hg_mem : g ∈ lkTris := List.mem_toFinset.mp hg
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : (surf2Edges K'.n lkTris).filter (fun e => e ⊆ g) = g.powersetCard 2 := by
          ext e
          simp only [Finset.mem_filter, surf2Edges, Finset.mem_univ, true_and,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hc2, _⟩, hsub⟩
            exact ⟨hsub, hc2⟩
          · rintro ⟨hsub, hc2⟩
            exact ⟨⟨hc2, g, hg_mem, hsub⟩, hsub⟩
        rw [hEq, Finset.card_powersetCard, hLkCard3 g hg_mem]
        rfl
      have hCol : ∀ e ∈ surf2Edges K'.n lkTris,
          (∑ g ∈ lkTris.toFinset, if e ⊆ g then (1 : ℕ) else 0) = 2 := by
        intro e he
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : lkTris.toFinset.filter (fun g => e ⊆ g) =
            (lkTris.filter (fun g => decide (e ⊆ g))).toFinset := by
          ext g
          simp
        rw [hEq, List.toFinset_card_of_nodup (hLkNodup.filter _)]
        exact hLkEdgeMult2 e he
      have hSum1 : (∑ g ∈ lkTris.toFinset, ∑ e ∈ surf2Edges K'.n lkTris,
          if e ⊆ g then (1 : ℕ) else 0) = 3 * lkTris.length := by
        rw [Finset.sum_congr rfl hRow, Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup hLkNodup]
        ring
      have hSum2 : (∑ g ∈ lkTris.toFinset, ∑ e ∈ surf2Edges K'.n lkTris,
          if e ⊆ g then (1 : ℕ) else 0) = 2 * (surf2Edges K'.n lkTris).card := by
        rw [Finset.sum_comm, Finset.sum_congr rfl hCol, Finset.sum_const, smul_eq_mul]
        ring
      omega
    refine ⟨⟨hLkNe, hLkNodup, hLkCard3, hLkEdgeMult2, hLk1D⟩, hConn2D, ?_⟩
    change ((surf2Verts K'.n lkTris).card : ℤ) - ((surf2Edges K'.n lkTris).card : ℤ) +
      (lkTris.length : ℤ) = 2
    omega
  · intro hBdry
    exact fc1tpzv_bdry_vert_links_and_star W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hCarr hBase v hBdry


theorem fc1tpz_two_sided_torus_bdry_and_walk : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      IsFC1TPZBaseComplexSpec K C₁ tris_ori N₂ tris₂ ι_surf →
      (let K' := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
       let ι_K' := ι_K.comp (fc1tpzPi C₁ N₂ ι_surf)
       let σ'_side := fc1tpzSigma K C₁ σ_side N₂
       let vMap := fc1tpzVMap C₁ N₂
       let emb_out := fc1tpzEmbOut C₁ N₂
       let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
       (∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ C'₁)) ∧
       (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₁ →
         (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') →
         ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
       (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₁ →
         (∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
         ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
       (∀ τ ∈ tris₂,
         let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
         (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧
           ∀ w ∈ zhTetFinset t_neg \ f, σ'_side w = -1) ∧
         (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧
           (∀ w ∈ zhTetFinset t_pos \ f, σ'_side w = 1) ∧
           zhTetHasOrientedFace t_pos (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2) = true)) ∧
       (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₁).Nonempty →
         ∀ v ∈ zhTetFinset t', ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v ∉ f) ∧
       (∀ v : Fin K'.n, σ'_side v = 0 ↔ v ∈ C'₁) ∧
       (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₁).Nonempty →
         ∀ v ∈ zhTetFinset t', v ∉ C'₁ → (σ'_side v = -1 ∨ σ'_side v = 1)) ∧
       (∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₁).Nonempty →
         ¬ ((∃ u ∈ zhTetFinset t', σ'_side u = -1) ∧
            (∃ w ∈ zhTetFinset t', σ'_side w = 1))) ∧
       ι_K' '' K'.bdryCarrier = ι_K '' K.bdryCarrier ∧
       (∃ f_minus_K' : Finset (Fin K'.n),
         K'.isBdryFace f_minus_K' ∧
         zhSimplexCarrier K'.n f_minus_K' ⊆ K'.bdryCarrier ∧
         ι_K' '' zhSimplexCarrier K'.n f_minus_K' =
           zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
             {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
         ∃ A_mK' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ),
           ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
             A_mK' u ∈ zhSimplexCarrier K'.n f_minus_K' ∧
             ι_K' (A_mK' u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
       Function.Injective emb_out ∧
       (∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁ ∧
         ι_K' (Pi.single (emb_out x) 1) = ι_K (Pi.single x.1 1)) ∧
       (∀ k : Fin W_loop.length,
         let L := W_loop.length
         let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
         let cur := W_loop[k.val]'k.isLt
         let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
         (∀ hc : cur ∉ C₁, ∀ hn : next ∉ C₁,
           ∃ t' ∈ K'.tets,
             ({emb_out ⟨cur, hc⟩, emb_out ⟨next, hn⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
         (cur ∈ C₁ →
           ∃ (hp : prev ∉ C₁) (hn : next ∉ C₁) (u_p u_n : Fin N₂)
             (t_p t_n : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
             t_p ∈ K'.tets ∧ t_n ∈ K'.tets ∧
             σ'_side (emb_out ⟨prev, hp⟩) = σ_side prev ∧
             σ'_side (emb_out ⟨next, hn⟩) = σ_side next ∧
             (σ_side prev = -1 ∨ σ_side prev = 1) ∧
             (σ_side next = -1 ∨ σ_side next = 1) ∧
             ({vMap u_p, emb_out ⟨prev, hp⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t_p ∧
             ({vMap u_n, emb_out ⟨next, hn⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t_n))) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch hBase
  let K' : ZHCombMan3 := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  let N_out : ℕ := fc1tpzNOut C₁
  let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1tpzPi C₁ N₂ ι_surf
  let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K.comp π
  let σ'_side : Fin K'.n → ℤ := fc1tpzSigma K C₁ σ_side N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C₁ N₂
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin K'.n := fc1tpzEmbOut C₁ N₂
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  dsimp only

  obtain ⟨hCombK, _, _, _, _, hfK_bdry, _, hfK_img, hAmK_ex,
    _, _, hNoSubX0, _, hStarX0, hSigZeroK, hSigPMK, hSigNoMixK, hSidesK,
    hW_len, hW_steps, _⟩ := hState
  have hCardK : ∀ t ∈ K.tets, (zhTetFinset t).card = 4 := hCombK.2.2.1

  let F₁ : List (Finset (Fin K.n)) := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let vOf : Fin C₁.card → Fin K.n := fun i => (C₁.equivFin.symm i).1
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodup1, hF1_iff, hPosTets1,
    _, hInterX0_eq_C1, hFullE1, hFullF1, _, _⟩ := hSel
  obtain ⟨_, _, _, _, hVertLiftRef, _, hEdgeChainRef⟩ := hRef
  obtain ⟨hPatchOwner, hPatchDisk, _⟩ := hPatch
  obtain ⟨_, _, _, hVertCoverK', _, _, hBdryFaceK'⟩ := hBase

  
  have hInjEmbOut : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have h1 : (fc1tpzOutFinset C₁).equivFin
        ⟨x₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁.1, x₁.2⟩⟩ =
        (fc1tpzOutFinset C₁).equivFin
        ⟨x₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂.1, x₂.2⟩⟩ :=
      Fin.castAdd_injective N_out N₂ hEq
    have h2 := (fc1tpzOutFinset C₁).equivFin.injective h1
    exact Subtype.ext (Subtype.mk.inj h2)

  have hEmbValLt : ∀ x : {w : Fin K.n // w ∉ C₁}, (emb_out x).val < N_out := by
    intro x
    exact Fin.castAdd_lt N₂ _

  have hMemC'1_iff : ∀ v : Fin K'.n, v ∈ C'₁ ↔ N_out ≤ v.val := by
    intro v
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
      change N_out ≤ (Fin.natAdd N_out u).val
      rw [Fin.val_natAdd]
      omega
    · intro hv
      have hv_lt : v.val < N_out + N₂ := v.isLt
      let u : Fin N₂ := ⟨v.val - N_out, by omega⟩
      have hvu : vMap u = v := by
        apply Fin.ext
        change (Fin.natAdd N_out u).val = v.val
        rw [Fin.val_natAdd]
        dsimp only [u]
        omega
      exact hvu ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u)

  have hVMapMemC'1 : ∀ u : Fin N₂, vMap u ∈ C'₁ :=
    fun u => Finset.mem_image_of_mem vMap (Finset.mem_univ u)

  have hEmbNotMemC'1 : ∀ x : {w : Fin K.n // w ∉ C₁}, emb_out x ∉ C'₁ := by
    intro x hx
    have hge := (hMemC'1_iff (emb_out x)).mp hx
    have hlt := hEmbValLt x
    omega

  have hNotMemC'1_eq_emb : ∀ v : Fin K'.n, v ∉ C'₁ →
      ∃ x : {w : Fin K.n // w ∉ C₁}, v = emb_out x := by
    intro v hv
    have hv_lt : v.val < N_out := by
      by_contra hge
      exact hv ((hMemC'1_iff v).mpr (Nat.le_of_not_lt hge))
    let j : Fin (fc1tpzOutFinset C₁).card := ⟨v.val, hv_lt⟩
    let y := (fc1tpzOutFinset C₁).equivFin.symm j
    have hy_not : y.1 ∉ C₁ := (Finset.mem_sdiff.mp y.2).2
    refine ⟨⟨y.1, hy_not⟩, ?_⟩
    apply Fin.ext
    dsimp only [emb_out, fc1tpzEmbOut, fc1tpzNOut]
    rw [Fin.val_castAdd]
    have hsub : (⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y.1, hy_not⟩⟩ :
        ↥(fc1tpzOutFinset C₁)) = y := Subtype.ext rfl
    rw [hsub]
    dsimp only [y, j]
    rw [Equiv.apply_symm_apply]

  have hPiEmbSingle : ∀ x : {w : Fin K.n // w ∉ C₁},
      π (Pi.single (emb_out x) 1) = Pi.single x.1 1 := by
    intro x
    change Fintype.linearCombination ℝ (fc1tpzVertVec C₁ N₂ ι_surf)
      (Pi.single (emb_out x) (1 : ℝ)) = Pi.single x.1 (1 : ℝ)
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [emb_out, fc1tpzEmbOut, fc1tpzVertVec, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hEmbOutEval : ∀ x : {w : Fin K.n // w ∉ C₁},
      emb_out x ∉ C'₁ ∧ ι_K' (Pi.single (emb_out x) 1) = ι_K (Pi.single x.1 1) := by
    intro x
    exact ⟨hEmbNotMemC'1 x, congrArg ι_K (hPiEmbSingle x)⟩

  
  have hSigVMap : ∀ u : Fin N₂, σ'_side (vMap u) = 0 := by
    intro u
    dsimp only [σ'_side, fc1tpzSigma, vMap, fc1tpzVMap, fc1tpzNOut]
    rw [Fin.addCases_right]

  have hDecK : (fun a b : Fin K.n => Classical.propDecidable (a = b)) = instDecidableEqFin K.n :=
    Subsingleton.elim _ _
  have hInterCl : ∀ (A B : Finset (Fin K.n)),
      @Inter.inter (Finset (Fin K.n))
        (@Finset.instInter _ (fun a b => Classical.propDecidable (a = b))) A B = A ∩ B :=
    fun A B => congrArg (fun inst => @Inter.inter (Finset (Fin K.n)) (@Finset.instInter _ inst) A B) hDecK

  have hSigEmb_star : ∀ x : {w : Fin K.n // w ∉ C₁},
      (∃ t ∈ K.tets, x.1 ∈ zhTetFinset t ∧ (zhTetFinset t ∩ C₁).Nonempty) →
      σ'_side (emb_out x) = σ_side x.1 := by
    intro x hex
    dsimp only [σ'_side, fc1tpzSigma, emb_out, fc1tpzEmbOut, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
    dsimp only
    split_ifs with h_cl
    · rfl
    · exfalso
      rcases hex with ⟨t, ht, hx_t, hne⟩
      have hne' : (@Inter.inter (Finset (Fin K.n))
          (@Finset.instInter _ (fun a b => Classical.propDecidable (a = b)))
          (zhTetFinset t) C₁).Nonempty := by
        rw [hInterCl (zhTetFinset t) C₁]
        exact hne
      exact h_cl ⟨t, ht, hx_t, hne'⟩

  have hSigEmb_out : ∀ x : {w : Fin K.n // w ∉ C₁},
      ¬ (∃ t ∈ K.tets, x.1 ∈ zhTetFinset t ∧ (zhTetFinset t ∩ C₁).Nonempty) →
      σ'_side (emb_out x) = 1 := by
    intro x hnex
    dsimp only [σ'_side, fc1tpzSigma, emb_out, fc1tpzEmbOut, fc1tpzNOut]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
    dsimp only
    split_ifs with h_cl
    · exfalso
      rcases h_cl with ⟨t, ht, hx_t, hne⟩
      rw [hInterCl (zhTetFinset t) C₁] at hne
      exact hnex ⟨t, ht, hx_t, hne⟩
    · rfl

  have hSigEmbPM : ∀ x : {w : Fin K.n // w ∉ C₁},
      σ'_side (emb_out x) = -1 ∨ σ'_side (emb_out x) = 1 := by
    intro x
    by_cases hex : ∃ t ∈ K.tets, x.1 ∈ zhTetFinset t ∧ (zhTetFinset t ∩ C₁).Nonempty
    · rw [hSigEmb_star x hex]
      rcases hex with ⟨t, ht, hx_t, hne_C1⟩
      have hne_X0 : (zhTetFinset t ∩ X₀).Nonempty :=
        hne_C1.mono (Finset.inter_subset_inter_left hC1_sub_X0)
      have hx_not_X0 : x.1 ∉ X₀ := by
        intro hx_X0
        have hx_inter : x.1 ∈ zhTetFinset t ∩ X₀ := Finset.mem_inter.mpr ⟨hx_t, hx_X0⟩
        rw [hInterX0_eq_C1 t ht hne_C1] at hx_inter
        exact x.2 (Finset.mem_inter.mp hx_inter).2
      exact hSigPMK t ht hne_X0 x.1 hx_t hx_not_X0
    · rw [hSigEmb_out x hex]
      exact Or.inr rfl

  have hSigZero : ∀ v : Fin K'.n, σ'_side v = 0 ↔ v ∈ C'₁ := by
    intro v
    constructor
    · intro h0
      by_contra hv
      obtain ⟨x, rfl⟩ := hNotMemC'1_eq_emb v hv
      rcases hSigEmbPM x with h | h <;> omega
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
      exact hSigVMap u

  have hSigPM : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₁).Nonempty →
      ∀ v ∈ zhTetFinset t', v ∉ C'₁ → (σ'_side v = -1 ∨ σ'_side v = 1) := by
    intro _ _ _ v _ hv_not
    obtain ⟨x, rfl⟩ := hNotMemC'1_eq_emb v hv_not
    exact hSigEmbPM x

  
  have hvOf_mem : ∀ i : Fin C₁.card, vOf i ∈ C₁ := fun i => (C₁.equivFin.symm i).2
  have hvOf_inj : Function.Injective vOf := by
    intro i j hij
    exact C₁.equivFin.symm.injective (Subtype.ext hij)
  have hvOf_eq_iff : ∀ i j : Fin C₁.card,
      (C₁.equivFin.symm i).1 = (C₁.equivFin.symm j).1 ↔ i = j :=
    fun _ _ => hvOf_inj.eq_iff
  have hvOf_equivFin : ∀ (v : Fin K.n) (hv : v ∈ C₁), vOf (C₁.equivFin ⟨v, hv⟩) = v := by
    intro v hv
    dsimp only [vOf]
    rw [Equiv.symm_apply_apply]

  have hDecN₂ : (fun a b : Fin N₂ => Classical.propDecidable (a = b)) = instDecidableEqFin N₂ :=
    Subsingleton.elim _ _
  have hDecC₁ :
      (fun a b : Fin C₁.card => Classical.propDecidable (a = b)) = instDecidableEqFin C₁.card :=
    Subsingleton.elim _ _
  have hPiSingleN₂ : ∀ (u : Fin N₂),
      @Pi.single (Fin N₂) (fun _ => ℝ) _
        (fun a b => Classical.propDecidable (a = b)) u 1 = Pi.single u 1 :=
    fun u => congrArg (fun inst => @Pi.single (Fin N₂) (fun _ => ℝ) _ inst u 1) hDecN₂
  have hPiSingleC₁ : ∀ (i : Fin C₁.card),
      @Pi.single (Fin C₁.card) (fun _ => ℝ) _
        (fun a b => Classical.propDecidable (a = b)) i 1 = Pi.single i 1 :=
    fun i => congrArg (fun inst => @Pi.single (Fin C₁.card) (fun _ => ℝ) _ inst i 1) hDecC₁
  have hPairC₁ : ∀ (i j : Fin C₁.card),
      @Insert.insert (Fin C₁.card) (Finset (Fin C₁.card))
        (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) i {j} = {i, j} :=
    fun i j => congrArg (fun inst =>
      @Insert.insert (Fin C₁.card) (Finset (Fin C₁.card)) (@Finset.instInsert _ inst) i {j}) hDecC₁
  have hPairN₂ : ∀ (u v : Fin N₂),
      @Insert.insert (Fin N₂) (Finset (Fin N₂))
        (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) u {v} = {u, v} :=
    fun u v => congrArg (fun inst =>
      @Insert.insert (Fin N₂) (Finset (Fin N₂)) (@Finset.instInsert _ inst) u {v}) hDecN₂

  let uOf : Fin C₁.card → Fin N₂ := fun i => Classical.choose (hVertLiftRef i)
  let mapV : Fin K.n → Fin K'.n := fun v =>
    if hv : v ∈ C₁ then vMap (uOf (C₁.equivFin ⟨v, hv⟩)) else emb_out ⟨v, hv⟩

  have hMapV_in : ∀ (v : Fin K.n) (hv : v ∈ C₁),
      mapV v = vMap (uOf (C₁.equivFin ⟨v, hv⟩)) := by
    intro v hv; dsimp only [mapV]; simp only [hv, ↓reduceDIte]
  have hMapV_out : ∀ (v : Fin K.n) (hv : v ∉ C₁),
      mapV v = emb_out ⟨v, hv⟩ := by
    intro v hv; dsimp only [mapV]; simp only [hv, ↓reduceDIte]

  have hMapVOpt : ∀ v : Fin K.n,
      fc1tpzMapVOpt C₁ N₂ ι_surf v = some (mapV v) := by
    intro v
    dsimp only [fc1tpzMapVOpt]
    by_cases hv : v ∈ C₁
    · simp only [hv, ↓reduceDIte]
      rw [hMapV_in v hv]
      let i := C₁.equivFin ⟨v, hv⟩
      obtain ⟨hu_eq, hu_uniq⟩ := Classical.choose_spec (hVertLiftRef i)
      let pred : Fin N₂ → Bool :=
        letI := Classical.propDecidable
        fun u => decide (ι_surf (Pi.single u 1) = Pi.single i 1)
      have hpred_iff : ∀ u : Fin N₂, pred u = true ↔ ι_surf (Pi.single u 1) = Pi.single i 1 := by
        intro u
        dsimp only [pred]
        rw [@decide_eq_true_eq _ (Classical.propDecidable _), hPiSingleN₂, hPiSingleC₁]
      change ((List.finRange N₂).find? pred).map (fc1tpzVMap C₁ N₂) = some (vMap (uOf i))
      cases hfind : (List.finRange N₂).find? pred with
      | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hfind (uOf i) (List.mem_finRange (uOf i))
          exact hnone ((hpred_iff (uOf i)).mpr hu_eq)
      | some u =>
          have hu_pred : ι_surf (Pi.single u 1) = Pi.single i 1 :=
            (hpred_iff u).mp (List.find?_some hfind)
          have hu_uOf : u = uOf i := hu_uniq u hu_pred
          rw [Option.map_some, hu_uOf]
          rfl
    · simp only [hv, ↓reduceDIte]
      rw [hMapV_out v hv]
      rfl

  have hImageMapV : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      zhTetFinset (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) =
        (zhTetFinset t).image mapV := by
    intro t
    ext q
    simp [zhTetFinset]

  let inCOf (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : List (Fin C₁.card) :=
    letI := Classical.propDecidable
    (List.finRange C₁.card).filter (fun i =>
      decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))
  let outCOf (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) : List {w : Fin K.n // w ∉ C₁} :=
    letI := Classical.propDecidable
    (List.finRange K.n).filterMap (fun w =>
      if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then some ⟨w, hw.2⟩ else none)

  let emitTet (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n) :
      List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
    match inCOf t, outCOf t with
    | [], [_, _, _, _] => [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)]
    | [_], [_, _, _] => [(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2)]
    | [a, b], [x_a, x_b] =>
        let w₀ := if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_a else x_b
        let w₁ := if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_b else x_a
        let ch := fc1tpzChCan tris₂ ι_surf a b
        (List.finRange (ch.length - 1)).map (fun k =>
          let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
          let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
          (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁))
    | [i₀, i₁, i₂], [w] =>
        match tris_ori.find? (fun σ =>
          decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with
        | some σ =>
            let posOri := zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2)
            (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ =>
              if posOri then
                (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
              else
                (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1))
        | none => []
    | _, _ => []

  have hEmitEq : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
      (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t :
        List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) = emitTet t := by
    intro t
    have hIn : (letI := Classical.propDecidable
        (List.finRange C₁.card).filter (fun i =>
          decide ((C₁.equivFin.symm i).1 ∈ zhTetFinset t))) = inCOf t := rfl
    have hOut : (letI := Classical.propDecidable
        (List.finRange K.n).filterMap (fun (w : Fin K.n) =>
          if hw : w ∈ zhTetFinset t ∧ w ∉ C₁ then
            some (⟨w, hw.2⟩ : {w : Fin K.n // w ∉ C₁})
          else none)) = outCOf t := rfl
    unfold fc1tpzEmitTet
    dsimp only [emitTet]
    rw [hIn, hOut]
    rcases inCOf t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;>
      rcases outCOf t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
      try rfl
    · simp only [hMapVOpt]; rfl
    · simp only [hMapVOpt]; rfl
    · change List.map _ (List.finRange _) = List.map _ (List.finRange _)
      congr 1
      funext k
      dsimp only [vOf, emb_out, vMap]
      split_ifs <;> rfl
    · dsimp only
      have hp_eq : (letI := Classical.propDecidable
          fun σ : CombTri C₁.card =>
            decide (dTriFinset σ = ({a, b, c} : Finset (Fin C₁.card)))) =
          (fun σ : CombTri C₁.card =>
            decide (dTriFinset σ = ({a, b, c} : Finset (Fin C₁.card)))) := by
        funext σ
        rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _), decide_eq_true_eq]
        have hset : (letI := Classical.propDecidable
            ({a, b, c} : Finset (Fin C₁.card))) = {a, b, c} := by
          ext j
          simp only [@Finset.mem_insert _ (fun x y => Classical.propDecidable (x = y)),
            Finset.mem_insert, Finset.mem_singleton]
        rw [hset]
      rw [hp_eq]
      cases tris_ori.find? (fun σ =>
        decide (dTriFinset σ = ({a, b, c} : Finset (Fin C₁.card)))) with
      | none => rfl
      | some σ =>
          change List.map _ (fc1tpPatchTris σ tris₂ ι_surf) =
            List.map _ (fc1tpPatchTris σ tris₂ ι_surf)
          congr 1
          funext τ
          dsimp only [vOf, emb_out, vMap]
          split_ifs <;> rfl

  have hK'tets_eq : K'.tets = K.tets.flatMap emitTet := by
    change K.tets.flatMap (fun t =>
      (fc1tpzEmitTet C₁ tris_ori N₂ tris₂ ι_surf t :
        List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))) = K.tets.flatMap emitTet
    rw [funext hEmitEq]
    rfl

  have hinC_mem : ∀ t (i : Fin C₁.card), i ∈ inCOf t ↔ vOf i ∈ zhTetFinset t := by
    intro t i
    dsimp only [inCOf, vOf]
    rw [List.mem_filter]
    simp only [List.mem_finRange, true_and, decide_eq_true_eq]

  have hinC_nodup : ∀ t, (inCOf t).Nodup :=
    fun _ => (List.nodup_finRange _).filter _

  have hinC_lt : ∀ t, (inCOf t).Pairwise (· < ·) :=
    fun _ => (List.pairwise_lt_finRange _).filter _

  have hinC_len : ∀ t, (inCOf t).length = (zhTetFinset t ∩ C₁).card := by
    intro t
    have h_img : (inCOf t).toFinset.image vOf = zhTetFinset t ∩ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, hinC_mem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hvOf_mem i⟩
      · rintro ⟨hw_t, hw_C1⟩
        refine ⟨C₁.equivFin ⟨w, hw_C1⟩, ?_, hvOf_equivFin w hw_C1⟩
        rw [hvOf_equivFin]
        exact hw_t
    rw [← h_img, Finset.card_image_of_injective _ hvOf_inj,
        List.toFinset_card_of_nodup (hinC_nodup t)]

  have houtC_mem : ∀ t (x : {w : Fin K.n // w ∉ C₁}), x ∈ outCOf t ↔ x.1 ∈ zhTetFinset t := by
    intro t x
    dsimp only [outCOf]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨w, _, hw_eq⟩
      split_ifs at hw_eq with hw
      cases hw_eq
      exact hw.1
    · intro hx_t
      refine ⟨x.1, List.mem_finRange x.1, ?_⟩
      split_ifs with hw
      · exact congrArg some (Subtype.ext rfl)
      · exact False.elim (hw ⟨hx_t, x.2⟩)

  have houtC_nodup : ∀ t, (outCOf t).Nodup := by
    intro t
    dsimp only [outCOf]
    refine (List.nodup_finRange K.n).filterMap (fun a b x h1 h2 => ?_)
    split_ifs at h1 h2 <;> simp at h1 h2
    exact congrArg Subtype.val (h1.trans h2.symm)

  have houtC_len : ∀ t, (outCOf t).length = (zhTetFinset t \ C₁).card := by
    intro t
    have h_img : (outCOf t).toFinset.image Subtype.val = zhTetFinset t \ C₁ := by
      ext w
      simp only [Finset.mem_image, List.mem_toFinset, houtC_mem, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hx_t, rfl⟩
        exact ⟨hx_t, x.2⟩
      · rintro ⟨hw_t, hw_not⟩
        exact ⟨⟨w, hw_not⟩, hw_t, rfl⟩
    rw [← h_img, Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup (houtC_nodup t)]

  have hLenSum : ∀ t ∈ K.tets,
      (inCOf t).length + (outCOf t).length = 4 ∧ 1 ≤ (outCOf t).length := by
    intro t ht
    rw [hinC_len t, houtC_len t]
    have hsum : (zhTetFinset t ∩ C₁).card + (zhTetFinset t \ C₁).card = 4 := by
      rw [Finset.card_inter_add_card_sdiff, hCardK t ht]
    have hnot_sub : ¬ (zhTetFinset t ⊆ C₁) :=
      fun hsub => hNoSubX0 t ht (hsub.trans hC1_sub_X0)
    have hne_sdiff : (zhTetFinset t \ C₁).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
    exact ⟨hsum, hne_sdiff.card_pos⟩

  
  have hEmitBackward : ∀ t ∈ K.tets, ∀ t' ∈ emitTet t,
      ¬ (zhTetFinset t' ⊆ C'₁) ∧
      ((zhTetFinset t' ∩ C'₁).card ≤ 1 ∨
       (∃ u₀ u₁ : Fin N₂, (u₀, u₁) ∈ combDirEdges tris₂ ∧
         zhTetFinset t' ∩ C'₁ ⊆ {vMap u₀, vMap u₁}) ∨
       (∃ τ ∈ tris₂, zhTetFinset t' ∩ C'₁ = {vMap τ.1, vMap τ.2.1, vMap τ.2.2})) ∧
      ((zhTetFinset t' ∩ C'₁).Nonempty →
        (zhTetFinset t ∩ C₁).Nonempty ∧
        ∀ q ∈ zhTetFinset t', q ∉ C'₁ →
          ∃ (v : Fin K.n) (hv : v ∉ C₁), v ∈ zhTetFinset t ∧ q = emb_out ⟨v, hv⟩) := by
    intro t _ t' ht'
    dsimp only [emitTet] at ht'
    rcases hin : inCOf t with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · 
      rcases hout : outCOf t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
        simp only [hin, hout] at ht'
      · contradiction
      · contradiction
      · contradiction
      · contradiction
      · rcases List.mem_singleton.mp ht' with rfl
        have hAllOut : ∀ v ∈ zhTetFinset t, v ∉ C₁ := by
          intro v hv_t hv_C1
          have hmem : C₁.equivFin ⟨v, hv_C1⟩ ∈ inCOf t := by
            rw [hinC_mem, hvOf_equivFin]
            exact hv_t
          rw [hin] at hmem
          exact List.not_mem_nil hmem
        have hDisjC'1 : zhTetFinset (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) ∩ C'₁ = ∅ := by
          rw [hImageMapV]
          ext q
          simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨v, hv_t, rfl⟩
          rw [hMapV_out v (hAllOut v hv_t)]
          exact hEmbNotMemC'1 ⟨v, hAllOut v hv_t⟩
        refine ⟨?_, Or.inl (by rw [hDisjC'1]; simp), ?_⟩
        · intro hsub
          have ht1 : mapV t.1 ∈ zhTetFinset (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) := by
            simp [zhTetFinset]
          have ht1_t : t.1 ∈ zhTetFinset t := by simp [zhTetFinset]
          have hc1 := hsub ht1
          rw [hMapV_out t.1 (hAllOut t.1 ht1_t)] at hc1
          exact hEmbNotMemC'1 ⟨t.1, hAllOut t.1 ht1_t⟩ hc1
        · intro hne
          rw [hDisjC'1] at hne
          exact False.elim (Finset.not_nonempty_empty hne)
      · contradiction
    · 
      rcases hout : outCOf t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;>
        simp only [hin, hout] at ht'
      · contradiction
      · contradiction
      · contradiction
      · rcases List.mem_singleton.mp ht' with rfl
        have hx₀_t : x₀.1 ∈ zhTetFinset t := (houtC_mem t x₀).mp (by rw [hout]; simp)
        have ha_t : vOf a ∈ zhTetFinset t := (hinC_mem t a).mp (by rw [hin]; simp)
        have hInterSub :
            zhTetFinset (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) ∩ C'₁ ⊆
              {vMap (uOf a)} := by
          rw [hImageMapV]
          intro q hq
          rcases Finset.mem_inter.mp hq with ⟨hq_img, hq_C'1⟩
          rcases Finset.mem_image.mp hq_img with ⟨v, hv_t, rfl⟩
          by_cases hv : v ∈ C₁
          · have hmem : C₁.equivFin ⟨v, hv⟩ ∈ inCOf t := by
              rw [hinC_mem, hvOf_equivFin]
              exact hv_t
            rw [hin, List.mem_singleton] at hmem
            rw [hMapV_in v hv, hmem]
            exact Finset.mem_singleton_self _
          · exfalso
            rw [hMapV_out v hv] at hq_C'1
            exact hEmbNotMemC'1 ⟨v, hv⟩ hq_C'1
        refine ⟨?_, Or.inl (le_trans (Finset.card_le_card hInterSub) (by simp)), ?_⟩
        · intro hsub
          have hx₀_mem : mapV x₀.1 ∈
              zhTetFinset (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) := by
            rw [hImageMapV]
            exact Finset.mem_image_of_mem mapV hx₀_t
          have hc1 := hsub hx₀_mem
          rw [hMapV_out x₀.1 x₀.2] at hc1
          exact hEmbNotMemC'1 x₀ hc1
        · intro _
          refine ⟨⟨vOf a, Finset.mem_inter.mpr ⟨ha_t, hvOf_mem a⟩⟩, ?_⟩
          intro q hq_t' hq_not
          rw [hImageMapV] at hq_t'
          rcases Finset.mem_image.mp hq_t' with ⟨v, hv_t, rfl⟩
          by_cases hv : v ∈ C₁
          · exfalso
            rw [hMapV_in v hv] at hq_not
            exact hq_not (hVMapMemC'1 _)
          · exact ⟨v, hv, hv_t, hMapV_out v hv⟩
      · contradiction
    · 
      rcases hout : outCOf t with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
        simp only [hin, hout] at ht'
      · contradiction
      · contradiction
      · rw [List.mem_map] at ht'
        rcases ht' with ⟨k, _, rfl⟩
        let w₀ := if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_a else x_b
        let w₁ := if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_b else x_a
        let ch := fc1tpzChCan tris₂ ι_surf a b
        have hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
        let u₁ := ch[k.val + 1]'hk1
        have hx_a_t : x_a.1 ∈ zhTetFinset t := (houtC_mem t x_a).mp (by rw [hout]; simp)
        have hx_b_t : x_b.1 ∈ zhTetFinset t := (houtC_mem t x_b).mp (by rw [hout]; simp)
        have hw₀_t : w₀.1 ∈ zhTetFinset t := by dsimp only [w₀]; split_ifs <;> assumption
        have hw₁_t : w₁.1 ∈ zhTetFinset t := by dsimp only [w₁]; split_ifs <;> assumption
        have ha_t : vOf a ∈ zhTetFinset t := (hinC_mem t a).mp (by rw [hin]; simp)
        have hDirEdge : (u₀, u₁) ∈ combDirEdges tris₂ := by
          dsimp only [u₀, u₁]
          have hch_eq : ch = fc1tpzChCan tris₂ ι_surf a b := rfl
          dsimp only [fc1tpzChCan] at hch_eq
          split_ifs at hch_eq with h_ex
          · have hspec := (Classical.choose_spec h_ex).2.2.2.2.1 k.val
              (by simpa only [← hch_eq] using hk1)
            simpa only [← hch_eq] using hspec.2
          · exfalso
            rw [hch_eq] at hk1
            exact Nat.not_lt_zero _ hk1
        refine ⟨?_, Or.inr (Or.inl ⟨u₀, u₁, hDirEdge, ?_⟩), ?_⟩
        · intro hsub
          have hm : emb_out w₀ ∈
              zhTetFinset (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁) := by
            simp [zhTetFinset]
          exact hEmbNotMemC'1 w₀ (hsub hm)
        · intro q hq
          rcases Finset.mem_inter.mp hq with ⟨hq_t', hq_C'1⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq_t'
          rcases hq_t' with rfl | rfl | rfl | rfl
          · exact False.elim (hEmbNotMemC'1 w₀ hq_C'1)
          · exact False.elim (hEmbNotMemC'1 w₁ hq_C'1)
          · simp only [Finset.mem_insert, Finset.mem_singleton]; left; rfl
          · simp only [Finset.mem_insert, Finset.mem_singleton]; right; rfl
        · intro _
          refine ⟨⟨vOf a, Finset.mem_inter.mpr ⟨ha_t, hvOf_mem a⟩⟩, ?_⟩
          intro q hq_t' hq_not
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq_t'
          rcases hq_t' with rfl | rfl | rfl | rfl
          · exact ⟨w₀.1, w₀.2, hw₀_t, rfl⟩
          · exact ⟨w₁.1, w₁.2, hw₁_t, rfl⟩
          · exact False.elim (hq_not (hVMapMemC'1 u₀))
          · exact False.elim (hq_not (hVMapMemC'1 u₁))
      · contradiction
    · 
      rcases hout : outCOf t with _ | ⟨w, _ | _⟩ <;>
        simp only [hin, hout] at ht'
      · contradiction
      · cases hfind : tris_ori.find? (fun σ =>
            decide (dTriFinset σ = ({a, b, c} : Finset (Fin C₁.card)))) with
        | none =>
            rw [hfind] at ht'
            contradiction
        | some σ =>
            rw [hfind, List.mem_map] at ht'
            rcases ht' with ⟨τ, hτ_patch, hτ_eq⟩
            have hτ_mem : τ ∈ tris₂ := (List.mem_filter.mp hτ_patch).1
            have hw_t : w.1 ∈ zhTetFinset t := (houtC_mem t w).mp (by rw [hout]; simp)
            have ha_t : vOf a ∈ zhTetFinset t := (hinC_mem t a).mp (by rw [hin]; simp)
            have hTetSet : zhTetFinset t' =
                {emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
              rw [← hτ_eq]
              split_ifs <;>
                (ext q; simp [zhTetFinset, or_comm])
            refine ⟨?_, Or.inr (Or.inr ⟨τ, hτ_mem, ?_⟩), ?_⟩
            · intro hsub
              have hm : emb_out w ∈ zhTetFinset t' := by rw [hTetSet]; simp
              exact hEmbNotMemC'1 w (hsub hm)
            · ext q
              rw [hTetSet]
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hq_C'1⟩
                · exact False.elim (hEmbNotMemC'1 w hq_C'1)
                · left; rfl
                · right; left; rfl
                · right; right; rfl
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), hVMapMemC'1 τ.1⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hVMapMemC'1 τ.2.1⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hVMapMemC'1 τ.2.2⟩
            · intro _
              refine ⟨⟨vOf a, Finset.mem_inter.mpr ⟨ha_t, hvOf_mem a⟩⟩, ?_⟩
              intro q hq_t' hq_not
              rw [hTetSet] at hq_t'
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_t'
              rcases hq_t' with rfl | rfl | rfl | rfl
              · exact ⟨w.1, w.2, hw_t, rfl⟩
              · exact False.elim (hq_not (hVMapMemC'1 τ.1))
              · exact False.elim (hq_not (hVMapMemC'1 τ.2.1))
              · exact False.elim (hq_not (hVMapMemC'1 τ.2.2))
      · contradiction
    · 
      simp only [hin] at ht'
      contradiction

  have hc1 : ∀ t' ∈ K'.tets, ¬ (zhTetFinset t' ⊆ C'₁) := by
    intro t' ht'
    rw [hK'tets_eq, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_emit⟩
    exact (hEmitBackward t ht t' ht'_emit).1

  have hc2 : ∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₁ →
      (∃ t' ∈ K'.tets, e ⊆ zhTetFinset t') →
      ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
    rintro e he_card he_C'1 ⟨t', ht', he_t'⟩
    rw [hK'tets_eq, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_emit⟩
    have he_inter : e ⊆ zhTetFinset t' ∩ C'₁ := Finset.subset_inter he_t' he_C'1
    have h2_le : 2 ≤ (zhTetFinset t' ∩ C'₁).card :=
      he_card ▸ Finset.card_le_card he_inter
    rcases (hEmitBackward t ht t' ht'_emit).2.1 with hle1 | ⟨u₀, u₁, hdir, hsub2⟩ | ⟨τ, hτ, heq3⟩
    · omega
    · simp only [combDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hdir
      rcases hdir with ⟨τ, hτ, hpair | hpair | hpair⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨τ, hτ, he_inter.trans (hsub2.trans (by intro q hq; simp at hq ⊢; tauto))⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨τ, hτ, he_inter.trans (hsub2.trans (by intro q hq; simp at hq ⊢; tauto))⟩
      · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨τ, hτ, he_inter.trans (hsub2.trans (by intro q hq; simp at hq ⊢; tauto))⟩
    · exact ⟨τ, hτ, heq3 ▸ he_inter⟩

  have hc3 : ∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₁ →
      (∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') →
      ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
    rintro f hf_card hf_C'1 ⟨t', ht', hf_t'⟩
    rw [hK'tets_eq, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_emit⟩
    have hf_inter : f ⊆ zhTetFinset t' ∩ C'₁ := Finset.subset_inter hf_t' hf_C'1
    have h3_le : 3 ≤ (zhTetFinset t' ∩ C'₁).card :=
      hf_card ▸ Finset.card_le_card hf_inter
    rcases (hEmitBackward t ht t' ht'_emit).2.1 with hle1 | ⟨u₀, u₁, _, hsub2⟩ | ⟨τ, hτ, heq3⟩
    · omega
    · exfalso
      have hcard2 : ({vMap u₀, vMap u₁} : Finset (Fin K'.n)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      have := le_trans h3_le (le_trans (Finset.card_le_card hsub2) hcard2)
      omega
    · refine ⟨τ, hτ, Finset.eq_of_subset_of_card_le (heq3 ▸ hf_inter) ?_⟩
      rw [hf_card]
      calc ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)).card
          ≤ ({vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({vMap τ.2.2} : Finset (Fin K'.n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp

  have hc5 : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₁).Nonempty →
      ∀ v ∈ zhTetFinset t', ∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v ∉ f' := by
    intro t' ht' hne' v hv_t' f' hf'_bdry hv_f'
    rw [hK'tets_eq, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_emit⟩
    obtain ⟨f, hf_disj, hf_bdry, rfl⟩ := (hBdryFaceK' f').mp hf'_bdry
    rcases Finset.mem_image.mp hv_f' with ⟨w_sub, _, hw_eq⟩
    change emb_out ⟨w_sub.1, hf_disj w_sub.1 w_sub.2⟩ = v at hw_eq
    have hv_not_C'1 : v ∉ C'₁ := hw_eq ▸ hEmbNotMemC'1 ⟨w_sub.1, hf_disj w_sub.1 w_sub.2⟩
    obtain ⟨hne_C1, hOutLift⟩ := (hEmitBackward t ht t' ht'_emit).2.2 hne'
    obtain ⟨v₀, hv₀, hv₀_t, hv_eq₀⟩ := hOutLift v hv_t' hv_not_C'1
    have hw_eq_v₀ : w_sub.1 = v₀ :=
      congrArg Subtype.val (hInjEmbOut (hw_eq.trans hv_eq₀))
    have hne_X0 : (zhTetFinset t ∩ X₀).Nonempty :=
      hne_C1.mono (Finset.inter_subset_inter_left hC1_sub_X0)
    exact (hStarX0 t ht hne_X0).2 w_sub.1 (hw_eq_v₀.symm ▸ hv₀_t) f hf_bdry w_sub.2

  have hc8 : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ C'₁).Nonempty →
      ¬ ((∃ u ∈ zhTetFinset t', σ'_side u = -1) ∧
         (∃ w ∈ zhTetFinset t', σ'_side w = 1)) := by
    rintro t' ht' hne' ⟨⟨u', hu'_t', hu'_neg⟩, ⟨w', hw'_t', hw'_pos⟩⟩
    rw [hK'tets_eq, List.mem_flatMap] at ht'
    rcases ht' with ⟨t, ht, ht'_emit⟩
    have hu'_not : u' ∉ C'₁ := fun hc => by rw [(hSigZero u').mpr hc] at hu'_neg; omega
    have hw'_not : w' ∉ C'₁ := fun hc => by rw [(hSigZero w').mpr hc] at hw'_pos; omega
    obtain ⟨hne_C1, hOutLift⟩ := (hEmitBackward t ht t' ht'_emit).2.2 hne'
    obtain ⟨u₀, hu₀, hu₀_t, rfl⟩ := hOutLift u' hu'_t' hu'_not
    obtain ⟨w₀, hw₀, hw₀_t, rfl⟩ := hOutLift w' hw'_t' hw'_not
    rw [hSigEmb_star ⟨u₀, hu₀⟩ ⟨t, ht, hu₀_t, hne_C1⟩] at hu'_neg
    rw [hSigEmb_star ⟨w₀, hw₀⟩ ⟨t, ht, hw₀_t, hne_C1⟩] at hw'_pos
    have hne_X0 : (zhTetFinset t ∩ X₀).Nonempty :=
      hne_C1.mono (Finset.inter_subset_inter_left hC1_sub_X0)
    exact hSigNoMixK t ht hne_X0 ⟨⟨u₀, hu₀_t, hu'_neg⟩, ⟨w₀, hw₀_t, hw'_pos⟩⟩

  
  have hc4 : ∀ τ ∈ tris₂,
      let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
      (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧
        ∀ w ∈ zhTetFinset t_neg \ f, σ'_side w = -1) ∧
      (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧
        (∀ w ∈ zhTetFinset t_pos \ f, σ'_side w = 1) ∧
        zhTetHasOrientedFace t_pos (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2) = true) := by
    intro τ hτ
    dsimp only
    let f : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
    obtain ⟨σ, ⟨hσ_mem, hτ_patch⟩, _⟩ := hPatchOwner τ hτ
    let f_σ : Finset (Fin K.n) := {vOf σ.1, vOf σ.2.1, vOf σ.2.2}
    obtain ⟨hne12, hne23, hne31⟩ := hOri1.2.2.2.1 σ hσ_mem
    have hfσ_card : f_σ.card = 3 := by
      refine Finset.card_eq_three.mpr ⟨vOf σ.1, vOf σ.2.1, vOf σ.2.2,
        fun h => hne12 (hvOf_inj h),
        fun h => hne31 (hvOf_inj h).symm,
        fun h => hne23 (hvOf_inj h), rfl⟩
    have hfσ_F1 : f_σ ∈ F₁ := (hF1_iff f_σ).mpr ⟨σ, hσ_mem, rfl⟩
    have hfσ_surf : f_σ ∈ fc1SurfTris K X₀ := (List.mem_filter.mp hfσ_F1).1
    obtain ⟨t_pos_K, ht_pos_K, hf_pos_sub, h_pos_sgn, h_pos_ori⟩ := hPosTets1 σ hσ_mem
    obtain ⟨t_neg_K, ht_neg_K, hf_neg_sub, h_neg_sgn⟩ := (hSidesK f_σ hfσ_surf).1

    have hUnfold31 : ∀ (t_K : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (ε : ℤ),
        t_K ∈ K.tets → ε ≠ 0 → f_σ ⊆ zhTetFinset t_K →
        (∀ u ∈ zhTetFinset t_K \ f_σ, σ_side u = ε) →
        ∃ (w₀ : Fin K.n) (hw₀ : w₀ ∉ C₁),
          σ'_side (emb_out ⟨w₀, hw₀⟩) = ε ∧
          emitTet t_K =
            (fc1tpPatchTris σ tris₂ ι_surf).map (fun τ' =>
              if zhTetHasOrientedFace t_K (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then
                (emb_out ⟨w₀, hw₀⟩, vMap τ'.1, vMap τ'.2.1, vMap τ'.2.2)
              else
                (emb_out ⟨w₀, hw₀⟩, vMap τ'.1, vMap τ'.2.2, vMap τ'.2.1)) := by
      intro t_K ε ht_K hε_ne hf_sub h_sgn
      have hsdiff_card : (zhTetFinset t_K \ f_σ).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hf_sub
        rw [hCardK t_K ht_K, hfσ_card] at hadd
        omega
      obtain ⟨w₀, hw₀_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw₀_mem_sdiff : w₀ ∈ zhTetFinset t_K \ f_σ := by
        rw [hw₀_sdiff]; exact Finset.mem_singleton_self w₀
      have hw₀_t : w₀ ∈ zhTetFinset t_K := (Finset.mem_sdiff.mp hw₀_mem_sdiff).1
      have hw₀_sgn : σ_side w₀ = ε := h_sgn w₀ hw₀_mem_sdiff
      have hw₀_not_X0 : w₀ ∉ X₀ := by
        intro hw_X0
        have h0 := (hSigZeroK w₀).mpr hw_X0
        exact hε_ne (hw₀_sgn.symm.trans h0)
      have hw₀_not_C1 : w₀ ∉ C₁ := fun hc => hw₀_not_X0 (hC1_sub_X0 hc)
      have hTetEq : zhTetFinset t_K = insert w₀ f_σ := by
        ext u
        simp only [Finset.mem_insert]
        constructor
        · intro hu
          by_cases huf : u ∈ f_σ
          · exact Or.inr huf
          · have hus : u ∈ zhTetFinset t_K \ f_σ := Finset.mem_sdiff.mpr ⟨hu, huf⟩
            rw [hw₀_sdiff, Finset.mem_singleton] at hus
            exact Or.inl hus
        · rintro (rfl | huf)
          · exact hw₀_t
          · exact hf_sub huf
      have hInterEq : zhTetFinset t_K ∩ C₁ = f_σ := by
        ext u
        rw [hTetEq]
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | huf, hu_C1⟩
          · exact False.elim (hw₀_not_C1 hu_C1)
          · exact huf
        · intro huf
          refine ⟨Or.inr huf, ?_⟩
          simp only [f_σ, Finset.mem_insert, Finset.mem_singleton] at huf
          rcases huf with rfl | rfl | rfl <;> exact hvOf_mem _
      have hSdiffEq : zhTetFinset t_K \ C₁ = {w₀} := by
        ext u
        rw [hTetEq]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | huf, hu_not⟩
          · rfl
          · exfalso
            simp only [f_σ, Finset.mem_insert, Finset.mem_singleton] at huf
            rcases huf with rfl | rfl | rfl <;> exact hu_not (hvOf_mem _)
        · rintro rfl
          exact ⟨Or.inl rfl, hw₀_not_C1⟩
      have hin_len : (inCOf t_K).length = 3 := by
        rw [hinC_len t_K, hInterEq, hfσ_card]
      have hout_len : (outCOf t_K).length = 1 := by
        rw [houtC_len t_K, hSdiffEq, Finset.card_singleton]
      rcases hin : inCOf t_K with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
      · rw [hin] at hin_len; simp at hin_len
      · rw [hin] at hin_len; simp at hin_len
      · rw [hin] at hin_len; simp at hin_len
      · rcases hout : outCOf t_K with _ | ⟨w_sub, _ | _⟩
        · rw [hout] at hout_len; simp at hout_len
        · have hw_sub_eq : w_sub = ⟨w₀, hw₀_not_C1⟩ := by
            have hm : (⟨w₀, hw₀_not_C1⟩ : {w : Fin K.n // w ∉ C₁}) ∈ outCOf t_K :=
              (houtC_mem t_K _).mpr hw₀_t
            rw [hout, List.mem_singleton] at hm
            exact hm.symm
          have hdTri_eq : dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
            ext j
            have hj_in : j ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) ↔ j ∈ inCOf t_K := by
              rw [hin]; simp
            rw [hj_in, hinC_mem t_K, hTetEq]
            simp only [dTriFinset, f_σ, Finset.mem_insert, Finset.mem_singleton, hvOf_inj.eq_iff]
            constructor
            · intro hj
              exact Or.inr hj
            · rintro (hjw | hj)
              · exact False.elim (hw₀_not_C1 (hjw ▸ hvOf_mem j))
              · exact hj
          have hfind_eq : tris_ori.find? (fun σ' =>
              decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) = some σ := by
            let p_tri : CombTri C₁.card → Bool :=
              fun σ' => decide (dTriFinset σ' = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))
            change tris_ori.find? p_tri = some σ
            cases hfind : tris_ori.find? p_tri with
            | none =>
                exfalso
                exact List.find?_eq_none.mp hfind σ hσ_mem (decide_eq_true hdTri_eq)
            | some σ' =>
                have hσ'_mem : σ' ∈ tris_ori := List.mem_of_find?_eq_some hfind
                have h_some : p_tri σ' = true := List.find?_some hfind
                have hσ'_set : dTriFinset σ' = {i₀, i₁, i₂} :=
                  of_decide_eq_true h_some
                have hMapInjOn : ∀ (l : List (CombTri C₁.card)), (l.map dTriFinset).Nodup →
                    ∀ x ∈ l, ∀ y ∈ l, dTriFinset x = dTriFinset y → x = y := by
                  intro l hl
                  induction l with
                  | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
                  | cons hd tl ih =>
                      rw [List.map_cons, List.nodup_cons] at hl
                      intro x hx y hy hxy
                      rcases List.mem_cons.mp hx with rfl | hx_tl <;>
                        rcases List.mem_cons.mp hy with rfl | hy_tl
                      · rfl
                      · exact False.elim (hl.1 (hxy ▸ List.mem_map_of_mem hy_tl))
                      · exact False.elim (hl.1 (hxy.symm ▸ List.mem_map_of_mem hx_tl))
                      · exact ih hl.2 x hx_tl y hy_tl hxy
                have hσ'_eq : σ' = σ :=
                  hMapInjOn tris_ori hNodup1 σ' hσ'_mem σ hσ_mem
                    (hσ'_set.trans hdTri_eq.symm)
                exact congrArg some hσ'_eq
          have hne_C1 : (zhTetFinset t_K ∩ C₁).Nonempty := by
            rw [hInterEq]
            exact ⟨vOf σ.1, by simp [f_σ]⟩
          have hσ'_w₀ : σ'_side (emb_out ⟨w₀, hw₀_not_C1⟩) = ε := by
            rw [hSigEmb_star ⟨w₀, hw₀_not_C1⟩ ⟨t_K, ht_K, hw₀_t, hne_C1⟩]
            exact hw₀_sgn
          refine ⟨w₀, hw₀_not_C1, hσ'_w₀, ?_⟩
          dsimp only [emitTet]
          rw [hin, hout]
          dsimp only
          rw [hw_sub_eq, hfind_eq]
        · rw [hout] at hout_len; simp at hout_len
      · rw [hin] at hin_len; simp at hin_len

    obtain ⟨w_neg, hw_neg, hσ'_neg, hEmit_neg⟩ :=
      hUnfold31 t_neg_K (-1) ht_neg_K (by omega) hf_neg_sub h_neg_sgn
    obtain ⟨w_pos, hw_pos, hσ'_pos, hEmit_pos⟩ :=
      hUnfold31 t_pos_K 1 ht_pos_K (by omega) hf_pos_sub h_pos_sgn

    refine ⟨?_, ?_⟩
    · 
      let t_neg :=
        if zhTetHasOrientedFace t_neg_K (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then
          (emb_out ⟨w_neg, hw_neg⟩, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        else
          (emb_out ⟨w_neg, hw_neg⟩, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have ht_neg_mem : t_neg ∈ K'.tets := by
        rw [hK'tets_eq, List.mem_flatMap]
        refine ⟨t_neg_K, ht_neg_K, ?_⟩
        rw [hEmit_neg]
        exact List.mem_map_of_mem hτ_patch
      have ht_neg_set : zhTetFinset t_neg = insert (emb_out ⟨w_neg, hw_neg⟩) f := by
        dsimp only [t_neg, f]
        split_ifs <;> (ext q; simp [zhTetFinset, or_comm, or_assoc])
      refine ⟨t_neg, ht_neg_mem, ?_, ?_⟩
      · rw [ht_neg_set]
        exact Finset.subset_insert _ _
      · intro q hq
        rw [ht_neg_set] at hq
        rcases Finset.mem_sdiff.mp hq with ⟨hq_ins, hq_not_f⟩
        rcases Finset.mem_insert.mp hq_ins with rfl | hq_f
        · exact hσ'_neg
        · exact False.elim (hq_not_f hq_f)
    · 
      let t_pos := (emb_out ⟨w_pos, hw_pos⟩, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
      have ht_pos_mem : t_pos ∈ K'.tets := by
        rw [hK'tets_eq, List.mem_flatMap]
        refine ⟨t_pos_K, ht_pos_K, ?_⟩
        rw [hEmit_pos]
        have hmap := List.mem_map_of_mem
          (f := fun τ' =>
            if zhTetHasOrientedFace t_pos_K (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then
              (emb_out ⟨w_pos, hw_pos⟩, vMap τ'.1, vMap τ'.2.1, vMap τ'.2.2)
            else
              (emb_out ⟨w_pos, hw_pos⟩, vMap τ'.1, vMap τ'.2.2, vMap τ'.2.1))
          hτ_patch
        have h_pos_ori' : zhTetHasOrientedFace t_pos_K (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) = true :=
          h_pos_ori
        dsimp only [t_pos]
        simpa only [h_pos_ori', ↓reduceIte] using hmap
      have ht_pos_set : zhTetFinset t_pos = insert (emb_out ⟨w_pos, hw_pos⟩) f := by
        ext q; simp [t_pos, f, zhTetFinset]
      refine ⟨t_pos, ht_pos_mem, ?_, ?_, ?_⟩
      · rw [ht_pos_set]
        exact Finset.subset_insert _ _
      · intro q hq
        rw [ht_pos_set] at hq
        rcases Finset.mem_sdiff.mp hq with ⟨hq_ins, hq_not_f⟩
        rcases Finset.mem_insert.mp hq_ins with rfl | hq_f
        · exact hσ'_pos
        · exact False.elim (hq_not_f hq_f)
      · simp [t_pos, zhTetHasOrientedFace, zhEvenCycle3]

  
  have hBdryFaceDisjC1 : ∀ f : Finset (Fin K.n), K.isBdryFace f → ∀ v ∈ f, v ∉ C₁ := by
    intro f hf_bdry v hv_f hv_C1
    rcases hf_bdry with ⟨hf_card, hlen1⟩
    cases hfl : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
        rw [hfl] at hlen1
        contradiction
    | cons t rest =>
        have ht_flt : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht, hf_sub_dec⟩ := List.mem_filter.mp ht_flt
        have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
        have hne_X0 : (zhTetFinset t ∩ X₀).Nonempty :=
          ⟨v, Finset.mem_inter.mpr ⟨hf_sub hv_f, hC1_sub_X0 hv_C1⟩⟩
        exact (hStarX0 t ht hne_X0).2 v (hf_sub hv_f) f ⟨hf_card, hlen1⟩ hv_f

  let mkBdrySec (f : Finset (Fin K.n)) (hf_disj : ∀ v ∈ f, v ∉ C₁) :
      (Fin K.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) :=
    { toFun := fun y => ∑ v : {w : Fin K.n // w ∈ f},
        y v.1 • Pi.single (emb_out ⟨v.1, hf_disj v.1 v.2⟩) (1 : ℝ)
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

  have hSimplexLift : ∀ (f : Finset (Fin K.n)) (hf_disj : ∀ v ∈ f, v ∉ C₁),
      let f' : Finset (Fin K'.n) :=
        f.attach.image (fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩)
      let L_f := mkBdrySec f hf_disj
      (∀ y ∈ zhSimplexCarrier K.n f,
        L_f y ∈ zhSimplexCarrier K'.n f' ∧ π (L_f y) = y) ∧
      (∀ z ∈ zhSimplexCarrier K'.n f', π z ∈ zhSimplexCarrier K.n f) ∧
      π '' zhSimplexCarrier K'.n f' = zhSimplexCarrier K.n f := by
    intro f hf_disj
    dsimp only
    let g : {w : Fin K.n // w ∈ f} → Fin K'.n := fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩
    let f' : Finset (Fin K'.n) := f.attach.image g
    let L_f := mkBdrySec f hf_disj
    have hg_inj : Function.Injective g := by
      intro v₁ v₂ h
      have hv_eq : v₁.1 = v₂.1 := Subtype.mk.inj (hInjEmbOut h)
      exact Subtype.ext hv_eq
    have hPiSingle_g : ∀ v : {w : Fin K.n // w ∈ f},
        π (Pi.single (g v) 1) = Pi.single v.1 1 :=
      fun v => hPiEmbSingle ⟨v.1, hf_disj v.1 v.2⟩
    have hSumSingleK' : ∀ q₀ : Fin K'.n, (∑ q : Fin K'.n, Pi.single q₀ (1 : ℝ) q) = 1 := by
      intro q₀
      rw [Finset.sum_eq_single q₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    have hSumSingleK : ∀ i₀ : Fin K.n, (∑ i : Fin K.n, Pi.single i₀ (1 : ℝ) i) = 1 := by
      intro i₀
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    have hBackward : ∀ y ∈ zhSimplexCarrier K.n f,
        L_f y ∈ zhSimplexCarrier K'.n f' ∧ π (L_f y) = y := by
      rintro y ⟨hy_nn, hy_sum, hy_supp⟩
      have hy_sub_sum : ∑ v : {w : Fin K.n // w ∈ f}, y v.1 = 1 := by
        have hatt : ∑ v : {w : Fin K.n // w ∈ f}, y v.1 = ∑ w ∈ f, y w := by
          simpa using Finset.sum_attach f y
        rw [hatt, ← hy_sum]
        exact Finset.sum_subset (Finset.subset_univ f) (fun w _ hw => hy_supp w hw)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro q
        change 0 ≤ (∑ v : {w : Fin K.n // w ∈ f}, y v.1 • Pi.single (g v) (1 : ℝ)) q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg (fun v _ => mul_nonneg (hy_nn v.1) ?_)
        by_cases hq : q = g v <;> simp [hq]
      · change (∑ q : Fin K'.n,
            (∑ v : {w : Fin K.n // w ∈ f}, y v.1 • Pi.single (g v) (1 : ℝ)) q) = 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hSumSingleK', mul_one]
        exact hy_sub_sum
      · intro q hq_not
        change (∑ v : {w : Fin K.n // w ∈ f}, y v.1 • Pi.single (g v) (1 : ℝ)) q = 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        have hne : q ≠ g v :=
          fun heq => hq_not (heq ▸ Finset.mem_image_of_mem g (Finset.mem_attach f v))
        simp [hne]
      · change π (∑ v : {w : Fin K.n // w ∈ f}, y v.1 • Pi.single (g v) (1 : ℝ)) = y
        rw [map_sum]
        simp_rw [map_smul, hPiSingle_g]
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i ∈ f
        · rw [Finset.sum_eq_single (⟨i, hi⟩ : {w : Fin K.n // w ∈ f})]
          · simp
          · intro b _ hb
            have hne : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
            simp [hne]
          · intro h_abs
            exact False.elim (h_abs (Finset.mem_univ _))
        · rw [hy_supp i hi]
          refine Finset.sum_eq_zero (fun b _ => ?_)
          have hne : i ≠ b.1 := fun h => hi (h ▸ b.2)
          simp [hne]
    have hForward : ∀ z ∈ zhSimplexCarrier K'.n f', π z ∈ zhSimplexCarrier K.n f := by
      rintro z ⟨hz_nn, hz_sum, hz_supp⟩
      have hz_decomp : z = ∑ v ∈ f.attach, z (g v) • Pi.single (g v) (1 : ℝ) := by
        ext q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hq : q ∈ f'
        · rcases Finset.mem_image.mp hq with ⟨v₀, hv₀, rfl⟩
          rw [Finset.sum_eq_single v₀]
          · simp
          · intro b _ hb
            have hne : g v₀ ≠ g b := fun h => hb (hg_inj h).symm
            simp [hne]
          · intro h_abs
            exact False.elim (h_abs hv₀)
        · rw [hz_supp q hq]
          symm
          refine Finset.sum_eq_zero (fun b hb => ?_)
          have hne : q ≠ g b := fun h => hq (h ▸ Finset.mem_image_of_mem g hb)
          simp [hne]
      have hπz_eq : π z = ∑ v ∈ f.attach, z (g v) • Pi.single v.1 (1 : ℝ) := by
        conv_lhs => rw [hz_decomp]
        rw [map_sum]
        simp_rw [map_smul, hPiSingle_g]
      have hz_sub_sum : ∑ v ∈ f.attach, z (g v) = 1 := by
        have himg : ∑ q ∈ f', z q = ∑ v ∈ f.attach, z (g v) :=
          Finset.sum_image (fun v₁ _ v₂ _ h => hg_inj h)
        rw [← himg, ← hz_sum]
        exact Finset.sum_subset (Finset.subset_univ f') (fun q _ hq => hz_supp q hq)
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hπz_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg (fun v _ => mul_nonneg (hz_nn (g v)) ?_)
        by_cases hi : i = v.1 <;> simp [hi]
      · rw [hπz_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hSumSingleK, mul_one]
        exact hz_sub_sum
      · intro i hi
        rw [hπz_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        have hne : i ≠ v.1 := fun h => hi (h ▸ v.2)
        simp [hne]
    refine ⟨hBackward, hForward, ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hForward z hz
    · intro hy
      exact ⟨L_f y, (hBackward y hy).1, (hBackward y hy).2⟩

  have hc9 : ι_K' '' K'.bdryCarrier = ι_K '' K.bdryCarrier := by
    have hPiBdry : π '' K'.bdryCarrier = K.bdryCarrier := by
      ext y
      constructor
      · rintro ⟨z, ⟨f', hf'_bdry, hz⟩, rfl⟩
        obtain ⟨f, hf_disj, hf_bdry, rfl⟩ := (hBdryFaceK' f').mp hf'_bdry
        exact ⟨f, hf_bdry, (hSimplexLift f hf_disj).2.1 z hz⟩
      · rintro ⟨f, hf_bdry, hy⟩
        have hf_disj := hBdryFaceDisjC1 f hf_bdry
        let f' : Finset (Fin K'.n) :=
          f.attach.image (fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩)
        have hf'_bdry : K'.isBdryFace f' :=
          (hBdryFaceK' f').mpr ⟨f, hf_disj, hf_bdry, rfl⟩
        obtain ⟨hL_mem, hL_eq⟩ := (hSimplexLift f hf_disj).1 y hy
        exact ⟨mkBdrySec f hf_disj y, ⟨f', hf'_bdry, hL_mem⟩, hL_eq⟩
    change (ι_K ∘ π) '' K'.bdryCarrier = ι_K '' K.bdryCarrier
    rw [Set.image_comp, hPiBdry]

  have hc10 : ∃ f_minus_K' : Finset (Fin K'.n),
      K'.isBdryFace f_minus_K' ∧
      zhSimplexCarrier K'.n f_minus_K' ⊆ K'.bdryCarrier ∧
      ι_K' '' zhSimplexCarrier K'.n f_minus_K' =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
      ∃ A_mK' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_mK' u ∈ zhSimplexCarrier K'.n f_minus_K' ∧
          ι_K' (A_mK' u) = zhStdTetEmbed W₁₁.n t₀ u := by
    have hf_disj := hBdryFaceDisjC1 f_minus_K hfK_bdry
    let f_minus_K' : Finset (Fin K'.n) :=
      f_minus_K.attach.image (fun v => emb_out ⟨v.1, hf_disj v.1 v.2⟩)
    have hf'_bdry : K'.isBdryFace f_minus_K' :=
      (hBdryFaceK' f_minus_K').mpr ⟨f_minus_K, hf_disj, hfK_bdry, rfl⟩
    obtain ⟨hSec_f, _, hImg_f⟩ := hSimplexLift f_minus_K hf_disj
    obtain ⟨A_mK, hA_mK⟩ := hAmK_ex
    refine ⟨f_minus_K', hf'_bdry, fun z hz => ⟨f_minus_K', hf'_bdry, hz⟩, ?_,
      (mkBdrySec f_minus_K hf_disj).toAffineMap.comp A_mK, ?_⟩
    · change (ι_K ∘ π) '' zhSimplexCarrier K'.n f_minus_K' = _
      rw [Set.image_comp, hImg_f, hfK_img]
    · intro u hu
      obtain ⟨hu_mem, hu_eq⟩ := hA_mK u hu
      obtain ⟨hL_mem, hL_eq⟩ := hSec_f (A_mK u) hu_mem
      exact ⟨hL_mem, (congrArg ι_K hL_eq).trans hu_eq⟩

  
  have hEmitForward2 : ∀ t ∈ K.tets, (inCOf t).length = 2 →
      ∃ (u₀ : Fin N₂) (t'_0 : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t'_0 ∈ K'.tets ∧
        vMap u₀ ∈ zhTetFinset t'_0 ∧
        ∀ (w : Fin K.n) (hw : w ∉ C₁), w ∈ zhTetFinset t →
          emb_out ⟨w, hw⟩ ∈ zhTetFinset t'_0 := by
    intro t ht hin_len
    have hout_len : (outCOf t).length = 2 := by
      have hsum := (hLenSum t ht).1
      omega
    rcases hin : inCOf t with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rw [hin] at hin_len; simp at hin_len
    · rw [hin] at hin_len; simp at hin_len
    · rcases hout : outCOf t with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩
      · rw [hout] at hout_len; simp at hout_len
      · rw [hout] at hout_len; simp at hout_len
      · have hab_lt : a < b := by
          have hpw := hinC_lt t
          rw [hin] at hpw
          exact (List.pairwise_cons.mp hpw).1 b (List.mem_singleton.mpr rfl)
        have hab_ne : a ≠ b := ne_of_lt hab_lt
        have hvab_ne : vOf a ≠ vOf b := fun h => hab_ne (hvOf_inj h)
        have hva_t : vOf a ∈ zhTetFinset t := (hinC_mem t a).mp (by rw [hin]; simp)
        have hvb_t : vOf b ∈ zhTetFinset t := (hinC_mem t b).mp (by rw [hin]; simp)
        let e_ab : Finset (Fin K.n) := {vOf a, vOf b}
        have he_card : e_ab.card = 2 := Finset.card_pair hvab_ne
        have he_C1 : e_ab ⊆ C₁ := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hvOf_mem a
          · rw [Finset.mem_singleton.mp hv']; exact hvOf_mem b
        have he_t : e_ab ⊆ zhTetFinset t := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hva_t
          · rw [Finset.mem_singleton.mp hv']; exact hvb_t
        have he_surf : e_ab ∈ surf2Edges K.n F₁ := hFullE1 e_ab he_card he_C1 ⟨t, ht, he_t⟩
        rcases (Finset.mem_filter.mp he_surf).2.2 with ⟨f_e, hf_e_F1, he_sub_fe⟩
        obtain ⟨σ, hσ_mem, rfl⟩ := (hF1_iff f_e).mp hf_e_F1
        have ha_σ : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
          have hm := he_sub_fe (Finset.mem_insert_self (vOf a) _)
          dsimp only [vOf] at hm
          simpa only [Finset.mem_insert, Finset.mem_singleton, hvOf_eq_iff] using hm
        have hb_σ : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
          have hm := he_sub_fe (Finset.mem_insert_of_mem (Finset.mem_singleton_self (vOf b)))
          dsimp only [vOf] at hm
          simpa only [Finset.mem_insert, Finset.mem_singleton, hvOf_eq_iff] using hm
        have hab_dir : (a, b) ∈ combDirEdges tris_ori := by
          have hSym := hOri1.2.2.2.2.2.1
          have h12 : (σ.1, σ.2.1) ∈ combDirEdges tris_ori :=
            List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
          have h23 : (σ.2.1, σ.2.2) ∈ combDirEdges tris_ori :=
            List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
          have h31 : (σ.2.2, σ.1) ∈ combDirEdges tris_ori :=
            List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩
          rcases ha_σ with ha | ha | ha <;> rcases hb_σ with hb | hb | hb
          · exact False.elim (hab_ne (ha.trans hb.symm))
          · rw [ha, hb]; exact h12
          · rw [ha, hb]; exact hSym (σ.2.2, σ.1) h31
          · rw [ha, hb]; exact hSym (σ.1, σ.2.1) h12
          · exact False.elim (hab_ne (ha.trans hb.symm))
          · rw [ha, hb]; exact h23
          · rw [ha, hb]; exact h31
          · rw [ha, hb]; exact hSym (σ.2.1, σ.2.2) h23
          · exact False.elim (hab_ne (ha.trans hb.symm))
        let ch := fc1tpzChCan tris₂ ι_surf a b
        have hch_len2 : 2 ≤ ch.length := by
          have hch_eq : ch = fc1tpzChCan tris₂ ι_surf a b := rfl
          dsimp only [fc1tpzChCan] at hch_eq
          split_ifs at hch_eq with h_ex'
          · rw [hch_eq]
            exact (Classical.choose_spec h_ex').1
          · exfalso
            obtain ⟨ch₀, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hEdgeChainRef a b hab_dir
            refine h_ex' ⟨ch₀, hc1, hc2, ?_, ?_, ?_, ?_, ?_⟩
            · intro h0
              rw [hPiSingleN₂, hPiSingleC₁]
              exact hc3 h0
            · intro hL
              rw [hPiSingleN₂, hPiSingleC₁]
              exact hc4 hL
            · intro k hk
              rw [hPiSingleN₂, hPiSingleN₂]
              exact hc5 k hk
            · intro u
              rw [hPiSingleN₂, hPairC₁]
              exact hc6 u
            · intro e he hue
              have hue' : ∀ u ∈ e, ι_surf (Pi.single u 1) ∈ simplexCarrier C₁.card {a, b} := by
                intro u hu
                have h := hue u hu
                rw [hPiSingleN₂, hPairC₁] at h
                exact h
              obtain ⟨k, hk, he_eq⟩ := hc7 e he hue'
              refine ⟨k, hk, ?_⟩
              rw [hPairN₂]
              exact he_eq
        let idx0 : Fin (ch.length - 1) := ⟨0, by omega⟩
        let w₀ := if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_a else x_b
        let w₁ := if zhTetHasOrientedFace t x_b.1 (vOf a) (vOf b) then x_b else x_a
        let u₀ := ch[idx0.val]'(Nat.lt_of_lt_of_le idx0.isLt (Nat.sub_le _ _))
        let u₁ := ch[idx0.val + 1]'(Nat.add_lt_of_lt_sub idx0.isLt)
        let t'_0 := (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)
        have ht'_0_mem : t'_0 ∈ K'.tets := by
          rw [hK'tets_eq, List.mem_flatMap]
          refine ⟨t, ht, ?_⟩
          dsimp only [emitTet]
          rw [hin, hout]
          exact List.mem_map_of_mem (List.mem_finRange idx0)
        refine ⟨u₀, t'_0, ht'_0_mem, by simp [t'_0, zhTetFinset], ?_⟩
        intro w hw hw_t
        have hw_out : (⟨w, hw⟩ : {w : Fin K.n // w ∉ C₁}) ∈ outCOf t :=
          (houtC_mem t _).mpr hw_t
        rw [hout, List.mem_cons, List.mem_singleton] at hw_out
        dsimp only [t'_0, w₀, w₁]
        rcases hw_out with hxa | hxb
        · rw [hxa]
          split_ifs <;> simp [zhTetFinset]
        · rw [hxb]
          split_ifs <;> simp [zhTetFinset]
      · rw [hout] at hout_len; simp at hout_len
    · rw [hin] at hin_len; simp at hin_len

  have hEmitForward3 : ∀ t ∈ K.tets, (inCOf t).length = 3 →
      ∃ (u₀ : Fin N₂) (t'_0 : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t'_0 ∈ K'.tets ∧
        vMap u₀ ∈ zhTetFinset t'_0 ∧
        ∀ (w : Fin K.n) (hw : w ∉ C₁), w ∈ zhTetFinset t →
          emb_out ⟨w, hw⟩ ∈ zhTetFinset t'_0 := by
    intro t ht hin_len
    have hout_len : (outCOf t).length = 1 := by
      have hsum := (hLenSum t ht).1
      omega
    rcases hin : inCOf t with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩
    · rw [hin] at hin_len; simp at hin_len
    · rw [hin] at hin_len; simp at hin_len
    · rw [hin] at hin_len; simp at hin_len
    · rcases hout : outCOf t with _ | ⟨x₀, _ | _⟩
      · rw [hout] at hout_len; simp at hout_len
      · have hInter_card : (zhTetFinset t ∩ C₁).card = 3 := by
          rw [← hinC_len t, hin_len]
        have hInter_F1 : zhTetFinset t ∩ C₁ ∈ F₁ :=
          hFullF1 (zhTetFinset t ∩ C₁) hInter_card Finset.inter_subset_right
            ⟨t, ht, Finset.inter_subset_left⟩
        obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := (hF1_iff (zhTetFinset t ∩ C₁)).mp hInter_F1
        have hdTri_σ₀ : dTriFinset σ₀ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)) := by
          ext j
          have hj_in : j ∈ ({i₀, i₁, i₂} : Finset (Fin C₁.card)) ↔ j ∈ inCOf t := by
            rw [hin]; simp
          rw [hj_in, hinC_mem t]
          have hj_inter : vOf j ∈ zhTetFinset t ↔ vOf j ∈ zhTetFinset t ∩ C₁ :=
            ⟨fun h => Finset.mem_inter.mpr ⟨h, hvOf_mem j⟩, fun h => (Finset.mem_inter.mp h).1⟩
          rw [hj_inter, hσ₀_eq]
          dsimp only [dTriFinset, vOf]
          simp only [Finset.mem_insert, Finset.mem_singleton, hvOf_eq_iff]
        cases hfind : tris_ori.find? (fun σ =>
            decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C₁.card)))) with
        | none =>
            exfalso
            exact List.find?_eq_none.mp hfind σ₀ hσ₀_mem (decide_eq_true hdTri_σ₀)
        | some σ =>
            have hσ_mem : σ ∈ tris_ori := List.mem_of_find?_eq_some hfind
            have hP_ne : fc1tpPatchTris σ tris₂ ι_surf ≠ [] := (hPatchDisk σ hσ_mem).1
            cases hP : fc1tpPatchTris σ tris₂ ι_surf with
            | nil => exact False.elim (hP_ne hP)
            | cons τ₀ rest =>
                have hτ₀_mem : τ₀ ∈ fc1tpPatchTris σ tris₂ ι_surf := by
                  rw [hP]; exact List.mem_cons_self
                let t'_0 :=
                  if zhTetHasOrientedFace t (vOf σ.1) (vOf σ.2.1) (vOf σ.2.2) then
                    (emb_out x₀, vMap τ₀.1, vMap τ₀.2.1, vMap τ₀.2.2)
                  else
                    (emb_out x₀, vMap τ₀.1, vMap τ₀.2.2, vMap τ₀.2.1)
                have ht'_0_mem : t'_0 ∈ K'.tets := by
                  rw [hK'tets_eq, List.mem_flatMap]
                  refine ⟨t, ht, ?_⟩
                  dsimp only [emitTet]
                  rw [hin, hout]
                  dsimp only
                  rw [hfind]
                  exact List.mem_map_of_mem hτ₀_mem
                refine ⟨τ₀.1, t'_0, ht'_0_mem, ?_, ?_⟩
                · dsimp only [t'_0]; split_ifs <;> simp [zhTetFinset]
                · intro w hw hw_t
                  have hw_out : (⟨w, hw⟩ : {w : Fin K.n // w ∉ C₁}) ∈ outCOf t :=
                    (houtC_mem t _).mpr hw_t
                  rw [hout, List.mem_singleton] at hw_out
                  rw [hw_out]
                  dsimp only [t'_0]; split_ifs <;> simp [zhTetFinset]
      · rw [hout] at hout_len; simp at hout_len
    · rw [hin] at hin_len; simp at hin_len

  have hEmitForward01 : ∀ t ∈ K.tets,
      ((inCOf t).length = 0 ∨ (inCOf t).length = 1) →
      (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2) ∈ K'.tets := by
    intro t ht h01
    have hsum := (hLenSum t ht).1
    rw [hK'tets_eq, List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    dsimp only [emitTet]
    rcases h01 with h0 | h1
    · have hout4 : (outCOf t).length = 4 := by omega
      rcases hin : inCOf t with _ | _
      · rcases hout : outCOf t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩
        · rw [hout] at hout4; simp at hout4
        · rw [hout] at hout4; simp at hout4
        · rw [hout] at hout4; simp at hout4
        · rw [hout] at hout4; simp at hout4
        · dsimp only
          exact List.mem_singleton_self _
        · rw [hout] at hout4; simp at hout4
      · rw [hin] at h0; simp at h0
    · have hout3 : (outCOf t).length = 3 := by omega
      rcases hin : inCOf t with _ | ⟨a, _ | _⟩
      · rw [hin] at h1; simp at h1
      · rcases hout : outCOf t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
        · rw [hout] at hout3; simp at hout3
        · rw [hout] at hout3; simp at hout3
        · rw [hout] at hout3; simp at hout3
        · dsimp only
          exact List.mem_singleton_self _
        · rw [hout] at hout3; simp at hout3
      · rw [hin] at h1; simp at h1

  have hc13 : ∀ k : Fin W_loop.length,
      let L := W_loop.length
      let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let cur := W_loop[k.val]'k.isLt
      let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      (∀ hc : cur ∉ C₁, ∀ hn : next ∉ C₁,
        ∃ t' ∈ K'.tets,
          ({emb_out ⟨cur, hc⟩, emb_out ⟨next, hn⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t') ∧
      (cur ∈ C₁ →
        ∃ (hp : prev ∉ C₁) (hn : next ∉ C₁) (u_p u_n : Fin N₂)
          (t_p t_n : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          t_p ∈ K'.tets ∧ t_n ∈ K'.tets ∧
          σ'_side (emb_out ⟨prev, hp⟩) = σ_side prev ∧
          σ'_side (emb_out ⟨next, hn⟩) = σ_side next ∧
          (σ_side prev = -1 ∨ σ_side prev = 1) ∧
          (σ_side next = -1 ∨ σ_side next = 1) ∧
          ({vMap u_p, emb_out ⟨prev, hp⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t_p ∧
          ({vMap u_n, emb_out ⟨next, hn⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t_n) := by
    intro k
    dsimp only
    let L := W_loop.length
    have hL_pos : 0 < L := Nat.zero_lt_of_lt k.isLt
    let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ hL_pos)
    let cur := W_loop[k.val]'k.isLt
    let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)
    refine ⟨?_, ?_⟩
    · 
      intro hc hn
      by_cases h_eq : cur = next
      · obtain ⟨t', ht'_mem, hcur_in⟩ := hVertCoverK' (emb_out ⟨cur, hc⟩)
        refine ⟨t', ht'_mem, ?_⟩
        have hsub_eq : (⟨next, hn⟩ : {w : Fin K.n // w ∉ C₁}) = ⟨cur, hc⟩ :=
          Subtype.ext h_eq.symm
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hcur_in
        · rw [Finset.mem_singleton.mp hq', hsub_eq]
          exact hcur_in
      · obtain ⟨⟨t, ht, hpair_sub⟩, _⟩ := hW_steps k
        have hcur_t : cur ∈ zhTetFinset t := hpair_sub (Finset.mem_insert_self _ _)
        have hnext_t : next ∈ zhTetFinset t :=
          hpair_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hpair_sdiff : ({cur, next} : Finset (Fin K.n)) ⊆ zhTetFinset t \ C₁ := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_sdiff.mpr ⟨hcur_t, hc⟩
          · rw [Finset.mem_singleton.mp hv']
            exact Finset.mem_sdiff.mpr ⟨hnext_t, hn⟩
        have hout_ge2 : 2 ≤ (outCOf t).length := by
          rw [houtC_len t]
          have hcard2 : ({cur, next} : Finset (Fin K.n)).card = 2 := Finset.card_pair h_eq
          exact hcard2 ▸ Finset.card_le_card hpair_sdiff
        have hin_le2 : (inCOf t).length ≤ 2 := by
          have hsum := (hLenSum t ht).1
          omega
        have hin_cases : (inCOf t).length = 0 ∨ (inCOf t).length = 1 ∨ (inCOf t).length = 2 := by
          omega
        rcases hin_cases with h0 | h1 | h2
        · refine ⟨(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2),
            hEmitForward01 t ht (Or.inl h0), ?_⟩
          rw [hImageMapV]
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · rw [← hMapV_out cur hc]; exact Finset.mem_image_of_mem mapV hcur_t
          · rw [Finset.mem_singleton.mp hq', ← hMapV_out next hn]
            exact Finset.mem_image_of_mem mapV hnext_t
        · refine ⟨(mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2),
            hEmitForward01 t ht (Or.inr h1), ?_⟩
          rw [hImageMapV]
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · rw [← hMapV_out cur hc]; exact Finset.mem_image_of_mem mapV hcur_t
          · rw [Finset.mem_singleton.mp hq', ← hMapV_out next hn]
            exact Finset.mem_image_of_mem mapV hnext_t
        · obtain ⟨_, t'_0, ht'_0_mem, _, hOutIn⟩ := hEmitForward2 t ht h2
          refine ⟨t'_0, ht'_0_mem, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hOutIn cur hc hcur_t
          · rw [Finset.mem_singleton.mp hq']
            exact hOutIn next hn hnext_t
    · 
      intro hcur
      let k_prev : Fin L := ⟨(k.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩
      have hk_prev_succ : (k_prev.val + 1) % L = k.val := by
        dsimp only [k_prev]
        by_cases hk0 : k.val = 0
        · have hsub : k.val + L - 1 = L - 1 := by omega
          have hlt : L - 1 < L := by omega
          rw [hsub, Nat.mod_eq_of_lt hlt, show L - 1 + 1 = L by omega, Nat.mod_self, hk0]
        · have hadd : k.val + L - 1 = (k.val - 1) + L := by omega
          have hlt1 : k.val - 1 < L := by have := k.isLt; omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
              show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      obtain ⟨⟨t_pK, ht_pK, hp_pair⟩, hp_not_both⟩ := hW_steps k_prev
      have hprev_next_eq :
          W_loop[(k_prev.val + 1) % L]'(Nat.mod_lt _ hL_pos) = cur := by
        simp only [cur, hk_prev_succ]
      rw [hprev_next_eq] at hp_pair hp_not_both
      obtain ⟨⟨t_nK, ht_nK, hn_pair⟩, hn_not_both⟩ := hW_steps k
      have hcur_X0 : cur ∈ X₀ := hC1_sub_X0 hcur
      have hp_not_X0 : prev ∉ X₀ := fun hpX => hp_not_both ⟨hpX, hcur_X0⟩
      have hn_not_X0 : next ∉ X₀ := fun hnX => hn_not_both ⟨hcur_X0, hnX⟩
      have hp : prev ∉ C₁ := fun hpC => hp_not_X0 (hC1_sub_X0 hpC)
      have hn : next ∉ C₁ := fun hnC => hn_not_X0 (hC1_sub_X0 hnC)

      have hBridge : ∀ (w : Fin K.n) (hwX : w ∉ X₀) (hw : w ∉ C₁)
          (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
          t ∈ K.tets → w ∈ zhTetFinset t → cur ∈ zhTetFinset t →
          σ'_side (emb_out ⟨w, hw⟩) = σ_side w ∧
          (σ_side w = -1 ∨ σ_side w = 1) ∧
          ∃ (u_w : Fin N₂) (t_w : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
            t_w ∈ K'.tets ∧
            ({vMap u_w, emb_out ⟨w, hw⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t_w := by
        intro w hwX hw t ht hw_t hcur_t
        have hne_C1 : (zhTetFinset t ∩ C₁).Nonempty :=
          ⟨cur, Finset.mem_inter.mpr ⟨hcur_t, hcur⟩⟩
        have hne_X0 : (zhTetFinset t ∩ X₀).Nonempty :=
          ⟨cur, Finset.mem_inter.mpr ⟨hcur_t, hcur_X0⟩⟩
        have hsig_eq : σ'_side (emb_out ⟨w, hw⟩) = σ_side w :=
          hSigEmb_star ⟨w, hw⟩ ⟨t, ht, hw_t, hne_C1⟩
        have hsig_pm : σ_side w = -1 ∨ σ_side w = 1 :=
          hSigPMK t ht hne_X0 w hw_t hwX
        have hin_ge1 : 1 ≤ (inCOf t).length := by
          rw [hinC_len t]; exact hne_C1.card_pos
        obtain ⟨hsum, hout_ge1⟩ := hLenSum t ht
        have hin_123 : (inCOf t).length = 1 ∨ (inCOf t).length = 2 ∨ (inCOf t).length = 3 := by
          omega
        refine ⟨hsig_eq, hsig_pm, ?_⟩
        rcases hin_123 with h1 | h2 | h3
        · refine ⟨uOf (C₁.equivFin ⟨cur, hcur⟩),
            (mapV t.1, mapV t.2.1, mapV t.2.2.1, mapV t.2.2.2),
            hEmitForward01 t ht (Or.inr h1), ?_⟩
          rw [hImageMapV]
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · rw [← hMapV_in cur hcur]; exact Finset.mem_image_of_mem mapV hcur_t
          · rw [Finset.mem_singleton.mp hq', ← hMapV_out w hw]
            exact Finset.mem_image_of_mem mapV hw_t
        · obtain ⟨u₀, t'_0, ht'_0_mem, hu₀_in, hOutIn⟩ := hEmitForward2 t ht h2
          refine ⟨u₀, t'_0, ht'_0_mem, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hu₀_in
          · rw [Finset.mem_singleton.mp hq']
            exact hOutIn w hw hw_t
        · obtain ⟨u₀, t'_0, ht'_0_mem, hu₀_in, hOutIn⟩ := hEmitForward3 t ht h3
          refine ⟨u₀, t'_0, ht'_0_mem, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hu₀_in
          · rw [Finset.mem_singleton.mp hq']
            exact hOutIn w hw hw_t

      have hp_t : prev ∈ zhTetFinset t_pK := hp_pair (Finset.mem_insert_self _ _)
      have hcur_tp : cur ∈ zhTetFinset t_pK :=
        hp_pair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hcur_tn : cur ∈ zhTetFinset t_nK := hn_pair (Finset.mem_insert_self _ _)
      have hn_t : next ∈ zhTetFinset t_nK :=
        hn_pair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

      obtain ⟨hsig_p, hpm_p, u_p, t_p, ht_p_mem, hsub_p⟩ :=
        hBridge prev hp_not_X0 hp t_pK ht_pK hp_t hcur_tp
      obtain ⟨hsig_n, hpm_n, u_n, t_n, ht_n_mem, hsub_n⟩ :=
        hBridge next hn_not_X0 hn t_nK ht_nK hn_t hcur_tn

      exact ⟨hp, hn, u_p, u_n, t_p, t_n, ht_p_mem, ht_n_mem,
        hsig_p, hsig_n, hpm_p, hpm_n, hsub_p, hsub_n⟩

  exact ⟨hc1, hc2, hc3, hc4, hc5, hSigZero, hSigPM, hc8,
    hc9, hc10, hInjEmbOut, hEmbOutEval, hc13⟩


theorem fc1tp_zero_bary_pushforward_man3 : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf →
      ∃ (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (σ'_side : Fin K'.n → ℤ)
        (vMap : Fin N₂ → Fin K'.n)
        (emb_out : {w : Fin K.n // w ∉ C₁} → Fin K'.n),
        IsFC1TPPushforwardSpec W₁₁ t₀ K ι_K X₀ C₁ σ_side W_loop N₂ tris₂
          K' ι_K' σ'_side vMap emb_out :=
by
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    hState hSel hRef hPatch
  obtain ⟨_, _, hInj_K, _, _, _, _, _, _, _, _, _, _, hStarK, _, _, _, _, _, _, _⟩ := id hState
  obtain ⟨_, hC1_sub_X0, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := id hSel
  let K' : ZHCombMan3 := fc1tpzMan K C₁ tris_ori N₂ tris₂ ι_surf
  let π : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := fc1tpzPi C₁ N₂ ι_surf
  let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι_K.comp π
  let σ'_side : Fin K'.n → ℤ := fc1tpzSigma K C₁ σ_side N₂
  let vMap : Fin N₂ → Fin K'.n := fc1tpzVMap C₁ N₂
  let emb_out : {w : Fin K.n // w ∉ C₁} → Fin K'.n := fc1tpzEmbOut C₁ N₂
  have hCarr : IsFC1TPZCarrierSpec K X₀ C₁ tris_ori N₂ tris₂ ι_surf :=
    fc1tpz_carrier_inj_and_surf_image W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch
  have hBase : IsFC1TPZBaseComplexSpec K C₁ tris_ori N₂ tris₂ ι_surf :=
    fc1tpz_tet_nodup_and_oriented_faces W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch
  have hComb : IsFC1CombMan3 K' :=
    fc1tpz_vertex_and_edge_links W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hCarr hBase
  have hRest :=
    fc1tpz_two_sided_torus_bdry_and_walk W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch hBase
  obtain ⟨hInjPi, hImgCarrPi, hImgSurfPi, hTetLift⟩ := hCarr
  obtain ⟨hNoSubC'1, hFullE, hFullF, hSides, hNoBdryStar, hSigZero, hSigPM,
    hSigNoMix, hImgBdry, hFMinus', hInjEmbOut, hEmbOutEval, hWalkLift⟩ := hRest
  have hMapsPi : Set.MapsTo π K'.carrier K.carrier := by
    intro z hz
    rw [← hImgCarrPi]
    exact Set.mem_image_of_mem π hz
  have hInj_ιK' : Set.InjOn ι_K' K'.carrier := by
    change Set.InjOn (ι_K ∘ π) K'.carrier
    exact hInj_K.comp hInjPi hMapsPi
  have hInjVMap : Function.Injective vMap :=
    Fin.natAdd_injective N₂ (fc1tpzNOut C₁)
  have hImgCarr : ι_K' '' K'.carrier = ι_K '' K.carrier := by
    change (ι_K ∘ π) '' K'.carrier = ι_K '' K.carrier
    rw [Set.image_comp]
    exact congrArg (Set.image ι_K) hImgCarrPi
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let F'₁ := tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)))
  have hImgSurf : ι_K' '' (surf2Carrier K'.n F'₁) = ι_K '' (surf2Carrier K.n F₁) := by
    change (ι_K ∘ π) '' (surf2Carrier K'.n F'₁) = ι_K '' (surf2Carrier K.n F₁)
    rw [Set.image_comp]
    exact congrArg (Set.image ι_K) hImgSurfPi
  have hStarDisj38 : ∀ t' ∈ K'.tets, (zhTetFinset t' ∩ Finset.univ.image vMap).Nonempty →
      Disjoint (ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t'))
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) := by
    intro t' ht' hne'
    obtain ⟨t, ht, _, hNe_iff, hSub⟩ := hTetLift t' ht'
    rcases hNe_iff.mp hne' with ⟨w, hw⟩
    rw [Finset.mem_inter] at hw
    have hne_X0 : (zhTetFinset t ∩ X₀).Nonempty :=
      ⟨w, Finset.mem_inter.mpr ⟨hw.1, hC1_sub_X0 hw.2⟩⟩
    refine Disjoint.mono_left ?_ (hStarK t ht hne_X0).1
    rintro x ⟨z, hz, rfl⟩
    exact Set.mem_image_of_mem ι_K (hSub (Set.mem_image_of_mem π hz))
  refine ⟨K', ι_K', σ'_side, vMap, emb_out,
    ⟨hComb, hInj_ιK', hInjVMap, hNoSubC'1, hFullE, hFullF, hSides,
     hNoBdryStar, hSigZero, hSigPM, hSigNoMix⟩,
    hImgCarr, hImgBdry, hImgSurf, hStarDisj38, hFMinus',
    hInjEmbOut, hEmbOutEval, hWalkLift⟩


theorem fc1tpsd_surf2_tri_subdiv : ∀ (n : ℕ) (tris : List (Finset (Fin n))) (x y z : Fin n),
      x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin n)) ∈ tris →
      let tris' := tris.flatMap (fun f =>
        if f = ({x, y, z} : Finset (Fin n)) then
          [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)]
        else
          [f.image Fin.castSucc])
      ((IsClosedCombSurf2 n tris ∧
        IsSimpleGraphConn (surf2Verts n tris) tris ∧
        ((surf2Verts n tris).card : ℤ) - ((surf2Edges n tris).card : ℤ) + (tris.length : ℤ) = 2) →
        IsClosedCombSurf2 (n + 1) tris' ∧
        IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' ∧
        ((surf2Verts (n + 1) tris').card : ℤ) - ((surf2Edges (n + 1) tris').card : ℤ) +
          (tris'.length : ℤ) = 2) ∧
      (IsCombDisk2 n tris →
        IsCombDisk2 (n + 1) tris' ∧
        ∀ e' : Finset (Fin (n + 1)),
          e' ∈ surf2BdryEdges (n + 1) tris' ↔
            ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc) :=
by
  
  have hPerm3_xzy : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {a, c, b} := by
    intro α _ a b c
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)],
      fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)]⟩
  have hPerm3_yzx : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {b, c, a} := by
    intro α _ a b c
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)],
      fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl]⟩
  have hPerm3_zyx : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {c, b, a} := by
    intro α _ a b c
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl],
      fun h => by rcases h with rfl | rfl | rfl <;> [exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl]⟩
  have hSdiff3_1 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      a ≠ b → a ≠ c → ({a, b, c} : Finset α) \ {a} = {b, c} := by
    intro α _ a b c hab hac
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩
  have hSdiff3_2 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      b ≠ a → b ≠ c → ({a, b, c} : Finset α) \ {b} = {a, c} := by
    intro α _ a b c hba hbc
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hba.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩
  have hSdiff3_3 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      c ≠ a → c ≠ b → ({a, b, c} : Finset α) \ {c} = {a, b} := by
    intro α _ a b c hca hcb
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hca.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), hcb.symm⟩
  have hFilterFalse : ∀ {α : Type} (L : List α) (p : α → Bool),
      (∀ b ∈ L, p b = false) → L.filter p = [] := by
    intro α L p hp
    induction L with
    | nil => rfl
    | cons b bs ih =>
      rw [List.filter_cons, hp b List.mem_cons_self]
      simp only [Bool.false_eq_true, ↓reduceIte,
        ih (fun c hc => hp c (List.mem_cons_of_mem b hc))]
  have hFilterEqNodup : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α),
      L.Nodup → a ∈ L → L.filter (fun b => decide (b = a)) = [a] := by
    intro α _ L a hnd hmem
    induction L with
    | nil => cases hmem
    | cons b bs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hb_not, hnd_bs⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_bs
      · rw [List.filter_cons_of_pos (by simp only [decide_true])]
        congr 1
        refine hFilterFalse bs _ (fun c hc => ?_)
        simp only [decide_eq_false_iff_not]
        rintro rfl
        exact hb_not hc
      · have hne : b ≠ a := fun h => hb_not (h ▸ hmem_bs)
        rw [List.filter_cons_of_neg (by simp only [hne, decide_false, Bool.false_eq_true, not_false_eq_true])]
        exact ih hnd_bs hmem_bs
  have hFlatFilter : ∀ {α β : Type} (L : List α) (p : α → Bool) (g : α → List β),
      (∀ a ∈ L, p a = false → g a = []) → L.flatMap g = (L.filter p).flatMap g := by
    intro α β L p g h0
    induction L with
    | nil => rfl
    | cons a as ih =>
      have ih' := ih (fun b hb => h0 b (List.mem_cons_of_mem a hb))
      cases hpa : p a
      · rw [List.flatMap_cons, h0 a List.mem_cons_self hpa, List.nil_append,
          List.filter_cons_of_neg (by simp only [hpa, Bool.false_eq_true, not_false_eq_true]), ih']
      · rw [List.flatMap_cons, List.filter_cons_of_pos hpa, List.flatMap_cons, ih']
  have hSum31 : ∀ {α : Type} (L : List α) (p : α → Bool) (g : α → ℕ),
      (∀ a ∈ L, g a = if p a then 3 else 1) →
      (L.map g).sum = L.length + 2 * (L.filter p).length := by
    intro α L p g hg
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, List.filter_nil, mul_zero, add_zero]
    | cons a as ih =>
      have ha := hg a List.mem_cons_self
      have ih' := ih (fun b hb => hg b (List.mem_cons_of_mem a hb))
      rw [List.map_cons, List.sum_cons, ha, ih', List.length_cons, List.filter_cons]
      cases hpa : p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have hSum10 : ∀ {α : Type} (L : List α) (p : α → Bool) (g : α → ℕ),
      (∀ a ∈ L, g a = if p a then 1 else 0) →
      (L.map g).sum = (L.filter p).length := by
    intro α L p g hg
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    | cons a as ih =>
      have ha := hg a List.mem_cons_self
      have ih' := ih (fun b hb => hg b (List.mem_cons_of_mem a hb))
      rw [List.map_cons, List.sum_cons, ha, ih', List.filter_cons]
      cases hpa : p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have hMapSingleton : ∀ {α β : Type} (L : List α) (g : α → β),
      L.map g = L.flatMap (fun a => [g a]) := by
    intro α β L g
    induction L with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.flatMap_cons, List.singleton_append, ih]
  have hReflTransSymm : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) →
      ∀ {a b : α}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hsym a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hstep _ ih => exact Relation.ReflTransGen.tail ih (hsym _ _ hstep)

  intro n tris x y z hxy hxz hyz hf₀ tris'
  let f₀ : Finset (Fin n) := {x, y, z}
  let x' : Fin (n + 1) := Fin.castSucc x
  let y' : Fin (n + 1) := Fin.castSucc y
  let z' : Fin (n + 1) := Fin.castSucc z
  let emit : Finset (Fin n) → List (Finset (Fin (n + 1))) := fun f =>
    if f = f₀ then
      [f.image (fc1iRepVert x), f.image (fc1iRepVert y), f.image (fc1iRepVert z)]
    else
      [f.image Fin.castSucc]
  have hTris'Def : tris' = tris.flatMap emit := rfl

  have hInj_cs : Function.Injective (Fin.castSucc : Fin n → Fin (n + 1)) :=
    Fin.castSucc_injective n
  have hInj_rep : ∀ t : Fin n, Function.Injective (fc1iRepVert t) := by
    intro t a b hab
    unfold fc1iRepVert at hab
    split_ifs at hab with hat hbt hbt
    · exact hat.trans hbt.symm
    · exact absurd hab.symm (Fin.castSucc_ne_last b)
    · exact absurd hab (Fin.castSucc_ne_last a)
    · exact Fin.castSucc_inj.mp hab
  have hNotMem_last_cast : ∀ f : Finset (Fin n), Fin.last n ∉ f.image Fin.castSucc := by
    intro f hm
    rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
    exact Fin.castSucc_ne_last u hu
  have hMem_cast_rep : ∀ (t u : Fin n) (f : Finset (Fin n)),
      Fin.castSucc u ∈ f.image (fc1iRepVert t) ↔ u ≠ t ∧ u ∈ f := by
    intro t u f
    constructor
    · intro hm
      rcases Finset.mem_image.mp hm with ⟨w, hw, heq⟩
      unfold fc1iRepVert at heq
      split_ifs at heq with hwt
      · exact absurd heq.symm (Fin.castSucc_ne_last u)
      · have hwu : w = u := Fin.castSucc_inj.mp heq
        subst hwu
        exact ⟨hwt, hw⟩
    · rintro ⟨hut, hu⟩
      refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
      simp only [fc1iRepVert, hut, ↓reduceIte]

  have hx'y' : x' ≠ y' := fun h => hxy (Fin.castSucc_inj.mp h)
  have hx'z' : x' ≠ z' := fun h => hxz (Fin.castSucc_inj.mp h)
  have hy'z' : y' ≠ z' := fun h => hyz (Fin.castSucc_inj.mp h)
  have hx'm : x' ≠ Fin.last n := Fin.castSucc_ne_last x
  have hy'm : y' ≠ Fin.last n := Fin.castSucc_ne_last y
  have hz'm : z' ≠ Fin.last n := Fin.castSucc_ne_last z
  have hf₀_card : f₀.card = 3 := by
    dsimp only [f₀]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hxy, hxz, or_self, not_false_eq_true]),
      Finset.card_pair hyz]

  let T_x : Finset (Fin (n + 1)) := {Fin.last n, y', z'}
  let T_y : Finset (Fin (n + 1)) := {x', Fin.last n, z'}
  let T_z : Finset (Fin (n + 1)) := {x', y', Fin.last n}
  have hImg_x : f₀.image (fc1iRepVert x) = T_x := by
    dsimp only [f₀, T_x, y', z']
    simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert, ↓reduceIte,
      hxy.symm, hxz.symm]
  have hImg_y : f₀.image (fc1iRepVert y) = T_y := by
    dsimp only [f₀, T_y, x', z']
    simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert, ↓reduceIte,
      hxy, hyz.symm]
  have hImg_z : f₀.image (fc1iRepVert z) = T_z := by
    dsimp only [f₀, T_z, x', y']
    simp only [Finset.image_insert, Finset.image_singleton, fc1iRepVert, ↓reduceIte,
      hxz, hyz]
  have hEmit_f0 : emit f₀ = [T_x, T_y, T_z] := by
    dsimp only [emit]
    simp only [↓reduceIte, hImg_x, hImg_y, hImg_z]

  have hTx_mem : T_x ∈ tris' := by
    rw [hTris'Def, List.mem_flatMap]
    exact ⟨f₀, hf₀, by rw [hEmit_f0]; simp only [List.mem_cons, true_or]⟩
  have hTy_mem : T_y ∈ tris' := by
    rw [hTris'Def, List.mem_flatMap]
    exact ⟨f₀, hf₀, by rw [hEmit_f0]; simp only [List.mem_cons, true_or, or_true]⟩
  have hTz_mem : T_z ∈ tris' := by
    rw [hTris'Def, List.mem_flatMap]
    exact ⟨f₀, hf₀, by rw [hEmit_f0]; simp only [List.mem_cons, true_or, or_true]⟩

  
  have hPillar1 : tris.Nodup → (∀ f ∈ tris, f.card = 3) →
      tris' ≠ [] ∧
      tris'.Nodup ∧
      (∀ f' ∈ tris', f'.card = 3) ∧
      tris'.length = tris.length + 2 ∧
      surf2Verts (n + 1) tris' = insert (Fin.last n) ((surf2Verts n tris).image Fin.castSucc) ∧
      (surf2Verts (n + 1) tris').card = (surf2Verts n tris).card + 1 ∧
      (IsSimpleGraphConn (surf2Verts n tris) tris →
        IsSimpleGraphConn (surf2Verts (n + 1) tris') tris') := by
    intro hNodup hCard3
    have hNe' : tris' ≠ [] := List.ne_nil_of_mem hTx_mem
    have hCard3' : ∀ f' ∈ tris', f'.card = 3 := by
      intro f' hf'
      rw [hTris'Def, List.mem_flatMap] at hf'
      rcases hf' with ⟨f, hf, hf'_mem⟩
      dsimp only [emit] at hf'_mem
      split_ifs at hf'_mem with hff0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_mem
        rcases hf'_mem with rfl | rfl | rfl
        · rw [Finset.card_image_of_injective _ (hInj_rep x), hCard3 f hf]
        · rw [Finset.card_image_of_injective _ (hInj_rep y), hCard3 f hf]
        · rw [Finset.card_image_of_injective _ (hInj_rep z), hCard3 f hf]
      · simp only [List.mem_singleton] at hf'_mem
        subst hf'_mem
        rw [Finset.card_image_of_injective _ hInj_cs, hCard3 f hf]
    have hLen' : tris'.length = tris.length + 2 := by
      rw [hTris'Def, List.length_flatMap]
      have hSum := hSum31 tris (fun f => decide (f = f₀)) (fun f => (emit f).length) (by
        intro f _
        dsimp only [emit]
        by_cases hff0 : f = f₀
        · simp only [hff0, decide_true, ↓reduceIte, List.length_cons, List.length_nil]
        · simp only [hff0, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_singleton])
      rw [hSum, hFilterEqNodup tris f₀ hNodup hf₀]
      simp only [List.length_singleton, mul_one]
    have hNodup' : tris'.Nodup := by
      rw [hTris'Def, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro f _
        by_cases hff0 : f = f₀
        · subst hff0
          rw [hEmit_f0]
          have hxy_t : T_x ≠ T_y := by
            intro hEq
            have hx_in : x' ∈ T_y := by simp only [T_y, Finset.mem_insert, true_or]
            rw [← hEq] at hx_in
            simp only [T_x, Finset.mem_insert, Finset.mem_singleton, hx'm, hx'y', hx'z', or_self] at hx_in
          have hxz_t : T_x ≠ T_z := by
            intro hEq
            have hx_in : x' ∈ T_z := by simp only [T_z, Finset.mem_insert, true_or]
            rw [← hEq] at hx_in
            simp only [T_x, Finset.mem_insert, Finset.mem_singleton, hx'm, hx'y', hx'z', or_self] at hx_in
          have hyz_t : T_y ≠ T_z := by
            intro hEq
            have hy_in : y' ∈ T_z := by simp only [T_z, Finset.mem_insert, true_or, or_true]
            rw [← hEq] at hy_in
            simp only [T_y, Finset.mem_insert, Finset.mem_singleton, hx'y'.symm, hy'm, hy'z', or_self] at hy_in
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            hxy_t, hxz_t, hyz_t, not_false_eq_true, List.nodup_nil, and_self]
        · dsimp only [emit]
          simp only [hff0, ↓reduceIte, List.nodup_singleton]
      · refine hNodup.imp ?_
        intro f₁ f₂ hne S hS₁ hS₂
        have hm_iff : ∀ g : Finset (Fin n), ∀ T ∈ emit g, Fin.last n ∈ T ↔ g = f₀ := by
          intro g T hT
          by_cases hgf0 : g = f₀
          · subst hgf0
            rw [hEmit_f0] at hT
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
            rcases hT with rfl | rfl | rfl <;>
              simp only [T_x, T_y, T_z, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · dsimp only [emit] at hT
            simp only [hgf0, ↓reduceIte, List.mem_singleton] at hT
            subst hT
            exact ⟨fun hm => absurd hm (hNotMem_last_cast g), fun h => absurd h hgf0⟩
        by_cases hmS : Fin.last n ∈ S
        · have h1 : f₁ = f₀ := (hm_iff f₁ S hS₁).mp hmS
          have h2 : f₂ = f₀ := (hm_iff f₂ S hS₂).mp hmS
          exact hne (h1.trans h2.symm)
        · have h1 : f₁ ≠ f₀ := fun h => hmS ((hm_iff f₁ S hS₁).mpr h)
          have h2 : f₂ ≠ f₀ := fun h => hmS ((hm_iff f₂ S hS₂).mpr h)
          dsimp only [emit] at hS₁ hS₂
          simp only [h1, ↓reduceIte, List.mem_singleton] at hS₁
          simp only [h2, ↓reduceIte, List.mem_singleton] at hS₂
          exact hne (Finset.image_injective hInj_cs (hS₁.symm.trans hS₂))
    have hVertsEq' : surf2Verts (n + 1) tris' =
        insert (Fin.last n) ((surf2Verts n tris).image Fin.castSucc) := by
      ext v'
      refine Fin.lastCases ?_ (fun u => ?_) v'
      · simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, true_or, iff_true]
        exact ⟨T_x, hTx_mem, by simp only [T_x, Finset.mem_insert, true_or]⟩
      · simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.castSucc_ne_last u, false_or,
          hInj_cs.mem_finset_image]
        constructor
        · rintro ⟨f', hf', hu_mem⟩
          rw [hTris'Def, List.mem_flatMap] at hf'
          rcases hf' with ⟨f, hf, hf'_in⟩
          by_cases hff0 : f = f₀
          · subst hff0
            rw [hEmit_f0] at hf'_in
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'_in
            refine ⟨f₀, hf, ?_⟩
            rcases hf'_in with rfl | rfl | rfl
            · rw [← hImg_x, hMem_cast_rep] at hu_mem; exact hu_mem.2
            · rw [← hImg_y, hMem_cast_rep] at hu_mem; exact hu_mem.2
            · rw [← hImg_z, hMem_cast_rep] at hu_mem; exact hu_mem.2
          · dsimp only [emit] at hf'_in
            simp only [hff0, ↓reduceIte, List.mem_singleton] at hf'_in
            subst hf'_in
            exact ⟨f, hf, hInj_cs.mem_finset_image.mp hu_mem⟩
        · rintro ⟨f, hf, hu_f⟩
          by_cases hff0 : f = f₀
          · subst hff0
            dsimp only [f₀] at hu_f
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f
            rcases hu_f with rfl | rfl | rfl
            · exact ⟨T_y, hTy_mem, by simp only [T_y, x', Finset.mem_insert, true_or]⟩
            · exact ⟨T_x, hTx_mem, by simp only [T_x, y', Finset.mem_insert, true_or, or_true]⟩
            · exact ⟨T_x, hTx_mem, by simp only [T_x, z', Finset.mem_insert, Finset.mem_singleton, or_true]⟩
          · refine ⟨f.image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hu_f⟩
            rw [hTris'Def, List.mem_flatMap]
            exact ⟨f, hf, by dsimp only [emit]; simp only [hff0, ↓reduceIte, List.mem_singleton]⟩
    have hVertsCard' : (surf2Verts (n + 1) tris').card = (surf2Verts n tris).card + 1 := by
      rw [hVertsEq', Finset.card_insert_of_notMem (hNotMem_last_cast _),
        Finset.card_image_of_injective _ hInj_cs]
    have hConnImp : IsSimpleGraphConn (surf2Verts n tris) tris →
        IsSimpleGraphConn (surf2Verts (n + 1) tris') tris' := by
      intro hConn
      let R : Fin n → Fin n → Prop := fun a b => ∃ f ∈ tris, a ∈ f ∧ b ∈ f
      let R' : Fin (n + 1) → Fin (n + 1) → Prop := fun p q => ∃ f' ∈ tris', p ∈ f' ∧ q ∈ f'
      have hSymR' : ∀ p q, R' p q → R' q p := fun _ _ ⟨f', hf', hp, hq⟩ => ⟨f', hf', hq, hp⟩
      have hHub_f0 : ∀ u ∈ f₀, R' (Fin.castSucc u) (Fin.last n) := by
        intro u hu
        dsimp only [f₀] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨T_y, hTy_mem,
            by simp only [T_y, x', Finset.mem_insert, true_or],
            by simp only [T_y, Finset.mem_insert, true_or, or_true]⟩
        · exact ⟨T_x, hTx_mem,
            by simp only [T_x, y', Finset.mem_insert, true_or, or_true],
            by simp only [T_x, Finset.mem_insert, true_or]⟩
        · exact ⟨T_x, hTx_mem,
            by simp only [T_x, z', Finset.mem_insert, Finset.mem_singleton, or_true],
            by simp only [T_x, Finset.mem_insert, true_or]⟩
      have hLiftStep : ∀ a b : Fin n, R a b →
          Relation.ReflTransGen R' (Fin.castSucc a) (Fin.castSucc b) := by
        rintro a b ⟨f, hf, ha, hb⟩
        by_cases hff0 : f = f₀
        · subst hff0
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (hHub_f0 a ha))
            (Relation.ReflTransGen.single (hSymR' _ _ (hHub_f0 b hb)))
        · refine Relation.ReflTransGen.single ⟨f.image Fin.castSucc, ?_,
            Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
          rw [hTris'Def, List.mem_flatMap]
          exact ⟨f, hf, by dsimp only [emit]; simp only [hff0, ↓reduceIte, List.mem_singleton]⟩
      have hLiftWalk : ∀ a b : Fin n, Relation.ReflTransGen R a b →
          Relation.ReflTransGen R' (Fin.castSucc a) (Fin.castSucc b) := by
        intro a b hw
        induction hw using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih => exact Relation.ReflTransGen.trans (hLiftStep _ _ hstep) ih
      have hx_verts : x ∈ surf2Verts n tris := by
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨f₀, hf₀, by simp only [f₀, Finset.mem_insert, true_or]⟩
      have hToM : ∀ w' ∈ surf2Verts (n + 1) tris',
          Relation.ReflTransGen R' w' (Fin.last n) := by
        intro w' hw'
        rw [hVertsEq'] at hw'
        rcases Finset.mem_insert.mp hw' with rfl | hw_img
        · exact Relation.ReflTransGen.refl
        · rcases Finset.mem_image.mp hw_img with ⟨w, hw, rfl⟩
          exact Relation.ReflTransGen.tail
            (hLiftWalk w x (hConn.2 w hw x hx_verts))
            (hHub_f0 x (by simp only [f₀, Finset.mem_insert, true_or]))
      refine ⟨⟨Fin.last n, by rw [hVertsEq']; exact Finset.mem_insert_self _ _⟩, ?_⟩
      intro u' hu' v' hv'
      exact Relation.ReflTransGen.trans (hToM u' hu') (hReflTransSymm hSymR' (hToM v' hv'))
    exact ⟨hNe', hNodup', hCard3', hLen', hVertsEq', hVertsCard', hConnImp⟩

  
  have hPillar2 : tris.Nodup →
      (surf2Edges (n + 1) tris').card = (surf2Edges n tris).card + 3 ∧
      ((∀ e ∈ surf2Edges n tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris',
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2) ∧
      ((∀ e ∈ surf2Edges n tris,
          (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris',
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2) ∧
      (∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc) ∧
      ((∀ u : Fin n, (∃ e ∈ surf2BdryEdges n tris, u ∈ e) →
          ∀ v : Fin n, (∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            Relation.ReflTransGen
              (fun a b => ∃ e ∈ surf2BdryEdges n tris, a ∈ e ∧ b ∈ e) u v) →
        ∀ u' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', u' ∈ e') →
          ∀ v' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            Relation.ReflTransGen
              (fun a b => ∃ e' ∈ surf2BdryEdges (n + 1) tris', a ∈ e' ∧ b ∈ e') u' v') := by
    intro hNodup
    have hSubRep : ∀ (t : Fin n) (e f : Finset (Fin n)),
        e.image Fin.castSucc ⊆ f.image (fc1iRepVert t) ↔ t ∉ e ∧ e ⊆ f := by
      intro t e f
      constructor
      · intro hsub
        refine ⟨fun hte => ?_, fun w hwe => ?_⟩
        · have hm := hsub (Finset.mem_image_of_mem Fin.castSucc hte)
          exact ((hMem_cast_rep t t f).mp hm).1 rfl
        · have hm := hsub (Finset.mem_image_of_mem Fin.castSucc hwe)
          exact ((hMem_cast_rep t w f).mp hm).2
      · rintro ⟨ht_not, he_sub⟩ v' hv'
        rcases Finset.mem_image.mp hv' with ⟨w, hwe, rfl⟩
        have hwt : w ≠ t := fun h => ht_not (h ▸ hwe)
        exact (hMem_cast_rep t w f).mpr ⟨hwt, he_sub hwe⟩
    have hOldMult : ∀ e : Finset (Fin n), e.card = 2 →
        (tris'.filter (fun f' => decide (e.image Fin.castSucc ⊆ f'))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e he_card
      rw [hTris'Def, List.filter_flatMap, List.length_flatMap]
      refine hSum10 tris (fun f => decide (e ⊆ f)) _ (fun f _ => ?_)
      by_cases hff0 : f = f₀
      · subst hff0
        dsimp only [emit]
        simp only [↓reduceIte]
        by_cases he_sub : e ⊆ f₀
        · have hcard1 : (f₀ \ e).card = 1 := by
            rw [Finset.card_sdiff_of_subset he_sub, hf₀_card, he_card]
          rcases Finset.card_eq_one.mp hcard1 with ⟨u₀, hu₀_eq⟩
          have hu₀_in : u₀ ∈ f₀ \ e := by rw [hu₀_eq]; exact Finset.mem_singleton_self u₀
          have hu₀_f0 : u₀ ∈ f₀ := (Finset.mem_sdiff.mp hu₀_in).1
          have hNotMemIff : ∀ t ∈ f₀, t ∉ e ↔ t = u₀ := by
            intro t ht
            have hiff : t ∈ f₀ \ e ↔ t = u₀ := by rw [hu₀_eq, Finset.mem_singleton]
            rw [Finset.mem_sdiff] at hiff
            exact ⟨fun hne => hiff.mp ⟨ht, hne⟩, fun hEq => (hiff.mpr hEq).2⟩
          have hx_iff : decide (e.image Fin.castSucc ⊆ f₀.image (fc1iRepVert x)) = decide (x = u₀) := by
            simp only [decide_eq_decide]
            rw [hSubRep, and_iff_left he_sub, hNotMemIff x (by simp only [f₀, Finset.mem_insert, true_or])]
          have hy_iff : decide (e.image Fin.castSucc ⊆ f₀.image (fc1iRepVert y)) = decide (y = u₀) := by
            simp only [decide_eq_decide]
            rw [hSubRep, and_iff_left he_sub, hNotMemIff y (by simp only [f₀, Finset.mem_insert, true_or, or_true])]
          have hz_iff : decide (e.image Fin.castSucc ⊆ f₀.image (fc1iRepVert z)) = decide (z = u₀) := by
            simp only [decide_eq_decide]
            rw [hSubRep, and_iff_left he_sub, hNotMemIff z (by simp only [f₀, Finset.mem_insert, Finset.mem_singleton, or_true])]
          simp only [List.filter_cons, List.filter_nil, hx_iff, hy_iff, hz_iff, he_sub, decide_true, ↓reduceIte]
          dsimp only [f₀] at hu₀_f0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_f0
          rcases hu₀_f0 with rfl | rfl | rfl
          · simp only [decide_true, hxy.symm, hxz.symm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
          · simp only [hxy, hyz.symm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
          · simp only [hxz, hyz, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
        · have hx_f : decide (e.image Fin.castSucc ⊆ f₀.image (fc1iRepVert x)) = false := by
            simp only [decide_eq_false_iff_not, hSubRep, he_sub, and_false, not_false_eq_true]
          have hy_f : decide (e.image Fin.castSucc ⊆ f₀.image (fc1iRepVert y)) = false := by
            simp only [decide_eq_false_iff_not, hSubRep, he_sub, and_false, not_false_eq_true]
          have hz_f : decide (e.image Fin.castSucc ⊆ f₀.image (fc1iRepVert z)) = false := by
            simp only [decide_eq_false_iff_not, hSubRep, he_sub, and_false, not_false_eq_true]
          simp only [List.filter_cons, List.filter_nil, hx_f, hy_f, hz_f, he_sub,
            decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      · dsimp only [emit]
        simp only [hff0, ↓reduceIte]
        have hcs_iff : decide (e.image Fin.castSucc ⊆ f.image Fin.castSucc) = decide (e ⊆ f) := by
          simp only [Finset.image_subset_image_iff hInj_cs]
        simp only [List.filter_cons, List.filter_nil, hcs_iff]
        cases decide (e ⊆ f) <;> rfl
    have hSpokeMult : ∀ w : Fin n,
        (tris'.filter (fun f' => decide (({Fin.last n, Fin.castSucc w} : Finset (Fin (n + 1))) ⊆ f'))).length =
          if w = x ∨ w = y ∨ w = z then 2 else 0 := by
      intro w
      let s_w : Finset (Fin (n + 1)) := {Fin.last n, Fin.castSucc w}
      rw [hTris'Def, List.filter_flatMap]
      have hRed := hFlatFilter tris (fun f => decide (f = f₀))
        (fun f => (emit f).filter (fun f' => decide (s_w ⊆ f'))) (by
          intro f _ hneq
          have hne : f ≠ f₀ := of_decide_eq_false hneq
          dsimp only [emit]
          simp only [hne, ↓reduceIte]
          have hnot : ¬ (s_w ⊆ f.image Fin.castSucc) := fun hsub =>
            hNotMem_last_cast f (hsub (by simp only [s_w, Finset.mem_insert, true_or]))
          simp only [List.filter_cons, List.filter_nil, hnot, decide_false, Bool.false_eq_true, ↓reduceIte])
      rw [hRed, hFilterEqNodup tris f₀ hNodup hf₀, List.flatMap_singleton, hEmit_f0]
      have hSubTx : s_w ⊆ T_x ↔ w = y ∨ w = z := by
        simp only [s_w, T_x, y', z', Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_insert, Finset.mem_singleton, true_or, true_and,
          Fin.castSucc_ne_last w, false_or, Fin.castSucc_inj]
      have hSubTy : s_w ⊆ T_y ↔ w = x ∨ w = z := by
        simp only [s_w, T_y, x', z', Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_and,
          Fin.castSucc_ne_last w, false_or, Fin.castSucc_inj]
      have hSubTz : s_w ⊆ T_z ↔ w = x ∨ w = y := by
        simp only [s_w, T_z, x', y', Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_insert, Finset.mem_singleton, or_true, true_and,
          Fin.castSucc_ne_last w, or_false, Fin.castSucc_inj]
      have hdTx : decide (s_w ⊆ T_x) = decide (w = y ∨ w = z) := decide_eq_decide.mpr hSubTx
      have hdTy : decide (s_w ⊆ T_y) = decide (w = x ∨ w = z) := decide_eq_decide.mpr hSubTy
      have hdTz : decide (s_w ⊆ T_z) = decide (w = x ∨ w = y) := decide_eq_decide.mpr hSubTz
      simp only [List.filter_cons, List.filter_nil, hdTx, hdTy, hdTz]
      by_cases hwx : w = x
      · subst hwx
        simp only [hxy, hxz, or_self, true_or, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      · by_cases hwy : w = y
        · subst hwy
          simp only [hxy.symm, hyz, or_self, true_or, or_true, decide_false, decide_true,
            Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        · by_cases hwz : w = z
          · subst hwz
            simp only [hxz.symm, hyz.symm, or_self, or_true, decide_false, decide_true,
              Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
          · simp only [hwx, hwy, hwz, or_self, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_nil]

    let E'_cast : Finset (Finset (Fin (n + 1))) :=
      (surf2Edges n tris).image (fun e => e.image Fin.castSucc)
    let E'_new : Finset (Finset (Fin (n + 1))) :=
      {{Fin.last n, x'}, {Fin.last n, y'}, {Fin.last n, z'}}
    have hEdgesEq' : surf2Edges (n + 1) tris' = E'_cast ∪ E'_new := by
      ext e'
      rw [Finset.mem_union]
      constructor
      · intro he'
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        rcases he' with ⟨he'_card, f', hf', he'_sub⟩
        have hpos : 0 < (tris'.filter (fun g' => decide (e' ⊆ g'))).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hf', decide_eq_true he'_sub⟩)
        by_cases hme' : Fin.last n ∈ e'
        · right
          have hc1 : (e'.erase (Fin.last n)).card = 1 := by
            rw [Finset.card_erase_of_mem hme', he'_card]
          rcases Finset.card_eq_one.mp hc1 with ⟨v', hv'_eq⟩
          have hv'_mem : v' ∈ e'.erase (Fin.last n) := by
            rw [hv'_eq]; exact Finset.mem_singleton_self v'
          have hv'_ne : v' ≠ Fin.last n := Finset.ne_of_mem_erase hv'_mem
          have hEqCast : ∃ w : Fin n, v' = Fin.castSucc w :=
            Fin.lastCases (fun h => absurd rfl h) (fun w _ => ⟨w, rfl⟩) v' hv'_ne
          rcases hEqCast with ⟨w, rfl⟩
          have he'_form : e' = {Fin.last n, Fin.castSucc w} := by
            rw [← Finset.insert_erase hme', hv'_eq]
          rw [he'_form] at hpos ⊢
          rw [hSpokeMult w] at hpos
          by_cases hcond : w = x ∨ w = y ∨ w = z
          · dsimp only [E'_new, x', y', z']
            rcases hcond with rfl | rfl | rfl <;>
              simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · simp only [hcond, ↓reduceIte] at hpos
            omega
        · left
          let e : Finset (Fin n) := Finset.univ.filter (fun u => Fin.castSucc u ∈ e')
          have he_img : e.image Fin.castSucc = e' := by
            ext q'
            refine Fin.lastCases ?_ (fun u => ?_) q'
            · simp only [hme', iff_false]
              exact hNotMem_last_cast e
            · simp only [hInj_cs.mem_finset_image, e, Finset.mem_filter, Finset.mem_univ, true_and]
          have he_card : e.card = 2 := by
            have hc := Finset.card_image_of_injective e hInj_cs
            rw [he_img, he'_card] at hc
            exact hc.symm
          rw [← he_img, hOldMult e he_card] at hpos
          rcases List.length_pos_iff_exists_mem.mp hpos with ⟨f, hf_flt⟩
          rcases List.mem_filter.mp hf_flt with ⟨hf, hsub_dec⟩
          have he_edges : e ∈ surf2Edges n tris := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨he_card, f, hf, of_decide_eq_true hsub_dec⟩
          exact Finset.mem_image.mpr ⟨e, he_edges, he_img⟩
      · rintro (h_cast | h_new)
        · simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_image.mp h_cast with ⟨e, he_mem, rfl⟩
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
          rcases he_mem with ⟨he_card, f, hf, he_sub⟩
          have hpos : 0 < (tris.filter (fun g => decide (e ⊆ g))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true he_sub⟩)
          rw [← hOldMult e he_card] at hpos
          rcases List.length_pos_iff_exists_mem.mp hpos with ⟨f', hf'_flt⟩
          rcases List.mem_filter.mp hf'_flt with ⟨hf', hsub_dec⟩
          exact ⟨by rw [Finset.card_image_of_injective _ hInj_cs, he_card],
            f', hf', of_decide_eq_true hsub_dec⟩
        · simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [E'_new] at h_new
          simp only [Finset.mem_insert, Finset.mem_singleton] at h_new
          rcases h_new with rfl | rfl | rfl
          · exact ⟨Finset.card_pair hx'm.symm, T_y, hTy_mem, by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> simp only [T_y, Finset.mem_insert, true_or, or_true]⟩
          · exact ⟨Finset.card_pair hy'm.symm, T_x, hTx_mem, by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> simp only [T_x, Finset.mem_insert, true_or, or_true]⟩
          · exact ⟨Finset.card_pair hz'm.symm, T_x, hTx_mem, by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl <;> simp only [T_x, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩

    have hDisjEdges : Disjoint E'_cast E'_new := by
      rw [Finset.disjoint_left]
      intro e' he'_cast he'_new
      rcases Finset.mem_image.mp he'_cast with ⟨e, _, rfl⟩
      have hm_in : Fin.last n ∈ e.image Fin.castSucc := by
        dsimp only [E'_new] at he'_new
        simp only [Finset.mem_insert, Finset.mem_singleton] at he'_new
        rcases he'_new with hEq | hEq | hEq <;> rw [hEq] <;> simp only [Finset.mem_insert, true_or]
      exact hNotMem_last_cast e hm_in
    have hSpokeInj : ∀ a b : Fin n,
        ({Fin.last n, Fin.castSucc a} : Finset (Fin (n + 1))) =
          {Fin.last n, Fin.castSucc b} → a = b := by
      intro a b hEq
      have ha_in : Fin.castSucc a ∈ ({Fin.last n, Fin.castSucc b} : Finset (Fin (n + 1))) := by
        rw [← hEq]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_ne_last a, false_or] at ha_in
      exact Fin.castSucc_inj.mp ha_in
    have hCardNew : E'_new.card = 3 := by
      dsimp only [E'_new, x', y', z']
      have h1 : ({Fin.last n, Fin.castSucc x} : Finset (Fin (n + 1))) ∉
          ({{Fin.last n, Fin.castSucc y}, {Fin.last n, Fin.castSucc z}} :
            Finset (Finset (Fin (n + 1)))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxy (hSpokeInj x y h), fun h => hxz (hSpokeInj x z h)⟩
      have h2 : ({Fin.last n, Fin.castSucc y} : Finset (Fin (n + 1))) ≠
          {Fin.last n, Fin.castSucc z} :=
        fun h => hyz (hSpokeInj y z h)
      rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
    have hCardCast : E'_cast.card = (surf2Edges n tris).card :=
      Finset.card_image_of_injective _ (Finset.image_injective hInj_cs)
    have hEdgesCard' : (surf2Edges (n + 1) tris').card = (surf2Edges n tris).card + 3 := by
      rw [hEdgesEq', Finset.card_union_of_disjoint hDisjEdges, hCardCast, hCardNew]

    have hMultNew2 : ∀ e' ∈ E'_new, (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro e' he'
      dsimp only [E'_new, x', y', z'] at he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl
      · simpa only [true_or, ↓reduceIte] using hSpokeMult x
      · simpa only [true_or, or_true, ↓reduceIte] using hSpokeMult y
      · simpa only [or_true, ↓reduceIte] using hSpokeMult z
    have hMult2Imp : (∀ e ∈ surf2Edges n tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris',
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro hAll2 e' he'
      rw [hEdgesEq'] at he'
      rcases Finset.mem_union.mp he' with h_cast | h_new
      · rcases Finset.mem_image.mp h_cast with ⟨e, he, rfl⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
        rw [hOldMult e he_card]
        exact hAll2 e he
      · exact hMultNew2 e' h_new
    have hMult12Imp : (∀ e ∈ surf2Edges n tris,
        (tris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
        ∀ e' ∈ surf2Edges (n + 1) tris',
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 1 ∨
          (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
      intro hAll12 e' he'
      rw [hEdgesEq'] at he'
      rcases Finset.mem_union.mp he' with h_cast | h_new
      · rcases Finset.mem_image.mp h_cast with ⟨e, he, rfl⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he).2.1
        rw [hOldMult e he_card]
        exact hAll12 e he
      · exact Or.inr (hMultNew2 e' h_new)
    have hBdryIff : ∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc := by
      intro e'
      simp only [surf2BdryEdges, Finset.mem_filter]
      constructor
      · rintro ⟨he'_ed, he'_len1⟩
        rw [hEdgesEq'] at he'_ed
        rcases Finset.mem_union.mp he'_ed with h_cast | h_new
        · rcases Finset.mem_image.mp h_cast with ⟨e, he_ed, rfl⟩
          have he_card : e.card = 2 := (Finset.mem_filter.mp he_ed).2.1
          rw [hOldMult e he_card] at he'_len1
          exact ⟨e, ⟨he_ed, he'_len1⟩, rfl⟩
        · rw [hMultNew2 e' h_new] at he'_len1
          omega
      · rintro ⟨e, ⟨he_ed, he_len1⟩, rfl⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_ed).2.1
        refine ⟨?_, ?_⟩
        · rw [hEdgesEq']
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he_ed)
        · rw [hOldMult e he_card]
          exact he_len1
    have hLiftBdryWalk : ∀ a b : Fin n,
        Relation.ReflTransGen (fun p q => ∃ e ∈ surf2BdryEdges n tris, p ∈ e ∧ q ∈ e) a b →
        Relation.ReflTransGen
          (fun p' q' => ∃ e' ∈ surf2BdryEdges (n + 1) tris', p' ∈ e' ∧ q' ∈ e')
          (Fin.castSucc a) (Fin.castSucc b) := by
      intro a b hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih =>
        rcases hstep with ⟨e, he_b, ha_e, hc_e⟩
        exact Relation.ReflTransGen.head ⟨e.image Fin.castSucc,
          (hBdryIff _).mpr ⟨e, he_b, rfl⟩,
          Finset.mem_image_of_mem _ ha_e, Finset.mem_image_of_mem _ hc_e⟩ ih
    have hBdryWalkImp : (∀ u : Fin n, (∃ e ∈ surf2BdryEdges n tris, u ∈ e) →
          ∀ v : Fin n, (∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            Relation.ReflTransGen
              (fun a b => ∃ e ∈ surf2BdryEdges n tris, a ∈ e ∧ b ∈ e) u v) →
        ∀ u' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', u' ∈ e') →
          ∀ v' : Fin (n + 1), (∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            Relation.ReflTransGen
              (fun a b => ∃ e' ∈ surf2BdryEdges (n + 1) tris', a ∈ e' ∧ b ∈ e') u' v' := by
      intro hWalk u' ⟨eu', heu'_b, hu'_in⟩ v' ⟨ev', hev'_b, hv'_in⟩
      rcases (hBdryIff eu').mp heu'_b with ⟨eu, heu_b, rfl⟩
      rcases (hBdryIff ev').mp hev'_b with ⟨ev, hev_b, rfl⟩
      rcases Finset.mem_image.mp hu'_in with ⟨u, hu_in, rfl⟩
      rcases Finset.mem_image.mp hv'_in with ⟨v, hv_in, rfl⟩
      exact hLiftBdryWalk u v (hWalk u ⟨eu, heu_b, hu_in⟩ v ⟨ev, hev_b, hv_in⟩)
    exact ⟨hEdgesCard', hMult2Imp, hMult12Imp, hBdryIff, hBdryWalkImp⟩

  
  have h1DRelabel : ∀ (E : List (Finset (Fin n))),
      let E' := E.map (fun s => s.image Fin.castSucc)
      let V := Finset.univ.filter (fun u : Fin n => ∃ s ∈ E, u ∈ s)
      let V' := Finset.univ.filter (fun u' : Fin (n + 1) => ∃ s' ∈ E', u' ∈ s')
      V' = V.image Fin.castSucc ∧
      (∀ u : Fin n,
        (E'.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
          (E.filter (fun s => decide (u ∈ s))).length) ∧
      (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card =
        (V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card ∧
      (IsSimpleGraphConn V E → IsSimpleGraphConn V' E') := by
    intro E E' V V'
    have hVEq : V' = V.image Fin.castSucc := by
      ext u'
      refine Fin.lastCases ?_ (fun u => ?_) u'
      · simp only [V', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s', hs', hm_in⟩
          rcases List.mem_map.mp hs' with ⟨s, _, rfl⟩
          exact absurd hm_in (hNotMem_last_cast s)
        · intro hm_in
          exact absurd hm_in (hNotMem_last_cast V)
      · simp only [V', V, Finset.mem_filter, Finset.mem_univ, true_and,
          hInj_cs.mem_finset_image, E', List.mem_map]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hu_in⟩
          exact ⟨s, hs, hInj_cs.mem_finset_image.mp hu_in⟩
        · rintro ⟨s, hs, hu⟩
          exact ⟨s.image Fin.castSucc, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hu⟩
    have hDeg : ∀ u : Fin n,
        (E'.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
          (E.filter (fun s => decide (u ∈ s))).length := by
      intro u
      dsimp only [E']
      rw [List.filter_map, List.length_map]
      have hPredEq : ((fun s' : Finset (Fin (n + 1)) => decide (Fin.castSucc u ∈ s')) ∘
          (fun s : Finset (Fin n) => s.image Fin.castSucc)) =
          (fun s : Finset (Fin n) => decide (u ∈ s)) := by
        funext s
        simp only [Function.comp_apply, hInj_cs.mem_finset_image]
      rw [hPredEq]
    have hCard1 :
        (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card =
          (V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card := by
      have hFltEq : V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
          (V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).image Fin.castSucc := by
        ext u'
        refine Fin.lastCases ?_ (fun u => ?_) u'
        · simp only [Finset.mem_filter, hVEq]
          exact ⟨fun h => absurd h.1 (hNotMem_last_cast V),
            fun h => absurd h (hNotMem_last_cast _)⟩
        · simp only [Finset.mem_filter, hVEq, hInj_cs.mem_finset_image, hDeg u]
      rw [hFltEq, Finset.card_image_of_injective _ hInj_cs]
    have hLiftRelWalk : ∀ a b : Fin n,
        Relation.ReflTransGen (fun p q => ∃ s ∈ E, p ∈ s ∧ q ∈ s) a b →
        Relation.ReflTransGen (fun p' q' => ∃ s' ∈ E', p' ∈ s' ∧ q' ∈ s')
          (Fin.castSucc a) (Fin.castSucc b) := by
      intro a b hw
      induction hw using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hstep _ ih =>
        rcases hstep with ⟨s, hs, ha_s, hc_s⟩
        exact Relation.ReflTransGen.head ⟨s.image Fin.castSucc,
          List.mem_map_of_mem hs,
          Finset.mem_image_of_mem _ ha_s, Finset.mem_image_of_mem _ hc_s⟩ ih
    have hConn : IsSimpleGraphConn V E → IsSimpleGraphConn V' E' := by
      rintro ⟨⟨u₀, hu₀⟩, hWalk⟩
      refine ⟨⟨Fin.castSucc u₀, by rw [hVEq]; exact Finset.mem_image_of_mem _ hu₀⟩, ?_⟩
      intro a' ha' b' hb'
      rw [hVEq] at ha' hb'
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      exact hLiftRelWalk a b (hWalk a ha b hb)
    exact ⟨hVEq, hDeg, hCard1, hConn⟩

  let sub1 : Fin n → Fin n → Finset (Fin n) → List (Finset (Fin (n + 1))) := fun p q s =>
    if s = ({p, q} : Finset (Fin n)) then
      [{Fin.last n, Fin.castSucc p}, {Fin.last n, Fin.castSucc q}]
    else
      [s.image Fin.castSucc]

  have h1DSubdiv : ∀ (p q : Fin n) (E : List (Finset (Fin n))),
      p ≠ q →
      E.Nodup →
      ({p, q} : Finset (Fin n)) ∈ E →
      let E' := E.flatMap (sub1 p q)
      let V := Finset.univ.filter (fun u : Fin n => ∃ s ∈ E, u ∈ s)
      let V' := Finset.univ.filter (fun u' : Fin (n + 1) => ∃ s' ∈ E', u' ∈ s')
      V' = insert (Fin.last n) (V.image Fin.castSucc) ∧
      (E'.filter (fun s' => decide (Fin.last n ∈ s'))).length = 2 ∧
      (∀ u : Fin n,
        (E'.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
          (E.filter (fun s => decide (u ∈ s))).length) ∧
      (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card =
        (V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card ∧
      (IsSimpleGraphConn V E → IsSimpleGraphConn V' E') := by
    intro p q E hpq hENd hMemPQ E' V V'
    have hMemMP : ({Fin.last n, Fin.castSucc p} : Finset (Fin (n + 1))) ∈ E' := by
      dsimp only [E']
      rw [List.mem_flatMap]
      exact ⟨{p, q}, hMemPQ, by dsimp only [sub1]; simp only [↓reduceIte, List.mem_cons, true_or]⟩
    have hMemMQ : ({Fin.last n, Fin.castSucc q} : Finset (Fin (n + 1))) ∈ E' := by
      dsimp only [E']
      rw [List.mem_flatMap]
      exact ⟨{p, q}, hMemPQ, by dsimp only [sub1]; simp only [↓reduceIte, List.mem_cons, true_or, or_true]⟩
    have hVEq : V' = insert (Fin.last n) (V.image Fin.castSucc) := by
      ext u'
      refine Fin.lastCases ?_ (fun u => ?_) u'
      · simp only [V', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, true_or, iff_true]
        exact ⟨{Fin.last n, Fin.castSucc p}, hMemMP, by simp only [Finset.mem_insert, true_or]⟩
      · simp only [V', V, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.castSucc_ne_last u, false_or,
          hInj_cs.mem_finset_image]
        constructor
        · rintro ⟨s', hs', hu_in⟩
          dsimp only [E'] at hs'
          rw [List.mem_flatMap] at hs'
          rcases hs' with ⟨s, hs, hs'_in⟩
          dsimp only [sub1] at hs'_in
          split_ifs at hs'_in with hspq
          · subst hspq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'_in
            rcases hs'_in with rfl | rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_ne_last u,
                false_or, Fin.castSucc_inj] at hu_in
              subst hu_in
              exact ⟨{u, q}, hs, by simp only [Finset.mem_insert, true_or]⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_ne_last u,
                false_or, Fin.castSucc_inj] at hu_in
              subst hu_in
              exact ⟨{p, u}, hs, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩
          · simp only [List.mem_singleton] at hs'_in
            subst hs'_in
            exact ⟨s, hs, hInj_cs.mem_finset_image.mp hu_in⟩
        · rintro ⟨s, hs, hu_s⟩
          by_cases hspq : s = {p, q}
          · subst hspq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
            rcases hu_s with rfl | rfl
            · exact ⟨{Fin.last n, Fin.castSucc u}, hMemMP,
                by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩
            · exact ⟨{Fin.last n, Fin.castSucc u}, hMemMQ,
                by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩
          · refine ⟨s.image Fin.castSucc, ?_, Finset.mem_image_of_mem _ hu_s⟩
            dsimp only [E']
            rw [List.mem_flatMap]
            exact ⟨s, hs, by dsimp only [sub1]; simp only [hspq, ↓reduceIte, List.mem_singleton]⟩
    have hDegM : (E'.filter (fun s' => decide (Fin.last n ∈ s'))).length = 2 := by
      dsimp only [E']
      rw [List.filter_flatMap]
      have hRed := hFlatFilter E (fun s => decide (s = {p, q}))
        (fun s => (sub1 p q s).filter (fun s' => decide (Fin.last n ∈ s'))) (by
          intro s _ hneq
          have hne : s ≠ {p, q} := of_decide_eq_false hneq
          dsimp only [sub1]
          simp only [hne, ↓reduceIte, List.filter_cons, List.filter_nil,
            hNotMem_last_cast s, decide_false, Bool.false_eq_true])
      rw [hRed, hFilterEqNodup E {p, q} hENd hMemPQ, List.flatMap_singleton]
      dsimp only [sub1]
      simp only [↓reduceIte, List.filter_cons, List.filter_nil, Finset.mem_insert,
        true_or, decide_true, List.length_cons, List.length_nil]
    have hDegCast : ∀ u : Fin n,
        (E'.filter (fun s' => decide (Fin.castSucc u ∈ s'))).length =
          (E.filter (fun s => decide (u ∈ s))).length := by
      intro u
      dsimp only [E']
      rw [List.filter_flatMap, List.length_flatMap]
      refine hSum10 E (fun s => decide (u ∈ s)) _ (fun s _ => ?_)
      dsimp only [sub1]
      by_cases hspq : s = {p, q}
      · subst hspq
        simp only [↓reduceIte]
        have hup : decide (Fin.castSucc u ∈ ({Fin.last n, Fin.castSucc p} : Finset (Fin (n + 1)))) =
            decide (u = p) := by
          simp only [Finset.mem_insert, Finset.mem_singleton,
            Fin.castSucc_ne_last u, false_or, Fin.castSucc_inj]
        have huq : decide (Fin.castSucc u ∈ ({Fin.last n, Fin.castSucc q} : Finset (Fin (n + 1)))) =
            decide (u = q) := by
          simp only [Finset.mem_insert, Finset.mem_singleton,
            Fin.castSucc_ne_last u, false_or, Fin.castSucc_inj]
        simp only [List.filter_cons, List.filter_nil, hup, huq]
        by_cases h1 : u = p
        · subst h1
          simp only [Finset.mem_insert, true_or, decide_true, hpq, decide_false,
            Bool.false_eq_true, ↓reduceIte, List.length_singleton]
        · by_cases h2 : u = q
          · subst h2
            simp only [Finset.mem_insert, Finset.mem_singleton, or_true, h1, decide_false,
              decide_true, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
          · simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, or_self,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      · simp only [hspq, ↓reduceIte]
        have hcs : decide (Fin.castSucc u ∈ s.image Fin.castSucc) = decide (u ∈ s) := by
          simp only [hInj_cs.mem_finset_image]
        rw [List.filter_cons, List.filter_nil, hcs]
        cases decide (u ∈ s) <;> rfl
    have hCard1 :
        (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card =
          (V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card := by
      have hFltEq : V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
          (V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).image Fin.castSucc := by
        ext u'
        refine Fin.lastCases ?_ (fun u => ?_) u'
        · simp only [Finset.mem_filter, hDegM, OfNat.ofNat_ne_one, and_false, false_iff]
          exact hNotMem_last_cast _
        · simp only [Finset.mem_filter, hVEq, Finset.mem_insert, Fin.castSucc_ne_last u,
            false_or, hInj_cs.mem_finset_image, hDegCast u]
      rw [hFltEq, Finset.card_image_of_injective _ hInj_cs]
    have hConn : IsSimpleGraphConn V E → IsSimpleGraphConn V' E' := by
      intro hC
      let R₁ : Fin n → Fin n → Prop := fun a b => ∃ s ∈ E, a ∈ s ∧ b ∈ s
      let R₁' : Fin (n + 1) → Fin (n + 1) → Prop := fun a' b' => ∃ s' ∈ E', a' ∈ s' ∧ b' ∈ s'
      have hSym₁' : ∀ a' b', R₁' a' b' → R₁' b' a' := fun _ _ ⟨s', hs', ha, hb⟩ => ⟨s', hs', hb, ha⟩
      have hHubPQ : ∀ u ∈ ({p, q} : Finset (Fin n)), R₁' (Fin.castSucc u) (Fin.last n) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨{Fin.last n, Fin.castSucc u}, hMemMP,
            by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
            by simp only [Finset.mem_insert, true_or]⟩
        · exact ⟨{Fin.last n, Fin.castSucc u}, hMemMQ,
            by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
            by simp only [Finset.mem_insert, true_or]⟩
      have hLiftStep : ∀ a b : Fin n, R₁ a b →
          Relation.ReflTransGen R₁' (Fin.castSucc a) (Fin.castSucc b) := by
        rintro a b ⟨s, hs, ha, hb⟩
        by_cases hspq : s = {p, q}
        · subst hspq
          exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (hHubPQ a ha))
            (Relation.ReflTransGen.single (hSym₁' _ _ (hHubPQ b hb)))
        · refine Relation.ReflTransGen.single ⟨s.image Fin.castSucc, ?_,
            Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
          dsimp only [E']
          rw [List.mem_flatMap]
          exact ⟨s, hs, by dsimp only [sub1]; simp only [hspq, ↓reduceIte, List.mem_singleton]⟩
      have hLiftWalk : ∀ a b : Fin n, Relation.ReflTransGen R₁ a b →
          Relation.ReflTransGen R₁' (Fin.castSucc a) (Fin.castSucc b) := by
        intro a b hw
        induction hw using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih => exact Relation.ReflTransGen.trans (hLiftStep _ _ hstep) ih
      have hp_V : p ∈ V := by
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨{p, q}, hMemPQ, by simp only [Finset.mem_insert, true_or]⟩
      have hToM : ∀ u' ∈ V', Relation.ReflTransGen R₁' u' (Fin.last n) := by
        intro u' hu'
        rw [hVEq] at hu'
        rcases Finset.mem_insert.mp hu' with rfl | hu_img
        · exact Relation.ReflTransGen.refl
        · rcases Finset.mem_image.mp hu_img with ⟨u, hu, rfl⟩
          exact Relation.ReflTransGen.tail
            (hLiftWalk u p (hC.2 u hu p hp_V))
            (hHubPQ p (by simp only [Finset.mem_insert, true_or]))
      refine ⟨⟨Fin.last n, by rw [hVEq]; exact Finset.mem_insert_self _ _⟩, ?_⟩
      intro a' ha' b' hb'
      exact Relation.ReflTransGen.trans (hToM a' ha') (hReflTransSymm hSym₁' (hToM b' hb'))
    exact ⟨hVEq, hDegM, hDegCast, hCard1, hConn⟩

  let E_m : List (Finset (Fin (n + 1))) := [{y', z'}, {x', z'}, {x', y'}]
  have h1DCycle3 :
      let V_m := Finset.univ.filter (fun u' : Fin (n + 1) => ∃ s' ∈ E_m, u' ∈ s')
      IsSimpleGraphConn V_m E_m ∧
      ∀ u' ∈ V_m, (E_m.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
    intro V_m
    have hVmEq : V_m = {x', y', z'} := by
      ext u'
      simp only [V_m, E_m, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨s', rfl | rfl | rfl, hu'⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨{x', y'}, Or.inr (Or.inr rfl), by simp only [Finset.mem_insert, true_or]⟩
        · exact ⟨{y', z'}, Or.inl rfl, by simp only [Finset.mem_insert, true_or]⟩
        · exact ⟨{y', z'}, Or.inl rfl, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true]⟩
    have hConnM : IsSimpleGraphConn V_m E_m := by
      let Rm : Fin (n + 1) → Fin (n + 1) → Prop := fun a' b' => ∃ s' ∈ E_m, a' ∈ s' ∧ b' ∈ s'
      have hSymM : ∀ a' b', Rm a' b' → Rm b' a' := fun _ _ ⟨s', hs', ha, hb⟩ => ⟨s', hs', hb, ha⟩
      have hToX : ∀ u' ∈ V_m, Relation.ReflTransGen Rm u' x' := by
        intro u' hu'
        rw [hVmEq] at hu'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with rfl | rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨{x', y'},
            by simp only [E_m, List.mem_cons, true_or, or_true],
            by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
            by simp only [Finset.mem_insert, true_or]⟩
        · exact Relation.ReflTransGen.single ⟨{x', z'},
            by simp only [E_m, List.mem_cons, true_or, or_true],
            by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
            by simp only [Finset.mem_insert, true_or]⟩
      refine ⟨⟨x', by rw [hVmEq]; simp only [Finset.mem_insert, true_or]⟩, ?_⟩
      intro a' ha' b' hb'
      exact Relation.ReflTransGen.trans (hToX a' ha') (hReflTransSymm hSymM (hToX b' hb'))
    have hDeg2 : ∀ u' ∈ V_m, (E_m.filter (fun s' => decide (u' ∈ s'))).length = 2 := by
      intro u' hu'
      rw [hVmEq] at hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      dsimp only [E_m]
      rcases hu' with rfl | rfl | rfl
      · simp only [List.filter_cons, List.filter_nil, Finset.mem_insert, Finset.mem_singleton,
          hx'y', hx'z', or_self, true_or, decide_false, decide_true, Bool.false_eq_true,
          ↓reduceIte, List.length_cons, List.length_nil]
      · simp only [List.filter_cons, List.filter_nil, Finset.mem_insert, Finset.mem_singleton,
          hx'y'.symm, hy'z', or_self, true_or, or_true, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      · simp only [List.filter_cons, List.filter_nil, Finset.mem_insert, Finset.mem_singleton,
          hx'z'.symm, hy'z'.symm, or_self, or_true, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
    exact ⟨hConnM, hDeg2⟩

  let lkE : Fin n → List (Finset (Fin n)) := fun v =>
    (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  let lkE' : Fin (n + 1) → List (Finset (Fin (n + 1))) := fun v' =>
    (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
  let locLk : Fin (n + 1) → Finset (Fin n) → List (Finset (Fin (n + 1))) := fun v' f =>
    ((emit f).filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})

  have hLkE'_eq : ∀ v' : Fin (n + 1), lkE' v' = tris.flatMap (locLk v') := by
    intro v'
    dsimp only [lkE', locLk]
    rw [hTris'Def, List.filter_flatMap, List.map_flatMap]

  have hPillar3 : tris.Nodup →
      surf2Verts (n + 1) tris' = insert (Fin.last n) ((surf2Verts n tris).image Fin.castSucc) →
      (∀ e' : Finset (Fin (n + 1)),
        e' ∈ surf2BdryEdges (n + 1) tris' ↔
          ∃ e ∈ surf2BdryEdges n tris, e' = e.image Fin.castSucc) →
      ((∀ v ∈ surf2Verts n tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
        ∀ v' ∈ surf2Verts (n + 1) tris',
          let lkEdges' := (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
          let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
          IsSimpleGraphConn lkVerts' lkEdges' ∧
          ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
      ((∀ v ∈ surf2Verts n tris,
          let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
          IsSimpleGraphConn lkVerts lkEdges ∧
          ((∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkVerts,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges n tris, v ∈ e) →
            ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) →
        ∀ v' ∈ surf2Verts (n + 1) tris',
          let lkEdges' := (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
          let lkVerts' := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges', u' ∈ s')
          IsSimpleGraphConn lkVerts' lkEdges' ∧
          ((∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            (lkVerts'.filter (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
            ∀ u' ∈ lkVerts',
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
              (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
          ((¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
            ∀ u' ∈ lkVerts', (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 2)) := by
    intro hNodup hVertsEq' hBdryIff
    have hLkENodup : ∀ v : Fin n, (lkE v).Nodup := by
      intro v
      dsimp only [lkE]
      refine List.Nodup.map_on ?_ (hNodup.filter _)
      intro f₁ hf₁ f₂ hf₂ hEq
      have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      have hIns₁ : insert v (f₁ \ {v}) = f₁ := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv₁]
      have hIns₂ : insert v (f₂ \ {v}) = f₂ := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv₂]
      rw [← hIns₁, ← hIns₂, hEq]

    have hLk_m : lkE' (Fin.last n) = E_m := by
      rw [hLkE'_eq (Fin.last n)]
      have hRed := hFlatFilter tris (fun f => decide (f = f₀)) (locLk (Fin.last n)) (by
        intro f _ hneq
        have hne : f ≠ f₀ := of_decide_eq_false hneq
        dsimp only [locLk, emit]
        simp only [hne, ↓reduceIte, List.filter_cons, List.filter_nil,
          hNotMem_last_cast f, decide_false, Bool.false_eq_true, List.map_nil])
      rw [hRed, hFilterEqNodup tris f₀ hNodup hf₀, List.flatMap_singleton]
      dsimp only [locLk]
      rw [hEmit_f0]
      have h1 : T_x \ {Fin.last n} = {y', z'} := hSdiff3_1 (Fin.last n) y' z' hy'm.symm hz'm.symm
      have h2 : T_y \ {Fin.last n} = {x', z'} := hSdiff3_2 x' (Fin.last n) z' hx'm.symm hz'm.symm
      have h3 : T_z \ {Fin.last n} = {x', y'} := hSdiff3_3 x' y' (Fin.last n) hx'm.symm hy'm.symm
      have hmTx : Fin.last n ∈ T_x := by simp only [T_x, Finset.mem_insert, true_or]
      have hmTy : Fin.last n ∈ T_y := by simp only [T_y, Finset.mem_insert, true_or, or_true]
      have hmTz : Fin.last n ∈ T_z := by simp only [T_z, Finset.mem_insert, Finset.mem_singleton, or_true]
      simp only [List.filter_cons, List.filter_nil, hmTx, hmTy, hmTz, decide_true, ↓reduceIte,
        List.map_cons, List.map_nil, h1, h2, h3, E_m]

    have hLk_corner : ∀ (v p q : Fin n),
        v ≠ p → v ≠ q → f₀ = {v, p, q} →
        locLk (Fin.castSucc v) f₀ = [{Fin.last n, Fin.castSucc p}, {Fin.last n, Fin.castSucc q}] →
        ({p, q} : Finset (Fin n)) ∈ lkE v ∧
        lkE' (Fin.castSucc v) = (lkE v).flatMap (sub1 p q) := by
      intro v p q hvp hvq hf0_vpq hLoc0
      have hv_f0 : v ∈ f₀ := by rw [hf0_vpq]; simp only [Finset.mem_insert, true_or]
      have hSdiff0 : f₀ \ {v} = {p, q} := by
        rw [hf0_vpq]
        exact hSdiff3_1 v p q hvp hvq
      have hMemPQ : ({p, q} : Finset (Fin n)) ∈ lkE v := by
        rw [← hSdiff0]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₀, decide_eq_true hv_f0⟩)
      refine ⟨hMemPQ, ?_⟩
      rw [hLkE'_eq (Fin.castSucc v)]
      have hRed := hFlatFilter tris (fun f => decide (v ∈ f)) (locLk (Fin.castSucc v)) (by
        intro f _ hnot_dec
        have hnot : v ∉ f := of_decide_eq_false hnot_dec
        have hne : f ≠ f₀ := fun h => hnot (h ▸ hv_f0)
        dsimp only [locLk, emit]
        simp only [hne, ↓reduceIte]
        have hnot' : Fin.castSucc v ∉ f.image Fin.castSucc :=
          fun hm => hnot (hInj_cs.mem_finset_image.mp hm)
        simp only [List.filter_cons, List.filter_nil, hnot', decide_false,
          Bool.false_eq_true, ↓reduceIte, List.map_nil])
      rw [hRed]
      dsimp only [lkE]
      rw [List.flatMap_map]
      refine List.flatMap_congr (fun f hf_flt => ?_)
      have hv_in : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_flt).2
      by_cases hff0 : f = f₀
      · subst hff0
        rw [hLoc0, hSdiff0]
        dsimp only [sub1]
        simp only [↓reduceIte]
      · have hNePQ : f \ {v} ≠ {p, q} := by
          intro hEq
          apply hff0
          have hIns : insert v (f \ {v}) = f := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_in]
          rw [← hIns, hEq, hf0_vpq]
        dsimp only [locLk, emit, sub1]
        have hv'_in : Fin.castSucc v ∈ f.image Fin.castSucc := Finset.mem_image_of_mem _ hv_in
        simp only [hff0, hNePQ, ↓reduceIte, List.filter_cons, List.filter_nil,
          hv'_in, decide_true, List.map_cons, List.map_nil]
        congr 1
        rw [Finset.image_sdiff f {v} hInj_cs, Finset.image_singleton]

    have hLk_x : ({z, y} : Finset (Fin n)) ∈ lkE x ∧
        lkE' x' = (lkE x).flatMap (sub1 z y) := by
      refine hLk_corner x z y hxz hxy (hPerm3_xzy x y z) ?_
      change locLk x' f₀ = [{Fin.last n, z'}, {Fin.last n, y'}]
      dsimp only [locLk]
      rw [hEmit_f0]
      have hnot1 : x' ∉ T_x := by
        simp only [T_x, Finset.mem_insert, Finset.mem_singleton, hx'm, hx'y', hx'z', or_self, not_false_eq_true]
      have hin2 : x' ∈ T_y := by simp only [T_y, Finset.mem_insert, true_or]
      have hin3 : x' ∈ T_z := by simp only [T_z, Finset.mem_insert, true_or]
      have hs2 : T_y \ {x'} = {Fin.last n, z'} := hSdiff3_1 x' (Fin.last n) z' hx'm hx'z'
      have hs3 : T_z \ {x'} = {Fin.last n, y'} :=
        (hSdiff3_1 x' y' (Fin.last n) hx'y' hx'm).trans (Finset.pair_comm y' (Fin.last n))
      simp only [List.filter_cons, List.filter_nil, hnot1, hin2, hin3, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hs2, hs3]

    have hLk_y : ({z, x} : Finset (Fin n)) ∈ lkE y ∧
        lkE' y' = (lkE y).flatMap (sub1 z x) := by
      refine hLk_corner y z x hyz hxy.symm (hPerm3_yzx x y z) ?_
      change locLk y' f₀ = [{Fin.last n, z'}, {Fin.last n, x'}]
      dsimp only [locLk]
      rw [hEmit_f0]
      have hin1 : y' ∈ T_x := by simp only [T_x, Finset.mem_insert, true_or, or_true]
      have hnot2 : y' ∉ T_y := by
        simp only [T_y, Finset.mem_insert, Finset.mem_singleton, hx'y'.symm, hy'm, hy'z', or_self, not_false_eq_true]
      have hin3 : y' ∈ T_z := by simp only [T_z, Finset.mem_insert, true_or, or_true]
      have hs1 : T_x \ {y'} = {Fin.last n, z'} := hSdiff3_2 (Fin.last n) y' z' hy'm hy'z'
      have hs3 : T_z \ {y'} = {Fin.last n, x'} :=
        (hSdiff3_2 x' y' (Fin.last n) hx'y'.symm hy'm).trans (Finset.pair_comm x' (Fin.last n))
      simp only [List.filter_cons, List.filter_nil, hin1, hnot2, hin3, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hs1, hs3]

    have hLk_z : ({y, x} : Finset (Fin n)) ∈ lkE z ∧
        lkE' z' = (lkE z).flatMap (sub1 y x) := by
      refine hLk_corner z y x hyz.symm hxz.symm (hPerm3_zyx x y z) ?_
      change locLk z' f₀ = [{Fin.last n, y'}, {Fin.last n, x'}]
      dsimp only [locLk]
      rw [hEmit_f0]
      have hin1 : z' ∈ T_x := by simp only [T_x, Finset.mem_insert, Finset.mem_singleton, or_true]
      have hin2 : z' ∈ T_y := by simp only [T_y, Finset.mem_insert, Finset.mem_singleton, or_true]
      have hnot3 : z' ∉ T_z := by
        simp only [T_z, Finset.mem_insert, Finset.mem_singleton, hx'z'.symm, hy'z'.symm, hz'm, or_self, not_false_eq_true]
      have hs1 : T_x \ {z'} = {Fin.last n, y'} := hSdiff3_3 (Fin.last n) y' z' hz'm hy'z'.symm
      have hs2 : T_y \ {z'} = {Fin.last n, x'} :=
        (hSdiff3_3 x' (Fin.last n) z' hx'z'.symm hz'm).trans (Finset.pair_comm x' (Fin.last n))
      simp only [List.filter_cons, List.filter_nil, hin1, hin2, hnot3, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hs1, hs2]

    have hLk_other : ∀ v : Fin n, v ≠ x → v ≠ y → v ≠ z →
        lkE' (Fin.castSucc v) = (lkE v).map (fun s => s.image Fin.castSucc) := by
      intro v hvx hvy hvz
      have hv_not_f0 : v ∉ f₀ := by
        dsimp only [f₀]
        simp only [Finset.mem_insert, Finset.mem_singleton, hvx, hvy, hvz, or_self, not_false_eq_true]
      rw [hLkE'_eq (Fin.castSucc v)]
      have hRed := hFlatFilter tris (fun f => decide (v ∈ f)) (locLk (Fin.castSucc v)) (by
        intro f _ hnot_dec
        have hnot : v ∉ f := of_decide_eq_false hnot_dec
        by_cases hff0 : f = f₀
        · subst hff0
          dsimp only [locLk]
          rw [hEmit_f0]
          have hn1 : Fin.castSucc v ∉ T_x := by
            simp only [T_x, y', z', Finset.mem_insert, Finset.mem_singleton,
              Fin.castSucc_ne_last v, Fin.castSucc_inj, hvy, hvz, or_self, not_false_eq_true]
          have hn2 : Fin.castSucc v ∉ T_y := by
            simp only [T_y, x', z', Finset.mem_insert, Finset.mem_singleton,
              Fin.castSucc_ne_last v, Fin.castSucc_inj, hvx, hvz, or_self, not_false_eq_true]
          have hn3 : Fin.castSucc v ∉ T_z := by
            simp only [T_z, x', y', Finset.mem_insert, Finset.mem_singleton,
              Fin.castSucc_ne_last v, Fin.castSucc_inj, hvx, hvy, or_self, not_false_eq_true]
          simp only [List.filter_cons, List.filter_nil, hn1, hn2, hn3,
            decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil]
        · dsimp only [locLk, emit]
          have hnot' : Fin.castSucc v ∉ f.image Fin.castSucc :=
            fun hm => hnot (hInj_cs.mem_finset_image.mp hm)
          simp only [hff0, ↓reduceIte, List.filter_cons, List.filter_nil,
            hnot', decide_false, Bool.false_eq_true, List.map_nil])
      rw [hRed]
      dsimp only [lkE]
      rw [List.map_map, hMapSingleton]
      refine List.flatMap_congr (fun f hf_flt => ?_)
      have hv_in : v ∈ f := of_decide_eq_true (List.mem_filter.mp hf_flt).2
      have hff0 : f ≠ f₀ := fun h => hv_not_f0 (h ▸ hv_in)
      dsimp only [locLk, emit]
      have hv'_in : Fin.castSucc v ∈ f.image Fin.castSucc := Finset.mem_image_of_mem _ hv_in
      simp only [hff0, ↓reduceIte, List.filter_cons, List.filter_nil, hv'_in, decide_true,
        List.map_cons, List.map_nil, Function.comp_apply]
      congr 1
      rw [Finset.image_sdiff f {v} hInj_cs, Finset.image_singleton]

    have hMemVertIff : ∀ v : Fin n,
        Fin.castSucc v ∈ surf2Verts (n + 1) tris' ↔ v ∈ surf2Verts n tris := by
      intro v
      rw [hVertsEq', Finset.mem_insert]
      simp only [Fin.castSucc_ne_last v, false_or, hInj_cs.mem_finset_image]
    have hNotBdryM : ¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', Fin.last n ∈ e' := by
      rintro ⟨e', he', hme'⟩
      rcases (hBdryIff e').mp he' with ⟨e, _, rfl⟩
      exact hNotMem_last_cast e hme'
    have hBdryVertIff : ∀ v : Fin n,
        (∃ e' ∈ surf2BdryEdges (n + 1) tris', Fin.castSucc v ∈ e') ↔
          (∃ e ∈ surf2BdryEdges n tris, v ∈ e) := by
      intro v
      constructor
      · rintro ⟨e', he', hv_in⟩
        rcases (hBdryIff e').mp he' with ⟨e, he, rfl⟩
        exact ⟨e, he, hInj_cs.mem_finset_image.mp hv_in⟩
      · rintro ⟨e, he, hv⟩
        exact ⟨e.image Fin.castSucc, (hBdryIff _).mpr ⟨e, he, rfl⟩,
          Finset.mem_image_of_mem _ hv⟩

    have hSubdivTrans : ∀ (v p q : Fin n),
        p ≠ q →
        ({p, q} : Finset (Fin n)) ∈ lkE v →
        lkE' (Fin.castSucc v) = (lkE v).flatMap (sub1 p q) →
        let E := lkE v
        let V := Finset.univ.filter (fun u : Fin n => ∃ s ∈ E, u ∈ s)
        let E' := lkE' (Fin.castSucc v)
        let V' := Finset.univ.filter (fun u' : Fin (n + 1) => ∃ s' ∈ E', u' ∈ s')
        (IsSimpleGraphConn V E → IsSimpleGraphConn V' E') ∧
        ((∀ u ∈ V, (E.filter (fun s => decide (u ∈ s))).length = 2) →
          ∀ u' ∈ V', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        (((V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ V,
            (E.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (E.filter (fun s => decide (u ∈ s))).length = 2) →
          (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ V',
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro v p q hpq hMemPQ hEqE E V E' V'
      have hSub := h1DSubdiv p q E hpq (hLkENodup v) hMemPQ
      dsimp only at hSub
      rw [← hEqE] at hSub
      rcases hSub with ⟨hVEq, hDegM, hDegCast, hCard1, hConn⟩
      refine ⟨hConn, ?_, ?_⟩
      · intro hAll2 u' hu'
        dsimp only [V', E'] at hu'
        rw [hVEq] at hu'
        rcases Finset.mem_insert.mp hu' with rfl | hu_img
        · exact hDegM
        · rcases Finset.mem_image.mp hu_img with ⟨u, hu, rfl⟩
          rw [hDegCast u]
          exact hAll2 u hu
      · rintro ⟨hc2, hAll12⟩
        refine ⟨by rw [hCard1, hc2], ?_⟩
        intro u' hu'
        dsimp only [V', E'] at hu'
        rw [hVEq] at hu'
        rcases Finset.mem_insert.mp hu' with rfl | hu_img
        · exact Or.inr hDegM
        · rcases Finset.mem_image.mp hu_img with ⟨u, hu, rfl⟩
          rw [hDegCast u]
          exact hAll12 u hu

    have hRelabelTrans : ∀ (v : Fin n),
        lkE' (Fin.castSucc v) = (lkE v).map (fun s => s.image Fin.castSucc) →
        let E := lkE v
        let V := Finset.univ.filter (fun u : Fin n => ∃ s ∈ E, u ∈ s)
        let E' := lkE' (Fin.castSucc v)
        let V' := Finset.univ.filter (fun u' : Fin (n + 1) => ∃ s' ∈ E', u' ∈ s')
        (IsSimpleGraphConn V E → IsSimpleGraphConn V' E') ∧
        ((∀ u ∈ V, (E.filter (fun s => decide (u ∈ s))).length = 2) →
          ∀ u' ∈ V', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        (((V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ V,
            (E.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (E.filter (fun s => decide (u ∈ s))).length = 2) →
          (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ V',
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro v hEqE E V E' V'
      have hRel := h1DRelabel E
      dsimp only at hRel
      rw [← hEqE] at hRel
      rcases hRel with ⟨hVEq, hDegCast, hCard1, hConn⟩
      refine ⟨hConn, ?_, ?_⟩
      · intro hAll2 u' hu'
        dsimp only [V', E'] at hu'
        rw [hVEq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDegCast u]
        exact hAll2 u hu
      · rintro ⟨hc2, hAll12⟩
        refine ⟨by rw [hCard1, hc2], ?_⟩
        intro u' hu'
        dsimp only [V', E'] at hu'
        rw [hVEq] at hu'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rw [hDegCast u]
        exact hAll12 u hu

    have hAnyCastTrans : ∀ (v : Fin n),
        let E := lkE v
        let V := Finset.univ.filter (fun u : Fin n => ∃ s ∈ E, u ∈ s)
        let E' := lkE' (Fin.castSucc v)
        let V' := Finset.univ.filter (fun u' : Fin (n + 1) => ∃ s' ∈ E', u' ∈ s')
        (IsSimpleGraphConn V E → IsSimpleGraphConn V' E') ∧
        ((∀ u ∈ V, (E.filter (fun s => decide (u ∈ s))).length = 2) →
          ∀ u' ∈ V', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
        (((V.filter (fun u => (E.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ V,
            (E.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (E.filter (fun s => decide (u ∈ s))).length = 2) →
          (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
          ∀ u' ∈ V',
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
            (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) := by
      intro v
      by_cases hvx : v = x
      · subst hvx; exact hSubdivTrans v z y hyz.symm hLk_x.1 hLk_x.2
      · by_cases hvy : v = y
        · subst hvy; exact hSubdivTrans v z x hxz.symm hLk_y.1 hLk_y.2
        · by_cases hvz : v = z
          · subst hvz; exact hSubdivTrans v y x hxy.symm hLk_z.1 hLk_z.2
          · exact hRelabelTrans v (hLk_other v hvx hvy hvz)

    constructor
    · intro hClosedLinks v'
      change v' ∈ surf2Verts (n + 1) tris' →
        (let E' := lkE' v'
         let V' := Finset.univ.filter (fun u' => ∃ s' ∈ E', u' ∈ s')
         IsSimpleGraphConn V' E' ∧
         ∀ u' ∈ V', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2)
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · intro _
        dsimp only
        rw [hLk_m]
        exact h1DCycle3
      · intro hv_mem
        have hv : v ∈ surf2Verts n tris := (hMemVertIff v).mp hv_mem
        obtain ⟨hC, hD2⟩ := hClosedLinks v hv
        obtain ⟨hConnT, hD2T, _⟩ := hAnyCastTrans v
        exact ⟨hConnT hC, hD2T hD2⟩
    · intro hDiskLinks v'
      change v' ∈ surf2Verts (n + 1) tris' →
        (let E' := lkE' v'
         let V' := Finset.univ.filter (fun u' => ∃ s' ∈ E', u' ∈ s')
         IsSimpleGraphConn V' E' ∧
         ((∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
           (V'.filter (fun u' => (E'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
           ∀ u' ∈ V',
             (E'.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
             (E'.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
         ((¬ ∃ e' ∈ surf2BdryEdges (n + 1) tris', v' ∈ e') →
           ∀ u' ∈ V', (E'.filter (fun s' => decide (u' ∈ s'))).length = 2))
      refine Fin.lastCases ?_ (fun v => ?_) v'
      · intro _
        dsimp only
        rw [hLk_m]
        exact ⟨h1DCycle3.1, fun hb => absurd hb hNotBdryM, fun _ => h1DCycle3.2⟩
      · intro hv_mem
        have hv : v ∈ surf2Verts n tris := (hMemVertIff v).mp hv_mem
        obtain ⟨hC, hBdryCase, hIntCase⟩ := hDiskLinks v hv
        obtain ⟨hConnT, hD2T, hD12T⟩ := hAnyCastTrans v
        refine ⟨hConnT hC, ?_, ?_⟩
        · intro hb'
          exact hD12T (hBdryCase ((hBdryVertIff v).mp hb'))
        · intro hnb'
          exact hD2T (hIntCase (fun hb => hnb' ((hBdryVertIff v).mpr hb)))

  
  constructor
  · rintro ⟨⟨_, hNodup, hCard3, hMult2All, hLinks⟩, hConn, hEuler2⟩
    obtain ⟨hNe', hNodup', hCard3', hLen', hVertsEq', hVertsCard', hConnImp⟩ :=
      hPillar1 hNodup hCard3
    obtain ⟨hEdgesCard', hMult2Imp, _, hBdryIff, _⟩ := hPillar2 hNodup
    obtain ⟨hLinksClosedImp, _⟩ := hPillar3 hNodup hVertsEq' hBdryIff
    have hEuler2' : ((surf2Verts (n + 1) tris').card : ℤ) -
        ((surf2Edges (n + 1) tris').card : ℤ) + (tris'.length : ℤ) = 2 := by
      rw [hVertsCard', hEdgesCard', hLen']
      push_cast
      linarith
    exact ⟨⟨hNe', hNodup', hCard3', hMult2Imp hMult2All, hLinksClosedImp hLinks⟩,
      hConnImp hConn, hEuler2'⟩
  · rintro ⟨_, hNodup, hCard3, hMult12All, hLinks, hConn, ⟨e₀, he₀⟩, hBdryWalk, hEuler1⟩
    obtain ⟨hNe', hNodup', hCard3', hLen', hVertsEq', hVertsCard', hConnImp⟩ :=
      hPillar1 hNodup hCard3
    obtain ⟨hEdgesCard', _, hMult12Imp, hBdryIff, hBdryWalkImp⟩ := hPillar2 hNodup
    obtain ⟨_, hLinksDiskImp⟩ := hPillar3 hNodup hVertsEq' hBdryIff
    have hEuler1' : ((surf2Verts (n + 1) tris').card : ℤ) -
        ((surf2Edges (n + 1) tris').card : ℤ) + (tris'.length : ℤ) = 1 := by
      rw [hVertsCard', hEdgesCard', hLen']
      push_cast
      linarith
    refine ⟨⟨hNe', hNodup', hCard3', hMult12Imp hMult12All, hLinksDiskImp hLinks,
      hConnImp hConn, ⟨e₀.image Fin.castSucc, (hBdryIff _).mpr ⟨e₀, he₀, rfl⟩⟩,
      hBdryWalkImp hBdryWalk, hEuler1'⟩, hBdryIff⟩

