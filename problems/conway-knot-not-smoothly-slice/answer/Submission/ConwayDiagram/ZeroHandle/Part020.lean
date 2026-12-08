import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part018
import Submission.ConwayDiagram.ZeroHandle.Part019

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_sd_vertex_link_conn_and_euler : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K₀ : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K₀ →
      let K₁ := zhSdLoopMan K₀
      ∀ u : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map (fun q => tetFinset q \ {u})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun s => s.card = 2 ∧ ∃ F ∈ lkTris, s ⊆ F)
        let lkVerts := Finset.univ.filter (fun w => ∃ F ∈ lkTris, w ∈ F)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) :=
by
  have test_J1 : ∀ {N : ℕ} (B V_A : Finset (Fin N)) (E_A : Finset (Finset (Fin N)))
      (lkTris : List (Finset (Fin N))),
      Disjoint B V_A →
      B.Nonempty →
      E_A.Nonempty →
      (∀ e ∈ E_A, e.card = 2 ∧ e ⊆ V_A) →
      (∀ a ∈ V_A, ∃ e ∈ E_A, a ∈ e) →
      lkTris.Nodup →
      (∀ F : Finset (Fin N), F ∈ lkTris ↔ ∃ b ∈ B, ∃ e ∈ E_A, F = insert b e) →
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ F ∈ lkTris, s ⊆ F)
      let lkVerts := Finset.univ.filter (fun w : Fin N => ∃ F ∈ lkTris, w ∈ F)
      IsSimpleGraphConn lkVerts lkTris ∧
      (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) =
        (B.card : ℤ) + (1 - (B.card : ℤ)) * ((V_A.card : ℤ) - (E_A.card : ℤ)) := by
    intro N B V_A E_A lkTris hDisj hB_ne hEA_ne hEA_spec hVA_cov hNodup hTris_iff lkEdgesSet lkVerts
    obtain ⟨b₀, hb₀⟩ := hB_ne
    obtain ⟨e₀, he₀⟩ := hEA_ne
    have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by rw [(hEA_spec e₀ he₀).1]; decide)
    obtain ⟨a₀, ha₀⟩ := he₀_ne
    have hb_not_VA : ∀ b ∈ B, b ∉ V_A := fun b hb => Finset.disjoint_left.mp hDisj hb
    have hb_not_e : ∀ b ∈ B, ∀ e ∈ E_A, b ∉ e :=
      fun b hb e he hbe => hb_not_VA b hb ((hEA_spec e he).2 hbe)
    have hTris_toFinset : lkTris.toFinset = (B ×ˢ E_A).image (fun p => insert p.1 p.2) := by
      ext F
      simp only [List.mem_toFinset, hTris_iff, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨b, hb, e, he, rfl⟩; exact ⟨b, e, ⟨hb, he⟩, rfl⟩
      · rintro ⟨b, e, ⟨hb, he⟩, rfl⟩; exact ⟨b, hb, e, he, rfl⟩
    have hTris_len : lkTris.length = B.card * E_A.card := by
      rw [← List.toFinset_card_of_nodup hNodup, hTris_toFinset, Finset.card_image_of_injOn,
          Finset.card_product]
      rintro ⟨b₁, e₁⟩ hp₁ ⟨b₂, e₂⟩ hp₂ hEq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      dsimp only at hEq
      have hb₁_in : b₁ ∈ insert b₂ e₂ := hEq ▸ Finset.mem_insert_self b₁ e₁
      have hb_eq : b₁ = b₂ := by
        rcases Finset.mem_insert.mp hb₁_in with rfl | h_in
        · rfl
        · exact absurd h_in (hb_not_e b₁ hp₁.1 e₂ hp₂.2)
      subst hb_eq
      have he_eq : e₁ = e₂ := by
        have h1 := Finset.erase_insert (hb_not_e b₁ hp₁.1 e₁ hp₁.2)
        have h2 := Finset.erase_insert (hb_not_e b₁ hp₁.1 e₂ hp₂.2)
        rw [← h1, ← h2, hEq]
      exact Prod.ext rfl he_eq
    have hVerts_eq : lkVerts = B ∪ V_A := by
      ext w
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hTris_iff, Finset.mem_union]
      constructor
      · rintro ⟨_, ⟨b, hb, e, he, rfl⟩, hw⟩
        rcases Finset.mem_insert.mp hw with rfl | hwe
        · exact Or.inl hb
        · exact Or.inr ((hEA_spec e he).2 hwe)
      · rintro (hb | ha)
        · exact ⟨insert w e₀, ⟨w, hb, e₀, he₀, rfl⟩, Finset.mem_insert_self w e₀⟩
        · obtain ⟨e, he, hae⟩ := hVA_cov w ha
          exact ⟨insert b₀ e, ⟨b₀, hb₀, e, he, rfl⟩, Finset.mem_insert_of_mem hae⟩
    have hVerts_card : lkVerts.card = B.card + V_A.card := by
      rw [hVerts_eq, Finset.card_union_of_disjoint hDisj]
    have hConn : IsSimpleGraphConn lkVerts lkTris := by
      let R : Fin N → Fin N → Prop := fun x y => ∃ F ∈ lkTris, x ∈ F ∧ y ∈ F
      have hSymm : ∀ {x y : Fin N}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨F, hF, h1, h2⟩
          exact (Relation.ReflTransGen.single ⟨F, hF, h2, h1⟩).trans ih
      have hTo_b0 : ∀ w ∈ lkVerts, Relation.ReflTransGen R b₀ w := by
        intro w hw
        rw [hVerts_eq] at hw
        rcases Finset.mem_union.mp hw with hb | ha
        · have hF0 : insert b₀ e₀ ∈ lkTris := (hTris_iff _).mpr ⟨b₀, hb₀, e₀, he₀, rfl⟩
          have hFw : insert w e₀ ∈ lkTris := (hTris_iff _).mpr ⟨w, hb, e₀, he₀, rfl⟩
          exact (Relation.ReflTransGen.single
            ⟨insert b₀ e₀, hF0, Finset.mem_insert_self b₀ e₀, Finset.mem_insert_of_mem ha₀⟩).trans
            (Relation.ReflTransGen.single
              ⟨insert w e₀, hFw, Finset.mem_insert_of_mem ha₀, Finset.mem_insert_self w e₀⟩)
        · obtain ⟨e, he, hwe⟩ := hVA_cov w ha
          have hFe : insert b₀ e ∈ lkTris := (hTris_iff _).mpr ⟨b₀, hb₀, e, he, rfl⟩
          exact Relation.ReflTransGen.single
            ⟨insert b₀ e, hFe, Finset.mem_insert_self b₀ e, Finset.mem_insert_of_mem hwe⟩
      refine ⟨⟨b₀, hVerts_eq ▸ Finset.mem_union_left _ hb₀⟩, fun u hu v hv => ?_⟩
      exact (hSymm (hTo_b0 u hu)).trans (hTo_b0 v hv)
    let E_join : Finset (Finset (Fin N)) := (B ×ˢ V_A).image (fun p => ({p.1, p.2} : Finset (Fin N)))
    have hEdges_eq : lkEdgesSet = E_A ∪ E_join := by
      ext s
      simp only [lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hs_card, F, hF, hs_sub⟩
        obtain ⟨b, hb, e, he, rfl⟩ := (hTris_iff F).mp hF
        by_cases hbs : b ∈ s
        · have hc1 : (s.erase b).card = 1 := by rw [Finset.card_erase_of_mem hbs, hs_card]
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
          have ha_er : a ∈ s.erase b := ha_eq ▸ Finset.mem_singleton_self a
          have ha_ne : a ≠ b := Finset.ne_of_mem_erase ha_er
          have ha_s : a ∈ s := Finset.mem_of_mem_erase ha_er
          have ha_e : a ∈ e := by
            rcases Finset.mem_insert.mp (hs_sub ha_s) with rfl | h
            · exact absurd rfl ha_ne
            · exact h
          have hs_pair : s = {b, a} := by
            calc s = insert b (s.erase b) := (Finset.insert_erase hbs).symm
              _ = {b, a} := by rw [ha_eq]
          exact Or.inr (Finset.mem_image.mpr
            ⟨(b, a), Finset.mem_product.mpr ⟨hb, (hEA_spec e he).2 ha_e⟩, hs_pair.symm⟩)
        · have hs_sub_e : s ⊆ e := fun x hx => by
            rcases Finset.mem_insert.mp (hs_sub hx) with rfl | h
            · exact absurd hx hbs
            · exact h
          have hs_eq : s = e :=
            Finset.eq_of_subset_of_card_le hs_sub_e (by rw [hs_card, (hEA_spec e he).1])
          exact Or.inl (hs_eq ▸ he)
      · rintro (he | hjoin)
        · refine ⟨(hEA_spec s he).1, insert b₀ s, (hTris_iff _).mpr ⟨b₀, hb₀, s, he, rfl⟩,
            Finset.subset_insert b₀ s⟩
        · obtain ⟨⟨b, a⟩, hba, rfl⟩ := Finset.mem_image.mp hjoin
          rw [Finset.mem_product] at hba
          have hba_ne : b ≠ a := fun h => hb_not_VA b hba.1 (h ▸ hba.2)
          obtain ⟨e, he, hae⟩ := hVA_cov a hba.2
          refine ⟨Finset.card_pair hba_ne, insert b e, (hTris_iff _).mpr ⟨b, hba.1, e, he, rfl⟩, ?_⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxa
          · exact Finset.mem_insert_self _ e
          · rw [Finset.mem_singleton.mp hxa]
            exact Finset.mem_insert_of_mem hae
    have hEdges_disj : Disjoint E_A E_join := by
      rw [Finset.disjoint_left]
      intro s hs_EA hs_join
      obtain ⟨⟨b, a⟩, hba, hEq⟩ := Finset.mem_image.mp hs_join
      rw [Finset.mem_product] at hba
      have hb_in_s : b ∈ s := hEq ▸ Finset.mem_insert_self b {a}
      exact hb_not_e b hba.1 s hs_EA hb_in_s
    have hEjoin_card : E_join.card = B.card * V_A.card := by
      dsimp [E_join]
      rw [Finset.card_image_of_injOn, Finset.card_product]
      rintro ⟨b₁, a₁⟩ hp₁ ⟨b₂, a₂⟩ hp₂ hEq
      rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      dsimp only at hEq
      have hb₁_in : b₁ ∈ ({b₂, a₂} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_self b₁ {a₁}
      have hb_eq : b₁ = b₂ := by
        rcases Finset.mem_insert.mp hb₁_in with rfl | h
        · rfl
        · rw [Finset.mem_singleton] at h
          exact absurd (h ▸ hp₂.2) (hb_not_VA b₁ hp₁.1)
      have ha₁_in : a₁ ∈ ({b₂, a₂} : Finset (Fin N)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)
      have ha_eq : a₁ = a₂ := by
        rcases Finset.mem_insert.mp ha₁_in with h | h
        · exact absurd (h ▸ hp₁.2) (hb_not_VA b₂ hp₂.1)
        · exact Finset.mem_singleton.mp h
      exact Prod.ext hb_eq ha_eq
    have hEdges_card : lkEdgesSet.card = E_A.card + B.card * V_A.card := by
      rw [hEdges_eq, Finset.card_union_of_disjoint hEdges_disj, hEjoin_card]
    refine ⟨hConn, ?_⟩
    rw [hVerts_card, hEdges_card, hTris_len]
    push_cast
    ring
  have test_J2 : ∀ {n₀ : ℕ} (lkEdges : List (Finset (Fin n₀))),
      lkEdges.Nodup →
      (∀ s ∈ lkEdges, s.card = 2) →
      let lkVerts := Finset.univ.filter (fun u : Fin n₀ => ∃ s ∈ lkEdges, u ∈ s)
      (((lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
        lkVerts.card = lkEdges.length + 1) ∧
      ((∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) →
        lkVerts.card = lkEdges.length) := by
    intro n₀ lkEdges hNodup hCard2 lkVerts
    let deg : Fin n₀ → ℕ := fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length
    let S : Finset (Finset (Fin n₀)) := lkEdges.toFinset
    have hS_card : S.card = lkEdges.length := List.toFinset_card_of_nodup hNodup
    have hdeg_eq : ∀ u : Fin n₀, deg u = (S.filter (fun s => u ∈ s)).card := by
      intro u
      dsimp [deg, S]
      rw [← List.toFinset_card_of_nodup (hNodup.filter _)]
      congr 1
      ext s
      simp
    have hSum_deg : ∑ u ∈ lkVerts, deg u = lkEdges.length * 2 := by
      have h1 : ∀ u : Fin n₀, (S.filter (fun s => u ∈ s)).card = ∑ s ∈ S, (if u ∈ s then 1 else 0) :=
        fun u => Finset.card_filter _ S
      calc ∑ u ∈ lkVerts, deg u
          = ∑ u ∈ lkVerts, ∑ s ∈ S, (if u ∈ s then 1 else 0) :=
              Finset.sum_congr rfl fun u _ => by rw [hdeg_eq u, h1 u]
        _ = ∑ s ∈ S, ∑ u ∈ lkVerts, (if u ∈ s then 1 else 0) := Finset.sum_comm
        _ = ∑ s ∈ S, 2 := Finset.sum_congr rfl fun s hs => by
              have hs_mem : s ∈ lkEdges := List.mem_toFinset.mp hs
              have hsub : lkVerts.filter (fun u => u ∈ s) = s := by
                ext u
                simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun hu => ⟨⟨s, hs_mem, hu⟩, hu⟩⟩
              rw [← Finset.card_filter, hsub, hCard2 s hs_mem]
        _ = lkEdges.length * 2 := by rw [Finset.sum_const, smul_eq_mul, hS_card]
    constructor
    · rintro ⟨hV1_card, hDeg12⟩
      let V₁ := lkVerts.filter (fun u => deg u = 1)
      let V₂ := lkVerts.filter (fun u => deg u ≠ 1)
      have hDisj : Disjoint V₁ V₂ := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
      have hUnion : V₁ ∪ V₂ = lkVerts := by
        ext u
        simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter]
        by_cases h : deg u = 1 <;> simp [h]
      have hCard_split : lkVerts.card = V₁.card + V₂.card := by
        rw [← hUnion, Finset.card_union_of_disjoint hDisj]
      have hSum1 : ∑ u ∈ V₁, deg u = V₁.card * 1 :=
        Finset.sum_const_nat fun u hu => (Finset.mem_filter.mp hu).2
      have hSum2 : ∑ u ∈ V₂, deg u = V₂.card * 2 :=
        Finset.sum_const_nat fun u hu => by
          obtain ⟨hu_lk, hu_ne1⟩ := Finset.mem_filter.mp hu
          rcases hDeg12 u hu_lk with h1 | h2
          · exact absurd h1 hu_ne1
          · exact h2
      have hSum_split : ∑ u ∈ lkVerts, deg u = (∑ u ∈ V₁, deg u) + (∑ u ∈ V₂, deg u) := by
        rw [← hUnion, Finset.sum_union hDisj]
      have hV1_eq : V₁.card = 2 := hV1_card
      omega
    · intro hDeg2
      have hSum2 : ∑ u ∈ lkVerts, deg u = lkVerts.card * 2 := Finset.sum_const_nat hDeg2
      omega
  have test_J3 : ∀ {n₀ N : ℕ} (Φ : Fin N → Finset (Fin n₀))
      (tris₀ : List (Finset (Fin n₀))) (sdTris : List (Finset (Fin N))),
      Function.Injective Φ →
      tris₀ ≠ [] →
      tris₀.Nodup →
      (∀ f' ∈ tris₀, f'.card = 3) →
      (∀ f' ∈ tris₀, ∀ d : Finset (Fin n₀), d.Nonempty → d ⊆ f' → ∃ w : Fin N, Φ w = d) →
      sdTris.Nodup →
      (∀ F : Finset (Fin N), F ∈ sdTris ↔
        ∃ w₁ w₂ w₃ : Fin N, F = {w₁, w₂, w₃} ∧
          (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₃ ∈ tris₀ ∧
          Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ Φ w₃) →
      let edgesSet₀ := (Finset.univ : Finset (Finset (Fin n₀))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ tris₀, s ⊆ f)
      let verts₀ := Finset.univ.filter (fun u : Fin n₀ => ∃ f ∈ tris₀, u ∈ f)
      let sdEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ F ∈ sdTris, s ⊆ F)
      let sdVerts := Finset.univ.filter (fun w : Fin N => ∃ F ∈ sdTris, w ∈ F)
      (IsSimpleGraphConn verts₀ tris₀ → IsSimpleGraphConn sdVerts sdTris) ∧
      (sdVerts.card : ℤ) - (sdEdgesSet.card : ℤ) + (sdTris.length : ℤ) =
        (verts₀.card : ℤ) - (edgesSet₀.card : ℤ) + (tris₀.length : ℤ) := by
    intro n₀ N Φ tris₀ sdTris hΦ_inj _hTris₀_ne hTris₀_nodup hTris₀_card hΦ_loc_surj
      hSdTris_nodup hSdTris_iff edgesSet₀ verts₀ sdEdgesSet sdVerts
    let Φ_set : Finset (Fin N) → Finset (Finset (Fin n₀)) := fun s => s.image Φ
    have hΦ_set_inj : Function.Injective Φ_set := by
      intro s₁ s₂ hEq
      ext w
      constructor
      · intro hw
        have hm : Φ w ∈ Φ_set s₂ := hEq ▸ Finset.mem_image_of_mem Φ hw
        obtain ⟨w', hw', hw_eq⟩ := Finset.mem_image.mp hm
        exact hΦ_inj hw_eq ▸ hw'
      · intro hw
        have hm : Φ w ∈ Φ_set s₁ := hEq.symm ▸ Finset.mem_image_of_mem Φ hw
        obtain ⟨w', hw', hw_eq⟩ := Finset.mem_image.mp hm
        exact hΦ_inj hw_eq ▸ hw'
    have hPairCard : ∀ {α : Type} [DecidableEq α] {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂)
        {A₁ B₁ A₂ B₂ : Finset α},
        A₁.card = k₁ → B₁.card = k₂ → A₂.card = k₁ → B₂.card = k₂ →
        ({A₁, B₁} : Finset (Finset α)) = {A₂, B₂} → A₁ = A₂ ∧ B₁ = B₂ := by
      intro α _ k₁ k₂ hk A₁ B₁ A₂ B₂ hA₁ hB₁ hA₂ hB₂ hEq
      have hA₁_mem : A₁ ∈ ({A₂, B₂} : Finset (Finset α)) := hEq ▸ Finset.mem_insert_self A₁ {B₁}
      have hB₁_mem : B₁ ∈ ({A₂, B₂} : Finset (Finset α)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₁)
      refine ⟨?_, ?_⟩
      · rcases Finset.mem_insert.mp hA₁_mem with rfl | h
        · rfl
        · rw [Finset.mem_singleton] at h
          exact absurd (hA₁.symm.trans (h ▸ hB₂)) hk
      · rcases Finset.mem_insert.mp hB₁_mem with h | h
        · exact absurd (hA₂.symm.trans (h.symm ▸ hB₁)) hk
        · exact Finset.mem_singleton.mp h
    have hTriple123 : ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Finset (Fin n₀)},
        A₁.card = 1 → B₁.card = 2 → C₁.card = 3 →
        A₂.card = 1 → B₂.card = 2 → C₂.card = 3 →
        ({A₁, B₁, C₁} : Finset (Finset (Fin n₀))) = {A₂, B₂, C₂} →
        A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ := by
      intro A₁ B₁ C₁ A₂ B₂ C₂ hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hEq
      have hA_in : A₁ ∈ ({A₂, B₂, C₂} : Finset (Finset (Fin n₀))) := by rw [← hEq]; simp
      have hB_in : B₁ ∈ ({A₂, B₂, C₂} : Finset (Finset (Fin n₀))) := by rw [← hEq]; simp
      have hC_in : C₁ ∈ ({A₂, B₂, C₂} : Finset (Finset (Fin n₀))) := by rw [← hEq]; simp
      refine ⟨?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hA_in with rfl | h1
        · rfl
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · omega
          · rw [Finset.mem_singleton] at h2; subst h2; omega
      · rcases Finset.mem_insert.mp hB_in with rfl | h1
        · omega
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · rfl
          · rw [Finset.mem_singleton] at h2; subst h2; omega
      · rcases Finset.mem_insert.mp hC_in with rfl | h1
        · omega
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · omega
          · exact Finset.mem_singleton.mp h2
    have hMakeChain : ∀ {f' : Finset (Fin n₀)} {y₁ y₂ : Fin n₀},
        f' ∈ tris₀ → y₁ ∈ f' → y₂ ∈ f' → y₁ ≠ y₂ →
        ∃ w₁ w₂ w₃ : Fin N,
          Φ w₁ = {y₁} ∧ Φ w₂ = {y₁, y₂} ∧ Φ w₃ = f' ∧
          ({w₁, w₂, w₃} : Finset (Fin N)) ∈ sdTris := by
      intro f' y₁ y₂ hf' hy₁ hy₂ hne
      have hy12_sub : ({y₁, y₂} : Finset (Fin n₀)) ⊆ f' := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact hy₁
        · rw [Finset.mem_singleton.mp h]; exact hy₂
      obtain ⟨w₁, hw₁⟩ := hΦ_loc_surj f' hf' {y₁} (Finset.singleton_nonempty y₁)
        (Finset.singleton_subset_iff.mpr hy₁)
      obtain ⟨w₂, hw₂⟩ := hΦ_loc_surj f' hf' {y₁, y₂} ⟨y₁, by simp⟩ hy12_sub
      obtain ⟨w₃, hw₃⟩ := hΦ_loc_surj f' hf' f' ⟨y₁, hy₁⟩ Finset.Subset.rfl
      refine ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, (hSdTris_iff _).mpr ⟨w₁, w₂, w₃, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [hw₁, Finset.card_singleton]
      · rw [hw₂, Finset.card_pair hne]
      · rwa [hw₃]
      · rw [hw₁, hw₂]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self y₁ {y₂})
      · rw [hw₂, hw₃]; exact hy12_sub
    let F₀_set : Finset (Finset (Fin n₀)) := tris₀.toFinset
    let F₁_set : Finset (Finset (Fin N)) := sdTris.toFinset
    have hF₀_card : F₀_set.card = tris₀.length := List.toFinset_card_of_nodup hTris₀_nodup
    have hF₁_card : F₁_set.card = sdTris.length := List.toFinset_card_of_nodup hSdTris_nodup
    let Sig_tri := F₀_set.sigma (fun f' => f'.sigma (fun y₁ => f'.erase y₁))
    let g_tri : (f' : Finset (Fin n₀)) × (y₁ : Fin n₀) × Fin n₀ → Finset (Finset (Fin n₀)) :=
      fun p => {{p.2.1}, {p.2.1, p.2.2}, p.1}
    have hSig_tri_card : Sig_tri.card = 6 * tris₀.length := by
      dsimp [Sig_tri]
      rw [Finset.card_sigma]
      have hEach : ∀ f' ∈ F₀_set, (f'.sigma (fun y₁ => f'.erase y₁)).card = 6 := by
        intro f' hf'
        have hf'_card : f'.card = 3 := hTris₀_card f' (List.mem_toFinset.mp hf')
        rw [Finset.card_sigma]
        have h2 : ∀ y₁ ∈ f', (f'.erase y₁).card = 2 := fun y₁ hy₁ => by
          rw [Finset.card_erase_of_mem hy₁, hf'_card]
        rw [Finset.sum_const_nat h2, hf'_card]
      rw [Finset.sum_const_nat hEach, hF₀_card]
      ring
    have hTri_img : F₁_set.image Φ_set = Sig_tri.image g_tri := by
      ext S
      simp only [F₁_set, F₀_set, Sig_tri, g_tri, Φ_set, Finset.mem_image, List.mem_toFinset,
        Finset.mem_sigma, Sigma.exists]
      constructor
      · rintro ⟨F, hF, rfl⟩
        obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hf3, hs12, hs23⟩ := (hSdTris_iff F).mp hF
        obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp hc1
        have hy₁_w2 : y₁ ∈ Φ w₂ := hs12 (hy₁_eq ▸ Finset.mem_singleton_self y₁)
        have hc_er : ((Φ w₂).erase y₁).card = 1 := by rw [Finset.card_erase_of_mem hy₁_w2, hc2]
        obtain ⟨y₂, hy₂_eq⟩ := Finset.card_eq_one.mp hc_er
        have hy₂_er : y₂ ∈ (Φ w₂).erase y₁ := hy₂_eq ▸ Finset.mem_singleton_self y₂
        have hy₂_ne : y₂ ≠ y₁ := Finset.ne_of_mem_erase hy₂_er
        have hy₂_w2 : y₂ ∈ Φ w₂ := Finset.mem_of_mem_erase hy₂_er
        have hw₂_eq : Φ w₂ = {y₁, y₂} := by
          calc Φ w₂ = insert y₁ ((Φ w₂).erase y₁) := (Finset.insert_erase hy₁_w2).symm
            _ = {y₁, y₂} := by rw [hy₂_eq]
        refine ⟨Φ w₃, y₁, y₂, ⟨hf3, hs23 hy₁_w2, Finset.mem_erase.mpr ⟨hy₂_ne, hs23 hy₂_w2⟩⟩, ?_⟩
        ext A; simp [hy₁_eq, hw₂_eq]
      · rintro ⟨f', y₁, y₂, ⟨hf', hy₁, hy₂_er⟩, rfl⟩
        obtain ⟨hy₂_ne, hy₂⟩ := Finset.mem_erase.mp hy₂_er
        obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hF⟩ := hMakeChain hf' hy₁ hy₂ hy₂_ne.symm
        refine ⟨{w₁, w₂, w₃}, hF, ?_⟩
        ext A; simp [hw₁, hw₂, hw₃]
    have hSdTris_len : sdTris.length = 6 * tris₀.length := by
      rw [← hF₁_card, ← Finset.card_image_of_injective F₁_set hΦ_set_inj, hTri_img,
          Finset.card_image_of_injOn, hSig_tri_card]
      rintro ⟨f₁, x₁, x₂⟩ hp₁ ⟨f₂, y₁, y₂⟩ hp₂ hEq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      rw [Finset.mem_sigma] at hp₁ hp₂
      have hx_ne : x₁ ≠ x₂ := (Finset.mem_erase.mp hp₁.2.2).1.symm
      have hy_ne : y₁ ≠ y₂ := (Finset.mem_erase.mp hp₂.2.2).1.symm
      have hf₁_c : f₁.card = 3 := hTris₀_card f₁ (List.mem_toFinset.mp hp₁.1)
      have hf₂_c : f₂.card = 3 := hTris₀_card f₂ (List.mem_toFinset.mp hp₂.1)
      obtain ⟨h1, h2, h3⟩ := hTriple123
        (Finset.card_singleton x₁) (Finset.card_pair hx_ne) hf₁_c
        (Finset.card_singleton y₁) (Finset.card_pair hy_ne) hf₂_c hEq
      have hx₁_eq : x₁ = y₁ := Finset.singleton_injective h1
      subst hx₁_eq
      have hx₂_eq : x₂ = y₂ := by
        have he1 : ({x₁, x₂} : Finset (Fin n₀)).erase x₁ = {x₂} :=
          Finset.erase_insert (Finset.notMem_singleton.mpr hx_ne)
        have he2 : ({x₁, y₂} : Finset (Fin n₀)).erase x₁ = {y₂} :=
          Finset.erase_insert (Finset.notMem_singleton.mpr hy_ne)
        have : ({x₂} : Finset (Fin n₀)) = {y₂} := by rw [← he1, ← he2, h2]
        exact Finset.singleton_injective this
      subst hx₂_eq h3
      rfl
    let V₁ := sdVerts.filter (fun w => (Φ w).card = 1)
    let V₂ := sdVerts.filter (fun w => (Φ w).card = 2)
    let V₃ := sdVerts.filter (fun w => (Φ w).card = 3)
    have hVerts_part : sdVerts = (V₁ ∪ V₂) ∪ V₃ := by
      ext w
      simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        obtain ⟨F, hF, hwF⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hf3, _, _⟩ := (hSdTris_iff F).mp hF
        rcases Finset.mem_insert.mp hwF with rfl | h1
        · exact Or.inl (Or.inl ⟨hw, hc1⟩)
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Or.inl (Or.inr ⟨hw, hc2⟩)
          · rw [Finset.mem_singleton] at h2; subst h2
            exact Or.inr ⟨hw, hTris₀_card _ hf3⟩
      · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hDisj_V12 : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hDisj_V12_3 : Disjoint (V₁ ∪ V₂) V₃ := by
      rw [Finset.disjoint_left]
      rintro w hw h3
      have hc3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp hw with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hV₁_img : V₁.image Φ = verts₀.image (fun y => ({y} : Finset (Fin n₀))) := by
      ext d
      simp only [V₁, sdVerts, verts₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨⟨F, hF, hwF⟩, hc1⟩, rfl⟩
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨w₁, w₂, w₃, rfl, _, _, hf3, hs12, hs23⟩ := (hSdTris_iff F).mp hF
        have hw_sub : Φ w ⊆ Φ w₃ := by
          rcases Finset.mem_insert.mp hwF with rfl | h1
          · exact hs12.trans hs23
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hs23
            · rw [Finset.mem_singleton.mp h2]
        exact ⟨y, ⟨Φ w₃, hf3, hw_sub (hy_eq ▸ Finset.mem_singleton_self y)⟩, hy_eq.symm⟩
      · rintro ⟨y, ⟨f', hf', hyf⟩, rfl⟩
        have hc_er : (f'.erase y).card = 2 := by rw [Finset.card_erase_of_mem hyf, hTris₀_card f' hf']
        obtain ⟨y₂, hy₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (f'.erase y).card)
        obtain ⟨hy₂_ne, hy₂⟩ := Finset.mem_erase.mp hy₂_er
        obtain ⟨w₁, w₂, w₃, hw₁, _, _, hF⟩ := hMakeChain hf' hyf hy₂ hy₂_ne.symm
        exact ⟨w₁, ⟨⟨{w₁, w₂, w₃}, hF, by simp⟩, by rw [hw₁, Finset.card_singleton]⟩, hw₁⟩
    have hV₂_img : V₂.image Φ = edgesSet₀ := by
      ext e'
      simp only [V₂, sdVerts, edgesSet₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨⟨F, hF, hwF⟩, hc2⟩, rfl⟩
        obtain ⟨w₁, w₂, w₃, rfl, hc1, _, hf3, hs12, hs23⟩ := (hSdTris_iff F).mp hF
        have hw_sub : Φ w ⊆ Φ w₃ := by
          rcases Finset.mem_insert.mp hwF with rfl | h1
          · exact hs12.trans hs23
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact hs23
            · rw [Finset.mem_singleton.mp h2]
        exact ⟨hc2, Φ w₃, hf3, hw_sub⟩
      · rintro ⟨he_card, f', hf', he_sub⟩
        obtain ⟨y₁, y₂, hne, rfl⟩ := Finset.card_eq_two.mp he_card
        have hy₁ : y₁ ∈ f' := he_sub (Finset.mem_insert_self y₁ {y₂})
        have hy₂ : y₂ ∈ f' := he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
        obtain ⟨w₁, w₂, w₃, _, hw₂, _, hF⟩ := hMakeChain hf' hy₁ hy₂ hne
        exact ⟨w₂, ⟨⟨{w₁, w₂, w₃}, hF, by simp⟩, by rw [hw₂, Finset.card_pair hne]⟩, hw₂⟩
    have hV₃_img : V₃.image Φ = F₀_set := by
      ext f'
      simp only [V₃, sdVerts, F₀_set, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_toFinset]
      constructor
      · rintro ⟨w, ⟨⟨F, hF, hwF⟩, hc3⟩, rfl⟩
        obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hf3, _, _⟩ := (hSdTris_iff F).mp hF
        rcases Finset.mem_insert.mp hwF with rfl | h1
        · omega
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · omega
          · rwa [Finset.mem_singleton.mp h2]
      · intro hf'
        have hf'_c : f'.card = 3 := hTris₀_card f' hf'
        obtain ⟨y₁, y₂, _, hne12, _, _, rfl⟩ := Finset.card_eq_three.mp hf'_c
        obtain ⟨w₁, w₂, w₃, _, _, hw₃, hF⟩ := hMakeChain hf' (by simp) (by simp) hne12
        exact ⟨w₃, ⟨⟨{w₁, w₂, w₃}, hF, by simp⟩, by rw [hw₃, hf'_c]⟩, hw₃⟩
    have hSdVerts_card : sdVerts.card = verts₀.card + edgesSet₀.card + tris₀.length := by
      rw [hVerts_part, Finset.card_union_of_disjoint hDisj_V12_3,
          Finset.card_union_of_disjoint hDisj_V12]
      have h1 : V₁.card = verts₀.card := by
        rw [← Finset.card_image_of_injective V₁ hΦ_inj, hV₁_img,
            Finset.card_image_of_injective verts₀ Finset.singleton_injective]
      have h2 : V₂.card = edgesSet₀.card := by
        rw [← Finset.card_image_of_injective V₂ hΦ_inj, hV₂_img]
      have h3 : V₃.card = tris₀.length := by
        rw [← Finset.card_image_of_injective V₃ hΦ_inj, hV₃_img, hF₀_card]
      rw [h1, h2, h3]
    let rImg : Finset (Fin N) → Finset ℕ := fun s => s.image (fun w => (Φ w).card)
    let E₁₂ := sdEdgesSet.filter (fun s => rImg s = {1, 2})
    let E₁₃ := sdEdgesSet.filter (fun s => rImg s = {1, 3})
    let E₂₃ := sdEdgesSet.filter (fun s => rImg s = {2, 3})
    have hEdges_part : sdEdgesSet = (E₁₂ ∪ E₁₃) ∪ E₂₃ := by
      ext s
      simp only [E₁₂, E₁₃, E₂₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs
        obtain ⟨hs_c, F, hF, hs_sub⟩ := (Finset.mem_filter.mp hs).2
        obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hf3, _, _⟩ := (hSdTris_iff F).mp hF
        have hc3 : (Φ w₃).card = 3 := hTris₀_card _ hf3
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs_c
        have haF : a ∈ ({w₁, w₂, w₃} : Finset (Fin N)) := hs_sub (Finset.mem_insert_self a {b})
        have hbF : b ∈ ({w₁, w₂, w₃} : Finset (Fin N)) :=
          hs_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        simp only [Finset.mem_insert, Finset.mem_singleton] at haF hbF
        have hr : rImg {a, b} = {(Φ a).card, (Φ b).card} := by ext k; simp [rImg]
        rcases haF with rfl | rfl | rfl <;> rcases hbF with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl (Or.inl ⟨hs, by rw [hr, hc1, hc2]⟩)
        · exact Or.inl (Or.inr ⟨hs, by rw [hr, hc1, hc3]⟩)
        · exact Or.inl (Or.inl ⟨hs, by rw [hr, hc2, hc1, Finset.pair_comm]⟩)
        · exact absurd rfl hab
        · exact Or.inr ⟨hs, by rw [hr, hc2, hc3]⟩
        · exact Or.inl (Or.inr ⟨hs, by rw [hr, hc3, hc1, Finset.pair_comm]⟩)
        · exact Or.inr ⟨hs, by rw [hr, hc3, hc2, Finset.pair_comm]⟩
        · exact absurd rfl hab
      · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | ⟨hs, _⟩) <;> exact hs
    have hDisj_E12_13 : Disjoint E₁₂ E₁₃ := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      have hneq : ({1, 2} : Finset ℕ) ≠ {1, 3} := by decide
      exact hneq (e1.symm.trans e2)
    have hDisj_E123 : Disjoint (E₁₂ ∪ E₁₃) E₂₃ := by
      rw [Finset.disjoint_left]; intro s h12 h3
      have e3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have e1 := (Finset.mem_filter.mp h1).2
        have hneq : ({1, 2} : Finset ℕ) ≠ {2, 3} := by decide
        exact hneq (e1.symm.trans e3)
      · have e2 := (Finset.mem_filter.mp h2).2
        have hneq : ({1, 3} : Finset ℕ) ≠ {2, 3} := by decide
        exact hneq (e2.symm.trans e3)
    have hExtract12 : ∀ s ∈ E₁₂, ∃ w₁ w₂ w₃ : Fin N,
        {w₁, w₂, w₃} ∈ sdTris ∧ (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₃ ∈ tris₀ ∧
        Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ Φ w₃ ∧ s = {w₁, w₂} := by
      intro s hs
      obtain ⟨hs_ed, hr⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs_c, F, hF, hs_sub⟩ := (Finset.mem_filter.mp hs_ed).2
      obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hf3, hs12, hs23⟩ := (hSdTris_iff F).mp hF
      have hc3 : (Φ w₃).card = 3 := hTris₀_card _ hf3
      have hw₃_not : w₃ ∉ s := fun hm => by
        have h3 : 3 ∈ rImg s := hc3 ▸ Finset.mem_image_of_mem _ hm
        rw [hr] at h3; simp at h3
      have hs_sub12 : s ⊆ {w₁, w₂} := fun z hz => by
        rcases Finset.mem_insert.mp (hs_sub hz) with rfl | h1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact absurd (Finset.mem_singleton.mp h2 ▸ hz) hw₃_not
      have hw12_ne : w₁ ≠ w₂ := fun h => by rw [h, hc2] at hc1; omega
      have hs_eq : s = {w₁, w₂} :=
        Finset.eq_of_subset_of_card_le hs_sub12 (by rw [hs_c, Finset.card_pair hw12_ne])
      exact ⟨w₁, w₂, w₃, hF, hc1, hc2, hf3, hs12, hs23, hs_eq⟩
    have hExtract13 : ∀ s ∈ E₁₃, ∃ w₁ w₂ w₃ : Fin N,
        {w₁, w₂, w₃} ∈ sdTris ∧ (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₃ ∈ tris₀ ∧
        Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ Φ w₃ ∧ s = {w₁, w₃} := by
      intro s hs
      obtain ⟨hs_ed, hr⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs_c, F, hF, hs_sub⟩ := (Finset.mem_filter.mp hs_ed).2
      obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hf3, hs12, hs23⟩ := (hSdTris_iff F).mp hF
      have hc3 : (Φ w₃).card = 3 := hTris₀_card _ hf3
      have hw₂_not : w₂ ∉ s := fun hm => by
        have h2 : 2 ∈ rImg s := hc2 ▸ Finset.mem_image_of_mem _ hm
        rw [hr] at h2; simp at h2
      have hs_sub13 : s ⊆ {w₁, w₃} := fun z hz => by
        rcases Finset.mem_insert.mp (hs_sub hz) with rfl | h1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact absurd hz hw₂_not
          · rw [Finset.mem_singleton.mp h2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hw13_ne : w₁ ≠ w₃ := fun h => by rw [h, hc3] at hc1; omega
      have hs_eq : s = {w₁, w₃} :=
        Finset.eq_of_subset_of_card_le hs_sub13 (by rw [hs_c, Finset.card_pair hw13_ne])
      exact ⟨w₁, w₂, w₃, hF, hc1, hc2, hf3, hs12, hs23, hs_eq⟩
    have hExtract23 : ∀ s ∈ E₂₃, ∃ w₁ w₂ w₃ : Fin N,
        {w₁, w₂, w₃} ∈ sdTris ∧ (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₃ ∈ tris₀ ∧
        Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ Φ w₃ ∧ s = {w₂, w₃} := by
      intro s hs
      obtain ⟨hs_ed, hr⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs_c, F, hF, hs_sub⟩ := (Finset.mem_filter.mp hs_ed).2
      obtain ⟨w₁, w₂, w₃, rfl, hc1, hc2, hf3, hs12, hs23⟩ := (hSdTris_iff F).mp hF
      have hc3 : (Φ w₃).card = 3 := hTris₀_card _ hf3
      have hw₁_not : w₁ ∉ s := fun hm => by
        have h1 : 1 ∈ rImg s := hc1 ▸ Finset.mem_image_of_mem _ hm
        rw [hr] at h1; simp at h1
      have hs_sub23 : s ⊆ {w₂, w₃} := fun z hz => by
        rcases Finset.mem_insert.mp (hs_sub hz) with rfl | h1
        · exact absurd hz hw₁_not
        · exact h1
      have hw23_ne : w₂ ≠ w₃ := fun h => by rw [h, hc3] at hc2; omega
      have hs_eq : s = {w₂, w₃} :=
        Finset.eq_of_subset_of_card_le hs_sub23 (by rw [hs_c, Finset.card_pair hw23_ne])
      exact ⟨w₁, w₂, w₃, hF, hc1, hc2, hf3, hs12, hs23, hs_eq⟩
    let Sig12 := edgesSet₀.sigma (fun e' => e')
    let g₁₂ : (e' : Finset (Fin n₀)) × Fin n₀ → Finset (Finset (Fin n₀)) := fun p => {{p.2}, p.1}
    have hE₁₂_img : E₁₂.image Φ_set = Sig12.image g₁₂ := by
      ext S
      simp only [Sig12, g₁₂, Φ_set, Finset.mem_image, Finset.mem_sigma, Sigma.exists]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨w₁, w₂, w₃, _, hc1, hc2, hf3, hs12, hs23, rfl⟩ := hExtract12 s hs
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
        have he_mem : Φ w₂ ∈ edgesSet₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, Φ w₃, hf3, hs23⟩
        have hy_in : y ∈ Φ w₂ := hs12 (hy ▸ Finset.mem_singleton_self y)
        refine ⟨Φ w₂, y, ⟨he_mem, hy_in⟩, ?_⟩
        ext A; simp [hy]
      · rintro ⟨e', y, ⟨he_mem, hy⟩, rfl⟩
        obtain ⟨he_c, f', hf', he_sub⟩ := (Finset.mem_filter.mp he_mem).2
        have hc_er : (e'.erase y).card = 1 := by rw [Finset.card_erase_of_mem hy, he_c]
        obtain ⟨y₂, hy₂_eq⟩ := Finset.card_eq_one.mp hc_er
        have hy₂_er : y₂ ∈ e'.erase y := hy₂_eq ▸ Finset.mem_singleton_self y₂
        have hy₂_ne : y₂ ≠ y := Finset.ne_of_mem_erase hy₂_er
        have he_eq : e' = {y, y₂} := by
          calc e' = insert y (e'.erase y) := (Finset.insert_erase hy).symm
            _ = {y, y₂} := by rw [hy₂_eq]
        obtain ⟨w₁, w₂, w₃, hw₁, hw₂, _, hF⟩ :=
          hMakeChain hf' (he_sub hy) (he_sub (Finset.mem_of_mem_erase hy₂_er)) hy₂_ne.symm
        have hw12_ne : w₁ ≠ w₂ := fun h => by
          have : ({y} : Finset (Fin n₀)).card = ({y, y₂} : Finset (Fin n₀)).card := by
            rw [← hw₁, ← hw₂, h]
          rw [Finset.card_singleton, Finset.card_pair hy₂_ne.symm] at this; omega
        have hs_E12 : ({w₁, w₂} : Finset (Fin N)) ∈ E₁₂ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pair hw12_ne, {w₁, w₂, w₃}, hF, fun z hz => ?_⟩, ?_⟩
          · rcases Finset.mem_insert.mp hz with rfl | h
            · simp
            · rw [Finset.mem_singleton.mp h]; simp
          · ext k; simp [rImg, hw₁, hw₂, Finset.card_pair hy₂_ne.symm]
        refine ⟨{w₁, w₂}, hs_E12, ?_⟩
        ext A; simp [hw₁, hw₂, he_eq]
    have hE₁₂_card : E₁₂.card = 2 * edgesSet₀.card := by
      rw [← Finset.card_image_of_injective E₁₂ hΦ_set_inj, hE₁₂_img, Finset.card_image_of_injOn]
      · dsimp [Sig12]; rw [Finset.card_sigma]
        have h2 : ∀ e' ∈ edgesSet₀, e'.card = 2 := fun e' he' => (Finset.mem_filter.mp he').2.1
        rw [Finset.sum_const_nat h2]; ring
      · rintro ⟨e₁, x₁⟩ hp₁ ⟨e₂, x₂⟩ hp₂ hEq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
        obtain ⟨h1, h2⟩ := hPairCard (by decide : 1 ≠ 2)
          (Finset.card_singleton x₁) (Finset.mem_filter.mp hp₁.1).2.1
          (Finset.card_singleton x₂) (Finset.mem_filter.mp hp₂.1).2.1 hEq
        have hx : x₁ = x₂ := Finset.singleton_injective h1
        subst hx h2; rfl
    let Sig13 := F₀_set.sigma (fun f' => f')
    let g₁₃ : (f' : Finset (Fin n₀)) × Fin n₀ → Finset (Finset (Fin n₀)) := fun p => {{p.2}, p.1}
    have hE₁₃_img : E₁₃.image Φ_set = Sig13.image g₁₃ := by
      ext S
      simp only [Sig13, g₁₃, Φ_set, F₀_set, Finset.mem_image, Finset.mem_sigma, List.mem_toFinset,
        Sigma.exists]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨w₁, w₂, w₃, _, hc1, _, hf3, hs12, hs23, rfl⟩ := hExtract13 s hs
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
        have hy_in : y ∈ Φ w₃ := hs23 (hs12 (hy ▸ Finset.mem_singleton_self y))
        refine ⟨Φ w₃, y, ⟨hf3, hy_in⟩, ?_⟩
        ext A; simp [hy]
      · rintro ⟨f', y, ⟨hf', hy⟩, rfl⟩
        have hc_er : (f'.erase y).card = 2 := by rw [Finset.card_erase_of_mem hy, hTris₀_card f' hf']
        obtain ⟨y₂, hy₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (f'.erase y).card)
        obtain ⟨hy₂_ne, hy₂⟩ := Finset.mem_erase.mp hy₂_er
        obtain ⟨w₁, w₂, w₃, hw₁, _, hw₃, hF⟩ := hMakeChain hf' hy hy₂ hy₂_ne.symm
        have hf'_c : f'.card = 3 := hTris₀_card f' hf'
        have hw13_ne : w₁ ≠ w₃ := fun h => by
          have : ({y} : Finset (Fin n₀)).card = f'.card := by rw [← hw₁, ← hw₃, h]
          rw [Finset.card_singleton, hf'_c] at this; omega
        have hs_E13 : ({w₁, w₃} : Finset (Fin N)) ∈ E₁₃ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pair hw13_ne, {w₁, w₂, w₃}, hF, fun z hz => ?_⟩, ?_⟩
          · rcases Finset.mem_insert.mp hz with rfl | h
            · simp
            · rw [Finset.mem_singleton.mp h]; simp
          · ext k; simp [rImg, hw₁, hw₃, hf'_c]
        refine ⟨{w₁, w₃}, hs_E13, ?_⟩
        ext A; simp [hw₁, hw₃]
    have hE₁₃_card : E₁₃.card = 3 * tris₀.length := by
      rw [← Finset.card_image_of_injective E₁₃ hΦ_set_inj, hE₁₃_img, Finset.card_image_of_injOn]
      · dsimp [Sig13]; rw [Finset.card_sigma]
        have h3 : ∀ f' ∈ F₀_set, f'.card = 3 := fun f' hf' => hTris₀_card f' (List.mem_toFinset.mp hf')
        rw [Finset.sum_const_nat h3, hF₀_card]; ring
      · rintro ⟨f₁, x₁⟩ hp₁ ⟨f₂, x₂⟩ hp₂ hEq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
        obtain ⟨h1, h2⟩ := hPairCard (by decide : 1 ≠ 3)
          (Finset.card_singleton x₁) (hTris₀_card f₁ (List.mem_toFinset.mp hp₁.1))
          (Finset.card_singleton x₂) (hTris₀_card f₂ (List.mem_toFinset.mp hp₂.1)) hEq
        have hx : x₁ = x₂ := Finset.singleton_injective h1
        subst hx h2; rfl
    let Sig23 := F₀_set.sigma (fun f' => f')
    let g₂₃ : (f' : Finset (Fin n₀)) × Fin n₀ → Finset (Finset (Fin n₀)) :=
      fun p => {p.1.erase p.2, p.1}
    have hE₂₃_img : E₂₃.image Φ_set = Sig23.image g₂₃ := by
      ext S
      simp only [Sig23, g₂₃, Φ_set, F₀_set, Finset.mem_image, Finset.mem_sigma, List.mem_toFinset,
        Sigma.exists]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨w₁, w₂, w₃, _, _, hc2, hf3, _, hs23, rfl⟩ := hExtract23 s hs
        have hf3_c : (Φ w₃).card = 3 := hTris₀_card _ hf3
        have hc_sd : (Φ w₃ \ Φ w₂).card = 1 := by rw [Finset.card_sdiff_of_subset hs23, hf3_c, hc2]
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc_sd
        have hz_sd : z ∈ Φ w₃ \ Φ w₂ := hz_eq ▸ Finset.mem_singleton_self z
        obtain ⟨hz_in, hz_not⟩ := Finset.mem_sdiff.mp hz_sd
        have hw₂_er : (Φ w₃).erase z = Φ w₂ := by
          have hunion : insert z (Φ w₂) = Φ w₃ := by
            calc insert z (Φ w₂) = {z} ∪ Φ w₂ := by ext x; simp
              _ = (Φ w₃ \ Φ w₂) ∪ Φ w₂ := by rw [hz_eq]
              _ = Φ w₃ := Finset.sdiff_union_of_subset hs23
          rw [← hunion, Finset.erase_insert hz_not]
        refine ⟨Φ w₃, z, ⟨hf3, hz_in⟩, ?_⟩
        ext A; simp [hw₂_er]
      · rintro ⟨f', z, ⟨hf', hz⟩, rfl⟩
        have hf'_c : f'.card = 3 := hTris₀_card f' hf'
        have hc_er : (f'.erase z).card = 2 := by rw [Finset.card_erase_of_mem hz, hf'_c]
        obtain ⟨y₁, y₂, hne, hy_eq⟩ := Finset.card_eq_two.mp hc_er
        have hy₁ : y₁ ∈ f' := Finset.mem_of_mem_erase (hy_eq ▸ Finset.mem_insert_self y₁ {y₂})
        have hy₂ : y₂ ∈ f' :=
          Finset.mem_of_mem_erase (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
        obtain ⟨w₁, w₂, w₃, _, hw₂, hw₃, hF⟩ := hMakeChain hf' hy₁ hy₂ hne
        have hw23_ne : w₂ ≠ w₃ := fun h => by
          have : ({y₁, y₂} : Finset (Fin n₀)).card = f'.card := by rw [← hw₂, ← hw₃, h]
          rw [Finset.card_pair hne, hf'_c] at this; omega
        have hs_E23 : ({w₂, w₃} : Finset (Fin N)) ∈ E₂₃ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pair hw23_ne, {w₁, w₂, w₃}, hF, fun q hq => ?_⟩, ?_⟩
          · rcases Finset.mem_insert.mp hq with rfl | h
            · simp
            · rw [Finset.mem_singleton.mp h]; simp
          · ext k; simp [rImg, hw₂, hw₃, Finset.card_pair hne, hf'_c]
        refine ⟨{w₂, w₃}, hs_E23, ?_⟩
        ext A; simp [hw₂, hw₃, hy_eq]
    have hE₂₃_card : E₂₃.card = 3 * tris₀.length := by
      rw [← Finset.card_image_of_injective E₂₃ hΦ_set_inj, hE₂₃_img, Finset.card_image_of_injOn]
      · dsimp [Sig23]; rw [Finset.card_sigma]
        have h3 : ∀ f' ∈ F₀_set, f'.card = 3 := fun f' hf' => hTris₀_card f' (List.mem_toFinset.mp hf')
        rw [Finset.sum_const_nat h3, hF₀_card]; ring
      · rintro ⟨f₁, z₁⟩ hp₁ ⟨f₂, z₂⟩ hp₂ hEq
        rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
        have hf₁_c : f₁.card = 3 := hTris₀_card f₁ (List.mem_toFinset.mp hp₁.1)
        have hf₂_c : f₂.card = 3 := hTris₀_card f₂ (List.mem_toFinset.mp hp₂.1)
        have her₁_c : (f₁.erase z₁).card = 2 := by rw [Finset.card_erase_of_mem hp₁.2, hf₁_c]
        have her₂_c : (f₂.erase z₂).card = 2 := by rw [Finset.card_erase_of_mem hp₂.2, hf₂_c]
        obtain ⟨her_eq, hf_eq⟩ := hPairCard (by decide : 2 ≠ 3) her₁_c hf₁_c her₂_c hf₂_c hEq
        subst hf_eq
        have hz_eq : z₁ = z₂ := by
          by_contra hne
          have hz₁_in : z₁ ∈ f₁.erase z₂ := Finset.mem_erase.mpr ⟨hne, hp₁.2⟩
          rw [← her_eq] at hz₁_in
          exact Finset.notMem_erase z₁ f₁ hz₁_in
        subst hz_eq; rfl
    have hSdEdges_card : sdEdgesSet.card = 2 * edgesSet₀.card + 6 * tris₀.length := by
      rw [hEdges_part, Finset.card_union_of_disjoint hDisj_E123,
          Finset.card_union_of_disjoint hDisj_E12_13, hE₁₂_card, hE₁₃_card, hE₂₃_card]
      ring
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y₀, hy₀⟩, hPath₀⟩
      obtain ⟨f₀, hf₀, hy₀_f⟩ := (Finset.mem_filter.mp hy₀).2
      have hc_er0 : (f₀.erase y₀).card = 2 := by rw [Finset.card_erase_of_mem hy₀_f, hTris₀_card f₀ hf₀]
      obtain ⟨z₀, hz₀_er⟩ := Finset.card_pos.mp (by omega : 0 < (f₀.erase y₀).card)
      obtain ⟨hz₀_ne, hz₀_f⟩ := Finset.mem_erase.mp hz₀_er
      obtain ⟨w₀_1, w₀_2, w₀_3, _, _, _, hF₀⟩ := hMakeChain hf₀ hy₀_f hz₀_f hz₀_ne.symm
      let R₀ : Fin n₀ → Fin n₀ → Prop := fun a b => ∃ f' ∈ tris₀, a ∈ f' ∧ b ∈ f'
      let R₁ : Fin N → Fin N → Prop := fun a b => ∃ F ∈ sdTris, a ∈ F ∧ b ∈ F
      have hLiftStep : ∀ {y₁ y₂ : Fin n₀} {a₁ a₂ : Fin N},
          R₀ y₁ y₂ → Φ a₁ = {y₁} → Φ a₂ = {y₂} → Relation.ReflTransGen R₁ a₁ a₂ := by
        rintro y₁ y₂ a₁ a₂ ⟨f', hf', hy₁, hy₂⟩ ha₁ ha₂
        by_cases hne : y₁ = y₂
        · subst hne
          have : a₁ = a₂ := hΦ_inj (ha₁.trans ha₂.symm)
          subst this; exact Relation.ReflTransGen.refl
        · obtain ⟨u₁, u₂, u₃, hu₁, _, hu₃, hF_l⟩ := hMakeChain hf' hy₁ hy₂ hne
          obtain ⟨v₁, v₂, v₃, hv₁, _, hv₃, hF_r⟩ := hMakeChain hf' hy₂ hy₁ (Ne.symm hne)
          have ha₁_eq : a₁ = u₁ := hΦ_inj (ha₁.trans hu₁.symm)
          have ha₂_eq : a₂ = v₁ := hΦ_inj (ha₂.trans hv₁.symm)
          have hu₃_eq : u₃ = v₃ := hΦ_inj (hu₃.trans hv₃.symm)
          rw [ha₁_eq, ha₂_eq]
          have hStep1 : R₁ u₁ u₃ := ⟨{u₁, u₂, u₃}, hF_l, by simp, by simp⟩
          have hStep2 : R₁ u₃ v₁ := ⟨{v₁, v₂, v₃}, hF_r, by rw [hu₃_eq]; simp, by simp⟩
          exact (Relation.ReflTransGen.single hStep1).trans (Relation.ReflTransGen.single hStep2)
      have hLiftPath : ∀ {y₁ y₂ : Fin n₀}, Relation.ReflTransGen R₀ y₁ y₂ →
          ∀ {a₁ a₂ : Fin N}, Φ a₁ = {y₁} → Φ a₂ = {y₂} → Relation.ReflTransGen R₁ a₁ a₂ := by
        intro y₁ y₂ hp
        induction hp with
        | refl =>
          intro a₁ a₂ ha₁ ha₂
          have : a₁ = a₂ := hΦ_inj (ha₁.trans ha₂.symm)
          subst this; exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          intro a₁ a₂ ha₁ ha₂
          rcases hstep with ⟨f', hf', hym, hy₂⟩
          obtain ⟨am, ham⟩ := hΦ_loc_surj f' hf' _ (Finset.singleton_nonempty _)
            (Finset.singleton_subset_iff.mpr hym)
          exact (ih ha₁ ham).trans (hLiftStep ⟨f', hf', hym, hy₂⟩ ham ha₂)
      refine ⟨⟨w₀_1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, {w₀_1, w₀_2, w₀_3}, hF₀, by simp⟩⟩,
        fun u hu v hv => ?_⟩
      obtain ⟨F_u, hFu, huFu⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨F_v, hFv, hvFv⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨u₁, u₂, u₃, rfl, hcu1, _, hfu3, hu12, hu23⟩ := (hSdTris_iff F_u).mp hFu
      obtain ⟨v₁, v₂, v₃, rfl, hcv1, _, hfv3, hv12, hv23⟩ := (hSdTris_iff F_v).mp hFv
      obtain ⟨xu, hxu_eq⟩ := Finset.card_eq_one.mp hcu1
      obtain ⟨xv, hxv_eq⟩ := Finset.card_eq_one.mp hcv1
      have hxu_v0 : xu ∈ verts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Φ u₃, hfu3,
        hu23 (hu12 (hxu_eq ▸ Finset.mem_singleton_self xu))⟩
      have hxv_v0 : xv ∈ verts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Φ v₃, hfv3,
        hv23 (hv12 (hxv_eq ▸ Finset.mem_singleton_self xv))⟩
      have h1 : Relation.ReflTransGen R₁ u u₁ :=
        Relation.ReflTransGen.single ⟨{u₁, u₂, u₃}, hFu, huFu, by simp⟩
      have h2 : Relation.ReflTransGen R₁ u₁ v₁ :=
        hLiftPath (hPath₀ xu hxu_v0 xv hxv_v0) hxu_eq hxv_eq
      have h3 : Relation.ReflTransGen R₁ v₁ v :=
        Relation.ReflTransGen.single ⟨{v₁, v₂, v₃}, hFv, by simp, hvFv⟩
      exact (h1.trans h2).trans h3
    · rw [hSdVerts_card, hSdEdges_card, hSdTris_len]
      push_cast
      ring
  have test_ChainAndBdrySpec : ∀ {N_base : ℕ} (K₀ : ZHLoopMan3 N_base),
      (K₀.tets.map tetFinset).Nodup →
      (∀ t ∈ K₀.tets, (tetFinset t).card = 4) →
      let K₁ := zhSdLoopMan K₀
      let Φ : Fin K₁.n → Finset (Fin K₀.n) := sdSimplexDef (zhToDummyCombMan K₀)
      Function.Injective Φ ∧
      (∀ u : Fin K₁.n, (Φ u).Nonempty ∧ ∃ t ∈ K₀.tets, Φ u ⊆ tetFinset t) ∧
      (∀ s : Finset (Fin K₀.n), s.Nonempty → (∃ t ∈ K₀.tets, s ⊆ tetFinset t) →
        ∃ u : Fin K₁.n, Φ u = s) ∧
      (K₁.tets.map tetFinset).Nodup ∧
      (∀ Q : Finset (Fin K₁.n),
        Q ∈ K₁.tets.map tetFinset ↔
          ∃ u₁ u₂ u₃ u₄ : Fin K₁.n,
            Q = {u₁, u₂, u₃, u₄} ∧
            (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧
            Φ u₄ ∈ K₀.tets.map tetFinset ∧
            Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧ Φ u₃ ⊆ Φ u₄) ∧
      (∀ u : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map
          (fun q => tetFinset q \ {u})
        lkTris.Nodup ∧
        ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔ (u ∉ F ∧ insert u F ∈ K₁.tets.map tetFinset)) ∧
      (∀ u : Fin K₁.n,
        (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔
          (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ Φ u ⊆ f)) := by
    intro N_base K₀ hNodup₀ hCard4 K₁ Φ
    let D₀ := zhToDummyCombMan K₀
    have hΦ_inj : Function.Injective Φ :=
      fun _ _ h => (sdVertEquiv D₀).symm.injective (Subtype.ext h)
    have hΦ_mem : ∀ u : Fin K₁.n, (Φ u).Nonempty ∧ ∃ t ∈ K₀.tets, Φ u ⊆ tetFinset t :=
      fun u => (Finset.mem_filter.mp ((sdVertEquiv D₀).symm u).2).2
    have hΦ_surj : ∀ s : Finset (Fin K₀.n), s.Nonempty → (∃ t ∈ K₀.tets, s ⊆ tetFinset t) →
        ∃ u : Fin K₁.n, Φ u = s := by
      intro s hs ht
      have hm : s ∈ sdVertFinset D₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, ht⟩
      exact ⟨sdVertEquiv D₀ ⟨s, hm⟩, by simp [Φ, D₀, sdSimplexDef]⟩
    have hMk_spec : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
        (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t →
        Φ (sdMkInTet D₀ t ht s) = s := by
      intro t ht s hs_ne hs_sub
      have hm : s ∈ sdVertFinset D₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
      simp [Φ, D₀, sdSimplexDef, sdMkInTet, hm]
    have hMapNodupInj : ∀ {α β : Type} {L : List α} {f : α → β},
        (L.map f).Nodup → ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
      intro α β L f hnd
      induction L with
      | nil => intro x hx; cases hx
      | cons a as ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        intro x hx y hy hEq
        rcases List.mem_cons.mp hx with rfl | hxa <;> rcases List.mem_cons.mp hy with rfl | hya
        · rfl
        · exact absurd (hEq ▸ List.mem_map_of_mem hya) hnd.1
        · exact absurd (hEq.symm ▸ List.mem_map_of_mem hxa) hnd.1
        · exact ih hnd.2 x hxa y hya hEq
    have hCard3_le : ∀ x y z : Fin K₀.n, ({x, y, z} : Finset (Fin K₀.n)).card ≤ 3 := by
      intro x y z
      have h1 := Finset.card_insert_le x ({y, z} : Finset (Fin K₀.n))
      have h2 := Finset.card_insert_le y ({z} : Finset (Fin K₀.n))
      have h3 : ({z} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton z
      omega
    have hCard4_dist : ∀ {a b c d : Fin K₀.n},
        ({a, b, c, d} : Finset (Fin K₀.n)).card = 4 →
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      intro a b c d hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hEq
      · have hs : ({a, b, c, d} : Finset (Fin K₀.n)) = {b, c, d} := by ext x; simp [hEq]
        rw [hs] at hc; have := hCard3_le b c d; omega
      · have hs : ({a, b, c, d} : Finset (Fin K₀.n)) = {b, c, d} := by ext x; simp [hEq]
        rw [hs] at hc; have := hCard3_le b c d; omega
      · have hs : ({a, b, c, d} : Finset (Fin K₀.n)) = {b, c, d} := by ext x; simp [hEq]
        rw [hs] at hc; have := hCard3_le b c d; omega
      · have hs : ({a, b, c, d} : Finset (Fin K₀.n)) = {a, c, d} := by ext x; simp [hEq]
        rw [hs] at hc; have := hCard3_le a c d; omega
      · have hs : ({a, b, c, d} : Finset (Fin K₀.n)) = {a, c, d} := by ext x; simp [hEq]
        rw [hs] at hc; have := hCard3_le a c d; omega
      · have hs : ({a, b, c, d} : Finset (Fin K₀.n)) = {a, b, d} := by ext x; simp [hEq]
        rw [hs] at hc; have := hCard3_le a b d; omega
    have hChainUniq : ∀ {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : Fin K₁.n},
        (Φ u₁).card = 1 → (Φ u₂).card = 2 → (Φ u₃).card = 3 → (Φ u₄).card = 4 →
        (Φ v₁).card = 1 → (Φ v₂).card = 2 → (Φ v₃).card = 3 → (Φ v₄).card = 4 →
        ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) = {v₁, v₂, v₃, v₄} →
        u₁ = v₁ ∧ u₂ = v₂ ∧ u₃ = v₃ ∧ u₄ = v₄ := by
      intro u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ hu1 hu2 hu3 hu4 hv1 hv2 hv3 hv4 hEq
      have hm1 : u₁ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
      have hm2 : u₂ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
      have hm3 : u₃ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
      have hm4 : u₄ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hm1 with rfl | rfl | rfl | rfl <;> first | rfl | omega
      · rcases hm2 with rfl | rfl | rfl | rfl <;> first | rfl | omega
      · rcases hm3 with rfl | rfl | rfl | rfl <;> first | rfl | omega
      · rcases hm4 with rfl | rfl | rfl | rfl <;> first | rfl | omega
    let idxPerms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
      [(0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2),
       (1, 0, 3, 2), (1, 2, 0, 3), (1, 3, 2, 0),
       (2, 0, 1, 3), (2, 1, 3, 0), (2, 3, 0, 1),
       (3, 0, 2, 1), (3, 1, 0, 2), (3, 2, 1, 0),
       (0, 1, 3, 2), (0, 3, 2, 1), (0, 2, 1, 3),
       (1, 0, 2, 3), (1, 3, 0, 2), (1, 2, 3, 0),
       (2, 0, 3, 1), (2, 3, 1, 0), (2, 1, 0, 3),
       (3, 0, 1, 2), (3, 2, 0, 1), (3, 1, 2, 0)]
    have hIdxNodup : idxPerms4.Nodup := by decide
    have hIdxMem : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        p ∈ idxPerms4 ↔
          (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
           p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2) := by
      rintro ⟨i₀, i₁, i₂, i₃⟩
      revert i₀ i₁ i₂ i₃
      decide
    have hIdxSet : ∀ p ∈ idxPerms4,
        ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin 4)) = Finset.univ := by
      rintro ⟨i₀, i₁, i₂, i₃⟩
      revert i₀ i₁ i₂ i₃
      decide
    let eval4 : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Fin 4 → Fin K₀.n :=
      fun t i =>
        match i.val with
        | 0 => t.1
        | 1 => t.2.1
        | 2 => t.2.2.1
        | _ => t.2.2.2
    have hEval4_inj : ∀ t ∈ K₀.tets, Function.Injective (eval4 t) := by
      intro t ht i j hij
      obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hCard4_dist (hCard4 t ht)
      fin_cases i <;> fin_cases j <;> dsimp [eval4] at hij <;>
        first | rfl | exact absurd hij (by tauto)
    have hEval4_mem : ∀ t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n, ∀ i : Fin 4,
        eval4 t i ∈ tetFinset t := by
      intro t i
      fin_cases i <;> simp [eval4, tetFinset]
    have hEval4_surj : ∀ t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
        ∀ x ∈ tetFinset t, ∃ i : Fin 4, eval4 t i = x := by
      intro t x hx
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    let mkChain : (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → (ht : t ∈ D₀.tets) →
        (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Finset (Fin K₁.n) :=
      fun t ht p =>
        let mk := sdMkInTet D₀ t ht
        let e := eval4 t
        {mk {e p.1}, mk {e p.1, e p.2.1}, mk {e p.1, e p.2.1, e p.2.2.1},
         mk {e p.1, e p.2.1, e p.2.2.1, e p.2.2.2}}
    have hEmitEq : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets),
        (sdTetEmit D₀ t ht).map tetFinset = idxPerms4.map (mkChain t ht) := by
      intro t ht
      have hOdSet : ∀ x₀ x₁ x₂ x₃ : Fin K₀.n,
          ({sdMkInTet D₀ t ht {x₀}, sdMkInTet D₀ t ht {x₀, x₁},
            sdMkInTet D₀ t ht {x₀, x₁, x₂, x₃}, sdMkInTet D₀ t ht {x₀, x₁, x₂}} :
            Finset (Fin K₁.n)) =
          {sdMkInTet D₀ t ht {x₀}, sdMkInTet D₀ t ht {x₀, x₁},
            sdMkInTet D₀ t ht {x₀, x₁, x₂}, sdMkInTet D₀ t ht {x₀, x₁, x₂, x₃}} := by
        intro x₀ x₁ x₂ x₃; ext z; simp; tauto
      dsimp only [sdTetEmit, idxPerms4, mkChain, eval4, List.map, tetFinset]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hOdSet]
    have hMkChain_props : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ D₀.tets)
        (p : Fin 4 × Fin 4 × Fin 4 × Fin 4), p ∈ idxPerms4 →
        let mk := sdMkInTet D₀ t ht
        let e := eval4 t
        Φ (mk {e p.1}) = {e p.1} ∧
        Φ (mk {e p.1, e p.2.1}) = {e p.1, e p.2.1} ∧
        Φ (mk {e p.1, e p.2.1, e p.2.2.1}) = {e p.1, e p.2.1, e p.2.2.1} ∧
        Φ (mk {e p.1, e p.2.1, e p.2.2.1, e p.2.2.2}) = tetFinset t ∧
        (Φ (mk {e p.1})).card = 1 ∧
        (Φ (mk {e p.1, e p.2.1})).card = 2 ∧
        (Φ (mk {e p.1, e p.2.1, e p.2.2.1})).card = 3 ∧
        (Φ (mk {e p.1, e p.2.1, e p.2.2.1, e p.2.2.2})).card = 4 := by
      intro t ht p hp
      have hinj := hEval4_inj t ht
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := (hIdxMem p).mp hp
      have he01 : eval4 t p.1 ≠ eval4 t p.2.1 := fun h => h01 (hinj h)
      have he02 : eval4 t p.1 ≠ eval4 t p.2.2.1 := fun h => h02 (hinj h)
      have he12 : eval4 t p.2.1 ≠ eval4 t p.2.2.1 := fun h => h12 (hinj h)
      have hs1_sub : ({eval4 t p.1} : Finset (Fin K₀.n)) ⊆ tetFinset t :=
        Finset.singleton_subset_iff.mpr (hEval4_mem t p.1)
      have hs2_sub : ({eval4 t p.1, eval4 t p.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hEval4_mem t _
      have hs3_sub : ({eval4 t p.1, eval4 t p.2.1, eval4 t p.2.2.1} : Finset (Fin K₀.n)) ⊆ tetFinset t := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact hEval4_mem t _
      have hs4_eq : ({eval4 t p.1, eval4 t p.2.1, eval4 t p.2.2.1, eval4 t p.2.2.2} : Finset (Fin K₀.n)) =
          tetFinset t := by
        ext x
        constructor
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact hEval4_mem t _
        · intro hx
          obtain ⟨i, rfl⟩ := hEval4_surj t x hx
          have hi : i ∈ ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin 4)) := by
            rw [hIdxSet p hp]; exact Finset.mem_univ i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> simp
      have hm1 := hMk_spec t ht {eval4 t p.1} (Finset.singleton_nonempty _) hs1_sub
      have hm2 := hMk_spec t ht {eval4 t p.1, eval4 t p.2.1} (Finset.insert_nonempty _ _) hs2_sub
      have hm3 := hMk_spec t ht {eval4 t p.1, eval4 t p.2.1, eval4 t p.2.2.1}
        (Finset.insert_nonempty _ _) hs3_sub
      have hm4 : Φ (sdMkInTet D₀ t ht {eval4 t p.1, eval4 t p.2.1, eval4 t p.2.2.1, eval4 t p.2.2.2}) =
          tetFinset t := by
        rw [hs4_eq]
        exact hMk_spec t ht (tetFinset t) ⟨eval4 t 0, hEval4_mem t 0⟩ Finset.Subset.rfl
      have hc3 : ({eval4 t p.1, eval4 t p.2.1, eval4 t p.2.2.1} : Finset (Fin K₀.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [he01, he02]), Finset.card_pair he12]
      exact ⟨hm1, hm2, hm3, hm4,
        by rw [hm1, Finset.card_singleton],
        by rw [hm2, Finset.card_pair he01],
        by rw [hm3, hc3],
        by rw [hm4, hCard4 t ht]⟩
    have hNodup₁ : (K₁.tets.map tetFinset).Nodup := by
      change ((D₀.tets.attach.flatMap (fun ⟨t, ht⟩ => sdTetEmit D₀ t ht)).map tetFinset).Nodup
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ht⟩ _
        rw [hEmitEq t ht]
        refine hIdxNodup.map_on (fun p hp q hq hEq => ?_)
        obtain ⟨hp1, hp2, hp3, _, hcp1, hcp2, hcp3, hcp4⟩ := hMkChain_props t ht p hp
        obtain ⟨hq1, hq2, hq3, _, hcq1, hcq2, hcq3, hcq4⟩ := hMkChain_props t ht q hq
        obtain ⟨hu1, hu2, hu3, _⟩ := hChainUniq hcp1 hcp2 hcp3 hcp4 hcq1 hcq2 hcq3 hcq4 hEq
        have hinj := hEval4_inj t ht
        obtain ⟨hp01, hp02, _, hp12, _, _⟩ := (hIdxMem p).mp hp
        obtain ⟨hq01, hq02, _, hq12, _, _⟩ := (hIdxMem q).mp hq
        have he1 : ({eval4 t p.1} : Finset (Fin K₀.n)) = {eval4 t q.1} := by
          rw [← hp1, ← hq1, hu1]
        have h1_eq : p.1 = q.1 := hinj (Finset.singleton_injective he1)
        have he2 : ({eval4 t p.1, eval4 t p.2.1} : Finset (Fin K₀.n)) = {eval4 t q.1, eval4 t q.2.1} := by
          rw [← hp2, ← hq2, hu2]
        have h2_eq : p.2.1 = q.2.1 := by
          rw [h1_eq] at he2
          have her1 : ({eval4 t q.1, eval4 t p.2.1} : Finset (Fin K₀.n)).erase (eval4 t q.1) = {eval4 t p.2.1} :=
            Finset.erase_insert (Finset.notMem_singleton.mpr (fun h => hp01 (h1_eq.trans (hinj h))))
          have her2 : ({eval4 t q.1, eval4 t q.2.1} : Finset (Fin K₀.n)).erase (eval4 t q.1) = {eval4 t q.2.1} :=
            Finset.erase_insert (Finset.notMem_singleton.mpr (fun h => hq01 (hinj h)))
          have : ({eval4 t p.2.1} : Finset (Fin K₀.n)) = {eval4 t q.2.1} := by
            rw [← her1, ← her2, he2]
          exact hinj (Finset.singleton_injective this)
        have he3 : ({eval4 t p.1, eval4 t p.2.1, eval4 t p.2.2.1} : Finset (Fin K₀.n)) =
            {eval4 t q.1, eval4 t q.2.1, eval4 t q.2.2.1} := by
          rw [← hp3, ← hq3, hu3]
        have h3_eq : p.2.2.1 = q.2.2.1 := by
          rw [h1_eq, h2_eq] at he3
          have hn_p : eval4 t p.2.2.1 ∉ ({eval4 t q.1, eval4 t q.2.1} : Finset (Fin K₀.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hp02 (h1_eq.trans (hinj h.symm)), fun h => hp12 (h2_eq.trans (hinj h.symm))⟩
          have hn_q : eval4 t q.2.2.1 ∉ ({eval4 t q.1, eval4 t q.2.1} : Finset (Fin K₀.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hq02 (hinj h.symm), fun h => hq12 (hinj h.symm)⟩
          have hs_p : ({eval4 t q.1, eval4 t q.2.1, eval4 t p.2.2.1} : Finset (Fin K₀.n)) \
              {eval4 t q.1, eval4 t q.2.1} = {eval4 t p.2.2.1} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact absurd (Or.inr rfl) hnot
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simpa using hn_p⟩
          have hs_q : ({eval4 t q.1, eval4 t q.2.1, eval4 t q.2.2.1} : Finset (Fin K₀.n)) \
              {eval4 t q.1, eval4 t q.2.1} = {eval4 t q.2.2.1} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact absurd (Or.inr rfl) hnot
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by simpa using hn_q⟩
          have : ({eval4 t p.2.2.1} : Finset (Fin K₀.n)) = {eval4 t q.2.2.1} := by
            rw [← hs_p, ← hs_q, he3]
          exact hinj (Finset.singleton_injective this)
        have h4_eq : p.2.2.2 = q.2.2.2 := by
          have hp_u := hIdxSet p hp
          have hq_u := hIdxSet q hq
          rw [h1_eq, h2_eq, h3_eq] at hp_u
          obtain ⟨_, _, hp03, _, hp13, hp23⟩ := (hIdxMem p).mp hp
          obtain ⟨_, _, hq03, _, hq13, hq23⟩ := (hIdxMem q).mp hq
          have hm_q : p.2.2.2 ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin 4)) := by
            rw [hq_u]; exact Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_q
          rcases hm_q with h | h | h | h
          · exact absurd (h1_eq.trans h.symm) hp03
          · exact absurd (h2_eq.trans h.symm) hp13
          · exact absurd (h3_eq.trans h.symm) hp23
          · exact h
        exact Prod.ext h1_eq (Prod.ext h2_eq (Prod.ext h3_eq h4_eq))
      · have hTetsNodup : D₀.tets.Nodup := List.Nodup.of_map tetFinset hNodup₀
        have hAttNodup : D₀.tets.attach.Nodup := List.nodup_attach.mpr hTetsNodup
        refine hAttNodup.pairwise_of_forall_ne (fun ⟨t₁, ht₁⟩ _ ⟨t₂, ht₂⟩ _ hne Q hQ₁ hQ₂ => ?_)
        dsimp only at hQ₁ hQ₂
        rw [hEmitEq t₁ ht₁] at hQ₁
        rw [hEmitEq t₂ ht₂] at hQ₂
        obtain ⟨p₁, hp₁, hEq₁⟩ := List.mem_map.mp hQ₁
        obtain ⟨p₂, hp₂, hEq₂⟩ := List.mem_map.mp hQ₂
        obtain ⟨_, _, _, hm4_1, hc1_1, hc2_1, hc3_1, hc4_1⟩ := hMkChain_props t₁ ht₁ p₁ hp₁
        obtain ⟨_, _, _, hm4_2, hc1_2, hc2_2, hc3_2, hc4_2⟩ := hMkChain_props t₂ ht₂ p₂ hp₂
        obtain ⟨_, _, _, hu4⟩ := hChainUniq hc1_1 hc2_1 hc3_1 hc4_1 hc1_2 hc2_2 hc3_2 hc4_2
          (hEq₁.trans hEq₂.symm)
        have hTetEq : tetFinset t₁ = tetFinset t₂ := by rw [← hm4_1, ← hm4_2, hu4]
        exact hne (Subtype.ext (hMapNodupInj hNodup₀ t₁ ht₁ t₂ ht₂ hTetEq))
    have hChainChar : ∀ Q : Finset (Fin K₁.n),
        Q ∈ K₁.tets.map tetFinset ↔
          ∃ u₁ u₂ u₃ u₄ : Fin K₁.n,
            Q = {u₁, u₂, u₃, u₄} ∧
            (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧
            Φ u₄ ∈ K₀.tets.map tetFinset ∧
            Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧ Φ u₃ ⊆ Φ u₄ := by
      intro Q
      change Q ∈ (D₀.tets.attach.flatMap (fun ⟨t, ht⟩ => sdTetEmit D₀ t ht)).map tetFinset ↔ _
      rw [List.map_flatMap]
      constructor
      · intro hQ
        obtain ⟨⟨t, ht⟩, _, hQt⟩ := List.mem_flatMap.mp hQ
        rw [hEmitEq t ht] at hQt
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hQt
        obtain ⟨hm1, hm2, hm3, hm4, hc1, hc2, hc3, _⟩ := hMkChain_props t ht p hp
        have ht_map : Φ (sdMkInTet D₀ t ht {eval4 t p.1, eval4 t p.2.1, eval4 t p.2.2.1, eval4 t p.2.2.2}) ∈
            K₀.tets.map tetFinset := by
          rw [hm4]; exact List.mem_map_of_mem ht
        refine ⟨_, _, _, _, rfl, hc1, hc2, hc3, ht_map, ?_, ?_, ?_⟩
        · rw [hm1, hm2]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
        · rw [hm2, hm3]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> tauto
        · rw [hm3, hm4]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact hEval4_mem t _
      · rintro ⟨u₁, u₂, u₃, u₄, rfl, hc1, hc2, hc3, hu4_mem, hs12, hs23, hs34⟩
        obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hu4_mem
        have hc4 : (Φ u₄).card = 4 := by rw [← ht_eq, hCard4 t ht]
        obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hc1
        have hx₀_u2 : x₀ ∈ Φ u₂ := hs12 (hx₀_eq ▸ Finset.mem_singleton_self x₀)
        have hc_d2 : (Φ u₂ \ Φ u₁).card = 1 := by rw [Finset.card_sdiff_of_subset hs12, hc2, hc1]
        obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hc_d2
        obtain ⟨hx₁_u2, hx₁_not1⟩ := Finset.mem_sdiff.mp (hx₁_eq ▸ Finset.mem_singleton_self x₁)
        have h01 : x₀ ≠ x₁ := fun h => hx₁_not1 (h ▸ hx₀_eq ▸ Finset.mem_singleton_self x₀)
        have hu₂_eq : Φ u₂ = {x₀, x₁} := by
          calc Φ u₂ = (Φ u₂ \ Φ u₁) ∪ Φ u₁ := (Finset.sdiff_union_of_subset hs12).symm
            _ = {x₁} ∪ {x₀} := by rw [hx₁_eq, hx₀_eq]
            _ = {x₀, x₁} := by ext z; simp [or_comm]
        have hc_d3 : (Φ u₃ \ Φ u₂).card = 1 := by rw [Finset.card_sdiff_of_subset hs23, hc3, hc2]
        obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hc_d3
        obtain ⟨hx₂_u3, hx₂_not2⟩ := Finset.mem_sdiff.mp (hx₂_eq ▸ Finset.mem_singleton_self x₂)
        have hx₂_not2' : x₂ ∉ ({x₀, x₁} : Finset (Fin K₀.n)) := hu₂_eq ▸ hx₂_not2
        have h02 : x₀ ≠ x₂ := fun h => hx₂_not2' (h ▸ by simp)
        have h12 : x₁ ≠ x₂ := fun h => hx₂_not2' (h ▸ by simp)
        have hu₃_eq : Φ u₃ = {x₀, x₁, x₂} := by
          calc Φ u₃ = (Φ u₃ \ Φ u₂) ∪ Φ u₂ := (Finset.sdiff_union_of_subset hs23).symm
            _ = {x₂} ∪ {x₀, x₁} := by rw [hx₂_eq, hu₂_eq]
            _ = {x₀, x₁, x₂} := by ext z; simp; tauto
        have hc_d4 : (Φ u₄ \ Φ u₃).card = 1 := by rw [Finset.card_sdiff_of_subset hs34, hc4, hc3]
        obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hc_d4
        obtain ⟨hx₃_u4, hx₃_not3⟩ := Finset.mem_sdiff.mp (hx₃_eq ▸ Finset.mem_singleton_self x₃)
        have hx₃_not3' : x₃ ∉ ({x₀, x₁, x₂} : Finset (Fin K₀.n)) := hu₃_eq ▸ hx₃_not3
        have h03 : x₀ ≠ x₃ := fun h => hx₃_not3' (h ▸ by simp)
        have h13 : x₁ ≠ x₃ := fun h => hx₃_not3' (h ▸ by simp)
        have h23 : x₂ ≠ x₃ := fun h => hx₃_not3' (h ▸ by simp)
        have hu₄_eq : Φ u₄ = {x₀, x₁, x₂, x₃} := by
          calc Φ u₄ = (Φ u₄ \ Φ u₃) ∪ Φ u₃ := (Finset.sdiff_union_of_subset hs34).symm
            _ = {x₃} ∪ {x₀, x₁, x₂} := by rw [hx₃_eq, hu₃_eq]
            _ = {x₀, x₁, x₂, x₃} := by ext z; simp; tauto
        have hx₀_t : x₀ ∈ tetFinset t := ht_eq ▸ hs34 (hs23 hx₀_u2)
        have hx₁_t : x₁ ∈ tetFinset t := ht_eq ▸ hs34 (hs23 hx₁_u2)
        have hx₂_t : x₂ ∈ tetFinset t := ht_eq ▸ hs34 hx₂_u3
        have hx₃_t : x₃ ∈ tetFinset t := ht_eq ▸ hx₃_u4
        obtain ⟨i₀, hi₀⟩ := hEval4_surj t x₀ hx₀_t
        obtain ⟨i₁, hi₁⟩ := hEval4_surj t x₁ hx₁_t
        obtain ⟨i₂, hi₂⟩ := hEval4_surj t x₂ hx₂_t
        obtain ⟨i₃, hi₃⟩ := hEval4_surj t x₃ hx₃_t
        let p : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (i₀, i₁, i₂, i₃)
        have hp : p ∈ idxPerms4 := (hIdxMem (i₀, i₁, i₂, i₃)).mpr
          ⟨fun h => h01 (by dsimp at h; rw [← hi₀, ← hi₁, h]),
           fun h => h02 (by dsimp at h; rw [← hi₀, ← hi₂, h]),
           fun h => h03 (by dsimp at h; rw [← hi₀, ← hi₃, h]),
           fun h => h12 (by dsimp at h; rw [← hi₁, ← hi₂, h]),
           fun h => h13 (by dsimp at h; rw [← hi₁, ← hi₃, h]),
           fun h => h23 (by dsimp at h; rw [← hi₂, ← hi₃, h])⟩
        obtain ⟨hm1, hm2, hm3, hm4, _, _, _, _⟩ := hMkChain_props t ht p hp
        dsimp only [p] at hm1 hm2 hm3 hm4
        rw [hi₀] at hm1 hm2 hm3
        rw [hi₁] at hm2 hm3
        rw [hi₂] at hm3
        have eq1 : sdMkInTet D₀ t ht {eval4 t i₀} = u₁ := by
          apply hΦ_inj
          rw [hMk_spec t ht {eval4 t i₀} (Finset.singleton_nonempty _)
            (Finset.singleton_subset_iff.mpr (hEval4_mem t i₀)), hi₀, hx₀_eq]
        have eq2 : sdMkInTet D₀ t ht {eval4 t i₀, eval4 t i₁} = u₂ := by
          apply hΦ_inj; rw [hi₀, hi₁, hm2, hu₂_eq]
        have eq3 : sdMkInTet D₀ t ht {eval4 t i₀, eval4 t i₁, eval4 t i₂} = u₃ := by
          apply hΦ_inj; rw [hi₀, hi₁, hi₂, hm3, hu₃_eq]
        have eq4 : sdMkInTet D₀ t ht {eval4 t i₀, eval4 t i₁, eval4 t i₂, eval4 t i₃} = u₄ := by
          apply hΦ_inj; rw [hm4, ht_eq]
        refine List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ?_⟩
        rw [hEmitEq t ht]
        refine List.mem_map.mpr ⟨p, hp, ?_⟩
        dsimp [mkChain, p]
        rw [eq1, eq2, eq3, eq4]
    have hLkSpec : ∀ u : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map
          (fun q => tetFinset q \ {u})
        lkTris.Nodup ∧
        ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔ (u ∉ F ∧ insert u F ∈ K₁.tets.map tetFinset) := by
      intro u lkTris
      have hLkEq : lkTris = ((K₁.tets.map tetFinset).filter (fun Q => decide (u ∈ Q))).map
          (fun Q => Q \ {u}) := by
        dsimp [lkTris]; rw [List.filter_map, List.map_map]; rfl
      refine ⟨?_, ?_⟩
      · rw [hLkEq]
        refine (hNodup₁.filter _).map_on (fun Q₁ hQ₁ Q₂ hQ₂ hEq => ?_)
        have hu₁ : u ∈ Q₁ := of_decide_eq_true (List.mem_filter.mp hQ₁).2
        have hu₂ : u ∈ Q₂ := of_decide_eq_true (List.mem_filter.mp hQ₂).2
        calc Q₁ = insert u (Q₁ \ {u}) := (Finset.insert_sdiff_self_of_mem hu₁).symm
          _ = insert u (Q₂ \ {u}) := by rw [hEq]
          _ = Q₂ := Finset.insert_sdiff_self_of_mem hu₂
      · intro F
        rw [hLkEq, List.mem_map]
        constructor
        · rintro ⟨Q, hQ, rfl⟩
          obtain ⟨hQ_mem, huQ_dec⟩ := List.mem_filter.mp hQ
          have huQ : u ∈ Q := of_decide_eq_true huQ_dec
          exact ⟨by simp, by rwa [Finset.insert_sdiff_self_of_mem huQ]⟩
        · rintro ⟨hu_not, hIns_mem⟩
          refine ⟨insert u F, List.mem_filter.mpr ⟨hIns_mem, decide_eq_true (Finset.mem_insert_self u F)⟩, ?_⟩
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hu_not]
    have hNodupLen1 : ∀ {α : Type} {L : List α} (p : α → Bool),
        L.Nodup → ((L.filter p).length = 1 ↔ ∃ x ∈ L, p x = true ∧ ∀ y ∈ L, p y = true → y = x) := by
      intro α L p hnd
      have hM_nd : (L.filter p).Nodup := hnd.filter p
      constructor
      · intro hlen
        cases hM : L.filter p with
        | nil => rw [hM] at hlen; simp at hlen
        | cons x xs =>
          rw [hM, List.length_cons] at hlen
          have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
          subst hxs
          have hx_in : x ∈ L.filter p := by rw [hM]; simp
          obtain ⟨hxL, hxp⟩ := List.mem_filter.mp hx_in
          refine ⟨x, hxL, hxp, fun y hyL hyp => ?_⟩
          have hy_in : y ∈ L.filter p := List.mem_filter.mpr ⟨hyL, hyp⟩
          rw [hM, List.mem_singleton] at hy_in
          exact hy_in
      · rintro ⟨x, hxL, hxp, hUniq⟩
        have hx_in : x ∈ L.filter p := List.mem_filter.mpr ⟨hxL, hxp⟩
        cases hM : L.filter p with
        | nil => rw [hM] at hx_in; cases hx_in
        | cons a rest =>
          cases rest with
          | nil => rfl
          | cons b rest' =>
            rw [hM, List.nodup_cons] at hM_nd
            have ha : a ∈ L.filter p := by rw [hM]; simp
            have hb : b ∈ L.filter p := by rw [hM]; simp
            have ha_eq : a = x := hUniq a (List.mem_filter.mp ha).1 (List.mem_filter.mp ha).2
            have hb_eq : b = x := hUniq b (List.mem_filter.mp hb).1 (List.mem_filter.mp hb).2
            exact absurd (ha_eq.trans hb_eq.symm ▸ List.mem_cons_self) hM_nd.1
    have hBdryChar : ∀ {N_b : ℕ} (K : ZHLoopMan3 N_b),
        (K.tets.map tetFinset).Nodup →
        ∀ f : Finset (Fin K.n),
          K.isBdryFace f ↔
            (f.card = 3 ∧ ∃ S₀ ∈ K.tets.map tetFinset,
              f ⊆ S₀ ∧ ∀ S ∈ K.tets.map tetFinset, f ⊆ S → S = S₀) := by
      intro N_b K hnd f
      unfold ZHLoopMan3.isBdryFace
      have hLenEq : (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length =
          ((K.tets.map tetFinset).filter (fun S => decide (f ⊆ S))).length := by
        rw [List.filter_map, List.length_map]; rfl
      rw [hLenEq, hNodupLen1 _ hnd]
      simp only [decide_eq_true_eq]
    have hBdryIff : ∀ u : Fin K₁.n,
        (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔
          (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ Φ u ⊆ f) := by
      intro u
      constructor
      · rintro ⟨F, hFB, huF⟩
        obtain ⟨hFc3, Q₀, hQ₀_mem, hF_sub, hQ₀_uniq⟩ := (hBdryChar K₁ hNodup₁ F).mp hFB
        obtain ⟨u₁, u₂, u₃, u₄, hQ₀_eq, hc1, hc2, hc3, hu4_mem, hs12, hs23, hs34⟩ :=
          (hChainChar Q₀).mp hQ₀_mem
        obtain ⟨t₀, ht₀, ht₀_eq⟩ := List.mem_map.mp hu4_mem
        have hc4 : (Φ u₄).card = 4 := by rw [← ht₀_eq, hCard4 t₀ ht₀]
        have hu1_in : u₁ ∈ F := by
          by_contra hnot
          have hsub : F ⊆ {u₂, u₃, u₄} := fun z hz => by
            have hzQ := hQ₀_eq ▸ hF_sub hz
            rcases Finset.mem_insert.mp hzQ with rfl | h
            · exact absurd hz hnot
            · exact h
          obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hc2
          have hx_t : ({x} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ :=
            Finset.singleton_subset_iff.mpr (ht₀_eq ▸ hs34 (hs23 (hxy_eq ▸ by simp)))
          have hy_t : ({y} : Finset (Fin K₀.n)) ⊆ tetFinset t₀ :=
            Finset.singleton_subset_iff.mpr (ht₀_eq ▸ hs34 (hs23 (hxy_eq ▸ by simp)))
          obtain ⟨vx, hvx⟩ := hΦ_surj {x} ⟨x, by simp⟩ ⟨t₀, ht₀, hx_t⟩
          obtain ⟨vy, hvy⟩ := hΦ_surj {y} ⟨y, by simp⟩ ⟨t₀, ht₀, hy_t⟩
          have hQx : ({vx, u₂, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
            (hChainChar _).mpr ⟨vx, u₂, u₃, u₄, rfl, by rw [hvx, Finset.card_singleton], hc2, hc3,
              hu4_mem, by rw [hvx, hxy_eq]; simp, hs23, hs34⟩
          have hQy : ({vy, u₂, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
            (hChainChar _).mpr ⟨vy, u₂, u₃, u₄, rfl, by rw [hvy, Finset.card_singleton], hc2, hc3,
              hu4_mem, by rw [hvy, hxy_eq]; simp, hs23, hs34⟩
          have hEqx := hQ₀_uniq _ hQx (hsub.trans (Finset.subset_insert _ _))
          have hEqy := hQ₀_uniq _ hQy (hsub.trans (Finset.subset_insert _ _))
          obtain ⟨hvxy, _, _, _⟩ := hChainUniq
            (by rw [hvx, Finset.card_singleton]) hc2 hc3 hc4
            (by rw [hvy, Finset.card_singleton]) hc2 hc3 hc4 (hEqx.trans hEqy.symm)
          have : ({x} : Finset (Fin K₀.n)) = {y} := by rw [← hvx, ← hvy, hvxy]
          exact hxy (Finset.singleton_injective this)
        have hu2_in : u₂ ∈ F := by
          by_contra hnot
          have hsub : F ⊆ {u₁, u₃, u₄} := fun z hz => by
            have hzQ := hQ₀_eq ▸ hF_sub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hz hnot
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hc_d : (Φ u₃ \ Φ u₁).card = 2 := by
            rw [Finset.card_sdiff_of_subset (hs12.trans hs23), hc3, hc1]
          obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hc_d
          obtain ⟨hx_u3, hx_n1⟩ := Finset.mem_sdiff.mp (hxy_eq ▸ Finset.mem_insert_self x {y})
          obtain ⟨hy_u3, hy_n1⟩ := Finset.mem_sdiff.mp
            (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          have hsx_sub : insert x (Φ u₁) ⊆ Φ u₃ := Finset.insert_subset_iff.mpr ⟨hx_u3, hs12.trans hs23⟩
          have hsy_sub : insert y (Φ u₁) ⊆ Φ u₃ := Finset.insert_subset_iff.mpr ⟨hy_u3, hs12.trans hs23⟩
          have hsx_c : (insert x (Φ u₁)).card = 2 := by rw [Finset.card_insert_of_notMem hx_n1, hc1]
          have hsy_c : (insert y (Φ u₁)).card = 2 := by rw [Finset.card_insert_of_notMem hy_n1, hc1]
          obtain ⟨wx, hwx⟩ := hΦ_surj (insert x (Φ u₁)) ⟨x, by simp⟩
            ⟨t₀, ht₀, hsx_sub.trans (hs34.trans (ht₀_eq ▸ Finset.Subset.rfl))⟩
          obtain ⟨wy, hwy⟩ := hΦ_surj (insert y (Φ u₁)) ⟨y, by simp⟩
            ⟨t₀, ht₀, hsy_sub.trans (hs34.trans (ht₀_eq ▸ Finset.Subset.rfl))⟩
          have hQx : ({u₁, wx, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
            (hChainChar _).mpr ⟨u₁, wx, u₃, u₄, rfl, hc1, hwx ▸ hsx_c, hc3, hu4_mem,
              hwx ▸ Finset.subset_insert _ _, hwx ▸ hsx_sub, hs34⟩
          have hQy : ({u₁, wy, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
            (hChainChar _).mpr ⟨u₁, wy, u₃, u₄, rfl, hc1, hwy ▸ hsy_c, hc3, hu4_mem,
              hwy ▸ Finset.subset_insert _ _, hwy ▸ hsy_sub, hs34⟩
          have hF_x : F ⊆ {u₁, wx, u₃, u₄} := hsub.trans (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
          have hF_y : F ⊆ {u₁, wy, u₃, u₄} := hsub.trans (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
          obtain ⟨_, hwxy, _, _⟩ := hChainUniq hc1 (hwx ▸ hsx_c) hc3 hc4 hc1 (hwy ▸ hsy_c) hc3 hc4
            ((hQ₀_uniq _ hQx hF_x).trans (hQ₀_uniq _ hQy hF_y).symm)
          have hInsEq : insert x (Φ u₁) = insert y (Φ u₁) := by rw [← hwx, ← hwy, hwxy]
          have hx_in_y : x ∈ insert y (Φ u₁) := hInsEq ▸ Finset.mem_insert_self x (Φ u₁)
          rcases Finset.mem_insert.mp hx_in_y with h | h
          · exact hxy h
          · exact hx_n1 h
        have hu3_in : u₃ ∈ F := by
          by_contra hnot
          have hsub : F ⊆ {u₁, u₂, u₄} := fun z hz => by
            have hzQ := hQ₀_eq ▸ hF_sub hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzQ ⊢
            rcases hzQ with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hz hnot
            · exact Or.inr (Or.inr rfl)
          have hc_d : (Φ u₄ \ Φ u₂).card = 2 := by rw [Finset.card_sdiff_of_subset (hs23.trans hs34), hc4, hc2]
          obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hc_d
          obtain ⟨hx_u4, hx_n2⟩ := Finset.mem_sdiff.mp (hxy_eq ▸ Finset.mem_insert_self x {y})
          obtain ⟨hy_u4, hy_n2⟩ := Finset.mem_sdiff.mp
            (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          have hsx_sub : insert x (Φ u₂) ⊆ Φ u₄ := Finset.insert_subset_iff.mpr ⟨hx_u4, hs23.trans hs34⟩
          have hsy_sub : insert y (Φ u₂) ⊆ Φ u₄ := Finset.insert_subset_iff.mpr ⟨hy_u4, hs23.trans hs34⟩
          have hsx_c : (insert x (Φ u₂)).card = 3 := by rw [Finset.card_insert_of_notMem hx_n2, hc2]
          have hsy_c : (insert y (Φ u₂)).card = 3 := by rw [Finset.card_insert_of_notMem hy_n2, hc2]
          obtain ⟨wx, hwx⟩ := hΦ_surj (insert x (Φ u₂)) ⟨x, by simp⟩
            ⟨t₀, ht₀, hsx_sub.trans (ht₀_eq ▸ Finset.Subset.rfl)⟩
          obtain ⟨wy, hwy⟩ := hΦ_surj (insert y (Φ u₂)) ⟨y, by simp⟩
            ⟨t₀, ht₀, hsy_sub.trans (ht₀_eq ▸ Finset.Subset.rfl)⟩
          have hQx : ({u₁, u₂, wx, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
            (hChainChar _).mpr ⟨u₁, u₂, wx, u₄, rfl, hc1, hc2, hwx ▸ hsx_c, hu4_mem,
              hs12, hwx ▸ Finset.subset_insert _ _, hwx ▸ hsx_sub⟩
          have hQy : ({u₁, u₂, wy, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
            (hChainChar _).mpr ⟨u₁, u₂, wy, u₄, rfl, hc1, hc2, hwy ▸ hsy_c, hu4_mem,
              hs12, hwy ▸ Finset.subset_insert _ _, hwy ▸ hsy_sub⟩
          have hF_x : F ⊆ {u₁, u₂, wx, u₄} := hsub.trans (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
          have hF_y : F ⊆ {u₁, u₂, wy, u₄} := hsub.trans (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
          obtain ⟨_, _, hwxy, _⟩ := hChainUniq hc1 hc2 (hwx ▸ hsx_c) hc4 hc1 hc2 (hwy ▸ hsy_c) hc4
            ((hQ₀_uniq _ hQx hF_x).trans (hQ₀_uniq _ hQy hF_y).symm)
          have hInsEq : insert x (Φ u₂) = insert y (Φ u₂) := by rw [← hwx, ← hwy, hwxy]
          have hx_in_y : x ∈ insert y (Φ u₂) := hInsEq ▸ Finset.mem_insert_self x (Φ u₂)
          rcases Finset.mem_insert.mp hx_in_y with h | h
          · exact hxy h
          · exact hx_n2 h
        have h123_sub : ({u₁, u₂, u₃} : Finset (Fin K₁.n)) ⊆ F := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have h12_ne : u₁ ≠ u₂ := fun h => by rw [h, hc2] at hc1; omega
        have h13_ne : u₁ ≠ u₃ := fun h => by rw [h, hc3] at hc1; omega
        have h23_ne : u₂ ≠ u₃ := fun h => by rw [h, hc3] at hc2; omega
        have h123_c : ({u₁, u₂, u₃} : Finset (Fin K₁.n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne]), Finset.card_pair h23_ne]
        have hF_eq : F = {u₁, u₂, u₃} :=
          (Finset.eq_of_subset_of_card_le h123_sub (by rw [hFc3, h123_c])).symm
        have hu_sub3 : Φ u ⊆ Φ u₃ := by
          rw [hF_eq] at huF
          simp only [Finset.mem_insert, Finset.mem_singleton] at huF
          rcases huF with rfl | rfl | rfl
          · exact hs12.trans hs23
          · exact hs23
          · exact Finset.Subset.rfl
        refine ⟨Φ u₃, (hBdryChar K₀ hNodup₀ (Φ u₃)).mpr ⟨hc3, Φ u₄, hu4_mem, hs34, ?_⟩, hu_sub3⟩
        intro S hS_mem h3_sub_S
        obtain ⟨t_S, ht_S, ht_S_eq⟩ := List.mem_map.mp hS_mem
        have hS_c4 : S.card = 4 := by rw [← ht_S_eq, hCard4 t_S ht_S]
        obtain ⟨w₄, hw₄⟩ := hΦ_surj S (Finset.card_pos.mp (by omega)) ⟨t_S, ht_S, ht_S_eq.symm ▸ Finset.Subset.rfl⟩
        have hQ_S : ({u₁, u₂, u₃, w₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
          (hChainChar _).mpr ⟨u₁, u₂, u₃, w₄, rfl, hc1, hc2, hc3, hw₄ ▸ hS_mem, hs12, hs23, hw₄ ▸ h3_sub_S⟩
        have hF_sub_QS : F ⊆ {u₁, u₂, u₃, w₄} := by
          rw [hF_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        obtain ⟨_, _, _, hw4_eq⟩ := hChainUniq hc1 hc2 hc3 (hw₄ ▸ hS_c4) hc1 hc2 hc3 hc4
          ((hQ₀_uniq _ hQ_S hF_sub_QS).trans hQ₀_eq)
        rw [← hw₄, hw4_eq]
      · rintro ⟨f, hfB, hu_sub_f⟩
        obtain ⟨hfc3, S₀, hS₀_mem, hf_sub_S₀, hS₀_uniq⟩ := (hBdryChar K₀ hNodup₀ f).mp hfB
        obtain ⟨t₀, ht₀, ht₀_eq⟩ := List.mem_map.mp hS₀_mem
        have hS₀_c4 : S₀.card = 4 := by rw [← ht₀_eq, hCard4 t₀ ht₀]
        have hu_pos : 0 < (Φ u).card := Finset.card_pos.mpr (hΦ_mem u).1
        have hu_le3 : (Φ u).card ≤ 3 := hfc3 ▸ Finset.card_le_card hu_sub_f
        have hExtend : ∃ s₁ s₂ : Finset (Fin K₀.n),
            s₁.card = 1 ∧ s₂.card = 2 ∧ s₁ ⊆ s₂ ∧ s₂ ⊆ f ∧
            (Φ u = s₁ ∨ Φ u = s₂ ∨ Φ u = f) := by
          have hrc : (Φ u).card = 1 ∨ (Φ u).card = 2 ∨ (Φ u).card = 3 := by omega
          rcases hrc with hc1 | hc2 | hc3
          · have hc_d : (f \ Φ u).card = 2 := by rw [Finset.card_sdiff_of_subset hu_sub_f, hfc3, hc1]
            obtain ⟨y, hy_sd⟩ := Finset.card_pos.mp (by omega : 0 < (f \ Φ u).card)
            obtain ⟨hy_f, hy_nu⟩ := Finset.mem_sdiff.mp hy_sd
            exact ⟨Φ u, insert y (Φ u), hc1, by rw [Finset.card_insert_of_notMem hy_nu, hc1],
              Finset.subset_insert _ _, Finset.insert_subset_iff.mpr ⟨hy_f, hu_sub_f⟩, Or.inl rfl⟩
          · obtain ⟨x, hx_u⟩ := (hΦ_mem u).1
            exact ⟨{x}, Φ u, Finset.card_singleton x, hc2, Finset.singleton_subset_iff.mpr hx_u,
              hu_sub_f, Or.inr (Or.inl rfl)⟩
          · have hu_eq_f : Φ u = f := Finset.eq_of_subset_of_card_le hu_sub_f (by omega)
            obtain ⟨x, y, _, hxy, _, _, hxyz⟩ := Finset.card_eq_three.mp hfc3
            refine ⟨{x}, {x, y}, Finset.card_singleton x, Finset.card_pair hxy,
              Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y}), ?_,
              Or.inr (Or.inr hu_eq_f)⟩
            rw [hxyz]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        obtain ⟨s₁, s₂, hs1_c, hs2_c, hs12, hs2f, hu_cases⟩ := hExtend
        have hf_sub_t₀ : f ⊆ tetFinset t₀ := ht₀_eq ▸ hf_sub_S₀
        obtain ⟨u₁, hu₁⟩ := hΦ_surj s₁ (Finset.card_pos.mp (by omega))
          ⟨t₀, ht₀, hs12.trans (hs2f.trans hf_sub_t₀)⟩
        obtain ⟨u₂, hu₂⟩ := hΦ_surj s₂ (Finset.card_pos.mp (by omega))
          ⟨t₀, ht₀, hs2f.trans hf_sub_t₀⟩
        obtain ⟨u₃, hu₃⟩ := hΦ_surj f (Finset.card_pos.mp (by omega)) ⟨t₀, ht₀, hf_sub_t₀⟩
        obtain ⟨u₄, hu₄⟩ := hΦ_surj S₀ (Finset.card_pos.mp (by omega)) ⟨t₀, ht₀, ht₀_eq ▸ Finset.Subset.rfl⟩
        let F : Finset (Fin K₁.n) := {u₁, u₂, u₃}
        have h12_ne : u₁ ≠ u₂ := fun h => by
          have : s₁.card = s₂.card := by rw [← hu₁, ← hu₂, h]
          omega
        have h13_ne : u₁ ≠ u₃ := fun h => by
          have : s₁.card = f.card := by rw [← hu₁, ← hu₃, h]
          omega
        have h23_ne : u₂ ≠ u₃ := fun h => by
          have : s₂.card = f.card := by rw [← hu₂, ← hu₃, h]
          omega
        have hFc3 : F.card = 3 := by
          dsimp [F]
          rw [Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne]), Finset.card_pair h23_ne]
        have huF : u ∈ F := by
          dsimp [F]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hu_cases with h1 | h2 | h3
          · exact Or.inl (hΦ_inj (h1.trans hu₁.symm))
          · exact Or.inr (Or.inl (hΦ_inj (h2.trans hu₂.symm)))
          · exact Or.inr (Or.inr (hΦ_inj (h3.trans hu₃.symm)))
        have hQ₀_mem : ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) ∈ K₁.tets.map tetFinset :=
          (hChainChar _).mpr ⟨u₁, u₂, u₃, u₄, rfl, hu₁ ▸ hs1_c, hu₂ ▸ hs2_c, hu₃ ▸ hfc3,
            hu₄ ▸ hS₀_mem, by rw [hu₁, hu₂]; exact hs12, by rw [hu₂, hu₃]; exact hs2f,
            by rw [hu₃, hu₄]; exact hf_sub_S₀⟩
        have hF_sub : F ⊆ {u₁, u₂, u₃, u₄} := by
          intro z hz; dsimp [F] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
        refine ⟨F, (hBdryChar K₁ hNodup₁ F).mpr ⟨hFc3, {u₁, u₂, u₃, u₄}, hQ₀_mem, hF_sub, ?_⟩, huF⟩
        intro Q hQ_mem hFQ
        obtain ⟨v₁, v₂, v₃, v₄, rfl, hvc1, hvc2, hvc3, hv4_mem, _, _, hvs34⟩ := (hChainChar Q).mp hQ_mem
        obtain ⟨tv, htv, htv_eq⟩ := List.mem_map.mp hv4_mem
        have hvc4 : (Φ v₄).card = 4 := by rw [← htv_eq, hCard4 tv htv]
        have hm1 : u₁ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := hFQ (by simp [F])
        have hm2 : u₂ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := hFQ (by simp [F])
        have hm3 : u₃ ∈ ({v₁, v₂, v₃, v₄} : Finset (Fin K₁.n)) := hFQ (by simp [F])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
        have huc1 : (Φ u₁).card = 1 := hu₁ ▸ hs1_c
        have huc2 : (Φ u₂).card = 2 := hu₂ ▸ hs2_c
        have huc3 : (Φ u₃).card = 3 := hu₃ ▸ hfc3
        have eq1 : u₁ = v₁ := by rcases hm1 with rfl | rfl | rfl | rfl <;> first | rfl | omega
        have eq2 : u₂ = v₂ := by rcases hm2 with rfl | rfl | rfl | rfl <;> first | rfl | omega
        have eq3 : u₃ = v₃ := by rcases hm3 with rfl | rfl | rfl | rfl <;> first | rfl | omega
        have hf_sub_v4 : f ⊆ Φ v₄ := by rw [← hu₃, eq3]; exact hvs34
        have hv4_eq_S0 : Φ v₄ = S₀ := hS₀_uniq (Φ v₄) hv4_mem hf_sub_v4
        have eq4 : v₄ = u₄ := hΦ_inj (hv4_eq_S0.trans hu₄.symm)
        rw [eq1, eq2, eq3, eq4]
    exact ⟨hΦ_inj, hΦ_mem, hΦ_surj, hNodup₁, hChainChar, hLkSpec, hBdryIff⟩
  have test_FromSpec : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K₀ K₁ : ZHLoopMan3 N_base)
      (Φ : Fin K₁.n → Finset (Fin K₀.n)),
      IsValidZHLoopMan3 M_carr M_bdry K₀ →
      Function.Injective Φ →
      (∀ u : Fin K₁.n, (Φ u).Nonempty ∧ ∃ t ∈ K₀.tets, Φ u ⊆ tetFinset t) →
      (∀ s : Finset (Fin K₀.n), s.Nonempty → (∃ t ∈ K₀.tets, s ⊆ tetFinset t) →
        ∃ u : Fin K₁.n, Φ u = s) →
      (∀ Q : Finset (Fin K₁.n),
        Q ∈ K₁.tets.map tetFinset ↔
          ∃ u₁ u₂ u₃ u₄ : Fin K₁.n,
            Q = {u₁, u₂, u₃, u₄} ∧
            (Φ u₁).card = 1 ∧ (Φ u₂).card = 2 ∧ (Φ u₃).card = 3 ∧
            Φ u₄ ∈ K₀.tets.map tetFinset ∧
            Φ u₁ ⊆ Φ u₂ ∧ Φ u₂ ⊆ Φ u₃ ∧ Φ u₃ ⊆ Φ u₄) →
      (∀ u : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map
          (fun q => tetFinset q \ {u})
        lkTris.Nodup ∧
        ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔ (u ∉ F ∧ insert u F ∈ K₁.tets.map tetFinset)) →
      (∀ u : Fin K₁.n,
        (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔
          (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ Φ u ⊆ f)) →
      ∀ u : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun q => decide (u ∈ tetFinset q))).map (fun q => tetFinset q \ {u})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun s => s.card = 2 ∧ ∃ F ∈ lkTris, s ⊆ F)
        let lkVerts := Finset.univ.filter (fun w => ∃ F ∈ lkTris, w ∈ F)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
    intro N_base M_carr M_bdry K₀ K₁ Φ hValid₀ hΦ_inj hΦ_mem hΦ_surj hChainChar hLkSpec hBdryIff
      u lkTris lkEdgesSet lkVerts
    rcases hValid₀ with
      ⟨_, hNodup₀, hCard4, hVertCov₀, _, _, hFaceDeg₀, hEdgeLk₀, hVertLk₀, _, _, _⟩
    have hSsub_card : ∀ {α : Type} {A B : Finset α}, A ⊆ B → A.card < B.card → A ⊂ B :=
      fun hsub hlt => ⟨hsub, fun hsup => Nat.lt_irrefl _ (lt_of_lt_of_le hlt (Finset.card_le_card hsup))⟩
    let Φ_set : Finset (Fin K₁.n) → Finset (Finset (Fin K₀.n)) := fun A => A.image Φ
    have hΦ_set_inj : Function.Injective Φ_set := by
      intro A₁ A₂ hEq
      ext w
      constructor
      · intro hw
        have hm : Φ w ∈ Φ_set A₂ := hEq ▸ Finset.mem_image_of_mem Φ hw
        obtain ⟨w', hw', hw_eq⟩ := Finset.mem_image.mp hm
        exact hΦ_inj hw_eq ▸ hw'
      · intro hw
        have hm : Φ w ∈ Φ_set A₁ := hEq.symm ▸ Finset.mem_image_of_mem Φ hw
        obtain ⟨w', hw', hw_eq⟩ := Finset.mem_image.mp hm
        exact hΦ_inj hw_eq ▸ hw'
    obtain ⟨hLkNodup, hLkMem⟩ := hLkSpec u
    let s : Finset (Fin K₀.n) := Φ u
    obtain ⟨hs_ne, t_u, ht_u, hs_sub_tu⟩ := hΦ_mem u
    have hs_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
    have hs_le4 : s.card ≤ 4 := (hCard4 t_u ht_u) ▸ Finset.card_le_card hs_sub_tu
    have hs_cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases hs_cases with hs1 | hs2 | hs3 | hs4
    · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hs1
      have hv₀_u : Φ u = {v₀} := hv₀_eq
      let lkTris₀ := (K₀.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map
        (fun t => tetFinset t \ {v₀})
      let lkEdgesSet₀ := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
        (fun d => d.card = 2 ∧ ∃ f ∈ lkTris₀, d ⊆ f)
      let lkVerts₀ := Finset.univ.filter (fun y : Fin K₀.n => ∃ f ∈ lkTris₀, y ∈ f)
      have hVL₀ := hVertLk₀ v₀
      dsimp only at hVL₀
      have hLk₀_eq : lkTris₀ = ((K₀.tets.map tetFinset).filter (fun S => decide (v₀ ∈ S))).map
          (fun S => S \ {v₀}) := by
        dsimp [lkTris₀]; rw [List.filter_map, List.map_map]; rfl
      have hLk₀_ne : lkTris₀ ≠ [] := by
        obtain ⟨t, ht, hvt⟩ := hVertCov₀ v₀
        intro hEmpty
        have hm : tetFinset t \ {v₀} ∈ lkTris₀ :=
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
        rw [hEmpty] at hm; exact List.not_mem_nil hm
      have hLk₀_nodup : lkTris₀.Nodup := by
        rw [hLk₀_eq]
        refine (hNodup₀.filter _).map_on (fun S₁ hS₁ S₂ hS₂ hEq => ?_)
        have hv₁ : v₀ ∈ S₁ := of_decide_eq_true (List.mem_filter.mp hS₁).2
        have hv₂ : v₀ ∈ S₂ := of_decide_eq_true (List.mem_filter.mp hS₂).2
        calc S₁ = insert v₀ (S₁ \ {v₀}) := (Finset.insert_sdiff_self_of_mem hv₁).symm
          _ = insert v₀ (S₂ \ {v₀}) := by rw [hEq]
          _ = S₂ := Finset.insert_sdiff_self_of_mem hv₂
      have hLk₀_mem : ∀ f' : Finset (Fin K₀.n),
          f' ∈ lkTris₀ ↔ (v₀ ∉ f' ∧ insert v₀ f' ∈ K₀.tets.map tetFinset) := by
        intro f'
        rw [hLk₀_eq, List.mem_map]
        constructor
        · rintro ⟨S, hS, rfl⟩
          obtain ⟨hS_mem, hv_dec⟩ := List.mem_filter.mp hS
          have hvS : v₀ ∈ S := of_decide_eq_true hv_dec
          exact ⟨by simp, by rwa [Finset.insert_sdiff_self_of_mem hvS]⟩
        · rintro ⟨hv_not, hIns⟩
          refine ⟨insert v₀ f', List.mem_filter.mpr ⟨hIns, decide_eq_true (Finset.mem_insert_self v₀ f')⟩, ?_⟩
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hv_not]
      have hLk₀_card : ∀ f' ∈ lkTris₀, f'.card = 3 := by
        intro f' hf'
        obtain ⟨hv_not, hIns⟩ := (hLk₀_mem f').mp hf'
        obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hIns
        have hc4 : (insert v₀ f').card = 4 := by rw [← ht_eq, hCard4 t ht]
        rw [Finset.card_insert_of_notMem hv_not] at hc4
        omega
      let tog : Finset (Fin K₀.n) → Finset (Fin K₀.n) :=
        fun A => if v₀ ∈ A then A.erase v₀ else insert v₀ A
      let Φ₁ : Fin K₁.n → Finset (Fin K₀.n) := fun w => tog (Φ w)
      have hTog_invol : Function.Involutive tog := by
        intro A; dsimp [tog]
        by_cases h : v₀ ∈ A <;> simp [h]
      have hTog_notMem : ∀ A : Finset (Fin K₀.n), v₀ ∉ tog A ↔ v₀ ∈ A := by
        intro A; dsimp [tog]; by_cases h : v₀ ∈ A <;> simp [h]
      have hΦ₁_inj : Function.Injective Φ₁ := (Function.Involutive.injective hTog_invol).comp hΦ_inj
      have hΦ₁_loc_surj : ∀ f' ∈ lkTris₀, ∀ d : Finset (Fin K₀.n),
          d.Nonempty → d ⊆ f' → ∃ w : Fin K₁.n, Φ₁ w = d := by
        intro f' hf' d hd_ne hd_sub
        obtain ⟨hv_not_f, hIns⟩ := (hLk₀_mem f').mp hf'
        obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hIns
        have hv_not_d : v₀ ∉ d := fun hvd => hv_not_f (hd_sub hvd)
        have hIns_sub : insert v₀ d ⊆ tetFinset t := by
          rw [ht_eq]; exact Finset.insert_subset_insert v₀ hd_sub
        obtain ⟨w, hw⟩ := hΦ_surj (insert v₀ d) (Finset.insert_nonempty _ _) ⟨t, ht, hIns_sub⟩
        refine ⟨w, ?_⟩
        dsimp [Φ₁, tog]; rw [hw]; simp [Finset.erase_insert hv_not_d]
      have hLk_sd_iff : ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔
          ∃ w₁ w₂ w₃ : Fin K₁.n, F = {w₁, w₂, w₃} ∧
            (Φ₁ w₁).card = 1 ∧ (Φ₁ w₂).card = 2 ∧ Φ₁ w₃ ∈ lkTris₀ ∧
            Φ₁ w₁ ⊆ Φ₁ w₂ ∧ Φ₁ w₂ ⊆ Φ₁ w₃ := by
        intro F
        rw [hLkMem F]
        constructor
        · rintro ⟨hu_not_F, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEq, hc1, hc2, hc3, hu4_mem, hs12, hs23, hs34⟩ :=
            (hChainChar _).mp hIns
          have hu_in_Q : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) :=
            hEq ▸ Finset.mem_insert_self u F
          obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hu4_mem
          have hc4 : (Φ u₄).card = 4 := by rw [← ht_eq, hCard4 t ht]
          have hu_eq_u1 : u = u₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_Q
            rcases hu_in_Q with rfl | rfl | rfl | rfl
            · rfl
            · exfalso; dsimp [s] at hs1; omega
            · exfalso; dsimp [s] at hs1; omega
            · exfalso; dsimp [s] at hs1; omega
          have hu₁_not_234 : u₁ ∉ ({u₂, u₃, u₄} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hc1; omega
            · rw [h] at hc1; omega
            · rw [h] at hc1; omega
          have hF_eq : F = {u₂, u₃, u₄} := by
            rw [hu_eq_u1] at hEq hu_not_F
            have h1 := Finset.erase_insert hu_not_F
            have h2 := Finset.erase_insert hu₁_not_234
            rw [← h1, ← h2, hEq]
          have hv_u1 : Φ u₁ = {v₀} := hu_eq_u1 ▸ hv₀_u
          have hv_u2 : v₀ ∈ Φ u₂ := hs12 (hv_u1 ▸ Finset.mem_singleton_self v₀)
          have hv_u3 : v₀ ∈ Φ u₃ := hs23 hv_u2
          have hv_u4 : v₀ ∈ Φ u₄ := hs34 hv_u3
          have hΦ₁_2 : Φ₁ u₂ = (Φ u₂).erase v₀ := by dsimp [Φ₁, tog]; simp [hv_u2]
          have hΦ₁_3 : Φ₁ u₃ = (Φ u₃).erase v₀ := by dsimp [Φ₁, tog]; simp [hv_u3]
          have hΦ₁_4 : Φ₁ u₄ = (Φ u₄).erase v₀ := by dsimp [Φ₁, tog]; simp [hv_u4]
          refine ⟨u₂, u₃, u₄, hF_eq, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hΦ₁_2, Finset.card_erase_of_mem hv_u2, hc2]
          · rw [hΦ₁_3, Finset.card_erase_of_mem hv_u3, hc3]
          · rw [hΦ₁_4, hLk₀_mem]
            exact ⟨Finset.notMem_erase v₀ _, by rwa [Finset.insert_erase hv_u4]⟩
          · rw [hΦ₁_2, hΦ₁_3]; exact Finset.erase_subset_erase v₀ hs23
          · rw [hΦ₁_3, hΦ₁_4]; exact Finset.erase_subset_erase v₀ hs34
        · rintro ⟨w₁, w₂, w₃, rfl, hc1_1, hc2_1, hw3_lk, hs12_1, hs23_1⟩
          obtain ⟨hv_not_3, hIns3⟩ := (hLk₀_mem (Φ₁ w₃)).mp hw3_lk
          have hv_not_2 : v₀ ∉ Φ₁ w₂ := fun h => hv_not_3 (hs23_1 h)
          have hv_not_1 : v₀ ∉ Φ₁ w₁ := fun h => hv_not_2 (hs12_1 h)
          have hv_in_1 : v₀ ∈ Φ w₁ := (hTog_notMem (Φ w₁)).mp hv_not_1
          have hv_in_2 : v₀ ∈ Φ w₂ := (hTog_notMem (Φ w₂)).mp hv_not_2
          have hv_in_3 : v₀ ∈ Φ w₃ := (hTog_notMem (Φ w₃)).mp hv_not_3
          have hw1_eq : Φ w₁ = insert v₀ (Φ₁ w₁) := by
            dsimp [Φ₁, tog] at *; simp only [hv_in_1, ↓reduceIte, Finset.insert_erase]
          have hw2_eq : Φ w₂ = insert v₀ (Φ₁ w₂) := by
            dsimp [Φ₁, tog] at *; simp only [hv_in_2, ↓reduceIte, Finset.insert_erase]
          have hw3_eq : Φ w₃ = insert v₀ (Φ₁ w₃) := by
            dsimp [Φ₁, tog] at *; simp only [hv_in_3, ↓reduceIte, Finset.insert_erase]
          have hc_w1 : (Φ w₁).card = 2 := by rw [hw1_eq, Finset.card_insert_of_notMem hv_not_1, hc1_1]
          have hc_w2 : (Φ w₂).card = 3 := by rw [hw2_eq, Finset.card_insert_of_notMem hv_not_2, hc2_1]
          obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hIns3
          have hc_w3 : (Φ w₃).card = 4 := by rw [hw3_eq, ← ht_eq, hCard4 t ht]
          have hu_not : u ∉ ({w₁, w₂, w₃} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            dsimp [s] at hs1
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hs1; omega
            · rw [h] at hs1; omega
            · rw [h] at hs1; omega
          refine ⟨hu_not, (hChainChar _).mpr ⟨u, w₁, w₂, w₃, rfl, hs1, hc_w1, hc_w2,
            hw3_eq ▸ hIns3, ?_, ?_, ?_⟩⟩
          · rw [hv₀_u, hw1_eq]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
          · rw [hw1_eq, hw2_eq]; exact Finset.insert_subset_insert v₀ hs12_1
          · rw [hw2_eq, hw3_eq]; exact Finset.insert_subset_insert v₀ hs23_1
      obtain ⟨hConn_imp, hEuler_eq⟩ :=
        test_J3 Φ₁ lkTris₀ lkTris hΦ₁_inj hLk₀_ne hLk₀_nodup hLk₀_card hΦ₁_loc_surj hLkNodup hLk_sd_iff
      have hBdry_v0 : (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔
          (∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ v₀ ∈ f) := by
        rw [hBdryIff u, hv₀_u]
        simp only [Finset.singleton_subset_iff]
      refine ⟨hConn_imp hVL₀.1, fun hB => ?_, fun hnB => ?_⟩
      · rw [hEuler_eq]; exact hVL₀.2.1 (hBdry_v0.mp hB)
      · rw [hEuler_eq]; exact hVL₀.2.2 (fun h => hnB (hBdry_v0.mpr h))
    · let e₀ : Finset (Fin K₀.n) := s
      have he₀_c : e₀.card = 2 := hs2
      have he₀_simp : K₀.isSimplexOf e₀ := ⟨hs_ne, t_u, ht_u, hs_sub_tu⟩
      let T_e := K₀.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))
      let lkEdges₀ := T_e.map (fun t => tetFinset t \ e₀)
      let lkVerts₀ := Finset.univ.filter (fun y : Fin K₀.n => ∃ s₀ ∈ lkEdges₀, y ∈ s₀)
      have hTe_mem_tu : t_u ∈ T_e := List.mem_filter.mpr ⟨ht_u, decide_eq_true hs_sub_tu⟩
      have hTe_pos : 0 < T_e.length := List.length_pos_of_mem hTe_mem_tu
      have hTe_map_eq : T_e.map tetFinset =
          (K₀.tets.map tetFinset).filter (fun S => decide (e₀ ⊆ S)) := by
        dsimp [T_e]; rw [List.filter_map]; rfl
      have hTe_map_nd : (T_e.map tetFinset).Nodup := by
        rw [hTe_map_eq]; exact hNodup₀.filter _
      have hLkE₀_eq : lkEdges₀ = (T_e.map tetFinset).map (fun S => S \ e₀) := by
        dsimp [lkEdges₀]; rw [List.map_map]; rfl
      have hLkE₀_len : lkEdges₀.length = T_e.length := List.length_map _
      have hLkE₀_nd : lkEdges₀.Nodup := by
        rw [hLkE₀_eq]
        refine hTe_map_nd.map_on (fun S₁ hS₁ S₂ hS₂ hEq => ?_)
        rw [hTe_map_eq] at hS₁ hS₂
        have he₁ : e₀ ⊆ S₁ := of_decide_eq_true (List.mem_filter.mp hS₁).2
        have he₂ : e₀ ⊆ S₂ := of_decide_eq_true (List.mem_filter.mp hS₂).2
        calc S₁ = (S₁ \ e₀) ∪ e₀ := (Finset.sdiff_union_of_subset he₁).symm
          _ = (S₂ \ e₀) ∪ e₀ := by rw [hEq]
          _ = S₂ := Finset.sdiff_union_of_subset he₂
      have hLkE₀_c2 : ∀ s₀ ∈ lkEdges₀, s₀.card = 2 := by
        intro s₀ hs₀
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs₀
        obtain ⟨ht_mem, he_dec⟩ := List.mem_filter.mp ht
        have he_sub : e₀ ⊆ tetFinset t := of_decide_eq_true he_dec
        rw [Finset.card_sdiff_of_subset he_sub, hCard4 t ht_mem, he₀_c]
      have hLkV₀_not_e0 : ∀ y ∈ lkVerts₀, y ∉ e₀ := by
        intro y hy
        obtain ⟨s₀, hs₀, hys⟩ := (Finset.mem_filter.mp hy).2
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs₀
        exact (Finset.mem_sdiff.mp hys).2
      have hEL₀ := hEdgeLk₀ e₀ he₀_c he₀_simp
      dsimp only at hEL₀
      have hJ2_res := test_J2 lkEdges₀ hLkE₀_nd hLkE₀_c2
      dsimp only at hJ2_res
      let B : Finset (Fin K₁.n) := Finset.univ.filter (fun b => Φ b ⊂ e₀)
      let V₃ : Finset (Fin K₁.n) := Finset.univ.filter (fun w => ∃ y ∈ lkVerts₀, Φ w = insert y e₀)
      let V₄ : Finset (Fin K₁.n) := Finset.univ.filter (fun w => Φ w ∈ T_e.map tetFinset)
      let V_A : Finset (Fin K₁.n) := V₃ ∪ V₄
      let E_A : Finset (Finset (Fin K₁.n)) :=
        (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun e => ∃ w₃ ∈ V₃, ∃ w₄ ∈ V₄, e = {w₃, w₄} ∧ Φ w₃ ⊆ Φ w₄)
      have hB_c1 : ∀ b ∈ B, (Φ b).card = 1 := by
        intro b hb
        have hss : Φ b ⊂ e₀ := (Finset.mem_filter.mp hb).2
        have hlt : (Φ b).card < 2 := he₀_c ▸ Finset.card_lt_card hss
        have hpos : 0 < (Φ b).card := Finset.card_pos.mpr (hΦ_mem b).1
        omega
      have hV₃_c3 : ∀ w ∈ V₃, (Φ w).card = 3 := by
        intro w hw
        obtain ⟨y, hy, hEq⟩ := (Finset.mem_filter.mp hw).2
        rw [hEq, Finset.card_insert_of_notMem (hLkV₀_not_e0 y hy), he₀_c]
      have hV₄_c4 : ∀ w ∈ V₄, (Φ w).card = 4 := by
        intro w hw
        obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp (Finset.mem_filter.mp hw).2
        rw [← ht_eq, hCard4 t (List.mem_filter.mp ht).1]
      have hDisj_34 : Disjoint V₃ V₄ := by
        rw [Finset.disjoint_left]; intro w h3 h4
        have := hV₃_c3 w h3; have := hV₄_c4 w h4; omega
      have hDisj_BVA : Disjoint B V_A := by
        rw [Finset.disjoint_left]; intro w hb hva
        have hc1 := hB_c1 w hb
        rcases Finset.mem_union.mp hva with h3 | h4
        · have := hV₃_c3 w h3; omega
        · have := hV₄_c4 w h4; omega
      obtain ⟨x₀, x₁, hx01, he₀_pair⟩ := Finset.card_eq_two.mp he₀_c
      have hB_img : B.image Φ = {{x₀}, {x₁}} := by
        ext d
        simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨b, hb_ss, rfl⟩
          have hc1 : (Φ b).card = 1 := hB_c1 b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_ss⟩)
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
          have hz_in : z ∈ ({x₀, x₁} : Finset (Fin K₀.n)) :=
            he₀_pair ▸ hb_ss.1 (hz_eq ▸ Finset.mem_singleton_self z)
          rcases Finset.mem_insert.mp hz_in with rfl | hz1
          · exact Or.inl hz_eq
          · rw [Finset.mem_singleton.mp hz1] at hz_eq; exact Or.inr hz_eq
        · rintro (rfl | rfl)
          · have hss : ({x₀} : Finset (Fin K₀.n)) ⊂ e₀ :=
              hSsub_card (he₀_pair ▸ Finset.singleton_subset_iff.mpr (by simp))
                (by rw [Finset.card_singleton, he₀_c]; decide)
            obtain ⟨b, hb⟩ := hΦ_surj {x₀} (Finset.singleton_nonempty x₀)
              ⟨t_u, ht_u, hss.1.trans hs_sub_tu⟩
            exact ⟨b, hb ▸ hss, hb⟩
          · have hss : ({x₁} : Finset (Fin K₀.n)) ⊂ e₀ :=
              hSsub_card (he₀_pair ▸ Finset.singleton_subset_iff.mpr (by simp))
                (by rw [Finset.card_singleton, he₀_c]; decide)
            obtain ⟨b, hb⟩ := hΦ_surj {x₁} (Finset.singleton_nonempty x₁)
              ⟨t_u, ht_u, hss.1.trans hs_sub_tu⟩
            exact ⟨b, hb ▸ hss, hb⟩
      have hB_card : B.card = 2 := by
        rw [← Finset.card_image_of_injective B hΦ_inj, hB_img,
            Finset.card_pair (fun h => hx01 (Finset.singleton_injective h))]
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
      have hV₃_img : V₃.image Φ = lkVerts₀.image (fun y => insert y e₀) := by
        ext d
        simp only [V₃, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, ⟨y, hy, hEq⟩, rfl⟩; exact ⟨y, hy, hEq.symm⟩
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨s₀, hs₀, hys⟩ := (Finset.mem_filter.mp hy).2
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs₀
          obtain ⟨ht_mem, he_dec⟩ := List.mem_filter.mp ht
          have he_sub : e₀ ⊆ tetFinset t := of_decide_eq_true he_dec
          have hy_t : y ∈ tetFinset t := (Finset.mem_sdiff.mp hys).1
          obtain ⟨w, hw⟩ := hΦ_surj (insert y e₀) (Finset.insert_nonempty _ _)
            ⟨t, ht_mem, Finset.insert_subset_iff.mpr ⟨hy_t, he_sub⟩⟩
          exact ⟨w, ⟨y, hy, hw⟩, hw⟩
      have hV₃_card : V₃.card = lkVerts₀.card := by
        rw [← Finset.card_image_of_injective V₃ hΦ_inj, hV₃_img, Finset.card_image_of_injOn]
        intro y₁ hy₁ y₂ hy₂ hEq
        rw [Finset.mem_coe] at hy₁ hy₂
        dsimp only at hEq
        have hs1_eq : (insert y₁ e₀) \ e₀ = {y₁} := Finset.insert_sdiff_cancel (hLkV₀_not_e0 y₁ hy₁)
        have hs2_eq : (insert y₂ e₀) \ e₀ = {y₂} := Finset.insert_sdiff_cancel (hLkV₀_not_e0 y₂ hy₂)
        have : ({y₁} : Finset (Fin K₀.n)) = {y₂} := by rw [← hs1_eq, ← hs2_eq, hEq]
        exact Finset.singleton_injective this
      have hV₄_img : V₄.image Φ = (T_e.map tetFinset).toFinset := by
        ext S
        simp only [V₄, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hS
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
          have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht).1
          have hc4 : (tetFinset t).card = 4 := hCard4 t ht_mem
          obtain ⟨w, hw⟩ := hΦ_surj (tetFinset t) (Finset.card_pos.mp (by omega))
            ⟨t, ht_mem, Finset.Subset.rfl⟩
          exact ⟨w, hw ▸ hS, hw⟩
      have hV₄_card : V₄.card = lkEdges₀.length := by
        rw [← Finset.card_image_of_injective V₄ hΦ_inj, hV₄_img,
            List.toFinset_card_of_nodup hTe_map_nd, List.length_map, hLkE₀_len]
      have hVA_card : V_A.card = lkVerts₀.card + lkEdges₀.length := by
        rw [Finset.card_union_of_disjoint hDisj_34, hV₃_card, hV₄_card]
      let S_set : Finset (Finset (Fin K₀.n)) := (T_e.map tetFinset).toFinset
      let Sig_e := S_set.sigma (fun S => S \ e₀)
      let g_e : (S : Finset (Fin K₀.n)) × Fin K₀.n → Finset (Finset (Fin K₀.n)) :=
        fun p => {insert p.2 e₀, p.1}
      have hEA_img : E_A.image Φ_set = Sig_e.image g_e := by
        ext P
        simp only [Sig_e, g_e, Φ_set, S_set, Finset.mem_image, Finset.mem_sigma, List.mem_toFinset,
          Sigma.exists]
        constructor
        · rintro ⟨e, he, rfl⟩
          obtain ⟨w₃, hw₃, w₄, hw₄, rfl, hsub34⟩ := (Finset.mem_filter.mp he).2
          obtain ⟨y, hy, hw₃_eq⟩ := (Finset.mem_filter.mp hw₃).2
          have hw₄_mem : Φ w₄ ∈ T_e.map tetFinset := (Finset.mem_filter.mp hw₄).2
          have hy_sd : y ∈ Φ w₄ \ e₀ :=
            Finset.mem_sdiff.mpr ⟨hsub34 (hw₃_eq ▸ Finset.mem_insert_self y e₀), hLkV₀_not_e0 y hy⟩
          refine ⟨Φ w₄, y, ⟨hw₄_mem, hy_sd⟩, ?_⟩
          ext A; simp [hw₃_eq]
        · rintro ⟨S, y, ⟨hS_mem, hy_sd⟩, rfl⟩
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS_mem
          obtain ⟨ht_mem, he_dec⟩ := List.mem_filter.mp ht
          have he_sub : e₀ ⊆ tetFinset t := of_decide_eq_true he_dec
          obtain ⟨hy_t, hy_not_e⟩ := Finset.mem_sdiff.mp hy_sd
          have hy_lk : y ∈ lkVerts₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, tetFinset t \ e₀,
              List.mem_map.mpr ⟨t, ht, rfl⟩, hy_sd⟩
          obtain ⟨w₃, hw₃⟩ := hΦ_surj (insert y e₀) (Finset.insert_nonempty _ _)
            ⟨t, ht_mem, Finset.insert_subset_iff.mpr ⟨hy_t, he_sub⟩⟩
          have hc4 : (tetFinset t).card = 4 := hCard4 t ht_mem
          obtain ⟨w₄, hw₄⟩ := hΦ_surj (tetFinset t) (Finset.card_pos.mp (by omega))
            ⟨t, ht_mem, Finset.Subset.rfl⟩
          have hw₃_V3 : w₃ ∈ V₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_lk, hw₃⟩
          have hw₄_V4 : w₄ ∈ V₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₄ ▸ hS_mem⟩
          have he_EA : ({w₃, w₄} : Finset (Fin K₁.n)) ∈ E_A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₃, hw₃_V3, w₄, hw₄_V4, rfl,
              by rw [hw₃, hw₄]; exact Finset.insert_subset_iff.mpr ⟨hy_t, he_sub⟩⟩
          refine ⟨{w₃, w₄}, he_EA, ?_⟩
          ext A; simp [hw₃, hw₄]
      have hEA_card : E_A.card = 2 * lkEdges₀.length := by
        rw [← Finset.card_image_of_injective E_A hΦ_set_inj, hEA_img, Finset.card_image_of_injOn]
        · dsimp [Sig_e]; rw [Finset.card_sigma]
          have h2 : ∀ S ∈ S_set, (S \ e₀).card = 2 := by
            intro S hS
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
            obtain ⟨ht_mem, he_dec⟩ := List.mem_filter.mp ht
            rw [Finset.card_sdiff_of_subset (of_decide_eq_true he_dec), hCard4 t ht_mem, he₀_c]
          rw [Finset.sum_const_nat h2]
          dsimp [S_set]
          rw [List.toFinset_card_of_nodup hTe_map_nd, List.length_map, hLkE₀_len]; ring
        · rintro ⟨S₁, y₁⟩ hp₁ ⟨S₂, y₂⟩ hp₂ hEq
          rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
          dsimp [g_e] at hEq
          obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp₁.1)
          obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp₂.1)
          have hc_S1 : (tetFinset t₁).card = 4 := hCard4 t₁ (List.mem_filter.mp ht₁).1
          have hc_S2 : (tetFinset t₂).card = 4 := hCard4 t₂ (List.mem_filter.mp ht₂).1
          have hy1_n : y₁ ∉ e₀ := (Finset.mem_sdiff.mp hp₁.2).2
          have hy2_n : y₂ ∉ e₀ := (Finset.mem_sdiff.mp hp₂.2).2
          have hc_i1 : (insert y₁ e₀).card = 3 := by rw [Finset.card_insert_of_notMem hy1_n, he₀_c]
          have hc_i2 : (insert y₂ e₀).card = 3 := by rw [Finset.card_insert_of_notMem hy2_n, he₀_c]
          have hm_S1 : tetFinset t₁ ∈ ({insert y₂ e₀, tetFinset t₂} : Finset _) := by
            rw [← hEq]; simp
          have hS_eq : tetFinset t₁ = tetFinset t₂ := by
            rcases Finset.mem_insert.mp hm_S1 with h | h
            · rw [h] at hc_S1; omega
            · exact Finset.mem_singleton.mp h
          have hm_i1 : insert y₁ e₀ ∈ ({insert y₂ e₀, tetFinset t₂} : Finset _) := by
            rw [← hEq]; simp
          have hi_eq : insert y₁ e₀ = insert y₂ e₀ := by
            rcases Finset.mem_insert.mp hm_i1 with h | h
            · exact h
            · rw [Finset.mem_singleton] at h; rw [h] at hc_i1; omega
          have hs1 : (insert y₁ e₀) \ e₀ = {y₁} := Finset.insert_sdiff_cancel hy1_n
          have hs2 : (insert y₂ e₀) \ e₀ = {y₂} := Finset.insert_sdiff_cancel hy2_n
          have hy_eq : y₁ = y₂ := Finset.singleton_injective (by rw [← hs1, ← hs2, hi_eq])
          subst hy_eq
          exact Sigma.ext hS_eq (by rw [hS_eq])
      have hEA_ne : E_A.Nonempty := Finset.card_pos.mp (by rw [hEA_card, hLkE₀_len]; omega)
      have hEA_spec : ∀ e ∈ E_A, e.card = 2 ∧ e ⊆ V_A := by
        intro e he
        obtain ⟨w₃, hw₃, w₄, hw₄, rfl, _⟩ := (Finset.mem_filter.mp he).2
        have hne : w₃ ≠ w₄ := fun h => by
          have c3 := hV₃_c3 w₃ hw₃; have c4 := hV₄_c4 w₄ hw₄; rw [h] at c3; omega
        refine ⟨Finset.card_pair hne, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact Finset.mem_union_left _ hw₃
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_union_right _ hw₄
      have hVA_cov : ∀ a ∈ V_A, ∃ e ∈ E_A, a ∈ e := by
        intro a ha
        rcases Finset.mem_union.mp ha with h3 | h4
        · obtain ⟨y, hy, ha_eq⟩ := (Finset.mem_filter.mp h3).2
          obtain ⟨s₀, hs₀, hys⟩ := (Finset.mem_filter.mp hy).2
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs₀
          obtain ⟨ht_mem, he_dec⟩ := List.mem_filter.mp ht
          have he_sub : e₀ ⊆ tetFinset t := of_decide_eq_true he_dec
          have hc4 : (tetFinset t).card = 4 := hCard4 t ht_mem
          obtain ⟨w₄, hw₄⟩ := hΦ_surj (tetFinset t) (Finset.card_pos.mp (by omega))
            ⟨t, ht_mem, Finset.Subset.rfl⟩
          have hw₄_V4 : w₄ ∈ V₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₄ ▸ List.mem_map_of_mem ht⟩
          have ha_sub : Φ a ⊆ Φ w₄ := by
            rw [ha_eq, hw₄]
            exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hys).1, he_sub⟩
          exact ⟨{a, w₄}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, h3, w₄, hw₄_V4, rfl, ha_sub⟩,
            Finset.mem_insert_self a {w₄}⟩
        · obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp (Finset.mem_filter.mp h4).2
          obtain ⟨ht_mem, he_dec⟩ := List.mem_filter.mp ht
          have he_sub : e₀ ⊆ tetFinset t := of_decide_eq_true he_dec
          have hc_sd : (tetFinset t \ e₀).card = 2 := by
            rw [Finset.card_sdiff_of_subset he_sub, hCard4 t ht_mem, he₀_c]
          obtain ⟨y, hy_sd⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t \ e₀).card)
          have hy_lk : y ∈ lkVerts₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, tetFinset t \ e₀, List.mem_map.mpr ⟨t, ht, rfl⟩, hy_sd⟩
          obtain ⟨w₃, hw₃⟩ := hΦ_surj (insert y e₀) (Finset.insert_nonempty _ _)
            ⟨t, ht_mem, Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hy_sd).1, he_sub⟩⟩
          have hw₃_V3 : w₃ ∈ V₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_lk, hw₃⟩
          have hsub34 : Φ w₃ ⊆ Φ a := by
            rw [hw₃, ← ht_eq]
            exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hy_sd).1, he_sub⟩
          exact ⟨{w₃, a}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₃, hw₃_V3, a, h4, rfl, hsub34⟩,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
      have hTris_join : ∀ F : Finset (Fin K₁.n),
          F ∈ lkTris ↔ ∃ b ∈ B, ∃ e ∈ E_A, F = insert b e := by
        intro F
        rw [hLkMem F]
        constructor
        · rintro ⟨hu_not, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEq, hc1, hc2, hc3, hu4_mem, hs12, hs23, hs34⟩ :=
            (hChainChar _).mp hIns
          obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hu4_mem
          have hc4 : (Φ u₄).card = 4 := by rw [← ht_eq, hCard4 t ht]
          have hu_in_Q : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) :=
            hEq ▸ Finset.mem_insert_self u F
          have hu_eq_u2 : u = u₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_Q
            dsimp [s] at hs2
            rcases hu_in_Q with rfl | rfl | rfl | rfl
            · omega
            · rfl
            · omega
            · omega
          have hu₂_eq_e0 : Φ u₂ = e₀ := hu_eq_u2 ▸ rfl
          have hu₁_B : u₁ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hSsub_card (hu₂_eq_e0 ▸ hs12) (by rw [hc1, he₀_c]; decide)⟩
          have ht_Te : t ∈ T_e := List.mem_filter.mpr ⟨ht,
            decide_eq_true (hu₂_eq_e0 ▸ hs23.trans (hs34.trans (ht_eq ▸ Finset.Subset.rfl)))⟩
          have hu₄_V4 : u₄ ∈ V₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ht_eq ▸ List.mem_map_of_mem ht_Te⟩
          have hc_d3 : (Φ u₃ \ e₀).card = 1 := by
            rw [← hu₂_eq_e0, Finset.card_sdiff_of_subset hs23, hc3, hc2]
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc_d3
          have hy_sd : y ∈ Φ u₃ \ e₀ := hy_eq ▸ Finset.mem_singleton_self y
          have hy_t_sd : y ∈ tetFinset t \ e₀ :=
            Finset.mem_sdiff.mpr ⟨ht_eq ▸ hs34 (Finset.mem_sdiff.mp hy_sd).1, (Finset.mem_sdiff.mp hy_sd).2⟩
          have hy_lk : y ∈ lkVerts₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, tetFinset t \ e₀, List.mem_map.mpr ⟨t, ht_Te, rfl⟩, hy_t_sd⟩
          have hu₃_ins : Φ u₃ = insert y e₀ := by
            calc Φ u₃ = (Φ u₃ \ e₀) ∪ e₀ := (Finset.sdiff_union_of_subset (hu₂_eq_e0 ▸ hs23)).symm
              _ = {y} ∪ e₀ := by rw [hy_eq]
              _ = insert y e₀ := by ext z; simp
          have hu₃_V3 : u₃ ∈ V₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy_lk, hu₃_ins⟩
          have he_EA : ({u₃, u₄} : Finset (Fin K₁.n)) ∈ E_A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₃, hu₃_V3, u₄, hu₄_V4, rfl, hs34⟩
          have hu₂_not_134 : u₂ ∉ insert u₁ ({u₃, u₄} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hc2; omega
            · rw [h] at hc2; omega
            · rw [h] at hc2; omega
          have hF_eq : F = insert u₁ {u₃, u₄} := by
            rw [hu_eq_u2] at hEq hu_not
            have hRearr : ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) = insert u₂ (insert u₁ {u₃, u₄}) := by
              ext z; simp; tauto
            rw [hRearr] at hEq
            have h1 := Finset.erase_insert hu_not
            have h2 := Finset.erase_insert hu₂_not_134
            rw [← h1, ← h2, hEq]
          exact ⟨u₁, hu₁_B, {u₃, u₄}, he_EA, hF_eq⟩
        · rintro ⟨b, hb, e, he, rfl⟩
          obtain ⟨w₃, hw₃, w₄, hw₄, rfl, hsub34⟩ := (Finset.mem_filter.mp he).2
          have hb_ss : Φ b ⊂ e₀ := (Finset.mem_filter.mp hb).2
          have hbc1 : (Φ b).card = 1 := hB_c1 b hb
          have hc3 : (Φ w₃).card = 3 := hV₃_c3 w₃ hw₃
          have hc4 : (Φ w₄).card = 4 := hV₄_c4 w₄ hw₄
          obtain ⟨y, _, hw₃_eq⟩ := (Finset.mem_filter.mp hw₃).2
          obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp (Finset.mem_filter.mp hw₄).2
          have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht).1
          have hu_not : u ∉ (insert b ({w₃, w₄} : Finset (Fin K₁.n))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            dsimp [s] at hs2
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hs2; omega
            · rw [h] at hs2; omega
            · rw [h] at hs2; omega
          have hRearr : insert u (insert b ({w₃, w₄} : Finset (Fin K₁.n))) = {b, u, w₃, w₄} := by
            ext z; simp; tauto
          refine ⟨hu_not, ?_⟩
          rw [hRearr]
          exact (hChainChar _).mpr ⟨b, u, w₃, w₄, rfl, hbc1, hs2, hc3,
            ht_eq ▸ List.mem_map_of_mem ht_mem, hb_ss.1,
            by change e₀ ⊆ Φ w₃; rw [hw₃_eq]; exact Finset.subset_insert y e₀, hsub34⟩
      obtain ⟨hConn_J1, hEuler_J1⟩ :=
        test_J1 B V_A E_A lkTris hDisj_BVA hB_ne hEA_ne hEA_spec hVA_cov hLkNodup hTris_join
      refine ⟨hConn_J1, fun hB => ?_, fun hnB => ?_⟩
      · have he₀_bdry : ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e₀ ⊆ f := (hBdryIff u).mp hB
        have hV0_eq : lkVerts₀.card = lkEdges₀.length + 1 := hJ2_res.1 (hEL₀.2.1 he₀_bdry)
        rw [hEuler_J1, hB_card, hVA_card, hEA_card, hV0_eq]
        push_cast; ring
      · have he₀_int : ¬ ∃ f : Finset (Fin K₀.n), K₀.isBdryFace f ∧ e₀ ⊆ f :=
          fun h => hnB ((hBdryIff u).mpr h)
        have hV0_eq : lkVerts₀.card = lkEdges₀.length := hJ2_res.2 (hEL₀.2.2 he₀_int)
        rw [hEuler_J1, hB_card, hVA_card, hEA_card, hV0_eq]
        push_cast; ring
    · have hs_simp : K₀.isSimplexOf s := ⟨hs_ne, t_u, ht_u, hs_sub_tu⟩
      let T_s := K₀.tets.filter (fun t => decide (s ⊆ tetFinset t))
      have hTs_deg : T_s.length = 1 ∨ T_s.length = 2 := hFaceDeg₀ s hs3 hs_simp
      have hBdry_s : (∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F) ↔ T_s.length = 1 := by
        rw [hBdryIff u]
        constructor
        · rintro ⟨f, hfB, hs_sub_f⟩
          have hf_eq : s = f := Finset.eq_of_subset_of_card_le hs_sub_f (by rw [hfB.1, hs3])
          subst hf_eq
          exact hfB.2
        · intro hlen1
          exact ⟨s, ⟨hs3, hlen1⟩, Finset.Subset.rfl⟩
      have hTs_map_nd : (T_s.map tetFinset).Nodup := by
        have hEq : T_s.map tetFinset = (K₀.tets.map tetFinset).filter (fun S => decide (s ⊆ S)) := by
          dsimp [T_s]; rw [List.filter_map]; rfl
        rw [hEq]; exact hNodup₀.filter _
      let B : Finset (Fin K₁.n) := Finset.univ.filter (fun b => Φ b ∈ T_s.map tetFinset)
      let V_A : Finset (Fin K₁.n) := Finset.univ.filter (fun a => Φ a ⊂ s)
      let E_A : Finset (Finset (Fin K₁.n)) :=
        (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun e => ∃ w₁ w₂ : Fin K₁.n, e = {w₁, w₂} ∧
            (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ s)
      have hB_c4 : ∀ b ∈ B, (Φ b).card = 4 := by
        intro b hb
        obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp (Finset.mem_filter.mp hb).2
        rw [← ht_eq, hCard4 t (List.mem_filter.mp ht).1]
      have hVA_lt3 : ∀ a ∈ V_A, (Φ a).card < 3 := by
        intro a ha
        exact hs3 ▸ Finset.card_lt_card (Finset.mem_filter.mp ha).2
      have hDisj_BVA : Disjoint B V_A := by
        rw [Finset.disjoint_left]; intro w hb ha
        have := hB_c4 w hb; have := hVA_lt3 w ha; omega
      have hB_img : B.image Φ = (T_s.map tetFinset).toFinset := by
        ext S
        simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hS
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hS
          have ht_mem : t ∈ K₀.tets := (List.mem_filter.mp ht).1
          have hc4 : (tetFinset t).card = 4 := hCard4 t ht_mem
          obtain ⟨b, hb⟩ := hΦ_surj (tetFinset t) (Finset.card_pos.mp (by omega))
            ⟨t, ht_mem, Finset.Subset.rfl⟩
          exact ⟨b, hb ▸ hS, hb⟩
      have hB_card : B.card = T_s.length := by
        rw [← Finset.card_image_of_injective B hΦ_inj, hB_img,
            List.toFinset_card_of_nodup hTs_map_nd, List.length_map]
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; omega)
      have hVA_img : V_A.image Φ = (s.powerset.erase s).erase ∅ := by
        ext d
        simp only [V_A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, Finset.mem_powerset]
        constructor
        · rintro ⟨a, ha_ss, rfl⟩
          obtain ⟨ha_sub, ha_ne⟩ := Finset.ssubset_iff_subset_ne.mp ha_ss
          exact ⟨Finset.nonempty_iff_ne_empty.mp (hΦ_mem a).1, ha_ne, ha_sub⟩
        · rintro ⟨hd_ne, hd_ne_s, hd_sub⟩
          obtain ⟨a, ha⟩ := hΦ_surj d (Finset.nonempty_iff_ne_empty.mpr hd_ne)
            ⟨t_u, ht_u, hd_sub.trans hs_sub_tu⟩
          exact ⟨a, ha ▸ Finset.ssubset_iff_subset_ne.mpr ⟨hd_sub, hd_ne_s⟩, ha⟩
      have hVA_card : V_A.card = 6 := by
        rw [← Finset.card_image_of_injective V_A hΦ_inj, hVA_img]
        have hs_in_pow : s ∈ s.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
        have hemp_ne_s : (∅ : Finset (Fin K₀.n)) ≠ s := fun h => by
          have hc := congrArg Finset.card h; rw [Finset.card_empty, hs3] at hc; omega
        have hemp_in : (∅ : Finset (Fin K₀.n)) ∈ s.powerset.erase s :=
          Finset.mem_erase.mpr ⟨hemp_ne_s, Finset.mem_powerset.mpr (Finset.empty_subset s)⟩
        rw [Finset.card_erase_of_mem hemp_in, Finset.card_erase_of_mem hs_in_pow,
            Finset.card_powerset, hs3]
        norm_num
      let Sig_s := s.sigma (fun x => s.erase x)
      let g_s : (_ : Fin K₀.n) × Fin K₀.n → Finset (Finset (Fin K₀.n)) :=
        fun p => {{p.1}, {p.1, p.2}}
      have hEA_img : E_A.image Φ_set = Sig_s.image g_s := by
        ext P
        simp only [Sig_s, g_s, Φ_set, Finset.mem_image, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨e, he, rfl⟩
          obtain ⟨w₁, w₂, rfl, hc1, hc2, hs12, hs2s⟩ := (Finset.mem_filter.mp he).2
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
          have hx_w2 : x ∈ Φ w₂ := hs12 (hx_eq ▸ Finset.mem_singleton_self x)
          have hc_er : ((Φ w₂).erase x).card = 1 := by rw [Finset.card_erase_of_mem hx_w2, hc2]
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc_er
          have hy_er : y ∈ (Φ w₂).erase x := hy_eq ▸ Finset.mem_singleton_self y
          have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy_er
          have hw2_eq : Φ w₂ = {x, y} := by
            calc Φ w₂ = insert x ((Φ w₂).erase x) := (Finset.insert_erase hx_w2).symm
              _ = {x, y} := by rw [hy_eq]
          refine ⟨x, y, ⟨hs2s hx_w2, Finset.mem_erase.mpr ⟨hy_ne, hs2s (Finset.mem_of_mem_erase hy_er)⟩⟩, ?_⟩
          ext A; simp [hx_eq, hw2_eq]
        · rintro ⟨x, y, ⟨hxs, hy_er⟩, rfl⟩
          obtain ⟨hy_ne, hys⟩ := Finset.mem_erase.mp hy_er
          have hxy_sub : ({x, y} : Finset (Fin K₀.n)) ⊆ s := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | h
            · exact hxs
            · rw [Finset.mem_singleton.mp h]; exact hys
          obtain ⟨w₁, hw₁⟩ := hΦ_surj {x} (Finset.singleton_nonempty x)
            ⟨t_u, ht_u, (Finset.singleton_subset_iff.mpr hxs).trans hs_sub_tu⟩
          obtain ⟨w₂, hw₂⟩ := hΦ_surj {x, y} (Finset.insert_nonempty _ _)
            ⟨t_u, ht_u, hxy_sub.trans hs_sub_tu⟩
          have he_EA : ({w₁, w₂} : Finset (Fin K₁.n)) ∈ E_A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁, w₂, rfl,
              by rw [hw₁, Finset.card_singleton],
              by rw [hw₂, Finset.card_pair hy_ne.symm],
              by rw [hw₁, hw₂]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y}),
              by rw [hw₂]; exact hxy_sub⟩
          refine ⟨{w₁, w₂}, he_EA, ?_⟩
          ext A; simp [hw₁, hw₂]
      have hEA_card : E_A.card = 6 := by
        rw [← Finset.card_image_of_injective E_A hΦ_set_inj, hEA_img, Finset.card_image_of_injOn]
        · dsimp [Sig_s]; rw [Finset.card_sigma]
          have h2 : ∀ x ∈ s, (s.erase x).card = 2 := fun x hx => by
            rw [Finset.card_erase_of_mem hx, hs3]
          rw [Finset.sum_const_nat h2, hs3]
        · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
          rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
          dsimp [g_s] at hEq
          have hne1 : x₁ ≠ y₁ := (Finset.mem_erase.mp hp₁.2).1.symm
          have hne2 : x₂ ≠ y₂ := (Finset.mem_erase.mp hp₂.2).1.symm
          have hm1 : ({x₁} : Finset (Fin K₀.n)) ∈ ({{x₂}, {x₂, y₂}} : Finset _) := by
            rw [← hEq]; simp
          have hx_eq : x₁ = x₂ := by
            rcases Finset.mem_insert.mp hm1 with h | h
            · exact Finset.singleton_injective h
            · rw [Finset.mem_singleton] at h
              have hc := congrArg Finset.card h
              rw [Finset.card_singleton, Finset.card_pair hne2] at hc; omega
          subst hx_eq
          have hm2 : ({x₁, y₁} : Finset (Fin K₀.n)) ∈ ({{x₁}, {x₁, y₂}} : Finset _) := by
            rw [← hEq]; simp
          have hxy_eq : ({x₁, y₁} : Finset (Fin K₀.n)) = {x₁, y₂} := by
            rcases Finset.mem_insert.mp hm2 with h | h
            · have hc := congrArg Finset.card h
              rw [Finset.card_pair hne1, Finset.card_singleton] at hc; omega
            · exact Finset.mem_singleton.mp h
          have her1 : ({x₁, y₁} : Finset (Fin K₀.n)).erase x₁ = {y₁} :=
            Finset.erase_insert (Finset.notMem_singleton.mpr hne1)
          have her2 : ({x₁, y₂} : Finset (Fin K₀.n)).erase x₁ = {y₂} :=
            Finset.erase_insert (Finset.notMem_singleton.mpr hne2)
          have hy_eq : y₁ = y₂ := Finset.singleton_injective (by rw [← her1, ← her2, hxy_eq])
          subst hy_eq; rfl
      have hEA_ne : E_A.Nonempty := Finset.card_pos.mp (by rw [hEA_card]; decide)
      have hEA_spec : ∀ e ∈ E_A, e.card = 2 ∧ e ⊆ V_A := by
        intro e he
        obtain ⟨w₁, w₂, rfl, hc1, hc2, hs12, hs2s⟩ := (Finset.mem_filter.mp he).2
        have hne : w₁ ≠ w₂ := fun h => by rw [h, hc2] at hc1; omega
        have hw₁_ss : Φ w₁ ⊂ s := hSsub_card (hs12.trans hs2s) (by rw [hc1, hs3]; decide)
        have hw₂_ss : Φ w₂ ⊂ s := hSsub_card hs2s (by rw [hc2, hs3]; decide)
        refine ⟨Finset.card_pair hne, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁_ss⟩
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂_ss⟩
      have hVA_cov : ∀ a ∈ V_A, ∃ e ∈ E_A, a ∈ e := by
        intro a ha
        have ha_ss : Φ a ⊂ s := (Finset.mem_filter.mp ha).2
        have ha_pos : 0 < (Φ a).card := Finset.card_pos.mpr (hΦ_mem a).1
        have ha_lt3 : (Φ a).card < 3 := hVA_lt3 a ha
        have ha_12 : (Φ a).card = 1 ∨ (Φ a).card = 2 := by omega
        rcases ha_12 with hc1 | hc2
        · have hc_d : (s \ Φ a).card = 2 := by rw [Finset.card_sdiff_of_subset ha_ss.1, hs3, hc1]
          obtain ⟨y, hy_sd⟩ := Finset.card_pos.mp (by omega : 0 < (s \ Φ a).card)
          obtain ⟨hy_s, hy_na⟩ := Finset.mem_sdiff.mp hy_sd
          have hsub : insert y (Φ a) ⊆ s := Finset.insert_subset_iff.mpr ⟨hy_s, ha_ss.1⟩
          obtain ⟨w₂, hw₂⟩ := hΦ_surj (insert y (Φ a)) (Finset.insert_nonempty _ _)
            ⟨t_u, ht_u, hsub.trans hs_sub_tu⟩
          exact ⟨{a, w₂}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, w₂, rfl, hc1,
            by rw [hw₂, Finset.card_insert_of_notMem hy_na, hc1],
            by rw [hw₂]; exact Finset.subset_insert _ _, by rw [hw₂]; exact hsub⟩,
            Finset.mem_insert_self a {w₂}⟩
        · obtain ⟨x, hx_a⟩ := (hΦ_mem a).1
          obtain ⟨w₁, hw₁⟩ := hΦ_surj {x} (Finset.singleton_nonempty x)
            ⟨t_u, ht_u, (Finset.singleton_subset_iff.mpr (ha_ss.1 hx_a)).trans hs_sub_tu⟩
          exact ⟨{w₁, a}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w₁, a, rfl,
            by rw [hw₁, Finset.card_singleton], hc2,
            by rw [hw₁]; exact Finset.singleton_subset_iff.mpr hx_a, ha_ss.1⟩,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
      have hTris_join : ∀ F : Finset (Fin K₁.n),
          F ∈ lkTris ↔ ∃ b ∈ B, ∃ e ∈ E_A, F = insert b e := by
        intro F
        rw [hLkMem F]
        constructor
        · rintro ⟨hu_not, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEq, hc1, hc2, hc3, hu4_mem, hs12, hs23, hs34⟩ :=
            (hChainChar _).mp hIns
          obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp hu4_mem
          have hc4 : (Φ u₄).card = 4 := by rw [← ht_eq, hCard4 t ht]
          have hu_in_Q : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) :=
            hEq ▸ Finset.mem_insert_self u F
          have hu_eq_u3 : u = u₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_Q
            dsimp [s] at hs3
            rcases hu_in_Q with rfl | rfl | rfl | rfl
            · omega
            · omega
            · rfl
            · omega
          have hu₃_eq_s : Φ u₃ = s := hu_eq_u3 ▸ rfl
          have ht_Ts : t ∈ T_s := List.mem_filter.mpr ⟨ht,
            decide_eq_true (hu₃_eq_s ▸ hs34.trans (ht_eq ▸ Finset.Subset.rfl))⟩
          have hu₄_B : u₄ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ht_eq ▸ List.mem_map_of_mem ht_Ts⟩
          have he_EA : ({u₁, u₂} : Finset (Fin K₁.n)) ∈ E_A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, u₂, rfl, hc1, hc2, hs12, hu₃_eq_s ▸ hs23⟩
          have hu₃_not_412 : u₃ ∉ insert u₄ ({u₁, u₂} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hc3; omega
            · rw [h] at hc3; omega
            · rw [h] at hc3; omega
          have hF_eq : F = insert u₄ {u₁, u₂} := by
            rw [hu_eq_u3] at hEq hu_not
            have hRearr : ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) = insert u₃ (insert u₄ {u₁, u₂}) := by
              ext z; simp; tauto
            rw [hRearr] at hEq
            have h1 := Finset.erase_insert hu_not
            have h2 := Finset.erase_insert hu₃_not_412
            rw [← h1, ← h2, hEq]
          exact ⟨u₄, hu₄_B, {u₁, u₂}, he_EA, hF_eq⟩
        · rintro ⟨b, hb, e, he, rfl⟩
          obtain ⟨w₁, w₂, rfl, hc1, hc2, hs12, hs2s⟩ := (Finset.mem_filter.mp he).2
          obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp (Finset.mem_filter.mp hb).2
          obtain ⟨ht_mem, hs_dec⟩ := List.mem_filter.mp ht
          have hs_sub_t : s ⊆ tetFinset t := of_decide_eq_true hs_dec
          have hc4 : (Φ b).card = 4 := hB_c4 b hb
          have hu_not : u ∉ insert b ({w₁, w₂} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            dsimp [s] at hs3
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hs3; omega
            · rw [h] at hs3; omega
            · rw [h] at hs3; omega
          have hRearr : insert u (insert b ({w₁, w₂} : Finset (Fin K₁.n))) = {w₁, w₂, u, b} := by
            ext z; simp; tauto
          refine ⟨hu_not, ?_⟩
          rw [hRearr]
          exact (hChainChar _).mpr ⟨w₁, w₂, u, b, rfl, hc1, hc2, hs3,
            ht_eq ▸ List.mem_map_of_mem ht_mem, hs12, hs2s, ht_eq ▸ hs_sub_t⟩
      obtain ⟨hConn_J1, hEuler_J1⟩ :=
        test_J1 B V_A E_A lkTris hDisj_BVA hB_ne hEA_ne hEA_spec hVA_cov hLkNodup hTris_join
      refine ⟨hConn_J1, fun hB => ?_, fun hnB => ?_⟩
      · have hlen1 : T_s.length = 1 := hBdry_s.mp hB
        rw [hEuler_J1, hB_card, hVA_card, hEA_card, hlen1]
        norm_num
      · have hlen_ne1 : T_s.length ≠ 1 := fun h => hnB (hBdry_s.mpr h)
        have hlen2 : T_s.length = 2 := by omega
        rw [hEuler_J1, hB_card, hVA_card, hEA_card, hlen2]
        norm_num
    · have hnBdry : ¬ ∃ F : Finset (Fin K₁.n), K₁.isBdryFace F ∧ u ∈ F := by
        intro hB
        obtain ⟨f, hfB, hs_sub_f⟩ := (hBdryIff u).mp hB
        have hle : s.card ≤ f.card := Finset.card_le_card hs_sub_f
        rw [hs4, hfB.1] at hle
        omega
      have hs_eq_tu : s = tetFinset t_u :=
        Finset.eq_of_subset_of_card_le hs_sub_tu (by rw [hs4, hCard4 t_u ht_u])
      have hs_mem_K0 : s ∈ K₀.tets.map tetFinset := hs_eq_tu ▸ List.mem_map_of_mem ht_u
      let tris₀ : List (Finset (Fin K₀.n)) := (s.powersetCard 3).toList
      have hTris₀_nd : tris₀.Nodup := Finset.nodup_toList _
      have hTris₀_len : tris₀.length = 4 := by
        dsimp [tris₀]
        rw [Finset.length_toList, Finset.card_powersetCard, hs4]
        decide
      have hTris₀_ne : tris₀ ≠ [] := by
        intro h; rw [h] at hTris₀_len; simp at hTris₀_len
      have hTris₀_mem : ∀ f' : Finset (Fin K₀.n), f' ∈ tris₀ ↔ (f' ⊆ s ∧ f'.card = 3) := by
        intro f'; dsimp [tris₀]; rw [Finset.mem_toList, Finset.mem_powersetCard]
      have hTris₀_c3 : ∀ f' ∈ tris₀, f'.card = 3 := fun f' hf' => ((hTris₀_mem f').mp hf').2
      have hΦ_loc_surj : ∀ f' ∈ tris₀, ∀ d : Finset (Fin K₀.n),
          d.Nonempty → d ⊆ f' → ∃ w : Fin K₁.n, Φ w = d := by
        intro f' hf' d hd_ne hd_sub
        exact hΦ_surj d hd_ne ⟨t_u, ht_u, hd_sub.trans (((hTris₀_mem f').mp hf').1.trans hs_sub_tu)⟩
      have hLk_sd_iff : ∀ F : Finset (Fin K₁.n), F ∈ lkTris ↔
          ∃ w₁ w₂ w₃ : Fin K₁.n, F = {w₁, w₂, w₃} ∧
            (Φ w₁).card = 1 ∧ (Φ w₂).card = 2 ∧ Φ w₃ ∈ tris₀ ∧
            Φ w₁ ⊆ Φ w₂ ∧ Φ w₂ ⊆ Φ w₃ := by
        intro F
        rw [hLkMem F]
        constructor
        · rintro ⟨hu_not, hIns⟩
          obtain ⟨u₁, u₂, u₃, u₄, hEq, hc1, hc2, hc3, hu4_mem, hs12, hs23, hs34⟩ :=
            (hChainChar _).mp hIns
          have hu_in_Q : u ∈ ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) :=
            hEq ▸ Finset.mem_insert_self u F
          have hu_eq_u4 : u = u₄ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_Q
            dsimp [s] at hs4
            rcases hu_in_Q with rfl | rfl | rfl | rfl
            · omega
            · omega
            · omega
            · rfl
          have hu₄_not_123 : u₄ ∉ ({u₁, u₂, u₃} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            dsimp [s] at hs4; rw [← hu_eq_u4]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hs4; omega
            · rw [h] at hs4; omega
            · rw [h] at hs4; omega
          have hF_eq : F = {u₁, u₂, u₃} := by
            rw [hu_eq_u4] at hEq hu_not
            have hRearr : ({u₁, u₂, u₃, u₄} : Finset (Fin K₁.n)) = insert u₄ {u₁, u₂, u₃} := by
              ext z; simp; tauto
            rw [hRearr] at hEq
            have h1 := Finset.erase_insert hu_not
            have h2 := Finset.erase_insert hu₄_not_123
            rw [← h1, ← h2, hEq]
          refine ⟨u₁, u₂, u₃, hF_eq, hc1, hc2,
            (hTris₀_mem (Φ u₃)).mpr ⟨show Φ u₃ ⊆ Φ u from hu_eq_u4.symm ▸ hs34, hc3⟩, hs12, hs23⟩
        · rintro ⟨w₁, w₂, w₃, rfl, hc1, hc2, hw3_tr, hs12, hs23⟩
          obtain ⟨hw3_sub, hc3⟩ := (hTris₀_mem (Φ w₃)).mp hw3_tr
          have hu_not : u ∉ ({w₁, w₂, w₃} : Finset (Fin K₁.n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            dsimp [s] at hs4
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · rw [h] at hs4; omega
            · rw [h] at hs4; omega
            · rw [h] at hs4; omega
          have hRearr : insert u ({w₁, w₂, w₃} : Finset (Fin K₁.n)) = {w₁, w₂, w₃, u} := by
            ext z; simp; tauto
          refine ⟨hu_not, ?_⟩
          rw [hRearr]
          exact (hChainChar _).mpr ⟨w₁, w₂, w₃, u, rfl, hc1, hc2, hc3, hs_mem_K0, hs12, hs23, hw3_sub⟩
      let edgesSet₀ := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
        (fun d => d.card = 2 ∧ ∃ f ∈ tris₀, d ⊆ f)
      let verts₀ := Finset.univ.filter (fun y : Fin K₀.n => ∃ f ∈ tris₀, y ∈ f)
      have hVerts₀_eq : verts₀ = s := by
        ext y
        simp only [verts₀, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨f', hf', hyf⟩; exact ((hTris₀_mem f').mp hf').1 hyf
        · intro hys
          have hc_er : (s.erase y).card = 3 := by rw [Finset.card_erase_of_mem hys, hs4]
          obtain ⟨z, hz_er⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase y).card)
          obtain ⟨hzy, hzs⟩ := Finset.mem_erase.mp hz_er
          refine ⟨s.erase z, (hTris₀_mem _).mpr ⟨Finset.erase_subset z s,
            by rw [Finset.card_erase_of_mem hzs, hs4]⟩,
            Finset.mem_erase.mpr ⟨hzy.symm, hys⟩⟩
      have hEdges₀_eq : edgesSet₀ = s.powersetCard 2 := by
        ext e'
        simp only [edgesSet₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
        constructor
        · rintro ⟨he_c, f', hf', he_sub⟩
          exact ⟨he_sub.trans ((hTris₀_mem f').mp hf').1, he_c⟩
        · rintro ⟨he_sub, he_c⟩
          have hc_sd : (s \ e').card = 2 := by rw [Finset.card_sdiff_of_subset he_sub, hs4, he_c]
          obtain ⟨z, hz_sd⟩ := Finset.card_pos.mp (by omega : 0 < (s \ e').card)
          obtain ⟨hzs, hz_ne⟩ := Finset.mem_sdiff.mp hz_sd
          refine ⟨he_c, s.erase z, (hTris₀_mem _).mpr ⟨Finset.erase_subset z s,
            by rw [Finset.card_erase_of_mem hzs, hs4]⟩,
            fun x hx => Finset.mem_erase.mpr ⟨fun h => hz_ne (h ▸ hx), he_sub hx⟩⟩
      have hEdges₀_card : edgesSet₀.card = 6 := by
        rw [hEdges₀_eq, Finset.card_powersetCard, hs4]; decide
      have hConn₀ : IsSimpleGraphConn verts₀ tris₀ := by
        rw [hVerts₀_eq]
        refine ⟨hs_ne, fun x hx y hy => ?_⟩
        have hxy_sub : ({x, y} : Finset (Fin K₀.n)) ⊆ s := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | h
          · exact hx
          · rw [Finset.mem_singleton.mp h]; exact hy
        have hxy_le : ({x, y} : Finset (Fin K₀.n)).card ≤ 2 := by
          have := Finset.card_insert_le x ({y} : Finset (Fin K₀.n))
          rw [Finset.card_singleton] at this; exact this
        have hc_sd : 2 ≤ (s \ {x, y}).card := by
          rw [Finset.card_sdiff_of_subset hxy_sub, hs4]; omega
        obtain ⟨z, hz_sd⟩ := Finset.card_pos.mp (by omega : 0 < (s \ {x, y}).card)
        obtain ⟨hzs, hz_nxy⟩ := Finset.mem_sdiff.mp hz_sd
        have hzx : x ≠ z := fun h => hz_nxy (h ▸ by simp)
        have hzy : y ≠ z := fun h => hz_nxy (h ▸ by simp)
        exact Relation.ReflTransGen.single ⟨s.erase z,
          (hTris₀_mem _).mpr ⟨Finset.erase_subset z s, by rw [Finset.card_erase_of_mem hzs, hs4]⟩,
          Finset.mem_erase.mpr ⟨hzx, hx⟩, Finset.mem_erase.mpr ⟨hzy, hy⟩⟩
      obtain ⟨hConn_imp, hEuler_eq⟩ :=
        test_J3 Φ tris₀ lkTris hΦ_inj hTris₀_ne hTris₀_nd hTris₀_c3 hΦ_loc_surj hLkNodup hLk_sd_iff
      refine ⟨hConn_imp hConn₀, fun hB => False.elim (hnBdry hB), fun _ => ?_⟩
      rw [hEuler_eq]
      change (verts₀.card : ℤ) - (edgesSet₀.card : ℤ) + (tris₀.length : ℤ) = 2
      rw [hVerts₀_eq, hs4, hEdges₀_card, hTris₀_len]
      norm_num
  intro N_base M_carr M_bdry K₀ hValid₀
  obtain ⟨hΦ_inj, hΦ_mem, hΦ_surj, _, hChainChar, hLkSpec, hBdryIff⟩ :=
    test_ChainAndBdrySpec K₀ hValid₀.2.1 hValid₀.2.2.1
  exact test_FromSpec N_base M_carr M_bdry K₀ (zhSdLoopMan K₀)
    (sdSimplexDef (zhToDummyCombMan K₀)) hValid₀
    hΦ_inj hΦ_mem hΦ_surj hChainChar hLkSpec hBdryIff


theorem zh_barycentric_subdivision_refinement : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K₀ : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K₀ →
      ∃ (K₁ : ZHLoopMan3 N_base)
        (sdSimplex : Fin K₁.n → Finset (Fin K₀.n))
        (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ))
        (Ψ_sd : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ)),
        IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K₁ ι_sd Ψ_sd ∧
        IsBarycentricFlagSubdiv (zhToDummyCombMan K₀) (zhToDummyCombMan K₁) sdSimplex ι_sd :=
by
  intro N_base M_carr M_bdry K₀ hValid₀
  let K₁ : ZHLoopMan3 N_base := zhSdLoopMan K₀
  let sdSimplex : Fin K₁.n → Finset (Fin K₀.n) := sdSimplexDef (zhToDummyCombMan K₀)
  let ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ) := zhSdInclusion K₀
  let Ψ_sd : (Fin K₀.n → ℝ) → (Fin K₁.n → ℝ) := zhSdPsi K₀
  obtain ⟨hTetsNe₁, hTetsNodup₁, hCard4_₁, hVertCov₁, hStarDet₁, hFlag⟩ :=
    zh_sd_flag_nodup_and_star_det_pos N_base M_carr M_bdry K₀ hValid₀
  obtain ⟨hCont_Ψ, hMaps_ι, hMaps_Ψ, hLeft_Ψι, hRight_ιΨ, hBase_ι, hStarGeom_ι,
      hSimp_ι, hClosedStar_ι⟩ :=
    zh_sd_tiefree_carrier_and_linear_maps N_base M_carr M_bdry K₀ hValid₀
  obtain ⟨hOriCancel₁, hFaceDeg₁, hBdry_ι⟩ :=
    zh_sd_oriented_face_cancel_and_face_bdry N_base M_carr M_bdry K₀ hValid₀
  have hEdgeLk₁ :=
    zh_sd_edge_links_six_rank_pairs N_base M_carr M_bdry K₀ hValid₀
  have hVertLk₁ :=
    zh_sd_vertex_link_conn_and_euler N_base M_carr M_bdry K₀ hValid₀
  rcases hValid₀ with ⟨_, _, _, _, _, hStar₀, _, _, _, hPreconn₀, hMapsBase₀, _⟩
  have hStarSubCarr₁ : ∀ u : Fin K₁.n, K₁.closedStar u ⊆ K₁.carrier := by
    rintro u w ⟨q, hq, _, hw⟩
    exact ⟨q, hq, hw⟩
  have hStarInj₁ : ∀ u : Fin K₁.n, Set.InjOn (K₁.starGeom u) (K₁.closedStar u) := by
    intro u w₁ hw₁ w₂ hw₂ hEq
    let v₀ : Fin K₀.n := zhSdAnchor K₀ u
    have hEq₀ : K₀.starGeom v₀ (ι_sd w₁) = K₀.starGeom v₀ (ι_sd w₂) := by
      rw [hStarGeom_ι u w₁, hStarGeom_ι u w₂, hEq]
    have hι_eq : ι_sd w₁ = ι_sd w₂ :=
      (hStar₀ v₀).2 (hClosedStar_ι u hw₁) (hClosedStar_ι u hw₂) hEq₀
    calc w₁ = Ψ_sd (ι_sd w₁) := (hLeft_Ψι w₁ (hStarSubCarr₁ u hw₁)).symm
      _ = Ψ_sd (ι_sd w₂) := congrArg Ψ_sd hι_eq
      _ = w₂ := hLeft_Ψι w₂ (hStarSubCarr₁ u hw₂)
  have hCarrEq : K₁.carrier = Ψ_sd '' K₀.carrier := by
    apply Set.Subset.antisymm
    · intro w hw
      exact ⟨ι_sd w, hMaps_ι hw, hLeft_Ψι w hw⟩
    · rintro w ⟨z, hz, rfl⟩
      exact hMaps_Ψ hz
  have hPreconn₁ : IsPreconnected K₁.carrier := by
    rw [hCarrEq]
    exact hPreconn₀.image Ψ_sd hCont_Ψ.continuousOn
  have hMapsBase₁ : Set.MapsTo K₁.baseMap K₁.carrier M_carr := by
    intro w hw
    rw [← hBase_ι w]
    exact hMapsBase₀ (hMaps_ι hw)
  have hValid₁ : IsValidZHLoopMan3 M_carr M_bdry K₁ :=
    ⟨hTetsNe₁, hTetsNodup₁, hCard4_₁, hVertCov₁, hOriCancel₁,
      fun u => ⟨hStarDet₁ u, hStarInj₁ u⟩,
      hFaceDeg₁, hEdgeLk₁, hVertLk₁, hPreconn₁, hMapsBase₁,
      by rintro f ⟨⟩⟩
  have hRef : IsZHCarrierManifoldRefinement M_carr M_bdry K₀ K₁ ι_sd Ψ_sd :=
    ⟨hValid₁, hMaps_ι, hMaps_Ψ, hLeft_Ψι, hRight_ιΨ, hBase_ι, hSimp_ι, hBdry_ι⟩
  exact ⟨K₁, sdSimplex, ι_sd, Ψ_sd, hRef, hFlag⟩


theorem zh_full_simplicial_disk_lift_from_sign_definite : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (K : ZHLoopMan3 N_base),
      IsValidZHLoopMan3 M_carr M_bdry K →
      ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
        IsSquareTri2 tris →
        ContinuousOn g (closedSquare2 1) →
        Set.InjOn g (closedSquare2 1) →
        Set.MapsTo g (closedSquare2 1) K.carrier →
        (∀ T ∈ tris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) ∧
          (∃ t ∈ K.tets, g '' (triHull2D T) ⊆ simplexCarrier K.n (tetFinset t))) →
        (∀ p ∈ closedSquare2 1, g p ∈ K.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1) →
        ∃ diskPlanes : List (Fin K.n → ℝ),
          ∀ (M_grid : ℕ), 1 ≤ M_grid →
          ∀ (K_cut : ZHLoopMan3 N_base)
            (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
            (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
            IsZHCarrierManifoldRefinement M_carr M_bdry K K_cut ι_cut Ψ_cut →
            IsSignDefiniteOnPlanes (zhToDummyCombMan K) (zhToDummyCombMan K_cut) ι_cut
              (diskPlanes ++ gridPlanes K.n M_grid) →
          ∀ (K₁ : ZHLoopMan3 N_base)
            (sdSimplex : Fin K₁.n → Finset (Fin K_cut.n))
            (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K_cut.n → ℝ))
            (Ψ_sd : (Fin K_cut.n → ℝ) → (Fin K₁.n → ℝ)),
            IsZHCarrierManifoldRefinement M_carr M_bdry K_cut K₁ ι_sd Ψ_sd →
            IsBarycentricFlagSubdiv (zhToDummyCombMan K_cut) (zhToDummyCombMan K₁) sdSimplex ι_sd →
            let ι₁ := ι_cut.comp ι_sd
            ∃ (DVerts : Finset (Fin K₁.n))
              (qPos : Fin K₁.n → ℝ × ℝ)
              (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
              (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
              IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) ∧
              Set.InjOn qPos DVerts ∧
              (∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) ∧
              (∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ) ∧
                ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
                  g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
                    α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
                      γ • simpBarycenter K₁.n {τ.2.2}) ∧
              (∀ p ∈ closedSquare2 1, ι₁ (g₁ p) = g p) ∧
              (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
                ∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) ∧
              (∀ s : Finset (Fin K₁.n), s.card = 3 → s ⊆ DVerts → K₁.isSimplexOf s →
                ∃ τ ∈ dTris, s = dTriFinset τ) ∧
              (∀ t₁ ∈ K₁.tets, ¬ (tetFinset t₁ ⊆ DVerts)) ∧
              (∀ u ∈ DVerts, (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) ↔
                max (|(qPos u).1|) (|(qPos u).2|) = 1) ∧
              (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
                (∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) →
                ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f) ↔
                  segment ℝ (qPos u) (qPos v) ⊆
                    {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1})) ∧
              (∀ u ∈ DVerts, ∀ w ∈ K₁.closedStar u,
                ∀ i : Fin K.n, |ι₁ w i - g (qPos u) i| ≤ 1 / (M_grid : ℝ)) :=
by
  classical
  have hTK : PlanarTriHullToolkitProp := by
    have hClause1 : ∀ (A B C p : ℝ × ℝ),
        p ∈ triHull2D (A, B, C) ↔
          ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
            p = α • A + β • B + γ • C := by
      intro A B C p
      let S : Set (ℝ × ℝ) :=
        {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          q = α • A + β • B + γ • C}
      constructor
      · intro hp
        have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        have hConvS : Convex ℝ S := by
          rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
            q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
          refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
            add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hα₂),
            add_nonneg (mul_nonneg ha hβ₁) (mul_nonneg hb hβ₂),
            add_nonneg (mul_nonneg ha hγ₁) (mul_nonneg hb hγ₂),
            by nlinarith, ?_⟩
          ext <;> dsimp <;> ring
        exact convexHull_min hSub hConvS hp
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        have hA : A ∈ triHull2D (A, B, C) :=
          subset_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) (by simp)
        have hB : B ∈ triHull2D (A, B, C) :=
          subset_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) (by simp)
        have hC : C ∈ triHull2D (A, B, C) :=
          subset_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) (by simp)
        have hConv : Convex ℝ (triHull2D (A, B, C)) :=
          convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
        by_cases hβγ : β + γ = 0
        · have hβ0 : β = 0 := by linarith
          have hγ0 : γ = 0 := by linarith
          have hα1 : α = 1 := by linarith
          rw [hα1, hβ0, hγ0]
          simpa using hA
        · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
          have hBC : (β / (β + γ)) • B + (γ / (β + γ)) • C ∈ triHull2D (A, B, C) := by
            refine hConv hB hC (div_nonneg hβ (le_of_lt hβγ_pos))
              (div_nonneg hγ (le_of_lt hβγ_pos)) ?_
            rw [← add_div, div_self hβγ]
          have hcomb : α • A + (β + γ) • ((β / (β + γ)) • B + (γ / (β + γ)) • C) ∈
              triHull2D (A, B, C) :=
            hConv hA hBC hα (le_of_lt hβγ_pos) (by linarith)
          have hEq : α • A + (β + γ) • ((β / (β + γ)) • B + (γ / (β + γ)) • C) =
              α • A + β • B + γ • C := by
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hβγ,
              mul_div_cancel₀ _ hβγ, add_assoc]
          rwa [hEq] at hcomb
    refine ⟨hClause1, ?_, ?_, ?_, ?_⟩
    · intro q₀ q₁ q₂ hdet
      let v₁ : ℝ × ℝ := q₁ - q₀
      let v₂ : ℝ × ℝ := q₂ - q₀
      let c₂ : ℝ := v₁.1 * v₁.1 + v₁.2 * v₁.2
      by_cases hc₂0 : c₂ = 0
      · have hv1_1 : v₁.1 = 0 := by dsimp [c₂] at hc₂0; nlinarith
        have hv1_2 : v₁.2 = 0 := by dsimp [c₂] at hc₂0; nlinarith
        have hq10 : q₁ = q₀ := by
          ext
          · dsimp [v₁] at hv1_1; linarith
          · dsimp [v₁] at hv1_2; linarith
        refine ⟨2 / 3, 0, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
          Or.inr (Or.inl (by norm_num)), ?_⟩
        rw [hq10]
        ext <;> dsimp <;> ring
      · have hc₂_pos : 0 < c₂ :=
          lt_of_le_of_ne (by dsimp [c₂]; nlinarith) (Ne.symm hc₂0)
        let c₁ : ℝ := v₁.1 * v₂.1 + v₁.2 * v₂.2
        have hrel1 : c₂ * (q₂.1 - q₀.1) - c₁ * (q₁.1 - q₀.1) = 0 := by
          dsimp only [c₁, c₂, v₁, v₂, det2D, Prod.fst_sub, Prod.snd_sub] at hdet ⊢
          linear_combination -(q₁.2 - q₀.2) * hdet
        have hrel2 : c₂ * (q₂.2 - q₀.2) - c₁ * (q₁.2 - q₀.2) = 0 := by
          dsimp only [c₁, c₂, v₁, v₂, det2D, Prod.fst_sub, Prod.snd_sub] at hdet ⊢
          linear_combination (q₁.1 - q₀.1) * hdet
        let M : ℝ := |c₁| + c₂ + 1
        have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg c₁]
        have hM_ne : M ≠ 0 := ne_of_gt hM_pos
        let δ : ℝ := 1 / (6 * M)
        have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
        have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
        have hδM : δ * M = 1 / 6 := by dsimp [δ]; field_simp [hM_ne]
        let α : ℝ := 1 / 3 + δ * (c₁ - c₂)
        let β : ℝ := 1 / 3 - δ * c₁
        let γ : ℝ := 1 / 3 + δ * c₂
        have hα0 : 0 ≤ α := by
          have hlo : -M ≤ c₁ - c₂ := by dsimp [M]; linarith [neg_abs_le c₁]
          have hmul : δ * (-M) ≤ δ * (c₁ - c₂) := mul_le_mul_of_nonneg_left hlo hδ_nonneg
          dsimp [α]; linarith
        have hβ0 : 0 ≤ β := by
          have hhi : c₁ ≤ M := by dsimp [M]; linarith [le_abs_self c₁]
          have hmul : δ * c₁ ≤ δ * M := mul_le_mul_of_nonneg_left hhi hδ_nonneg
          dsimp [β]; linarith
        have hγ_gt : 1 / 3 < γ := by
          have hpos : 0 < δ * c₂ := mul_pos hδ_pos hc₂_pos
          dsimp [γ]; linarith
        refine ⟨α, β, γ, hα0, hβ0, by linarith, by dsimp [α, β, γ]; ring,
          Or.inr (Or.inr (ne_of_gt hγ_gt)), ?_⟩
        ext
        · dsimp [α, β, γ]; linear_combination δ * hrel1
        · dsimp [α, β, γ]; linear_combination δ * hrel2
    · intro q₀ q₁ q₂ q₃ hdet_ne
      let v₁ : ℝ × ℝ := q₁ - q₀
      let v₂ : ℝ × ℝ := q₂ - q₀
      let v₃ : ℝ × ℝ := q₃ - q₀
      let c₃ : ℝ := det2D v₁ v₂
      let c₁ : ℝ := det2D v₃ v₂
      let c₂ : ℝ := det2D v₁ v₃
      let c₀ : ℝ := c₃ - c₁ - c₂
      have hc₃_ne : c₃ ≠ 0 := hdet_ne
      have hcr1 : c₀ * q₀.1 + c₁ * q₁.1 + c₂ * q₂.1 - c₃ * q₃.1 = 0 := by
        dsimp only [c₀, c₁, c₂, c₃, v₁, v₂, v₃, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      have hcr2 : c₀ * q₀.2 + c₁ * q₁.2 + c₂ * q₂.2 - c₃ * q₃.2 = 0 := by
        dsimp only [c₀, c₁, c₂, c₃, v₁, v₂, v₃, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      let M : ℝ := |c₀| + |c₁| + |c₂| + |c₃| + 1
      have hM_pos : 0 < M := by
        dsimp [M]
        linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let δ : ℝ := 1 / (8 * M)
      have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
      have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
      have hδM : δ * M = 1 / 8 := by dsimp [δ]; field_simp [hM_ne]
      let w₀ : ℝ := 1 / 4 + δ * c₀
      let w₁ : ℝ := 1 / 4 + δ * c₁
      let w₂ : ℝ := 1 / 4 + δ * c₂
      let w₃ : ℝ := 1 / 4 - δ * c₃
      have hw₀ : 0 ≤ w₀ := by
        have hlo : -M ≤ c₀ := by
          dsimp [M]
          linarith [neg_abs_le c₀, abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
        have hmul := mul_le_mul_of_nonneg_left hlo hδ_nonneg
        dsimp [w₀]; linarith
      have hw₁ : 0 ≤ w₁ := by
        have hlo : -M ≤ c₁ := by
          dsimp [M]
          linarith [abs_nonneg c₀, neg_abs_le c₁, abs_nonneg c₂, abs_nonneg c₃]
        have hmul := mul_le_mul_of_nonneg_left hlo hδ_nonneg
        dsimp [w₁]; linarith
      have hw₂ : 0 ≤ w₂ := by
        have hlo : -M ≤ c₂ := by
          dsimp [M]
          linarith [abs_nonneg c₀, abs_nonneg c₁, neg_abs_le c₂, abs_nonneg c₃]
        have hmul := mul_le_mul_of_nonneg_left hlo hδ_nonneg
        dsimp [w₂]; linarith
      have hw₃ : 0 ≤ w₃ := by
        have hhi : c₃ ≤ M := by
          dsimp [M]
          linarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂, le_abs_self c₃]
        have hmul := mul_le_mul_of_nonneg_left hhi hδ_nonneg
        dsimp [w₃]; linarith
      have hw₃_ne : w₃ ≠ 1 / 4 := by
        intro heq
        have h0 : δ * c₃ = 0 := by dsimp [w₃] at heq; linarith
        exact mul_ne_zero hδ_ne hc₃_ne h0
      refine ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, by dsimp [w₀, w₁, w₂, w₃, c₀]; ring,
        hw₃_ne, ?_⟩
      ext
      · dsimp [w₀, w₁, w₂, w₃]; linear_combination δ * hcr1
      · dsimp [w₀, w₁, w₂, w₃]; linear_combination δ * hcr2
    · intro A B C hD_pos
      have hBaryUniq : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ},
          a₁ + b₁ + c₁ = 1 → a₂ + b₂ + c₂ = 1 →
          a₁ • A + b₁ • B + c₁ • C = a₂ • A + b₂ • B + c₂ • C →
          a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
        intro a₁ b₁ c₁ a₂ b₂ c₂ hs₁ hs₂ hEq
        have ha₁ : a₁ = 1 - b₁ - c₁ := by linarith
        have ha₂ : a₂ = 1 - b₂ - c₂ := by linarith
        have h1 := congr_arg Prod.fst hEq
        have h2 := congr_arg Prod.snd hEq
        dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
        have hb_det : (b₁ - b₂) * det2D (B - A) (C - A) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          rw [ha₁, ha₂] at h1 h2
          linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2
        have hc_det : (c₁ - c₂) * det2D (B - A) (C - A) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          rw [ha₁, ha₂] at h1 h2
          linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2
        have hb : b₁ = b₂ := by
          rcases mul_eq_zero.mp hb_det with h0 | hD0
          · linarith
          · linarith
        have hc : c₁ = c₂ := by
          rcases mul_eq_zero.mp hc_det with h0 | hD0
          · linarith
          · linarith
        exact ⟨by linarith, hb, hc⟩
      refine ⟨?_, ?_⟩
      · intro α β γ hsum hp_int
        let p := α • A + β • B + γ • C
        obtain ⟨r, hr_pos, hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
        have hStepIn : ∀ v : ℝ × ℝ, ∃ ε : ℝ, 0 < ε ∧
            p + ε • v ∈ triHull2D (A, B, C) ∧ p - ε • v ∈ triHull2D (A, B, C) := by
          intro v
          let Mv : ℝ := 2 * (‖v‖ + 1)
          have hMv_pos : 0 < Mv := by dsimp [Mv]; linarith [norm_nonneg v]
          let ε : ℝ := r / Mv
          have hε_pos : 0 < ε := div_pos hr_pos hMv_pos
          have hεv_lt : ε * ‖v‖ < r := by
            dsimp only [ε]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hMv_pos]
            dsimp [Mv]
            nlinarith [norm_nonneg v]
          refine ⟨ε, hε_pos, hBall ?_, hBall ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hε_pos)]
            exact hεv_lt
          · rw [Metric.mem_ball, dist_eq_norm, show p - ε • v - p = -(ε • v) by abel,
              norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
            exact hεv_lt
        obtain ⟨ε₁, hε₁_pos, hp_plus1, hp_minus1⟩ := hStepIn (B - A)
        obtain ⟨ε₂, hε₂_pos, _, hp_minus2⟩ := hStepIn (C - A)
        obtain ⟨a₁, b₁, c₁, ha₁, _, _, hs₁, heq₁⟩ := (hClause1 A B C (p + ε₁ • (B - A))).mp hp_plus1
        have hp_plus_eq : p + ε₁ • (B - A) = (α - ε₁) • A + (β + ε₁) • B + γ • C := by
          ext <;> dsimp [p] <;> ring
        have h_u1 := hBaryUniq (by linarith) hs₁ (hp_plus_eq.symm.trans heq₁)
        obtain ⟨_, b₂, _, _, hb₂, _, hs₂, heq₂⟩ := (hClause1 A B C (p - ε₁ • (B - A))).mp hp_minus1
        have hp_min1_eq : p - ε₁ • (B - A) = (α + ε₁) • A + (β - ε₁) • B + γ • C := by
          ext <;> dsimp [p] <;> ring
        have h_u2 := hBaryUniq (by linarith) hs₂ (hp_min1_eq.symm.trans heq₂)
        obtain ⟨_, _, c₃, _, _, hc₃, hs₃, heq₃⟩ := (hClause1 A B C (p - ε₂ • (C - A))).mp hp_minus2
        have hp_min2_eq : p - ε₂ • (C - A) = (α + ε₂) • A + β • B + (γ - ε₂) • C := by
          ext <;> dsimp [p] <;> ring
        have h_u3 := hBaryUniq (by linarith) hs₃ (hp_min2_eq.symm.trans heq₃)
        exact ⟨by linarith [h_u1.1], by linarith [h_u2.2.1], by linarith [h_u3.2.2]⟩
      · intro hA_sq hB_sq hC_sq
        have hConvSq : Convex ℝ (closedSquare2 1) := by
          intro x hx y hy a b ha hb hab
          rcases abs_le.mp hx.1 with ⟨hx1a, hx1b⟩
          rcases abs_le.mp hx.2 with ⟨hx2a, hx2b⟩
          rcases abs_le.mp hy.1 with ⟨hy1a, hy1b⟩
          rcases abs_le.mp hy.2 with ⟨hy2a, hy2b⟩
          refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp <;> nlinarith
        have hSub3 : ({A, B, C} : Set (ℝ × ℝ)) ⊆ closedSquare2 1 := by
          intro q hq
          rcases hq with rfl | rfl | rfl
          · exact hA_sq
          · exact hB_sq
          · exact hC_sq
        let q_hat := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        have hq_hat_mem : q_hat ∈ triHull2D (A, B, C) :=
          (hClause1 A B C q_hat).mpr
            ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
        rcases abs_le.mp hA_sq.1 with ⟨hA1_lo, hA1_hi⟩
        rcases abs_le.mp hA_sq.2 with ⟨hA2_lo, hA2_hi⟩
        rcases abs_le.mp hB_sq.1 with ⟨hB1_lo, hB1_hi⟩
        rcases abs_le.mp hB_sq.2 with ⟨hB2_lo, hB2_hi⟩
        rcases abs_le.mp hC_sq.1 with ⟨hC1_lo, hC1_hi⟩
        rcases abs_le.mp hC_sq.2 with ⟨hC2_lo, hC2_hi⟩
        have hq1_abs : |q_hat.1| < 1 := by
          rw [abs_lt]
          constructor
          · by_contra hle
            have hq1 : q_hat.1 ≤ -1 := not_lt.mp hle
            dsimp [q_hat] at hq1
            have hA1 : A.1 = -1 := by linarith
            have hB1 : B.1 = -1 := by linarith
            have hC1 : C.1 = -1 := by linarith
            have hD0 : det2D (B - A) (C - A) = 0 := by
              dsimp [det2D]; rw [hA1, hB1, hC1]; ring
            linarith
          · by_contra hge
            have hq1 : 1 ≤ q_hat.1 := not_lt.mp hge
            dsimp [q_hat] at hq1
            have hA1 : A.1 = 1 := by linarith
            have hB1 : B.1 = 1 := by linarith
            have hC1 : C.1 = 1 := by linarith
            have hD0 : det2D (B - A) (C - A) = 0 := by
              dsimp [det2D]; rw [hA1, hB1, hC1]; ring
            linarith
        have hq2_abs : |q_hat.2| < 1 := by
          rw [abs_lt]
          constructor
          · by_contra hle
            have hq2 : q_hat.2 ≤ -1 := not_lt.mp hle
            dsimp [q_hat] at hq2
            have hA2 : A.2 = -1 := by linarith
            have hB2 : B.2 = -1 := by linarith
            have hC2 : C.2 = -1 := by linarith
            have hD0 : det2D (B - A) (C - A) = 0 := by
              dsimp [det2D]; rw [hA2, hB2, hC2]; ring
            linarith
          · by_contra hge
            have hq2 : 1 ≤ q_hat.2 := not_lt.mp hge
            dsimp [q_hat] at hq2
            have hA2 : A.2 = 1 := by linarith
            have hB2 : B.2 = 1 := by linarith
            have hC2 : C.2 = 1 := by linarith
            have hD0 : det2D (B - A) (C - A) = 0 := by
              dsimp [det2D]; rw [hA2, hB2, hC2]; ring
            linarith
        exact ⟨convexHull_min hSub3 hConvSq, hq_hat_mem, max_lt hq1_abs hq2_abs⟩
    · intro T hD_pos
      have hConvT : Convex ℝ (triHull2D T) := convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))
      have hT1_mem : T.1 ∈ triHull2D T := subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp)
      have hT2_mem : T.2.1 ∈ triHull2D T := subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp)
      have hT3_mem : T.2.2 ∈ triHull2D T := subset_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) (by simp)
      have hStepToward : ∀ (x P_star : ℝ × ℝ) (δ : ℝ),
          x ∈ triHull2D T → P_star ∈ triHull2D T → 0 < δ →
          ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧
            (1 - t) • x + t • P_star ∈ triHull2D T ∧
            dist ((1 - t) • x + t • P_star) x < δ := by
        intro x P_star δ hx hP hδ
        let M : ℝ := 2 * (‖P_star - x‖ + 1)
        have hM_pos : 0 < M := by dsimp [M]; linarith [norm_nonneg (P_star - x)]
        let t : ℝ := min (1 / 2) (δ / M)
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ hM_pos)
        have ht_le : t ≤ 1 / 2 := min_le_left _ _
        have ht_le_div : t ≤ δ / M := min_le_right _ _
        have hp_mem : (1 - t) • x + t • P_star ∈ triHull2D T :=
          hConvT hx hP (by linarith) (le_of_lt ht_pos) (by ring)
        have hsub_eq : (1 - t) • x + t • P_star - x = t • (P_star - x) := by
          ext <;> dsimp <;> ring
        have hdist_lt : dist ((1 - t) • x + t • P_star) x < δ := by
          rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          calc t * ‖P_star - x‖
              ≤ (δ / M) * ‖P_star - x‖ :=
                mul_le_mul_of_nonneg_right ht_le_div (norm_nonneg _)
            _ < δ := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
                dsimp [M]
                nlinarith [norm_nonneg (P_star - x)]
        exact ⟨t, ht_pos, ht_le, hp_mem, hdist_lt⟩
      refine ⟨?_, ?_⟩
      · intro p₀ hp₀ δ hδ
        have hT21_ne : T.2.1 ≠ T.1 := by
          intro heq
          rw [heq, sub_self] at hD_pos
          simp [det2D] at hD_pos
        let P_star : ℝ × ℝ := if p₀ = T.1 then T.2.1 else T.1
        have hP_mem : P_star ∈ triHull2D T := by
          dsimp [P_star]; split_ifs; exact hT2_mem; exact hT1_mem
        have hP_ne : P_star ≠ p₀ := by
          dsimp [P_star]
          split_ifs with h
          · rw [h]; exact hT21_ne
          · exact Ne.symm h
        obtain ⟨t, ht_pos, _, hp₁_mem, hp₁_dist⟩ := hStepToward p₀ P_star δ hp₀ hP_mem hδ
        refine ⟨(1 - t) • p₀ + t • P_star, hp₁_mem, hp₁_dist, ?_⟩
        intro heq
        have h1 := congr_arg Prod.fst heq
        have h2 := congr_arg Prod.snd heq
        dsimp at h1 h2
        have hd1 : t * (P_star.1 - p₀.1) = 0 := by linarith
        have hd2 : t * (P_star.2 - p₀.2) = 0 := by linarith
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        have hp_eq : P_star = p₀ := by
          ext
          · rcases mul_eq_zero.mp hd1 with h0 | h0; exact absurd h0 ht_ne; linarith
          · rcases mul_eq_zero.mp hd2 with h0 | h0; exact absurd h0 ht_ne; linarith
        exact hP_ne hp_eq
      · intro q₀ hq₀ q₁ hq₁ hq_ne δ hδ
        let p_mid : ℝ × ℝ := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
        have hmid_mem : p_mid ∈ triHull2D T :=
          hConvT hq₀ hq₁ (by norm_num) (by norm_num) (by norm_num)
        have hex_P : ∃ P_star ∈ triHull2D T, det2D (q₁ - q₀) (P_star - q₀) ≠ 0 := by
          by_contra hno
          push_neg at hno
          have hd1 := hno T.1 hT1_mem
          have hd2 := hno T.2.1 hT2_mem
          have hd3 := hno T.2.2 hT3_mem
          let u := q₁ - q₀
          let a := T.2.1 - T.1
          let b := T.2.2 - T.1
          have hu1 : u.1 * det2D a b = 0 := by
            dsimp only [u, a, b, det2D, Prod.fst_sub, Prod.snd_sub] at hd1 hd2 hd3 ⊢
            linear_combination (T.2.1.1 - T.1.1) * (hd3 - hd1) - (T.2.2.1 - T.1.1) * (hd2 - hd1)
          have hu2 : u.2 * det2D a b = 0 := by
            dsimp only [u, a, b, det2D, Prod.fst_sub, Prod.snd_sub] at hd1 hd2 hd3 ⊢
            linear_combination (T.2.1.2 - T.1.2) * (hd3 - hd1) - (T.2.2.2 - T.1.2) * (hd2 - hd1)
          have hD_ne : det2D a b ≠ 0 := ne_of_gt hD_pos
          have hq01 : q₀ = q₁ := by
            ext
            · rcases mul_eq_zero.mp hu1 with h0 | h0
              · dsimp [u] at h0; linarith
              · exact absurd h0 hD_ne
            · rcases mul_eq_zero.mp hu2 with h0 | h0
              · dsimp [u] at h0; linarith
              · exact absurd h0 hD_ne
          exact hq_ne hq01
        obtain ⟨P_star, hP_mem, hP_det⟩ := hex_P
        obtain ⟨t, ht_pos, _, hp₂_mem, hp₂_dist⟩ := hStepToward p_mid P_star δ hmid_mem hP_mem hδ
        refine ⟨(1 - t) • p_mid + t • P_star, hp₂_mem, hp₂_dist, ?_⟩
        intro θ heq
        let p₂ := (1 - t) • p_mid + t • P_star
        have hdet_lhs : det2D (q₁ - q₀) (p₂ - q₀) = t * det2D (q₁ - q₀) (P_star - q₀) := by
          dsimp [p₂, p_mid, det2D]
          ring
        have hdet_rhs : det2D (q₁ - q₀) (((1 - θ) • q₀ + θ • q₁) - q₀) = 0 := by
          dsimp [det2D]
          ring
        have h0 : t * det2D (q₁ - q₀) (P_star - q₀) = 0 := by
          rw [← hdet_lhs]
          dsimp only [p₂]
          rw [heq, hdet_rhs]
        exact mul_ne_zero (ne_of_gt ht_pos) hP_det h0

  have hFlagFull : ∀ (K₀ K₁ : CombMan3)
      (sdSimplex : Fin K₁.n → Finset (Fin K₀.n))
      (ι_sd : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K₀.n → ℝ)),
      IsBarycentricFlagSubdiv K₀ K₁ sdSimplex ι_sd →
      ∀ (P : Finset (Fin K₀.n) → Prop) (DVerts : Finset (Fin K₁.n)),
        (∀ u : Fin K₁.n, u ∈ DVerts ↔ P (sdSimplex u)) →
        (∀ s s' : Finset (Fin K₀.n),
          K₀.isSimplexOf s → s'.Nonempty → s' ⊆ s → P s → P s') →
        (∀ s : Finset (Fin K₀.n), K₀.isSimplexOf s → P s → s.card ≤ 3) →
        (∀ s : Finset (Fin K₀.n),
          K₀.isSimplexOf s → P s →
          ∃ s₃ : Finset (Fin K₀.n),
            K₀.isSimplexOf s₃ ∧ s₃.card = 3 ∧ s ⊆ s₃ ∧ P s₃) →
        (∀ σ : Finset (Fin K₁.n),
          K₁.isSimplexOf σ → σ ⊆ DVerts →
          σ.card ≤ 3 ∧ ∃ u_max ∈ σ, ∀ u ∈ σ, sdSimplex u ⊆ sdSimplex u_max) ∧
        (∀ u ∈ DVerts,
          ∃ τ_set : Finset (Fin K₁.n),
            τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧ u ∈ τ_set) ∧
        (∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
          ∃ τ_set : Finset (Fin K₁.n),
            τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧
              ({u, v} : Finset (Fin K₁.n)) ⊆ τ_set) := by
    intro K₀ K₁ sdSimplex ι_sd hFlag P DVerts hDV hP_down hP_le3 hP_ext3
    rcases hFlag with ⟨hInj, hSimp_u, hSurj, _hBary, hChain⟩
    have hSimp_down : ∀ {s s' : Finset (Fin K₀.n)},
        K₀.isSimplexOf s → s'.Nonempty → s' ⊆ s → K₀.isSimplexOf s' := by
      rintro s s' ⟨_, t, ht, hs_t⟩ hs'_ne hs'_sub
      exact ⟨hs'_ne, t, ht, Finset.Subset.trans hs'_sub hs_t⟩
    have hCard_pos : ∀ u : Fin K₁.n, 1 ≤ (sdSimplex u).card :=
      fun u => (hSimp_u u).1.card_pos
    have hCard_le3 : ∀ {u : Fin K₁.n}, u ∈ DVerts → (sdSimplex u).card ≤ 3 :=
      fun {u} hu => hP_le3 (sdSimplex u) (hSimp_u u) ((hDV u).mp hu)
    have hLiftChain3 : ∀ (c₁ c₂ c₃ : Finset (Fin K₀.n)),
        c₁.card = 1 → c₂.card = 2 → c₃.card = 3 →
        c₁ ⊆ c₂ → c₂ ⊆ c₃ → K₀.isSimplexOf c₃ → P c₃ →
        ∃ τ_set : Finset (Fin K₁.n),
          τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧
          (∀ z : Fin K₁.n,
            (sdSimplex z = c₁ ∨ sdSimplex z = c₂ ∨ sdSimplex z = c₃) → z ∈ τ_set) := by
      intro c₁ c₂ c₃ hc₁_card hc₂_card hc₃_card hc₁₂ hc₂₃ hc₃_simp hc₃_P
      have hc₁₃ : c₁ ⊆ c₃ := Finset.Subset.trans hc₁₂ hc₂₃
      have hc₁_ne : c₁.Nonempty := Finset.card_pos.mp (by omega)
      have hc₂_ne : c₂.Nonempty := Finset.card_pos.mp (by omega)
      have hc₁_simp : K₀.isSimplexOf c₁ := hSimp_down hc₃_simp hc₁_ne hc₁₃
      have hc₂_simp : K₀.isSimplexOf c₂ := hSimp_down hc₃_simp hc₂_ne hc₂₃
      have hc₁_P : P c₁ := hP_down c₃ c₁ hc₃_simp hc₁_ne hc₁₃ hc₃_P
      have hc₂_P : P c₂ := hP_down c₃ c₂ hc₃_simp hc₂_ne hc₂₃ hc₃_P
      obtain ⟨w₁, hw₁⟩ := hSurj c₁ hc₁_simp
      obtain ⟨w₂, hw₂⟩ := hSurj c₂ hc₂_simp
      obtain ⟨w₃, hw₃⟩ := hSurj c₃ hc₃_simp
      have hw₁₂ : w₁ ≠ w₂ := by
        intro h; have hce : c₁.card = c₂.card := by rw [← hw₁, ← hw₂, h]
        omega
      have hw₁₃ : w₁ ≠ w₃ := by
        intro h; have hce : c₁.card = c₃.card := by rw [← hw₁, ← hw₃, h]
        omega
      have hw₂₃ : w₂ ≠ w₃ := by
        intro h; have hce : c₂.card = c₃.card := by rw [← hw₂, ← hw₃, h]
        omega
      refine ⟨({w₁, w₂, w₃} : Finset (Fin K₁.n)), ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hw₁₂, hw₁₃]),
            Finset.card_insert_of_notMem (by simp [hw₂₃]),
            Finset.card_singleton]
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h <;> rw [h]
        · exact (hDV w₁).mpr (by rwa [hw₁])
        · exact (hDV w₂).mpr (by rwa [hw₂])
        · exact (hDV w₃).mpr (by rwa [hw₃])
      · rw [hChain]
        refine ⟨⟨w₁, by simp⟩, ?_⟩
        intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact Or.inl Finset.Subset.rfl
        · rw [hw₁, hw₂]; exact Or.inl hc₁₂
        · rw [hw₁, hw₃]; exact Or.inl hc₁₃
        · rw [hw₂, hw₁]; exact Or.inr hc₁₂
        · exact Or.inl Finset.Subset.rfl
        · rw [hw₂, hw₃]; exact Or.inl hc₂₃
        · rw [hw₃, hw₁]; exact Or.inr hc₁₃
        · rw [hw₃, hw₂]; exact Or.inr hc₂₃
        · exact Or.inl Finset.Subset.rfl
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hz with h1 | h2 | h3
        · exact Or.inl (hInj (h1.trans hw₁.symm))
        · exact Or.inr (Or.inl (hInj (h2.trans hw₂.symm)))
        · exact Or.inr (Or.inr (hInj (h3.trans hw₃.symm)))
    have hOrderedEdge : ∀ (a b : Fin K₁.n),
        a ∈ DVerts → b ∈ DVerts → a ≠ b → sdSimplex a ⊆ sdSimplex b →
        ∃ τ_set : Finset (Fin K₁.n),
          τ_set.card = 3 ∧ τ_set ⊆ DVerts ∧ K₁.isSimplexOf τ_set ∧
          a ∈ τ_set ∧ b ∈ τ_set := by
      intro a b ha hb hab hab_sub
      have hsa_pos : 1 ≤ (sdSimplex a).card := hCard_pos a
      have hsb_le3 : (sdSimplex b).card ≤ 3 := hCard_le3 hb
      have hsa_le_sb : (sdSimplex a).card ≤ (sdSimplex b).card := Finset.card_le_card hab_sub
      have hsa_ne_sb : (sdSimplex a).card ≠ (sdSimplex b).card := by
        intro heq
        exact hab (hInj ((Finset.subset_iff_eq_of_card_le (le_of_eq heq.symm)).mp hab_sub))
      have hcases : ((sdSimplex a).card = 1 ∧ (sdSimplex b).card = 2) ∨
          ((sdSimplex a).card = 1 ∧ (sdSimplex b).card = 3) ∨
          ((sdSimplex a).card = 2 ∧ (sdSimplex b).card = 3) := by omega
      rcases hcases with ⟨ha1, hb2⟩ | ⟨ha1, hb3⟩ | ⟨ha2, hb3⟩
      · obtain ⟨s₃, hs₃_simp, hs₃_card, hsb_sub, hs₃_P⟩ :=
          hP_ext3 (sdSimplex b) (hSimp_u b) ((hDV b).mp hb)
        obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
          hLiftChain3 (sdSimplex a) (sdSimplex b) s₃ ha1 hb2 hs₃_card
            hab_sub hsb_sub hs₃_simp hs₃_P
        exact ⟨τ_set, hc, hD, hS, hMem a (Or.inl rfl), hMem b (Or.inr (Or.inl rfl))⟩
      · obtain ⟨x₁, hx₁_mem, hx₁_not⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card
            (show (sdSimplex a).card < (sdSimplex b).card by omega)
        let c₂ : Finset (Fin K₀.n) := insert x₁ (sdSimplex a)
        have hc₂_card : c₂.card = 2 := by
          dsimp only [c₂]; rw [Finset.card_insert_of_notMem hx₁_not, ha1]
        have hac₂ : sdSimplex a ⊆ c₂ := Finset.subset_insert x₁ (sdSimplex a)
        have hc₂b : c₂ ⊆ sdSimplex b := Finset.insert_subset_iff.mpr ⟨hx₁_mem, hab_sub⟩
        obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
          hLiftChain3 (sdSimplex a) c₂ (sdSimplex b) ha1 hc₂_card hb3
            hac₂ hc₂b (hSimp_u b) ((hDV b).mp hb)
        exact ⟨τ_set, hc, hD, hS, hMem a (Or.inl rfl), hMem b (Or.inr (Or.inr rfl))⟩
      · obtain ⟨x₀, hx₀⟩ := (hSimp_u a).1
        let c₁ : Finset (Fin K₀.n) := {x₀}
        have hc₁_card : c₁.card = 1 := Finset.card_singleton x₀
        have hc₁a : c₁ ⊆ sdSimplex a := Finset.singleton_subset_iff.mpr hx₀
        obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
          hLiftChain3 c₁ (sdSimplex a) (sdSimplex b) hc₁_card ha2 hb3
            hc₁a hab_sub (hSimp_u b) ((hDV b).mp hb)
        exact ⟨τ_set, hc, hD, hS, hMem a (Or.inr (Or.inl rfl)), hMem b (Or.inr (Or.inr rfl))⟩
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ_simp hσ_sub
      obtain ⟨hσ_ne, hComp⟩ := (hChain σ).mp hσ_simp
      refine ⟨?_, ?_⟩
      · let rk : Fin K₁.n → ℕ := fun u => (sdSimplex u).card
        let T₃ : Finset ℕ := {1, 2, 3}
        have hT₃_card : T₃.card = 3 := by
          dsimp only [T₃]
          rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp),
              Finset.card_singleton]
        have hMaps : Set.MapsTo rk (σ : Set (Fin K₁.n)) (T₃ : Set ℕ) := by
          intro u hu
          rw [Finset.mem_coe] at hu ⊢
          have hpos : 1 ≤ rk u := hCard_pos u
          have hle3 : rk u ≤ 3 := hCard_le3 (hσ_sub hu)
          have hval : rk u = 1 ∨ rk u = 2 ∨ rk u = 3 := by omega
          dsimp only [T₃]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hval
        have hInjOn : Set.InjOn rk (σ : Set (Fin K₁.n)) := by
          intro a ha b hb hrk
          rw [Finset.mem_coe] at ha hb
          dsimp only [rk] at hrk
          rcases hComp a ha b hb with hab | hba
          · exact hInj ((Finset.subset_iff_eq_of_card_le (le_of_eq hrk.symm)).mp hab)
          · exact (hInj ((Finset.subset_iff_eq_of_card_le (le_of_eq hrk)).mp hba)).symm
        calc σ.card ≤ T₃.card := Finset.card_le_card_of_injOn rk hMaps hInjOn
          _ = 3 := hT₃_card
      · obtain ⟨u_max, hu_max, hMax⟩ :=
          Finset.exists_max_image σ (fun u => (sdSimplex u).card) hσ_ne
        refine ⟨u_max, hu_max, fun u hu => ?_⟩
        rcases hComp u hu u_max hu_max with hsub | hsup
        · exact hsub
        · have heq : sdSimplex u_max = sdSimplex u :=
            (Finset.subset_iff_eq_of_card_le (hMax u hu)).mp hsup
          rw [heq]
    · intro u hu
      have hs_pos : 1 ≤ (sdSimplex u).card := hCard_pos u
      have hs_le3 : (sdSimplex u).card ≤ 3 := hCard_le3 hu
      obtain ⟨s₃, hs₃_simp, hs₃_card, hs_sub, hs₃_P⟩ :=
        hP_ext3 (sdSimplex u) (hSimp_u u) ((hDV u).mp hu)
      have hcases : (sdSimplex u).card = 1 ∨ (sdSimplex u).card = 2 ∨ (sdSimplex u).card = 3 := by
        omega
      rcases hcases with hu1 | hu2 | hu3
      · obtain ⟨x₁, hx₁_mem, hx₁_not⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card
            (show (sdSimplex u).card < s₃.card by omega)
        let c₂ : Finset (Fin K₀.n) := insert x₁ (sdSimplex u)
        have hc₂_card : c₂.card = 2 := by
          dsimp only [c₂]; rw [Finset.card_insert_of_notMem hx₁_not, hu1]
        have huc₂ : sdSimplex u ⊆ c₂ := Finset.subset_insert x₁ (sdSimplex u)
        have hc₂s₃ : c₂ ⊆ s₃ := Finset.insert_subset_iff.mpr ⟨hx₁_mem, hs_sub⟩
        obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
          hLiftChain3 (sdSimplex u) c₂ s₃ hu1 hc₂_card hs₃_card huc₂ hc₂s₃ hs₃_simp hs₃_P
        exact ⟨τ_set, hc, hD, hS, hMem u (Or.inl rfl)⟩
      · obtain ⟨x₀, hx₀⟩ := (hSimp_u u).1
        let c₁ : Finset (Fin K₀.n) := {x₀}
        have hc₁_card : c₁.card = 1 := Finset.card_singleton x₀
        have hc₁u : c₁ ⊆ sdSimplex u := Finset.singleton_subset_iff.mpr hx₀
        obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
          hLiftChain3 c₁ (sdSimplex u) s₃ hc₁_card hu2 hs₃_card hc₁u hs_sub hs₃_simp hs₃_P
        exact ⟨τ_set, hc, hD, hS, hMem u (Or.inr (Or.inl rfl))⟩
      · obtain ⟨x₀, x₁, x₂, hx01, _hx02, _hx12, hs_eq⟩ := Finset.card_eq_three.mp hu3
        let c₁ : Finset (Fin K₀.n) := {x₀}
        let c₂ : Finset (Fin K₀.n) := {x₀, x₁}
        have hc₁_card : c₁.card = 1 := Finset.card_singleton x₀
        have hc₂_card : c₂.card = 2 := by
          dsimp only [c₂]
          rw [Finset.card_insert_of_notMem (by simp [hx01]), Finset.card_singleton]
        have hc₁₂ : c₁ ⊆ c₂ := by
          intro y hy
          simp only [c₁, c₂, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          exact Or.inl hy
        have hc₂u : c₂ ⊆ sdSimplex u := by
          rw [hs_eq]
          intro y hy
          simp only [c₂, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        obtain ⟨τ_set, hc, hD, hS, hMem⟩ :=
          hLiftChain3 c₁ c₂ (sdSimplex u) hc₁_card hc₂_card hu3 hc₁₂ hc₂u
            (hSimp_u u) ((hDV u).mp hu)
        exact ⟨τ_set, hc, hD, hS, hMem u (Or.inr (Or.inr rfl))⟩
    · intro u hu v hv huv huv_simp
      obtain ⟨_, hComp⟩ := (hChain {u, v}).mp huv_simp
      rcases hComp u (by simp) v (by simp) with hsub | hsup
      · obtain ⟨τ_set, hc, hD, hS, hu_τ, hv_τ⟩ := hOrderedEdge u v hu hv huv hsub
        exact ⟨τ_set, hc, hD, hS,
          Finset.insert_subset_iff.mpr ⟨hu_τ, Finset.singleton_subset_iff.mpr hv_τ⟩⟩
      · obtain ⟨τ_set, hc, hD, hS, hv_τ, hu_τ⟩ := hOrderedEdge v u hv hu huv.symm hsup
        exact ⟨τ_set, hc, hD, hS,
          Finset.insert_subset_iff.mpr ⟨hu_τ, Finset.singleton_subset_iff.mpr hv_τ⟩⟩

  have hCutExt : ∀ (K K_cut : CombMan3)
      (ι_cut : (Fin K_cut.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (Ψ_cut : (Fin K.n → ℝ) → (Fin K_cut.n → ℝ)),
      Set.MapsTo ι_cut K_cut.carrier K.carrier →
      Set.MapsTo Ψ_cut K.carrier K_cut.carrier →
      (∀ w ∈ K_cut.carrier, Ψ_cut (ι_cut w) = w) →
      (∀ z ∈ K.carrier, ι_cut (Ψ_cut z) = z) →
      ∀ (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (g : ℝ × ℝ → (Fin K.n → ℝ)),
        IsSquareTri2 tris →
        ContinuousOn g (closedSquare2 1) →
        Set.InjOn g (closedSquare2 1) →
        Set.MapsTo g (closedSquare2 1) K.carrier →
        (∀ T ∈ tris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T)) →
        (∀ t_cut ∈ K_cut.tets,
          ∀ w ∈ simplexCarrier K_cut.n (tetFinset t_cut),
          ∀ T ∈ tris,
            ι_cut w ∈ g '' (triHull2D T) →
            ∀ x ∈ tetFinset t_cut, 0 < w x →
              ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
        (∀ s : Finset (Fin K_cut.n),
          ∀ T ∈ tris,
            (∀ x ∈ s, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
            ι_cut '' (simplexCarrier K_cut.n s) ⊆ g '' (triHull2D T)) →
        ∀ s : Finset (Fin K_cut.n),
          K_cut.isSimplexOf s →
          ι_cut (simpBarycenter K_cut.n s) ∈ g '' (closedSquare2 1) →
          s.card ≤ 3 ∧
          ∃ (s₃ : Finset (Fin K_cut.n)) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
            T ∈ tris ∧
            K_cut.isSimplexOf s₃ ∧
            s₃.card = 3 ∧
            s ⊆ s₃ ∧
            ι_cut '' (simplexCarrier K_cut.n s₃) ⊆ g '' (triHull2D T) := by
    intro K K_cut ι_cut Ψ_cut _hMaps_ι hMaps_Ψ hLeft hRight tris g
      hTri hCont_g hInj_g hMaps_g hAff_g hSuppSub hSimpConv
    have hVertEval : ∀ (u i : Fin K_cut.n),
        simpBarycenter K_cut.n {u} i = if i = u then 1 else 0 :=
      fun u i => by simp [simpBarycenter]
    have hBary_mem_simp : ∀ (s₀ f : Finset (Fin K_cut.n)),
        s₀.Nonempty → s₀ ⊆ f → simpBarycenter K_cut.n s₀ ∈ simplexCarrier K_cut.n f := by
      intro s₀ f hs₀_ne hs₀_sub
      have hs₀_pos : (0 : ℝ) < (s₀.card : ℝ) := Nat.cast_pos.mpr hs₀_ne.card_pos
      refine ⟨?_, ?_, ?_⟩
      · intro i; simp only [simpBarycenter]; split_ifs
        · exact div_nonneg zero_le_one (le_of_lt hs₀_pos)
        · exact le_rfl
      · simp only [simpBarycenter]
        rw [← Finset.sum_subset (Finset.subset_univ s₀) (fun i _ hi => by simp [hi])]
        have hcongr : ∑ x ∈ s₀, (if x ∈ s₀ then (1 : ℝ) / (s₀.card : ℝ) else 0) =
            ∑ _x ∈ s₀, (1 : ℝ) / (s₀.card : ℝ) :=
          Finset.sum_congr rfl (fun x hx => by simp [hx])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hs₀_pos)]
      · intro i hi_not
        have hi_not_s₀ : i ∉ s₀ := fun hi_s₀ => hi_not (hs₀_sub hi_s₀)
        simp [simpBarycenter, hi_not_s₀]
    have hTriSubSq : ∀ T' ∈ tris, triHull2D T' ⊆ closedSquare2 1 := by
      intro T' hT' p hp
      rw [hTri.2.2]; exact ⟨T', hT', hp⟩
    have hTetCard4 : ∀ t : Fin K_cut.n × Fin K_cut.n × Fin K_cut.n × Fin K_cut.n,
        (tetFinset t).card ≤ 4 := by
      intro t
      dsimp only [tetFinset]
      calc ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K_cut.n)).card
          ≤ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K_cut.n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({t.2.2.1, t.2.2.2} : Finset (Fin K_cut.n)).card + 1) + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ((({t.2.2.2} : Finset (Fin K_cut.n)).card + 1) + 1) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    have hNoCard4 : ∀ s₀ : Finset (Fin K_cut.n),
        K_cut.isSimplexOf s₀ →
        ι_cut (simpBarycenter K_cut.n s₀) ∈ g '' (closedSquare2 1) →
        s₀.card ≤ 3 ∧
        ∃ T ∈ tris, ι_cut '' (simplexCarrier K_cut.n s₀) ⊆ g '' (triHull2D T) := by
      intro s₀ ⟨hs₀_ne, t_cut, ht_cut, hs₀_sub⟩ ⟨p_s, hp_s_sq, hgp_s⟩
      have hp_s_ex : ∃ T ∈ tris, p_s ∈ triHull2D T := by
        rw [hTri.2.2] at hp_s_sq; exact hp_s_sq
      obtain ⟨T, hT_mem, hp_s_T⟩ := hp_s_ex
      obtain ⟨A_T, hEq_T⟩ := hAff_g T hT_mem
      have hx_in_T : ∀ x ∈ s₀, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T) := by
        intro x hx
        have hb_mem : simpBarycenter K_cut.n s₀ ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
          hBary_mem_simp s₀ (tetFinset t_cut) hs₀_ne hs₀_sub
        have hb_img : ι_cut (simpBarycenter K_cut.n s₀) ∈ g '' (triHull2D T) :=
          ⟨p_s, hp_s_T, hgp_s⟩
        have hs₀_pos : (0 : ℝ) < (s₀.card : ℝ) := Nat.cast_pos.mpr hs₀_ne.card_pos
        apply hSuppSub t_cut ht_cut (simpBarycenter K_cut.n s₀) hb_mem T hT_mem hb_img
          x (hs₀_sub hx)
        simp only [simpBarycenter, hx, ↓reduceIte]
        exact div_pos zero_lt_one hs₀_pos
      have hs₀_le4 : s₀.card ≤ 4 := le_trans (Finset.card_le_card hs₀_sub) (hTetCard4 t_cut)
      have hs₀_ne4 : s₀.card ≠ 4 := by
        intro hs4
        obtain ⟨x₃, hx₃_s⟩ := hs₀_ne
        have hs_er3 : (s₀.erase x₃).card = 3 := by
          rw [Finset.card_erase_of_mem hx₃_s, hs4]
        obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, her_eq⟩ := Finset.card_eq_three.mp hs_er3
        have hx₀_er : x₀ ∈ s₀.erase x₃ := by rw [her_eq]; simp
        have hx₁_er : x₁ ∈ s₀.erase x₃ := by rw [her_eq]; simp
        have hx₂_er : x₂ ∈ s₀.erase x₃ := by rw [her_eq]; simp
        have hx₀_ne3 : x₀ ≠ x₃ := (Finset.mem_erase.mp hx₀_er).1
        have hx₁_ne3 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₁_er).1
        have hx₂_ne3 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₂_er).1
        have hx₀_s : x₀ ∈ s₀ := (Finset.mem_erase.mp hx₀_er).2
        have hx₁_s : x₁ ∈ s₀ := (Finset.mem_erase.mp hx₁_er).2
        have hx₂_s : x₂ ∈ s₀ := (Finset.mem_erase.mp hx₂_er).2
        obtain ⟨q₀, hq₀, hg₀⟩ := hx_in_T x₀ hx₀_s
        obtain ⟨q₁, hq₁, hg₁⟩ := hx_in_T x₁ hx₁_s
        obtain ⟨q₂, hq₂, hg₂⟩ := hx_in_T x₂ hx₂_s
        obtain ⟨q₃, hq₃, hg₃⟩ := hx_in_T x₃ hx₃_s
        have hPull4 : ∀ {c₀ c₁ c₂ c₃ : ℝ},
            0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₀ + c₁ + c₂ + c₃ = 1 →
            Ψ_cut (g (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + c₃ • q₃)) =
              c₀ • simpBarycenter K_cut.n {x₀} + c₁ • simpBarycenter K_cut.n {x₁} +
                c₂ • simpBarycenter K_cut.n {x₂} + c₃ • simpBarycenter K_cut.n {x₃} := by
          intro c₀ c₁ c₂ c₃ hc₀ hc₁ hc₂ hc₃ hsum
          let p : ℝ × ℝ := c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + c₃ • q₃
          let w_fn : Fin 4 → ℝ := ![c₀, c₁, c₂, c₃]
          let z_fn : Fin 4 → ℝ × ℝ := ![q₀, q₁, q₂, q₃]
          have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w_fn i := by
            intro i _; fin_cases i <;> dsimp [w_fn] <;> assumption
          have hw_sum1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w_fn i = 1 := by
            rw [Fin.sum_univ_four]; exact hsum
          have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin 4)), z_fn i ∈ triHull2D T := by
            intro i _; fin_cases i <;> dsimp [z_fn] <;> assumption
          have hp_T : p ∈ triHull2D T := by
            have hmem := (convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))).sum_mem
              hw_nonneg hw_sum1 hz_mem
            rw [Fin.sum_univ_four] at hmem
            exact hmem
          have hc₀_eq : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
          have hp_sub : p -ᵥ q₀ = c₁ • (q₁ -ᵥ q₀) + c₂ • (q₂ -ᵥ q₀) + c₃ • (q₃ -ᵥ q₀) := by
            change p - q₀ = c₁ • (q₁ - q₀) + c₂ • (q₂ - q₀) + c₃ • (q₃ - q₀)
            ext <;> dsimp [p] <;> rw [hc₀_eq] <;> ring
          have hA_vsub : A_T p - A_T q₀ =
              c₁ • (A_T q₁ - A_T q₀) + c₂ • (A_T q₂ - A_T q₀) + c₃ • (A_T q₃ - A_T q₀) := by
            change A_T p -ᵥ A_T q₀ =
              c₁ • (A_T q₁ -ᵥ A_T q₀) + c₂ • (A_T q₂ -ᵥ A_T q₀) + c₃ • (A_T q₃ -ᵥ A_T q₀)
            rw [← AffineMap.linear_apply_vsub, hp_sub, map_add, map_add, map_smul, map_smul,
              map_smul, AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub,
              AffineMap.linear_apply_vsub]
          have hA_eq : A_T p = c₀ • A_T q₀ + c₁ • A_T q₁ + c₂ • A_T q₂ + c₃ • A_T q₃ := by
            ext i
            have hi := congr_fun hA_vsub i
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            rw [hc₀_eq]; linarith
          let w_c : Fin K_cut.n → ℝ :=
            c₀ • simpBarycenter K_cut.n {x₀} + c₁ • simpBarycenter K_cut.n {x₁} +
              c₂ • simpBarycenter K_cut.n {x₂} + c₃ • simpBarycenter K_cut.n {x₃}
          have hgp_eq : g p = ι_cut w_c := by
            rw [hEq_T hp_T, hA_eq, ← hEq_T hq₀, ← hEq_T hq₁, ← hEq_T hq₂, ← hEq_T hq₃,
              hg₀, hg₁, hg₂, hg₃]
            dsimp only [w_c]; simp only [map_add, map_smul]
          have he₀ := hBary_mem_simp {x₀} (tetFinset t_cut) (Finset.singleton_nonempty x₀)
            (Finset.singleton_subset_iff.mpr (hs₀_sub hx₀_s))
          have he₁ := hBary_mem_simp {x₁} (tetFinset t_cut) (Finset.singleton_nonempty x₁)
            (Finset.singleton_subset_iff.mpr (hs₀_sub hx₁_s))
          have he₂ := hBary_mem_simp {x₂} (tetFinset t_cut) (Finset.singleton_nonempty x₂)
            (Finset.singleton_subset_iff.mpr (hs₀_sub hx₂_s))
          have he₃ := hBary_mem_simp {x₃} (tetFinset t_cut) (Finset.singleton_nonempty x₃)
            (Finset.singleton_subset_iff.mpr (hs₀_sub hx₃_s))
          have hw_c_carrier : w_c ∈ K_cut.carrier := by
            refine ⟨t_cut, ht_cut, ?_, ?_, ?_⟩
            · intro i; dsimp only [w_c]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hc₀ (he₀.1 i))
                (mul_nonneg hc₁ (he₁.1 i))) (mul_nonneg hc₂ (he₂.1 i))) (mul_nonneg hc₃ (he₃.1 i))
            · dsimp only [w_c]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, he₀.2.1, he₁.2.1, he₂.2.1, he₃.2.1, mul_one]
              exact hsum
            · intro i hi_not; dsimp only [w_c]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                he₀.2.2 i hi_not, he₁.2.2 i hi_not, he₂.2.2 i hi_not, he₃.2.2 i hi_not,
                mul_zero, add_zero]
          change Ψ_cut (g p) = w_c
          rw [hgp_eq]
          exact hLeft w_c hw_c_carrier
        have hdet_ne : det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 := by
          intro hdet0
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hne, hq_eq⟩ := hTK.2.1 q₀ q₁ q₂ hdet0
          have hlhs := hPull4 hα hβ hγ le_rfl (show α + β + γ + 0 = 1 by linarith)
          have hrhs := hPull4 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
            (show (0 : ℝ) ≤ 1 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) le_rfl
            (by norm_num)
          simp only [zero_smul, add_zero] at hlhs hrhs
          have hw_eq : α • simpBarycenter K_cut.n {x₀} + β • simpBarycenter K_cut.n {x₁} +
              γ • simpBarycenter K_cut.n {x₂} =
              (1 / 3 : ℝ) • simpBarycenter K_cut.n {x₀} +
              (1 / 3 : ℝ) • simpBarycenter K_cut.n {x₁} +
              (1 / 3 : ℝ) • simpBarycenter K_cut.n {x₂} := by
            rw [← hlhs, hq_eq, hrhs]
          have hα3 : α = 1 / 3 := by
            have h := congr_fun hw_eq x₀
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
              ↓reduceIte, hx01, hx02] at h
            linarith
          have hβ3 : β = 1 / 3 := by
            have h := congr_fun hw_eq x₁
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
              ↓reduceIte, hx01.symm, hx12] at h
            linarith
          have hγ3 : γ = 1 / 3 := by
            have h := congr_fun hw_eq x₂
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
              ↓reduceIte, hx02.symm, hx12.symm] at h
            linarith
          rcases hne with h | h | h
          · exact h hα3
          · exact h hβ3
          · exact h hγ3
        obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hsum_w, hw₃_ne, hq_eq4⟩ :=
          hTK.2.2.1 q₀ q₁ q₂ q₃ hdet_ne
        have hlhs4 := hPull4 hw₀ hw₁ hw₂ hw₃ hsum_w
        have hrhs4 := hPull4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
        have hw_eq4 :
            w₀ • simpBarycenter K_cut.n {x₀} + w₁ • simpBarycenter K_cut.n {x₁} +
              w₂ • simpBarycenter K_cut.n {x₂} + w₃ • simpBarycenter K_cut.n {x₃} =
            (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₀} +
              (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₁} +
              (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₂} +
              (1 / 4 : ℝ) • simpBarycenter K_cut.n {x₃} := by
          rw [← hlhs4, hq_eq4, hrhs4]
        have hx₃_eval := congr_fun hw_eq4 x₃
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          hx₀_ne3.symm, hx₁_ne3.symm, hx₂_ne3.symm, ↓reduceIte] at hx₃_eval
        exact hw₃_ne (by linarith)
      exact ⟨by omega, T, hT_mem, hSimpConv s₀ T hT_mem hx_in_T⟩
    have hClosedImg : ∀ f : Finset (Fin K_cut.n),
        IsClosed (ι_cut '' (simplexCarrier K_cut.n f)) := by
      intro f
      let Box : Set (Fin K_cut.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
      have hCompBox : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hEq : simplexCarrier K_cut.n f =
          ((⋂ i : Fin K_cut.n, {w : Fin K_cut.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin K_cut.n → ℝ | ∑ i : Fin K_cut.n, w i = 1}) ∩
          (⋂ i : Fin K_cut.n, ⋂ (_ : i ∉ f), {w : Fin K_cut.n → ℝ | w i = 0}) := by
        ext w; simp [simplexCarrier, and_assoc]
      have hClosedSimp : IsClosed (simplexCarrier K_cut.n f) := by
        rw [hEq]
        exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const)).inter
          (isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const)
      have hSubBox : simplexCarrier K_cut.n f ⊆ Box := by
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        calc w i ≤ ∑ j : Fin K_cut.n, w j :=
              Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2.1
      have hCompSimp : IsCompact (simplexCarrier K_cut.n f) :=
        hCompBox.of_isClosed_subset hClosedSimp hSubBox
      exact (hCompSimp.image ι_cut.continuous_of_finiteDimensional).isClosed
    have hLocStep : ∀ (s₀ : Finset (Fin K_cut.n)) (p₀ : ℝ × ℝ),
        K_cut.isSimplexOf s₀ →
        p₀ ∈ closedSquare2 1 →
        g p₀ = ι_cut (simpBarycenter K_cut.n s₀) →
        ∃ δ > 0, ∀ T' ∈ tris, ∀ p ∈ triHull2D T', dist p p₀ < δ →
          ∃ s' : Finset (Fin K_cut.n),
            K_cut.isSimplexOf s' ∧
            s'.card ≤ 3 ∧
            s₀ ⊆ s' ∧
            Ψ_cut (g p) ∈ simplexCarrier K_cut.n s' ∧
            ι_cut '' (simplexCarrier K_cut.n s') ⊆ g '' (triHull2D T') := by
      intro s₀ p₀ ⟨hs₀_ne, t₀, ht₀, hs₀_t₀⟩ hp₀_sq hgp₀
      let S_bad : Set (Finset (Fin K_cut.n)) :=
        {f | ¬ (s₀ ⊆ f) ∧ ∃ t ∈ K_cut.tets, f ⊆ tetFinset t}
      let F_miss : Set (Fin K.n → ℝ) := ⋃ f ∈ S_bad, ι_cut '' (simplexCarrier K_cut.n f)
      have hClosed_F : IsClosed F_miss :=
        Set.Finite.isClosed_biUnion S_bad.toFinite (fun f _ => hClosedImg f)
      have hNotIn_F : g p₀ ∉ F_miss := by
        intro hmem
        simp only [F_miss, Set.mem_iUnion] at hmem
        rcases hmem with ⟨f, ⟨hnot_sub, t_f, ht_f, hf_sub⟩, w, hw_f, hιw⟩
        have hb_carr : simpBarycenter K_cut.n s₀ ∈ K_cut.carrier :=
          ⟨t₀, ht₀, hBary_mem_simp s₀ (tetFinset t₀) hs₀_ne hs₀_t₀⟩
        have hw_carr : w ∈ K_cut.carrier :=
          ⟨t_f, ht_f, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (hf_sub hif))⟩
        have hw_eq : w = simpBarycenter K_cut.n s₀ := by
          calc w = Ψ_cut (ι_cut w) := (hLeft w hw_carr).symm
            _ = Ψ_cut (g p₀) := by rw [hιw]
            _ = Ψ_cut (ι_cut (simpBarycenter K_cut.n s₀)) := by rw [hgp₀]
            _ = simpBarycenter K_cut.n s₀ := hLeft _ hb_carr
        obtain ⟨x, hx_s₀, hx_not_f⟩ := Finset.not_subset.mp hnot_sub
        have hx0 : w x = 0 := hw_f.2.2 x hx_not_f
        rw [hw_eq] at hx0
        simp only [simpBarycenter, hx_s₀, ↓reduceIte] at hx0
        have hs₀_pos : (0 : ℝ) < (s₀.card : ℝ) := Nat.cast_pos.mpr hs₀_ne.card_pos
        linarith [div_pos zero_lt_one hs₀_pos]
      have hnhds : g ⁻¹' F_missᶜ ∈ nhdsWithin p₀ (closedSquare2 1) :=
        (hCont_g p₀ hp₀_sq).preimage_mem_nhdsWithin (hClosed_F.isOpen_compl.mem_nhds hNotIn_F)
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      refine ⟨δ, hδ_pos, ?_⟩
      intro T' hT' p hp_T' hdist
      have hp_sq : p ∈ closedSquare2 1 := hTriSubSq T' hT' hp_T'
      have hgp_not_F : g p ∉ F_miss := hBall ⟨hdist, hp_sq⟩
      let w_p : Fin K_cut.n → ℝ := Ψ_cut (g p)
      have hwp_carr : w_p ∈ K_cut.carrier := hMaps_Ψ (hMaps_g hp_sq)
      have hι_wp : ι_cut w_p = g p := hRight (g p) (hMaps_g hp_sq)
      obtain ⟨t_p, ht_p, hwp_tp⟩ := hwp_carr
      let s' : Finset (Fin K_cut.n) := (tetFinset t_p).filter (fun x => 0 < w_p x)
      have hwp_s' : w_p ∈ simplexCarrier K_cut.n s' := by
        refine ⟨hwp_tp.1, hwp_tp.2.1, ?_⟩
        intro i hi_not
        by_cases hi_tp : i ∈ tetFinset t_p
        · have hnp : ¬ (0 < w_p i) := fun hpos =>
            hi_not (Finset.mem_filter.mpr ⟨hi_tp, hpos⟩)
          linarith [hwp_tp.1 i]
        · exact hwp_tp.2.2 i hi_tp
      have hs'_ne : s'.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have h0 : ∀ i : Fin K_cut.n, w_p i = 0 := by
          intro i
          apply hwp_s'.2.2 i
          rw [hEmp]; simp
        have hsum1 : ∑ i : Fin K_cut.n, w_p i = 1 := hwp_s'.2.1
        simp only [h0, Finset.sum_const_zero] at hsum1
        norm_num at hsum1
      have hs'_simp : K_cut.isSimplexOf s' := ⟨hs'_ne, t_p, ht_p, Finset.filter_subset _ _⟩
      have hs₀_sub_s' : s₀ ⊆ s' := by
        by_contra hnsub
        have hs'_bad : s' ∈ S_bad := ⟨hnsub, t_p, ht_p, Finset.filter_subset _ _⟩
        have hmem_F : g p ∈ F_miss := by
          simp only [F_miss, Set.mem_iUnion]
          exact ⟨s', hs'_bad, w_p, hwp_s', hι_wp⟩
        exact hgp_not_F hmem_F
      have hx_s'_in : ∀ x ∈ s', ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T') := by
        intro x hx_s'
        have hx_filt := Finset.mem_filter.mp hx_s'
        exact hSuppSub t_p ht_p w_p hwp_tp T' hT' ⟨p, hp_T', hι_wp.symm⟩ x hx_filt.1 hx_filt.2
      have hSub_s' : ι_cut '' (simplexCarrier K_cut.n s') ⊆ g '' (triHull2D T') :=
        hSimpConv s' T' hT' hx_s'_in
      have hb_s' : simpBarycenter K_cut.n s' ∈ simplexCarrier K_cut.n s' :=
        hBary_mem_simp s' s' hs'_ne Set.Subset.rfl
      have hcard_le3 : s'.card ≤ 3 :=
        (hNoCard4 s' hs'_simp
          (Set.image_mono (hTriSubSq T' hT') (hSub_s' (Set.mem_image_of_mem _ hb_s')))).1
      exact ⟨s', hs'_simp, hcard_le3, hs₀_sub_s', hwp_s', hSub_s'⟩
    have hExtFrom2 : ∀ (s₂ : Finset (Fin K_cut.n)) (T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        T₂ ∈ tris → K_cut.isSimplexOf s₂ → s₂.card = 2 →
        ι_cut '' (simplexCarrier K_cut.n s₂) ⊆ g '' (triHull2D T₂) →
        ∃ (s₃ : Finset (Fin K_cut.n)) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          T ∈ tris ∧ K_cut.isSimplexOf s₃ ∧ s₃.card = 3 ∧ s₂ ⊆ s₃ ∧
          ι_cut '' (simplexCarrier K_cut.n s₃) ⊆ g '' (triHull2D T) := by
      intro s₂ T₂ hT₂ hs₂_simp hs₂_card hs₂_sub_T₂
      obtain ⟨x₀, x₁, hx01, hs₂_eq⟩ := Finset.card_eq_two.mp hs₂_card
      have he₀_s₂ : simpBarycenter K_cut.n {x₀} ∈ simplexCarrier K_cut.n s₂ :=
        hBary_mem_simp {x₀} s₂ (Finset.singleton_nonempty x₀)
          (by rw [hs₂_eq]; simp)
      have he₁_s₂ : simpBarycenter K_cut.n {x₁} ∈ simplexCarrier K_cut.n s₂ :=
        hBary_mem_simp {x₁} s₂ (Finset.singleton_nonempty x₁)
          (by rw [hs₂_eq]; simp)
      obtain ⟨q₀, hq₀, hg₀⟩ := hs₂_sub_T₂ (Set.mem_image_of_mem _ he₀_s₂)
      obtain ⟨q₁, hq₁, hg₁⟩ := hs₂_sub_T₂ (Set.mem_image_of_mem _ he₁_s₂)
      rcases hs₂_simp with ⟨hs₂_ne, t₂, ht₂, hs₂_t₂⟩
      have hs₂_simp' : K_cut.isSimplexOf s₂ := ⟨hs₂_ne, t₂, ht₂, hs₂_t₂⟩
      have hq_ne : q₀ ≠ q₁ := by
        intro hq_eq
        have hι_eq : ι_cut (simpBarycenter K_cut.n {x₀}) =
            ι_cut (simpBarycenter K_cut.n {x₁}) := by
          rw [← hg₀, hq_eq, hg₁]
        have he_eq : simpBarycenter K_cut.n {x₀} = simpBarycenter K_cut.n {x₁} := by
          calc simpBarycenter K_cut.n {x₀}
              = Ψ_cut (ι_cut (simpBarycenter K_cut.n {x₀})) :=
                (hLeft _ ⟨t₂, ht₂, hBary_mem_simp {x₀} _ (Finset.singleton_nonempty _)
                  (Finset.Subset.trans (by rw [hs₂_eq]; simp) hs₂_t₂)⟩).symm
            _ = Ψ_cut (ι_cut (simpBarycenter K_cut.n {x₁})) := by rw [hι_eq]
            _ = simpBarycenter K_cut.n {x₁} :=
                hLeft _ ⟨t₂, ht₂, hBary_mem_simp {x₁} _ (Finset.singleton_nonempty _)
                  (Finset.Subset.trans (by rw [hs₂_eq]; simp) hs₂_t₂)⟩
        have hval := congr_fun he_eq x₀
        simp only [hVertEval, ↓reduceIte, hx01] at hval
        norm_num at hval
      obtain ⟨A_T₂, hEq_T₂⟩ := hAff_g T₂ hT₂
      have hAff2 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
          (1 - θ) • q₀ + θ • q₁ ∈ triHull2D T₂ ∧
          g ((1 - θ) • q₀ + θ • q₁) =
            ι_cut ((1 - θ) • simpBarycenter K_cut.n {x₀} + θ • simpBarycenter K_cut.n {x₁}) := by
        intro θ hθ0 hθ1
        let p_θ := (1 - θ) • q₀ + θ • q₁
        have hp_T₂ : p_θ ∈ triHull2D T₂ :=
          (convex_convexHull ℝ ({T₂.1, T₂.2.1, T₂.2.2} : Set (ℝ × ℝ)))
            hq₀ hq₁ (by linarith) hθ0 (by ring)
        have hp_sub : p_θ -ᵥ q₀ = θ • (q₁ -ᵥ q₀) := by
          change p_θ - q₀ = θ • (q₁ - q₀)
          ext <;> dsimp [p_θ] <;> ring
        have hA_vsub : A_T₂ p_θ - A_T₂ q₀ = θ • (A_T₂ q₁ - A_T₂ q₀) := by
          change A_T₂ p_θ -ᵥ A_T₂ q₀ = θ • (A_T₂ q₁ -ᵥ A_T₂ q₀)
          rw [← AffineMap.linear_apply_vsub, hp_sub, map_smul, AffineMap.linear_apply_vsub]
        have hA_eq : A_T₂ p_θ = (1 - θ) • A_T₂ q₀ + θ • A_T₂ q₁ := by
          ext i
          have hi := congr_fun hA_vsub i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linarith
        refine ⟨hp_T₂, ?_⟩
        rw [hEq_T₂ hp_T₂, hA_eq, ← hEq_T₂ hq₀, ← hEq_T₂ hq₁, hg₀, hg₁,
          map_add, map_smul, map_smul]
      let p_mid := (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁
      have hmid_aff := hAff2 (1 / 2) (by norm_num) (by norm_num)
      have hmid_eq : (1 - (1 / 2 : ℝ)) • q₀ + (1 / 2 : ℝ) • q₁ = p_mid := by
        ext <;> dsimp [p_mid] <;> ring
      rw [hmid_eq] at hmid_aff
      have hbary_s₂ : (1 - (1 / 2 : ℝ)) • simpBarycenter K_cut.n {x₀} +
          (1 / 2 : ℝ) • simpBarycenter K_cut.n {x₁} = simpBarycenter K_cut.n s₂ := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval]
        change (1 - (1 / 2 : ℝ)) * (if i = x₀ then 1 else 0) +
            (1 / 2 : ℝ) * (if i = x₁ then 1 else 0) =
          if i ∈ s₂ then (1 : ℝ) / (s₂.card : ℝ) else 0
        rw [hs₂_card, hs₂_eq]
        by_cases hi0 : i = x₀
        · rw [hi0]; simp [hx01]; norm_num
        · by_cases hi1 : i = x₁
          · rw [hi1]; simp [hx01.symm]
          · simp [hi0, hi1]
      rw [hbary_s₂] at hmid_aff
      obtain ⟨δ, hδ_pos, hStep⟩ :=
        hLocStep s₂ p_mid hs₂_simp' (hTriSubSq T₂ hT₂ hmid_aff.1) hmid_aff.2
      obtain ⟨p₂, hp₂_T₂, hp₂_dist, hp₂_off⟩ :=
        (hTK.2.2.2.2 T₂ (hTri.1 T₂ hT₂)).2 q₀ hq₀ q₁ hq₁ hq_ne δ hδ_pos
      obtain ⟨s₃, hs₃_simp, hs₃_le3, hs₂_sub_s₃, hwp₂_s₃, hs₃_img⟩ :=
        hStep T₂ hT₂ p₂ hp₂_T₂ hp₂_dist
      have hs₃_ge2 : 2 ≤ s₃.card := by
        rw [← hs₂_card]; exact Finset.card_le_card hs₂_sub_s₃
      have hs₃_ne2 : s₃.card ≠ 2 := by
        intro hs₃_2
        have hs_eq : s₂ = s₃ :=
          (Finset.subset_iff_eq_of_card_le (by omega)).mp hs₂_sub_s₃
        rw [← hs_eq, hs₂_eq] at hwp₂_s₃
        let w₂ := Ψ_cut (g p₂)
        let θ := w₂ x₁
        have hθ0 : 0 ≤ θ := hwp₂_s₃.1 x₁
        have hsum2 : w₂ x₀ + w₂ x₁ = 1 := by
          have hs1 : ∑ i : Fin K_cut.n, w₂ i = 1 := hwp₂_s₃.2.1
          rw [← Finset.sum_subset (Finset.subset_univ ({x₀, x₁} : Finset (Fin K_cut.n)))
            (fun i _ hi => hwp₂_s₃.2.2 i hi),
            Finset.sum_pair hx01] at hs1
          exact hs1
        have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith [hwp₂_s₃.1 x₀]
        have hw₂_lin : w₂ =
            (1 - θ) • simpBarycenter K_cut.n {x₀} + θ • simpBarycenter K_cut.n {x₁} := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval]
          by_cases hi0 : i = x₀
          · subst hi0; simp only [↓reduceIte, hx01, mul_one, mul_zero, add_zero]
            dsimp [θ]; linarith
          · by_cases hi1 : i = x₁
            · subst hi1; simp [hi0, θ]
            · simp only [hi0, hi1, ↓reduceIte, mul_zero, add_zero]
              exact hwp₂_s₃.2.2 i (by simp [hi0, hi1])
        have hqθ := hAff2 θ hθ0 hθ1
        have hgp₂_eq : g p₂ = g ((1 - θ) • q₀ + θ • q₁) := by
          rw [hqθ.2, ← hw₂_lin]
          exact (hRight (g p₂) (hMaps_g (hTriSubSq T₂ hT₂ hp₂_T₂))).symm
        have hp₂_eq : p₂ = (1 - θ) • q₀ + θ • q₁ :=
          hInj_g (hTriSubSq T₂ hT₂ hp₂_T₂) (hTriSubSq T₂ hT₂ hqθ.1) hgp₂_eq
        exact hp₂_off θ hp₂_eq
      exact ⟨s₃, T₂, hT₂, hs₃_simp, by omega, hs₂_sub_s₃, hs₃_img⟩
    intro s hs_simp hBary_img
    obtain ⟨hs_le3, T₀, hT₀, hs_sub_T₀⟩ := hNoCard4 s hs_simp hBary_img
    refine ⟨hs_le3, ?_⟩
    have hs_ge1 : 1 ≤ s.card := hs_simp.1.card_pos
    interval_cases hcard : s.card
    · obtain ⟨x₀, hs_eq⟩ := Finset.card_eq_one.mp hcard
      rcases hBary_img with ⟨p₀, hp₀_sq, hgp₀⟩
      have hp₀_ex : ∃ T₁ ∈ tris, p₀ ∈ triHull2D T₁ := by
        rw [hTri.2.2] at hp₀_sq; exact hp₀_sq
      obtain ⟨T₁, hT₁, hp₀_T₁⟩ := hp₀_ex
      obtain ⟨δ, hδ_pos, hStep⟩ := hLocStep s p₀ hs_simp hp₀_sq hgp₀
      obtain ⟨p₁, hp₁_T₁, hp₁_dist, hp₁_ne⟩ :=
        (hTK.2.2.2.2 T₁ (hTri.1 T₁ hT₁)).1 p₀ hp₀_T₁ δ hδ_pos
      obtain ⟨s', hs'_simp, hs'_le3, hs_sub_s', hwp₁_s', hs'_img⟩ :=
        hStep T₁ hT₁ p₁ hp₁_T₁ hp₁_dist
      have hs'_ge1 : 1 ≤ s'.card := hs'_simp.1.card_pos
      have hs'_ne1 : s'.card ≠ 1 := by
        intro hs'_1
        have hs_eq' : s = s' :=
          (Finset.subset_iff_eq_of_card_le (by omega)).mp hs_sub_s'
        rw [← hs_eq', hs_eq] at hwp₁_s'
        rw [hs_eq] at hgp₀
        let w₁ := Ψ_cut (g p₁)
        have hw₁_eq : w₁ = simpBarycenter K_cut.n {x₀} := by
          ext i
          rw [hVertEval]
          by_cases hix : i = x₀
          · rw [hix]; simp only [↓reduceIte]
            have hs1 : ∑ j : Fin K_cut.n, w₁ j = 1 := hwp₁_s'.2.1
            rw [← Finset.sum_subset (Finset.subset_univ ({x₀} : Finset (Fin K_cut.n)))
              (fun j _ hj => hwp₁_s'.2.2 j hj), Finset.sum_singleton] at hs1
            exact hs1
          · simp only [hix, ↓reduceIte]
            exact hwp₁_s'.2.2 i (by simp [hix])
        have hgp_eq : g p₁ = g p₀ := by
          rw [hgp₀, ← hw₁_eq]
          exact (hRight (g p₁) (hMaps_g (hTriSubSq T₁ hT₁ hp₁_T₁))).symm
        exact hp₁_ne (hInj_g (hTriSubSq T₁ hT₁ hp₁_T₁) hp₀_sq hgp_eq)
      have hs'_cases : s'.card = 2 ∨ s'.card = 3 := by omega
      rcases hs'_cases with hs'2 | hs'3
      · obtain ⟨s₃, T, hT, hs₃_simp, hs₃_3, hs'_sub_s₃, hs₃_img⟩ :=
          hExtFrom2 s' T₁ hT₁ hs'_simp hs'2 hs'_img
        exact ⟨s₃, T, hT, hs₃_simp, hs₃_3, Finset.Subset.trans hs_sub_s' hs'_sub_s₃, hs₃_img⟩
      · exact ⟨s', T₁, hT₁, hs'_simp, hs'3, hs_sub_s', hs'_img⟩
    · exact hExtFrom2 s T₀ hT₀ hs_simp hcard hs_sub_T₀
    · exact ⟨s, T₀, hT₀, hs_simp, hcard, Finset.Subset.rfl, hs_sub_T₀⟩

  intro N_base M_carr M_bdry K hValid tris g hTri hCont_g hInj_g hMaps_g hAff_g hProp_g
  have hInjStar : ∀ v : Fin K.n, Set.InjOn (K.starGeom v) (K.closedStar v) :=
    fun v => (hValid.2.2.2.2.2.1 v).2
  let dot3 : R3 → R3 → ℝ := fun u v => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  let dot3Lin : R3 → (R3 →ₗ[ℝ] ℝ) := fun n_vec =>
    { toFun := fun y => dot3 n_vec y
      map_add' := fun x y => by dsimp only [dot3]; simp only [PiLp.add_apply]; ring
      map_smul' := fun r x => by
        dsimp only [dot3, RingHom.id_apply]; simp only [PiLp.smul_apply, smul_eq_mul]; ring }
  let starGeomLin : Fin K.n → ((Fin K.n → ℝ) →ₗ[ℝ] R3) := fun v =>
    { toFun := K.starGeom v
      map_add' := fun x y => by
        simp only [ZHLoopMan3.starGeom, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [ZHLoopMan3.starGeom, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  let mkStarPlane : Fin K.n → R3 → ℝ → (Fin K.n → ℝ) :=
    fun v n_vec c i => dot3 n_vec (K.starPos v i) - c
  let triPlanes : {T // T ∈ tris} → List (Fin K.n → ℝ) := fun x =>
    let T := x.1
    let t_T := Classical.choose (hAff_g x.1 x.2).2
    let v_T : Fin K.n := t_T.1
    let Y₀ := K.starGeom v_T (g T.1)
    let Y₁ := K.starGeom v_T (g T.2.1)
    let Y₂ := K.starGeom v_T (g T.2.2)
    let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
    let n₁ := crossR3 N (Y₁ - Y₀)
    let n₂ := crossR3 N (Y₂ - Y₁)
    let n₃ := crossR3 N (Y₀ - Y₂)
    [mkStarPlane v_T N (dot3 N Y₀),
     mkStarPlane v_T n₁ (dot3 n₁ Y₀),
     mkStarPlane v_T n₂ (dot3 n₂ Y₁),
     mkStarPlane v_T n₃ (dot3 n₃ Y₂)]
  let diskPlanes : List (Fin K.n → ℝ) := tris.attach.flatMap triPlanes
  refine ⟨diskPlanes, ?_⟩

  have hEvalStarPlane : ∀ (v : Fin K.n) (n_vec : R3) (c : ℝ) (z : Fin K.n → ℝ),
      ∑ i : Fin K.n, z i = 1 →
      ∑ i : Fin K.n, (mkStarPlane v n_vec c i) * z i = dot3 n_vec (K.starGeom v z) - c := by
    intro v n_vec c z hz1
    have hlin : dot3 n_vec (K.starGeom v z) = ∑ i : Fin K.n, z i * dot3 n_vec (K.starPos v i) := by
      change dot3Lin n_vec (∑ i : Fin K.n, (z i) • K.starPos v i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    calc ∑ i : Fin K.n, (mkStarPlane v n_vec c i) * z i
        = ∑ i : Fin K.n, (dot3 n_vec (K.starPos v i) * z i - c * z i) := by
            refine Finset.sum_congr rfl fun i _ => by dsimp only [mkStarPlane]; ring
      _ = (∑ i : Fin K.n, z i * dot3 n_vec (K.starPos v i)) - c * (∑ i : Fin K.n, z i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = dot3 n_vec (K.starGeom v z) - c := by
            rw [← hlin, hz1, mul_one]

  have hAff3 : ∀ (F : (ℝ × ℝ) →ᵃ[ℝ] R3) (q₀ q₁ q₂ : ℝ × ℝ) (α β γ : ℝ),
      α + β + γ = 1 →
      F (α • q₀ + β • q₁ + γ • q₂) = α • F q₀ + β • F q₁ + γ • F q₂ := by
    intro F q₀ q₁ q₂ α β γ hsum
    let p := α • q₀ + β • q₁ + γ • q₂
    have hα_eq : α = 1 - β - γ := by linarith
    have hp_sub : p -ᵥ q₀ = β • (q₁ -ᵥ q₀) + γ • (q₂ -ᵥ q₀) := by
      change p - q₀ = β • (q₁ - q₀) + γ • (q₂ - q₀)
      ext <;> dsimp [p] <;> rw [hα_eq] <;> ring
    have hF_vsub : F p - F q₀ = β • (F q₁ - F q₀) + γ • (F q₂ - F q₀) := by
      change F p -ᵥ F q₀ = β • (F q₁ -ᵥ F q₀) + γ • (F q₂ -ᵥ F q₀)
      rw [← AffineMap.linear_apply_vsub, hp_sub, map_add, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
    ext k
    change (F p) k = α * (F q₀) k + β * (F q₁) k + γ * (F q₂) k
    have hk := congr_arg (fun v : R3 => v k) hF_vsub
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk
    linear_combination hk - (F q₀) k * hα_eq

  have hDotAff2 : ∀ (n_vec U₁ U₂ : R3) (c a b : ℝ),
      a + b = 1 →
      dot3 n_vec (a • U₁ + b • U₂) - c =
        a * (dot3 n_vec U₁ - c) + b * (dot3 n_vec U₂ - c) := by
    intro n_vec U₁ U₂ c a b hab
    have ha : a = 1 - b := by linarith
    dsimp only [dot3]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [ha]; ring

  have hLagrange : ∀ d₁ d₂ : R3,
      dot3 (crossR3 d₁ d₂) (crossR3 d₁ d₂) =
        dot3 d₁ d₁ * dot3 d₂ d₂ - (dot3 d₁ d₂) ^ 2 := by
    intro d₁ d₂
    dsimp only [dot3, crossR3, BraidClosure.mkR3]
    dsimp; ring

  have hVertIdentities : ∀ Y₀ Y₁ Y₂ : R3,
      let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
      let D_N := dot3 N N
      let n₁ := crossR3 N (Y₁ - Y₀)
      let n₂ := crossR3 N (Y₂ - Y₁)
      let n₃ := crossR3 N (Y₀ - Y₂)
      (dot3 N Y₀ - dot3 N Y₀ = 0 ∧
       dot3 n₁ Y₀ - dot3 n₁ Y₀ = 0 ∧
       dot3 n₂ Y₀ - dot3 n₂ Y₁ = D_N ∧
       dot3 n₃ Y₀ - dot3 n₃ Y₂ = 0) ∧
      (dot3 N Y₁ - dot3 N Y₀ = 0 ∧
       dot3 n₁ Y₁ - dot3 n₁ Y₀ = 0 ∧
       dot3 n₂ Y₁ - dot3 n₂ Y₁ = 0 ∧
       dot3 n₃ Y₁ - dot3 n₃ Y₂ = D_N) ∧
      (dot3 N Y₂ - dot3 N Y₀ = 0 ∧
       dot3 n₁ Y₂ - dot3 n₁ Y₀ = D_N ∧
       dot3 n₂ Y₂ - dot3 n₂ Y₁ = 0 ∧
       dot3 n₃ Y₂ - dot3 n₃ Y₂ = 0) := by
    intro Y₀ Y₁ Y₂ N D_N n₁ n₂ n₃
    refine ⟨⟨sub_self _, sub_self _, ?_, ?_⟩,
            ⟨?_, ?_, sub_self _, ?_⟩,
            ⟨?_, ?_, ?_, sub_self _⟩⟩ <;>
      · dsimp only [D_N, n₁, n₂, n₃, N, dot3, crossR3, BraidClosure.mkR3]
        simp only [PiLp.sub_apply]
        dsimp; ring

  have hCramerIdentities : ∀ Y₀ Y₁ Y₂ Y : R3,
      let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
      let D_N := dot3 N N
      let n₁ := crossR3 N (Y₁ - Y₀)
      let n₂ := crossR3 N (Y₂ - Y₁)
      let n₃ := crossR3 N (Y₀ - Y₂)
      let L₀ := dot3 N Y - dot3 N Y₀
      let L₁ := dot3 n₁ Y - dot3 n₁ Y₀
      let L₂ := dot3 n₂ Y - dot3 n₂ Y₁
      let L₃ := dot3 n₃ Y - dot3 n₃ Y₂
      L₂ + L₃ + L₁ = D_N ∧
      L₂ • Y₀ + L₃ • Y₁ + L₁ • Y₂ + L₀ • N = D_N • Y := by
    intro Y₀ Y₁ Y₂ Y N D_N n₁ n₂ n₃ L₀ L₁ L₂ L₃
    refine ⟨?_, ?_⟩
    · dsimp only [L₁, L₂, L₃, D_N, n₁, n₂, n₃, N, dot3, crossR3, BraidClosure.mkR3]
      simp only [PiLp.sub_apply]
      dsimp; ring
    · ext k
      fin_cases k <;>
        dsimp [L₀, L₁, L₂, L₃, D_N, n₁, n₂, n₃, N, dot3, crossR3, BraidClosure.mkR3] <;>
        ring

  have hTriChar : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ tris),
      let t_T := Classical.choose (hAff_g T hT).2
      let v_T : Fin K.n := t_T.1
      let Y₀ := K.starGeom v_T (g T.1)
      let Y₁ := K.starGeom v_T (g T.2.1)
      let Y₂ := K.starGeom v_T (g T.2.2)
      let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
      let n₁ := crossR3 N (Y₁ - Y₀)
      let n₂ := crossR3 N (Y₂ - Y₁)
      let n₃ := crossR3 N (Y₀ - Y₂)
      (∀ p ∈ triHull2D T,
        dot3 N (K.starGeom v_T (g p)) - dot3 N Y₀ = 0 ∧
        0 ≤ dot3 n₁ (K.starGeom v_T (g p)) - dot3 n₁ Y₀ ∧
        0 ≤ dot3 n₂ (K.starGeom v_T (g p)) - dot3 n₂ Y₁ ∧
        0 ≤ dot3 n₃ (K.starGeom v_T (g p)) - dot3 n₃ Y₂) ∧
      (∀ Y : R3,
        dot3 N Y - dot3 N Y₀ = 0 →
        0 ≤ dot3 n₁ Y - dot3 n₁ Y₀ →
        0 ≤ dot3 n₂ Y - dot3 n₂ Y₁ →
        0 ≤ dot3 n₃ Y - dot3 n₃ Y₂ →
        ∃ p ∈ triHull2D T, K.starGeom v_T (g p) = Y) := by
    intro T hT
    let t_T := Classical.choose (hAff_g T hT).2
    obtain ⟨ht_T, hSub_tT⟩ := Classical.choose_spec (hAff_g T hT).2
    let v_T : Fin K.n := t_T.1
    obtain ⟨A_T, hEq_A⟩ := (hAff_g T hT).1
    let p₀ := T.1
    let p₁ := T.2.1
    let p₂ := T.2.2
    have hT_eta : T = (p₀, p₁, p₂) := rfl
    dsimp only
    change
      let Y₀ := K.starGeom v_T (g p₀)
      let Y₁ := K.starGeom v_T (g p₁)
      let Y₂ := K.starGeom v_T (g p₂)
      let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
      let n₁ := crossR3 N (Y₁ - Y₀)
      let n₂ := crossR3 N (Y₂ - Y₁)
      let n₃ := crossR3 N (Y₀ - Y₂)
      (∀ p ∈ triHull2D (p₀, p₁, p₂),
        dot3 N (K.starGeom v_T (g p)) - dot3 N Y₀ = 0 ∧
        0 ≤ dot3 n₁ (K.starGeom v_T (g p)) - dot3 n₁ Y₀ ∧
        0 ≤ dot3 n₂ (K.starGeom v_T (g p)) - dot3 n₂ Y₁ ∧
        0 ≤ dot3 n₃ (K.starGeom v_T (g p)) - dot3 n₃ Y₂) ∧
      (∀ Y : R3,
        dot3 N Y - dot3 N Y₀ = 0 →
        0 ≤ dot3 n₁ Y - dot3 n₁ Y₀ →
        0 ≤ dot3 n₂ Y - dot3 n₂ Y₁ →
        0 ≤ dot3 n₃ Y - dot3 n₃ Y₂ →
        ∃ p ∈ triHull2D (p₀, p₁, p₂), K.starGeom v_T (g p) = Y)
    dsimp only
    let Y₀ := K.starGeom v_T (g p₀)
    let Y₁ := K.starGeom v_T (g p₁)
    let Y₂ := K.starGeom v_T (g p₂)
    let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
    let D_N := dot3 N N
    let n₁ := crossR3 N (Y₁ - Y₀)
    let n₂ := crossR3 N (Y₂ - Y₁)
    let n₃ := crossR3 N (Y₀ - Y₂)
    let F_T : (ℝ × ℝ) →ᵃ[ℝ] R3 := (starGeomLin v_T).toAffineMap.comp A_T
    have hFT_eq : ∀ q ∈ triHull2D (p₀, p₁, p₂), F_T q = K.starGeom v_T (g q) := by
      intro q hq
      change K.starGeom v_T (A_T q) = K.starGeom v_T (g q)
      rw [hEq_A hq]
    have hp₀_mem : p₀ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hp₁_mem : p₁ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hp₂_mem : p₂ ∈ triHull2D (p₀, p₁, p₂) :=
      subset_convexHull ℝ ({p₀, p₁, p₂} : Set (ℝ × ℝ)) (by simp)
    have hFT_p₀ : F_T p₀ = Y₀ := hFT_eq p₀ hp₀_mem
    have hFT_p₁ : F_T p₁ = Y₁ := hFT_eq p₁ hp₁_mem
    have hFT_p₂ : F_T p₂ = Y₂ := hFT_eq p₂ hp₂_mem
    have hInj_FT : Set.InjOn F_T (triHull2D (p₀, p₁, p₂)) := by
      intro q₁ hq₁ q₂ hq₂ hFeq
      have hq₁_sq : q₁ ∈ closedSquare2 1 := by rw [hTri.2.2]; exact ⟨T, hT, hq₁⟩
      have hq₂_sq : q₂ ∈ closedSquare2 1 := by rw [hTri.2.2]; exact ⟨T, hT, hq₂⟩
      have hg₁_star : g q₁ ∈ K.closedStar v_T :=
        ⟨t_T, ht_T, by simp [tetFinset, v_T], hSub_tT (Set.mem_image_of_mem g hq₁)⟩
      have hg₂_star : g q₂ ∈ K.closedStar v_T :=
        ⟨t_T, ht_T, by simp [tetFinset, v_T], hSub_tT (Set.mem_image_of_mem g hq₂)⟩
      have hgeom_eq : K.starGeom v_T (g q₁) = K.starGeom v_T (g q₂) := by
        rw [← hFT_eq q₁ hq₁, hFeq, hFT_eq q₂ hq₂]
      exact hInj_g hq₁_sq hq₂_sq (hInjStar v_T hg₁_star hg₂_star hgeom_eq)
    have hDN_nonneg : 0 ≤ D_N := by dsimp only [D_N, dot3]; nlinarith
    have hDN_pos : 0 < D_N := by
      by_contra hnot
      have hDN_zero : D_N = 0 := le_antisymm (not_lt.mp hnot) hDN_nonneg
      let d₁ : R3 := Y₁ - Y₀
      let d₂ : R3 := Y₂ - Y₀
      have hLag0 : dot3 d₁ d₁ * dot3 d₂ d₂ - (dot3 d₁ d₂) ^ 2 = 0 := by
        rw [← hLagrange d₁ d₂]; exact hDN_zero
      by_cases hd₁0 : dot3 d₁ d₁ = 0
      · have hd₁_expand : d₁ 0 * d₁ 0 + d₁ 1 * d₁ 1 + d₁ 2 * d₁ 2 = 0 := hd₁0
        have hd₁_0 : d₁ 0 = 0 := by nlinarith
        have hd₁_1 : d₁ 1 = 0 := by nlinarith
        have hd₁_2 : d₁ 2 = 0 := by nlinarith
        have hY10 : Y₁ = Y₀ := by
          ext k; fin_cases k
          · change Y₁ 0 = Y₀ 0; simp only [d₁, PiLp.sub_apply] at hd₁_0; linarith
          · change Y₁ 1 = Y₀ 1; simp only [d₁, PiLp.sub_apply] at hd₁_1; linarith
          · change Y₁ 2 = Y₀ 2; simp only [d₁, PiLp.sub_apply] at hd₁_2; linarith
        have hp10 : p₁ = p₀ := by
          apply hInj_FT hp₁_mem hp₀_mem; rw [hFT_p₁, hFT_p₀, hY10]
        have hdet_pos := hTri.1 T hT
        rw [hT_eta] at hdet_pos
        dsimp only at hdet_pos
        rw [hp10, sub_self] at hdet_pos
        simp [det2D] at hdet_pos
      · have hc₂_nonneg : 0 ≤ dot3 d₁ d₁ := by dsimp only [dot3]; nlinarith
        have hc₂_pos : 0 < dot3 d₁ d₁ := lt_of_le_of_ne hc₂_nonneg (Ne.symm hd₁0)
        let c₂ : ℝ := dot3 d₁ d₁
        let c₁ : ℝ := dot3 d₁ d₂
        let w_col : R3 := c₂ • d₂ - c₁ • d₁
        have hw_dot : dot3 w_col w_col = 0 := by
          calc dot3 w_col w_col
              = c₂ * (dot3 d₁ d₁ * dot3 d₂ d₂ - (dot3 d₁ d₂) ^ 2) := by
                  dsimp only [w_col, c₁, c₂, dot3]
                  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            _ = 0 := by rw [hLag0, mul_zero]
        have hw_expand : w_col 0 * w_col 0 + w_col 1 * w_col 1 + w_col 2 * w_col 2 = 0 := hw_dot
        have hw_0 : w_col 0 = 0 := by nlinarith
        have hw_1 : w_col 1 = 0 := by nlinarith
        have hw_2 : w_col 2 = 0 := by nlinarith
        have hw_coord : ∀ k : Fin 3, c₂ * (Y₂ k - Y₀ k) - c₁ * (Y₁ k - Y₀ k) = 0 := by
          intro k; fin_cases k
          · change c₂ * (Y₂ 0 - Y₀ 0) - c₁ * (Y₁ 0 - Y₀ 0) = 0
            simpa only [w_col, d₁, d₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hw_0
          · change c₂ * (Y₂ 1 - Y₀ 1) - c₁ * (Y₁ 1 - Y₀ 1) = 0
            simpa only [w_col, d₁, d₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hw_1
          · change c₂ * (Y₂ 2 - Y₀ 2) - c₁ * (Y₁ 2 - Y₀ 2) = 0
            simpa only [w_col, d₁, d₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hw_2
        let M_c : ℝ := |c₁| + c₂ + 1
        have hMc_pos : 0 < M_c := by dsimp only [M_c]; linarith [abs_nonneg c₁]
        have hMc_ne : M_c ≠ 0 := ne_of_gt hMc_pos
        let δ : ℝ := 1 / (6 * M_c)
        have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
        have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        have hδMc : δ * M_c = 1 / 6 := by dsimp only [δ]; field_simp [hMc_ne]
        let α₁ : ℝ := 1 / 3 + δ * (c₁ - c₂)
        let β₁ : ℝ := 1 / 3 - δ * c₁
        let γ₁ : ℝ := 1 / 3 + δ * c₂
        have hα₁_nonneg : 0 ≤ α₁ := by
          have hlo : -M_c ≤ c₁ - c₂ := by dsimp only [M_c]; linarith [neg_abs_le c₁]
          have hmul : δ * (-M_c) ≤ δ * (c₁ - c₂) := mul_le_mul_of_nonneg_left hlo hδ_nonneg
          dsimp only [α₁]; linarith
        have hβ₁_nonneg : 0 ≤ β₁ := by
          have hhi : c₁ ≤ M_c := by dsimp only [M_c]; linarith [le_abs_self c₁]
          have hmul : δ * c₁ ≤ δ * M_c := mul_le_mul_of_nonneg_left hhi hδ_nonneg
          dsimp only [β₁]; linarith
        have hγ₁_nonneg : 0 ≤ γ₁ := by dsimp only [γ₁]; nlinarith
        have hsum₁ : α₁ + β₁ + γ₁ = 1 := by dsimp only [α₁, β₁, γ₁]; ring
        let q₁ : ℝ × ℝ := α₁ • p₀ + β₁ • p₁ + γ₁ • p₂
        let q₂ : ℝ × ℝ := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
        have hq₁_mem : q₁ ∈ triHull2D (p₀, p₁, p₂) :=
          (hTK.1 p₀ p₁ p₂ q₁).mpr ⟨α₁, β₁, γ₁, hα₁_nonneg, hβ₁_nonneg, hγ₁_nonneg, hsum₁, rfl⟩
        have hq₂_mem : q₂ ∈ triHull2D (p₀, p₁, p₂) :=
          (hTK.1 p₀ p₁ p₂ q₂).mpr
            ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
        have hFT_q₁₂ : F_T q₁ = F_T q₂ := by
          rw [hAff3 F_T p₀ p₁ p₂ α₁ β₁ γ₁ hsum₁,
              hAff3 F_T p₀ p₁ p₂ (1 / 3) (1 / 3) (1 / 3) (by norm_num),
              hFT_p₀, hFT_p₁, hFT_p₂]
          ext k
          have hwk := hw_coord k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [α₁, β₁, γ₁]
          linear_combination δ * hwk
        have hq_eq : q₁ = q₂ := hInj_FT hq₁_mem hq₂_mem hFT_q₁₂
        have hq_fst : δ * (c₂ * (p₂.1 - p₀.1) - c₁ * (p₁.1 - p₀.1)) = 0 := by
          have h1 := congr_arg Prod.fst hq_eq
          dsimp only [q₁, q₂, α₁, β₁, γ₁] at h1
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1; linarith
        have hq_snd : δ * (c₂ * (p₂.2 - p₀.2) - c₁ * (p₁.2 - p₀.2)) = 0 := by
          have h2 := congr_arg Prod.snd hq_eq
          dsimp only [q₁, q₂, α₁, β₁, γ₁] at h2
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2; linarith
        have hp1_rel : c₂ * (p₂.1 - p₀.1) = c₁ * (p₁.1 - p₀.1) := by
          rcases mul_eq_zero.mp hq_fst with hδ0 | hrel; exact absurd hδ0 hδ_ne; linarith
        have hp2_rel : c₂ * (p₂.2 - p₀.2) = c₁ * (p₁.2 - p₀.2) := by
          rcases mul_eq_zero.mp hq_snd with hδ0 | hrel; exact absurd hδ0 hδ_ne; linarith
        have hdet0 : c₂ * det2D (p₁ - p₀) (p₂ - p₀) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          linear_combination (p₁.1 - p₀.1) * hp2_rel - (p₁.2 - p₀.2) * hp1_rel
        have hdet_pos : 0 < c₂ * det2D (p₁ - p₀) (p₂ - p₀) :=
          mul_pos hc₂_pos (hTri.1 T hT)
        linarith
    have hDN_ne : D_N ≠ 0 := ne_of_gt hDN_pos
    obtain ⟨hV₀, hV₁, hV₂⟩ := hVertIdentities Y₀ Y₁ Y₂
    refine ⟨?_, ?_⟩
    · let C_T : Set (ℝ × ℝ) :=
        {q : ℝ × ℝ |
          dot3 N (F_T q) - dot3 N Y₀ = 0 ∧
          0 ≤ dot3 n₁ (F_T q) - dot3 n₁ Y₀ ∧
          0 ≤ dot3 n₂ (F_T q) - dot3 n₂ Y₁ ∧
          0 ≤ dot3 n₃ (F_T q) - dot3 n₃ Y₂}
      have hSub3 : ({p₀, p₁, p₂} : Set (ℝ × ℝ)) ⊆ C_T := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · simp only [C_T, Set.mem_ofPred_eq]; rw [hFT_p₀]
          exact ⟨hV₀.1, le_of_eq hV₀.2.1.symm, hV₀.2.2.1.symm ▸ hDN_nonneg, le_of_eq hV₀.2.2.2.symm⟩
        · simp only [C_T, Set.mem_ofPred_eq]; rw [hFT_p₁]
          exact ⟨hV₁.1, le_of_eq hV₁.2.1.symm, le_of_eq hV₁.2.2.1.symm, hV₁.2.2.2.symm ▸ hDN_nonneg⟩
        · simp only [C_T, Set.mem_ofPred_eq]; rw [hFT_p₂]
          exact ⟨hV₂.1, hV₂.2.1.symm ▸ hDN_nonneg, le_of_eq hV₂.2.2.1.symm, le_of_eq hV₂.2.2.2.symm⟩
      have hConv_CT : Convex ℝ C_T := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        have hFT_ab : F_T (a • q₁ + b • q₂) = a • F_T q₁ + b • F_T q₂ := by
          have h3 := hAff3 F_T q₁ q₂ q₂ a b 0 (by linarith)
          simpa only [zero_smul, add_zero] using h3
        simp only [C_T, Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
        rw [hFT_ab,
            hDotAff2 N (F_T q₁) (F_T q₂) (dot3 N Y₀) a b hab,
            hDotAff2 n₁ (F_T q₁) (F_T q₂) (dot3 n₁ Y₀) a b hab,
            hDotAff2 n₂ (F_T q₁) (F_T q₂) (dot3 n₂ Y₁) a b hab,
            hDotAff2 n₃ (F_T q₁) (F_T q₂) (dot3 n₃ Y₂) a b hab]
        exact ⟨by rw [hq₁.1, hq₂.1]; ring,
               add_nonneg (mul_nonneg ha hq₁.2.1) (mul_nonneg hb hq₂.2.1),
               add_nonneg (mul_nonneg ha hq₁.2.2.1) (mul_nonneg hb hq₂.2.2.1),
               add_nonneg (mul_nonneg ha hq₁.2.2.2) (mul_nonneg hb hq₂.2.2.2)⟩
      have hHullSub : triHull2D (p₀, p₁, p₂) ⊆ C_T := convexHull_min hSub3 hConv_CT
      intro p hp
      have hpC := hHullSub hp
      simp only [C_T, Set.mem_ofPred_eq] at hpC
      rwa [hFT_eq p hp] at hpC
    · intro Y hL₀ hL₁ hL₂ hL₃
      obtain ⟨hSumL, hRecY⟩ := hCramerIdentities Y₀ Y₁ Y₂ Y
      let α : ℝ := (dot3 n₂ Y - dot3 n₂ Y₁) / D_N
      let β : ℝ := (dot3 n₃ Y - dot3 n₃ Y₂) / D_N
      let γ : ℝ := (dot3 n₁ Y - dot3 n₁ Y₀) / D_N
      have hα0 : 0 ≤ α := div_nonneg hL₂ hDN_nonneg
      have hβ0 : 0 ≤ β := div_nonneg hL₃ hDN_nonneg
      have hγ0 : 0 ≤ γ := div_nonneg hL₁ hDN_nonneg
      have hsum_αβγ : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        rw [← add_div, ← add_div, hSumL, div_self hDN_ne]
      let p_Y : ℝ × ℝ := α • p₀ + β • p₁ + γ • p₂
      have hpY_mem : p_Y ∈ triHull2D (p₀, p₁, p₂) :=
        (hTK.1 p₀ p₁ p₂ p_Y).mpr ⟨α, β, γ, hα0, hβ0, hγ0, hsum_αβγ, rfl⟩
      refine ⟨p_Y, hpY_mem, ?_⟩
      rw [← hFT_eq p_Y hpY_mem]
      dsimp only [p_Y]
      rw [hAff3 F_T p₀ p₁ p₂ α β γ hsum_αβγ, hFT_p₀, hFT_p₁, hFT_p₂]
      ext k
      have hk := congr_arg (fun v : R3 => v k) hRecY
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      rw [hL₀, zero_mul, add_zero] at hk
      dsimp only [α, β, γ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div, hk, mul_div_cancel_left₀ _ hDN_ne]

  intro M_grid hM_grid K_cut ι_cut Ψ_cut hRef_cut hSign_cut
    K₁ sdSimplex ι_sd Ψ_sd hRef_sd hFlag_sd
  dsimp only
  let ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := ι_cut.comp ι_sd
  rcases hRef_cut with
    ⟨_, hMaps_ιcut, hMaps_Ψcut, hLeft_cut, hRight_cut, _, _, hBdry_cut⟩
  rcases hRef_sd with
    ⟨hValid₁, hMaps_ιsd, hMaps_Ψsd, hLeft_sd, hRight_sd, _, hSimp_sd, hBdry_sd⟩
  have hCard4_1 : ∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4 := hValid₁.2.2.1
  have hVert_tet_1 : ∀ v : Fin K₁.n, ∃ t₁ ∈ K₁.tets, v ∈ tetFinset t₁ := hValid₁.2.2.2.1
  have hFlag_sd' : IsBarycentricFlagSubdiv (zhToDummyCombMan K_cut) (zhToDummyCombMan K₁)
      sdSimplex ι_sd := hFlag_sd
  rcases hFlag_sd with ⟨_, hSimp_sd_u, _, hBary_sd, _⟩

  have hVertEval : ∀ (n : ℕ) (u i : Fin n),
      simpBarycenter n {u} i = if i = u then 1 else 0 :=
    fun n u i => by simp [simpBarycenter]

  have hBary_mem_simp : ∀ (n : ℕ) (s f : Finset (Fin n)),
      s.Nonempty → s ⊆ f → simpBarycenter n s ∈ simplexCarrier n f := by
    intro n s f hs_ne hs_sub
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    refine ⟨?_, ?_, ?_⟩
    · intro i; simp only [simpBarycenter]; split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hs_pos)
      · exact le_rfl
    · simp only [simpBarycenter]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [hi])]
      have hcongr : ∑ x ∈ s, (if x ∈ s then (1 : ℝ) / (s.card : ℝ) else 0) =
          ∑ _x ∈ s, (1 : ℝ) / (s.card : ℝ) :=
        Finset.sum_congr rfl (fun x hx => by simp [hx])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hs_pos)]
    · intro i hi_not
      have hi_not_s : i ∉ s := fun hi_s => hi_not (hs_sub hi_s)
      simp [simpBarycenter, hi_not_s]

  have hExpandSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {w : Fin n → ℝ},
      w ∈ simplexCarrier n s →
      (∑ x ∈ s, w x = 1) ∧ w = ∑ x ∈ s, w x • simpBarycenter n {x} := by
    intro n s w hw
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw.2.2 i hi), hw.2.1]
    · ext u
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, hVertEval]
      by_cases hu : u ∈ s
      · rw [Finset.sum_eq_single u]
        · simp
        · intro x _ hxu; simp [Ne.symm hxu]
        · intro hu_not; exact absurd hu hu_not
      · rw [hw.2.2 u hu, eq_comm]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hux : u ≠ x := fun h => hu (h ▸ hx)
        simp [hux]

  let evalCut : (Fin K.n → ℝ) → ((Fin K_cut.n → ℝ) →ₗ[ℝ] ℝ) := fun α =>
    { toFun := fun w' => ∑ i : Fin K.n, α i * (ι_cut w' i)
      map_add' := fun u v => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }

  have hSignProp : ∀ {t_cut : Fin K_cut.n × Fin K_cut.n × Fin K_cut.n × Fin K_cut.n}
      (ht_cut : t_cut ∈ K_cut.tets)
      {w : Fin K_cut.n → ℝ} (hw : w ∈ simplexCarrier K_cut.n (tetFinset t_cut))
      {x : Fin K_cut.n} (hx : x ∈ tetFinset t_cut) (hwx_pos : 0 < w x)
      {α : Fin K.n → ℝ} (hα : α ∈ diskPlanes),
      (evalCut α w = 0 → evalCut α (simpBarycenter K_cut.n {x}) = 0) ∧
      (0 ≤ evalCut α w → 0 ≤ evalCut α (simpBarycenter K_cut.n {x})) := by
    intro t_cut ht_cut w hw x hx hwx_pos α hα
    have hα_all : α ∈ diskPlanes ++ gridPlanes K.n M_grid := List.mem_append_left _ hα
    have hx_mem : simpBarycenter K_cut.n {x} ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hBary_mem_simp K_cut.n {x} (tetFinset t_cut)
        (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hx)
    obtain ⟨_, hw_exp⟩ := hExpandSimp hw
    have hEvalExp : evalCut α w =
        ∑ y ∈ tetFinset t_cut, w y * evalCut α (simpBarycenter K_cut.n {y}) := by
      conv_lhs => rw [hw_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, smul_eq_mul]
    have hZeroImp : evalCut α w = 0 → evalCut α (simpBarycenter K_cut.n {x}) = 0 := by
      intro hw0
      rcases hSign_cut α hα_all t_cut ht_cut with hLe0 | hGe0
      · have hNegSum : ∑ y ∈ tetFinset t_cut,
            w y * (-evalCut α (simpBarycenter K_cut.n {y})) = 0 := by
          have h1 : ∑ y ∈ tetFinset t_cut,
              w y * (-evalCut α (simpBarycenter K_cut.n {y})) = -evalCut α w := by
            rw [hEvalExp, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          rw [h1, hw0, neg_zero]
        have hNonneg : ∀ y ∈ tetFinset t_cut,
            0 ≤ w y * (-evalCut α (simpBarycenter K_cut.n {y})) := by
          intro y hy
          have hey := hLe0 (simpBarycenter K_cut.n {y})
            (hBary_mem_simp K_cut.n {y} (tetFinset t_cut)
              (Finset.singleton_nonempty y) (Finset.singleton_subset_iff.mpr hy))
          exact mul_nonneg (hw.1 y) (neg_nonneg.mpr hey)
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hNegSum x hx
        rcases mul_eq_zero.mp hx0 with hwx0 | hex0 <;> linarith
      · have hPosSum : ∑ y ∈ tetFinset t_cut,
            w y * evalCut α (simpBarycenter K_cut.n {y}) = 0 := by
          rw [← hEvalExp, hw0]
        have hNonneg : ∀ y ∈ tetFinset t_cut,
            0 ≤ w y * evalCut α (simpBarycenter K_cut.n {y}) := by
          intro y hy
          exact mul_nonneg (hw.1 y)
            (hGe0 (simpBarycenter K_cut.n {y})
              (hBary_mem_simp K_cut.n {y} (tetFinset t_cut)
                (Finset.singleton_nonempty y) (Finset.singleton_subset_iff.mpr hy)))
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hPosSum x hx
        rcases mul_eq_zero.mp hx0 with hwx0 | hex0
        · linarith
        · exact hex0
    refine ⟨hZeroImp, ?_⟩
    intro hw_nonneg
    rcases hSign_cut α hα_all t_cut ht_cut with hLe0 | hGe0
    · exact le_of_eq (hZeroImp (le_antisymm (hLe0 w hw) hw_nonneg)).symm
    · exact hGe0 (simpBarycenter K_cut.n {x}) hx_mem

  have hSuppSub : ∀ t_cut ∈ K_cut.tets,
      ∀ w ∈ simplexCarrier K_cut.n (tetFinset t_cut),
      ∀ T ∈ tris,
        ι_cut w ∈ g '' (triHull2D T) →
        ∀ x ∈ tetFinset t_cut, 0 < w x →
          ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T) := by
    intro t_cut ht_cut w hw T hT hιw_in x hx hwx_pos
    rcases hιw_in with ⟨p, hp_T, hgp⟩
    let t_T := Classical.choose (hAff_g T hT).2
    obtain ⟨ht_T, hSub_tT⟩ := Classical.choose_spec (hAff_g T hT).2
    let v_T : Fin K.n := t_T.1
    let z : Fin K.n → ℝ := ι_cut w
    let z_x : Fin K.n → ℝ := ι_cut (simpBarycenter K_cut.n {x})
    have hz_tT : z ∈ simplexCarrier K.n (tetFinset t_T) := by
      change ι_cut w ∈ simplexCarrier K.n (tetFinset t_T)
      rw [← hgp]
      exact hSub_tT (Set.mem_image_of_mem g hp_T)
    have hey_carr : ∀ y ∈ tetFinset t_cut,
        ι_cut (simpBarycenter K_cut.n {y}) ∈ K.carrier := by
      intro y hy
      exact hMaps_ιcut ⟨t_cut, ht_cut,
        hBary_mem_simp K_cut.n {y} (tetFinset t_cut)
          (Finset.singleton_nonempty y) (Finset.singleton_subset_iff.mpr hy)⟩
    obtain ⟨_, _, hzx_simp_some⟩ := hey_carr x hx
    obtain ⟨_, hw_exp⟩ := hExpandSimp hw
    have hz_exp : ∀ j : Fin K.n,
        z j = ∑ y ∈ tetFinset t_cut, w y * (ι_cut (simpBarycenter K_cut.n {y}) j) := by
      intro j
      change (ι_cut w) j = _
      conv_lhs => rw [hw_exp]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hzx_tT : z_x ∈ simplexCarrier K.n (tetFinset t_T) := by
      refine ⟨hzx_simp_some.1, hzx_simp_some.2.1, ?_⟩
      intro j hj_not
      have hzj0 : z j = 0 := hz_tT.2.2 j hj_not
      rw [hz_exp j] at hzj0
      have hNonneg : ∀ y ∈ tetFinset t_cut,
          0 ≤ w y * (ι_cut (simpBarycenter K_cut.n {y}) j) := by
        intro y hy
        obtain ⟨_, _, hey_s⟩ := hey_carr y hy
        exact mul_nonneg (hw.1 y) (hey_s.1 j)
      have hxj0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hzj0 x hx
      rcases mul_eq_zero.mp hxj0 with hwx0 | hzx0
      · linarith
      · exact hzx0
    let Y₀ := K.starGeom v_T (g T.1)
    let Y₁ := K.starGeom v_T (g T.2.1)
    let Y₂ := K.starGeom v_T (g T.2.2)
    let N := crossR3 (Y₁ - Y₀) (Y₂ - Y₀)
    let n₁ := crossR3 N (Y₁ - Y₀)
    let n₂ := crossR3 N (Y₂ - Y₁)
    let n₃ := crossR3 N (Y₀ - Y₂)
    let α₀ := mkStarPlane v_T N (dot3 N Y₀)
    let α₁ := mkStarPlane v_T n₁ (dot3 n₁ Y₀)
    let α₂ := mkStarPlane v_T n₂ (dot3 n₂ Y₁)
    let α₃ := mkStarPlane v_T n₃ (dot3 n₃ Y₂)
    let x_att : {T' // T' ∈ tris} := ⟨T, hT⟩
    have hα₀_mem : α₀ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨x_att, List.mem_attach _ _,
        by simp [triPlanes, x_att, t_T, v_T, Y₀, Y₁, Y₂, N, α₀]⟩
    have hα₁_mem : α₁ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨x_att, List.mem_attach _ _,
        by simp [triPlanes, x_att, t_T, v_T, Y₀, Y₁, Y₂, N, n₁, α₁]⟩
    have hα₂_mem : α₂ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨x_att, List.mem_attach _ _,
        by simp [triPlanes, x_att, t_T, v_T, Y₀, Y₁, Y₂, N, n₂, α₂]⟩
    have hα₃_mem : α₃ ∈ diskPlanes :=
      List.mem_flatMap.mpr ⟨x_att, List.mem_attach _ _,
        by simp [triPlanes, x_att, t_T, v_T, Y₀, Y₁, Y₂, N, n₃, α₃]⟩
    obtain ⟨hFwd_T, hRev_T⟩ := hTriChar T hT
    obtain ⟨hp_L₀, hp_L₁, hp_L₂, hp_L₃⟩ := hFwd_T p hp_T
    have hw_L₀ : evalCut α₀ w = 0 := by
      change ∑ i : Fin K.n, α₀ i * z i = 0
      rw [hEvalStarPlane v_T N (dot3 N Y₀) z hz_tT.2.1]
      change dot3 N (K.starGeom v_T (ι_cut w)) - dot3 N Y₀ = 0
      rw [← hgp]; exact hp_L₀
    have hw_L₁ : 0 ≤ evalCut α₁ w := by
      change 0 ≤ ∑ i : Fin K.n, α₁ i * z i
      rw [hEvalStarPlane v_T n₁ (dot3 n₁ Y₀) z hz_tT.2.1]
      change 0 ≤ dot3 n₁ (K.starGeom v_T (ι_cut w)) - dot3 n₁ Y₀
      rw [← hgp]; exact hp_L₁
    have hw_L₂ : 0 ≤ evalCut α₂ w := by
      change 0 ≤ ∑ i : Fin K.n, α₂ i * z i
      rw [hEvalStarPlane v_T n₂ (dot3 n₂ Y₁) z hz_tT.2.1]
      change 0 ≤ dot3 n₂ (K.starGeom v_T (ι_cut w)) - dot3 n₂ Y₁
      rw [← hgp]; exact hp_L₂
    have hw_L₃ : 0 ≤ evalCut α₃ w := by
      change 0 ≤ ∑ i : Fin K.n, α₃ i * z i
      rw [hEvalStarPlane v_T n₃ (dot3 n₃ Y₂) z hz_tT.2.1]
      change 0 ≤ dot3 n₃ (K.starGeom v_T (ι_cut w)) - dot3 n₃ Y₂
      rw [← hgp]; exact hp_L₃
    have hx_L₀ : dot3 N (K.starGeom v_T z_x) - dot3 N Y₀ = 0 := by
      rw [← hEvalStarPlane v_T N (dot3 N Y₀) z_x hzx_tT.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₀_mem).1 hw_L₀
    have hx_L₁ : 0 ≤ dot3 n₁ (K.starGeom v_T z_x) - dot3 n₁ Y₀ := by
      rw [← hEvalStarPlane v_T n₁ (dot3 n₁ Y₀) z_x hzx_tT.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₁_mem).2 hw_L₁
    have hx_L₂ : 0 ≤ dot3 n₂ (K.starGeom v_T z_x) - dot3 n₂ Y₁ := by
      rw [← hEvalStarPlane v_T n₂ (dot3 n₂ Y₁) z_x hzx_tT.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₂_mem).2 hw_L₂
    have hx_L₃ : 0 ≤ dot3 n₃ (K.starGeom v_T z_x) - dot3 n₃ Y₂ := by
      rw [← hEvalStarPlane v_T n₃ (dot3 n₃ Y₂) z_x hzx_tT.2.1]
      exact (hSignProp ht_cut hw hx hwx_pos hα₃_mem).2 hw_L₃
    obtain ⟨p_x, hp_x_mem, hp_x_geom⟩ := hRev_T (K.starGeom v_T z_x) hx_L₀ hx_L₁ hx_L₂ hx_L₃
    have hzx_star : z_x ∈ K.closedStar v_T :=
      ⟨t_T, ht_T, by simp [tetFinset, v_T], hzx_tT⟩
    have hgpx_star : g p_x ∈ K.closedStar v_T :=
      ⟨t_T, ht_T, by simp [tetFinset, v_T], hSub_tT (Set.mem_image_of_mem g hp_x_mem)⟩
    exact ⟨p_x, hp_x_mem, hInjStar v_T hgpx_star hzx_star hp_x_geom⟩

  have hSimpConv : ∀ s : Finset (Fin K_cut.n), ∀ T ∈ tris,
      (∀ x ∈ s, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T)) →
      ι_cut '' (simplexCarrier K_cut.n s) ⊆ g '' (triHull2D T) := by
    intro s T hT hs_in
    obtain ⟨A_T, hEq_A⟩ := (hAff_g T hT).1
    have hConv_img : Convex ℝ (g '' (triHull2D T)) := by
      rw [hEq_A.image_eq]
      exact (convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))).affine_image A_T
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hsum_s, hw_exp⟩ := hExpandSimp hw
    have hι_exp : ι_cut w = ∑ x ∈ s, (w x) • ι_cut (simpBarycenter K_cut.n {x}) := by
      conv_lhs => rw [hw_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => map_smul ι_cut (w x) _
    rw [hι_exp]
    exact hConv_img.sum_mem (fun x _ => hw.1 x) hsum_s hs_in

  have hGridMesh : ∀ t_cut ∈ K_cut.tets,
      ∀ w₁ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
      ∀ w₂ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
      ∀ i : Fin K.n, |ι_cut w₁ i - ι_cut w₂ i| ≤ 1 / (M_grid : ℝ) := by
    have hGridLe : ∀ (t_cut : Fin K_cut.n × Fin K_cut.n × Fin K_cut.n × Fin K_cut.n),
        t_cut ∈ K_cut.tets →
        ∀ u₁ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
        ∀ u₂ ∈ simplexCarrier K_cut.n (tetFinset t_cut),
        ∀ i : Fin K.n,
          ι_cut u₁ i ≤ ι_cut u₂ i →
          ι_cut u₂ i - ι_cut u₁ i ≤ 1 / (M_grid : ℝ) := by
      intro t_cut ht_cut u₁ hu₁ u₂ hu₂ i _hle
      let a : ℝ := ι_cut u₁ i
      let b : ℝ := ι_cut u₂ i
      by_contra hgt
      have hlt_div : 1 / (M_grid : ℝ) < b - a := not_le.mp hgt
      have hM_pos : (0 : ℝ) < (M_grid : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM_grid)
      have hdiff_gt1 : 1 < (M_grid : ℝ) * b - (M_grid : ℝ) * a := by
        have h1 := (div_lt_iff₀ hM_pos).mp hlt_div
        linarith
      obtain ⟨_, _, hz₁⟩ := hMaps_ιcut (show u₁ ∈ K_cut.carrier from ⟨t_cut, ht_cut, hu₁⟩)
      obtain ⟨_, _, hz₂⟩ := hMaps_ιcut (show u₂ ∈ K_cut.carrier from ⟨t_cut, ht_cut, hu₂⟩)
      have ha_nonneg : 0 ≤ a := hz₁.1 i
      have hb_le1 : b ≤ 1 := by
        calc b ≤ ∑ j : Fin K.n, ι_cut u₂ j :=
              Finset.single_le_sum (fun j _ => hz₂.1 j) (Finset.mem_univ i)
          _ = 1 := hz₂.2.1
      let x_a : ℝ := (M_grid : ℝ) * a
      have hxa_nonneg : 0 ≤ x_a := mul_nonneg (le_of_lt hM_pos) ha_nonneg
      have hfl_nonneg : 0 ≤ Int.floor x_a := Int.floor_nonneg.mpr hxa_nonneg
      let k : ℕ := (Int.floor x_a).toNat + 1
      have hk_real : (k : ℝ) = (Int.floor x_a : ℝ) + 1 := by
        have hk_int : ((Int.floor x_a).toNat : ℤ) = Int.floor x_a :=
          Int.toNat_of_nonneg hfl_nonneg
        have hk_cast : ((Int.floor x_a).toNat : ℝ) = (Int.floor x_a : ℝ) := by
          exact_mod_cast hk_int
        dsimp only [k]; push_cast; rw [hk_cast]
      have hxa_lt_k : x_a < (k : ℝ) := by rw [hk_real]; exact Int.lt_floor_add_one x_a
      have hk_le_xa1 : (k : ℝ) ≤ x_a + 1 := by rw [hk_real]; linarith [Int.floor_le x_a]
      have hk_lt_Mb : (k : ℝ) < (M_grid : ℝ) * b := by dsimp only [x_a] at hk_le_xa1; linarith
      have hMb_le_M : (M_grid : ℝ) * b ≤ (M_grid : ℝ) := by nlinarith
      have hk_lt : k < M_grid := Nat.cast_lt.mp (lt_of_lt_of_le hk_lt_Mb hMb_le_M)
      let α_ik : Fin K.n → ℝ := fun j => (if j = i then (M_grid : ℝ) else 0) - (k : ℝ)
      have hα_grid : α_ik ∈ gridPlanes K.n M_grid := by
        unfold gridPlanes
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩⟩
      have hα_all : α_ik ∈ diskPlanes ++ gridPlanes K.n M_grid :=
        List.mem_append_right _ hα_grid
      have hEvalGrid : ∀ (z : Fin K.n → ℝ), ∑ j : Fin K.n, z j = 1 →
          ∑ j : Fin K.n, α_ik j * z j = (M_grid : ℝ) * z i - (k : ℝ) := by
        intro z hz_sum
        calc ∑ j : Fin K.n, α_ik j * z j
            = (∑ j : Fin K.n, (if j = i then (M_grid : ℝ) else 0) * z j) -
                (k : ℝ) * (∑ j : Fin K.n, z j) := by
                dsimp only [α_ik]
                simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (M_grid : ℝ) * z i - (k : ℝ) := by
                rw [hz_sum, mul_one]; congr 1
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [hji]
                · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
      rcases hSign_cut α_ik hα_all t_cut ht_cut with hLe0 | hGe0
      · have hu₂_le := hLe0 u₂ hu₂
        rw [hEvalGrid (ι_cut u₂) hz₂.2.1] at hu₂_le
        change (M_grid : ℝ) * b - (k : ℝ) ≤ 0 at hu₂_le; linarith
      · have hu₁_ge := hGe0 u₁ hu₁
        rw [hEvalGrid (ι_cut u₁) hz₁.2.1] at hu₁_ge
        change 0 ≤ x_a - (k : ℝ) at hu₁_ge; linarith
    intro t_cut ht_cut w₁ hw₁ w₂ hw₂ i
    rcases le_total (ι_cut w₁ i) (ι_cut w₂ i) with h12 | h21
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hGridLe t_cut ht_cut w₁ hw₁ w₂ hw₂ i h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hGridLe t_cut ht_cut w₂ hw₂ w₁ hw₁ i h21

  have hConv3_mem_simp : ∀ (n : ℕ) (f : Finset (Fin n)) (u₀ u₁ u₂ : Fin n)
      (α β γ : ℝ),
      u₀ ∈ f → u₁ ∈ f → u₂ ∈ f →
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • simpBarycenter n {u₀} + β • simpBarycenter n {u₁} +
        γ • simpBarycenter n {u₂} ∈ simplexCarrier n f := by
    intro n f u₀ u₁ u₂ α β γ hu₀ hu₁ hu₂ hα hβ hγ hsum
    have he₀ := hBary_mem_simp n {u₀} f (Finset.singleton_nonempty u₀)
      (Finset.singleton_subset_iff.mpr hu₀)
    have he₁ := hBary_mem_simp n {u₁} f (Finset.singleton_nonempty u₁)
      (Finset.singleton_subset_iff.mpr hu₁)
    have he₂ := hBary_mem_simp n {u₂} f (Finset.singleton_nonempty u₂)
      (Finset.singleton_subset_iff.mpr hu₂)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hα (he₀.1 i)) (mul_nonneg hβ (he₁.1 i)))
        (mul_nonneg hγ (he₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, he₀.2.1, he₁.2.1, he₂.2.1, mul_one]
      exact hsum
    · intro i hi_not
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        he₀.2.2 i hi_not, he₁.2.2 i hi_not, he₂.2.2 i hi_not, mul_zero, add_zero]

  have hVert_in_carrier_1 : ∀ u : Fin K₁.n, simpBarycenter K₁.n {u} ∈ K₁.carrier := by
    intro u
    obtain ⟨t₁, ht₁, hu_t₁⟩ := hVert_tet_1 u
    exact ⟨t₁, ht₁, hBary_mem_simp K₁.n {u} (tetFinset t₁)
      (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr hu_t₁)⟩

  have hTriSubSq : ∀ T ∈ tris, triHull2D T ⊆ closedSquare2 1 := by
    intro T hT p hp
    rw [hTri.2.2]; exact ⟨T, hT, hp⟩

  have hInj_ι1 : Set.InjOn ι₁ K₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEq_sd : ι_sd w₁ = ι_sd w₂ := by
      calc ι_sd w₁ = Ψ_cut (ι_cut (ι_sd w₁)) := (hLeft_cut (ι_sd w₁) (hMaps_ιsd hw₁)).symm
        _ = Ψ_cut (ι_cut (ι_sd w₂)) := by
            change Ψ_cut (ι₁ w₁) = Ψ_cut (ι₁ w₂); rw [hEq]
        _ = ι_sd w₂ := hLeft_cut (ι_sd w₂) (hMaps_ιsd hw₂)
    calc w₁ = Ψ_sd (ι_sd w₁) := (hLeft_sd w₁ hw₁).symm
      _ = Ψ_sd (ι_sd w₂) := by rw [hEq_sd]
      _ = w₂ := hLeft_sd w₂ hw₂

  let g₁ : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p => Ψ_sd (Ψ_cut (g p))

  have hg1_mem : ∀ p ∈ closedSquare2 1, g₁ p ∈ K₁.carrier :=
    fun p hp => hMaps_Ψsd (hMaps_Ψcut (hMaps_g hp))

  have hLift_g : ∀ p ∈ closedSquare2 1, ι₁ (g₁ p) = g p := by
    intro p hp
    change ι_cut (ι_sd (Ψ_sd (Ψ_cut (g p)))) = g p
    rw [hRight_sd (Ψ_cut (g p)) (hMaps_Ψcut (hMaps_g hp)), hRight_cut (g p) (hMaps_g hp)]

  have hBdry_g1 : ∀ p ∈ closedSquare2 1,
      g₁ p ∈ K₁.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1 := by
    intro p hp
    have h1 := (hBdry_sd (g₁ p) (hg1_mem p hp)).symm
    have h2 := (hBdry_cut (ι_sd (g₁ p)) (hMaps_ιsd (hg1_mem p hp))).symm
    change g₁ p ∈ K₁.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1
    rw [h1, h2]
    change ι₁ (g₁ p) ∈ K.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1
    rw [hLift_g p hp]
    exact hProp_g p hp

  let P : Finset (Fin K_cut.n) → Prop :=
    fun s => ι_cut (simpBarycenter K_cut.n s) ∈ g '' (closedSquare2 1)

  let DVerts : Finset (Fin K₁.n) :=
    Finset.univ.filter (fun u => ι₁ (simpBarycenter K₁.n {u}) ∈ g '' (closedSquare2 1))

  have hDVerts_P : ∀ u : Fin K₁.n, u ∈ DVerts ↔ P (sdSimplex u) := by
    intro u
    simp only [DVerts, P, Finset.mem_filter, Finset.mem_univ, true_and]
    change ι_cut (ι_sd (simpBarycenter K₁.n {u})) ∈ g '' (closedSquare2 1) ↔
      ι_cut (simpBarycenter K_cut.n (sdSimplex u)) ∈ g '' (closedSquare2 1)
    rw [hBary_sd u]

  let qPos : Fin K₁.n → ℝ × ℝ :=
    fun u => if hu : u ∈ DVerts then Classical.choose ((Finset.mem_filter.mp hu).2) else (0, 0)

  have hqPos_sq : ∀ u ∈ DVerts, qPos u ∈ closedSquare2 1 := by
    intro u hu
    simp only [qPos, hu, ↓reduceDIte]
    exact (Classical.choose_spec ((Finset.mem_filter.mp hu).2)).1

  have hqPos_g : ∀ u ∈ DVerts, g (qPos u) = ι₁ (simpBarycenter K₁.n {u}) := by
    intro u hu
    simp only [qPos, hu, ↓reduceDIte]
    exact (Classical.choose_spec ((Finset.mem_filter.mp hu).2)).2

  have hqPos_g1 : ∀ u ∈ DVerts, g₁ (qPos u) = simpBarycenter K₁.n {u} := by
    intro u hu
    apply hInj_ι1 (hg1_mem (qPos u) (hqPos_sq u hu)) (hVert_in_carrier_1 u)
    rw [hLift_g (qPos u) (hqPos_sq u hu), hqPos_g u hu]

  have hInj_qPos : Set.InjOn qPos DVerts := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hg_eq : simpBarycenter K₁.n {u₁} = simpBarycenter K₁.n {u₂} := by
      rw [← hqPos_g1 u₁ hu₁, hEq, hqPos_g1 u₂ hu₂]
    have hval := congr_fun hg_eq u₁
    by_contra hne
    simp only [hVertEval, ↓reduceIte, hne] at hval
    norm_num at hval

  have hBary_supp_T : ∀ (s : Finset (Fin K_cut.n)),
      K_cut.isSimplexOf s → P s →
      ∃ T ∈ tris, ∀ x ∈ s, ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T) := by
    intro s ⟨hs_ne, t_cut, ht_cut, hs_sub⟩ ⟨p, hp_sq, hgp⟩
    rw [hTri.2.2] at hp_sq
    rcases hp_sq with ⟨T, hT_mem, hp_T⟩
    have hb_mem : simpBarycenter K_cut.n s ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hBary_mem_simp K_cut.n s (tetFinset t_cut) hs_ne hs_sub
    have hb_img : ι_cut (simpBarycenter K_cut.n s) ∈ g '' (triHull2D T) := ⟨p, hp_T, hgp⟩
    have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    refine ⟨T, hT_mem, fun x hx => ?_⟩
    apply hSuppSub t_cut ht_cut (simpBarycenter K_cut.n s) hb_mem T hT_mem hb_img x (hs_sub hx)
    simp only [simpBarycenter, hx, ↓reduceIte]
    exact div_pos zero_lt_one hs_pos

  have hP_down : ∀ s s' : Finset (Fin K_cut.n),
      (zhToDummyCombMan K_cut).isSimplexOf s → s'.Nonempty → s' ⊆ s → P s → P s' := by
    intro s s' hs_simp hs'_ne hs'_sub hPs
    obtain ⟨T, hT_mem, hx_T⟩ := hBary_supp_T s hs_simp hPs
    have hSub_T : ι_cut '' (simplexCarrier K_cut.n s') ⊆ g '' (triHull2D T) :=
      hSimpConv s' T hT_mem (fun x hx => hx_T x (hs'_sub hx))
    have hb'_mem : simpBarycenter K_cut.n s' ∈ simplexCarrier K_cut.n s' :=
      hBary_mem_simp K_cut.n s' s' hs'_ne Set.Subset.rfl
    exact Set.image_mono (hTriSubSq T hT_mem) (hSub_T (Set.mem_image_of_mem _ hb'_mem))

  have hAff_only : ∀ T ∈ tris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K.n → ℝ), Set.EqOn g A (triHull2D T) :=
    fun T hT => (hAff_g T hT).1
  have hCutRes := hCutExt (zhToDummyCombMan K) (zhToDummyCombMan K_cut) ι_cut Ψ_cut
    hMaps_ιcut hMaps_Ψcut hLeft_cut hRight_cut tris g hTri hCont_g hInj_g hMaps_g
    hAff_only hSuppSub hSimpConv

  have hP_card3 : ∀ s : Finset (Fin K_cut.n),
      (zhToDummyCombMan K_cut).isSimplexOf s → P s → s.card ≤ 3 :=
    fun s hs hPs => (hCutRes s hs hPs).1

  have hP_ext3 : ∀ s : Finset (Fin K_cut.n),
      (zhToDummyCombMan K_cut).isSimplexOf s → P s →
      ∃ s₃ : Finset (Fin K_cut.n),
        (zhToDummyCombMan K_cut).isSimplexOf s₃ ∧ s₃.card = 3 ∧ s ⊆ s₃ ∧ P s₃ := by
    intro s hs hPs
    obtain ⟨s₃, T, hT_mem, hs₃_simp, hs₃_card, hs_sub, hs₃_img⟩ := (hCutRes s hs hPs).2
    have hs₃_mem : simpBarycenter K_cut.n s₃ ∈ simplexCarrier K_cut.n s₃ :=
      hBary_mem_simp K_cut.n s₃ s₃ hs₃_simp.1 Set.Subset.rfl
    have hPs₃ : P s₃ :=
      Set.image_mono (hTriSubSq T hT_mem) (hs₃_img (Set.mem_image_of_mem _ hs₃_mem))
    exact ⟨s₃, hs₃_simp, hs₃_card, hs_sub, hPs₃⟩

  obtain ⟨hFlagDom, hFull0, hFull1⟩ :=
    hFlagFull (zhToDummyCombMan K_cut) (zhToDummyCombMan K₁) sdSimplex ι_sd hFlag_sd'
      P DVerts hDVerts_P hP_down hP_card3 hP_ext3

  have hSimpAff : ∀ (σ : Finset (Fin K₁.n)),
      K₁.isSimplexOf σ → σ ⊆ DVerts →
      (∃ T ∈ tris, ∀ u ∈ σ, qPos u ∈ triHull2D T) ∧
      (∀ u₀ ∈ σ, ∀ u₁ ∈ σ, ∀ u₂ ∈ σ,
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          α • qPos u₀ + β • qPos u₁ + γ • qPos u₂ ∈ closedSquare2 1 ∧
          g₁ (α • qPos u₀ + β • qPos u₁ + γ • qPos u₂) =
            α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
              γ • simpBarycenter K₁.n {u₂}) := by
    intro σ hσ_simp hσ_sub
    obtain ⟨_, u_max, hu_max_mem, hu_max_dom⟩ := hFlagDom σ hσ_simp hσ_sub
    have hPs_max : P (sdSimplex u_max) := (hDVerts_P u_max).mp (hσ_sub hu_max_mem)
    obtain ⟨T, hT_mem, hx_T⟩ := hBary_supp_T (sdSimplex u_max) (hSimp_sd_u u_max) hPs_max
    have hu_in_T : ∀ u ∈ σ, qPos u ∈ triHull2D T := by
      intro u hu
      have hSub_u : ι_cut '' (simplexCarrier K_cut.n (sdSimplex u)) ⊆ g '' (triHull2D T) :=
        hSimpConv (sdSimplex u) T hT_mem (fun x hx => hx_T x (hu_max_dom u hu hx))
      have hb_u : simpBarycenter K_cut.n (sdSimplex u) ∈ simplexCarrier K_cut.n (sdSimplex u) :=
        hBary_mem_simp K_cut.n (sdSimplex u) (sdSimplex u) (hSimp_sd_u u).1 Set.Subset.rfl
      have hg_in_T : g (qPos u) ∈ g '' (triHull2D T) := by
        rw [hqPos_g u (hσ_sub hu)]
        change ι_cut (ι_sd (simpBarycenter K₁.n {u})) ∈ g '' (triHull2D T)
        rw [hBary_sd u]
        exact hSub_u (Set.mem_image_of_mem _ hb_u)
      rcases hg_in_T with ⟨q', hq'_T, hgq'⟩
      have hq_eq : q' = qPos u :=
        hInj_g (hTriSubSq T hT_mem hq'_T) (hqPos_sq u (hσ_sub hu)) hgq'
      rwa [← hq_eq]
    refine ⟨⟨T, hT_mem, hu_in_T⟩, ?_⟩
    intro u₀ hu₀ u₁ hu₁ u₂ hu₂ α β γ hα hβ hγ hsum
    let q₀ := qPos u₀
    let q₁ := qPos u₁
    let q₂ := qPos u₂
    let p := α • q₀ + β • q₁ + γ • q₂
    have hp_hull3 : p ∈ triHull2D (q₀, q₁, q₂) :=
      (hTK.1 q₀ q₁ q₂ p).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have hsub3 : ({q₀, q₁, q₂} : Set (ℝ × ℝ)) ⊆ triHull2D T := by
      intro q hq
      rcases hq with rfl | rfl | rfl
      · exact hu_in_T u₀ hu₀
      · exact hu_in_T u₁ hu₁
      · exact hu_in_T u₂ hu₂
    have hp_T : p ∈ triHull2D T := convexHull_min hsub3 (convex_convexHull ℝ _) hp_hull3
    have hp_sq : p ∈ closedSquare2 1 := hTriSubSq T hT_mem hp_T
    obtain ⟨A_T, hEq_A⟩ := (hAff_g T hT_mem).1
    have hα_eq : α = 1 - β - γ := by linarith
    have hp_sub : p -ᵥ q₀ = β • (q₁ -ᵥ q₀) + γ • (q₂ -ᵥ q₀) := by
      change p - q₀ = β • (q₁ - q₀) + γ • (q₂ - q₀)
      ext <;> dsimp [p] <;> rw [hα_eq] <;> ring
    have hA_vsub : A_T p - A_T q₀ = β • (A_T q₁ - A_T q₀) + γ • (A_T q₂ - A_T q₀) := by
      change A_T p -ᵥ A_T q₀ = β • (A_T q₁ -ᵥ A_T q₀) + γ • (A_T q₂ -ᵥ A_T q₀)
      rw [← AffineMap.linear_apply_vsub, hp_sub, map_add, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
    have hA_eq : A_T p = α • A_T q₀ + β • A_T q₁ + γ • A_T q₂ := by
      ext i
      have hi := congr_fun hA_vsub i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hα_eq]; linarith
    have hg_eq : g p =
        ι₁ (α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
          γ • simpBarycenter K₁.n {u₂}) := by
      rw [hEq_A hp_T, hA_eq,
        ← hEq_A (hu_in_T u₀ hu₀), ← hEq_A (hu_in_T u₁ hu₁), ← hEq_A (hu_in_T u₂ hu₂),
        hqPos_g u₀ (hσ_sub hu₀), hqPos_g u₁ (hσ_sub hu₁), hqPos_g u₂ (hσ_sub hu₂)]
      simp only [map_add, map_smul]
    rcases hσ_simp with ⟨_, t₁, ht₁, hσ_sub_t₁⟩
    have hw_rhs_carrier :
        α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
          γ • simpBarycenter K₁.n {u₂} ∈ K₁.carrier :=
      ⟨t₁, ht₁, hConv3_mem_simp K₁.n (tetFinset t₁) u₀ u₁ u₂ α β γ
        (hσ_sub_t₁ hu₀) (hσ_sub_t₁ hu₁) (hσ_sub_t₁ hu₂) hα hβ hγ hsum⟩
    refine ⟨hp_sq, ?_⟩
    apply hInj_ι1 (hg1_mem p hp_sq) hw_rhs_carrier
    rw [hLift_g p hp_sq, hg_eq]

  let S₃ : Finset (Finset (Fin K₁.n)) :=
    Finset.univ.filter (fun s : Finset (Fin K₁.n) =>
      s.card = 3 ∧ s ⊆ DVerts ∧ K₁.isSimplexOf s)
  let L₃ : List (Finset (Fin K₁.n)) := S₃.toList

  let mkTri : {s : Finset (Fin K₁.n) // s ∈ L₃} → Fin K₁.n × Fin K₁.n × Fin K₁.n :=
    fun x =>
      let hs3 : x.1.card = 3 := (Finset.mem_filter.mp (Finset.mem_toList.mp x.2)).2.1
      let h0 := Finset.card_eq_three.mp hs3
      let u₀ := Classical.choose h0
      let h1 := Classical.choose_spec h0
      let u₁ := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let u₂ := Classical.choose h2
      if 0 < det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) then
        (u₀, u₁, u₂)
      else
        (u₀, u₂, u₁)

  let dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n) := L₃.attach.map mkTri

  have hMkTri_spec : ∀ x : {s : Finset (Fin K₁.n) // s ∈ L₃},
      let τ := mkTri x
      dTriFinset τ = x.1 ∧
      x.1.card = 3 ∧
      x.1 ⊆ DVerts ∧
      K₁.isSimplexOf x.1 ∧
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
    intro x
    have hs_filt := (Finset.mem_filter.mp (Finset.mem_toList.mp x.2)).2
    let hs3 : x.1.card = 3 := hs_filt.1
    let h0 := Finset.card_eq_three.mp hs3
    let u₀ := Classical.choose h0
    let h1 := Classical.choose_spec h0
    let u₁ := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let u₂ := Classical.choose h2
    obtain ⟨hu01, hu02, hu12, hs_eq⟩ := Classical.choose_spec h2
    change u₀ ≠ u₁ at hu01
    change u₀ ≠ u₂ at hu02
    change u₁ ≠ u₂ at hu12
    change x.1 = ({u₀, u₁, u₂} : Finset (Fin K₁.n)) at hs_eq
    have hu₀_mem : u₀ ∈ x.1 := by rw [hs_eq]; simp
    have hu₁_mem : u₁ ∈ x.1 := by rw [hs_eq]; simp
    have hu₂_mem : u₂ ∈ x.1 := by rw [hs_eq]; simp
    have hdet_ne : det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) ≠ 0 := by
      intro hdet0
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hne, hq_eq⟩ :=
        hTK.2.1 (qPos u₀) (qPos u₁) (qPos u₂) hdet0
      have hg_lhs := (hSimpAff x.1 hs_filt.2.2 hs_filt.2.1).2
        u₀ hu₀_mem u₁ hu₁_mem u₂ hu₂_mem α β γ hα hβ hγ hsum
      have hg_rhs := (hSimpAff x.1 hs_filt.2.2 hs_filt.2.1).2
        u₀ hu₀_mem u₁ hu₁_mem u₂ hu₂_mem (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hw_eq :
          α • simpBarycenter K₁.n {u₀} + β • simpBarycenter K₁.n {u₁} +
            γ • simpBarycenter K₁.n {u₂} =
          (1 / 3 : ℝ) • simpBarycenter K₁.n {u₀} + (1 / 3 : ℝ) • simpBarycenter K₁.n {u₁} +
            (1 / 3 : ℝ) • simpBarycenter K₁.n {u₂} := by
        rw [← hg_lhs.2, hq_eq, hg_rhs.2]
      have hα3 : α = 1 / 3 := by
        have h := congr_fun hw_eq u₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hu01, hu02] at h
        linarith
      have hβ3 : β = 1 / 3 := by
        have h := congr_fun hw_eq u₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hu01.symm, hu12] at h
        linarith
      have hγ3 : γ = 1 / 3 := by
        have h := congr_fun hw_eq u₂
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, hu02.symm, hu12.symm] at h
        linarith
      rcases hne with h | h | h
      · exact h hα3
      · exact h hβ3
      · exact h hγ3
    have hmk_eq : mkTri x =
        if 0 < det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) then (u₀, u₁, u₂)
        else (u₀, u₂, u₁) := rfl
    dsimp only
    rw [hmk_eq]
    split_ifs with hpos
    · exact ⟨hs_eq.symm, hs_filt.1, hs_filt.2.1, hs_filt.2.2, hu01, hu02, hu12, hpos⟩
    · have hset_eq : dTriFinset (u₀, u₂, u₁) = x.1 := by
        rw [hs_eq]; ext z; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hpos_swap : 0 < det2D (qPos u₂ - qPos u₀) (qPos u₁ - qPos u₀) := by
        have hlt : det2D (qPos u₁ - qPos u₀) (qPos u₂ - qPos u₀) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
        dsimp only [det2D] at hlt ⊢; linarith
      exact ⟨hset_eq, hs_filt.1, hs_filt.2.1, hs_filt.2.2, hu02, hu01, hu12.symm, hpos_swap⟩

  have hDTris_props : ∀ τ ∈ dTris,
      (dTriFinset τ).card = 3 ∧
      dTriFinset τ ⊆ DVerts ∧
      K₁.isSimplexOf (dTriFinset τ) ∧
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨x, _, rfl⟩
    obtain ⟨hd, hc, hsub, hsimp, h12, h13, h23, hdet⟩ := hMkTri_spec x
    rw [hd]
    exact ⟨hc, hsub, hsimp, h12, h13, h23, hdet⟩

  have hFull2 : ∀ s : Finset (Fin K₁.n),
      s.card = 3 → s ⊆ DVerts → K₁.isSimplexOf s →
      ∃ τ ∈ dTris, s = dTriFinset τ := by
    intro s hs3 hs_sub hs_simp
    have hs_L3 : s ∈ L₃ := Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs3, hs_sub, hs_simp⟩)
    let x : {s' : Finset (Fin K₁.n) // s' ∈ L₃} := ⟨s, hs_L3⟩
    exact ⟨mkTri x, List.mem_map.mpr ⟨x, List.mem_attach L₃ x, rfl⟩, (hMkTri_spec x).1.symm⟩

  have hDVerts_iff : ∀ u : Fin K₁.n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ := by
    intro u
    constructor
    · intro hu
      obtain ⟨τ_set, hc, hsub, hsimp, hu_mem⟩ := hFull0 u hu
      obtain ⟨τ, hτ, rfl⟩ := hFull2 τ_set hc hsub hsimp
      exact ⟨τ, hτ, hu_mem⟩
    · rintro ⟨τ, hτ, hu_τ⟩
      exact (hDTris_props τ hτ).2.1 hu_τ

  have hFull1_dTris : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v → K₁.isSimplexOf {u, v} →
      ∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
    intro u hu v hv huv huv_simp
    obtain ⟨τ_set, hc, hsub, hsimp, huv_sub⟩ := hFull1 u hu v hv huv huv_simp
    obtain ⟨τ, hτ, rfl⟩ := hFull2 τ_set hc hsub hsimp
    exact ⟨τ, hτ, huv_sub⟩

  have hFull3 : ∀ t₁ ∈ K₁.tets, ¬ (tetFinset t₁ ⊆ DVerts) := by
    intro t₁ ht₁ hsub
    have htsimp : (zhToDummyCombMan K₁).isSimplexOf (tetFinset t₁) :=
      ⟨⟨t₁.1, by simp [tetFinset]⟩, t₁, ht₁, Set.Subset.rfl⟩
    have hle3 : (tetFinset t₁).card ≤ 3 := (hFlagDom (tetFinset t₁) htsimp hsub).1
    have hcard4 : (tetFinset t₁).card = 4 := hCard4_1 t₁ ht₁
    omega

  have hSqTri₁ : IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) := by
    let fMap : Fin K₁.n × Fin K₁.n × Fin K₁.n → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
    refine ⟨?_, ?_, ?_⟩
    · intro T' hT'
      rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
      exact (hDTris_props τ hτ).2.2.2.2.2.2
    · intro i j hij
      rw [Set.disjoint_left]
      intro p hp_i hp_j
      have hi_len : i.val < L₃.length := by
        simpa only [dTris, List.length_map, List.length_attach] using i.isLt
      have hj_len : j.val < L₃.length := by
        simpa only [dTris, List.length_map, List.length_attach] using j.isLt
      let x_i : {s : Finset (Fin K₁.n) // s ∈ L₃} := ⟨L₃[i.val]'hi_len, List.getElem_mem hi_len⟩
      let x_j : {s : Finset (Fin K₁.n) // s ∈ L₃} := ⟨L₃[j.val]'hj_len, List.getElem_mem hj_len⟩
      have hget_i : (dTris.map fMap)[i] = fMap (mkTri x_i) := by
        change (dTris.map fMap)[i.val]'i.isLt = fMap (mkTri x_i)
        simp only [dTris, List.getElem_map, List.getElem_attach]; rfl
      have hget_j : (dTris.map fMap)[j] = fMap (mkTri x_j) := by
        change (dTris.map fMap)[j.val]'j.isLt = fMap (mkTri x_j)
        simp only [dTris, List.getElem_map, List.getElem_attach]; rfl
      rw [hget_i] at hp_i
      rw [hget_j] at hp_j
      have hIntSupp : ∀ τ ∈ dTris,
          p ∈ interior (triHull2D (fMap τ)) →
          ∀ u : Fin K₁.n, 0 < g₁ p u ↔ u ∈ dTriFinset τ := by
        intro τ hτ hp_int u
        obtain ⟨_, hsub_τ, hsimp_τ, _, _, _, hdet_τ⟩ := hDTris_props τ hτ
        obtain ⟨α, β, γ, hα0, hβ0, hγ0, hsum, hp_eq⟩ :=
          (hTK.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) p).mp (interior_subset hp_int)
        rw [hp_eq] at hp_int
        obtain ⟨hα_pos, hβ_pos, hγ_pos⟩ :=
          (hTK.2.2.2.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) hdet_τ).1 α β γ hsum hp_int
        have hg1_eq : g₁ p =
            α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
              γ • simpBarycenter K₁.n {τ.2.2} := by
          rw [hp_eq]
          exact ((hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
            τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
            α β γ hα0 hβ0 hγ0 hsum).2
        have hu_eval := congr_fun hg1_eq u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval] at hu_eval
        rw [hu_eval]
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hpos_u
          by_contra hnot
          have h1 : u ≠ τ.1 := fun h => hnot (Or.inl h)
          have h2 : u ≠ τ.2.1 := fun h => hnot (Or.inr (Or.inl h))
          have h3 : u ≠ τ.2.2 := fun h => hnot (Or.inr (Or.inr h))
          simp only [h1, h2, h3, ↓reduceIte, mul_zero, add_zero] at hpos_u
          linarith
        · rintro (rfl | rfl | rfl)
          · have h2 : 0 ≤ β * (if τ.1 = τ.2.1 then (1 : ℝ) else 0) := by split_ifs <;> linarith
            have h3 : 0 ≤ γ * (if τ.1 = τ.2.2 then (1 : ℝ) else 0) := by split_ifs <;> linarith
            simp only [↓reduceIte, mul_one]; linarith
          · have h1 : 0 ≤ α * (if τ.2.1 = τ.1 then (1 : ℝ) else 0) := by split_ifs <;> linarith
            have h3 : 0 ≤ γ * (if τ.2.1 = τ.2.2 then (1 : ℝ) else 0) := by split_ifs <;> linarith
            simp only [↓reduceIte, mul_one]; linarith
          · have h1 : 0 ≤ α * (if τ.2.2 = τ.1 then (1 : ℝ) else 0) := by split_ifs <;> linarith
            have h2 : 0 ≤ β * (if τ.2.2 = τ.2.1 then (1 : ℝ) else 0) := by split_ifs <;> linarith
            simp only [↓reduceIte, mul_one]; linarith
      have hτ_i : mkTri x_i ∈ dTris := List.mem_map.mpr ⟨x_i, List.mem_attach L₃ x_i, rfl⟩
      have hτ_j : mkTri x_j ∈ dTris := List.mem_map.mpr ⟨x_j, List.mem_attach L₃ x_j, rfl⟩
      have hset_eq : dTriFinset (mkTri x_i) = dTriFinset (mkTri x_j) := by
        ext u; rw [← hIntSupp (mkTri x_i) hτ_i hp_i u, hIntSupp (mkTri x_j) hτ_j hp_j u]
      rw [(hMkTri_spec x_i).1, (hMkTri_spec x_j).1] at hset_eq
      have hNodup_L3 : L₃.Nodup := Finset.nodup_toList S₃
      exact hij (Fin.ext ((hNodup_L3.getElem_inj_iff).mp hset_eq))
    · refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        let w₁ := g₁ p
        obtain ⟨t₁, ht₁, hw₁_t₁⟩ := hg1_mem p hp
        obtain ⟨t_cut, ht_cut, hSub_sd⟩ := hSimp_sd t₁ ht₁
        have hw₁_cut : ι_sd w₁ ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
          hSub_sd (Set.mem_image_of_mem _ hw₁_t₁)
        have hp_T_ex : ∃ T ∈ tris, p ∈ triHull2D T := by
          have hp' := hp; rw [hTri.2.2] at hp'; exact hp'
        obtain ⟨T, hT_mem, hp_T⟩ := hp_T_ex
        have hw₁_img : ι_cut (ι_sd w₁) ∈ g '' (triHull2D T) := by
          change ι₁ (g₁ p) ∈ g '' (triHull2D T)
          rw [hLift_g p hp]; exact Set.mem_image_of_mem g hp_T
        have hw₁_exp : w₁ = ∑ v : Fin K₁.n, w₁ v • simpBarycenter K₁.n {v} := by
          ext j; simp [Finset.sum_apply, simpBarycenter]
        have hιsd_exp : ι_sd w₁ =
            ∑ v : Fin K₁.n, w₁ v • simpBarycenter K_cut.n (sdSimplex v) := by
          conv_lhs => rw [hw₁_exp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_smul, hBary_sd v]
        let σ : Finset (Fin K₁.n) := (tetFinset t₁).filter (fun u => 0 < w₁ u)
        have hσ_ne : σ.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have h0 : ∀ u : Fin K₁.n, w₁ u = 0 := by
            intro u
            by_cases hu_t : u ∈ tetFinset t₁
            · have hu_not_σ : u ∉ σ := by rw [hEmpty]; simp
              have hle0 : ¬ (0 < w₁ u) := fun hpos =>
                hu_not_σ (Finset.mem_filter.mpr ⟨hu_t, hpos⟩)
              linarith [hw₁_t₁.1 u]
            · exact hw₁_t₁.2.2 u hu_t
          have hsum1 : ∑ i : Fin K₁.n, w₁ i = 1 := hw₁_t₁.2.1
          simp only [h0, Finset.sum_const_zero] at hsum1; norm_num at hsum1
        have hσ_simp : K₁.isSimplexOf σ := ⟨hσ_ne, t₁, ht₁, Finset.filter_subset _ _⟩
        have hσ_sub : σ ⊆ DVerts := by
          intro u hu_σ
          have hu_pos : 0 < w₁ u := (Finset.mem_filter.mp hu_σ).2
          have hs_ne : (sdSimplex u).Nonempty := (hSimp_sd_u u).1
          have hs_pos : (0 : ℝ) < ((sdSimplex u).card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
          have hx_in_T : ∀ x ∈ sdSimplex u,
              ι_cut (simpBarycenter K_cut.n {x}) ∈ g '' (triHull2D T) := by
            intro x hx
            have hpos_x : 0 < (ι_sd w₁) x := by
              rw [hιsd_exp, Finset.sum_apply]
              have hnonneg : ∀ v ∈ (Finset.univ : Finset (Fin K₁.n)),
                  0 ≤ (w₁ v • simpBarycenter K_cut.n (sdSimplex v)) x := by
                intro v _
                simp only [Pi.smul_apply, smul_eq_mul, simpBarycenter]
                split_ifs
                · exact mul_nonneg (hw₁_t₁.1 v) (div_nonneg zero_le_one (Nat.cast_nonneg _))
                · simp
              have hle := Finset.single_le_sum hnonneg (Finset.mem_univ u)
              have huterm : 0 < (w₁ u • simpBarycenter K_cut.n (sdSimplex u)) x := by
                simp only [Pi.smul_apply, smul_eq_mul, simpBarycenter, hx, ↓reduceIte]
                exact mul_pos hu_pos (div_pos zero_lt_one hs_pos)
              linarith
            have hx_tcut : x ∈ tetFinset t_cut := by
              by_contra hx_not; linarith [hw₁_cut.2.2 x hx_not]
            exact hSuppSub t_cut ht_cut (ι_sd w₁) hw₁_cut T hT_mem hw₁_img x hx_tcut hpos_x
          have hSub_u : ι_cut '' (simplexCarrier K_cut.n (sdSimplex u)) ⊆ g '' (triHull2D T) :=
            hSimpConv (sdSimplex u) T hT_mem hx_in_T
          have hb_u : simpBarycenter K_cut.n (sdSimplex u) ∈ simplexCarrier K_cut.n (sdSimplex u) :=
            hBary_mem_simp K_cut.n (sdSimplex u) (sdSimplex u) hs_ne Set.Subset.rfl
          rw [hDVerts_P u]
          exact Set.image_mono (hTriSubSq T hT_mem) (hSub_u (Set.mem_image_of_mem _ hb_u))
        have hσ_le3 : σ.card ≤ 3 := (hFlagDom σ hσ_simp hσ_sub).1
        have hσ_ge1 : 1 ≤ σ.card := hσ_ne.card_pos
        have hex_τ : ∃ τ ∈ dTris, σ ⊆ dTriFinset τ := by
          interval_cases hcard : σ.card
          · obtain ⟨u, hσ_eq⟩ := Finset.card_eq_one.mp hcard
            rw [hσ_eq] at hσ_sub ⊢
            obtain ⟨τ, hτ, hu_τ⟩ := (hDVerts_iff u).mp (hσ_sub (Finset.mem_singleton_self u))
            exact ⟨τ, hτ, Finset.singleton_subset_iff.mpr hu_τ⟩
          · obtain ⟨u, v, huv, hσ_eq⟩ := Finset.card_eq_two.mp hcard
            rw [hσ_eq] at hσ_sub hσ_simp ⊢
            exact hFull1_dTris u (hσ_sub (by simp)) v (hσ_sub (by simp)) huv hσ_simp
          · obtain ⟨τ, hτ, hσ_eq⟩ := hFull2 σ hcard hσ_sub hσ_simp
            rw [hσ_eq]; exact ⟨τ, hτ, Set.Subset.rfl⟩
        obtain ⟨τ, hτ, hσ_sub_τ⟩ := hex_τ
        obtain ⟨_, hsub_τ, hsimp_τ, h12, h13, h23, _⟩ := hDTris_props τ hτ
        let α := w₁ τ.1
        let β := w₁ τ.2.1
        let γ := w₁ τ.2.2
        have hw₁_tri : w₁ =
            α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
              γ • simpBarycenter K₁.n {τ.2.2} := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval]
          by_cases hj1 : j = τ.1
          · subst hj1; simp only [↓reduceIte, h12, h13, mul_one, mul_zero, add_zero]; rfl
          · by_cases hj2 : j = τ.2.1
            · subst hj2
              simp only [hj1, ↓reduceIte, h23, mul_one, mul_zero, zero_add, add_zero]; rfl
            · by_cases hj3 : j = τ.2.2
              · subst hj3; simp only [hj1, hj2, ↓reduceIte, mul_one, mul_zero, zero_add]; rfl
              · simp only [hj1, hj2, hj3, ↓reduceIte, mul_zero, add_zero]
                have hj_not_τ : j ∉ dTriFinset τ := by simp [dTriFinset, hj1, hj2, hj3]
                have hj_not_σ : j ∉ σ := fun hj_σ => hj_not_τ (hσ_sub_τ hj_σ)
                by_cases hj_t : j ∈ tetFinset t₁
                · have hnp : ¬ (0 < w₁ j) := fun hpj =>
                    hj_not_σ (Finset.mem_filter.mpr ⟨hj_t, hpj⟩)
                  linarith [hw₁_t₁.1 j]
                · exact hw₁_t₁.2.2 j hj_t
        have hsum_αβγ : α + β + γ = 1 := by
          have hsum1 : ∑ i : Fin K₁.n, w₁ i = 1 := hw₁_t₁.2.1
          rw [hw₁_tri] at hsum1
          have he1 := (hBary_mem_simp K₁.n {τ.1} {τ.1}
            (Finset.singleton_nonempty _) Set.Subset.rfl).2.1
          have he2 := (hBary_mem_simp K₁.n {τ.2.1} {τ.2.1}
            (Finset.singleton_nonempty _) Set.Subset.rfl).2.1
          have he3 := (hBary_mem_simp K₁.n {τ.2.2} {τ.2.2}
            (Finset.singleton_nonempty _) Set.Subset.rfl).2.1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, he1, he2, he3, mul_one] at hsum1
          exact hsum1
        let q := α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2
        have hq_aff := (hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
          τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
          α β γ (hw₁_t₁.1 τ.1) (hw₁_t₁.1 τ.2.1) (hw₁_t₁.1 τ.2.2) hsum_αβγ
        have hg_qp : g q = g p := by
          rw [← hLift_g q hq_aff.1, hq_aff.2, ← hw₁_tri, hLift_g p hp]
        have hqp : q = p := hInj_g hq_aff.1 hp hg_qp
        refine ⟨fMap τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, ?_⟩
        rw [← hqp]
        exact (hTK.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) q).mpr
          ⟨α, β, γ, hw₁_t₁.1 τ.1, hw₁_t₁.1 τ.2.1, hw₁_t₁.1 τ.2.2, hsum_αβγ, rfl⟩
      · rintro p ⟨T', hT', hp_T'⟩
        rcases List.mem_map.mp hT' with ⟨τ, hτ, rfl⟩
        obtain ⟨_, hsub_τ, _, _, _, _, hdet_τ⟩ := hDTris_props τ hτ
        have hsub_sq := ((hTK.2.2.2.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) hdet_τ).2
          (hqPos_sq τ.1 (hsub_τ (by simp [dTriFinset])))
          (hqPos_sq τ.2.1 (hsub_τ (by simp [dTriFinset])))
          (hqPos_sq τ.2.2 (hsub_τ (by simp [dTriFinset])))).1
        exact hsub_sq hp_T'

  have hG4 : ∀ τ ∈ dTris, K₁.isSimplexOf (dTriFinset τ) ∧ ¬ K₁.isBdryFace (dTriFinset τ) ∧
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) =
          α • simpBarycenter K₁.n {τ.1} + β • simpBarycenter K₁.n {τ.2.1} +
            γ • simpBarycenter K₁.n {τ.2.2} := by
    intro τ hτ
    obtain ⟨_, hsub_τ, hsimp_τ, _, _, _, hdet_τ⟩ := hDTris_props τ hτ
    refine ⟨hsimp_τ, ?_, fun α β γ hα hβ hγ hsum =>
      ((hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
        α β γ hα hβ hγ hsum).2⟩
    intro hf_bdry
    let q_hat := (1 / 3 : ℝ) • qPos τ.1 + (1 / 3 : ℝ) • qPos τ.2.1 + (1 / 3 : ℝ) • qPos τ.2.2
    obtain ⟨hsub_sq, hq_hat_T, hmax_lt⟩ :=
      (hTK.2.2.2.1 (qPos τ.1) (qPos τ.2.1) (qPos τ.2.2) hdet_τ).2
        (hqPos_sq τ.1 (hsub_τ (by simp [dTriFinset])))
        (hqPos_sq τ.2.1 (hsub_τ (by simp [dTriFinset])))
        (hqPos_sq τ.2.2 (hsub_τ (by simp [dTriFinset])))
    have hq_hat_sq : q_hat ∈ closedSquare2 1 := hsub_sq hq_hat_T
    have hg1_hat : g₁ q_hat =
        (1 / 3 : ℝ) • simpBarycenter K₁.n {τ.1} +
        (1 / 3 : ℝ) • simpBarycenter K₁.n {τ.2.1} +
        (1 / 3 : ℝ) • simpBarycenter K₁.n {τ.2.2} :=
      ((hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        τ.1 (by simp [dTriFinset]) τ.2.1 (by simp [dTriFinset]) τ.2.2 (by simp [dTriFinset])
        (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    have hhat_bdry : g₁ q_hat ∈ K₁.bdryCarrier := by
      refine ⟨dTriFinset τ, hf_bdry, ?_⟩
      rw [hg1_hat]
      exact hConv3_mem_simp K₁.n (dTriFinset τ) τ.1 τ.2.1 τ.2.2 (1 / 3) (1 / 3) (1 / 3)
        (by simp [dTriFinset]) (by simp [dTriFinset]) (by simp [dTriFinset])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hmax_eq : max (|q_hat.1|) (|q_hat.2|) = 1 :=
      (hBdry_g1 q_hat hq_hat_sq).mp hhat_bdry
    linarith

  have hBdryVert_iff : ∀ u ∈ DVerts,
      (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ u ∈ f) ↔
        max (|(qPos u).1|) (|(qPos u).2|) = 1 := by
    intro u hu
    rw [← hBdry_g1 (qPos u) (hqPos_sq u hu), hqPos_g1 u hu]
    constructor
    · rintro ⟨f, hf_bdry, hu_f⟩
      exact ⟨f, hf_bdry, hBary_mem_simp K₁.n {u} f
        (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr hu_f)⟩
    · rintro ⟨f, hf_bdry, he_f⟩
      refine ⟨f, hf_bdry, ?_⟩
      by_contra hu_not_f
      have h0 := he_f.2.2 u hu_not_f
      simp only [hVertEval, ↓reduceIte] at h0; norm_num at h0

  have hBdryEdge_iff : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
      (∃ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) →
      ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ ({u, v} : Finset (Fin K₁.n)) ⊆ f) ↔
        segment ℝ (qPos u) (qPos v) ⊆
          {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}) := by
    intro u _hu v _hv _huv ⟨τ, hτ, huv_τ⟩
    obtain ⟨_, hsub_τ, hsimp_τ, _⟩ := hDTris_props τ hτ
    have hu_in_τ : u ∈ dTriFinset τ := huv_τ (by simp)
    have hv_in_τ : v ∈ dTriFinset τ := huv_τ (by simp)
    constructor
    · rintro ⟨f, hf_bdry, huv_f⟩ p ⟨a, b, ha, hb, hab, rfl⟩
      have hu_f : u ∈ f := huv_f (by simp)
      have hv_f : v ∈ f := huv_f (by simp)
      have hp_eq : a • qPos u + b • qPos v + (0 : ℝ) • qPos u = a • qPos u + b • qPos v := by
        simp
      have haff := (hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        u hu_in_τ v hv_in_τ u hu_in_τ a b 0 ha hb le_rfl (by linarith)
      rw [hp_eq] at haff
      refine ⟨haff.1, ?_⟩
      rw [← hBdry_g1 (a • qPos u + b • qPos v) haff.1]
      refine ⟨f, hf_bdry, ?_⟩
      rw [haff.2]
      exact hConv3_mem_simp K₁.n f u v u a b 0 hu_f hv_f hu_f ha hb le_rfl (by linarith)
    · intro hseg
      let p_mid := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      have hmid_seg : p_mid ∈ segment ℝ (qPos u) (qPos v) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      obtain ⟨hmid_sq, hmid_max⟩ := hseg hmid_seg
      have hmid_bdry : g₁ p_mid ∈ K₁.bdryCarrier := (hBdry_g1 p_mid hmid_sq).mpr hmid_max
      rcases hmid_bdry with ⟨f, hf_bdry, hmid_f⟩
      have hmid_eq : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v + (0 : ℝ) • qPos u = p_mid := by
        simp [p_mid]
      have haff := (hSimpAff (dTriFinset τ) hsimp_τ hsub_τ).2
        u hu_in_τ v hv_in_τ u hu_in_τ (1 / 2) (1 / 2) 0
        (by norm_num) (by norm_num) le_rfl (by norm_num)
      rw [hmid_eq] at haff
      have hu_f : u ∈ f := by
        by_contra hu_not_f
        have h0 := hmid_f.2.2 u hu_not_f
        rw [haff.2] at h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, zero_mul, add_zero] at h0
        have hv_nonneg : 0 ≤ (1 / 2 : ℝ) * (if u = v then 1 else 0) := by
          split_ifs <;> norm_num
        linarith
      have hv_f : v ∈ f := by
        by_contra hv_not_f
        have h0 := hmid_f.2.2 v hv_not_f
        rw [haff.2] at h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hVertEval,
          ↓reduceIte, zero_mul, add_zero] at h0
        have hu_nonneg : 0 ≤ (1 / 2 : ℝ) * (if v = u then 1 else 0) := by
          split_ifs <;> norm_num
        linarith
      refine ⟨f, hf_bdry, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu_f
      · exact hv_f

  have hMesh : ∀ u ∈ DVerts, ∀ w ∈ K₁.closedStar u,
      ∀ i : Fin K.n, |ι₁ w i - g (qPos u) i| ≤ 1 / (M_grid : ℝ) := by
    intro u hu w ⟨t₁, ht₁, hu_t₁, hw_t₁⟩ i
    obtain ⟨t_cut, ht_cut, hSub_sd⟩ := hSimp_sd t₁ ht₁
    have hw_cut : ι_sd w ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hSub_sd (Set.mem_image_of_mem _ hw_t₁)
    have heu_t₁ : simpBarycenter K₁.n {u} ∈ simplexCarrier K₁.n (tetFinset t₁) :=
      hBary_mem_simp K₁.n {u} (tetFinset t₁)
        (Finset.singleton_nonempty u) (Finset.singleton_subset_iff.mpr hu_t₁)
    have heu_cut : ι_sd (simpBarycenter K₁.n {u}) ∈ simplexCarrier K_cut.n (tetFinset t_cut) :=
      hSub_sd (Set.mem_image_of_mem _ heu_t₁)
    rw [hqPos_g u hu]
    exact hGridMesh t_cut ht_cut (ι_sd w) hw_cut (ι_sd (simpBarycenter K₁.n {u})) heu_cut i

  exact ⟨DVerts, qPos, dTris, g₁, hSqTri₁, hInj_qPos, hDVerts_iff, hG4, hLift_g,
    hFull1_dTris, hFull2, hFull3, hBdryVert_iff, hBdryEdge_iff, hMesh⟩

