import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part35
import Submission.ConwayDiagram.SharedPL.Part44

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slice_bdry_isolation_and_local_links : ∀ (M : Set R3) (K : CombMan3)
      (tris_D : List (Finset (Fin K.n))),
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      SliceBdryEdgesSpec K tris_D ∧ SliceLocalDiskProps K tris_D :=
by
  intro M K tris_D hValid hFaces hDisk
  have hEuler2 : Simplicial2EulerLeOneProp := simplicial_2complex_f2_euler_le_one
  have hIso : ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
      (∃ a ∈ sdIntVerts K.n tris_D, a ⊆ f_b) → f_b ∈ tris_D := by
    classical
    have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
      intro t ht
      have hdet : 0 < det3Vec (K.pos t.2.1 - K.pos t.1)
          (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) :=
        hValid.2.2.2.1 t ht
      have h0_apply : ∀ i : Fin 3, (0 : R3) i = 0 := fun _ => rfl
      have hne01 : t.1 ≠ t.2.1 := by
        intro heq
        have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
            (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          rw [← heq, sub_self]
          simp only [det3Vec, h0_apply]; ring
        linarith
      have hne02 : t.1 ≠ t.2.2.1 := by
        intro heq
        have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
            (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          rw [← heq, sub_self]
          simp only [det3Vec, h0_apply]; ring
        linarith
      have hne03 : t.1 ≠ t.2.2.2 := by
        intro heq
        have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
            (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          rw [← heq, sub_self]
          simp only [det3Vec, h0_apply]; ring
        linarith
      have hne12 : t.2.1 ≠ t.2.2.1 := by
        intro heq
        have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
            (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          rw [heq]; unfold det3Vec; ring
        linarith
      have hne13 : t.2.1 ≠ t.2.2.2 := by
        intro heq
        have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
            (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          rw [heq]; unfold det3Vec; ring
        linarith
      have hne23 : t.2.2.1 ≠ t.2.2.2 := by
        intro heq
        have hz : det3Vec (K.pos t.2.1 - K.pos t.1)
            (K.pos t.2.2.1 - K.pos t.1) (K.pos t.2.2.2 - K.pos t.1) = 0 := by
          rw [heq]; unfold det3Vec; ring
        linarith
      dsimp only [tetFinset]
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
          Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]),
          Finset.card_singleton]
    have hBdryHasTet : ∀ g : Finset (Fin K.n), K.isBdryFace g →
        ∃ t ∈ K.tets, g ⊆ tetFinset t := by
      intro g hg
      cases hL : K.tets.filter (fun t => decide (g ⊆ tetFinset t)) with
      | nil =>
        have hlen := hg.2
        rw [hL] at hlen
        simp at hlen
      | cons t rest =>
        have ht_mem : t ∈ K.tets.filter (fun t => decide (g ⊆ tetFinset t)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at ht_mem
        exact ⟨t, ht_mem.1, of_decide_eq_true ht_mem.2⟩
    intro f_b hfb ⟨a, ha_int, ha_sub_fb⟩
    rcases Finset.mem_sdiff.mp ha_int with ⟨ha_disk, ha_not_bdry⟩
    rcases (Finset.mem_filter.mp ha_disk).2 with ⟨ha_ne, f_D, hf_D, ha_sub_fD⟩
    have hfD_card : f_D.card = 3 := hDisk.2.2.1 f_D hf_D
    have ha_ge1 : 1 ≤ a.card := Finset.one_le_card.mpr ha_ne
    have ha_le3 : a.card ≤ 3 := hfD_card ▸ Finset.card_le_card ha_sub_fD
    obtain ⟨t_fb, ht_fb, hfb_sub_t⟩ := hBdryHasTet f_b hfb
    have hCases : a.card = 3 ∨ a.card = 2 ∨ a.card = 1 := by omega
    rcases hCases with ha3 | ha2 | ha1
    · 
      have ha_eq_fD : a = f_D := Finset.eq_of_subset_of_card_le ha_sub_fD (by omega)
      have ha_eq_fb : a = f_b := Finset.eq_of_subset_of_card_le ha_sub_fb (by linarith [hfb.1])
      rwa [← ha_eq_fb, ha_eq_fD]
    · 
      have ha_edge : a ∈ surf2Edges K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, f_D, hf_D, ha_sub_fD⟩
      have ha_not_bdryE : a ∉ surf2BdryEdges K.n tris_D := by
        intro hbe
        exact ha_not_bdry (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne, a, hbe, Finset.Subset.refl a⟩)
      have hlen_Da : (tris_D.filter (fun f => decide (a ⊆ f))).length = 2 := by
        rcases hDisk.2.2.2.1 a ha_edge with h1 | h2
        · exfalso
          exact ha_not_bdryE (Finset.mem_filter.mpr ⟨ha_edge, h1⟩)
        · exact h2
      let L_a := tris_D.filter (fun f => decide (a ⊆ f))
      have hLa_nodup : L_a.Nodup := hDisk.2.1.filter _
      let D_a : Finset (Finset (Fin K.n)) := L_a.toFinset
      have hDa_card : D_a.card = 2 := by
        dsimp only [D_a, L_a]
        rw [List.toFinset_card_of_nodup hLa_nodup, hlen_Da]
      let B_a : Finset (Finset (Fin K.n)) :=
        Finset.univ.filter (fun g => K.isBdryFace g ∧ a ⊆ g)
      have hDa_sub_Ba : D_a ⊆ B_a := by
        intro g hg
        have hg_mem : g ∈ L_a := List.mem_toFinset.mp hg
        rw [List.mem_filter] at hg_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFaces g hg_mem.1, of_decide_eq_true hg_mem.2⟩
      have ha_simp : K.isSimplexOf a := ⟨ha_ne, t_fb, ht_fb, Finset.Subset.trans ha_sub_fb hfb_sub_t⟩
      have hEdgeLink := hValid.2.2.2.2.2.2.1 a ha2 ha_simp
      let lkEdges := (K.tets.filter (fun t => decide (a ⊆ tetFinset t))).map (fun t => tetFinset t \ a)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let E_1 := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
      have hE1_card : E_1.card = 2 := (hEdgeLink.2.1 ⟨f_b, hfb, ha_sub_fb⟩).1
      have hBa_sub_img : B_a ⊆ E_1.image (fun u => insert u a) := by
        intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hg_bdry, ha_g⟩
        have hga_card : (g \ a).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ha_g, hg_bdry.1, ha2]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hga_card
        have hu_mem : u ∈ g \ a := by rw [hu_eq]; exact Finset.mem_singleton_self u
        rcases Finset.mem_sdiff.mp hu_mem with ⟨hu_g, hu_not_a⟩
        have hg_ins : insert u a = g := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_insert.mp hx with rfl | hxa
            · exact hu_g
            · exact ha_g hxa
          · intro hxg
            by_cases hxa : x ∈ a
            · exact Finset.mem_insert_of_mem hxa
            · have hxs : x ∈ g \ a := Finset.mem_sdiff.mpr ⟨hxg, hxa⟩
              rw [hu_eq] at hxs
              rw [Finset.mem_singleton.mp hxs]
              exact Finset.mem_insert_self u a
        have hlen_u : (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
          dsimp only [lkEdges]
          rw [List.filter_map, List.length_map, List.filter_filter]
          have hpred : (fun t : Fin K.n × Fin K.n × Fin K.n × Fin K.n =>
              (decide (u ∈ tetFinset t \ a) && decide (a ⊆ tetFinset t))) =
              (fun t => decide (g ⊆ tetFinset t)) := by
            funext t
            rw [← hg_ins]
            by_cases hsub : insert u a ⊆ tetFinset t
            · rcases Finset.insert_subset_iff.mp hsub with ⟨hut, hat⟩
              have hus : u ∈ tetFinset t \ a := Finset.mem_sdiff.mpr ⟨hut, hu_not_a⟩
              simp [hsub, hus, hat]
            · have hnot : ¬ (u ∈ tetFinset t \ a ∧ a ⊆ tetFinset t) := by
                rintro ⟨hus, hat⟩
                exact hsub (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hus).1, hat⟩)
              by_cases hus : u ∈ tetFinset t \ a <;> by_cases hat : a ⊆ tetFinset t
              · exact absurd ⟨hus, hat⟩ hnot
              · simp [hsub, hus, hat]
              · simp [hsub, hus, hat]
              · simp [hsub, hus, hat]
          simp only [Function.comp_def]
          rw [hpred]
          exact hg_bdry.2
        have hu_lkV : u ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases hLu : lkEdges.filter (fun s => decide (u ∈ s)) with
          | nil => rw [hLu] at hlen_u; simp at hlen_u
          | cons s rest =>
            have hs : s ∈ lkEdges.filter (fun s => decide (u ∈ s)) := by
              rw [hLu]; exact List.mem_cons_self
            rw [List.mem_filter] at hs
            exact ⟨s, hs.1, of_decide_eq_true hs.2⟩
        have hu_E1 : u ∈ E_1 := Finset.mem_filter.mpr ⟨hu_lkV, hlen_u⟩
        exact Finset.mem_image.mpr ⟨u, hu_E1, hg_ins⟩
      have hBa_le2 : B_a.card ≤ 2 :=
        le_trans (Finset.card_le_card hBa_sub_img) (le_trans Finset.card_image_le (le_of_eq hE1_card))
      have hEq_Da_Ba : D_a = B_a :=
        Finset.eq_of_subset_of_card_le hDa_sub_Ba (by omega)
      have hfb_Ba : f_b ∈ B_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb, ha_sub_fb⟩
      rw [← hEq_Da_Ba] at hfb_Ba
      exact (List.mem_filter.mp (List.mem_toFinset.mp hfb_Ba)).1
    · 
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp ha1
      have hv_fb : v ∈ f_b := Finset.singleton_subset_iff.mp ha_sub_fb
      have hv_fD : v ∈ f_D := Finset.singleton_subset_iff.mp ha_sub_fD
      have hv_surfV : v ∈ surf2Verts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_D, hf_D, hv_fD⟩
      have hv_not_bdryD : ¬ ∃ e ∈ surf2BdryEdges K.n tris_D, v ∈ e := by
        rintro ⟨e, he, hve⟩
        exact ha_not_bdry (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.singleton_nonempty v, e, he, Finset.singleton_subset_iff.mpr hve⟩)
      by_contra hfb_not_D
      let lkTris : List (Finset (Fin K.n)) :=
        (K.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
      let lkEdgesSet : Finset (Finset (Fin K.n)) :=
        (Finset.univ : Finset (Finset (Fin K.n))).filter (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts : Finset (Fin K.n) := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      have hVLink := hValid.2.2.2.2.2.2.2.1 v
      have hLkConn : IsSimpleGraphConn lkVerts lkTris := hVLink.1
      have hLkEuler : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 :=
        hVLink.2.1 ⟨f_b, hfb, hv_fb⟩
      let D_v : List (Finset (Fin K.n)) := tris_D.filter (fun f => decide (v ∈ f))
      let verts_hat : Finset (Fin K.n) := insert v lkVerts
      let tris_hat : List (Finset (Fin K.n)) := lkTris ++ D_v
      have hInsSdiff : ∀ {s : Finset (Fin K.n)}, v ∈ s → insert v (s \ {v}) = s := by
        intro s hvs
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [hvs, hx],
          fun hx => by by_cases h : x = v; exacts [Or.inl h, Or.inr ⟨hx, h⟩]⟩
      have hv_not_lkTris : ∀ f' ∈ lkTris, v ∉ f' := by
        intro f' hf' hvf'
        rcases List.mem_map.mp hf' with ⟨t, _, rfl⟩
        exact (Finset.mem_sdiff.mp hvf').2 (Finset.mem_singleton_self v)
      have hv_not_lkVerts : v ∉ lkVerts := by
        intro hv_lk
        rcases (Finset.mem_filter.mp hv_lk).2 with ⟨f', hf', hvf'⟩
        exact hv_not_lkTris f' hf' hvf'
      have hlkTris_nodup : lkTris.Nodup := by
        have hEqMap : lkTris = ((K.tets.filter (fun t => decide (v ∈ tetFinset t))).map tetFinset).map
            (fun s => s \ {v}) := by
          dsimp only [lkTris]; rw [List.map_map]; rfl
        rw [hEqMap]
        have hSubNodup : ((K.tets.filter (fun t => decide (v ∈ tetFinset t))).map tetFinset).Nodup :=
          hValid.2.1.sublist ((List.filter_sublist).map tetFinset)
        refine hSubNodup.map_on ?_
        intro s₁ hs₁ s₂ hs₂ hEq
        rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
        have hv1 : v ∈ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hv2 : v ∈ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        calc tetFinset t₁ = insert v (tetFinset t₁ \ {v}) := (hInsSdiff hv1).symm
          _ = insert v (tetFinset t₂ \ {v}) := by rw [hEq]
          _ = tetFinset t₂ := hInsSdiff hv2
      have hDv_nodup : D_v.Nodup := hDisk.2.1.filter _
      have hTrisHat_nodup : tris_hat.Nodup := by
        refine List.Nodup.append hlkTris_nodup hDv_nodup ?_
        intro f hf1 hf2
        exact hv_not_lkTris f hf1 (of_decide_eq_true (List.mem_filter.mp hf2).2)
      have hTrisHat_card_sub : ∀ f ∈ tris_hat, f.card = 3 ∧ f ⊆ verts_hat := by
        intro f hf
        rcases List.mem_append.mp hf with hflk | hfDv
        · rcases List.mem_map.mp hflk with ⟨t, ht_f, rfl⟩
          rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
          have hvt : v ∈ tetFinset t := of_decide_eq_true hvt_b
          have hc3 : (tetFinset t \ {v}).card = 3 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvt),
                hTetCard4 t ht, Finset.card_singleton]
          refine ⟨hc3, ?_⟩
          intro u hu
          exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ {v}, hflk, hu⟩)
        · rcases List.mem_filter.mp hfDv with ⟨hf_memD, hvf_b⟩
          have hvf : v ∈ f := of_decide_eq_true hvf_b
          obtain ⟨t, ht, hf_sub_t⟩ := hBdryHasTet f (hFaces f hf_memD)
          have hvt : v ∈ tetFinset t := hf_sub_t hvf
          have hlk_mem : tetFinset t \ {v} ∈ lkTris :=
            List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
          refine ⟨hDisk.2.2.1 f hf_memD, ?_⟩
          intro u hu
          by_cases huv : u = v
          · rw [huv]; exact Finset.mem_insert_self v lkVerts
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              tetFinset t \ {v}, hlk_mem, Finset.mem_sdiff.mpr ⟨hf_sub_t hu, ?_⟩⟩)
            simpa using huv
      have hConnHat : IsSimpleGraphConn verts_hat tris_hat := by
        let R_hat : Fin K.n → Fin K.n → Prop := fun x y => ∃ c ∈ tris_hat, x ∈ c ∧ y ∈ c
        let R_lk : Fin K.n → Fin K.n → Prop := fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c
        have hMono : ∀ {x y : Fin K.n},
            Relation.ReflTransGen R_lk x y → Relation.ReflTransGen R_hat x y := by
          intro x y hxy
          induction hxy with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hbc ih =>
            rcases hbc with ⟨c, hc, h1, h2⟩
            exact Relation.ReflTransGen.tail ih ⟨c, List.mem_append_left _ hc, h1, h2⟩
        have hSymm : ∀ {x y : Fin K.n},
            Relation.ReflTransGen R_hat x y → Relation.ReflTransGen R_hat y x := by
          intro x y hxy
          induction hxy with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hbc ih =>
            rcases hbc with ⟨c, hc, h1, h2⟩
            exact Relation.ReflTransGen.head ⟨c, hc, h2, h1⟩ ih
        have hfD_Dv : f_D ∈ D_v := List.mem_filter.mpr ⟨hf_D, decide_eq_true hv_fD⟩
        have hfD_hat : f_D ∈ tris_hat := List.mem_append_right _ hfD_Dv
        have hfD_sdiff_pos : 0 < (f_D \ {v}).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_fD),
              hfD_card, Finset.card_singleton]
          omega
        obtain ⟨u₀, hu₀_sdiff⟩ := Finset.card_pos.mp hfD_sdiff_pos
        rcases Finset.mem_sdiff.mp hu₀_sdiff with ⟨hu₀_fD, hu₀_nev⟩
        have hu₀_hat : u₀ ∈ verts_hat := (hTrisHat_card_sub f_D hfD_hat).2 hu₀_fD
        have hu₀_lk : u₀ ∈ lkVerts := by
          rcases Finset.mem_insert.mp hu₀_hat with rfl | hlk
          · exact absurd (Finset.mem_singleton_self u₀) hu₀_nev
          · exact hlk
        have hv_u₀ : Relation.ReflTransGen R_hat v u₀ :=
          Relation.ReflTransGen.single ⟨f_D, hfD_hat, hv_fD, hu₀_fD⟩
        have hTo_u₀ : ∀ x ∈ verts_hat, Relation.ReflTransGen R_hat x u₀ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxlk
          · exact hv_u₀
          · exact hMono (hLkConn.2 x hxlk u₀ hu₀_lk)
        exact ⟨Finset.insert_nonempty v lkVerts, fun x hx y hy =>
          Relation.ReflTransGen.trans (hTo_u₀ x hx) (hSymm (hTo_u₀ y hy))⟩
      have hDualHat : ∀ f₁ ∈ tris_hat, ∀ f₂ ∈ tris_hat,
          Relation.ReflTransGen (fun x y => x ∈ tris_hat ∧ y ∈ tris_hat ∧ (x ∩ y).card = 2) f₁ f₂ := by
        let R_dual : Finset (Fin K.n) → Finset (Fin K.n) → Prop :=
          fun x y => x ∈ tris_hat ∧ y ∈ tris_hat ∧ (x ∩ y).card = 2
        have hDualSymm : ∀ {x y}, Relation.ReflTransGen R_dual x y → Relation.ReflTransGen R_dual y x := by
          intro x y hxy
          induction hxy with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hbc ih =>
            rcases hbc with ⟨hb, hc, hcard⟩
            rw [Finset.inter_comm] at hcard
            exact Relation.ReflTransGen.head ⟨hc, hb, hcard⟩ ih
        have hShareU : ∀ {ga gb : Finset (Fin K.n)} {u : Fin K.n},
            ga ∈ lkTris → gb ∈ lkTris → u ∈ ga → u ∈ gb →
            Relation.ReflTransGen R_dual ga gb := by
          intro ga gb u hga hgb hua hub
          have hu_nev : u ≠ v := fun heq => hv_not_lkTris ga hga (heq ▸ hua)
          let e : Finset (Fin K.n) := {v, u}
          have he_card2 : e.card = 2 := Finset.card_pair hu_nev.symm
          rcases List.mem_map.mp hga with ⟨ta, hta_f, rfl⟩
          rcases List.mem_map.mp hgb with ⟨tb, htb_f, rfl⟩
          have hta : ta ∈ K.tets := (List.mem_filter.mp hta_f).1
          have htb : tb ∈ K.tets := (List.mem_filter.mp htb_f).1
          have hv_ta : v ∈ tetFinset ta := of_decide_eq_true (List.mem_filter.mp hta_f).2
          have hv_tb : v ∈ tetFinset tb := of_decide_eq_true (List.mem_filter.mp htb_f).2
          have he_ta : e ⊆ tetFinset ta := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzu
            · exact hv_ta
            · rw [Finset.mem_singleton.mp hzu]; exact (Finset.mem_sdiff.mp hua).1
          have he_tb : e ⊆ tetFinset tb := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzu
            · exact hv_tb
            · rw [Finset.mem_singleton.mp hzu]; exact (Finset.mem_sdiff.mp hub).1
          have he_simp : K.isSimplexOf e := ⟨⟨v, Finset.mem_insert_self v {u}⟩, ta, hta, he_ta⟩
          let lkEdges_e := (K.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
          let lkVerts_e := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_e, w ∈ s)
          have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e :=
            (hValid.2.2.2.2.2.2.1 e he_card2 he_simp).1
          have hStepW : ∀ (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (w : Fin K.n),
              t₁ ∈ K.tets → e ⊆ tetFinset t₁ → w ∈ tetFinset t₁ \ e →
              t₂ ∈ K.tets → e ⊆ tetFinset t₂ → w ∈ tetFinset t₂ \ e →
              Relation.ReflTransGen R_dual (tetFinset t₁ \ {v}) (tetFinset t₂ \ {v}) := by
            intro t₁ t₂ w ht₁ het₁ hw₁ ht₂ het₂ hw₂
            let g₁ := tetFinset t₁ \ {v}
            let g₂ := tetFinset t₂ \ {v}
            change Relation.ReflTransGen R_dual g₁ g₂
            by_cases hEqG : g₁ = g₂
            · rw [hEqG]
            · have hv₁ : v ∈ tetFinset t₁ := het₁ (Finset.mem_insert_self v {u})
              have hv₂ : v ∈ tetFinset t₂ := het₂ (Finset.mem_insert_self v {u})
              have hg₁_lk : g₁ ∈ lkTris :=
                List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv₁⟩, rfl⟩
              have hg₂_lk : g₂ ∈ lkTris :=
                List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hv₂⟩, rfl⟩
              have hg₁_hat : g₁ ∈ tris_hat := List.mem_append_left _ hg₁_lk
              have hg₂_hat : g₂ ∈ tris_hat := List.mem_append_left _ hg₂_lk
              have hg₁_c3 : g₁.card = 3 := (hTrisHat_card_sub g₁ hg₁_hat).1
              have hg₂_c3 : g₂.card = 3 := (hTrisHat_card_sub g₂ hg₂_hat).1
              have hw_not_e : w ∉ e := (Finset.mem_sdiff.mp hw₁).2
              have hw_nev : w ≠ v := fun h => hw_not_e (h ▸ Finset.mem_insert_self v {u})
              have hw_neu : w ≠ u := fun h =>
                hw_not_e (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
              have huw_sub : ({u, w} : Finset (Fin K.n)) ⊆ g₁ ∩ g₂ := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hzu | hzw
                · rw [hzu]
                  exact Finset.mem_inter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨het₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
                       Finset.notMem_singleton.mpr hu_nev⟩,
                     Finset.mem_sdiff.mpr ⟨het₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
                       Finset.notMem_singleton.mpr hu_nev⟩⟩
                · rw [Finset.mem_singleton.mp hzw]
                  exact Finset.mem_inter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw₁).1, Finset.notMem_singleton.mpr hw_nev⟩,
                     Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw₂).1, Finset.notMem_singleton.mpr hw_nev⟩⟩
              have hge2 : 2 ≤ (g₁ ∩ g₂).card := by
                have hpair : ({u, w} : Finset (Fin K.n)).card = 2 := Finset.card_pair hw_neu.symm
                exact hpair ▸ Finset.card_le_card huw_sub
              have hle3 : (g₁ ∩ g₂).card ≤ 3 := hg₁_c3 ▸ Finset.card_le_card Finset.inter_subset_left
              have hne3 : (g₁ ∩ g₂).card ≠ 3 := by
                intro hc3
                have h1 : g₁ ∩ g₂ = g₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
                have h2 : g₁ ∩ g₂ = g₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                exact hEqG (h1.symm.trans h2)
              exact Relation.ReflTransGen.single ⟨hg₁_hat, hg₂_hat, by omega⟩
          have hWalk_e : ∀ {wa wb : Fin K.n},
              Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_e, x ∈ s ∧ y ∈ s) wa wb →
              ∀ t₁ ∈ K.tets, e ⊆ tetFinset t₁ → wa ∈ tetFinset t₁ \ e →
              ∀ t₂ ∈ K.tets, e ⊆ tetFinset t₂ → wb ∈ tetFinset t₂ \ e →
              Relation.ReflTransGen R_dual (tetFinset t₁ \ {v}) (tetFinset t₂ \ {v}) := by
            intro wa wb hwalk
            induction hwalk with
            | refl =>
              intro t₁ ht₁ het₁ hwa₁ t₂ ht₂ het₂ hwa₂
              exact hStepW t₁ t₂ wa ht₁ het₁ hwa₁ ht₂ het₂ hwa₂
            | tail _ hbc ih =>
              intro t₁ ht₁ het₁ hwa₁ t₂ ht₂ het₂ hwc₂
              rcases hbc with ⟨s, hs_mem, hwb_s, hwc_s⟩
              rcases List.mem_map.mp hs_mem with ⟨tc, htc_f, rfl⟩
              rcases List.mem_filter.mp htc_f with ⟨htc, hetc_b⟩
              have hetc : e ⊆ tetFinset tc := of_decide_eq_true hetc_b
              exact Relation.ReflTransGen.trans
                (ih t₁ ht₁ het₁ hwa₁ tc htc hetc hwb_s)
                (hStepW tc t₂ _ htc hetc hwc_s ht₂ het₂ hwc₂)
          have hpos_a : 0 < (tetFinset ta \ e).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he_ta, hTetCard4 ta hta, he_card2]; omega
          have hpos_b : 0 < (tetFinset tb \ e).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he_tb, hTetCard4 tb htb, he_card2]; omega
          obtain ⟨wa, hwa⟩ := Finset.card_pos.mp hpos_a
          obtain ⟨wb, hwb⟩ := Finset.card_pos.mp hpos_b
          have hwa_lk : wa ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            tetFinset ta \ e, List.mem_map.mpr ⟨ta, List.mem_filter.mpr ⟨hta, decide_eq_true he_ta⟩, rfl⟩, hwa⟩
          have hwb_lk : wb ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            tetFinset tb \ e, List.mem_map.mpr ⟨tb, List.mem_filter.mpr ⟨htb, decide_eq_true he_tb⟩, rfl⟩, hwb⟩
          exact hWalk_e (hConn_e.2 wa hwa_lk wb hwb_lk) ta hta he_ta hwa tb htb he_tb hwb
        have hAllLk : ∀ g₁ ∈ lkTris, ∀ g₂ ∈ lkTris, Relation.ReflTransGen R_dual g₁ g₂ := by
          have hWalkLk : ∀ {ua ub : Fin K.n},
              Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c) ua ub →
              ∀ g₁ ∈ lkTris, ua ∈ g₁ → ∀ g₂ ∈ lkTris, ub ∈ g₂ →
              Relation.ReflTransGen R_dual g₁ g₂ := by
            intro ua ub hwalk
            induction hwalk with
            | refl =>
              intro g₁ hg₁ hu₁ g₂ hg₂ hu₂
              exact hShareU hg₁ hg₂ hu₁ hu₂
            | tail _ hbc ih =>
              intro g₁ hg₁ hu₁ g₂ hg₂ huc₂
              rcases hbc with ⟨gc, hgc, hub_c, huc_c⟩
              exact Relation.ReflTransGen.trans
                (ih g₁ hg₁ hu₁ gc hgc hub_c)
                (hShareU hgc hg₂ huc_c huc₂)
          intro g₁ hg₁ g₂ hg₂
          have hc1 : g₁.card = 3 := (hTrisHat_card_sub g₁ (List.mem_append_left _ hg₁)).1
          have hc2 : g₂.card = 3 := (hTrisHat_card_sub g₂ (List.mem_append_left _ hg₂)).1
          obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < g₁.card)
          obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < g₂.card)
          have hu₁_lk : u₁ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁, hg₁, hu₁⟩
          have hu₂_lk : u₂ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₂, hg₂, hu₂⟩
          exact hWalkLk (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) g₁ hg₁ hu₁ g₂ hg₂ hu₂
        have hToLk : ∀ f ∈ tris_hat, ∃ g ∈ lkTris, Relation.ReflTransGen R_dual f g := by
          intro f hf
          rcases List.mem_append.mp hf with hflk | hfDv
          · exact ⟨f, hflk, Relation.ReflTransGen.refl⟩
          · rcases List.mem_filter.mp hfDv with ⟨hf_memD, hvf_b⟩
            have hvf : v ∈ f := of_decide_eq_true hvf_b
            obtain ⟨t, ht, hf_sub_t⟩ := hBdryHasTet f (hFaces f hf_memD)
            have hvt : v ∈ tetFinset t := hf_sub_t hvf
            let g := tetFinset t \ {v}
            have hg_lk : g ∈ lkTris :=
              List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
            have hIntEq : f ∩ g = f \ {v} := by
              ext z
              simp only [g, Finset.mem_inter, Finset.mem_sdiff]
              exact ⟨fun ⟨hzf, _, hzn⟩ => ⟨hzf, hzn⟩, fun ⟨hzf, hzn⟩ => ⟨hzf, hf_sub_t hzf, hzn⟩⟩
            have hIntCard : (f ∩ g).card = 2 := by
              rw [hIntEq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvf),
                  hDisk.2.2.1 f hf_memD, Finset.card_singleton]
            exact ⟨g, hg_lk, Relation.ReflTransGen.single ⟨hf, List.mem_append_left _ hg_lk, hIntCard⟩⟩
        intro f₁ hf₁ f₂ hf₂
        obtain ⟨g₁, hg₁, hw₁⟩ := hToLk f₁ hf₁
        obtain ⟨g₂, hg₂, hw₂⟩ := hToLk f₂ hf₂
        exact Relation.ReflTransGen.trans hw₁
          (Relation.ReflTransGen.trans (hAllLk g₁ hg₁ g₂ hg₂) (hDualSymm hw₂))
      have hLkFilterNotV : ∀ e : Finset (Fin K.n), v ∉ e →
          (lkTris.filter (fun f => decide (e ⊆ f))).length =
            (K.tets.filter (fun t => decide (insert v e ⊆ tetFinset t))).length := by
        intro e hv_ne
        dsimp only [lkTris]
        rw [List.filter_map, List.length_map, List.filter_filter]
        have hpred : (fun t : Fin K.n × Fin K.n × Fin K.n × Fin K.n =>
            (decide (e ⊆ tetFinset t \ {v}) && decide (v ∈ tetFinset t))) =
            (fun t => decide (insert v e ⊆ tetFinset t)) := by
          funext t
          by_cases hsub : insert v e ⊆ tetFinset t
          · rcases Finset.insert_subset_iff.mp hsub with ⟨hvt, het⟩
            have hes : e ⊆ tetFinset t \ {v} := fun z hze =>
              Finset.mem_sdiff.mpr ⟨het hze, Finset.notMem_singleton.mpr (fun hzv => hv_ne (hzv ▸ hze))⟩
            simp [hsub, hes, hvt]
          · have hnot : ¬ (e ⊆ tetFinset t \ {v} ∧ v ∈ tetFinset t) := by
              rintro ⟨hes, hvt⟩
              exact hsub (Finset.insert_subset_iff.mpr ⟨hvt, fun z hze => (Finset.mem_sdiff.mp (hes hze)).1⟩)
            by_cases hes : e ⊆ tetFinset t \ {v} <;> by_cases hvt : v ∈ tetFinset t <;>
              simp_all
        simp only [Function.comp_def]
        rw [hpred]
      have hDvFilterNotV : ∀ e : Finset (Fin K.n), e.card = 2 → v ∉ e →
          (insert v e ∉ tris_D → (D_v.filter (fun f => decide (e ⊆ f))).length = 0) ∧
          (D_v.filter (fun f => decide (e ⊆ f))).length ≤ 1 := by
        intro e he2 hv_ne
        have hfe3 : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hv_ne, he2]
        have hSubSingle : (D_v.filter (fun f => decide (e ⊆ f))).toFinset ⊆ {insert v e} := by
          intro f hf
          have hfm : f ∈ D_v.filter (fun f => decide (e ⊆ f)) := List.mem_toFinset.mp hf
          rcases List.mem_filter.mp hfm with ⟨hfDv, hef_b⟩
          rcases List.mem_filter.mp hfDv with ⟨hfD, hvf_b⟩
          have hsub : insert v e ⊆ f :=
            Finset.insert_subset_iff.mpr ⟨of_decide_eq_true hvf_b, of_decide_eq_true hef_b⟩
          have heq : insert v e = f :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hDisk.2.2.1 f hfD, hfe3])
          exact Finset.mem_singleton.mpr heq.symm
        have hNodupF : (D_v.filter (fun f => decide (e ⊆ f))).Nodup := hDv_nodup.filter _
        have hLenEq : (D_v.filter (fun f => decide (e ⊆ f))).length =
            ((D_v.filter (fun f => decide (e ⊆ f))).toFinset).card :=
          (List.toFinset_card_of_nodup hNodupF).symm
        refine ⟨?_, ?_⟩
        · intro hnot
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro f hfDv hdec
          have hfm : f ∈ D_v.filter (fun f => decide (e ⊆ f)) :=
            List.mem_filter.mpr ⟨hfDv, hdec⟩
          have hfeq : f = insert v e := Finset.mem_singleton.mp (hSubSingle (List.mem_toFinset.mpr hfm))
          exact hnot (hfeq ▸ (List.mem_filter.mp hfDv).1)
        · rw [hLenEq]
          exact le_trans (Finset.card_le_card hSubSingle) (by simp)
      have hEdgeLe2 : ∀ e : Finset (Fin K.n), e.card = 2 → (∃ f ∈ tris_hat, e ⊆ f) →
          (tris_hat.filter (fun f => decide (e ⊆ f))).length ≤ 2 := by
        intro e he2 ⟨f₀, hf₀, hef₀⟩
        dsimp only [tris_hat]
        rw [List.filter_append, List.length_append]
        by_cases hve : v ∈ e
        · have hlk0 : (lkTris.filter (fun f => decide (e ⊆ f))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f' hf' hdec
            exact hv_not_lkTris f' hf' ((of_decide_eq_true hdec) hve)
          have hDvEq : D_v.filter (fun f => decide (e ⊆ f)) = tris_D.filter (fun f => decide (e ⊆ f)) := by
            dsimp only [D_v]
            rw [List.filter_filter]
            congr 1
            funext f
            by_cases hef : e ⊆ f
            · have hvf : v ∈ f := hef hve
              simp [hef, hvf]
            · simp [hef]
          rw [hlk0, zero_add, hDvEq]
          rcases List.mem_append.mp hf₀ with hflk | hfDv
          · exact absurd (hef₀ hve) (hv_not_lkTris f₀ hflk)
          · have he_edgeD : e ∈ surf2Edges K.n tris_D :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f₀, (List.mem_filter.mp hfDv).1, hef₀⟩
            rcases hDisk.2.2.2.1 e he_edgeD with h1 | h2 <;> omega
        · rw [hLkFilterNotV e hve]
          have hDvProps := hDvFilterNotV e he2 hve
          by_cases hfe_D : insert v e ∈ tris_D
          · have hbdry := (hFaces (insert v e) hfe_D).2
            have hle1 := hDvProps.2
            omega
          · rw [hDvProps.1 hfe_D, add_zero]
            by_cases hHasTet : ∃ t ∈ K.tets, insert v e ⊆ tetFinset t
            · have hfe3 : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hve, he2]
              have hSimp : K.isSimplexOf (insert v e) :=
                ⟨Finset.insert_nonempty v e, hHasTet⟩
              rcases hValid.2.2.2.2.2.1 (insert v e) hfe3 hSimp with h1 | h2 <;> omega
            · have h0 : (K.tets.filter (fun t => decide (insert v e ⊆ tetFinset t))).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro t ht hdec
                exact hHasTet ⟨t, ht, of_decide_eq_true hdec⟩
              omega
      have hHasBdryEdge : ∃ e₀ : Finset (Fin K.n), e₀.card = 2 ∧
          (tris_hat.filter (fun f => decide (e₀ ⊆ f))).length = 1 := by
        let e₀ := f_b \ {v}
        have he₀_card : e₀.card = 2 := by
          dsimp only [e₀]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_fb),
              hfb.1, Finset.card_singleton]
        have hv_not_e₀ : v ∉ e₀ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self v)
        have hins_e₀ : insert v e₀ = f_b := hInsSdiff hv_fb
        refine ⟨e₀, he₀_card, ?_⟩
        dsimp only [tris_hat]
        rw [List.filter_append, List.length_append, hLkFilterNotV e₀ hv_not_e₀,
            (hDvFilterNotV e₀ he₀_card hv_not_e₀).1 (hins_e₀.symm ▸ hfb_not_D),
            hins_e₀, hfb.2, add_zero]
      have hEulerBound := hEuler2 verts_hat tris_hat hTrisHat_nodup hTrisHat_card_sub
        hConnHat hDualHat hEdgeLe2 hHasBdryEdge
      dsimp only at hEulerBound
      let edgesSet_hat := (Finset.univ : Finset (Finset (Fin K.n))).filter
        (fun e => e.card = 2 ∧ ∃ f ∈ tris_hat, e ⊆ f)
      have hVertsCard : verts_hat.card = lkVerts.card + 1 :=
        Finset.card_insert_of_notMem hv_not_lkVerts
      have hTrisLen : tris_hat.length = lkTris.length + D_v.length := List.length_append
      have hEdgesNotV : edgesSet_hat.filter (fun e => v ∉ e) = lkEdgesSet := by
        ext e
        simp only [edgesSet_hat, lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨he2, f, hf, hef⟩, hvne⟩
          refine ⟨he2, ?_⟩
          rcases List.mem_append.mp hf with hflk | hfDv
          · exact ⟨f, hflk, hef⟩
          · rcases List.mem_filter.mp hfDv with ⟨hfD, hvf_b⟩
            obtain ⟨t, ht, hft⟩ := hBdryHasTet f (hFaces f hfD)
            have hvt : v ∈ tetFinset t := hft (of_decide_eq_true hvf_b)
            refine ⟨tetFinset t \ {v},
              List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩, ?_⟩
            intro z hze
            exact Finset.mem_sdiff.mpr ⟨hft (hef hze),
              Finset.notMem_singleton.mpr (fun hzv => hvne (hzv ▸ hze))⟩
        · rintro ⟨he2, f', hf', hef'⟩
          exact ⟨⟨he2, f', List.mem_append_left _ hf', hef'⟩,
            fun hve => hv_not_lkTris f' hf' (hef' hve)⟩
      let lkEdges_D := D_v.map (fun f => f \ {v})
      let lkVerts_D := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_D, u ∈ s)
      have hDeg2_D : ∀ u ∈ lkVerts_D, (lkEdges_D.filter (fun s => decide (u ∈ s))).length = 2 :=
        (hDisk.2.2.2.2.1 v hv_surfV).2.2 hv_not_bdryD
      have hEdgesWithV : edgesSet_hat.filter (fun e => v ∈ e) =
          lkVerts_D.image (fun u => ({v, u} : Finset (Fin K.n))) := by
        ext e
        simp only [edgesSet_hat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨he2, f, hf, hef⟩, hve⟩
          rcases List.mem_append.mp hf with hflk | hfDv
          · exact absurd (hef hve) (hv_not_lkTris f hflk)
          · have hev1 : (e \ {v}).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hve),
                  he2, Finset.card_singleton]
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hev1
            have hu_sdiff : u ∈ e \ {v} := by rw [hu_eq]; exact Finset.mem_singleton_self u
            rcases Finset.mem_sdiff.mp hu_sdiff with ⟨hue, hu_nev⟩
            have hu_lkD : u ∈ lkVerts_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              f \ {v}, List.mem_map.mpr ⟨f, hfDv, rfl⟩, Finset.mem_sdiff.mpr ⟨hef hue, hu_nev⟩⟩
            refine ⟨u, hu_lkD, ?_⟩
            ext z
            constructor
            · intro hz
              rcases Finset.mem_insert.mp hz with rfl | hzu
              · exact hve
              · rw [Finset.mem_singleton.mp hzu]; exact hue
            · intro hze
              by_cases hzv : z = v
              · rw [hzv]; exact Finset.mem_insert_self v {u}
              · have hzs : z ∈ e \ {v} := Finset.mem_sdiff.mpr ⟨hze, Finset.notMem_singleton.mpr hzv⟩
                rw [hu_eq] at hzs
                exact Finset.mem_insert_of_mem hzs
        · rintro ⟨u, hu_lkD, rfl⟩
          rcases (Finset.mem_filter.mp hu_lkD).2 with ⟨s, hs_mem, hus⟩
          rcases List.mem_map.mp hs_mem with ⟨f, hfDv, rfl⟩
          rcases Finset.mem_sdiff.mp hus with ⟨huf, hu_nev⟩
          have hvf : v ∈ f := of_decide_eq_true (List.mem_filter.mp hfDv).2
          have huv_ne : v ≠ u := fun h => hu_nev (Finset.mem_singleton.mpr h.symm)
          refine ⟨⟨Finset.card_pair huv_ne, f, List.mem_append_right _ hfDv, ?_⟩,
            Finset.mem_insert_self v {u}⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzu
          · exact hvf
          · rw [Finset.mem_singleton.mp hzu]; exact huf
      have hInjPair : Set.InjOn (fun u : Fin K.n => ({v, u} : Finset (Fin K.n))) ↑lkVerts_D := by
        intro u₁ hu₁ u₂ hu₂ hEq
        dsimp only at hEq
        rcases (Finset.mem_filter.mp hu₁).2 with ⟨s₁, hs₁, hus₁⟩
        rcases List.mem_map.mp hs₁ with ⟨f₁, _, rfl⟩
        have hu₁_nev : u₁ ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hus₁).2
        have hmem : u₁ ∈ ({v, u₂} : Finset (Fin K.n)) := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp hmem with rfl | hu₁₂
        · exact absurd rfl hu₁_nev
        · exact Finset.mem_singleton.mp hu₁₂
      have hEdgesWithV_card : (edgesSet_hat.filter (fun e => v ∈ e)).card = lkVerts_D.card := by
        rw [hEdgesWithV, Finset.card_image_of_injOn hInjPair]
      have hlkEdgesD_nodup : lkEdges_D.Nodup := by
        refine hDv_nodup.map_on ?_
        intro f₁ hf₁ f₂ hf₂ hEq
        have hv1 : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hv2 : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        calc f₁ = insert v (f₁ \ {v}) := (hInsSdiff hv1).symm
          _ = insert v (f₂ \ {v}) := by rw [hEq]
          _ = f₂ := hInsSdiff hv2
      let S_D : Finset (Finset (Fin K.n)) := lkEdges_D.toFinset
      have hSD_card : S_D.card = D_v.length := by
        dsimp only [S_D, lkEdges_D]
        rw [List.toFinset_card_of_nodup hlkEdgesD_nodup, List.length_map]
      have hDoubleCount : lkVerts_D.card = D_v.length := by
        have hSumU : (∑ u ∈ lkVerts_D, ∑ s ∈ S_D, if u ∈ s then (1 : ℕ) else 0) =
            2 * lkVerts_D.card := by
          have hEachU : ∀ u ∈ lkVerts_D, (∑ s ∈ S_D, if u ∈ s then (1 : ℕ) else 0) = 2 := by
            intro u hu
            rw [← Finset.card_filter]
            have hToFinEq : S_D.filter (fun s => u ∈ s) =
                (lkEdges_D.filter (fun s => decide (u ∈ s))).toFinset := by
              ext s
              simp only [S_D, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            rw [hToFinEq, List.toFinset_card_of_nodup (hlkEdgesD_nodup.filter _), hDeg2_D u hu]
          rw [Finset.sum_congr rfl hEachU, Finset.sum_const, smul_eq_mul, mul_comm]
        have hSumS : (∑ s ∈ S_D, ∑ u ∈ lkVerts_D, if u ∈ s then (1 : ℕ) else 0) =
            2 * S_D.card := by
          have hEachS : ∀ s ∈ S_D, (∑ u ∈ lkVerts_D, if u ∈ s then (1 : ℕ) else 0) = 2 := by
            intro s hs
            rw [← Finset.card_filter]
            have hs_mem : s ∈ lkEdges_D := List.mem_toFinset.mp hs
            have hs_sub : lkVerts_D.filter (fun u => u ∈ s) = s := by
              ext u
              simp only [lkVerts_D, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨_, hus⟩ => hus, fun hus => ⟨⟨s, hs_mem, hus⟩, hus⟩⟩
            rw [hs_sub]
            rcases List.mem_map.mp hs_mem with ⟨f, hfDv, rfl⟩
            rcases List.mem_filter.mp hfDv with ⟨hfD, hvf_b⟩
            rw [Finset.card_sdiff,
                Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (of_decide_eq_true hvf_b)),
                hDisk.2.2.1 f hfD, Finset.card_singleton]
          rw [Finset.sum_congr rfl hEachS, Finset.sum_const, smul_eq_mul, mul_comm]
        have hComm : (∑ u ∈ lkVerts_D, ∑ s ∈ S_D, if u ∈ s then (1 : ℕ) else 0) =
            ∑ s ∈ S_D, ∑ u ∈ lkVerts_D, if u ∈ s then (1 : ℕ) else 0 := Finset.sum_comm
        rw [hSumU, hSumS, hSD_card] at hComm
        omega
      have hEdgesCard : edgesSet_hat.card = lkEdgesSet.card + D_v.length := by
        have hSplit := Finset.card_filter_add_card_filter_not (s := edgesSet_hat) (p := fun e => v ∈ e)
        rw [hEdgesWithV_card, hEdgesNotV, hDoubleCount] at hSplit
        omega
      change (verts_hat.card : ℤ) - (edgesSet_hat.card : ℤ) + (tris_hat.length : ℤ) ≤ 1 at hEulerBound
      rw [hVertsCard, hEdgesCard, hTrisLen] at hEulerBound
      push_cast at hEulerBound
      linarith
  obtain ⟨hBdryEdges, hNe, hNodup, hCard3, hEdgeDeg⟩ :=
    slice_tris_edges_and_bdry_spec M K tris_D hValid hFaces hDisk hIso
  have hSpec : SliceBdryEdgesSpec K tris_D := ⟨hIso, hBdryEdges⟩
  have hVertLinks :=
    slice_vertex_links_disk_props M K tris_D hValid hFaces hDisk hSpec hCard3 hEdgeDeg
  have hConn :=
    slice_one_skeleton_connected M K tris_D hValid hFaces hDisk
  exact ⟨hSpec, hNe, hNodup, hCard3, hEdgeDeg, hVertLinks, hConn⟩


theorem slice_join_euler_characteristic : ∀ (M : Set R3) (K : CombMan3)
      (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
      IsValidCombMan3 M K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsBdryCycleWalk2 K.n tris_D cyc_D →
      ((surf2Verts (sliceN K tris_D) (sliceTris K tris_D)).card : ℤ) -
        ((surf2Edges (sliceN K tris_D) (sliceTris K tris_D)).card : ℤ) +
        ((sliceTris K tris_D).length : ℤ) = 1 :=
by
  intro M K tris_D _cyc_D hValid hFaces hDisk _hWalk
  
  have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have hab : t.1 ≠ t.2.1 := by intro h; rw [← h] at hdet; simp [det3Vec] at hdet
    have hac : t.1 ≠ t.2.2.1 := by intro h; rw [← h] at hdet; simp [det3Vec] at hdet
    have had : t.1 ≠ t.2.2.2 := by intro h; rw [← h] at hdet; simp [det3Vec] at hdet
    have hbc : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [← h] at hdet; unfold det3Vec at hdet
      linarith [show (K.pos t.2.1 - K.pos t.1) 0 *
          ((K.pos t.2.1 - K.pos t.1) 1 * (K.pos t.2.2.2 - K.pos t.1) 2 -
           (K.pos t.2.1 - K.pos t.1) 2 * (K.pos t.2.2.2 - K.pos t.1) 1) -
        (K.pos t.2.1 - K.pos t.1) 1 *
          ((K.pos t.2.1 - K.pos t.1) 0 * (K.pos t.2.2.2 - K.pos t.1) 2 -
           (K.pos t.2.1 - K.pos t.1) 2 * (K.pos t.2.2.2 - K.pos t.1) 0) +
        (K.pos t.2.1 - K.pos t.1) 2 *
          ((K.pos t.2.1 - K.pos t.1) 0 * (K.pos t.2.2.2 - K.pos t.1) 1 -
           (K.pos t.2.1 - K.pos t.1) 1 * (K.pos t.2.2.2 - K.pos t.1) 0) = 0 by ring]
    have hbd : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [← h] at hdet; unfold det3Vec at hdet
      linarith [show (K.pos t.2.1 - K.pos t.1) 0 *
          ((K.pos t.2.2.1 - K.pos t.1) 1 * (K.pos t.2.1 - K.pos t.1) 2 -
           (K.pos t.2.2.1 - K.pos t.1) 2 * (K.pos t.2.1 - K.pos t.1) 1) -
        (K.pos t.2.1 - K.pos t.1) 1 *
          ((K.pos t.2.2.1 - K.pos t.1) 0 * (K.pos t.2.1 - K.pos t.1) 2 -
           (K.pos t.2.2.1 - K.pos t.1) 2 * (K.pos t.2.1 - K.pos t.1) 0) +
        (K.pos t.2.1 - K.pos t.1) 2 *
          ((K.pos t.2.2.1 - K.pos t.1) 0 * (K.pos t.2.1 - K.pos t.1) 1 -
           (K.pos t.2.2.1 - K.pos t.1) 1 * (K.pos t.2.1 - K.pos t.1) 0) = 0 by ring]
    have hcd : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [← h] at hdet; unfold det3Vec at hdet
      linarith [show (K.pos t.2.1 - K.pos t.1) 0 *
          ((K.pos t.2.2.1 - K.pos t.1) 1 * (K.pos t.2.2.1 - K.pos t.1) 2 -
           (K.pos t.2.2.1 - K.pos t.1) 2 * (K.pos t.2.2.1 - K.pos t.1) 1) -
        (K.pos t.2.1 - K.pos t.1) 1 *
          ((K.pos t.2.2.1 - K.pos t.1) 0 * (K.pos t.2.2.1 - K.pos t.1) 2 -
           (K.pos t.2.2.1 - K.pos t.1) 2 * (K.pos t.2.2.1 - K.pos t.1) 0) +
        (K.pos t.2.1 - K.pos t.1) 2 *
          ((K.pos t.2.2.1 - K.pos t.1) 0 * (K.pos t.2.2.1 - K.pos t.1) 1 -
           (K.pos t.2.2.1 - K.pos t.1) 1 * (K.pos t.2.2.1 - K.pos t.1) 0) = 0 by ring]
    dsimp only [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_pair hcd]
  
  have hHandshake : ∀ (V : Finset (Fin K.n)) (L : List (Finset (Fin K.n))),
      L.Nodup →
      (∀ s ∈ L, s.card = 2 ∧ s ⊆ V) →
      (V.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
      (∀ u ∈ V, (L.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (L.filter (fun s => decide (u ∈ s))).length = 2) →
      1 ≤ L.length ∧ V.card = L.length + 1 ∧
        (V.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 2)).card = L.length - 1 := by
    intro V L hLNodup hLSub hV1 hV12
    let E := L.toFinset
    have hECard : E.card = L.length := List.toFinset_card_of_nodup hLNodup
    let deg : Fin K.n → ℕ := fun u => (L.filter (fun s => decide (u ∈ s))).length
    have hDegEq : ∀ u : Fin K.n, (E.filter (fun s => u ∈ s)).card = deg u := by
      intro u
      have hSet : E.filter (fun s => u ∈ s) = (L.filter (fun s => decide (u ∈ s))).toFinset := by
        ext s; simp [E]
      rw [hSet, List.toFinset_card_of_nodup (hLNodup.filter _)]
    have hSum1 : ∑ u ∈ V, deg u = 2 * L.length := by
      calc ∑ u ∈ V, deg u
          = ∑ u ∈ V, (E.filter (fun s => u ∈ s)).card :=
            Finset.sum_congr rfl fun u _ => (hDegEq u).symm
        _ = ∑ u ∈ V, ∑ s ∈ E, if u ∈ s then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.card_filter]
        _ = ∑ s ∈ E, ∑ u ∈ V, if u ∈ s then 1 else 0 := Finset.sum_comm
        _ = ∑ s ∈ E, 2 := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [← Finset.card_filter]
            have hsL : s ∈ L := List.mem_toFinset.mp hs
            have hEqS : V.filter (fun u => u ∈ s) = s := by
              ext u; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨(hLSub s hsL).2 h, h⟩⟩
            rw [hEqS, (hLSub s hsL).1]
        _ = 2 * L.length := by rw [Finset.sum_const, smul_eq_mul, hECard, mul_comm]
    let V₁ := V.filter (fun u => deg u = 1)
    let V₂ := V.filter (fun u => deg u = 2)
    have hV₂_eq : V.filter (fun u => ¬ deg u = 1) = V₂ := by
      ext u; simp only [V₂, Finset.mem_filter]
      constructor
      · rintro ⟨hu, hne1⟩
        rcases hV12 u hu with h1 | h2
        · exact absurd h1 hne1
        · exact ⟨hu, h2⟩
      · rintro ⟨hu, h2⟩; exact ⟨hu, by omega⟩
    have hCardSplit : V₁.card + V₂.card = V.card := by
      rw [← hV₂_eq]; exact Finset.card_filter_add_card_filter_not (fun u => deg u = 1)
    have hSum2 : ∑ u ∈ V, deg u = V₁.card + 2 * V₂.card := by
      rw [← Finset.sum_filter_add_sum_filter_not V (fun u => deg u = 1) deg, hV₂_eq]
      have hs1 : ∑ u ∈ V₁, deg u = V₁.card := by
        calc ∑ u ∈ V₁, deg u = ∑ _u ∈ V₁, 1 :=
              Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
          _ = V₁.card := by simp
      have hs2 : ∑ u ∈ V₂, deg u = 2 * V₂.card := by
        calc ∑ u ∈ V₂, deg u = ∑ _u ∈ V₂, 2 :=
              Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
          _ = 2 * V₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hs1, hs2]
    have hV1_eq : V₁.card = 2 := hV1
    change 1 ≤ L.length ∧ V.card = L.length + 1 ∧ V₂.card = L.length - 1
    omega
  
  have hChainMax : ∀ {γ : Finset (Finset (Fin K.n))},
      γ.Nonempty → (∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a) →
      γ.biUnion id ∈ γ ∧ ∀ a ∈ γ, a ⊆ γ.biUnion id := by
    intro γ hne hcmp
    obtain ⟨σ_max, hσ_max, hmax⟩ := Finset.exists_max_image γ Finset.card hne
    have hall : ∀ a ∈ γ, a ⊆ σ_max := by
      intro a ha
      rcases hcmp a ha σ_max hσ_max with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hmax a ha)).symm.subset
    have hbi : γ.biUnion id = σ_max :=
      Finset.Subset.antisymm (Finset.biUnion_subset.mpr hall)
        (Finset.subset_biUnion_of_mem id hσ_max)
    rw [hbi]
    exact ⟨hσ_max, hall⟩
  
  have h1 : ((surf2Verts (sliceN K tris_D) (sliceTris K tris_D)).card : ℤ) -
      ((surf2Edges (sliceN K tris_D) (sliceTris K tris_D)).card : ℤ) +
      ((sliceTris K tris_D).length : ℤ) =
      ∑ γ ∈ sje_sdMixedChains3 K tris_D, (-1 : ℤ) ^ γ.card := by
    clear M _cyc_D hValid hDisk _hWalk hHandshake hChainMax
    obtain ⟨I₀, hI₀_def⟩ : ∃ S, S = sdIntVerts K.n tris_D := ⟨_, rfl⟩
    have hI₀_props : ∀ a ∈ I₀, a ∈ combSimplices K ∧ a.card ≤ 3 := by
      intro a ha
      rw [hI₀_def] at ha
      obtain ⟨_, ha_ne, f, hf, haf⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1
      obtain ⟨hf3, hlen⟩ := hFaces f hf
      have hex_t : ∃ t ∈ K.tets, f ⊆ tetFinset t := by
        cases hL : K.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
        | nil => rw [hL] at hlen; simp at hlen
        | cons t _ =>
          have ht : t ∈ K.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by rw [hL]; exact List.mem_cons_self
          rw [List.mem_filter] at ht
          exact ⟨t, ht.1, of_decide_eq_true ht.2⟩
      obtain ⟨t, ht, hft⟩ := hex_t
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne, t, ht, haf.trans hft⟩,
        (Finset.card_le_card haf).trans_eq hf3⟩
    let flagSet : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
        Finset (Finset (Fin K.n)) := fun fl => {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
    have hFlagProps : ∀ fl ∈ sliceFlagsFinset K,
        fl.1.card = 1 ∧ fl.2.1.card = 2 ∧ fl.2.2.1.card = 3 ∧ fl.2.2.2.card = 4 ∧
        (flagSet fl).card = 4 ∧ fl.2.2.2 ∉ I₀ ∧
        (∃ t ∈ K.tets, fl.2.2.2 = tetFinset t) ∧
        (∀ x ∈ flagSet fl, x ∈ combSimplices K) ∧
        (∀ x ∈ flagSet fl, ∀ y ∈ flagSet fl, x ⊆ y ∨ y ⊆ x) := by
      intro fl hfl
      obtain ⟨_, h0_ne, h01, h12, h23, h3_mem⟩ := Finset.mem_filter.mp hfl
      obtain ⟨t, ht, htet_eq⟩ := List.mem_map.mp h3_mem
      have hc4 : fl.2.2.2.card = 4 := htet_eq ▸ hTetCard4 t ht
      have hc0_lo : 1 ≤ fl.1.card := Finset.one_le_card.mpr h0_ne
      have hlt01 : fl.1.card < fl.2.1.card := Finset.card_lt_card h01
      have hlt12 : fl.2.1.card < fl.2.2.1.card := Finset.card_lt_card h12
      have hlt23 : fl.2.2.1.card < fl.2.2.2.card := Finset.card_lt_card h23
      have hc1 : fl.1.card = 1 := by omega
      have hc2 : fl.2.1.card = 2 := by omega
      have hc3 : fl.2.2.1.card = 3 := by omega
      have hfs_card : (flagSet fl).card = 4 := by
        dsimp only [flagSet]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; rw [h] at hc3; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> { rw [h] at hc2; omega }
        · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> { rw [h] at hc1; omega }
      have h3_notI : fl.2.2.2 ∉ I₀ := fun h => by have := (hI₀_props _ h).2; omega
      have hall_comb : ∀ x ∈ flagSet fl, x ∈ combSimplices K := by
        intro x hx
        dsimp only [flagSet] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t, ht,
            ((h01.subset.trans h12.subset).trans h23.subset).trans htet_eq.symm.subset⟩
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, t, ht,
              (h12.subset.trans h23.subset).trans htet_eq.symm.subset⟩
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono (h01.subset.trans h12.subset),
                t, ht, h23.subset.trans htet_eq.symm.subset⟩
            · rw [Finset.mem_singleton.mp hx3]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.one_le_card.mp (by omega),
                t, ht, htet_eq.symm.subset⟩
      have hall_cmp : ∀ x ∈ flagSet fl, ∀ y ∈ flagSet fl, x ⊆ y ∨ y ⊆ x := by
        intro x hx y hy
        dsimp only [flagSet] at hx hy
        rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
          rcases Finset.mem_insert.mp hy with rfl | hy1
        · left; rfl
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact Or.inl h01.subset
          · rcases Finset.mem_insert.mp hy2 with rfl | hy3
            · exact Or.inl (h01.subset.trans h12.subset)
            · rw [Finset.mem_singleton.mp hy3]; exact Or.inl ((h01.subset.trans h12.subset).trans h23.subset)
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact Or.inr h01.subset
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact Or.inr (h01.subset.trans h12.subset)
            · rw [Finset.mem_singleton.mp hx3]; exact Or.inr ((h01.subset.trans h12.subset).trans h23.subset)
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2 <;>
            rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · left; rfl
          · rcases Finset.mem_insert.mp hy2 with rfl | hy3
            · exact Or.inl h12.subset
            · rw [Finset.mem_singleton.mp hy3]; exact Or.inl (h12.subset.trans h23.subset)
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact Or.inr h12.subset
            · rw [Finset.mem_singleton.mp hx3]; exact Or.inr (h12.subset.trans h23.subset)
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3 <;>
              rcases Finset.mem_insert.mp hy2 with rfl | hy3
            · left; rfl
            · rw [Finset.mem_singleton.mp hy3]; exact Or.inl h23.subset
            · rw [Finset.mem_singleton.mp hx3]; exact Or.inr h23.subset
            · rw [Finset.mem_singleton.mp hx3, Finset.mem_singleton.mp hy3]; left; rfl
      exact ⟨hc1, hc2, hc3, hc4, hfs_card, h3_notI, ⟨t, ht, htet_eq.symm⟩, hall_comb, hall_cmp⟩
    have hFlagSetInj : Set.InjOn flagSet (sliceFlagsFinset K) := by
      intro fl₁ hfl₁ fl₂ hfl₂ hEq
      obtain ⟨hc1_1, hc1_2, hc1_3, hc1_4, _⟩ := hFlagProps fl₁ hfl₁
      obtain ⟨hc2_1, hc2_2, hc2_3, hc2_4, _⟩ := hFlagProps fl₂ hfl₂
      have hUniq : ∀ (x : Finset (Fin K.n)), x ∈ flagSet fl₂ →
          (x.card = 1 → x = fl₂.1) ∧ (x.card = 2 → x = fl₂.2.1) ∧
          (x.card = 3 → x = fl₂.2.2.1) ∧ (x.card = 4 → x = fl₂.2.2.2) := by
        intro x hx
        dsimp only [flagSet] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact ⟨fun h => by omega, fun _ => rfl, fun h => by omega, fun h => by omega⟩
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl, fun h => by omega⟩
            · rw [Finset.mem_singleton.mp hx3]
              exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => rfl⟩
      have hm0 : fl₁.1 ∈ flagSet fl₂ := hEq ▸ Finset.mem_insert_self _ _
      have hm1 : fl₁.2.1 ∈ flagSet fl₂ := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hm2 : fl₁.2.2.1 ∈ flagSet fl₂ := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hm3 : fl₁.2.2.2 ∈ flagSet fl₂ := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      exact Prod.ext ((hUniq _ hm0).1 hc1_1)
        (Prod.ext ((hUniq _ hm1).2.1 hc1_2)
          (Prod.ext ((hUniq _ hm2).2.2.1 hc1_3) ((hUniq _ hm3).2.2.2 hc1_4)))
    have hExtendChain : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n), t ∈ K.tets →
        ∀ (γ : Finset (Finset (Fin K.n))),
          (∀ x ∈ γ, x.Nonempty ∧ x ⊆ tetFinset t) →
          (∀ x ∈ γ, ∀ y ∈ γ, x ⊆ y ∨ y ⊆ x) →
          ∃ fl ∈ sliceFlagsFinset K, γ ⊆ flagSet fl := by
      intro t ht γ hγ_sub hγ_cmp
      let σ₃ := tetFinset t
      have hσ₃_card : σ₃.card = 4 := hTetCard4 t ht
      let γ₄ := insert σ₃ γ
      have hγ4_sub : ∀ x ∈ γ₄, x.Nonempty ∧ x ⊆ σ₃ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxγ
        · exact ⟨Finset.one_le_card.mp (by omega), Finset.Subset.rfl⟩
        · exact hγ_sub x hxγ
      have hγ4_cmp : ∀ x ∈ γ₄, ∀ y ∈ γ₄, x ⊆ y ∨ y ⊆ x := by
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hxγ <;>
          rcases Finset.mem_insert.mp hy with rfl | hyγ
        · left; rfl
        · exact Or.inr (hγ_sub y hyγ).2
        · exact Or.inl (hγ_sub x hxγ).2
        · exact hγ_cmp x hxγ y hyγ
      obtain ⟨x_min, hx_min_mem, hx_min_card⟩ :=
        Finset.exists_min_image γ₄ Finset.card (Finset.insert_nonempty _ _)
      have hx_min_le : ∀ y ∈ γ₄, x_min ⊆ y := by
        intro y hy
        rcases hγ4_cmp x_min hx_min_mem y hy with h1_c | h2_c
        · exact h1_c
        · exact (Finset.eq_of_subset_of_card_le h2_c (hx_min_card y hy)).symm.subset
      obtain ⟨v₀, hv₀_in⟩ := (hγ4_sub x_min hx_min_mem).1
      let τ₁ : Finset (Fin K.n) := {v₀}
      let γ₁₄ := insert τ₁ γ₄
      have hτ1_sub_min : τ₁ ⊆ x_min := Finset.singleton_subset_iff.mpr hv₀_in
      have hγ14_sub : ∀ x ∈ γ₁₄, x.Nonempty ∧ x ⊆ σ₃ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx4
        · exact ⟨Finset.singleton_nonempty v₀, hτ1_sub_min.trans (hγ4_sub x_min hx_min_mem).2⟩
        · exact hγ4_sub x hx4
      have hγ14_cmp : ∀ x ∈ γ₁₄, ∀ y ∈ γ₁₄, x ⊆ y ∨ y ⊆ x := by
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx4 <;>
          rcases Finset.mem_insert.mp hy with rfl | hy4
        · left; rfl
        · exact Or.inl (hτ1_sub_min.trans (hx_min_le y hy4))
        · exact Or.inr (hτ1_sub_min.trans (hx_min_le x hx4))
        · exact hγ4_cmp x hx4 y hy4
      let S_gt1 := γ₁₄.filter (fun x => 1 < x.card)
      have hσ3_gt1 : σ₃ ∈ S_gt1 := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self σ₃ γ), by omega⟩
      obtain ⟨τ_gt1, hτ_gt1_mem, hτ_gt1_min⟩ :=
        Finset.exists_min_image S_gt1 Finset.card ⟨σ₃, hσ3_gt1⟩
      obtain ⟨hτ_gt1_in, hτ_gt1_card⟩ := Finset.mem_filter.mp hτ_gt1_mem
      have hτ1_sub_gt1 : τ₁ ⊆ τ_gt1 := by
        rcases hγ14_cmp τ₁ (Finset.mem_insert_self _ _) τ_gt1 hτ_gt1_in with h1_c | h2_c
        · exact h1_c
        · have := Finset.card_le_card h2_c; rw [Finset.card_singleton] at this; omega
      have hsdiff1_ne : (τ_gt1 \ τ₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hτ1_sub_gt1,
          Finset.card_singleton]
        omega
      obtain ⟨w₁, hw₁_mem⟩ := hsdiff1_ne
      let τ₂ : Finset (Fin K.n) := insert w₁ τ₁
      have hw1_not1 : w₁ ∉ τ₁ := (Finset.mem_sdiff.mp hw₁_mem).2
      have hτ2_card : τ₂.card = 2 := by rw [Finset.card_insert_of_notMem hw1_not1, Finset.card_singleton]
      have hτ2_sub_gt1 : τ₂ ⊆ τ_gt1 := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hw₁_mem).1, hτ1_sub_gt1⟩
      let γ₁₂₄ := insert τ₂ γ₁₄
      have hγ124_cmp_τ2 : ∀ y ∈ γ₁₄, τ₂ ⊆ y ∨ y ⊆ τ₂ := by
        intro y hy
        by_cases hy1 : 1 < y.card
        · have hyS : y ∈ S_gt1 := Finset.mem_filter.mpr ⟨hy, hy1⟩
          have hle : τ_gt1 ⊆ y := by
            rcases hγ14_cmp τ_gt1 hτ_gt1_in y hy with h1_c | h2_c
            · exact h1_c
            · exact (Finset.eq_of_subset_of_card_le h2_c (hτ_gt1_min y hyS)).symm.subset
          exact Or.inl (hτ2_sub_gt1.trans hle)
        · have hy_ge1 : 1 ≤ y.card := Finset.one_le_card.mpr (hγ14_sub y hy).1
          have hy_eq_τ1 : y = τ₁ := by
            rcases hγ14_cmp y hy τ₁ (Finset.mem_insert_self _ _) with h1_c | h2_c
            · exact Finset.eq_of_subset_of_card_le h1_c (by rw [Finset.card_singleton]; omega)
            · exact (Finset.eq_of_subset_of_card_le h2_c (by rw [Finset.card_singleton]; omega)).symm
          rw [hy_eq_τ1]; exact Or.inr (Finset.subset_insert w₁ τ₁)
      have hγ124_sub : ∀ x ∈ γ₁₂₄, x.Nonempty ∧ x ⊆ σ₃ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx14
        · exact ⟨Finset.insert_nonempty _ _, hτ2_sub_gt1.trans (hγ14_sub τ_gt1 hτ_gt1_in).2⟩
        · exact hγ14_sub x hx14
      have hγ124_cmp : ∀ x ∈ γ₁₂₄, ∀ y ∈ γ₁₂₄, x ⊆ y ∨ y ⊆ x := by
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx14 <;>
          rcases Finset.mem_insert.mp hy with rfl | hy14
        · left; rfl
        · exact hγ124_cmp_τ2 y hy14
        · exact (hγ124_cmp_τ2 x hx14).symm
        · exact hγ14_cmp x hx14 y hy14
      let S_gt2 := γ₁₂₄.filter (fun x => 2 < x.card)
      have hσ3_gt2 : σ₃ ∈ S_gt2 := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self σ₃ γ)), by omega⟩
      obtain ⟨ρ_gt2, hρ_gt2_mem, hρ_gt2_min⟩ :=
        Finset.exists_min_image S_gt2 Finset.card ⟨σ₃, hσ3_gt2⟩
      obtain ⟨hρ_gt2_in, hρ_gt2_card⟩ := Finset.mem_filter.mp hρ_gt2_mem
      have hτ2_sub_gt2 : τ₂ ⊆ ρ_gt2 := by
        rcases hγ124_cmp τ₂ (Finset.mem_insert_self _ _) ρ_gt2 hρ_gt2_in with h1_c | h2_c
        · exact h1_c
        · have := Finset.card_le_card h2_c; omega
      have hsdiff2_ne : (ρ_gt2 \ τ₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hτ2_sub_gt2, hτ2_card]
        omega
      obtain ⟨w₂, hw₂_mem⟩ := hsdiff2_ne
      let τ₃ : Finset (Fin K.n) := insert w₂ τ₂
      have hw2_not2 : w₂ ∉ τ₂ := (Finset.mem_sdiff.mp hw₂_mem).2
      have hτ3_card : τ₃.card = 3 := by rw [Finset.card_insert_of_notMem hw2_not2, hτ2_card]
      have hτ3_sub_gt2 : τ₃ ⊆ ρ_gt2 := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hw₂_mem).1, hτ2_sub_gt2⟩
      have hτ3_sub_σ3 : τ₃ ⊆ σ₃ := hτ3_sub_gt2.trans (hγ124_sub ρ_gt2 hρ_gt2_in).2
      have hγ124_cmp_τ3 : ∀ y ∈ γ₁₂₄, τ₃ ⊆ y ∨ y ⊆ τ₃ := by
        intro y hy
        by_cases hy2 : 2 < y.card
        · have hyS : y ∈ S_gt2 := Finset.mem_filter.mpr ⟨hy, hy2⟩
          have hle : ρ_gt2 ⊆ y := by
            rcases hγ124_cmp ρ_gt2 hρ_gt2_in y hy with h1_c | h2_c
            · exact h1_c
            · exact (Finset.eq_of_subset_of_card_le h2_c (hρ_gt2_min y hyS)).symm.subset
          exact Or.inl (hτ3_sub_gt2.trans hle)
        · have hle2 : y ⊆ τ₂ := by
            rcases hγ124_cmp y hy τ₂ (Finset.mem_insert_self _ _) with h1_c | h2_c
            · exact h1_c
            · exact (Finset.eq_of_subset_of_card_le h2_c (by omega)).symm.subset
          exact Or.inr (hle2.trans (Finset.subset_insert w₂ τ₂))
      refine ⟨(τ₁, τ₂, τ₃, σ₃), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.singleton_nonempty v₀,
        ssubset_of_subset_of_ne (Finset.subset_insert w₁ τ₁) (by intro h; dsimp only at h; have : τ₂.card = 1 := h ▸ Finset.card_singleton v₀; omega),
        ssubset_of_subset_of_ne (Finset.subset_insert w₂ τ₂) (by intro h; dsimp only at h; rw [← h] at hτ3_card; omega),
        ssubset_of_subset_of_ne hτ3_sub_σ3 (by intro h; dsimp only at h; rw [h] at hτ3_card; omega),
        List.mem_map_of_mem ht⟩, ?_⟩
      intro y hy
      have hy_in124 : y ∈ γ₁₂₄ :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
      have hy_lo : 1 ≤ y.card := Finset.one_le_card.mpr (hγ_sub y hy).1
      have hy_hi : y.card ≤ 4 := (Finset.card_le_card (hγ_sub y hy).2).trans_eq hσ₃_card
      dsimp only [flagSet]
      rcases (by omega : y.card = 1 ∨ y.card = 2 ∨ y.card = 3 ∨ y.card = 4) with hc1 | hc2 | hc3 | hc4
      · have hy_eq : y = τ₁ := by
          rcases hγ124_cmp y hy_in124 τ₁ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) with h1_c | h2_c
          · exact Finset.eq_of_subset_of_card_le h1_c (by rw [Finset.card_singleton, hc1])
          · exact (Finset.eq_of_subset_of_card_le h2_c (by rw [Finset.card_singleton, hc1])).symm
        rw [hy_eq]; simp
      · have hy_eq : y = τ₂ := by
          rcases hγ124_cmp y hy_in124 τ₂ (Finset.mem_insert_self _ _) with h1_c | h2_c
          · exact Finset.eq_of_subset_of_card_le h1_c (by omega)
          · exact (Finset.eq_of_subset_of_card_le h2_c (by omega)).symm
        rw [hy_eq]; simp
      · have hy_eq : y = τ₃ := by
          rcases hγ124_cmp_τ3 y hy_in124 with h1_c | h2_c
          · exact (Finset.eq_of_subset_of_card_le h1_c (by omega)).symm
          · exact Finset.eq_of_subset_of_card_le h2_c (by omega)
        rw [hy_eq]; simp
      · have hy_eq : y = σ₃ := Finset.eq_of_subset_of_card_le (hγ_sub y hy).2 (by omega)
        rw [hy_eq]; simp
    obtain ⟨MW, hMW_def⟩ : ∃ S, S = sje_sdMixedChains3 K tris_D := ⟨_, rfl⟩
    have hMW_cards : ∀ γ ∈ MW, γ.card = 2 ∨ γ.card = 3 ∨ γ.card = 4 := by
      intro γ hγ
      rw [hMW_def, sje_sdMixedChains3, ← hI₀_def] at hγ
      obtain ⟨hγ_ch, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.mp hγ
      obtain ⟨_, _, hcmp, t, ht, htet⟩ := Finset.mem_filter.mp hγ_ch
      have hab_ne : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ (Finset.mem_inter.mp ha).2)
      have h2_lo : 2 ≤ γ.card := by
        have hsub : ({a, b} : Finset (Finset (Fin K.n))) ⊆ γ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzb
          · exact (Finset.mem_inter.mp ha).1
          · rw [Finset.mem_singleton.mp hzb]; exact (Finset.mem_sdiff.mp hb).1
        simpa [Finset.card_pair hab_ne] using Finset.card_le_card hsub
      have hSub4 : γ.image Finset.card ⊆ ({1, 2, 3, 4} : Finset ℕ) := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        have hx_comb := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ_ch).1 hx
        have hlo : 1 ≤ x.card := Finset.one_le_card.mpr (Finset.mem_filter.mp hx_comb).2.1
        have hhi : x.card ≤ 4 := (Finset.card_le_card (htet x hx)).trans_eq (hTetCard4 t ht)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hInj : Set.InjOn Finset.card (γ : Set (Finset (Fin K.n))) := by
        intro x hx y hy hEq
        rcases hcmp x hx y hy with h1_c | h2_c
        · exact Finset.eq_of_subset_of_card_le h1_c (le_of_eq hEq.symm)
        · exact (Finset.eq_of_subset_of_card_le h2_c (le_of_eq hEq)).symm
      have h4_hi : γ.card ≤ 4 := by
        calc γ.card = (γ.image Finset.card).card := (Finset.card_image_of_injOn hInj).symm
          _ ≤ ({1, 2, 3, 4} : Finset ℕ).card := Finset.card_le_card hSub4
          _ = 4 := by decide
      omega
    obtain ⟨M₂, hM2_def⟩ : ∃ S, S = MW.filter (fun γ => γ.card = 2) := ⟨_, rfl⟩
    obtain ⟨M₃, hM3_def⟩ : ∃ S, S = MW.filter (fun γ => γ.card = 3) := ⟨_, rfl⟩
    obtain ⟨M₄, hM4_def⟩ : ∃ S, S = MW.filter (fun γ => γ.card = 4) := ⟨_, rfl⟩
    have hRHS_eq : ∑ γ ∈ sje_sdMixedChains3 K tris_D, (-1 : ℤ) ^ γ.card =
        (M₂.card : ℤ) - (M₃.card : ℤ) + (M₄.card : ℤ) := by
      rw [← hMW_def, ← Finset.sum_filter_add_sum_filter_not MW (fun γ => γ.card = 2), ← hM2_def]
      have hNot2 : MW.filter (fun γ => ¬ γ.card = 2) = M₃ ∪ M₄ := by
        ext γ; simp only [hM3_def, hM4_def, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hγ, hne2⟩
          rcases hMW_cards γ hγ with h2_c | h3_c | h4_c
          · exact absurd h2_c hne2
          · exact Or.inl ⟨hγ, h3_c⟩
          · exact Or.inr ⟨hγ, h4_c⟩
        · rintro (⟨hγ, h3_c⟩ | ⟨hγ, h4_c⟩) <;> exact ⟨hγ, by omega⟩
      have hDisj34 : Disjoint M₃ M₄ := Finset.disjoint_left.mpr fun γ h3_c h4_c => by
        rw [hM3_def] at h3_c; rw [hM4_def] at h4_c
        have hc3 := (Finset.mem_filter.mp h3_c).2; have hc4 := (Finset.mem_filter.mp h4_c).2; omega
      rw [hNot2, Finset.sum_union hDisj34]
      have hs2 : ∑ γ ∈ M₂, (-1 : ℤ) ^ γ.card = (M₂.card : ℤ) := by
        calc ∑ γ ∈ M₂, (-1 : ℤ) ^ γ.card
            = ∑ _γ ∈ M₂, (1 : ℤ) := Finset.sum_congr rfl fun γ hγ => by
              rw [hM2_def] at hγ; rw [(Finset.mem_filter.mp hγ).2]; norm_num
          _ = (M₂.card : ℤ) := by simp
      have hs3 : ∑ γ ∈ M₃, (-1 : ℤ) ^ γ.card = -(M₃.card : ℤ) := by
        calc ∑ γ ∈ M₃, (-1 : ℤ) ^ γ.card
            = ∑ _γ ∈ M₃, (-1 : ℤ) := Finset.sum_congr rfl fun γ hγ => by
              rw [hM3_def] at hγ; rw [(Finset.mem_filter.mp hγ).2]; norm_num
          _ = -(M₃.card : ℤ) := by simp
      have hs4 : ∑ γ ∈ M₄, (-1 : ℤ) ^ γ.card = (M₄.card : ℤ) := by
        calc ∑ γ ∈ M₄, (-1 : ℤ) ^ γ.card
            = ∑ _γ ∈ M₄, (1 : ℤ) := Finset.sum_congr rfl fun γ hγ => by
              rw [hM4_def] at hγ; rw [(Finset.mem_filter.mp hγ).2]; norm_num
          _ = (M₄.card : ℤ) := by simp
      rw [hs2, hs3, hs4]; ring
    rw [hRHS_eq]
    have hFlagMid : ∀ fl ∈ sliceFlagsFinset K, ∀ a ∈ flagSet fl, ∀ b ∈ flagSet fl,
        a ∈ I₀ → b ∉ I₀ → (a, b) ∈ sdMidpointFinset K tris_D := by
      intro fl hfl a ha b hb haI hbNotI
      obtain ⟨_, _, _, _, _, _, _, hall_comb, hall_cmp⟩ := hFlagProps fl hfl
      have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
      rw [sdMidpointFinset, ← hI₀_def]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨haI, Finset.mem_sdiff.mpr ⟨hall_comb b hb, hbNotI⟩⟩, ?_⟩
      rcases hall_cmp a ha b hb with h1_c | h2_c
      · exact Or.inl (ssubset_of_subset_of_ne h1_c hab_ne)
      · exact Or.inr (ssubset_of_subset_of_ne h2_c hab_ne.symm)
    obtain ⟨mPair, hmPair_def⟩ : ∃ f : ∀ (a b : Finset (Fin K.n)),
        (a, b) ∈ sdMidpointFinset K tris_D → Fin (sliceN K tris_D),
        f = fun a b h => sliceEquiv K tris_D ⟨(a, b), h⟩ := ⟨_, rfl⟩
    have hPairOptEq : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K tris_D),
        slicePairOpt K tris_D a b = some (mPair a b h) := by
      intro a b h; unfold slicePairOpt; rw [dif_pos h, hmPair_def]
    have hTriOptEq : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Finset (Fin K.n))
        (h₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
        (h₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D)
        (h₃ : (a₃, b₃) ∈ sdMidpointFinset K tris_D),
        sliceTriOpt K tris_D (a₁, b₁) (a₂, b₂) (a₃, b₃) =
          [{mPair a₁ b₁ h₁, mPair a₂ b₂ h₂, mPair a₃ b₃ h₃}] := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃
      unfold sliceTriOpt
      rw [hPairOptEq a₁ b₁ h₁, hPairOptEq a₂ b₂ h₂, hPairOptEq a₃ b₃ h₃]
    let emit : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
        List (Finset (Fin (sliceN K tris_D))) := fun fl =>
      let I₀' := sdIntVerts K.n tris_D
      let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
      let A := L.filter (fun s => decide (s ∈ I₀'))
      let B := L.filter (fun s => decide (s ∉ I₀'))
      match A, B with
      | [a₀], [b₀, b₁, b₂] => sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
      | [a₀, a₁, a₂], [b₀] => sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
      | [a₀, a₁], [b₀, b₁] =>
          sliceTriOpt K tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
          sliceTriOpt K tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
      | _, _ => []
    have hSliceTrisEq : sliceTris K tris_D = ((sliceFlagsFinset K).toList).flatMap emit := rfl
    have hM2_card : M₂.card = sliceN K tris_D := by
      dsimp only [sliceN]
      refine Finset.card_bij'
        (fun γ _ => ((γ ∩ I₀).biUnion id, (γ \ I₀).biUnion id))
        (fun p _ => {p.1, p.2})
        ?_ ?_ ?_ ?_
      · intro γ hγ
        rw [hM2_def] at hγ
        obtain ⟨hγMW, hc2⟩ := Finset.mem_filter.mp hγ
        rw [hMW_def, sje_sdMixedChains3, ← hI₀_def] at hγMW
        obtain ⟨hγ_ch, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.mp hγMW
        obtain ⟨_, _, hcmp, _⟩ := Finset.mem_filter.mp hγ_ch
        obtain ⟨haγ, haI⟩ := Finset.mem_inter.mp ha
        obtain ⟨hbγ, hbNotI⟩ := Finset.mem_sdiff.mp hb
        have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
        have hγ_pair : γ = {a, b} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc2, Finset.card_pair hab_ne])).symm
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzb; exact haγ; rw [Finset.mem_singleton.mp hzb]; exact hbγ
        have hinter : γ ∩ I₀ = {a} := by
          rw [hγ_pair]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1_m, h2_m⟩ => h1_m.resolve_right (fun h => hbNotI (h ▸ h2_m)),
            fun h => ⟨Or.inl h, h.symm ▸ haI⟩⟩
        have hsdiff : γ \ I₀ = {b} := by
          rw [hγ_pair]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1_m, h2_m⟩ => h1_m.resolve_left (fun h => h2_m (h ▸ haI)),
            fun h => ⟨Or.inr h, h.symm ▸ hbNotI⟩⟩
        rw [hinter, hsdiff, Finset.singleton_biUnion, Finset.singleton_biUnion, id, id]
        have hb_comb := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ_ch).1 hbγ
        rw [sdMidpointFinset, ← hI₀_def]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haI, Finset.mem_sdiff.mpr ⟨hb_comb, hbNotI⟩⟩, ?_⟩
        rcases hcmp a haγ b hbγ with h1_c | h2_c
        · exact Or.inl (ssubset_of_subset_of_ne h1_c hab_ne)
        · exact Or.inr (ssubset_of_subset_of_ne h2_c hab_ne.symm)
      · intro p hp
        rw [sdMidpointFinset, ← hI₀_def] at hp
        obtain ⟨hp_prod, hss_or⟩ := Finset.mem_filter.mp hp
        obtain ⟨haI, hb_sdiff⟩ := Finset.mem_product.mp hp_prod
        obtain ⟨hb_comb, hbNotI⟩ := Finset.mem_sdiff.mp hb_sdiff
        have ha_comb := (hI₀_props p.1 haI).1
        have hab_ne : p.1 ≠ p.2 := fun h => hbNotI (h ▸ haI)
        have hex_tet : ∃ t ∈ K.tets, p.1 ⊆ tetFinset t ∧ p.2 ⊆ tetFinset t := by
          rcases hss_or with h1_c | h2_c
          · obtain ⟨_, _, t, ht, hbt⟩ := Finset.mem_filter.mp hb_comb
            exact ⟨t, ht, h1_c.subset.trans hbt, hbt⟩
          · obtain ⟨_, _, t, ht, hat⟩ := Finset.mem_filter.mp ha_comb
            exact ⟨t, ht, hat, h2_c.subset.trans hat⟩
        obtain ⟨t, ht, hat, hbt⟩ := hex_tet
        rw [hM2_def, Finset.mem_filter, hMW_def, sje_sdMixedChains3, ← hI₀_def]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.insert_nonempty _ _, ?_, t, ht, ?_⟩,
          ⟨p.1, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, haI⟩⟩,
          ⟨p.2, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hbNotI⟩⟩⟩,
          Finset.card_pair hab_ne⟩
        · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzb
          · exact ha_comb
          · rw [Finset.mem_singleton.mp hzb]; exact hb_comb
        · intro x hx y hy
          rcases Finset.mem_insert.mp hx with rfl | hxb <;>
            rcases Finset.mem_insert.mp hy with rfl | hyb
          · left; rfl
          · rw [Finset.mem_singleton.mp hyb]; exact hss_or.imp (fun h => h.subset) (fun h => h.subset)
          · rw [Finset.mem_singleton.mp hxb]; exact (hss_or.imp (fun h => h.subset) (fun h => h.subset)).symm
          · rw [Finset.mem_singleton.mp hxb, Finset.mem_singleton.mp hyb]; left; rfl
        · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzb
          · exact hat
          · rw [Finset.mem_singleton.mp hzb]; exact hbt
      · intro γ hγ
        rw [hM2_def] at hγ
        obtain ⟨hγMW, hc2⟩ := Finset.mem_filter.mp hγ
        rw [hMW_def, sje_sdMixedChains3, ← hI₀_def] at hγMW
        obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.mp hγMW
        obtain ⟨haγ, haI⟩ := Finset.mem_inter.mp ha
        obtain ⟨hbγ, hbNotI⟩ := Finset.mem_sdiff.mp hb
        have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
        have hγ_pair : γ = {a, b} := by
          refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hc2, Finset.card_pair hab_ne])).symm
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzb; exact haγ; rw [Finset.mem_singleton.mp hzb]; exact hbγ
        have hinter : γ ∩ I₀ = {a} := by
          rw [hγ_pair]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1_m, h2_m⟩ => h1_m.resolve_right (fun h => hbNotI (h ▸ h2_m)),
            fun h => ⟨Or.inl h, h.symm ▸ haI⟩⟩
        have hsdiff : γ \ I₀ = {b} := by
          rw [hγ_pair]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1_m, h2_m⟩ => h1_m.resolve_left (fun h => h2_m (h ▸ haI)),
            fun h => ⟨Or.inr h, h.symm ▸ hbNotI⟩⟩
        dsimp only
        rw [hinter, hsdiff, Finset.singleton_biUnion, Finset.singleton_biUnion, id, id, ← hγ_pair]
      · intro p hp
        rw [sdMidpointFinset, ← hI₀_def] at hp
        obtain ⟨hp_prod, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨haI, hb_sdiff⟩ := Finset.mem_product.mp hp_prod
        have hbNotI := (Finset.mem_sdiff.mp hb_sdiff).2
        have hinter : ({p.1, p.2} : Finset (Finset (Fin K.n))) ∩ I₀ = {p.1} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1_m, h2_m⟩ => h1_m.resolve_right (fun h => hbNotI (h ▸ h2_m)),
            fun h => ⟨Or.inl h, h.symm ▸ haI⟩⟩
        have hsdiff : ({p.1, p.2} : Finset (Finset (Fin K.n))) \ I₀ = {p.2} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1_m, h2_m⟩ => h1_m.resolve_left (fun h => h2_m (h ▸ haI)),
            fun h => ⟨Or.inr h, h.symm ▸ hbNotI⟩⟩
        refine Prod.ext ?_ ?_
        · dsimp only; rw [hinter, Finset.singleton_biUnion, id]
        · dsimp only; rw [hsdiff, Finset.singleton_biUnion, id]
    have hEmitMemVert : ∀ fl ∈ sliceFlagsFinset K, ∀ a ∈ flagSet fl, ∀ b ∈ flagSet fl,
        ∀ (hab : (a, b) ∈ sdMidpointFinset K tris_D),
          ∃ T ∈ emit fl, mPair a b hab ∈ T := by
      intro fl hfl a ha b hb hab
      have haI : a ∈ I₀ := by
        rw [sdMidpointFinset, ← hI₀_def] at hab
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
      have hbNotI : b ∉ I₀ := by
        rw [sdMidpointFinset, ← hI₀_def] at hab
        exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2).2
      have h3_notI : fl.2.2.2 ∉ I₀ := (hFlagProps fl hfl).2.2.2.2.2.1
      have hm0 : fl.1 ∈ flagSet fl := by simp [flagSet]
      have hm1 : fl.2.1 ∈ flagSet fl := by simp [flagSet]
      have hm2 : fl.2.2.1 ∈ flagSet fl := by simp [flagSet]
      have hm3 : fl.2.2.2 ∈ flagSet fl := by simp [flagSet]
      have hIn4 : ∀ {x : Finset (Fin K.n)}, x ∈ flagSet fl →
          x = fl.1 ∨ x = fl.2.1 ∨ x = fl.2.2.1 ∨ x = fl.2.2.2 := by
        intro x hx; dsimp only [flagSet] at hx; simpa using hx
      dsimp only [emit]
      rw [← hI₀_def]
      by_cases h0 : fl.1 ∈ I₀ <;> by_cases h1_b : fl.2.1 ∈ I₀ <;> by_cases h2_b : fl.2.2.1 ∈ I₀ <;>
        simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
      · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)
          (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
        have hb_eq : b = fl.2.2.2 := by
          rcases hIn4 hb with rfl | rfl | rfl | rfl
          · exact absurd h0 hbNotI
          · exact absurd h1_b hbNotI
          · exact absurd h2_b hbNotI
          · rfl
        subst hb_eq
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rcases hIn4 ha with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · exact absurd haI h3_notI
      · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
              (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI),
            hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
              (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)]
        rcases hIn4 ha with rfl | rfl | rfl | rfl <;>
          rcases hIn4 hb with rfl | rfl | rfl | rfl
        all_goals (try exact absurd h0 hbNotI)
        all_goals (try exact absurd h1_b hbNotI)
        all_goals (try exact absurd haI h2_b)
        all_goals (try exact absurd haI h3_notI)
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
      · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
              (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
            hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
              (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
        rcases hIn4 ha with rfl | rfl | rfl | rfl <;>
          rcases hIn4 hb with rfl | rfl | rfl | rfl
        all_goals (try exact absurd h0 hbNotI)
        all_goals (try exact absurd haI h1_b)
        all_goals (try exact absurd h2_b hbNotI)
        all_goals (try exact absurd haI h3_notI)
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
      · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
          (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b) (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)]
        have ha_eq : a = fl.1 := by
          rcases hIn4 ha with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd haI h1_b
          · exact absurd haI h2_b
          · exact absurd haI h3_notI
        subst ha_eq
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rcases hIn4 hb with rfl | rfl | rfl | rfl
        · exact absurd h0 hbNotI
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
              (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
            hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
              (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
        rcases hIn4 ha with rfl | rfl | rfl | rfl <;>
          rcases hIn4 hb with rfl | rfl | rfl | rfl
        all_goals (try exact absurd haI h0)
        all_goals (try exact absurd h1_b hbNotI)
        all_goals (try exact absurd h2_b hbNotI)
        all_goals (try exact absurd haI h3_notI)
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
        · exact ⟨_, List.mem_cons_self, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]⟩
      · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
          (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)]
        have ha_eq : a = fl.2.1 := by
          rcases hIn4 ha with rfl | rfl | rfl | rfl
          · exact absurd haI h0
          · rfl
          · exact absurd haI h2_b
          · exact absurd haI h3_notI
        subst ha_eq
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rcases hIn4 hb with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · exact absurd h1_b hbNotI
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0)
          (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
        have ha_eq : a = fl.2.2.1 := by
          rcases hIn4 ha with rfl | rfl | rfl | rfl
          · exact absurd haI h0
          · exact absurd haI h1_b
          · rfl
          · exact absurd haI h3_notI
        subst ha_eq
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rcases hIn4 hb with rfl | rfl | rfl | rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · exact absurd h2_b hbNotI
        · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rcases hIn4 ha with rfl | rfl | rfl | rfl
        · exact absurd haI h0
        · exact absurd haI h1_b
        · exact absurd haI h2_b
        · exact absurd haI h3_notI
    have hSurfVertsCard : (surf2Verts (sliceN K tris_D) (sliceTris K tris_D)).card = M₂.card := by
      rw [hM2_card]
      have hAllVerts : surf2Verts (sliceN K tris_D) (sliceTris K tris_D) = Finset.univ := by
        ext j
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        let q := (sliceEquiv K tris_D).symm j
        let a_q := q.1.1
        let b_q := q.1.2
        have hq_mem : (a_q, b_q) ∈ sdMidpointFinset K tris_D := q.2
        have hj_eq : mPair a_q b_q hq_mem = j := by
          rw [hmPair_def]; exact (sliceEquiv K tris_D).apply_symm_apply j
        obtain ⟨p_q, hp_q_eq⟩ : ∃ p : Finset (Fin K.n) × Finset (Fin K.n), p = (a_q, b_q) := ⟨_, rfl⟩
        have hq_mem' : p_q ∈ sdMidpointFinset K tris_D := hp_q_eq ▸ hq_mem
        unfold sdMidpointFinset at hq_mem'
        rw [← hI₀_def] at hq_mem'
        rw [hp_q_eq] at hq_mem'
        obtain ⟨hq_prod, hss_or⟩ := Finset.mem_filter.mp hq_mem'
        obtain ⟨haI, hb_sdiff⟩ := Finset.mem_product.mp hq_prod
        have ha_comb := (hI₀_props a_q haI).1
        have hb_comb := (Finset.mem_sdiff.mp hb_sdiff).1
        have hex_tet : ∃ t ∈ K.tets, a_q ⊆ tetFinset t ∧ b_q ⊆ tetFinset t := by
          rcases hss_or with h1_c | h2_c
          · obtain ⟨_, _, t, ht, hbt⟩ := Finset.mem_filter.mp hb_comb
            exact ⟨t, ht, h1_c.subset.trans hbt, hbt⟩
          · obtain ⟨_, _, t, ht, hat⟩ := Finset.mem_filter.mp ha_comb
            exact ⟨t, ht, hat, h2_c.subset.trans hat⟩
        obtain ⟨t, ht, hat, hbt⟩ := hex_tet
        obtain ⟨fl, hfl, hpair_sub⟩ := hExtendChain t ht {a_q, b_q}
          (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact ⟨(Finset.mem_filter.mp ha_comb).2.1, hat⟩
            · rw [Finset.mem_singleton.mp hxb]; exact ⟨(Finset.mem_filter.mp hb_comb).2.1, hbt⟩)
          (fun x hx y hy => by
            rcases Finset.mem_insert.mp hx with rfl | hxb <;>
              rcases Finset.mem_insert.mp hy with rfl | hyb
            · left; rfl
            · rw [Finset.mem_singleton.mp hyb]; exact hss_or.imp (fun h => h.subset) (fun h => h.subset)
            · rw [Finset.mem_singleton.mp hxb]; exact (hss_or.imp (fun h => h.subset) (fun h => h.subset)).symm
            · rw [Finset.mem_singleton.mp hxb, Finset.mem_singleton.mp hyb]; left; rfl)
        obtain ⟨T, hT_emit, hj_in_T⟩ := hEmitMemVert fl hfl a_q (hpair_sub (by simp))
          b_q (hpair_sub (by simp)) hq_mem
        rw [hj_eq] at hj_in_T
        exact ⟨T, List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hT_emit⟩, hj_in_T⟩
      rw [hAllVerts, Finset.card_univ, Fintype.card_fin]
    obtain ⟨F_mix, hFmix_def⟩ : ∃ S, S = (sliceFlagsFinset K).filter
      (fun fl => fl.1 ∈ I₀ ∨ fl.2.1 ∈ I₀ ∨ fl.2.2.1 ∈ I₀) := ⟨_, rfl⟩
    obtain ⟨F₂₂, hF22_def⟩ : ∃ S, S = (sliceFlagsFinset K).filter
      (fun fl => ([fl.1, fl.2.1, fl.2.2.1, fl.2.2.2].filter (fun s => decide (s ∈ I₀))).length = 2) := ⟨_, rfl⟩
    have hFmix_card : F_mix.card = M₄.card := by
      have hImgEq : M₄ = F_mix.image flagSet := by
        ext γ
        simp only [hM4_def, hFmix_def, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hγMW, hc4⟩
          rw [hMW_def, sje_sdMixedChains3, ← hI₀_def] at hγMW
          obtain ⟨hγ_ch, ⟨a, ha⟩, _⟩ := Finset.mem_filter.mp hγMW
          obtain ⟨hγ_pow, _, hcmp, t, ht, htet⟩ := Finset.mem_filter.mp hγ_ch
          have hγ_comb := Finset.mem_powerset.mp hγ_pow
          obtain ⟨fl, hfl, hsub_fl⟩ := hExtendChain t ht γ
            (fun x hx => ⟨(Finset.mem_filter.mp (hγ_comb hx)).2.1, htet x hx⟩) hcmp
          have hfs_eq : flagSet fl = γ := (Finset.eq_of_subset_of_card_le hsub_fl
            (by rw [(hFlagProps fl hfl).2.2.2.2.1, hc4])).symm
          obtain ⟨haγ, haI⟩ := Finset.mem_inter.mp ha
          have ha_fl : a ∈ flagSet fl := hfs_eq ▸ haγ
          have h3_notI := (hFlagProps fl hfl).2.2.2.2.2.1
          have hor : fl.1 ∈ I₀ ∨ fl.2.1 ∈ I₀ ∨ fl.2.2.1 ∈ I₀ := by
            dsimp only [flagSet] at ha_fl
            rcases Finset.mem_insert.mp ha_fl with rfl | h1_m
            · exact Or.inl haI
            · rcases Finset.mem_insert.mp h1_m with rfl | h2_m
              · exact Or.inr (Or.inl haI)
              · rcases Finset.mem_insert.mp h2_m with rfl | h3_m
                · exact Or.inr (Or.inr haI)
                · rw [Finset.mem_singleton.mp h3_m] at haI; exact absurd haI h3_notI
          exact ⟨fl, ⟨hfl, hor⟩, hfs_eq⟩
        · rintro ⟨fl, ⟨hfl, hor⟩, rfl⟩
          obtain ⟨_, _, _, _, hfs_card, h3_notI, ⟨t, ht, htet_eq⟩, hall_comb, hall_cmp⟩ := hFlagProps fl hfl
          obtain ⟨_, h0_ne, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl
          have htet_all : ∀ x ∈ flagSet fl, x ⊆ tetFinset t := by
            intro x hx; rw [← htet_eq]
            dsimp only [flagSet] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact (h01.subset.trans h12.subset).trans h23.subset
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact h12.subset.trans h23.subset
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact h23.subset
                · rw [Finset.mem_singleton.mp hx3]
          have hne_inter : (flagSet fl ∩ I₀).Nonempty := by
            rcases hor with h0 | h1_b | h2_b
            · exact ⟨fl.1, Finset.mem_inter.mpr ⟨by simp [flagSet], h0⟩⟩
            · exact ⟨fl.2.1, Finset.mem_inter.mpr ⟨by simp [flagSet], h1_b⟩⟩
            · exact ⟨fl.2.2.1, Finset.mem_inter.mpr ⟨by simp [flagSet], h2_b⟩⟩
          have hne_sdiff : (flagSet fl \ I₀).Nonempty :=
            ⟨fl.2.2.2, Finset.mem_sdiff.mpr ⟨by simp [flagSet], h3_notI⟩⟩
          rw [hMW_def, sje_sdMixedChains3, ← hI₀_def]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hall_comb,
            ⟨fl.1, by simp [flagSet]⟩, hall_cmp, t, ht, htet_all⟩, hne_inter, hne_sdiff⟩, hfs_card⟩
      rw [hImgEq, Finset.card_image_of_injOn (hFlagSetInj.mono (by rw [hFmix_def]; exact Finset.filter_subset _ _))]
    have hTrisLen : (sliceTris K tris_D).length = M₄.card + F₂₂.card := by
      rw [hSliceTrisEq, List.length_flatMap, Finset.sum_map_toList, ← hFmix_card]
      have hEachLen : ∀ fl ∈ sliceFlagsFinset K, (emit fl).length =
          (if fl ∈ F_mix then 1 else 0) + (if fl ∈ F₂₂ then 1 else 0) := by
        intro fl hfl
        have h3_notI : fl.2.2.2 ∉ I₀ := (hFlagProps fl hfl).2.2.2.2.2.1
        have hm0 : fl.1 ∈ flagSet fl := by simp [flagSet]
        have hm1 : fl.2.1 ∈ flagSet fl := by simp [flagSet]
        have hm2 : fl.2.2.1 ∈ flagSet fl := by simp [flagSet]
        have hm3 : fl.2.2.2 ∈ flagSet fl := by simp [flagSet]
        rw [hFmix_def, hF22_def]
        simp only [Finset.mem_filter, hfl, true_and]
        dsimp only [emit]
        rw [← hI₀_def]
        by_cases h0 : fl.1 ∈ I₀ <;> by_cases h1_b : fl.2.1 ∈ I₀ <;> by_cases h2_b : fl.2.2.1 ∈ I₀ <;>
          simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)
            (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
          simp only [List.length_cons, List.length_nil, or_true, true_or, ↓reduceIte, not_false_eq_true]; rfl
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
              (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI),
            hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
              (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)]
          simp only [List.singleton_append, List.length_cons, List.length_nil, or_true, true_or, ↓reduceIte, not_false_eq_true]
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
              (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
            hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
              (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
          simp only [List.singleton_append, List.length_cons, List.length_nil, or_true, true_or, ↓reduceIte, not_false_eq_true]
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
            (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b) (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)]
          simp only [List.length_cons, List.length_nil, or_true, true_or, ↓reduceIte, not_false_eq_true]; rfl
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
              (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
            hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
              (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
          simp only [List.singleton_append, List.length_cons, List.length_nil, or_true, true_or, ↓reduceIte, not_false_eq_true]
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
            (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)]
          simp only [List.length_cons, List.length_nil, or_true, true_or, ↓reduceIte, not_false_eq_true]; rfl
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0)
            (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
          simp only [List.length_cons, List.length_nil, or_true, true_or, ↓reduceIte, not_false_eq_true]; rfl
        · simp only [List.length_nil, or_self, ↓reduceIte]; rfl
      rw [Finset.sum_congr rfl hEachLen, Finset.sum_add_distrib]
      have hFmixSub : F_mix ⊆ sliceFlagsFinset K := by rw [hFmix_def]; exact Finset.filter_subset _ _
      have hF22Sub : F₂₂ ⊆ sliceFlagsFinset K := by rw [hF22_def]; exact Finset.filter_subset _ _
      rw [← Finset.card_filter, ← Finset.card_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFmixSub,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF22Sub]
    let comp : Finset (Fin (sliceN K tris_D)) → Finset (Finset (Fin K.n)) := fun e_S =>
      e_S.biUnion (fun j => let p := ((sliceEquiv K tris_D).symm j).val; {p.1, p.2})
    have hCompPair : ∀ (a₁ b₁ a₂ b₂ : Finset (Fin K.n))
        (h₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
        (h₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D),
        comp {mPair a₁ b₁ h₁, mPair a₂ b₂ h₂} = {a₁, b₁} ∪ {a₂, b₂} := by
      intro a₁ b₁ a₂ b₂ h₁ h₂
      ext x
      simp only [comp, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      constructor
      · rintro ⟨j, rfl | rfl, hxj⟩
        · rw [hmPair_def] at hxj; dsimp only at hxj; rw [Equiv.symm_apply_apply] at hxj; exact Or.inl hxj
        · rw [hmPair_def] at hxj; dsimp only at hxj; rw [Equiv.symm_apply_apply] at hxj; exact Or.inr hxj
      · rintro (hx1 | hx2)
        · refine ⟨mPair a₁ b₁ h₁, Or.inl rfl, ?_⟩
          rw [hmPair_def]; dsimp only; rw [Equiv.symm_apply_apply]; exact hx1
        · refine ⟨mPair a₂ b₂ h₂, Or.inr rfl, ?_⟩
          rw [hmPair_def]; dsimp only; rw [Equiv.symm_apply_apply]; exact hx2
    let Φ₃ : Finset (Finset (Fin K.n)) → Finset (Fin (sliceN K tris_D)) := fun γ =>
      ((sdMidpointFinset K tris_D).attach.filter (fun q => q.1.1 ∈ γ ∧ q.1.2 ∈ γ)).image
        (sliceEquiv K tris_D)
    let Φ_diag : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
        Finset (Fin (sliceN K tris_D)) := fun fl =>
      let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
      let A := L.filter (fun s => decide (s ∈ I₀))
      let B := L.filter (fun s => decide (s ∉ I₀))
      match A, B with
      | [a₀, a₁], [b₀, b₁] =>
          match slicePairOpt K tris_D a₀ b₀, slicePairOpt K tris_D a₁ b₁ with
          | some j₁, some j₂ => {j₁, j₂}
          | _, _ => ∅
      | _, _ => ∅
    have hPhi3_12 : ∀ {a₀ b₀ b₁ : Finset (Fin K.n)},
        a₀ ∈ I₀ → b₀ ∉ I₀ → b₁ ∉ I₀ → b₀ ≠ b₁ →
        ∀ (h₁ : (a₀, b₀) ∈ sdMidpointFinset K tris_D)
          (h₂ : (a₀, b₁) ∈ sdMidpointFinset K tris_D),
        Φ₃ {a₀, b₀, b₁} = {mPair a₀ b₀ h₁, mPair a₀ b₁ h₂} := by
      intro a₀ b₀ b₁ ha0 hb0 hb1 _ h₁ h₂
      ext j
      simp only [Φ₃, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨x, y⟩, hxy⟩, ⟨hx_mem, hy_mem⟩, rfl⟩
        dsimp only at hx_mem hy_mem
        have hxy' : (x, y) ∈ sdMidpointFinset K tris_D := hxy
        unfold sdMidpointFinset at hxy'
        rw [← hI₀_def] at hxy'
        have hxI : x ∈ I₀ := (Finset.mem_product.mp (Finset.mem_filter.mp hxy').1).1
        have hyNotI : y ∉ I₀ :=
          (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxy').1).2).2
        have hx_eq : x = a₀ := by
          rcases hx_mem with hx0 | hx1 | hx2
          · exact hx0
          · rw [hx1] at hxI; exact absurd hxI hb0
          · rw [hx2] at hxI; exact absurd hxI hb1
        rcases hy_mem with hy0 | hy1 | hy2
        · rw [hy0] at hyNotI; exact absurd ha0 hyNotI
        · left; rw [hmPair_def]; congr 1; exact Subtype.ext (Prod.ext hx_eq hy1)
        · right; rw [hmPair_def]; congr 1; exact Subtype.ext (Prod.ext hx_eq hy2)
      · rintro (rfl | rfl)
        · exact ⟨⟨(a₀, b₀), h₁⟩, ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, by rw [hmPair_def]⟩
        · exact ⟨⟨(a₀, b₁), h₂⟩, ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, by rw [hmPair_def]⟩
    have hPhi3_21 : ∀ {a₀ a₁ b₀ : Finset (Fin K.n)},
        a₀ ∈ I₀ → a₁ ∈ I₀ → b₀ ∉ I₀ → a₀ ≠ a₁ →
        ∀ (h₁ : (a₀, b₀) ∈ sdMidpointFinset K tris_D)
          (h₂ : (a₁, b₀) ∈ sdMidpointFinset K tris_D),
        Φ₃ {a₀, a₁, b₀} = {mPair a₀ b₀ h₁, mPair a₁ b₀ h₂} := by
      intro a₀ a₁ b₀ ha0 ha1 hb0 _ h₁ h₂
      ext j
      simp only [Φ₃, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨x, y⟩, hxy⟩, ⟨hx_mem, hy_mem⟩, rfl⟩
        dsimp only at hx_mem hy_mem
        have hxy' : (x, y) ∈ sdMidpointFinset K tris_D := hxy
        unfold sdMidpointFinset at hxy'
        rw [← hI₀_def] at hxy'
        have hxI : x ∈ I₀ := (Finset.mem_product.mp (Finset.mem_filter.mp hxy').1).1
        have hyNotI : y ∉ I₀ :=
          (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxy').1).2).2
        have hy_eq : y = b₀ := by
          rcases hy_mem with hy0 | hy1 | hy2
          · rw [hy0] at hyNotI; exact absurd ha0 hyNotI
          · rw [hy1] at hyNotI; exact absurd ha1 hyNotI
          · exact hy2
        rcases hx_mem with hx0 | hx1 | hx2
        · left; rw [hmPair_def]; congr 1; exact Subtype.ext (Prod.ext hx0 hy_eq)
        · right; rw [hmPair_def]; congr 1; exact Subtype.ext (Prod.ext hx1 hy_eq)
        · rw [hx2] at hxI; exact absurd hxI hb0
      · rintro (rfl | rfl)
        · exact ⟨⟨(a₀, b₀), h₁⟩, ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩, by rw [hmPair_def]⟩
        · exact ⟨⟨(a₁, b₀), h₂⟩, ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, by rw [hmPair_def]⟩
    have hM3_props : ∀ γ ∈ M₃,
        (Φ₃ γ).card = 2 ∧ comp (Φ₃ γ) = γ ∧ Φ₃ γ ∈ surf2Edges (sliceN K tris_D) (sliceTris K tris_D) := by
      intro γ hγ
      rw [hM3_def] at hγ
      obtain ⟨hγMW, hc3⟩ := Finset.mem_filter.mp hγ
      rw [hMW_def, sje_sdMixedChains3, ← hI₀_def] at hγMW
      obtain ⟨hγ_ch, hne_in, hne_out⟩ := Finset.mem_filter.mp hγMW
      obtain ⟨hγ_pow, _, hcmp, t, ht, htet⟩ := Finset.mem_filter.mp hγ_ch
      have hγ_comb := Finset.mem_powerset.mp hγ_pow
      obtain ⟨fl, hfl, hγ_sub_fl⟩ := hExtendChain t ht γ
        (fun x hx => ⟨(Finset.mem_filter.mp (hγ_comb hx)).2.1, htet x hx⟩) hcmp
      have hCardSplit : (γ ∩ I₀).card + (γ \ I₀).card = 3 := by
        have hEqNot : γ.filter (fun x => ¬ x ∈ I₀) = γ \ I₀ := by ext x; simp
        have hEqIn : γ.filter (fun x => x ∈ I₀) = γ ∩ I₀ := by ext x; simp
        rw [← hEqIn, ← hEqNot, Finset.card_filter_add_card_filter_not (fun x => x ∈ I₀), hc3]
      have h1_in : 1 ≤ (γ ∩ I₀).card := Finset.one_le_card.mpr hne_in
      have h1_out : 1 ≤ (γ \ I₀).card := Finset.one_le_card.mpr hne_out
      have hex_pair : ∃ (a₁ b₁ a₂ b₂ : Finset (Fin K.n))
          (h₁ : (a₁, b₁) ∈ sdMidpointFinset K tris_D)
          (h₂ : (a₂, b₂) ∈ sdMidpointFinset K tris_D),
          mPair a₁ b₁ h₁ ≠ mPair a₂ b₂ h₂ ∧
          Φ₃ γ = {mPair a₁ b₁ h₁, mPair a₂ b₂ h₂} ∧
          ({a₁, b₁} : Finset (Finset (Fin K.n))) ∪ {a₂, b₂} = γ ∧
          ∃ T ∈ emit fl, {mPair a₁ b₁ h₁, mPair a₂ b₂ h₂} ⊆ T := by
        have h3_notI : fl.2.2.2 ∉ I₀ := (hFlagProps fl hfl).2.2.2.2.2.1
        have hm0 : fl.1 ∈ flagSet fl := by simp [flagSet]
        have hm1 : fl.2.1 ∈ flagSet fl := by simp [flagSet]
        have hm2 : fl.2.2.1 ∈ flagSet fl := by simp [flagSet]
        have hm3 : fl.2.2.2 ∈ flagSet fl := by simp [flagSet]
        have hIn4 : ∀ {x : Finset (Fin K.n)}, x ∈ flagSet fl →
            x = fl.1 ∨ x = fl.2.1 ∨ x = fl.2.2.1 ∨ x = fl.2.2.2 := by
          intro x hx; dsimp only [flagSet] at hx; simpa using hx
        rcases (by omega : (γ ∩ I₀).card = 1 ∧ (γ \ I₀).card = 2 ∨
            (γ ∩ I₀).card = 2 ∧ (γ \ I₀).card = 1) with ⟨hin1, hout2⟩ | ⟨hin2, hout1⟩
        · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hin1
          obtain ⟨b₀, b₁, hb01_ne, hb_eq⟩ := Finset.card_eq_two.mp hout2
          have ha0_mem : a₀ ∈ γ ∩ I₀ := ha₀_eq ▸ Finset.mem_singleton_self a₀
          have hb0_mem : b₀ ∈ γ \ I₀ := hb_eq ▸ Finset.mem_insert_self b₀ {b₁}
          have hb1_mem : b₁ ∈ γ \ I₀ := hb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
          obtain ⟨ha0γ, ha0I⟩ := Finset.mem_inter.mp ha0_mem
          obtain ⟨hb0γ, hb0NotI⟩ := Finset.mem_sdiff.mp hb0_mem
          obtain ⟨hb1γ, hb1NotI⟩ := Finset.mem_sdiff.mp hb1_mem
          have hγ_eq : γ = {a₀, b₀, b₁} := by
            ext z; constructor
            · intro hz
              by_cases hzI : z ∈ I₀
              · have : z ∈ γ ∩ I₀ := Finset.mem_inter.mpr ⟨hz, hzI⟩
                rw [ha₀_eq] at this; simp [Finset.mem_singleton.mp this]
              · have : z ∈ γ \ I₀ := Finset.mem_sdiff.mpr ⟨hz, hzI⟩
                rw [hb_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; exact Or.inr this
            · intro hz
              rcases Finset.mem_insert.mp hz with rfl | hzb
              · exact ha0γ
              · rcases Finset.mem_insert.mp hzb with rfl | hzb1
                · exact hb0γ
                · rw [Finset.mem_singleton.mp hzb1]; exact hb1γ
          have h₁ := hFlagMid fl hfl a₀ (hγ_sub_fl ha0γ) b₀ (hγ_sub_fl hb0γ) ha0I hb0NotI
          have h₂ := hFlagMid fl hfl a₀ (hγ_sub_fl ha0γ) b₁ (hγ_sub_fl hb1γ) ha0I hb1NotI
          have hm_ne : mPair a₀ b₀ h₁ ≠ mPair a₀ b₁ h₂ := fun h => by
            rw [hmPair_def] at h
            exact hb01_ne (Prod.mk.inj (Subtype.ext_iff.mp ((sliceEquiv K tris_D).injective h))).2
          refine ⟨a₀, b₀, a₀, b₁, h₁, h₂, hm_ne,
            by rw [hγ_eq, hPhi3_12 ha0I hb0NotI hb1NotI hb01_ne h₁ h₂],
            by rw [hγ_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
               exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inl))
                 (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inr)),
                 fun h => h.elim (Or.inl ∘ Or.inl) (fun h1 => h1.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr))⟩, ?_⟩
          dsimp only [emit]
          rw [← hI₀_def]
          have ha0_fl := hγ_sub_fl ha0γ
          have hb0_fl := hγ_sub_fl hb0γ
          have hb1_fl := hγ_sub_fl hb1γ
          by_cases h0 : fl.1 ∈ I₀ <;> by_cases h1_b : fl.2.1 ∈ I₀ <;> by_cases h2_b : fl.2.2.1 ∈ I₀ <;>
            simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
          · exfalso
            have hb0_3 : b₀ = fl.2.2.2 := by
              rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb0NotI
              · exact absurd h1_b hb0NotI
              · exact absurd h2_b hb0NotI
              · rfl
            have hb1_3 : b₁ = fl.2.2.2 := by
              rcases hIn4 hb1_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb1NotI
              · exact absurd h1_b hb1NotI
              · exact absurd h2_b hb1NotI
              · rfl
            exact hb01_ne (hb0_3.trans hb1_3.symm)
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
                  (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI),
                hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
                  (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)]
            have hb0_23 : b₀ = fl.2.2.1 ∨ b₀ = fl.2.2.2 := by
              rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb0NotI
              · exact absurd h1_b hb0NotI
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hb1_23 : b₁ = fl.2.2.1 ∨ b₁ = fl.2.2.2 := by
              rcases hIn4 hb1_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb1NotI
              · exact absurd h1_b hb1NotI
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
            · refine ⟨_, List.mem_cons_self, ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases hb0_23 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases hb1_23 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases hb0_23 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases hb1_23 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · exact absurd ha0I h2_b
            · exact absurd ha0I h3_notI
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
                  (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
                hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
                  (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
            have hb0_13 : b₀ = fl.2.1 ∨ b₀ = fl.2.2.2 := by
              rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb0NotI
              · exact Or.inl rfl
              · exact absurd h2_b hb0NotI
              · exact Or.inr rfl
            have hb1_13 : b₁ = fl.2.1 ∨ b₁ = fl.2.2.2 := by
              rcases hIn4 hb1_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb1NotI
              · exact Or.inl rfl
              · exact absurd h2_b hb1NotI
              · exact Or.inr rfl
            rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
            · refine ⟨_, List.mem_cons_self, ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases hb0_13 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases hb1_13 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · exact absurd ha0I h1_b
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases hb0_13 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases hb1_13 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · exact absurd ha0I h3_notI
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
              (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b) (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)]
            have ha_eq : a₀ = fl.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd ha0I h1_b
              · exact absurd ha0I h2_b
              · exact absurd ha0I h3_notI
            subst ha_eq
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj2
            · rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb0NotI
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · rw [Finset.mem_singleton.mp hj2]
              rcases hIn4 hb1_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb1NotI
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
                  (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
                hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
                  (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
            have hb0_03 : b₀ = fl.1 ∨ b₀ = fl.2.2.2 := by
              rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd h1_b hb0NotI
              · exact absurd h2_b hb0NotI
              · exact Or.inr rfl
            have hb1_03 : b₁ = fl.1 ∨ b₁ = fl.2.2.2 := by
              rcases hIn4 hb1_fl with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd h1_b hb1NotI
              · exact absurd h2_b hb1NotI
              · exact Or.inr rfl
            rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
            · exact absurd ha0I h0
            · refine ⟨_, List.mem_cons_self, ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases hb0_03 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases hb1_03 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases hb0_03 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases hb1_03 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · exact absurd ha0I h3_notI
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
              (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)]
            have ha_eq : a₀ = fl.2.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · exact absurd ha0I h0
              · rfl
              · exact absurd ha0I h2_b
              · exact absurd ha0I h3_notI
            subst ha_eq
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj2
            · rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · exact absurd h1_b hb0NotI
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · rw [Finset.mem_singleton.mp hj2]
              rcases hIn4 hb1_fl with rfl | rfl | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · exact absurd h1_b hb1NotI
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0)
              (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
            have ha_eq : a₀ = fl.2.2.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · exact absurd ha0I h0
              · exact absurd ha0I h1_b
              · rfl
              · exact absurd ha0I h3_notI
            subst ha_eq
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj2
            · rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · exact absurd h2_b hb0NotI
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · rw [Finset.mem_singleton.mp hj2]
              rcases hIn4 hb1_fl with rfl | rfl | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · exact absurd h2_b hb1NotI
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
            · exact absurd ha0I h0
            · exact absurd ha0I h1_b
            · exact absurd ha0I h2_b
            · exact absurd ha0I h3_notI
        · obtain ⟨a₀, a₁, ha01_ne, ha_eq⟩ := Finset.card_eq_two.mp hin2
          obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hout1
          have ha0_mem : a₀ ∈ γ ∩ I₀ := ha_eq ▸ Finset.mem_insert_self a₀ {a₁}
          have ha1_mem : a₁ ∈ γ ∩ I₀ := ha_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)
          have hb0_mem : b₀ ∈ γ \ I₀ := hb₀_eq ▸ Finset.mem_singleton_self b₀
          obtain ⟨ha0γ, ha0I⟩ := Finset.mem_inter.mp ha0_mem
          obtain ⟨ha1γ, ha1I⟩ := Finset.mem_inter.mp ha1_mem
          obtain ⟨hb0γ, hb0NotI⟩ := Finset.mem_sdiff.mp hb0_mem
          have hγ_eq : γ = {a₀, a₁, b₀} := by
            ext z; constructor
            · intro hz
              by_cases hzI : z ∈ I₀
              · have : z ∈ γ ∩ I₀ := Finset.mem_inter.mpr ⟨hz, hzI⟩
                rw [ha_eq] at this
                rcases Finset.mem_insert.mp this with rfl | hz1
                · simp
                · rw [Finset.mem_singleton.mp hz1]; simp
              · have : z ∈ γ \ I₀ := Finset.mem_sdiff.mpr ⟨hz, hzI⟩
                rw [hb₀_eq] at this; rw [Finset.mem_singleton.mp this]; simp
            · intro hz
              rcases Finset.mem_insert.mp hz with rfl | hza
              · exact ha0γ
              · rcases Finset.mem_insert.mp hza with rfl | hzb
                · exact ha1γ
                · rw [Finset.mem_singleton.mp hzb]; exact hb0γ
          have h₁ := hFlagMid fl hfl a₀ (hγ_sub_fl ha0γ) b₀ (hγ_sub_fl hb0γ) ha0I hb0NotI
          have h₂ := hFlagMid fl hfl a₁ (hγ_sub_fl ha1γ) b₀ (hγ_sub_fl hb0γ) ha1I hb0NotI
          have hm_ne : mPair a₀ b₀ h₁ ≠ mPair a₁ b₀ h₂ := fun h => by
            rw [hmPair_def] at h
            exact ha01_ne (Prod.mk.inj (Subtype.ext_iff.mp ((sliceEquiv K tris_D).injective h))).1
          refine ⟨a₀, b₀, a₁, b₀, h₁, h₂, hm_ne,
            by rw [hγ_eq, hPhi3_21 ha0I ha1I hb0NotI ha01_ne h₁ h₂],
            by rw [hγ_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
               exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inr))
                 (fun h1 => h1.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)),
                 fun h => h.elim (Or.inl ∘ Or.inl) (fun h1 => h1.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))⟩, ?_⟩
          dsimp only [emit]
          rw [← hI₀_def]
          have ha0_fl := hγ_sub_fl ha0γ
          have ha1_fl := hγ_sub_fl ha1γ
          have hb0_fl := hγ_sub_fl hb0γ
          by_cases h0 : fl.1 ∈ I₀ <;> by_cases h1_b : fl.2.1 ∈ I₀ <;> by_cases h2_b : fl.2.2.1 ∈ I₀ <;>
            simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)
              (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
            have hb_eq : b₀ = fl.2.2.2 := by
              rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
              · exact absurd h0 hb0NotI
              · exact absurd h1_b hb0NotI
              · exact absurd h2_b hb0NotI
              · rfl
            subst hb_eq
            refine ⟨_, List.mem_singleton_self _, ?_⟩
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj2
            · rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · exact absurd ha0I h3_notI
            · rw [Finset.mem_singleton.mp hj2]
              rcases hIn4 ha1_fl with rfl | rfl | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · exact absurd ha1I h3_notI
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
                  (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI),
                hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b)
                  (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)]
            have ha0_01 : a₀ = fl.1 ∨ a₀ = fl.2.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd ha0I h2_b
              · exact absurd ha0I h3_notI
            have ha1_01 : a₁ = fl.1 ∨ a₁ = fl.2.1 := by
              rcases hIn4 ha1_fl with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd ha1I h2_b
              · exact absurd ha1I h3_notI
            rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
            · exact absurd h0 hb0NotI
            · exact absurd h1_b hb0NotI
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases ha0_01 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases ha1_01 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · refine ⟨_, List.mem_cons_self, ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases ha0_01 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases ha1_01 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
                  (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
                hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
                  (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
            have ha0_02 : a₀ = fl.1 ∨ a₀ = fl.2.2.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd ha0I h1_b
              · exact Or.inr rfl
              · exact absurd ha0I h3_notI
            have ha1_02 : a₁ = fl.1 ∨ a₁ = fl.2.2.1 := by
              rcases hIn4 ha1_fl with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd ha1I h1_b
              · exact Or.inr rfl
              · exact absurd ha1I h3_notI
            rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
            · exact absurd h0 hb0NotI
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases ha0_02 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases ha1_02 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · exact absurd h2_b hb0NotI
            · refine ⟨_, List.mem_cons_self, ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases ha0_02 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases ha1_02 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · exfalso
            have ha0_0 : a₀ = fl.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd ha0I h1_b
              · exact absurd ha0I h2_b
              · exact absurd ha0I h3_notI
            have ha1_0 : a₁ = fl.1 := by
              rcases hIn4 ha1_fl with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd ha1I h1_b
              · exact absurd ha1I h2_b
              · exact absurd ha1I h3_notI
            exact ha01_ne (ha0_0.trans ha1_0.symm)
          · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
                  (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI),
                hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
                  (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)]
            have ha0_12 : a₀ = fl.2.1 ∨ a₀ = fl.2.2.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · exact absurd ha0I h0
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd ha0I h3_notI
            have ha1_12 : a₁ = fl.2.1 ∨ a₁ = fl.2.2.1 := by
              rcases hIn4 ha1_fl with rfl | rfl | rfl | rfl
              · exact absurd ha1I h0
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd ha1I h3_notI
            rcases hIn4 hb0_fl with rfl | rfl | rfl | rfl
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases ha0_12 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases ha1_12 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
            · exact absurd h1_b hb0NotI
            · exact absurd h2_b hb0NotI
            · refine ⟨_, List.mem_cons_self, ?_⟩
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj2
              · rcases ha0_12 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
              · rw [Finset.mem_singleton.mp hj2]; rcases ha1_12 with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · exfalso
            have ha0_1 : a₀ = fl.2.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · exact absurd ha0I h0
              · rfl
              · exact absurd ha0I h2_b
              · exact absurd ha0I h3_notI
            have ha1_1 : a₁ = fl.2.1 := by
              rcases hIn4 ha1_fl with rfl | rfl | rfl | rfl
              · exact absurd ha1I h0
              · rfl
              · exact absurd ha1I h2_b
              · exact absurd ha1I h3_notI
            exact ha01_ne (ha0_1.trans ha1_1.symm)
          · exfalso
            have ha0_2 : a₀ = fl.2.2.1 := by
              rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
              · exact absurd ha0I h0
              · exact absurd ha0I h1_b
              · rfl
              · exact absurd ha0I h3_notI
            have ha1_2 : a₁ = fl.2.2.1 := by
              rcases hIn4 ha1_fl with rfl | rfl | rfl | rfl
              · exact absurd ha1I h0
              · exact absurd ha1I h1_b
              · rfl
              · exact absurd ha1I h3_notI
            exact ha01_ne (ha0_2.trans ha1_2.symm)
          · rcases hIn4 ha0_fl with rfl | rfl | rfl | rfl
            · exact absurd ha0I h0
            · exact absurd ha0I h1_b
            · exact absurd ha0I h2_b
            · exact absurd ha0I h3_notI
      obtain ⟨a₁, b₁, a₂, b₂, h₁, h₂, hm_ne, hphi_eq, hcomp_u, T, hT_emit, hsubT⟩ := hex_pair
      refine ⟨by rw [hphi_eq, Finset.card_pair hm_ne],
        by rw [hphi_eq, hCompPair a₁ b₁ a₂ b₂ h₁ h₂, hcomp_u],
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hphi_eq, Finset.card_pair hm_ne],
          T, List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hT_emit⟩,
          by rwa [hphi_eq]⟩⟩
    have hF22_props : ∀ fl ∈ F₂₂,
        (Φ_diag fl).card = 2 ∧ comp (Φ_diag fl) = flagSet fl ∧
        Φ_diag fl ∈ surf2Edges (sliceN K tris_D) (sliceTris K tris_D) := by
      intro fl hfl22
      rw [hF22_def] at hfl22
      obtain ⟨hfl, hlen2⟩ := Finset.mem_filter.mp hfl22
      obtain ⟨hc1, hc2, hc3, hc4, _, h3_notI, _⟩ := hFlagProps fl hfl
      have hm0 : fl.1 ∈ flagSet fl := by simp [flagSet]
      have hm1 : fl.2.1 ∈ flagSet fl := by simp [flagSet]
      have hm2 : fl.2.2.1 ∈ flagSet fl := by simp [flagSet]
      have hm3 : fl.2.2.2 ∈ flagSet fl := by simp [flagSet]
      have hex_diag : ∃ (a₀ b₀ a₁ b₁ : Finset (Fin K.n))
          (h₁ : (a₀, b₀) ∈ sdMidpointFinset K tris_D)
          (h₂ : (a₁, b₁) ∈ sdMidpointFinset K tris_D),
          a₀ ≠ a₁ ∧
          Φ_diag fl = {mPair a₀ b₀ h₁, mPair a₁ b₁ h₂} ∧
          ({a₀, b₀} : Finset (Finset (Fin K.n))) ∪ {a₁, b₁} = flagSet fl ∧
          ∃ T ∈ emit fl, {mPair a₀ b₀ h₁, mPair a₁ b₁ h₂} ⊆ T := by
        dsimp only [Φ_diag, emit]
        rw [← hI₀_def]
        by_cases h0 : fl.1 ∈ I₀ <;> by_cases h1_b : fl.2.1 ∈ I₀ <;> by_cases h2_b : fl.2.2.1 ∈ I₀
        all_goals simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true, List.length] at hlen2 ⊢
        all_goals (try omega)
        · have hd1 := hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b
          have hd2 := hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI
          rw [hPairOptEq _ _ hd1, hPairOptEq _ _ hd2,
              hTriOptEq _ _ _ _ _ _ hd1 (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) hd2]
          refine ⟨fl.1, fl.2.2.1, fl.2.1, fl.2.2.2, hd1, hd2,
            fun h => by rw [h] at hc1; omega, rfl,
            by ext z; simp only [flagSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
               exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inl))
                 (fun h1 => h1.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)),
                 fun h => h.elim (Or.inl ∘ Or.inl) (fun h1 => h1.elim (Or.inr ∘ Or.inl)
                   (fun h2 => h2.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr)))⟩,
            _, List.mem_append_left _ (List.mem_singleton_self _),
            by intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj3
               · exact Finset.mem_insert_self _ _
               · rw [Finset.mem_singleton.mp hj3]
                 exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        · have hd1 := hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b
          have hd2 := hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI
          rw [hPairOptEq _ _ hd1, hPairOptEq _ _ hd2,
              hTriOptEq _ _ _ _ _ _ hd1 (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI) hd2]
          refine ⟨fl.1, fl.2.1, fl.2.2.1, fl.2.2.2, hd1, hd2,
            fun h => by rw [h] at hc1; omega, rfl,
            by ext z; simp only [flagSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
               exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inl))
                 (fun h1 => h1.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)),
                 fun h => h.elim (Or.inl ∘ Or.inl) (fun h1 => h1.elim (Or.inl ∘ Or.inr)
                   (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)))⟩,
            _, List.mem_append_left _ (List.mem_singleton_self _),
            by intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj3
               · exact Finset.mem_insert_self _ _
               · rw [Finset.mem_singleton.mp hj3]
                 exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        · have hd1 := hFlagMid fl hfl _ hm1 _ hm0 h1_b h0
          have hd2 := hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI
          rw [hPairOptEq _ _ hd1, hPairOptEq _ _ hd2,
              hTriOptEq _ _ _ _ _ _ hd1 (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) hd2]
          refine ⟨fl.2.1, fl.1, fl.2.2.1, fl.2.2.2, hd1, hd2,
            fun h => by rw [h] at hc2; omega, rfl,
            by ext z; simp only [flagSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
               exact ⟨fun h => h.elim (fun h1 => h1.elim (Or.inr ∘ Or.inl) Or.inl)
                 (fun h1 => h1.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)),
                 fun h => h.elim (Or.inl ∘ Or.inr) (fun h1 => h1.elim (Or.inl ∘ Or.inl)
                   (fun h2 => h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)))⟩,
            _, List.mem_append_left _ (List.mem_singleton_self _),
            by intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj3
               · exact Finset.mem_insert_self _ _
               · rw [Finset.mem_singleton.mp hj3]
                 exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      obtain ⟨a₀, b₀, a₁, b₁, h₁, h₂, ha01_ne, hdiag_eq, hcomp_u, T, hT_emit, hsubT⟩ := hex_diag
      have hm_ne : mPair a₀ b₀ h₁ ≠ mPair a₁ b₁ h₂ := fun h => by
        rw [hmPair_def] at h
        exact ha01_ne (Prod.mk.inj (Subtype.ext_iff.mp ((sliceEquiv K tris_D).injective h))).1
      refine ⟨by rw [hdiag_eq, Finset.card_pair hm_ne],
        by rw [hdiag_eq, hCompPair a₀ b₀ a₁ b₁ h₁ h₂, hcomp_u],
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdiag_eq, Finset.card_pair hm_ne],
          T, List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hT_emit⟩,
          by rwa [hdiag_eq]⟩⟩
    have hSub2Of3 : ∀ {α : Type} [DecidableEq α] {e : Finset α} {j₁ j₂ j₃ : α},
        e.card = 2 → e ⊆ {j₁, j₂, j₃} →
        e = {j₁, j₂} ∨ e = {j₁, j₃} ∨ e = {j₂, j₃} := by
      intro α _ e j₁ j₂ j₃ hc2 hsub
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hc2
      have hu := hsub (Finset.mem_insert_self u {w})
      have hw := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with hu1 | hu2 | hu3 <;> rcases hw with hw1 | hw2 | hw3
      · rw [hu1, hw1] at huw; exact absurd rfl huw
      · rw [hu1, hw2]; exact Or.inl rfl
      · rw [hu1, hw3]; exact Or.inr (Or.inl rfl)
      · rw [hu2, hw1]; exact Or.inl (Finset.pair_comm j₂ j₁)
      · rw [hu2, hw2] at huw; exact absurd rfl huw
      · rw [hu2, hw3]; exact Or.inr (Or.inr rfl)
      · rw [hu3, hw1]; exact Or.inr (Or.inl (Finset.pair_comm j₃ j₁))
      · rw [hu3, hw2]; exact Or.inr (Or.inr (Finset.pair_comm j₃ j₂))
      · rw [hu3, hw3] at huw; exact absurd rfl huw
    have hMakeM3_12 : ∀ fl ∈ sliceFlagsFinset K, ∀ a₀ ∈ flagSet fl, ∀ b₀ ∈ flagSet fl, ∀ b₁ ∈ flagSet fl,
        a₀ ∈ I₀ → b₀ ∉ I₀ → b₁ ∉ I₀ → b₀ ≠ b₁ →
        {a₀, b₀, b₁} ∈ M₃ := by
      intro fl hfl a₀ ha₀ b₀ hb₀ b₁ hb₁ ha0I hb0NotI hb1NotI hb01_ne
      obtain ⟨_, _, _, _, _, _, ⟨t, ht, htet_eq⟩, hall_comb, hall_cmp⟩ := hFlagProps fl hfl
      obtain ⟨_, _, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl
      have hsub_fl : ({a₀, b₀, b₁} : Finset (Finset (Fin K.n))) ⊆ flagSet fl := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact ha₀
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact hb₀
          · rw [Finset.mem_singleton.mp hz2]; exact hb₁
      have htet_all : ∀ x ∈ ({a₀, b₀, b₁} : Finset (Finset (Fin K.n))), x ⊆ tetFinset t := by
        intro x hx; rw [← htet_eq]
        have hxf := hsub_fl hx
        dsimp only [flagSet] at hxf
        rcases Finset.mem_insert.mp hxf with rfl | hx1
        · exact (h01.subset.trans h12.subset).trans h23.subset
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact h12.subset.trans h23.subset
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact h23.subset
            · rw [Finset.mem_singleton.mp hx3]
      have hc3_set : ({a₀, b₀, b₁} : Finset (Finset (Fin K.n))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hb01_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hb0NotI ha0I
        · exact hb1NotI ha0I
      rw [hM3_def, Finset.mem_filter, hMW_def, sje_sdMixedChains3, ← hI₀_def]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun x hx => hall_comb x (hsub_fl hx)),
         Finset.insert_nonempty _ _,
         fun x hx y hy => hall_cmp x (hsub_fl hx) y (hsub_fl hy),
         t, ht, htet_all⟩,
        ⟨a₀, Finset.mem_inter.mpr ⟨by simp, ha0I⟩⟩,
        ⟨b₀, Finset.mem_sdiff.mpr ⟨by simp, hb0NotI⟩⟩⟩, hc3_set⟩
    have hMakeM3_21 : ∀ fl ∈ sliceFlagsFinset K, ∀ a₀ ∈ flagSet fl, ∀ a₁ ∈ flagSet fl, ∀ b₀ ∈ flagSet fl,
        a₀ ∈ I₀ → a₁ ∈ I₀ → b₀ ∉ I₀ → a₀ ≠ a₁ →
        {a₀, a₁, b₀} ∈ M₃ := by
      intro fl hfl a₀ ha₀ a₁ ha₁ b₀ hb₀ ha0I ha1I hb0NotI ha01_ne
      obtain ⟨_, _, _, _, _, _, ⟨t, ht, htet_eq⟩, hall_comb, hall_cmp⟩ := hFlagProps fl hfl
      obtain ⟨_, _, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl
      have hsub_fl : ({a₀, a₁, b₀} : Finset (Finset (Fin K.n))) ⊆ flagSet fl := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact ha₀
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact ha₁
          · rw [Finset.mem_singleton.mp hz2]; exact hb₀
      have htet_all : ∀ x ∈ ({a₀, a₁, b₀} : Finset (Finset (Fin K.n))), x ⊆ tetFinset t := by
        intro x hx; rw [← htet_eq]
        have hxf := hsub_fl hx
        dsimp only [flagSet] at hxf
        rcases Finset.mem_insert.mp hxf with rfl | hx1
        · exact (h01.subset.trans h12.subset).trans h23.subset
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact h12.subset.trans h23.subset
          · rcases Finset.mem_insert.mp hx2 with rfl | hx3
            · exact h23.subset
            · rw [Finset.mem_singleton.mp hx3]
      have hc3_set : ({a₀, a₁, b₀} : Finset (Finset (Fin K.n))).card = 3 := by
        have ha1b0_ne : a₁ ≠ b₀ := fun h => hb0NotI (h ▸ ha1I)
        rw [Finset.card_insert_of_notMem, Finset.card_pair ha1b0_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact ha01_ne rfl
        · exact hb0NotI ha0I
      rw [hM3_def, Finset.mem_filter, hMW_def, sje_sdMixedChains3, ← hI₀_def]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (fun x hx => hall_comb x (hsub_fl hx)),
         Finset.insert_nonempty _ _,
         fun x hx y hy => hall_cmp x (hsub_fl hx) y (hsub_fl hy),
         t, ht, htet_all⟩,
        ⟨a₀, Finset.mem_inter.mpr ⟨by simp, ha0I⟩⟩,
        ⟨b₀, Finset.mem_sdiff.mpr ⟨by simp, hb0NotI⟩⟩⟩, hc3_set⟩
    have hSurfEdgesEq : surf2Edges (sliceN K tris_D) (sliceTris K tris_D) =
        M₃.image Φ₃ ∪ F₂₂.image Φ_diag := by
      ext e_S
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro he
        obtain ⟨_, he2, T, hT_mem, heT⟩ := Finset.mem_filter.mp he
        rw [hSliceTrisEq, List.mem_flatMap] at hT_mem
        obtain ⟨fl, hfl_list, hT_emit⟩ := hT_mem
        have hfl : fl ∈ sliceFlagsFinset K := Finset.mem_toList.mp hfl_list
        obtain ⟨hc1, hc2, hc3, hc4, _, h3_notI, _⟩ := hFlagProps fl hfl
        have hne01 : fl.1 ≠ fl.2.1 := fun h => by rw [h] at hc1; omega
        have hne02 : fl.1 ≠ fl.2.2.1 := fun h => by rw [h] at hc1; omega
        have hne03 : fl.1 ≠ fl.2.2.2 := fun h => by rw [h] at hc1; omega
        have hne12 : fl.2.1 ≠ fl.2.2.1 := fun h => by rw [h] at hc2; omega
        have hne13 : fl.2.1 ≠ fl.2.2.2 := fun h => by rw [h] at hc2; omega
        have hne23 : fl.2.2.1 ≠ fl.2.2.2 := fun h => by rw [h] at hc3; omega
        have hm0 : fl.1 ∈ flagSet fl := by simp [flagSet]
        have hm1 : fl.2.1 ∈ flagSet fl := by simp [flagSet]
        have hm2 : fl.2.2.1 ∈ flagSet fl := by simp [flagSet]
        have hm3 : fl.2.2.2 ∈ flagSet fl := by simp [flagSet]
        dsimp only [emit] at hT_emit
        rw [← hI₀_def] at hT_emit
        by_cases h0 : fl.1 ∈ I₀ <;> by_cases h1_b : fl.2.1 ∈ I₀ <;> by_cases h2_b : fl.2.2.1 ∈ I₀
        all_goals simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true] at hT_emit
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)
            (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSub2Of3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm0 _ hm1 _ hm3 h0 h1_b h3_notI hne01,
              hPhi3_21 h0 h1_b h3_notI hne01 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm0 _ hm2 _ hm3 h0 h2_b h3_notI hne02,
              hPhi3_21 h0 h2_b h3_notI hne02 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm1 _ hm2 _ hm3 h1_b h2_b h3_notI hne12,
              hPhi3_21 h1_b h2_b h3_notI hne12 _ _⟩
        · have hfl22 : fl ∈ F₂₂ := by
            rw [hF22_def, Finset.mem_filter]
            exact ⟨hfl, by simp [List.filter, h0, h1_b, h2_b, h3_notI]⟩
          have hd02 := hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b
          have hd03 := hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI
          have hd12 := hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b
          have hd13 := hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI
          have hdiag_val : Φ_diag fl = {mPair fl.1 fl.2.2.1 hd02, mPair fl.2.1 fl.2.2.2 hd13} := by
            dsimp only [Φ_diag]
            simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
            rw [hPairOptEq _ _ hd02, hPairOptEq _ _ hd13]
          rw [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13] at hT_emit
          rcases List.mem_cons.mp hT_emit with rfl | hT2
          · rcases hSub2Of3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm0 _ hm2 _ hm3 h0 h2_b h3_notI hne23,
                hPhi3_12 h0 h2_b h3_notI hne23 _ _⟩
            · exact Or.inr ⟨fl, hfl22, hdiag_val⟩
            · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm0 _ hm1 _ hm3 h0 h1_b h3_notI hne01,
                hPhi3_21 h0 h1_b h3_notI hne01 _ _⟩
          · rw [List.mem_singleton.mp hT2] at heT
            rcases hSub2Of3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm0 _ hm1 _ hm2 h0 h1_b h2_b hne01,
                hPhi3_21 h0 h1_b h2_b hne01 _ _⟩
            · exact Or.inr ⟨fl, hfl22, hdiag_val⟩
            · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm1 _ hm2 _ hm3 h1_b h2_b h3_notI hne23,
                hPhi3_12 h1_b h2_b h3_notI hne23 _ _⟩
        · have hfl22 : fl ∈ F₂₂ := by
            rw [hF22_def, Finset.mem_filter]
            exact ⟨hfl, by simp [List.filter, h0, h1_b, h2_b, h3_notI]⟩
          have hd01 := hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b
          have hd03 := hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI
          have hd21 := hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b
          have hd23 := hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI
          have hdiag_val : Φ_diag fl = {mPair fl.1 fl.2.1 hd01, mPair fl.2.2.1 fl.2.2.2 hd23} := by
            dsimp only [Φ_diag]
            simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
            rw [hPairOptEq _ _ hd01, hPairOptEq _ _ hd23]
          rw [hTriOptEq _ _ _ _ _ _ hd01 hd03 hd23, hTriOptEq _ _ _ _ _ _ hd01 hd21 hd23] at hT_emit
          rcases List.mem_cons.mp hT_emit with rfl | hT2
          · rcases hSub2Of3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm0 _ hm1 _ hm3 h0 h1_b h3_notI hne13,
                hPhi3_12 h0 h1_b h3_notI hne13 _ _⟩
            · exact Or.inr ⟨fl, hfl22, hdiag_val⟩
            · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm0 _ hm2 _ hm3 h0 h2_b h3_notI hne02,
                hPhi3_21 h0 h2_b h3_notI hne02 _ _⟩
          · rw [List.mem_singleton.mp hT2] at heT
            rcases hSub2Of3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm0 _ hm2 _ hm1 h0 h2_b h1_b hne02,
                hPhi3_21 h0 h2_b h1_b hne02 _ _⟩
            · exact Or.inr ⟨fl, hfl22, hdiag_val⟩
            · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm2 _ hm1 _ hm3 h2_b h1_b h3_notI hne13,
                hPhi3_12 h2_b h1_b h3_notI hne13 _ _⟩
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm0 _ hm1 h0 h1_b)
            (hFlagMid fl hfl _ hm0 _ hm2 h0 h2_b) (hFlagMid fl hfl _ hm0 _ hm3 h0 h3_notI)] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSub2Of3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm0 _ hm1 _ hm2 h0 h1_b h2_b hne12,
              hPhi3_12 h0 h1_b h2_b hne12 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm0 _ hm1 _ hm3 h0 h1_b h3_notI hne13,
              hPhi3_12 h0 h1_b h3_notI hne13 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm0 _ hm2 _ hm3 h0 h2_b h3_notI hne23,
              hPhi3_12 h0 h2_b h3_notI hne23 _ _⟩
        · have hfl22 : fl ∈ F₂₂ := by
            rw [hF22_def, Finset.mem_filter]
            exact ⟨hfl, by simp [List.filter, h0, h1_b, h2_b, h3_notI]⟩
          have hd10 := hFlagMid fl hfl _ hm1 _ hm0 h1_b h0
          have hd13 := hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI
          have hd20 := hFlagMid fl hfl _ hm2 _ hm0 h2_b h0
          have hd23 := hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI
          have hdiag_val : Φ_diag fl = {mPair fl.2.1 fl.1 hd10, mPair fl.2.2.1 fl.2.2.2 hd23} := by
            dsimp only [Φ_diag]
            simp only [List.filter, h0, h1_b, h2_b, h3_notI, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
            rw [hPairOptEq _ _ hd10, hPairOptEq _ _ hd23]
          rw [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23] at hT_emit
          rcases List.mem_cons.mp hT_emit with rfl | hT2
          · rcases hSub2Of3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm1 _ hm0 _ hm3 h1_b h0 h3_notI hne03,
                hPhi3_12 h1_b h0 h3_notI hne03 _ _⟩
            · exact Or.inr ⟨fl, hfl22, hdiag_val⟩
            · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm1 _ hm2 _ hm3 h1_b h2_b h3_notI hne12,
                hPhi3_21 h1_b h2_b h3_notI hne12 _ _⟩
          · rw [List.mem_singleton.mp hT2] at heT
            rcases hSub2Of3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨_, hMakeM3_21 fl hfl _ hm1 _ hm2 _ hm0 h1_b h2_b h0 hne12,
                hPhi3_21 h1_b h2_b h0 hne12 _ _⟩
            · exact Or.inr ⟨fl, hfl22, hdiag_val⟩
            · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm2 _ hm0 _ hm3 h2_b h0 h3_notI hne03,
                hPhi3_12 h2_b h0 h3_notI hne03 _ _⟩
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm1 _ hm0 h1_b h0)
            (hFlagMid fl hfl _ hm1 _ hm2 h1_b h2_b) (hFlagMid fl hfl _ hm1 _ hm3 h1_b h3_notI)] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSub2Of3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm1 _ hm0 _ hm2 h1_b h0 h2_b hne02,
              hPhi3_12 h1_b h0 h2_b hne02 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm1 _ hm0 _ hm3 h1_b h0 h3_notI hne03,
              hPhi3_12 h1_b h0 h3_notI hne03 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm1 _ hm2 _ hm3 h1_b h2_b h3_notI hne23,
              hPhi3_12 h1_b h2_b h3_notI hne23 _ _⟩
        · rw [hTriOptEq _ _ _ _ _ _ (hFlagMid fl hfl _ hm2 _ hm0 h2_b h0)
            (hFlagMid fl hfl _ hm2 _ hm1 h2_b h1_b) (hFlagMid fl hfl _ hm2 _ hm3 h2_b h3_notI)] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSub2Of3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm2 _ hm0 _ hm1 h2_b h0 h1_b hne01,
              hPhi3_12 h2_b h0 h1_b hne01 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm2 _ hm0 _ hm3 h2_b h0 h3_notI hne03,
              hPhi3_12 h2_b h0 h3_notI hne03 _ _⟩
          · exact Or.inl ⟨_, hMakeM3_12 fl hfl _ hm2 _ hm1 _ hm3 h2_b h1_b h3_notI hne13,
              hPhi3_12 h2_b h1_b h3_notI hne13 _ _⟩
        · cases hT_emit
      · rintro (⟨γ, hγ, rfl⟩ | ⟨fl, hfl22, rfl⟩)
        · exact (hM3_props γ hγ).2.2
        · exact (hF22_props fl hfl22).2.2
    have hSurfEdgesCard : (surf2Edges (sliceN K tris_D) (sliceTris K tris_D)).card =
        M₃.card + F₂₂.card := by
      rw [hSurfEdgesEq]
      have hDisjED : Disjoint (M₃.image Φ₃) (F₂₂.image Φ_diag) := Finset.disjoint_left.mpr fun e he3 heD => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp he3
        obtain ⟨fl, hfl22, hEq⟩ := Finset.mem_image.mp heD
        have hc_comp3 : (comp (Φ₃ γ)).card = 3 := by
          rw [(hM3_props γ hγ).2.1]
          rw [hM3_def] at hγ; exact (Finset.mem_filter.mp hγ).2
        have hc_comp4 : (comp (Φ_diag fl)).card = 4 := by
          rw [(hF22_props fl hfl22).2.1]
          rw [hF22_def] at hfl22
          exact (hFlagProps fl (Finset.mem_filter.mp hfl22).1).2.2.2.2.1
        rw [← hEq] at hc_comp3
        omega
      have hInjPhi3 : Set.InjOn Φ₃ M₃ := by
        intro γ₁ hγ₁ γ₂ hγ₂ hEq
        calc γ₁ = comp (Φ₃ γ₁) := ((hM3_props γ₁ hγ₁).2.1).symm
          _ = comp (Φ₃ γ₂) := by rw [hEq]
          _ = γ₂ := (hM3_props γ₂ hγ₂).2.1
      have hInjDiag : Set.InjOn Φ_diag F₂₂ := by
        intro fl₁ h₁ fl₂ h₂ hEq
        have hfl₁ : fl₁ ∈ sliceFlagsFinset K := by rw [hF22_def] at h₁; exact (Finset.mem_filter.mp h₁).1
        have hfl₂ : fl₂ ∈ sliceFlagsFinset K := by rw [hF22_def] at h₂; exact (Finset.mem_filter.mp h₂).1
        refine hFlagSetInj hfl₁ hfl₂ ?_
        calc flagSet fl₁ = comp (Φ_diag fl₁) := ((hF22_props fl₁ h₁).2.1).symm
          _ = comp (Φ_diag fl₂) := by rw [hEq]
          _ = flagSet fl₂ := (hF22_props fl₂ h₂).2.1
      rw [Finset.card_union_of_disjoint hDisjED,
        Finset.card_image_of_injOn hInjPhi3, Finset.card_image_of_injOn hInjDiag]
    rw [hSurfVertsCard, hSurfEdgesCard, hTrisLen]
    push_cast
    ring
  
  have hUpper : ∀ σ ∈ sdIntVerts K.n tris_D,
      ∑ β ∈ sje_sdUpperChains3 K tris_D σ, (-1 : ℤ) ^ β.card = 0 := by
    clear _cyc_D _hWalk h1
    intro σ hσ
    obtain ⟨_, hTetMapNodup, _, hTetDet, _, _, hEdgeLk3, hVertLk3, _, _, _⟩ := hValid
    obtain ⟨_, hDiskNodup, hDiskCard3, hDiskEdge12, hDiskVertLk, _, _, _, _⟩ := hDisk
    have hMapNodupInj : ∀ {α β : Type} (L : List α) (g : α → β),
        (L.map g).Nodup → L.Nodup ∧ ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y := by
      intro α β L g
      induction L with
      | nil => intro _; exact ⟨List.nodup_nil, by simp⟩
      | cons hd tl ih =>
        intro hnd
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hnot_mem, hnd_tl⟩ := hnd
        obtain ⟨htl_nd, htl_inj⟩ := ih hnd_tl
        refine ⟨List.nodup_cons.mpr ⟨fun h => hnot_mem (List.mem_map_of_mem h), htl_nd⟩, ?_⟩
        intro x hx y hy hEq
        rcases List.mem_cons.mp hx with rfl | hxtl <;>
          rcases List.mem_cons.mp hy with rfl | hytl
        · rfl
        · exact False.elim (hnot_mem (hEq ▸ List.mem_map_of_mem hytl))
        · exact False.elim (hnot_mem (hEq.symm ▸ List.mem_map_of_mem hxtl))
        · exact htl_inj x hxtl y hytl hEq
    obtain ⟨hTetsNodup, hTetInj⟩ := hMapNodupInj K.tets tetFinset hTetMapNodup
    have hTwoLevelChains : ∀ (U : Finset (Finset (Fin K.n))) (c_lo c_hi : ℕ)
        (A_lo A_hi : Finset (Finset (Fin K.n))),
        c_lo < c_hi →
        (∀ x ∈ A_lo, x.card = c_lo) →
        (∀ y ∈ A_hi, y.card = c_hi) →
        U = A_lo ∪ A_hi →
        ∑ β ∈ U.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x), (-1 : ℤ) ^ β.card =
          1 - (A_lo.card : ℤ) - (A_hi.card : ℤ) +
            (((A_lo ×ˢ A_hi).filter (fun p => p.1 ⊆ p.2)).card : ℤ) := by
      intro U c_lo c_hi A_lo A_hi hlt hLoCard hHiCard hUEq
      let Q := U.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x)
      have hDisjLH : Disjoint A_lo A_hi := Finset.disjoint_left.mpr fun x hxL hxH => by
        have h1_c := hLoCard x hxL; have h2_c := hHiCard x hxH; omega
      have hCardLe2 : ∀ β ∈ Q, β.card ≤ 2 := by
        intro β hβ
        obtain ⟨hpow, hcmp⟩ := Finset.mem_filter.mp hβ
        have hsub := Finset.mem_powerset.mp hpow
        have hImg : β.image Finset.card ⊆ {c_lo, c_hi} := by
          intro k hk
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
          have hxU := hUEq ▸ hsub hx
          rcases Finset.mem_union.mp hxU with hxL | hxH
          · rw [hLoCard x hxL]; simp
          · rw [hHiCard x hxH]; simp
        have hInj : Set.InjOn Finset.card (β : Set (Finset (Fin K.n))) := by
          intro x hx y hy hEq
          rcases hcmp x hx y hy with h1_c | h2_c
          · exact Finset.eq_of_subset_of_card_le h1_c (le_of_eq hEq.symm)
          · exact (Finset.eq_of_subset_of_card_le h2_c (le_of_eq hEq)).symm
        calc β.card = (β.image Finset.card).card := (Finset.card_image_of_injOn hInj).symm
          _ ≤ ({c_lo, c_hi} : Finset ℕ).card := Finset.card_le_card hImg
          _ = 2 := Finset.card_pair (by omega)
      let Q₀ := Q.filter (fun β => β.card = 0)
      let Q₁ := Q.filter (fun β => β.card = 1)
      let Q₂ := Q.filter (fun β => β.card = 2)
      have hNot0 : Q.filter (fun β => ¬ β.card = 0) = Q₁ ∪ Q₂ := by
        ext β; simp only [Q₁, Q₂, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hβ, hne0⟩
          have hle2 := hCardLe2 β hβ
          rcases (by omega : β.card = 1 ∨ β.card = 2) with h1_c | h2_c
          · exact Or.inl ⟨hβ, h1_c⟩
          · exact Or.inr ⟨hβ, h2_c⟩
        · rintro (⟨hβ, h1_c⟩ | ⟨hβ, h2_c⟩) <;> exact ⟨hβ, by omega⟩
      have hDisj12 : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun β h1_c h2_c => by
        have hc1 := (Finset.mem_filter.mp h1_c).2; have hc2 := (Finset.mem_filter.mp h2_c).2; omega
      rw [← Finset.sum_filter_add_sum_filter_not Q (fun β => β.card = 0)]
      change ∑ β ∈ Q₀, _ + _ = _
      rw [hNot0, Finset.sum_union hDisj12]
      have hQ0 : Q₀ = {∅} := by
        ext β; simp only [Q₀, Q, Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by subst h; simp, h⟩⟩
      have hQ1 : Q₁.card = A_lo.card + A_hi.card := by
        have hEq1 : Q₁ = U.image (fun x => ({x} : Finset (Finset (Fin K.n)))) := by
          ext β; simp only [Q₁, Q, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
          constructor
          · rintro ⟨⟨hsub, _⟩, hc1⟩
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
            exact ⟨x, hsub (Finset.mem_singleton_self x), rfl⟩
          · rintro ⟨x, hxU, rfl⟩
            exact ⟨⟨Finset.singleton_subset_iff.mpr hxU,
              fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; left; rfl⟩,
              Finset.card_singleton x⟩
        rw [hEq1, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
          hUEq, Finset.card_union_of_disjoint hDisjLH]
      let P₂ := (A_lo ×ˢ A_hi).filter (fun p => p.1 ⊆ p.2)
      have hQ2 : Q₂.card = P₂.card := by
        have hEq2 : Q₂ = P₂.image (fun p => ({p.1, p.2} : Finset (Finset (Fin K.n)))) := by
          ext β
          simp only [Q₂, Q, P₂, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
            Finset.mem_product, Prod.exists]
          constructor
          · rintro ⟨⟨hsub, hcmp⟩, hc2⟩
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
            have hxU : x ∈ A_lo ∪ A_hi := hUEq ▸ hsub (by simp)
            have hyU : y ∈ A_lo ∪ A_hi := hUEq ▸ hsub (by simp)
            have hxy_cmp : x ⊆ y ∨ y ⊆ x := hcmp x (by simp) y (by simp)
            rcases Finset.mem_union.mp hxU with hxL | hxH <;>
              rcases Finset.mem_union.mp hyU with hyL | hyH
            · exfalso
              rcases hxy_cmp with h1_c | h2_c
              · exact hxy (Finset.eq_of_subset_of_card_le h1_c (by rw [hLoCard x hxL, hLoCard y hyL]))
              · exact hxy (Finset.eq_of_subset_of_card_le h2_c (by rw [hLoCard x hxL, hLoCard y hyL])).symm
            · rcases hxy_cmp with h1_c | h2_c
              · exact ⟨x, y, ⟨⟨hxL, hyH⟩, h1_c⟩, rfl⟩
              · exfalso; have := Finset.card_le_card h2_c; rw [hLoCard x hxL, hHiCard y hyH] at this; omega
            · rcases hxy_cmp with h1_c | h2_c
              · exfalso; have := Finset.card_le_card h1_c; rw [hHiCard x hxH, hLoCard y hyL] at this; omega
              · exact ⟨y, x, ⟨⟨hyL, hxH⟩, h2_c⟩, Finset.pair_comm y x⟩
            · exfalso
              rcases hxy_cmp with h1_c | h2_c
              · exact hxy (Finset.eq_of_subset_of_card_le h1_c (by rw [hHiCard x hxH, hHiCard y hyH]))
              · exact hxy (Finset.eq_of_subset_of_card_le h2_c (by rw [hHiCard x hxH, hHiCard y hyH])).symm
          · rintro ⟨x, y, ⟨⟨hxL, hyH⟩, hxy_sub⟩, rfl⟩
            have hxy_ne : x ≠ y := fun h => by have h1_c := hLoCard x hxL; have h2_c := hHiCard y hyH; rw [h] at h1_c; omega
            refine ⟨⟨?_, ?_⟩, Finset.card_pair hxy_ne⟩
            · intro z hz
              rw [hUEq]
              rcases Finset.mem_insert.mp hz with rfl | hzy
              · exact Finset.mem_union.mpr (Or.inl hxL)
              · rw [Finset.mem_singleton.mp hzy]; exact Finset.mem_union.mpr (Or.inr hyH)
            · intro a ha b hb
              rcases Finset.mem_insert.mp ha with rfl | hay <;>
                rcases Finset.mem_insert.mp hb with rfl | hby
              · left; rfl
              · rw [Finset.mem_singleton.mp hby]; exact Or.inl hxy_sub
              · rw [Finset.mem_singleton.mp hay]; exact Or.inr hxy_sub
              · rw [Finset.mem_singleton.mp hay, Finset.mem_singleton.mp hby]; left; rfl
        rw [hEq2, Finset.card_image_of_injOn]
        intro p₁ hp₁ p₂ hp₂ hEq
        dsimp only at hEq
        obtain ⟨hp1_prod, _⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hx1, hy1⟩ := Finset.mem_product.mp hp1_prod
        obtain ⟨hp2_prod, _⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨hx2, hy2⟩ := Finset.mem_product.mp hp2_prod
        have hc_x1 := hLoCard p₁.1 hx1; have hc_y1 := hHiCard p₁.2 hy1
        have hc_x2 := hLoCard p₂.1 hx2; have hc_y2 := hHiCard p₂.2 hy2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Finset (Fin K.n))) :=
          hEq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Finset (Fin K.n))) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
        refine Prod.ext ?_ ?_
        · rcases Finset.mem_insert.mp hm1 with h | h
          · exact h
          · exfalso; rw [Finset.mem_singleton.mp h] at hc_x1; omega
        · rcases Finset.mem_insert.mp hm2 with h | h
          · exfalso; rw [h] at hc_y1; omega
          · exact Finset.mem_singleton.mp h
      have hS0 : ∑ β ∈ Q₀, (-1 : ℤ) ^ β.card = 1 := by
        rw [hQ0, Finset.sum_singleton, Finset.card_empty, pow_zero]
      have hS1 : ∑ β ∈ Q₁, (-1 : ℤ) ^ β.card = -(Q₁.card : ℤ) := by
        calc ∑ β ∈ Q₁, (-1 : ℤ) ^ β.card
            = ∑ _β ∈ Q₁, (-1 : ℤ) := Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.mp hβ).2]; norm_num
          _ = -(Q₁.card : ℤ) := by simp
      have hS2 : ∑ β ∈ Q₂, (-1 : ℤ) ^ β.card = (Q₂.card : ℤ) := by
        calc ∑ β ∈ Q₂, (-1 : ℤ) ^ β.card
            = ∑ _β ∈ Q₂, (1 : ℤ) := Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.mp hβ).2]; norm_num
          _ = (Q₂.card : ℤ) := by simp
      rw [hS0, hS1, hS2, hQ1, hQ2]
      push_cast
      ring
    obtain ⟨I₀, hI₀_def⟩ : ∃ S, S = sdIntVerts K.n tris_D := ⟨_, rfl⟩
    obtain ⟨hσ_disk, hσ_not_bdry⟩ := Finset.mem_sdiff.mp hσ
    obtain ⟨_, hσ_ne, f₀, hf₀_mem, hσ_sub_f₀⟩ := Finset.mem_filter.mp hσ_disk
    have hf₀_card : f₀.card = 3 := hDiskCard3 f₀ hf₀_mem
    have hσ_ge1 : 1 ≤ σ.card := Finset.one_le_card.mpr hσ_ne
    have hσ_le3 : σ.card ≤ 3 := (Finset.card_le_card hσ_sub_f₀).trans_eq hf₀_card
    have hσ_tet_ex : ∃ t₀ ∈ K.tets, σ ⊆ tetFinset t₀ := by
      have hlen := (hFaces f₀ hf₀_mem).2
      cases hL : K.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) with
      | nil => rw [hL] at hlen; simp at hlen
      | cons t₀ rest =>
        have ht₀ : t₀ ∈ K.tets.filter (fun t => decide (f₀ ⊆ tetFinset t)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at ht₀
        exact ⟨t₀, ht₀.1, hσ_sub_f₀.trans (of_decide_eq_true ht₀.2)⟩
    obtain ⟨t₀_wit, ht₀_wit, hσ_t₀⟩ := hσ_tet_ex
    have hSupI₀ : ∀ τ : Finset (Fin K.n), σ ⊆ τ → (τ ∈ I₀ ↔ ∃ f ∈ tris_D, τ ⊆ f) := by
      intro τ hστ
      have hτ_ne : τ.Nonempty := hσ_ne.mono hστ
      have hτ_not_bdry : τ ∉ sdBdryVerts K.n tris_D := by
        intro hτb
        obtain ⟨_, _, e, he, hτe⟩ := Finset.mem_filter.mp hτb
        exact hσ_not_bdry (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_ne, e, he, hστ.trans hτe⟩)
      simp only [hI₀_def, sdIntVerts, sdDiskVerts, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, hτ_ne, hτ_not_bdry, not_false_eq_true, and_true]
    let U_σ := (combSimplices K \ I₀).filter (fun x => σ ⊂ x)
    have hUpperEq : sje_sdUpperChains3 K tris_D σ =
        U_σ.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x) := by
      ext β
      simp only [sje_sdUpperChains3, ← hI₀_def, U_σ, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hss, hcmp, _⟩
        exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hsub hx, hss x hx⟩, hcmp⟩
      · rintro ⟨hsubU, hcmp⟩
        refine ⟨fun x hx => (Finset.mem_filter.mp (hsubU hx)).1,
          fun x hx => (Finset.mem_filter.mp (hsubU hx)).2, hcmp, ?_⟩
        by_cases hne : β.Nonempty
        · obtain ⟨hx_max, hall⟩ := hChainMax hne hcmp
          have hx_comb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsubU hx_max)).1).1
          obtain ⟨_, _, t, ht, hxt⟩ := Finset.mem_filter.mp hx_comb
          have hσx : σ ⊆ β.biUnion id := (Finset.mem_filter.mp (hsubU hx_max)).2.subset
          exact ⟨t, ht, hσx.trans hxt, fun x hx => (hall x hx).trans hxt⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨t₀_wit, ht₀_wit, hσ_t₀, by subst hne; simp⟩
    rw [hUpperEq]
    rcases (by omega : σ.card = 3 ∨ σ.card = 2 ∨ σ.card = 1) with hcard3 | hcard2 | hcard1
    · have hσ_eq_f₀ : σ = f₀ := Finset.eq_of_subset_of_card_le hσ_sub_f₀ (by omega)
      have hσ_mem_D : σ ∈ tris_D := hσ_eq_f₀ ▸ hf₀_mem
      have hlen1 : (K.tets.filter (fun t => decide (σ ⊆ tetFinset t))).length = 1 :=
        (hFaces σ hσ_mem_D).2
      obtain ⟨t₁, ht₁_list⟩ := List.length_eq_one_iff.mp hlen1
      have ht₁_filt : t₁ ∈ K.tets.filter (fun t => decide (σ ⊆ tetFinset t)) := by
        rw [ht₁_list]; exact List.mem_singleton_self t₁
      obtain ⟨ht₁_mem, hσ_t₁_dec⟩ := List.mem_filter.mp ht₁_filt
      have hσ_t₁ : σ ⊆ tetFinset t₁ := of_decide_eq_true hσ_t₁_dec
      let σ₃ := tetFinset t₁
      have hσ₃_card : σ₃.card = 4 := hTetCard4 t₁ ht₁_mem
      have hU_eq : U_σ = {σ₃} := by
        ext x
        simp only [U_σ, Finset.mem_filter, Finset.mem_sdiff, combSimplices, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨_, t, ht, hxt⟩, _⟩, hσx⟩
          have hx_gt3 : 3 < x.card := hcard3 ▸ Finset.card_lt_card hσx
          have hx_le4 : x.card ≤ 4 := (Finset.card_le_card hxt).trans_eq (hTetCard4 t ht)
          have hxt_eq : x = tetFinset t :=
            Finset.eq_of_subset_of_card_le hxt (by rw [hTetCard4 t ht]; omega)
          have ht_in : t ∈ K.tets.filter (fun t => decide (σ ⊆ tetFinset t)) :=
            List.mem_filter.mpr ⟨ht, decide_eq_true (hσx.subset.trans hxt)⟩
          rw [ht₁_list] at ht_in
          rw [hxt_eq, List.mem_singleton.mp ht_in]
        · rintro rfl
          refine ⟨⟨⟨Finset.one_le_card.mp (by omega), t₁, ht₁_mem, Finset.Subset.rfl⟩, ?_⟩,
            ssubset_of_subset_of_ne hσ_t₁ (by intro h; rw [h] at hcard3; omega)⟩
          intro hInI₀
          obtain ⟨f, hf, hsubf⟩ := (hSupI₀ σ₃ hσ_t₁).mp hInI₀
          have := (Finset.card_le_card hsubf).trans_eq (hDiskCard3 f hf)
          omega
      have hRes := hTwoLevelChains U_σ 3 4 ∅ {σ₃} (by omega) (by simp)
        (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hσ₃_card)
        (by rw [hU_eq, Finset.empty_union])
      rw [hRes]
      simp
    · have hσ_edge : σ ∈ surf2Edges K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, f₀, hf₀_mem, hσ_sub_f₀⟩
      have hσ_not_bdry_edge : σ ∉ surf2BdryEdges K.n tris_D := fun hb =>
        hσ_not_bdry (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_ne, σ, hb, Finset.Subset.rfl⟩)
      have hlen2 : (tris_D.filter (fun f => decide (σ ⊆ f))).length = 2 := by
        rcases hDiskEdge12 σ hσ_edge with h1_d | h2_d
        · exact absurd (Finset.mem_filter.mpr ⟨hσ_edge, h1_d⟩) hσ_not_bdry_edge
        · exact h2_d
      have hDFiltNodup : (tris_D.filter (fun f => decide (σ ⊆ f))).Nodup := hDiskNodup.filter _
      obtain ⟨f₁, f₂, hf_list⟩ : ∃ f₁ f₂, tris_D.filter (fun f => decide (σ ⊆ f)) = [f₁, f₂] := by
        cases hL : tris_D.filter (fun f => decide (σ ⊆ f)) with
        | nil => rw [hL] at hlen2; simp at hlen2
        | cons a tl =>
          cases tl with
          | nil => rw [hL] at hlen2; simp at hlen2
          | cons b tl2 =>
            cases tl2 with
            | nil => exact ⟨a, b, rfl⟩
            | cons _ _ => rw [hL] at hlen2; simp at hlen2
      rw [hf_list] at hDFiltNodup
      have hf12_ne : f₁ ≠ f₂ := (List.nodup_cons.mp hDFiltNodup).1 ∘ List.mem_singleton.mpr
      have hf1_in : f₁ ∈ tris_D.filter (fun f => decide (σ ⊆ f)) := by rw [hf_list]; simp
      have hf2_in : f₂ ∈ tris_D.filter (fun f => decide (σ ⊆ f)) := by rw [hf_list]; simp
      obtain ⟨hf1_D, hσf1_dec⟩ := List.mem_filter.mp hf1_in
      obtain ⟨hf2_D, hσf2_dec⟩ := List.mem_filter.mp hf2_in
      have hσf1 : σ ⊆ f₁ := of_decide_eq_true hσf1_dec
      have hσf2 : σ ⊆ f₂ := of_decide_eq_true hσf2_dec
      have hc_s1 : (f₁ \ σ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσf1, hDiskCard3 f₁ hf1_D, hcard2]
      have hc_s2 : (f₂ \ σ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσf2, hDiskCard3 f₂ hf2_D, hcard2]
      obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hc_s1
      obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hc_s2
      have hu1_mem : u₁ ∈ f₁ \ σ := hu₁_eq ▸ Finset.mem_singleton_self u₁
      have hu2_mem : u₂ ∈ f₂ \ σ := hu₂_eq ▸ Finset.mem_singleton_self u₂
      have hu1_not_σ : u₁ ∉ σ := (Finset.mem_sdiff.mp hu1_mem).2
      have hu2_not_σ : u₂ ∉ σ := (Finset.mem_sdiff.mp hu2_mem).2
      have hf1_ins : f₁ = insert u₁ σ := by
        ext x; constructor
        · intro hx
          by_cases hxσ : x ∈ σ
          · exact Finset.mem_insert_of_mem hxσ
          · have : x ∈ f₁ \ σ := Finset.mem_sdiff.mpr ⟨hx, hxσ⟩
            rw [hu₁_eq] at this; rw [Finset.mem_singleton.mp this]; exact Finset.mem_insert_self u₁ σ
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hxσ
          · exact (Finset.mem_sdiff.mp hu1_mem).1
          · exact hσf1 hxσ
      have hf2_ins : f₂ = insert u₂ σ := by
        ext x; constructor
        · intro hx
          by_cases hxσ : x ∈ σ
          · exact Finset.mem_insert_of_mem hxσ
          · have : x ∈ f₂ \ σ := Finset.mem_sdiff.mpr ⟨hx, hxσ⟩
            rw [hu₂_eq] at this; rw [Finset.mem_singleton.mp this]; exact Finset.mem_insert_self u₂ σ
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hxσ
          · exact (Finset.mem_sdiff.mp hu2_mem).1
          · exact hσf2 hxσ
      have hu12_ne : u₁ ≠ u₂ := fun h => hf12_ne (by rw [hf1_ins, hf2_ins, h])
      let lkEdges := (K.tets.filter (fun t => decide (σ ⊆ tetFinset t))).map (fun t => tetFinset t \ σ)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      obtain ⟨_, hEdgeBdry, _⟩ := hEdgeLk3 σ hcard2 ⟨hσ_ne, t₀_wit, ht₀_wit, hσ_t₀⟩
      obtain ⟨hDeg1_σ, hDeg12_σ⟩ := hEdgeBdry ⟨f₁, hFaces f₁ hf1_D, hσf1⟩
      have hLkENodup : lkEdges.Nodup := by
        refine (hTetsNodup.filter _).map_on ?_
        intro t₁ ht₁ t₂ ht₂ hEq
        have hs1 : σ ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hs2 : σ ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        refine hTetInj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 ?_
        calc tetFinset t₁ = σ ∪ (tetFinset t₁ \ σ) := (Finset.union_sdiff_of_subset hs1).symm
          _ = σ ∪ (tetFinset t₂ \ σ) := by rw [hEq]
          _ = tetFinset t₂ := Finset.union_sdiff_of_subset hs2
      have hLkESub : ∀ s ∈ lkEdges, s.card = 2 ∧ s ⊆ lkVerts := by
        intro s hs
        obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hs
        obtain ⟨ht_mem, hst_dec⟩ := List.mem_filter.mp ht_filt
        have hst : σ ⊆ tetFinset t := of_decide_eq_true hst_dec
        have hscard : (tetFinset t \ σ).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hst, hTetCard4 t ht_mem, hcard2]
        exact ⟨hscard, fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ σ, hs, hu⟩⟩
      obtain ⟨hr_ge1, hLkVCard, _⟩ := hHandshake lkVerts lkEdges hLkENodup hLkESub hDeg1_σ hDeg12_σ
      let r := lkEdges.length
      have hInsLen : ∀ w : Fin K.n, w ∉ σ →
          (lkEdges.filter (fun s => decide (w ∈ s))).length =
            (K.tets.filter (fun t => decide (insert w σ ⊆ tetFinset t))).length := by
        intro w hw
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun t _ => ?_
        by_cases hs : σ ⊆ tetFinset t <;> by_cases hwt : w ∈ tetFinset t <;>
          simp [Finset.insert_subset_iff, hs, hwt, hw]
      have hu1_deg1 : (lkEdges.filter (fun s => decide (u₁ ∈ s))).length = 1 := by
        rw [hInsLen u₁ hu1_not_σ, ← hf1_ins]; exact (hFaces f₁ hf1_D).2
      have hu2_deg1 : (lkEdges.filter (fun s => decide (u₂ ∈ s))).length = 1 := by
        rw [hInsLen u₂ hu2_not_σ, ← hf2_ins]; exact (hFaces f₂ hf2_D).2
      have hu1_lk : u₁ ∈ lkVerts := by
        cases hL : lkEdges.filter (fun s => decide (u₁ ∈ s)) with
        | nil => rw [hL] at hu1_deg1; simp at hu1_deg1
        | cons s _ =>
          have hs : s ∈ lkEdges.filter (fun s => decide (u₁ ∈ s)) := by rw [hL]; exact List.mem_cons_self
          obtain ⟨hs_mem, hu1s⟩ := List.mem_filter.mp hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_mem, of_decide_eq_true hu1s⟩
      have hu2_lk : u₂ ∈ lkVerts := by
        cases hL : lkEdges.filter (fun s => decide (u₂ ∈ s)) with
        | nil => rw [hL] at hu2_deg1; simp at hu2_deg1
        | cons s _ =>
          have hs : s ∈ lkEdges.filter (fun s => decide (u₂ ∈ s)) := by rw [hL]; exact List.mem_cons_self
          obtain ⟨hs_mem, hu2s⟩ := List.mem_filter.mp hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_mem, of_decide_eq_true hu2s⟩
      have hr_ge1' : 1 ≤ r := hr_ge1
      have hu12_sub : ({u₁, u₂} : Finset (Fin K.n)) ⊆ lkVerts := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hu1_lk
        · rw [Finset.mem_singleton.mp hx2]; exact hu2_lk
      have hW_card : (lkVerts \ {u₁, u₂}).card = r - 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hu12_sub, hLkVCard, Finset.card_pair hu12_ne]
        omega
      have hLkNotσ : ∀ w ∈ lkVerts, w ∉ σ := by
        intro w hw
        obtain ⟨_, s, hs, hws⟩ := Finset.mem_filter.mp hw
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
        exact (Finset.mem_sdiff.mp hws).2
      let E₃ := (lkVerts \ {u₁, u₂}).image (fun w => insert w σ)
      let E₄ := lkEdges.toFinset.image (fun s => σ ∪ s)
      have hE3_card : E₃.card = r - 1 := by
        dsimp only [E₃]
        rw [Finset.card_image_of_injOn, hW_card]
        intro w₁ hw₁ w₂ hw₂ hEq
        dsimp only at hEq
        have hw1not := hLkNotσ w₁ (Finset.mem_sdiff.mp hw₁).1
        have : w₁ ∈ insert w₂ σ := hEq ▸ Finset.mem_insert_self w₁ σ
        rcases Finset.mem_insert.mp this with h | h
        · exact h
        · exact absurd h hw1not
      have hUnionSdiff : ∀ A : Finset (Fin K.n), (σ ∪ (A \ σ)) \ σ = A \ σ := fun A => by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h1_u, h2_u⟩ => h1_u.resolve_left h2_u,
          fun ⟨h1_u, h2_u⟩ => ⟨Or.inr ⟨h1_u, h2_u⟩, h2_u⟩⟩
      have hE4_card : E₄.card = r := by
        dsimp only [E₄]
        rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hLkENodup]
        intro s₁ hs₁ s₂ hs₂ hEq
        dsimp only at hEq
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₁)
        obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₂)
        calc tetFinset t₁ \ σ = (σ ∪ (tetFinset t₁ \ σ)) \ σ := (hUnionSdiff _).symm
          _ = (σ ∪ (tetFinset t₂ \ σ)) \ σ := by rw [hEq]
          _ = tetFinset t₂ \ σ := hUnionSdiff _
      have hE3_elem_card : ∀ x ∈ E₃, x.card = 3 := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.card_insert_of_notMem (hLkNotσ w (Finset.mem_sdiff.mp hw).1), hcard2]
      have hE4_elem_card : ∀ y ∈ E₄, y.card = 4 := by
        intro y hy
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
        obtain ⟨ht_mem, hst_dec⟩ := List.mem_filter.mp ht_filt
        rw [Finset.union_sdiff_of_subset (of_decide_eq_true hst_dec)]
        exact hTetCard4 t ht_mem
      have hU2_eq : U_σ = E₃ ∪ E₄ := by
        ext x
        simp only [U_σ, Finset.mem_filter, Finset.mem_sdiff, combSimplices, Finset.mem_univ,
          true_and, Finset.mem_union]
        constructor
        · rintro ⟨⟨⟨_, t, ht, hxt⟩, hxNotI⟩, hσx⟩
          have hx_gt2 : 2 < x.card := hcard2 ▸ Finset.card_lt_card hσx
          have hx_le4 : x.card ≤ 4 := (Finset.card_le_card hxt).trans_eq (hTetCard4 t ht)
          have hst : σ ⊆ tetFinset t := hσx.subset.trans hxt
          rcases (by omega : x.card = 3 ∨ x.card = 4) with hx3 | hx4
          · left
            have hxs1 : (x \ σ).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσx.subset, hx3, hcard2]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hxs1
            have hw_mem : w ∈ x \ σ := hw_eq ▸ Finset.mem_singleton_self w
            have hwnot : w ∉ σ := (Finset.mem_sdiff.mp hw_mem).2
            have hx_ins : x = insert w σ := by
              ext z; constructor
              · intro hz
                by_cases hzσ : z ∈ σ
                · exact Finset.mem_insert_of_mem hzσ
                · have : z ∈ x \ σ := Finset.mem_sdiff.mpr ⟨hz, hzσ⟩
                  rw [hw_eq] at this; rw [Finset.mem_singleton.mp this]; exact Finset.mem_insert_self w σ
              · intro hz
                rcases Finset.mem_insert.mp hz with rfl | hzσ
                · exact (Finset.mem_sdiff.mp hw_mem).1
                · exact hσx.subset hzσ
            have hw_lk : w ∈ lkVerts := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ σ, ?_, ?_⟩
              · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hst⟩, rfl⟩
              · exact Finset.mem_sdiff.mpr ⟨hxt (Finset.mem_sdiff.mp hw_mem).1, hwnot⟩
            have hw_ne12 : w ∉ ({u₁, u₂} : Finset (Fin K.n)) := by
              intro hw12
              rcases Finset.mem_insert.mp hw12 with rfl | hw2
              · exact hxNotI ((hSupI₀ x hσx.subset).mpr ⟨f₁, hf1_D, by rw [hx_ins, hf1_ins]⟩)
              · rw [Finset.mem_singleton.mp hw2] at hx_ins
                exact hxNotI ((hSupI₀ x hσx.subset).mpr ⟨f₂, hf2_D, by rw [hx_ins, hf2_ins]⟩)
            exact Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw_lk, hw_ne12⟩, hx_ins.symm⟩
          · right
            have hxt_eq : x = tetFinset t :=
              Finset.eq_of_subset_of_card_le hxt (by rw [hTetCard4 t ht]; omega)
            refine Finset.mem_image.mpr ⟨tetFinset t \ σ, ?_, ?_⟩
            · exact List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hst⟩, rfl⟩)
            · rw [Finset.union_sdiff_of_subset hst, hxt_eq]
        · rintro (hx3 | hx4)
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx3
            obtain ⟨hw_lk, hw_not12⟩ := Finset.mem_sdiff.mp hw
            have hwnot := hLkNotσ w hw_lk
            obtain ⟨_, s, hs, hws⟩ := Finset.mem_filter.mp hw_lk
            obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hs
            obtain ⟨ht, hst_dec⟩ := List.mem_filter.mp ht_filt
            have hst : σ ⊆ tetFinset t := of_decide_eq_true hst_dec
            have hins_sub : insert w σ ⊆ tetFinset t :=
              Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hws).1, hst⟩
            have hss : σ ⊂ insert w σ := ssubset_of_subset_of_ne (Finset.subset_insert w σ)
              (fun h => hwnot (h ▸ Finset.mem_insert_self w σ))
            refine ⟨⟨⟨Finset.insert_nonempty w σ, t, ht, hins_sub⟩, ?_⟩, hss⟩
            intro hInI₀
            obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (insert w σ) hss.subset).mp hInI₀
            have hins_eq_f : insert w σ = f := Finset.eq_of_subset_of_card_le hsubf
              (by rw [hDiskCard3 f hfD, Finset.card_insert_of_notMem hwnot, hcard2])
            have hf_in : f ∈ tris_D.filter (fun f => decide (σ ⊆ f)) :=
              List.mem_filter.mpr ⟨hfD, decide_eq_true (hins_eq_f ▸ Finset.subset_insert w σ)⟩
            rw [hf_list] at hf_in
            rcases List.mem_cons.mp hf_in with rfl | hf2'
            · rw [hf1_ins] at hins_eq_f
              have : w ∈ insert u₁ σ := hins_eq_f ▸ Finset.mem_insert_self w σ
              rcases Finset.mem_insert.mp this with rfl | hwσ
              · exact hw_not12 (by simp)
              · exact hwnot hwσ
            · rw [List.mem_singleton.mp hf2', hf2_ins] at hins_eq_f
              have : w ∈ insert u₂ σ := hins_eq_f ▸ Finset.mem_insert_self w σ
              rcases Finset.mem_insert.mp this with rfl | hwσ
              · exact hw_not12 (by simp)
              · exact hwnot hwσ
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx4
            obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
            obtain ⟨ht, hst_dec⟩ := List.mem_filter.mp ht_filt
            have hst : σ ⊆ tetFinset t := of_decide_eq_true hst_dec
            rw [Finset.union_sdiff_of_subset hst]
            have h4 := hTetCard4 t ht
            refine ⟨⟨⟨Finset.one_le_card.mp (by omega), t, ht, Finset.Subset.rfl⟩, ?_⟩,
              ssubset_of_subset_of_ne hst (by intro h; rw [h] at hcard2; omega)⟩
            intro hInI₀
            obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (tetFinset t) hst).mp hInI₀
            have := (Finset.card_le_card hsubf).trans_eq (hDiskCard3 f hfD)
            omega
      have hPairs2 : ((E₃ ×ˢ E₄).filter (fun p => p.1 ⊆ p.2)).card = 2 * r - 2 := by
        let W_int := lkVerts \ {u₁, u₂}
        let S_set := lkEdges.toFinset
        have hBijP : ((E₃ ×ˢ E₄).filter (fun p => p.1 ⊆ p.2)).card =
            ((W_int ×ˢ S_set).filter (fun p => p.1 ∈ p.2)).card := by
          refine Finset.card_bij'
            (fun q _ => ((q.1 \ σ).toList.headD u₁, q.2 \ σ))
            (fun p _ => (insert p.1 σ, σ ∪ p.2))
            ?_ ?_ ?_ ?_
          · intro q hq
            obtain ⟨hq_prod, hq_sub⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
            obtain ⟨w, hw, hq1_eq⟩ := Finset.mem_image.mp hq1
            obtain ⟨s, hs, hq2_eq⟩ := Finset.mem_image.mp hq2
            have hwnot := hLkNotσ w (Finset.mem_sdiff.mp hw).1
            have hw_sdiff : q.1 \ σ = {w} := by
              rw [← hq1_eq]; ext z; simp [hwnot]
            have hbi_w : (q.1 \ σ).toList.headD u₁ = w := by rw [hw_sdiff]; simp
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
            have hs_sdiff : q.2 \ σ = tetFinset t \ σ := by
              rw [← hq2_eq]; exact hUnionSdiff _
            rw [hbi_w, hs_sdiff]
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hs⟩, ?_⟩
            have hw_in_q2 : w ∈ q.2 := hq_sub (hq1_eq ▸ Finset.mem_insert_self w σ)
            rw [← hs_sdiff]
            exact Finset.mem_sdiff.mpr ⟨hw_in_q2, hwnot⟩
          · intro p hp
            obtain ⟨hp_prod, hws⟩ := Finset.mem_filter.mp hp
            obtain ⟨hw, hs⟩ := Finset.mem_product.mp hp_prod
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨p.1, hw, rfl⟩, Finset.mem_image.mpr ⟨p.2, hs, rfl⟩⟩, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzσ
            · exact Finset.mem_union.mpr (Or.inr hws)
            · exact Finset.mem_union.mpr (Or.inl hzσ)
          · intro q hq
            obtain ⟨hq_prod, _⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
            obtain ⟨w, hw, hq1_eq⟩ := Finset.mem_image.mp hq1
            obtain ⟨s, hs, hq2_eq⟩ := Finset.mem_image.mp hq2
            have hwnot := hLkNotσ w (Finset.mem_sdiff.mp hw).1
            have hw_sdiff : q.1 \ σ = {w} := by rw [← hq1_eq]; ext z; simp [hwnot]
            obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
            have hs_sdiff : q.2 \ σ = tetFinset t \ σ := by
              rw [← hq2_eq]; exact hUnionSdiff _
            refine Prod.ext ?_ ?_
            · dsimp only; rw [hw_sdiff, Finset.toList_singleton, List.headD_cons, hq1_eq]
            · dsimp only; rw [hs_sdiff, hq2_eq]
          · intro p hp
            obtain ⟨hp_prod, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨hw, hs⟩ := Finset.mem_product.mp hp_prod
            have hwnot := hLkNotσ p.1 (Finset.mem_sdiff.mp hw).1
            have hp1_sdiff : insert p.1 σ \ σ = {p.1} := by ext z; simp [hwnot]
            obtain ⟨t, _, hp2_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
            have hp2_sdiff : (σ ∪ p.2) \ σ = p.2 := by
              rw [← hp2_eq]; exact hUnionSdiff _
            refine Prod.ext ?_ ?_
            · dsimp only; rw [hp1_sdiff, Finset.toList_singleton, List.headD_cons]
            · dsimp only; rw [hp2_sdiff]
        rw [hBijP]
        have hTotPairs : ((lkVerts ×ˢ S_set).filter (fun p => p.1 ∈ p.2)).card = 2 * r := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
          have hEachS : ∀ s ∈ S_set, (∑ w ∈ lkVerts, if w ∈ s then 1 else 0) = 2 := by
            intro s hs
            rw [← Finset.card_filter]
            have hsL := List.mem_toFinset.mp hs
            have hEq : lkVerts.filter (fun w => w ∈ s) = s := by
              ext w; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨(hLkESub s hsL).2 h, h⟩⟩
            rw [hEq, (hLkESub s hsL).1]
          rw [Finset.sum_congr rfl hEachS, Finset.sum_const, smul_eq_mul,
            List.toFinset_card_of_nodup hLkENodup, mul_comm]
        have hSplitPairs : ((W_int ×ˢ S_set).filter (fun p => p.1 ∈ p.2)).card +
            ((({u₁, u₂} : Finset (Fin K.n)) ×ˢ S_set).filter (fun p => p.1 ∈ p.2)).card =
            ((lkVerts ×ˢ S_set).filter (fun p => p.1 ∈ p.2)).card := by
          have hDisjP : Disjoint ((W_int ×ˢ S_set).filter (fun p => p.1 ∈ p.2))
              ((({u₁, u₂} : Finset (Fin K.n)) ×ˢ S_set).filter (fun p => p.1 ∈ p.2)) :=
            Finset.disjoint_left.mpr fun p hp1 hp2 => by
              have h1_m := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
              have h2_m := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
              exact (Finset.mem_sdiff.mp h1_m).2 h2_m
          rw [← Finset.card_union_of_disjoint hDisjP]
          congr 1
          ext p
          simp only [W_int, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨⟨hw, hnot⟩, hs⟩, hmem⟩ | ⟨⟨h12, hs⟩, hmem⟩)
            · exact ⟨⟨hw, hs⟩, hmem⟩
            · exact ⟨⟨hu12_sub h12, hs⟩, hmem⟩
          · rintro ⟨⟨hw, hs⟩, hmem⟩
            by_cases h12 : p.1 ∈ ({u₁, u₂} : Finset (Fin K.n))
            · exact Or.inr ⟨⟨h12, hs⟩, hmem⟩
            · exact Or.inl ⟨⟨⟨hw, h12⟩, hs⟩, hmem⟩
        have hU12Pairs : ((({u₁, u₂} : Finset (Fin K.n)) ×ˢ S_set).filter (fun p => p.1 ∈ p.2)).card = 2 := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_pair hu12_ne]
          have hdegS : ∀ u : Fin K.n, (∑ s ∈ S_set, if u ∈ s then 1 else 0) =
              (lkEdges.filter (fun s => decide (u ∈ s))).length := by
            intro u
            rw [← Finset.card_filter]
            have hSet : S_set.filter (fun s => u ∈ s) = (lkEdges.filter (fun s => decide (u ∈ s))).toFinset := by
              ext s; simp [S_set]
            rw [hSet, List.toFinset_card_of_nodup (hLkENodup.filter _)]
          rw [hdegS u₁, hdegS u₂, hu1_deg1, hu2_deg1]
        omega
      have hRes := hTwoLevelChains U_σ 3 4 E₃ E₄ (by omega) hE3_elem_card hE4_elem_card hU2_eq
      rw [hRes, hE3_card, hE4_card, hPairs2]
      omega
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hvf₀ : v ∈ f₀ := hσ_sub_f₀ (Finset.mem_singleton_self v)
      have hv_surf : v ∈ surf2Verts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_mem, hvf₀⟩
      have hv_not_bdryD : ¬ ∃ e ∈ surf2BdryEdges K.n tris_D, v ∈ e := by
        rintro ⟨e, he, hve⟩
        exact hσ_not_bdry (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.singleton_nonempty v, e, he, Finset.singleton_subset_iff.mpr hve⟩)
      let lkTris := (K.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
      let E_L := (Finset.univ : Finset (Finset (Fin K.n))).filter
        (fun s => s.card = 2 ∧ ∃ c ∈ lkTris, s ⊆ c)
      let V_L := Finset.univ.filter (fun u => ∃ c ∈ lkTris, u ∈ c)
      let F_L := lkTris.toFinset
      obtain ⟨_, hVertBdry3, _⟩ := hVertLk3 v
      have hEulerL_raw : (V_L.card : ℤ) - (E_L.card : ℤ) + (lkTris.length : ℤ) = 1 :=
        hVertBdry3 ⟨f₀, hFaces f₀ hf₀_mem, hvf₀⟩
      have hLkTrisNodup : lkTris.Nodup := by
        refine (hTetsNodup.filter _).map_on ?_
        intro t₁ ht₁ t₂ ht₂ hEq
        have hv1 : v ∈ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hv2 : v ∈ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        refine hTetInj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 ?_
        calc tetFinset t₁ = insert v (tetFinset t₁ \ {v}) := by ext x; by_cases hx : x = v <;> simp [hx, hv1]
          _ = insert v (tetFinset t₂ \ {v}) := by rw [hEq]
          _ = tetFinset t₂ := by ext x; by_cases hx : x = v <;> simp [hx, hv2]
      have hFL_card : F_L.card = lkTris.length := List.toFinset_card_of_nodup hLkTrisNodup
      have hEulerL : (V_L.card : ℤ) - (E_L.card : ℤ) + (F_L.card : ℤ) = 1 := by
        rwa [hFL_card]
      have hFL_props : ∀ c ∈ F_L, c.card = 3 ∧ v ∉ c ∧ c ⊆ V_L := by
        intro c hc
        obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
        obtain ⟨ht_mem, hvt_dec⟩ := List.mem_filter.mp ht_filt
        have hvt : v ∈ tetFinset t := of_decide_eq_true hvt_dec
        have hccard : (tetFinset t \ {v}).card = 3 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvt),
            hTetCard4 t ht_mem, Finset.card_singleton]
        refine ⟨hccard, by simp, fun u hu => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, tetFinset t \ {v}, List.mem_toFinset.mp hc, hu⟩⟩
      have hEL_props : ∀ s ∈ E_L, s.card = 2 ∧ v ∉ s ∧ s ⊆ V_L := by
        intro s hs
        obtain ⟨_, hs2, c, hcL, hsc⟩ := Finset.mem_filter.mp hs
        have hcF : c ∈ F_L := List.mem_toFinset.mpr hcL
        exact ⟨hs2, fun hv => (hFL_props c hcF).2.1 (hsc hv), hsc.trans (hFL_props c hcF).2.2⟩
      have hVL_ne_v : ∀ u ∈ V_L, u ≠ v := by
        intro u hu
        obtain ⟨_, c, hcL, huc⟩ := Finset.mem_filter.mp hu
        rintro rfl
        exact (hFL_props c (List.mem_toFinset.mpr hcL)).2.1 huc
      let V_I := V_L.filter (fun u => ({v, u} : Finset (Fin K.n)) ∈ I₀)
      let E_I := E_L.filter (fun s => insert v s ∈ I₀)
      let lkEdgesD := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVertsD := Finset.univ.filter (fun u => ∃ s ∈ lkEdgesD, u ∈ s)
      obtain ⟨_, _, hIntLkD⟩ := hDiskVertLk v hv_surf
      have hDeg2D := hIntLkD hv_not_bdryD
      have hLkEdgesDNodup : lkEdgesD.Nodup := by
        refine (hDiskNodup.filter _).map_on ?_
        intro f₁ hf₁ f₂ hf₂ hEq
        have hv1 : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
        have hv2 : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
        calc f₁ = insert v (f₁ \ {v}) := by ext x; by_cases h : x = v <;> simp [h, hv1]
          _ = insert v (f₂ \ {v}) := by rw [hEq]
          _ = f₂ := by ext x; by_cases h : x = v <;> simp [h, hv2]
      have hEI_eq : E_I = lkEdgesD.toFinset := by
        ext s
        simp only [E_I, lkEdgesD, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro ⟨hsE, hsI⟩
          obtain ⟨hs2, hv_nots, _⟩ := hEL_props s hsE
          obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (insert v s) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))).mp hsI
          have hins_eq : insert v s = f := Finset.eq_of_subset_of_card_le hsubf
            (by rw [hDiskCard3 f hfD, Finset.card_insert_of_notMem hv_nots, hs2])
          refine ⟨f, ⟨hfD, hins_eq ▸ Finset.mem_insert_self v s⟩, ?_⟩
          rw [← hins_eq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1_u, h2_u⟩ => h1_u.resolve_left h2_u, fun h => ⟨Or.inr h, fun hxv => hv_nots (hxv ▸ h)⟩⟩
        · rintro ⟨f, ⟨hfD, hvf⟩, rfl⟩
          have hs2 : (f \ {v}).card = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvf),
              hDiskCard3 f hfD, Finset.card_singleton]
          have hins_f : insert v (f \ {v}) = f := by ext x; by_cases h : x = v <;> simp [h, hvf]
          have hlen := (hFaces f hfD).2
          have hex_t : ∃ t ∈ K.tets, f ⊆ tetFinset t := by
            cases hL : K.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
            | nil => rw [hL] at hlen; simp at hlen
            | cons t _ =>
              have ht : t ∈ K.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by rw [hL]; exact List.mem_cons_self
              rw [List.mem_filter] at ht
              exact ⟨t, ht.1, of_decide_eq_true ht.2⟩
          obtain ⟨t, ht, hft⟩ := hex_t
          have hsE : f \ {v} ∈ E_L := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, tetFinset t \ {v}, ?_,
              Finset.sdiff_subset_sdiff hft Finset.Subset.rfl⟩
            exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (hft hvf)⟩, rfl⟩
          refine ⟨hsE, ?_⟩
          rw [hins_f]
          exact (hSupI₀ f (Finset.singleton_subset_iff.mpr hvf)).mpr ⟨f, hfD, Finset.Subset.rfl⟩
      have hVI_eq : V_I = lkVertsD := by
        ext u
        simp only [V_I, lkVertsD, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨huV, hvuI⟩
          have huv := hVL_ne_v u huV
          obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ {v, u} (by simp)).mp hvuI
          refine ⟨f \ {v}, ?_, Finset.mem_sdiff.mpr ⟨hsubf (by simp), by simp [huv]⟩⟩
          exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfD, decide_eq_true (hsubf (by simp))⟩, rfl⟩
        · rintro ⟨s, hsD, hus⟩
          have hsEI : s ∈ E_I := hEI_eq ▸ List.mem_toFinset.mpr hsD
          obtain ⟨hsEL, hinsI⟩ := Finset.mem_filter.mp hsEI
          have huVL : u ∈ V_L := (hEL_props s hsEL).2.2 hus
          obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (insert v s) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))).mp hinsI
          refine ⟨huVL, (hSupI₀ {v, u} (by simp)).mpr ⟨f, hfD, ?_⟩⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with hzv | hzu
          · rw [hzv]; exact hsubf (Finset.mem_insert_self v s)
          · rw [Finset.mem_singleton.mp hzu]; exact hsubf (Finset.mem_insert_of_mem hus)
      let d := E_I.card
      have hVI_card : V_I.card = d := by
        have hDouble : ∑ u ∈ V_I, (E_I.filter (fun s => u ∈ s)).card = 2 * d := by
          calc ∑ u ∈ V_I, (E_I.filter (fun s => u ∈ s)).card
              = ∑ u ∈ V_I, ∑ s ∈ E_I, if u ∈ s then 1 else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.card_filter]
            _ = ∑ s ∈ E_I, ∑ u ∈ V_I, if u ∈ s then 1 else 0 := Finset.sum_comm
            _ = ∑ s ∈ E_I, 2 := by
                refine Finset.sum_congr rfl fun s hs => ?_
                rw [← Finset.card_filter]
                have hsD : s ∈ lkEdgesD := List.mem_toFinset.mp (hEI_eq ▸ hs)
                have hEqS : V_I.filter (fun u => u ∈ s) = s := by
                  ext u; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨hVI_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hsD, h⟩, h⟩⟩
                rw [hEqS, (hEL_props s (Finset.mem_filter.mp hs).1).1]
            _ = 2 * d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hEach2 : ∀ u ∈ V_I, (E_I.filter (fun s => u ∈ s)).card = 2 := by
          intro u hu
          have huD : u ∈ lkVertsD := hVI_eq ▸ hu
          have hSet : E_I.filter (fun s => u ∈ s) = (lkEdgesD.filter (fun s => decide (u ∈ s))).toFinset := by
            ext s; simp [hEI_eq]
          rw [hSet, List.toFinset_card_of_nodup (hLkEdgesDNodup.filter _), hDeg2D u huD]
        have hDouble2 : ∑ u ∈ V_I, (E_I.filter (fun s => u ∈ s)).card = 2 * V_I.card := by
          rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      let degE : Fin K.n → ℕ := fun u => (E_L.filter (fun s => u ∈ s)).card
      let degF : Fin K.n → ℕ := fun u => (F_L.filter (fun c => u ∈ c)).card
      have hDegDiff : ∀ u ∈ V_I, degE u = degF u + 1 := by
        intro u hu
        obtain ⟨huVL, hvuI⟩ := Finset.mem_filter.mp hu
        have huv := hVL_ne_v u huVL
        have hvu_card : ({v, u} : Finset (Fin K.n)).card = 2 := Finset.card_pair huv.symm
        obtain ⟨f_u, hf_uD, hvu_fu⟩ := (hSupI₀ {v, u} (by simp)).mp hvuI
        have hvu_bf := hFaces f_u hf_uD
        have hvu_simp : K.isSimplexOf {v, u} := by
          have hlen := hvu_bf.2
          cases hL : K.tets.filter (fun t => decide (f_u ⊆ tetFinset t)) with
          | nil => rw [hL] at hlen; simp at hlen
          | cons t _ =>
            have ht : t ∈ K.tets.filter (fun t => decide (f_u ⊆ tetFinset t)) := by rw [hL]; exact List.mem_cons_self
            rw [List.mem_filter] at ht
            exact ⟨Finset.one_le_card.mp (by omega), t, ht.1, hvu_fu.trans (of_decide_eq_true ht.2)⟩
        let lkEdges_e := (K.tets.filter (fun t => decide (({v, u} : Finset (Fin K.n)) ⊆ tetFinset t))).map
          (fun t => tetFinset t \ {v, u})
        let lkVerts_e := Finset.univ.filter (fun w => ∃ p ∈ lkEdges_e, w ∈ p)
        obtain ⟨_, hEdgeBdry_e, _⟩ := hEdgeLk3 {v, u} hvu_card hvu_simp
        obtain ⟨hDeg1_e, hDeg12_e⟩ := hEdgeBdry_e ⟨f_u, hvu_bf, hvu_fu⟩
        have hLkEeNodup : lkEdges_e.Nodup := by
          refine (hTetsNodup.filter _).map_on ?_
          intro t₁ ht₁ t₂ ht₂ hEq
          have hs1 : ({v, u} : Finset (Fin K.n)) ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
          have hs2 : ({v, u} : Finset (Fin K.n)) ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
          refine hTetInj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1 ?_
          calc tetFinset t₁ = {v, u} ∪ (tetFinset t₁ \ {v, u}) := (Finset.union_sdiff_of_subset hs1).symm
            _ = {v, u} ∪ (tetFinset t₂ \ {v, u}) := by rw [hEq]
            _ = tetFinset t₂ := Finset.union_sdiff_of_subset hs2
        have hLkEeSub : ∀ p ∈ lkEdges_e, p.card = 2 ∧ p ⊆ lkVerts_e := by
          intro p hp
          obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hp
          obtain ⟨ht_mem, hst_dec⟩ := List.mem_filter.mp ht_filt
          have hst : ({v, u} : Finset (Fin K.n)) ⊆ tetFinset t := of_decide_eq_true hst_dec
          have hpcard : (tetFinset t \ {v, u}).card = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hst, hTetCard4 t ht_mem, hvu_card]
          exact ⟨hpcard, fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ {v, u}, hp, hw⟩⟩
        obtain ⟨_, hVeCard, _⟩ := hHandshake lkVerts_e lkEdges_e hLkEeNodup hLkEeSub hDeg1_e hDeg12_e
        have hDegF_eq : degF u = lkEdges_e.length := by
          have hSetF : F_L.filter (fun c => u ∈ c) = (lkTris.filter (fun c => decide (u ∈ c))).toFinset := by
            ext c; simp [F_L]
          dsimp only [degF]
          rw [hSetF, List.toFinset_card_of_nodup (hLkTrisNodup.filter _)]
          dsimp only [lkTris, lkEdges_e]
          rw [List.filter_map, List.length_map, List.length_map, List.filter_filter]
          congr 1
          refine List.filter_congr fun t _ => ?_
          by_cases hvt : v ∈ tetFinset t <;> by_cases hut : u ∈ tetFinset t <;>
            simp [Finset.insert_subset_iff, hvt, hut, huv]
        have hDegE_eq : degE u = lkVerts_e.card := by
          have hEqE : E_L.filter (fun s => u ∈ s) = lkVerts_e.image (fun w => ({u, w} : Finset (Fin K.n))) := by
            ext s
            simp only [E_L, lkVerts_e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨⟨hs2, c, hcL, hsc⟩, hus⟩
              obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hcL
              obtain ⟨ht_mem, hvt_dec⟩ := List.mem_filter.mp ht_filt
              have hvt : v ∈ tetFinset t := of_decide_eq_true hvt_dec
              have hut : u ∈ tetFinset t := (Finset.mem_sdiff.mp (hsc hus)).1
              have hsu_card : (s \ {u}).card = 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hus),
                  hs2, Finset.card_singleton]
              obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsu_card
              have hw_mem : w ∈ s \ {u} := hw_eq ▸ Finset.mem_singleton_self w
              have hwu : w ≠ u := by simp at hw_mem; exact hw_mem.2
              have hs_uw : s = {u, w} := by
                ext z; constructor
                · intro hz
                  by_cases hzu : z = u
                  · subst hzu; simp
                  · have : z ∈ s \ {u} := Finset.mem_sdiff.mpr ⟨hz, by simp [hzu]⟩
                    rw [hw_eq] at this; simp [Finset.mem_singleton.mp this]
                · intro hz
                  rcases Finset.mem_insert.mp hz with rfl | hzw
                  · exact hus
                  · rw [Finset.mem_singleton.mp hzw]; exact (Finset.mem_sdiff.mp hw_mem).1
              have hwt_sdiff : w ∈ tetFinset t \ {v, u} := by
                have hw_tv : w ∈ tetFinset t \ {v} := hsc (Finset.mem_sdiff.mp hw_mem).1
                obtain ⟨hwt, hwv⟩ := Finset.mem_sdiff.mp hw_tv
                exact Finset.mem_sdiff.mpr ⟨hwt, by simp [Finset.notMem_singleton.mp hwv, hwu]⟩
              refine ⟨w, ⟨tetFinset t \ {v, u}, ?_, hwt_sdiff⟩, hs_uw.symm⟩
              exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem,
                decide_eq_true (Finset.insert_subset_iff.mpr ⟨hvt, Finset.singleton_subset_iff.mpr hut⟩)⟩, rfl⟩
            · rintro ⟨w, ⟨p, hpL, hwp⟩, rfl⟩
              obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hpL
              obtain ⟨ht_mem, hvut_dec⟩ := List.mem_filter.mp ht_filt
              have hvut : ({v, u} : Finset (Fin K.n)) ⊆ tetFinset t := of_decide_eq_true hvut_dec
              obtain ⟨hwt, hw_not_vu⟩ := Finset.mem_sdiff.mp hwp
              have hwu : w ≠ u := fun h => hw_not_vu (by simp [h])
              have hwv : w ≠ v := fun h => hw_not_vu (by simp [h])
              refine ⟨⟨Finset.card_pair hwu.symm, tetFinset t \ {v}, ?_, ?_⟩, Finset.mem_insert_self u {w}⟩
              · exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_mem,
                  decide_eq_true (hvut (by simp))⟩, rfl⟩
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzw
                · exact Finset.mem_sdiff.mpr ⟨hvut (by simp), by simp [huv]⟩
                · rw [Finset.mem_singleton.mp hzw]
                  exact Finset.mem_sdiff.mpr ⟨hwt, by simp [hwv]⟩
          dsimp only [degE]
          rw [hEqE, Finset.card_image_of_injOn]
          intro w₁ hw₁ w₂ hw₂ hEq
          dsimp only at hEq
          obtain ⟨_, p₁, hp₁, hwp₁⟩ := Finset.mem_filter.mp hw₁
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
          have hw1u : w₁ ≠ u := fun h => (Finset.mem_sdiff.mp hwp₁).2 (by simp [h])
          have : w₁ ∈ ({u, w₂} : Finset (Fin K.n)) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
          rcases Finset.mem_insert.mp this with rfl | h
          · exact absurd rfl hw1u
          · exact Finset.mem_singleton.mp h
        omega
      clear hEdgeLk3 hVertLk3 hDiskVertLk hTetMapNodup hTetDet hEulerL_raw
        hDeg2D hVI_eq hEI_eq hLkEdgesDNodup lkVertsD lkEdgesD
      let X₁ := (V_L \ V_I).image (fun u => ({v, u} : Finset (Fin K.n)))
      let X₂ := (E_L \ E_I).image (fun s => insert v s)
      let X₃ := F_L.image (fun c => insert v c)
      have hX1_elem : ∀ x ∈ X₁, x.card = 2 := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.card_pair (hVL_ne_v u (Finset.mem_sdiff.mp hu).1).symm
      have hX2_elem : ∀ x ∈ X₂, x.card = 3 := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hs2, hv_nots, _⟩ := hEL_props s (Finset.mem_sdiff.mp hs).1
        rw [Finset.card_insert_of_notMem hv_nots, hs2]
      have hX3_elem : ∀ x ∈ X₃, x.card = 4 := by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hc3, hv_notc, _⟩ := hFL_props c hc
        rw [Finset.card_insert_of_notMem hv_notc, hc3]
      have hX1_card : X₁.card = V_L.card - d := by
        dsimp only [X₁]
        rw [Finset.card_image_of_injOn, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.filter_subset _ V_L), hVI_card]
        intro u₁ hu₁ u₂ hu₂ hEq
        dsimp only at hEq
        have h1_u := hVL_ne_v u₁ (Finset.mem_sdiff.mp hu₁).1
        have : u₁ ∈ ({v, u₂} : Finset (Fin K.n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp this with rfl | h
        · exact absurd rfl h1_u
        · exact Finset.mem_singleton.mp h
      have hX2_card : X₂.card = E_L.card - d := by
        dsimp only [X₂]
        rw [Finset.card_image_of_injOn, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.filter_subset _ E_L)]
        intro s₁ hs₁ s₂ hs₂ hEq
        dsimp only at hEq
        have hv1 := (hEL_props s₁ (Finset.mem_sdiff.mp hs₁).1).2.1
        have hv2 := (hEL_props s₂ (Finset.mem_sdiff.mp hs₂).1).2.1
        calc s₁ = (insert v s₁).erase v := (Finset.erase_insert hv1).symm
          _ = (insert v s₂).erase v := by rw [hEq]
          _ = s₂ := Finset.erase_insert hv2
      have hU1_eq : U_σ = (X₁ ∪ X₂) ∪ X₃ := by
        ext x
        simp only [U_σ, Finset.mem_filter, Finset.mem_sdiff, combSimplices, Finset.mem_univ,
          true_and, Finset.mem_union]
        constructor
        · rintro ⟨⟨⟨_, t, ht, hxt⟩, hxNotI⟩, hvx⟩
          have hx_gt1 : 1 < x.card := by simpa using Finset.card_lt_card hvx
          have hx_le4 : x.card ≤ 4 := (Finset.card_le_card hxt).trans_eq (hTetCard4 t ht)
          have hv_in_x : v ∈ x := hvx.subset (Finset.mem_singleton_self v)
          have hvt : v ∈ tetFinset t := hxt hv_in_x
          have hc_mem : tetFinset t \ {v} ∈ lkTris :=
            List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩
          have hx_ins : insert v (x \ {v}) = x := by ext z; by_cases h : z = v <;> simp [h, hv_in_x]
          rcases (by omega : x.card = 2 ∨ x.card = 3 ∨ x.card = 4) with hx2 | hx3 | hx4
          · left; left
            have hxs1 : (x \ {v}).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_in_x),
                hx2, Finset.card_singleton]
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hxs1
            have hx_vu : x = {v, u} := by rw [← hx_ins, hu_eq]
            have hu_in_c : u ∈ tetFinset t \ {v} :=
              Finset.sdiff_subset_sdiff hxt Finset.Subset.rfl (hu_eq ▸ Finset.mem_singleton_self u)
            have huVL : u ∈ V_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ {v}, hc_mem, hu_in_c⟩
            have huNotVI : u ∉ V_I := fun huI => hxNotI (hx_vu ▸ (Finset.mem_filter.mp huI).2)
            exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huVL, huNotVI⟩, hx_vu.symm⟩
          · left; right
            have hxs2 : (x \ {v}).card = 2 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_in_x),
                hx3, Finset.card_singleton]
            have hsEL : x \ {v} ∈ E_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs2,
              tetFinset t \ {v}, hc_mem, Finset.sdiff_subset_sdiff hxt Finset.Subset.rfl⟩
            have hsNotEI : x \ {v} ∉ E_I := fun hsI => hxNotI (hx_ins ▸ (Finset.mem_filter.mp hsI).2)
            exact Finset.mem_image.mpr ⟨x \ {v}, Finset.mem_sdiff.mpr ⟨hsEL, hsNotEI⟩, hx_ins⟩
          · right
            have hxt_eq : x = tetFinset t :=
              Finset.eq_of_subset_of_card_le hxt (by rw [hTetCard4 t ht]; omega)
            refine Finset.mem_image.mpr ⟨tetFinset t \ {v}, List.mem_toFinset.mpr hc_mem, ?_⟩
            rw [← hxt_eq, hx_ins]
        · rintro ((hx1 | hx2) | hx3)
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨huVL, huNotVI⟩ := Finset.mem_sdiff.mp hu
            have huv := hVL_ne_v u huVL
            obtain ⟨_, c, hcL, huc⟩ := Finset.mem_filter.mp huVL
            obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hcL
            obtain ⟨ht, hvt_dec⟩ := List.mem_filter.mp ht_filt
            refine ⟨⟨⟨Finset.insert_nonempty v {u}, t, ht, ?_⟩,
              fun hI => huNotVI (Finset.mem_filter.mpr ⟨huVL, hI⟩)⟩,
              ssubset_of_subset_of_ne (by simp) (fun h => huv (Finset.mem_singleton.mp
                (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))))⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzu
            · exact of_decide_eq_true hvt_dec
            · rw [Finset.mem_singleton.mp hzu]; exact (Finset.mem_sdiff.mp huc).1
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
            obtain ⟨hsEL, hsNotEI⟩ := Finset.mem_sdiff.mp hs
            obtain ⟨hs2, hv_nots, _⟩ := hEL_props s hsEL
            obtain ⟨_, _, c, hcL, hsc⟩ := Finset.mem_filter.mp hsEL
            obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hcL
            obtain ⟨ht, hvt_dec⟩ := List.mem_filter.mp ht_filt
            refine ⟨⟨⟨Finset.insert_nonempty v s, t, ht, ?_⟩,
              fun hI => hsNotEI (Finset.mem_filter.mpr ⟨hsEL, hI⟩)⟩,
              ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))
                (fun h => by have : (insert v s).card = 1 := h ▸ Finset.card_singleton v; rw [Finset.card_insert_of_notMem hv_nots, hs2] at this; omega)⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzs
            · exact of_decide_eq_true hvt_dec
            · exact (Finset.mem_sdiff.mp (hsc hzs)).1
          · obtain ⟨c, hcF, rfl⟩ := Finset.mem_image.mp hx3
            obtain ⟨hc3, hv_notc, _⟩ := hFL_props c hcF
            obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcF)
            obtain ⟨ht, hvt_dec⟩ := List.mem_filter.mp ht_filt
            have hvt : v ∈ tetFinset t := of_decide_eq_true hvt_dec
            have hins_t : insert v (tetFinset t \ {v}) = tetFinset t := by
              ext z; by_cases h : z = v <;> simp [h, hvt]
            rw [hins_t]
            have h4 := hTetCard4 t ht
            refine ⟨⟨⟨Finset.one_le_card.mp (by omega), t, ht, Finset.Subset.rfl⟩, ?_⟩,
              ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr hvt)
                (fun h => by have : (tetFinset t).card = 1 := h ▸ Finset.card_singleton v; omega)⟩
            intro hInI₀
            obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (tetFinset t) (Finset.singleton_subset_iff.mpr hvt)).mp hInI₀
            have := (Finset.card_le_card hsubf).trans_eq (hDiskCard3 f hfD)
            omega
      let Q_v := U_σ.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x)
      let Q_no3 := Q_v.filter (fun β => ¬ (β ∩ X₃).Nonempty)
      let Q_has3 := Q_v.filter (fun β => (β ∩ X₃).Nonempty)
      change ∑ β ∈ Q_v, (-1 : ℤ) ^ β.card = 0
      rw [← Finset.sum_filter_add_sum_filter_not Q_v (fun β => (β ∩ X₃).Nonempty)]
      change ∑ β ∈ Q_has3, _ + ∑ β ∈ Q_no3, _ = 0
      have hQno3_eq : Q_no3 = (X₁ ∪ X₂).powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x) := by
        ext β
        simp only [Q_no3, Q_v, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hsubU, hcmp⟩, hdisj3⟩
          rw [Finset.not_nonempty_iff_eq_empty] at hdisj3
          refine ⟨fun x hx => ?_, hcmp⟩
          have hxU := hU1_eq ▸ hsubU hx
          rcases Finset.mem_union.mp hxU with hx12 | hx3
          · exact hx12
          · exfalso
            have : x ∈ (∅ : Finset (Finset (Fin K.n))) := hdisj3 ▸ Finset.mem_inter.mpr ⟨hx, hx3⟩
            exact Finset.notMem_empty x this
        · rintro ⟨hsub12, hcmp⟩
          refine ⟨⟨fun x hx => hU1_eq ▸ Finset.mem_union.mpr (Or.inl (hsub12 hx)), hcmp⟩, ?_⟩
          rw [Finset.not_nonempty_iff_eq_empty]
          ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
          rintro ⟨hxβ, hx3⟩
          have hc4 := hX3_elem x hx3
          rcases Finset.mem_union.mp (hsub12 hxβ) with hx1 | hx2
          · have := hX1_elem x hx1; omega
          · have := hX2_elem x hx2; omega
      have hPairs12 : (((X₁ ×ˢ X₂).filter (fun p => p.1 ⊆ p.2)).card : ℤ) =
          2 * (E_L.card : ℤ) - ∑ u ∈ V_I, (degE u : ℤ) := by
        have hAutoNotEI : ∀ u ∈ V_L \ V_I, ∀ s ∈ E_L, u ∈ s → s ∈ E_L \ E_I := by
          intro u hu s hs hus
          refine Finset.mem_sdiff.mpr ⟨hs, fun hsEI => ?_⟩
          obtain ⟨_, hinsI⟩ := Finset.mem_filter.mp hsEI
          obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (insert v s) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))).mp hinsI
          have hvuI : ({v, u} : Finset (Fin K.n)) ∈ I₀ := (hSupI₀ {v, u} (by simp)).mpr ⟨f, hfD, fun z hz => by
            rcases Finset.mem_insert.mp hz with hzv | hzu
            · rw [hzv]; exact hsubf (Finset.mem_insert_self v s)
            · rw [Finset.mem_singleton.mp hzu]; exact hsubf (Finset.mem_insert_of_mem hus)⟩
          exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hvuI⟩)
        have hBij12 : ((X₁ ×ˢ X₂).filter (fun p => p.1 ⊆ p.2)).card =
            (((V_L \ V_I) ×ˢ E_L).filter (fun p => p.1 ∈ p.2)).card := by
          refine Finset.card_bij'
            (fun q _ => ((q.1.erase v).toList.headD v, q.2.erase v))
            (fun p _ => ({v, p.1}, insert v p.2))
            ?_ ?_ ?_ ?_
          · intro q hq
            obtain ⟨hq_prod, hq_sub⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
            obtain ⟨u, hu, hq1_eq⟩ := Finset.mem_image.mp hq1
            obtain ⟨s, hs, hq2_eq⟩ := Finset.mem_image.mp hq2
            have huv := hVL_ne_v u (Finset.mem_sdiff.mp hu).1
            have hv_nots := (hEL_props s (Finset.mem_sdiff.mp hs).1).2.1
            have hq1_er : q.1.erase v = {u} := by
              rw [← hq1_eq]; exact Finset.erase_insert (by simp [huv.symm])
            have hq2_er : q.2.erase v = s := by
              rw [← hq2_eq]; exact Finset.erase_insert hv_nots
            rw [hq1_er, Finset.toList_singleton, List.headD_cons, hq2_er]
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, (Finset.mem_sdiff.mp hs).1⟩, ?_⟩
            have hu_in_q2 : u ∈ q.2 := hq_sub (hq1_eq ▸ by simp)
            rw [← hq2_eq] at hu_in_q2
            rcases Finset.mem_insert.mp hu_in_q2 with rfl | hus
            · exact absurd rfl huv
            · exact hus
          · intro p hp
            obtain ⟨hp_prod, hus⟩ := Finset.mem_filter.mp hp
            obtain ⟨hu, hs⟩ := Finset.mem_product.mp hp_prod
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨p.1, hu, rfl⟩,
               Finset.mem_image.mpr ⟨p.2, hAutoNotEI p.1 hu p.2 hs hus, rfl⟩⟩, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with hzv | hzu
            · rw [hzv]; exact Finset.mem_insert_self v p.2
            · rw [Finset.mem_singleton.mp hzu]; exact Finset.mem_insert_of_mem hus
          · intro q hq
            obtain ⟨hq_prod, _⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
            obtain ⟨u, hu, hq1_eq⟩ := Finset.mem_image.mp hq1
            obtain ⟨s, hs, hq2_eq⟩ := Finset.mem_image.mp hq2
            have huv := hVL_ne_v u (Finset.mem_sdiff.mp hu).1
            have hv_nots := (hEL_props s (Finset.mem_sdiff.mp hs).1).2.1
            have hq1_er : q.1.erase v = {u} := by rw [← hq1_eq]; exact Finset.erase_insert (by simp [huv.symm])
            have hq2_er : q.2.erase v = s := by rw [← hq2_eq]; exact Finset.erase_insert hv_nots
            refine Prod.ext ?_ ?_
            · dsimp only; rw [hq1_er, Finset.toList_singleton, List.headD_cons, hq1_eq]
            · dsimp only; rw [hq2_er, hq2_eq]
          · intro p hp
            obtain ⟨hp_prod, _⟩ := Finset.mem_filter.mp hp
            obtain ⟨hu, hs⟩ := Finset.mem_product.mp hp_prod
            have huv := hVL_ne_v p.1 (Finset.mem_sdiff.mp hu).1
            have hv_nots := (hEL_props p.2 hs).2.1
            refine Prod.ext ?_ ?_
            · dsimp only; rw [Finset.erase_insert (by simp [huv.symm]), Finset.toList_singleton, List.headD_cons]
            · dsimp only; rw [Finset.erase_insert hv_nots]
        rw [hBij12]
        have hCardSum : (((V_L \ V_I) ×ˢ E_L).filter (fun p => p.1 ∈ p.2)).card =
            ∑ u ∈ V_L \ V_I, degE u := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [degE]; rw [Finset.card_filter]
        have hTotDegE : ∑ u ∈ V_L, degE u = 2 * E_L.card := by
          calc ∑ u ∈ V_L, degE u
              = ∑ u ∈ V_L, ∑ s ∈ E_L, if u ∈ s then 1 else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_; dsimp only [degE]; rw [Finset.card_filter]
            _ = ∑ s ∈ E_L, ∑ u ∈ V_L, if u ∈ s then 1 else 0 := Finset.sum_comm
            _ = ∑ s ∈ E_L, 2 := by
                refine Finset.sum_congr rfl fun s hs => ?_
                rw [← Finset.card_filter]
                have hEq : V_L.filter (fun u => u ∈ s) = s := by
                  ext u; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨(hEL_props s hs).2.2 h, h⟩⟩
                rw [hEq, (hEL_props s hs).1]
            _ = 2 * E_L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hSplitDegE : ∑ u ∈ V_L \ V_I, degE u + ∑ u ∈ V_I, degE u = ∑ u ∈ V_L, degE u := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ hx hI => (Finset.mem_sdiff.mp hx).2 hI),
            Finset.sdiff_union_of_subset (Finset.filter_subset _ V_L)]
        rw [hCardSum]
        have hCast : (∑ u ∈ V_L \ V_I, degE u : ℤ) + (∑ u ∈ V_I, degE u : ℤ) = 2 * (E_L.card : ℤ) := by
          exact_mod_cast (hSplitDegE.trans hTotDegE)
        push_cast at hCast ⊢
        linarith
      have hSumNo3 : ∑ β ∈ Q_no3, (-1 : ℤ) ^ β.card =
          1 - (X₁.card : ℤ) - (X₂.card : ℤ) + (2 * (E_L.card : ℤ) - ∑ u ∈ V_I, (degE u : ℤ)) := by
        rw [hQno3_eq, hTwoLevelChains (X₁ ∪ X₂) 2 3 X₁ X₂ (by omega) hX1_elem hX2_elem rfl, hPairs12]
      have hMapsHas3 : ∀ β ∈ Q_has3, (β.biUnion id).erase v ∈ F_L := by
        intro β hβ
        obtain ⟨hβQ, x₃, hx₃⟩ := Finset.mem_filter.mp hβ
        obtain ⟨hβ_pow, hβ_cmp⟩ := Finset.mem_filter.mp hβQ
        obtain ⟨hx3_β, hx3_X3⟩ := Finset.mem_inter.mp hx₃
        obtain ⟨c, hcF, rfl⟩ := Finset.mem_image.mp hx3_X3
        obtain ⟨hc3, hv_notc, _⟩ := hFL_props c hcF
        obtain ⟨hmax_mem, hmax_all⟩ := hChainMax ⟨insert v c, hx3_β⟩ hβ_cmp
        have hmax_U : β.biUnion id ∈ U_σ := Finset.mem_powerset.mp hβ_pow hmax_mem
        have hc4_sub : insert v c ⊆ β.biUnion id := hmax_all (insert v c) hx3_β
        have hc4_lo : 4 ≤ (β.biUnion id).card := by
          have := Finset.card_le_card hc4_sub
          rwa [Finset.card_insert_of_notMem hv_notc, hc3] at this
        have hc4_hi : (β.biUnion id).card ≤ 4 := by
          have hmax_u := hU1_eq ▸ hmax_U
          simp only [Finset.mem_union] at hmax_u
          rcases hmax_u with (hx1 | hx2) | hx3
          · have := hX1_elem _ hx1; omega
          · have := hX2_elem _ hx2; omega
          · have := hX3_elem _ hx3; omega
        have hmax_eq : β.biUnion id = insert v c :=
          (Finset.eq_of_subset_of_card_le hc4_sub (by rw [Finset.card_insert_of_notMem hv_notc, hc3]; omega)).symm
        rw [hmax_eq, Finset.erase_insert hv_notc]
        exact hcF
      have hFibHas3 : ∀ c ∈ F_L,
          ∑ β ∈ Q_has3 with (β.biUnion id).erase v = c, (-1 : ℤ) ^ β.card =
            -1 + ((c ∩ V_I).card : ℤ) - (((c.powersetCard 2) ∩ E_I).card : ℤ) := by
        intro c hcF
        obtain ⟨hc3, hv_notc, hc_sub_VL⟩ := hFL_props c hcF
        let U_c1 := (c \ V_I).image (fun u => ({v, u} : Finset (Fin K.n)))
        let U_c2 := (c.powersetCard 2 \ E_I).image (fun s => insert v s)
        let U_c := U_c1 ∪ U_c2
        let D_c := U_c.powerset.filter (fun δ => ∀ x ∈ δ, ∀ y ∈ δ, x ⊆ y ∨ y ⊆ x)
        have hUc1_sub : U_c1 ⊆ X₁ := Finset.image_subset_image (Finset.sdiff_subset_sdiff hc_sub_VL Finset.Subset.rfl)
        have hPow2_sub_EL : c.powersetCard 2 ⊆ E_L := by
          intro s hs
          obtain ⟨hsc, hs2⟩ := Finset.mem_powersetCard.mp hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2, c, List.mem_toFinset.mp hcF, hsc⟩
        have hUc2_sub : U_c2 ⊆ X₂ := Finset.image_subset_image (Finset.sdiff_subset_sdiff hPow2_sub_EL Finset.Subset.rfl)
        have hInsC_mem : insert v c ∈ X₃ := Finset.mem_image.mpr ⟨c, hcF, rfl⟩
        have hLeftC : ∀ β ∈ Q_has3.filter (fun β => (β.biUnion id).erase v = c),
            insert (insert v c) (β.erase (insert v c)) = β := by
          intro β hβ
          obtain ⟨hβHas3, hβc⟩ := Finset.mem_filter.mp hβ
          obtain ⟨hβQ, x₃, hx₃⟩ := Finset.mem_filter.mp hβHas3
          obtain ⟨hβ_pow, hβ_cmp⟩ := Finset.mem_filter.mp hβQ
          obtain ⟨hx3_β, hx3_X3⟩ := Finset.mem_inter.mp hx₃
          obtain ⟨c', hc'F, rfl⟩ := Finset.mem_image.mp hx3_X3
          obtain ⟨hc'3, hv_notc', _⟩ := hFL_props c' hc'F
          obtain ⟨hmax_mem, hmax_all⟩ := hChainMax ⟨insert v c', hx3_β⟩ hβ_cmp
          have hmax_U : β.biUnion id ∈ U_σ := Finset.mem_powerset.mp hβ_pow hmax_mem
          have hc4_sub : insert v c' ⊆ β.biUnion id := hmax_all (insert v c') hx3_β
          have hc4_hi : (β.biUnion id).card ≤ 4 := by
            have hmax_u := hU1_eq ▸ hmax_U
            simp only [Finset.mem_union] at hmax_u
            rcases hmax_u with (hx1 | hx2) | hx3'
            · have := hX1_elem _ hx1; omega
            · have := hX2_elem _ hx2; omega
            · have := hX3_elem _ hx3'; omega
          have hmax_eq : β.biUnion id = insert v c' :=
            (Finset.eq_of_subset_of_card_le hc4_sub (by rw [Finset.card_insert_of_notMem hv_notc', hc'3]; omega)).symm
          have hc'_eq : c' = c := by rw [hmax_eq, Finset.erase_insert hv_notc'] at hβc; exact hβc
          subst hc'_eq
          exact Finset.insert_erase hx3_β
        have hBijC : ∑ β ∈ Q_has3 with (β.biUnion id).erase v = c, (-1 : ℤ) ^ β.card =
            ∑ δ ∈ D_c, (-1 : ℤ) ^ (insert (insert v c) δ).card := by
          refine Finset.sum_bij'
            (fun β _ => β.erase (insert v c))
            (fun δ _ => insert (insert v c) δ)
            ?_ ?_ ?_ ?_ ?_
          · intro β hβ
            obtain ⟨hβHas3, hβc⟩ := Finset.mem_filter.mp hβ
            obtain ⟨hβQ, _⟩ := Finset.mem_filter.mp hβHas3
            obtain ⟨hβ_pow, hβ_cmp⟩ := Finset.mem_filter.mp hβQ
            have hinsc_mem : insert v c ∈ β := by
              have := hLeftC β hβ
              exact this ▸ Finset.mem_insert_self _ _
            obtain ⟨_, hmax_all⟩ := hChainMax ⟨insert v c, hinsc_mem⟩ hβ_cmp
            have hbi_eq : β.biUnion id = insert v c := by
              have hv_in_bi : v ∈ β.biUnion id :=
                hmax_all (insert v c) hinsc_mem (Finset.mem_insert_self v c)
              calc β.biUnion id = insert v ((β.biUnion id).erase v) := (Finset.insert_erase hv_in_bi).symm
                _ = insert v c := by rw [hβc]
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun x hx y hy =>
              hβ_cmp x (Finset.erase_subset _ _ hx) y (Finset.erase_subset _ _ hy)⟩
            intro x hx
            obtain ⟨hx_ne, hx_β⟩ := Finset.mem_erase.mp hx
            have hx_sub_vc : x ⊆ insert v c := hbi_eq ▸ hmax_all x hx_β
            have hxU := hU1_eq ▸ Finset.mem_powerset.mp hβ_pow hx_β
            simp only [Finset.mem_union] at hxU
            rcases hxU with (hx1 | hx2) | hx3
            · refine Finset.mem_union.mpr (Or.inl ?_)
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
              have huv := hVL_ne_v u (Finset.mem_sdiff.mp hu).1
              have huc : u ∈ c := by
                have : u ∈ insert v c := hx_sub_vc (by simp)
                rcases Finset.mem_insert.mp this with rfl | huc
                · exact absurd rfl huv
                · exact huc
              exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huc, (Finset.mem_sdiff.mp hu).2⟩, rfl⟩
            · refine Finset.mem_union.mpr (Or.inr ?_)
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
              obtain ⟨hs2, hv_nots, _⟩ := hEL_props s (Finset.mem_sdiff.mp hs).1
              have hsc : s ⊆ c := by
                intro w hw
                have : w ∈ insert v c := hx_sub_vc (Finset.mem_insert_of_mem hw)
                rcases Finset.mem_insert.mp this with rfl | hwc
                · exact absurd hw hv_nots
                · exact hwc
              exact Finset.mem_image.mpr ⟨s, Finset.mem_sdiff.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨hsc, hs2⟩, (Finset.mem_sdiff.mp hs).2⟩, rfl⟩
            · exfalso
              have hc4 := hX3_elem x hx3
              have := Finset.eq_of_subset_of_card_le hx_sub_vc
                (by rw [Finset.card_insert_of_notMem hv_notc, hc3]; omega)
              exact hx_ne this
          · intro δ hδ
            obtain ⟨hδ_pow, hδ_cmp⟩ := Finset.mem_filter.mp hδ
            have hδ_sub := Finset.mem_powerset.mp hδ_pow
            have hSubVC : ∀ x ∈ δ, x ⊆ insert v c := by
              intro x hx
              rcases Finset.mem_union.mp (hδ_sub hx) with hx1 | hx2
              · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx1
                intro z hz
                rcases Finset.mem_insert.mp hz with hzv | hzu
                · rw [hzv]; exact Finset.mem_insert_self v c
                · rw [Finset.mem_singleton.mp hzu]
                  exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hu).1
              · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx2
                exact Finset.insert_subset_insert v (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hs).1).1
            have hInsPow : insert (insert v c) δ ⊆ U_σ := by
              intro x hx
              rw [hU1_eq]
              rcases Finset.mem_insert.mp hx with rfl | hxδ
              · exact Finset.mem_union.mpr (Or.inr hInsC_mem)
              · rcases Finset.mem_union.mp (hδ_sub hxδ) with hx1 | hx2
                · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hUc1_sub hx1))))
                · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hUc2_sub hx2))))
            have hInsCmp : ∀ x ∈ insert (insert v c) δ, ∀ y ∈ insert (insert v c) δ, x ⊆ y ∨ y ⊆ x := by
              intro x hx y hy
              rcases Finset.mem_insert.mp hx with rfl | hxδ <;>
                rcases Finset.mem_insert.mp hy with rfl | hyδ
              · left; rfl
              · exact Or.inr (hSubVC y hyδ)
              · exact Or.inl (hSubVC x hxδ)
              · exact hδ_cmp x hxδ y hyδ
            have hBiEq : (insert (insert v c) δ).biUnion id = insert v c := by
              refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr ?_)
                (Finset.subset_biUnion_of_mem id (Finset.mem_insert_self _ _))
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxδ
              · exact Finset.Subset.rfl
              · exact hSubVC x hxδ
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hInsPow, hInsCmp⟩,
               ⟨insert v c, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hInsC_mem⟩⟩⟩, ?_⟩
            rw [hBiEq, Finset.erase_insert hv_notc]
          · exact hLeftC
          · intro δ hδ
            have hnot : insert v c ∉ δ := by
              intro h
              have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hδ).1 h
              have hc4 : (insert v c).card = 4 := by rw [Finset.card_insert_of_notMem hv_notc, hc3]
              rcases Finset.mem_union.mp hsub with hx1 | hx2
              · have := hX1_elem _ (hUc1_sub hx1); omega
              · have := hX2_elem _ (hUc2_sub hx2); omega
            exact Finset.erase_insert hnot
          · intro β hβ
            rw [hLeftC β hβ]
        rw [hBijC]
        have hNegSum : ∑ δ ∈ D_c, (-1 : ℤ) ^ (insert (insert v c) δ).card =
            - ∑ δ ∈ D_c, (-1 : ℤ) ^ δ.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun δ hδ => ?_
          have hnot : insert v c ∉ δ := by
            intro h
            have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hδ).1 h
            have hc4 : (insert v c).card = 4 := by rw [Finset.card_insert_of_notMem hv_notc, hc3]
            rcases Finset.mem_union.mp hsub with hx1 | hx2
            · have := hX1_elem _ (hUc1_sub hx1); omega
            · have := hX2_elem _ (hUc2_sub hx2); omega
          rw [Finset.card_insert_of_notMem hnot, pow_succ]
          ring
        rw [hNegSum, hTwoLevelChains U_c 2 3 U_c1 U_c2 (by omega)
          (fun x hx => hX1_elem x (hUc1_sub hx)) (fun y hy => hX2_elem y (hUc2_sub hy)) rfl]
        have hUc1_card : U_c1.card = 3 - (c ∩ V_I).card := by
          dsimp only [U_c1]
          rw [Finset.card_image_of_injOn, Finset.card_sdiff, hc3, Finset.inter_comm]
          intro u₁ hu₁ u₂ hu₂ hEq
          dsimp only at hEq
          have h1_u := hVL_ne_v u₁ (hc_sub_VL (Finset.mem_sdiff.mp hu₁).1)
          have : u₁ ∈ ({v, u₂} : Finset (Fin K.n)) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp this with rfl | h
          · exact absurd rfl h1_u
          · exact Finset.mem_singleton.mp h
        have hUc2_card : U_c2.card = 3 - (c.powersetCard 2 ∩ E_I).card := by
          dsimp only [U_c2]
          have hc_pow2 : (c.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, hc3]; decide
          rw [Finset.card_image_of_injOn, Finset.card_sdiff, hc_pow2, Finset.inter_comm]
          intro s₁ hs₁ s₂ hs₂ hEq
          dsimp only at hEq
          have hv1 := (hEL_props s₁ (hPow2_sub_EL (Finset.mem_sdiff.mp hs₁).1)).2.1
          have hv2 := (hEL_props s₂ (hPow2_sub_EL (Finset.mem_sdiff.mp hs₂).1)).2.1
          calc s₁ = (insert v s₁).erase v := (Finset.erase_insert hv1).symm
            _ = (insert v s₂).erase v := by rw [hEq]
            _ = s₂ := Finset.erase_insert hv2
        have hUc_pairs : ((U_c1 ×ˢ U_c2).filter (fun p => p.1 ⊆ p.2)).card = 2 * (3 - (c ∩ V_I).card) := by
          have hAutoC : ∀ u ∈ c \ V_I, ∀ s ∈ c.powersetCard 2, u ∈ s → s ∈ c.powersetCard 2 \ E_I := by
            intro u hu s hs hus
            refine Finset.mem_sdiff.mpr ⟨hs, fun hsEI => ?_⟩
            obtain ⟨_, hinsI⟩ := Finset.mem_filter.mp hsEI
            obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (insert v s) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))).mp hinsI
            have hvuI : ({v, u} : Finset (Fin K.n)) ∈ I₀ := (hSupI₀ {v, u} (by simp)).mpr ⟨f, hfD, fun z hz => by
              rcases Finset.mem_insert.mp hz with hzv | hzu
              · rw [hzv]; exact hsubf (Finset.mem_insert_self v s)
              · rw [Finset.mem_singleton.mp hzu]; exact hsubf (Finset.mem_insert_of_mem hus)⟩
            exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hc_sub_VL (Finset.mem_sdiff.mp hu).1, hvuI⟩)
          have hBijCP : ((U_c1 ×ˢ U_c2).filter (fun p => p.1 ⊆ p.2)).card =
              (((c \ V_I) ×ˢ c.powersetCard 2).filter (fun p => p.1 ∈ p.2)).card := by
            refine Finset.card_bij'
              (fun q _ => ((q.1.erase v).toList.headD v, q.2.erase v))
              (fun p _ => ({v, p.1}, insert v p.2))
              ?_ ?_ ?_ ?_
            · intro q hq
              obtain ⟨hq_prod, hq_sub⟩ := Finset.mem_filter.mp hq
              obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
              obtain ⟨u, hu, hq1_eq⟩ := Finset.mem_image.mp hq1
              obtain ⟨s, hs, hq2_eq⟩ := Finset.mem_image.mp hq2
              have huv := hVL_ne_v u (hc_sub_VL (Finset.mem_sdiff.mp hu).1)
              have hv_nots := (hEL_props s (hPow2_sub_EL (Finset.mem_sdiff.mp hs).1)).2.1
              have hq1_er : q.1.erase v = {u} := by rw [← hq1_eq]; exact Finset.erase_insert (by simp [huv.symm])
              have hq2_er : q.2.erase v = s := by rw [← hq2_eq]; exact Finset.erase_insert hv_nots
              rw [hq1_er, Finset.toList_singleton, List.headD_cons, hq2_er]
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, (Finset.mem_sdiff.mp hs).1⟩, ?_⟩
              have hu_q2 : u ∈ q.2 := hq_sub (hq1_eq ▸ by simp)
              rw [← hq2_eq] at hu_q2
              rcases Finset.mem_insert.mp hu_q2 with rfl | hus
              · exact absurd rfl huv
              · exact hus
            · intro p hp
              obtain ⟨hp_prod, hus⟩ := Finset.mem_filter.mp hp
              obtain ⟨hu, hs⟩ := Finset.mem_product.mp hp_prod
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_image.mpr ⟨p.1, hu, rfl⟩,
                 Finset.mem_image.mpr ⟨p.2, hAutoC p.1 hu p.2 hs hus, rfl⟩⟩, ?_⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with hzv | hzu
              · rw [hzv]; exact Finset.mem_insert_self v p.2
              · rw [Finset.mem_singleton.mp hzu]; exact Finset.mem_insert_of_mem hus
            · intro q hq
              obtain ⟨hq_prod, _⟩ := Finset.mem_filter.mp hq
              obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
              obtain ⟨u, hu, hq1_eq⟩ := Finset.mem_image.mp hq1
              obtain ⟨s, hs, hq2_eq⟩ := Finset.mem_image.mp hq2
              have huv := hVL_ne_v u (hc_sub_VL (Finset.mem_sdiff.mp hu).1)
              have hv_nots := (hEL_props s (hPow2_sub_EL (Finset.mem_sdiff.mp hs).1)).2.1
              have hq1_er : q.1.erase v = {u} := by rw [← hq1_eq]; exact Finset.erase_insert (by simp [huv.symm])
              have hq2_er : q.2.erase v = s := by rw [← hq2_eq]; exact Finset.erase_insert hv_nots
              refine Prod.ext ?_ ?_
              · dsimp only; rw [hq1_er, Finset.toList_singleton, List.headD_cons, hq1_eq]
              · dsimp only; rw [hq2_er, hq2_eq]
            · intro p hp
              obtain ⟨hp_prod, _⟩ := Finset.mem_filter.mp hp
              obtain ⟨hu, hs⟩ := Finset.mem_product.mp hp_prod
              have huv := hVL_ne_v p.1 (hc_sub_VL (Finset.mem_sdiff.mp hu).1)
              have hv_nots := (hEL_props p.2 (hPow2_sub_EL hs)).2.1
              refine Prod.ext ?_ ?_
              · dsimp only; rw [Finset.erase_insert (by simp [huv.symm]), Finset.toList_singleton, List.headD_cons]
              · dsimp only; rw [Finset.erase_insert hv_nots]
          rw [hBijCP, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
          have hEachU2 : ∀ u ∈ c \ V_I, (∑ s ∈ c.powersetCard 2, if u ∈ s then 1 else 0) = 2 := by
            intro u hu
            have huc : u ∈ c := (Finset.mem_sdiff.mp hu).1
            rw [← Finset.card_filter]
            have hImgEq : (c.powersetCard 2).filter (fun s => u ∈ s) =
                (c.erase u).image (fun w => ({u, w} : Finset (Fin K.n))) := by
              ext s
              simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hsc, hs2⟩, hus⟩
                have hsu1 : (s \ {u}).card = 1 := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hus),
                    hs2, Finset.card_singleton]
                obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsu1
                have hw_mem : w ∈ s \ {u} := hw_eq ▸ Finset.mem_singleton_self w
                have hwu : w ≠ u := by simp at hw_mem; exact hw_mem.2
                refine ⟨w, ⟨hwu, hsc (Finset.mem_sdiff.mp hw_mem).1⟩, ?_⟩
                ext z; constructor
                · intro hz
                  rcases Finset.mem_insert.mp hz with rfl | hzw
                  · exact hus
                  · rw [Finset.mem_singleton.mp hzw]; exact (Finset.mem_sdiff.mp hw_mem).1
                · intro hz
                  by_cases hzu : z = u
                  · subst hzu; simp
                  · have : z ∈ s \ {u} := Finset.mem_sdiff.mpr ⟨hz, by simp [hzu]⟩
                    rw [hw_eq] at this; simp [Finset.mem_singleton.mp this]
              · rintro ⟨w, ⟨hwu, hwc⟩, rfl⟩
                refine ⟨⟨?_, Finset.card_pair hwu.symm⟩, Finset.mem_insert_self u {w}⟩
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzw
                · exact huc
                · rw [Finset.mem_singleton.mp hzw]; exact hwc
            rw [hImgEq, Finset.card_image_of_injOn, Finset.card_erase_of_mem huc, hc3]
            intro w₁ hw₁ w₂ _ hEq
            dsimp only at hEq
            have hw1u : w₁ ≠ u := (Finset.mem_erase.mp hw₁).1
            have : w₁ ∈ ({u, w₂} : Finset (Fin K.n)) :=
              hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
            rcases Finset.mem_insert.mp this with rfl | h
            · exact absurd rfl hw1u
            · exact Finset.mem_singleton.mp h
          rw [Finset.sum_congr rfl hEachU2, Finset.sum_const, smul_eq_mul,
            Finset.card_sdiff, hc3, Finset.inter_comm, mul_comm]
        have hkV_le : (c ∩ V_I).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hc3
        have hkE_le : (c.powersetCard 2 ∩ E_I).card ≤ 3 := by
          calc (c.powersetCard 2 ∩ E_I).card ≤ (c.powersetCard 2).card := Finset.card_le_card Finset.inter_subset_left
            _ = 3 := by rw [Finset.card_powersetCard, hc3]; decide
        rw [hUc1_card, hUc2_card, hUc_pairs]
        omega
      have hSumHas3 : ∑ β ∈ Q_has3, (-1 : ℤ) ^ β.card =
          -(F_L.card : ℤ) + (∑ u ∈ V_I, (degF u : ℤ)) - (d : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hMapsHas3, Finset.sum_congr rfl hFibHas3]
        have hSumKV : ∑ c ∈ F_L, ((c ∩ V_I).card : ℤ) = ∑ u ∈ V_I, (degF u : ℤ) := by
          norm_cast
          calc ∑ c ∈ F_L, (c ∩ V_I).card
              = ∑ c ∈ F_L, ∑ u ∈ V_I, if u ∈ c then 1 else 0 := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
            _ = ∑ u ∈ V_I, ∑ c ∈ F_L, if u ∈ c then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ V_I, degF u := by
                refine Finset.sum_congr rfl fun u _ => ?_; dsimp only [degF]; rw [Finset.card_filter]
        have hSumKE : ∑ c ∈ F_L, ((c.powersetCard 2 ∩ E_I).card : ℤ) = (d : ℤ) := by
          norm_cast
          have hComm : ∑ c ∈ F_L, (c.powersetCard 2 ∩ E_I).card =
              ∑ s ∈ E_I, (F_L.filter (fun c => s ⊆ c)).card := by
            calc ∑ c ∈ F_L, (c.powersetCard 2 ∩ E_I).card
                = ∑ c ∈ F_L, ∑ s ∈ E_I, if s ⊆ c then 1 else 0 := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  have hEq : c.powersetCard 2 ∩ E_I = E_I.filter (fun s => s ⊆ c) := by
                    ext s; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter]
                    exact ⟨fun h => ⟨h.2, h.1.1⟩,
                      fun h => ⟨⟨h.2, (hEL_props s (Finset.mem_filter.mp h.1).1).1⟩, h.1⟩⟩
                  rw [hEq, Finset.card_filter]
              _ = ∑ s ∈ E_I, ∑ c ∈ F_L, if s ⊆ c then 1 else 0 := Finset.sum_comm
              _ = ∑ s ∈ E_I, (F_L.filter (fun c => s ⊆ c)).card := by
                  refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.card_filter]
          rw [hComm]
          have hEachEI1 : ∀ s ∈ E_I, (F_L.filter (fun c => s ⊆ c)).card = 1 := by
            intro s hs
            obtain ⟨hsEL, hinsI⟩ := Finset.mem_filter.mp hs
            obtain ⟨hs2, hv_nots, _⟩ := hEL_props s hsEL
            obtain ⟨f, hfD, hsubf⟩ := (hSupI₀ (insert v s) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))).mp hinsI
            have hins_eq_f : insert v s = f := Finset.eq_of_subset_of_card_le hsubf
              (by rw [hDiskCard3 f hfD, Finset.card_insert_of_notMem hv_nots, hs2])
            have hlen1 := (hFaces f hfD).2
            rw [← hins_eq_f] at hlen1
            have hSet : F_L.filter (fun c => s ⊆ c) = (lkTris.filter (fun c => decide (s ⊆ c))).toFinset := by
              ext c; simp [F_L]
            rw [hSet, List.toFinset_card_of_nodup (hLkTrisNodup.filter _), ← hlen1]
            dsimp only [lkTris]
            rw [List.filter_map, List.length_map, List.filter_filter]
            congr 1
            refine List.filter_congr fun t _ => ?_
            by_cases hvt : v ∈ tetFinset t <;> by_cases hst : s ⊆ tetFinset t
            · have hsub_sdiff : s ⊆ tetFinset t \ {v} := fun x hx =>
                Finset.mem_sdiff.mpr ⟨hst hx, by simp [show x ≠ v from fun h => hv_nots (h ▸ hx)]⟩
              simp [Finset.insert_subset_iff, hvt, hst, hsub_sdiff]
            · have hn : ¬ (s ⊆ tetFinset t \ {v}) := fun h => hst (h.trans Finset.sdiff_subset)
              simp [Finset.insert_subset_iff, hvt, hst, hn]
            · simp [Finset.insert_subset_iff, hvt]
            · simp [Finset.insert_subset_iff, hvt]
          rw [Finset.sum_congr rfl hEachEI1, Finset.sum_const, smul_eq_mul, mul_one]
        have hSplitAlg : ∑ c ∈ F_L, (-1 + ((c ∩ V_I).card : ℤ) - ((c.powersetCard 2 ∩ E_I).card : ℤ)) =
            (∑ _c ∈ F_L, (-1 : ℤ)) + (∑ c ∈ F_L, ((c ∩ V_I).card : ℤ)) -
            (∑ c ∈ F_L, ((c.powersetCard 2 ∩ E_I).card : ℤ)) := by
          simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rw [hSplitAlg, hSumKV, hSumKE]
        simp
      have hVI_le_VL : d ≤ V_L.card := hVI_card ▸ Finset.card_le_card (Finset.filter_subset _ V_L)
      have hEI_le_EL : d ≤ E_L.card := Finset.card_le_card (Finset.filter_subset _ E_L)
      have hSumDiff : (∑ u ∈ V_I, (degE u : ℤ)) - (∑ u ∈ V_I, (degF u : ℤ)) = (d : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        have h1_d : ∀ u ∈ V_I, (degE u : ℤ) - (degF u : ℤ) = 1 := fun u hu => by
          have := hDegDiff u hu; omega
        rw [Finset.sum_congr rfl h1_d, Finset.sum_const, nsmul_eq_mul, mul_one, hVI_card]
      rw [hSumHas3, hSumNo3, hX1_card, hX2_card, Nat.cast_sub hVI_le_VL, Nat.cast_sub hEI_le_EL]
      linarith [hEulerL, hSumDiff]
  
  have hJoin : (∑ α ∈ sje_sdIntChains K.n tris_D, (-1 : ℤ) ^ α.card) +
      (∑ γ ∈ sje_sdMixedChains3 K tris_D, (-1 : ℤ) ^ γ.card) = 0 := by
    clear M _cyc_D hValid hDisk _hWalk hTetCard4 hHandshake hChainMax h1
    let I₀ := sdIntVerts K.n tris_D
    have hConv : ∀ {x y z : Finset (Fin K.n)}, x ⊆ y → y ⊆ z → x ∈ I₀ → z ∈ I₀ → y ∈ I₀ := by
      intro x y z hxy hyz hx hz
      dsimp only [I₀, sdIntVerts] at hx hz ⊢
      rw [Finset.mem_sdiff] at hx hz ⊢
      have hx_ne : x.Nonempty := (Finset.mem_filter.mp hx.1).2.1
      have hy_ne : y.Nonempty := hx_ne.mono hxy
      obtain ⟨_, f, hf, hzf⟩ := (Finset.mem_filter.mp hz.1).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne, f, hf, hyz.trans hzf⟩, ?_⟩
      intro hy_bdry
      obtain ⟨_, e, he, hye⟩ := (Finset.mem_filter.mp hy_bdry).2
      exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne, e, he, hxy.trans hye⟩)
    have hI₀_tet : ∀ a ∈ I₀, a.Nonempty ∧ ∃ t ∈ K.tets, a ⊆ tetFinset t := by
      intro a ha
      have ha_disk : a ∈ sdDiskVerts K.n tris_D := (Finset.mem_sdiff.mp ha).1
      obtain ⟨_, ha_ne, f, hf_mem, haf⟩ := Finset.mem_filter.mp ha_disk
      have hlen : (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 := (hFaces f hf_mem).2
      cases hL : K.tets.filter (fun t => decide (f ⊆ tetFinset t)) with
      | nil => rw [hL] at hlen; simp at hlen
      | cons t _ =>
        have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at ht_mem
        exact ⟨ha_ne, t, ht_mem.1, haf.trans (of_decide_eq_true ht_mem.2)⟩
    have hI₀_sub : I₀ ⊆ combSimplices K := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀_tet a ha⟩
    let F_hit := (sje_sdSimplexChains3 K).filter (fun γ => (γ ∩ I₀).Nonempty)
    have hPureEq : F_hit.filter (fun γ => ¬ (γ \ I₀).Nonempty) = sje_sdIntChains K.n tris_D := by
      ext γ
      simp only [F_hit, sje_sdSimplexChains3, sje_sdIntChains, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨⟨_, hne, hcmp, _⟩, _⟩, hnot_sdiff⟩
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot_sdiff
        exact ⟨hnot_sdiff, hne, hcmp⟩
      · rintro ⟨hsub, hne, hcmp⟩
        obtain ⟨σ_max, hσ_max, hmax⟩ := Finset.exists_max_image γ Finset.card hne
        obtain ⟨_, t, ht, hσ_tet⟩ := hI₀_tet σ_max (hsub hσ_max)
        have hall_sub : ∀ a ∈ γ, a ⊆ σ_max := by
          intro a ha
          rcases hcmp a ha σ_max hσ_max with h1 | h2
          · exact h1
          · exact (Finset.eq_of_subset_of_card_le h2 (hmax a ha)).symm.subset
        refine ⟨⟨⟨hsub.trans hI₀_sub, hne, hcmp, t, ht, fun a ha => (hall_sub a ha).trans hσ_tet⟩, ?_⟩, ?_⟩
        · rwa [Finset.inter_eq_left.mpr hsub]
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
          exact hsub
    have hMixEq : F_hit.filter (fun γ => (γ \ I₀).Nonempty) = sje_sdMixedChains3 K tris_D := by
      ext γ
      simp only [F_hit, sje_sdMixedChains3, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1_m, h2_m⟩, h3_m⟩ => ⟨h1_m, h2_m, h3_m⟩,
        fun ⟨h1_m, h2_m, h3_m⟩ => ⟨⟨h1_m, h2_m⟩, h3_m⟩⟩
    have hSplit : (∑ α ∈ sje_sdIntChains K.n tris_D, (-1 : ℤ) ^ α.card) +
        (∑ γ ∈ sje_sdMixedChains3 K tris_D, (-1 : ℤ) ^ γ.card) =
        ∑ γ ∈ F_hit, (-1 : ℤ) ^ γ.card := by
      rw [← hPureEq, ← hMixEq, add_comm]
      exact Finset.sum_filter_add_sum_filter_not F_hit (fun γ => (γ \ I₀).Nonempty) _
    rw [hSplit]
    have hMaps : ∀ γ ∈ F_hit, γ ∩ I₀ ∈ sje_sdIntChains K.n tris_D := by
      intro γ hγ
      obtain ⟨hγ_ch, hγ_int⟩ := Finset.mem_filter.mp hγ
      obtain ⟨_, _, hcmp, _⟩ := Finset.mem_filter.mp hγ_ch
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hγ_int, ?_⟩
      intro a ha b hb
      exact hcmp a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
    rw [← Finset.sum_fiberwise_of_maps_to hMaps]
    refine Finset.sum_eq_zero fun α hα => ?_
    obtain ⟨hα_pow, hα_ne, hα_cmp⟩ := Finset.mem_filter.mp hα
    have hα_sub : α ⊆ I₀ := Finset.mem_powerset.mp hα_pow
    obtain ⟨σ_min, hσ_min, hmin_card⟩ := Finset.exists_min_image α Finset.card hα_ne
    obtain ⟨σ_max, hσ_max, hmax_card⟩ := Finset.exists_max_image α Finset.card hα_ne
    have hmin : ∀ a ∈ α, σ_min ⊆ a := by
      intro a ha
      rcases hα_cmp σ_min hσ_min a ha with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hmin_card a ha)).symm.subset
    have hmax : ∀ a ∈ α, a ⊆ σ_max := by
      intro a ha
      rcases hα_cmp a ha σ_max hσ_max with h1 | h2
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h2 (hmax_card a ha)).symm.subset
    have hmin_le_max : σ_min ⊆ σ_max := hmin σ_max hσ_max
    let P_low := (combSimplices K \ I₀).powerset.filter (fun β₁ =>
      (∀ x ∈ β₁, x ⊂ σ_min) ∧ (∀ x ∈ β₁, ∀ y ∈ β₁, x ⊆ y ∨ y ⊆ x))
    let Q_up := sje_sdUpperChains3 K tris_D σ_max
    have hLeftInv : ∀ γ ∈ F_hit.filter (fun γ => γ ∩ I₀ = α),
        ((γ \ I₀).filter (fun x => x ⊂ σ_min)) ∪ α ∪ ((γ \ I₀).filter (fun x => σ_max ⊂ x)) = γ := by
      intro γ hγ
      obtain ⟨hγ_hit, hγ_inter⟩ := Finset.mem_filter.mp hγ
      obtain ⟨hγ_ch, _⟩ := Finset.mem_filter.mp hγ_hit
      obtain ⟨_, _, hγ_cmp, _⟩ := Finset.mem_filter.mp hγ_ch
      have hσ_min_γ : σ_min ∈ γ := by
        have : σ_min ∈ γ ∩ I₀ := by rwa [hγ_inter]
        exact (Finset.mem_inter.mp this).1
      have hσ_max_γ : σ_max ∈ γ := by
        have : σ_max ∈ γ ∩ I₀ := by rwa [hγ_inter]
        exact (Finset.mem_inter.mp this).1
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ((⟨⟨hzγ, _⟩, _⟩ | hza) | ⟨⟨hzγ, _⟩, _⟩)
        · exact hzγ
        · have : z ∈ γ ∩ I₀ := by rwa [hγ_inter]
          exact (Finset.mem_inter.mp this).1
        · exact hzγ
      · intro hzγ
        by_cases hzI : z ∈ I₀
        · left; right; rw [← hγ_inter]; exact Finset.mem_inter.mpr ⟨hzγ, hzI⟩
        · rcases hγ_cmp z hzγ σ_min hσ_min_γ with hz_le_min | hmin_le_z
          · left; left
            refine ⟨⟨hzγ, hzI⟩, ssubset_of_subset_of_ne hz_le_min ?_⟩
            rintro rfl; exact hzI (hα_sub hσ_min)
          · rcases hγ_cmp σ_max hσ_max_γ z hzγ with hmax_le_z | hz_le_max
            · right
              refine ⟨⟨hzγ, hzI⟩, ssubset_of_subset_of_ne hmax_le_z ?_⟩
              rintro rfl; exact hzI (hα_sub hσ_max)
            · exact False.elim (hzI (hConv hmin_le_z hz_le_max (hα_sub hσ_min) (hα_sub hσ_max)))
    have hFibEq : ∑ γ ∈ F_hit with γ ∩ I₀ = α, (-1 : ℤ) ^ γ.card =
        ∑ p ∈ P_low ×ˢ Q_up, (-1 : ℤ) ^ (p.1 ∪ α ∪ p.2).card := by
      refine Finset.sum_bij'
        (fun γ _ => ((γ \ I₀).filter (fun x => x ⊂ σ_min), (γ \ I₀).filter (fun x => σ_max ⊂ x)))
        (fun p _ => p.1 ∪ α ∪ p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        obtain ⟨hγ_hit, hγ_inter⟩ := Finset.mem_filter.mp hγ
        obtain ⟨hγ_ch, _⟩ := Finset.mem_filter.mp hγ_hit
        obtain ⟨hγ_pow, _, hγ_cmp, t, ht, hγ_tet⟩ := Finset.mem_filter.mp hγ_ch
        have hγ_sub : γ ⊆ combSimplices K := Finset.mem_powerset.mp hγ_pow
        have hsdiff_sub : γ \ I₀ ⊆ combSimplices K \ I₀ := Finset.sdiff_subset_sdiff hγ_sub Finset.Subset.rfl
        have hσ_max_γ : σ_max ∈ γ := by
          have : σ_max ∈ γ ∩ I₀ := by rwa [hγ_inter]
          exact (Finset.mem_inter.mp this).1
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _ |>.trans hsdiff_sub), ?_, ?_⟩
          · intro x hx; exact (Finset.mem_filter.mp hx).2
          · intro x hx y hy
            exact hγ_cmp x (Finset.sdiff_subset (Finset.mem_filter.mp hx).1)
              y (Finset.sdiff_subset (Finset.mem_filter.mp hy).1)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _ |>.trans hsdiff_sub), ?_, ?_, ?_⟩
          · intro x hx; exact (Finset.mem_filter.mp hx).2
          · intro x hx y hy
            exact hγ_cmp x (Finset.sdiff_subset (Finset.mem_filter.mp hx).1)
              y (Finset.sdiff_subset (Finset.mem_filter.mp hy).1)
          · exact ⟨t, ht, hγ_tet σ_max hσ_max_γ, fun x hx =>
              hγ_tet x (Finset.sdiff_subset (Finset.mem_filter.mp hx).1)⟩
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hp1_pow, hp1_lt, hp1_cmp⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2_pow, hp2_gt, hp2_cmp, t, ht, hσ_tet, hp2_tet⟩ := Finset.mem_filter.mp hp2
        have hb1_sub : p.1 ⊆ combSimplices K \ I₀ := Finset.mem_powerset.mp hp1_pow
        have hb2_sub : p.2 ⊆ combSimplices K \ I₀ := Finset.mem_powerset.mp hp2_pow
        have hunion_sub : p.1 ∪ α ∪ p.2 ⊆ combSimplices K := by
          intro z hz; simp only [Finset.mem_union] at hz
          rcases hz with (hz1 | hza) | hz2
          · exact (Finset.mem_sdiff.mp (hb1_sub hz1)).1
          · exact hI₀_sub (hα_sub hza)
          · exact (Finset.mem_sdiff.mp (hb2_sub hz2)).1
        have hne_u : (p.1 ∪ α ∪ p.2).Nonempty := by
          obtain ⟨a₀, ha₀⟩ := hα_ne
          exact ⟨a₀, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ha₀)))⟩
        have hcmp_u : ∀ x ∈ p.1 ∪ α ∪ p.2, ∀ y ∈ p.1 ∪ α ∪ p.2, x ⊆ y ∨ y ⊆ x := by
          intro x hx y hy; simp only [Finset.mem_union] at hx hy
          rcases hx with (hx1 | hxa) | hx2 <;> rcases hy with (hy1 | hya) | hy2
          · exact hp1_cmp x hx1 y hy1
          · exact Or.inl ((hp1_lt x hx1).subset.trans (hmin y hya))
          · exact Or.inl (((hp1_lt x hx1).subset.trans hmin_le_max).trans (hp2_gt y hy2).subset)
          · exact Or.inr ((hp1_lt y hy1).subset.trans (hmin x hxa))
          · exact hα_cmp x hxa y hya
          · exact Or.inl ((hmax x hxa).trans (hp2_gt y hy2).subset)
          · exact Or.inr (((hp1_lt y hy1).subset.trans hmin_le_max).trans (hp2_gt x hx2).subset)
          · exact Or.inr ((hmax y hya).trans (hp2_gt x hx2).subset)
          · exact hp2_cmp x hx2 y hy2
        have htet_u : ∀ z ∈ p.1 ∪ α ∪ p.2, z ⊆ tetFinset t := by
          intro z hz; simp only [Finset.mem_union] at hz
          rcases hz with (hz1 | hza) | hz2
          · exact ((hp1_lt z hz1).subset.trans hmin_le_max).trans hσ_tet
          · exact (hmax z hza).trans hσ_tet
          · exact hp2_tet z hz2
        have hinter_u : (p.1 ∪ α ∪ p.2) ∩ I₀ = α := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(hz1 | hza) | hz2, hzI⟩
            · exact False.elim ((Finset.mem_sdiff.mp (hb1_sub hz1)).2 hzI)
            · exact hza
            · exact False.elim ((Finset.mem_sdiff.mp (hb2_sub hz2)).2 hzI)
          · intro hza; exact ⟨Or.inl (Or.inr hza), hα_sub hza⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hunion_sub, hne_u, hcmp_u, t, ht, htet_u⟩, ?_⟩, hinter_u⟩
        rwa [hinter_u]
      · exact hLeftInv
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hp1_pow, hp1_lt, _⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2_pow, hp2_gt, _, _⟩ := Finset.mem_filter.mp hp2
        have hb1_sub : p.1 ⊆ combSimplices K \ I₀ := Finset.mem_powerset.mp hp1_pow
        have hb2_sub : p.2 ⊆ combSimplices K \ I₀ := Finset.mem_powerset.mp hp2_pow
        have hsdiff_eq : (p.1 ∪ α ∪ p.2) \ I₀ = p.1 ∪ p.2 := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨(hz1 | hza) | hz2, hznotI⟩
            · exact Or.inl hz1
            · exact False.elim (hznotI (hα_sub hza))
            · exact Or.inr hz2
          · rintro (hz1 | hz2)
            · exact ⟨Or.inl (Or.inl hz1), (Finset.mem_sdiff.mp (hb1_sub hz1)).2⟩
            · exact ⟨Or.inr hz2, (Finset.mem_sdiff.mp (hb2_sub hz2)).2⟩
        refine Prod.ext ?_ ?_
        · ext z; simp only [hsdiff_eq, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hz1 | hz2, hlt⟩
            · exact hz1
            · exact False.elim (lt_irrefl σ_min ((hmin_le_max.trans_ssubset (hp2_gt z hz2)).trans hlt))
          · intro hz1; exact ⟨Or.inl hz1, hp1_lt z hz1⟩
        · ext z; simp only [hsdiff_eq, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hz1 | hz2, hgt⟩
            · exact False.elim (lt_irrefl σ_max ((hgt.trans (hp1_lt z hz1)).trans_le hmin_le_max))
            · exact hz2
          · intro hz2; exact ⟨Or.inr hz2, hp2_gt z hz2⟩
      · intro γ hγ; dsimp only; rw [hLeftInv γ hγ]
    rw [hFibEq]
    have hProdSum : ∑ p ∈ P_low ×ˢ Q_up, (-1 : ℤ) ^ (p.1 ∪ α ∪ p.2).card =
        (-1 : ℤ) ^ α.card * ((∑ β₁ ∈ P_low, (-1 : ℤ) ^ β₁.card) *
          (∑ β₂ ∈ Q_up, (-1 : ℤ) ^ β₂.card)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun β₁ hβ₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β₂ hβ₂ => ?_
      obtain ⟨hb1_pow, hb1_lt, _⟩ := Finset.mem_filter.mp hβ₁
      obtain ⟨hb2_pow, hb2_gt, _, _⟩ := Finset.mem_filter.mp hβ₂
      have hb1_sub : β₁ ⊆ combSimplices K \ I₀ := Finset.mem_powerset.mp hb1_pow
      have hb2_sub : β₂ ⊆ combSimplices K \ I₀ := Finset.mem_powerset.mp hb2_pow
      have hdisj1a : Disjoint β₁ α := Finset.disjoint_left.mpr fun z hz1 hza =>
        (Finset.mem_sdiff.mp (hb1_sub hz1)).2 (hα_sub hza)
      have hdisj12 : Disjoint (β₁ ∪ α) β₂ := Finset.disjoint_left.mpr fun z hz1a hz2 => by
        rcases Finset.mem_union.mp hz1a with hz1 | hza
        · exact lt_irrefl σ_min ((hmin_le_max.trans_ssubset (hb2_gt z hz2)).trans (hb1_lt z hz1))
        · exact (Finset.mem_sdiff.mp (hb2_sub hz2)).2 (hα_sub hza)
      rw [Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hdisj1a]
      rw [pow_add, pow_add]; ring
    rw [hProdSum, hUpper σ_max (hα_sub hσ_max), mul_zero, mul_zero]
  
  have hInt : ∑ α ∈ sje_sdIntChains K.n tris_D, (-1 : ℤ) ^ α.card = -1 := by
    clear M _cyc_D hValid hFaces _hWalk hTetCard4 h1 hUpper hJoin
    obtain ⟨hNe, hNodup, hCard3, hEdge12, hVertLk, _, _, _, hEuler⟩ := hDisk
    let propChains : Finset (Fin K.n) → Finset (Finset (Finset (Fin K.n))) := fun σ =>
      ((σ.powerset.filter (fun a => a.Nonempty ∧ a ⊂ σ)).powerset).filter
        (fun γ' => ∀ a ∈ γ', ∀ b ∈ γ', a ⊆ b ∨ b ⊆ a)
    have hPropCard1 : ∀ σ : Finset (Fin K.n), σ.card = 1 →
        ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card = 1 := by
      intro σ hc1
      have hEmpty : σ.powerset.filter (fun a => a.Nonempty ∧ a ⊂ σ) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
        rintro ⟨_, hne, hss⟩
        have h1 : 1 ≤ a.card := Finset.one_le_card.mpr hne
        have h2 : a.card < σ.card := Finset.card_lt_card hss
        omega
      have hPC : propChains σ = {∅} := by
        dsimp only [propChains]
        rw [hEmpty]
        ext γ'
        simp only [Finset.mem_filter, Finset.powerset_empty, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp⟩⟩
      rw [hPC, Finset.sum_singleton, Finset.card_empty, pow_zero]
    have hPropCard2 : ∀ σ : Finset (Fin K.n), σ.card = 2 →
        ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card = -1 := by
      intro σ hc2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
      have hSub2 : ({u, v} : Finset (Fin K.n)).powerset.filter (fun a => a.Nonempty ∧ a ⊂ {u, v}) =
          {{u}, {v}} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hne, hss⟩
          have hc_lt : a.card < 2 := by
            simpa [Finset.card_pair huv] using Finset.card_lt_card hss
          have hc_ge : 1 ≤ a.card := Finset.one_le_card.mpr hne
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : a.card = 1)
          have hx : x ∈ ({u, v} : Finset (Fin K.n)) := hsub (Finset.mem_singleton_self x)
          rcases Finset.mem_insert.mp hx with rfl | hxv
          · exact Or.inl rfl
          · rw [Finset.mem_singleton.mp hxv]; exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨by intro x hx; simp_all, Finset.singleton_nonempty u, ssubset_iff_subset_ne.mpr ⟨by intro x hx; simp_all, ?_⟩⟩
            intro hEq
            have : v ∈ ({u} : Finset (Fin K.n)) := hEq ▸ by simp
            exact huv (Finset.mem_singleton.mp this).symm
          · refine ⟨by intro x hx; simp_all, Finset.singleton_nonempty v, ssubset_iff_subset_ne.mpr ⟨by intro x hx; simp_all, ?_⟩⟩
            intro hEq
            have : u ∈ ({v} : Finset (Fin K.n)) := hEq ▸ by simp
            exact huv (Finset.mem_singleton.mp this)
      have hsu_ne_sv : ({u} : Finset (Fin K.n)) ≠ {v} := fun h =>
        huv (Finset.singleton_injective h)
      have hPC : propChains {u, v} = {∅, {{u}}, {{v}}} := by
        dsimp only [propChains]
        rw [hSub2]
        ext γ'
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hcmp⟩
          by_cases hu_mem : ({u} : Finset (Fin K.n)) ∈ γ' <;> by_cases hv_mem : ({v} : Finset (Fin K.n)) ∈ γ'
          · exfalso
            rcases hcmp {u} hu_mem {v} hv_mem with h1 | h2
            · exact huv (Finset.mem_singleton.mp (h1 (Finset.mem_singleton_self u)))
            · exact huv (Finset.mem_singleton.mp (h2 (Finset.mem_singleton_self v))).symm
          · right; left
            ext x; constructor
            · intro hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
              · exact Finset.mem_singleton_self _
              · rw [Finset.mem_singleton.mp hx'] at hx; exact absurd hx hv_mem
            · intro hx; rw [Finset.mem_singleton.mp hx]; exact hu_mem
          · right; right
            ext x; constructor
            · intro hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
              · exact absurd hx hu_mem
              · exact hx'
            · intro hx; rw [Finset.mem_singleton.mp hx]; exact hv_mem
          · left
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx
            rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
            · exact hu_mem hx
            · rw [Finset.mem_singleton.mp hx'] at hx; exact hv_mem hx
        · rintro (rfl | rfl | rfl)
          · exact ⟨Finset.empty_subset _, by simp⟩
          · exact ⟨by intro x hx; rw [Finset.mem_singleton.mp hx]; simp,
              by intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; left; rfl⟩
          · exact ⟨by intro x hx; rw [Finset.mem_singleton.mp hx]; simp,
              by intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; left; rfl⟩
      have hne1 : (∅ : Finset (Finset (Fin K.n))) ∉ ({{{u}}, {{v}}} : Finset (Finset (Finset (Fin K.n)))) := by
        simp
      have hne2 : ({{u}} : Finset (Finset (Fin K.n))) ≠ {{v}} := fun h =>
        hsu_ne_sv (Finset.singleton_injective h)
      rw [hPC, Finset.sum_insert hne1, Finset.sum_pair hne2]
      simp
    have hInsertFib : ∀ (U : Finset (Finset (Fin K.n))) (F : Finset (Finset (Finset (Fin K.n)))),
        (∀ γ ∈ F, γ.Nonempty ∧ γ ⊆ U ∧ ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a) →
        ∀ σ ∈ U,
          (∀ γ' ∈ propChains σ, insert σ γ' ∈ F) →
          (∀ a ∈ U, a ⊂ σ → a ∈ σ.powerset.filter (fun x => x.Nonempty ∧ x ⊂ σ)) →
          ∑ γ ∈ F with γ.biUnion id = σ, (-1 : ℤ) ^ γ.card =
            - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card := by
      intro U F hF σ hσ hInsMem hSubU
      have hBij : ∑ γ ∈ F with γ.biUnion id = σ, (-1 : ℤ) ^ γ.card =
          ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ (insert σ γ').card := by
        refine Finset.sum_bij'
          (fun γ _ => γ.erase σ)
          (fun γ' _ => insert σ γ')
          ?_ ?_ ?_ ?_ ?_
        · intro γ hγ
          obtain ⟨hγF, hγmax⟩ := Finset.mem_filter.mp hγ
          obtain ⟨hγne, hγU, hγcmp⟩ := hF γ hγF
          obtain ⟨_, hall⟩ := hChainMax hγne hγcmp
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · intro a ha
            obtain ⟨hane, haγ⟩ := Finset.mem_erase.mp ha
            have ha_sub : a ⊆ σ := hγmax ▸ hall a haγ
            exact hSubU a (hγU haγ) (ssubset_of_subset_of_ne ha_sub hane)
          · intro a ha b hb
            exact hγcmp a (Finset.erase_subset _ _ ha) b (Finset.erase_subset _ _ hb)
        · intro γ' hγ'
          obtain ⟨hγ'pow, _⟩ := Finset.mem_filter.mp hγ'
          have hγ'sub := Finset.mem_powerset.mp hγ'pow
          refine Finset.mem_filter.mpr ⟨hInsMem γ' hγ', ?_⟩
          refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr ?_)
            (Finset.subset_biUnion_of_mem id (Finset.mem_insert_self σ γ'))
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Finset.Subset.rfl
          · exact (Finset.mem_filter.mp (hγ'sub ha')).2.2.subset
        · intro γ hγ
          obtain ⟨hγF, hγmax⟩ := Finset.mem_filter.mp hγ
          obtain ⟨hγne, _, hγcmp⟩ := hF γ hγF
          have hσ_mem : σ ∈ γ := hγmax ▸ (hChainMax hγne hγcmp).1
          exact Finset.insert_erase hσ_mem
        · intro γ' hγ'
          obtain ⟨hγ'pow, _⟩ := Finset.mem_filter.mp hγ'
          have hnot : σ ∉ γ' := fun h =>
            lt_irrefl σ (Finset.mem_filter.mp (Finset.mem_powerset.mp hγ'pow h)).2.2
          exact Finset.erase_insert hnot
        · intro γ hγ
          obtain ⟨hγF, hγmax⟩ := Finset.mem_filter.mp hγ
          obtain ⟨hγne, _, hγcmp⟩ := hF γ hγF
          have hσ_mem : σ ∈ γ := hγmax ▸ (hChainMax hγne hγcmp).1
          rw [Finset.insert_erase hσ_mem]
      rw [hBij, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ' hγ' => ?_
      obtain ⟨hγ'pow, _⟩ := Finset.mem_filter.mp hγ'
      have hnot : σ ∉ γ' := fun h =>
        lt_irrefl σ (Finset.mem_filter.mp (Finset.mem_powerset.mp hγ'pow h)).2.2
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    have hPropCard3 : ∀ σ : Finset (Fin K.n), σ.card = 3 →
        ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card = 1 := by
      intro σ hc3
      let S₃ := σ.powerset.filter (fun a => a.Nonempty ∧ a ⊂ σ)
      let P_ne := (propChains σ).filter (fun γ' => γ'.Nonempty)
      have hEmptyEq : (propChains σ).filter (fun γ' => ¬ γ'.Nonempty) = {∅} := by
        ext γ'
        simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by subst h; simp [propChains], h⟩⟩
      rw [← Finset.sum_filter_add_sum_filter_not (propChains σ) (fun γ' => γ'.Nonempty)]
      change ∑ x ∈ P_ne, (-1 : ℤ) ^ x.card + _ = 1
      rw [hEmptyEq, Finset.sum_singleton, Finset.card_empty, pow_zero]
      have hMaps3 : ∀ γ' ∈ P_ne, γ'.biUnion id ∈ S₃ := by
        intro γ' hγ'
        obtain ⟨hγ'pc, hγ'ne⟩ := Finset.mem_filter.mp hγ'
        obtain ⟨hγ'pow, hγ'cmp⟩ := Finset.mem_filter.mp hγ'pc
        exact Finset.mem_powerset.mp hγ'pow (hChainMax hγ'ne hγ'cmp).1
      have hPneZero : ∑ γ' ∈ P_ne, (-1 : ℤ) ^ γ'.card = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to hMaps3]
        have hFib3 : ∀ τ ∈ S₃, ∑ γ' ∈ P_ne with γ'.biUnion id = τ, (-1 : ℤ) ^ γ'.card =
            - ∑ δ ∈ propChains τ, (-1 : ℤ) ^ δ.card := by
          intro τ hτ
          refine hInsertFib S₃ P_ne ?_ τ hτ ?_ ?_
          · intro γ hγ
            obtain ⟨hγpc, hγne⟩ := Finset.mem_filter.mp hγ
            obtain ⟨hγpow, hγcmp⟩ := Finset.mem_filter.mp hγpc
            exact ⟨hγne, Finset.mem_powerset.mp hγpow, hγcmp⟩
          · intro δ hδ
            obtain ⟨hδpow, hδcmp⟩ := Finset.mem_filter.mp hδ
            have hδsub := Finset.mem_powerset.mp hδpow
            have hτ_ss : τ ⊂ σ := (Finset.mem_filter.mp hτ).2.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
              Finset.insert_nonempty _ _⟩
            · intro a ha
              rcases Finset.mem_insert.mp ha with rfl | haδ
              · exact hτ
              · obtain ⟨_, hane, haτ⟩ := Finset.mem_filter.mp (hδsub haδ)
                exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (haτ.subset.trans hτ_ss.subset),
                  hane, haτ.trans hτ_ss⟩
            · intro a ha b hb
              rcases Finset.mem_insert.mp ha with rfl | haδ <;>
                rcases Finset.mem_insert.mp hb with rfl | hbδ
              · left; rfl
              · right; exact (Finset.mem_filter.mp (hδsub hbδ)).2.2.subset
              · left; exact (Finset.mem_filter.mp (hδsub haδ)).2.2.subset
              · exact hδcmp a haδ b hbδ
          · intro a ha haτ
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr haτ.subset,
              (Finset.mem_filter.mp ha).2.1, haτ⟩
        have hSumS3 : ∑ τ ∈ S₃, ∑ γ' ∈ P_ne with γ'.biUnion id = τ, (-1 : ℤ) ^ γ'.card =
            ∑ τ ∈ S₃, - ∑ δ ∈ propChains τ, (-1 : ℤ) ^ δ.card :=
          Finset.sum_congr rfl hFib3
        rw [hSumS3]
        have hS3_split : S₃.filter (fun τ => ¬ τ.card = 1) = σ.powersetCard 2 := by
          ext τ
          simp only [S₃, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hsub, hne, hss⟩, hne1⟩
            have h1 : 1 ≤ τ.card := Finset.one_le_card.mpr hne
            have h2 : τ.card < 3 := hc3 ▸ Finset.card_lt_card hss
            exact ⟨hsub, by omega⟩
          · rintro ⟨hsub, hc2⟩
            refine ⟨⟨hsub, Finset.one_le_card.mp (by omega), ssubset_of_subset_of_ne hsub ?_⟩, by omega⟩
            intro hEq; rw [hEq] at hc2; omega
        have hS3_1 : S₃.filter (fun τ => τ.card = 1) = σ.powersetCard 1 := by
          ext τ
          simp only [S₃, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hsub, _⟩, hc1⟩; exact ⟨hsub, hc1⟩
          · rintro ⟨hsub, hc1⟩
            refine ⟨⟨hsub, Finset.one_le_card.mp (by omega), ssubset_of_subset_of_ne hsub ?_⟩, hc1⟩
            intro hEq; rw [hEq] at hc1; omega
        rw [← Finset.sum_filter_add_sum_filter_not S₃ (fun τ => τ.card = 1), hS3_1, hS3_split]
        have h1_s3 : ∑ τ ∈ σ.powersetCard 1, - ∑ δ ∈ propChains τ, (-1 : ℤ) ^ δ.card = -3 := by
          calc ∑ τ ∈ σ.powersetCard 1, - ∑ δ ∈ propChains τ, (-1 : ℤ) ^ δ.card
              = ∑ _τ ∈ σ.powersetCard 1, (-1 : ℤ) :=
                Finset.sum_congr rfl fun τ hτ => by rw [hPropCard1 τ (Finset.mem_powersetCard.mp hτ).2]
            _ = ((σ.powersetCard 1).card : ℤ) * (-1) := by simp
            _ = -3 := by rw [Finset.card_powersetCard, hc3]; norm_num
        have h2_s3 : ∑ τ ∈ σ.powersetCard 2, - ∑ δ ∈ propChains τ, (-1 : ℤ) ^ δ.card = 3 := by
          calc ∑ τ ∈ σ.powersetCard 2, - ∑ δ ∈ propChains τ, (-1 : ℤ) ^ δ.card
              = ∑ _τ ∈ σ.powersetCard 2, (1 : ℤ) :=
                Finset.sum_congr rfl fun τ hτ => by
                  rw [hPropCard2 τ (Finset.mem_powersetCard.mp hτ).2]; ring
            _ = ((σ.powersetCard 2).card : ℤ) := by simp
            _ = 3 := by rw [Finset.card_powersetCard, hc3]; norm_num
        linarith
      linarith
    
    let D := sdDiskVerts K.n tris_D
    let C := sdBdryVerts K.n tris_D
    let I₀ := sdIntVerts K.n tris_D
    let F_D := D.powerset.filter (fun γ => γ.Nonempty ∧ ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a)
    have hMapsFD : ∀ γ ∈ F_D, γ.biUnion id ∈ D := by
      intro γ hγ
      obtain ⟨hpow, hne, hcmp⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_powerset.mp hpow (hChainMax hne hcmp).1
    have hTotalFD : ∑ γ ∈ F_D, (-1 : ℤ) ^ γ.card = -1 := by
      rw [← Finset.sum_fiberwise_of_maps_to hMapsFD]
      have hFibFD : ∀ σ ∈ D, ∑ γ ∈ F_D with γ.biUnion id = σ, (-1 : ℤ) ^ γ.card =
          - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card := by
        intro σ hσ
        obtain ⟨_, _, f₀, hf₀, hσf₀⟩ := Finset.mem_filter.mp hσ
        refine hInsertFib D F_D ?_ σ hσ ?_ ?_
        · intro γ hγ
          obtain ⟨hpow, hne, hcmp⟩ := Finset.mem_filter.mp hγ
          exact ⟨hne, Finset.mem_powerset.mp hpow, hcmp⟩
        · intro γ' hγ'
          obtain ⟨hγ'pow, hγ'cmp⟩ := Finset.mem_filter.mp hγ'
          have hγ'sub := Finset.mem_powerset.mp hγ'pow
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.insert_nonempty _ _, ?_⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact hσ
            · obtain ⟨_, hane, haσ⟩ := Finset.mem_filter.mp (hγ'sub ha')
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hane, f₀, hf₀, haσ.subset.trans hσf₀⟩
          · intro a ha b hb
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
              rcases Finset.mem_insert.mp hb with rfl | hb'
            · left; rfl
            · right; exact (Finset.mem_filter.mp (hγ'sub hb')).2.2.subset
            · left; exact (Finset.mem_filter.mp (hγ'sub ha')).2.2.subset
            · exact hγ'cmp a ha' b hb'
        · intro a ha haσ
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr haσ.subset,
            (Finset.mem_filter.mp ha).2.1, haσ⟩
      rw [Finset.sum_congr rfl hFibFD]
      have hD_cards : ∀ σ ∈ D, σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by
        intro σ hσ
        obtain ⟨_, hne, f, hf, hsub⟩ := Finset.mem_filter.mp hσ
        have h1_c : 1 ≤ σ.card := Finset.one_le_card.mpr hne
        have h3_c : σ.card ≤ 3 := (Finset.card_le_card hsub).trans_eq (hCard3 f hf)
        omega
      let D₁ := D.filter (fun σ => σ.card = 1)
      let D₂ := D.filter (fun σ => σ.card = 2)
      let D₃ := D.filter (fun σ => σ.card = 3)
      have hD_not1 : D.filter (fun σ => ¬ σ.card = 1) = D₂ ∪ D₃ := by
        ext σ; simp only [D₂, D₃, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hσ, hne1⟩
          rcases hD_cards σ hσ with h1_c | h2_c | h3_c
          · exact absurd h1_c hne1
          · exact Or.inl ⟨hσ, h2_c⟩
          · exact Or.inr ⟨hσ, h3_c⟩
        · rintro (⟨hσ, h2_c⟩ | ⟨hσ, h3_c⟩) <;> exact ⟨hσ, by omega⟩
      have hDisj23 : Disjoint D₂ D₃ := Finset.disjoint_left.mpr fun σ h2_c h3_c => by
        have hc2 := (Finset.mem_filter.mp h2_c).2
        have hc3 := (Finset.mem_filter.mp h3_c).2
        omega
      rw [← Finset.sum_filter_add_sum_filter_not D (fun σ => σ.card = 1)]
      change ∑ σ ∈ D₁, _ + _ = -1
      rw [hD_not1, Finset.sum_union hDisj23]
      have hD1_card : D₁.card = (surf2Verts K.n tris_D).card := by
        have hEq : D₁ = (surf2Verts K.n tris_D).image (fun v => ({v} : Finset (Fin K.n))) := by
          ext σ
          simp only [D₁, D, sdDiskVerts, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨_, f, hf, hsub⟩, hc1⟩
            obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
            exact ⟨v, ⟨f, hf, hsub (Finset.mem_singleton_self v)⟩, rfl⟩
          · rintro ⟨v, ⟨f, hf, hvf⟩, rfl⟩
            exact ⟨⟨Finset.singleton_nonempty v, f, hf, Finset.singleton_subset_iff.mpr hvf⟩,
              Finset.card_singleton v⟩
        rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
      have hD2_eq : D₂ = surf2Edges K.n tris_D := by
        ext σ
        simp only [D₂, D, sdDiskVerts, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, f, hf, hsub⟩, hc2⟩; exact ⟨hc2, f, hf, hsub⟩
        · rintro ⟨hc2, f, hf, hsub⟩; exact ⟨⟨Finset.one_le_card.mp (by omega), f, hf, hsub⟩, hc2⟩
      have hD3_eq : D₃ = tris_D.toFinset := by
        ext σ
        simp only [D₃, D, sdDiskVerts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨⟨_, f, hf, hsub⟩, hc3⟩
          have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hCard3 f hf])
          rwa [hEq]
        · intro hσ
          exact ⟨⟨Finset.one_le_card.mp (by rw [hCard3 σ hσ]; omega), σ, hσ, Finset.Subset.rfl⟩, hCard3 σ hσ⟩
      have hSum1 : ∑ σ ∈ D₁, - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card = -((surf2Verts K.n tris_D).card : ℤ) := by
        calc ∑ σ ∈ D₁, - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card
            = ∑ _σ ∈ D₁, (-1 : ℤ) :=
              Finset.sum_congr rfl fun σ hσ => by rw [hPropCard1 σ (Finset.mem_filter.mp hσ).2]
          _ = -((D₁.card : ℤ)) := by simp
          _ = -((surf2Verts K.n tris_D).card : ℤ) := by rw [hD1_card]
      have hSum2 : ∑ σ ∈ D₂, - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card = ((surf2Edges K.n tris_D).card : ℤ) := by
        calc ∑ σ ∈ D₂, - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card
            = ∑ _σ ∈ D₂, (1 : ℤ) :=
              Finset.sum_congr rfl fun σ hσ => by rw [hPropCard2 σ (Finset.mem_filter.mp hσ).2]; ring
          _ = (D₂.card : ℤ) := by simp
          _ = ((surf2Edges K.n tris_D).card : ℤ) := by rw [hD2_eq]
      have hSum3 : ∑ σ ∈ D₃, - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card = -(tris_D.length : ℤ) := by
        calc ∑ σ ∈ D₃, - ∑ γ' ∈ propChains σ, (-1 : ℤ) ^ γ'.card
            = ∑ _σ ∈ D₃, (-1 : ℤ) :=
              Finset.sum_congr rfl fun σ hσ => by rw [hPropCard3 σ (Finset.mem_filter.mp hσ).2]
          _ = -(D₃.card : ℤ) := by simp
          _ = -(tris_D.length : ℤ) := by rw [hD3_eq, List.toFinset_card_of_nodup hNodup]
      linarith
    
    have hC_sub_D : C ⊆ D := by
      intro σ hσ
      obtain ⟨_, hne, e, he, hσe⟩ := Finset.mem_filter.mp hσ
      obtain ⟨_, _, f, hf, hef⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, f, hf, hσe.trans hef⟩
    have hC_down : ∀ {a c : Finset (Fin K.n)}, a.Nonempty → a ⊆ c → c ∈ C → a ∈ C := by
      intro a c hne hac hc
      obtain ⟨_, _, e, he, hce⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, e, he, hac.trans hce⟩
    have hIntEq : F_D.filter (fun γ => ¬ (γ ∩ C).Nonempty) = sje_sdIntChains K.n tris_D := by
      ext γ
      simp only [F_D, sje_sdIntChains, I₀, sdIntVerts, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsubD, hne, hcmp⟩, hdisj⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hdisj
        refine ⟨?_, hne, hcmp⟩
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨hsubD ha, fun haC => ?_⟩
        have : a ∈ (∅ : Finset (Finset (Fin K.n))) := hdisj ▸ Finset.mem_inter.mpr ⟨ha, haC⟩
        exact Finset.notMem_empty a this
      · rintro ⟨hsubI, hne, hcmp⟩
        refine ⟨⟨hsubI.trans Finset.sdiff_subset, hne, hcmp⟩, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty]
        ext a
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨haγ, haC⟩
        exact (Finset.mem_sdiff.mp (hsubI haγ)).2 haC
    let F_bdry := F_D.filter (fun γ => (γ ∩ C).Nonempty)
    let F_C := C.powerset.filter (fun α => α.Nonempty ∧ ∀ a ∈ α, ∀ b ∈ α, a ⊆ b ∨ b ⊆ a)
    let Q_D : Finset (Fin K.n) → Finset (Finset (Finset (Fin K.n))) := fun c =>
      I₀.powerset.filter (fun β => (∀ b ∈ β, c ⊂ b) ∧ ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x)
    have hQD_zero : ∀ c ∈ C, ∑ β ∈ Q_D c, (-1 : ℤ) ^ β.card = 0 := by
      intro c hc
      obtain ⟨_, hc_ne, e₀, he₀, hce₀⟩ := Finset.mem_filter.mp hc
      have he₀_card : e₀.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀).1).2.1
      have hc_le2 : c.card ≤ 2 := (Finset.card_le_card hce₀).trans_eq he₀_card
      have hc_ge1 : 1 ≤ c.card := Finset.one_le_card.mpr hc_ne
      have hTriInI₀ : ∀ f ∈ tris_D, f ∈ I₀ := by
        intro f hf
        have hf3 : f.card = 3 := hCard3 f hf
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.one_le_card.mp (by omega), f, hf, Finset.Subset.rfl⟩, ?_⟩
        intro hfC
        obtain ⟨_, _, e, he, hfe⟩ := Finset.mem_filter.mp hfC
        have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have : f.card ≤ e.card := Finset.card_le_card hfe
        omega
      rcases (by omega : c.card = 2 ∨ c.card = 1) with hc2 | hc1
      · have hc_eq_e₀ : c = e₀ := Finset.eq_of_subset_of_card_le hce₀ (by omega)
        rw [← hc_eq_e₀] at he₀
        have hlen1 : (tris_D.filter (fun f => decide (c ⊆ f))).length = 1 :=
          (Finset.mem_filter.mp he₀).2
        obtain ⟨f₀, hf₀_list⟩ : ∃ f₀, tris_D.filter (fun f => decide (c ⊆ f)) = [f₀] :=
          List.length_eq_one_iff.mp hlen1
        have hf₀_mem_filt : f₀ ∈ tris_D.filter (fun f => decide (c ⊆ f)) := by
          rw [hf₀_list]; exact List.mem_singleton_self f₀
        obtain ⟨hf₀_mem, hcf₀_dec⟩ := List.mem_filter.mp hf₀_mem_filt
        have hcf₀ : c ⊆ f₀ := of_decide_eq_true hcf₀_dec
        have hf₀_card : f₀.card = 3 := hCard3 f₀ hf₀_mem
        have hcf₀_ss : c ⊂ f₀ := ssubset_of_subset_of_ne hcf₀ (by intro h; rw [h] at hc2; omega)
        have hOnlyF₀ : ∀ b ∈ I₀, c ⊂ b → b = f₀ := by
          intro b hb hcb
          obtain ⟨_, _, f, hf, hbf⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1
          have hb_gt2 : 2 < b.card := hc2 ▸ Finset.card_lt_card hcb
          have hb_le3 : b.card ≤ 3 := (Finset.card_le_card hbf).trans_eq (hCard3 f hf)
          have hbf_eq : b = f := Finset.eq_of_subset_of_card_le hbf (by rw [hCard3 f hf]; omega)
          subst hbf_eq
          have hf_in : b ∈ tris_D.filter (fun f => decide (c ⊆ f)) :=
            List.mem_filter.mpr ⟨hf, decide_eq_true hcb.subset⟩
          rw [hf₀_list] at hf_in
          exact List.mem_singleton.mp hf_in
        have hQEq : Q_D c = {∅, {f₀}} := by
          ext β
          simp only [Q_D, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hsub, hss, _⟩
            by_cases hne : β.Nonempty
            · right
              ext b; simp only [Finset.mem_singleton]
              constructor
              · intro hb; exact hOnlyF₀ b (hsub hb) (hss b hb)
              · rintro rfl
                obtain ⟨x, hx⟩ := hne
                rwa [← hOnlyF₀ x (hsub hx) (hss x hx)]
            · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
          · rintro (rfl | rfl)
            · exact ⟨Finset.empty_subset _, by simp, by simp⟩
            · refine ⟨Finset.singleton_subset_iff.mpr (hTriInI₀ f₀ hf₀_mem), ?_, ?_⟩
              · intro b hb; rw [Finset.mem_singleton.mp hb]; exact hcf₀_ss
              · intro x hx y hy; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; left; rfl
        have hne_ef : (∅ : Finset (Finset (Fin K.n))) ≠ {f₀} := by simp
        rw [hQEq, Finset.sum_pair hne_ef]
        simp
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        have hve₀ : v ∈ e₀ := hce₀ (Finset.mem_singleton_self v)
        obtain ⟨_, _, f_v0, hf_v0, he₀f_v0⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp he₀).1
        have hv_surf : v ∈ surf2Verts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_v0, hf_v0, he₀f_v0 hve₀⟩
        have hv_bdry : ∃ e ∈ surf2BdryEdges K.n tris_D, v ∈ e := ⟨e₀, he₀, hve₀⟩
        let lkEdges := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        obtain ⟨_, hBdryLk, _⟩ := hVertLk v hv_surf
        obtain ⟨hDeg1_v, hDeg12_v⟩ := hBdryLk hv_bdry
        have hLkNodup : lkEdges.Nodup := by
          refine (hNodup.filter _).map_on ?_
          intro f₁ hf₁ f₂ hf₂ hEq
          have hv1 : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
          have hv2 : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
          calc f₁ = insert v (f₁ \ {v}) := by ext x; by_cases h : x = v <;> simp [h, hv1]
            _ = insert v (f₂ \ {v}) := by rw [hEq]
            _ = f₂ := by ext x; by_cases h : x = v <;> simp [h, hv2]
        have hLkSub : ∀ s ∈ lkEdges, s.card = 2 ∧ s ⊆ lkVerts := by
          intro s hs
          obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs
          obtain ⟨hf_mem, hvf_dec⟩ := List.mem_filter.mp hf_filt
          have hvf : v ∈ f := of_decide_eq_true hvf_dec
          have hs_card : (f \ {v}).card = 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvf),
              hCard3 f hf_mem, Finset.card_singleton]
          refine ⟨hs_card, fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs, hu⟩⟩
        obtain ⟨hd_ge1, hV_card, hV2_card⟩ := hHandshake lkVerts lkEdges hLkNodup hLkSub hDeg1_v hDeg12_v
        let d_v := lkEdges.length
        let V₂ := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)
        have hVuLen : ∀ u ∈ lkVerts, u ≠ v ∧
            (tris_D.filter (fun f => decide (({v, u} : Finset (Fin K.n)) ⊆ f))).length =
              (lkEdges.filter (fun s => decide (u ∈ s))).length := by
          intro u hu
          obtain ⟨_, s₀, hs₀, hus₀⟩ := Finset.mem_filter.mp hu
          obtain ⟨f₀, _, rfl⟩ := List.mem_map.mp hs₀
          have huv : u ≠ v := by simp at hus₀; exact hus₀.2
          refine ⟨huv, ?_⟩
          dsimp only [lkEdges]
          rw [List.filter_map, List.length_map, List.filter_filter]
          congr 1
          refine List.filter_congr fun f _ => ?_
          by_cases hvf : v ∈ f <;> by_cases huf : u ∈ f <;>
            simp [Finset.insert_subset_iff, hvf, huf, huv]
        let E_int := V₂.image (fun u => ({v, u} : Finset (Fin K.n)))
        let F_v := (tris_D.filter (fun f => decide (v ∈ f))).toFinset
        have hFv_card : F_v.card = d_v := by
          rw [List.toFinset_card_of_nodup (hNodup.filter _)]
          dsimp only [d_v, lkEdges]
          rw [List.length_map]
        have hEint_card : E_int.card = d_v - 1 := by
          dsimp only [E_int]
          rw [Finset.card_image_of_injOn]
          · exact hV2_card
          · intro u₁ hu₁ u₂ hu₂ hEq
            dsimp only at hEq
            have h1_u : u₁ ≠ v := (hVuLen u₁ (Finset.mem_filter.mp hu₁).1).1
            have h2_u : u₂ ≠ v := (hVuLen u₂ (Finset.mem_filter.mp hu₂).1).1
            have : u₁ ∈ ({v, u₂} : Finset (Fin K.n)) :=
              hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
            rcases Finset.mem_insert.mp this with rfl | h
            · exact absurd rfl h1_u
            · exact Finset.mem_singleton.mp h
        have hElemI₀ : ∀ b : Finset (Fin K.n), (b ∈ I₀ ∧ ({v} : Finset (Fin K.n)) ⊂ b) ↔
            (b ∈ E_int ∨ b ∈ F_v) := by
          intro b
          constructor
          · rintro ⟨hbI, hvb⟩
            obtain ⟨hbD, hbNotC⟩ := Finset.mem_sdiff.mp hbI
            obtain ⟨_, _, f, hf, hbf⟩ := Finset.mem_filter.mp hbD
            have hb_gt1 : 1 < b.card := by simpa using Finset.card_lt_card hvb
            have hb_le3 : b.card ≤ 3 := (Finset.card_le_card hbf).trans_eq (hCard3 f hf)
            have hvb_mem : v ∈ b := hvb.subset (Finset.mem_singleton_self v)
            rcases (by omega : b.card = 2 ∨ b.card = 3) with hb2 | hb3
            · left
              have hbs_card : (b \ {v}).card = 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvb_mem),
                  hb2, Finset.card_singleton]
              obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hbs_card
              have hu_mem_s : u ∈ b \ {v} := hu_eq ▸ Finset.mem_singleton_self u
              have huv : u ≠ v := by simp at hu_mem_s; exact hu_mem_s.2
              have hb_vu : b = {v, u} := by
                ext x; constructor
                · intro hx
                  by_cases hxv : x = v
                  · subst hxv; simp
                  · have : x ∈ b \ {v} := Finset.mem_sdiff.mpr ⟨hx, by simp [hxv]⟩
                    rw [hu_eq] at this; simp [Finset.mem_singleton.mp this]
                · intro hx
                  rcases Finset.mem_insert.mp hx with rfl | hxu
                  · exact hvb_mem
                  · rw [Finset.mem_singleton.mp hxu]; exact (Finset.mem_sdiff.mp hu_mem_s).1
              have hu_lk : u ∈ lkVerts := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, ?_, ?_⟩
                · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (hbf hvb_mem)⟩, rfl⟩
                · exact Finset.mem_sdiff.mpr ⟨hbf (Finset.mem_sdiff.mp hu_mem_s).1, by simp [huv]⟩
              have hdeg_not1 : (lkEdges.filter (fun s => decide (u ∈ s))).length ≠ 1 := by
                intro h1_d
                rw [← (hVuLen u hu_lk).2, ← hb_vu] at h1_d
                have hb_bdry : b ∈ surf2BdryEdges K.n tris_D :=
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2, f, hf, hbf⟩, h1_d⟩
                exact hbNotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.one_le_card.mp (by omega), b, hb_bdry, Finset.Subset.rfl⟩)
              have hu_V2 : u ∈ V₂ := by
                refine Finset.mem_filter.mpr ⟨hu_lk, ?_⟩
                rcases hDeg12_v u hu_lk with h1_d | h2_d
                · exact absurd h1_d hdeg_not1
                · exact h2_d
              exact Finset.mem_image.mpr ⟨u, hu_V2, hb_vu.symm⟩
            · right
              have hbf_eq : b = f := Finset.eq_of_subset_of_card_le hbf (by rw [hCard3 f hf]; omega)
              subst hbf_eq
              exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hf, decide_eq_true hvb_mem⟩)
          · rintro (hbE | hbF)
            · obtain ⟨u, huV2, rfl⟩ := Finset.mem_image.mp hbE
              obtain ⟨hu_lk, hdeg2⟩ := Finset.mem_filter.mp huV2
              have huv : u ≠ v := (hVuLen u hu_lk).1
              obtain ⟨_, s₀, hs₀, hus₀⟩ := Finset.mem_filter.mp hu_lk
              obtain ⟨f₀, hf₀_filt, rfl⟩ := List.mem_map.mp hs₀
              obtain ⟨hf₀, hvf₀_dec⟩ := List.mem_filter.mp hf₀_filt
              have hvu_sub : ({v, u} : Finset (Fin K.n)) ⊆ f₀ := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxu
                · exact of_decide_eq_true hvf₀_dec
                · rw [Finset.mem_singleton.mp hxu]; exact (Finset.mem_sdiff.mp hus₀).1
              have hvu_card : ({v, u} : Finset (Fin K.n)).card = 2 := Finset.card_pair huv.symm
              refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.one_le_card.mp (by omega), f₀, hf₀, hvu_sub⟩, ?_⟩,
                ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}))
                  (fun h => huv (Finset.mem_singleton.mp
                    (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))))⟩
              intro hvuC
              obtain ⟨_, _, e, he, hvue⟩ := Finset.mem_filter.mp hvuC
              have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
              have hvu_eq_e : ({v, u} : Finset (Fin K.n)) = e :=
                Finset.eq_of_subset_of_card_le hvue (by omega)
              rw [← hvu_eq_e] at he
              have hlen1 := (Finset.mem_filter.mp he).2
              rw [(hVuLen u hu_lk).2] at hlen1
              omega
            · obtain ⟨hf_mem, hvf_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp hbF)
              have hvf : v ∈ b := of_decide_eq_true hvf_dec
              refine ⟨hTriInI₀ b hf_mem, ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr hvf) ?_⟩
              intro hEq
              have : b.card = 1 := hEq ▸ Finset.card_singleton v
              rw [hCard3 b hf_mem] at this; omega
        have hQD_card_le2 : ∀ β ∈ Q_D {v}, β.card ≤ 2 := by
          intro β hβ
          obtain ⟨hsub, hss, hcmp⟩ := Finset.mem_filter.mp hβ
          have hSub23 : β.image Finset.card ⊆ {2, 3} := by
            intro k hk
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
            rcases (hElemI₀ b).mp ⟨Finset.mem_powerset.mp hsub hb, hss b hb⟩ with hbE | hbF
            · obtain ⟨u, huV2, rfl⟩ := Finset.mem_image.mp hbE
              have huv := (hVuLen u (Finset.mem_filter.mp huV2).1).1
              rw [Finset.card_pair huv.symm]; simp
            · rw [hCard3 b (List.mem_filter.mp (List.mem_toFinset.mp hbF)).1]; simp
          have hInjCard : Set.InjOn Finset.card (β : Set (Finset (Fin K.n))) := by
            intro x hx y hy hEq
            rcases hcmp x hx y hy with h1_c | h2_c
            · exact Finset.eq_of_subset_of_card_le h1_c (le_of_eq hEq.symm)
            · exact (Finset.eq_of_subset_of_card_le h2_c (le_of_eq hEq)).symm
          calc β.card = (β.image Finset.card).card := (Finset.card_image_of_injOn hInjCard).symm
            _ ≤ ({2, 3} : Finset ℕ).card := Finset.card_le_card hSub23
            _ = 2 := by decide
        let Q₀ := (Q_D {v}).filter (fun β => β.card = 0)
        let Q₁ := (Q_D {v}).filter (fun β => β.card = 1)
        let Q₂ := (Q_D {v}).filter (fun β => β.card = 2)
        have hQ_not0 : (Q_D {v}).filter (fun β => ¬ β.card = 0) = Q₁ ∪ Q₂ := by
          ext β; simp only [Q₁, Q₂, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hβ, hne0⟩
            have hle2 := hQD_card_le2 β hβ
            rcases (by omega : β.card = 1 ∨ β.card = 2) with h1_c | h2_c
            · exact Or.inl ⟨hβ, h1_c⟩
            · exact Or.inr ⟨hβ, h2_c⟩
          · rintro (⟨hβ, h1_c⟩ | ⟨hβ, h2_c⟩) <;> exact ⟨hβ, by omega⟩
        have hDisjQ12 : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun β h1_c h2_c => by
          have hc1 := (Finset.mem_filter.mp h1_c).2
          have hc2 := (Finset.mem_filter.mp h2_c).2
          omega
        rw [← Finset.sum_filter_add_sum_filter_not (Q_D {v}) (fun β => β.card = 0)]
        change ∑ β ∈ Q₀, _ + _ = 0
        rw [hQ_not0, Finset.sum_union hDisjQ12]
        have hQ0_eq : Q₀ = {∅} := by
          ext β; simp only [Q₀, Q_D, Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨by subst h; simp, h⟩⟩
        have hDisjEF : Disjoint E_int F_v := Finset.disjoint_left.mpr fun b hbE hbF => by
          obtain ⟨u, huV2, rfl⟩ := Finset.mem_image.mp hbE
          have huv := (hVuLen u (Finset.mem_filter.mp huV2).1).1
          have hc2 : ({v, u} : Finset (Fin K.n)).card = 2 := Finset.card_pair huv.symm
          have hc3 : ({v, u} : Finset (Fin K.n)).card = 3 :=
            hCard3 _ (List.mem_filter.mp (List.mem_toFinset.mp hbF)).1
          omega
        have hQ1_card : Q₁.card = (d_v - 1) + d_v := by
          have hEq1 : Q₁ = (E_int ∪ F_v).image (fun b => ({b} : Finset (Finset (Fin K.n)))) := by
            ext β
            simp only [Q₁, Q_D, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_union]
            constructor
            · rintro ⟨⟨hsub, hss, _⟩, hc1⟩
              obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc1
              exact ⟨b, (hElemI₀ b).mp ⟨hsub (Finset.mem_singleton_self b),
                hss b (Finset.mem_singleton_self b)⟩, rfl⟩
            · rintro ⟨b, hbEF, rfl⟩
              obtain ⟨hbI, hvb⟩ := (hElemI₀ b).mpr hbEF
              refine ⟨⟨Finset.singleton_subset_iff.mpr hbI,
                fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hvb,
                fun x hx y hy => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; left; rfl⟩,
                Finset.card_singleton b⟩
          rw [hEq1, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
            Finset.card_union_of_disjoint hDisjEF, hEint_card, hFv_card]
        let P₂_pairs := (E_int ×ˢ F_v).filter (fun p => p.1 ⊆ p.2)
        have hP2_card : P₂_pairs.card = 2 * (d_v - 1) := by
          have hSumPairs : P₂_pairs.card = ∑ e ∈ E_int, (F_v.filter (fun f => e ⊆ f)).card := by
            dsimp only [P₂_pairs]
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
          rw [hSumPairs]
          have hEach2 : ∀ e ∈ E_int, (F_v.filter (fun f => e ⊆ f)).card = 2 := by
            intro e he
            obtain ⟨u, huV2, rfl⟩ := Finset.mem_image.mp he
            obtain ⟨hu_lk, hdeg2⟩ := Finset.mem_filter.mp huV2
            have hSetEq : F_v.filter (fun f => ({v, u} : Finset (Fin K.n)) ⊆ f) =
                (tris_D.filter (fun f => decide (({v, u} : Finset (Fin K.n)) ⊆ f))).toFinset := by
              ext f
              simp only [F_v, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
              exact ⟨fun h => ⟨h.1.1, h.2⟩,
                fun h => ⟨⟨h.1, h.2 (Finset.mem_insert_self v {u})⟩, h.2⟩⟩
            rw [hSetEq, List.toFinset_card_of_nodup (hNodup.filter _), (hVuLen u hu_lk).2, hdeg2]
          rw [Finset.sum_congr rfl hEach2, Finset.sum_const, smul_eq_mul, hEint_card, mul_comm]
        have hQ2_card : Q₂.card = 2 * (d_v - 1) := by
          have hEq2 : Q₂ = P₂_pairs.image (fun p => ({p.1, p.2} : Finset (Finset (Fin K.n)))) := by
            ext β
            simp only [Q₂, Q_D, P₂_pairs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
              Finset.mem_product, Prod.exists]
            constructor
            · rintro ⟨⟨hsub, hss, hcmp⟩, hc2⟩
              obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
              have hx_mem : x ∈ E_int ∨ x ∈ F_v :=
                (hElemI₀ x).mp ⟨hsub (by simp), hss x (by simp)⟩
              have hy_mem : y ∈ E_int ∨ y ∈ F_v :=
                (hElemI₀ y).mp ⟨hsub (by simp), hss y (by simp)⟩
              have hCardE : ∀ e ∈ E_int, e.card = 2 := fun e he => by
                obtain ⟨u, huV2, rfl⟩ := Finset.mem_image.mp he
                exact Finset.card_pair (hVuLen u (Finset.mem_filter.mp huV2).1).1.symm
              have hCardF : ∀ f ∈ F_v, f.card = 3 := fun f hf =>
                hCard3 f (List.mem_filter.mp (List.mem_toFinset.mp hf)).1
              have hxy_cmp : x ⊆ y ∨ y ⊆ x := hcmp x (by simp) y (by simp)
              rcases hx_mem with hxE | hxF <;> rcases hy_mem with hyE | hyF
              · exfalso
                rcases hxy_cmp with h1_c | h2_c
                · exact hxy (Finset.eq_of_subset_of_card_le h1_c (by rw [hCardE x hxE, hCardE y hyE]))
                · exact hxy (Finset.eq_of_subset_of_card_le h2_c (by rw [hCardE x hxE, hCardE y hyE])).symm
              · rcases hxy_cmp with h1_c | h2_c
                · exact ⟨x, y, ⟨⟨hxE, hyF⟩, h1_c⟩, rfl⟩
                · exfalso
                  have := Finset.card_le_card h2_c
                  rw [hCardE x hxE, hCardF y hyF] at this; omega
              · rcases hxy_cmp with h1_c | h2_c
                · exfalso
                  have := Finset.card_le_card h1_c
                  rw [hCardF x hxF, hCardE y hyE] at this; omega
                · exact ⟨y, x, ⟨⟨hyE, hxF⟩, h2_c⟩, Finset.pair_comm y x⟩
              · exfalso
                rcases hxy_cmp with h1_c | h2_c
                · exact hxy (Finset.eq_of_subset_of_card_le h1_c (by rw [hCardF x hxF, hCardF y hyF]))
                · exact hxy (Finset.eq_of_subset_of_card_le h2_c (by rw [hCardF x hxF, hCardF y hyF])).symm
            · rintro ⟨e, f, ⟨⟨heE, hfF⟩, hef⟩, rfl⟩
              obtain ⟨heI, hve⟩ := (hElemI₀ e).mpr (Or.inl heE)
              obtain ⟨hfI, hvf⟩ := (hElemI₀ f).mpr (Or.inr hfF)
              have he2 : e.card = 2 := by
                obtain ⟨u, huV2, rfl⟩ := Finset.mem_image.mp heE
                exact Finset.card_pair (hVuLen u (Finset.mem_filter.mp huV2).1).1.symm
              have hf3 : f.card = 3 := hCard3 f (List.mem_filter.mp (List.mem_toFinset.mp hfF)).1
              have hef_ne : e ≠ f := fun h => by rw [h] at he2; omega
              refine ⟨⟨?_, ?_, ?_⟩, Finset.card_pair hef_ne⟩
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzf
                · exact heI
                · rw [Finset.mem_singleton.mp hzf]; exact hfI
              · intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzf
                · exact hve
                · rw [Finset.mem_singleton.mp hzf]; exact hvf
              · intro x hx y hy
                rcases Finset.mem_insert.mp hx with rfl | hxf <;>
                  rcases Finset.mem_insert.mp hy with rfl | hyf
                · left; rfl
                · rw [Finset.mem_singleton.mp hyf]; exact Or.inl hef
                · rw [Finset.mem_singleton.mp hxf]; exact Or.inr hef
                · rw [Finset.mem_singleton.mp hxf, Finset.mem_singleton.mp hyf]; left; rfl
          rw [hEq2, Finset.card_image_of_injOn, hP2_card]
          intro p₁ hp₁ p₂ hp₂ hEq
          dsimp only at hEq
          obtain ⟨hp1_prod, _⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨he1, hf1⟩ := Finset.mem_product.mp hp1_prod
          obtain ⟨hp2_prod, _⟩ := Finset.mem_filter.mp hp₂
          obtain ⟨he2, hf2⟩ := Finset.mem_product.mp hp2_prod
          have hc_e1 : p₁.1.card = 2 := by
            obtain ⟨u, huV2, hu_eq⟩ := Finset.mem_image.mp he1
            rw [← hu_eq]
            exact Finset.card_pair (hVuLen u (Finset.mem_filter.mp huV2).1).1.symm
          have hc_f1 : p₁.2.card = 3 := hCard3 p₁.2 (List.mem_filter.mp (List.mem_toFinset.mp hf1)).1
          have hc_e2 : p₂.1.card = 2 := by
            obtain ⟨u, huV2, hu_eq⟩ := Finset.mem_image.mp he2
            rw [← hu_eq]
            exact Finset.card_pair (hVuLen u (Finset.mem_filter.mp huV2).1).1.symm
          have hc_f2 : p₂.2.card = 3 := hCard3 p₂.2 (List.mem_filter.mp (List.mem_toFinset.mp hf2)).1
          have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Finset (Fin K.n))) :=
            hEq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
          have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Finset (Fin K.n))) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
          refine Prod.ext ?_ ?_
          · rcases Finset.mem_insert.mp hmem1 with h | h
            · exact h
            · exfalso; rw [Finset.mem_singleton.mp h] at hc_e1; omega
          · rcases Finset.mem_insert.mp hmem2 with h | h
            · exfalso; rw [h] at hc_f1; omega
            · exact Finset.mem_singleton.mp h
        have hSumQ0 : ∑ β ∈ Q₀, (-1 : ℤ) ^ β.card = 1 := by
          rw [hQ0_eq, Finset.sum_singleton, Finset.card_empty, pow_zero]
        have hSumQ1 : ∑ β ∈ Q₁, (-1 : ℤ) ^ β.card = -((Q₁.card : ℤ)) := by
          calc ∑ β ∈ Q₁, (-1 : ℤ) ^ β.card
              = ∑ _β ∈ Q₁, (-1 : ℤ) :=
                Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.mp hβ).2]; norm_num
            _ = -((Q₁.card : ℤ)) := by simp
        have hSumQ2 : ∑ β ∈ Q₂, (-1 : ℤ) ^ β.card = (Q₂.card : ℤ) := by
          calc ∑ β ∈ Q₂, (-1 : ℤ) ^ β.card
              = ∑ _β ∈ Q₂, (1 : ℤ) :=
                Finset.sum_congr rfl fun β hβ => by rw [(Finset.mem_filter.mp hβ).2]; norm_num
            _ = (Q₂.card : ℤ) := by simp
        rw [hSumQ0, hSumQ1, hSumQ2, hQ1_card, hQ2_card]
        omega
    have hMapsFB : ∀ γ ∈ F_bdry, γ ∩ C ∈ F_C := by
      intro γ hγ
      obtain ⟨hγD, hγne⟩ := Finset.mem_filter.mp hγ
      obtain ⟨_, _, hγcmp⟩ := Finset.mem_filter.mp hγD
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hγne, ?_⟩
      intro a ha b hb
      exact hγcmp a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
    have hBdryZero : ∑ γ ∈ F_bdry, (-1 : ℤ) ^ γ.card = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to hMapsFB]
      refine Finset.sum_eq_zero fun α_C hα_C => ?_
      obtain ⟨hαC_pow, hαC_ne, hαC_cmp⟩ := Finset.mem_filter.mp hα_C
      have hαC_sub : α_C ⊆ C := Finset.mem_powerset.mp hαC_pow
      let c_max := α_C.biUnion id
      obtain ⟨hc_max_mem, hc_max_ge⟩ := hChainMax hαC_ne hαC_cmp
      have hc_max_C : c_max ∈ C := hαC_sub hc_max_mem
      have hLeftFB : ∀ γ ∈ F_bdry.filter (fun γ => γ ∩ C = α_C), α_C ∪ (γ \ C) = γ := by
        intro γ hγ
        obtain ⟨_, hγ_inter⟩ := Finset.mem_filter.mp hγ
        rw [← hγ_inter]
        ext x; by_cases hx : x ∈ C <;> simp [hx]
      have hFibFB : ∑ γ ∈ F_bdry with γ ∩ C = α_C, (-1 : ℤ) ^ γ.card =
          ∑ β ∈ Q_D c_max, (-1 : ℤ) ^ (α_C ∪ β).card := by
        refine Finset.sum_bij'
          (fun γ _ => γ \ C)
          (fun β _ => α_C ∪ β)
          ?_ ?_ ?_ ?_ ?_
        · intro γ hγ
          obtain ⟨hγ_fb, hγ_inter⟩ := Finset.mem_filter.mp hγ
          obtain ⟨hγD, _⟩ := Finset.mem_filter.mp hγ_fb
          obtain ⟨hγ_pow, _, hγ_cmp⟩ := Finset.mem_filter.mp hγD
          have hγ_subD : γ ⊆ D := Finset.mem_powerset.mp hγ_pow
          have hc_max_γ : c_max ∈ γ := by
            have : c_max ∈ γ ∩ C := by rwa [hγ_inter]
            exact (Finset.mem_inter.mp this).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff hγ_subD Finset.Subset.rfl), ?_, ?_⟩
          · intro b hb
            obtain ⟨hbγ, hbNotC⟩ := Finset.mem_sdiff.mp hb
            have hb_ne : b.Nonempty := (Finset.mem_filter.mp (hγ_subD hbγ)).2.1
            rcases hγ_cmp c_max hc_max_γ b hbγ with h1_c | h2_c
            · exact ssubset_of_subset_of_ne h1_c (by rintro rfl; exact hbNotC hc_max_C)
            · exact False.elim (hbNotC (hC_down hb_ne h2_c hc_max_C))
          · intro x hx y hy
            exact hγ_cmp x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
        · intro β hβ
          obtain ⟨hβ_pow, hβ_gt, hβ_cmp⟩ := Finset.mem_filter.mp hβ
          have hβ_subI : β ⊆ I₀ := Finset.mem_powerset.mp hβ_pow
          have hunion_subD : α_C ∪ β ⊆ D := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxa | hxb
            · exact hC_sub_D (hαC_sub hxa)
            · exact (Finset.mem_sdiff.mp (hβ_subI hxb)).1
          have hne_u : (α_C ∪ β).Nonempty := hαC_ne.mono Finset.subset_union_left
          have hcmp_u : ∀ x ∈ α_C ∪ β, ∀ y ∈ α_C ∪ β, x ⊆ y ∨ y ⊆ x := by
            intro x hx y hy
            rcases Finset.mem_union.mp hx with hxa | hxb <;>
              rcases Finset.mem_union.mp hy with hya | hyb
            · exact hαC_cmp x hxa y hya
            · exact Or.inl ((hc_max_ge x hxa).trans (hβ_gt y hyb).subset)
            · exact Or.inr ((hc_max_ge y hya).trans (hβ_gt x hxb).subset)
            · exact hβ_cmp x hxb y hyb
          have hinter_u : (α_C ∪ β) ∩ C = α_C := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxa | hxb, hxC⟩
              · exact hxa
              · exact False.elim ((Finset.mem_sdiff.mp (hβ_subI hxb)).2 hxC)
            · intro hxa; exact ⟨Or.inl hxa, hαC_sub hxa⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hunion_subD, hne_u, hcmp_u⟩, ?_⟩, hinter_u⟩
          rwa [hinter_u]
        · exact hLeftFB
        · intro β hβ
          obtain ⟨hβ_pow, _, _⟩ := Finset.mem_filter.mp hβ
          have hβ_subI : β ⊆ I₀ := Finset.mem_powerset.mp hβ_pow
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxa | hxb, hxNotC⟩
            · exact False.elim (hxNotC (hαC_sub hxa))
            · exact hxb
          · intro hxb
            exact ⟨Or.inr hxb, (Finset.mem_sdiff.mp (hβ_subI hxb)).2⟩
        · intro γ hγ
          rw [hLeftFB γ hγ]
      rw [hFibFB]
      have hFactor : ∑ β ∈ Q_D c_max, (-1 : ℤ) ^ (α_C ∪ β).card =
          (-1 : ℤ) ^ α_C.card * ∑ β ∈ Q_D c_max, (-1 : ℤ) ^ β.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hβ_subI : β ⊆ I₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hβ).1
        have hdisj : Disjoint α_C β := Finset.disjoint_left.mpr fun x hxa hxb =>
          (Finset.mem_sdiff.mp (hβ_subI hxb)).2 (hαC_sub hxa)
        rw [Finset.card_union_of_disjoint hdisj, pow_add]
      rw [hFactor, hQD_zero c_max hc_max_C, mul_zero]
    have hSplitFD : ∑ γ ∈ F_D, (-1 : ℤ) ^ γ.card =
        (∑ γ ∈ F_bdry, (-1 : ℤ) ^ γ.card) +
        (∑ α ∈ sje_sdIntChains K.n tris_D, (-1 : ℤ) ^ α.card) := by
      rw [← hIntEq]
      exact (Finset.sum_filter_add_sum_filter_not F_D (fun γ => (γ ∩ C).Nonempty) _).symm
    linarith [hTotalFD, hBdryZero, hSplitFD]
  linarith [h1, hJoin, hInt]

