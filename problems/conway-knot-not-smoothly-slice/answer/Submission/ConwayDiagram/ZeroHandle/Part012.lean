import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_slice_join_euler_characteristic : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base) (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
      IsValidZHLoopMan3 M_carr M_bdry K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsBdryCycleWalk2 K.n tris_D cyc_D →
      let K_c := zhSliceMan K
      let N_S := sliceN K_c tris_D
      let tris_S := sliceTris K_c tris_D
      ((surf2Verts N_S tris_S).card : ℤ) - ((surf2Edges N_S tris_S).card : ℤ) +
        (tris_S.length : ℤ) = 1 :=
by
  intro N_base M_carr M_bdry K tris_D _cyc_D hVal hFaces hDisk _hWalk K_c N_S tris_S
  obtain ⟨I₀, hI₀_def⟩ : ∃ S, S = sdIntVerts K.n tris_D := ⟨_, rfl⟩
  have hBdryDown : ∀ {x y : Finset (Fin K.n)},
      x.Nonempty → x ⊆ y → y ∈ sdBdryVerts K.n tris_D → x ∈ sdBdryVerts K.n tris_D := by
    intro x y hx_ne hxy hy
    rcases (Finset.mem_filter.mp hy).2.2 with ⟨e, he, hye⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne, e, he, hxy.trans hye⟩
  have hI₀_convex : ∀ {x y z : Finset (Fin K.n)},
      x ∈ I₀ → z ∈ I₀ → x ⊆ y → y ⊆ z → y ∈ I₀ := by
    intro x y z hx hz hxy hyz
    rw [hI₀_def] at hx hz ⊢
    rcases Finset.mem_sdiff.mp hx with ⟨hx_d, hx_nb⟩
    rcases Finset.mem_sdiff.mp hz with ⟨hz_d, _⟩
    have hx_ne : x.Nonempty := (Finset.mem_filter.mp hx_d).2.1
    rcases (Finset.mem_filter.mp hz_d).2.2 with ⟨f, hf, hzf⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne.mono hxy, f, hf, hyz.trans hzf⟩, ?_⟩
    intro hy_b
    exact hx_nb (hBdryDown hx_ne hxy hy_b)
  have hBdryHasTet : ∀ f : Finset (Fin K.n), K.isBdryFace f → ∃ t ∈ K.tets, f ⊆ tetFinset t := by
    intro f hf
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hf.2
    have hmem : t ∈ K.tets.filter (fun t => decide (f ⊆ tetFinset t)) := by
      rw [ht]; exact List.mem_singleton_self _
    rcases List.mem_filter.mp hmem with ⟨ht_k, hsub_b⟩
    exact ⟨t, ht_k, of_decide_eq_true hsub_b⟩
  have hI₀_comb : ∀ a ∈ I₀, a ∈ combSimplices K_c ∧ a.card ≤ 3 := by
    intro a ha
    rw [hI₀_def] at ha
    rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2 with ⟨ha_ne, f, hf, haf⟩
    have hfb := hFaces f hf
    obtain ⟨t, ht, hft⟩ := hBdryHasTet f hfb
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne, t, ht, haf.trans hft⟩,
      hfb.1 ▸ Finset.card_le_card haf⟩
  
  have hMaxChain : ∀ (γ : Finset (Finset (Fin K.n))),
      γ.Nonempty → (∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a) →
      γ.biUnion id ∈ γ ∧ ∀ a ∈ γ, a ⊆ γ.biUnion id := by
    intro γ hne hcmp
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image γ Finset.card hne
    have hsub_m : ∀ a ∈ γ, a ⊆ m := by
      intro a ha
      rcases hcmp a ha m hm_mem with ham | hma
      · exact ham
      · exact (Finset.eq_of_subset_of_card_le hma (hm_max a ha)).symm.subset
    have hEq : γ.biUnion id = m := by
      ext x
      simp only [Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨a, ha, hx⟩ => hsub_m a ha hx, fun hx => ⟨m, hm_mem, hx⟩⟩
    rw [hEq]
    exact ⟨hm_mem, hsub_m⟩
  
  have hChainSumByMax : ∀ (S : Finset (Finset (Fin K.n))),
      ∑ γ ∈ S.powerset.filter (fun γ => γ.Nonempty ∧ ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a),
        (-1 : ℤ) ^ γ.card =
      ∑ m ∈ S, - (∑ γ₀ ∈ (S.filter (· ⊂ m)).powerset.filter
        (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) := by
    intro S
    let neC := S.powerset.filter (fun γ => γ.Nonempty ∧ ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a)
    have hMaps : ∀ γ ∈ neC, γ.biUnion id ∈ S := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγ_pow, hγ_ne, hγ_cmp⟩
      exact (Finset.mem_powerset.mp hγ_pow) (hMaxChain γ hγ_ne hγ_cmp).1
    rw [← Finset.sum_fiberwise_of_maps_to hMaps]
    refine Finset.sum_congr rfl fun m hm => ?_
    let subC := (S.filter (· ⊂ m)).powerset.filter (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a)
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij' (fun γ₀ _ => insert m γ₀) (fun γ _ => γ.erase m) ?_ ?_ ?_ ?_ ?_
    · intro γ₀ hγ₀
      rcases Finset.mem_filter.mp hγ₀ with ⟨hγ₀_pow, hγ₀_cmp⟩
      have hγ₀_sub := Finset.mem_powerset.mp hγ₀_pow
      have hins_sub : insert m γ₀ ⊆ S := Finset.insert_subset_iff.mpr
        ⟨hm, fun a ha => (Finset.mem_filter.mp (hγ₀_sub ha)).1⟩
      have hins_cmp : ∀ a ∈ insert m γ₀, ∀ b ∈ insert m γ₀, a ⊆ b ∨ b ⊆ a := by
        intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | ha0
        · rcases Finset.mem_insert.mp hb with rfl | hb0
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inr (Finset.mem_filter.mp (hγ₀_sub hb0)).2.subset
        · rcases Finset.mem_insert.mp hb with rfl | hb0
          · exact Or.inl (Finset.mem_filter.mp (hγ₀_sub ha0)).2.subset
          · exact hγ₀_cmp a ha0 b hb0
      have hbi : (insert m γ₀).biUnion id = m := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq]
        constructor
        · rintro ⟨a, rfl | ha0, hx⟩
          · exact hx
          · exact (Finset.mem_filter.mp (hγ₀_sub ha0)).2.subset hx
        · intro hx; exact ⟨m, Or.inl rfl, hx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hins_sub, ⟨m, Finset.mem_insert_self m γ₀⟩, hins_cmp⟩, hbi⟩
    · intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγ_neC, hbi⟩
      rcases Finset.mem_filter.mp hγ_neC with ⟨hγ_pow, hγ_ne, hγ_cmp⟩
      have hγ_sub := Finset.mem_powerset.mp hγ_pow
      obtain ⟨_, hsub_bi⟩ := hMaxChain γ hγ_ne hγ_cmp
      rw [hbi] at hsub_bi
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha => ?_, fun a ha b hb =>
        hγ_cmp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
      rcases Finset.mem_erase.mp ha with ⟨hne_m, ha_γ⟩
      exact Finset.mem_filter.mpr ⟨hγ_sub ha_γ, Finset.ssubset_iff_subset_ne.mpr ⟨hsub_bi a ha_γ, hne_m⟩⟩
    · intro γ₀ hγ₀
      have hγ₀_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₀).1
      have hm_not : m ∉ γ₀ := fun hm0 => (Finset.mem_filter.mp (hγ₀_sub hm0)).2.ne rfl
      exact Finset.erase_insert hm_not
    · intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγ_neC, hbi⟩
      rcases Finset.mem_filter.mp hγ_neC with ⟨_, hγ_ne, hγ_cmp⟩
      have hm_in : m ∈ γ := hbi ▸ (hMaxChain γ hγ_ne hγ_cmp).1
      exact Finset.insert_erase hm_in
    · intro γ₀ hγ₀
      have hγ₀_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₀).1
      have hm_not : m ∉ γ₀ := fun hm0 => (Finset.mem_filter.mp (hγ₀_sub hm0)).2.ne rfl
      rw [Finset.card_insert_of_notMem hm_not, pow_succ, mul_neg_one]
  
  have hUniformChains : ∀ (T : Finset (Finset (Fin K.n))) (k : ℕ),
      (∀ x ∈ T, x.card = k) →
      ∑ γ ∈ T.powerset.filter (fun γ => ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a),
        (-1 : ℤ) ^ γ.card = 1 - (T.card : ℤ) := by
    intro T k hk
    let C_T := T.powerset.filter (fun γ => ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a)
    rw [← Finset.sum_filter_add_sum_filter_not C_T (fun γ => γ.Nonempty)]
    have hEmpty : C_T.filter (fun γ => ¬ γ.Nonempty) = {∅} := by
      ext γ
      simp only [C_T, Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
        Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
    have hSing : ∑ γ ∈ C_T.filter (fun γ => γ.Nonempty), (-1 : ℤ) ^ γ.card = -(T.card : ℤ) := by
      have hEqSum : ∑ _x ∈ T, (-1 : ℤ) = -(T.card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [← hEqSum]
      symm
      refine Finset.sum_bij' (fun x _ => ({x} : Finset _)) (fun γ _ => γ.biUnion id) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx), ?_⟩, Finset.singleton_nonempty x⟩
        intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact Or.inl Finset.Subset.rfl
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_C, hγ_ne⟩
        rcases Finset.mem_filter.mp hγ_C with ⟨hγ_pow, hγ_cmp⟩
        exact (Finset.mem_powerset.mp hγ_pow) (hMaxChain γ hγ_ne hγ_cmp).1
      · intro x _; simp
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_C, hγ_ne⟩
        rcases Finset.mem_filter.mp hγ_C with ⟨hγ_pow, hγ_cmp⟩
        have hγ_sub := Finset.mem_powerset.mp hγ_pow
        obtain ⟨hm_in, hm_sub⟩ := hMaxChain γ hγ_ne hγ_cmp
        ext a
        simp only [Finset.mem_singleton]
        refine ⟨fun ha_eq => ha_eq ▸ hm_in, fun ha => ?_⟩
        exact Finset.eq_of_subset_of_card_le (hm_sub a ha)
          (by rw [hk _ (hγ_sub hm_in), hk _ (hγ_sub ha)])
      · intro x _; simp
    rw [hSing, hEmpty, Finset.sum_singleton, Finset.card_empty, pow_zero]
    ring
  
  have hTwoLevelDeg2Chains : ∀ (U_lo U_hi : Finset (Finset (Fin K.n))) (k : ℕ),
      (∀ x ∈ U_lo, x.card = k) →
      (∀ y ∈ U_hi, y.card = k + 1) →
      (∀ x ∈ U_lo, (U_hi.filter (fun y => x ⊆ y)).card = 2) →
      ∑ γ ∈ (U_lo ∪ U_hi).powerset.filter (fun γ => ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a),
        (-1 : ℤ) ^ γ.card = 1 + (U_lo.card : ℤ) - (U_hi.card : ℤ) := by
    intro U_lo U_hi k hlo hhi hdeg2
    have hDisj : Disjoint U_lo U_hi := by
      rw [Finset.disjoint_left]
      intro z hz_lo hz_hi
      have := hlo z hz_lo; have := hhi z hz_hi; omega
    let C_all := (U_lo ∪ U_hi).powerset.filter (fun γ => ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a)
    rw [← Finset.sum_filter_add_sum_filter_not C_all (fun γ => (γ ∩ U_lo).Nonempty)]
    have hNoLo : C_all.filter (fun γ => ¬ (γ ∩ U_lo).Nonempty) =
        U_hi.powerset.filter (fun γ => ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a) := by
      ext γ
      simp only [C_all, Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨⟨hsub, hcmp⟩, hemp⟩
        refine ⟨fun z hz => ?_, hcmp⟩
        rcases Finset.mem_union.mp (hsub hz) with hz_lo | hz_hi
        · exact absurd (Finset.mem_inter.mpr ⟨hz, hz_lo⟩) (hemp ▸ Finset.notMem_empty z)
        · exact hz_hi
      · rintro ⟨hsub, hcmp⟩
        refine ⟨⟨hsub.trans Finset.subset_union_right, hcmp⟩, ?_⟩
        ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hz hz_lo
        exact Finset.disjoint_left.mp hDisj hz_lo (hsub hz)
    have hWithLo : ∑ γ ∈ C_all.filter (fun γ => (γ ∩ U_lo).Nonempty), (-1 : ℤ) ^ γ.card =
        (U_lo.card : ℤ) := by
      let C_lo := C_all.filter (fun γ => (γ ∩ U_lo).Nonempty)
      have hMaps : ∀ γ ∈ C_lo, (γ ∩ U_lo).biUnion id ∈ U_lo := by
        intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_C, hne⟩
        rcases Finset.mem_filter.mp hγ_C with ⟨_, hcmp⟩
        have hcmp_i : ∀ a ∈ γ ∩ U_lo, ∀ b ∈ γ ∩ U_lo, a ⊆ b ∨ b ⊆ a := fun a ha b hb =>
          hcmp a (Finset.mem_of_mem_inter_left ha) b (Finset.mem_of_mem_inter_left hb)
        exact Finset.mem_of_mem_inter_right (hMaxChain (γ ∩ U_lo) hne hcmp_i).1
      rw [← Finset.sum_fiberwise_of_maps_to hMaps]
      have hOne : ∀ x ∈ U_lo,
          ∑ γ ∈ C_lo.filter (fun γ => (γ ∩ U_lo).biUnion id = x), (-1 : ℤ) ^ γ.card = 1 := by
        intro x hx
        obtain ⟨y₁, y₂, hy_ne, hy_eq⟩ := Finset.card_eq_two.mp (hdeg2 x hx)
        have hy₁_mem : y₁ ∈ U_hi.filter (fun y => x ⊆ y) := hy_eq ▸ Finset.mem_insert_self y₁ {y₂}
        have hy₂_mem : y₂ ∈ U_hi.filter (fun y => x ⊆ y) :=
          hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
        obtain ⟨hy₁_hi, hxy₁⟩ := Finset.mem_filter.mp hy₁_mem
        obtain ⟨hy₂_hi, hxy₂⟩ := Finset.mem_filter.mp hy₂_mem
        have hxy₁_ne : x ≠ y₁ := fun h => by have := hlo x hx; have := hhi y₁ hy₁_hi; subst h; omega
        have hxy₂_ne : x ≠ y₂ := fun h => by have := hlo x hx; have := hhi y₂ hy₂_hi; subst h; omega
        have hFibEq : C_lo.filter (fun γ => (γ ∩ U_lo).biUnion id = x) =
            ({ {x}, {x, y₁}, {x, y₂} } : Finset (Finset (Finset (Fin K.n)))) := by
          ext γ
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hγ
            rcases Finset.mem_filter.mp hγ with ⟨hγ_Clo, hbi⟩
            rcases Finset.mem_filter.mp hγ_Clo with ⟨hγ_C, hne⟩
            rcases Finset.mem_filter.mp hγ_C with ⟨hγ_pow, hγ_cmp⟩
            have hγ_sub := Finset.mem_powerset.mp hγ_pow
            have hcmp_i : ∀ a ∈ γ ∩ U_lo, ∀ b ∈ γ ∩ U_lo, a ⊆ b ∨ b ⊆ a := fun a ha b hb =>
              hγ_cmp a (Finset.mem_of_mem_inter_left ha) b (Finset.mem_of_mem_inter_left hb)
            obtain ⟨hx_in_i, hx_sub_i⟩ := hMaxChain (γ ∩ U_lo) hne hcmp_i
            rw [hbi] at hx_in_i hx_sub_i
            have hx_in_γ : x ∈ γ := Finset.mem_of_mem_inter_left hx_in_i
            have hOnlyX : ∀ z ∈ γ, z ∈ U_lo → z = x := fun z hz hz_lo =>
              Finset.eq_of_subset_of_card_le (hx_sub_i z (Finset.mem_inter.mpr ⟨hz, hz_lo⟩))
                (by rw [hlo x hx, hlo z hz_lo])
            have hRemSub : γ.erase x ⊆ {y₁, y₂} := by
              intro z hz
              rcases Finset.mem_erase.mp hz with ⟨hz_ne_x, hz_γ⟩
              rcases Finset.mem_union.mp (hγ_sub hz_γ) with hz_lo | hz_hi
              · exact absurd (hOnlyX z hz_γ hz_lo) hz_ne_x
              · have hxz : x ⊆ z := by
                  rcases hγ_cmp x hx_in_γ z hz_γ with h1 | h2
                  · exact h1
                  · have := Finset.card_le_card h2
                    rw [hlo x hx, hhi z hz_hi] at this; omega
                rw [← hy_eq]
                exact Finset.mem_filter.mpr ⟨hz_hi, hxz⟩
            have hNotBoth : ¬ (y₁ ∈ γ.erase x ∧ y₂ ∈ γ.erase x) := by
              rintro ⟨h1, h2⟩
              rcases hγ_cmp y₁ (Finset.mem_of_mem_erase h1) y₂ (Finset.mem_of_mem_erase h2) with hsub | hsup
              · exact hy_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hhi y₁ hy₁_hi, hhi y₂ hy₂_hi]))
              · exact hy_ne (Finset.eq_of_subset_of_card_le hsup (by rw [hhi y₁ hy₁_hi, hhi y₂ hy₂_hi])).symm
            by_cases h1 : y₁ ∈ γ.erase x <;> by_cases h2 : y₂ ∈ γ.erase x
            · exact absurd ⟨h1, h2⟩ hNotBoth
            · right; left
              have hEqE : γ.erase x = {y₁} := by
                ext z; simp only [Finset.mem_singleton]
                exact ⟨fun hz => by
                  rcases Finset.mem_insert.mp (hRemSub hz) with rfl | hz2
                  · rfl
                  · exact absurd (Finset.mem_singleton.mp hz2 ▸ hz) h2,
                  fun hz => hz ▸ h1⟩
              rw [← Finset.insert_erase hx_in_γ, hEqE]
            · right; right
              have hEqE : γ.erase x = {y₂} := by
                ext z; simp only [Finset.mem_singleton]
                exact ⟨fun hz => by
                  rcases Finset.mem_insert.mp (hRemSub hz) with rfl | hz2
                  · exact absurd hz h1
                  · exact Finset.mem_singleton.mp hz2,
                  fun hz => hz ▸ h2⟩
              rw [← Finset.insert_erase hx_in_γ, hEqE]
            · left
              ext z; simp only [Finset.mem_singleton]
              refine ⟨fun hz => ?_, fun h => h ▸ hx_in_γ⟩
              by_cases hzx : z = x
              · exact hzx
              · rcases Finset.mem_insert.mp (hRemSub (Finset.mem_erase.mpr ⟨hzx, hz⟩)) with rfl | hz2
                · exact absurd (Finset.mem_erase.mpr ⟨hzx, hz⟩) h1
                · exact absurd (Finset.mem_singleton.mp hz2 ▸ Finset.mem_erase.mpr ⟨hzx, hz⟩) h2
          · have hCheckPair : ∀ y ∈ U_hi, x ⊆ y →
                ({x, y} : Finset _) ∈ C_lo.filter (fun γ => (γ ∩ U_lo).biUnion id = x) := by
              intro y hy_hi hxy
              have hsub_u : ({x, y} : Finset _) ⊆ U_lo ∪ U_hi := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hzy
                · exact Finset.mem_union_left _ hx
                · exact Finset.mem_union_right _ (Finset.mem_singleton.mp hzy ▸ hy_hi)
              have hcmp_xy : ∀ a ∈ ({x, y} : Finset _), ∀ b ∈ ({x, y} : Finset _), a ⊆ b ∨ b ⊆ a := by
                intro a ha b hb
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact Or.inl Finset.Subset.rfl
                · exact Or.inl hxy
                · exact Or.inr hxy
                · exact Or.inl Finset.Subset.rfl
              have hinter : ({x, y} : Finset _) ∩ U_lo = {x} := by
                ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hz_lo⟩
                  · rfl
                  · exact absurd hy_hi (Finset.disjoint_left.mp hDisj hz_lo)
                · rintro rfl; exact ⟨Or.inl rfl, hx⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr hsub_u, hcmp_xy⟩, ?_⟩, ?_⟩
              · rw [hinter]; exact Finset.singleton_nonempty x
              · rw [hinter]; simp
            rintro (rfl | rfl | rfl)
            · have hinter : ({x} : Finset _) ∩ U_lo = {x} := by
                ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hx⟩⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hx)),
                  fun a ha b hb => by
                    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
                    exact Or.inl Finset.Subset.rfl⟩,
                by rw [hinter]; exact Finset.singleton_nonempty x⟩, by rw [hinter]; simp⟩
            · exact hCheckPair y₁ hy₁_hi hxy₁
            · exact hCheckPair y₂ hy₂_hi hxy₂
        rw [hFibEq]
        have hne1 : ({x} : Finset _) ∉ ({ {x, y₁}, {x, y₂} } : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have := congr_arg Finset.card h
            rw [Finset.card_singleton, Finset.card_pair hxy₁_ne] at this; omega
          · have := congr_arg Finset.card h
            rw [Finset.card_singleton, Finset.card_pair hxy₂_ne] at this; omega
        have hne2 : ({x, y₁} : Finset _) ≠ {x, y₂} := by
          intro h
          have hy1_in : y₁ ∈ ({x, y₂} : Finset _) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
          rcases Finset.mem_insert.mp hy1_in with rfl | h12
          · exact hxy₁_ne rfl
          · exact hy_ne (Finset.mem_singleton.mp h12)
        rw [Finset.sum_insert hne1, Finset.sum_pair hne2,
          Finset.card_singleton, Finset.card_pair hxy₁_ne, Finset.card_pair hxy₂_ne]
        norm_num
      rw [Finset.sum_congr rfl hOne, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hWithLo, hNoLo, hUniformChains U_hi (k + 1) hhi]
    ring
  
  have hPathLink : ∀ (V : Finset (Fin K.n)) (L : List (Finset (Fin K.n))),
      L.Nodup →
      (∀ s ∈ L, s.card = 2 ∧ s ⊆ V) →
      (V.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 →
      (∀ u ∈ V, (L.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (L.filter (fun s => decide (u ∈ s))).length = 2) →
      (V.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 2)).card + 1 = L.length ∧
      V.card = L.length + 1 := by
    intro V L hNd hCardSub hDeg1 hDeg12
    let E := L.toFinset
    have hE_card : E.card = L.length := List.toFinset_card_of_nodup hNd
    have hDegEq : ∀ u : Fin K.n,
        (E.filter (fun s => u ∈ s)).card = (L.filter (fun s => decide (u ∈ s))).length := by
      intro u
      have hEqF : E.filter (fun s => u ∈ s) = (L.filter (fun s => decide (u ∈ s))).toFinset := by
        ext s; simp [E]
      rw [hEqF, List.toFinset_card_of_nodup (hNd.filter _)]
    let deg := fun u : Fin K.n => (L.filter (fun s => decide (u ∈ s))).length
    let V₁ := V.filter (fun u => deg u = 1)
    let V₂ := V.filter (fun u => deg u = 2)
    have hV₂_eq : V.filter (fun u => ¬ deg u = 1) = V₂ := by
      ext u; simp only [V₂, Finset.mem_filter]
      exact ⟨fun ⟨hu, hne1⟩ => ⟨hu, (hDeg12 u hu).resolve_left hne1⟩,
        fun ⟨hu, h2⟩ => ⟨hu, by omega⟩⟩
    have hV_sum : V₁.card + V₂.card = V.card := by
      rw [← hV₂_eq]; exact Finset.card_filter_add_card_filter_not _
    have hDbl1 : (∑ u ∈ V, ∑ s ∈ E, if u ∈ s then (1 : ℕ) else 0) = 2 + 2 * V₂.card := by
      have hInner : ∀ u ∈ V, (∑ s ∈ E, if u ∈ s then (1 : ℕ) else 0) = deg u := by
        intro u _; rw [← Finset.card_filter, hDegEq u]
      rw [Finset.sum_congr rfl hInner, ← Finset.sum_filter_add_sum_filter_not V (fun u => deg u = 1), hV₂_eq]
      have hS1 : ∑ u ∈ V₁, deg u = 2 := by
        have : ∑ u ∈ V₁, deg u = ∑ _u ∈ V₁, 1 :=
          Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        rw [this, Finset.sum_const, smul_eq_mul, mul_one, hDeg1]
      have hS2 : ∑ u ∈ V₂, deg u = 2 * V₂.card := by
        have : ∑ u ∈ V₂, deg u = ∑ _u ∈ V₂, 2 :=
          Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hS1, hS2]
    have hDbl2 : (∑ u ∈ V, ∑ s ∈ E, if u ∈ s then (1 : ℕ) else 0) = 2 * L.length := by
      rw [Finset.sum_comm]
      have hInnerS : ∀ s ∈ E, (∑ u ∈ V, if u ∈ s then (1 : ℕ) else 0) = 2 := by
        intro s hs
        have hs_L : s ∈ L := List.mem_toFinset.mp hs
        rw [← Finset.card_filter]
        have hEqS : V.filter (fun u => u ∈ s) = s := by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hu => ⟨(hCardSub s hs_L).2 hu, hu⟩⟩
        rw [hEqS, (hCardSub s hs_L).1]
      rw [Finset.sum_congr rfl hInnerS, Finset.sum_const, smul_eq_mul, mul_comm, hE_card]
    have hEq2 : 2 + 2 * V₂.card = 2 * L.length := hDbl1.symm.trans hDbl2
    have hV₁_2 : V₁.card = 2 := hDeg1
    dsimp only [V₁, V₂, deg] at hV_sum hEq2 hV₁_2
    omega

  
  have hTetNodup : (K.tets.map tetFinset).Nodup := hVal.2.1
  have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := hVal.2.2.1
  have hNodupMapSdiff : ∀ a : Finset (Fin K.n),
      ((K.tets.filter (fun t => decide (a ⊆ tetFinset t))).map (fun t => tetFinset t \ a)).Nodup := by
    intro a
    have hK_nd : K.tets.Nodup := List.Nodup.of_map tetFinset hTetNodup
    rw [List.nodup_map_iff_inj_on (hK_nd.filter _)]
    intro t₁ ht₁ t₂ ht₂ hEq
    have hsub1 : a ⊆ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
    have hsub2 : a ⊆ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
    have hTetEq : tetFinset t₁ = tetFinset t₂ := by
      have hU1 : a ∪ (tetFinset t₁ \ a) = tetFinset t₁ := Finset.union_sdiff_of_subset hsub1
      have hU2 : a ∪ (tetFinset t₂ \ a) = tetFinset t₂ := Finset.union_sdiff_of_subset hsub2
      rw [← hU1, ← hU2, hEq]
    exact (List.nodup_map_iff_inj_on hK_nd).mp hTetNodup t₁ (List.mem_filter.mp ht₁).1
      t₂ (List.mem_filter.mp ht₂).1 hTetEq
  have hUpper : ∀ σ ∈ sdIntVerts K.n tris_D,
      ∑ β ∈ sje_sdUpperChains3 K_c tris_D σ, (-1 : ℤ) ^ β.card = 0 := by
    intro σ hσ_in
    have hσ_I : σ ∈ I₀ := hI₀_def.symm ▸ hσ_in
    rcases Finset.mem_sdiff.mp hσ_in with ⟨hσ_D, hσ_nb⟩
    rcases (Finset.mem_filter.mp hσ_D).2 with ⟨hσ_ne, f₀, hf₀_D, hσ_f0⟩
    obtain ⟨t₀, ht₀_K, hf0_t0⟩ := hBdryHasTet f₀ (hFaces f₀ hf₀_D)
    have hσ_t0 : σ ⊆ tetFinset t₀ := hσ_f0.trans hf0_t0
    have hσ_ge1 : 1 ≤ σ.card := Finset.one_le_card.mpr hσ_ne
    have hσ_le3 : σ.card ≤ 3 := (hI₀_comb σ hσ_I).2
    have hUpwardI₀ : ∀ τ : Finset (Fin K.n), σ ⊆ τ → (τ ∈ I₀ ↔ ∃ f ∈ tris_D, τ ⊆ f) := by
      intro τ hστ
      rw [hI₀_def]
      constructor
      · intro hτ; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hτ).1).2.2
      · rintro ⟨f, hf, hτf⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hσ_ne.mono hστ, f, hf, hτf⟩,
          fun hτb => hσ_nb (hBdryDown hσ_ne hστ hτb)⟩
    let U := (combSimplices K_c \ I₀).filter (fun x => σ ⊂ x)
    have hUpperEq : sje_sdUpperChains3 K_c tris_D σ =
        U.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x) := by
      ext β
      change β ∈ sje_sdUpperChains3 K_c tris_D σ ↔
        β ∈ U.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x)
      simp only [sje_sdUpperChains3, U, Finset.mem_filter, Finset.mem_powerset]
      rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
      constructor
      · rintro ⟨hsub, hgt, hcmp, _⟩
        exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hsub hx, hgt x hx⟩, hcmp⟩
      · rintro ⟨hsub_U, hcmp⟩
        refine ⟨fun x hx => (Finset.mem_filter.mp (hsub_U hx)).1,
          fun x hx => (Finset.mem_filter.mp (hsub_U hx)).2, hcmp, ?_⟩
        by_cases hne : β.Nonempty
        · obtain ⟨hm_in, hm_sub⟩ := hMaxChain β hne hcmp
          rcases Finset.mem_filter.mp (hsub_U hm_in) with ⟨hm_sdiff, hσ_lt_m⟩
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm_sdiff).1).2.2 with ⟨t, ht, hmt⟩
          exact ⟨t, ht, hσ_lt_m.subset.trans hmt, fun x hx => (hm_sub x hx).trans hmt⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          exact ⟨t₀, ht₀_K, hσ_t0, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
    rw [hUpperEq]
    rcases (by omega : σ.card = 3 ∨ σ.card = 2 ∨ σ.card = 1) with hc3 | hc2 | hc1
    · 
      have hσ_eq_f0 : σ = f₀ := Finset.eq_of_subset_of_card_le hσ_f0 (by rw [hDisk.2.2.1 f₀ hf₀_D, hc3])
      have hσ_bdry : K.isBdryFace σ := hσ_eq_f0 ▸ hFaces f₀ hf₀_D
      obtain ⟨t_u, ht_u_eq⟩ := List.length_eq_one_iff.mp hσ_bdry.2
      have ht0_in_f : t₀ ∈ K.tets.filter (fun t => decide (σ ⊆ tetFinset t)) :=
        List.mem_filter.mpr ⟨ht₀_K, decide_eq_true hσ_t0⟩
      rw [ht_u_eq] at ht0_in_f
      have ht0_eq_tu : t₀ = t_u := List.mem_singleton.mp ht0_in_f
      have hU_eq : U = {tetFinset t₀} := by
        ext x; simp only [U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx_comb, _⟩, hσ_lt_x⟩
          rcases (Finset.mem_filter.mp hx_comb).2.2 with ⟨t, ht, hxt⟩
          have hgt3 : 3 < x.card := hc3 ▸ Finset.card_lt_card hσ_lt_x
          have hle4 : x.card ≤ 4 := (hTetCard4 t ht) ▸ Finset.card_le_card hxt
          have hx_eq_t : x = tetFinset t :=
            Finset.eq_of_subset_of_card_le hxt (by rw [hTetCard4 t ht]; omega)
          have ht_in_f : t ∈ K.tets.filter (fun t => decide (σ ⊆ tetFinset t)) :=
            List.mem_filter.mpr ⟨ht, decide_eq_true (hx_eq_t ▸ hσ_lt_x.subset)⟩
          rw [ht_u_eq] at ht_in_f
          rw [hx_eq_t, List.mem_singleton.mp ht_in_f, ht0_eq_tu]
        · rintro rfl
          have hc4 := hTetCard4 t₀ ht₀_K
          refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega),
            t₀, ht₀_K, Finset.Subset.rfl⟩, fun hI => ?_⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨hσ_t0, fun h => by rw [h] at hc3; omega⟩⟩
          have := (hI₀_comb _ hI).2; omega
      rw [hU_eq, hUniformChains {tetFinset t₀} 4
        (fun x hx => Finset.mem_singleton.mp hx ▸ hTetCard4 t₀ ht₀_K), Finset.card_singleton]
      norm_num
    · 
      have hσ_edge : σ ∈ surf2Edges K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f₀, hf₀_D, hσ_f0⟩
      have hlen_ne1 : (tris_D.filter (fun f => decide (σ ⊆ f))).length ≠ 1 := by
        intro h1
        exact hσ_nb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_ne,
          σ, Finset.mem_filter.mpr ⟨hσ_edge, h1⟩, Finset.Subset.rfl⟩)
      have hlen2 : (tris_D.filter (fun f => decide (σ ⊆ f))).length = 2 :=
        (hDisk.2.2.2.1 σ hσ_edge).resolve_left hlen_ne1
      let F_σ := (tris_D.filter (fun f => decide (σ ⊆ f))).toFinset
      have hFσ_2 : F_σ.card = 2 := by rw [List.toFinset_card_of_nodup (hDisk.2.1.filter _), hlen2]
      obtain ⟨f₁, f₂, hf12_ne, hFσ_eq⟩ := Finset.card_eq_two.mp hFσ_2
      have hf₁_mem : f₁ ∈ F_σ := hFσ_eq ▸ Finset.mem_insert_self f₁ {f₂}
      have hf₂_mem : f₂ ∈ F_σ := hFσ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f₂)
      rcases List.mem_filter.mp (List.mem_toFinset.mp hf₁_mem) with ⟨hf₁_D, hσ_f1_b⟩
      rcases List.mem_filter.mp (List.mem_toFinset.mp hf₂_mem) with ⟨hf₂_D, hσ_f2_b⟩
      have hσ_f1 : σ ⊆ f₁ := of_decide_eq_true hσ_f1_b
      have hσ_f2 : σ ⊆ f₂ := of_decide_eq_true hσ_f2_b
      have hc_sd1 : (f₁ \ σ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσ_f1, hDisk.2.2.1 f₁ hf₁_D, hc2]
      have hc_sd2 : (f₂ \ σ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσ_f2, hDisk.2.2.1 f₂ hf₂_D, hc2]
      obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hc_sd1
      obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hc_sd2
      have hu₁_in : u₁ ∈ f₁ \ σ := hu₁_eq ▸ Finset.mem_singleton_self u₁
      have hu₂_in : u₂ ∈ f₂ \ σ := hu₂_eq ▸ Finset.mem_singleton_self u₂
      have hf₁_ins : f₁ = insert u₁ σ := by
        rw [← Finset.union_sdiff_of_subset hσ_f1, hu₁_eq, Finset.union_comm, Finset.singleton_union]
      have hf₂_ins : f₂ = insert u₂ σ := by
        rw [← Finset.union_sdiff_of_subset hσ_f2, hu₂_eq, Finset.union_comm, Finset.singleton_union]
      have hu12_ne : u₁ ≠ u₂ := fun h => hf12_ne (by rw [hf₁_ins, hf₂_ins, h])
      let lkEdges := (K.tets.filter (fun t => decide (σ ⊆ tetFinset t))).map (fun t => tetFinset t \ σ)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hLk3 := (hVal.2.2.2.2.2.2.2.1 σ hc2 ⟨hσ_ne, t₀, ht₀_K, hσ_t0⟩).2.1
        ⟨f₀, hFaces f₀ hf₀_D, hσ_f0⟩
      have hNd_lk : lkEdges.Nodup := hNodupMapSdiff σ
      have hCardSub_lk : ∀ s ∈ lkEdges, s.card = 2 ∧ s ⊆ lkVerts := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hσt_b⟩
        have hσt : σ ⊆ tetFinset t := of_decide_eq_true hσt_b
        refine ⟨by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσt, hTetCard4 t ht, hc2],
          fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ σ, hs, hu⟩⟩
      obtain ⟨hV2_add1, _⟩ := hPathLink lkVerts lkEdges hNd_lk hCardSub_lk hLk3.1 hLk3.2
      let degE := fun u : Fin K.n => (lkEdges.filter (fun s => decide (u ∈ s))).length
      have hDegELen : ∀ w : Fin K.n, w ∉ σ →
          degE w = (K.tets.filter (fun t => decide (insert w σ ⊆ tetFinset t))).length := by
        intro w hw_nσ
        simp only [degE, lkEdges, List.filter_map, List.length_map, List.filter_filter]
        congr 1; apply List.filter_congr; intro t _
        by_cases hσt : σ ⊆ tetFinset t <;> by_cases hwt : w ∈ tetFinset t <;>
          simp [hσt, hwt, hw_nσ, Finset.insert_subset_iff]
      have hu_in_V1 : ∀ {f : Finset (Fin K.n)} {u : Fin K.n},
          f ∈ tris_D → u ∉ σ → f = insert u σ → u ∈ lkVerts.filter (fun w => degE w = 1) := by
        intro f u hf hu_nσ hf_eq
        have hfb := hFaces f hf
        obtain ⟨t_f, ht_f, hft_f⟩ := hBdryHasTet f hfb
        have hσ_tf : σ ⊆ tetFinset t_f := (Finset.subset_insert u σ).trans (hf_eq ▸ hft_f)
        have hu_tf : u ∈ tetFinset t_f := (hf_eq ▸ hft_f) (Finset.mem_insert_self u σ)
        have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          tetFinset t_f \ σ, List.mem_map.mpr ⟨t_f, List.mem_filter.mpr ⟨ht_f, decide_eq_true hσ_tf⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hu_tf, hu_nσ⟩⟩
        exact Finset.mem_filter.mpr ⟨hu_lk, by rw [hDegELen u hu_nσ, ← hf_eq]; exact hfb.2⟩
      have hV1_eq : lkVerts.filter (fun w => degE w = 1) = {u₁, u₂} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [hLk3.1, Finset.card_pair hu12_ne])
        exact Finset.insert_subset_iff.mpr ⟨hu_in_V1 hf₁_D (Finset.mem_sdiff.mp hu₁_in).2 hf₁_ins,
          Finset.singleton_subset_iff.mpr (hu_in_V1 hf₂_D (Finset.mem_sdiff.mp hu₂_in).2 hf₂_ins)⟩
      let V₂ := lkVerts.filter (fun w => degE w = 2)
      let U₃ := U.filter (fun x => x.card = 3)
      let U₄ := U.filter (fun x => x.card = 4)
      have hU_split : U = U₃ ∪ U₄ := by
        ext x; simp only [U₃, U₄, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          rcases Finset.mem_filter.mp hx with ⟨hx_sd, hσ_lt_x⟩
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx_sd).1).2.2 with ⟨t, ht, hxt⟩
          have hgt2 : 2 < x.card := hc2 ▸ Finset.card_lt_card hσ_lt_x
          have hle4 : x.card ≤ 4 := (hTetCard4 t ht) ▸ Finset.card_le_card hxt
          rcases (by omega : x.card = 3 ∨ x.card = 4) with h3 | h4
          · exact Or.inl ⟨hx, h3⟩
          · exact Or.inr ⟨hx, h4⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hU3_card : U₃.card = V₂.card := by
        symm
        refine Finset.card_bij (fun w _ => insert w σ) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hw_lk, hdeg2⟩
          rcases (Finset.mem_filter.mp hw_lk).2 with ⟨s₀, hs₀, hws0⟩
          rcases List.mem_map.mp hs₀ with ⟨t_w, htw_f, hstw⟩
          rcases List.mem_filter.mp htw_f with ⟨ht_w, hσ_tw_b⟩
          have hσ_tw : σ ⊆ tetFinset t_w := of_decide_eq_true hσ_tw_b
          have hw_sd : w ∈ tetFinset t_w \ σ := hstw ▸ hws0
          have hw_nσ : w ∉ σ := (Finset.mem_sdiff.mp hw_sd).2
          have hins_c3 : (insert w σ).card = 3 := by rw [Finset.card_insert_of_notMem hw_nσ, hc2]
          have hins_comb : insert w σ ∈ combSimplices K_c := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.insert_nonempty w σ, t_w, ht_w,
              Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hw_sd).1, hσ_tw⟩⟩
          have hins_nI : insert w σ ∉ I₀ := by
            intro hI
            rcases (hUpwardI₀ _ (Finset.subset_insert w σ)).mp hI with ⟨f, hf, hsub_f⟩
            have hEqF : insert w σ = f := Finset.eq_of_subset_of_card_le hsub_f
              (by rw [hDisk.2.2.1 f hf, hins_c3])
            have hf_in_Fσ : f ∈ F_σ := List.mem_toFinset.mpr
              (List.mem_filter.mpr ⟨hf, decide_eq_true ((Finset.subset_insert w σ).trans hsub_f)⟩)
            rw [hFσ_eq] at hf_in_Fσ
            have hw_V1 : w ∈ lkVerts.filter (fun u => degE u = 1) := by
              rw [hV1_eq]
              rcases Finset.mem_insert.mp hf_in_Fσ with rfl | hf2
              · have h := congr_arg (fun s => s \ σ) (hEqF.trans hf₁_ins)
                simp only [Finset.insert_sdiff_of_notMem _ hw_nσ,
                  Finset.insert_sdiff_of_notMem _ (Finset.mem_sdiff.mp hu₁_in).2,
                  Finset.sdiff_self, Finset.insert_empty] at h
                rw [Finset.singleton_injective h]; exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hf2] at hEqF
                have h := congr_arg (fun s => s \ σ) (hEqF.trans hf₂_ins)
                simp only [Finset.insert_sdiff_of_notMem _ hw_nσ,
                  Finset.insert_sdiff_of_notMem _ (Finset.mem_sdiff.mp hu₂_in).2,
                  Finset.sdiff_self, Finset.insert_empty] at h
                rw [Finset.singleton_injective h]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have := (Finset.mem_filter.mp hw_V1).2; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hins_comb, hins_nI⟩,
              Finset.ssubset_insert hw_nσ⟩, hins_c3⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2 with ⟨s₁, hs₁, hw₁_s⟩
          rcases List.mem_map.mp hs₁ with ⟨t₁, _, hst1⟩
          have hw1_nσ : w₁ ∉ σ := (Finset.mem_sdiff.mp (hst1 ▸ hw₁_s)).2
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2 with ⟨s₂, hs₂, hw₂_s⟩
          rcases List.mem_map.mp hs₂ with ⟨t₂, _, hst2⟩
          have hw2_nσ : w₂ ∉ σ := (Finset.mem_sdiff.mp (hst2 ▸ hw₂_s)).2
          have h1 : w₁ ∈ insert w₂ σ := hEq ▸ Finset.mem_insert_self w₁ σ
          rcases Finset.mem_insert.mp h1 with rfl | h_in
          · rfl
          · exact absurd h_in hw1_nσ
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hx_U, hx_3⟩
          rcases Finset.mem_filter.mp hx_U with ⟨hx_sd, hσ_lt_x⟩
          rcases Finset.mem_sdiff.mp hx_sd with ⟨hx_comb, hx_nI⟩
          rcases (Finset.mem_filter.mp hx_comb).2.2 with ⟨t_x, ht_x, hxt_x⟩
          have hc_xsd : (x \ σ).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσ_lt_x.subset, hx_3, hc2]
          obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_xsd
          have hw_in : w ∈ x \ σ := hw_eq ▸ Finset.mem_singleton_self w
          rcases Finset.mem_sdiff.mp hw_in with ⟨hw_x, hw_nσ⟩
          have hx_ins : insert w σ = x := by
            rw [← Finset.union_sdiff_of_subset hσ_lt_x.subset, hw_eq, Finset.union_comm, Finset.singleton_union]
          have hw_lk : w ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            tetFinset t_x \ σ, List.mem_map.mpr ⟨t_x, List.mem_filter.mpr
              ⟨ht_x, decide_eq_true (hσ_lt_x.subset.trans hxt_x)⟩, rfl⟩,
            Finset.mem_sdiff.mpr ⟨hxt_x hw_x, hw_nσ⟩⟩
          have hdeg_ne1 : degE w ≠ 1 := by
            intro h1
            have hw_V1 : w ∈ lkVerts.filter (fun u => degE u = 1) := Finset.mem_filter.mpr ⟨hw_lk, h1⟩
            rw [hV1_eq] at hw_V1
            rcases Finset.mem_insert.mp hw_V1 with rfl | hw2
            · exact hx_nI ((hUpwardI₀ x hσ_lt_x.subset).mpr ⟨f₁, hf₁_D, by rw [← hx_ins, hf₁_ins]⟩)
            · rw [Finset.mem_singleton.mp hw2] at hx_ins
              exact hx_nI ((hUpwardI₀ x hσ_lt_x.subset).mpr ⟨f₂, hf₂_D, by rw [← hx_ins, hf₂_ins]⟩)
          exact ⟨w, Finset.mem_filter.mpr ⟨hw_lk, (hLk3.2 w hw_lk).resolve_left hdeg_ne1⟩, hx_ins⟩
      have hU4_card : U₄.card = lkEdges.length := by
        rw [← List.toFinset_card_of_nodup hNd_lk]
        symm
        refine Finset.card_bij (fun s _ => σ ∪ s) ?_ ?_ ?_
        · intro s hs
          rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, ht_f, hst⟩
          rcases List.mem_filter.mp ht_f with ⟨ht, hσt_b⟩
          have hσt : σ ⊆ tetFinset t := of_decide_eq_true hσt_b
          have hU_eq_t : σ ∪ s = tetFinset t := by rw [← hst, Finset.union_sdiff_of_subset hσt]
          rw [hU_eq_t]
          have hc4 := hTetCard4 t ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega),
              t, ht, Finset.Subset.rfl⟩, fun hI => ?_⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨hσt, fun h => by rw [h] at hc2; omega⟩⟩, hc4⟩
          have := (hI₀_comb _ hI).2; omega
        · intro s₁ hs₁ s₂ hs₂ hEq
          have hd1 : Disjoint σ s₁ := by
            rcases List.mem_map.mp (List.mem_toFinset.mp hs₁) with ⟨t, _, rfl⟩
            exact Finset.disjoint_sdiff
          have hd2 : Disjoint σ s₂ := by
            rcases List.mem_map.mp (List.mem_toFinset.mp hs₂) with ⟨t, _, rfl⟩
            exact Finset.disjoint_sdiff
          have h := congr_arg (fun z => z \ σ) hEq
          simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using h
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hy_U, hy_4⟩
          rcases Finset.mem_filter.mp hy_U with ⟨hy_sd, hσ_lt_y⟩
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_sd).1).2.2 with ⟨t, ht, hyt⟩
          have hy_eq_t : y = tetFinset t := Finset.eq_of_subset_of_card_le hyt (by rw [hTetCard4 t ht, hy_4])
          subst hy_eq_t
          exact ⟨tetFinset t \ σ, List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hσ_lt_y.subset⟩, rfl⟩),
            Finset.union_sdiff_of_subset hσ_lt_y.subset⟩
      have hDeg2_U3 : ∀ x ∈ U₃, (U₄.filter (fun y => x ⊆ y)).card = 2 := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx_U, hx_3⟩
        rcases Finset.mem_filter.mp hx_U with ⟨hx_sd, hσ_lt_x⟩
        have hx_nI : x ∉ I₀ := (Finset.mem_sdiff.mp hx_sd).2
        have hc_xsd : (x \ σ).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσ_lt_x.subset, hx_3, hc2]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_xsd
        have hw_in : w ∈ x \ σ := hw_eq ▸ Finset.mem_singleton_self w
        rcases Finset.mem_sdiff.mp hw_in with ⟨hw_x, hw_nσ⟩
        have hx_ins : x = insert w σ := by
          rw [← Finset.union_sdiff_of_subset hσ_lt_x.subset, hw_eq, Finset.union_comm, Finset.singleton_union]
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx_sd).1).2.2 with ⟨t_x, ht_x, hxt_x⟩
        have hw_lk : w ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          tetFinset t_x \ σ, List.mem_map.mpr ⟨t_x, List.mem_filter.mpr
            ⟨ht_x, decide_eq_true (hσ_lt_x.subset.trans hxt_x)⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hxt_x hw_x, hw_nσ⟩⟩
        have hdeg_w2 : degE w = 2 := by
          refine (hLk3.2 w hw_lk).resolve_left fun h1 => ?_
          have hw_V1 : w ∈ lkVerts.filter (fun u => degE u = 1) := Finset.mem_filter.mpr ⟨hw_lk, h1⟩
          rw [hV1_eq] at hw_V1
          rcases Finset.mem_insert.mp hw_V1 with rfl | hw2
          · exact hx_nI ((hUpwardI₀ x hσ_lt_x.subset).mpr ⟨f₁, hf₁_D, by rw [hx_ins, hf₁_ins]⟩)
          · rw [Finset.mem_singleton.mp hw2] at hx_ins
            exact hx_nI ((hUpwardI₀ x hσ_lt_x.subset).mpr ⟨f₂, hf₂_D, by rw [hx_ins, hf₂_ins]⟩)
        rw [hDegELen w hw_nσ, ← hx_ins] at hdeg_w2
        let L_x := K.tets.filter (fun t => decide (x ⊆ tetFinset t))
        have hCardLx : (L_x.map tetFinset).toFinset.card = 2 := by
          have hNd_map : (L_x.map tetFinset).Nodup :=
            hTetNodup.sublist ((List.filter_sublist).map _)
          rw [List.toFinset_card_of_nodup hNd_map, List.length_map, hdeg_w2]
        rw [← hCardLx]
        congr 1; ext y
        simp only [U₄, U, L_x, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨⟨⟨hy_comb, _⟩, _⟩, hy_4⟩, hxy⟩
          rcases (Finset.mem_filter.mp hy_comb).2.2 with ⟨t, ht, hyt⟩
          have hy_eq : tetFinset t = y :=
            (Finset.eq_of_subset_of_card_le hyt (by rw [hTetCard4 t ht, hy_4])).symm
          exact ⟨t, ⟨ht, hy_eq ▸ hxy⟩, hy_eq⟩
        · rintro ⟨t, ⟨ht, hxt⟩, rfl⟩
          have hc4 := hTetCard4 t ht
          refine ⟨⟨⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega),
            t, ht, Finset.Subset.rfl⟩, fun hI => ?_⟩, lt_of_lt_of_le hσ_lt_x hxt⟩, hc4⟩, hxt⟩
          have := (hI₀_comb _ hI).2; omega
      rw [hU_split, hTwoLevelDeg2Chains U₃ U₄ 3
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun y hy => (Finset.mem_filter.mp hy).2) hDeg2_U3, hU3_card, hU4_card]
      dsimp only [V₂, degE] at *
      omega
    · 
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc1
      subst hv_eq
      have hv_f0 : v ∈ f₀ := Finset.singleton_subset_iff.mp hσ_f0
      let lkTris := (K.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
      let E_L := (Finset.univ : Finset (Finset (Fin K.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let V_L := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      have hChiLk : (V_L.card : ℤ) - (E_L.card : ℤ) + (lkTris.length : ℤ) = 1 :=
        (hVal.2.2.2.2.2.2.2.2.1 v).2.1 ⟨f₀, hFaces f₀ hf₀_D, hv_f0⟩
      have hNd_lkT : lkTris.Nodup := by
        have hEqF : K.tets.filter (fun t => decide (v ∈ tetFinset t)) =
            K.tets.filter (fun t => decide (({v} : Finset _) ⊆ tetFinset t)) := by
          apply List.filter_congr; intro t _; simp
        dsimp only [lkTris]; rw [hEqF]; exact hNodupMapSdiff {v}
      let F_L := lkTris.toFinset
      have hFL_card : F_L.card = lkTris.length := List.toFinset_card_of_nodup hNd_lkT
      have hFL_prop : ∀ c ∈ F_L, c.card = 3 ∧ v ∉ c := by
        intro c hc
        rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
        have hvt : v ∈ tetFinset t := of_decide_eq_true hvt_b
        exact ⟨by rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvt, hTetCard4 t ht],
          by simp⟩
      have hEL_prop : ∀ s ∈ E_L, s.card = 2 ∧ v ∉ s ∧ s ⊆ V_L := by
        intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hs2, c, hc, hsc⟩
        exact ⟨hs2, fun hvs => (hFL_prop c (List.mem_toFinset.mpr hc)).2 (hsc hvs),
          fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hsc hu⟩⟩
      have hVL_nv : ∀ u ∈ V_L, u ≠ v := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨c, hc, huc⟩
        exact fun h => (hFL_prop c (List.mem_toFinset.mpr hc)).2 (h ▸ huc)
      let V_I := V_L.filter (fun u => ({v, u} : Finset (Fin K.n)) ∈ I₀)
      let E_I := E_L.filter (fun s => insert v s ∈ I₀)
      have hEI_sub_VI : ∀ s ∈ E_I, s ⊆ V_I := by
        intro s hs u hu
        rcases Finset.mem_filter.mp hs with ⟨hs_EL, hins_I⟩
        rcases (hUpwardI₀ (insert v s) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))).mp hins_I
          with ⟨f, hf, hsub_f⟩
        have hvu_sub : ({v, u} : Finset _) ⊆ insert v s := Finset.insert_subset_iff.mpr
          ⟨Finset.mem_insert_self v s, Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hu)⟩
        exact Finset.mem_filter.mpr ⟨(hEL_prop s hs_EL).2.2 hu,
          (hUpwardI₀ {v, u} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}))).mpr
            ⟨f, hf, hvu_sub.trans hsub_f⟩⟩
      let U₂ := U.filter (fun x => x.card = 2)
      let U₃ := U.filter (fun x => x.card = 3)
      let U₄ := U.filter (fun x => x.card = 4)
      have hU_card234 : ∀ x ∈ U, x.card ∈ ({2, 3, 4} : Finset ℕ) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx_sd, hv_lt_x⟩
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx_sd).1).2.2 with ⟨t, ht, hxt⟩
        have hgt1 : 1 < x.card := by simpa using Finset.card_lt_card hv_lt_x
        have hle4 : x.card ≤ 4 := (hTetCard4 t ht) ▸ Finset.card_le_card hxt
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      
      let C_U := U.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x)
      change ∑ β ∈ C_U, (-1 : ℤ) ^ β.card = 0
      rw [← Finset.sum_filter_add_sum_filter_not C_U (fun β => β.Nonempty)]
      have hCU_empty : C_U.filter (fun β => ¬ β.Nonempty) = {∅} := by
        ext β; simp only [C_U, Finset.mem_filter, Finset.mem_powerset,
          Finset.not_nonempty_iff_eq_empty, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨⟨Finset.empty_subset _,
          fun _ ha => absurd ha (Finset.notMem_empty _)⟩, rfl⟩⟩
      have hCU_ne : C_U.filter (fun β => β.Nonempty) =
          U.powerset.filter (fun β => β.Nonempty ∧ ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x) := by
        ext β; simp only [C_U, Finset.mem_filter, Finset.mem_powerset]; tauto
      rw [hCU_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, hCU_ne, hChainSumByMax U,
        ← Finset.sum_fiberwise_of_maps_to hU_card234]
      have h2_not_34 : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
      have h3_ne_4 : (3 : ℕ) ≠ 4 := by decide
      rw [Finset.sum_insert h2_not_34, Finset.sum_pair h3_ne_4]
      
      have hU2_bij : U₂.card = (V_L \ V_I).card := by
        symm
        refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin K.n))) ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_sdiff.mp hu with ⟨hu_VL, hu_nVI⟩
          have huv : u ≠ v := hVL_nv u hu_VL
          have hvu_nI : ({v, u} : Finset _) ∉ I₀ := fun hI => hu_nVI (Finset.mem_filter.mpr ⟨hu_VL, hI⟩)
          rcases (Finset.mem_filter.mp hu_VL).2 with ⟨c, hc, huc⟩
          rcases List.mem_map.mp hc with ⟨t, ht_f, hct⟩
          rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
          have huc' : u ∈ tetFinset t \ {v} := hct ▸ huc
          have hvu_2 : ({v, u} : Finset _).card = 2 := Finset.card_pair huv.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t, ht,
              Finset.insert_subset_iff.mpr ⟨of_decide_eq_true hvt_b,
                Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp huc').1⟩⟩, hvu_nI⟩,
            Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}),
               fun h => by rw [← h] at hvu_2; simp at hvu_2⟩⟩, hvu_2⟩
        · intro u₁ hu₁ u₂ _ hEq
          have huv1 : u₁ ≠ v := hVL_nv u₁ (Finset.mem_sdiff.mp hu₁).1
          have h1 : u₁ ∈ ({v, u₂} : Finset _) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp h1 with rfl | h12
          · exact absurd rfl huv1
          · exact Finset.mem_singleton.mp h12
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hx_U, hx_2⟩
          rcases Finset.mem_filter.mp hx_U with ⟨hx_sd, hv_lt_x⟩
          rcases Finset.mem_sdiff.mp hx_sd with ⟨hx_comb, hx_nI⟩
          have hv_x : v ∈ x := Finset.singleton_subset_iff.mp hv_lt_x.subset
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp
            (show (x.erase v).card = 1 by rw [Finset.card_erase_of_mem hv_x, hx_2])
          have hu_er : u ∈ x.erase v := hu_eq ▸ Finset.mem_singleton_self u
          rcases Finset.mem_erase.mp hu_er with ⟨huv, hu_x⟩
          have hx_vu : {v, u} = x := by rw [← Finset.insert_erase hv_x, hu_eq]
          rcases (Finset.mem_filter.mp hx_comb).2.2 with ⟨t, ht, hxt⟩
          have hu_VL : u ∈ V_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            tetFinset t \ {v}, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (hxt hv_x)⟩, rfl⟩,
            Finset.mem_sdiff.mpr ⟨hxt hu_x, Finset.mem_singleton.not.mpr huv⟩⟩
          exact ⟨u, Finset.mem_sdiff.mpr ⟨hu_VL, fun hVI => hx_nI (hx_vu ▸ (Finset.mem_filter.mp hVI).2)⟩, hx_vu⟩
      
      have hSumU2 : ∑ m ∈ U₂, - (∑ γ₀ ∈ (U.filter (· ⊂ m)).powerset.filter
          (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) =
          -((V_L.card : ℤ) - (V_I.card : ℤ)) := by
        have hEach : ∀ m ∈ U₂, - (∑ γ₀ ∈ (U.filter (· ⊂ m)).powerset.filter
            (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) = -1 := by
          intro m hm
          have hm2 : m.card = 2 := (Finset.mem_filter.mp hm).2
          have hEmpty : U.filter (· ⊂ m) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hx_U hxm
            have hc_x := hU_card234 x hx_U
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_x
            have := Finset.card_lt_card hxm; omega
          rw [hEmpty, hUniformChains ∅ 2 (fun _ h => absurd h (Finset.notMem_empty _))]
          norm_num
        have hVI_sub : V_I ⊆ V_L := Finset.filter_subset _ _
        have hCardSub : (V_L \ V_I).card = V_L.card - V_I.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hVI_sub]
        have hVI_le : V_I.card ≤ V_L.card := Finset.card_le_card hVI_sub
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, hU2_bij, hCardSub,
          Nat.cast_sub hVI_le]
        ring
      
      have hSumU3 : ∑ m ∈ U₃, - (∑ γ₀ ∈ (U.filter (· ⊂ m)).powerset.filter
          (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) =
          (E_L.card : ℤ) + (E_I.card : ℤ) - ∑ u ∈ V_I, ((E_L.filter (fun s => u ∈ s)).card : ℤ) := by
        have hBij3 : ∑ m ∈ U₃, - (∑ γ₀ ∈ (U.filter (· ⊂ m)).powerset.filter
            (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) =
            ∑ s ∈ E_L \ E_I, (1 - ((s ∩ V_I).card : ℤ)) := by
          refine Finset.sum_bij' (fun m _ => m \ {v}) (fun s _ => insert v s) ?_ ?_ ?_ ?_ ?_
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hm_U, hm_3⟩
            rcases Finset.mem_filter.mp hm_U with ⟨hm_sd, hv_lt_m⟩
            rcases Finset.mem_sdiff.mp hm_sd with ⟨hm_comb, hm_nI⟩
            have hv_m : v ∈ m := Finset.singleton_subset_iff.mp hv_lt_m.subset
            rcases (Finset.mem_filter.mp hm_comb).2.2 with ⟨t, ht, hmt⟩
            have hs_2 : (m \ {v}).card = 2 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_m, hm_3]
            have hs_EL : m \ {v} ∈ E_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_2,
              tetFinset t \ {v}, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (hmt hv_m)⟩, rfl⟩,
              Finset.sdiff_subset_sdiff hmt Finset.Subset.rfl⟩
            have hins_m : insert v (m \ {v}) = m := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_m]
            exact Finset.mem_sdiff.mpr ⟨hs_EL, fun hEI => hm_nI (hins_m ▸ (Finset.mem_filter.mp hEI).2)⟩
          · intro s hs
            rcases Finset.mem_sdiff.mp hs with ⟨hs_EL, hs_nEI⟩
            obtain ⟨hs2, hv_ns, _⟩ := hEL_prop s hs_EL
            rcases (Finset.mem_filter.mp hs_EL).2.2 with ⟨c, hc, hsc⟩
            rcases List.mem_map.mp hc with ⟨t, ht_f, hct⟩
            rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
            have hins_3 : (insert v s).card = 3 := by rw [Finset.card_insert_of_notMem hv_ns, hs2]
            have hins_comb : insert v s ∈ combSimplices K_c := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.insert_nonempty v s, t, ht,
                Finset.insert_subset_iff.mpr ⟨of_decide_eq_true hvt_b,
                  (hct ▸ hsc).trans Finset.sdiff_subset⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨hins_comb, fun hI => hs_nEI (Finset.mem_filter.mpr ⟨hs_EL, hI⟩)⟩,
              Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s),
                 fun h => by rw [← h] at hins_3; simp at hins_3⟩⟩, hins_3⟩
          · intro m hm
            have hv_m : v ∈ m := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.subset
            rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_m]
          · intro s hs
            have hv_ns := (hEL_prop s (Finset.mem_sdiff.mp hs).1).2.1
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hv_ns]
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hm_U, hm_3⟩
            have hv_m : v ∈ m := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hm_U).2.subset
            let s := m \ {v}
            have hs2 : s.card = 2 := by
              dsimp only [s]; rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_m, hm_3]
            have hSubM : U.filter (· ⊂ m) = (s \ V_I).image (fun u => ({v, u} : Finset (Fin K.n))) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨hx_U, hxm⟩
                have hc_x := hU_card234 x hx_U
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc_x
                have hlt3 := hm_3 ▸ Finset.card_lt_card hxm
                have hx_2 : x.card = 2 := by omega
                rcases Finset.mem_filter.mp hx_U with ⟨hx_sd, hv_lt_x⟩
                have hv_x : v ∈ x := Finset.singleton_subset_iff.mp hv_lt_x.subset
                obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp
                  (show (x.erase v).card = 1 by rw [Finset.card_erase_of_mem hv_x, hx_2])
                have hu_er : u ∈ x.erase v := hu_eq ▸ Finset.mem_singleton_self u
                rcases Finset.mem_erase.mp hu_er with ⟨huv, hu_x⟩
                have hx_vu : {v, u} = x := by rw [← Finset.insert_erase hv_x, hu_eq]
                refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxm.subset hu_x,
                  Finset.mem_singleton.not.mpr huv⟩,
                  fun hVI => (Finset.mem_sdiff.mp hx_sd).2 (hx_vu ▸ (Finset.mem_filter.mp hVI).2)⟩, hx_vu⟩
              · rintro ⟨u, hu_sd, rfl⟩
                rcases Finset.mem_sdiff.mp hu_sd with ⟨hu_s, hu_nVI⟩
                rcases Finset.mem_sdiff.mp hu_s with ⟨hu_m, huv_s⟩
                have huv : u ≠ v := Finset.mem_singleton.not.mp huv_s
                have hvu_2 : ({v, u} : Finset _).card = 2 := Finset.card_pair huv.symm
                have hvu_ssub : ({v, u} : Finset _) ⊂ m := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.insert_subset_iff.mpr ⟨hv_m, Finset.singleton_subset_iff.mpr hu_m⟩,
                   fun h => by rw [h] at hvu_2; omega⟩
                rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm_U).1).1).2.2
                  with ⟨t, ht, hmt⟩
                have hu_VL : u ∈ V_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  tetFinset t \ {v}, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (hmt hv_m)⟩, rfl⟩,
                  Finset.mem_sdiff.mpr ⟨hmt hu_m, huv_s⟩⟩
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), t, ht, hvu_ssub.subset.trans hmt⟩,
                  fun hI => hu_nVI (Finset.mem_filter.mpr ⟨hu_VL, hI⟩)⟩,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}),
                     fun h => by rw [← h] at hvu_2; simp at hvu_2⟩⟩, hvu_ssub⟩
            have hImgCard : ((s \ V_I).image (fun u => ({v, u} : Finset (Fin K.n)))).card =
                (s \ V_I).card := Finset.card_image_of_injOn fun u₁ hu₁ u₂ _ hEq => by
              have huv1 : u₁ ≠ v := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu₁).1).2
              rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
                with rfl | h12
              · exact absurd rfl huv1
              · exact Finset.mem_singleton.mp h12
            rw [hSubM, hUniformChains _ 2 (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨u, hu_sd, rfl⟩
              exact Finset.card_pair (Ne.symm (Finset.mem_singleton.not.mp
                (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu_sd).1).2))), hImgCard]
            have hCardSD : (s \ V_I).card = 2 - (s ∩ V_I).card := by
              rw [Finset.card_sdiff, hs2, Finset.inter_comm]
            have hInterLe : (s ∩ V_I).card ≤ 2 := hs2 ▸ Finset.card_le_card Finset.inter_subset_left
            change - (1 - (((s \ V_I).card : ℕ) : ℤ)) = 1 - ((s ∩ V_I).card : ℤ)
            rw [hCardSD, Nat.cast_sub hInterLe]
            ring
        rw [hBij3]
        have hEI_sub : E_I ⊆ E_L := Finset.filter_subset _ _
        have hSplitSdiff := Finset.sum_sdiff (f := fun s => (1 - ((s ∩ V_I).card : ℤ))) hEI_sub
        have hOnEI : ∑ s ∈ E_I, (1 - ((s ∩ V_I).card : ℤ)) = -(E_I.card : ℤ) := by
          have hEachEI : ∀ s ∈ E_I, (1 - ((s ∩ V_I).card : ℤ)) = -1 := by
            intro s hs
            rw [Finset.inter_eq_left.mpr (hEI_sub_VI s hs), (hEL_prop s (hEI_sub hs)).1]
            norm_num
          rw [Finset.sum_congr rfl hEachEI, Finset.sum_const, nsmul_eq_mul]; ring
        have hOnEL : ∑ s ∈ E_L, (1 - ((s ∩ V_I).card : ℤ)) =
            (E_L.card : ℤ) - ∑ u ∈ V_I, ((E_L.filter (fun s => u ∈ s)).card : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          have hCardAsSum : ∀ s ∈ E_L, ((s ∩ V_I).card : ℤ) =
              ∑ u ∈ V_I, if u ∈ s then (1 : ℤ) else 0 := by
            intro s _
            have hEqF : V_I.filter (fun u => u ∈ s) = s ∩ V_I := by ext u; simp [and_comm]
            rw [← hEqF, Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [Finset.sum_congr rfl hCardAsSum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        linarith
      
      have hSumU4 : ∑ m ∈ U₄, - (∑ γ₀ ∈ (U.filter (· ⊂ m)).powerset.filter
          (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) =
          -(F_L.card : ℤ) + (∑ u ∈ V_I, ((F_L.filter (fun c => u ∈ c)).card : ℤ)) -
            (E_I.card : ℤ) := by
        have hBij4 : ∑ m ∈ U₄, - (∑ γ₀ ∈ (U.filter (· ⊂ m)).powerset.filter
            (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) =
            ∑ c ∈ F_L, (-1 + ((c ∩ V_I).card : ℤ) - ((E_I.filter (fun s => s ⊆ c)).card : ℤ)) := by
          refine Finset.sum_bij' (fun m _ => m \ {v}) (fun c _ => insert v c) ?_ ?_ ?_ ?_ ?_
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hm_U, hm_4⟩
            rcases Finset.mem_filter.mp hm_U with ⟨hm_sd, hv_lt_m⟩
            have hv_m : v ∈ m := Finset.singleton_subset_iff.mp hv_lt_m.subset
            rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm_sd).1).2.2 with ⟨t, ht, hmt⟩
            have hm_eq : m = tetFinset t := Finset.eq_of_subset_of_card_le hmt (by rw [hTetCard4 t ht, hm_4])
            subst hm_eq
            exact List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hv_m⟩, rfl⟩)
          · intro c hc
            obtain ⟨hc3, hv_nc⟩ := hFL_prop c hc
            rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨t, ht_f, hct⟩
            rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
            have hvt : v ∈ tetFinset t := of_decide_eq_true hvt_b
            have hins_eq : insert v c = tetFinset t := by
              rw [← hct, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hvt]
            rw [hins_eq]
            have hc4 := hTetCard4 t ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega),
                t, ht, Finset.Subset.rfl⟩, fun hI => ?_⟩,
              Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.singleton_subset_iff.mpr hvt, fun h => by rw [← h] at hc4; simp at hc4⟩⟩, hc4⟩
            have := (hI₀_comb _ hI).2; omega
          · intro m hm
            have hv_m : v ∈ m := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.subset
            rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_m]
          · intro c hc
            rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert (hFL_prop c hc).2]
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hm_U, hm_4⟩
            have hv_m : v ∈ m := Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hm_U).2.subset
            rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm_U).1).1).2.2
              with ⟨t_m, ht_m, hmt_m⟩
            have hm_eq_t : m = tetFinset t_m :=
              Finset.eq_of_subset_of_card_le hmt_m (by rw [hTetCard4 t_m ht_m, hm_4])
            let c := m \ {v}
            have hc_FL : c ∈ F_L := List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨t_m, List.mem_filter.mpr ⟨ht_m, decide_eq_true (hm_eq_t ▸ hv_m)⟩,
                by dsimp only [c]; rw [hm_eq_t]⟩)
            obtain ⟨hc3, hv_nc⟩ := hFL_prop c hc_FL
            let W_lo := U₂.filter (· ⊆ m)
            let W_hi := U₃.filter (· ⊆ m)
            have hFiltSplit : U.filter (· ⊂ m) = W_lo ∪ W_hi := by
              ext x; simp only [W_lo, W_hi, U₂, U₃, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro ⟨hx_U, hxm⟩
                have hc_x := hU_card234 x hx_U
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc_x
                have hlt4 := hm_4 ▸ Finset.card_lt_card hxm
                rcases (by omega : x.card = 2 ∨ x.card = 3) with h2 | h3
                · exact Or.inl ⟨⟨hx_U, h2⟩, hxm.subset⟩
                · exact Or.inr ⟨⟨hx_U, h3⟩, hxm.subset⟩
              · rintro (⟨⟨hx_U, h2⟩, hxm_sub⟩ | ⟨⟨hx_U, h3⟩, hxm_sub⟩)
                · exact ⟨hx_U, Finset.ssubset_iff_subset_ne.mpr ⟨hxm_sub, fun h => by rw [h] at h2; omega⟩⟩
                · exact ⟨hx_U, Finset.ssubset_iff_subset_ne.mpr ⟨hxm_sub, fun h => by rw [h] at h3; omega⟩⟩
            have hWlo_card : W_lo.card = (c \ V_I).card := by
              symm
              refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin K.n))) ?_ ?_ ?_
              · intro u hu
                rcases Finset.mem_sdiff.mp hu with ⟨hu_c, hu_nVI⟩
                have huv : u ≠ v := fun h => hv_nc (h ▸ hu_c)
                have hvu_2 : ({v, u} : Finset _).card = 2 := Finset.card_pair huv.symm
                have hvu_m : ({v, u} : Finset _) ⊆ m := Finset.insert_subset_iff.mpr
                  ⟨hv_m, Finset.singleton_subset_iff.mpr (Finset.sdiff_subset hu_c)⟩
                have hu_VL : u ∈ V_L := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, c, List.mem_toFinset.mp hc_FL, hu_c⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.card_pos.mp (by omega), t_m, ht_m, hvu_m.trans hmt_m⟩,
                    fun hI => hu_nVI (Finset.mem_filter.mpr ⟨hu_VL, hI⟩)⟩,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}),
                     fun h => by rw [← h] at hvu_2; simp at hvu_2⟩⟩, hvu_2⟩, hvu_m⟩
              · intro u₁ hu₁ u₂ _ hEq
                have huv1 : u₁ ≠ v := fun h => hv_nc (h ▸ (Finset.mem_sdiff.mp hu₁).1)
                rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁))
                  with rfl | h12
                · exact absurd rfl huv1
                · exact Finset.mem_singleton.mp h12
              · intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hx_U2, hxm⟩
                rcases Finset.mem_filter.mp hx_U2 with ⟨hx_U, hx_2⟩
                rcases Finset.mem_filter.mp hx_U with ⟨hx_sd, hv_lt_x⟩
                have hv_x : v ∈ x := Finset.singleton_subset_iff.mp hv_lt_x.subset
                obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp
                  (show (x.erase v).card = 1 by rw [Finset.card_erase_of_mem hv_x, hx_2])
                have hu_er : u ∈ x.erase v := hu_eq ▸ Finset.mem_singleton_self u
                rcases Finset.mem_erase.mp hu_er with ⟨huv, hu_x⟩
                have hx_vu : {v, u} = x := by rw [← Finset.insert_erase hv_x, hu_eq]
                have hu_c : u ∈ c := Finset.mem_sdiff.mpr ⟨hxm hu_x, Finset.mem_singleton.not.mpr huv⟩
                have hu_VL : u ∈ V_L := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, c, List.mem_toFinset.mp hc_FL, hu_c⟩
                exact ⟨u, Finset.mem_sdiff.mpr ⟨hu_c, fun hVI =>
                  (Finset.mem_sdiff.mp hx_sd).2 (hx_vu ▸ (Finset.mem_filter.mp hVI).2)⟩, hx_vu⟩
            have hWhi_card : W_hi.card = ((E_L \ E_I).filter (fun s => s ⊆ c)).card := by
              symm
              refine Finset.card_bij (fun s _ => insert v s) ?_ ?_ ?_
              · intro s hs
                rcases Finset.mem_filter.mp hs with ⟨hs_sd, hsc⟩
                rcases Finset.mem_sdiff.mp hs_sd with ⟨hs_EL, hs_nEI⟩
                obtain ⟨hs2, hv_ns, _⟩ := hEL_prop s hs_EL
                have hins_3 : (insert v s).card = 3 := by rw [Finset.card_insert_of_notMem hv_ns, hs2]
                have hins_m : insert v s ⊆ m := Finset.insert_subset_iff.mpr
                  ⟨hv_m, hsc.trans Finset.sdiff_subset⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.insert_nonempty v s, t_m, ht_m, hins_m.trans hmt_m⟩,
                    fun hI => hs_nEI (Finset.mem_filter.mpr ⟨hs_EL, hI⟩)⟩,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s),
                     fun h => by rw [← h] at hins_3; simp at hins_3⟩⟩, hins_3⟩, hins_m⟩
              · intro s₁ hs₁ s₂ hs₂ hEq
                have hv1 := (hEL_prop s₁ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs₁).1).1).2.1
                have hv2 := (hEL_prop s₂ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs₂).1).1).2.1
                have h := congr_arg (fun z => z.erase v) hEq
                simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using h
              · intro y hy
                rcases Finset.mem_filter.mp hy with ⟨hy_U3, hym⟩
                rcases Finset.mem_filter.mp hy_U3 with ⟨hy_U, hy_3⟩
                rcases Finset.mem_filter.mp hy_U with ⟨hy_sd, hv_lt_y⟩
                have hv_y : v ∈ y := Finset.singleton_subset_iff.mp hv_lt_y.subset
                have hs2 : (y \ {v}).card = 2 := by
                  rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_y, hy_3]
                have hsc : y \ {v} ⊆ c := Finset.sdiff_subset_sdiff hym Finset.Subset.rfl
                have hs_EL : y \ {v} ∈ E_L := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hs2, c, List.mem_toFinset.mp hc_FL, hsc⟩
                have hins_y : insert v (y \ {v}) = y := by
                  rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_y]
                exact ⟨y \ {v}, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨hs_EL, fun hEI => (Finset.mem_sdiff.mp hy_sd).2 (hins_y ▸ (Finset.mem_filter.mp hEI).2)⟩,
                  hsc⟩, hins_y⟩
            have hDeg2_Wlo : ∀ x ∈ W_lo, (W_hi.filter (fun y => x ⊆ y)).card = 2 := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hx_U2, hxm⟩
              rcases Finset.mem_filter.mp hx_U2 with ⟨hx_U, hx_2⟩
              rcases Finset.mem_filter.mp hx_U with ⟨hx_sd, hv_lt_x⟩
              have hv_x : v ∈ x := Finset.singleton_subset_iff.mp hv_lt_x.subset
              obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp
                (show (x.erase v).card = 1 by rw [Finset.card_erase_of_mem hv_x, hx_2])
              have hu_er : u ∈ x.erase v := hu_eq ▸ Finset.mem_singleton_self u
              rcases Finset.mem_erase.mp hu_er with ⟨huv, hu_x⟩
              have hx_vu : x = {v, u} := by rw [← Finset.insert_erase hv_x, hu_eq]
              have hu_c : u ∈ c := Finset.mem_sdiff.mpr ⟨hxm hu_x, Finset.mem_singleton.not.mpr huv⟩
              have hu_VL : u ∈ V_L := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, c, List.mem_toFinset.mp hc_FL, hu_c⟩
              have hu_nVI : u ∉ V_I := fun hVI =>
                (Finset.mem_sdiff.mp hx_sd).2 (hx_vu.symm ▸ (Finset.mem_filter.mp hVI).2)
              have hRem2 : (c.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu_c, hc3]
              rw [← hRem2]
              symm
              refine Finset.card_bij (fun w _ => ({v, u, w} : Finset (Fin K.n))) ?_ ?_ ?_
              · intro w hw
                rcases Finset.mem_erase.mp hw with ⟨hwu, hw_c⟩
                have hwv : w ≠ v := fun h => hv_nc (h ▸ hw_c)
                let s := ({u, w} : Finset (Fin K.n))
                have hs2 : s.card = 2 := Finset.card_pair hwu.symm
                have hsc : s ⊆ c := Finset.insert_subset_iff.mpr ⟨hu_c, Finset.singleton_subset_iff.mpr hw_c⟩
                have hs_EL : s ∈ E_L := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hs2, c, List.mem_toFinset.mp hc_FL, hsc⟩
                have hs_nEI : s ∉ E_I := fun hEI =>
                  hu_nVI (hEI_sub_VI s hEI (Finset.mem_insert_self u {w}))
                have hv_ns : v ∉ s := by simp [s, huv.symm, hwv.symm]
                have h3_vuw : ({v, u, w} : Finset _).card = 3 := by
                  change (insert v s).card = 3
                  rw [Finset.card_insert_of_notMem hv_ns, hs2]
                have hsub_m : ({v, u, w} : Finset _) ⊆ m := Finset.insert_subset_iff.mpr
                  ⟨hv_m, hsc.trans Finset.sdiff_subset⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, Finset.insert_nonempty v s, t_m, ht_m, hsub_m.trans hmt_m⟩,
                    fun hI => hs_nEI (Finset.mem_filter.mpr ⟨hs_EL, hI⟩)⟩,
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s),
                     fun h => by rw [← h] at h3_vuw; simp at h3_vuw⟩⟩, h3_vuw⟩, hsub_m⟩, ?_⟩
                rw [hx_vu]
                intro z hz
                rcases Finset.mem_insert.mp hz with hzv | hzu
                · rw [hzv]; exact Finset.mem_insert_self v {u, w}
                · rw [Finset.mem_singleton.mp hzu]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_self u {w})
              · intro w₁ hw₁ w₂ hw₂ hEq
                have hw1_u : w₁ ≠ u := (Finset.mem_erase.mp hw₁).1
                have hw1_v : w₁ ≠ v := fun h => hv_nc (h ▸ (Finset.mem_erase.mp hw₁).2)
                have h1 : w₁ ∈ ({v, u, w₂} : Finset _) :=
                  hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁))
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                rcases h1 with rfl | rfl | rfl
                · exact absurd rfl hw1_v
                · exact absurd rfl hw1_u
                · rfl
              · intro y hy
                rcases Finset.mem_filter.mp hy with ⟨hy_Whi, hxy⟩
                rcases Finset.mem_filter.mp hy_Whi with ⟨hy_U3, hym⟩
                have hy_3 : y.card = 3 := (Finset.mem_filter.mp hy_U3).2
                have hc_yd : (y \ x).card = 1 := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxy, hy_3, hx_2]
                obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_yd
                have hw_in : w ∈ y \ x := hw_eq ▸ Finset.mem_singleton_self w
                rcases Finset.mem_sdiff.mp hw_in with ⟨hw_y, hw_nx⟩
                have hw_not_vu : w ≠ v ∧ w ≠ u := by
                  rw [hx_vu] at hw_nx; simpa [Finset.mem_insert, Finset.mem_singleton] using hw_nx
                have hy_eq : {v, u, w} = y := by
                  have hU := Finset.union_sdiff_of_subset hxy
                  rw [hw_eq, hx_vu] at hU
                  ext z; rw [← hU]; simp
                exact ⟨w, Finset.mem_erase.mpr ⟨hw_not_vu.2,
                  Finset.mem_sdiff.mpr ⟨hym hw_y, Finset.mem_singleton.not.mpr hw_not_vu.1⟩⟩, hy_eq⟩
            rw [hFiltSplit, hTwoLevelDeg2Chains W_lo W_hi 2
              (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
              (fun y hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2)
              hDeg2_Wlo, hWlo_card, hWhi_card]
            have hEL_sub_c : E_L.filter (fun s => s ⊆ c) = c.powersetCard 2 := by
              ext s; simp only [E_L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
              exact ⟨fun ⟨⟨hs2, _⟩, hsc⟩ => ⟨hsc, hs2⟩,
                fun ⟨hsc, hs2⟩ => ⟨⟨hs2, c, List.mem_toFinset.mp hc_FL, hsc⟩, hsc⟩⟩
            have hELc_3 : (E_L.filter (fun s => s ⊆ c)).card = 3 := by
              rw [hEL_sub_c, Finset.card_powersetCard, hc3]; rfl
            have hSplitEc : ((E_L \ E_I).filter (fun s => s ⊆ c)).card +
                (E_I.filter (fun s => s ⊆ c)).card = 3 := by
              rw [← hELc_3]
              have h1 : (E_L \ E_I).filter (fun s => s ⊆ c) =
                  (E_L.filter (fun s => s ⊆ c)).filter (fun s => ¬ s ∈ E_I) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
              have h2 : E_I.filter (fun s => s ⊆ c) =
                  (E_L.filter (fun s => s ⊆ c)).filter (fun s => s ∈ E_I) := by
                ext s; simp only [E_I, Finset.mem_filter]; tauto
              rw [h1, h2, add_comm]
              exact Finset.card_filter_add_card_filter_not _
            have hCardC : (c \ V_I).card + (c ∩ V_I).card = 3 := by
              rw [Finset.card_sdiff, Finset.inter_comm, hc3]
              have := Finset.card_le_card (Finset.inter_subset_left (s₁ := c) (s₂ := V_I))
              omega
            dsimp only [c] at hSplitEc hCardC ⊢
            omega
        rw [hBij4, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have hSumCV : ∑ c ∈ F_L, ((c ∩ V_I).card : ℤ) =
            ∑ u ∈ V_I, ((F_L.filter (fun c => u ∈ c)).card : ℤ) := by
          have h1 : ∀ c ∈ F_L, ((c ∩ V_I).card : ℤ) = ∑ u ∈ V_I, if u ∈ c then (1 : ℤ) else 0 := by
            intro c _
            have : V_I.filter (fun u => u ∈ c) = c ∩ V_I := by ext u; simp [and_comm]
            rw [← this, Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hSumCE : ∑ c ∈ F_L, ((E_I.filter (fun s => s ⊆ c)).card : ℤ) = (E_I.card : ℤ) := by
          have h1 : ∀ c ∈ F_L, ((E_I.filter (fun s => s ⊆ c)).card : ℤ) =
              ∑ s ∈ E_I, if s ⊆ c then (1 : ℤ) else 0 := by
            intro c _; rw [Finset.card_filter, Nat.cast_sum]
            simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          have hEachS : ∀ s ∈ E_I, (∑ c ∈ F_L, if s ⊆ c then (1 : ℤ) else 0) = 1 := by
            intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hs_EL, hins_I⟩
            obtain ⟨hs2, hv_ns, _⟩ := hEL_prop s hs_EL
            have hins_3 : (insert v s).card = 3 := by rw [Finset.card_insert_of_notMem hv_ns, hs2]
            rcases (hUpwardI₀ (insert v s)
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s))).mp hins_I with ⟨f, hf, hsub_f⟩
            have hins_eq_f : insert v s = f :=
              Finset.eq_of_subset_of_card_le hsub_f (by rw [hDisk.2.2.1 f hf, hins_3])
            have hfb : K.isBdryFace (insert v s) := hins_eq_f.symm ▸ hFaces f hf
            obtain ⟨t_s, hts_eq⟩ := List.length_eq_one_iff.mp hfb.2
            have hts_mem : t_s ∈ K.tets.filter (fun t => decide (insert v s ⊆ tetFinset t)) := by
              rw [hts_eq]; exact List.mem_singleton_self _
            rcases List.mem_filter.mp hts_mem with ⟨hts_K, hsub_ts_b⟩
            have hsub_ts : insert v s ⊆ tetFinset t_s := of_decide_eq_true hsub_ts_b
            have hFiltOne : F_L.filter (fun c => s ⊆ c) = {tetFinset t_s \ {v}} := by
              ext c; simp only [F_L, lkTris, Finset.mem_filter, List.mem_toFinset, List.mem_map,
                List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨t, ⟨ht, hvt⟩, rfl⟩, hsc⟩
                have hins_t : insert v s ⊆ tetFinset t := Finset.insert_subset_iff.mpr
                  ⟨hvt, hsc.trans Finset.sdiff_subset⟩
                have ht_in : t ∈ K.tets.filter (fun t => decide (insert v s ⊆ tetFinset t)) :=
                  List.mem_filter.mpr ⟨ht, decide_eq_true hins_t⟩
                rw [hts_eq] at ht_in
                rw [List.mem_singleton.mp ht_in]
              · rintro rfl
                exact ⟨⟨t_s, ⟨hts_K, hsub_ts (Finset.mem_insert_self v s)⟩, rfl⟩,
                  fun x hx => Finset.mem_sdiff.mpr ⟨hsub_ts (Finset.mem_insert_of_mem hx),
                    Finset.mem_singleton.not.mpr fun h => hv_ns (h ▸ hx)⟩⟩
            rw [← Finset.sum_filter, hFiltOne, Finset.sum_singleton]
          rw [Finset.sum_congr rfl hEachS, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hSumCV, hSumCE]; ring
      
      have hDegDiff : ∀ u ∈ V_I,
          ((E_L.filter (fun s => u ∈ s)).card : ℤ) =
          ((F_L.filter (fun c => u ∈ c)).card : ℤ) + 1 := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_VL, hvu_I⟩
        have huv : u ≠ v := hVL_nv u hu_VL
        let e := ({v, u} : Finset (Fin K.n))
        have he2 : e.card = 2 := Finset.card_pair huv.symm
        rcases (hUpwardI₀ e (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}))).mp hvu_I
          with ⟨f_e, hf_e, hef_e⟩
        obtain ⟨t_e, ht_e, hfe_te⟩ := hBdryHasTet f_e (hFaces f_e hf_e)
        let lkEdges_e := (K.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts_e := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_e, w ∈ s)
        have hLk_e := (hVal.2.2.2.2.2.2.2.1 e he2
          ⟨Finset.card_pos.mp (by omega), t_e, ht_e, hef_e.trans hfe_te⟩).2.1
          ⟨f_e, hFaces f_e hf_e, hef_e⟩
        have hNd_e : lkEdges_e.Nodup := hNodupMapSdiff e
        have hCardSub_e : ∀ s ∈ lkEdges_e, s.card = 2 ∧ s ⊆ lkVerts_e := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨t, ht_f, rfl⟩
          rcases List.mem_filter.mp ht_f with ⟨ht, het_b⟩
          refine ⟨by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (of_decide_eq_true het_b),
            hTetCard4 t ht, he2],
            fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ e, hs, hw⟩⟩
        obtain ⟨_, hVE_eq⟩ := hPathLink lkVerts_e lkEdges_e hNd_e hCardSub_e hLk_e.1 hLk_e.2
        have hCardEL_u : (E_L.filter (fun s => u ∈ s)).card = lkVerts_e.card := by
          symm
          refine Finset.card_bij (fun w _ => ({u, w} : Finset (Fin K.n))) ?_ ?_ ?_
          · intro w hw
            rcases (Finset.mem_filter.mp hw).2 with ⟨s₀, hs₀, hws0⟩
            rcases List.mem_map.mp hs₀ with ⟨t, ht_f, hst⟩
            rcases List.mem_filter.mp ht_f with ⟨ht, het_b⟩
            have het : e ⊆ tetFinset t := of_decide_eq_true het_b
            have hw_sd : w ∈ tetFinset t \ e := hst ▸ hws0
            rcases Finset.mem_sdiff.mp hw_sd with ⟨hwt, hw_ne⟩
            have hwu : w ≠ u := fun h => hw_ne (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            have hwv : w ≠ v := fun h => hw_ne (h ▸ Finset.mem_insert_self v {u})
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair hwu.symm, tetFinset t \ {v},
              List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (het (Finset.mem_insert_self v {u}))⟩, rfl⟩,
              Finset.insert_subset_iff.mpr
                ⟨Finset.mem_sdiff.mpr ⟨het (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
                  Finset.mem_singleton.not.mpr huv⟩,
                 Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hwt, Finset.mem_singleton.not.mpr hwv⟩)⟩⟩,
              Finset.mem_insert_self u {w}⟩
          · intro w₁ hw₁ w₂ _ hEq
            rcases (Finset.mem_filter.mp hw₁).2 with ⟨s₁, hs₁, hw₁_s⟩
            rcases List.mem_map.mp hs₁ with ⟨t₁, _, hst1⟩
            have hw1_ne : w₁ ∉ e := (Finset.mem_sdiff.mp (hst1 ▸ hw₁_s)).2
            have hw1_u : w₁ ≠ u := fun h => hw1_ne (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁))
              with rfl | h12
            · exact absurd rfl hw1_u
            · exact Finset.mem_singleton.mp h12
          · intro s hs
            rcases Finset.mem_filter.mp hs with ⟨hs_EL, hus⟩
            obtain ⟨hs2, hv_ns, _⟩ := hEL_prop s hs_EL
            rcases (Finset.mem_filter.mp hs_EL).2.2 with ⟨c, hc, hsc⟩
            rcases List.mem_map.mp hc with ⟨t, ht_f, hct⟩
            rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
              (show (s.erase u).card = 1 by rw [Finset.card_erase_of_mem hus, hs2])
            have hw_er : w ∈ s.erase u := hw_eq ▸ Finset.mem_singleton_self w
            rcases Finset.mem_erase.mp hw_er with ⟨hwu, hws⟩
            have hs_uw : {u, w} = s := by rw [← Finset.insert_erase hus, hw_eq]
            have het : e ⊆ tetFinset t := Finset.insert_subset_iff.mpr
              ⟨of_decide_eq_true hvt_b, Finset.singleton_subset_iff.mpr
                (Finset.sdiff_subset ((hct ▸ hsc) hus))⟩
            have hw_sd : w ∈ tetFinset t \ e := Finset.mem_sdiff.mpr
              ⟨Finset.sdiff_subset ((hct ▸ hsc) hws), fun hwe => by
                rcases Finset.mem_insert.mp hwe with rfl | hwu'
                · exact hv_ns hws
                · exact hwu (Finset.mem_singleton.mp hwu')⟩
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, tetFinset t \ e,
              List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true het⟩, rfl⟩, hw_sd⟩, hs_uw⟩
        have hCardFL_u : (F_L.filter (fun c => u ∈ c)).card = lkEdges_e.length := by
          rw [← List.toFinset_card_of_nodup hNd_e]
          symm
          refine Finset.card_bij (fun s _ => insert u s) ?_ ?_ ?_
          · intro s hs
            rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨t, ht_f, hst⟩
            rcases List.mem_filter.mp ht_f with ⟨ht, het_b⟩
            have het : e ⊆ tetFinset t := of_decide_eq_true het_b
            have hins_eq : insert u s = tetFinset t \ {v} := by
              rw [← hst]; ext z
              simp only [e, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro (hzu | ⟨hzt, hzn⟩)
                · rw [hzu]; exact ⟨het (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)), huv⟩
                · exact ⟨hzt, fun hzv => hzn (Or.inl hzv)⟩
              · rintro ⟨hzt, hzv⟩
                by_cases hzu : z = u
                · exact Or.inl hzu
                · exact Or.inr ⟨hzt, not_or.mpr ⟨hzv, hzu⟩⟩
            rw [hins_eq]
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (het (Finset.mem_insert_self v {u}))⟩, rfl⟩),
              Finset.mem_sdiff.mpr ⟨het (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
                Finset.mem_singleton.not.mpr huv⟩⟩
          · intro s₁ hs₁ s₂ hs₂ hEq
            have hu1 : u ∉ s₁ := by
              rcases List.mem_map.mp (List.mem_toFinset.mp hs₁) with ⟨t, _, rfl⟩
              exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            have hu2 : u ∉ s₂ := by
              rcases List.mem_map.mp (List.mem_toFinset.mp hs₂) with ⟨t, _, rfl⟩
              exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
            have h := congr_arg (fun z => z.erase u) hEq
            simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using h
          · intro c hc
            rcases Finset.mem_filter.mp hc with ⟨hc_FL, huc⟩
            rcases List.mem_map.mp (List.mem_toFinset.mp hc_FL) with ⟨t, ht_f, hct⟩
            rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
            have hvt : v ∈ tetFinset t := of_decide_eq_true hvt_b
            have hut : u ∈ tetFinset t := Finset.sdiff_subset (hct ▸ huc)
            have het : e ⊆ tetFinset t := Finset.insert_subset_iff.mpr
              ⟨hvt, Finset.singleton_subset_iff.mpr hut⟩
            have her_eq : c.erase u = tetFinset t \ e := by
              rw [← hct]; ext z
              simp only [e, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              tauto
            exact ⟨c.erase u, her_eq ▸ List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true het⟩, rfl⟩),
              Finset.insert_erase huc⟩
        rw [hCardEL_u, hCardFL_u, hVE_eq, Nat.cast_add, Nat.cast_one]
      have hSumDegDiff : ∑ u ∈ V_I, ((E_L.filter (fun s => u ∈ s)).card : ℤ) =
          (∑ u ∈ V_I, ((F_L.filter (fun c => u ∈ c)).card : ℤ)) + (V_I.card : ℤ) := by
        rw [Finset.sum_congr rfl hDegDiff, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      dsimp only [U₂, U₃, U₄] at hSumU2 hSumU3 hSumU4
      rw [hSumU2, hSumU3, hSumU4, hFL_card]
      linarith [hChiLk, hSumDegDiff]

  
  have hJoin : (∑ α ∈ sje_sdIntChains K.n tris_D, (-1 : ℤ) ^ α.card) +
      (∑ γ ∈ sje_sdMixedChains3 K_c tris_D, (-1 : ℤ) ^ γ.card) = 0 := by
    let F_hit := (sje_sdSimplexChains3 K_c).filter (fun γ => (γ ∩ I₀).Nonempty)
    have hSplit1 : F_hit.filter (fun γ => (γ \ I₀).Nonempty) = sje_sdMixedChains3 K_c tris_D := by
      ext γ
      rw [Finset.mem_filter]
      change (γ ∈ F_hit ∧ (γ \ I₀).Nonempty) ↔ γ ∈ sje_sdMixedChains3 K_c tris_D
      simp only [F_hit, sje_sdMixedChains3, Finset.mem_filter, hI₀_def]
      tauto
    have hSplit2 : F_hit.filter (fun γ => ¬ (γ \ I₀).Nonempty) = sje_sdIntChains K.n tris_D := by
      ext γ
      simp only [F_hit, sje_sdSimplexChains3, sje_sdIntChains, Finset.mem_filter,
        Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
      rw [← hI₀_def]
      constructor
      · rintro ⟨⟨⟨_, hne, hcmp, _⟩, _⟩, hsub_I⟩
        exact ⟨hsub_I, hne, hcmp⟩
      · rintro ⟨hsub_I, hne, hcmp⟩
        obtain ⟨hm_in, hm_sub⟩ := hMaxChain γ hne hcmp
        let m := γ.biUnion id
        have hm_I : m ∈ I₀ := hsub_I hm_in
        rw [hI₀_def] at hm_I
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm_I).1).2 with ⟨_, f, hf, hmf⟩
        obtain ⟨t, ht, hft⟩ := hBdryHasTet f (hFaces f hf)
        refine ⟨⟨⟨fun a ha => (hI₀_comb a (hsub_I ha)).1, hne, hcmp,
          t, ht, fun a ha => (hm_sub a ha).trans (hmf.trans hft)⟩, ?_⟩, hsub_I⟩
        rwa [Finset.inter_eq_left.mpr hsub_I]
    have hSumHit : (∑ α ∈ sje_sdIntChains K.n tris_D, (-1 : ℤ) ^ α.card) +
        (∑ γ ∈ sje_sdMixedChains3 K_c tris_D, (-1 : ℤ) ^ γ.card) =
        ∑ γ ∈ F_hit, (-1 : ℤ) ^ γ.card := by
      rw [← hSplit1, ← hSplit2, add_comm]
      exact Finset.sum_filter_add_sum_filter_not F_hit (fun γ => (γ \ I₀).Nonempty) _
    rw [hSumHit]
    have hMapsHit : ∀ γ ∈ F_hit, γ ∩ I₀ ∈ sje_sdIntChains K.n tris_D := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγ_s, hne_i⟩
      rcases Finset.mem_filter.mp hγ_s with ⟨_, _, hcmp, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hI₀_def ▸ Finset.inter_subset_right),
        hne_i, fun a ha b hb => hcmp a (Finset.mem_of_mem_inter_left ha) b (Finset.mem_of_mem_inter_left hb)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hMapsHit]
    refine Finset.sum_eq_zero fun α hα => ?_
    rcases Finset.mem_filter.mp hα with ⟨hα_pow, hα_ne, hα_cmp⟩
    have hα_sub : α ⊆ I₀ := hI₀_def.symm ▸ Finset.mem_powerset.mp hα_pow
    obtain ⟨σ_min, hmin_in, hmin_le⟩ := Finset.exists_min_image α Finset.card hα_ne
    obtain ⟨σ_max, hmax_in, hmax_ge⟩ := Finset.exists_max_image α Finset.card hα_ne
    have hBound_α : ∀ a ∈ α, σ_min ⊆ a ∧ a ⊆ σ_max := by
      intro a ha
      refine ⟨?_, ?_⟩
      · rcases hα_cmp σ_min hmin_in a ha with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 (hmin_le a ha)).symm.subset
      · rcases hα_cmp a ha σ_max hmax_in with h1 | h2
        · exact h1
        · exact (Finset.eq_of_subset_of_card_le h2 (hmax_ge a ha)).symm.subset
    let P_low := (combSimplices K_c \ I₀).powerset.filter (fun β₁ =>
      (∀ x ∈ β₁, x ⊂ σ_min) ∧ (∀ x ∈ β₁, ∀ y ∈ β₁, x ⊆ y ∨ y ⊆ x))
    let Q_up := sje_sdUpperChains3 K_c tris_D σ_max
    have hFibEq : ∑ γ ∈ F_hit.filter (fun γ => γ ∩ I₀ = α), (-1 : ℤ) ^ γ.card =
        ∑ p ∈ P_low ×ˢ Q_up,
          (-1 : ℤ) ^ α.card * ((-1 : ℤ) ^ p.1.card * (-1 : ℤ) ^ p.2.card) := by
      symm
      refine Finset.sum_bij'
        (fun p _ => p.1 ∪ α ∪ p.2)
        (fun γ _ => ((γ \ I₀).filter (· ⊂ σ_min), (γ \ I₀).filter (σ_max ⊂ ·)))
        ?_ ?_ ?_ ?_ ?_
      · intro ⟨β₁, β₂⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hβ₁, hβ₂⟩
        rcases Finset.mem_filter.mp hβ₁ with ⟨hβ₁_pow, hβ₁_lt, hβ₁_cmp⟩
        rcases Finset.mem_filter.mp hβ₂ with ⟨hβ₂_pow, hβ₂_gt, hβ₂_cmp, t, ht, hmax_t, hβ₂_t⟩
        have hβ₁_sub := Finset.mem_powerset.mp hβ₁_pow
        have hβ₂_sub : β₂ ⊆ combSimplices K_c \ I₀ := hI₀_def.symm ▸ Finset.mem_powerset.mp hβ₂_pow
        have hSubComb : β₁ ∪ α ∪ β₂ ⊆ combSimplices K_c := by
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · rcases Finset.mem_union.mp hz1 with hz_l | hz_a
            · exact (Finset.mem_sdiff.mp (hβ₁_sub hz_l)).1
            · exact (hI₀_comb z (hα_sub hz_a)).1
          · exact (Finset.mem_sdiff.mp (hβ₂_sub hz2)).1
        have hCmpAll : ∀ a ∈ β₁ ∪ α ∪ β₂, ∀ b ∈ β₁ ∪ α ∪ β₂, a ⊆ b ∨ b ⊆ a := by
          intro a ha b hb
          simp only [Finset.mem_union] at ha hb
          rcases ha with (ha1 | ha_a) | ha2 <;>
            rcases hb with (hb1 | hb_a) | hb2
          · exact hβ₁_cmp a ha1 b hb1
          · exact Or.inl ((hβ₁_lt a ha1).subset.trans (hBound_α b hb_a).1)
          · exact Or.inl (((hβ₁_lt a ha1).subset.trans (hBound_α σ_max hmax_in).1).trans (hβ₂_gt b hb2).subset)
          · exact Or.inr ((hβ₁_lt b hb1).subset.trans (hBound_α a ha_a).1)
          · exact hα_cmp a ha_a b hb_a
          · exact Or.inl ((hBound_α a ha_a).2.trans (hβ₂_gt b hb2).subset)
          · exact Or.inr (((hβ₁_lt b hb1).subset.trans (hBound_α σ_max hmax_in).1).trans (hβ₂_gt a ha2).subset)
          · exact Or.inr ((hBound_α b hb_a).2.trans (hβ₂_gt a ha2).subset)
          · exact hβ₂_cmp a ha2 b hb2
        have hTetAll : ∀ z ∈ β₁ ∪ α ∪ β₂, z ⊆ tetFinset t := by
          intro z hz
          simp only [Finset.mem_union] at hz
          rcases hz with (hz1 | hz_a) | hz2
          · exact ((hβ₁_lt z hz1).subset.trans (hBound_α σ_max hmax_in).1).trans hmax_t
          · exact (hBound_α z hz_a).2.trans hmax_t
          · exact hβ₂_t z hz2
        have hInterEq : (β₁ ∪ α ∪ β₂) ∩ I₀ = α := by
          ext z; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(hz1 | hz_a) | hz2, hz_I⟩
            · exact absurd hz_I (Finset.mem_sdiff.mp (hβ₁_sub hz1)).2
            · exact hz_a
            · exact absurd hz_I (Finset.mem_sdiff.mp (hβ₂_sub hz2)).2
          · intro hz_a; exact ⟨Or.inl (Or.inr hz_a), hα_sub hz_a⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hSubComb, ⟨σ_min, Finset.mem_union_left _ (Finset.mem_union_right _ hmin_in)⟩,
            hCmpAll, t, ht, hTetAll⟩, by dsimp only; rw [hInterEq]; exact hα_ne⟩, hInterEq⟩
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_hit, hγ_eq⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hγ_hit).1 with ⟨hγ_pow, _, hγ_cmp, t, ht, hγ_t⟩
        have hγ_sub := Finset.mem_powerset.mp hγ_pow
        have hmax_γ : σ_max ∈ γ := Finset.mem_of_mem_inter_left (hγ_eq ▸ hmax_in)
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun z hz => ?_,
            fun z hz => (Finset.mem_filter.mp hz).2, fun x hx y hy =>
              hγ_cmp x (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
                y (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1⟩
          rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1 with ⟨hz_γ, hz_nI⟩
          exact Finset.mem_sdiff.mpr ⟨hγ_sub hz_γ, hz_nI⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun z hz => ?_,
            fun z hz => (Finset.mem_filter.mp hz).2,
            fun x hx y hy => hγ_cmp x (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
              y (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1,
            t, ht, hγ_t σ_max hmax_γ,
            fun z hz => hγ_t z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1⟩
          rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1 with ⟨hz_γ, hz_nI⟩
          exact hI₀_def ▸ Finset.mem_sdiff.mpr ⟨hγ_sub hz_γ, hz_nI⟩
      · intro ⟨β₁, β₂⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hβ₁, hβ₂⟩
        rcases Finset.mem_filter.mp hβ₁ with ⟨hβ₁_pow, hβ₁_lt, _⟩
        rcases Finset.mem_filter.mp hβ₂ with ⟨hβ₂_pow, hβ₂_gt, _⟩
        have hβ₁_sub := Finset.mem_powerset.mp hβ₁_pow
        have hβ₂_sub : β₂ ⊆ combSimplices K_c \ I₀ := hI₀_def.symm ▸ Finset.mem_powerset.mp hβ₂_pow
        have hSdiffEq : (β₁ ∪ α ∪ β₂) \ I₀ = β₁ ∪ β₂ := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨(hz1 | hz_a) | hz2, hz_nI⟩
            · exact Or.inl hz1
            · exact absurd (hα_sub hz_a) hz_nI
            · exact Or.inr hz2
          · rintro (hz1 | hz2)
            · exact ⟨Or.inl (Or.inl hz1), (Finset.mem_sdiff.mp (hβ₁_sub hz1)).2⟩
            · exact ⟨Or.inr hz2, (Finset.mem_sdiff.mp (hβ₂_sub hz2)).2⟩
        have hmin_max : σ_min ⊆ σ_max := (hBound_α σ_min hmin_in).2
        ext z <;> simp only [hSdiffEq, Finset.mem_filter, Finset.mem_union]
        · constructor
          · rintro ⟨hz1 | hz2, hlt⟩
            · exact hz1
            · exact absurd (lt_of_le_of_lt (hmin_max.trans (hβ₂_gt z hz2).subset) hlt) (lt_irrefl _)
          · intro hz1; exact ⟨Or.inl hz1, hβ₁_lt z hz1⟩
        · constructor
          · rintro ⟨hz1 | hz2, hgt⟩
            · exact absurd (lt_of_lt_of_le (hgt.trans (hβ₁_lt z hz1)) hmin_max) (lt_irrefl _)
            · exact hz2
          · intro hz2; exact ⟨Or.inr hz2, hβ₂_gt z hz2⟩
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_hit, hγ_eq⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hγ_hit).1 with ⟨_, _, hγ_cmp, _⟩
        have hmin_γ : σ_min ∈ γ := Finset.mem_of_mem_inter_left (hγ_eq ▸ hmin_in)
        have hmax_γ : σ_max ∈ γ := Finset.mem_of_mem_inter_left (hγ_eq ▸ hmax_in)
        ext z
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ((⟨⟨hz, _⟩, _⟩ | hz_a) | ⟨⟨hz, _⟩, _⟩)
          · exact hz
          · exact Finset.mem_of_mem_inter_left (hγ_eq ▸ hz_a)
          · exact hz
        · intro hz
          by_cases hz_I : z ∈ I₀
          · exact Or.inl (Or.inr (hγ_eq ▸ Finset.mem_inter.mpr ⟨hz, hz_I⟩))
          · rcases hγ_cmp z hz σ_min hmin_γ with h_le_min | h_ge_min
            · have hne_min : z ≠ σ_min := fun h => hz_I (h ▸ hα_sub hmin_in)
              exact Or.inl (Or.inl ⟨⟨hz, hz_I⟩, Finset.ssubset_iff_subset_ne.mpr ⟨h_le_min, hne_min⟩⟩)
            · rcases hγ_cmp σ_max hmax_γ z hz with h_ge_max | h_le_max
              · have hne_max : σ_max ≠ z := fun h => hz_I (h ▸ hα_sub hmax_in)
                exact Or.inr ⟨⟨hz, hz_I⟩, Finset.ssubset_iff_subset_ne.mpr ⟨h_ge_max, hne_max⟩⟩
              · exact absurd (hI₀_convex (hα_sub hmin_in) (hα_sub hmax_in) h_ge_min h_le_max) hz_I
      · intro ⟨β₁, β₂⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hβ₁, hβ₂⟩
        rcases Finset.mem_filter.mp hβ₁ with ⟨hβ₁_pow, hβ₁_lt, _⟩
        rcases Finset.mem_filter.mp hβ₂ with ⟨hβ₂_pow, hβ₂_gt, _⟩
        have hβ₁_sub := Finset.mem_powerset.mp hβ₁_pow
        have hβ₂_sub : β₂ ⊆ combSimplices K_c \ I₀ := hI₀_def.symm ▸ Finset.mem_powerset.mp hβ₂_pow
        have hmin_max : σ_min ⊆ σ_max := (hBound_α σ_min hmin_in).2
        have hDisj1 : Disjoint β₁ α := Finset.disjoint_left.mpr fun z hz1 hz_a =>
          (Finset.mem_sdiff.mp (hβ₁_sub hz1)).2 (hα_sub hz_a)
        have hDisj2 : Disjoint (β₁ ∪ α) β₂ := Finset.disjoint_left.mpr fun z hz1a hz2 => by
          rcases Finset.mem_union.mp hz1a with hz1 | hz_a
          · exact (hβ₂_gt z hz2).not_subset ((hβ₁_lt z hz1).subset.trans hmin_max)
          · exact (Finset.mem_sdiff.mp (hβ₂_sub hz2)).2 (hα_sub hz_a)
        rw [Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
          pow_add, pow_add]
        ring
    rw [hFibEq, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [hUpper σ_max (hI₀_def ▸ hα_sub hmax_in)]
    simp
  
  have hInt : ∑ α ∈ sje_sdIntChains K.n tris_D, (-1 : ℤ) ^ α.card = -1 := by
    let D := sdDiskVerts K.n tris_D
    let C := sdBdryVerts K.n tris_D
    have hC_sub_D : C ⊆ D := by
      intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hσ_ne, e, he_b, hσe⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_b).1).2.2 with ⟨f, hf, hef⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_ne, f, hf, hσe.trans hef⟩
    let F_D := D.powerset.filter (fun γ => γ.Nonempty ∧ ∀ a ∈ γ, ∀ b ∈ γ, a ⊆ b ∨ b ⊆ a)
    
    have hSumFD : ∑ γ ∈ F_D, (-1 : ℤ) ^ γ.card = -1 := by
      rw [hChainSumByMax D]
      have hCardD : ∀ σ ∈ D, σ.card ∈ ({1, 2, 3} : Finset ℕ) := by
        intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨hσ_ne, f, hf, hσf⟩
        have hc1 : 1 ≤ σ.card := Finset.one_le_card.mpr hσ_ne
        have hc3 : σ.card ≤ 3 := (hDisk.2.2.1 f hf) ▸ Finset.card_le_card hσf
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hDownD : ∀ {σ τ : Finset (Fin K.n)}, σ ∈ D → τ.Nonempty → τ ⊂ σ → τ ∈ D := by
        intro σ τ hσ hτ_ne hτσ
        rcases (Finset.mem_filter.mp hσ).2.2 with ⟨f, hf, hσf⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_ne, f, hf, hτσ.subset.trans hσf⟩
      have hSubVal : ∀ σ ∈ D,
          - (∑ γ₀ ∈ (D.filter (· ⊂ σ)).powerset.filter
              (fun γ₀ => ∀ a ∈ γ₀, ∀ b ∈ γ₀, a ⊆ b ∨ b ⊆ a), (-1 : ℤ) ^ γ₀.card) =
          if σ.card = 1 then -1 else if σ.card = 2 then 1 else -1 := by
        intro σ hσ
        have hc_mem := hCardD σ hσ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with hc1 | hc2 | hc3
        · have hFiltEmpty : D.filter (· ⊂ σ) = ∅ := by
            ext τ; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hτ_D hτσ
            have := Finset.one_le_card.mpr (Finset.mem_filter.mp hτ_D).2.1
            have := Finset.card_lt_card hτσ; omega
          rw [hFiltEmpty, hUniformChains ∅ 1 (fun _ h => absurd h (Finset.notMem_empty _))]
          simp [hc1]
        · have hFiltEq : D.filter (· ⊂ σ) = σ.image (fun v => ({v} : Finset (Fin K.n))) := by
            ext τ; simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨hτ_D, hτσ⟩
              have h1 : 1 ≤ τ.card := Finset.one_le_card.mpr (Finset.mem_filter.mp hτ_D).2.1
              have hlt : τ.card < 2 := hc2 ▸ Finset.card_lt_card hτσ
              obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
              exact ⟨v, Finset.singleton_subset_iff.mp hτσ.subset, rfl⟩
            · rintro ⟨v, hv, rfl⟩
              have hssub : ({v} : Finset _) ⊂ σ := Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.singleton_subset_iff.mpr hv, fun h => by rw [← h] at hc2; simp at hc2⟩
              exact ⟨hDownD hσ (Finset.singleton_nonempty v) hssub, hssub⟩
          have hImgCard : (σ.image (fun v => ({v} : Finset (Fin K.n)))).card = 2 := by
            rw [Finset.card_image_of_injOn (fun u _ v _ h => Finset.singleton_injective h), hc2]
          rw [hFiltEq, hUniformChains _ 1 (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩; exact Finset.card_singleton v), hImgCard]
          simp [hc2]
        · let U_lo := σ.image (fun v => ({v} : Finset (Fin K.n)))
          let U_hi := σ.powersetCard 2
          have hFiltEq : D.filter (· ⊂ σ) = U_lo ∪ U_hi := by
            ext τ; simp only [U_lo, U_hi, Finset.mem_filter, Finset.mem_union,
              Finset.mem_image, Finset.mem_powersetCard]
            constructor
            · rintro ⟨hτ_D, hτσ⟩
              have h1 : 1 ≤ τ.card := Finset.one_le_card.mpr (Finset.mem_filter.mp hτ_D).2.1
              have hlt : τ.card < 3 := hc3 ▸ Finset.card_lt_card hτσ
              rcases (by omega : τ.card = 1 ∨ τ.card = 2) with h_c1 | h_c2
              · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h_c1
                exact Or.inl ⟨v, Finset.singleton_subset_iff.mp hτσ.subset, rfl⟩
              · exact Or.inr ⟨hτσ.subset, h_c2⟩
            · rintro (⟨v, hv, rfl⟩ | ⟨hτσ_sub, h_c2⟩)
              · have hssub : ({v} : Finset _) ⊂ σ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.singleton_subset_iff.mpr hv, fun h => by rw [← h] at hc3; simp at hc3⟩
                exact ⟨hDownD hσ (Finset.singleton_nonempty v) hssub, hssub⟩
              · have hssub : τ ⊂ σ := Finset.ssubset_iff_subset_ne.mpr
                  ⟨hτσ_sub, fun h => by rw [h] at h_c2; omega⟩
                exact ⟨hDownD hσ (Finset.card_pos.mp (by omega)) hssub, hssub⟩
          have hDeg2_σ : ∀ x ∈ U_lo, (U_hi.filter (fun y => x ⊆ y)).card = 2 := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have hRem2 : (σ.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hc3]
            rw [← hRem2]
            symm
            refine Finset.card_bij (fun w _ => ({u, w} : Finset (Fin K.n))) ?_ ?_ ?_
            · intro w hw
              rcases Finset.mem_erase.mp hw with ⟨hwu, hw_σ⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hwu.symm⟩,
                Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {w})⟩
              exact Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw_σ⟩
            · intro w₁ hw₁ w₂ hw₂ hEq
              have hne1 : w₁ ≠ u := (Finset.mem_erase.mp hw₁).1
              have hne2 : w₂ ≠ u := (Finset.mem_erase.mp hw₂).1
              have h1 : w₁ ∈ ({u, w₂} : Finset _) :=
                hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
              rcases Finset.mem_insert.mp h1 with rfl | h12
              · exact absurd rfl hne1
              · exact Finset.mem_singleton.mp h12
            · intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hy_hi, huy⟩
              rcases Finset.mem_powersetCard.mp hy_hi with ⟨hy_sub, hy_c2⟩
              have hu_y : u ∈ y := Finset.singleton_subset_iff.mp huy
              have hc_er : (y.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_y, hy_c2]
              obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_er
              have hw_er : w ∈ y.erase u := hw_eq ▸ Finset.mem_singleton_self w
              rcases Finset.mem_erase.mp hw_er with ⟨hwu, hw_y⟩
              refine ⟨w, Finset.mem_erase.mpr ⟨hwu, hy_sub hw_y⟩, ?_⟩
              rw [← Finset.insert_erase hu_y, hw_eq]
          have hLoCard : U_lo.card = 3 := by
            rw [Finset.card_image_of_injOn (fun u _ v _ h => Finset.singleton_injective h), hc3]
          have hHiCard : U_hi.card = 3 := by
            rw [Finset.card_powersetCard, hc3]; rfl
          rw [hFiltEq, hTwoLevelDeg2Chains U_lo U_hi 1
            (fun x hx => by rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩; exact Finset.card_singleton v)
            (fun y hy => (Finset.mem_powersetCard.mp hy).2) hDeg2_σ, hLoCard, hHiCard]
          simp [hc3]
      rw [Finset.sum_congr rfl hSubVal, ← Finset.sum_fiberwise_of_maps_to hCardD]
      have h12 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
      have h23 : (2 : ℕ) ≠ 3 := by decide
      rw [Finset.sum_insert h12, Finset.sum_pair h23]
      have hD1 : (D.filter (fun σ => σ.card = 1)).card = (surf2Verts K.n tris_D).card := by
        symm
        refine Finset.card_bij (fun v _ => ({v} : Finset (Fin K.n))) ?_ ?_ ?_
        · intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf, hvf⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.singleton_nonempty v, f, hf, Finset.singleton_subset_iff.mpr hvf⟩,
            Finset.card_singleton v⟩
        · intro u _ v _ h; exact Finset.singleton_injective h
        · intro σ hσ
          rcases Finset.mem_filter.mp hσ with ⟨hσ_D, hc1⟩
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
          rcases (Finset.mem_filter.mp hσ_D).2.2 with ⟨f, hf, hvf⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf,
            Finset.singleton_subset_iff.mp hvf⟩, rfl⟩
      have hD2 : D.filter (fun σ => σ.card = 2) = surf2Edges K.n tris_D := by
        ext σ; simp only [D, sdDiskVerts, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hex⟩, hc2⟩ => ⟨hc2, hex⟩,
          fun ⟨hc2, hex⟩ => ⟨⟨Finset.card_pos.mp (by omega), hex⟩, hc2⟩⟩
      have hD3 : D.filter (fun σ => σ.card = 3) = tris_D.toFinset := by
        ext σ; simp only [D, sdDiskVerts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨⟨_, f, hf, hσf⟩, hc3⟩
          exact (Finset.eq_of_subset_of_card_le hσf (by rw [hDisk.2.2.1 f hf, hc3])) ▸ hf
        · intro hf
          have hc3 := hDisk.2.2.1 σ hf
          exact ⟨⟨Finset.card_pos.mp (by omega), σ, hf, Finset.Subset.rfl⟩, hc3⟩
      have hS1 : ∑ σ ∈ D.filter (fun σ => σ.card = 1),
          (if σ.card = 1 then (-1 : ℤ) else if σ.card = 2 then 1 else -1) =
          -((surf2Verts K.n tris_D).card : ℤ) := by
        have hEq : ∑ σ ∈ D.filter (fun σ => σ.card = 1),
            (if σ.card = 1 then (-1 : ℤ) else if σ.card = 2 then 1 else -1) =
            ∑ _σ ∈ D.filter (fun σ => σ.card = 1), (-1 : ℤ) :=
          Finset.sum_congr rfl fun σ hσ => by simp [(Finset.mem_filter.mp hσ).2]
        rw [hEq, Finset.sum_const, nsmul_eq_mul, hD1]; ring
      have hS2 : ∑ σ ∈ D.filter (fun σ => σ.card = 2),
          (if σ.card = 1 then (-1 : ℤ) else if σ.card = 2 then 1 else -1) =
          ((surf2Edges K.n tris_D).card : ℤ) := by
        have hEq : ∑ σ ∈ D.filter (fun σ => σ.card = 2),
            (if σ.card = 1 then (-1 : ℤ) else if σ.card = 2 then 1 else -1) =
            ∑ _σ ∈ D.filter (fun σ => σ.card = 2), (1 : ℤ) :=
          Finset.sum_congr rfl fun σ hσ => by simp [(Finset.mem_filter.mp hσ).2]
        rw [hEq, Finset.sum_const, nsmul_eq_mul, hD2]; ring
      have hS3 : ∑ σ ∈ D.filter (fun σ => σ.card = 3),
          (if σ.card = 1 then (-1 : ℤ) else if σ.card = 2 then 1 else -1) =
          -(tris_D.length : ℤ) := by
        have hEq : ∑ σ ∈ D.filter (fun σ => σ.card = 3),
            (if σ.card = 1 then (-1 : ℤ) else if σ.card = 2 then 1 else -1) =
            ∑ _σ ∈ D.filter (fun σ => σ.card = 3), (-1 : ℤ) :=
          Finset.sum_congr rfl fun σ hσ => by simp [(Finset.mem_filter.mp hσ).2]
        rw [hEq, Finset.sum_const, nsmul_eq_mul, hD3, List.toFinset_card_of_nodup hDisk.2.1]; ring
      rw [hS1, hS2, hS3]
      linarith [hDisk.2.2.2.2.2.2.2.2]
    
    have hSplitFD : F_D.filter (fun γ => ¬ (γ ∩ C).Nonempty) = sje_sdIntChains K.n tris_D := by
      ext γ
      simp only [F_D, sje_sdIntChains, D, C, sdIntVerts, Finset.mem_filter, Finset.mem_powerset,
        Finset.not_nonempty_iff_eq_empty]
      constructor
      · rintro ⟨⟨hsub_D, hne, hcmp⟩, hemp⟩
        refine ⟨fun a ha => Finset.mem_sdiff.mpr ⟨hsub_D ha, fun ha_C => ?_⟩, hne, hcmp⟩
        exact absurd (Finset.mem_inter.mpr ⟨ha, ha_C⟩) (hemp ▸ Finset.notMem_empty a)
      · rintro ⟨hsub_I, hne, hcmp⟩
        refine ⟨⟨fun a ha => (Finset.mem_sdiff.mp (hsub_I ha)).1, hne, hcmp⟩, ?_⟩
        ext a; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro ha ha_C
        exact (Finset.mem_sdiff.mp (hsub_I ha)).2 ha_C
    have hSumBdry0 : ∑ γ ∈ F_D.filter (fun γ => (γ ∩ C).Nonempty), (-1 : ℤ) ^ γ.card = 0 := by
      let F_C := C.powerset.filter (fun α_C => α_C.Nonempty ∧ ∀ a ∈ α_C, ∀ b ∈ α_C, a ⊆ b ∨ b ⊆ a)
      have hMapsC : ∀ γ ∈ F_D.filter (fun γ => (γ ∩ C).Nonempty), γ ∩ C ∈ F_C := by
        intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_FD, hne_C⟩
        rcases Finset.mem_filter.mp hγ_FD with ⟨_, _, hcmp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          hne_C, fun a ha b hb => hcmp a (Finset.mem_of_mem_inter_left ha) b (Finset.mem_of_mem_inter_left hb)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hMapsC]
      refine Finset.sum_eq_zero fun α_C hα_C => ?_
      rcases Finset.mem_filter.mp hα_C with ⟨hα_C_pow, hα_C_ne, hα_C_cmp⟩
      have hα_C_sub : α_C ⊆ C := Finset.mem_powerset.mp hα_C_pow
      obtain ⟨hc_max_in, hc_max_sub⟩ := hMaxChain α_C hα_C_ne hα_C_cmp
      let c_max := α_C.biUnion id
      have hc_max_C : c_max ∈ C := hα_C_sub hc_max_in
      let U_c := I₀.filter (fun b => c_max ⊂ b)
      let Q_c := U_c.powerset.filter (fun β => ∀ x ∈ β, ∀ y ∈ β, x ⊆ y ∨ y ⊆ x)
      have hFibC : ∑ γ ∈ (F_D.filter (fun γ => (γ ∩ C).Nonempty)).filter (fun γ => γ ∩ C = α_C),
          (-1 : ℤ) ^ γ.card = (-1 : ℤ) ^ α_C.card * ∑ β ∈ Q_c, (-1 : ℤ) ^ β.card := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij' (fun β _ => α_C ∪ β) (fun γ _ => γ \ C) ?_ ?_ ?_ ?_ ?_
        · intro β hβ
          rcases Finset.mem_filter.mp hβ with ⟨hβ_pow, hβ_cmp⟩
          have hβ_sub := Finset.mem_powerset.mp hβ_pow
          have hSubD : α_C ∪ β ⊆ D := by
            intro z hz
            rcases Finset.mem_union.mp hz with hz_a | hz_b
            · exact hC_sub_D (hα_C_sub hz_a)
            · exact (Finset.mem_sdiff.mp (hI₀_def ▸ (Finset.mem_filter.mp (hβ_sub hz_b)).1)).1
          have hCmpU : ∀ a ∈ α_C ∪ β, ∀ b ∈ α_C ∪ β, a ⊆ b ∨ b ⊆ a := by
            intro a ha b hb
            rcases Finset.mem_union.mp ha with ha_a | ha_b <;>
              rcases Finset.mem_union.mp hb with hb_a | hb_b
            · exact hα_C_cmp a ha_a b hb_a
            · exact Or.inl ((hc_max_sub a ha_a).trans (Finset.mem_filter.mp (hβ_sub hb_b)).2.subset)
            · exact Or.inr ((hc_max_sub b hb_a).trans (Finset.mem_filter.mp (hβ_sub ha_b)).2.subset)
            · exact hβ_cmp a ha_b b hb_b
          have hInterC : (α_C ∪ β) ∩ C = α_C := by
            ext z; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hz_a | hz_b, hz_C⟩
              · exact hz_a
              · exact absurd hz_C (Finset.mem_sdiff.mp (hI₀_def ▸ (Finset.mem_filter.mp (hβ_sub hz_b)).1)).2
            · intro hz_a; exact ⟨Or.inl hz_a, hα_C_sub hz_a⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hSubD, ⟨c_max, Finset.mem_union_left _ hc_max_in⟩, hCmpU⟩,
            by rw [hInterC]; exact hα_C_ne⟩, hInterC⟩
        · intro γ hγ
          rcases Finset.mem_filter.mp hγ with ⟨hγ_f, hγ_eq⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hγ_f).1 with ⟨hγ_pow, _, hγ_cmp⟩
          have hγ_sub := Finset.mem_powerset.mp hγ_pow
          have hc_in_γ : c_max ∈ γ := Finset.mem_of_mem_inter_left (by rw [hγ_eq]; exact hc_max_in)
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun b hb => ?_,
            fun x hx y hy => hγ_cmp x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1⟩
          rcases Finset.mem_sdiff.mp hb with ⟨hb_γ, hb_nC⟩
          have hb_I : b ∈ I₀ := hI₀_def.symm ▸ Finset.mem_sdiff.mpr ⟨hγ_sub hb_γ, hb_nC⟩
          have hb_ne : b.Nonempty := (Finset.mem_filter.mp (hγ_sub hb_γ)).2.1
          rcases hγ_cmp b hb_γ c_max hc_in_γ with h_sub | h_sup
          · exact absurd (hBdryDown hb_ne h_sub hc_max_C) hb_nC
          · exact Finset.mem_filter.mpr ⟨hb_I,
              Finset.ssubset_iff_subset_ne.mpr ⟨h_sup, fun h => hb_nC (h.symm ▸ hc_max_C)⟩⟩
        · intro β hβ
          have hβ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hβ).1
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hz_a | hz_b, hz_nC⟩
            · exact absurd (hα_C_sub hz_a) hz_nC
            · exact hz_b
          · intro hz_b
            exact ⟨Or.inr hz_b, (Finset.mem_sdiff.mp (hI₀_def ▸ (Finset.mem_filter.mp (hβ_sub hz_b)).1)).2⟩
        · intro γ hγ
          have hγ_eq := (Finset.mem_filter.mp hγ).2
          ext z; simp only [Finset.mem_union, Finset.mem_sdiff, ← hγ_eq, Finset.mem_inter]; tauto
        · intro β hβ
          have hβ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hβ).1
          have hDisj : Disjoint α_C β := Finset.disjoint_left.mpr fun z hz_a hz_b =>
            (Finset.mem_sdiff.mp (hI₀_def ▸ (Finset.mem_filter.mp (hβ_sub hz_b)).1)).2 (hα_C_sub hz_a)
          rw [Finset.card_union_of_disjoint hDisj, pow_add]
      rw [hFibC]
      suffices hQc0 : ∑ β ∈ Q_c, (-1 : ℤ) ^ β.card = 0 by rw [hQc0, mul_zero]
      rcases (Finset.mem_filter.mp hc_max_C).2 with ⟨hc_ne, e₀, he₀_b, hc_sub_e0⟩
      have he₀_2 : e₀.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_b).1).2.1
      have hc_ge1 : 1 ≤ c_max.card := Finset.one_le_card.mpr hc_ne
      have hc_le2 : c_max.card ≤ 2 := he₀_2 ▸ Finset.card_le_card hc_sub_e0
      rcases (by omega : c_max.card = 2 ∨ c_max.card = 1) with hc2 | hc1
      · have hc_eq_e0 : c_max = e₀ := Finset.eq_of_subset_of_card_le hc_sub_e0 (by omega)
        have hlen1 : (tris_D.filter (fun f => decide (c_max ⊆ f))).length = 1 :=
          hc_eq_e0.symm ▸ (Finset.mem_filter.mp he₀_b).2
        obtain ⟨f₀, hf₀_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hf₀_mem_f : f₀ ∈ tris_D.filter (fun f => decide (c_max ⊆ f)) := by
          rw [hf₀_eq]; exact List.mem_singleton_self _
        rcases List.mem_filter.mp hf₀_mem_f with ⟨hf₀_D, hc_f0_b⟩
        have hc_sub_f0 : c_max ⊆ f₀ := of_decide_eq_true hc_f0_b
        have hf₀_3 : f₀.card = 3 := hDisk.2.2.1 f₀ hf₀_D
        have hf₀_I : f₀ ∈ I₀ := by
          rw [hI₀_def]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), f₀, hf₀_D, Finset.Subset.rfl⟩, ?_⟩
          intro hfb
          rcases (Finset.mem_filter.mp hfb).2.2 with ⟨e', he', hfe'⟩
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2.1
          have := Finset.card_le_card hfe'; omega
        have hUc_eq : U_c = {f₀} := by
          ext b; simp only [U_c, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hb_I, hc_lt_b⟩
            have hb_le3 := (hI₀_comb b hb_I).2
            have hlt2 := hc2 ▸ Finset.card_lt_card hc_lt_b
            have hb_3 : b.card = 3 := by omega
            rw [hI₀_def] at hb_I
            rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_I).1).2.2 with ⟨f, hf, hbf⟩
            have hbf_eq : b = f := Finset.eq_of_subset_of_card_le hbf (by rw [hDisk.2.2.1 f hf, hb_3])
            subst hbf_eq
            have hb_in_l : b ∈ tris_D.filter (fun f => decide (c_max ⊆ f)) :=
              List.mem_filter.mpr ⟨hf, decide_eq_true hc_lt_b.subset⟩
            rw [hf₀_eq] at hb_in_l
            exact List.mem_singleton.mp hb_in_l
          · rintro rfl
            exact ⟨hf₀_I, Finset.ssubset_iff_subset_ne.mpr ⟨hc_sub_f0, fun h => by rw [h] at hc2; omega⟩⟩
        dsimp only [Q_c]
        rw [hUc_eq, hUniformChains {f₀} 3 (fun x hx => Finset.mem_singleton.mp hx ▸ hf₀_3),
          Finset.card_singleton]
        norm_num
      · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hc1
        have hv_e0 : v ∈ e₀ := Finset.singleton_subset_iff.mp (hv_eq ▸ hc_sub_e0)
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_b).1).2.2 with ⟨f_e0, hf_e0, he0_f⟩
        have hv_surf : v ∈ surf2Verts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_e0, hf_e0, he0_f hv_e0⟩
        let lkEdges_D := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts_D := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_D, u ∈ s)
        have hLk2D := (hDisk.2.2.2.2.1 v hv_surf).2.1 ⟨e₀, he₀_b, hv_e0⟩
        have hNd_lkD : lkEdges_D.Nodup := by
          rw [List.nodup_map_iff_inj_on (hDisk.2.1.filter _)]
          intro f₁ hf₁ f₂ hf₂ hEq
          have hv1 : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
          have hv2 : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
          have h1 : insert v (f₁ \ {v}) = f₁ := by rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv1]
          have h2 : insert v (f₂ \ {v}) = f₂ := by rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv2]
          rw [← h1, ← h2, hEq]
        have hCardSub_lkD : ∀ s ∈ lkEdges_D, s.card = 2 ∧ s ⊆ lkVerts_D := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨f, hf_f, rfl⟩
          rcases List.mem_filter.mp hf_f with ⟨hf, hvf_b⟩
          have hvf : v ∈ f := of_decide_eq_true hvf_b
          refine ⟨by rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf, hDisk.2.2.1 f hf],
            fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, hs, hu⟩⟩
        obtain ⟨hV2_add1, _⟩ := hPathLink lkVerts_D lkEdges_D hNd_lkD hCardSub_lkD hLk2D.1 hLk2D.2
        let V₂_D := lkVerts_D.filter (fun u => (lkEdges_D.filter (fun s => decide (u ∈ s))).length = 2)
        let U_lo := U_c.filter (fun b => b.card = 2)
        let U_hi := U_c.filter (fun b => b.card = 3)
        have hUc_split : U_c = U_lo ∪ U_hi := by
          ext b; simp only [U_lo, U_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hb
            rcases Finset.mem_filter.mp hb with ⟨hb_I, hc_lt_b⟩
            have hgt1 : 1 < b.card := hc1 ▸ Finset.card_lt_card hc_lt_b
            have hle3 : b.card ≤ 3 := (hI₀_comb b hb_I).2
            rcases (by omega : b.card = 2 ∨ b.card = 3) with h2 | h3
            · exact Or.inl ⟨hb, h2⟩
            · exact Or.inr ⟨hb, h3⟩
          · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
        have hDegLenEq : ∀ u : Fin K.n, u ≠ v →
            (lkEdges_D.filter (fun s => decide (u ∈ s))).length =
            (tris_D.filter (fun f => decide (({v, u} : Finset (Fin K.n)) ⊆ f))).length := by
          intro u huv
          simp only [lkEdges_D, List.filter_map, List.length_map, List.filter_filter]
          congr 1; apply List.filter_congr; intro f _
          by_cases hvf : v ∈ f <;> by_cases huf : u ∈ f <;>
            simp [hvf, huf, huv, Finset.insert_subset_iff]
        have hUlo_card : U_lo.card = V₂_D.card := by
          symm
          refine Finset.card_bij (fun u _ => ({v, u} : Finset (Fin K.n))) ?_ ?_ ?_
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hu_lk, hdeg2⟩
            rcases (Finset.mem_filter.mp hu_lk).2 with ⟨s₀, hs₀, hu_s0⟩
            rcases List.mem_map.mp hs₀ with ⟨f₀, hf₀_f, hsf0⟩
            have hf₀_D : f₀ ∈ tris_D := (List.mem_filter.mp hf₀_f).1
            have hv_f0 : v ∈ f₀ := of_decide_eq_true (List.mem_filter.mp hf₀_f).2
            have hu_s0' : u ∈ f₀ \ {v} := hsf0 ▸ hu_s0
            have huv : u ≠ v := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hu_s0').2
            have hsub_f0 : ({v, u} : Finset _) ⊆ f₀ := Finset.insert_subset_iff.mpr
              ⟨hv_f0, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hu_s0').1⟩
            have hc2_vu : ({v, u} : Finset _).card = 2 := Finset.card_pair huv.symm
            have hvu_disk : ({v, u} : Finset _) ∈ D := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), f₀, hf₀_D, hsub_f0⟩
            have hvu_nC : ({v, u} : Finset _) ∉ C := by
              intro hC
              rcases (Finset.mem_filter.mp hC).2.2 with ⟨e', he'_b, hsub_e'⟩
              have he'2 : e'.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he'_b).1).2.1
              have hEqE : {v, u} = e' := Finset.eq_of_subset_of_card_le hsub_e' (by omega)
              have hlen1 : (tris_D.filter (fun f => decide (({v, u} : Finset _) ⊆ f))).length = 1 :=
                hEqE.symm ▸ (Finset.mem_filter.mp he'_b).2
              rw [← hDegLenEq u huv] at hlen1; omega
            have hvu_I : ({v, u} : Finset _) ∈ I₀ := hI₀_def.symm ▸ Finset.mem_sdiff.mpr ⟨hvu_disk, hvu_nC⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvu_I, ?_⟩, hc2_vu⟩
            rw [hv_eq]
            exact Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}),
               fun h => by rw [← h] at hc2_vu; simp at hc2_vu⟩
          · intro u₁ hu₁ u₂ hu₂ hEq
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2 with ⟨s₁, hs₁, hu₁_s⟩
            rcases List.mem_map.mp hs₁ with ⟨f₁, _, hsf1⟩
            have huv1 : u₁ ≠ v := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (hsf1 ▸ hu₁_s)).2
            have h1 : u₁ ∈ ({v, u₂} : Finset _) :=
              hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
            rcases Finset.mem_insert.mp h1 with rfl | h12
            · exact absurd rfl huv1
            · exact Finset.mem_singleton.mp h12
          · intro b hb
            rcases Finset.mem_filter.mp hb with ⟨hb_Uc, hb_2⟩
            rcases Finset.mem_filter.mp hb_Uc with ⟨hb_I, hv_lt_b⟩
            have hv_b : v ∈ b := Finset.singleton_subset_iff.mp (hv_eq ▸ hv_lt_b.subset)
            have hc_er : (b.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv_b, hb_2]
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc_er
            have hu_er : u ∈ b.erase v := hu_eq ▸ Finset.mem_singleton_self u
            rcases Finset.mem_erase.mp hu_er with ⟨huv, hu_b⟩
            have hb_vu : b = {v, u} := by rw [← Finset.insert_erase hv_b, hu_eq]
            rw [hI₀_def] at hb_I
            rcases Finset.mem_sdiff.mp hb_I with ⟨hb_D, hb_nC⟩
            rcases (Finset.mem_filter.mp hb_D).2.2 with ⟨f, hf, hbf⟩
            have hu_lk : u ∈ lkVerts_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              f \ {v}, List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (hbf hv_b)⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hbf hu_b, Finset.mem_singleton.not.mpr huv⟩⟩
            have hdeg_ne1 : (lkEdges_D.filter (fun s => decide (u ∈ s))).length ≠ 1 := by
              intro h1
              rw [hDegLenEq u huv, ← hb_vu] at h1
              have hb_e : b ∈ surf2Edges K.n tris_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_2, f, hf, hbf⟩
              have hb_be : b ∈ surf2BdryEdges K.n tris_D := Finset.mem_filter.mpr ⟨hb_e, h1⟩
              exact hb_nC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.card_pos.mp (by omega), b, hb_be, Finset.Subset.rfl⟩)
            exact ⟨u, Finset.mem_filter.mpr ⟨hu_lk, (hLk2D.2 u hu_lk).resolve_left hdeg_ne1⟩, hb_vu.symm⟩
        have hUhi_card : U_hi.card = lkEdges_D.length := by
          rw [← List.toFinset_card_of_nodup hNd_lkD]
          symm
          refine Finset.card_bij (fun s _ => insert v s) ?_ ?_ ?_
          · intro s hs
            rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨f, hf_f, hsf⟩
            rcases List.mem_filter.mp hf_f with ⟨hf, hvf_b⟩
            have hvf : v ∈ f := of_decide_eq_true hvf_b
            have hins : insert v s = f := by
              rw [← hsf, Finset.sdiff_singleton_eq_erase, Finset.insert_erase hvf]
            rw [hins]
            have hf_3 : f.card = 3 := hDisk.2.2.1 f hf
            have hf_I : f ∈ I₀ := by
              rw [hI₀_def]
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), f, hf, Finset.Subset.rfl⟩, ?_⟩
              intro hC; rcases (Finset.mem_filter.mp hC).2.2 with ⟨e', he', hfe'⟩
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2.1
              have := Finset.card_le_card hfe'; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf_I, ?_⟩, hf_3⟩
            rw [hv_eq]
            exact Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.singleton_subset_iff.mpr hvf, fun h => by rw [← h] at hf_3; simp at hf_3⟩
          · intro s₁ hs₁ s₂ hs₂ hEq
            have hv1 : v ∉ s₁ := by
              rcases List.mem_map.mp (List.mem_toFinset.mp hs₁) with ⟨f, _, rfl⟩; simp
            have hv2 : v ∉ s₂ := by
              rcases List.mem_map.mp (List.mem_toFinset.mp hs₂) with ⟨f, _, rfl⟩; simp
            have h := congr_arg (fun x => x.erase v) hEq
            simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using h
          · intro b hb
            rcases Finset.mem_filter.mp hb with ⟨hb_Uc, hb_3⟩
            rcases Finset.mem_filter.mp hb_Uc with ⟨hb_I, hv_lt_b⟩
            have hv_b : v ∈ b := Finset.singleton_subset_iff.mp (hv_eq ▸ hv_lt_b.subset)
            rw [hI₀_def] at hb_I
            rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_I).1).2.2 with ⟨f, hf, hbf⟩
            have hbf_eq : b = f := Finset.eq_of_subset_of_card_le hbf (by rw [hDisk.2.2.1 f hf, hb_3])
            subst hbf_eq
            refine ⟨b \ {v}, List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨b, List.mem_filter.mpr ⟨hf, decide_eq_true hv_b⟩, rfl⟩), ?_⟩
            rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv_b]
        have hDeg2_Ulo : ∀ x ∈ U_lo, (U_hi.filter (fun y => x ⊆ y)).card = 2 := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hx_Uc, hx_2⟩
          rcases Finset.mem_filter.mp hx_Uc with ⟨hx_I, hv_lt_x⟩
          rw [hI₀_def] at hx_I
          rcases Finset.mem_sdiff.mp hx_I with ⟨hx_D, hx_nC⟩
          rcases (Finset.mem_filter.mp hx_D).2.2 with ⟨f₀, hf₀, hxf0⟩
          have hx_e : x ∈ surf2Edges K.n tris_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_2, f₀, hf₀, hxf0⟩
          have hlen_ne1 : (tris_D.filter (fun f => decide (x ⊆ f))).length ≠ 1 := by
            intro h1
            exact hx_nC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pos.mp (by omega), x, Finset.mem_filter.mpr ⟨hx_e, h1⟩, Finset.Subset.rfl⟩)
          have hlen2 : (tris_D.filter (fun f => decide (x ⊆ f))).length = 2 :=
            (hDisk.2.2.2.1 x hx_e).resolve_left hlen_ne1
          have hEqFilt : U_hi.filter (fun y => x ⊆ y) = (tris_D.filter (fun f => decide (x ⊆ f))).toFinset := by
            ext y; simp only [U_hi, U_c, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨⟨hy_I, _⟩, hy_3⟩, hxy⟩
              rw [hI₀_def] at hy_I
              rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy_I).1).2.2 with ⟨f, hf, hyf⟩
              have hyf_eq : y = f := Finset.eq_of_subset_of_card_le hyf (by rw [hDisk.2.2.1 f hf, hy_3])
              exact ⟨hyf_eq ▸ hf, hxy⟩
            · rintro ⟨hy_D, hxy⟩
              have hy_3 : y.card = 3 := hDisk.2.2.1 y hy_D
              have hy_I : y ∈ I₀ := by
                rw [hI₀_def]
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), y, hy_D, Finset.Subset.rfl⟩, ?_⟩
                intro hC; rcases (Finset.mem_filter.mp hC).2.2 with ⟨e', he', hye'⟩
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).2.1
                have := Finset.card_le_card hye'; omega
              exact ⟨⟨⟨hy_I, lt_of_lt_of_le hv_lt_x hxy⟩, hy_3⟩, hxy⟩
          rw [hEqFilt, List.toFinset_card_of_nodup (hDisk.2.1.filter _), hlen2]
        dsimp only [Q_c]
        rw [hUc_split, hTwoLevelDeg2Chains U_lo U_hi 2
          (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun y hy => (Finset.mem_filter.mp hy).2) hDeg2_Ulo, hUlo_card, hUhi_card]
        dsimp only [V₂_D] at *
        omega
    have hAll := Finset.sum_filter_add_sum_filter_not F_D (fun γ => (γ ∩ C).Nonempty)
      (fun γ => (-1 : ℤ) ^ γ.card)
    rw [hSplitFD, hSumBdry0, zero_add, hSumFD] at hAll
    exact hAll

  
  have h1 : ((surf2Verts N_S tris_S).card : ℤ) - ((surf2Edges N_S tris_S).card : ℤ) +
      (tris_S.length : ℤ) = ∑ γ ∈ sje_sdMixedChains3 K_c tris_D, (-1 : ℤ) ^ γ.card := by
    let M := sje_sdMixedChains3 K_c tris_D
    let M₂ := M.filter (fun γ => γ.card = 2)
    let M₃ := M.filter (fun γ => γ.card = 3)
    let M₄ := M.filter (fun γ => γ.card = 4)
    
    have hCardM234 : ∀ γ ∈ M, γ.card ∈ ({2, 3, 4} : Finset ℕ) := by
      intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγ_s, ⟨a, ha⟩, ⟨b, hb⟩⟩
      rcases Finset.mem_filter.mp hγ_s with ⟨hγ_pow, _, hγ_cmp, t, ht, hγ_t⟩
      have hγ_sub := Finset.mem_powerset.mp hγ_pow
      have hab_ne : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ (Finset.mem_inter.mp ha).2)
      have hge2 : 2 ≤ γ.card := (Finset.card_pair hab_ne) ▸ Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_of_mem_inter_left ha,
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hb).1⟩)
      have hInjCard : Set.InjOn (Finset.card : Finset (Fin K_c.n) → ℕ) ↑γ := by
        intro x hx y hy hEq
        rcases hγ_cmp x hx y hy with hxy | hyx
        · exact Finset.eq_of_subset_of_card_le hxy (by omega)
        · exact (Finset.eq_of_subset_of_card_le hyx (by omega)).symm
      have hImgSub : γ.image Finset.card ⊆ ({1, 2, 3, 4} : Finset ℕ) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        have h1 : 1 ≤ x.card := Finset.one_le_card.mpr (Finset.mem_filter.mp (hγ_sub hx)).2.1
        have h4 : x.card ≤ 4 := (hTetCard4 t ht) ▸ Finset.card_le_card (hγ_t x hx)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hle4 : γ.card ≤ 4 := by
        rw [← Finset.card_image_of_injOn hInjCard]
        exact le_trans (Finset.card_le_card hImgSub) (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hSumM : ∑ γ ∈ M, (-1 : ℤ) ^ γ.card =
        (M₂.card : ℤ) - (M₃.card : ℤ) + (M₄.card : ℤ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hCardM234]
      have h2_not : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
      have h3_ne : (3 : ℕ) ≠ 4 := by decide
      rw [Finset.sum_insert h2_not, Finset.sum_pair h3_ne]
      have hM2_s : ∑ γ ∈ M₂, (-1 : ℤ) ^ γ.card = (M₂.card : ℤ) := by
        have : ∑ γ ∈ M₂, (-1 : ℤ) ^ γ.card = ∑ _γ ∈ M₂, (1 : ℤ) :=
          Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]; norm_num
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hM3_s : ∑ γ ∈ M₃, (-1 : ℤ) ^ γ.card = -(M₃.card : ℤ) := by
        have : ∑ γ ∈ M₃, (-1 : ℤ) ^ γ.card = ∑ _γ ∈ M₃, (-1 : ℤ) :=
          Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]; norm_num
        rw [this, Finset.sum_const, nsmul_eq_mul]; ring
      have hM4_s : ∑ γ ∈ M₄, (-1 : ℤ) ^ γ.card = (M₄.card : ℤ) := by
        have : ∑ γ ∈ M₄, (-1 : ℤ) ^ γ.card = ∑ _γ ∈ M₄, (1 : ℤ) :=
          Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]; norm_num
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
      dsimp only [M₂, M₃, M₄] at hM2_s hM3_s hM4_s
      rw [hM2_s, hM3_s, hM4_s]; ring
    
    obtain ⟨mkMid, hmkMid_def⟩ :
        ∃ f : ∀ a b : Finset (Fin K.n), (a, b) ∈ sdMidpointFinset K_c tris_D → Fin N_S,
          f = fun a b h => sliceEquiv K_c tris_D ⟨(a, b), h⟩ := ⟨_, rfl⟩
    let pOf : Fin N_S → Finset (Fin K.n) × Finset (Fin K.n) :=
      fun j => ((sliceEquiv K_c tris_D).symm j).1
    have hpOf_mem : ∀ j : Fin N_S, pOf j ∈ sdMidpointFinset K_c tris_D :=
      fun j => ((sliceEquiv K_c tris_D).symm j).2
    have hpOf_inj : Function.Injective pOf := fun j₁ j₂ h =>
      (sliceEquiv K_c tris_D).symm.injective (Subtype.ext h)
    have hpOf_mkMid : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
        pOf (mkMid a b h) = (a, b) := by
      intro a b h; dsimp only [pOf]; rw [hmkMid_def, Equiv.symm_apply_apply]
    have hmkMid_pOf : ∀ j : Fin N_S, mkMid (pOf j).1 (pOf j).2 (hpOf_mem j) = j := by
      intro j; apply hpOf_inj; rw [hpOf_mkMid]
    have hpOf_I₀ : ∀ j : Fin N_S, (pOf j).1 ∈ I₀ ∧ (pOf j).2 ∉ I₀ := by
      intro j
      rcases Finset.mem_product.mp (Finset.mem_filter.mp (hpOf_mem j)).1 with ⟨h1, h2⟩
      exact ⟨hI₀_def.symm ▸ h1, hI₀_def.symm ▸ (Finset.mem_sdiff.mp h2).2⟩
    have hPairOptEq : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
        slicePairOpt K_c tris_D a b = some (mkMid a b h) := by
      intro a b h; dsimp only [slicePairOpt]; rw [dif_pos h, hmkMid_def]
    have hTriOptEq : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Finset (Fin K.n))
        (h₁ : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
        (h₂ : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D)
        (h₃ : (a₃, b₃) ∈ sdMidpointFinset K_c tris_D),
        sliceTriOpt K_c tris_D (a₁, b₁) (a₂, b₂) (a₃, b₃) =
          [{mkMid a₁ b₁ h₁, mkMid a₂ b₂ h₂, mkMid a₃ b₃ h₃}] := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃
      dsimp only [sliceTriOpt]
      rw [hPairOptEq a₁ b₁ h₁, hPairOptEq a₂ b₂ h₂, hPairOptEq a₃ b₃ h₃]
    let flagSet : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
        Finset (Finset (Fin K.n)) := fun fl => {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
    have hFlagCards : ∀ fl ∈ sliceFlagsFinset K_c,
        fl.1.card = 1 ∧ fl.2.1.card = 2 ∧ fl.2.2.1.card = 3 ∧ fl.2.2.2.card = 4 ∧
        fl.2.2.2 ∉ I₀ ∧ (flagSet fl).card = 4 := by
      rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
      obtain ⟨_, h0_ne, h01, h12, h23, h3_map⟩ := Finset.mem_filter.mp hfl
      rcases List.mem_map.mp h3_map with ⟨t, ht, h3_eq⟩
      dsimp only at h0_ne h01 h12 h23 h3_eq ⊢
      have hc0_ge : 1 ≤ σ₀.card := Finset.one_le_card.mpr h0_ne
      have hc01 := Finset.card_lt_card h01
      have hc12 := Finset.card_lt_card h12
      have hc23 := Finset.card_lt_card h23
      have hc3 : σ₃.card = 4 := h3_eq ▸ hTetCard4 t ht
      have hc0 : σ₀.card = 1 := by omega
      have hc1 : σ₁.card = 2 := by omega
      have hc2 : σ₂.card = 3 := by omega
      have h3_nI : σ₃ ∉ I₀ := fun hI => by have := (hI₀_comb _ hI).2; omega
      have hCard4 : ({σ₀, σ₁, σ₂, σ₃} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · intro h; rw [Finset.mem_singleton.mp h] at hc2; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by rw [h] at hc1; omega, fun h => by rw [h] at hc1; omega⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => by rw [h] at hc0; omega, fun h => by rw [h] at hc0; omega,
            fun h => by rw [h] at hc0; omega⟩
      exact ⟨hc0, hc1, hc2, hc3, h3_nI, hCard4⟩
    have hFlagSetInj : ∀ fl₁ ∈ sliceFlagsFinset K_c, ∀ fl₂ ∈ sliceFlagsFinset K_c,
        flagSet fl₁ = flagSet fl₂ → fl₁ = fl₂ := by
      rintro ⟨a₀, a₁, a₂, a₃⟩ hfl₁ ⟨b₀, b₁, b₂, b₃⟩ hfl₂ hEq
      obtain ⟨ha0, ha1, ha2, ha3, _, _⟩ := hFlagCards _ hfl₁
      obtain ⟨hb0, hb1, hb2, hb3, _, _⟩ := hFlagCards _ hfl₂
      dsimp only [flagSet] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hEq
      have hMem2 : ∀ {x : Finset (Fin K.n)}, x ∈ ({a₀, a₁, a₂, a₃} : Finset _) →
          x = b₀ ∨ x = b₁ ∨ x = b₂ ∨ x = b₃ := fun hx => by
        rw [hEq] at hx; simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
      have e0 : a₀ = b₀ := by
        rcases hMem2 (x := a₀) (by simp) with h | h | h | h <;>
          [exact h; (rw [h] at ha0; omega); (rw [h] at ha0; omega); (rw [h] at ha0; omega)]
      have e1 : a₁ = b₁ := by
        rcases hMem2 (x := a₁) (by simp) with h | h | h | h <;>
          [(rw [h] at ha1; omega); exact h; (rw [h] at ha1; omega); (rw [h] at ha1; omega)]
      have e2 : a₂ = b₂ := by
        rcases hMem2 (x := a₂) (by simp) with h | h | h | h <;>
          [(rw [h] at ha2; omega); (rw [h] at ha2; omega); exact h; (rw [h] at ha2; omega)]
      have e3 : a₃ = b₃ := by
        rcases hMem2 (x := a₃) (by simp) with h | h | h | h <;>
          [(rw [h] at ha3; omega); (rw [h] at ha3; omega); (rw [h] at ha3; omega); exact h]
      rw [e0, e1, e2, e3]
    have hInMidOfFlag : ∀ fl ∈ sliceFlagsFinset K_c,
        ∀ a ∈ flagSet fl, ∀ b ∈ flagSet fl, a ∈ I₀ → b ∉ I₀ →
          (a, b) ∈ sdMidpointFinset K_c tris_D := by
      rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl a ha b hb haI hbNotI
      obtain ⟨_, h0_ne, h01, h12, h23, h3_map⟩ := Finset.mem_filter.mp hfl
      rcases List.mem_map.mp h3_map with ⟨t_K, ht_K, h3_eq⟩
      dsimp only [flagSet] at h0_ne h01 h12 h23 h3_eq ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      have hb_ne : b.Nonempty := by
        rcases hb with rfl | rfl | rfl | rfl
        · exact h0_ne
        · exact h0_ne.mono h01.subset
        · exact h0_ne.mono (h01.subset.trans h12.subset)
        · exact h0_ne.mono ((h01.subset.trans h12.subset).trans h23.subset)
      have hb_sub : b ⊆ tetFinset t_K := by
        rw [h3_eq]
        rcases hb with rfl | rfl | rfl | rfl
        · exact (h01.subset.trans h12.subset).trans h23.subset
        · exact h12.subset.trans h23.subset
        · exact h23.subset
        · exact Finset.Subset.rfl
      have hb_comb : b ∈ combSimplices K_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, t_K, ht_K, hb_sub⟩
      have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
      have hcmp : a ⊂ b ∨ b ⊂ a := by
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals (try exact absurd rfl hab_ne)
        · exact Or.inl h01
        · exact Or.inl (h01.trans h12)
        · exact Or.inl ((h01.trans h12).trans h23)
        · exact Or.inr h01
        · exact Or.inl h12
        · exact Or.inl (h12.trans h23)
        · exact Or.inr (h01.trans h12)
        · exact Or.inr h12
        · exact Or.inl h23
        · exact Or.inr ((h01.trans h12).trans h23)
        · exact Or.inr (h12.trans h23)
        · exact Or.inr h23
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hI₀_def ▸ haI, Finset.mem_sdiff.mpr ⟨hb_comb, hI₀_def ▸ hbNotI⟩⟩, hcmp⟩
    have hExtendChainToFlag : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n), t ∈ K.tets →
        ∀ γ : Finset (Finset (Fin K.n)),
          (∀ x ∈ γ, x.Nonempty ∧ x ⊆ tetFinset t) →
          (∀ x ∈ γ, ∀ y ∈ γ, x ⊆ y ∨ y ⊆ x) →
          ∃ fl ∈ sliceFlagsFinset K_c, fl.2.2.2 = tetFinset t ∧ γ ⊆ flagSet fl := by
      intro t ht γ hγ_sub hγ_cmp
      let σ₃ := tetFinset t
      have hc3_4 : σ₃.card = 4 := hTetCard4 t ht
      have hSubByCard : ∀ {x y : Finset (Fin K.n)}, x ∈ γ → y ∈ γ → x.card ≤ y.card → x ⊆ y := by
        intro x y hx hy hle
        rcases hγ_cmp x hx y hy with hxy | hyx
        · exact hxy
        · exact (Finset.eq_of_subset_of_card_le hyx hle).symm.subset
      have hStep2 : ∃ σ₂ : Finset (Fin K.n), σ₂.card = 3 ∧ σ₂ ⊂ σ₃ ∧
          (∀ y ∈ γ, y.card ≤ 2 → y ⊆ σ₂) ∧ (∀ y ∈ γ, y.card = 3 → y = σ₂) := by
        by_cases hEx3 : ∃ x ∈ γ, x.card = 3
        · obtain ⟨x, hx, hxc3⟩ := hEx3
          refine ⟨x, hxc3, Finset.ssubset_iff_subset_ne.mpr
            ⟨(hγ_sub x hx).2, fun h => by rw [h] at hxc3; omega⟩,
            fun y hy hle => hSubByCard hy hx (by omega),
            fun y hy hy3 => Finset.eq_of_subset_of_card_le (hSubByCard hy hx (by omega)) (by omega)⟩
        · by_cases hEx2 : ∃ x ∈ γ, x.card = 2
          · obtain ⟨x, hx, hxc2⟩ := hEx2
            have hx_ssub : x ⊂ σ₃ := Finset.ssubset_iff_subset_ne.mpr
              ⟨(hγ_sub x hx).2, fun h => by rw [h] at hxc2; omega⟩
            obtain ⟨w, hw_3, hw_nx⟩ := Finset.exists_of_ssubset hx_ssub
            refine ⟨insert w x, by rw [Finset.card_insert_of_notMem hw_nx, hxc2],
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset_iff.mpr ⟨hw_3, hx_ssub.subset⟩,
                fun h => by have := congr_arg Finset.card h; rw [Finset.card_insert_of_notMem hw_nx, hxc2, hc3_4] at this; omega⟩,
              fun y hy hle => (hSubByCard hy hx (by omega)).trans (Finset.subset_insert w x),
              fun y hy hy3 => absurd ⟨y, hy, hy3⟩ hEx3⟩
          · by_cases hEx1 : ∃ x ∈ γ, x.card = 1
            · obtain ⟨x, hx, hxc1⟩ := hEx1
              have hx_ssub : x ⊂ σ₃ := Finset.ssubset_iff_subset_ne.mpr
                ⟨(hγ_sub x hx).2, fun h => by rw [h] at hxc1; omega⟩
              obtain ⟨w₁, hw1_3, hw1_nx⟩ := Finset.exists_of_ssubset hx_ssub
              let u₁ := insert w₁ x
              have hu1_c2 : u₁.card = 2 := by rw [Finset.card_insert_of_notMem hw1_nx, hxc1]
              have hu1_ssub : u₁ ⊂ σ₃ := Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.insert_subset_iff.mpr ⟨hw1_3, hx_ssub.subset⟩,
                 fun h => by rw [h] at hu1_c2; omega⟩
              obtain ⟨w₂, hw2_3, hw2_nu1⟩ := Finset.exists_of_ssubset hu1_ssub
              refine ⟨insert w₂ u₁, by rw [Finset.card_insert_of_notMem hw2_nu1, hu1_c2],
                Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset_iff.mpr ⟨hw2_3, hu1_ssub.subset⟩,
                  fun h => by have := congr_arg Finset.card h; rw [Finset.card_insert_of_notMem hw2_nu1, hu1_c2, hc3_4] at this; omega⟩,
                fun y hy hle => ?_, fun y hy hy3 => absurd ⟨y, hy, hy3⟩ hEx3⟩
              have hy1 : y.card = 1 := by
                have := Finset.one_le_card.mpr (hγ_sub y hy).1
                have hy_ne2 : y.card ≠ 2 := fun h2 => hEx2 ⟨y, hy, h2⟩
                omega
              exact (hSubByCard hy hx (by omega)).trans ((Finset.subset_insert w₁ x).trans (Finset.subset_insert w₂ u₁))
            · obtain ⟨w, hw_3⟩ := Finset.card_pos.mp (by omega : 0 < σ₃.card)
              have her_3 : (σ₃.erase w).card = 3 := by rw [Finset.card_erase_of_mem hw_3, hc3_4]
              refine ⟨σ₃.erase w, her_3, Finset.erase_ssubset hw_3, fun y hy hle => ?_,
                fun y hy hy3 => absurd ⟨y, hy, hy3⟩ hEx3⟩
              have hy_ge1 := Finset.one_le_card.mpr (hγ_sub y hy).1
              rcases (by omega : y.card = 1 ∨ y.card = 2) with h1 | h2
              · exact absurd ⟨y, hy, h1⟩ hEx1
              · exact absurd ⟨y, hy, h2⟩ hEx2
      obtain ⟨σ₂, hc2_3, h23, hγ_le2, hγ_eq3⟩ := hStep2
      have hStep1 : ∃ σ₁ : Finset (Fin K.n), σ₁.card = 2 ∧ σ₁ ⊂ σ₂ ∧
          (∀ y ∈ γ, y.card = 1 → y ⊆ σ₁) ∧ (∀ y ∈ γ, y.card = 2 → y = σ₁) := by
        by_cases hEx2 : ∃ x ∈ γ, x.card = 2
        · obtain ⟨x, hx, hxc2⟩ := hEx2
          refine ⟨x, hxc2, Finset.ssubset_iff_subset_ne.mpr
            ⟨hγ_le2 x hx (by omega), fun h => by rw [h] at hxc2; omega⟩,
            fun y hy hy1 => hSubByCard hy hx (by omega),
            fun y hy hy2 => Finset.eq_of_subset_of_card_le (hSubByCard hy hx (by omega)) (by omega)⟩
        · by_cases hEx1 : ∃ x ∈ γ, x.card = 1
          · obtain ⟨x, hx, hxc1⟩ := hEx1
            have hx_ssub : x ⊂ σ₂ := Finset.ssubset_iff_subset_ne.mpr
              ⟨hγ_le2 x hx (by omega), fun h => by rw [h] at hxc1; omega⟩
            obtain ⟨w, hw_2, hw_nx⟩ := Finset.exists_of_ssubset hx_ssub
            refine ⟨insert w x, by rw [Finset.card_insert_of_notMem hw_nx, hxc1],
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset_iff.mpr ⟨hw_2, hx_ssub.subset⟩,
                fun h => by have := congr_arg Finset.card h; rw [Finset.card_insert_of_notMem hw_nx, hxc1, hc2_3] at this; omega⟩,
              fun y hy hy1 => (hSubByCard hy hx (by omega)).trans (Finset.subset_insert w x),
              fun y hy hy2 => absurd ⟨y, hy, hy2⟩ hEx2⟩
          · obtain ⟨w, hw_2⟩ := Finset.card_pos.mp (by omega : 0 < σ₂.card)
            refine ⟨σ₂.erase w, by rw [Finset.card_erase_of_mem hw_2, hc2_3],
              Finset.erase_ssubset hw_2, fun y hy hy1 => absurd ⟨y, hy, hy1⟩ hEx1,
              fun y hy hy2 => absurd ⟨y, hy, hy2⟩ hEx2⟩
      obtain ⟨σ₁, hc1_2, h12, hγ_le1, hγ_eq2⟩ := hStep1
      have hStep0 : ∃ σ₀ : Finset (Fin K.n), σ₀.card = 1 ∧ σ₀ ⊂ σ₁ ∧
          (∀ y ∈ γ, y.card = 1 → y = σ₀) := by
        by_cases hEx1 : ∃ x ∈ γ, x.card = 1
        · obtain ⟨x, hx, hxc1⟩ := hEx1
          refine ⟨x, hxc1, Finset.ssubset_iff_subset_ne.mpr
            ⟨hγ_le1 x hx hxc1, fun h => by rw [h] at hxc1; omega⟩,
            fun y hy hy1 => Finset.eq_of_subset_of_card_le (hSubByCard hy hx (by omega)) (by omega)⟩
        · obtain ⟨w, hw_1⟩ := Finset.card_pos.mp (by omega : 0 < σ₁.card)
          refine ⟨{w}, Finset.card_singleton w, Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.singleton_subset_iff.mpr hw_1, fun h => by rw [← h] at hc1_2; simp at hc1_2⟩,
            fun y hy hy1 => absurd ⟨y, hy, hy1⟩ hEx1⟩
      obtain ⟨σ₀, hc0_1, h01, hγ_eq1⟩ := hStep0
      refine ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mp (show 0 < σ₀.card by omega), h01, h12, h23, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, rfl, ?_⟩
      intro y hy
      have hy_ge1 : 1 ≤ y.card := Finset.one_le_card.mpr (hγ_sub y hy).1
      have hy_le4 : y.card ≤ 4 := hc3_4 ▸ Finset.card_le_card (hγ_sub y hy).2
      dsimp only [flagSet]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (by omega : y.card = 1 ∨ y.card = 2 ∨ y.card = 3 ∨ y.card = 4) with h1 | h2 | h3 | h4
      · exact Or.inl (hγ_eq1 y hy h1)
      · exact Or.inr (Or.inl (hγ_eq2 y hy h2))
      · exact Or.inr (Or.inr (Or.inl (hγ_eq3 y hy h3)))
      · exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le (hγ_sub y hy).2 (by omega))))
    
    have hNS_eq_M2 : N_S = M₂.card := by
      change (sdMidpointFinset K_c tris_D).card = M₂.card
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Finset (Fin K.n)))) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hp_prod, hab_cmp⟩
        rcases Finset.mem_product.mp hp_prod with ⟨ha_sd, hb_sd⟩
        have haI : a ∈ I₀ := hI₀_def.symm ▸ ha_sd
        obtain ⟨ha_comb, _⟩ := hI₀_comb a haI
        rcases Finset.mem_sdiff.mp hb_sd with ⟨hb_comb, hb_nsd⟩
        have hbNotI : b ∉ I₀ := hI₀_def.symm ▸ hb_nsd
        have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
        have hex_t : ∃ t ∈ K.tets, ∀ x ∈ ({a, b} : Finset _), x ⊆ tetFinset t := by
          rcases hab_cmp with hab | hba
          · rcases (Finset.mem_filter.mp hb_comb).2.2 with ⟨t, ht, hbt⟩
            exact ⟨t, ht, fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hxb
              · exact hab.subset.trans hbt
              · exact Finset.mem_singleton.mp hxb ▸ hbt⟩
          · rcases (Finset.mem_filter.mp ha_comb).2.2 with ⟨t, ht, hat⟩
            exact ⟨t, ht, fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hxb
              · exact hat
              · exact (Finset.mem_singleton.mp hxb ▸ hba.subset).trans hat⟩
        obtain ⟨t, ht, hsub_t⟩ := hex_t
        have hcmp_ab : ∀ x ∈ ({a, b} : Finset _), ∀ y ∈ ({a, b} : Finset _), x ⊆ y ∨ y ⊆ x := by
          intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inl Finset.Subset.rfl
          · exact hab_cmp.imp (·.subset) (·.subset)
          · exact (hab_cmp.imp (·.subset) (·.subset)).symm
          · exact Or.inl Finset.Subset.rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
            ⟨ha_comb, Finset.singleton_subset_iff.mpr hb_comb⟩),
           ⟨a, Finset.mem_insert_self a {b}⟩, hcmp_ab, t, ht, hsub_t⟩,
          ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_insert_self a {b}, ha_sd⟩⟩,
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hb_nsd⟩⟩⟩,
          Finset.card_pair hab_ne⟩
      · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1 with ⟨ha1, hb1⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1 with ⟨ha2, hb2⟩
        have hb1_n := (Finset.mem_sdiff.mp hb1).2
        have hb2_n := (Finset.mem_sdiff.mp hb2).2
        have hEqA : a₁ = a₂ := by
          have ha1_in : a₁ ∈ ({a₂, b₂} : Finset _) := hEq ▸ Finset.mem_insert_self a₁ {b₁}
          rcases Finset.mem_insert.mp ha1_in with rfl | h12
          · rfl
          · exact absurd (Finset.mem_singleton.mp h12 ▸ ha1) hb2_n
        have hEqB : b₁ = b₂ := by
          have hb1_in : b₁ ∈ ({a₂, b₂} : Finset _) :=
            hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
          rcases Finset.mem_insert.mp hb1_in with rfl | h12
          · exact absurd ha2 hb1_n
          · exact Finset.mem_singleton.mp h12
        exact Prod.ext hEqA hEqB
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_M, hγ_2⟩
        rcases Finset.mem_filter.mp hγ_M with ⟨hγ_s, ⟨a, ha⟩, ⟨b, hb⟩⟩
        rcases Finset.mem_filter.mp hγ_s with ⟨hγ_pow, _, hγ_cmp, _⟩
        have hγ_sub := Finset.mem_powerset.mp hγ_pow
        rcases Finset.mem_inter.mp ha with ⟨ha_γ, ha_sd⟩
        rcases Finset.mem_sdiff.mp hb with ⟨hb_γ, hb_nsd⟩
        have hab_ne : a ≠ b := fun h => hb_nsd (h ▸ ha_sd)
        have hEqPair : {a, b} = γ := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨ha_γ, Finset.singleton_subset_iff.mpr hb_γ⟩)
          (by rw [hγ_2, Finset.card_pair hab_ne])
        have hab_ssub : a ⊂ b ∨ b ⊂ a := by
          rcases hγ_cmp a ha_γ b hb_γ with hab | hba
          · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hab, hab_ne⟩)
          · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hba, hab_ne.symm⟩)
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨ha_sd, Finset.mem_sdiff.mpr ⟨hγ_sub hb_γ, hb_nsd⟩⟩, hab_ssub⟩, hEqPair⟩
    have hSurfVertsAll : surf2Verts N_S tris_S = Finset.univ := by
      ext j
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      let a := (pOf j).1
      let b := (pOf j).2
      have hm_ab : (a, b) ∈ sdMidpointFinset K_c tris_D := hpOf_mem j
      obtain ⟨haI, hbNotI⟩ := hpOf_I₀ j
      obtain ⟨ha_comb, _⟩ := hI₀_comb a haI
      have hb_comb : b ∈ combSimplices K_c :=
        (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hm_ab).1).2).1
      have hab_cmp := (Finset.mem_filter.mp hm_ab).2
      have hex_t : ∃ t ∈ K.tets, ∀ x ∈ ({a, b} : Finset _),
          x.Nonempty ∧ x ⊆ tetFinset t := by
        rcases hab_cmp with hab | hba
        · rcases (Finset.mem_filter.mp hb_comb).2 with ⟨hb_ne, t, ht, hbt⟩
          exact ⟨t, ht, fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact ⟨(Finset.mem_filter.mp ha_comb).2.1, hab.subset.trans hbt⟩
            · rw [Finset.mem_singleton.mp hxb]; exact ⟨hb_ne, hbt⟩⟩
        · rcases (Finset.mem_filter.mp ha_comb).2 with ⟨ha_ne, t, ht, hat⟩
          exact ⟨t, ht, fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact ⟨ha_ne, hat⟩
            · rw [Finset.mem_singleton.mp hxb]; exact ⟨(Finset.mem_filter.mp hb_comb).2.1, hba.subset.trans hat⟩⟩
      obtain ⟨t, ht, hsub_t⟩ := hex_t
      have hcmp_ab : ∀ x ∈ ({a, b} : Finset _), ∀ y ∈ ({a, b} : Finset _), x ⊆ y ∨ y ⊆ x := by
        intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl Finset.Subset.rfl
        · exact hab_cmp.imp (·.subset) (·.subset)
        · exact (hab_cmp.imp (·.subset) (·.subset)).symm
        · exact Or.inl Finset.Subset.rfl
      obtain ⟨⟨σ₀, σ₁, σ₂, σ₃⟩, hfl, _, hab_sub_fl⟩ := hExtendChainToFlag t ht {a, b} hsub_t hcmp_ab
      obtain ⟨_, _, h01, h12, _, _⟩ := Finset.mem_filter.mp hfl
      have h3_nI : σ₃ ∉ I₀ := (hFlagCards _ hfl).2.2.2.2.1
      have ha_fl : a ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hab_sub_fl (Finset.mem_insert_self a {b})
      have hb_fl : b ∈ flagSet (σ₀, σ₁, σ₂, σ₃) :=
        hab_sub_fl (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hj_eq : j = mkMid a b hm_ab := (hmkMid_pOf j).symm
      rw [hj_eq]
      dsimp only [flagSet] at h01 h12 h3_nI ha_fl hb_fl
      have hm0_fl : σ₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
      have hm1_fl : σ₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
      have hm2_fl : σ₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
      have hm3_fl : σ₃ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fl hb_fl
      by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
      · 
        have hb_eq : b = σ₃ := by
          rcases hb_fl with h | h | h | h
          · exact absurd (h ▸ hbNotI) (not_not.mpr h0)
          · exact absurd (h ▸ hbNotI) (not_not.mpr h1)
          · exact absurd (h ▸ hbNotI) (not_not.mpr h2)
          · exact h
        let hd0 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
        let hd1 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
        let hd2 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
        refine ⟨{mkMid σ₀ σ₃ hd0, mkMid σ₁ σ₃ hd1, mkMid σ₂ σ₃ hd2},
          List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, ?_⟩
        · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
          dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rw [hTriOptEq _ _ _ _ _ _ hd0 hd1 hd2]
          exact List.mem_singleton_self _
        · rcases ha_fl with ha_e | ha_e | ha_e | ha_e
          · simp [ha_e, hb_eq]
          · simp [ha_e, hb_eq]
          · simp [ha_e, hb_eq]
          · exact absurd (ha_e ▸ haI) h3_nI
      · 
        have ha_01 : a = σ₀ ∨ a = σ₁ := by
          rcases ha_fl with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ haI) h2
          · exact absurd (h ▸ haI) h3_nI
        have hb_23 : b = σ₂ ∨ b = σ₃ := by
          rcases hb_fl with h | h | h | h
          · exact absurd h0 (h ▸ hbNotI)
          · exact absurd h1 (h ▸ hbNotI)
          · exact Or.inl h
          · exact Or.inr h
        have hd02 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
        have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
        have hd12 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
        have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
        have hEmit2 : ∀ T ∈ ([{mkMid σ₀ σ₂ hd02, mkMid σ₀ σ₃ hd03, mkMid σ₁ σ₃ hd13},
            {mkMid σ₀ σ₂ hd02, mkMid σ₁ σ₂ hd12, mkMid σ₁ σ₃ hd13}] : List _), T ∈ tris_S := by
          intro T hT
          refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
          change T ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
          dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rwa [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13]
        rcases ha_01 with ha_e | ha_e <;> rcases hb_23 with hb_e | hb_e
        · exact ⟨_, hEmit2 _ (List.mem_cons_self), by simp [ha_e, hb_e]⟩
        · exact ⟨_, hEmit2 _ (List.mem_cons_self), by simp [ha_e, hb_e]⟩
        · exact ⟨_, hEmit2 _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp [ha_e, hb_e]⟩
        · exact ⟨_, hEmit2 _ (List.mem_cons_self), by simp [ha_e, hb_e]⟩
      · 
        exact absurd (hI₀_convex h0 h2 h01.subset h12.subset) h1
      · 
        have ha_eq : a = σ₀ := by
          rcases ha_fl with h | h | h | h
          · exact h
          · exact absurd (h ▸ haI) h1
          · exact absurd (h ▸ haI) h2
          · exact absurd (h ▸ haI) h3_nI
        let hd1 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₁ hm1_fl h0 h1
        let hd2 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
        let hd3 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
        refine ⟨{mkMid σ₀ σ₁ hd1, mkMid σ₀ σ₂ hd2, mkMid σ₀ σ₃ hd3},
          List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, ?_⟩
        · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
          dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rw [hTriOptEq _ _ _ _ _ _ hd1 hd2 hd3]
          exact List.mem_singleton_self _
        · rcases hb_fl with hb_e | hb_e | hb_e | hb_e
          · exact absurd h0 (hb_e ▸ hbNotI)
          · simp [ha_eq, hb_e]
          · simp [ha_eq, hb_e]
          · simp [ha_eq, hb_e]
      · 
        have ha_12 : a = σ₁ ∨ a = σ₂ := by
          rcases ha_fl with h | h | h | h
          · exact absurd (h ▸ haI) h0
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ haI) h3_nI
        have hb_03 : b = σ₀ ∨ b = σ₃ := by
          rcases hb_fl with h | h | h | h
          · exact Or.inl h
          · exact absurd h1 (h ▸ hbNotI)
          · exact absurd h2 (h ▸ hbNotI)
          · exact Or.inr h
        have hd10 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
        have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
        have hd20 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
        have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
        have hEmit2 : ∀ T ∈ ([{mkMid σ₁ σ₀ hd10, mkMid σ₁ σ₃ hd13, mkMid σ₂ σ₃ hd23},
            {mkMid σ₁ σ₀ hd10, mkMid σ₂ σ₀ hd20, mkMid σ₂ σ₃ hd23}] : List _), T ∈ tris_S := by
          intro T hT
          refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
          change T ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
          dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rwa [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23]
        rcases ha_12 with ha_e | ha_e <;> rcases hb_03 with hb_e | hb_e
        · exact ⟨_, hEmit2 _ (List.mem_cons_self), by simp [ha_e, hb_e]⟩
        · exact ⟨_, hEmit2 _ (List.mem_cons_self), by simp [ha_e, hb_e]⟩
        · exact ⟨_, hEmit2 _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp [ha_e, hb_e]⟩
        · exact ⟨_, hEmit2 _ (List.mem_cons_self), by simp [ha_e, hb_e]⟩
      · 
        have ha_eq : a = σ₁ := by
          rcases ha_fl with h | h | h | h
          · exact absurd (h ▸ haI) h0
          · exact h
          · exact absurd (h ▸ haI) h2
          · exact absurd (h ▸ haI) h3_nI
        let hd0 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
        let hd2 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
        let hd3 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
        refine ⟨{mkMid σ₁ σ₀ hd0, mkMid σ₁ σ₂ hd2, mkMid σ₁ σ₃ hd3},
          List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, ?_⟩
        · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
          dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rw [hTriOptEq _ _ _ _ _ _ hd0 hd2 hd3]
          exact List.mem_singleton_self _
        · rcases hb_fl with hb_e | hb_e | hb_e | hb_e
          · simp [ha_eq, hb_e]
          · exact absurd h1 (hb_e ▸ hbNotI)
          · simp [ha_eq, hb_e]
          · simp [ha_eq, hb_e]
      · 
        have ha_eq : a = σ₂ := by
          rcases ha_fl with h | h | h | h
          · exact absurd (h ▸ haI) h0
          · exact absurd (h ▸ haI) h1
          · exact h
          · exact absurd (h ▸ haI) h3_nI
        let hd0 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
        let hd1 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₁ hm1_fl h2 h1
        let hd3 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
        refine ⟨{mkMid σ₂ σ₀ hd0, mkMid σ₂ σ₁ hd1, mkMid σ₂ σ₃ hd3},
          List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, ?_⟩
        · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
          dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true]
          rw [hTriOptEq _ _ _ _ _ _ hd0 hd1 hd3]
          exact List.mem_singleton_self _
        · rcases hb_fl with hb_e | hb_e | hb_e | hb_e
          · simp [ha_eq, hb_e]
          · simp [ha_eq, hb_e]
          · exact absurd h2 (hb_e ▸ hbNotI)
          · simp [ha_eq, hb_e]
      · 
        rcases ha_fl with h | h | h | h
        · exact absurd (h ▸ haI) h0
        · exact absurd (h ▸ haI) h1
        · exact absurd (h ▸ haI) h2
        · exact absurd (h ▸ haI) h3_nI
    have hCardVS : (surf2Verts N_S tris_S).card = M₂.card := by
      rw [hSurfVertsAll, Finset.card_univ, Fintype.card_fin, hNS_eq_M2]
    
    let F_mix := (sliceFlagsFinset K_c).filter (fun fl => (flagSet fl ∩ I₀).Nonempty)
    let F₂₂ := (sliceFlagsFinset K_c).filter (fun fl => (flagSet fl ∩ I₀).card = 2)
    have hFmix_card : F_mix.card = M₄.card := by
      refine Finset.card_bij (fun fl _ => flagSet fl) ?_ ?_ ?_
      · rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl_m
        rcases Finset.mem_filter.mp hfl_m with ⟨hfl, hne_I⟩
        obtain ⟨h0, h1, h2, h3, h3_nI, hc4⟩ := hFlagCards _ hfl
        obtain ⟨_, h0_ne, h01, h12, h23, h3_map⟩ := Finset.mem_filter.mp hfl
        rcases List.mem_map.mp h3_map with ⟨t, ht, h3_eq⟩
        dsimp only [flagSet] at *
        have hSubComb : ({σ₀, σ₁, σ₂, σ₃} : Finset _) ⊆ combSimplices K_c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t, ht,
              h3_eq ▸ (h01.subset.trans h12.subset).trans h23.subset⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, t, ht,
              h3_eq ▸ h12.subset.trans h23.subset⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono (h01.subset.trans h12.subset), t, ht,
              h3_eq ▸ h23.subset⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              h0_ne.mono ((h01.subset.trans h12.subset).trans h23.subset), t, ht, h3_eq ▸ Finset.Subset.rfl⟩
        have hCmpFl : ∀ a ∈ ({σ₀, σ₁, σ₂, σ₃} : Finset _), ∀ b ∈ ({σ₀, σ₁, σ₂, σ₃} : Finset _),
            a ⊆ b ∨ b ⊆ a := by
          intro a ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
          all_goals (try exact Or.inl Finset.Subset.rfl)
          · exact Or.inl h01.subset
          · exact Or.inl (h01.subset.trans h12.subset)
          · exact Or.inl ((h01.subset.trans h12.subset).trans h23.subset)
          · exact Or.inr h01.subset
          · exact Or.inl h12.subset
          · exact Or.inl (h12.subset.trans h23.subset)
          · exact Or.inr (h01.subset.trans h12.subset)
          · exact Or.inr h12.subset
          · exact Or.inl h23.subset
          · exact Or.inr ((h01.subset.trans h12.subset).trans h23.subset)
          · exact Or.inr (h12.subset.trans h23.subset)
          · exact Or.inr h23.subset
        have hSubT : ∀ a ∈ ({σ₀, σ₁, σ₂, σ₃} : Finset _), a ⊆ tetFinset t := by
          intro a ha; rw [h3_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact (h01.subset.trans h12.subset).trans h23.subset
          · exact h12.subset.trans h23.subset
          · exact h23.subset
          · exact Finset.Subset.rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hSubComb, ⟨σ₀, by simp⟩, hCmpFl, t, ht, hSubT⟩,
          hI₀_def ▸ hne_I, ⟨σ₃, Finset.mem_sdiff.mpr ⟨by simp, hI₀_def ▸ h3_nI⟩⟩⟩, hc4⟩
      · intro fl₁ hfl₁ fl₂ hfl₂ hEq
        exact hFlagSetInj fl₁ (Finset.mem_filter.mp hfl₁).1 fl₂ (Finset.mem_filter.mp hfl₂).1 hEq
      · intro γ hγ
        rcases Finset.mem_filter.mp hγ with ⟨hγ_M, hγ_4⟩
        rcases Finset.mem_filter.mp hγ_M with ⟨hγ_s, hne_I, _⟩
        rcases Finset.mem_filter.mp hγ_s with ⟨hγ_pow, _, hγ_cmp, t, ht, hγ_t⟩
        have hγ_sub := Finset.mem_powerset.mp hγ_pow
        obtain ⟨fl, hfl, _, hγ_sub_fl⟩ := hExtendChainToFlag t ht γ
          (fun x hx => ⟨(Finset.mem_filter.mp (hγ_sub hx)).2.1, hγ_t x hx⟩) hγ_cmp
        have hEqFl : flagSet fl = γ := (Finset.eq_of_subset_of_card_le hγ_sub_fl
          (by rw [(hFlagCards fl hfl).2.2.2.2.2, hγ_4])).symm
        exact ⟨fl, Finset.mem_filter.mpr ⟨hfl, hEqFl.symm ▸ (hI₀_def.symm ▸ hne_I)⟩, hEqFl⟩
    have hLenFS : tris_S.length = M₄.card + F₂₂.card := by
      have hPtLen : ∀ fl ∈ sliceFlagsFinset K_c,
          (let I₀_l := sdIntVerts K_c.n tris_D
           let L := [fl.1, fl.2.1, fl.2.2.1, fl.2.2.2]
           let A := L.filter (fun s => decide (s ∈ I₀_l))
           let B := L.filter (fun s => decide (s ∉ I₀_l))
           match A, B with
           | [a₀], [b₀, b₁, b₂] => sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
           | [a₀, a₁, a₂], [b₀] => sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
           | [a₀, a₁], [b₀, b₁] =>
               sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
               sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
           | _, _ => []).length =
          (if fl ∈ F_mix then 1 else 0) + (if fl ∈ F₂₂ then 1 else 0) := by
        rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
        obtain ⟨hc0, hc1, hc2, _, h3_nI, _⟩ := hFlagCards _ hfl
        obtain ⟨_, _, h01, h12, _, _⟩ := Finset.mem_filter.mp hfl
        have hm0_fl : σ₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm1_fl : σ₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm2_fl : σ₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm3_fl : σ₃ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        dsimp only at h01 h12 hc0 hc1 hc2 h3_nI ⊢
        rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
        have hne01 : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
        have hne02 : σ₀ ≠ σ₂ := fun h => by rw [h] at hc0; omega
        have hne12 : σ₁ ≠ σ₂ := fun h => by rw [h] at hc1; omega
        by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₀, σ₁, σ₂} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hxI h3_nI
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, h0⟩
              · exact ⟨Or.inr (Or.inl rfl), h1⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
          have hc_i : (flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀).card = 3 := by
            rw [hInter, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
          have hInMix : (σ₀, σ₁, σ₂, σ₃) ∈ F_mix := Finset.mem_filter.mpr ⟨hfl, Finset.card_pos.mp (by omega)⟩
          have hNot22 : (σ₀, σ₁, σ₂, σ₃) ∉ F₂₂ := fun h => by have := (Finset.mem_filter.mp h).2; omega
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, hInMix, hNot22, ↓reduceIte]
          rw [hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI)
            (hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI)
            (hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI)]; rfl
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₀, σ₁} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hxI h2
              · exact absurd hxI h3_nI
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, h0⟩
              · exact ⟨Or.inr (Or.inl rfl), h1⟩
          have hc_i : (flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀).card = 2 := by rw [hInter, Finset.card_pair hne01]
          have hInMix : (σ₀, σ₁, σ₂, σ₃) ∈ F_mix := Finset.mem_filter.mpr ⟨hfl, Finset.card_pos.mp (by omega)⟩
          have hIn22 : (σ₀, σ₁, σ₂, σ₃) ∈ F₂₂ := Finset.mem_filter.mpr ⟨hfl, hc_i⟩
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, hInMix, hIn22, ↓reduceIte]
          rw [hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2)
            (hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI)
            (hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI),
            hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2)
            (hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2)
            (hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI)]; rfl
        · 
          exact absurd (hI₀_convex h0 h2 h01.subset h12.subset) h1
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₀} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · rfl
              · exact absurd hxI h1
              · exact absurd hxI h2
              · exact absurd hxI h3_nI
            · rintro rfl; exact ⟨Or.inl rfl, h0⟩
          have hc_i : (flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀).card = 1 := by rw [hInter, Finset.card_singleton]
          have hInMix : (σ₀, σ₁, σ₂, σ₃) ∈ F_mix := Finset.mem_filter.mpr ⟨hfl, Finset.card_pos.mp (by omega)⟩
          have hNot22 : (σ₀, σ₁, σ₂, σ₃) ∉ F₂₂ := fun h => by have := (Finset.mem_filter.mp h).2; omega
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, hInMix, hNot22, ↓reduceIte]
          rw [hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₀ hm0_fl σ₁ hm1_fl h0 h1)
            (hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2)
            (hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI)]; rfl
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₁, σ₂} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact absurd hxI h0
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hxI h3_nI
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), h1⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
          have hc_i : (flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀).card = 2 := by rw [hInter, Finset.card_pair hne12]
          have hInMix : (σ₀, σ₁, σ₂, σ₃) ∈ F_mix := Finset.mem_filter.mpr ⟨hfl, Finset.card_pos.mp (by omega)⟩
          have hIn22 : (σ₀, σ₁, σ₂, σ₃) ∈ F₂₂ := Finset.mem_filter.mpr ⟨hfl, hc_i⟩
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, hInMix, hIn22, ↓reduceIte]
          rw [hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0)
            (hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI)
            (hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI),
            hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0)
            (hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0)
            (hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI)]; rfl
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₁} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact absurd hxI h0
              · rfl
              · exact absurd hxI h2
              · exact absurd hxI h3_nI
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h1⟩
          have hc_i : (flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀).card = 1 := by rw [hInter, Finset.card_singleton]
          have hInMix : (σ₀, σ₁, σ₂, σ₃) ∈ F_mix := Finset.mem_filter.mpr ⟨hfl, Finset.card_pos.mp (by omega)⟩
          have hNot22 : (σ₀, σ₁, σ₂, σ₃) ∉ F₂₂ := fun h => by have := (Finset.mem_filter.mp h).2; omega
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, hInMix, hNot22, ↓reduceIte]
          rw [hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0)
            (hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2)
            (hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI)]; rfl
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₂} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact absurd hxI h0
              · exact absurd hxI h1
              · rfl
              · exact absurd hxI h3_nI
            · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
          have hc_i : (flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀).card = 1 := by rw [hInter, Finset.card_singleton]
          have hInMix : (σ₀, σ₁, σ₂, σ₃) ∈ F_mix := Finset.mem_filter.mpr ⟨hfl, Finset.card_pos.mp (by omega)⟩
          have hNot22 : (σ₀, σ₁, σ₂, σ₃) ∉ F₂₂ := fun h => by have := (Finset.mem_filter.mp h).2; omega
          simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
            not_true_eq_false, not_false_eq_true, hInMix, hNot22, ↓reduceIte]
          rw [hTriOptEq _ _ _ _ _ _ (hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0)
            (hInMidOfFlag _ hfl σ₂ hm2_fl σ₁ hm1_fl h2 h1)
            (hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI)]; rfl
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = ∅ := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl | rfl | rfl) hxI
            · exact h0 hxI
            · exact h1 hxI
            · exact h2 hxI
            · exact h3_nI hxI
          have hNotMix : (σ₀, σ₁, σ₂, σ₃) ∉ F_mix := fun h => by
            rcases (Finset.mem_filter.mp h).2 with ⟨x, hx⟩
            rw [hInter] at hx; exact Finset.notMem_empty x hx
          have hNot22 : (σ₀, σ₁, σ₂, σ₃) ∉ F₂₂ := fun h => by
            have := (Finset.mem_filter.mp h).2; rw [hInter] at this; simp at this
          simp only [List.filter, h0, h1, h2, h3_nI, decide_false,
            not_false_eq_true, hNotMix, hNot22, ↓reduceIte]; rfl
      have hSumEq : tris_S.length =
          ∑ fl ∈ sliceFlagsFinset K_c,
            ((if fl ∈ F_mix then 1 else 0) + (if fl ∈ F₂₂ then 1 else 0)) := by
        dsimp only [tris_S, sliceTris]
        rw [List.length_flatMap, Finset.sum_map_toList]
        exact Finset.sum_congr rfl hPtLen
      rw [hSumEq, Finset.sum_add_distrib]
      have hS_mix : (∑ fl ∈ sliceFlagsFinset K_c, if fl ∈ F_mix then 1 else 0) = F_mix.card := by
        rw [← Finset.card_filter]
        congr 1; ext fl; simp [F_mix]
      have hS_22 : (∑ fl ∈ sliceFlagsFinset K_c, if fl ∈ F₂₂ then 1 else 0) = F₂₂.card := by
        rw [← Finset.card_filter]
        congr 1; ext fl; simp [F₂₂]
      rw [hS_mix, hS_22, hFmix_card]
    
    have hCardES : (surf2Edges N_S tris_S).card = M₃.card + F₂₂.card := by
      let E_S := surf2Edges N_S tris_S
      let comp : Finset (Fin N_S) → Finset (Finset (Fin K.n)) :=
        fun e => e.biUnion (fun j => {(pOf j).1, (pOf j).2})
      let reconstruct : Finset (Finset (Fin K.n)) → Finset (Fin N_S) :=
        fun γ => Finset.univ.filter (fun j => (pOf j).1 ∈ γ ∧ (pOf j).2 ∈ γ)
      let pairSet : Finset (Fin K.n) → Finset (Fin K.n) → Finset (Fin N_S) :=
        fun a b => if h : (a, b) ∈ sdMidpointFinset K_c tris_D then {mkMid a b h} else ∅
      let diag : (Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n) × Finset (Fin K.n)) →
          Finset (Fin N_S) := fun fl =>
        if fl.1 ∈ I₀ then pairSet fl.1 fl.2.2.1 ∪ pairSet fl.2.1 fl.2.2.2
        else pairSet fl.2.1 fl.1 ∪ pairSet fl.2.2.1 fl.2.2.2
      have hSubPair3 : ∀ {e : Finset (Fin N_S)} {j₁ j₂ j₃ : Fin N_S},
          e.card = 2 → e ⊆ {j₁, j₂, j₃} →
          e = {j₁, j₂} ∨ e = {j₁, j₃} ∨ e = {j₂, j₃} := by
        intro e j₁ j₂ j₃ he2 hsub
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
        have hu := hsub (Finset.mem_insert_self u {v})
        have hv := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Finset.pair_comm _ _)
        · exact absurd rfl huv
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Finset.pair_comm _ _))
        · exact Or.inr (Or.inr (Finset.pair_comm _ _))
        · exact absurd rfl huv
      have hFlagSubSimp : ∀ fl ∈ sliceFlagsFinset K_c, ∀ γ : Finset (Finset (Fin K.n)),
          γ ⊆ flagSet fl → γ.Nonempty → γ ∈ sje_sdSimplexChains3 K_c := by
        rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl γ hsub hne
        obtain ⟨_, h0_ne, h01, h12, h23, h3_map⟩ := Finset.mem_filter.mp hfl
        rcases List.mem_map.mp h3_map with ⟨t, ht, h3_eq⟩
        dsimp only [flagSet] at *
        have hFlComb : ({σ₀, σ₁, σ₂, σ₃} : Finset _) ⊆ combSimplices K_c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t, ht,
              h3_eq ▸ (h01.subset.trans h12.subset).trans h23.subset⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, t, ht,
              h3_eq ▸ h12.subset.trans h23.subset⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono (h01.subset.trans h12.subset), t, ht,
              h3_eq ▸ h23.subset⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              h0_ne.mono ((h01.subset.trans h12.subset).trans h23.subset), t, ht, h3_eq ▸ Finset.Subset.rfl⟩
        have hFlCmp : ∀ a ∈ ({σ₀, σ₁, σ₂, σ₃} : Finset _), ∀ b ∈ ({σ₀, σ₁, σ₂, σ₃} : Finset _),
            a ⊆ b ∨ b ⊆ a := by
          intro a ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
          all_goals (try exact Or.inl Finset.Subset.rfl)
          · exact Or.inl h01.subset
          · exact Or.inl (h01.subset.trans h12.subset)
          · exact Or.inl ((h01.subset.trans h12.subset).trans h23.subset)
          · exact Or.inr h01.subset
          · exact Or.inl h12.subset
          · exact Or.inl (h12.subset.trans h23.subset)
          · exact Or.inr (h01.subset.trans h12.subset)
          · exact Or.inr h12.subset
          · exact Or.inl h23.subset
          · exact Or.inr ((h01.subset.trans h12.subset).trans h23.subset)
          · exact Or.inr (h12.subset.trans h23.subset)
          · exact Or.inr h23.subset
        have hFlSubT : ∀ a ∈ ({σ₀, σ₁, σ₂, σ₃} : Finset _), a ⊆ tetFinset t := by
          intro a ha; rw [h3_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact (h01.subset.trans h12.subset).trans h23.subset
          · exact h12.subset.trans h23.subset
          · exact h23.subset
          · exact Finset.Subset.rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hFlComb), hne,
          fun a ha b hb => hFlCmp a (hsub ha) b (hsub hb),
          t, ht, fun a ha => hFlSubT a (hsub ha)⟩
      have hEdgeType3_A : ∀ fl ∈ sliceFlagsFinset K_c,
          ∀ (a₀ b₁ b₂ : Finset (Fin K.n))
            (h₁ : (a₀, b₁) ∈ sdMidpointFinset K_c tris_D)
            (h₂ : (a₀, b₂) ∈ sdMidpointFinset K_c tris_D),
            a₀ ∈ flagSet fl → b₁ ∈ flagSet fl → b₂ ∈ flagSet fl →
            a₀ ∈ I₀ → b₁ ∉ I₀ → b₂ ∉ I₀ → b₁ ≠ b₂ →
            let e : Finset (Fin N_S) := {mkMid a₀ b₁ h₁, mkMid a₀ b₂ h₂}
            e.card = 2 ∧ comp e = {a₀, b₁, b₂} ∧ comp e ∈ M₃ ∧ e = reconstruct (comp e) := by
        intro fl hfl a₀ b₁ b₂ h₁ h₂ ha0_fl hb1_fl hb2_fl ha0_I hb1_nI hb2_nI hb12_ne
        let e : Finset (Fin N_S) := {mkMid a₀ b₁ h₁, mkMid a₀ b₂ h₂}
        have hm_ne : mkMid a₀ b₁ h₁ ≠ mkMid a₀ b₂ h₂ := fun h => by
          have := congr_arg pOf h
          rw [hpOf_mkMid, hpOf_mkMid] at this
          exact hb12_ne (Prod.mk.inj this).2
        have hCompEq : comp e = {a₀, b₁, b₂} := by
          ext x
          simp only [comp, e, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl | rfl, hxj⟩
            · rw [hpOf_mkMid] at hxj
              rcases hxj with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · rw [hpOf_mkMid] at hxj
              rcases hxj with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
          · rintro (hx | hx | hx)
            · rw [hx]; exact ⟨mkMid a₀ b₁ h₁, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inl rfl⟩
            · rw [hx]; exact ⟨mkMid a₀ b₁ h₁, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inr rfl⟩
            · rw [hx]; exact ⟨mkMid a₀ b₂ h₂, Or.inr rfl, by rw [hpOf_mkMid]; exact Or.inr rfl⟩
        have hc3 : ({a₀, b₁, b₂} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hb12_ne]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hb1_nI (h ▸ ha0_I), fun h => hb2_nI (h ▸ ha0_I)⟩
        have hInM3 : ({a₀, b₁, b₂} : Finset _) ∈ M₃ := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hFlagSubSimp fl hfl {a₀, b₁, b₂}
            (Finset.insert_subset_iff.mpr ⟨ha0_fl, Finset.insert_subset_iff.mpr
              ⟨hb1_fl, Finset.singleton_subset_iff.mpr hb2_fl⟩⟩) ⟨a₀, by simp⟩,
            ⟨a₀, Finset.mem_inter.mpr ⟨by simp, hI₀_def ▸ ha0_I⟩⟩,
            ⟨b₁, Finset.mem_sdiff.mpr ⟨by simp, hI₀_def ▸ hb1_nI⟩⟩⟩, hc3⟩
        have hRecEq : e = reconstruct {a₀, b₁, b₂} := by
          ext j
          simp only [e, reconstruct, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl)
            · rw [hpOf_mkMid]; exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
            · rw [hpOf_mkMid]; exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
          · rintro ⟨hj1, hj2⟩
            obtain ⟨hj1_I, hj2_nI⟩ := hpOf_I₀ j
            have h1_eq : (pOf j).1 = a₀ := by
              rcases hj1 with h | h | h
              · exact h
              · exact absurd (h ▸ hj1_I) hb1_nI
              · exact absurd (h ▸ hj1_I) hb2_nI
            rcases hj2 with h | h | h
            · exact absurd (h ▸ ha0_I) hj2_nI
            · exact Or.inl (hpOf_inj ((Prod.ext h1_eq h).trans (hpOf_mkMid a₀ b₁ h₁).symm))
            · exact Or.inr (hpOf_inj ((Prod.ext h1_eq h).trans (hpOf_mkMid a₀ b₂ h₂).symm))
        exact ⟨Finset.card_pair hm_ne, hCompEq, hCompEq ▸ hInM3, hCompEq ▸ hRecEq⟩
      have hEdgeType3_B : ∀ fl ∈ sliceFlagsFinset K_c,
          ∀ (a₁ a₂ b₀ : Finset (Fin K.n))
            (h₁ : (a₁, b₀) ∈ sdMidpointFinset K_c tris_D)
            (h₂ : (a₂, b₀) ∈ sdMidpointFinset K_c tris_D),
            a₁ ∈ flagSet fl → a₂ ∈ flagSet fl → b₀ ∈ flagSet fl →
            a₁ ∈ I₀ → a₂ ∈ I₀ → b₀ ∉ I₀ → a₁ ≠ a₂ →
            let e : Finset (Fin N_S) := {mkMid a₁ b₀ h₁, mkMid a₂ b₀ h₂}
            e.card = 2 ∧ comp e = {a₁, a₂, b₀} ∧ comp e ∈ M₃ ∧ e = reconstruct (comp e) := by
        intro fl hfl a₁ a₂ b₀ h₁ h₂ ha1_fl ha2_fl hb0_fl ha1_I ha2_I hb0_nI ha12_ne
        let e : Finset (Fin N_S) := {mkMid a₁ b₀ h₁, mkMid a₂ b₀ h₂}
        have hm_ne : mkMid a₁ b₀ h₁ ≠ mkMid a₂ b₀ h₂ := fun h => by
          have := congr_arg pOf h
          rw [hpOf_mkMid, hpOf_mkMid] at this
          exact ha12_ne (Prod.mk.inj this).1
        have hCompEq : comp e = {a₁, a₂, b₀} := by
          ext x
          simp only [comp, e, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨j, rfl | rfl, hxj⟩
            · rw [hpOf_mkMid] at hxj
              rcases hxj with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
            · rw [hpOf_mkMid] at hxj
              rcases hxj with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          · rintro (hx | hx | hx)
            · rw [hx]; exact ⟨mkMid a₁ b₀ h₁, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inl rfl⟩
            · rw [hx]; exact ⟨mkMid a₂ b₀ h₂, Or.inr rfl, by rw [hpOf_mkMid]; exact Or.inl rfl⟩
            · rw [hx]; exact ⟨mkMid a₁ b₀ h₁, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inr rfl⟩
        have hc3 : ({a₁, a₂, b₀} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h : a₂ = b₀ => hb0_nI (h ▸ ha2_I))]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨ha12_ne, fun h => hb0_nI (h ▸ ha1_I)⟩
        have hInM3 : ({a₁, a₂, b₀} : Finset _) ∈ M₃ := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hFlagSubSimp fl hfl {a₁, a₂, b₀}
            (Finset.insert_subset_iff.mpr ⟨ha1_fl, Finset.insert_subset_iff.mpr
              ⟨ha2_fl, Finset.singleton_subset_iff.mpr hb0_fl⟩⟩) ⟨a₁, by simp⟩,
            ⟨a₁, Finset.mem_inter.mpr ⟨by simp, hI₀_def ▸ ha1_I⟩⟩,
            ⟨b₀, Finset.mem_sdiff.mpr ⟨by simp, hI₀_def ▸ hb0_nI⟩⟩⟩, hc3⟩
        have hRecEq : e = reconstruct {a₁, a₂, b₀} := by
          ext j
          simp only [e, reconstruct, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl)
            · rw [hpOf_mkMid]; exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
            · rw [hpOf_mkMid]; exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · rintro ⟨hj1, hj2⟩
            obtain ⟨hj1_I, hj2_nI⟩ := hpOf_I₀ j
            have h2_eq : (pOf j).2 = b₀ := by
              rcases hj2 with h | h | h
              · exact absurd (h ▸ ha1_I) hj2_nI
              · exact absurd (h ▸ ha2_I) hj2_nI
              · exact h
            rcases hj1 with h | h | h
            · exact Or.inl (hpOf_inj ((Prod.ext h h2_eq).trans (hpOf_mkMid a₁ b₀ h₁).symm))
            · exact Or.inr (hpOf_inj ((Prod.ext h h2_eq).trans (hpOf_mkMid a₂ b₀ h₂).symm))
            · exact absurd (h ▸ hj1_I) hb0_nI
        exact ⟨Finset.card_pair hm_ne, hCompEq, hCompEq ▸ hInM3, hCompEq ▸ hRecEq⟩
      have hDiagProps : ∀ fl ∈ F₂₂,
          diag fl ∈ E_S ∧ comp (diag fl) = flagSet fl ∧ (comp (diag fl)).card = 4 := by
        rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl_22
        rcases Finset.mem_filter.mp hfl_22 with ⟨hfl, hc_i2⟩
        obtain ⟨hc0, hc1, hc2, hc3, h3_nI, hc_fl4⟩ := hFlagCards _ hfl
        obtain ⟨_, _, h01, h12, _, _⟩ := Finset.mem_filter.mp hfl
        have hm0_fl : σ₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm1_fl : σ₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm2_fl : σ₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm3_fl : σ₃ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        dsimp only at h01 h12 hc0 hc1 hc2 hc3 h3_nI
        have hne01 : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
        have hne02 : σ₀ ≠ σ₂ := fun h => by rw [h] at hc0; omega
        have hne12 : σ₁ ≠ σ₂ := fun h => by rw [h] at hc1; omega
        by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₀, σ₁, σ₂} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hxI h3_nI
            · rintro (rfl | rfl | rfl) <;> [exact ⟨Or.inl rfl, h0⟩; exact ⟨Or.inr (Or.inl rfl), h1⟩;
                exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩]
          rw [hInter, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12] at hc_i2
          omega
        · 
          have hd02 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
          have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
          have hd12 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
          have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
          have hDiagEq : diag (σ₀, σ₁, σ₂, σ₃) = {mkMid σ₀ σ₂ hd02, mkMid σ₁ σ₃ hd13} := by
            dsimp only [diag, pairSet]
            rw [if_pos h0, dif_pos hd02, dif_pos hd13, Finset.singleton_union]
          have hm_ne : mkMid σ₀ σ₂ hd02 ≠ mkMid σ₁ σ₃ hd13 := fun h => by
            have := congr_arg pOf h; rw [hpOf_mkMid, hpOf_mkMid] at this
            exact hne01 (Prod.mk.inj this).1
          have hT1_in : ({mkMid σ₀ σ₂ hd02, mkMid σ₀ σ₃ hd03, mkMid σ₁ σ₃ hd13} : Finset _) ∈ tris_S := by
            refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
            change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
            dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
            simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13]
            exact List.mem_cons_self
          have hCompEq : comp {mkMid σ₀ σ₂ hd02, mkMid σ₁ σ₃ hd13} = flagSet (σ₀, σ₁, σ₂, σ₃) := by
            ext x
            simp only [comp, flagSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨j, rfl | rfl, hxj⟩ <;> rw [hpOf_mkMid] at hxj
              · rcases hxj with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl))]
              · rcases hxj with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))]
            · rintro (hx | hx | hx | hx)
              · rw [hx]; exact ⟨mkMid σ₀ σ₂ hd02, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inl rfl⟩
              · rw [hx]; exact ⟨mkMid σ₁ σ₃ hd13, Or.inr rfl, by rw [hpOf_mkMid]; exact Or.inl rfl⟩
              · rw [hx]; exact ⟨mkMid σ₀ σ₂ hd02, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inr rfl⟩
              · rw [hx]; exact ⟨mkMid σ₁ σ₃ hd13, Or.inr rfl, by rw [hpOf_mkMid]; exact Or.inr rfl⟩
          rw [hDiagEq]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hm_ne,
            _, hT1_in, fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩,
            hCompEq, hCompEq ▸ hc_fl4⟩
        · exact absurd (hI₀_convex h0 h2 h01.subset h12.subset) h1
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₀} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · rfl
              · exact absurd hxI h1
              · exact absurd hxI h2
              · exact absurd hxI h3_nI
            · rintro rfl; exact ⟨Or.inl rfl, h0⟩
          rw [hInter, Finset.card_singleton] at hc_i2; omega
        · 
          have hd10 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
          have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
          have hd20 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
          have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
          have hDiagEq : diag (σ₀, σ₁, σ₂, σ₃) = {mkMid σ₁ σ₀ hd10, mkMid σ₂ σ₃ hd23} := by
            dsimp only [diag, pairSet]
            rw [if_neg h0, dif_pos hd10, dif_pos hd23, Finset.singleton_union]
          have hm_ne : mkMid σ₁ σ₀ hd10 ≠ mkMid σ₂ σ₃ hd23 := fun h => by
            have := congr_arg pOf h; rw [hpOf_mkMid, hpOf_mkMid] at this
            exact hne12 (Prod.mk.inj this).1
          have hT1_in : ({mkMid σ₁ σ₀ hd10, mkMid σ₁ σ₃ hd13, mkMid σ₂ σ₃ hd23} : Finset _) ∈ tris_S := by
            refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
            change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
            dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
            simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23]
            exact List.mem_cons_self
          have hCompEq : comp {mkMid σ₁ σ₀ hd10, mkMid σ₂ σ₃ hd23} = flagSet (σ₀, σ₁, σ₂, σ₃) := by
            ext x
            simp only [comp, flagSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨j, rfl | rfl, hxj⟩ <;> rw [hpOf_mkMid] at hxj
              · rcases hxj with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]
              · rcases hxj with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
            · rintro (hx | hx | hx | hx)
              · rw [hx]; exact ⟨mkMid σ₁ σ₀ hd10, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inr rfl⟩
              · rw [hx]; exact ⟨mkMid σ₁ σ₀ hd10, Or.inl rfl, by rw [hpOf_mkMid]; exact Or.inl rfl⟩
              · rw [hx]; exact ⟨mkMid σ₂ σ₃ hd23, Or.inr rfl, by rw [hpOf_mkMid]; exact Or.inl rfl⟩
              · rw [hx]; exact ⟨mkMid σ₂ σ₃ hd23, Or.inr rfl, by rw [hpOf_mkMid]; exact Or.inr rfl⟩
          rw [hDiagEq]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hm_ne,
            _, hT1_in, fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩,
            hCompEq, hCompEq ▸ hc_fl4⟩
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₁} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact absurd hxI h0
              · rfl
              · exact absurd hxI h2
              · exact absurd hxI h3_nI
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h1⟩
          rw [hInter, Finset.card_singleton] at hc_i2; omega
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₂} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact absurd hxI h0
              · exact absurd hxI h1
              · rfl
              · exact absurd hxI h3_nI
            · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
          rw [hInter, Finset.card_singleton] at hc_i2; omega
        · 
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = ∅ := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl | rfl | rfl) hxI
            · exact h0 hxI
            · exact h1 hxI
            · exact h2 hxI
            · exact h3_nI hxI
          rw [hInter, Finset.card_empty] at hc_i2; omega
      have hClassifyES : ∀ e ∈ E_S,
          (comp e ∈ M₃ ∧ e = reconstruct (comp e)) ∨
          ((comp e).card = 4 ∧ ∃ fl ∈ F₂₂, e = diag fl) := by
        intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨he2, T, hT_in, heT⟩
        rcases List.mem_flatMap.mp hT_in with ⟨⟨σ₀, σ₁, σ₂, σ₃⟩, hfl_l, hT_emit⟩
        have hfl : (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K_c := Finset.mem_toList.mp hfl_l
        obtain ⟨hc0, hc1, hc2, hc3, h3_nI, _⟩ := hFlagCards _ hfl
        obtain ⟨_, _, h01, h12, _, _⟩ := Finset.mem_filter.mp hfl
        have hm0_fl : σ₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm1_fl : σ₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm2_fl : σ₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        have hm3_fl : σ₃ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
        dsimp only at h01 h12 hc0 hc1 hc2 hc3 h3_nI
        have hne01 : σ₀ ≠ σ₁ := fun h => by rw [h] at hc0; omega
        have hne02 : σ₀ ≠ σ₂ := fun h => by rw [h] at hc0; omega
        have hne03 : σ₀ ≠ σ₃ := fun h => by rw [h] at hc0; omega
        have hne12 : σ₁ ≠ σ₂ := fun h => by rw [h] at hc1; omega
        have hne13 : σ₁ ≠ σ₃ := fun h => by rw [h] at hc1; omega
        have hne23 : σ₂ ≠ σ₃ := fun h => by rw [h] at hc2; omega
        change T ∈ (let I_l := sdIntVerts K_c.n tris_D; _) at hT_emit
        dsimp only at hT_emit
        rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm] at hT_emit
        by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
        all_goals simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true] at hT_emit
        · 
          have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
          have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
          have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
          rw [hTriOptEq _ _ _ _ _ _ hd03 hd13 hd23] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSubPair3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨(hEdgeType3_B _ hfl σ₀ σ₁ σ₃ hd03 hd13 hm0_fl hm1_fl hm3_fl h0 h1 h3_nI hne01).2.2.1,
              (hEdgeType3_B _ hfl σ₀ σ₁ σ₃ hd03 hd13 hm0_fl hm1_fl hm3_fl h0 h1 h3_nI hne01).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_B _ hfl σ₀ σ₂ σ₃ hd03 hd23 hm0_fl hm2_fl hm3_fl h0 h2 h3_nI hne02).2.2.1,
              (hEdgeType3_B _ hfl σ₀ σ₂ σ₃ hd03 hd23 hm0_fl hm2_fl hm3_fl h0 h2 h3_nI hne02).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_B _ hfl σ₁ σ₂ σ₃ hd13 hd23 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne12).2.2.1,
              (hEdgeType3_B _ hfl σ₁ σ₂ σ₃ hd13 hd23 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne12).2.2.2⟩
        · 
          have hd02 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
          have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
          have hd12 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
          have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₀, σ₁} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hxI h2
              · exact absurd hxI h3_nI
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, h0⟩
              · exact ⟨Or.inr (Or.inl rfl), h1⟩
          have hIn22 : (σ₀, σ₁, σ₂, σ₃) ∈ F₂₂ := Finset.mem_filter.mpr
            ⟨hfl, by rw [hInter, Finset.card_pair hne01]⟩
          have hDiagEq : diag (σ₀, σ₁, σ₂, σ₃) = {mkMid σ₀ σ₂ hd02, mkMid σ₁ σ₃ hd13} := by
            dsimp only [diag, pairSet]; rw [if_pos h0, dif_pos hd02, dif_pos hd13, Finset.singleton_union]
          rw [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13] at hT_emit
          rcases List.mem_cons.mp hT_emit with rfl | hT2
          · rcases hSubPair3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₀ σ₂ σ₃ hd02 hd03 hm0_fl hm2_fl hm3_fl h0 h2 h3_nI hne23).2.2.1,
                (hEdgeType3_A _ hfl σ₀ σ₂ σ₃ hd02 hd03 hm0_fl hm2_fl hm3_fl h0 h2 h3_nI hne23).2.2.2⟩
            · exact Or.inr ⟨hDiagEq ▸ (hDiagProps _ hIn22).2.2, (σ₀, σ₁, σ₂, σ₃), hIn22, hDiagEq.symm⟩
            · exact Or.inl ⟨(hEdgeType3_B _ hfl σ₀ σ₁ σ₃ hd03 hd13 hm0_fl hm1_fl hm3_fl h0 h1 h3_nI hne01).2.2.1,
                (hEdgeType3_B _ hfl σ₀ σ₁ σ₃ hd03 hd13 hm0_fl hm1_fl hm3_fl h0 h1 h3_nI hne01).2.2.2⟩
          · rw [List.mem_singleton.mp hT2] at heT
            rcases hSubPair3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨(hEdgeType3_B _ hfl σ₀ σ₁ σ₂ hd02 hd12 hm0_fl hm1_fl hm2_fl h0 h1 h2 hne01).2.2.1,
                (hEdgeType3_B _ hfl σ₀ σ₁ σ₂ hd02 hd12 hm0_fl hm1_fl hm2_fl h0 h1 h2 hne01).2.2.2⟩
            · exact Or.inr ⟨hDiagEq ▸ (hDiagProps _ hIn22).2.2, (σ₀, σ₁, σ₂, σ₃), hIn22, hDiagEq.symm⟩
            · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₁ σ₂ σ₃ hd12 hd13 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne23).2.2.1,
                (hEdgeType3_A _ hfl σ₁ σ₂ σ₃ hd12 hd13 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne23).2.2.2⟩
        · exact absurd (hI₀_convex h0 h2 h01.subset h12.subset) h1
        · 
          have hd01 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₁ hm1_fl h0 h1
          have hd02 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
          have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
          rw [hTriOptEq _ _ _ _ _ _ hd01 hd02 hd03] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSubPair3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₀ σ₁ σ₂ hd01 hd02 hm0_fl hm1_fl hm2_fl h0 h1 h2 hne12).2.2.1,
              (hEdgeType3_A _ hfl σ₀ σ₁ σ₂ hd01 hd02 hm0_fl hm1_fl hm2_fl h0 h1 h2 hne12).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₀ σ₁ σ₃ hd01 hd03 hm0_fl hm1_fl hm3_fl h0 h1 h3_nI hne13).2.2.1,
              (hEdgeType3_A _ hfl σ₀ σ₁ σ₃ hd01 hd03 hm0_fl hm1_fl hm3_fl h0 h1 h3_nI hne13).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₀ σ₂ σ₃ hd02 hd03 hm0_fl hm2_fl hm3_fl h0 h2 h3_nI hne23).2.2.1,
              (hEdgeType3_A _ hfl σ₀ σ₂ σ₃ hd02 hd03 hm0_fl hm2_fl hm3_fl h0 h2 h3_nI hne23).2.2.2⟩
        · 
          have hd10 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
          have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
          have hd20 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
          have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
          have hInter : flagSet (σ₀, σ₁, σ₂, σ₃) ∩ I₀ = {σ₁, σ₂} := by
            ext x; simp only [flagSet, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxI⟩
              · exact absurd hxI h0
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hxI h3_nI
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), h1⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
          have hIn22 : (σ₀, σ₁, σ₂, σ₃) ∈ F₂₂ := Finset.mem_filter.mpr
            ⟨hfl, by rw [hInter, Finset.card_pair hne12]⟩
          have hDiagEq : diag (σ₀, σ₁, σ₂, σ₃) = {mkMid σ₁ σ₀ hd10, mkMid σ₂ σ₃ hd23} := by
            dsimp only [diag, pairSet]; rw [if_neg h0, dif_pos hd10, dif_pos hd23, Finset.singleton_union]
          rw [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23] at hT_emit
          rcases List.mem_cons.mp hT_emit with rfl | hT2
          · rcases hSubPair3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₁ σ₀ σ₃ hd10 hd13 hm1_fl hm0_fl hm3_fl h1 h0 h3_nI hne03).2.2.1,
                (hEdgeType3_A _ hfl σ₁ σ₀ σ₃ hd10 hd13 hm1_fl hm0_fl hm3_fl h1 h0 h3_nI hne03).2.2.2⟩
            · exact Or.inr ⟨hDiagEq ▸ (hDiagProps _ hIn22).2.2, (σ₀, σ₁, σ₂, σ₃), hIn22, hDiagEq.symm⟩
            · exact Or.inl ⟨(hEdgeType3_B _ hfl σ₁ σ₂ σ₃ hd13 hd23 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne12).2.2.1,
                (hEdgeType3_B _ hfl σ₁ σ₂ σ₃ hd13 hd23 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne12).2.2.2⟩
          · rw [List.mem_singleton.mp hT2] at heT
            rcases hSubPair3 he2 heT with rfl | rfl | rfl
            · exact Or.inl ⟨(hEdgeType3_B _ hfl σ₁ σ₂ σ₀ hd10 hd20 hm1_fl hm2_fl hm0_fl h1 h2 h0 hne12).2.2.1,
                (hEdgeType3_B _ hfl σ₁ σ₂ σ₀ hd10 hd20 hm1_fl hm2_fl hm0_fl h1 h2 h0 hne12).2.2.2⟩
            · exact Or.inr ⟨hDiagEq ▸ (hDiagProps _ hIn22).2.2, (σ₀, σ₁, σ₂, σ₃), hIn22, hDiagEq.symm⟩
            · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₂ σ₀ σ₃ hd20 hd23 hm2_fl hm0_fl hm3_fl h2 h0 h3_nI hne03).2.2.1,
                (hEdgeType3_A _ hfl σ₂ σ₀ σ₃ hd20 hd23 hm2_fl hm0_fl hm3_fl h2 h0 h3_nI hne03).2.2.2⟩
        · 
          have hd10 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
          have hd12 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
          have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
          rw [hTriOptEq _ _ _ _ _ _ hd10 hd12 hd13] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSubPair3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₁ σ₀ σ₂ hd10 hd12 hm1_fl hm0_fl hm2_fl h1 h0 h2 hne02).2.2.1,
              (hEdgeType3_A _ hfl σ₁ σ₀ σ₂ hd10 hd12 hm1_fl hm0_fl hm2_fl h1 h0 h2 hne02).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₁ σ₀ σ₃ hd10 hd13 hm1_fl hm0_fl hm3_fl h1 h0 h3_nI hne03).2.2.1,
              (hEdgeType3_A _ hfl σ₁ σ₀ σ₃ hd10 hd13 hm1_fl hm0_fl hm3_fl h1 h0 h3_nI hne03).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₁ σ₂ σ₃ hd12 hd13 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne23).2.2.1,
              (hEdgeType3_A _ hfl σ₁ σ₂ σ₃ hd12 hd13 hm1_fl hm2_fl hm3_fl h1 h2 h3_nI hne23).2.2.2⟩
        · 
          have hd20 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
          have hd21 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₁ hm1_fl h2 h1
          have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
          rw [hTriOptEq _ _ _ _ _ _ hd20 hd21 hd23] at hT_emit
          rw [List.mem_singleton.mp hT_emit] at heT
          rcases hSubPair3 he2 heT with rfl | rfl | rfl
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₂ σ₀ σ₁ hd20 hd21 hm2_fl hm0_fl hm1_fl h2 h0 h1 hne01).2.2.1,
              (hEdgeType3_A _ hfl σ₂ σ₀ σ₁ hd20 hd21 hm2_fl hm0_fl hm1_fl h2 h0 h1 hne01).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₂ σ₀ σ₃ hd20 hd23 hm2_fl hm0_fl hm3_fl h2 h0 h3_nI hne03).2.2.1,
              (hEdgeType3_A _ hfl σ₂ σ₀ σ₃ hd20 hd23 hm2_fl hm0_fl hm3_fl h2 h0 h3_nI hne03).2.2.2⟩
          · exact Or.inl ⟨(hEdgeType3_A _ hfl σ₂ σ₁ σ₃ hd21 hd23 hm2_fl hm1_fl hm3_fl h2 h1 h3_nI hne13).2.2.1,
              (hEdgeType3_A _ hfl σ₂ σ₁ σ₃ hd21 hd23 hm2_fl hm1_fl hm3_fl h2 h1 h3_nI hne13).2.2.2⟩
        · cases hT_emit
      let E₃ := E_S.filter (fun e => (comp e).card = 3)
      let E₄ := E_S.filter (fun e => ¬ (comp e).card = 3)
      have hSplitES : E₃.card + E₄.card = E_S.card := Finset.card_filter_add_card_filter_not _
      have hE3_card : E₃.card = M₃.card := by
        refine Finset.card_bij (fun e _ => comp e) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨he_ES, hc3⟩
          rcases hClassifyES e he_ES with ⟨hM3, _⟩ | ⟨hc4, _⟩
          · exact hM3
          · omega
        · intro e₁ he₁ e₂ he₂ hEq
          rcases Finset.mem_filter.mp he₁ with ⟨he₁_ES, hc3_1⟩
          rcases Finset.mem_filter.mp he₂ with ⟨he₂_ES, hc3_2⟩
          have h1 : e₁ = reconstruct (comp e₁) := by
            rcases hClassifyES e₁ he₁_ES with ⟨_, hr⟩ | ⟨hc4, _⟩ <;> [exact hr; omega]
          have h2 : e₂ = reconstruct (comp e₂) := by
            rcases hClassifyES e₂ he₂_ES with ⟨_, hr⟩ | ⟨hc4, _⟩ <;> [exact hr; omega]
          rw [h1, h2, hEq]
        · intro γ hγ
          rcases Finset.mem_filter.mp hγ with ⟨hγ_M, hγ_3⟩
          rcases Finset.mem_filter.mp hγ_M with ⟨hγ_s, hne_I, hne_nI⟩
          rcases Finset.mem_filter.mp hγ_s with ⟨hγ_pow, _, hγ_cmp, t, ht, hγ_t⟩
          have hγ_sub := Finset.mem_powerset.mp hγ_pow
          obtain ⟨⟨σ₀, σ₁, σ₂, σ₃⟩, hfl, _, hγ_sub_fl⟩ := hExtendChainToFlag t ht γ
            (fun x hx => ⟨(Finset.mem_filter.mp (hγ_sub hx)).2.1, hγ_t x hx⟩) hγ_cmp
          obtain ⟨_, _, h01, h12, _, _⟩ := Finset.mem_filter.mp hfl
          have h3_nI : σ₃ ∉ I₀ := (hFlagCards _ hfl).2.2.2.2.1
          have hm0_fl : σ₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
          have hm1_fl : σ₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
          have hm2_fl : σ₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
          have hm3_fl : σ₃ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := by simp [flagSet]
          have hCardPart : (γ ∩ I₀).card + (γ \ I₀).card = 3 := by
            rw [← hγ_3]
            have h1 : γ ∩ I₀ = γ.filter (· ∈ I₀) := by ext x; simp
            have h2 : γ \ I₀ = γ.filter (fun x => ¬ x ∈ I₀) := by ext x; simp
            rw [h1, h2]; exact Finset.card_filter_add_card_filter_not _
          have hcI_ge1 : 1 ≤ (γ ∩ I₀).card := Finset.one_le_card.mpr (hI₀_def.symm ▸ hne_I)
          have hcnI_ge1 : 1 ≤ (γ \ I₀).card := Finset.one_le_card.mpr (hI₀_def.symm ▸ hne_nI)
          rcases (by omega : (γ ∩ I₀).card = 1 ∧ (γ \ I₀).card = 2 ∨
              (γ ∩ I₀).card = 2 ∧ (γ \ I₀).card = 1) with ⟨hcI_1, hcnI_2⟩ | ⟨hcI_2, hcnI_1⟩
          · obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hcI_1
            obtain ⟨b₁, b₂, hb12_ne, hb_eq⟩ := Finset.card_eq_two.mp hcnI_2
            have ha0_in : a₀ ∈ γ ∩ I₀ := ha₀_eq ▸ Finset.mem_singleton_self a₀
            have hb1_in : b₁ ∈ γ \ I₀ := hb_eq ▸ Finset.mem_insert_self b₁ {b₂}
            have hb2_in : b₂ ∈ γ \ I₀ := hb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
            have ha0_I : a₀ ∈ I₀ := Finset.mem_of_mem_inter_right ha0_in
            have hb1_nI : b₁ ∉ I₀ := (Finset.mem_sdiff.mp hb1_in).2
            have hb2_nI : b₂ ∉ I₀ := (Finset.mem_sdiff.mp hb2_in).2
            have ha0_fl : a₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hγ_sub_fl (Finset.mem_of_mem_inter_left ha0_in)
            have hb1_fl : b₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hγ_sub_fl (Finset.mem_sdiff.mp hb1_in).1
            have hb2_fl : b₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hγ_sub_fl (Finset.mem_sdiff.mp hb2_in).1
            have hd1 := hInMidOfFlag _ hfl a₀ ha0_fl b₁ hb1_fl ha0_I hb1_nI
            have hd2 := hInMidOfFlag _ hfl a₀ ha0_fl b₂ hb2_fl ha0_I hb2_nI
            have hγ_eq : {a₀, b₁, b₂} = γ := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl)
                · exact Finset.mem_of_mem_inter_left ha0_in
                · exact (Finset.mem_sdiff.mp hb1_in).1
                · exact (Finset.mem_sdiff.mp hb2_in).1
              · intro hx
                by_cases hxI : x ∈ I₀
                · exact Or.inl (Finset.mem_singleton.mp (ha₀_eq ▸ Finset.mem_inter.mpr ⟨hx, hxI⟩))
                · exact Or.inr ((Finset.mem_insert.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxI⟩)).imp
                    id Finset.mem_singleton.mp)
            obtain ⟨he2, hCompEq, _, _⟩ :=
              hEdgeType3_A _ hfl a₀ b₁ b₂ hd1 hd2 ha0_fl hb1_fl hb2_fl ha0_I hb1_nI hb2_nI hb12_ne
            refine ⟨{mkMid a₀ b₁ hd1, mkMid a₀ b₂ hd2}, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, ?_⟩,
               by rw [hCompEq, hγ_eq, hγ_3]⟩, hCompEq.trans hγ_eq⟩
            
            dsimp only [flagSet] at h01 h12 h3_nI ha0_fl hb1_fl hb2_fl
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha0_fl hb1_fl hb2_fl
            by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
            · 
              have e1 : b₁ = σ₃ := by
                rcases hb1_fl with h | h | h | h
                · exact absurd h0 (h ▸ hb1_nI)
                · exact absurd h1 (h ▸ hb1_nI)
                · exact absurd h2 (h ▸ hb1_nI)
                · exact h
              have e2 : b₂ = σ₃ := by
                rcases hb2_fl with h | h | h | h
                · exact absurd h0 (h ▸ hb2_nI)
                · exact absurd h1 (h ▸ hb2_nI)
                · exact absurd h2 (h ▸ hb2_nI)
                · exact h
              exact absurd (e1.trans e2.symm) hb12_ne
            · 
              have hd02 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
              have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
              have hd12 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
              have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
              have hEmit2 : ∀ T ∈ ([{mkMid σ₀ σ₂ hd02, mkMid σ₀ σ₃ hd03, mkMid σ₁ σ₃ hd13},
                  {mkMid σ₀ σ₂ hd02, mkMid σ₁ σ₂ hd12, mkMid σ₁ σ₃ hd13}] : List _), T ∈ tris_S := by
                intro T hT
                refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
                change T ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rwa [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13]
              have hb1_23 : b₁ = σ₂ ∨ b₁ = σ₃ := by
                rcases hb1_fl with h | h | h | h
                · exact absurd h0 (h ▸ hb1_nI)
                · exact absurd h1 (h ▸ hb1_nI)
                · exact Or.inl h
                · exact Or.inr h
              have hb2_23 : b₂ = σ₂ ∨ b₂ = σ₃ := by
                rcases hb2_fl with h | h | h | h
                · exact absurd h0 (h ▸ hb2_nI)
                · exact absurd h1 (h ▸ hb2_nI)
                · exact Or.inl h
                · exact Or.inr h
              rcases ha0_fl with ha_e | ha_e | ha_e | ha_e
              · refine ⟨_, hEmit2 _ List.mem_cons_self, fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases hb1_23 with hb_e | hb_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases hb2_23 with hb_e | hb_e <;> simp [ha_e, hb_e]
              · refine ⟨_, hEmit2 _ (List.mem_cons_of_mem _ List.mem_cons_self), fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases hb1_23 with hb_e | hb_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases hb2_23 with hb_e | hb_e <;> simp [ha_e, hb_e]
              · exact absurd (ha_e ▸ ha0_I) h2
              · exact absurd (ha_e ▸ ha0_I) h3_nI
            · exact absurd (hI₀_convex h0 h2 h01.subset h12.subset) h1
            · 
              have ha0_eq0 : a₀ = σ₀ := by
                rcases ha0_fl with h | h | h | h
                · exact h
                · exact absurd (h ▸ ha0_I) h1
                · exact absurd (h ▸ ha0_I) h2
                · exact absurd (h ▸ ha0_I) h3_nI
              have hd01 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₁ hm1_fl h0 h1
              have hd02 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
              have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
              refine ⟨{mkMid σ₀ σ₁ hd01, mkMid σ₀ σ₂ hd02, mkMid σ₀ σ₃ hd03},
                List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, fun z hz => ?_⟩
              · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rw [hTriOptEq _ _ _ _ _ _ hd01 hd02 hd03]; exact List.mem_singleton_self _
              · rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases hb1_fl with hb_e | hb_e | hb_e | hb_e
                  · exact absurd h0 (hb_e ▸ hb1_nI)
                  · simp [ha0_eq0, hb_e]
                  · simp [ha0_eq0, hb_e]
                  · simp [ha0_eq0, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases hb2_fl with hb_e | hb_e | hb_e | hb_e
                  · exact absurd h0 (hb_e ▸ hb2_nI)
                  · simp [ha0_eq0, hb_e]
                  · simp [ha0_eq0, hb_e]
                  · simp [ha0_eq0, hb_e]
            · 
              have hd10 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
              have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
              have hd20 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
              have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
              have hEmit2 : ∀ T ∈ ([{mkMid σ₁ σ₀ hd10, mkMid σ₁ σ₃ hd13, mkMid σ₂ σ₃ hd23},
                  {mkMid σ₁ σ₀ hd10, mkMid σ₂ σ₀ hd20, mkMid σ₂ σ₃ hd23}] : List _), T ∈ tris_S := by
                intro T hT
                refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
                change T ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rwa [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23]
              have hb1_03 : b₁ = σ₀ ∨ b₁ = σ₃ := by
                rcases hb1_fl with h | h | h | h
                · exact Or.inl h
                · exact absurd h1 (h ▸ hb1_nI)
                · exact absurd h2 (h ▸ hb1_nI)
                · exact Or.inr h
              have hb2_03 : b₂ = σ₀ ∨ b₂ = σ₃ := by
                rcases hb2_fl with h | h | h | h
                · exact Or.inl h
                · exact absurd h1 (h ▸ hb2_nI)
                · exact absurd h2 (h ▸ hb2_nI)
                · exact Or.inr h
              rcases ha0_fl with ha_e | ha_e | ha_e | ha_e
              · exact absurd (ha_e ▸ ha0_I) h0
              · refine ⟨_, hEmit2 _ List.mem_cons_self, fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases hb1_03 with hb_e | hb_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases hb2_03 with hb_e | hb_e <;> simp [ha_e, hb_e]
              · refine ⟨_, hEmit2 _ (List.mem_cons_of_mem _ List.mem_cons_self), fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases hb1_03 with hb_e | hb_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases hb2_03 with hb_e | hb_e <;> simp [ha_e, hb_e]
              · exact absurd (ha_e ▸ ha0_I) h3_nI
            · 
              have ha0_eq1 : a₀ = σ₁ := by
                rcases ha0_fl with h | h | h | h
                · exact absurd (h ▸ ha0_I) h0
                · exact h
                · exact absurd (h ▸ ha0_I) h2
                · exact absurd (h ▸ ha0_I) h3_nI
              have hd10 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
              have hd12 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
              have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
              refine ⟨{mkMid σ₁ σ₀ hd10, mkMid σ₁ σ₂ hd12, mkMid σ₁ σ₃ hd13},
                List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, fun z hz => ?_⟩
              · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rw [hTriOptEq _ _ _ _ _ _ hd10 hd12 hd13]; exact List.mem_singleton_self _
              · rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases hb1_fl with hb_e | hb_e | hb_e | hb_e
                  · simp [ha0_eq1, hb_e]
                  · exact absurd h1 (hb_e ▸ hb1_nI)
                  · simp [ha0_eq1, hb_e]
                  · simp [ha0_eq1, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases hb2_fl with hb_e | hb_e | hb_e | hb_e
                  · simp [ha0_eq1, hb_e]
                  · exact absurd h1 (hb_e ▸ hb2_nI)
                  · simp [ha0_eq1, hb_e]
                  · simp [ha0_eq1, hb_e]
            · 
              have ha0_eq2 : a₀ = σ₂ := by
                rcases ha0_fl with h | h | h | h
                · exact absurd (h ▸ ha0_I) h0
                · exact absurd (h ▸ ha0_I) h1
                · exact h
                · exact absurd (h ▸ ha0_I) h3_nI
              have hd20 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
              have hd21 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₁ hm1_fl h2 h1
              have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
              refine ⟨{mkMid σ₂ σ₀ hd20, mkMid σ₂ σ₁ hd21, mkMid σ₂ σ₃ hd23},
                List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, fun z hz => ?_⟩
              · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rw [hTriOptEq _ _ _ _ _ _ hd20 hd21 hd23]; exact List.mem_singleton_self _
              · rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases hb1_fl with hb_e | hb_e | hb_e | hb_e
                  · simp [ha0_eq2, hb_e]
                  · simp [ha0_eq2, hb_e]
                  · exact absurd h2 (hb_e ▸ hb1_nI)
                  · simp [ha0_eq2, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases hb2_fl with hb_e | hb_e | hb_e | hb_e
                  · simp [ha0_eq2, hb_e]
                  · simp [ha0_eq2, hb_e]
                  · exact absurd h2 (hb_e ▸ hb2_nI)
                  · simp [ha0_eq2, hb_e]
            · rcases ha0_fl with h | h | h | h
              · exact absurd (h ▸ ha0_I) h0
              · exact absurd (h ▸ ha0_I) h1
              · exact absurd (h ▸ ha0_I) h2
              · exact absurd (h ▸ ha0_I) h3_nI
          · obtain ⟨a₁, a₂, ha12_ne, ha_eq⟩ := Finset.card_eq_two.mp hcI_2
            obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hcnI_1
            have ha1_in : a₁ ∈ γ ∩ I₀ := ha_eq ▸ Finset.mem_insert_self a₁ {a₂}
            have ha2_in : a₂ ∈ γ ∩ I₀ := ha_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
            have hb0_in : b₀ ∈ γ \ I₀ := hb₀_eq ▸ Finset.mem_singleton_self b₀
            have ha1_I : a₁ ∈ I₀ := Finset.mem_of_mem_inter_right ha1_in
            have ha2_I : a₂ ∈ I₀ := Finset.mem_of_mem_inter_right ha2_in
            have hb0_nI : b₀ ∉ I₀ := (Finset.mem_sdiff.mp hb0_in).2
            have ha1_fl : a₁ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hγ_sub_fl (Finset.mem_of_mem_inter_left ha1_in)
            have ha2_fl : a₂ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hγ_sub_fl (Finset.mem_of_mem_inter_left ha2_in)
            have hb0_fl : b₀ ∈ flagSet (σ₀, σ₁, σ₂, σ₃) := hγ_sub_fl (Finset.mem_sdiff.mp hb0_in).1
            have hd1 := hInMidOfFlag _ hfl a₁ ha1_fl b₀ hb0_fl ha1_I hb0_nI
            have hd2 := hInMidOfFlag _ hfl a₂ ha2_fl b₀ hb0_fl ha2_I hb0_nI
            have hγ_eq : {a₁, a₂, b₀} = γ := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (hx | hx | hx)
                · rw [hx]; exact Finset.mem_of_mem_inter_left ha1_in
                · rw [hx]; exact Finset.mem_of_mem_inter_left ha2_in
                · rw [hx]; exact (Finset.mem_sdiff.mp hb0_in).1
              · intro hx
                by_cases hxI : x ∈ I₀
                · rcases Finset.mem_insert.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hx, hxI⟩) with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
                · exact Or.inr (Or.inr (Finset.mem_singleton.mp (hb₀_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxI⟩)))
            obtain ⟨he2, hCompEq, _, _⟩ :=
              hEdgeType3_B _ hfl a₁ a₂ b₀ hd1 hd2 ha1_fl ha2_fl hb0_fl ha1_I ha2_I hb0_nI ha12_ne
            refine ⟨{mkMid a₁ b₀ hd1, mkMid a₂ b₀ hd2}, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, ?_⟩,
               by rw [hCompEq, hγ_eq, hγ_3]⟩, hCompEq.trans hγ_eq⟩
            dsimp only [flagSet] at h01 h12 h3_nI ha1_fl ha2_fl hb0_fl
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha1_fl ha2_fl hb0_fl
            by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
            · 
              have hb0_eq3 : b₀ = σ₃ := by
                rcases hb0_fl with h | h | h | h
                · exact absurd h0 (h ▸ hb0_nI)
                · exact absurd h1 (h ▸ hb0_nI)
                · exact absurd h2 (h ▸ hb0_nI)
                · exact h
              have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
              have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
              have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
              refine ⟨{mkMid σ₀ σ₃ hd03, mkMid σ₁ σ₃ hd13, mkMid σ₂ σ₃ hd23},
                List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩, fun z hz => ?_⟩
              · change _ ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rw [hTriOptEq _ _ _ _ _ _ hd03 hd13 hd23]; exact List.mem_singleton_self _
              · rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases ha1_fl with ha_e | ha_e | ha_e | ha_e
                  · simp [ha_e, hb0_eq3]
                  · simp [ha_e, hb0_eq3]
                  · simp [ha_e, hb0_eq3]
                  · exact absurd (ha_e ▸ ha1_I) h3_nI
                · rw [Finset.mem_singleton.mp hz2]
                  rcases ha2_fl with ha_e | ha_e | ha_e | ha_e
                  · simp [ha_e, hb0_eq3]
                  · simp [ha_e, hb0_eq3]
                  · simp [ha_e, hb0_eq3]
                  · exact absurd (ha_e ▸ ha2_I) h3_nI
            · 
              have hd02 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₂ hm2_fl h0 h2
              have hd03 := hInMidOfFlag _ hfl σ₀ hm0_fl σ₃ hm3_fl h0 h3_nI
              have hd12 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₂ hm2_fl h1 h2
              have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
              have hEmit2 : ∀ T ∈ ([{mkMid σ₀ σ₂ hd02, mkMid σ₀ σ₃ hd03, mkMid σ₁ σ₃ hd13},
                  {mkMid σ₀ σ₂ hd02, mkMid σ₁ σ₂ hd12, mkMid σ₁ σ₃ hd13}] : List _), T ∈ tris_S := by
                intro T hT
                refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
                change T ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rwa [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13]
              have ha1_01 : a₁ = σ₀ ∨ a₁ = σ₁ := by
                rcases ha1_fl with h | h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd (h ▸ ha1_I) h2
                · exact absurd (h ▸ ha1_I) h3_nI
              have ha2_01 : a₂ = σ₀ ∨ a₂ = σ₁ := by
                rcases ha2_fl with h | h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd (h ▸ ha2_I) h2
                · exact absurd (h ▸ ha2_I) h3_nI
              rcases hb0_fl with hb_e | hb_e | hb_e | hb_e
              · exact absurd h0 (hb_e ▸ hb0_nI)
              · exact absurd h1 (hb_e ▸ hb0_nI)
              · refine ⟨_, hEmit2 _ (List.mem_cons_of_mem _ List.mem_cons_self), fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases ha1_01 with ha_e | ha_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases ha2_01 with ha_e | ha_e <;> simp [ha_e, hb_e]
              · refine ⟨_, hEmit2 _ List.mem_cons_self, fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases ha1_01 with ha_e | ha_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases ha2_01 with ha_e | ha_e <;> simp [ha_e, hb_e]
            · exact absurd (hI₀_convex h0 h2 h01.subset h12.subset) h1
            · 
              have e1 : a₁ = σ₀ := by
                rcases ha1_fl with h | h | h | h
                · exact h
                · exact absurd (h ▸ ha1_I) h1
                · exact absurd (h ▸ ha1_I) h2
                · exact absurd (h ▸ ha1_I) h3_nI
              have e2 : a₂ = σ₀ := by
                rcases ha2_fl with h | h | h | h
                · exact h
                · exact absurd (h ▸ ha2_I) h1
                · exact absurd (h ▸ ha2_I) h2
                · exact absurd (h ▸ ha2_I) h3_nI
              exact absurd (e1.trans e2.symm) ha12_ne
            · 
              have hd10 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₀ hm0_fl h1 h0
              have hd13 := hInMidOfFlag _ hfl σ₁ hm1_fl σ₃ hm3_fl h1 h3_nI
              have hd20 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₀ hm0_fl h2 h0
              have hd23 := hInMidOfFlag _ hfl σ₂ hm2_fl σ₃ hm3_fl h2 h3_nI
              have hEmit2 : ∀ T ∈ ([{mkMid σ₁ σ₀ hd10, mkMid σ₁ σ₃ hd13, mkMid σ₂ σ₃ hd23},
                  {mkMid σ₁ σ₀ hd10, mkMid σ₂ σ₀ hd20, mkMid σ₂ σ₃ hd23}] : List _), T ∈ tris_S := by
                intro T hT
                refine List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, ?_⟩
                change T ∈ (let I_l := sdIntVerts K_c.n tris_D; _)
                dsimp only; rw [show sdIntVerts K_c.n tris_D = I₀ from hI₀_def.symm]
                simp only [List.filter, h0, h1, h2, h3_nI, decide_true, decide_false,
                  not_true_eq_false, not_false_eq_true]
                rwa [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23]
              have ha1_12 : a₁ = σ₁ ∨ a₁ = σ₂ := by
                rcases ha1_fl with h | h | h | h
                · exact absurd (h ▸ ha1_I) h0
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd (h ▸ ha1_I) h3_nI
              have ha2_12 : a₂ = σ₁ ∨ a₂ = σ₂ := by
                rcases ha2_fl with h | h | h | h
                · exact absurd (h ▸ ha2_I) h0
                · exact Or.inl h
                · exact Or.inr h
                · exact absurd (h ▸ ha2_I) h3_nI
              rcases hb0_fl with hb_e | hb_e | hb_e | hb_e
              · refine ⟨_, hEmit2 _ (List.mem_cons_of_mem _ List.mem_cons_self), fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases ha1_12 with ha_e | ha_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases ha2_12 with ha_e | ha_e <;> simp [ha_e, hb_e]
              · exact absurd h1 (hb_e ▸ hb0_nI)
              · exact absurd h2 (hb_e ▸ hb0_nI)
              · refine ⟨_, hEmit2 _ List.mem_cons_self, fun z hz => ?_⟩
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · rcases ha1_12 with ha_e | ha_e <;> simp [ha_e, hb_e]
                · rw [Finset.mem_singleton.mp hz2]
                  rcases ha2_12 with ha_e | ha_e <;> simp [ha_e, hb_e]
            · 
              have e1 : a₁ = σ₁ := by
                rcases ha1_fl with h | h | h | h
                · exact absurd (h ▸ ha1_I) h0
                · exact h
                · exact absurd (h ▸ ha1_I) h2
                · exact absurd (h ▸ ha1_I) h3_nI
              have e2 : a₂ = σ₁ := by
                rcases ha2_fl with h | h | h | h
                · exact absurd (h ▸ ha2_I) h0
                · exact h
                · exact absurd (h ▸ ha2_I) h2
                · exact absurd (h ▸ ha2_I) h3_nI
              exact absurd (e1.trans e2.symm) ha12_ne
            · 
              have e1 : a₁ = σ₂ := by
                rcases ha1_fl with h | h | h | h
                · exact absurd (h ▸ ha1_I) h0
                · exact absurd (h ▸ ha1_I) h1
                · exact h
                · exact absurd (h ▸ ha1_I) h3_nI
              have e2 : a₂ = σ₂ := by
                rcases ha2_fl with h | h | h | h
                · exact absurd (h ▸ ha2_I) h0
                · exact absurd (h ▸ ha2_I) h1
                · exact h
                · exact absurd (h ▸ ha2_I) h3_nI
              exact absurd (e1.trans e2.symm) ha12_ne
            · rcases ha1_fl with h | h | h | h
              · exact absurd (h ▸ ha1_I) h0
              · exact absurd (h ▸ ha1_I) h1
              · exact absurd (h ▸ ha1_I) h2
              · exact absurd (h ▸ ha1_I) h3_nI
      have hE4_card : E₄.card = F₂₂.card := by
        symm
        refine Finset.card_bij (fun fl _ => diag fl) ?_ ?_ ?_
        · intro fl hfl_22
          obtain ⟨hd_ES, _, hc4⟩ := hDiagProps fl hfl_22
          exact Finset.mem_filter.mpr ⟨hd_ES, by omega⟩
        · intro fl₁ hfl₁ fl₂ hfl₂ hEq
          have hc1 := (hDiagProps fl₁ hfl₁).2.1
          have hc2 := (hDiagProps fl₂ hfl₂).2.1
          exact hFlagSetInj fl₁ (Finset.mem_filter.mp hfl₁).1 fl₂ (Finset.mem_filter.mp hfl₂).1
            (hc1.symm.trans ((congr_arg comp hEq).trans hc2))
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨he_ES, hc_ne3⟩
          rcases hClassifyES e he_ES with ⟨hM3, _⟩ | ⟨_, fl, hfl_22, rfl⟩
          · exact absurd (Finset.mem_filter.mp hM3).2 hc_ne3
          · exact ⟨fl, hfl_22, rfl⟩
      rw [← hSplitES, hE3_card, hE4_card]
    rw [hCardVS, hCardES, hLenFS, hSumM]
    push_cast
    ring

  linarith [h1, hJoin, hInt]

