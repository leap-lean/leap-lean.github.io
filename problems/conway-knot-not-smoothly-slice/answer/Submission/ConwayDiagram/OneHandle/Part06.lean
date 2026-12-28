import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem comb_sd_preserves_local_comb_man3 (M : Set R3) (K₀ : CombMan3)
    (hLoc : IsLocalCombMan3 M K₀)
    (hInj : Set.InjOn K₀.geomMap K₀.carrier)
    (hImg : K₀.geomMap '' K₀.carrier = M)
    (hBdry : K₀.geomMap '' K₀.bdryCarrier = M \ interior M) :
    let K₁ := combSd K₀
    IsLocalCombMan3 M K₁ ∧
    Set.InjOn K₁.geomMap K₁.carrier ∧
    K₁.geomMap '' K₁.carrier = M ∧
    K₁.geomMap '' K₁.bdryCarrier = M \ interior M ∧
    (∀ t₁ ∈ K₁.tets,
      0 < tetDet (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2) ∧
      ∃ t₀ ∈ K₀.tets, ∀ u ∈ tetFinset t₁,
        K₁.pos u ∈ convexHull ℝ ({K₀.pos t₀.1, K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2} : Set R3)) :=
by
  have card_superset_add_one : ∀ {α : Type} [DecidableEq α] (A B : Finset α), A ⊆ B →
      (B.powerset.filter (fun s => A ⊆ s ∧ s.card = A.card + 1)).card = B.card - A.card := by
    clear M K₀ hLoc hInj hImg hBdry
    intro α _ A B hAB
    have hEq : B.powerset.filter (fun s => A ⊆ s ∧ s.card = A.card + 1) =
        (B \ A).image (fun x => insert x A) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨hsB, hAs, hcard⟩
        have hsd : (s \ A).card = 1 := by
          rw [Finset.card_sdiff_of_subset hAs, hcard]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
        have hx_mem : x ∈ s \ A := hx ▸ Finset.mem_singleton_self x
        rcases Finset.mem_sdiff.mp hx_mem with ⟨hxs, hxA⟩
        refine ⟨x, ⟨hsB hxs, hxA⟩, ?_⟩
        calc insert x A = {x} ∪ A := by ext y; simp
          _ = (s \ A) ∪ A := by rw [← hx]
          _ = s := Finset.sdiff_union_of_subset hAs
      · rintro ⟨x, ⟨hxB, hxA⟩, rfl⟩
        exact ⟨Finset.insert_subset_iff.mpr ⟨hxB, hAB⟩,
          Finset.subset_insert x A, Finset.card_insert_of_notMem hxA⟩
    rw [hEq, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hAB]
    intro x hx y _ hins
    dsimp only at hins
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have hx_in : x ∈ insert y A := hins ▸ Finset.mem_insert_self x A
    rcases Finset.mem_insert.mp hx_in with rfl | hcontra
    · rfl
    · exact absurd hcontra hxA

  have card_superset_sub_one : ∀ {α : Type} [DecidableEq α] (A B : Finset α), A ⊆ B →
      (B.powerset.filter (fun s => A ⊆ s ∧ s.card + 1 = B.card)).card = B.card - A.card := by
    clear M K₀ hLoc hInj hImg hBdry
    intro α _ A B hAB
    have hEq : B.powerset.filter (fun s => A ⊆ s ∧ s.card + 1 = B.card) =
        (B \ A).image (fun x => B.erase x) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨hsB, hAs, hcard⟩
        have hsd : (B \ s).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsB]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
        have hx_mem : x ∈ B \ s := hx ▸ Finset.mem_singleton_self x
        rcases Finset.mem_sdiff.mp hx_mem with ⟨hxB, hxs⟩
        refine ⟨x, ⟨hxB, fun hxA => hxs (hAs hxA)⟩, ?_⟩
        ext y
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hyx, hyB⟩
          by_contra hys
          have hyBs : y ∈ B \ s := Finset.mem_sdiff.mpr ⟨hyB, hys⟩
          rw [hx, Finset.mem_singleton] at hyBs
          exact hyx hyBs
        · intro hys
          exact ⟨fun hyx => hxs (hyx ▸ hys), hsB hys⟩
      · rintro ⟨x, ⟨hxB, hxA⟩, rfl⟩
        refine ⟨Finset.erase_subset x B, ?_, Finset.card_erase_add_one hxB⟩
        intro y hyA
        exact Finset.mem_erase.mpr ⟨fun hyx => hxA (hyx ▸ hyA), hAB hyA⟩
    rw [hEq, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hAB]
    intro x hx y _ her
    dsimp only at her
    by_contra hxy
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
    have hx_er : x ∈ B.erase y := Finset.mem_erase.mpr ⟨hxy, hxB⟩
    rw [← her] at hx_er
    exact (Finset.mem_erase.mp hx_er).1 rfl

  have exists_superset_add_one : ∀ {α : Type} [DecidableEq α] (A B : Finset α),
      A ⊆ B → A.card < B.card → ∃ s : Finset α, A ⊆ s ∧ s ⊆ B ∧ s.card = A.card + 1 := by
    intro α _ A B hAB hlt
    have hpos : 0 < (B.powerset.filter (fun s => A ⊆ s ∧ s.card = A.card + 1)).card := by
      rw [card_superset_add_one A B hAB]; omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    exact ⟨s, hs.2.1, hs.1, hs.2.2⟩

  have chain_le_imp_subset : ∀ {α : Type} [DecidableEq α] {a b : Finset α},
      (a ⊆ b ∨ b ⊆ a) → a.card ≤ b.card → a ⊆ b := by
    rintro α _ a b (hab | hba) hle
    · exact hab
    · rw [Finset.eq_of_subset_of_card_le hba hle]

  have chain3_complete : ∀ {α : Type} [DecidableEq α] (C : Finset α), C.card = 3 →
      ∀ (S : Finset (Finset α)),
        (∀ c ∈ S, c.Nonempty ∧ c ⊆ C) →
        (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ⊆ c₂ ∨ c₂ ⊆ c₁) →
        ∃ A B : Finset α, A.card = 1 ∧ B.card = 2 ∧ A ⊆ B ∧ B ⊆ C ∧
          ∀ c ∈ S, c = A ∨ c = B ∨ c = C := by
    intro α _ C hC3 S hSub hChain
    have hStep1 : ∃ A : Finset α, A.card = 1 ∧ A ⊆ C ∧ ∀ c ∈ S, A ⊆ c := by
      by_cases hS : S.Nonempty
      · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S Finset.card hS
        have hm_pos : 0 < m.card := (hSub m hm).1.card_pos
        obtain ⟨A, _, hAm, hA1⟩ := exists_superset_add_one ∅ m (Finset.empty_subset m)
          (by simpa using hm_pos)
        refine ⟨A, by simpa using hA1, Finset.Subset.trans hAm (hSub m hm).2, fun c hc => ?_⟩
        exact Finset.Subset.trans hAm (chain_le_imp_subset (hChain m hm c hc) (hmin c hc))
      · obtain ⟨A, _, hAC, hA1⟩ := exists_superset_add_one ∅ C (Finset.empty_subset C) (by simp [hC3])
        exact ⟨A, by simpa using hA1, hAC, fun c hc => False.elim (hS ⟨c, hc⟩)⟩
    obtain ⟨A, hA1, hAC, hA_all⟩ := hStep1
    let S2 := S.filter (fun c => 2 ≤ c.card)
    have hStep2 : ∃ B : Finset α, A ⊆ B ∧ B ⊆ C ∧ B.card = 2 ∧ ∀ c ∈ S2, B ⊆ c := by
      by_cases hS2 : S2.Nonempty
      · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S2 Finset.card hS2
        rcases Finset.mem_filter.mp hm with ⟨hmS, hm2⟩
        obtain ⟨B, hAB, hBm, hB2⟩ := exists_superset_add_one A m (hA_all m hmS) (by omega)
        refine ⟨B, hAB, Finset.Subset.trans hBm (hSub m hmS).2, by omega, fun c hc => ?_⟩
        rcases Finset.mem_filter.mp hc with ⟨hcS, _⟩
        exact Finset.Subset.trans hBm (chain_le_imp_subset (hChain m hmS c hcS) (hmin c hc))
      · obtain ⟨B, hAB, hBC, hB2⟩ := exists_superset_add_one A C hAC (by omega)
        exact ⟨B, hAB, hBC, by omega, fun c hc => False.elim (hS2 ⟨c, hc⟩)⟩
    obtain ⟨B, hAB, hBC, hB2, hB_all⟩ := hStep2
    refine ⟨A, B, hA1, hB2, hAB, hBC, fun c hc => ?_⟩
    have hc_pos : 1 ≤ c.card := (hSub c hc).1.card_pos
    have hc_le : c.card ≤ 3 := hC3 ▸ Finset.card_le_card (hSub c hc).2
    rcases (by omega : c.card = 1 ∨ c.card = 2 ∨ c.card = 3) with h1 | h2 | h3
    · exact Or.inl (Finset.eq_of_subset_of_card_le (hA_all c hc) (by omega)).symm
    · have hc2 : c ∈ S2 := Finset.mem_filter.mpr ⟨hc, by omega⟩
      exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (hB_all c hc2) (by omega)).symm)
    · exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le (hSub c hc).2 (by omega)))

  have chain4_complete : ∀ {α : Type} [DecidableEq α] (D : Finset α), D.card = 4 →
      ∀ (S : Finset (Finset α)),
        (∀ c ∈ S, c.Nonempty ∧ c ⊆ D) →
        (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ⊆ c₂ ∨ c₂ ⊆ c₁) →
        ∃ A B C : Finset α, A.card = 1 ∧ B.card = 2 ∧ C.card = 3 ∧
          A ⊆ B ∧ B ⊆ C ∧ C ⊆ D ∧
          ∀ c ∈ S, c = A ∨ c = B ∨ c = C ∨ c = D := by
    intro α _ D hD4 S hSub hChain
    let S3 := S.filter (fun c => c.card ≤ 3)
    have hStepC : ∃ C : Finset α, C.card = 3 ∧ C ⊆ D ∧ ∀ c ∈ S3, c ⊆ C := by
      by_cases hS3 : S3.Nonempty
      · obtain ⟨M_top, hM, hmax⟩ := Finset.exists_max_image S3 Finset.card hS3
        rcases Finset.mem_filter.mp hM with ⟨hMS, hM_le3⟩
        have hM_sub : M_top ⊆ D := (hSub M_top hMS).2
        have hpos : 0 < (D.powerset.filter (fun s => M_top ⊆ s ∧ s.card + 1 = D.card)).card := by
          rw [card_superset_sub_one M_top D hM_sub]; omega
        obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
        simp only [Finset.mem_filter, Finset.mem_powerset] at hC
        refine ⟨C, by omega, hC.1, fun c hc => ?_⟩
        rcases Finset.mem_filter.mp hc with ⟨hcS, _⟩
        exact Finset.Subset.trans (chain_le_imp_subset (hChain c hcS M_top hMS) (hmax c hc)) hC.2.1
      · obtain ⟨C, hC⟩ := Finset.card_pos.mp (by
          rw [card_superset_sub_one ∅ D (Finset.empty_subset D), Finset.card_empty]; omega)
        simp only [Finset.mem_filter, Finset.mem_powerset] at hC
        exact ⟨C, by omega, hC.1, fun c hc => False.elim (hS3 ⟨c, hc⟩)⟩
    obtain ⟨C, hC3, hCD, hC_all⟩ := hStepC
    obtain ⟨A, B, hA1, hB2, hAB, hBC, hABC⟩ := chain3_complete C hC3 S3
      (fun c hc => ⟨(hSub c (Finset.mem_filter.mp hc).1).1, hC_all c hc⟩)
      (fun c₁ hc₁ c₂ hc₂ => hChain c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1)
    refine ⟨A, B, C, hA1, hB2, hC3, hAB, hBC, hCD, fun c hc => ?_⟩
    have hc_le4 : c.card ≤ 4 := hD4 ▸ Finset.card_le_card (hSub c hc).2
    by_cases hc3 : c.card ≤ 3
    · rcases hABC c (Finset.mem_filter.mpr ⟨hc, hc3⟩) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Finset.eq_of_subset_of_card_le (hSub c hc).2 (by omega))))

  have rtg_two : ∀ {α : Type} {R : α → α → Prop} {a b c : α},
      R a b → R b c → Relation.ReflTransGen R a c :=
    fun h1 h2 => (Relation.ReflTransGen.single h1).tail h2

  have rtg_three : ∀ {α : Type} {R : α → α → Prop} {a b c d : α},
      R a b → R b c → R c d → Relation.ReflTransGen R a d :=
    fun h1 h2 h3 => ((Relation.ReflTransGen.single h1).tail h2).tail h3

  have rtg_symm : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ {a b : α},
      Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hSymm a b h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hxy _ ih => exact ih.tail (hSymm _ _ hxy)

  have pair_disj_inj : ∀ {α : Type} [DecidableEq α] {U W : Finset α}, Disjoint U W →
      ∀ {u₁ u₂ w₁ w₂ : α}, u₁ ∈ U → u₂ ∈ U → w₁ ∈ W → w₂ ∈ W →
      ({u₁, w₁} : Finset α) = {u₂, w₂} → u₁ = u₂ ∧ w₁ = w₂ := by
    intro α _ U W hDisj u₁ u₂ w₁ w₂ hu₁ hu₂ hw₁ hw₂ hEq
    have hu₁_in : u₁ ∈ ({u₂, w₂} : Finset α) := hEq ▸ Finset.mem_insert_self u₁ {w₁}
    have hw₁_in : w₁ ∈ ({u₂, w₂} : Finset α) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
    have hu₁_ne_w₂ : u₁ ≠ w₂ := fun h => Finset.disjoint_left.mp hDisj hu₁ (h ▸ hw₂)
    have hw₁_ne_u₂ : w₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hDisj hu₂ (h ▸ hw₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁_in hw₁_in
    exact ⟨hu₁_in.resolve_right hu₁_ne_w₂, hw₁_in.resolve_left hw₁_ne_u₂⟩

  have card_flags12_in_3 : ∀ {α : Type} [DecidableEq α] (f₀ : Finset α), f₀.card = 3 →
      ((f₀.powerset ×ˢ f₀.powerset).filter
        (fun p => p.1.card = 1 ∧ p.2.card = 2 ∧ p.1 ⊆ p.2)).card = 6 := by
    intro α _ f₀ hf₀
    let S₂ := f₀.powerset.filter (fun e => (∅ : Finset α) ⊆ e ∧ e.card + 1 = f₀.card)
    have hS₂_card : S₂.card = 3 := by
      rw [card_superset_sub_one ∅ f₀ (Finset.empty_subset f₀), Finset.card_empty, hf₀]
    have hEq : (f₀.powerset ×ˢ f₀.powerset).filter
          (fun p => p.1.card = 1 ∧ p.2.card = 2 ∧ p.1 ⊆ p.2) =
        S₂.biUnion (fun e =>
          (e.powerset.filter (fun a => (∅ : Finset α) ⊆ a ∧ a.card = (∅ : Finset α).card + 1)).image
            (fun a => (a, e))) := by
      ext ⟨a, e⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.empty_subset,
        true_and, Finset.card_empty, zero_add, Finset.mem_biUnion, Finset.mem_image, hf₀]
      constructor
      · rintro ⟨⟨_, he_sub⟩, ha1, he2, hae⟩
        exact ⟨e, ⟨he_sub, by omega⟩, a, ⟨hae, ha1⟩, rfl⟩
      · rintro ⟨e', ⟨he'_sub, he'_c⟩, a', ⟨ha'e', ha'1⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨Finset.Subset.trans ha'e' he'_sub, he'_sub⟩, ha'1, by omega, ha'e'⟩
    rw [hEq, Finset.card_biUnion]
    · trans (∑ _e ∈ S₂, 2)
      · refine Finset.sum_congr rfl (fun e he => ?_)
        have he2 : e.card = 2 := by
          have hm := (Finset.mem_filter.mp he).2.2; omega
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            card_superset_add_one ∅ e (Finset.empty_subset e), Finset.card_empty, he2]
      · simp [hS₂_card]
    · intro e₁ _ e₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm

  have sdiff_list_nodup : ∀ {n : ℕ} (tets : List (Fin n × Fin n × Fin n × Fin n)),
      (tets.map tetFinset).Nodup → ∀ (X : Finset (Fin n)),
      ((tets.filter (fun t => decide (X ⊆ tetFinset t))).map (fun t => tetFinset t \ X)).Nodup := by
    intro n tets hNodup X
    induction tets with
    | nil => simp
    | cons t ts ih =>
      rcases List.nodup_cons.mp hNodup with ⟨hnot, hts⟩
      dsimp only [List.filter]
      cases hX : decide (X ⊆ tetFinset t)
      · exact ih hts
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hts⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨t', ht', heq⟩
        rcases List.mem_filter.mp ht' with ⟨ht'_ts, hX'⟩
        have hEqTet : tetFinset t = tetFinset t' := by
          rw [← Finset.sdiff_union_of_subset (of_decide_eq_true hX),
              ← Finset.sdiff_union_of_subset (of_decide_eq_true hX'), heq]
        exact hnot (hEqTet ▸ List.mem_map_of_mem ht'_ts)

  have quad_sdiff_helpers : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (({a, b, c, d} : Finset α) \ {a, b} = {c, d}) ∧
      (({a, b, c, d} : Finset α) \ {a, c} = {b, d}) ∧
      (({a, b, c, d} : Finset α) \ {a, d} = {b, c}) ∧
      (({a, b, c, d} : Finset α) \ {b, c} = {a, d}) ∧
      (({a, b, c, d} : Finset α) \ {b, d} = {a, c}) ∧
      (({a, b, c, d} : Finset α) \ {c, d} = {a, b}) ∧
      (({a, b, c, d} : Finset α) \ {a} = {b, c, d}) ∧
      (({a, b, c, d} : Finset α) \ {b} = {a, c, d}) ∧
      (({a, b, c, d} : Finset α) \ {c} = {a, b, d}) ∧
      (({a, b, c, d} : Finset α) \ {d} = {a, b, c}) := by
    clear M K₀ hLoc hInj hImg hBdry
    intro α _ a b c d hab hac had hbc hbd hcd
    have hba : b ≠ a := hab.symm
    have hca : c ≠ a := hac.symm
    have hda : d ≠ a := had.symm
    have hcb : c ≠ b := hbc.symm
    have hdb : d ≠ b := hbd.symm
    have hdc : d ≠ c := hcd.symm
    have hPair :
        (({a, b, c, d} : Finset α) \ {a, b} = {c, d}) ∧
        (({a, b, c, d} : Finset α) \ {a, c} = {b, d}) ∧
        (({a, b, c, d} : Finset α) \ {a, d} = {b, c}) ∧
        (({a, b, c, d} : Finset α) \ {b, c} = {a, d}) ∧
        (({a, b, c, d} : Finset α) \ {b, d} = {a, c}) ∧
        (({a, b, c, d} : Finset α) \ {c, d} = {a, b}) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        { ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, hn⟩ => by
                   rcases hx with rfl | rfl | rfl | rfl <;>
                     first | exact False.elim (hn (by simp)) | simp,
                 fun hx => by
                   rcases hx with rfl | rfl <;>
                     simp [hab, hac, had, hbc, hbd, hcd, hba, hca, hda, hcb, hdb, hdc]⟩ }
    have hSing :
        (({a, b, c, d} : Finset α) \ {a} = {b, c, d}) ∧
        (({a, b, c, d} : Finset α) \ {b} = {a, c, d}) ∧
        (({a, b, c, d} : Finset α) \ {c} = {a, b, d}) ∧
        (({a, b, c, d} : Finset α) \ {d} = {a, b, c}) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        { ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, hn⟩ => by
                   rcases hx with rfl | rfl | rfl | rfl <;>
                     first | exact False.elim (hn (by simp)) | simp,
                 fun hx => by
                   rcases hx with rfl | rfl | rfl <;>
                     simp [hab, hac, had, hbc, hbd, hcd, hba, hca, hda, hcb, hdb, hdc]⟩ }
    exact ⟨hPair.1, hPair.2.1, hPair.2.2.1, hPair.2.2.2.1, hPair.2.2.2.2.1, hPair.2.2.2.2.2,
      hSing.1, hSing.2.1, hSing.2.2.1, hSing.2.2.2⟩

  have list_filter_mem_card : ∀ {N : ℕ} (L : List (Finset (Fin N))), L.Nodup → ∀ (u : Fin N),
      (L.filter (fun s => decide (u ∈ s))).length = (L.toFinset.filter (fun s => u ∈ s)).card := by
    clear M K₀ hLoc hInj hImg hBdry
    intro N L hNodup u
    have hSub : (L.filter (fun s => decide (u ∈ s))).Nodup := hNodup.filter _
    rw [← List.toFinset_card_of_nodup hSub]
    congr 1; ext s; simp

  have toolkit_T1 : ∀ {N : ℕ} (A B : Finset (Fin N)) (lkEdges : List (Finset (Fin N))),
      Disjoint A B → A.card = 2 → lkEdges.Nodup →
      (∀ s : Finset (Fin N), s ∈ lkEdges ↔ ∃ a ∈ A, ∃ b ∈ B, s = {a, b}) →
      let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ s ∈ lkEdges, u ∈ s)
      (B.card = 1 →
        IsSimpleGraphConn lkVerts lkEdges ∧
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      (B.card = 2 →
        IsSimpleGraphConn lkVerts lkEdges ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N A B lkEdges hDisj hA2 hNodup hMem lkVerts
    clear M K₀ hLoc hInj hImg hBdry
    obtain ⟨a₁, a₂, ha12, hA_eq⟩ := Finset.card_eq_two.mp hA2
    have ha₁ : a₁ ∈ A := hA_eq ▸ Finset.mem_insert_self a₁ {a₂}
    have ha₂ : a₂ ∈ A := hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
    let E := lkEdges.toFinset
    have hDegA : ∀ a ∈ A, (E.filter (fun s => a ∈ s)).card = B.card := by
      intro a ha
      have hEq : E.filter (fun s => a ∈ s) = B.image (fun b => ({a, b} : Finset (Fin N))) := by
        ext s
        simp only [E, Finset.mem_filter, List.mem_toFinset, hMem, Finset.mem_image]
        constructor
        · rintro ⟨⟨a', ha', b, hb, rfl⟩, has⟩
          have h_eq : a = a' := by
            rcases Finset.mem_insert.mp has with rfl | hb_eq
            · rfl
            · rw [Finset.mem_singleton] at hb_eq
              exact False.elim (Finset.disjoint_left.mp hDisj ha (hb_eq ▸ hb))
          exact ⟨b, hb, by rw [h_eq]⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨⟨a, ha, b, hb, rfl⟩, Finset.mem_insert_self a {b}⟩
      rw [hEq, Finset.card_image_of_injOn]
      intro b₁ hb₁ b₂ hb₂ heq
      exact (pair_disj_inj hDisj ha ha hb₁ hb₂ heq).2
    have hDegB : ∀ b ∈ B, (E.filter (fun s => b ∈ s)).card = 2 := by
      intro b hb
      have hEq : E.filter (fun s => b ∈ s) = A.image (fun a => ({a, b} : Finset (Fin N))) := by
        ext s
        simp only [E, Finset.mem_filter, List.mem_toFinset, hMem, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, b', hb', rfl⟩, hbs⟩
          have h_eq : b = b' := by
            rcases Finset.mem_insert.mp hbs with ha_eq | hb_eq
            · rw [← ha_eq] at ha; exact False.elim (Finset.disjoint_left.mp hDisj ha hb)
            · exact Finset.mem_singleton.mp hb_eq
          exact ⟨a, ha, by rw [h_eq]⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨a, ha, b, hb, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      rw [hEq, Finset.card_image_of_injOn, hA2]
      intro x₁ hx₁ x₂ hx₂ heq
      exact (pair_disj_inj hDisj hx₁ hx₂ hb hb heq).1
    have hCommon : B.Nonempty → lkVerts = A ∪ B ∧ IsSimpleGraphConn lkVerts lkEdges := by
      rintro ⟨b₀, hb₀⟩
      have hV : lkVerts = A ∪ B := by
        ext u
        simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hMem, Finset.mem_union]
        constructor
        · rintro ⟨s, ⟨a, ha, b, hb, rfl⟩, hus⟩
          rcases Finset.mem_insert.mp hus with rfl | hb'
          · exact Or.inl ha
          · exact Or.inr (Finset.mem_singleton.mp hb' ▸ hb)
        · rintro (huA | huB)
          · exact ⟨{u, b₀}, ⟨u, huA, b₀, hb₀, rfl⟩, Finset.mem_insert_self u {b₀}⟩
          · exact ⟨{a₁, u}, ⟨a₁, ha₁, u, huB, rfl⟩,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩
      have hToA1 : ∀ u ∈ A ∪ B,
          Relation.ReflTransGen (fun x y => ∃ c ∈ lkEdges, x ∈ c ∧ y ∈ c) a₁ u := by
        intro u hu
        rcases Finset.mem_union.mp hu with huA | huB
        · rw [hA_eq] at huA
          rcases Finset.mem_insert.mp huA with rfl | hu2
          · exact Relation.ReflTransGen.refl
          · rw [Finset.mem_singleton.mp hu2]
            exact rtg_two (b := b₀)
              ⟨{a₁, b₀}, (hMem _).mpr ⟨a₁, ha₁, b₀, hb₀, rfl⟩, by simp, by simp⟩
              ⟨{a₂, b₀}, (hMem _).mpr ⟨a₂, ha₂, b₀, hb₀, rfl⟩, by simp, by simp⟩
        · exact Relation.ReflTransGen.single
            ⟨{a₁, u}, (hMem _).mpr ⟨a₁, ha₁, u, huB, rfl⟩, by simp, by simp⟩
      refine ⟨hV, ⟨a₁, hV ▸ Finset.mem_union_left B ha₁⟩, fun u hu v hv => ?_⟩
      exact (rtg_symm (fun x y ⟨c, hc, hx, hy⟩ => ⟨c, hc, hy, hx⟩) (hToA1 u (hV ▸ hu))).trans
        (hToA1 v (hV ▸ hv))
    constructor
    · intro hB1
      obtain ⟨hV, hConn⟩ := hCommon (Finset.card_pos.mp (by omega))
      refine ⟨hConn, ?_, ?_⟩
      · have hEqF : lkVerts.filter (fun u =>
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) = A := by
          ext u
          simp only [hV, Finset.mem_filter, Finset.mem_union, list_filter_mem_card lkEdges hNodup]
          constructor
          · rintro ⟨huA | huB, hdeg⟩
            · exact huA
            · rw [hDegB u huB] at hdeg; omega
          · intro huA
            exact ⟨Or.inl huA, by rw [hDegA u huA, hB1]⟩
        rw [hEqF, hA2]
      · intro u hu
        rw [list_filter_mem_card lkEdges hNodup]
        rcases Finset.mem_union.mp (hV ▸ hu) with huA | huB
        · left; rw [hDegA u huA, hB1]
        · right; exact hDegB u huB
    · intro hB2
      obtain ⟨hV, hConn⟩ := hCommon (Finset.card_pos.mp (by omega))
      refine ⟨hConn, fun u hu => ?_⟩
      rw [list_filter_mem_card lkEdges hNodup]
      rcases Finset.mem_union.mp (hV ▸ hu) with huA | huB
      · rw [hDegA u huA, hB2]
      · exact hDegB u huB

  have toolkit_T2 : ∀ {N : ℕ} (U W : Finset (Fin N)) (lkEdges : List (Finset (Fin N))),
      Disjoint U W → U.Nonempty → lkEdges.Nodup →
      (∀ s ∈ lkEdges, ∃ u ∈ U, ∃ w ∈ W, s = {u, w}) →
      (∀ u ∈ U, (W.filter (fun w => ({u, w} : Finset (Fin N)) ∈ lkEdges)).card = 2) →
      (∀ w ∈ W, (U.filter (fun u => ({u, w} : Finset (Fin N)) ∈ lkEdges)).card = 2) →
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
        ∃ w ∈ W, ({u₁, w} : Finset (Fin N)) ∈ lkEdges ∧ ({u₂, w} : Finset (Fin N)) ∈ lkEdges) →
      let lkVerts := Finset.univ.filter (fun v : Fin N => ∃ s ∈ lkEdges, v ∈ s)
      lkEdges ≠ [] ∧ lkVerts = U ∪ W ∧ lkVerts.card = lkEdges.length ∧
      IsSimpleGraphConn lkVerts lkEdges ∧
      (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 2) := by
    intro N U W lkEdges hDisj hUne hNodup hSub hDegU hDegW hStep lkVerts
    clear M K₀ hLoc hInj hImg hBdry toolkit_T1
    let E := lkEdges.toFinset
    have hE_card : E.card = lkEdges.length := List.toFinset_card_of_nodup hNodup
    let P := (U ×ˢ W).filter (fun p => ({p.1, p.2} : Finset (Fin N)) ∈ lkEdges)
    have hP_eq_E : P.image (fun p => ({p.1, p.2} : Finset (Fin N))) = E := by
      ext s
      simp only [P, E, Finset.mem_image, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
      constructor
      · rintro ⟨⟨u, w⟩, ⟨_, hs⟩, rfl⟩; exact hs
      · intro hs
        obtain ⟨u, hu, w, hw, rfl⟩ := hSub s hs
        exact ⟨(u, w), ⟨⟨hu, hw⟩, hs⟩, rfl⟩
    have hP_card_E : P.card = lkEdges.length := by
      rw [← hE_card, ← hP_eq_E, Finset.card_image_of_injOn]
      rintro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
      have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1)
      have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1)
      obtain ⟨rfl, rfl⟩ := pair_disj_inj hDisj h1.1 h2.1 h1.2 h2.2 heq
      rfl
    have hP_U : P.card = 2 * U.card := by
      have hEq : P = U.biUnion (fun u =>
          (W.filter (fun w => ({u, w} : Finset (Fin N)) ∈ lkEdges)).image (fun w => (u, w))) := by
        ext ⟨u, w⟩; simp [P, and_assoc]
      rw [hEq, Finset.card_biUnion]
      · trans (∑ _u ∈ U, 2)
        · refine Finset.sum_congr rfl (fun u hu => ?_)
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hDegU u hu]
        · simp [Nat.mul_comm]
      · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hP_W : P.card = 2 * W.card := by
      have hEq : P = W.biUnion (fun w =>
          (U.filter (fun u => ({u, w} : Finset (Fin N)) ∈ lkEdges)).image (fun u => (u, w))) := by
        ext ⟨u, w⟩; simp [P, and_assoc, and_left_comm]
      rw [hEq, Finset.card_biUnion]
      · trans (∑ _w ∈ W, 2)
        · refine Finset.sum_congr rfl (fun w hw => ?_)
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hDegW w hw]
        · simp [Nat.mul_comm]
      · intro w₁ _ w₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
    have hNe : lkEdges ≠ [] := by
      intro hnil
      have hlen0 : lkEdges.length = 0 := by simp [hnil]
      have hUpos : 0 < U.card := hUne.card_pos
      omega
    have hV_eq : lkVerts = U ∪ W := by
      ext v
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨s, hs, hvs⟩
        obtain ⟨u, hu, w, hw, rfl⟩ := hSub s hs
        rcases Finset.mem_insert.mp hvs with rfl | hw'
        · exact Or.inl hu
        · exact Or.inr (Finset.mem_singleton.mp hw' ▸ hw)
      · rintro (hvU | hvW)
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hDegU v hvU]; decide)
          rcases Finset.mem_filter.mp hw with ⟨_, hs⟩
          exact ⟨{v, w}, hs, Finset.mem_insert_self v {w}⟩
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hDegW v hvW]; decide)
          rcases Finset.mem_filter.mp hu with ⟨_, hs⟩
          exact ⟨{u, v}, hs, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    have hV_card : lkVerts.card = lkEdges.length := by
      rw [hV_eq, Finset.card_union_of_disjoint hDisj]; omega
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      obtain ⟨u₀, hu₀⟩ := hUne
      have hToU0 : ∀ v ∈ U ∪ W,
          Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c) u₀ v := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvU | hvW
        · by_cases heq : u₀ = v
          · subst heq; exact Relation.ReflTransGen.refl
          · obtain ⟨w, _, h1, h2⟩ := hStep u₀ hu₀ v hvU heq
            exact rtg_two (b := w) ⟨{u₀, w}, h1, by simp, by simp⟩ ⟨{v, w}, h2, by simp, by simp⟩
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hDegW v hvW]; decide)
          rcases Finset.mem_filter.mp hu with ⟨huU, hs⟩
          by_cases heq : u₀ = u
          · subst heq
            exact Relation.ReflTransGen.single ⟨{u₀, v}, hs, by simp, by simp⟩
          · obtain ⟨w, _, h1, h2⟩ := hStep u₀ hu₀ u huU heq
            exact rtg_three (b := w) (c := u)
              ⟨{u₀, w}, h1, by simp, by simp⟩
              ⟨{u, w}, h2, by simp, by simp⟩
              ⟨{u, v}, hs, by simp, by simp⟩
      refine ⟨⟨u₀, hV_eq ▸ Finset.mem_union_left W hu₀⟩, fun a ha b hb => ?_⟩
      exact (rtg_symm (fun x y ⟨c, hc, hx, hy⟩ => ⟨c, hc, hy, hx⟩) (hToU0 a (hV_eq ▸ ha))).trans
        (hToU0 b (hV_eq ▸ hb))
    have hDegAll : ∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 2 := by
      intro v hv
      rw [list_filter_mem_card lkEdges hNodup]
      rcases Finset.mem_union.mp (hV_eq ▸ hv) with hvU | hvW
      · have hEq : E.filter (fun s => v ∈ s) =
            (W.filter (fun w => ({v, w} : Finset (Fin N)) ∈ lkEdges)).image
              (fun w => ({v, w} : Finset (Fin N))) := by
          ext s
          simp only [E, Finset.mem_filter, List.mem_toFinset, Finset.mem_image]
          constructor
          · rintro ⟨hs, hvs⟩
            obtain ⟨u, hu, w, hw, rfl⟩ := hSub s hs
            have hvu : v = u := by
              rcases Finset.mem_insert.mp hvs with rfl | hvw
              · rfl
              · exact False.elim (Finset.disjoint_left.mp hDisj hvU (Finset.mem_singleton.mp hvw ▸ hw))
            subst hvu; exact ⟨w, ⟨hw, hs⟩, rfl⟩
          · rintro ⟨w, ⟨_, hs⟩, rfl⟩; exact ⟨hs, Finset.mem_insert_self v {w}⟩
        rw [hEq, Finset.card_image_of_injOn, hDegU v hvU]
        intro w₁ hw₁ w₂ hw₂ heq
        exact (pair_disj_inj hDisj hvU hvU (Finset.mem_filter.mp hw₁).1
          (Finset.mem_filter.mp hw₂).1 heq).2
      · have hEq : E.filter (fun s => v ∈ s) =
            (U.filter (fun u => ({u, v} : Finset (Fin N)) ∈ lkEdges)).image
              (fun u => ({u, v} : Finset (Fin N))) := by
          ext s
          simp only [E, Finset.mem_filter, List.mem_toFinset, Finset.mem_image]
          constructor
          · rintro ⟨hs, hvs⟩
            obtain ⟨u, hu, w, hw, rfl⟩ := hSub s hs
            have hvw : v = w := by
              rcases Finset.mem_insert.mp hvs with hvu | hvw
              · rw [← hvu] at hu; exact False.elim (Finset.disjoint_left.mp hDisj hu hvW)
              · exact Finset.mem_singleton.mp hvw
            subst hvw; exact ⟨u, ⟨hu, hs⟩, rfl⟩
          · rintro ⟨u, ⟨_, hs⟩, rfl⟩
            exact ⟨hs, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
        rw [hEq, Finset.card_image_of_injOn, hDegW v hvW]
        intro u₁ hu₁ u₂ hu₂ heq
        exact (pair_disj_inj hDisj (Finset.mem_filter.mp hu₁).1
          (Finset.mem_filter.mp hu₂).1 hvW hvW heq).1
    exact ⟨hNe, hV_eq, hV_card, hConn, hDegAll⟩

  have toolkit_T3 : ∀ {M₀ N : ℕ} (lkVerts₀ : Finset (Fin M₀)) (lkEdges₀ : List (Finset (Fin M₀)))
      (U W : Finset (Fin N)) (α : Fin N → Finset (Fin M₀)) (lkEdges : List (Finset (Fin N))),
      lkEdges₀.Nodup →
      (∀ e₀ ∈ lkEdges₀, e₀.card = 2) →
      lkVerts₀ = Finset.univ.filter (fun x : Fin M₀ => ∃ e₀ ∈ lkEdges₀, x ∈ e₀) →
      IsSimpleGraphConn lkVerts₀ lkEdges₀ →
      Disjoint U W →
      Set.InjOn α (↑(U ∪ W)) →
      U.image α = lkVerts₀.image (fun x : Fin M₀ => ({x} : Finset (Fin M₀))) →
      W.image α = lkEdges₀.toFinset →
      lkEdges.Nodup →
      (∀ s : Finset (Fin N), s ∈ lkEdges ↔ ∃ u ∈ U, ∃ w ∈ W, α u ⊆ α w ∧ s = {u, w}) →
      let lkVerts := Finset.univ.filter (fun v : Fin N => ∃ s ∈ lkEdges, v ∈ s)
      lkEdges ≠ [] ∧ lkVerts = U ∪ W ∧ IsSimpleGraphConn lkVerts lkEdges ∧
      (((lkVerts₀.filter (fun x => (lkEdges₀.filter (fun e₀ => decide (x ∈ e₀))).length = 1)).card = 2 ∧
        ∀ x ∈ lkVerts₀, (lkEdges₀.filter (fun e₀ => decide (x ∈ e₀))).length = 1 ∨
          (lkEdges₀.filter (fun e₀ => decide (x ∈ e₀))).length = 2) →
        (lkVerts.filter (fun v => (lkEdges.filter (fun s => decide (v ∈ s))).length = 1)).card = 2 ∧
        (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (v ∈ s))).length = 2) ∧
        (lkVerts.card : ℤ) - (lkEdges.length : ℤ) = 1) ∧
      ((∀ x ∈ lkVerts₀, (lkEdges₀.filter (fun e₀ => decide (x ∈ e₀))).length = 2) →
        (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 2) ∧
        (lkVerts.card : ℤ) - (lkEdges.length : ℤ) = 0) := by
    intro M₀ N lkVerts₀ lkEdges₀ U W α lkEdges hNodup₀ hCard2₀ hV₀_eq hConn₀ hDisj hInjα hImgU hImgW hNodup hMem lkVerts
    clear M K₀ hLoc hInj hImg hBdry toolkit_T1 toolkit_T2
    have hInjU : Set.InjOn α U := hInjα.mono (Finset.coe_subset.mpr Finset.subset_union_left)
    have hInjW : Set.InjOn α W := hInjα.mono (Finset.coe_subset.mpr Finset.subset_union_right)
    let E₀ := lkEdges₀.toFinset
    let E := lkEdges.toFinset
    have hE₀_card : E₀.card = lkEdges₀.length := List.toFinset_card_of_nodup hNodup₀
    have hE_card : E.card = lkEdges.length := List.toFinset_card_of_nodup hNodup
    have hU_card : U.card = lkVerts₀.card := by
      rw [← Finset.card_image_of_injOn hInjU, hImgU,
        Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
    have hW_card : W.card = lkEdges₀.length := by
      rw [← Finset.card_image_of_injOn hInjW, hImgW, hE₀_card]
    have hLiftV : ∀ x ∈ lkVerts₀, ∃ u ∈ U, α u = {x} := by
      intro x hx
      have hmem : ({x} : Finset (Fin M₀)) ∈ U.image α := by
        rw [hImgU]; exact Finset.mem_image_of_mem _ hx
      exact Finset.mem_image.mp hmem
    have hLiftE : ∀ e₀ ∈ lkEdges₀, ∃ w ∈ W, α w = e₀ := by
      intro e₀ he₀
      have hmem : e₀ ∈ W.image α := by
        rw [hImgW]; exact List.mem_toFinset.mpr he₀
      exact Finset.mem_image.mp hmem
    have hUnliftU : ∀ u ∈ U, ∃ x ∈ lkVerts₀, α u = {x} := by
      intro u hu
      have hmem : α u ∈ lkVerts₀.image (fun x => ({x} : Finset (Fin M₀))) := by
        rw [← hImgU]; exact Finset.mem_image_of_mem α hu
      rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
      exact ⟨x, hx, heq.symm⟩
    have hUnliftW : ∀ w ∈ W, α w ∈ lkEdges₀ := by
      intro w hw
      have hmem : α w ∈ lkEdges₀.toFinset := by
        rw [← hImgW]; exact Finset.mem_image_of_mem α hw
      exact List.mem_toFinset.mp hmem
    have hNe : lkEdges ≠ [] := by
      obtain ⟨x₀, hx₀⟩ := hConn₀.1
      rw [hV₀_eq] at hx₀
      rcases (Finset.mem_filter.mp hx₀).2 with ⟨e₀, he₀, hxe⟩
      obtain ⟨u₀, hu₀, hαu⟩ := hLiftV x₀ (hV₀_eq.symm ▸ hx₀)
      obtain ⟨w₀, hw₀, hαw⟩ := hLiftE e₀ he₀
      have hs : ({u₀, w₀} : Finset (Fin N)) ∈ lkEdges :=
        (hMem _).mpr ⟨u₀, hu₀, w₀, hw₀, by rw [hαu, hαw, Finset.singleton_subset_iff]; exact hxe, rfl⟩
      intro hnil; rw [hnil] at hs; exact List.not_mem_nil hs
    have hV_eq : lkVerts = U ∪ W := by
      ext v
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hMem, Finset.mem_union]
      constructor
      · rintro ⟨s, ⟨u, hu, w, hw, _, rfl⟩, hvs⟩
        rcases Finset.mem_insert.mp hvs with rfl | hw'
        · exact Or.inl hu
        · exact Or.inr (Finset.mem_singleton.mp hw' ▸ hw)
      · rintro (hvU | hvW)
        · obtain ⟨x, hx, hαv⟩ := hUnliftU v hvU
          rw [hV₀_eq] at hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨e₀, he₀, hxe⟩
          obtain ⟨w, hw, hαw⟩ := hLiftE e₀ he₀
          refine ⟨{v, w}, ⟨v, hvU, w, hw, ?_, rfl⟩, Finset.mem_insert_self v {w}⟩
          rw [hαv, hαw, Finset.singleton_subset_iff]; exact hxe
        · have he₀ := hUnliftW v hvW
          obtain ⟨x, hxe⟩ := Finset.card_pos.mp (by rw [hCard2₀ (α v) he₀]; decide)
          have hxV : x ∈ lkVerts₀ := by
            rw [hV₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, α v, he₀, hxe⟩
          obtain ⟨u, hu, hαu⟩ := hLiftV x hxV
          refine ⟨{u, v}, ⟨u, hu, v, hvW, ?_, rfl⟩,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
          rw [hαu, Finset.singleton_subset_iff]; exact hxe
    have hConn : IsSimpleGraphConn lkVerts lkEdges := by
      have hConnU : ∀ x₁ x₂ : Fin M₀,
          Relation.ReflTransGen (fun a b => ∃ e₀ ∈ lkEdges₀, a ∈ e₀ ∧ b ∈ e₀) x₁ x₂ →
          ∀ u₁ ∈ U, ∀ u₂ ∈ U, α u₁ = {x₁} → α u₂ = {x₂} →
          Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) u₁ u₂ := by
        intro x₁ x₂ hpath
        induction hpath using Relation.ReflTransGen.head_induction_on with
        | refl =>
            intro u₁ hu₁ u₂ hu₂ h1 h2
            have heq : u₁ = u₂ := hInjU hu₁ hu₂ (h1.trans h2.symm)
            subst heq; exact Relation.ReflTransGen.refl
        | @head x_cur x_mid hstep _ ih =>
            intro u₁ hu₁ u₂ hu₂ h1 h2
            rcases hstep with ⟨e₀, he₀, ha_e, hb_e⟩
            have hbV : x_mid ∈ lkVerts₀ := by
              rw [hV₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x_mid, e₀, he₀, hb_e⟩
            obtain ⟨u_mid, hu_mid, hα_mid⟩ := hLiftV x_mid hbV
            obtain ⟨w_e, hw_e, hα_w⟩ := hLiftE e₀ he₀
            have hs1 : ({u₁, w_e} : Finset (Fin N)) ∈ lkEdges :=
              (hMem _).mpr ⟨u₁, hu₁, w_e, hw_e,
                by rw [h1, hα_w, Finset.singleton_subset_iff]; exact ha_e, rfl⟩
            have hs2 : ({u_mid, w_e} : Finset (Fin N)) ∈ lkEdges :=
              (hMem _).mpr ⟨u_mid, hu_mid, w_e, hw_e,
                by rw [hα_mid, hα_w, Finset.singleton_subset_iff]; exact hb_e, rfl⟩
            exact (rtg_two (b := w_e) ⟨{u₁, w_e}, hs1, by simp, by simp⟩
              ⟨{u_mid, w_e}, hs2, by simp, by simp⟩).trans
              (ih u_mid hu_mid u₂ hu₂ hα_mid h2)
      have hStepToU : ∀ v ∈ U ∪ W, ∃ u ∈ U,
          Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) v u := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvU | hvW
        · exact ⟨v, hvU, Relation.ReflTransGen.refl⟩
        · have he₀ := hUnliftW v hvW
          obtain ⟨x, hxe⟩ := Finset.card_pos.mp (by rw [hCard2₀ (α v) he₀]; decide)
          have hxV : x ∈ lkVerts₀ := by
            rw [hV₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, α v, he₀, hxe⟩
          obtain ⟨u, hu, hαu⟩ := hLiftV x hxV
          have hs : ({u, v} : Finset (Fin N)) ∈ lkEdges :=
            (hMem _).mpr ⟨u, hu, v, hvW, by rw [hαu, Finset.singleton_subset_iff]; exact hxe, rfl⟩
          exact ⟨u, hu, Relation.ReflTransGen.single ⟨{u, v}, hs, by simp, by simp⟩⟩
      obtain ⟨x₀, hx₀⟩ := hConn₀.1
      obtain ⟨u₀, hu₀, _⟩ := hLiftV x₀ hx₀
      refine ⟨⟨u₀, hV_eq ▸ Finset.mem_union_left W hu₀⟩, fun v₁ hv₁ v₂ hv₂ => ?_⟩
      obtain ⟨u₁, hu₁, hp₁⟩ := hStepToU v₁ (hV_eq ▸ hv₁)
      obtain ⟨u₂, hu₂, hp₂⟩ := hStepToU v₂ (hV_eq ▸ hv₂)
      obtain ⟨x₁, hx₁, hα₁⟩ := hUnliftU u₁ hu₁
      obtain ⟨x₂, hx₂, hα₂⟩ := hUnliftU u₂ hu₂
      exact hp₁.trans ((hConnU x₁ x₂ (hConn₀.2 x₁ hx₁ x₂ hx₂) u₁ hu₁ u₂ hu₂ hα₁ hα₂).trans
        (rtg_symm (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) hp₂))
    have hDegW_2 : ∀ w ∈ W, (E.filter (fun s => w ∈ s)).card = 2 := by
      intro w hw
      have he₀ := hUnliftW w hw
      have hEq1 : E.filter (fun s => w ∈ s) =
          (U.filter (fun u => α u ⊆ α w)).image (fun u => ({u, w} : Finset (Fin N))) := by
        ext s
        simp only [E, Finset.mem_filter, List.mem_toFinset, hMem, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, w', hw', hsub, rfl⟩, hws⟩
          have hww : w = w' := by
            rcases Finset.mem_insert.mp hws with hwu | hww
            · rw [← hwu] at hu; exact False.elim (Finset.disjoint_left.mp hDisj hu hw)
            · exact Finset.mem_singleton.mp hww
          subst hww; exact ⟨u, ⟨hu, hsub⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hsub⟩, rfl⟩
          exact ⟨⟨u, hu, w, hw, hsub, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
      have hEq2 : (U.filter (fun u => α u ⊆ α w)).image α =
          (α w).image (fun x => ({x} : Finset (Fin M₀))) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨hu, hsub⟩, rfl⟩
          obtain ⟨x, _, hαu⟩ := hUnliftU u hu
          rw [hαu] at hsub ⊢
          exact ⟨x, Finset.singleton_subset_iff.mp hsub, rfl⟩
        · rintro ⟨x, hxe, rfl⟩
          have hxV : x ∈ lkVerts₀ := by
            rw [hV₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, α w, he₀, hxe⟩
          obtain ⟨u, hu, hαu⟩ := hLiftV x hxV
          exact ⟨u, ⟨hu, by rw [hαu, Finset.singleton_subset_iff]; exact hxe⟩, hαu⟩
      rw [hEq1, Finset.card_image_of_injOn]
      · rw [← Finset.card_image_of_injOn
            (hInjU.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
            hEq2, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
            hCard2₀ (α w) he₀]
      · intro u₁ hu₁ u₂ hu₂ heq
        exact (pair_disj_inj hDisj (Finset.mem_filter.mp hu₁).1
          (Finset.mem_filter.mp hu₂).1 hw hw heq).1
    have hDegU_eq : ∀ u ∈ U, ∀ x ∈ lkVerts₀, α u = {x} →
        (E.filter (fun s => u ∈ s)).card = (E₀.filter (fun e₀ => x ∈ e₀)).card := by
      intro u hu x _ hαu
      have hEq1 : E.filter (fun s => u ∈ s) =
          (W.filter (fun w => α u ⊆ α w)).image (fun w => ({u, w} : Finset (Fin N))) := by
        ext s
        simp only [E, Finset.mem_filter, List.mem_toFinset, hMem, Finset.mem_image]
        constructor
        · rintro ⟨⟨u', hu', w, hw, hsub, rfl⟩, hus⟩
          have huu : u = u' := by
            rcases Finset.mem_insert.mp hus with rfl | huw
            · rfl
            · exact False.elim (Finset.disjoint_left.mp hDisj hu (Finset.mem_singleton.mp huw ▸ hw))
          subst huu; exact ⟨w, ⟨hw, hsub⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hsub⟩, rfl⟩
          exact ⟨⟨u, hu, w, hw, hsub, rfl⟩, Finset.mem_insert_self u {w}⟩
      have hEq2 : (W.filter (fun w => α u ⊆ α w)).image α = E₀.filter (fun e₀ => x ∈ e₀) := by
        ext e₀
        simp only [E₀, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, hαu,
          Finset.singleton_subset_iff]
        constructor
        · rintro ⟨w, ⟨hw, hxe⟩, rfl⟩; exact ⟨hUnliftW w hw, hxe⟩
        · rintro ⟨he₀, hxe⟩
          obtain ⟨w, hw, hαw⟩ := hLiftE e₀ he₀
          exact ⟨w, ⟨hw, hαw ▸ hxe⟩, hαw⟩
      rw [hEq1, Finset.card_image_of_injOn]
      · rw [← Finset.card_image_of_injOn
            (hInjW.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))), hEq2]
      · intro w₁ hw₁ w₂ hw₂ heq
        exact (pair_disj_inj hDisj hu hu (Finset.mem_filter.mp hw₁).1
          (Finset.mem_filter.mp hw₂).1 heq).2
    have hEdgesLen : lkEdges.length = 2 * lkEdges₀.length := by
      rw [← hE_card]
      have hBi : E = W.biUnion (fun w => E.filter (fun s => w ∈ s)) := by
        ext s
        simp only [E, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
        constructor
        · intro hs
          obtain ⟨u, _, w, hw, _, rfl⟩ := (hMem s).mp hs
          exact ⟨w, hw, hs, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
        · rintro ⟨_, _, hs, _⟩; exact hs
      rw [hBi, Finset.card_biUnion]
      · trans (∑ _w ∈ W, 2)
        · exact Finset.sum_congr rfl (fun w hw => hDegW_2 w hw)
        · simp [hW_card, Nat.mul_comm]
      · intro w₁ hw₁ w₂ hw₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        have hm1 := Finset.mem_filter.mp hs₁
        have hm2 := Finset.mem_filter.mp hs₂
        obtain ⟨u, hu, w', hw', _, rfl⟩ := (hMem s).mp (List.mem_toFinset.mp hm1.1)
        have eq1 : w₁ = w' := by
          rcases Finset.mem_insert.mp hm1.2 with h1 | h1
          · rw [← h1] at hu; exact False.elim (Finset.disjoint_left.mp hDisj hu hw₁)
          · exact Finset.mem_singleton.mp h1
        have eq2 : w₂ = w' := by
          rcases Finset.mem_insert.mp hm2.2 with h2 | h2
          · rw [← h2] at hu; exact False.elim (Finset.disjoint_left.mp hDisj hu hw₂)
          · exact Finset.mem_singleton.mp h2
        exact hne (eq1.trans eq2.symm)
    have hHandshake₀ : (∑ x ∈ lkVerts₀, (E₀.filter (fun e₀ => x ∈ e₀)).card) =
        2 * lkEdges₀.length := by
      let I₀ := (lkVerts₀ ×ˢ E₀).filter (fun p => p.1 ∈ p.2)
      have hI1 : I₀.card = ∑ x ∈ lkVerts₀, (E₀.filter (fun e₀ => x ∈ e₀)).card := by
        have hEq : I₀ = lkVerts₀.biUnion (fun x =>
            (E₀.filter (fun e₀ => x ∈ e₀)).image (fun e₀ => (x, e₀))) := by
          ext ⟨x, e₀⟩; simp [I₀, and_assoc]
        rw [hEq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro x₁ _ x₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hI2 : I₀.card = 2 * lkEdges₀.length := by
        have hEq : I₀ = E₀.biUnion (fun e₀ => e₀.image (fun x => (x, e₀))) := by
          ext ⟨x, e₀⟩
          simp only [I₀, E₀, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
            Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨⟨_, he₀⟩, hxe⟩; exact ⟨e₀, he₀, x, hxe, rfl⟩
          · rintro ⟨e₀', he₀', x', hxe', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            refine ⟨⟨?_, he₀'⟩, hxe'⟩
            rw [hV₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x', e₀', he₀', hxe'⟩
        rw [hEq, Finset.card_biUnion]
        · trans (∑ _e₀ ∈ E₀, 2)
          · refine Finset.sum_congr rfl (fun e₀ he₀ => ?_)
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                hCard2₀ e₀ (List.mem_toFinset.mp he₀)]
          · simp [hE₀_card, Nat.mul_comm]
        · intro e₁ _ e₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).2.symm
      omega
    have hChiEq : (lkVerts.card : ℤ) - (lkEdges.length : ℤ) =
        (lkVerts₀.card : ℤ) - (lkEdges₀.length : ℤ) := by
      rw [hV_eq, Finset.card_union_of_disjoint hDisj, hU_card, hW_card, hEdgesLen]
      push_cast; ring
    refine ⟨hNe, hV_eq, hConn, ?_, ?_⟩
    · rintro ⟨hCardDeg1, hDeg12₀⟩
      let V₁ := lkVerts₀.filter (fun x => (lkEdges₀.filter (fun e₀ => decide (x ∈ e₀))).length = 1)
      have hV₁_card : V₁.card = 2 := hCardDeg1
      have hV₁_sub : V₁ ⊆ lkVerts₀ := Finset.filter_subset _ _
      have hSumSplit : (∑ x ∈ lkVerts₀, (E₀.filter (fun e₀ => x ∈ e₀)).card) =
          2 + 2 * (lkVerts₀.card - 2) := by
        have hPart : lkVerts₀ = V₁ ∪ (lkVerts₀ \ V₁) := (Finset.union_sdiff_of_subset hV₁_sub).symm
        conv_lhs => rw [hPart]
        rw [Finset.sum_union disjoint_sdiff_self_right]
        have hS1 : (∑ x ∈ V₁, (E₀.filter (fun e₀ => x ∈ e₀)).card) = 2 := by
          trans (∑ _x ∈ V₁, 1)
          · refine Finset.sum_congr rfl (fun x hx => ?_)
            have hm := (Finset.mem_filter.mp hx).2
            rwa [list_filter_mem_card lkEdges₀ hNodup₀] at hm
          · simp [hV₁_card]
        have hS2 : (∑ x ∈ lkVerts₀ \ V₁, (E₀.filter (fun e₀ => x ∈ e₀)).card) =
            2 * (lkVerts₀.card - 2) := by
          trans (∑ _x ∈ lkVerts₀ \ V₁, 2)
          · refine Finset.sum_congr rfl (fun x hx => ?_)
            rcases Finset.mem_sdiff.mp hx with ⟨hxV, hxnot⟩
            have hnot1 : (lkEdges₀.filter (fun e₀ => decide (x ∈ e₀))).length ≠ 1 :=
              fun h => hxnot (Finset.mem_filter.mpr ⟨hxV, h⟩)
            have h12 := (hDeg12₀ x hxV).resolve_left hnot1
            rwa [list_filter_mem_card lkEdges₀ hNodup₀] at h12
          · simp [Finset.card_sdiff_of_subset hV₁_sub, hV₁_card, Nat.mul_comm]
        omega
      have hV₀_ge2 : 2 ≤ lkVerts₀.card := hV₁_card ▸ Finset.card_le_card hV₁_sub
      have hChi1 : (lkVerts.card : ℤ) - (lkEdges.length : ℤ) = 1 := by rw [hChiEq]; omega
      have hFilter1 : lkVerts.filter (fun v =>
            (lkEdges.filter (fun s => decide (v ∈ s))).length = 1) =
          U.filter (fun u => (E.filter (fun s => u ∈ s)).card = 1) := by
        ext v
        simp only [hV_eq, Finset.mem_filter, Finset.mem_union, list_filter_mem_card lkEdges hNodup]
        constructor
        · rintro ⟨hvU | hvW, h1⟩
          · exact ⟨hvU, h1⟩
          · rw [hDegW_2 v hvW] at h1; omega
        · rintro ⟨hvU, h1⟩; exact ⟨Or.inl hvU, h1⟩
      have hFilter1Img : (U.filter (fun u => (E.filter (fun s => u ∈ s)).card = 1)).image α =
          V₁.image (fun x => ({x} : Finset (Fin M₀))) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_filter, V₁, list_filter_mem_card lkEdges₀ hNodup₀]
        constructor
        · rintro ⟨u, ⟨huU, h1⟩, rfl⟩
          obtain ⟨x, hxV, hαu⟩ := hUnliftU u huU
          rw [hDegU_eq u huU x hxV hαu] at h1
          exact ⟨x, ⟨hxV, h1⟩, hαu.symm⟩
        · rintro ⟨x, ⟨hxV, h1⟩, rfl⟩
          obtain ⟨u, huU, hαu⟩ := hLiftV x hxV
          exact ⟨u, ⟨huU, by rw [hDegU_eq u huU x hxV hαu, h1]⟩, hαu⟩
      refine ⟨?_, ?_, hChi1⟩
      · rw [hFilter1, ← Finset.card_image_of_injOn
          (hInjU.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
          hFilter1Img, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
          hV₁_card]
      · intro v hv
        rw [list_filter_mem_card lkEdges hNodup]
        rcases Finset.mem_union.mp (hV_eq ▸ hv) with hvU | hvW
        · obtain ⟨x, hxV, hαv⟩ := hUnliftU v hvU
          rw [hDegU_eq v hvU x hxV hαv, ← list_filter_mem_card lkEdges₀ hNodup₀]
          exact hDeg12₀ x hxV
        · right; exact hDegW_2 v hvW
    · intro hDeg2₀
      have hSum2 : (∑ x ∈ lkVerts₀, (E₀.filter (fun e₀ => x ∈ e₀)).card) = 2 * lkVerts₀.card := by
        trans (∑ _x ∈ lkVerts₀, 2)
        · refine Finset.sum_congr rfl (fun x hx => ?_)
          have h2 := hDeg2₀ x hx
          rwa [list_filter_mem_card lkEdges₀ hNodup₀] at h2
        · simp [Nat.mul_comm]
      refine ⟨fun v hv => ?_, by rw [hChiEq]; omega⟩
      rw [list_filter_mem_card lkEdges hNodup]
      rcases Finset.mem_union.mp (hV_eq ▸ hv) with hvU | hvW
      · obtain ⟨x, hxV, hαv⟩ := hUnliftU v hvU
        rw [hDegU_eq v hvU x hxV hαv, ← list_filter_mem_card lkEdges₀ hNodup₀]
        exact hDeg2₀ x hxV
      · exact hDegW_2 v hvW

  have toolkit_T4 : ∀ {N : ℕ} (A G_V : Finset (Fin N)) (G_E : Finset (Finset (Fin N)))
      (lkTris : List (Finset (Fin N))),
      Disjoint A G_V → A.Nonempty → G_E.Nonempty →
      (∀ e ∈ G_E, e.card = 2 ∧ e ⊆ G_V) →
      G_V = Finset.univ.filter (fun u : Fin N => ∃ e ∈ G_E, u ∈ e) →
      lkTris.Nodup →
      (∀ f : Finset (Fin N), f ∈ lkTris ↔ ∃ a ∈ A, ∃ e ∈ G_E, f = insert a e) →
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin N))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u : Fin N => ∃ f ∈ lkTris, u ∈ f)
      IsSimpleGraphConn lkVerts lkTris ∧
      (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) =
        (A.card : ℤ) + (1 - (A.card : ℤ)) * ((G_V.card : ℤ) - (G_E.card : ℤ)) := by
    intro N A G_V G_E lkTris hDisj hAne hGEne hGE hGV hNodup hMem lkEdgesSet lkVerts
    clear M K₀ hLoc hInj hImg hBdry toolkit_T1 toolkit_T2 toolkit_T3
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨e₀, he₀⟩ := hGEne
    obtain ⟨g₀, hg₀_e⟩ := Finset.card_pos.mp (by rw [(hGE e₀ he₀).1]; decide)
    have hV_eq : lkVerts = A ∪ G_V := by
      ext u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hMem, Finset.mem_union]
      constructor
      · rintro ⟨f, ⟨a, ha, e, he, rfl⟩, huf⟩
        rcases Finset.mem_insert.mp huf with rfl | hue
        · exact Or.inl ha
        · exact Or.inr ((hGE e he).2 hue)
      · rintro (huA | huG)
        · exact ⟨insert u e₀, ⟨u, huA, e₀, he₀, rfl⟩, Finset.mem_insert_self u e₀⟩
        · rw [hGV] at huG
          rcases (Finset.mem_filter.mp huG).2 with ⟨e, he, hue⟩
          exact ⟨insert a₀ e, ⟨a₀, ha₀, e, he, rfl⟩, Finset.mem_insert_of_mem hue⟩
    have hConn : IsSimpleGraphConn lkVerts lkTris := by
      have hToA0 : ∀ u ∈ A ∪ G_V,
          Relation.ReflTransGen (fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f) a₀ u := by
        intro u hu
        rcases Finset.mem_union.mp hu with huA | huG
        · exact rtg_two (b := g₀)
            ⟨insert a₀ e₀, (hMem _).mpr ⟨a₀, ha₀, e₀, he₀, rfl⟩,
              Finset.mem_insert_self a₀ e₀, Finset.mem_insert_of_mem hg₀_e⟩
            ⟨insert u e₀, (hMem _).mpr ⟨u, huA, e₀, he₀, rfl⟩,
              Finset.mem_insert_of_mem hg₀_e, Finset.mem_insert_self u e₀⟩
        · rw [hGV] at huG
          rcases (Finset.mem_filter.mp huG).2 with ⟨e, he, hue⟩
          exact Relation.ReflTransGen.single ⟨insert a₀ e,
            (hMem _).mpr ⟨a₀, ha₀, e, he, rfl⟩,
            Finset.mem_insert_self a₀ e, Finset.mem_insert_of_mem hue⟩
      refine ⟨⟨a₀, hV_eq ▸ Finset.mem_union_left G_V ha₀⟩, fun u hu v hv => ?_⟩
      exact (rtg_symm (fun x y ⟨c, hc, hx, hy⟩ => ⟨c, hc, hy, hx⟩) (hToA0 u (hV_eq ▸ hu))).trans
        (hToA0 v (hV_eq ▸ hv))
    have hTrisCard : lkTris.length = A.card * G_E.card := by
      rw [← List.toFinset_card_of_nodup hNodup]
      have hEq : lkTris.toFinset = (A ×ˢ G_E).image (fun p => insert p.1 p.2) := by
        ext f
        simp only [List.mem_toFinset, hMem, Finset.mem_image, Finset.mem_product]
        exact ⟨fun ⟨a, ha, e, he, h⟩ => ⟨(a, e), ⟨ha, he⟩, h.symm⟩,
               fun ⟨⟨a, e⟩, ⟨ha, he⟩, h⟩ => ⟨a, ha, e, he, h.symm⟩⟩
      rw [hEq, Finset.card_image_of_injOn, Finset.card_product]
      rintro ⟨a₁, e₁⟩ hp₁ ⟨a₂, e₂⟩ hp₂ hins
      rcases Finset.mem_product.mp hp₁ with ⟨ha₁, he₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, he₂⟩
      dsimp only at hins
      have hInterA : ∀ a ∈ A, ∀ e ∈ G_E, (insert a e) ∩ A = {a} := by
        intro a ha e he
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hxe, hxA⟩
          · rfl
          · exact False.elim (Finset.disjoint_left.mp hDisj hxA ((hGE e he).2 hxe))
        · rintro rfl; exact ⟨Or.inl rfl, ha⟩
      have ha_eq : a₁ = a₂ := Finset.singleton_injective (by
        rw [← hInterA a₁ ha₁ e₁ he₁, ← hInterA a₂ ha₂ e₂ he₂, hins])
      subst ha_eq
      have ha₁_not1 : a₁ ∉ e₁ := fun h => Finset.disjoint_left.mp hDisj ha₁ ((hGE e₁ he₁).2 h)
      have ha₁_not2 : a₁ ∉ e₂ := fun h => Finset.disjoint_left.mp hDisj ha₁ ((hGE e₂ he₂).2 h)
      have he_eq : e₁ = e₂ := by
        calc e₁ = (insert a₁ e₁).erase a₁ := (Finset.erase_insert ha₁_not1).symm
          _ = (insert a₁ e₂).erase a₁ := by rw [hins]
          _ = e₂ := Finset.erase_insert ha₁_not2
      rw [he_eq]
    have hEdgesCard : lkEdgesSet.card = G_E.card + A.card * G_V.card := by
      let E_cone := (A ×ˢ G_V).image (fun p => ({p.1, p.2} : Finset (Fin N)))
      have hEq : lkEdgesSet = G_E ∪ E_cone := by
        ext s
        simp only [lkEdgesSet, E_cone, Finset.mem_filter, Finset.mem_univ, true_and, hMem,
          Finset.mem_union, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨hs2, f, ⟨a, ha, e, he, rfl⟩, hsub⟩
          by_cases has : a ∈ s
          · right
            obtain ⟨x, y, hxy, hs_eq⟩ := Finset.card_eq_two.mp hs2
            rw [hs_eq] at has hsub ⊢
            rcases Finset.mem_insert.mp has with ha_eq | hay
            · subst ha_eq
              have hy_in : y ∈ insert a e := hsub (by simp)
              have hy_e : y ∈ e := (Finset.mem_insert.mp hy_in).resolve_left hxy.symm
              exact ⟨(a, y), ⟨ha, (hGE e he).2 hy_e⟩, rfl⟩
            · have hay' : a = y := Finset.mem_singleton.mp hay
              subst hay'
              have hx_in : x ∈ insert a e := hsub (by simp)
              have hx_e : x ∈ e := (Finset.mem_insert.mp hx_in).resolve_left hxy
              exact ⟨(a, x), ⟨ha, (hGE e he).2 hx_e⟩, Finset.pair_comm a x⟩
          · left
            have hse : s ⊆ e := fun x hxs =>
              (Finset.mem_insert.mp (hsub hxs)).resolve_left (fun hxa => has (hxa ▸ hxs))
            exact (Finset.eq_of_subset_of_card_le hse (by rw [(hGE e he).1, hs2])) ▸ he
        · rintro (hsGE | ⟨⟨a, g⟩, ⟨ha, hg⟩, h_s⟩)
          · exact ⟨(hGE s hsGE).1, insert a₀ s, ⟨a₀, ha₀, s, hsGE, rfl⟩,
              Finset.subset_insert a₀ s⟩
          · subst h_s
            have hag : a ≠ g := fun h => Finset.disjoint_left.mp hDisj ha (h ▸ hg)
            rw [hGV] at hg
            rcases (Finset.mem_filter.mp hg).2 with ⟨e, he, hge⟩
            refine ⟨Finset.card_pair hag, insert a e, ⟨a, ha, e, he, rfl⟩, ?_⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzg
            · exact Finset.mem_insert_self z e
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mp hzg ▸ hge)
      have hDisjE : Disjoint G_E E_cone := by
        rw [Finset.disjoint_left]
        intro s hsGE hsCone
        rcases Finset.mem_image.mp hsCone with ⟨⟨a, g⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨ha, _⟩
        exact Finset.disjoint_left.mp hDisj ha ((hGE _ hsGE).2 (Finset.mem_insert_self a {g}))
      rw [hEq, Finset.card_union_of_disjoint hDisjE,
        Finset.card_image_of_injOn, Finset.card_product]
      rintro ⟨a₁, g₁⟩ hp₁ ⟨a₂, g₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hg₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hg₂⟩
      obtain ⟨rfl, rfl⟩ := pair_disj_inj hDisj ha₁ ha₂ hg₁ hg₂ heq
      rfl
    refine ⟨hConn, ?_⟩
    rw [hV_eq, Finset.card_union_of_disjoint hDisj, hEdgesCard, hTrisCard]
    push_cast; ring

  have pillar1_spec :
      let K₁ := combSd K₀
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4) ∧
      (∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s) ∧
      (∀ C : Finset (Fin K₀.n),
        ((combManSimps K₀).filter (fun s₄ => s₄.card = 4 ∧ C ⊆ s₄)).card =
          (K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀))).length) ∧
      ∃ (σ : Fin K₁.n → Finset (Fin K₀.n))
        (allFlags : Finset (Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                            Finset (Fin K₀.n) × Finset (Fin K₀.n)))
        (flagVerts : (Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                      Finset (Fin K₀.n) × Finset (Fin K₀.n)) → Finset (Fin K₁.n)),
        (∀ u : Fin K₁.n, σ u ∈ combManSimps K₀) ∧
        Function.Injective σ ∧
        (∀ s ∈ combManSimps K₀, ∃ u : Fin K₁.n, σ u = s) ∧
        (∀ u : Fin K₁.n, K₁.pos u = K₀.geomMap (simpBarycenter K₀.n (σ u))) ∧
        (∀ F, F ∈ allFlags ↔ (IsCombFlag4 F ∧ F.2.2.2 ∈ combManSimps K₀)) ∧
        (∀ F, flagVerts F = Finset.univ.filter (fun u : Fin K₁.n =>
          σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (Finset (Fin K₀.n))))) ∧
        (∀ F ∈ allFlags, (flagVerts F).card = 4 ∧
          (flagVerts F).image σ = {F.1, F.2.1, F.2.2.1, F.2.2.2}) ∧
        K₁.tets ≠ [] ∧
        (K₁.tets.map tetFinset).Nodup ∧
        (∀ v : Fin K₁.n, ∃ t₁ ∈ K₁.tets, v ∈ tetFinset t₁) ∧
        (∀ t₁ ∈ K₁.tets,
          0 < tetDet (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2) ∧
          ∃ t₀ ∈ K₀.tets, ∀ u ∈ tetFinset t₁,
            K₁.pos u ∈ convexHull ℝ
              ({K₀.pos t₀.1, K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2} : Set R3)) ∧
        (∀ S₄ : Finset (Fin K₁.n),
          (∃ t₁ ∈ K₁.tets, tetFinset t₁ = S₄) ↔ ∃ F ∈ allFlags, S₄ = flagVerts F) ∧
        (∀ X : Finset (Fin K₁.n),
          K₁.isSimplexOf X ↔
            (X.Nonempty ∧ ∀ u ∈ X, ∀ w ∈ X, σ u ⊆ σ w ∨ σ w ⊆ σ u)) ∧
        (∀ X : Finset (Fin K₁.n),
          (K₁.tets.filter (fun t₁ => decide (X ⊆ tetFinset t₁))).length =
            (allFlags.filter (fun F => X ⊆ flagVerts F)).card) ∧
        (∀ f : Finset (Fin K₁.n), f ∈ K₁.oldBdry ↔ K₁.isBdryFace f) := by
    have hNe := hLoc.1
    have hNodup := hLoc.2.1
    have hDet := hLoc.2.2.2.1
    clear hLoc hInj hImg hBdry toolkit_T1 toolkit_T2 toolkit_T3 toolkit_T4
      quad_sdiff_helpers sdiff_list_nodup card_flags12_in_3 pair_disj_inj rtg_symm rtg_three rtg_two
    intro K₁
    have hSubR3 : ∀ (a b : R3) (k : Fin 3), (a - b) k = a k - b k := by intro a b k; simp
    have hAddR3 : ∀ (a b : R3) (k : Fin 3), (a + b) k = a k + b k := by intro a b k; simp
    have hSmulR3 : ∀ (c : ℝ) (a : R3) (k : Fin 3), (c • a) k = c * a k := by intro c a k; simp
    have hDetDeg : ∀ (p₀ p₁ p₂ p₃ : R3),
        (p₀ = p₁ ∨ p₀ = p₂ ∨ p₀ = p₃ ∨ p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃) →
        det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) = 0 := by
      rintro p₀ p₁ p₂ p₃ (rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [sub_self]; dsimp [det3Vec]; simp
      · rw [sub_self]; dsimp [det3Vec]; simp
      · rw [sub_self]; dsimp [det3Vec]; simp
      · dsimp [det3Vec]; ring
      · dsimp [det3Vec]; ring
      · dsimp [det3Vec]; ring
    have hCard4 : ∀ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4 := by
      intro t₀ ht₀
      have hp := hDet t₀ ht₀
      have h01 : t₀.1 ≠ t₀.2.1 := fun h => by
        linarith [hDetDeg (K₀.pos t₀.1) (K₀.pos t₀.2.1) (K₀.pos t₀.2.2.1) (K₀.pos t₀.2.2.2)
          (Or.inl (congrArg K₀.pos h))]
      have h02 : t₀.1 ≠ t₀.2.2.1 := fun h => by
        linarith [hDetDeg (K₀.pos t₀.1) (K₀.pos t₀.2.1) (K₀.pos t₀.2.2.1) (K₀.pos t₀.2.2.2)
          (Or.inr (Or.inl (congrArg K₀.pos h)))]
      have h03 : t₀.1 ≠ t₀.2.2.2 := fun h => by
        linarith [hDetDeg (K₀.pos t₀.1) (K₀.pos t₀.2.1) (K₀.pos t₀.2.2.1) (K₀.pos t₀.2.2.2)
          (Or.inr (Or.inr (Or.inl (congrArg K₀.pos h))))]
      have h12 : t₀.2.1 ≠ t₀.2.2.1 := fun h => by
        linarith [hDetDeg (K₀.pos t₀.1) (K₀.pos t₀.2.1) (K₀.pos t₀.2.2.1) (K₀.pos t₀.2.2.2)
          (Or.inr (Or.inr (Or.inr (Or.inl (congrArg K₀.pos h)))))]
      have h13 : t₀.2.1 ≠ t₀.2.2.2 := fun h => by
        linarith [hDetDeg (K₀.pos t₀.1) (K₀.pos t₀.2.1) (K₀.pos t₀.2.2.1) (K₀.pos t₀.2.2.2)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg K₀.pos h))))))]
      have h23 : t₀.2.2.1 ≠ t₀.2.2.2 := fun h => by
        linarith [hDetDeg (K₀.pos t₀.1) (K₀.pos t₀.2.1) (K₀.pos t₀.2.2.1) (K₀.pos t₀.2.2.2)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg K₀.pos h))))))]
      dsimp [tetFinset]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]),
          Finset.card_singleton]
    have hSimpIff : ∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s := by
      intro s
      simp only [combManSimps, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase,
        Finset.mem_powerset, CombMan3.isSimplexOf, Finset.nonempty_iff_ne_empty]
      exact ⟨fun ⟨t, ht, hsne, hsub⟩ => ⟨hsne, t, ht, hsub⟩,
             fun ⟨hsne, t, ht, hsub⟩ => ⟨t, ht, hsne, hsub⟩⟩
    have hSimp4Iff : ∀ s₄ : Finset (Fin K₀.n),
        (s₄ ∈ combManSimps K₀ ∧ s₄.card = 4) ↔ ∃ t₀ ∈ K₀.tets, s₄ = tetFinset t₀ := by
      intro s₄
      constructor
      · rintro ⟨hs, hc4⟩
        obtain ⟨_, t₀, ht₀, hsub⟩ := (hSimpIff s₄).mp hs
        exact ⟨t₀, ht₀, (Finset.eq_of_subset_of_card_le hsub (by rw [hCard4 t₀ ht₀, hc4]))⟩
      · rintro ⟨t₀, ht₀, rfl⟩
        have hc := hCard4 t₀ ht₀
        exact ⟨(hSimpIff _).mpr ⟨Finset.card_pos.mp (by omega), t₀, ht₀, Finset.Subset.rfl⟩, hc⟩
    have hCount4 : ∀ C : Finset (Fin K₀.n),
        ((combManSimps K₀).filter (fun s₄ => s₄.card = 4 ∧ C ⊆ s₄)).card =
          (K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀))).length := by
      intro C
      let L := K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀))
      have hLNodup : (L.map tetFinset).Nodup :=
        hNodup.sublist (List.Sublist.map tetFinset (List.filter_sublist))
      have hEqSet : (combManSimps K₀).filter (fun s₄ => s₄.card = 4 ∧ C ⊆ s₄) =
          (L.map tetFinset).toFinset := by
        ext s₄
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, L, List.mem_filter,
          decide_eq_true_iff]
        constructor
        · rintro ⟨hs, hc4, hC⟩
          obtain ⟨t₀, ht₀, rfl⟩ := (hSimp4Iff s₄).mp ⟨hs, hc4⟩
          exact ⟨t₀, ⟨ht₀, hC⟩, rfl⟩
        · rintro ⟨t₀, ⟨ht₀, hC⟩, rfl⟩
          obtain ⟨hs, hc4⟩ := (hSimp4Iff (tetFinset t₀)).mpr ⟨t₀, ht₀, rfl⟩
          exact ⟨hs, hc4, hC⟩
      rw [hEqSet, List.toFinset_card_of_nodup hLNodup, List.length_map]

    let S_all : Finset (Finset (Fin K₀.n)) := combManSimps K₀
    let eV : ↥S_all ≃ Fin K₁.n := S_all.equivFin
    let σ : Fin K₁.n → Finset (Fin K₀.n) := fun u => (eV.symm u).1
    let flagsOfTet (s₄ : Finset (Fin K₀.n)) :
        Finset (Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n) × Finset (Fin K₀.n)) :=
      @Finset.filter _ IsCombFlag4 (Classical.decPred _)
        (s₄.powerset ×ˢ (s₄.powerset ×ˢ (s₄.powerset ×ˢ {s₄})))
    let allFlags := K₀.tets.toFinset.biUnion (fun t => flagsOfTet (tetFinset t))
    let flagVerts (F : Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                       Finset (Fin K₀.n) × Finset (Fin K₀.n)) : Finset (Fin K₁.n) :=
      Finset.univ.filter (fun u : Fin K₁.n =>
        σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (Finset (Fin K₀.n))))

    have hσ_mem : ∀ u : Fin K₁.n, σ u ∈ combManSimps K₀ := fun u => (eV.symm u).2
    have hσ_inj : Function.Injective σ := Subtype.val_injective.comp eV.symm.injective
    have hσ_surj : ∀ s ∈ combManSimps K₀, ∃ u : Fin K₁.n, σ u = s := fun s hs =>
      ⟨eV ⟨s, hs⟩, by dsimp [σ]; rw [eV.symm_apply_apply]⟩
    have hσ_pos : ∀ u : Fin K₁.n, K₁.pos u = K₀.geomMap (simpBarycenter K₀.n (σ u)) := fun _ => rfl

    have hFlagsIff : ∀ F, F ∈ allFlags ↔ (IsCombFlag4 F ∧ F.2.2.2 ∈ combManSimps K₀) := by
      intro F
      constructor
      · intro hF
        rcases Finset.mem_biUnion.mp hF with ⟨t₀, ht₀_mem, hFt⟩
        have ht₀ : t₀ ∈ K₀.tets := List.mem_toFinset.mp ht₀_mem
        have hIsF : IsCombFlag4 F := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt).2
        have hProd := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hFt).1
        simp only [Finset.mem_product, Finset.mem_singleton] at hProd
        rw [hProd.2.2.2]
        exact ⟨hIsF, ((hSimp4Iff _).mpr ⟨t₀, ht₀, rfl⟩).1⟩
      · rintro ⟨hIsF, hF4_mem⟩
        obtain ⟨t₀, ht₀, hEq4⟩ := (hSimp4Iff F.2.2.2).mp ⟨hF4_mem, hIsF.2.2.2.1⟩
        refine Finset.mem_biUnion.mpr ⟨t₀, List.mem_toFinset.mpr ht₀, ?_⟩
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨?_, hIsF⟩
        simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_singleton, ← hEq4]
        exact ⟨Finset.Subset.trans hIsF.2.2.2.2.1
            (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2),
          Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2,
          hIsF.2.2.2.2.2.2, trivial⟩

    have hFlagVertsProps : ∀ F ∈ allFlags,
        (flagVerts F).card = 4 ∧ (flagVerts F).image σ = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
      intro F hF
      obtain ⟨hIsF, hF4⟩ := (hFlagsIff F).mp hF
      have hDown : ∀ s : Finset (Fin K₀.n), s.Nonempty → s ⊆ F.2.2.2 → s ∈ combManSimps K₀ := by
        intro s hs hsub
        obtain ⟨_, t₀, ht₀, hsub4⟩ := (hSimpIff F.2.2.2).mp hF4
        exact (hSimpIff s).mpr ⟨hs, t₀, ht₀, Finset.Subset.trans hsub hsub4⟩
      have hm1 : F.1 ∈ combManSimps K₀ := hDown F.1 (Finset.card_pos.mp (by linarith [hIsF.1]))
        (Finset.Subset.trans hIsF.2.2.2.2.1 (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2))
      have hm2 : F.2.1 ∈ combManSimps K₀ := hDown F.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.1]))
        (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2)
      have hm3 : F.2.2.1 ∈ combManSimps K₀ :=
        hDown F.2.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.2.1])) hIsF.2.2.2.2.2.2
      have hImgF : (flagVerts F).image σ = {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
        ext s
        simp only [Finset.mem_image, flagVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h, rfl⟩; exact h
        · rintro (rfl | rfl | rfl | rfl)
          · obtain ⟨u, hu⟩ := hσ_surj F.1 hm1; exact ⟨u, by simp [hu], hu⟩
          · obtain ⟨u, hu⟩ := hσ_surj F.2.1 hm2; exact ⟨u, by simp [hu], hu⟩
          · obtain ⟨u, hu⟩ := hσ_surj F.2.2.1 hm3; exact ⟨u, by simp [hu], hu⟩
          · obtain ⟨u, hu⟩ := hσ_surj F.2.2.2 hF4; exact ⟨u, by simp [hu], hu⟩
      have hc4 : ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (Finset (Fin K₀.n))).card = 4 := by
        have hne12 : F.1 ≠ F.2.1 := fun h => by have := congrArg Finset.card h; linarith [hIsF.1, hIsF.2.1]
        have hne13 : F.1 ≠ F.2.2.1 := fun h => by have := congrArg Finset.card h; linarith [hIsF.1, hIsF.2.2.1]
        have hne14 : F.1 ≠ F.2.2.2 := fun h => by have := congrArg Finset.card h; linarith [hIsF.1, hIsF.2.2.2.1]
        have hne23 : F.2.1 ≠ F.2.2.1 := fun h => by have := congrArg Finset.card h; linarith [hIsF.2.1, hIsF.2.2.1]
        have hne24 : F.2.1 ≠ F.2.2.2 := fun h => by have := congrArg Finset.card h; linarith [hIsF.2.1, hIsF.2.2.2.1]
        have hne34 : F.2.2.1 ≠ F.2.2.2 := fun h => by have := congrArg Finset.card h; linarith [hIsF.2.2.1, hIsF.2.2.2.1]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
            Finset.card_insert_of_notMem (by simp [hne23, hne24]),
            Finset.card_insert_of_notMem (by simp [hne34]),
            Finset.card_singleton]
      rw [← Finset.card_image_of_injective (flagVerts F) hσ_inj, hImgF]
      exact ⟨hc4, rfl⟩

    have hFlagVertsInj : ∀ F₁ ∈ allFlags, ∀ F₂ ∈ allFlags,
        flagVerts F₁ = flagVerts F₂ → F₁ = F₂ := by
      intro F₁ hF₁ F₂ hF₂ hEqV
      have hEqS : ({F₁.1, F₁.2.1, F₁.2.2.1, F₁.2.2.2} : Finset _) =
          {F₂.1, F₂.2.1, F₂.2.2.1, F₂.2.2.2} := by
        rw [← (hFlagVertsProps F₁ hF₁).2, ← (hFlagVertsProps F₂ hF₂).2, hEqV]
      obtain ⟨h1, _⟩ := (hFlagsIff F₁).mp hF₁
      obtain ⟨h2, _⟩ := (hFlagsIff F₂).mp hF₂
      have hm1 : F₁.1 ∈ ({F₂.1, F₂.2.1, F₂.2.2.1, F₂.2.2.2} : Finset _) := by rw [← hEqS]; simp
      have hm2 : F₁.2.1 ∈ ({F₂.1, F₂.2.1, F₂.2.2.1, F₂.2.2.2} : Finset _) := by rw [← hEqS]; simp
      have hm3 : F₁.2.2.1 ∈ ({F₂.1, F₂.2.1, F₂.2.2.1, F₂.2.2.2} : Finset _) := by rw [← hEqS]; simp
      have hm4 : F₁.2.2.2 ∈ ({F₂.1, F₂.2.1, F₂.2.2.1, F₂.2.2.2} : Finset _) := by rw [← hEqS]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3 hm4
      have e1 : F₁.1 = F₂.1 := by
        rcases hm1 with h | h | h | h
        · exact h
        · exfalso; have := congrArg Finset.card h; linarith [h1.1, h2.2.1]
        · exfalso; have := congrArg Finset.card h; linarith [h1.1, h2.2.2.1]
        · exfalso; have := congrArg Finset.card h; linarith [h1.1, h2.2.2.2.1]
      have e2 : F₁.2.1 = F₂.2.1 := by
        rcases hm2 with h | h | h | h
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.1, h2.1]
        · exact h
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.1, h2.2.2.1]
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.1, h2.2.2.2.1]
      have e3 : F₁.2.2.1 = F₂.2.2.1 := by
        rcases hm3 with h | h | h | h
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.2.1, h2.1]
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.2.1, h2.2.1]
        · exact h
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.2.1, h2.2.2.2.1]
      have e4 : F₁.2.2.2 = F₂.2.2.2 := by
        rcases hm4 with h | h | h | h
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.2.2.1, h2.1]
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.2.2.1, h2.2.1]
        · exfalso; have := congrArg Finset.card h; linarith [h1.2.2.2.1, h2.2.2.1]
        · exact h
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

    have hGeomBary : ∀ s : Finset (Fin K₀.n),
        K₀.geomMap (simpBarycenter K₀.n s) = ∑ i ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos i := by
      intro s
      dsimp [CombMan3.geomMap, simpBarycenter]
      have hite : ∀ i : Fin K₀.n,
          (if i ∈ s then (1 : ℝ) / (s.card : ℝ) else 0) • K₀.pos i =
            if i ∈ s then ((1 : ℝ) / (s.card : ℝ)) • K₀.pos i else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      congr 1; ext i; simp

    let det4Pts (a b c d : R3) : ℝ := det3Vec (b - a) (c - a) (d - a)
    have hSw01 : ∀ a b c d : R3, (det4Pts b a c d) ^ 2 = (det4Pts a b c d) ^ 2 := by
      intro a b c d; dsimp only [det4Pts, det3Vec]; simp only [hSubR3]; ring
    have hSw12 : ∀ a b c d : R3, (det4Pts a c b d) ^ 2 = (det4Pts a b c d) ^ 2 := by
      intro a b c d; dsimp only [det4Pts, det3Vec]; simp only [hSubR3]; ring
    have hSw23 : ∀ a b c d : R3, (det4Pts a b d c) ^ 2 = (det4Pts a b c d) ^ 2 := by
      intro a b c d; dsimp only [det4Pts, det3Vec]; simp only [hSubR3]; ring
    have hFix0 : ∀ (P : Fin 4 → R3) (j₁ j₂ j₃ : Fin 4),
        j₁ ≠ 0 → j₂ ≠ 0 → j₃ ≠ 0 → j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
        (det4Pts (P 0) (P j₁) (P j₂) (P j₃)) ^ 2 = (det4Pts (P 0) (P 1) (P 2) (P 3)) ^ 2 := by
      intro P j₁ j₂ j₃
      fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
        intro h1 h2 h3 h12 h13 h23 <;>
        first
        | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
        | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
        | rfl
        | { rw [hSw23]; rfl }
        | { rw [hSw12]; rfl }
        | { rw [hSw23, hSw12]; rfl }
        | { rw [hSw12, hSw23]; rfl }
        | { rw [hSw12, hSw23, hSw12]; rfl }
    have hPermDetSq : ∀ (P : Fin 4 → R3) (i₀ i₁ i₂ i₃ : Fin 4),
        i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        (det4Pts (P i₀) (P i₁) (P i₂) (P i₃)) ^ 2 = (det4Pts (P 0) (P 1) (P 2) (P 3)) ^ 2 := by
      intro P i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23
      have hUniv : ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]),
            Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      have h0_mem : (0 : Fin 4) ∈ ({i₀, i₁, i₂, i₃} : Finset (Fin 4)) := by
        rw [hUniv]; exact Finset.mem_univ 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem
      rcases h0_mem with rfl | rfl | rfl | rfl
      · exact hFix0 P i₁ i₂ i₃ h01.symm h02.symm h03.symm h12 h13 h23
      · rw [hSw01]; exact hFix0 P i₀ i₂ i₃ h01 h12.symm h13.symm h02 h03 h23
      · rw [hSw12, hSw01]; exact hFix0 P i₀ i₁ i₃ h02 h12 h23.symm h01 h03 h13
      · rw [hSw23, hSw12, hSw01]; exact hFix0 P i₀ i₁ i₂ h03 h13 h23 h01 h02 h12

    have hBaryDet24 : ∀ (p₀ p₁ p₂ p₃ : R3),
        let b₀ := p₀
        let b₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁
        let b₂ := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
        let b₃ := (1 / 4 : ℝ) • p₀ + (1 / 4 : ℝ) • p₁ + (1 / 4 : ℝ) • p₂ + (1 / 4 : ℝ) • p₃
        det3Vec (b₁ - b₀) (b₂ - b₀) (b₃ - b₀) =
          (1 / 24 : ℝ) * det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
      intro p₀ p₁ p₂ p₃; dsimp only [det3Vec]; simp only [hSubR3, hAddR3, hSmulR3]; ring

    have hDetSwap : ∀ u v w : R3, det3Vec v u w = - det3Vec u v w := by
      intro u v w; dsimp only [det3Vec]; ring

    have hFlagGeom : ∀ (F : Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                            Finset (Fin K₀.n) × Finset (Fin K₀.n)),
        F ∈ allFlags →
        ∀ (h0 : F.1 ∈ S_all) (h1 : F.2.1 ∈ S_all)
          (h2 : F.2.2.1 ∈ S_all) (h3 : F.2.2.2 ∈ S_all),
          let v₀ : Fin K₁.n := eV ⟨F.1, h0⟩
          let v₁ : Fin K₁.n := eV ⟨F.2.1, h1⟩
          let v₂ : Fin K₁.n := eV ⟨F.2.2.1, h2⟩
          let v₃ : Fin K₁.n := eV ⟨F.2.2.2, h3⟩
          let t₁ := if @decide (0 < det3Vec (K₁.pos v₁ - K₁.pos v₀)
              (K₁.pos v₂ - K₁.pos v₀) (K₁.pos v₃ - K₁.pos v₀))
              (Classical.propDecidable _) then (v₀, v₁, v₂, v₃) else (v₀, v₂, v₁, v₃)
          tetFinset t₁ = flagVerts F ∧
          0 < tetDet (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2) ∧
          ∃ t₀ ∈ K₀.tets, ∀ u ∈ tetFinset t₁,
            K₁.pos u ∈ convexHull ℝ
              ({K₀.pos t₀.1, K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2} : Set R3) := by
      intro F hF h0 h1 h2 h3 v₀ v₁ v₂ v₃ t₁
      obtain ⟨hIsF, hF4_mem⟩ := (hFlagsIff F).mp hF
      obtain ⟨t₀, ht₀, hF4_eq⟩ := (hSimp4Iff F.2.2.2).mp ⟨hF4_mem, hIsF.2.2.2.1⟩
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hIsF.1
      have hsd12 : (F.2.1 \ F.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hIsF.2.2.2.2.1, hIsF.2.1, hIsF.1]
      obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hsd12
      have ha₁_mem : a₁ ∈ F.2.1 \ F.1 := ha₁ ▸ Finset.mem_singleton_self a₁
      have hF2_eq : F.2.1 = {a₀, a₁} := by
        calc F.2.1 = (F.2.1 \ F.1) ∪ F.1 := (Finset.sdiff_union_of_subset hIsF.2.2.2.2.1).symm
          _ = {a₁} ∪ {a₀} := by rw [ha₁, ha₀]
          _ = {a₀, a₁} := by ext z; simp [or_comm]
      have ha01 : a₀ ≠ a₁ := by
        intro h; subst h
        exact (Finset.mem_sdiff.mp ha₁_mem).2 (ha₀ ▸ Finset.mem_singleton_self a₀)
      have hsd23 : (F.2.2.1 \ F.2.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hIsF.2.2.2.2.2.1, hIsF.2.2.1, hIsF.2.1]
      obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp hsd23
      have ha₂_mem : a₂ ∈ F.2.2.1 \ F.2.1 := ha₂ ▸ Finset.mem_singleton_self a₂
      have hF3_eq : F.2.2.1 = {a₀, a₁, a₂} := by
        calc F.2.2.1 = (F.2.2.1 \ F.2.1) ∪ F.2.1 :=
              (Finset.sdiff_union_of_subset hIsF.2.2.2.2.2.1).symm
          _ = {a₂} ∪ {a₀, a₁} := by rw [ha₂, hF2_eq]
          _ = {a₀, a₁, a₂} := by ext z; simp [or_comm]
      have ha₂_not : a₂ ∉ ({a₀, a₁} : Finset (Fin K₀.n)) :=
        hF2_eq ▸ (Finset.mem_sdiff.mp ha₂_mem).2
      have ha02 : a₀ ≠ a₂ := fun h => ha₂_not (by simp [h])
      have ha12 : a₁ ≠ a₂ := fun h => ha₂_not (by simp [h])
      have hsd34 : (F.2.2.2 \ F.2.2.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hIsF.2.2.2.2.2.2, hIsF.2.2.2.1, hIsF.2.2.1]
      obtain ⟨a₃, ha₃⟩ := Finset.card_eq_one.mp hsd34
      have ha₃_mem : a₃ ∈ F.2.2.2 \ F.2.2.1 := ha₃ ▸ Finset.mem_singleton_self a₃
      have hF4_verts : F.2.2.2 = {a₀, a₁, a₂, a₃} := by
        calc F.2.2.2 = (F.2.2.2 \ F.2.2.1) ∪ F.2.2.1 :=
              (Finset.sdiff_union_of_subset hIsF.2.2.2.2.2.2).symm
          _ = {a₃} ∪ {a₀, a₁, a₂} := by rw [ha₃, hF3_eq]
          _ = {a₀, a₁, a₂, a₃} := by ext z; simp; tauto
      have ha₃_not : a₃ ∉ ({a₀, a₁, a₂} : Finset (Fin K₀.n)) :=
        hF3_eq ▸ (Finset.mem_sdiff.mp ha₃_mem).2
      have ha03 : a₀ ≠ a₃ := fun h => ha₃_not (by simp [h])
      have ha13 : a₁ ≠ a₃ := fun h => ha₃_not (by simp [h])
      have ha23 : a₂ ≠ a₃ := fun h => ha₃_not (by simp [h])

      let gIdx : Fin 4 → Fin K₀.n := fun i =>
        if i = 0 then t₀.1 else if i = 1 then t₀.2.1 else if i = 2 then t₀.2.2.1 else t₀.2.2.2
      have hMemT0 : ∀ a ∈ ({a₀, a₁, a₂, a₃} : Finset (Fin K₀.n)), ∃ i : Fin 4, gIdx i = a := by
        intro a ha
        have ha_tet : a ∈ tetFinset t₀ := by rw [← hF4_eq, hF4_verts]; exact ha
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at ha_tet
        rcases ha_tet with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      obtain ⟨i₀, hi₀⟩ := hMemT0 a₀ (by simp)
      obtain ⟨i₁, hi₁⟩ := hMemT0 a₁ (by simp)
      obtain ⟨i₂, hi₂⟩ := hMemT0 a₂ (by simp)
      obtain ⟨i₃, hi₃⟩ := hMemT0 a₃ (by simp)
      let P4 : Fin 4 → R3 := fun i => K₀.pos (gIdx i)
      have hDetNe0 : det3Vec (K₀.pos a₁ - K₀.pos a₀) (K₀.pos a₂ - K₀.pos a₀)
          (K₀.pos a₃ - K₀.pos a₀) ≠ 0 := by
        rw [← hi₀, ← hi₁, ← hi₂, ← hi₃]
        have hSq := hPermDetSq P4 i₀ i₁ i₂ i₃
          (fun h => ha01 (by rw [← hi₀, ← hi₁, h]))
          (fun h => ha02 (by rw [← hi₀, ← hi₂, h]))
          (fun h => ha03 (by rw [← hi₀, ← hi₃, h]))
          (fun h => ha12 (by rw [← hi₁, ← hi₂, h]))
          (fun h => ha13 (by rw [← hi₁, ← hi₃, h]))
          (fun h => ha23 (by rw [← hi₂, ← hi₃, h]))
        have hPos0 : 0 < det4Pts (P4 0) (P4 1) (P4 2) (P4 3) := hDet t₀ ht₀
        intro hZero
        change det4Pts (P4 i₀) (P4 i₁) (P4 i₂) (P4 i₃) = 0 at hZero
        rw [hZero] at hSq
        nlinarith

      have hb0 : K₀.geomMap (simpBarycenter K₀.n F.1) = K₀.pos a₀ := by
        rw [hGeomBary, ha₀]; simp
      have hb1 : K₀.geomMap (simpBarycenter K₀.n F.2.1) =
          (1 / 2 : ℝ) • K₀.pos a₀ + (1 / 2 : ℝ) • K₀.pos a₁ := by
        rw [hGeomBary, hF2_eq]
        rw [Finset.card_insert_of_notMem (by simp [ha01]), Finset.card_singleton,
            Finset.sum_insert (by simp [ha01]), Finset.sum_singleton]
        ext j; simp only [hAddR3, hSmulR3, Nat.cast_add, Nat.cast_one]; ring
      have hb2 : K₀.geomMap (simpBarycenter K₀.n F.2.2.1) =
          (1 / 3 : ℝ) • K₀.pos a₀ + (1 / 3 : ℝ) • K₀.pos a₁ + (1 / 3 : ℝ) • K₀.pos a₂ := by
        rw [hGeomBary, hF3_eq]
        rw [Finset.card_insert_of_notMem (by simp [ha01, ha02]),
            Finset.card_insert_of_notMem (by simp [ha12]), Finset.card_singleton,
            Finset.sum_insert (by simp [ha01, ha02]),
            Finset.sum_insert (by simp [ha12]), Finset.sum_singleton]
        ext j; simp only [hAddR3, hSmulR3, Nat.cast_add, Nat.cast_one]; ring
      have hb3 : K₀.geomMap (simpBarycenter K₀.n F.2.2.2) =
          (1 / 4 : ℝ) • K₀.pos a₀ + (1 / 4 : ℝ) • K₀.pos a₁ +
            (1 / 4 : ℝ) • K₀.pos a₂ + (1 / 4 : ℝ) • K₀.pos a₃ := by
        rw [hGeomBary, hF4_verts]
        rw [Finset.card_insert_of_notMem (by simp [ha01, ha02, ha03]),
            Finset.card_insert_of_notMem (by simp [ha12, ha13]),
            Finset.card_insert_of_notMem (by simp [ha23]), Finset.card_singleton,
            Finset.sum_insert (by simp [ha01, ha02, ha03]),
            Finset.sum_insert (by simp [ha12, ha13]),
            Finset.sum_insert (by simp [ha23]), Finset.sum_singleton]
        ext j; simp only [hAddR3, hSmulR3, Nat.cast_add, Nat.cast_one]; ring

      have hSymmApp : ∀ (s : Finset (Fin K₀.n)) (hs : s ∈ S_all),
          (S_all.equivFin.symm (S_all.equivFin ⟨s, hs⟩)).1 = s := by
        intro s hs; rw [Equiv.symm_apply_apply]
      have hTetSet4 : tetFinset (v₀, v₁, v₂, v₃) = flagVerts F := by
        ext u
        dsimp only [tetFinset, flagVerts]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · left; exact hSymmApp F.1 h0
          · right; left; exact hSymmApp F.2.1 h1
          · right; right; left; exact hSymmApp F.2.2.1 h2
          · right; right; right; exact hSymmApp F.2.2.2 h3
        · have hu_eq : eV (eV.symm u) = u := eV.apply_symm_apply u
          rintro (h | h | h | h)
          · left; rw [← hu_eq]; congr 1; exact Subtype.ext h
          · right; left; rw [← hu_eq]; congr 1; exact Subtype.ext h
          · right; right; left; rw [← hu_eq]; congr 1; exact Subtype.ext h
          · right; right; right; rw [← hu_eq]; congr 1; exact Subtype.ext h
      have hHullVert : ∀ u ∈ flagVerts F,
          K₁.pos u ∈ convexHull ℝ
            ({K₀.pos t₀.1, K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2} : Set R3) := by
        intro u hu
        have hu_in : σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) :=
          (Finset.mem_filter.mp hu).2
        have hne_u : (σ u).Nonempty := ((hSimpIff (σ u)).mp (hσ_mem u)).1
        have hsub_u : σ u ⊆ tetFinset t₀ := by
          rw [← hF4_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with h | h | h | h
          · rw [h]; exact Finset.Subset.trans hIsF.2.2.2.2.1
              (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2)
          · rw [h]; exact Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2
          · rw [h]; exact hIsF.2.2.2.2.2.2
          · rw [h]
        rw [hσ_pos u, hGeomBary]
        have hcard_pos : (0 : ℝ) < ((σ u).card : ℝ) := Nat.cast_pos.mpr hne_u.card_pos
        refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
        · intro i _; exact div_nonneg zero_le_one (le_of_lt hcard_pos)
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hcard_pos)]
        · intro i hi
          apply subset_convexHull ℝ
          have hi_tet := hsub_u hi
          simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hi_tet
          rcases hi_tet with rfl | rfl | rfl | rfl <;> simp

      have hpv0 : K₁.pos v₀ = K₀.pos a₀ := by
        rw [hσ_pos, show σ v₀ = F.1 from hSymmApp F.1 h0, hb0]
      have hpv1 : K₁.pos v₁ = (1 / 2 : ℝ) • K₀.pos a₀ + (1 / 2 : ℝ) • K₀.pos a₁ := by
        rw [hσ_pos, show σ v₁ = F.2.1 from hSymmApp F.2.1 h1, hb1]
      have hpv2 : K₁.pos v₂ =
          (1 / 3 : ℝ) • K₀.pos a₀ + (1 / 3 : ℝ) • K₀.pos a₁ + (1 / 3 : ℝ) • K₀.pos a₂ := by
        rw [hσ_pos, show σ v₂ = F.2.2.1 from hSymmApp F.2.2.1 h2, hb2]
      have hpv3 : K₁.pos v₃ = (1 / 4 : ℝ) • K₀.pos a₀ + (1 / 4 : ℝ) • K₀.pos a₁ +
          (1 / 4 : ℝ) • K₀.pos a₂ + (1 / 4 : ℝ) • K₀.pos a₃ := by
        rw [hσ_pos, show σ v₃ = F.2.2.2 from hSymmApp F.2.2.2 h3, hb3]
      have hRawEq : det3Vec (K₁.pos v₁ - K₁.pos v₀) (K₁.pos v₂ - K₁.pos v₀)
          (K₁.pos v₃ - K₁.pos v₀) =
          (1 / 24 : ℝ) * det3Vec (K₀.pos a₁ - K₀.pos a₀)
            (K₀.pos a₂ - K₀.pos a₀) (K₀.pos a₃ - K₀.pos a₀) := by
        rw [hpv0, hpv1, hpv2, hpv3]
        exact hBaryDet24 _ _ _ _
      have hRawNe : det3Vec (K₁.pos v₁ - K₁.pos v₀) (K₁.pos v₂ - K₁.pos v₀)
          (K₁.pos v₃ - K₁.pos v₀) ≠ 0 := by
        rw [hRawEq]; exact mul_ne_zero (by norm_num) hDetNe0
      by_cases hpos : 0 < det3Vec (K₁.pos v₁ - K₁.pos v₀) (K₁.pos v₂ - K₁.pos v₀)
          (K₁.pos v₃ - K₁.pos v₀)
      · have ht1 : t₁ = (v₀, v₁, v₂, v₃) := by
          dsimp only [t₁]
          simp only [@decide_eq_true _ (Classical.propDecidable _) hpos, ↓reduceIte]
        rw [ht1]
        exact ⟨hTetSet4, hpos, t₀, ht₀, fun u hu => hHullVert u (hTetSet4 ▸ hu)⟩
      · have ht1 : t₁ = (v₀, v₂, v₁, v₃) := by
          dsimp only [t₁]
          simp only [@decide_eq_false _ (Classical.propDecidable _) hpos, Bool.false_eq_true, ↓reduceIte]
        rw [ht1]
        have htf_swap : tetFinset (v₀, v₂, v₁, v₃) = tetFinset (v₀, v₁, v₂, v₃) := by
          ext z; simp [tetFinset]; tauto
        have htf : tetFinset (v₀, v₂, v₁, v₃) = flagVerts F := htf_swap.trans hTetSet4
        have hRawLt : det3Vec (K₁.pos v₁ - K₁.pos v₀) (K₁.pos v₂ - K₁.pos v₀)
            (K₁.pos v₃ - K₁.pos v₀) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hRawNe
        refine ⟨htf, ?_, t₀, ht₀, fun u hu => hHullVert u (htf ▸ hu)⟩
        dsimp only [tetDet]
        rw [hDetSwap]
        linarith

    have hTetsMapEq : ∃ mkTetFn : {F // F ∈ allFlags} →
          Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
        K₁.tets = allFlags.attach.toList.map mkTetFn ∧
        ∀ x : {F // F ∈ allFlags},
          tetFinset (mkTetFn x) = flagVerts x.1 ∧
          0 < tetDet (K₁.pos (mkTetFn x).1, K₁.pos (mkTetFn x).2.1,
                      K₁.pos (mkTetFn x).2.2.1, K₁.pos (mkTetFn x).2.2.2) ∧
          ∃ t₀ ∈ K₀.tets, ∀ u ∈ tetFinset (mkTetFn x),
            K₁.pos u ∈ convexHull ℝ
              ({K₀.pos t₀.1, K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2} : Set R3) := by
      refine ⟨_, rfl, ?_⟩
      rintro ⟨F, hF⟩
      obtain ⟨hIsF, hF4⟩ := (hFlagsIff F).mp hF
      obtain ⟨_, t₀, ht₀, hsub4⟩ := (hSimpIff F.2.2.2).mp hF4
      have hm1 : F.1 ∈ S_all := (hSimpIff F.1).mpr ⟨Finset.card_pos.mp (by linarith [hIsF.1]),
        t₀, ht₀, Finset.Subset.trans hIsF.2.2.2.2.1
          (Finset.Subset.trans hIsF.2.2.2.2.2.1 (Finset.Subset.trans hIsF.2.2.2.2.2.2 hsub4))⟩
      have hm2 : F.2.1 ∈ S_all := (hSimpIff F.2.1).mpr ⟨Finset.card_pos.mp (by linarith [hIsF.2.1]),
        t₀, ht₀, Finset.Subset.trans hIsF.2.2.2.2.2.1 (Finset.Subset.trans hIsF.2.2.2.2.2.2 hsub4)⟩
      have hm3 : F.2.2.1 ∈ S_all := (hSimpIff F.2.2.1).mpr ⟨Finset.card_pos.mp (by linarith [hIsF.2.2.1]),
        t₀, ht₀, Finset.Subset.trans hIsF.2.2.2.2.2.2 hsub4⟩
      exact hFlagGeom F hF hm1 hm2 hm3 hF4

    obtain ⟨mkTetFn, hTetsEq, hMkProps⟩ := hTetsMapEq

    have hCompleteChain : ∀ (s₄ : Finset (Fin K₀.n)), s₄ ∈ combManSimps K₀ → s₄.card = 4 →
        ∀ (X : Finset (Fin K₁.n)),
          (∀ u ∈ X, σ u ⊆ s₄) →
          (∀ u ∈ X, ∀ w ∈ X, σ u ⊆ σ w ∨ σ w ⊆ σ u) →
          ∃ F ∈ allFlags, F.2.2.2 = s₄ ∧ X ⊆ flagVerts F := by
      intro s₄ hs₄ hc4 X hXsub hXchain
      obtain ⟨s₁, s₂, s₃, hc1, hc2, hc3, h12, h23, h34, hmem⟩ :=
        chain4_complete s₄ hc4 (X.image σ)
          (fun c hc => by
            rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
            exact ⟨((hSimpIff (σ u)).mp (hσ_mem u)).1, hXsub u hu⟩)
          (fun c₁ hc₁ c₂ hc₂ => by
            rcases Finset.mem_image.mp hc₁ with ⟨u₁, hu₁, rfl⟩
            rcases Finset.mem_image.mp hc₂ with ⟨u₂, hu₂, rfl⟩
            exact hXchain u₁ hu₁ u₂ hu₂)
      have hF_in : (s₁, s₂, s₃, s₄) ∈ allFlags :=
        (hFlagsIff _).mpr ⟨⟨hc1, hc2, hc3, hc4, h12, h23, h34⟩, hs₄⟩
      refine ⟨(s₁, s₂, s₃, s₄), hF_in, rfl, fun u hu => ?_⟩
      simp only [flagVerts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact hmem (σ u) (Finset.mem_image_of_mem σ hu)

    have hK1_ne : K₁.tets ≠ [] := by
      obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K₀.tets hNe
      obtain ⟨hs₄, hc4⟩ := (hSimp4Iff (tetFinset t₀)).mpr ⟨t₀, ht₀, rfl⟩
      obtain ⟨F, hF, _, _⟩ := hCompleteChain (tetFinset t₀) hs₄ hc4 ∅ (by simp) (by simp)
      rw [hTetsEq]
      intro hEmpty
      have hmem : mkTetFn ⟨F, hF⟩ ∈ allFlags.attach.toList.map mkTetFn :=
        List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ ⟨F, hF⟩))
      rw [hEmpty] at hmem
      exact List.not_mem_nil hmem

    have hK1_mapEq : K₁.tets.map tetFinset =
        allFlags.attach.toList.map (fun x => flagVerts x.1) := by
      rw [hTetsEq, List.map_map]
      exact List.map_congr_left (fun x _ => (hMkProps x).1)

    have hK1_nodup : (K₁.tets.map tetFinset).Nodup := by
      rw [hK1_mapEq]
      refine (Finset.nodup_toList _).map ?_
      intro x₁ x₂ hEq
      exact Subtype.ext (hFlagVertsInj x₁.1 x₁.2 x₂.1 x₂.2 hEq)

    have hS4_iff : ∀ S₄ : Finset (Fin K₁.n),
        (∃ t₁ ∈ K₁.tets, tetFinset t₁ = S₄) ↔ ∃ F ∈ allFlags, S₄ = flagVerts F := by
      intro S₄; rw [hTetsEq]
      constructor
      · rintro ⟨t₁, hmem, hEqS⟩
        rcases List.mem_map.mp hmem with ⟨⟨F, hF⟩, _, rfl⟩
        exact ⟨F, hF, hEqS.symm.trans (hMkProps ⟨F, hF⟩).1⟩
      · rintro ⟨F, hF, rfl⟩
        refine ⟨mkTetFn ⟨F, hF⟩,
          List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ ⟨F, hF⟩)),
          (hMkProps ⟨F, hF⟩).1⟩

    have hSimp1_iff : ∀ X : Finset (Fin K₁.n),
        K₁.isSimplexOf X ↔ (X.Nonempty ∧ ∀ u ∈ X, ∀ w ∈ X, σ u ⊆ σ w ∨ σ w ⊆ σ u) := by
      intro X
      constructor
      · rintro ⟨hXne, t₁, ht₁, hXsub⟩
        obtain ⟨F, hF, hEqV⟩ := (hS4_iff (tetFinset t₁)).mp ⟨t₁, ht₁, rfl⟩
        obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
        refine ⟨hXne, fun u hu w hw => ?_⟩
        have huF : σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
          have hm : u ∈ flagVerts F := hEqV ▸ hXsub hu
          exact (Finset.mem_filter.mp hm).2
        have hwF : σ w ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
          have hm : w ∈ flagVerts F := hEqV ▸ hXsub hw
          exact (Finset.mem_filter.mp hm).2
        have h12 := hIsF.2.2.2.2.1
        have h23 := hIsF.2.2.2.2.2.1
        have h34 := hIsF.2.2.2.2.2.2
        have h13 := Finset.Subset.trans h12 h23
        have h14 := Finset.Subset.trans h13 h34
        have h24 := Finset.Subset.trans h23 h34
        simp only [Finset.mem_insert, Finset.mem_singleton] at huF hwF
        rcases huF with hu | hu | hu | hu <;> rcases hwF with hw | hw | hw | hw <;> rw [hu, hw]
        all_goals first | exact Or.inl Finset.Subset.rfl | exact Or.inl ‹_› | exact Or.inr ‹_›
      · rintro ⟨hXne, hXchain⟩
        obtain ⟨u_max, hu_max, hmax⟩ := Finset.exists_max_image X (fun u => (σ u).card) hXne
        obtain ⟨_, t₀, ht₀, hsub_t₀⟩ := (hSimpIff (σ u_max)).mp (hσ_mem u_max)
        obtain ⟨hs₄, hc4⟩ := (hSimp4Iff (tetFinset t₀)).mpr ⟨t₀, ht₀, rfl⟩
        obtain ⟨F, hF, _, hXF⟩ := hCompleteChain (tetFinset t₀) hs₄ hc4 X
          (fun u hu => Finset.Subset.trans
            (chain_le_imp_subset (hXchain u hu u_max hu_max) (hmax u hu)) hsub_t₀)
          hXchain
        obtain ⟨t₁, ht₁, hEqT⟩ := (hS4_iff (flagVerts F)).mpr ⟨F, hF, rfl⟩
        exact ⟨hXne, t₁, ht₁, hEqT.symm ▸ hXF⟩

    have hVertNonIso : ∀ v : Fin K₁.n, ∃ t₁ ∈ K₁.tets, v ∈ tetFinset t₁ := by
      intro v
      obtain ⟨_, t₁, ht₁, hsub⟩ := (hSimp1_iff {v}).mpr ⟨Finset.singleton_nonempty v, by simp⟩
      exact ⟨t₁, ht₁, hsub (Finset.mem_singleton_self v)⟩

    have hDetAndHull : ∀ t₁ ∈ K₁.tets,
        0 < tetDet (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2) ∧
        ∃ t₀ ∈ K₀.tets, ∀ u ∈ tetFinset t₁,
          K₁.pos u ∈ convexHull ℝ
            ({K₀.pos t₀.1, K₀.pos t₀.2.1, K₀.pos t₀.2.2.1, K₀.pos t₀.2.2.2} : Set R3) := by
      intro t₁ ht₁
      rw [hTetsEq] at ht₁
      rcases List.mem_map.mp ht₁ with ⟨x, _, rfl⟩
      exact ⟨(hMkProps x).2.1, (hMkProps x).2.2⟩

    have hFilterCount : ∀ X : Finset (Fin K₁.n),
        (K₁.tets.filter (fun t₁ => decide (X ⊆ tetFinset t₁))).length =
          (allFlags.filter (fun F => X ⊆ flagVerts F)).card := by
      intro X
      let L := (K₁.tets.map tetFinset).filter (fun S₄ => decide (X ⊆ S₄))
      have hLen : (K₁.tets.filter (fun t₁ => decide (X ⊆ tetFinset t₁))).length = L.length := by
        dsimp [L]; rw [List.filter_map, Function.comp_def, List.length_map]
      have hLNodup : L.Nodup := hK1_nodup.filter _
      rw [hLen, ← List.toFinset_card_of_nodup hLNodup]
      have hSetEq : L.toFinset = (allFlags.filter (fun F => X ⊆ flagVerts F)).image flagVerts := by
        ext S₄
        simp only [L, List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_iff,
          Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨⟨t₁, ht₁, rfl⟩, hX⟩
          obtain ⟨F, hF, hEq⟩ := (hS4_iff (tetFinset t₁)).mp ⟨t₁, ht₁, rfl⟩
          exact ⟨F, ⟨hF, hEq ▸ hX⟩, hEq.symm⟩
        · rintro ⟨F, ⟨hF, hX⟩, rfl⟩
          obtain ⟨t₁, ht₁, hEq⟩ := (hS4_iff (flagVerts F)).mpr ⟨F, hF, rfl⟩
          exact ⟨⟨t₁, ht₁, hEq⟩, hX⟩
      rw [hSetEq, Finset.card_image_of_injOn]
      intro F₁ hF₁ F₂ hF₂ hEq
      exact hFlagVertsInj F₁ (Finset.mem_filter.mp hF₁).1 F₂ (Finset.mem_filter.mp hF₂).1 hEq

    have hOldBdry : ∀ f : Finset (Fin K₁.n), f ∈ K₁.oldBdry ↔ K₁.isBdryFace f := fun f => by
      let pBdry : Finset (Fin K₁.n) → Prop := fun g =>
        @decide (K₁.isBdryFace g) (Classical.propDecidable _) = true
      have hMem : f ∈ ((Finset.univ : Finset (Finset (Fin K₁.n))).filter pBdry).toList ↔ pBdry f := by
        rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨Finset.mem_univ f, h⟩⟩
      exact hMem.trans ⟨@of_decide_eq_true _ (Classical.propDecidable _),
                        @decide_eq_true _ (Classical.propDecidable _)⟩

    exact ⟨hCard4, hSimpIff, hCount4, σ, allFlags, flagVerts,
      hσ_mem, hσ_inj, hσ_surj, hσ_pos, hFlagsIff, fun _ => rfl,
      hFlagVertsProps, hK1_ne, hK1_nodup, hVertNonIso, hDetAndHull,
      hS4_iff, hSimp1_iff, hFilterCount, hOldBdry⟩

  have pillar2_carrier_bdry : ∀ (K₁ : CombMan3)
      (σ : Fin K₁.n → Finset (Fin K₀.n))
      (allFlags : Finset (Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                          Finset (Fin K₀.n) × Finset (Fin K₀.n)))
      (flagVerts : (Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                    Finset (Fin K₀.n) × Finset (Fin K₀.n)) → Finset (Fin K₁.n)),
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4) →
      (∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s) →
      (∀ C : Finset (Fin K₀.n),
        ((combManSimps K₀).filter (fun s₄ => s₄.card = 4 ∧ C ⊆ s₄)).card =
          (K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀))).length) →
      (∀ u : Fin K₁.n, σ u ∈ combManSimps K₀) →
      Function.Injective σ →
      (∀ s ∈ combManSimps K₀, ∃ u : Fin K₁.n, σ u = s) →
      (∀ u : Fin K₁.n, K₁.pos u = K₀.geomMap (simpBarycenter K₀.n (σ u))) →
      (∀ F, F ∈ allFlags ↔ (IsCombFlag4 F ∧ F.2.2.2 ∈ combManSimps K₀)) →
      (∀ F, flagVerts F = Finset.univ.filter (fun u : Fin K₁.n =>
        σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (Finset (Fin K₀.n))))) →
      (∀ F ∈ allFlags, (flagVerts F).card = 4 ∧
        (flagVerts F).image σ = {F.1, F.2.1, F.2.2.1, F.2.2.2}) →
      (∀ S₄ : Finset (Fin K₁.n),
        (∃ t₁ ∈ K₁.tets, tetFinset t₁ = S₄) ↔ ∃ F ∈ allFlags, S₄ = flagVerts F) →
      (∀ X : Finset (Fin K₁.n),
        K₁.isSimplexOf X ↔ (X.Nonempty ∧ ∀ u ∈ X, ∀ w ∈ X, σ u ⊆ σ w ∨ σ w ⊆ σ u)) →
      (∀ X : Finset (Fin K₁.n),
        (K₁.tets.filter (fun t₁ => decide (X ⊆ tetFinset t₁))).length =
          (allFlags.filter (fun F => X ⊆ flagVerts F)).card) →
      (∀ f : Finset (Fin K₁.n), f ∈ K₁.oldBdry ↔ K₁.isBdryFace f) →
      Set.InjOn K₁.geomMap K₁.carrier ∧
      (∀ v : Fin K₁.n, Set.InjOn K₁.geomMap (K₁.closedStar v)) ∧
      K₁.geomMap '' K₁.carrier = M ∧
      Set.MapsTo K₁.geomMap K₁.carrier M ∧
      (∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t₁ => decide (f ⊆ tetFinset t₁))).length = 1 ∨
        (K₁.tets.filter (fun t₁ => decide (f ⊆ tetFinset t₁))).length = 2) ∧
      K₁.geomMap '' K₁.bdryCarrier = M \ interior M ∧
      (∀ f ∈ K₁.oldBdry, K₁.isBdryFace f ∧
        K₁.geomMap '' (simplexCarrier K₁.n f) ⊆ M \ interior M) ∧
      (∀ v : Fin K₁.n,
        (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) ↔
          (∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ σ v ⊆ C)) ∧
      (∀ e : Finset (Fin K₁.n), ∀ u₁ u₂ : Fin K₁.n,
        e = {u₁, u₂} → K₁.isSimplexOf e → (σ u₁).card < (σ u₂).card →
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) ↔
          (∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ σ u₂ ⊆ C))) := by
    have hDeg3 := hLoc.2.2.2.2.2.1
    clear hLoc pillar1_spec toolkit_T1 toolkit_T2 toolkit_T3 toolkit_T4
      quad_sdiff_helpers sdiff_list_nodup card_flags12_in_3 pair_disj_inj rtg_symm rtg_three rtg_two list_filter_mem_card
    intro K₁ σ allFlags flagVerts hCard4_K0 hSimp0 hCount4 hσ_mem hσ_inj hσ_surj hσ_pos
      hFlagsIff hFlagVertsDef hFlagVertsProps hS4_iff hSimp1_iff hFilterCount hOldBdry
    have hSimp0_down : ∀ s ∈ combManSimps K₀, ∀ s' : Finset (Fin K₀.n),
        s'.Nonempty → s' ⊆ s → s' ∈ combManSimps K₀ := by
      intro s hs s' hs' hsub
      obtain ⟨_, t₀, ht₀, hst⟩ := (hSimp0 s).mp hs
      exact (hSimp0 s').mpr ⟨hs', t₀, ht₀, Finset.Subset.trans hsub hst⟩

    have hBaryNonneg : ∀ (s : Finset (Fin K₀.n)) (i : Fin K₀.n),
        0 ≤ simpBarycenter K₀.n s i := by
      intro s i; dsimp [simpBarycenter]; split_ifs
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · exact le_rfl

    have hBaryPos : ∀ (s : Finset (Fin K₀.n)), s.Nonempty → ∀ i : Fin K₀.n,
        0 < simpBarycenter K₀.n s i ↔ i ∈ s := by
      intro s hs i
      have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      dsimp [simpBarycenter]
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => div_pos zero_lt_one hc⟩
      · exact ⟨fun h => False.elim ((lt_irrefl (0 : ℝ)) h), fun h => False.elim (hi h)⟩

    have hBarySum : ∀ (s : Finset (Fin K₀.n)), s.Nonempty →
        ∑ i : Fin K₀.n, simpBarycenter K₀.n s i = 1 := by
      intro s hs
      have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      dsimp [simpBarycenter]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hc)]

    let ι_sd : (Fin K₁.n → ℝ) → (Fin K₀.n → ℝ) :=
      fun w i => ∑ u : Fin K₁.n, w u * simpBarycenter K₀.n (σ u) i

    have hGeomFactor : ∀ w : Fin K₁.n → ℝ, K₀.geomMap (ι_sd w) = K₁.geomMap w := by
      intro w
      dsimp [CombMan3.geomMap, ι_sd]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [hσ_pos u]
      dsimp [CombMan3.geomMap]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_smul _ _ _)

    have hSumFactor : ∀ w : Fin K₁.n → ℝ, ∑ i : Fin K₀.n, ι_sd w i = ∑ u : Fin K₁.n, w u := by
      intro w
      dsimp [ι_sd]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.mul_sum, hBarySum (σ u) ((hSimp0 (σ u)).mp (hσ_mem u)).1, mul_one]

    have hMapsSimp : ∀ (X : Finset (Fin K₁.n)) (s₀ : Finset (Fin K₀.n)),
        (∀ u ∈ X, σ u ⊆ s₀) →
        Set.MapsTo ι_sd (simplexCarrier K₁.n X) (simplexCarrier K₀.n s₀) := by
      intro X s₀ hsub w hw
      refine ⟨fun i => Finset.sum_nonneg (fun u _ => mul_nonneg (hw.1 u) (hBaryNonneg (σ u) i)),
        by rw [hSumFactor, hw.2.1], fun i hi => ?_⟩
      dsimp [ι_sd]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hu : u ∈ X
      · have his : i ∉ σ u := fun h => hi (hsub u hu h)
        simp [simpBarycenter, his]
      · simp [hw.2.2 u hu]

    have hMapsCarrier : Set.MapsTo ι_sd K₁.carrier K₀.carrier := by
      rintro w ⟨t₁, ht₁, hw⟩
      obtain ⟨F, hF, hEqV⟩ := (hS4_iff (tetFinset t₁)).mp ⟨t₁, ht₁, rfl⟩
      obtain ⟨hIsF, hF4⟩ := (hFlagsIff F).mp hF
      obtain ⟨_, t₀, ht₀, hsub_t₀⟩ := (hSimp0 F.2.2.2).mp hF4
      refine ⟨t₀, ht₀, hMapsSimp (tetFinset t₁) (tetFinset t₀) ?_ hw⟩
      intro u hu
      have huF : σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) := by
        have hm := hEqV ▸ hu
        rw [hFlagVertsDef] at hm
        exact (Finset.mem_filter.mp hm).2
      refine Finset.Subset.trans ?_ hsub_t₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at huF
      rcases huF with h | h | h | h <;> rw [h]
      · exact Finset.Subset.trans hIsF.2.2.2.2.1
          (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2)
      · exact Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2
      · exact hIsF.2.2.2.2.2.2

    let supp₁ (w : Fin K₁.n → ℝ) : Finset (Fin K₁.n) :=
      @Finset.filter _ (fun u : Fin K₁.n => 0 < w u) (Classical.decPred _) Finset.univ
    let supp₀ (z : Fin K₀.n → ℝ) : Finset (Fin K₀.n) :=
      @Finset.filter _ (fun i : Fin K₀.n => 0 < z i) (Classical.decPred _) Finset.univ
    let IsChainSupp (w : Fin K₁.n → ℝ) : Prop :=
      (∀ u : Fin K₁.n, 0 ≤ w u) ∧
      (∀ u v : Fin K₁.n, 0 < w u → 0 < w v → σ u ⊆ σ v ∨ σ v ⊆ σ u)

    have hSupp1_mem : ∀ (w : Fin K₁.n → ℝ) (u : Fin K₁.n), u ∈ supp₁ w ↔ 0 < w u := by
      intro w u; dsimp [supp₁]
      rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ u]
      exact ⟨And.right, fun h => ⟨Finset.mem_univ u, h⟩⟩

    have hSupp0_mem : ∀ (z : Fin K₀.n → ℝ) (i : Fin K₀.n), i ∈ supp₀ z ↔ 0 < z i := by
      intro z i; dsimp [supp₀]
      rw [@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ i]
      exact ⟨And.right, fun h => ⟨Finset.mem_univ i, h⟩⟩

    have hSuppPush : ∀ w : Fin K₁.n → ℝ, (∀ u, 0 ≤ w u) →
        supp₀ (ι_sd w) = (supp₁ w).biUnion σ := by
      intro w hw
      ext i
      rw [hSupp0_mem, Finset.mem_biUnion]
      simp_rw [hSupp1_mem]
      constructor
      · intro hpos
        by_contra hnone
        simp only [not_exists, not_and] at hnone
        have hzero : ι_sd w i = 0 := by
          dsimp [ι_sd]
          refine Finset.sum_eq_zero (fun u _ => ?_)
          by_cases hwu : 0 < w u
          · have his : i ∉ σ u := hnone u hwu
            simp [simpBarycenter, his]
          · have h0 : w u = 0 := le_antisymm (not_lt.mp hwu) (hw u)
            simp [h0]
        linarith
      · rintro ⟨u₀, hu₀, hi_u⟩
        have hb_pos : 0 < simpBarycenter K₀.n (σ u₀) i :=
          (hBaryPos (σ u₀) ((hSimp0 (σ u₀)).mp (hσ_mem u₀)).1 i).mpr hi_u
        have hterm : 0 < w u₀ * simpBarycenter K₀.n (σ u₀) i := mul_pos hu₀ hb_pos
        have hle : w u₀ * simpBarycenter K₀.n (σ u₀) i ≤ ι_sd w i :=
          Finset.single_le_sum (fun u _ => mul_nonneg (hw u) (hBaryNonneg (σ u) i))
            (Finset.mem_univ u₀)
        linarith

    have hTopEval : ∀ w : Fin K₁.n → ℝ, IsChainSupp w → (supp₁ w).Nonempty →
        ∃ u_max ∈ supp₁ w,
          (supp₁ w).biUnion σ = σ u_max ∧
          ∃ i ∈ σ u_max, ι_sd w i = w u_max * ((1 : ℝ) / ((σ u_max).card : ℝ)) := by
      intro w hw hne
      obtain ⟨u_max, hu_max, hmax⟩ := Finset.exists_max_image (supp₁ w) (fun u => (σ u).card) hne
      have hSubMax : ∀ u ∈ supp₁ w, σ u ⊆ σ u_max := fun u hu =>
        chain_le_imp_subset (hw.2 u u_max ((hSupp1_mem w u).mp hu) ((hSupp1_mem w u_max).mp hu_max))
          (hmax u hu)
      have hBiEq : (supp₁ w).biUnion σ = σ u_max := by
        ext i; rw [Finset.mem_biUnion]
        exact ⟨fun ⟨u, hu, hi⟩ => hSubMax u hu hi, fun hi => ⟨u_max, hu_max, hi⟩⟩
      have hExPt : ∃ i ∈ σ u_max, ∀ u ∈ (supp₁ w).erase u_max, i ∉ σ u := by
        by_cases hEr : ((supp₁ w).erase u_max).Nonempty
        · obtain ⟨v_max, hv_max, hv_le⟩ :=
            Finset.exists_max_image ((supp₁ w).erase u_max) (fun u => (σ u).card) hEr
          rcases Finset.mem_erase.mp hv_max with ⟨hv_ne, hv_supp⟩
          have hSubV : ∀ u ∈ (supp₁ w).erase u_max, σ u ⊆ σ v_max := fun u hu =>
            chain_le_imp_subset (hw.2 u v_max
              ((hSupp1_mem w u).mp (Finset.mem_erase.mp hu).2)
              ((hSupp1_mem w v_max).mp hv_supp)) (hv_le u hu)
          have hNotSub : ¬ (σ u_max ⊆ σ v_max) := fun hcontra =>
            hv_ne (hσ_inj (Finset.Subset.antisymm (hSubMax v_max hv_supp) hcontra))
          obtain ⟨i, hi_u, hi_not_v⟩ := Finset.not_subset.mp hNotSub
          exact ⟨i, hi_u, fun u hu hiu => hi_not_v (hSubV u hu hiu)⟩
        · obtain ⟨i, hi⟩ := ((hSimp0 (σ u_max)).mp (hσ_mem u_max)).1
          exact ⟨i, hi, fun u hu _ => hEr ⟨u, hu⟩⟩
      obtain ⟨i, hi_u, hi_not⟩ := hExPt
      refine ⟨u_max, hu_max, hBiEq, i, hi_u, ?_⟩
      dsimp [ι_sd]
      rw [Finset.sum_eq_single u_max]
      · simp [simpBarycenter, hi_u]
      · intro u _ hne_u
        by_cases hwu : 0 < w u
        · have his : i ∉ σ u := hi_not u (Finset.mem_erase.mpr ⟨hne_u, (hSupp1_mem w u).mpr hwu⟩)
          simp [simpBarycenter, his]
        · have h0 : w u = 0 := le_antisymm (not_lt.mp hwu) (hw.1 u)
          simp [h0]
      · intro hcontra; exact False.elim (hcontra (Finset.mem_univ u_max))

    have hChainInj : ∀ k : ℕ, ∀ w₁ w₂ : Fin K₁.n → ℝ,
        (supp₁ w₁).card = k → IsChainSupp w₁ → IsChainSupp w₂ → ι_sd w₁ = ι_sd w₂ → w₁ = w₂ := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro w₁ w₂ hk hw₁ hw₂ hEq
        by_cases hne1 : (supp₁ w₁).Nonempty
        · obtain ⟨u₁, hu₁, hBi1, i₁, hi₁, hEval1⟩ := hTopEval w₁ hw₁ hne1
          have hBi2_eq : (supp₁ w₂).biUnion σ = σ u₁ := by
            rw [← hSuppPush w₂ hw₂.1, ← hEq, hSuppPush w₁ hw₁.1, hBi1]
          have hne2 : (supp₁ w₂).Nonempty := by
            obtain ⟨x, hx⟩ := ((hSimp0 (σ u₁)).mp (hσ_mem u₁)).1
            rw [← hBi2_eq] at hx
            rcases Finset.mem_biUnion.mp hx with ⟨u, hu, _⟩
            exact ⟨u, hu⟩
          obtain ⟨u₂, _, hBi2, i₂, hi₂, hEval2⟩ := hTopEval w₂ hw₂ hne2
          have hu_eq : u₂ = u₁ := hσ_inj (hBi2.symm.trans hBi2_eq)
          subst hu_eq
          have hc_pos : (0 : ℝ) < ((σ u₂).card : ℝ) :=
            Nat.cast_pos.mpr ((hSimp0 (σ u₂)).mp (hσ_mem u₂)).1.card_pos
          have hinv_pos : (0 : ℝ) < (1 : ℝ) / ((σ u₂).card : ℝ) := div_pos zero_lt_one hc_pos
          have hle12 : w₂ u₂ * ((1 : ℝ) / ((σ u₂).card : ℝ)) ≤ ι_sd w₂ i₁ := by
            simpa [ι_sd, simpBarycenter, hi₁] using
              Finset.single_le_sum (fun u _ => mul_nonneg (hw₂.1 u) (hBaryNonneg (σ u) i₁))
                (Finset.mem_univ u₂)
          have hle21 : w₁ u₂ * ((1 : ℝ) / ((σ u₂).card : ℝ)) ≤ ι_sd w₁ i₂ := by
            simpa [ι_sd, simpBarycenter, hi₂] using
              Finset.single_le_sum (fun u _ => mul_nonneg (hw₁.1 u) (hBaryNonneg (σ u) i₂))
                (Finset.mem_univ u₂)
          have hEq_i1 : ι_sd w₁ i₁ = ι_sd w₂ i₁ := congrFun hEq i₁
          have hEq_i2 : ι_sd w₁ i₂ = ι_sd w₂ i₂ := congrFun hEq i₂
          have hw_top : w₁ u₂ = w₂ u₂ := by nlinarith
          let w₁' : Fin K₁.n → ℝ := fun u => if u = u₂ then 0 else w₁ u
          let w₂' : Fin K₁.n → ℝ := fun u => if u = u₂ then 0 else w₂ u
          have hSplitIota : ∀ (w : Fin K₁.n → ℝ) (i : Fin K₀.n),
              ι_sd w i = ι_sd (fun u => if u = u₂ then 0 else w u) i +
                w u₂ * simpBarycenter K₀.n (σ u₂) i := by
            intro w i
            dsimp [ι_sd]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u₂)]
            conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u₂)]
            simp only [↓reduceIte, zero_mul, add_zero]
            congr 1
            refine Finset.sum_congr rfl (fun u hu => ?_)
            simp [(Finset.mem_erase.mp hu).1]
          have hEq' : ι_sd w₁' = ι_sd w₂' := by
            funext i
            have h1 := hSplitIota w₁ i
            have h2 := hSplitIota w₂ i
            have h12 := congrFun hEq i
            rw [hw_top] at h1
            dsimp [w₁', w₂']
            linarith
          have hw₁'_cs : IsChainSupp w₁' := ⟨fun u => by dsimp [w₁']; split_ifs; exacts [le_rfl, hw₁.1 u],
            fun u v hu hv => by
              dsimp [w₁'] at hu hv
              split_ifs at hu with h1; · linarith
              split_ifs at hv with h2; · linarith
              exact hw₁.2 u v hu hv⟩
          have hw₂'_cs : IsChainSupp w₂' := ⟨fun u => by dsimp [w₂']; split_ifs; exacts [le_rfl, hw₂.1 u],
            fun u v hu hv => by
              dsimp [w₂'] at hu hv
              split_ifs at hu with h1; · linarith
              split_ifs at hv with h2; · linarith
              exact hw₂.2 u v hu hv⟩
          have hSuppErase : supp₁ w₁' = (supp₁ w₁).erase u₂ := by
            ext u
            rw [hSupp1_mem, Finset.mem_erase, hSupp1_mem]
            dsimp [w₁']
            split_ifs with h <;> simp [h]
          have hcard_lt : (supp₁ w₁').card < k := by
            rw [hSuppErase, ← hk]
            exact Finset.card_erase_lt_of_mem hu₁
          have hEqW' := ih (supp₁ w₁').card hcard_lt w₁' w₂' rfl hw₁'_cs hw₂'_cs hEq'
          funext u
          by_cases h : u = u₂
          · subst h; exact hw_top
          · have hu' := congrFun hEqW' u
            simpa [w₁', w₂', h] using hu'
        · have hEmp1 : supp₁ w₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
          have hw1_0 : ∀ u, w₁ u = 0 := fun u => by
            by_contra hne0
            have hpos : 0 < w₁ u := lt_of_le_of_ne (hw₁.1 u) (Ne.symm hne0)
            have hm : u ∈ supp₁ w₁ := (hSupp1_mem w₁ u).mpr hpos
            rw [hEmp1] at hm; exact Finset.notMem_empty u hm
          have hBi2 : (supp₁ w₂).biUnion σ = ∅ := by
            rw [← hSuppPush w₂ hw₂.1, ← hEq, hSuppPush w₁ hw₁.1, hEmp1, Finset.biUnion_empty]
          have hw2_0 : ∀ u, w₂ u = 0 := fun u => by
            by_contra hne0
            have hpos : 0 < w₂ u := lt_of_le_of_ne (hw₂.1 u) (Ne.symm hne0)
            obtain ⟨i, hi⟩ := ((hSimp0 (σ u)).mp (hσ_mem u)).1
            have hm : i ∈ (supp₁ w₂).biUnion σ :=
              Finset.mem_biUnion.mpr ⟨u, (hSupp1_mem w₂ u).mpr hpos, hi⟩
            rw [hBi2] at hm; exact Finset.notMem_empty i hm
          funext u; rw [hw1_0 u, hw2_0 u]

    have hCarrierChainSupp : ∀ w ∈ K₁.carrier, IsChainSupp w := by
      rintro w ⟨t₁, ht₁, hw⟩
      refine ⟨hw.1, fun u v hu hv => ?_⟩
      have hu_in : u ∈ tetFinset t₁ := by by_contra h; linarith [hw.2.2 u h]
      have hv_in : v ∈ tetFinset t₁ := by by_contra h; linarith [hw.2.2 v h]
      have hSimpUV : K₁.isSimplexOf ({u, v} : Finset (Fin K₁.n)) :=
        ⟨⟨u, by simp⟩, t₁, ht₁, Finset.insert_subset_iff.mpr ⟨hu_in, Finset.singleton_subset_iff.mpr hv_in⟩⟩
      exact ((hSimp1_iff {u, v}).mp hSimpUV).2 u (by simp) v (by simp)

    have hInjIota : Set.InjOn ι_sd K₁.carrier := fun w₁ hw₁ w₂ hw₂ hEq =>
      hChainInj (supp₁ w₁).card w₁ w₂ rfl (hCarrierChainSupp w₁ hw₁) (hCarrierChainSupp w₂ hw₂) hEq

    have hInjGeom : Set.InjOn K₁.geomMap K₁.carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [← hGeomFactor w₁, ← hGeomFactor w₂] at hEq
      exact hInjIota hw₁ hw₂ (hInj (hMapsCarrier hw₁) (hMapsCarrier hw₂) hEq)

    have hInjStar : ∀ v : Fin K₁.n, Set.InjOn K₁.geomMap (K₁.closedStar v) := by
      intro v; refine hInjGeom.mono ?_; rintro w ⟨t₁, ht₁, _, hw⟩; exact ⟨t₁, ht₁, hw⟩

    have hPeelSurj : ∀ m : ℕ, ∀ s₀ ∈ combManSimps K₀, ∀ z : Fin K₀.n → ℝ,
        (supp₀ z).card = m → (∀ i, 0 ≤ z i) → supp₀ z ⊆ s₀ →
        ∃ w : Fin K₁.n → ℝ,
          IsChainSupp w ∧ (∀ u, 0 < w u → σ u ⊆ supp₀ z) ∧ ι_sd w = z := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro s₀ hs₀ z hm hz_nn hz_sub
        let A := supp₀ z
        by_cases hAne : A.Nonempty
        · have hA_mem : A ∈ combManSimps K₀ := hSimp0_down s₀ hs₀ A hAne hz_sub
          obtain ⟨u_A, hu_A⟩ := hσ_surj A hA_mem
          obtain ⟨i_min, hi_min, hmin⟩ := Finset.exists_min_image A z hAne
          let μ : ℝ := z i_min
          have hμ_pos : 0 < μ := (hSupp0_mem z i_min).mp hi_min
          have hA_cpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
          let cA : ℝ := (A.card : ℝ) * μ
          let z' : Fin K₀.n → ℝ := fun i => z i - cA * simpBarycenter K₀.n A i
          have hbA_eval : ∀ i : Fin K₀.n,
              cA * simpBarycenter K₀.n A i = if i ∈ A then μ else 0 := by
            intro i
            dsimp [cA, simpBarycenter]
            split_ifs
            · field_simp [ne_of_gt hA_cpos]
            · ring
          have hz'_nn : ∀ i : Fin K₀.n, 0 ≤ z' i := by
            intro i; dsimp [z']; rw [hbA_eval i]; split_ifs with hi
            · linarith [hmin i hi]
            · linarith [hz_nn i]
          have hz'_supp_sub : supp₀ z' ⊆ A.erase i_min := by
            intro i hi
            have hpos : 0 < z' i := (hSupp0_mem z' i).mp hi
            dsimp [z'] at hpos; rw [hbA_eval i] at hpos
            by_cases hiA : i ∈ A
            · simp only [hiA, ↓reduceIte] at hpos
              exact Finset.mem_erase.mpr ⟨fun h => by subst h; dsimp [μ] at hpos; linarith, hiA⟩
            · simp only [hiA, ↓reduceIte] at hpos
              have hz_pos : 0 < z i := by linarith
              exact False.elim (hiA ((hSupp0_mem z i).mpr hz_pos))
          have hm' : (supp₀ z').card < m := by
            calc (supp₀ z').card ≤ (A.erase i_min).card := Finset.card_le_card hz'_supp_sub
              _ < A.card := Finset.card_erase_lt_of_mem hi_min
              _ = m := hm
          obtain ⟨w', hw'_cs, hw'_sub, hw'_eq⟩ := ih (supp₀ z').card hm' s₀ hs₀ z' rfl hz'_nn
            (Finset.Subset.trans hz'_supp_sub (Finset.Subset.trans (Finset.erase_subset _ _) hz_sub))
          let w : Fin K₁.n → ℝ := fun u => w' u + if u = u_A then cA else 0
          have hw_nn : ∀ u, 0 ≤ w u := fun u => by
            dsimp [w]; split_ifs
            · linarith [hw'_cs.1 u, mul_pos hA_cpos hμ_pos]
            · rw [add_zero]; exact hw'_cs.1 u
          have hw_sub : ∀ u, 0 < w u → σ u ⊆ A := by
            intro u hu
            dsimp [w] at hu
            by_cases h : u = u_A
            · rw [h, hu_A]
            · simp only [h, ↓reduceIte, add_zero] at hu
              exact Finset.Subset.trans (hw'_sub u hu)
                (Finset.Subset.trans hz'_supp_sub (Finset.erase_subset _ _))
          have hw_cs : IsChainSupp w := ⟨hw_nn, fun u v hu hv => by
            by_cases huA : u = u_A
            · right; rw [huA, hu_A]; exact hw_sub v hv
            · by_cases hvA : v = u_A
              · left; rw [hvA, hu_A]; exact hw_sub u hu
              · dsimp [w] at hu hv
                simp only [huA, ↓reduceIte, add_zero] at hu
                simp only [hvA, ↓reduceIte, add_zero] at hv
                exact hw'_cs.2 u v hu hv⟩
          refine ⟨w, hw_cs, hw_sub, ?_⟩
          funext i
          have hIotaAdd : ι_sd w i = ι_sd w' i + cA * simpBarycenter K₀.n A i := by
            simp only [ι_sd, w, add_mul, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single u_A]
            · simp [hu_A]
            · intro u _ hne; simp [hne]
            · intro hcontra; exact False.elim (hcontra (Finset.mem_univ u_A))
          rw [hIotaAdd, hw'_eq]; dsimp [z']; ring
        · have hEmp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
          have hz0 : z = 0 := by
            funext i
            by_contra hne
            have hpos : 0 < z i := lt_of_le_of_ne (hz_nn i) (Ne.symm hne)
            have hm_i : i ∈ A := (hSupp0_mem z i).mpr hpos
            rw [hEmp] at hm_i; exact Finset.notMem_empty i hm_i
          refine ⟨0, ⟨fun _ => le_rfl, fun _ _ h _ => False.elim ((lt_irrefl (0 : ℝ)) h)⟩,
            fun _ h => False.elim ((lt_irrefl (0 : ℝ)) h), ?_⟩
          rw [hz0]; funext i; simp [ι_sd]

    have hSimpSurj : ∀ s₀ ∈ combManSimps K₀, ∀ z ∈ simplexCarrier K₀.n s₀,
        ∃ (X : Finset (Fin K₁.n)) (w : Fin K₁.n → ℝ),
          K₁.isSimplexOf X ∧ (∀ u ∈ X, σ u ⊆ s₀) ∧
          w ∈ simplexCarrier K₁.n X ∧ ι_sd w = z := by
      intro s₀ hs₀ z hz
      have hSuppSub : supp₀ z ⊆ s₀ := by
        intro i hi
        have hpos : 0 < z i := (hSupp0_mem z i).mp hi
        by_contra hnot; linarith [hz.2.2 i hnot]
      obtain ⟨w, hw_cs, hw_sub, hw_eq⟩ := hPeelSurj (supp₀ z).card s₀ hs₀ z rfl hz.1 hSuppSub
      let X := supp₁ w
      have hSum1 : ∑ u : Fin K₁.n, w u = 1 := by rw [← hSumFactor, hw_eq, hz.2.1]
      have hXne : X.Nonempty := by
        by_contra hnot
        have hEmp : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
        have h0 : ∑ u : Fin K₁.n, w u = 0 := by
          refine Finset.sum_eq_zero (fun u _ => ?_)
          by_contra hne0
          have hpos : 0 < w u := lt_of_le_of_ne (hw_cs.1 u) (Ne.symm hne0)
          have hm : u ∈ X := (hSupp1_mem w u).mpr hpos
          rw [hEmp] at hm; exact Finset.notMem_empty u hm
        linarith
      have hXsimp : K₁.isSimplexOf X := (hSimp1_iff X).mpr ⟨hXne,
        fun u hu v hv => hw_cs.2 u v ((hSupp1_mem w u).mp hu) ((hSupp1_mem w v).mp hv)⟩
      have hw_mem : w ∈ simplexCarrier K₁.n X := ⟨hw_cs.1, hSum1, fun u hu => by
        have hnot : ¬ (0 < w u) := fun h => hu ((hSupp1_mem w u).mpr h)
        exact le_antisymm (not_lt.mp hnot) (hw_cs.1 u)⟩
      exact ⟨X, w, hXsimp, fun u hu => Finset.Subset.trans (hw_sub u ((hSupp1_mem w u).mp hu)) hSuppSub,
        hw_mem, hw_eq⟩

    have hCarrierImg : ι_sd '' K₁.carrier = K₀.carrier := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hMapsCarrier hw
      · rintro ⟨t₀, ht₀, hz⟩
        have hs₀ : tetFinset t₀ ∈ combManSimps K₀ :=
          (hSimp0 _).mpr ⟨Finset.card_pos.mp (by rw [hCard4_K0 t₀ ht₀]; decide), t₀, ht₀, Finset.Subset.rfl⟩
        obtain ⟨X, w, hXsimp, _, hwX, hw_eq⟩ := hSimpSurj (tetFinset t₀) hs₀ z hz
        obtain ⟨_, t₁, ht₁, hXt₁⟩ := hXsimp
        have hw_t₁ : w ∈ simplexCarrier K₁.n (tetFinset t₁) :=
          ⟨hwX.1, hwX.2.1, fun u hu => hwX.2.2 u (fun h => hu (hXt₁ h))⟩
        exact ⟨w, ⟨t₁, ht₁, hw_t₁⟩, hw_eq⟩

    have hGeomCarrier : K₁.geomMap '' K₁.carrier = M := by
      calc K₁.geomMap '' K₁.carrier
          = (K₀.geomMap ∘ ι_sd) '' K₁.carrier := by
              ext y; simp [Function.comp_apply, hGeomFactor]
        _ = K₀.geomMap '' (ι_sd '' K₁.carrier) := Set.image_comp K₀.geomMap ι_sd K₁.carrier
        _ = K₀.geomMap '' K₀.carrier := by rw [hCarrierImg]
        _ = M := hImg

    have hMapsToM : Set.MapsTo K₁.geomMap K₁.carrier M := by
      intro w hw; rw [← hGeomCarrier]; exact Set.mem_image_of_mem K₁.geomMap hw

    have hFlagMemOfCard : ∀ F, IsCombFlag4 F → ∀ s : Finset (Fin K₀.n),
        (s.card = 1 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.1)) ∧
        (s.card = 2 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.2.1)) ∧
        (s.card = 3 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.2.2.1)) ∧
        (s.card = 4 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.2.2.2)) := by
      intro F hF s
      obtain ⟨h1, h2, h3, h4, _, _, _⟩ := hF
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] <;>
        constructor
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; left; rfl
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; right; left; rfl
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; right; right; left; rfl
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; right; right; right; rfl

    have hSubFlagVerts : ∀ (X : Finset (Fin K₁.n)) F,
        X ⊆ flagVerts F ↔ X.image σ ⊆ {F.1, F.2.1, F.2.2.1, F.2.2.2} := by
      intro X F
      rw [hFlagVertsDef]
      constructor
      · intro hsub s hs
        rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp (hsub hu)).2
      · intro hsub u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub (Finset.mem_image_of_mem σ hu)⟩

    have hFace3Cases : ∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        ((K₁.tets.filter (fun t₁ => decide (f ⊆ tetFinset t₁))).length = 2 ∧
          ¬ (∃ A B C : Finset (Fin K₀.n), A.card = 1 ∧ B.card = 2 ∧ C.card = 3 ∧
              A ⊆ B ∧ B ⊆ C ∧ f.image σ = {A, B, C})) ∨
        (∃ A B C : Finset (Fin K₀.n), A.card = 1 ∧ B.card = 2 ∧ C.card = 3 ∧
          A ⊆ B ∧ B ⊆ C ∧ C ∈ combManSimps K₀ ∧ f.image σ = {A, B, C} ∧
          (K₁.tets.filter (fun t₁ => decide (f ⊆ tetFinset t₁))).length =
            (K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀))).length) := by
      intro f hf3 hSimpF
      obtain ⟨_, t₁, ht₁, hft₁⟩ := hSimpF
      obtain ⟨F₀, hF₀, hEqV₀⟩ := (hS4_iff (tetFinset t₁)).mp ⟨t₁, ht₁, rfl⟩
      obtain ⟨hIsF₀, hF₀4⟩ := (hFlagsIff F₀).mp hF₀
      let Q := ({F₀.1, F₀.2.1, F₀.2.2.1, F₀.2.2.2} : Finset (Finset (Fin K₀.n)))
      have hSubQ : f.image σ ⊆ Q := (hSubFlagVerts f F₀).mp (hEqV₀ ▸ hft₁)
      have hQ4 : Q.card = 4 := by
        dsimp only [Q]
        rw [← (hFlagVertsProps F₀ hF₀).2, Finset.card_image_of_injective _ hσ_inj,
            (hFlagVertsProps F₀ hF₀).1]
      have hImg3 : (f.image σ).card = 3 := by
        rw [Finset.card_image_of_injective _ hσ_inj, hf3]
      have hSdiff1 : (Q \ f.image σ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hSubQ, hQ4, hImg3]
      obtain ⟨om, hom⟩ := Finset.card_eq_one.mp hSdiff1
      have hom_mem : om ∈ Q \ f.image σ := hom ▸ Finset.mem_singleton_self om
      rcases Finset.mem_sdiff.mp hom_mem with ⟨homQ, hom_not⟩
      have hfImg_erase : f.image σ = Q.erase om := by
        ext s
        simp only [Finset.mem_erase]
        constructor
        · intro hs; exact ⟨fun heq => hom_not (heq ▸ hs), hSubQ hs⟩
        · rintro ⟨hne, hsQ⟩
          by_contra hs_not
          have hs_sd : s ∈ Q \ f.image σ := Finset.mem_sdiff.mpr ⟨hsQ, hs_not⟩
          rw [hom, Finset.mem_singleton] at hs_sd
          exact hne hs_sd
      have hNe12 : F₀.1 ≠ F₀.2.1 := fun h => by have := congrArg Finset.card h; linarith [hIsF₀.1, hIsF₀.2.1]
      have hNe13 : F₀.1 ≠ F₀.2.2.1 := fun h => by have := congrArg Finset.card h; linarith [hIsF₀.1, hIsF₀.2.2.1]
      have hNe14 : F₀.1 ≠ F₀.2.2.2 := fun h => by have := congrArg Finset.card h; linarith [hIsF₀.1, hIsF₀.2.2.2.1]
      have hNe23 : F₀.2.1 ≠ F₀.2.2.1 := fun h => by have := congrArg Finset.card h; linarith [hIsF₀.2.1, hIsF₀.2.2.1]
      have hNe24 : F₀.2.1 ≠ F₀.2.2.2 := fun h => by have := congrArg Finset.card h; linarith [hIsF₀.2.1, hIsF₀.2.2.2.1]
      have hNe34 : F₀.2.2.1 ≠ F₀.2.2.2 := fun h => by have := congrArg Finset.card h; linarith [hIsF₀.2.2.1, hIsF₀.2.2.2.1]
      have hNot123 : F₀.2.2.2 ∈ f.image σ →
          ¬ (∃ A B C : Finset (Fin K₀.n), A.card = 1 ∧ B.card = 2 ∧ C.card = 3 ∧
              A ⊆ B ∧ B ⊆ C ∧ f.image σ = {A, B, C}) := by
        rintro h4_in ⟨A, B, C, hA1, hB2, hC3, _, _, hEqABC⟩
        rw [hEqABC] at h4_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at h4_in
        rcases h4_in with h | h | h <;> { have := congrArg Finset.card h; linarith [hIsF₀.2.2.2.1] }

      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at homQ
      rcases homQ with rfl | rfl | rfl | rfl
      · have hfImg : f.image σ = {F₀.2.1, F₀.2.2.1, F₀.2.2.2} := by
          rw [hfImg_erase]; ext s
          simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl <;> [exact False.elim (hne rfl); left; (right; left); (right; right)] <;> rfl,
                 fun h => by rcases h with rfl | rfl | rfl; exacts [⟨hNe12.symm, Or.inr (Or.inl rfl)⟩, ⟨hNe13.symm, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨hNe14.symm, Or.inr (Or.inr (Or.inr rfl))⟩]⟩
        left
        refine ⟨?_, hNot123 (by rw [hfImg]; simp)⟩
        rw [hFilterCount f]
        have hEqFl : allFlags.filter (fun F => f ⊆ flagVerts F) =
            (F₀.2.1.powerset.filter (fun s₁ => (∅ : Finset (Fin K₀.n)) ⊆ s₁ ∧
              s₁.card = (∅ : Finset (Fin K₀.n)).card + 1)).image
              (fun s₁ => (s₁, F₀.2.1, F₀.2.2.1, F₀.2.2.2)) := by
          ext F
          simp only [Finset.mem_filter, hFlagsIff, hSubFlagVerts, hfImg, Finset.mem_image,
            Finset.mem_powerset, Finset.empty_subset, true_and, Finset.card_empty, zero_add]
          constructor
          · rintro ⟨⟨hIsF, _⟩, hsub⟩
            have h2 := ((hFlagMemOfCard F hIsF F₀.2.1).2.1 hIsF₀.2.1).mp (hsub (by simp))
            have h3 := ((hFlagMemOfCard F hIsF F₀.2.2.1).2.2.1 hIsF₀.2.2.1).mp (hsub (by simp))
            have h4 := ((hFlagMemOfCard F hIsF F₀.2.2.2).2.2.2 hIsF₀.2.2.2.1).mp (hsub (by simp))
            rcases F with ⟨s₁, s₂, s₃, s₄⟩
            dsimp only at h2 h3 h4
            subst h2; subst h3; subst h4
            exact ⟨s₁, ⟨hIsF.2.2.2.2.1, hIsF.1⟩, rfl⟩
          · rintro ⟨s₁, ⟨hs₁_sub, hs₁_1⟩, rfl⟩
            exact ⟨⟨⟨hs₁_1, hIsF₀.2.1, hIsF₀.2.2.1, hIsF₀.2.2.2.1,
              hs₁_sub, hIsF₀.2.2.2.2.2.1, hIsF₀.2.2.2.2.2.2⟩, hF₀4⟩,
              fun s hs => by simp at hs ⊢; tauto⟩
        rw [hEqFl, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
            card_superset_add_one ∅ F₀.2.1 (Finset.empty_subset _), Finset.card_empty, hIsF₀.2.1]
      · have hfImg : f.image σ = {F₀.1, F₀.2.2.1, F₀.2.2.2} := by
          rw [hfImg_erase]; ext s
          simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl <;> [left; exact False.elim (hne rfl); (right; left); (right; right)] <;> rfl,
                 fun h => by rcases h with rfl | rfl | rfl; exacts [⟨hNe12, Or.inl rfl⟩, ⟨hNe23.symm, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨hNe24.symm, Or.inr (Or.inr (Or.inr rfl))⟩]⟩
        left
        refine ⟨?_, hNot123 (by rw [hfImg]; simp)⟩
        rw [hFilterCount f]
        have hEqFl : allFlags.filter (fun F => f ⊆ flagVerts F) =
            (F₀.2.2.1.powerset.filter (fun s₂ => F₀.1 ⊆ s₂ ∧ s₂.card = F₀.1.card + 1)).image
              (fun s₂ => (F₀.1, s₂, F₀.2.2.1, F₀.2.2.2)) := by
          ext F
          simp only [Finset.mem_filter, hFlagsIff, hSubFlagVerts, hfImg, Finset.mem_image,
            Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hIsF, _⟩, hsub⟩
            have h1 := ((hFlagMemOfCard F hIsF F₀.1).1 hIsF₀.1).mp (hsub (by simp))
            have h3 := ((hFlagMemOfCard F hIsF F₀.2.2.1).2.2.1 hIsF₀.2.2.1).mp (hsub (by simp))
            have h4 := ((hFlagMemOfCard F hIsF F₀.2.2.2).2.2.2 hIsF₀.2.2.2.1).mp (hsub (by simp))
            rcases F with ⟨s₁, s₂, s₃, s₄⟩
            dsimp only at h1 h3 h4
            subst h1; subst h3; subst h4
            exact ⟨s₂, ⟨hIsF.2.2.2.2.2.1, hIsF.2.2.2.2.1, by linarith [hIsF.2.1, hIsF₀.1]⟩, rfl⟩
          · rintro ⟨s₂, ⟨hs₂3, h1s₂, hs₂_c⟩, rfl⟩
            exact ⟨⟨⟨hIsF₀.1, by linarith [hIsF₀.1], hIsF₀.2.2.1, hIsF₀.2.2.2.1,
              h1s₂, hs₂3, hIsF₀.2.2.2.2.2.2⟩, hF₀4⟩,
              fun s hs => by simp at hs ⊢; tauto⟩
        rw [hEqFl, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1),
            card_superset_add_one F₀.1 F₀.2.2.1
              (Finset.Subset.trans hIsF₀.2.2.2.2.1 hIsF₀.2.2.2.2.2.1),
            hIsF₀.2.2.1, hIsF₀.1]
      · have hfImg : f.image σ = {F₀.1, F₀.2.1, F₀.2.2.2} := by
          rw [hfImg_erase]; ext s
          simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl <;> [left; (right; left); exact False.elim (hne rfl); (right; right)] <;> rfl,
                 fun h => by rcases h with rfl | rfl | rfl; exacts [⟨hNe13, Or.inl rfl⟩, ⟨hNe23, Or.inr (Or.inl rfl)⟩, ⟨hNe34.symm, Or.inr (Or.inr (Or.inr rfl))⟩]⟩
        left
        refine ⟨?_, hNot123 (by rw [hfImg]; simp)⟩
        rw [hFilterCount f]
        have hEqFl : allFlags.filter (fun F => f ⊆ flagVerts F) =
            (F₀.2.2.2.powerset.filter (fun s₃ => F₀.2.1 ⊆ s₃ ∧ s₃.card = F₀.2.1.card + 1)).image
              (fun s₃ => (F₀.1, F₀.2.1, s₃, F₀.2.2.2)) := by
          ext F
          simp only [Finset.mem_filter, hFlagsIff, hSubFlagVerts, hfImg, Finset.mem_image,
            Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hIsF, _⟩, hsub⟩
            have h1 := ((hFlagMemOfCard F hIsF F₀.1).1 hIsF₀.1).mp (hsub (by simp))
            have h2 := ((hFlagMemOfCard F hIsF F₀.2.1).2.1 hIsF₀.2.1).mp (hsub (by simp))
            have h4 := ((hFlagMemOfCard F hIsF F₀.2.2.2).2.2.2 hIsF₀.2.2.2.1).mp (hsub (by simp))
            rcases F with ⟨s₁, s₂, s₃, s₄⟩
            dsimp only at h1 h2 h4
            subst h1; subst h2; subst h4
            exact ⟨s₃, ⟨hIsF.2.2.2.2.2.2, hIsF.2.2.2.2.2.1, by linarith [hIsF.2.2.1, hIsF₀.2.1]⟩, rfl⟩
          · rintro ⟨s₃, ⟨hs₃4, h2s₃, hs₃_c⟩, rfl⟩
            exact ⟨⟨⟨hIsF₀.1, hIsF₀.2.1, by linarith [hIsF₀.2.1], hIsF₀.2.2.2.1,
              hIsF₀.2.2.2.2.1, h2s₃, hs₃4⟩, hF₀4⟩,
              fun s hs => by simp at hs ⊢; tauto⟩
        rw [hEqFl, Finset.card_image_of_injective _
              (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1),
            card_superset_add_one F₀.2.1 F₀.2.2.2
              (Finset.Subset.trans hIsF₀.2.2.2.2.2.1 hIsF₀.2.2.2.2.2.2),
            hIsF₀.2.2.2.1, hIsF₀.2.1]
      · have hfImg : f.image σ = {F₀.1, F₀.2.1, F₀.2.2.1} := by
          rw [hfImg_erase]; ext s
          simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl <;> [left; (right; left); (right; right); exact False.elim (hne rfl)] <;> rfl,
                 fun h => by rcases h with rfl | rfl | rfl; exacts [⟨hNe14, Or.inl rfl⟩, ⟨hNe24, Or.inr (Or.inl rfl)⟩, ⟨hNe34, Or.inr (Or.inr (Or.inl rfl))⟩]⟩
        have hC_mem : F₀.2.2.1 ∈ combManSimps K₀ :=
          hSimp0_down F₀.2.2.2 hF₀4 F₀.2.2.1
            (Finset.card_pos.mp (by linarith [hIsF₀.2.2.1])) hIsF₀.2.2.2.2.2.2
        right
        refine ⟨F₀.1, F₀.2.1, F₀.2.2.1, hIsF₀.1, hIsF₀.2.1, hIsF₀.2.2.1,
          hIsF₀.2.2.2.2.1, hIsF₀.2.2.2.2.2.1, hC_mem, hfImg, ?_⟩
        rw [hFilterCount f, ← hCount4 F₀.2.2.1]
        have hEqFl : allFlags.filter (fun F => f ⊆ flagVerts F) =
            ((combManSimps K₀).filter (fun s₄ => s₄.card = 4 ∧ F₀.2.2.1 ⊆ s₄)).image
              (fun s₄ => (F₀.1, F₀.2.1, F₀.2.2.1, s₄)) := by
          ext F
          simp only [Finset.mem_filter, hFlagsIff, hSubFlagVerts, hfImg, Finset.mem_image]
          constructor
          · rintro ⟨⟨hIsF, hF4⟩, hsub⟩
            have h1 := ((hFlagMemOfCard F hIsF F₀.1).1 hIsF₀.1).mp (hsub (by simp))
            have h2 := ((hFlagMemOfCard F hIsF F₀.2.1).2.1 hIsF₀.2.1).mp (hsub (by simp))
            have h3 := ((hFlagMemOfCard F hIsF F₀.2.2.1).2.2.1 hIsF₀.2.2.1).mp (hsub (by simp))
            rcases F with ⟨s₁, s₂, s₃, s₄⟩
            dsimp only at h1 h2 h3
            subst h1; subst h2; subst h3
            exact ⟨s₄, ⟨hF4, hIsF.2.2.2.1, hIsF.2.2.2.2.2.2⟩, rfl⟩
          · rintro ⟨s₄, ⟨hs₄_mem, hs₄_4, h3s₄⟩, rfl⟩
            exact ⟨⟨⟨hIsF₀.1, hIsF₀.2.1, hIsF₀.2.2.1, hs₄_4,
              hIsF₀.2.2.2.2.1, hIsF₀.2.2.2.2.2.1, h3s₄⟩, hs₄_mem⟩,
              fun s hs => by simp at hs ⊢; tauto⟩
        rw [hEqFl, Finset.card_image_of_injective _
          (fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]

    have hDeg3_K1 : ∀ f : Finset (Fin K₁.n), f.card = 3 → K₁.isSimplexOf f →
        (K₁.tets.filter (fun t₁ => decide (f ⊆ tetFinset t₁))).length = 1 ∨
        (K₁.tets.filter (fun t₁ => decide (f ⊆ tetFinset t₁))).length = 2 := by
      intro f hf3 hSimpF
      rcases hFace3Cases f hf3 hSimpF with ⟨h2, _⟩ | ⟨_, _, C, _, _, hC3, _, _, hC_mem, _, hEqLen⟩
      · exact Or.inr h2
      · rw [hEqLen]; exact hDeg3 C hC3 ((hSimp0 C).mp hC_mem)

    have hBdryFaceIff : ∀ f : Finset (Fin K₁.n),
        K₁.isBdryFace f ↔
          ∃ A B C : Finset (Fin K₀.n),
            A.card = 1 ∧ B.card = 2 ∧ C.card = 3 ∧
            A ⊆ B ∧ B ⊆ C ∧ K₀.isBdryFace C ∧ f.card = 3 ∧ f.image σ = {A, B, C} := by
      intro f
      constructor
      · rintro ⟨hf3, hlen1⟩
        have hne_L : (K₁.tets.filter (fun t₁ => decide (f ⊆ tetFinset t₁))) ≠ [] := by
          intro hnil; rw [hnil] at hlen1; simp at hlen1
        obtain ⟨t₁, ht₁⟩ := List.exists_mem_of_ne_nil _ hne_L
        rcases List.mem_filter.mp ht₁ with ⟨ht₁_mem, hsub_dec⟩
        have hSimpF : K₁.isSimplexOf f :=
          ⟨Finset.card_pos.mp (by omega), t₁, ht₁_mem, of_decide_eq_true hsub_dec⟩
        rcases hFace3Cases f hf3 hSimpF with ⟨h2, _⟩ | ⟨A, B, C, hA1, hB2, hC3, hAB, hBC, _, hfImg, hEqLen⟩
        · omega
        · rw [hEqLen] at hlen1
          exact ⟨A, B, C, hA1, hB2, hC3, hAB, hBC, ⟨hC3, hlen1⟩, hf3, hfImg⟩
      · rintro ⟨A, B, C, hA1, hB2, hC3, hAB, hBC, hCBdry, hf3, hfImg⟩
        have hSimpF : K₁.isSimplexOf f := by
          refine (hSimp1_iff f).mpr ⟨Finset.card_pos.mp (by omega), fun u hu w hw => ?_⟩
          have hu' : σ u ∈ ({A, B, C} : Finset _) := hfImg ▸ Finset.mem_image_of_mem σ hu
          have hw' : σ w ∈ ({A, B, C} : Finset _) := hfImg ▸ Finset.mem_image_of_mem σ hw
          have hAC := Finset.Subset.trans hAB hBC
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hw'
          rcases hu' with hu_eq | hu_eq | hu_eq <;> rcases hw' with hw_eq | hw_eq | hw_eq <;>
            rw [hu_eq, hw_eq]
          all_goals first | exact Or.inl Finset.Subset.rfl | exact Or.inl ‹_› | exact Or.inr ‹_›
        rcases hFace3Cases f hf3 hSimpF with ⟨_, hNot⟩ |
            ⟨A', B', C', hA'1, hB'2, hC'3, _, _, _, hfImg', hEqLen⟩
        · exact False.elim (hNot ⟨A, B, C, hA1, hB2, hC3, hAB, hBC, hfImg⟩)
        · have hC_in : C' ∈ ({A, B, C} : Finset _) := by rw [← hfImg, hfImg']; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hC_in
          have hCC' : C' = C := by
            rcases hC_in with h | h | h
            · exfalso; have := congrArg Finset.card h; omega
            · exfalso; have := congrArg Finset.card h; omega
            · exact h
          subst hCC'
          exact ⟨hf3, by rw [hEqLen, hCBdry.2]⟩

    have hBdryComplete : ∀ C : Finset (Fin K₀.n), K₀.isBdryFace C →
        ∀ X : Finset (Fin K₁.n),
          (∀ u ∈ X, σ u ⊆ C) →
          (∀ u ∈ X, ∀ w ∈ X, σ u ⊆ σ w ∨ σ w ⊆ σ u) →
          ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ X ⊆ f := by
      intro C hCBdry X hXsub hXchain
      have hC_simp : C ∈ combManSimps K₀ := by
        have hlen1 := hCBdry.2
        have hne_L : K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀)) ≠ [] := by
          intro hnil; rw [hnil] at hlen1; simp at hlen1
        obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil _ hne_L
        rcases List.mem_filter.mp ht₀ with ⟨ht₀_mem, hsub_dec⟩
        exact (hSimp0 C).mpr ⟨Finset.card_pos.mp (by linarith [hCBdry.1]),
          t₀, ht₀_mem, of_decide_eq_true hsub_dec⟩
      obtain ⟨A, B, hA1, hB2, hAB, hBC, hABC⟩ := chain3_complete C hCBdry.1 (X.image σ)
        (fun c hc => by
          rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
          exact ⟨((hSimp0 (σ u)).mp (hσ_mem u)).1, hXsub u hu⟩)
        (fun c₁ hc₁ c₂ hc₂ => by
          rcases Finset.mem_image.mp hc₁ with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hc₂ with ⟨u₂, hu₂, rfl⟩
          exact hXchain u₁ hu₁ u₂ hu₂)
      have hA_mem : A ∈ combManSimps K₀ :=
        hSimp0_down C hC_simp A (Finset.card_pos.mp (by omega)) (Finset.Subset.trans hAB hBC)
      have hB_mem : B ∈ combManSimps K₀ :=
        hSimp0_down C hC_simp B (Finset.card_pos.mp (by omega)) hBC
      obtain ⟨uA, huA⟩ := hσ_surj A hA_mem
      obtain ⟨uB, huB⟩ := hσ_surj B hB_mem
      obtain ⟨uC, huC⟩ := hσ_surj C hC_simp
      let f : Finset (Fin K₁.n) := {uA, uB, uC}
      have hfImg : f.image σ = {A, B, C} := by ext s; simp [f, huA, huB, huC]
      have hf3 : f.card = 3 := by
        have hneAB : A ≠ B := fun h => by have := congrArg Finset.card h; omega
        have hneAC : A ≠ C := fun h => by have := congrArg Finset.card h; linarith [hCBdry.1]
        have hneBC : B ≠ C := fun h => by have := congrArg Finset.card h; linarith [hCBdry.1]
        rw [← Finset.card_image_of_injective f hσ_inj, hfImg,
            Finset.card_insert_of_notMem (by simp [hneAB, hneAC]),
            Finset.card_insert_of_notMem (by simp [hneBC]),
            Finset.card_singleton]
      have hfBdry : K₁.isBdryFace f :=
        (hBdryFaceIff f).mpr ⟨A, B, C, hA1, hB2, hCBdry.1, hAB, hBC, hCBdry, hf3, hfImg⟩
      refine ⟨f, hfBdry, fun u hu => ?_⟩
      rcases hABC (σ u) (Finset.mem_image_of_mem σ hu) with h1 | h2 | h3
      · have : u = uA := hσ_inj (h1.trans huA.symm); simp [f, this]
      · have : u = uB := hσ_inj (h2.trans huB.symm); simp [f, this]
      · have : u = uC := hσ_inj (h3.trans huC.symm); simp [f, this]

    have hBdryCarrierImg : ι_sd '' K₁.bdryCarrier = K₀.bdryCarrier := by
      ext z
      constructor
      · rintro ⟨w, ⟨f, hfBdry, hw⟩, rfl⟩
        obtain ⟨A, B, C, _, _, _, hAB, hBC, hCBdry, _, hfImg⟩ := (hBdryFaceIff f).mp hfBdry
        refine ⟨C, hCBdry, hMapsSimp f C (fun u hu => ?_) hw⟩
        have hu' : σ u ∈ ({A, B, C} : Finset _) := hfImg ▸ Finset.mem_image_of_mem σ hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with h | h | h <;> rw [h]
        · exact Finset.Subset.trans hAB hBC
        · exact hBC
      · rintro ⟨C, hCBdry, hz⟩
        have hC_simp : C ∈ combManSimps K₀ := by
          have hlen1 := hCBdry.2
          have hne_L : K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀)) ≠ [] := by
            intro hnil; rw [hnil] at hlen1; simp at hlen1
          obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil _ hne_L
          rcases List.mem_filter.mp ht₀ with ⟨ht₀_mem, hsub_dec⟩
          exact (hSimp0 C).mpr ⟨Finset.card_pos.mp (by linarith [hCBdry.1]),
            t₀, ht₀_mem, of_decide_eq_true hsub_dec⟩
        obtain ⟨X, w, hXsimp, hXC, hwX, hw_eq⟩ := hSimpSurj C hC_simp z hz
        obtain ⟨f, hfBdry, hXf⟩ := hBdryComplete C hCBdry X hXC ((hSimp1_iff X).mp hXsimp).2
        have hw_f : w ∈ simplexCarrier K₁.n f :=
          ⟨hwX.1, hwX.2.1, fun u hu => hwX.2.2 u (fun h => hu (hXf h))⟩
        exact ⟨w, ⟨f, hfBdry, hw_f⟩, hw_eq⟩

    have hGeomBdry : K₁.geomMap '' K₁.bdryCarrier = M \ interior M := by
      calc K₁.geomMap '' K₁.bdryCarrier
          = (K₀.geomMap ∘ ι_sd) '' K₁.bdryCarrier := by
              ext y; simp [Function.comp_apply, hGeomFactor]
        _ = K₀.geomMap '' (ι_sd '' K₁.bdryCarrier) := Set.image_comp K₀.geomMap ι_sd K₁.bdryCarrier
        _ = K₀.geomMap '' K₀.bdryCarrier := by rw [hBdryCarrierImg]
        _ = M \ interior M := hBdry

    have hOldBdryClause : ∀ f ∈ K₁.oldBdry,
        K₁.isBdryFace f ∧ K₁.geomMap '' (simplexCarrier K₁.n f) ⊆ M \ interior M := by
      intro f hf
      have hfBdry : K₁.isBdryFace f := (hOldBdry f).mp hf
      refine ⟨hfBdry, ?_⟩
      rw [← hGeomBdry]
      exact Set.image_mono (fun w hw => ⟨f, hfBdry, hw⟩)

    have hVertBdryCrit : ∀ v : Fin K₁.n,
        (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) ↔
          (∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ σ v ⊆ C) := by
      intro v
      constructor
      · rintro ⟨f, hfBdry, hvf⟩
        obtain ⟨A, B, C, _, _, _, hAB, hBC, hCBdry, _, hfImg⟩ := (hBdryFaceIff f).mp hfBdry
        have hv' : σ v ∈ ({A, B, C} : Finset _) := hfImg ▸ Finset.mem_image_of_mem σ hvf
        refine ⟨C, hCBdry, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with h | h | h <;> rw [h]
        · exact Finset.Subset.trans hAB hBC
        · exact hBC
      · rintro ⟨C, hCBdry, hvC⟩
        obtain ⟨f, hfBdry, hsub⟩ := hBdryComplete C hCBdry {v} (by simp [hvC]) (by simp)
        exact ⟨f, hfBdry, hsub (Finset.mem_singleton_self v)⟩

    have hEdgeBdryCrit : ∀ e : Finset (Fin K₁.n), ∀ u₁ u₂ : Fin K₁.n,
        e = {u₁, u₂} → K₁.isSimplexOf e → (σ u₁).card < (σ u₂).card →
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) ↔
          (∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ σ u₂ ⊆ C)) := by
      intro e u₁ u₂ he hSimpE hlt
      subst he
      constructor
      · rintro ⟨f, hfBdry, hsub⟩
        have hu2_f : u₂ ∈ f := hsub (by simp)
        exact (hVertBdryCrit u₂).mp ⟨f, hfBdry, hu2_f⟩
      · rintro ⟨C, hCBdry, hu₂C⟩
        have hChainE := ((hSimp1_iff {u₁, u₂}).mp hSimpE).2
        have h12 : σ u₁ ⊆ σ u₂ := by
          rcases hChainE u₁ (by simp) u₂ (by simp) with h | h
          · exact h
          · exfalso; have := Finset.card_le_card h; omega
        exact hBdryComplete C hCBdry {u₁, u₂}
          (fun u hu => by
            rcases Finset.mem_insert.mp hu with rfl | hu2
            · exact Finset.Subset.trans h12 hu₂C
            · rw [Finset.mem_singleton.mp hu2]; exact hu₂C)
          hChainE

    exact ⟨hInjGeom, hInjStar, hGeomCarrier, hMapsToM, hDeg3_K1,
      hGeomBdry, hOldBdryClause, hVertBdryCrit, hEdgeBdryCrit⟩

  have pillar4_links : ∀ (K₁ : CombMan3)
      (σ : Fin K₁.n → Finset (Fin K₀.n))
      (allFlags : Finset (Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                          Finset (Fin K₀.n) × Finset (Fin K₀.n)))
      (flagVerts : (Finset (Fin K₀.n) × Finset (Fin K₀.n) ×
                    Finset (Fin K₀.n) × Finset (Fin K₀.n)) → Finset (Fin K₁.n)),
      (∀ t₀ ∈ K₀.tets, (tetFinset t₀).card = 4) →
      (∀ s : Finset (Fin K₀.n), s ∈ combManSimps K₀ ↔ K₀.isSimplexOf s) →
      (∀ C : Finset (Fin K₀.n),
        ((combManSimps K₀).filter (fun s₄ => s₄.card = 4 ∧ C ⊆ s₄)).card =
          (K₀.tets.filter (fun t₀ => decide (C ⊆ tetFinset t₀))).length) →
      (∀ u : Fin K₁.n, σ u ∈ combManSimps K₀) →
      Function.Injective σ →
      (∀ s ∈ combManSimps K₀, ∃ u : Fin K₁.n, σ u = s) →
      (∀ F, F ∈ allFlags ↔ (IsCombFlag4 F ∧ F.2.2.2 ∈ combManSimps K₀)) →
      (∀ F, flagVerts F = Finset.univ.filter (fun u : Fin K₁.n =>
        σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (Finset (Fin K₀.n))))) →
      (K₁.tets.map tetFinset).Nodup →
      (∀ S₄ : Finset (Fin K₁.n),
        (∃ t₁ ∈ K₁.tets, tetFinset t₁ = S₄) ↔ ∃ F ∈ allFlags, S₄ = flagVerts F) →
      (∀ X : Finset (Fin K₁.n),
        K₁.isSimplexOf X ↔ (X.Nonempty ∧ ∀ u ∈ X, ∀ w ∈ X, σ u ⊆ σ w ∨ σ w ⊆ σ u)) →
      (∀ X : Finset (Fin K₁.n),
        (K₁.tets.filter (fun t₁ => decide (X ⊆ tetFinset t₁))).length =
          (allFlags.filter (fun F => X ⊆ flagVerts F)).card) →
      (∀ v : Fin K₁.n,
        (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) ↔
          (∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ σ v ⊆ C)) →
      (∀ e : Finset (Fin K₁.n), ∀ u₁ u₂ : Fin K₁.n,
        e = {u₁, u₂} → K₁.isSimplexOf e → (σ u₁).card < (σ u₂).card →
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) ↔
          (∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ σ u₂ ⊆ C))) →
      (∀ e : Finset (Fin K₁.n), e.card = 2 → K₁.isSimplexOf e →
        let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      (∀ v : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2)) := by
    clear hInj hImg hBdry pillar1_spec pillar2_carrier_bdry list_filter_mem_card
    intro K₁ σ allFlags flagVerts hCard4_K0 hSimp0 hCount4 hσ_mem hσ_inj hσ_surj
      hFlagsIff hFlagVertsDef hK1_nodup hS4_iff hSimp1_iff hFilterCount hVertBdryCrit hEdgeBdryCrit
    have hSimp0_down : ∀ s ∈ combManSimps K₀, ∀ s' : Finset (Fin K₀.n),
        s'.Nonempty → s' ⊆ s → s' ∈ combManSimps K₀ := by
      intro s hs s' hs' hsub
      obtain ⟨_, t₀, ht₀, hst⟩ := (hSimp0 s).mp hs
      exact (hSimp0 s').mpr ⟨hs', t₀, ht₀, Finset.Subset.trans hsub hst⟩

    have hSimp0_card : ∀ s ∈ combManSimps K₀, 1 ≤ s.card ∧ s.card ≤ 4 := by
      intro s hs
      obtain ⟨hne, t₀, ht₀, hsub⟩ := (hSimp0 s).mp hs
      exact ⟨hne.card_pos, (hCard4_K0 t₀ ht₀) ▸ Finset.card_le_card hsub⟩

    have hSimp4Iff : ∀ s₄ : Finset (Fin K₀.n),
        (s₄ ∈ combManSimps K₀ ∧ s₄.card = 4) ↔ ∃ t₀ ∈ K₀.tets, s₄ = tetFinset t₀ := by
      intro s₄
      constructor
      · rintro ⟨hs, hc4⟩
        obtain ⟨_, t₀, ht₀, hsub⟩ := (hSimp0 s₄).mp hs
        exact ⟨t₀, ht₀, Finset.eq_of_subset_of_card_le hsub (by rw [hCard4_K0 t₀ ht₀, hc4])⟩
      · rintro ⟨t₀, ht₀, rfl⟩
        have hc := hCard4_K0 t₀ ht₀
        exact ⟨(hSimp0 _).mpr ⟨Finset.card_pos.mp (by omega), t₀, ht₀, Finset.Subset.rfl⟩, hc⟩

    have hFlagMemOfCard : ∀ F, IsCombFlag4 F → ∀ s : Finset (Fin K₀.n),
        (s.card = 1 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.1)) ∧
        (s.card = 2 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.2.1)) ∧
        (s.card = 3 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.2.2.1)) ∧
        (s.card = 4 → (s ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset _) ↔ s = F.2.2.2)) := by
      intro F hF s
      obtain ⟨h1, h2, h3, h4, _, _, _⟩ := hF
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] <;>
        constructor
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; left; rfl
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; right; left; rfl
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; right; right; left; rfl
      · rintro (rfl | rfl | rfl | rfl) <;> first | rfl | omega
      · rintro rfl; right; right; right; rfl

    have hMemFV : ∀ {u : Fin K₁.n} {F}, u ∈ flagVerts F →
        σ u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (Finset (Fin K₀.n))) := by
      intro u F hu; rw [hFlagVertsDef] at hu; exact (Finset.mem_filter.mp hu).2

    have hFlagQuad : ∀ F, IsCombFlag4 F → ∀ v₀ v₁ v₂ v₃ : Fin K₁.n,
        σ v₀ = F.1 → σ v₁ = F.2.1 → σ v₂ = F.2.2.1 → σ v₃ = F.2.2.2 →
        v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        flagVerts F = {v₀, v₁, v₂, v₃} := by
      intro F hIsF v₀ v₁ v₂ v₃ h0 h1 h2 h3
      have hne01 : v₀ ≠ v₁ := fun h => by have := congrArg (fun u => (σ u).card) h; rw [h0, h1] at this; linarith [hIsF.1, hIsF.2.1]
      have hne02 : v₀ ≠ v₂ := fun h => by have := congrArg (fun u => (σ u).card) h; rw [h0, h2] at this; linarith [hIsF.1, hIsF.2.2.1]
      have hne03 : v₀ ≠ v₃ := fun h => by have := congrArg (fun u => (σ u).card) h; rw [h0, h3] at this; linarith [hIsF.1, hIsF.2.2.2.1]
      have hne12 : v₁ ≠ v₂ := fun h => by have := congrArg (fun u => (σ u).card) h; rw [h1, h2] at this; linarith [hIsF.2.1, hIsF.2.2.1]
      have hne13 : v₁ ≠ v₃ := fun h => by have := congrArg (fun u => (σ u).card) h; rw [h1, h3] at this; linarith [hIsF.2.1, hIsF.2.2.2.1]
      have hne23 : v₂ ≠ v₃ := fun h => by have := congrArg (fun u => (σ u).card) h; rw [h2, h3] at this; linarith [hIsF.2.2.1, hIsF.2.2.2.1]
      refine ⟨hne01, hne02, hne03, hne12, hne13, hne23, ?_⟩
      rw [hFlagVertsDef]; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [← h0, ← h1, ← h2, ← h3]
      exact ⟨fun h => by rcases h with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)] <;> exact hσ_inj h,
             fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

    have hExFlagVerts : ∀ F ∈ allFlags, ∃ v₀ v₁ v₂ v₃ : Fin K₁.n,
        σ v₀ = F.1 ∧ σ v₁ = F.2.1 ∧ σ v₂ = F.2.2.1 ∧ σ v₃ = F.2.2.2 := by
      intro F hF
      obtain ⟨hIsF, hF4⟩ := (hFlagsIff F).mp hF
      obtain ⟨v₀, hv₀⟩ := hσ_surj F.1 (hSimp0_down F.2.2.2 hF4 F.1 (Finset.card_pos.mp (by linarith [hIsF.1]))
        (Finset.Subset.trans hIsF.2.2.2.2.1 (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2)))
      obtain ⟨v₁, hv₁⟩ := hσ_surj F.2.1 (hSimp0_down F.2.2.2 hF4 F.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.1]))
        (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2))
      obtain ⟨v₂, hv₂⟩ := hσ_surj F.2.2.1 (hSimp0_down F.2.2.2 hF4 F.2.2.1 (Finset.card_pos.mp (by linarith [hIsF.2.2.1]))
        hIsF.2.2.2.2.2.2)
      obtain ⟨v₃, hv₃⟩ := hσ_surj F.2.2.2 hF4
      exact ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩

    have hLkMemIff : ∀ (X s : Finset (Fin K₁.n)),
        s ∈ (K₁.tets.filter (fun t => decide (X ⊆ tetFinset t))).map (fun t => tetFinset t \ X) ↔
          ∃ F ∈ allFlags, X ⊆ flagVerts F ∧ s = flagVerts F \ X := by
      intro X s
      simp only [List.mem_map, List.mem_filter, decide_eq_true_iff]
      constructor
      · rintro ⟨t₁, ⟨ht₁, hsub⟩, rfl⟩
        obtain ⟨F, hF, hEqV⟩ := (hS4_iff (tetFinset t₁)).mp ⟨t₁, ht₁, rfl⟩
        exact ⟨F, hF, hEqV ▸ hsub, by rw [hEqV]⟩
      · rintro ⟨F, hF, hsub, rfl⟩
        obtain ⟨t₁, ht₁, hEqV⟩ := (hS4_iff (flagVerts F)).mpr ⟨F, hF, rfl⟩
        exact ⟨t₁, ⟨ht₁, hEqV.symm ▸ hsub⟩, by rw [hEqV]⟩

    have hCardIntervalAdd1 : ∀ (A B : Finset (Fin K₀.n)),
        B ∈ combManSimps K₀ → A ⊆ B →
        (Finset.univ.filter (fun u : Fin K₁.n => A ⊆ σ u ∧ σ u ⊆ B ∧ (σ u).card = A.card + 1)).card =
          B.card - A.card := by
      intro A B hB hAB
      let S_u := Finset.univ.filter (fun u : Fin K₁.n => A ⊆ σ u ∧ σ u ⊆ B ∧ (σ u).card = A.card + 1)
      have hImg : S_u.image σ = B.powerset.filter (fun s => A ⊆ s ∧ s.card = A.card + 1) := by
        ext s
        simp only [S_u, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powerset]
        constructor
        · rintro ⟨u, ⟨hAs, hsB, hc⟩, rfl⟩; exact ⟨hsB, hAs, hc⟩
        · rintro ⟨hsB, hAs, hc⟩
          have hs_mem : s ∈ combManSimps K₀ :=
            hSimp0_down B hB s (Finset.card_pos.mp (by omega)) hsB
          obtain ⟨u, hu⟩ := hσ_surj s hs_mem
          exact ⟨u, ⟨hu ▸ hAs, hu ▸ hsB, hu ▸ hc⟩, hu⟩
      rw [← Finset.card_image_of_injective S_u hσ_inj, hImg, card_superset_add_one A B hAB]

    have hHexCycle : ∀ (S : Finset (Fin K₀.n)), S ∈ combManSimps K₀ → S.card = 3 →
        ∀ (lkEdges : List (Finset (Fin K₁.n))), lkEdges.Nodup →
        (∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔
          ∃ u w : Fin K₁.n, (σ u).card = 1 ∧ (σ w).card = 2 ∧
            σ u ⊆ σ w ∧ σ w ⊆ S ∧ s = {u, w}) →
        let U := Finset.univ.filter (fun u : Fin K₁.n => (σ u).card = 1 ∧ σ u ⊆ S)
        let W := Finset.univ.filter (fun w : Fin K₁.n => (σ w).card = 2 ∧ σ w ⊆ S)
        let lkVerts := Finset.univ.filter (fun v : Fin K₁.n => ∃ s ∈ lkEdges, v ∈ s)
        lkEdges ≠ [] ∧ lkVerts = U ∪ W ∧ lkVerts.card = lkEdges.length ∧
        IsSimpleGraphConn lkVerts lkEdges ∧
        (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 2) := by
      intro S hS_mem hS3 lkEdges hNodup hMem U W lkVerts
      have hDisj : Disjoint U W := by
        rw [Finset.disjoint_left]; intro u hu hw
        have h1 := (Finset.mem_filter.mp hu).2.1
        have h2 := (Finset.mem_filter.mp hw).2.1; omega
      have hU_card : U.card = 3 := by
        have hEq : U = Finset.univ.filter (fun u : Fin K₁.n =>
            (∅ : Finset (Fin K₀.n)) ⊆ σ u ∧ σ u ⊆ S ∧ (σ u).card = (∅ : Finset (Fin K₀.n)).card + 1) := by
          ext u; simp [U, and_comm]
        rw [hEq, hCardIntervalAdd1 ∅ S hS_mem (Finset.empty_subset S), Finset.card_empty, hS3]
      have hSub : ∀ s ∈ lkEdges, ∃ u ∈ U, ∃ w ∈ W, s = {u, w} := by
        intro s hs
        obtain ⟨u, w, hu1, hw2, huw, hwS, rfl⟩ := (hMem s).mp hs
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, Finset.Subset.trans huw hwS⟩,
               w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw2, hwS⟩, rfl⟩
      have hPairMem : ∀ u ∈ U, ∀ w ∈ W, ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges ↔ σ u ⊆ σ w := by
        intro u hu w hw
        rcases (Finset.mem_filter.mp hu).2 with ⟨hu1, huS⟩
        rcases (Finset.mem_filter.mp hw).2 with ⟨hw2, hwS⟩
        rw [hMem]
        constructor
        · rintro ⟨u', w', hu'1, hw'2, hu'w', hw'S, heq⟩
          have hu' : u' ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'1, Finset.Subset.trans hu'w' hw'S⟩
          have hw' : w' ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'2, hw'S⟩
          obtain ⟨rfl, rfl⟩ := pair_disj_inj hDisj hu hu' hw hw' heq
          exact hu'w'
        · intro huw; exact ⟨u, w, hu1, hw2, huw, hwS, rfl⟩
      have hDegU : ∀ u ∈ U, (W.filter (fun w => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges)).card = 2 := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨hu1, huS⟩
        have hEq : W.filter (fun w => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges) =
            Finset.univ.filter (fun w : Fin K₁.n => σ u ⊆ σ w ∧ σ w ⊆ S ∧ (σ w).card = (σ u).card + 1) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hwW, hs⟩
            have huw := (hPairMem u hu w hwW).mp hs
            rcases (Finset.mem_filter.mp hwW).2 with ⟨hw2, hwS⟩
            exact ⟨huw, hwS, by omega⟩
          · rintro ⟨huw, hwS, hwc⟩
            have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega, hwS⟩
            exact ⟨hwW, (hPairMem u hu w hwW).mpr huw⟩
        rw [hEq, hCardIntervalAdd1 (σ u) S hS_mem huS, hS3, hu1]
      have hDegW : ∀ w ∈ W, (U.filter (fun u => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges)).card = 2 := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hw2, hwS⟩
        have hw_mem : σ w ∈ combManSimps K₀ := hSimp0_down S hS_mem (σ w) (Finset.card_pos.mp (by omega)) hwS
        have hEq : U.filter (fun u => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges) =
            Finset.univ.filter (fun u : Fin K₁.n =>
              (∅ : Finset (Fin K₀.n)) ⊆ σ u ∧ σ u ⊆ σ w ∧ (σ u).card = (∅ : Finset (Fin K₀.n)).card + 1) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_subset,
            Finset.card_empty, zero_add]
          constructor
          · rintro ⟨huU, hs⟩
            exact ⟨(hPairMem u huU w hw).mp hs, (Finset.mem_filter.mp huU).2.1⟩
          · rintro ⟨huw, hu1⟩
            have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, Finset.Subset.trans huw hwS⟩
            exact ⟨huU, (hPairMem u huU w hw).mpr huw⟩
        rw [hEq, hCardIntervalAdd1 ∅ (σ w) hw_mem (Finset.empty_subset _), Finset.card_empty, hw2]
      have hStep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
          ∃ w ∈ W, ({u₁, w} : Finset (Fin K₁.n)) ∈ lkEdges ∧ ({u₂, w} : Finset (Fin K₁.n)) ∈ lkEdges := by
        intro u₁ hu₁ u₂ hu₂ hne
        rcases (Finset.mem_filter.mp hu₁).2 with ⟨hc1, hsub1⟩
        rcases (Finset.mem_filter.mp hu₂).2 with ⟨hc2, hsub2⟩
        obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp hc2
        have hx12 : x₁ ≠ x₂ := fun h => hne (hσ_inj (by rw [hx₁, hx₂, h]))
        let T : Finset (Fin K₀.n) := {x₁, x₂}
        have hT_sub : T ⊆ S := Finset.insert_subset_iff.mpr
          ⟨hsub1 (hx₁ ▸ Finset.mem_singleton_self x₁),
           Finset.singleton_subset_iff.mpr (hsub2 (hx₂ ▸ Finset.mem_singleton_self x₂))⟩
        have hT2_card : T.card = 2 := Finset.card_pair hx12
        have hT_mem : T ∈ combManSimps K₀ :=
          hSimp0_down S hS_mem T (Finset.card_pos.mp (by omega)) hT_sub
        obtain ⟨w, hw_eq⟩ := hσ_surj T hT_mem
        have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rw [hw_eq, hT2_card], hw_eq ▸ hT_sub⟩
        refine ⟨w, hwW, (hPairMem u₁ hu₁ w hwW).mpr ?_, (hPairMem u₂ hu₂ w hwW).mpr ?_⟩
        · rw [hx₁, hw_eq]; exact Finset.singleton_subset_iff.mpr (by simp [T])
        · rw [hx₂, hw_eq]; exact Finset.singleton_subset_iff.mpr (by simp [T])
      exact toolkit_T2 U W lkEdges hDisj (Finset.card_pos.mp (by omega)) hNodup hSub hDegU hDegW hStep

    have hEdgeSubdivLink : ∀ (S : Finset (Fin K₀.n)), S ∈ combManSimps K₀ → S.card = 2 →
        ∀ (lkEdges : List (Finset (Fin K₁.n))), lkEdges.Nodup →
        (∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔
          ∃ u w : Fin K₁.n, (σ u).card = 3 ∧ (σ w).card = 4 ∧
            S ⊆ σ u ∧ σ u ⊆ σ w ∧ s = {u, w}) →
        let U := Finset.univ.filter (fun u : Fin K₁.n => (σ u).card = 3 ∧ S ⊆ σ u)
        let W := Finset.univ.filter (fun w : Fin K₁.n => (σ w).card = 4 ∧ S ⊆ σ w)
        let lkVerts := Finset.univ.filter (fun v : Fin K₁.n => ∃ s ∈ lkEdges, v ∈ s)
        lkEdges ≠ [] ∧ lkVerts = U ∪ W ∧ IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ S ⊆ C) →
          (lkVerts.filter (fun v => (lkEdges.filter (fun s => decide (v ∈ s))).length = 1)).card = 2 ∧
          (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (v ∈ s))).length = 2) ∧
          (lkVerts.card : ℤ) - (lkEdges.length : ℤ) = 1) ∧
        ((¬ ∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ S ⊆ C) →
          (∀ v ∈ lkVerts, (lkEdges.filter (fun s => decide (v ∈ s))).length = 2) ∧
          (lkVerts.card : ℤ) - (lkEdges.length : ℤ) = 0) := by
      intro S hS_mem hS2 lkEdges hNodup hMem U W lkVerts
      let lkEdges₀ := (K₀.tets.filter (fun t₀ => decide (S ⊆ tetFinset t₀))).map (fun t₀ => tetFinset t₀ \ S)
      let lkVerts₀ := Finset.univ.filter (fun x : Fin K₀.n => ∃ e₀ ∈ lkEdges₀, x ∈ e₀)
      obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hLoc.2.2.2.2.2.2.1 S hS2 ((hSimp0 S).mp hS_mem)
      have hNodup₀ : lkEdges₀.Nodup := sdiff_list_nodup K₀.tets hLoc.2.1 S
      have hCard2₀ : ∀ e₀ ∈ lkEdges₀, e₀.card = 2 := by
        intro e₀ he₀
        rcases List.mem_map.mp he₀ with ⟨t₀, ht₀, rfl⟩
        rcases List.mem_filter.mp ht₀ with ⟨ht₀_mem, hsub_dec⟩
        rw [Finset.card_sdiff_of_subset (of_decide_eq_true hsub_dec), hCard4_K0 t₀ ht₀_mem, hS2]
      have hDisj : Disjoint U W := by
        rw [Finset.disjoint_left]; intro u hu hw
        have h1 := (Finset.mem_filter.mp hu).2.1
        have h2 := (Finset.mem_filter.mp hw).2.1; omega
      let α : Fin K₁.n → Finset (Fin K₀.n) := fun u => σ u \ S
      have hInjα : Set.InjOn α (↑(U ∪ W)) := by
        intro a ha b hb heq
        have haS : S ⊆ σ a := by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with h | h <;> exact (Finset.mem_filter.mp h).2.2
        have hbS : S ⊆ σ b := by
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with h | h <;> exact (Finset.mem_filter.mp h).2.2
        apply hσ_inj
        rw [← Finset.sdiff_union_of_subset haS, ← Finset.sdiff_union_of_subset hbS]
        dsimp [α] at heq; rw [heq]
      have hImgU : U.image α = lkVerts₀.image (fun x : Fin K₀.n => ({x} : Finset (Fin K₀.n))) := by
        ext t
        simp only [U, lkVerts₀, lkEdges₀, α, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, List.mem_map, List.mem_filter, decide_eq_true_iff]
        constructor
        · rintro ⟨u, ⟨hu3, hSu⟩, rfl⟩
          have hsd1 : (σ u \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSu, hu3, hS2]
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd1
          obtain ⟨_, t₀, ht₀, hut₀⟩ := (hSimp0 (σ u)).mp (hσ_mem u)
          have hx_mem : x ∈ σ u \ S := hx ▸ Finset.mem_singleton_self x
          rcases Finset.mem_sdiff.mp hx_mem with ⟨hxu, hxnotS⟩
          refine ⟨x, ⟨tetFinset t₀ \ S, ⟨t₀, ⟨ht₀, Finset.Subset.trans hSu hut₀⟩, rfl⟩,
            Finset.mem_sdiff.mpr ⟨hut₀ hxu, hxnotS⟩⟩, hx.symm⟩
        · rintro ⟨x, ⟨_, ⟨t₀, ⟨ht₀, hSt₀⟩, rfl⟩, hxt⟩, rfl⟩
          rcases Finset.mem_sdiff.mp hxt with ⟨hxt₀, hxnotS⟩
          let T := insert x S
          have hT3_c : T.card = 3 := by rw [Finset.card_insert_of_notMem hxnotS, hS2]
          have hT_sub : T ⊆ tetFinset t₀ := Finset.insert_subset_iff.mpr ⟨hxt₀, hSt₀⟩
          have hT_mem : T ∈ combManSimps K₀ :=
            (hSimp0 T).mpr ⟨Finset.card_pos.mp (by omega), t₀, ht₀, hT_sub⟩
          obtain ⟨u, hu⟩ := hσ_surj T hT_mem
          refine ⟨u, ⟨by rw [hu, hT3_c], hu ▸ Finset.subset_insert x S⟩, ?_⟩
          rw [hu]; ext y; simp [T, hxnotS]
      have hImgW : W.image α = lkEdges₀.toFinset := by
        ext e₀
        simp only [W, lkEdges₀, α, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_iff]
        constructor
        · rintro ⟨w, ⟨hw4, hSw⟩, rfl⟩
          obtain ⟨t₀, ht₀, hEq⟩ := (hSimp4Iff (σ w)).mp ⟨hσ_mem w, hw4⟩
          exact ⟨t₀, ⟨ht₀, hEq ▸ hSw⟩, by rw [hEq]⟩
        · rintro ⟨t₀, ⟨ht₀, hSt₀⟩, rfl⟩
          obtain ⟨hs₄, hc4⟩ := (hSimp4Iff (tetFinset t₀)).mpr ⟨t₀, ht₀, rfl⟩
          obtain ⟨w, hw⟩ := hσ_surj (tetFinset t₀) hs₄
          exact ⟨w, ⟨by rw [hw, hc4], hw ▸ hSt₀⟩, by rw [hw]⟩
      have hMemT3 : ∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔
          ∃ u ∈ U, ∃ w ∈ W, α u ⊆ α w ∧ s = {u, w} := by
        intro s; rw [hMem]
        constructor
        · rintro ⟨u, w, hu3, hw4, hSu, huw, rfl⟩
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu3, hSu⟩,
                 w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw4, Finset.Subset.trans hSu huw⟩,
                 Finset.sdiff_subset_sdiff huw Finset.Subset.rfl, rfl⟩
        · rintro ⟨u, huU, w, hwW, hαsub, rfl⟩
          rcases (Finset.mem_filter.mp huU).2 with ⟨hu3, hSu⟩
          rcases (Finset.mem_filter.mp hwW).2 with ⟨hw4, hSw⟩
          have huw : σ u ⊆ σ w := by
            rw [← Finset.sdiff_union_of_subset hSu, ← Finset.sdiff_union_of_subset hSw]
            exact Finset.union_subset_union hαsub Finset.Subset.rfl
          exact ⟨u, w, hu3, hw4, hSu, huw, rfl⟩
      obtain ⟨hNe, hV_eq, hConn, hResB, hResI⟩ :=
        toolkit_T3 lkVerts₀ lkEdges₀ U W α lkEdges hNodup₀ hCard2₀ rfl hConn₀ hDisj hInjα hImgU hImgW hNodup hMemT3
      exact ⟨hNe, hV_eq, hConn, fun hB => hResB (hBdry₀ hB), fun hI => hResI (hInt₀ hI)⟩

    have hEdgeOrdered : ∀ (e : Finset (Fin K₁.n)) (u₁ u₂ : Fin K₁.n),
        e = {u₁, u₂} → K₁.isSimplexOf e → (σ u₁).card < (σ u₂).card →
        let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro e u₁ u₂ he hSimpE hlt lkEdges lkVerts
      have hBdryEq := hEdgeBdryCrit e u₁ u₂ he hSimpE hlt
      let S₁ := σ u₁
      let S₂ := σ u₂
      have hS₁_mem : S₁ ∈ combManSimps K₀ := hσ_mem u₁
      have hS₂_mem : S₂ ∈ combManSimps K₀ := hσ_mem u₂
      have h1_bounds := hSimp0_card S₁ hS₁_mem
      have h2_bounds := hSimp0_card S₂ hS₂_mem
      have hS12 : S₁ ⊆ S₂ := by
        have hch := ((hSimp1_iff e).mp hSimpE).2 u₁ (he ▸ by simp) u₂ (he ▸ by simp)
        exact chain_le_imp_subset hch (le_of_lt hlt)
      have hNodupLk : lkEdges.Nodup := sdiff_list_nodup K₁.tets hK1_nodup e
      have hNoBdry4 : S₂.card = 4 → ¬ (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) := by
        intro hc4 hB
        obtain ⟨C, hCB, hsub⟩ := hBdryEq.mp hB
        have := Finset.card_le_card hsub; linarith [hCB.1]
      have hBdry3Iff : S₂.card = 3 →
          ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) ↔ K₀.isBdryFace S₂) := by
        intro hc3; rw [hBdryEq]
        constructor
        · rintro ⟨C, hCB, hsub⟩
          have hEqC : S₂ = C := Finset.eq_of_subset_of_card_le hsub (by linarith [hCB.1])
          rwa [hEqC]
        · intro hB2; exact ⟨S₂, hB2, Finset.Subset.rfl⟩

      have h6Cases : (S₁.card = 2 ∧ S₂.card = 4) ∨ (S₁.card = 1 ∧ S₂.card = 3) ∨
          (S₁.card = 2 ∧ S₂.card = 3) ∨ (S₁.card = 1 ∧ S₂.card = 4) ∨
          (S₁.card = 3 ∧ S₂.card = 4) ∨ (S₁.card = 1 ∧ S₂.card = 2) := by
        change S₁.card < S₂.card at hlt; omega

      rcases h6Cases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
      · let A := Finset.univ.filter (fun a : Fin K₁.n => (∅ : Finset (Fin K₀.n)) ⊆ σ a ∧ σ a ⊆ S₁ ∧
          (σ a).card = (∅ : Finset (Fin K₀.n)).card + 1)
        let B := Finset.univ.filter (fun b : Fin K₁.n => S₁ ⊆ σ b ∧ σ b ⊆ S₂ ∧ (σ b).card = S₁.card + 1)
        have hDisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          have hA := (Finset.mem_filter.mp hxA).2.2.2
          have hB := (Finset.mem_filter.mp hxB).2.2.2
          simp [hc1] at hA hB; omega
        have hA_c : A.card = 2 := by
          rw [hCardIntervalAdd1 ∅ S₁ hS₁_mem (Finset.empty_subset S₁), Finset.card_empty, hc1]
        have hB_c : B.card = 2 := by
          rw [hCardIntervalAdd1 S₁ S₂ hS₂_mem hS12, hc2, hc1]
        have hMemAB : ∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔ ∃ a ∈ A, ∃ b ∈ B, s = {a, b} := by
          intro s; rw [hLkMemIff e s, he]
          constructor
          · rintro ⟨F, hF, hsub, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hu1F : S₁ = F.2.1 := ((hFlagMemOfCard F hIsF S₁).2.1 hc1).mp
              (hMemFV (hsub (Finset.mem_insert_self u₁ {u₂})))
            have hu2F : S₂ = F.2.2.2 := ((hFlagMemOfCard F hIsF S₂).2.2.2 hc2).mp
              (hMemFV (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))))
            have eq1 : u₁ = v₁ := hσ_inj (hu1F.trans hv₁.symm)
            have eq2 : u₂ = v₃ := hσ_inj (hu2F.trans hv₃.symm)
            rw [hFV, eq1, eq2, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.1]
            exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Finset.empty_subset _,
                hv₀ ▸ hu1F.symm ▸ hIsF.2.2.2.2.1, by simp [hv₀, hIsF.1]⟩,
              v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, hv₂ ▸ hu1F.symm ▸ hIsF.2.2.2.2.2.1,
                hv₂ ▸ hu2F.symm ▸ hIsF.2.2.2.2.2.2, by simp [hv₂, hc1, hIsF.2.2.1]⟩, rfl⟩
          · rintro ⟨a, ha, b, hb, rfl⟩
            rcases (Finset.mem_filter.mp ha).2 with ⟨_, haS1, hac⟩
            rcases (Finset.mem_filter.mp hb).2 with ⟨hS1b, hbS2, hbc⟩
            simp only [Finset.card_empty, zero_add] at hac
            let F := (σ a, S₁, σ b, S₂)
            have hIsF : IsCombFlag4 F := by
              dsimp [IsCombFlag4, F]; exact ⟨hac, hc1, by omega, hc2, haS1, hS1b, hbS2⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hS₂_mem⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF a u₁ b u₂ rfl rfl rfl rfl
            exact ⟨F, hF, by rw [hFV]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp,
              by rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.1]⟩
        obtain ⟨hConn, hDeg2⟩ := (toolkit_T1 A B lkEdges hDisjAB hA_c hNodupLk hMemAB).2 hB_c
        exact ⟨hConn, fun hB => False.elim (hNoBdry4 hc2 hB), fun _ => hDeg2⟩

      · let A := Finset.univ.filter (fun a : Fin K₁.n => S₁ ⊆ σ a ∧ σ a ⊆ S₂ ∧ (σ a).card = S₁.card + 1)
        let B := Finset.univ.filter (fun b : Fin K₁.n => (σ b).card = 4 ∧ S₂ ⊆ σ b)
        have hDisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          have hA := (Finset.mem_filter.mp hxA).2.2.2
          have hB := (Finset.mem_filter.mp hxB).2.1; omega
        have hA_c : A.card = 2 := by rw [hCardIntervalAdd1 S₁ S₂ hS₂_mem hS12, hc2, hc1]
        have hB_c_eq : B.card = (K₀.tets.filter (fun t₀ => decide (S₂ ⊆ tetFinset t₀))).length := by
          rw [← hCount4 S₂, ← Finset.card_image_of_injective B hσ_inj]
          congr 1; ext s₄
          simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨b, ⟨h4, hsub⟩, heq⟩ => ⟨heq ▸ hσ_mem b, heq ▸ h4, heq ▸ hsub⟩,
                 fun ⟨hm, h4, hsub⟩ => let ⟨b, hb⟩ := hσ_surj s₄ hm; ⟨b, ⟨hb ▸ h4, hb ▸ hsub⟩, hb⟩⟩
        have hMemAB : ∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔ ∃ a ∈ A, ∃ b ∈ B, s = {a, b} := by
          intro s; rw [hLkMemIff e s, he]
          constructor
          · rintro ⟨F, hF, hsub, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hu1F : S₁ = F.1 := ((hFlagMemOfCard F hIsF S₁).1 hc1).mp
              (hMemFV (hsub (Finset.mem_insert_self u₁ {u₂})))
            have hu2F : S₂ = F.2.2.1 := ((hFlagMemOfCard F hIsF S₂).2.2.1 hc2).mp
              (hMemFV (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))))
            have eq1 : u₁ = v₀ := hσ_inj (hu1F.trans hv₀.symm)
            have eq2 : u₂ = v₂ := hσ_inj (hu2F.trans hv₂.symm)
            rw [hFV, eq1, eq2, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.1]
            exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hv₁ ▸ hu1F.symm ▸ hIsF.2.2.2.2.1,
                hv₁ ▸ hu2F.symm ▸ hIsF.2.2.2.2.2.1, by simp [hv₁, hc1, hIsF.2.1]⟩,
              v₃, Finset.mem_filter.mpr ⟨Finset.mem_univ v₃, by rw [hv₃, hIsF.2.2.2.1],
                hv₃ ▸ hu2F.symm ▸ hIsF.2.2.2.2.2.2⟩, rfl⟩
          · rintro ⟨a, ha, b, hb, rfl⟩
            rcases (Finset.mem_filter.mp ha).2 with ⟨hS1a, haS2, hac⟩
            rcases (Finset.mem_filter.mp hb).2 with ⟨hbc, hS2b⟩
            let F := (S₁, σ a, S₂, σ b)
            have hIsF : IsCombFlag4 F := by
              dsimp [IsCombFlag4, F]; exact ⟨hc1, by omega, hc2, hbc, hS1a, haS2, hS2b⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hσ_mem b⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF u₁ a u₂ b rfl rfl rfl rfl
            exact ⟨F, hF, by rw [hFV]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp,
              by rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.1]⟩
        have hDeg3_0 := hLoc.2.2.2.2.2.1 S₂ hc2 ((hSimp0 S₂).mp hS₂_mem)
        have hRes := toolkit_T1 A B lkEdges hDisjAB hA_c hNodupLk hMemAB
        rcases hDeg3_0 with h1 | h2
        · have hB1 : B.card = 1 := hB_c_eq.trans h1
          have hIsB : ∃ f, K₁.isBdryFace f ∧ e ⊆ f := (hBdry3Iff hc2).mpr ⟨hc2, h1⟩
          exact ⟨(hRes.1 hB1).1, fun _ => (hRes.1 hB1).2, fun hn => False.elim (hn hIsB)⟩
        · have hB2 : B.card = 2 := hB_c_eq.trans h2
          have hNotB : ¬ ∃ f, K₁.isBdryFace f ∧ e ⊆ f := fun hB => by
            have := ((hBdry3Iff hc2).mp hB).2; omega
          exact ⟨(hRes.2 hB2).1, fun hB => False.elim (hNotB hB), fun _ => (hRes.2 hB2).2⟩

      · let A := Finset.univ.filter (fun a : Fin K₁.n => (∅ : Finset (Fin K₀.n)) ⊆ σ a ∧ σ a ⊆ S₁ ∧
          (σ a).card = (∅ : Finset (Fin K₀.n)).card + 1)
        let B := Finset.univ.filter (fun b : Fin K₁.n => (σ b).card = 4 ∧ S₂ ⊆ σ b)
        have hDisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          have hA := (Finset.mem_filter.mp hxA).2.2.2
          have hB := (Finset.mem_filter.mp hxB).2.1
          simp at hA; omega
        have hA_c : A.card = 2 := by
          rw [hCardIntervalAdd1 ∅ S₁ hS₁_mem (Finset.empty_subset S₁), Finset.card_empty, hc1]
        have hB_c_eq : B.card = (K₀.tets.filter (fun t₀ => decide (S₂ ⊆ tetFinset t₀))).length := by
          rw [← hCount4 S₂, ← Finset.card_image_of_injective B hσ_inj]
          congr 1; ext s₄
          simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨b, ⟨h4, hsub⟩, heq⟩ => ⟨heq ▸ hσ_mem b, heq ▸ h4, heq ▸ hsub⟩,
                 fun ⟨hm, h4, hsub⟩ => let ⟨b, hb⟩ := hσ_surj s₄ hm; ⟨b, ⟨hb ▸ h4, hb ▸ hsub⟩, hb⟩⟩
        have hMemAB : ∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔ ∃ a ∈ A, ∃ b ∈ B, s = {a, b} := by
          intro s; rw [hLkMemIff e s, he]
          constructor
          · rintro ⟨F, hF, hsub, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hu1F : S₁ = F.2.1 := ((hFlagMemOfCard F hIsF S₁).2.1 hc1).mp
              (hMemFV (hsub (Finset.mem_insert_self u₁ {u₂})))
            have hu2F : S₂ = F.2.2.1 := ((hFlagMemOfCard F hIsF S₂).2.2.1 hc2).mp
              (hMemFV (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))))
            have eq1 : u₁ = v₁ := hσ_inj (hu1F.trans hv₁.symm)
            have eq2 : u₂ = v₂ := hσ_inj (hu2F.trans hv₂.symm)
            rw [hFV, eq1, eq2, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.1]
            exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Finset.empty_subset _,
                hv₀ ▸ hu1F.symm ▸ hIsF.2.2.2.2.1, by simp [hv₀, hIsF.1]⟩,
              v₃, Finset.mem_filter.mpr ⟨Finset.mem_univ v₃, by rw [hv₃, hIsF.2.2.2.1],
                hv₃ ▸ hu2F.symm ▸ hIsF.2.2.2.2.2.2⟩, rfl⟩
          · rintro ⟨a, ha, b, hb, rfl⟩
            rcases (Finset.mem_filter.mp ha).2 with ⟨_, haS1, hac⟩
            rcases (Finset.mem_filter.mp hb).2 with ⟨hbc, hS2b⟩
            simp only [Finset.card_empty, zero_add] at hac
            let F := (σ a, S₁, S₂, σ b)
            have hIsF : IsCombFlag4 F := ⟨hac, hc1, hc2, hbc, haS1, hS12, hS2b⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hσ_mem b⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF a u₁ u₂ b rfl rfl rfl rfl
            exact ⟨F, hF, by rw [hFV]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp,
              by rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.1]⟩
        have hDeg3_0 := hLoc.2.2.2.2.2.1 S₂ hc2 ((hSimp0 S₂).mp hS₂_mem)
        have hRes := toolkit_T1 A B lkEdges hDisjAB hA_c hNodupLk hMemAB
        rcases hDeg3_0 with h1 | h2
        · have hB1 : B.card = 1 := hB_c_eq.trans h1
          have hIsB : ∃ f, K₁.isBdryFace f ∧ e ⊆ f := (hBdry3Iff hc2).mpr ⟨hc2, h1⟩
          exact ⟨(hRes.1 hB1).1, fun _ => (hRes.1 hB1).2, fun hn => False.elim (hn hIsB)⟩
        · have hB2 : B.card = 2 := hB_c_eq.trans h2
          have hNotB : ¬ ∃ f, K₁.isBdryFace f ∧ e ⊆ f := fun hB => by
            have := ((hBdry3Iff hc2).mp hB).2; omega
          exact ⟨(hRes.2 hB2).1, fun hB => False.elim (hNotB hB), fun _ => (hRes.2 hB2).2⟩

      · let U := Finset.univ.filter (fun u : Fin K₁.n => S₁ ⊆ σ u ∧ σ u ⊆ S₂ ∧ (σ u).card = S₁.card + 1)
        let W := Finset.univ.filter (fun w : Fin K₁.n => S₁ ⊆ σ w ∧ σ w ⊆ S₂ ∧ (σ w).card = 3)
        have hDisjUW : Disjoint U W := by
          rw [Finset.disjoint_left]; intro x hxU hxW
          have hU := (Finset.mem_filter.mp hxU).2.2.2
          have hW := (Finset.mem_filter.mp hxW).2.2.2; omega
        have hU_c : U.card = 3 := by rw [hCardIntervalAdd1 S₁ S₂ hS₂_mem hS12, hc2, hc1]
        have hMem14 : ∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔ ∃ u ∈ U, ∃ w ∈ W, σ u ⊆ σ w ∧ s = {u, w} := by
          intro s; rw [hLkMemIff e s, he]
          constructor
          · rintro ⟨F, hF, hsub, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hu1F : S₁ = F.1 := ((hFlagMemOfCard F hIsF S₁).1 hc1).mp
              (hMemFV (hsub (Finset.mem_insert_self u₁ {u₂})))
            have hu2F : S₂ = F.2.2.2 := ((hFlagMemOfCard F hIsF S₂).2.2.2 hc2).mp
              (hMemFV (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))))
            have eq1 : u₁ = v₀ := hσ_inj (hu1F.trans hv₀.symm)
            have eq2 : u₂ = v₃ := hσ_inj (hu2F.trans hv₃.symm)
            rw [hFV, eq1, eq2, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.1]
            exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hv₁ ▸ hu1F.symm ▸ hIsF.2.2.2.2.1,
                hv₁ ▸ hu2F.symm ▸ (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2),
                by simp [hv₁, hc1, hIsF.2.1]⟩,
              v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ v₂,
                hv₂ ▸ hu1F.symm ▸ (Finset.Subset.trans hIsF.2.2.2.2.1 hIsF.2.2.2.2.2.1),
                hv₂ ▸ hu2F.symm ▸ hIsF.2.2.2.2.2.2, by rw [hv₂, hIsF.2.2.1]⟩,
              by rw [hv₁, hv₂]; exact hIsF.2.2.2.2.2.1, rfl⟩
          · rintro ⟨u, huU, w, hwW, huw, rfl⟩
            rcases (Finset.mem_filter.mp huU).2 with ⟨hS1u, _, huc⟩
            rcases (Finset.mem_filter.mp hwW).2 with ⟨_, hwS2, hwc⟩
            let F := (S₁, σ u, σ w, S₂)
            have hIsF : IsCombFlag4 F := by
              dsimp [IsCombFlag4, F]; exact ⟨hc1, by omega, hwc, hc2, hS1u, huw, hwS2⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hS₂_mem⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF u₁ u w u₂ rfl rfl rfl rfl
            exact ⟨F, hF, by rw [hFV]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp,
              by rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.1]⟩
        have hPair14 : ∀ u ∈ U, ∀ w ∈ W, ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges ↔ σ u ⊆ σ w := by
          intro u hu w hw; rw [hMem14]
          constructor
          · rintro ⟨u', hu', w', hw', hsub, heq⟩
            obtain ⟨rfl, rfl⟩ := pair_disj_inj hDisjUW hu hu' hw hw' heq
            exact hsub
          · intro hsub; exact ⟨u, hu, w, hw, hsub, rfl⟩
        have hDegU : ∀ u ∈ U, (W.filter (fun w => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges)).card = 2 := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨hS1u, huS2, huc⟩
          have hEq : W.filter (fun w => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges) =
              Finset.univ.filter (fun w : Fin K₁.n => σ u ⊆ σ w ∧ σ w ⊆ S₂ ∧ (σ w).card = (σ u).card + 1) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hwW, hs⟩
              have huw := (hPair14 u hu w hwW).mp hs
              rcases (Finset.mem_filter.mp hwW).2 with ⟨_, hwS2, hwc⟩
              exact ⟨huw, hwS2, by omega⟩
            · rintro ⟨huw, hwS2, hwc⟩
              have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
                Finset.Subset.trans hS1u huw, hwS2, by omega⟩
              exact ⟨hwW, (hPair14 u hu w hwW).mpr huw⟩
          rw [hEq, hCardIntervalAdd1 (σ u) S₂ hS₂_mem huS2, hc2, huc, hc1]
        have hDegW : ∀ w ∈ W, (U.filter (fun u => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges)).card = 2 := by
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨hS1w, hwS2, hwc⟩
          have hw_mem : σ w ∈ combManSimps K₀ := hSimp0_down S₂ hS₂_mem (σ w) (Finset.card_pos.mp (by omega)) hwS2
          have hEq : U.filter (fun u => ({u, w} : Finset (Fin K₁.n)) ∈ lkEdges) =
              Finset.univ.filter (fun u : Fin K₁.n => S₁ ⊆ σ u ∧ σ u ⊆ σ w ∧ (σ u).card = S₁.card + 1) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨huU, hs⟩
              exact ⟨(Finset.mem_filter.mp huU).2.1, (hPair14 u huU w hw).mp hs,
                (Finset.mem_filter.mp huU).2.2.2⟩
            · rintro ⟨hS1u, huw, huc⟩
              have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hS1u,
                Finset.Subset.trans huw hwS2, huc⟩
              exact ⟨huU, (hPair14 u huU w hw).mpr huw⟩
          rw [hEq, hCardIntervalAdd1 S₁ (σ w) hw_mem hS1w, hwc, hc1]
        have hStep14 : ∀ x₁ ∈ U, ∀ x₂ ∈ U, x₁ ≠ x₂ →
            ∃ w ∈ W, ({x₁, w} : Finset (Fin K₁.n)) ∈ lkEdges ∧ ({x₂, w} : Finset (Fin K₁.n)) ∈ lkEdges := by
          intro x₁ hx₁ x₂ hx₂ hne
          rcases (Finset.mem_filter.mp hx₁).2 with ⟨hS1_1, hS2_1, hcard_1⟩
          rcases (Finset.mem_filter.mp hx₂).2 with ⟨hS1_2, hS2_2, hcard_2⟩
          let T := σ x₁ ∪ σ x₂
          have hS1_inter : S₁ ⊆ σ x₁ ∩ σ x₂ := Finset.subset_inter hS1_1 hS1_2
          have hinter_sub : σ x₁ ∩ σ x₂ ⊆ σ x₁ := Finset.inter_subset_left
          have h1_le : 1 ≤ (σ x₁ ∩ σ x₂).card := hc1 ▸ Finset.card_le_card hS1_inter
          have hle_2 : (σ x₁ ∩ σ x₂).card ≤ 2 := by
            have := Finset.card_le_card hinter_sub; omega
          have hinter_ne2 : (σ x₁ ∩ σ x₂).card ≠ 2 := by
            intro h2
            have heq1 : σ x₁ ∩ σ x₂ = σ x₁ := Finset.eq_of_subset_of_card_le hinter_sub (by omega)
            have heq2 : σ x₁ ∩ σ x₂ = σ x₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hne (hσ_inj (heq1.symm.trans heq2))
          have hT_card : T.card = 3 := by
            have h := Finset.card_union_add_card_inter (σ x₁) (σ x₂)
            dsimp [T]; omega
          have hT_sub : T ⊆ S₂ := Finset.union_subset hS2_1 hS2_2
          have hT_mem : T ∈ combManSimps K₀ :=
            hSimp0_down S₂ hS₂_mem T (Finset.card_pos.mp (by omega)) hT_sub
          obtain ⟨w, hw_eq⟩ := hσ_surj T hT_mem
          have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
            hw_eq ▸ Finset.Subset.trans hS1_1 Finset.subset_union_left,
            hw_eq ▸ hT_sub, by rw [hw_eq, hT_card]⟩
          exact ⟨w, hwW,
            (hPair14 x₁ hx₁ w hwW).mpr (hw_eq ▸ Finset.subset_union_left),
            (hPair14 x₂ hx₂ w hwW).mpr (hw_eq ▸ Finset.subset_union_right)⟩
        obtain ⟨_, _, _, hConn, hDeg2⟩ := toolkit_T2 U W lkEdges hDisjUW
          (Finset.card_pos.mp (by omega)) hNodupLk
          (fun s hs => by obtain ⟨u, hu, w, hw, _, rfl⟩ := (hMem14 s).mp hs; exact ⟨u, hu, w, hw, rfl⟩)
          hDegU hDegW hStep14
        exact ⟨hConn, fun hB => False.elim (hNoBdry4 hc2 hB), fun _ => hDeg2⟩

      · have hMem34 : ∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔
            ∃ u w : Fin K₁.n, (σ u).card = 1 ∧ (σ w).card = 2 ∧
              σ u ⊆ σ w ∧ σ w ⊆ S₁ ∧ s = {u, w} := by
          intro s; rw [hLkMemIff e s, he]
          constructor
          · rintro ⟨F, hF, hsub, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hu1F : S₁ = F.2.2.1 := ((hFlagMemOfCard F hIsF S₁).2.2.1 hc1).mp
              (hMemFV (hsub (Finset.mem_insert_self u₁ {u₂})))
            have hu2F : S₂ = F.2.2.2 := ((hFlagMemOfCard F hIsF S₂).2.2.2 hc2).mp
              (hMemFV (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))))
            have eq1 : u₁ = v₂ := hσ_inj (hu1F.trans hv₂.symm)
            have eq2 : u₂ = v₃ := hσ_inj (hu2F.trans hv₃.symm)
            rw [hFV, eq1, eq2, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.1]
            exact ⟨v₀, v₁, by rw [hv₀, hIsF.1], by rw [hv₁, hIsF.2.1],
              by rw [hv₀, hv₁]; exact hIsF.2.2.2.2.1,
              by rw [hv₁, hu1F]; exact hIsF.2.2.2.2.2.1, rfl⟩
          · rintro ⟨u, w, hu1, hw2, huw, hwS1, rfl⟩
            let F := (σ u, σ w, S₁, S₂)
            have hIsF : IsCombFlag4 F := ⟨hu1, hw2, hc1, hc2, huw, hwS1, hS12⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hS₂_mem⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF u w u₁ u₂ rfl rfl rfl rfl
            exact ⟨F, hF, by rw [hFV]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp,
              by rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.1]⟩
        obtain ⟨_, _, _, hConn, hDeg2⟩ := hHexCycle S₁ hS₁_mem hc1 lkEdges hNodupLk hMem34
        exact ⟨hConn, fun hB => False.elim (hNoBdry4 hc2 hB), fun _ => hDeg2⟩

      · have hMem12 : ∀ s : Finset (Fin K₁.n), s ∈ lkEdges ↔
            ∃ u w : Fin K₁.n, (σ u).card = 3 ∧ (σ w).card = 4 ∧
              S₂ ⊆ σ u ∧ σ u ⊆ σ w ∧ s = {u, w} := by
          intro s; rw [hLkMemIff e s, he]
          constructor
          · rintro ⟨F, hF, hsub, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hu1F : S₁ = F.1 := ((hFlagMemOfCard F hIsF S₁).1 hc1).mp
              (hMemFV (hsub (Finset.mem_insert_self u₁ {u₂})))
            have hu2F : S₂ = F.2.1 := ((hFlagMemOfCard F hIsF S₂).2.1 hc2).mp
              (hMemFV (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))))
            have eq1 : u₁ = v₀ := hσ_inj (hu1F.trans hv₀.symm)
            have eq2 : u₂ = v₁ := hσ_inj (hu2F.trans hv₁.symm)
            rw [hFV, eq1, eq2, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).1]
            exact ⟨v₂, v₃, by rw [hv₂, hIsF.2.2.1], by rw [hv₃, hIsF.2.2.2.1],
              by rw [hu2F, hv₂]; exact hIsF.2.2.2.2.2.1,
              by rw [hv₂, hv₃]; exact hIsF.2.2.2.2.2.2, rfl⟩
          · rintro ⟨u, w, hu3, hw4, hS2u, huw, rfl⟩
            let F := (S₁, S₂, σ u, σ w)
            have hIsF : IsCombFlag4 F := ⟨hc1, hc2, hu3, hw4, hS12, hS2u, huw⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hσ_mem w⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF u₁ u₂ u w rfl rfl rfl rfl
            exact ⟨F, hF, by rw [hFV]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp,
              by rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).1]⟩
        obtain ⟨_, _, hConn, hBdryRes, hIntRes⟩ := hEdgeSubdivLink S₂ hS₂_mem hc2 lkEdges hNodupLk hMem12
        exact ⟨hConn,
          fun hB => let ⟨h1, h2, _⟩ := hBdryRes (hBdryEq.mp hB); ⟨h1, h2⟩,
          fun hI => (hIntRes (fun hC => hI (hBdryEq.mpr hC))).1⟩

    have hEdgeAll : ∀ e : Finset (Fin K₁.n), e.card = 2 → K₁.isSimplexOf e →
        let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro e he2 hSimpE
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp he2
      have hcomp := ((hSimp1_iff e).mp hSimpE).2 a (he_eq ▸ by simp) b (he_eq ▸ by simp)
      have hne_c : (σ a).card ≠ (σ b).card := by
        intro hceq
        rcases hcomp with hsub | hsub
        · exact hab (hσ_inj (Finset.eq_of_subset_of_card_le hsub (by omega)))
        · exact hab (hσ_inj (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
      rcases lt_or_gt_of_ne hne_c with hlt | hgt
      · exact hEdgeOrdered e a b he_eq hSimpE hlt
      · exact hEdgeOrdered e b a (he_eq.trans (Finset.pair_comm a b)) hSimpE hgt

    have hVertAll : ∀ v : Fin K₁.n,
        let lkTris := (K₁.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkEdgesSet := (Finset.univ : Finset (Finset (Fin K₁.n))).filter
          (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
        let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
        IsSimpleGraphConn lkVerts lkTris ∧
        ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
        ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) →
          (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) := by
      intro v lkTris lkEdgesSet lkVerts
      let S := σ v
      have hS_mem : S ∈ combManSimps K₀ := hσ_mem v
      have hS_bounds := hSimp0_card S hS_mem
      have hBdryEq := hVertBdryCrit v
      have hLkTrisEq : lkTris =
          (K₁.tets.filter (fun t => decide (({v} : Finset (Fin K₁.n)) ⊆ tetFinset t))).map
            (fun t => tetFinset t \ {v}) := by
        dsimp [lkTris]
        congr 1; refine List.filter_congr (fun t _ => ?_)
        simp [Finset.singleton_subset_iff]
      have hNodupTris : lkTris.Nodup := hLkTrisEq ▸ sdiff_list_nodup K₁.tets hK1_nodup {v}
      have hTrisMem : ∀ f : Finset (Fin K₁.n),
          f ∈ lkTris ↔ ∃ F ∈ allFlags, ({v} : Finset (Fin K₁.n)) ⊆ flagVerts F ∧ f = flagVerts F \ {v} :=
        fun f => by rw [hLkTrisEq]; exact hLkMemIff {v} f

      have h4Ranks : S.card = 4 ∨ S.card = 3 ∨ S.card = 2 ∨ S.card = 1 := by omega
      rcases h4Ranks with hS4 | hS3 | hS2 | hS1
      · have hNotBdry : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f := by
          intro hB
          obtain ⟨C, hCB, hsub⟩ := hBdryEq.mp hB
          have := Finset.card_le_card hsub; linarith [hCB.1]
        have hCompleteInS : ∀ X : Finset (Fin K₁.n),
            (∀ u ∈ X, u ≠ v ∧ σ u ⊆ S) →
            (∀ u ∈ X, ∀ w ∈ X, σ u ⊆ σ w ∨ σ w ⊆ σ u) →
            ∃ f ∈ lkTris, X ⊆ f := by
          intro X hXsub hXch
          obtain ⟨s₁, s₂, s₃, hc1, hc2, hc3, h12, h23, h34, hmem⟩ :=
            chain4_complete S hS4 (X.image σ)
              (fun c hc => by
                rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
                exact ⟨((hSimp0 (σ u)).mp (hσ_mem u)).1, (hXsub u hu).2⟩)
              (fun c₁ hc₁ c₂ hc₂ => by
                rcases Finset.mem_image.mp hc₁ with ⟨u₁, hu₁, rfl⟩
                rcases Finset.mem_image.mp hc₂ with ⟨u₂, hu₂, rfl⟩
                exact hXch u₁ hu₁ u₂ hu₂)
          let F := (s₁, s₂, s₃, S)
          have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨⟨hc1, hc2, hc3, hS4, h12, h23, h34⟩, hS_mem⟩
          have hvF : ({v} : Finset _) ⊆ flagVerts F := by
            rw [Finset.singleton_subset_iff, hFlagVertsDef]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [F, S]⟩
          refine ⟨flagVerts F \ {v}, (hTrisMem _).mpr ⟨F, hF, hvF, rfl⟩, fun u hu => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_singleton, hFlagVertsDef, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ u, ?_⟩, (hXsub u hu).1⟩
          dsimp [F]; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hmem (σ u) (Finset.mem_image_of_mem σ hu)

        have hVertsImg : lkVerts.image σ = (S.powerset.erase ∅).erase S := by
          ext s
          simp only [lkVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, Finset.mem_powerset]
          constructor
          · rintro ⟨u, ⟨f, hf, huf⟩, rfl⟩
            obtain ⟨F, hF, hvF, rfl⟩ := (hTrisMem f).mp hf
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            rcases Finset.mem_sdiff.mp huf with ⟨huF, huv⟩
            have hv_in : S = F.2.2.2 := ((hFlagMemOfCard F hIsF S).2.2.2 hS4).mp
              (hMemFV (hvF (Finset.mem_singleton_self v)))
            have hu_in := hMemFV huF
            refine ⟨fun hEq => huv (Finset.mem_singleton.mpr (hσ_inj hEq)),
              Finset.nonempty_iff_ne_empty.mp ((hSimp0 (σ u)).mp (hσ_mem u)).1, ?_⟩
            rw [hv_in]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
            rcases hu_in with h | h | h | h
            · rw [h]; exact Finset.Subset.trans hIsF.2.2.2.2.1
                (Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2)
            · rw [h]; exact Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2
            · rw [h]; exact hIsF.2.2.2.2.2.2
            · exfalso; exact huv (Finset.mem_singleton.mpr (hσ_inj (h.trans hv_in.symm)))
          · rintro ⟨hs_ne_S, hs_ne_emp, hs_sub⟩
            have hs_mem : s ∈ combManSimps K₀ :=
              hSimp0_down S hS_mem s (Finset.nonempty_iff_ne_empty.mpr hs_ne_emp) hs_sub
            obtain ⟨u, hu⟩ := hσ_surj s hs_mem
            obtain ⟨f, hf, huf⟩ := hCompleteInS {u}
              (fun x hx => by
                rw [Finset.mem_singleton.mp hx]
                exact ⟨fun h => hs_ne_S (hu.symm.trans (congrArg σ h)), hu ▸ hs_sub⟩)
              (by simp)
            exact ⟨u, ⟨f, hf, huf (Finset.mem_singleton_self u)⟩, hu⟩

        have hVertsCard : lkVerts.card = 14 := by
          rw [← Finset.card_image_of_injective lkVerts hσ_inj, hVertsImg]
          have hS_ne_emp : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
          have hS_in : S ∈ S.powerset.erase ∅ :=
            Finset.mem_erase.mpr ⟨hS_ne_emp, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
          rw [Finset.card_erase_of_mem hS_in,
              Finset.card_erase_of_mem (Finset.empty_mem_powerset S),
              Finset.card_powerset, hS4]
          norm_num

        have hTrisCard : lkTris.length = 24 := by
          rw [hLkTrisEq, List.length_map, hFilterCount {v}]
          let S₃ := S.powerset.filter (fun s₃ => (∅ : Finset (Fin K₀.n)) ⊆ s₃ ∧ s₃.card + 1 = S.card)
          have hS₃_card : S₃.card = 4 := by
            rw [card_superset_sub_one ∅ S (Finset.empty_subset S), Finset.card_empty, hS4]
          have hEqFl : allFlags.filter (fun F => ({v} : Finset _) ⊆ flagVerts F) =
              S₃.biUnion (fun s₃ =>
                ((s₃.powerset ×ˢ s₃.powerset).filter
                  (fun p => p.1.card = 1 ∧ p.2.card = 2 ∧ p.1 ⊆ p.2)).image
                  (fun p => (p.1, p.2, s₃, S))) := by
            ext F
            simp only [S₃, Finset.singleton_subset_iff, Finset.mem_filter, hFlagsIff, hFlagVertsDef,
              Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powerset,
              Finset.empty_subset, Finset.mem_image, Finset.mem_product]
            constructor
            · rintro ⟨⟨hIsF, _⟩, hv_in⟩
              have hS_eq : S = F.2.2.2 := ((hFlagMemOfCard F hIsF S).2.2.2 hS4).mp hv_in
              rcases F with ⟨s₁, s₂, s₃, s₄⟩
              dsimp only at hS_eq; subst hS_eq
              exact ⟨s₃, ⟨hIsF.2.2.2.2.2.2, by linarith [hIsF.2.2.1, hS4]⟩,
                (s₁, s₂), ⟨⟨Finset.Subset.trans hIsF.2.2.2.2.1 hIsF.2.2.2.2.2.1, hIsF.2.2.2.2.2.1⟩,
                  hIsF.1, hIsF.2.1, hIsF.2.2.2.2.1⟩, rfl⟩
            · rintro ⟨s₃, ⟨hs₃_sub, hs₃_c⟩, ⟨s₁, s₂⟩, ⟨⟨_, hs₂3⟩, hc1, hc2, h12⟩, rfl⟩
              exact ⟨⟨⟨hc1, hc2, show s₃.card = 3 by omega, hS4, h12, hs₂3, hs₃_sub⟩, hS_mem⟩, by simp [S]⟩
          rw [hEqFl, Finset.card_biUnion]
          · trans (∑ _s₃ ∈ S₃, 6)
            · refine Finset.sum_congr rfl (fun s₃ hs₃ => ?_)
              have hs₃_3 : s₃.card = 3 := by
                have hm := (Finset.mem_filter.mp hs₃).2.2; omega
              rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
                    have h1 := (Prod.mk.inj h).1
                    have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
                    exact Prod.ext h1 h2),
                  card_flags12_in_3 s₃ hs₃_3]
            · simp [hS₃_card]
          · intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro F h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm

        have hEdgesCard : lkEdgesSet.card = 36 := by
          let P₁₂ := (S.powerset ×ˢ S.powerset).filter (fun p => p.1.card = 1 ∧ p.2.card = 2 ∧ p.1 ⊆ p.2)
          let P₁₃ := (S.powerset ×ˢ S.powerset).filter (fun p => p.1.card = 1 ∧ p.2.card = 3 ∧ p.1 ⊆ p.2)
          let P₂₃ := (S.powerset ×ˢ S.powerset).filter (fun p => p.1.card = 2 ∧ p.2.card = 3 ∧ p.1 ⊆ p.2)
          have hP12_c : P₁₂.card = 12 := by
            let S₁_set := S.powerset.filter (fun a =>
              (∅ : Finset (Fin K₀.n)) ⊆ a ∧ a.card = (∅ : Finset (Fin K₀.n)).card + 1)
            have hS1_c : S₁_set.card = 4 := by
              rw [card_superset_add_one ∅ S (Finset.empty_subset S), Finset.card_empty, hS4]
            have hEq : P₁₂ = S₁_set.biUnion (fun a =>
                (S.powerset.filter (fun b => a ⊆ b ∧ b.card = a.card + 1)).image (fun b => (a, b))) := by
              ext ⟨a, b⟩
              simp only [P₁₂, S₁_set, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
                Finset.empty_subset, true_and, Finset.card_empty, zero_add, Finset.mem_biUnion,
                Finset.mem_image]
              constructor
              · rintro ⟨⟨haS, hbS⟩, ha1, hb2, hab⟩
                exact ⟨a, ⟨haS, ha1⟩, b, ⟨hbS, hab, by omega⟩, rfl⟩
              · rintro ⟨a', ⟨ha'S, ha'1⟩, b', ⟨hb'S, ha'b', hb'c⟩, heq⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                exact ⟨⟨ha'S, hb'S⟩, ha'1, by omega, ha'b'⟩
            rw [hEq, Finset.card_biUnion]
            · trans (∑ _a ∈ S₁_set, 3)
              · refine Finset.sum_congr rfl (fun a ha => ?_)
                rcases (Finset.mem_filter.mp ha) with ⟨ha_pow, _, ha1⟩
                simp only [Finset.card_empty, zero_add] at ha1
                rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                    card_superset_add_one a S (Finset.mem_powerset.mp ha_pow), hS4, ha1]
              · simp [hS1_c]
            · intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
              exact hne (Prod.mk.inj heq).1.symm
          have hP13_c : P₁₃.card = 12 := by
            let S₁_set := S.powerset.filter (fun a =>
              (∅ : Finset (Fin K₀.n)) ⊆ a ∧ a.card = (∅ : Finset (Fin K₀.n)).card + 1)
            have hS1_c : S₁_set.card = 4 := by
              rw [card_superset_add_one ∅ S (Finset.empty_subset S), Finset.card_empty, hS4]
            have hEq : P₁₃ = S₁_set.biUnion (fun a =>
                (S.powerset.filter (fun b => a ⊆ b ∧ b.card + 1 = S.card)).image (fun b => (a, b))) := by
              ext ⟨a, b⟩
              simp only [P₁₃, S₁_set, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
                Finset.empty_subset, true_and, Finset.card_empty, zero_add, Finset.mem_biUnion,
                Finset.mem_image, hS4]
              constructor
              · rintro ⟨⟨haS, hbS⟩, ha1, hb3, hab⟩
                exact ⟨a, ⟨haS, ha1⟩, b, ⟨hbS, hab, by omega⟩, rfl⟩
              · rintro ⟨a', ⟨ha'S, ha'1⟩, b', ⟨hb'S, ha'b', hb'c⟩, heq⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                exact ⟨⟨ha'S, hb'S⟩, ha'1, by omega, ha'b'⟩
            rw [hEq, Finset.card_biUnion]
            · trans (∑ _a ∈ S₁_set, 3)
              · refine Finset.sum_congr rfl (fun a ha => ?_)
                rcases (Finset.mem_filter.mp ha) with ⟨ha_pow, _, ha1⟩
                simp only [Finset.card_empty, zero_add] at ha1
                rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
                    card_superset_sub_one a S (Finset.mem_powerset.mp ha_pow), hS4, ha1]
              · simp [hS1_c]
            · intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
              exact hne (Prod.mk.inj heq).1.symm
          have hP23_c : P₂₃.card = 12 := by
            let S₃_set := S.powerset.filter (fun b => (∅ : Finset (Fin K₀.n)) ⊆ b ∧ b.card + 1 = S.card)
            have hS3_c : S₃_set.card = 4 := by
              rw [card_superset_sub_one ∅ S (Finset.empty_subset S), Finset.card_empty, hS4]
            have hEq : P₂₃ = S₃_set.biUnion (fun b =>
                (b.powerset.filter (fun a => (∅ : Finset (Fin K₀.n)) ⊆ a ∧ a.card + 1 = b.card)).image
                  (fun a => (a, b))) := by
              ext ⟨a, b⟩
              simp only [P₂₃, S₃_set, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
                Finset.empty_subset, true_and, Finset.mem_biUnion, Finset.mem_image, hS4]
              constructor
              · rintro ⟨⟨_, hbS⟩, ha2, hb3, hab⟩
                exact ⟨b, ⟨hbS, by omega⟩, a, ⟨hab, by omega⟩, rfl⟩
              · rintro ⟨b', ⟨hb'S, hb'c⟩, a', ⟨ha'b', ha'c⟩, heq⟩
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                exact ⟨⟨Finset.Subset.trans ha'b' hb'S, hb'S⟩, by omega, by omega, ha'b'⟩
            rw [hEq, Finset.card_biUnion]
            · trans (∑ _b ∈ S₃_set, 3)
              · refine Finset.sum_congr rfl (fun b hb => ?_)
                have hb3 : b.card = 3 := by
                  have hm := (Finset.mem_filter.mp hb).2.2; omega
                rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                    card_superset_sub_one ∅ b (Finset.empty_subset b), Finset.card_empty, hb3]
              · simp [hS3_c]
            · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
              exact hne (Prod.mk.inj heq).2.symm
          let P_all := P₁₂ ∪ P₁₃ ∪ P₂₃
          have hDisj12_13 : Disjoint P₁₂ P₁₃ := by
            rw [Finset.disjoint_left]; intro p h1 h2
            have := (Finset.mem_filter.mp h1).2.2.1
            have := (Finset.mem_filter.mp h2).2.2.1; omega
          have hDisj123_23 : Disjoint (P₁₂ ∪ P₁₃) P₂₃ := by
            rw [Finset.disjoint_left]; intro p h12 h3
            have := (Finset.mem_filter.mp h3).2.1
            rcases Finset.mem_union.mp h12 with h1 | h2
            · have := (Finset.mem_filter.mp h1).2.1; omega
            · have := (Finset.mem_filter.mp h2).2.1; omega
          have hPall_c : P_all.card = 36 := by
            dsimp [P_all]
            rw [Finset.card_union_of_disjoint hDisj123_23,
                Finset.card_union_of_disjoint hDisj12_13, hP12_c, hP13_c, hP23_c]
          have hEdgesImg : lkEdgesSet.image (fun s => s.image σ) =
              P_all.image (fun p => ({p.1, p.2} : Finset (Finset (Fin K₀.n)))) := by
            ext E
            simp only [lkEdgesSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s, ⟨hs2, f, hf, hsf⟩, rfl⟩
              obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs2
              have hxV : x ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ x, f, hf, hsf (by simp)⟩
              have hyV : y ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ y, f, hf, hsf (by simp)⟩
              have hx_in : σ x ∈ (S.powerset.erase ∅).erase S :=
                hVertsImg ▸ Finset.mem_image_of_mem σ hxV
              have hy_in : σ y ∈ (S.powerset.erase ∅).erase S :=
                hVertsImg ▸ Finset.mem_image_of_mem σ hyV
              have hx_sub : σ x ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_in).2).2
              have hy_sub : σ y ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy_in).2).2
              have hx_c : 1 ≤ (σ x).card ∧ (σ x).card ≤ 3 := by
                have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_in).2).1
                have hneS := (Finset.mem_erase.mp hx_in).1
                have hle4 := hS4 ▸ Finset.card_le_card hx_sub
                have hlt4 : (σ x).card ≠ 4 := fun h => hneS (Finset.eq_of_subset_of_card_le hx_sub (by omega))
                exact ⟨(Finset.nonempty_iff_ne_empty.mpr hne0).card_pos, by omega⟩
              have hy_c : 1 ≤ (σ y).card ∧ (σ y).card ≤ 3 := by
                have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_in).2).1
                have hneS := (Finset.mem_erase.mp hy_in).1
                have hle4 := hS4 ▸ Finset.card_le_card hy_sub
                have hlt4 : (σ y).card ≠ 4 := fun h => hneS (Finset.eq_of_subset_of_card_le hy_sub (by omega))
                exact ⟨(Finset.nonempty_iff_ne_empty.mpr hne0).card_pos, by omega⟩
              obtain ⟨F, hF, _, rfl⟩ := (hTrisMem f).mp hf
              have hSimpXY : K₁.isSimplexOf ({x, y} : Finset (Fin K₁.n)) := by
                obtain ⟨t₁, ht₁, hEqT⟩ := (hS4_iff (flagVerts F)).mpr ⟨F, hF, rfl⟩
                exact ⟨⟨x, by simp⟩, t₁, ht₁,
                  Finset.Subset.trans hsf (Finset.Subset.trans Finset.sdiff_subset (hEqT.symm ▸ Finset.Subset.rfl))⟩
              have hch := ((hSimp1_iff {x, y}).mp hSimpXY).2 x (by simp) y (by simp)
              have hc_ne : (σ x).card ≠ (σ y).card := fun h => by
                rcases hch with h1 | h1
                · exact hxy (hσ_inj (Finset.eq_of_subset_of_card_le h1 (by omega)))
                · exact hxy (hσ_inj (Finset.eq_of_subset_of_card_le h1 (by omega)).symm)
              rcases lt_or_gt_of_ne hc_ne with hlt_c | hgt_c
              · have hsub_xy : σ x ⊆ σ y := chain_le_imp_subset hch (le_of_lt hlt_c)
                refine ⟨(σ x, σ y), ?_, by simp⟩
                dsimp [P_all, P₁₂, P₁₃, P₂₃]
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
                rcases (by omega : ((σ x).card = 1 ∧ (σ y).card = 2) ∨
                    ((σ x).card = 1 ∧ (σ y).card = 3) ∨ ((σ x).card = 2 ∧ (σ y).card = 3)) with
                  ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (Or.inl ⟨⟨hx_sub, hy_sub⟩, h1, h2, hsub_xy⟩)
                · exact Or.inl (Or.inr ⟨⟨hx_sub, hy_sub⟩, h1, h2, hsub_xy⟩)
                · exact Or.inr ⟨⟨hx_sub, hy_sub⟩, h1, h2, hsub_xy⟩
              · have hsub_yx : σ y ⊆ σ x := chain_le_imp_subset hch.symm (le_of_lt hgt_c)
                refine ⟨(σ y, σ x), ?_, by simp [Finset.pair_comm]⟩
                dsimp [P_all, P₁₂, P₁₃, P₂₃]
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
                rcases (by omega : ((σ y).card = 1 ∧ (σ x).card = 2) ∨
                    ((σ y).card = 1 ∧ (σ x).card = 3) ∨ ((σ y).card = 2 ∧ (σ x).card = 3)) with
                  ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (Or.inl ⟨⟨hy_sub, hx_sub⟩, h1, h2, hsub_yx⟩)
                · exact Or.inl (Or.inr ⟨⟨hy_sub, hx_sub⟩, h1, h2, hsub_yx⟩)
                · exact Or.inr ⟨⟨hy_sub, hx_sub⟩, h1, h2, hsub_yx⟩
            · rintro ⟨⟨A, B⟩, hp, rfl⟩
              have hp_props : A ⊆ S ∧ B ⊆ S ∧ 1 ≤ A.card ∧ A.card < B.card ∧ B.card ≤ 3 ∧ A ⊆ B := by
                dsimp [P_all, P₁₂, P₁₃, P₂₃] at hp
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
                rcases hp with (⟨⟨hAS, hBS⟩, h1, h2, hAB⟩ | ⟨⟨hAS, hBS⟩, h1, h2, hAB⟩) | ⟨⟨hAS, hBS⟩, h1, h2, hAB⟩ <;>
                  exact ⟨hAS, hBS, by omega, by omega, by omega, hAB⟩
              rcases hp_props with ⟨hAS, hBS, hA_ge1, hAB_lt, hB_le3, hAB⟩
              obtain ⟨uA, huA⟩ := hσ_surj A (hSimp0_down S hS_mem A (Finset.card_pos.mp (by omega)) hAS)
              obtain ⟨uB, huB⟩ := hσ_surj B (hSimp0_down S hS_mem B (Finset.card_pos.mp (by omega)) hBS)
              have huAB_ne : uA ≠ uB := fun h => by
                have := congrArg (fun u => (σ u).card) h; rw [huA, huB] at this; omega
              obtain ⟨f, hf, hsub_f⟩ := hCompleteInS {uA, uB}
                (fun u hu => by
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact ⟨fun h => by have := congrArg (fun x => (σ x).card) h; rw [huA] at this; dsimp [S] at hS4; omega,
                      huA ▸ hAS⟩
                  · rw [Finset.mem_singleton.mp hu']
                    exact ⟨fun h => by have := congrArg (fun x => (σ x).card) h; rw [huB] at this; dsimp [S] at hS4; omega,
                      huB ▸ hBS⟩)
                (fun x hx y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
                    simp [huA, huB, hAB])
              exact ⟨{uA, uB}, ⟨Finset.card_pair huAB_ne, f, hf, hsub_f⟩, by simp [huA, huB]⟩
          have hImgInj : Set.InjOn (fun s : Finset (Fin K₁.n) => s.image σ) lkEdgesSet := by
            intro s₁ _ s₂ _ heq
            dsimp only at heq; ext u
            constructor
            · intro hu
              have hm : σ u ∈ s₂.image σ := heq ▸ Finset.mem_image_of_mem σ hu
              rcases Finset.mem_image.mp hm with ⟨w, hw, hwu⟩
              rwa [← hσ_inj hwu]
            · intro hu
              have hm : σ u ∈ s₁.image σ := heq.symm ▸ Finset.mem_image_of_mem σ hu
              rcases Finset.mem_image.mp hm with ⟨w, hw, hwu⟩
              rwa [← hσ_inj hwu]
          have hPairInj : Set.InjOn (fun p : Finset (Fin K₀.n) × Finset (Fin K₀.n) =>
              ({p.1, p.2} : Finset (Finset (Fin K₀.n)))) P_all := by
            rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
            dsimp only at heq
            have hlt1 : A₁.card < B₁.card := by
              have hp₁' : (A₁, B₁) ∈ P_all := Finset.mem_coe.mp hp₁
              dsimp only [P_all, P₁₂, P₁₃, P₂₃] at hp₁'
              simp only [Finset.mem_union, Finset.mem_filter] at hp₁'
              rcases hp₁' with (⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩) | ⟨_, h1, h2, _⟩ <;> omega
            have hlt2 : A₂.card < B₂.card := by
              have hp₂' : (A₂, B₂) ∈ P_all := Finset.mem_coe.mp hp₂
              dsimp only [P_all, P₁₂, P₁₃, P₂₃] at hp₂'
              simp only [Finset.mem_union, Finset.mem_filter] at hp₂'
              rcases hp₂' with (⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩) | ⟨_, h1, h2, _⟩ <;> omega
            have hA1_in : A₁ ∈ ({A₂, B₂} : Finset _) := heq ▸ Finset.mem_insert_self A₁ {B₁}
            have hB1_in : B₁ ∈ ({A₂, B₂} : Finset _) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₁)
            have hA2_in : A₂ ∈ ({A₁, B₁} : Finset _) := heq.symm ▸ Finset.mem_insert_self A₂ {B₂}
            have hB2_in : B₂ ∈ ({A₁, B₁} : Finset _) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA1_in hB1_in hA2_in hB2_in
            have eqA : A₁ = A₂ := by
              rcases hA1_in with rfl | rfl
              · rfl
              · rcases hA2_in with rfl | rfl <;> [rfl; (exfalso; omega)]
            have eqB : B₁ = B₂ := by
              rcases hB1_in with rfl | rfl
              · rcases hB2_in with rfl | rfl <;> [(exfalso; omega); rfl]
              · rfl
            rw [eqA, eqB]
          rw [← Finset.card_image_of_injOn hImgInj, hEdgesImg, Finset.card_image_of_injOn hPairInj, hPall_c]

        have hConn4 : IsSimpleGraphConn lkVerts lkTris := by
          obtain ⟨a₀, ha₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          obtain ⟨u₀, hu₀⟩ := hσ_surj {a₀} (hSimp0_down S hS_mem {a₀} (Finset.singleton_nonempty a₀)
            (Finset.singleton_subset_iff.mpr ha₀S))
          have hu₀_V : u₀ ∈ lkVerts := by
            have hm : ({a₀} : Finset _) ∈ lkVerts.image σ := by
              rw [hVertsImg]
              simp only [Finset.mem_erase, Finset.mem_powerset, Finset.singleton_subset_iff]
              refine ⟨fun h => ?_, Finset.singleton_ne_empty a₀, ha₀S⟩
              have := congrArg Finset.card h; simp [hS4] at this
            rcases Finset.mem_image.mp hm with ⟨u', hu', heq⟩
            exact (hσ_inj (heq.trans hu₀.symm)) ▸ hu'
          have hToU0 : ∀ u ∈ lkVerts,
              Relation.ReflTransGen (fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f) u₀ u := by
            intro u hu
            have hu_in : σ u ∈ (S.powerset.erase ∅).erase S :=
              hVertsImg ▸ Finset.mem_image_of_mem σ hu
            have hu_ne_S : σ u ≠ S := (Finset.mem_erase.mp hu_in).1
            have hu_ne_0 : σ u ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_in).2).1
            have hu_sub : σ u ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu_in).2).2
            have hu_ne_v : u ≠ v := fun h => hu_ne_S (congrArg σ h)
            have hu₀_ne_v : u₀ ≠ v := fun h => by
              have := congrArg (fun x => (σ x).card) h; rw [hu₀] at this; dsimp [S] at hS4; simp [hS4] at this
            by_cases ha_in : a₀ ∈ σ u
            · obtain ⟨f, hf, hsub_f⟩ := hCompleteInS {u₀, u}
                (fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact ⟨hu₀_ne_v, hu₀ ▸ Finset.singleton_subset_iff.mpr ha₀S⟩
                  · rw [Finset.mem_singleton.mp hx']; exact ⟨hu_ne_v, hu_sub⟩)
                (fun x hx y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
                    simp [hu₀, Finset.singleton_subset_iff, ha_in])
              exact Relation.ReflTransGen.single ⟨f, hf, hsub_f (by simp), hsub_f (by simp)⟩
            · obtain ⟨b, hb_u⟩ := Finset.nonempty_iff_ne_empty.mpr hu_ne_0
              have hbS : b ∈ S := hu_sub hb_u
              have hab_ne : a₀ ≠ b := fun h => ha_in (h ▸ hb_u)
              obtain ⟨ub, hub⟩ := hσ_surj {b} (hSimp0_down S hS_mem {b} (Finset.singleton_nonempty b)
                (Finset.singleton_subset_iff.mpr hbS))
              obtain ⟨uab, huab⟩ := hσ_surj {a₀, b} (hSimp0_down S hS_mem {a₀, b} ⟨a₀, by simp⟩
                (Finset.insert_subset_iff.mpr ⟨ha₀S, Finset.singleton_subset_iff.mpr hbS⟩))
              have hub_ne_v : ub ≠ v := fun h => by
                have := congrArg (fun x => (σ x).card) h; rw [hub] at this; dsimp [S] at hS4; simp [hS4] at this
              have huab_ne_v : uab ≠ v := fun h => by
                have := congrArg (fun x => (σ x).card) h
                rw [huab, Finset.card_pair hab_ne] at this; dsimp [S] at hS4; omega
              obtain ⟨f1, hf1, hsub1⟩ := hCompleteInS {u₀, uab}
                (fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact ⟨hu₀_ne_v, hu₀ ▸ Finset.singleton_subset_iff.mpr ha₀S⟩
                  · rw [Finset.mem_singleton.mp hx']
                    exact ⟨huab_ne_v, huab ▸ Finset.insert_subset_iff.mpr ⟨ha₀S, Finset.singleton_subset_iff.mpr hbS⟩⟩)
                (fun x hx y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hu₀, huab])
              obtain ⟨f2, hf2, hsub2⟩ := hCompleteInS {uab, ub}
                (fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact ⟨huab_ne_v, huab ▸ Finset.insert_subset_iff.mpr ⟨ha₀S, Finset.singleton_subset_iff.mpr hbS⟩⟩
                  · rw [Finset.mem_singleton.mp hx']
                    exact ⟨hub_ne_v, hub ▸ Finset.singleton_subset_iff.mpr hbS⟩)
                (fun x hx y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hub, huab])
              obtain ⟨f3, hf3, hsub3⟩ := hCompleteInS {ub, u}
                (fun x hx => by
                  rcases Finset.mem_insert.mp hx with rfl | hx'
                  · exact ⟨hub_ne_v, hub ▸ Finset.singleton_subset_iff.mpr hbS⟩
                  · rw [Finset.mem_singleton.mp hx']; exact ⟨hu_ne_v, hu_sub⟩)
                (fun x hx y hy => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
                    simp [hub, Finset.singleton_subset_iff, hb_u])
              exact rtg_three (b := uab) (c := ub)
                ⟨f1, hf1, hsub1 (by simp), hsub1 (by simp)⟩
                ⟨f2, hf2, hsub2 (by simp), hsub2 (by simp)⟩
                ⟨f3, hf3, hsub3 (by simp), hsub3 (by simp)⟩
          refine ⟨⟨u₀, hu₀_V⟩, fun x hx y hy => ?_⟩
          exact (rtg_symm (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) (hToU0 x hx)).trans (hToU0 y hy)

        refine ⟨hConn4, fun hB => False.elim (hNotBdry hB), fun _ => ?_⟩
        rw [hVertsCard, hEdgesCard, hTrisCard]; norm_num

      · have hBdry3 : (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) ↔ K₀.isBdryFace S := by
          rw [hBdryEq]
          constructor
          · rintro ⟨C, hCB, hsub⟩
            have hEqC : σ v = C := Finset.eq_of_subset_of_card_le hsub
              (by change (σ v).card = 3 at hS3; linarith [hCB.1])
            change K₀.isBdryFace (σ v); rwa [hEqC]
          · intro hBS; exact ⟨S, hBS, Finset.Subset.rfl⟩
        let A := Finset.univ.filter (fun a : Fin K₁.n => (σ a).card = 4 ∧ S ⊆ σ a)
        let U₁ := Finset.univ.filter (fun u : Fin K₁.n => (σ u).card = 1 ∧ σ u ⊆ S)
        let W₂ := Finset.univ.filter (fun w : Fin K₁.n => (σ w).card = 2 ∧ σ w ⊆ S)
        let G_V := U₁ ∪ W₂
        let G_E := ((U₁ ×ˢ W₂).filter (fun p => σ p.1 ⊆ σ p.2)).image
          (fun p => ({p.1, p.2} : Finset (Fin K₁.n)))
        have hHex := hHexCycle S hS_mem hS3 G_E.toList (Finset.nodup_toList G_E) (fun s => by
          rw [Finset.mem_toList]
          simp only [G_E, U₁, W₂, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨u, w⟩, ⟨⟨⟨hu1, _⟩, ⟨hw2, hwS⟩⟩, huw⟩, heq⟩
            exact ⟨u, w, hu1, hw2, huw, hwS, heq.symm⟩
          · rintro ⟨u, w, hu1, hw2, huw, hwS, rfl⟩
            exact ⟨(u, w), ⟨⟨⟨hu1, Finset.Subset.trans huw hwS⟩, ⟨hw2, hwS⟩⟩, huw⟩, rfl⟩)
        have hGE_ne : G_E.Nonempty := by
          rcases hHex with ⟨hNeL, _⟩
          obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hNeL
          exact ⟨e, Finset.mem_toList.mp he⟩
        have hGV_eq : G_V = Finset.univ.filter (fun u : Fin K₁.n => ∃ e ∈ G_E, u ∈ e) := by
          dsimp only [G_V, U₁, W₂]
          simpa only [Finset.mem_toList] using hHex.2.1.symm
        have hGV_eq_GE : G_V.card = G_E.card := by
          have hc := hHex.2.2.1
          have hV := hHex.2.1
          dsimp only [G_V, U₁, W₂] at hV ⊢
          rw [← hV, hc, Finset.length_toList]
        have hDisjAG : Disjoint A G_V := by
          rw [Finset.disjoint_left]; intro a ha hg
          have ha4 := (Finset.mem_filter.mp ha).2.1
          rcases Finset.mem_union.mp hg with h1 | h2
          · have := (Finset.mem_filter.mp h1).2.1; omega
          · have := (Finset.mem_filter.mp h2).2.1; omega
        have hGE_props : ∀ e ∈ G_E, e.card = 2 ∧ e ⊆ G_V := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨⟨u, w⟩, hp, rfl⟩
          rcases Finset.mem_filter.mp hp with ⟨hprod, _⟩
          rcases Finset.mem_product.mp hprod with ⟨hu, hw⟩
          have hne : u ≠ w := fun h => by
            have h1 := (Finset.mem_filter.mp hu).2.1
            have h2 := (Finset.mem_filter.mp hw).2.1
            dsimp only at h1 h2; rw [h] at h1; omega
          exact ⟨Finset.card_pair hne, Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_left _ hu, Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hw)⟩⟩
        have hA_c_eq : A.card = (K₀.tets.filter (fun t₀ => decide (S ⊆ tetFinset t₀))).length := by
          rw [← hCount4 S, ← Finset.card_image_of_injective A hσ_inj]
          congr 1; ext s₄
          simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ⟨h4, hsub⟩, heq⟩ => ⟨heq ▸ hσ_mem a, heq ▸ h4, heq ▸ hsub⟩,
                 fun ⟨hm, h4, hsub⟩ => let ⟨a, ha⟩ := hσ_surj s₄ hm; ⟨a, ⟨ha ▸ h4, ha ▸ hsub⟩, ha⟩⟩
        have hDeg3_0 := hLoc.2.2.2.2.2.1 S hS3 ((hSimp0 S).mp hS_mem)
        have hA_ne : A.Nonempty := by
          rcases hDeg3_0 with h1 | h2 <;> exact Finset.card_pos.mp (by omega)
        have hMemT4 : ∀ f : Finset (Fin K₁.n), f ∈ lkTris ↔ ∃ a ∈ A, ∃ e ∈ G_E, f = insert a e := by
          intro f; rw [hTrisMem]
          constructor
          · rintro ⟨F, hF, hvF, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hv_eq : S = F.2.2.1 := ((hFlagMemOfCard F hIsF S).2.2.1 hS3).mp
              (hMemFV (hvF (Finset.mem_singleton_self v)))
            have eq_v : v = v₂ := hσ_inj (hv_eq.trans hv₂.symm)
            rw [hFV, eq_v, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.2.2.2.1]
            have hv₃A : v₃ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v₃,
              by rw [hv₃, hIsF.2.2.2.1], by rw [hv_eq, hv₃]; exact hIsF.2.2.2.2.2.2⟩
            have hv₀1 : v₀ ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀,
              by rw [hv₀, hIsF.1], by rw [hv₀, hv_eq]; exact Finset.Subset.trans hIsF.2.2.2.2.1 hIsF.2.2.2.2.2.1⟩
            have hv₁2 : v₁ ∈ W₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₁,
              by rw [hv₁, hIsF.2.1], by rw [hv₁, hv_eq]; exact hIsF.2.2.2.2.2.1⟩
            have heG : ({v₀, v₁} : Finset _) ∈ G_E := Finset.mem_image.mpr
              ⟨(v₀, v₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₀1, hv₁2⟩,
                by rw [hv₀, hv₁]; exact hIsF.2.2.2.2.1⟩, rfl⟩
            exact ⟨v₃, hv₃A, {v₀, v₁}, heG, by ext x; simp; tauto⟩
          · rintro ⟨a, haA, e, heG, rfl⟩
            rcases (Finset.mem_filter.mp haA).2 with ⟨ha4, hSa⟩
            rcases Finset.mem_image.mp heG with ⟨⟨u, w⟩, hp, rfl⟩
            rcases Finset.mem_filter.mp hp with ⟨hprod, huw⟩
            rcases Finset.mem_product.mp hprod with ⟨hu1, hw2⟩
            rcases (Finset.mem_filter.mp hu1).2 with ⟨huc, _⟩
            rcases (Finset.mem_filter.mp hw2).2 with ⟨hwc, hwS⟩
            let F := (σ u, σ w, S, σ a)
            have hIsF : IsCombFlag4 F := ⟨huc, hwc, hS3, ha4, huw, hwS, hSa⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hσ_mem a⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF u w v a rfl rfl rfl rfl
            refine ⟨F, hF, by rw [hFV]; simp, ?_⟩
            rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.2.2.2.1]
            ext x; simp; tauto
        obtain ⟨hConn, hChi⟩ := toolkit_T4 A G_V G_E lkTris hDisjAG hA_ne hGE_ne hGE_props hGV_eq hNodupTris hMemT4
        rw [hGV_eq_GE, sub_self, mul_zero, add_zero] at hChi
        refine ⟨hConn, fun hB => ?_, fun hNB => ?_⟩
        · have h1 : A.card = 1 := hA_c_eq.trans (hBdry3.mp hB).2
          rw [hChi, h1]; rfl
        · have hNotBS : ¬ K₀.isBdryFace S := fun hBS => hNB (hBdry3.mpr hBS)
          rcases hDeg3_0 with h1 | h2
          · exact False.elim (hNotBS ⟨hS3, h1⟩)
          · have hA2 : A.card = 2 := hA_c_eq.trans h2
            rw [hChi, hA2]; rfl

      · let A := Finset.univ.filter (fun a : Fin K₁.n =>
          (∅ : Finset (Fin K₀.n)) ⊆ σ a ∧ σ a ⊆ S ∧ (σ a).card = (∅ : Finset (Fin K₀.n)).card + 1)
        have hA_c : A.card = 2 := by
          rw [hCardIntervalAdd1 ∅ S hS_mem (Finset.empty_subset S), Finset.card_empty, hS2]
        let U₃ := Finset.univ.filter (fun u : Fin K₁.n => (σ u).card = 3 ∧ S ⊆ σ u)
        let W₄ := Finset.univ.filter (fun w : Fin K₁.n => (σ w).card = 4 ∧ S ⊆ σ w)
        let G_V := U₃ ∪ W₄
        let G_E := ((U₃ ×ˢ W₄).filter (fun p => σ p.1 ⊆ σ p.2)).image
          (fun p => ({p.1, p.2} : Finset (Fin K₁.n)))
        have hSubL := hEdgeSubdivLink S hS_mem hS2 G_E.toList (Finset.nodup_toList G_E) (fun s => by
          rw [Finset.mem_toList]
          simp only [G_E, U₃, W₄, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨u, w⟩, ⟨⟨⟨hu3, hSu⟩, ⟨hw4, _⟩⟩, huw⟩, heq⟩
            exact ⟨u, w, hu3, hw4, hSu, huw, heq.symm⟩
          · rintro ⟨u, w, hu3, hw4, hSu, huw, rfl⟩
            exact ⟨(u, w), ⟨⟨⟨hu3, hSu⟩, ⟨hw4, Finset.Subset.trans hSu huw⟩⟩, huw⟩, rfl⟩)
        have hGE_ne : G_E.Nonempty := by
          obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hSubL.1
          exact ⟨e, Finset.mem_toList.mp he⟩
        have hGV_eq : G_V = Finset.univ.filter (fun u : Fin K₁.n => ∃ e ∈ G_E, u ∈ e) := by
          dsimp only [G_V, U₃, W₄]
          simpa only [Finset.mem_toList] using hSubL.2.1.symm
        have hDisjAG : Disjoint A G_V := by
          rw [Finset.disjoint_left]; intro a ha hg
          have ha1 := (Finset.mem_filter.mp ha).2.2.2
          simp at ha1
          rcases Finset.mem_union.mp hg with h1 | h2
          · have := (Finset.mem_filter.mp h1).2.1; omega
          · have := (Finset.mem_filter.mp h2).2.1; omega
        have hGE_props : ∀ e ∈ G_E, e.card = 2 ∧ e ⊆ G_V := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨⟨u, w⟩, hp, rfl⟩
          rcases Finset.mem_filter.mp hp with ⟨hprod, _⟩
          rcases Finset.mem_product.mp hprod with ⟨hu, hw⟩
          have hne : u ≠ w := fun h => by
            have h1 := (Finset.mem_filter.mp hu).2.1
            have h2 := (Finset.mem_filter.mp hw).2.1
            dsimp only at h1 h2; rw [h] at h1; omega
          exact ⟨Finset.card_pair hne, Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_left _ hu, Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hw)⟩⟩
        have hMemT4 : ∀ f : Finset (Fin K₁.n), f ∈ lkTris ↔ ∃ a ∈ A, ∃ e ∈ G_E, f = insert a e := by
          intro f; rw [hTrisMem]
          constructor
          · rintro ⟨F, hF, hvF, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨v₀, v₁, v₂, v₃, hv₀, hv₁, hv₂, hv₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v₀ v₁ v₂ v₃ hv₀ hv₁ hv₂ hv₃
            have hv_eq : S = F.2.1 := ((hFlagMemOfCard F hIsF S).2.1 hS2).mp
              (hMemFV (hvF (Finset.mem_singleton_self v)))
            have eq_v : v = v₁ := hσ_inj (hv_eq.trans hv₁.symm)
            rw [hFV, eq_v, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.2.2.1]
            have hv₀A : v₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀,
              Finset.empty_subset _, by rw [hv₀, hv_eq]; exact hIsF.2.2.2.2.1,
              by simp [hv₀, hIsF.1]⟩
            have hv₂3 : v₂ ∈ U₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₂,
              by rw [hv₂, hIsF.2.2.1], by rw [hv_eq, hv₂]; exact hIsF.2.2.2.2.2.1⟩
            have hv₃4 : v₃ ∈ W₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₃,
              by rw [hv₃, hIsF.2.2.2.1],
              by rw [hv_eq, hv₃]; exact Finset.Subset.trans hIsF.2.2.2.2.2.1 hIsF.2.2.2.2.2.2⟩
            have heG : ({v₂, v₃} : Finset _) ∈ G_E := Finset.mem_image.mpr
              ⟨(v₂, v₃), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₂3, hv₃4⟩,
                by rw [hv₂, hv₃]; exact hIsF.2.2.2.2.2.2⟩, rfl⟩
            exact ⟨v₀, hv₀A, {v₂, v₃}, heG, rfl⟩
          · rintro ⟨a, haA, e, heG, rfl⟩
            rcases (Finset.mem_filter.mp haA).2 with ⟨_, haS, hac⟩
            simp only [Finset.card_empty, zero_add] at hac
            rcases Finset.mem_image.mp heG with ⟨⟨u, w⟩, hp, rfl⟩
            rcases Finset.mem_filter.mp hp with ⟨hprod, huw⟩
            rcases Finset.mem_product.mp hprod with ⟨hu3, hw4⟩
            rcases (Finset.mem_filter.mp hu3).2 with ⟨huc, hSu⟩
            rcases (Finset.mem_filter.mp hw4).2 with ⟨hwc, _⟩
            let F := (σ a, S, σ u, σ w)
            have hIsF : IsCombFlag4 F := ⟨hac, hS2, huc, hwc, haS, hSu, huw⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hσ_mem w⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF a v u w rfl rfl rfl rfl
            refine ⟨F, hF, by rw [hFV]; simp, ?_⟩
            rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.2.2.1]
        obtain ⟨hConn, hChi⟩ := toolkit_T4 A G_V G_E lkTris hDisjAG
          (Finset.card_pos.mp (by omega)) hGE_ne hGE_props hGV_eq hNodupTris hMemT4
        rw [hA_c] at hChi
        refine ⟨hConn, fun hB => ?_, fun hNB => ?_⟩
        · have hDiff1 := (hSubL.2.2.2.1 (hBdryEq.mp hB)).2.2
          rw [hSubL.2.1, Finset.length_toList] at hDiff1
          change ((G_V.card : ℤ) - (G_E.card : ℤ) = 1) at hDiff1
          rw [hChi, hDiff1]; norm_num
        · have hDiff0 := (hSubL.2.2.2.2 (fun hC => hNB (hBdryEq.mpr hC))).2
          rw [hSubL.2.1, Finset.length_toList] at hDiff0
          change ((G_V.card : ℤ) - (G_E.card : ℤ) = 0) at hDiff0
          rw [hChi, hDiff0]; norm_num

      · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hS1
        have hBdry1 : (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f) ↔
            (∃ C : Finset (Fin K₀.n), K₀.isBdryFace C ∧ v₀ ∈ C) := by
          rw [hBdryEq]; simp [S, hv₀_eq]
        let lkTris₀ := (K₀.tets.filter (fun t₀ => decide (v₀ ∈ tetFinset t₀))).map
          (fun t₀ => tetFinset t₀ \ {v₀})
        let lkEdgesSet₀ := (Finset.univ : Finset (Finset (Fin K₀.n))).filter
          (fun s => s.card = 2 ∧ ∃ f₀ ∈ lkTris₀, s ⊆ f₀)
        let lkVerts₀ := Finset.univ.filter (fun x : Fin K₀.n => ∃ f₀ ∈ lkTris₀, x ∈ f₀)
        obtain ⟨hConn₀, hChiB₀, hChiI₀⟩ := hLoc.2.2.2.2.2.2.2.1 v₀
        have hLkTris0_eq : lkTris₀ =
            (K₀.tets.filter (fun t₀ => decide (({v₀} : Finset (Fin K₀.n)) ⊆ tetFinset t₀))).map
              (fun t₀ => tetFinset t₀ \ {v₀}) := by
          dsimp [lkTris₀]; congr 1; refine List.filter_congr (fun t₀ _ => ?_)
          simp [Finset.singleton_subset_iff]
        have hNodupTris₀ : lkTris₀.Nodup := hLkTris0_eq ▸ sdiff_list_nodup K₀.tets hLoc.2.1 {v₀}
        have hTris0_props : ∀ f₀ ∈ lkTris₀,
            f₀.card = 3 ∧ v₀ ∉ f₀ ∧ insert v₀ f₀ ∈ combManSimps K₀ ∧ (insert v₀ f₀).card = 4 := by
          intro f₀ hf₀
          rcases List.mem_map.mp hf₀ with ⟨t₀, ht₀, rfl⟩
          rcases List.mem_filter.mp ht₀ with ⟨ht₀_mem, hv₀_dec⟩
          have hv₀_in : v₀ ∈ tetFinset t₀ := of_decide_eq_true hv₀_dec
          have hIns : insert v₀ (tetFinset t₀ \ {v₀}) = tetFinset t₀ := by
            ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨fun h => h.elim (fun hx => hx ▸ hv₀_in) And.left,
                   fun hx => by by_cases h : x = v₀; exacts [Or.inl h, Or.inr ⟨hx, h⟩]⟩
          have hc3 : (tetFinset t₀ \ {v₀}).card = 3 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv₀_in),
                hCard4_K0 t₀ ht₀_mem, Finset.card_singleton]
          rw [hIns]
          exact ⟨hc3, by simp, ((hSimp4Iff _).mpr ⟨t₀, ht₀_mem, rfl⟩).1, hCard4_K0 t₀ ht₀_mem⟩

        let U₁ := Finset.univ.filter (fun u : Fin K₁.n => (σ u).card = 2 ∧ v₀ ∈ σ u)
        let U₂ := Finset.univ.filter (fun u : Fin K₁.n => (σ u).card = 3 ∧ v₀ ∈ σ u)
        let U₃ := Finset.univ.filter (fun u : Fin K₁.n => (σ u).card = 4 ∧ v₀ ∈ σ u)
        let α : Fin K₁.n → Finset (Fin K₀.n) := fun u => σ u \ {v₀}

        have hDisj12 : Disjoint U₁ U₂ := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
        have hDisj12_3 : Disjoint (U₁ ∪ U₂) U₃ := by
          rw [Finset.disjoint_left]; intro u h12 h3
          have := (Finset.mem_filter.mp h3).2.1
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have := (Finset.mem_filter.mp h1).2.1; omega
          · have := (Finset.mem_filter.mp h2).2.1; omega
        have hDisj13 : Disjoint U₁ U₃ := hDisj12_3.mono_left Finset.subset_union_left
        have hDisj23 : Disjoint U₂ U₃ := hDisj12_3.mono_left Finset.subset_union_right

        have hInjα : Set.InjOn α (↑(U₁ ∪ U₂ ∪ U₃)) := by
          intro a ha b hb heq
          have hva : v₀ ∈ σ a := by
            simp only [Finset.mem_coe, Finset.mem_union] at ha
            rcases ha with (h | h) | h <;> exact (Finset.mem_filter.mp h).2.2
          have hvb : v₀ ∈ σ b := by
            simp only [Finset.mem_coe, Finset.mem_union] at hb
            rcases hb with (h | h) | h <;> exact (Finset.mem_filter.mp h).2.2
          apply hσ_inj
          rw [← Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hva),
              ← Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hvb)]
          dsimp [α] at heq; rw [heq]

        have hSubα : ∀ a ∈ U₁ ∪ U₂ ∪ U₃, ∀ b ∈ U₁ ∪ U₂ ∪ U₃, (α a ⊆ α b ↔ σ a ⊆ σ b) := by
          intro a ha b hb
          have hva : {v₀} ⊆ σ a := Finset.singleton_subset_iff.mpr (by
            simp only [Finset.mem_union] at ha
            rcases ha with (h | h) | h <;> exact (Finset.mem_filter.mp h).2.2)
          have hvb : {v₀} ⊆ σ b := Finset.singleton_subset_iff.mpr (by
            simp only [Finset.mem_union] at hb
            rcases hb with (h | h) | h <;> exact (Finset.mem_filter.mp h).2.2)
          constructor
          · intro hsub
            rw [← Finset.sdiff_union_of_subset hva, ← Finset.sdiff_union_of_subset hvb]
            exact Finset.union_subset_union hsub Finset.Subset.rfl
          · intro hsub; exact Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl

        have hImgU3 : U₃.image α = lkTris₀.toFinset := by
          ext f₀
          simp only [U₃, lkTris₀, α, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_iff]
          constructor
          · rintro ⟨u, ⟨hu4, hvu⟩, rfl⟩
            obtain ⟨t₀, ht₀, hEq⟩ := (hSimp4Iff (σ u)).mp ⟨hσ_mem u, hu4⟩
            exact ⟨t₀, ⟨ht₀, hEq ▸ hvu⟩, by rw [hEq]⟩
          · rintro ⟨t₀, ⟨ht₀, hvt₀⟩, rfl⟩
            obtain ⟨hs₄, hc4⟩ := (hSimp4Iff (tetFinset t₀)).mpr ⟨t₀, ht₀, rfl⟩
            obtain ⟨u, hu⟩ := hσ_surj (tetFinset t₀) hs₄
            exact ⟨u, ⟨by rw [hu, hc4], hu ▸ hvt₀⟩, by rw [hu]⟩

        have hImgU2 : U₂.image α = lkEdgesSet₀ := by
          ext e₀
          simp only [U₂, lkEdgesSet₀, lkTris₀, α, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, List.mem_map, List.mem_filter, decide_eq_true_iff]
          constructor
          · rintro ⟨u, ⟨hu3, hvu⟩, rfl⟩
            obtain ⟨_, t₀, ht₀, hut₀⟩ := (hSimp0 (σ u)).mp (hσ_mem u)
            refine ⟨by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvu), hu3]; rfl,
              tetFinset t₀ \ {v₀}, ⟨t₀, ⟨ht₀, hut₀ hvu⟩, rfl⟩,
              Finset.sdiff_subset_sdiff hut₀ Finset.Subset.rfl⟩
          · rintro ⟨he2, _, ⟨t₀, ⟨ht₀, hvt₀⟩, rfl⟩, hsub⟩
            have hv_not : v₀ ∉ e₀ := fun h => by have := hsub h; simp at this
            let T := insert v₀ e₀
            have hT3 : T.card = 3 := by rw [Finset.card_insert_of_notMem hv_not, he2]
            have hT_sub : T ⊆ tetFinset t₀ := Finset.insert_subset_iff.mpr
              ⟨hvt₀, Finset.Subset.trans hsub Finset.sdiff_subset⟩
            obtain ⟨u, hu⟩ := hσ_surj T ((hSimp0 T).mpr ⟨Finset.card_pos.mp (by omega), t₀, ht₀, hT_sub⟩)
            refine ⟨u, ⟨by rw [hu, hT3], hu ▸ Finset.mem_insert_self v₀ e₀⟩, ?_⟩
            rw [hu]; ext y; simp [T]
            exact ⟨fun ⟨hy, hyv⟩ => hy.resolve_left hyv, fun hy => ⟨Or.inr hy, fun h => hv_not (h ▸ hy)⟩⟩

        have hImgU1 : U₁.image α = lkVerts₀.image (fun x : Fin K₀.n => ({x} : Finset (Fin K₀.n))) := by
          ext s₁
          simp only [U₁, lkVerts₀, lkTris₀, α, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, List.mem_map, List.mem_filter, decide_eq_true_iff]
          constructor
          · rintro ⟨u, ⟨hu2, hvu⟩, rfl⟩
            have hsd1 : (σ u \ {v₀}).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvu), hu2]; rfl
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd1
            obtain ⟨_, t₀, ht₀, hut₀⟩ := (hSimp0 (σ u)).mp (hσ_mem u)
            have hx_mem : x ∈ σ u \ {v₀} := hx ▸ Finset.mem_singleton_self x
            rcases Finset.mem_sdiff.mp hx_mem with ⟨hxu, hxv⟩
            refine ⟨x, ⟨tetFinset t₀ \ {v₀}, ⟨t₀, ⟨ht₀, hut₀ hvu⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hut₀ hxu, hxv⟩⟩, hx.symm⟩
          · rintro ⟨x, ⟨_, ⟨t₀, ⟨ht₀, hvt₀⟩, rfl⟩, hxf⟩, rfl⟩
            rcases Finset.mem_sdiff.mp hxf with ⟨hxt₀, hxv⟩
            have hxv' : v₀ ≠ x := fun h => by simp [h] at hxv
            let T : Finset (Fin K₀.n) := {v₀, x}
            have hT2 : T.card = 2 := Finset.card_pair hxv'
            have hT_sub : T ⊆ tetFinset t₀ := Finset.insert_subset_iff.mpr
              ⟨hvt₀, Finset.singleton_subset_iff.mpr hxt₀⟩
            obtain ⟨u, hu⟩ := hσ_surj T ((hSimp0 T).mpr ⟨Finset.card_pos.mp (by omega), t₀, ht₀, hT_sub⟩)
            refine ⟨u, ⟨by rw [hu, hT2], hu ▸ Finset.mem_insert_self v₀ {x}⟩, ?_⟩
            rw [hu]; ext y; simp [T]
            exact ⟨fun ⟨hy, hyv⟩ => hy.resolve_left hyv, fun hy => ⟨Or.inr hy, by subst hy; exact hxv'.symm⟩⟩

        have hU1_c : U₁.card = lkVerts₀.card := by
          rw [← Finset.card_image_of_injOn (hInjα.mono (Finset.coe_subset.mpr
                (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))),
              hImgU1, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
        have hU2_c : U₂.card = lkEdgesSet₀.card := by
          rw [← Finset.card_image_of_injOn (hInjα.mono (Finset.coe_subset.mpr
                (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left))), hImgU2]
        have hU3_c : U₃.card = lkTris₀.length := by
          rw [← Finset.card_image_of_injOn (hInjα.mono (Finset.coe_subset.mpr Finset.subset_union_right)),
              hImgU3, List.toFinset_card_of_nodup hNodupTris₀]

        have hTris1Char : ∀ f : Finset (Fin K₁.n), f ∈ lkTris ↔
            ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, ∃ u₃ ∈ U₃, α u₁ ⊆ α u₂ ∧ α u₂ ⊆ α u₃ ∧ f = {u₁, u₂, u₃} := by
          intro f; rw [hTrisMem]
          constructor
          · rintro ⟨F, hF, hvF, rfl⟩
            obtain ⟨hIsF, _⟩ := (hFlagsIff F).mp hF
            obtain ⟨q₀, q₁, q₂, q₃, hq₀, hq₁, hq₂, hq₃⟩ := hExFlagVerts F hF
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF q₀ q₁ q₂ q₃ hq₀ hq₁ hq₂ hq₃
            have hv_eq : S = F.1 := ((hFlagMemOfCard F hIsF S).1 hS1).mp
              (hMemFV (hvF (Finset.mem_singleton_self v)))
            have eq_v : v = q₀ := hσ_inj (hv_eq.trans hq₀.symm)
            have hq₁_1 : q₁ ∈ U₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ q₁,
              by rw [hq₁, hIsF.2.1],
              by rw [hq₁]; exact hIsF.2.2.2.2.1 (hv_eq ▸ hv₀_eq ▸ Finset.mem_singleton_self v₀)⟩
            have hq₂_2 : q₂ ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ q₂,
              by rw [hq₂, hIsF.2.2.1],
              by rw [hq₂]; exact hIsF.2.2.2.2.2.1 (hIsF.2.2.2.2.1 (hv_eq ▸ hv₀_eq ▸ Finset.mem_singleton_self v₀))⟩
            have hq₃_3 : q₃ ∈ U₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ q₃,
              by rw [hq₃, hIsF.2.2.2.1],
              by rw [hq₃]; exact hIsF.2.2.2.2.2.2 (hIsF.2.2.2.2.2.1 (hIsF.2.2.2.2.1 (hv_eq ▸ hv₀_eq ▸ Finset.mem_singleton_self v₀)))⟩
            rw [hFV, eq_v, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.2.1]
            exact ⟨q₁, hq₁_1, q₂, hq₂_2, q₃, hq₃_3,
              Finset.sdiff_subset_sdiff (by rw [hq₁, hq₂]; exact hIsF.2.2.2.2.2.1) Finset.Subset.rfl,
              Finset.sdiff_subset_sdiff (by rw [hq₂, hq₃]; exact hIsF.2.2.2.2.2.2) Finset.Subset.rfl, rfl⟩
          · rintro ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h23, rfl⟩
            have hsub12 : σ u₁ ⊆ σ u₂ := (hSubα u₁ (Finset.mem_union_left _ (Finset.mem_union_left _ hu₁))
              u₂ (Finset.mem_union_left _ (Finset.mem_union_right _ hu₂))).mp h12
            have hsub23 : σ u₂ ⊆ σ u₃ := (hSubα u₂ (Finset.mem_union_left _ (Finset.mem_union_right _ hu₂))
              u₃ (Finset.mem_union_right _ hu₃)).mp h23
            have hsub01 : S ⊆ σ u₁ := by
              rw [hv₀_eq, Finset.singleton_subset_iff]
              exact (Finset.mem_filter.mp hu₁).2.2
            let F := (S, σ u₁, σ u₂, σ u₃)
            have hIsF : IsCombFlag4 F := ⟨hS1, (Finset.mem_filter.mp hu₁).2.1,
              (Finset.mem_filter.mp hu₂).2.1, (Finset.mem_filter.mp hu₃).2.1,
              hsub01, hsub12, hsub23⟩
            have hF : F ∈ allFlags := (hFlagsIff F).mpr ⟨hIsF, hσ_mem u₃⟩
            obtain ⟨d01, d02, d03, d12, d13, d23, hFV⟩ := hFlagQuad F hIsF v u₁ u₂ u₃ rfl rfl rfl rfl
            exact ⟨F, hF, by rw [hFV]; simp,
              by rw [hFV, (quad_sdiff_helpers d01 d02 d03 d12 d13 d23).2.2.2.2.2.2.1]⟩

        have hLiftU1 : ∀ x ∈ lkVerts₀, ∃ u₁ ∈ U₁, α u₁ = {x} := fun x hx =>
          Finset.mem_image.mp (hImgU1.symm ▸ Finset.mem_image_of_mem _ hx)
        have hLiftU2 : ∀ e₀ ∈ lkEdgesSet₀, ∃ u₂ ∈ U₂, α u₂ = e₀ := fun e₀ he₀ =>
          Finset.mem_image.mp (hImgU2.symm ▸ he₀)
        have hLiftU3 : ∀ f₀ ∈ lkTris₀, ∃ u₃ ∈ U₃, α u₃ = f₀ := fun f₀ hf₀ =>
          Finset.mem_image.mp (hImgU3.symm ▸ List.mem_toFinset.mpr hf₀)

        have hVerts1Eq : lkVerts = U₁ ∪ U₂ ∪ U₃ := by
          ext u
          simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hTris1Char,
            Finset.mem_union]
          constructor
          · rintro ⟨f, ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, _, _, rfl⟩, huf⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at huf
            rcases huf with rfl | rfl | rfl
            · exact Or.inl (Or.inl hu₁)
            · exact Or.inl (Or.inr hu₂)
            · exact Or.inr hu₃
          · rintro ((hu₁ | hu₂) | hu₃)
            · have hmem : α u ∈ lkVerts₀.image (fun x => ({x} : Finset _)) :=
                hImgU1 ▸ Finset.mem_image_of_mem α hu₁
              rcases Finset.mem_image.mp hmem with ⟨x, hxV, hx_eq⟩
              rcases (Finset.mem_filter.mp hxV).2 with ⟨f₀, hf₀, hxf₀⟩
              have hf₀_3 := (hTris0_props f₀ hf₀).1
              obtain ⟨e₀, hxe₀, he₀f₀, he₀2⟩ :=
                exists_superset_add_one {x} f₀ (Finset.singleton_subset_iff.mpr hxf₀) (by simp [hf₀_3])
              have he₀_mem : e₀ ∈ lkEdgesSet₀ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ e₀, by simpa using he₀2, f₀, hf₀, he₀f₀⟩
              obtain ⟨u₂, hu₂, hα2⟩ := hLiftU2 e₀ he₀_mem
              obtain ⟨u₃, hu₃, hα3⟩ := hLiftU3 f₀ hf₀
              exact ⟨{u, u₂, u₃}, ⟨u, hu₁, u₂, hu₂, u₃, hu₃,
                by rw [← hx_eq, hα2]; exact hxe₀, by rw [hα2, hα3]; exact he₀f₀, rfl⟩, by simp⟩
            · have he₀_mem : α u ∈ lkEdgesSet₀ := hImgU2 ▸ Finset.mem_image_of_mem α hu₂
              rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨he2, f₀, hf₀, hef₀⟩
              obtain ⟨x, hxe⟩ := Finset.card_pos.mp (by rw [he2]; decide)
              have hxV : x ∈ lkVerts₀ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ x, f₀, hf₀, hef₀ hxe⟩
              obtain ⟨u₁, hu₁, hα1⟩ := hLiftU1 x hxV
              obtain ⟨u₃, hu₃, hα3⟩ := hLiftU3 f₀ hf₀
              exact ⟨{u₁, u, u₃}, ⟨u₁, hu₁, u, hu₂, u₃, hu₃,
                by rw [hα1, Finset.singleton_subset_iff]; exact hxe,
                by rw [hα3]; exact hef₀, rfl⟩, by simp⟩
            · have hf₀_mem : α u ∈ lkTris₀ := List.mem_toFinset.mp (hImgU3 ▸ Finset.mem_image_of_mem α hu₃)
              have hf₀_3 := (hTris0_props (α u) hf₀_mem).1
              obtain ⟨x, hxf₀⟩ := Finset.card_pos.mp (by rw [hf₀_3]; decide)
              obtain ⟨e₀, hxe₀, he₀f₀, he₀2⟩ :=
                exists_superset_add_one {x} (α u) (Finset.singleton_subset_iff.mpr hxf₀) (by simp [hf₀_3])
              have hxV : x ∈ lkVerts₀ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ x, α u, hf₀_mem, hxf₀⟩
              have he₀_mem : e₀ ∈ lkEdgesSet₀ := Finset.mem_filter.mpr
                ⟨Finset.mem_univ e₀, by simpa using he₀2, α u, hf₀_mem, he₀f₀⟩
              obtain ⟨u₁, hu₁, hα1⟩ := hLiftU1 x hxV
              obtain ⟨u₂, hu₂, hα2⟩ := hLiftU2 e₀ he₀_mem
              exact ⟨{u₁, u₂, u}, ⟨u₁, hu₁, u₂, hu₂, u, hu₃,
                by rw [hα1, hα2]; exact hxe₀, by rw [hα2]; exact he₀f₀, rfl⟩, by simp⟩

        have hVerts1Card : lkVerts.card = lkVerts₀.card + lkEdgesSet₀.card + lkTris₀.length := by
          rw [hVerts1Eq, Finset.card_union_of_disjoint hDisj12_3,
              Finset.card_union_of_disjoint hDisj12, hU1_c, hU2_c, hU3_c]

        have hTris1Card : lkTris.length = 6 * lkTris₀.length := by
          rw [← List.toFinset_card_of_nodup hNodupTris]
          have hEq : lkTris.toFinset = U₃.biUnion (fun u₃ =>
              (((U₁ ×ˢ U₂).filter (fun p => α p.1 ⊆ α p.2 ∧ α p.2 ⊆ α u₃)).image
                (fun p => ({p.1, p.2, u₃} : Finset (Fin K₁.n))))) := by
            ext f
            simp only [List.mem_toFinset, hTris1Char, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_filter, Finset.mem_product]
            exact ⟨fun ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h23, h⟩ =>
                    ⟨u₃, hu₃, (u₁, u₂), ⟨⟨hu₁, hu₂⟩, h12, h23⟩, h.symm⟩,
                   fun ⟨u₃, hu₃, ⟨u₁, u₂⟩, ⟨⟨hu₁, hu₂⟩, h12, h23⟩, h⟩ =>
                    ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h23, h.symm⟩⟩
          rw [hEq, Finset.card_biUnion]
          · trans (∑ _u₃ ∈ U₃, 6)
            · refine Finset.sum_congr rfl (fun u₃ hu₃ => ?_)
              have hf₀_mem : α u₃ ∈ lkTris₀ := List.mem_toFinset.mp (hImgU3 ▸ Finset.mem_image_of_mem α hu₃)
              have hf₀_3 := (hTris0_props (α u₃) hf₀_mem).1
              have hSetInj : Set.InjOn (fun p : Fin K₁.n × Fin K₁.n => ({p.1, p.2, u₃} : Finset _))
                  ((U₁ ×ˢ U₂).filter (fun p => α p.1 ⊆ α p.2 ∧ α p.2 ⊆ α u₃)) := by
                rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
                dsimp only at heq
                rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1) with ⟨ha₁, hb₁⟩
                rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1) with ⟨ha₂, hb₂⟩
                have ha₁_in : a₁ ∈ ({a₂, b₂, u₃} : Finset _) := heq ▸ by simp
                have hb₁_in : b₁ ∈ ({a₂, b₂, u₃} : Finset _) := heq ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in hb₁_in
                have ea : a₁ = a₂ := by
                  rcases ha₁_in with rfl | rfl | rfl
                  · rfl
                  · exact False.elim (Finset.disjoint_left.mp hDisj12 ha₁ hb₂)
                  · exact False.elim (Finset.disjoint_left.mp hDisj13 ha₁ hu₃)
                have eb : b₁ = b₂ := by
                  rcases hb₁_in with rfl | rfl | rfl
                  · exact False.elim (Finset.disjoint_left.mp hDisj12 ha₂ hb₁)
                  · rfl
                  · exact False.elim (Finset.disjoint_left.mp hDisj23 hb₁ hu₃)
                rw [ea, eb]
              rw [Finset.card_image_of_injOn hSetInj]
              let mapα : Fin K₁.n × Fin K₁.n → Finset (Fin K₀.n) × Finset (Fin K₀.n) :=
                fun p => (α p.1, α p.2)
              have hMapInj : Set.InjOn mapα
                  ((U₁ ×ˢ U₂).filter (fun p => α p.1 ⊆ α p.2 ∧ α p.2 ⊆ α u₃)) := by
                rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
                rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1) with ⟨ha₁, hb₁⟩
                rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1) with ⟨ha₂, hb₂⟩
                obtain ⟨h1, h2⟩ := Prod.mk.inj heq
                exact Prod.ext
                  (hInjα (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ ha₁)))
                         (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ ha₂))) h1)
                  (hInjα (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hb₁)))
                         (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hb₂))) h2)
              have hMapImg : ((U₁ ×ˢ U₂).filter (fun p => α p.1 ⊆ α p.2 ∧ α p.2 ⊆ α u₃)).image mapα =
                  ((α u₃).powerset ×ˢ (α u₃).powerset).filter
                    (fun q => q.1.card = 1 ∧ q.2.card = 2 ∧ q.1 ⊆ q.2) := by
                ext ⟨s₁, e₀⟩
                simp only [mapα, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
                constructor
                · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab, hbu⟩, heq⟩
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                  rcases (Finset.mem_filter.mp ha).2 with ⟨ha2, hva⟩
                  rcases (Finset.mem_filter.mp hb).2 with ⟨hb3, hvb⟩
                  exact ⟨⟨Finset.Subset.trans hab hbu, hbu⟩,
                    by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hva), ha2]; rfl,
                    by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvb), hb3]; rfl,
                    hab⟩
                · rintro ⟨⟨hs₁_sub, he₀_sub⟩, hs₁_1, he₀_2, hs₁e₀⟩
                  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs₁_1
                  have hxV : x ∈ lkVerts₀ := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ x, α u₃, hf₀_mem, Finset.singleton_subset_iff.mp hs₁_sub⟩
                  have he₀E : e₀ ∈ lkEdgesSet₀ := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ e₀, he₀_2, α u₃, hf₀_mem, he₀_sub⟩
                  obtain ⟨a, ha, hαa⟩ := hLiftU1 x hxV
                  obtain ⟨b, hb, hαb⟩ := hLiftU2 e₀ he₀E
                  exact ⟨(a, b), ⟨⟨ha, hb⟩, by rw [hαa, hαb]; exact hs₁e₀, by rw [hαb]; exact he₀_sub⟩,
                    Prod.ext hαa hαb⟩
              rw [← Finset.card_image_of_injOn hMapInj, hMapImg, card_flags12_in_3 (α u₃) hf₀_3]
            · simp [hU3_c, Nat.mul_comm]
          · intro a₃ ha₃ b₃ hb₃ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro f hf₁ hf₂
            rcases Finset.mem_image.mp hf₁ with ⟨⟨a₁, a₂⟩, hp₁, rfl⟩
            rcases Finset.mem_image.mp hf₂ with ⟨⟨b₁, b₂⟩, hp₂, heq⟩
            rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1) with ⟨ha₁, ha₂⟩
            have hb₃_in : b₃ ∈ ({a₁, a₂, a₃} : Finset _) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb₃_in
            rcases hb₃_in with rfl | rfl | rfl
            · exact False.elim (Finset.disjoint_left.mp hDisj13 ha₁ hb₃)
            · exact False.elim (Finset.disjoint_left.mp hDisj23 ha₂ hb₃)
            · exact hne rfl

        have hEdges1Card : lkEdgesSet.card = 2 * lkEdgesSet₀.card + 6 * lkTris₀.length := by
          let E₁₂ := ((U₁ ×ˢ U₂).filter (fun p => α p.1 ⊆ α p.2)).image (fun p => ({p.1, p.2} : Finset _))
          let E₁₃ := ((U₁ ×ˢ U₃).filter (fun p => α p.1 ⊆ α p.2)).image (fun p => ({p.1, p.2} : Finset _))
          let E₂₃ := ((U₂ ×ˢ U₃).filter (fun p => α p.1 ⊆ α p.2)).image (fun p => ({p.1, p.2} : Finset _))
          have hEdgesEq : lkEdgesSet = E₁₂ ∪ E₁₃ ∪ E₂₃ := by
            ext s
            simp only [lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and, hTris1Char,
              Finset.mem_union]
            constructor
            · rintro ⟨hs2, f, ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h23, rfl⟩, hsub⟩
              obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs2
              have hx_in := hsub (by simp : x ∈ ({x, y} : Finset _))
              have hy_in := hsub (by simp : y ∈ ({x, y} : Finset _))
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in
              have h13 := Finset.Subset.trans h12 h23
              rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
              · exact False.elim (hxy rfl)
              · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, h12⟩, rfl⟩))
              · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₃⟩, h13⟩, rfl⟩))
              · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, h12⟩, Finset.pair_comm y x⟩))
              · exact False.elim (hxy rfl)
              · exact Or.inr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₂, hu₃⟩, h23⟩, rfl⟩)
              · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₃⟩, h13⟩, Finset.pair_comm y x⟩))
              · exact Or.inr (Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₂, hu₃⟩, h23⟩, Finset.pair_comm y x⟩)
              · exact False.elim (hxy rfl)
            · rintro ((hs12 | hs13) | hs23)
              · rcases Finset.mem_image.mp hs12 with ⟨⟨u₁, u₂⟩, hp, rfl⟩
                rcases Finset.mem_filter.mp hp with ⟨hprod, h12⟩
                rcases Finset.mem_product.mp hprod with ⟨hu₁, hu₂⟩
                have he₀_mem : α u₂ ∈ lkEdgesSet₀ := hImgU2 ▸ Finset.mem_image_of_mem α hu₂
                rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨_, f₀, hf₀, hef₀⟩
                obtain ⟨u₃, hu₃, hα3⟩ := hLiftU3 f₀ hf₀
                have hne : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hDisj12 hu₁ (h ▸ hu₂)
                exact ⟨Finset.card_pair hne, {u₁, u₂, u₃},
                  ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, hα3 ▸ hef₀, rfl⟩,
                  fun z hz => by simp at hz ⊢; tauto⟩
              · rcases Finset.mem_image.mp hs13 with ⟨⟨u₁, u₃⟩, hp, rfl⟩
                rcases Finset.mem_filter.mp hp with ⟨hprod, h13⟩
                rcases Finset.mem_product.mp hprod with ⟨hu₁, hu₃⟩
                have hf₀_mem : α u₃ ∈ lkTris₀ := List.mem_toFinset.mp (hImgU3 ▸ Finset.mem_image_of_mem α hu₃)
                have hf₀_3 := (hTris0_props (α u₃) hf₀_mem).1
                have hu₁_1 : (α u₁).card = 1 := by
                  rcases (Finset.mem_filter.mp hu₁).2 with ⟨hc2, hv⟩
                  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), hc2]; rfl
                obtain ⟨e₀, h1e, hef₀, he2⟩ := exists_superset_add_one (α u₁) (α u₃) h13 (by omega)
                have he₀_mem : e₀ ∈ lkEdgesSet₀ := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ e₀, by omega, α u₃, hf₀_mem, hef₀⟩
                obtain ⟨u₂, hu₂, hα2⟩ := hLiftU2 e₀ he₀_mem
                have hne : u₁ ≠ u₃ := fun h => Finset.disjoint_left.mp hDisj13 hu₁ (h ▸ hu₃)
                exact ⟨Finset.card_pair hne, {u₁, u₂, u₃},
                  ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hα2 ▸ h1e, hα2 ▸ hef₀, rfl⟩,
                  fun z hz => by simp at hz ⊢; tauto⟩
              · rcases Finset.mem_image.mp hs23 with ⟨⟨u₂, u₃⟩, hp, rfl⟩
                rcases Finset.mem_filter.mp hp with ⟨hprod, h23⟩
                rcases Finset.mem_product.mp hprod with ⟨hu₂, hu₃⟩
                have hf₀_mem : α u₃ ∈ lkTris₀ := List.mem_toFinset.mp (hImgU3 ▸ Finset.mem_image_of_mem α hu₃)
                have hu₂_2 : (α u₂).card = 2 := by
                  rcases (Finset.mem_filter.mp hu₂).2 with ⟨hc3, hv⟩
                  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), hc3]; rfl
                obtain ⟨x, hxe⟩ := Finset.card_pos.mp (by rw [hu₂_2]; decide)
                have hxV : x ∈ lkVerts₀ := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ x, α u₃, hf₀_mem, h23 hxe⟩
                obtain ⟨u₁, hu₁, hα1⟩ := hLiftU1 x hxV
                have hne : u₂ ≠ u₃ := fun h => Finset.disjoint_left.mp hDisj23 hu₂ (h ▸ hu₃)
                exact ⟨Finset.card_pair hne, {u₁, u₂, u₃},
                  ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃,
                    by rw [hα1, Finset.singleton_subset_iff]; exact hxe, h23, rfl⟩,
                  fun z hz => by simp at hz ⊢; tauto⟩
          have hDisjE_12_13 : Disjoint E₁₂ E₁₃ := by
            rw [Finset.disjoint_left]; intro s h1 h2
            rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, hp1, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨⟨c, d⟩, hp2, heq⟩
            rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1) with ⟨ha, hb⟩
            rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1) with ⟨_, hd⟩
            have hd_in : d ∈ ({a, b} : Finset _) := heq.symm ▸ by simp
            rcases Finset.mem_insert.mp hd_in with rfl | hdb
            · exact Finset.disjoint_left.mp hDisj13 ha hd
            · exact Finset.disjoint_left.mp hDisj23 (Finset.mem_singleton.mp hdb ▸ hb) hd
          have hDisjE_123_23 : Disjoint (E₁₂ ∪ E₁₃) E₂₃ := by
            rw [Finset.disjoint_left]; intro s h12 h3
            rcases Finset.mem_image.mp h3 with ⟨⟨c, d⟩, hp3, rfl⟩
            rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp3).1) with ⟨hc, hd⟩
            rcases Finset.mem_union.mp h12 with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, hp1, heq⟩
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1) with ⟨ha, _⟩
              have ha_in : a ∈ ({c, d} : Finset _) := heq ▸ by simp
              rcases Finset.mem_insert.mp ha_in with rfl | had
              · exact Finset.disjoint_left.mp hDisj12 ha hc
              · exact Finset.disjoint_left.mp hDisj13 ha (Finset.mem_singleton.mp had ▸ hd)
            · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hp2, heq⟩
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1) with ⟨ha, _⟩
              have ha_in : a ∈ ({c, d} : Finset _) := heq ▸ by simp
              rcases Finset.mem_insert.mp ha_in with rfl | had
              · exact Finset.disjoint_left.mp hDisj12 ha hc
              · exact Finset.disjoint_left.mp hDisj13 ha (Finset.mem_singleton.mp had ▸ hd)
          have hE12_c : E₁₂.card = 2 * lkEdgesSet₀.card := by
            dsimp [E₁₂]
            rw [Finset.card_image_of_injOn]
            · have hBi : (U₁ ×ˢ U₂).filter (fun p => α p.1 ⊆ α p.2) =
                  U₂.biUnion (fun u₂ => (U₁.filter (fun u₁ => α u₁ ⊆ α u₂)).image (fun u₁ => (u₁, u₂))) := by
                ext ⟨u₁, u₂⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
                exact ⟨fun ⟨⟨h1, h2⟩, hs⟩ => ⟨u₂, h2, u₁, ⟨h1, hs⟩, rfl⟩,
                       fun ⟨_, h2, _, ⟨h1, hs⟩, heq⟩ =>
                        let ⟨e1, e2⟩ := Prod.mk.inj heq; ⟨⟨e1 ▸ h1, e2 ▸ h2⟩, e1 ▸ e2 ▸ hs⟩⟩
              rw [hBi, Finset.card_biUnion]
              · trans (∑ _u₂ ∈ U₂, 2)
                · refine Finset.sum_congr rfl (fun u₂ hu₂ => ?_)
                  have he₀_mem : α u₂ ∈ lkEdgesSet₀ := hImgU2 ▸ Finset.mem_image_of_mem α hu₂
                  rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨he2, f₀, hf₀, hef₀⟩
                  have hImgEq : (U₁.filter (fun u₁ => α u₁ ⊆ α u₂)).image α =
                      (α u₂).image (fun x => ({x} : Finset _)) := by
                    ext t
                    simp only [Finset.mem_image, Finset.mem_filter]
                    constructor
                    · rintro ⟨u₁, ⟨hu₁, hsub⟩, rfl⟩
                      rcases Finset.mem_image.mp (hImgU1 ▸ Finset.mem_image_of_mem α hu₁) with ⟨x, _, hxeq⟩
                      rw [← hxeq] at hsub ⊢
                      exact ⟨x, Finset.singleton_subset_iff.mp hsub, rfl⟩
                    · rintro ⟨x, hxe, rfl⟩
                      have hxV : x ∈ lkVerts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, f₀, hf₀, hef₀ hxe⟩
                      obtain ⟨u₁, hu₁, hα1⟩ := hLiftU1 x hxV
                      exact ⟨u₁, ⟨hu₁, by rw [hα1, Finset.singleton_subset_iff]; exact hxe⟩, hα1⟩
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                      ← Finset.card_image_of_injOn (hInjα.mono (Finset.coe_subset.mpr
                        (Finset.Subset.trans (Finset.filter_subset _ _)
                          (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)))),
                      hImgEq, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h), he2]
                · simp [hU2_c, Nat.mul_comm]
              · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro p hp1 hp2
                rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).2.symm
            · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1) with ⟨ha₁, hb₁⟩
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1) with ⟨ha₂, hb₂⟩
              obtain ⟨rfl, rfl⟩ := pair_disj_inj hDisj12 ha₁ ha₂ hb₁ hb₂ heq
              rfl
          have hE13_c : E₁₃.card = 3 * lkTris₀.length := by
            dsimp [E₁₃]
            rw [Finset.card_image_of_injOn]
            · have hBi : (U₁ ×ˢ U₃).filter (fun p => α p.1 ⊆ α p.2) =
                  U₃.biUnion (fun u₃ => (U₁.filter (fun u₁ => α u₁ ⊆ α u₃)).image (fun u₁ => (u₁, u₃))) := by
                ext ⟨u₁, u₃⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
                exact ⟨fun ⟨⟨h1, h3⟩, hs⟩ => ⟨u₃, h3, u₁, ⟨h1, hs⟩, rfl⟩,
                       fun ⟨_, h3, _, ⟨h1, hs⟩, heq⟩ =>
                        let ⟨e1, e3⟩ := Prod.mk.inj heq; ⟨⟨e1 ▸ h1, e3 ▸ h3⟩, e1 ▸ e3 ▸ hs⟩⟩
              rw [hBi, Finset.card_biUnion]
              · trans (∑ _u₃ ∈ U₃, 3)
                · refine Finset.sum_congr rfl (fun u₃ hu₃ => ?_)
                  have hf₀_mem : α u₃ ∈ lkTris₀ := List.mem_toFinset.mp (hImgU3 ▸ Finset.mem_image_of_mem α hu₃)
                  have hf₀_3 := (hTris0_props (α u₃) hf₀_mem).1
                  have hImgEq : (U₁.filter (fun u₁ => α u₁ ⊆ α u₃)).image α =
                      (α u₃).image (fun x => ({x} : Finset _)) := by
                    ext t
                    simp only [Finset.mem_image, Finset.mem_filter]
                    constructor
                    · rintro ⟨u₁, ⟨hu₁, hsub⟩, rfl⟩
                      rcases Finset.mem_image.mp (hImgU1 ▸ Finset.mem_image_of_mem α hu₁) with ⟨x, _, hxeq⟩
                      rw [← hxeq] at hsub ⊢
                      exact ⟨x, Finset.singleton_subset_iff.mp hsub, rfl⟩
                    · rintro ⟨x, hxf₀, rfl⟩
                      have hxV : x ∈ lkVerts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, α u₃, hf₀_mem, hxf₀⟩
                      obtain ⟨u₁, hu₁, hα1⟩ := hLiftU1 x hxV
                      exact ⟨u₁, ⟨hu₁, by rw [hα1, Finset.singleton_subset_iff]; exact hxf₀⟩, hα1⟩
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                      ← Finset.card_image_of_injOn (hInjα.mono (Finset.coe_subset.mpr
                        (Finset.Subset.trans (Finset.filter_subset _ _)
                          (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)))),
                      hImgEq, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h), hf₀_3]
                · simp [hU3_c, Nat.mul_comm]
              · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro p hp1 hp2
                rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).2.symm
            · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1) with ⟨ha₁, hb₁⟩
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1) with ⟨ha₂, hb₂⟩
              obtain ⟨rfl, rfl⟩ := pair_disj_inj hDisj13 ha₁ ha₂ hb₁ hb₂ heq
              rfl
          have hE23_c : E₂₃.card = 3 * lkTris₀.length := by
            dsimp [E₂₃]
            rw [Finset.card_image_of_injOn]
            · have hBi : (U₂ ×ˢ U₃).filter (fun p => α p.1 ⊆ α p.2) =
                  U₃.biUnion (fun u₃ => (U₂.filter (fun u₂ => α u₂ ⊆ α u₃)).image (fun u₂ => (u₂, u₃))) := by
                ext ⟨u₂, u₃⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
                exact ⟨fun ⟨⟨h2, h3⟩, hs⟩ => ⟨u₃, h3, u₂, ⟨h2, hs⟩, rfl⟩,
                       fun ⟨_, h3, _, ⟨h2, hs⟩, heq⟩ =>
                        let ⟨e2, e3⟩ := Prod.mk.inj heq; ⟨⟨e2 ▸ h2, e3 ▸ h3⟩, e2 ▸ e3 ▸ hs⟩⟩
              rw [hBi, Finset.card_biUnion]
              · trans (∑ _u₃ ∈ U₃, 3)
                · refine Finset.sum_congr rfl (fun u₃ hu₃ => ?_)
                  have hf₀_mem : α u₃ ∈ lkTris₀ := List.mem_toFinset.mp (hImgU3 ▸ Finset.mem_image_of_mem α hu₃)
                  have hf₀_3 := (hTris0_props (α u₃) hf₀_mem).1
                  have hImgEq : (U₂.filter (fun u₂ => α u₂ ⊆ α u₃)).image α =
                      (α u₃).powerset.filter (fun e₀ => (∅ : Finset (Fin K₀.n)) ⊆ e₀ ∧ e₀.card + 1 = (α u₃).card) := by
                    ext e₀
                    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
                      Finset.empty_subset, true_and, hf₀_3]
                    constructor
                    · rintro ⟨u₂, ⟨hu₂, hsub⟩, rfl⟩
                      rcases (Finset.mem_filter.mp hu₂).2 with ⟨hc3, hv⟩
                      exact ⟨hsub, by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), hc3, Finset.card_singleton]⟩
                    · rintro ⟨hsub, hc2⟩
                      have he₀_mem : e₀ ∈ lkEdgesSet₀ := Finset.mem_filter.mpr
                        ⟨Finset.mem_univ e₀, by omega, α u₃, hf₀_mem, hsub⟩
                      obtain ⟨u₂, hu₂, hα2⟩ := hLiftU2 e₀ he₀_mem
                      exact ⟨u₂, ⟨hu₂, hα2 ▸ hsub⟩, hα2⟩
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
                      ← Finset.card_image_of_injOn (hInjα.mono (Finset.coe_subset.mpr
                        (Finset.Subset.trans (Finset.filter_subset _ _)
                          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)))),
                      hImgEq, card_superset_sub_one ∅ (α u₃) (Finset.empty_subset _),
                      Finset.card_empty, hf₀_3]
                · simp [hU3_c, Nat.mul_comm]
              · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro p hp1 hp2
                rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).2.symm
            · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1) with ⟨ha₁, hb₁⟩
              rcases (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1) with ⟨ha₂, hb₂⟩
              obtain ⟨rfl, rfl⟩ := pair_disj_inj hDisj23 ha₁ ha₂ hb₁ hb₂ heq
              rfl
          rw [hEdgesEq, Finset.card_union_of_disjoint hDisjE_123_23,
              Finset.card_union_of_disjoint hDisjE_12_13, hE12_c, hE13_c, hE23_c]
          omega

        have hChiEq1 : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) =
            (lkVerts₀.card : ℤ) - (lkEdgesSet₀.card : ℤ) + (lkTris₀.length : ℤ) := by
          rw [hVerts1Card, hEdges1Card, hTris1Card]; push_cast; ring

        have hConn1 : IsSimpleGraphConn lkVerts lkTris := by
          have hConnU1 : ∀ x₁ x₂ : Fin K₀.n,
              Relation.ReflTransGen (fun a b => ∃ f₀ ∈ lkTris₀, a ∈ f₀ ∧ b ∈ f₀) x₁ x₂ →
              ∀ q₁ ∈ U₁, ∀ q₂ ∈ U₁, α q₁ = {x₁} → α q₂ = {x₂} →
              Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) q₁ q₂ := by
            intro x₁ x₂ hpath
            induction hpath using Relation.ReflTransGen.head_induction_on with
            | refl =>
                intro q₁ hq₁ q₂ hq₂ h1 h2
                have heq : q₁ = q₂ := hInjα
                  (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hq₁)))
                  (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hq₂)))
                  (h1.trans h2.symm)
                subst heq; exact Relation.ReflTransGen.refl
            | @head x_cur x_mid hstep _ ih =>
                intro q₁ hq₁ q₂ hq₂ h1 h2
                rcases hstep with ⟨f₀, hf₀, ha_f, hb_f⟩
                have hbV : x_mid ∈ lkVerts₀ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ x_mid, f₀, hf₀, hb_f⟩
                obtain ⟨q_mid, hq_mid, hα_mid⟩ := hLiftU1 x_mid hbV
                by_cases hxm : x_cur = x_mid
                · subst hxm; exact ih q₁ hq₁ q₂ hq₂ h1 h2
                · let e₀ : Finset (Fin K₀.n) := {x_cur, x_mid}
                  have he₀_sub : e₀ ⊆ f₀ := Finset.insert_subset_iff.mpr
                    ⟨ha_f, Finset.singleton_subset_iff.mpr hb_f⟩
                  have he₀_mem : e₀ ∈ lkEdgesSet₀ := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ e₀, Finset.card_pair hxm, f₀, hf₀, he₀_sub⟩
                  obtain ⟨u₂, hu₂, hα2⟩ := hLiftU2 e₀ he₀_mem
                  obtain ⟨u₃, hu₃, hα3⟩ := hLiftU3 f₀ hf₀
                  have ht1 : ({q₁, u₂, u₃} : Finset _) ∈ lkTris :=
                    (hTris1Char _).mpr ⟨q₁, hq₁, u₂, hu₂, u₃, hu₃,
                      by rw [h1, hα2]; simp [e₀], by rw [hα2, hα3]; exact he₀_sub, rfl⟩
                  have ht2 : ({q_mid, u₂, u₃} : Finset _) ∈ lkTris :=
                    (hTris1Char _).mpr ⟨q_mid, hq_mid, u₂, hu₂, u₃, hu₃,
                      by rw [hα_mid, hα2]; simp [e₀], by rw [hα2, hα3]; exact he₀_sub, rfl⟩
                  exact (rtg_two (b := u₃) ⟨{q₁, u₂, u₃}, ht1, by simp, by simp⟩
                    ⟨{q_mid, u₂, u₃}, ht2, by simp, by simp⟩).trans
                    (ih q_mid hq_mid q₂ hq₂ hα_mid h2)
          have hStepToU1 : ∀ w ∈ lkVerts, ∃ q ∈ U₁,
              Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) w q := by
            intro w hw
            rcases (Finset.mem_filter.mp hw).2 with ⟨f, hf, hwf⟩
            obtain ⟨u₁, hu₁, u₂, _, u₃, _, _, _, rfl⟩ := (hTris1Char f).mp hf
            exact ⟨u₁, hu₁, Relation.ReflTransGen.single ⟨{u₁, u₂, u₃}, hf, hwf, by simp⟩⟩
          obtain ⟨x₀, hx₀⟩ := hConn₀.1
          obtain ⟨q₀, hq₀, _⟩ := hLiftU1 x₀ hx₀
          have hq₀_V : q₀ ∈ lkVerts := hVerts1Eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hq₀)
          refine ⟨⟨q₀, hq₀_V⟩, fun w₁ hw₁ w₂ hw₂ => ?_⟩
          obtain ⟨q₁, hq₁, hp₁⟩ := hStepToU1 w₁ hw₁
          obtain ⟨q₂, hq₂, hp₂⟩ := hStepToU1 w₂ hw₂
          rcases Finset.mem_image.mp (hImgU1 ▸ Finset.mem_image_of_mem α hq₁) with ⟨x₁, hx₁, hα1⟩
          rcases Finset.mem_image.mp (hImgU1 ▸ Finset.mem_image_of_mem α hq₂) with ⟨x₂, hx₂, hα2⟩
          exact hp₁.trans ((hConnU1 x₁ x₂ (hConn₀.2 x₁ hx₁ x₂ hx₂) q₁ hq₁ q₂ hq₂ hα1.symm hα2.symm).trans
            (rtg_symm (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) hp₂))

        exact ⟨hConn1,
          fun hB => hChiEq1.trans (hChiB₀ (hBdry1.mp hB)),
          fun hNB => hChiEq1.trans (hChiI₀ (fun hC => hNB (hBdry1.mpr hC)))⟩

    exact ⟨hEdgeAll, hVertAll⟩

  intro K₁
  obtain ⟨hCard4_K0, hSimp0, hCount4, σ, allFlags, flagVerts,
    hσ_mem, hσ_inj, hσ_surj, hσ_pos, hFlagsIff, hFlagVertsDef,
    hFlagVertsProps, hK1_ne, hK1_nodup, hVertNonIso, hDetAndHull,
    hS4_iff, hSimp1_iff, hFilterCount, hOldBdry⟩ := pillar1_spec
  obtain ⟨hInjGeom, hInjStar, hGeomCarrier, hMapsToM, hDeg3_K1,
    hGeomBdry, hOldBdryClause, hVertBdryCrit, hEdgeBdryCrit⟩ :=
      pillar2_carrier_bdry K₁ σ allFlags flagVerts hCard4_K0 hSimp0 hCount4
        hσ_mem hσ_inj hσ_surj hσ_pos hFlagsIff hFlagVertsDef hFlagVertsProps
        hS4_iff hSimp1_iff hFilterCount hOldBdry
  obtain ⟨hEdgeLinks, hVertLinks⟩ :=
      pillar4_links K₁ σ allFlags flagVerts hCard4_K0 hSimp0 hCount4
        hσ_mem hσ_inj hσ_surj hFlagsIff hFlagVertsDef hK1_nodup
        hS4_iff hSimp1_iff hFilterCount hVertBdryCrit hEdgeBdryCrit
  have hLoc1 : IsLocalCombMan3 M K₁ :=
    ⟨hK1_ne, hK1_nodup, hVertNonIso, fun t₁ ht₁ => (hDetAndHull t₁ ht₁).1,
      hInjStar, hDeg3_K1, hEdgeLinks, hVertLinks, hMapsToM, hOldBdryClause⟩
  exact ⟨hLoc1, hInjGeom, hGeomCarrier, hGeomBdry, hDetAndHull⟩

