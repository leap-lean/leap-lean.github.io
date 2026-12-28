import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem trunc_nhd_simplicial_det_and_facets : ∀ (M O_B : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      IsValidGridDiskMap M O_B m K' f' →
      let V := truncNhdCombMan m K' f'
      V.tets ≠ [] ∧
      (V.tets.map tetFinset).Nodup ∧
      (∀ v : Fin V.n, ∃ t ∈ V.tets, v ∈ tetFinset t) ∧
      (∀ t ∈ V.tets,
        0 < det3Vec (V.pos t.2.1 - V.pos t.1)
          (V.pos t.2.2.1 - V.pos t.1) (V.pos t.2.2.2 - V.pos t.1)) ∧
      (∀ f : Finset (Fin V.n), f.card = 3 → V.isSimplexOf f →
        (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
      IsPreconnected V.carrier ∧
      (∀ f ∈ V.oldBdry,
        V.isBdryFace f ∧ V.geomMap '' (simplexCarrier V.n f) ⊆ M \ interior M) :=
by
  intro M O_B m K' f' hValid hDisk
  dsimp only

  
  
  
  have hSub_123 : ∀ {α : Type} [DecidableEq α] {s₀ s₁ s₂ s₃ : α},
      ({s₁, s₂, s₃} : Finset α) ⊆ {s₀, s₁, s₂, s₃} := by
    intro α _ s₀ s₁ s₂ s₃ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

  have hSub_023 : ∀ {α : Type} [DecidableEq α] {s₀ s₁ s₂ s₃ : α},
      ({s₀, s₂, s₃} : Finset α) ⊆ {s₀, s₁, s₂, s₃} := by
    intro α _ s₀ s₁ s₂ s₃ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

  have hSub_013 : ∀ {α : Type} [DecidableEq α] {s₀ s₁ s₂ s₃ : α},
      ({s₀, s₁, s₃} : Finset α) ⊆ {s₀, s₁, s₂, s₃} := by
    intro α _ s₀ s₁ s₂ s₃ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))

  have hSub_012 : ∀ {α : Type} [DecidableEq α] {s₀ s₁ s₂ s₃ : α},
      ({s₀, s₁, s₂} : Finset α) ⊆ {s₀, s₁, s₂, s₃} := by
    intro α _ s₀ s₁ s₂ s₃ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

  have hNotMem4 : ∀ {α : Type} [DecidableEq α] {s s₀ s₁ s₂ s₃ : α},
      s ≠ s₀ → s ≠ s₁ → s ≠ s₂ → s ≠ s₃ → s ∉ ({s₀, s₁, s₂, s₃} : Finset α) := by
    intro α _ s s₀ s₁ s₂ s₃ h0 h1 h2 h3 hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> contradiction

  have hNotSub4 : ∀ {α : Type} [DecidableEq α] {r s₀ s₁ s₂ s₃ : α} {S : Finset α},
      r ∈ S → r ≠ s₀ → r ≠ s₁ → r ≠ s₂ → r ≠ s₃ → ¬ (S ⊆ {s₀, s₁, s₂, s₃}) :=
    fun hr h0 h1 h2 h3 hsub => hNotMem4 h0 h1 h2 h3 (hsub hr)

  have hIte1 : ∀ {P : Prop} [Decidable P], P → (if P then (1 : ℕ) else 0) = 1 :=
    fun h => by split_ifs; rfl
  have hIte0 : ∀ {P : Prop} [Decidable P], ¬ P → (if P then (1 : ℕ) else 0) = 0 :=
    fun h => by split_ifs; rfl

  have hBiU1 : ∀ {α : Type} [DecidableEq α] (s : Finset α),
      ({s} : Finset (Finset α)).biUnion id = s := by
    intro α _ s; ext x; simp

  have hBiU3 : ∀ {α : Type} [DecidableEq α] (s₀ s₁ s₂ : Finset α),
      ({s₀, s₁, s₂} : Finset (Finset α)).biUnion id = s₀ ∪ (s₁ ∪ s₂) := by
    intro α _ s₀ s₁ s₂
    rw [Finset.biUnion_insert, Finset.biUnion_insert, hBiU1]
    rfl

  have hBiU4 : ∀ {α : Type} [DecidableEq α] (s₀ s₁ s₂ s₃ : Finset α),
      ({s₀, s₁, s₂, s₃} : Finset (Finset α)).biUnion id = s₀ ∪ (s₁ ∪ (s₂ ∪ s₃)) := by
    intro α _ s₀ s₁ s₂ s₃
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert, hBiU1]
    rfl

  have hU_E30 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ : α),
      ({a₀} : Finset α) ∪ ({a₁} ∪ {a₂}) = {a₀, a₁, a₂} := by
    intro α _ a₀ a₁ a₂; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hU_E12 : ∀ {α : Type} [DecidableEq α] (a₀ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ ({a₀, b₀} ∪ {a₀, b₁}) = {a₀, b₀, b₁} := by
    intro α _ a₀ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_E21h : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ : α),
      ({a₀} : Finset α) ∪ ({a₁} ∪ {a₁, b₀}) = {a₀, a₁, b₀} := by
    intro α _ a₀ a₁ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_E21l : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ : α),
      ({a₀} : Finset α) ∪ ({a₀, b₀} ∪ {a₁, b₀}) = {a₀, a₁, b₀} := by
    intro α _ a₀ a₁ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

  have hU_Q4 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ a₃ : α),
      ({a₀} : Finset α) ∪ ({a₁} ∪ ({a₂} ∪ {a₃})) = {a₀, a₁, a₂, a₃} := by
    intro α _ a₀ a₁ a₂ a₃; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hU_Q1 : ∀ {α : Type} [DecidableEq α] (a₀ b₀ b₁ b₂ : α),
      ({a₀} : Finset α) ∪ ({a₀, b₀} ∪ ({a₀, b₁} ∪ {a₀, b₂})) = {a₀, b₀, b₁, b₂} := by
    intro α _ a₀ b₀ b₁ b₂; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_P1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ ({a₁} ∪ ({a₂} ∪ {a₂, b₀})) = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_P2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ ({a₁} ∪ ({a₁, b₀} ∪ {a₂, b₀})) = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_P3 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ ({a₀, b₀} ∪ ({a₁, b₀} ∪ {a₂, b₀})) = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_T1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ ({a₀, b₀} ∪ ({a₀, b₁} ∪ {a₁, b₁})) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_T2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ ({a₀, b₀} ∪ ({a₁, b₀} ∪ {a₁, b₁})) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_T3 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ ({a₁} ∪ ({a₁, b₀} ∪ {a₁, b₁})) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

  have hU_cutQ1 : ∀ {α : Type} [DecidableEq α] (a₀ b₀ b₁ b₂ : α),
      ({a₀, b₀} : Finset α) ∪ ({a₀, b₁} ∪ {a₀, b₂}) = {a₀, b₀, b₁, b₂} := by
    intro α _ a₀ b₀ b₁ b₂; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_intP12 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ ({a₁} ∪ {a₂, b₀}) = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hU_intP23 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ ({a₁, b₀} ∪ {a₂, b₀}) = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_cutP3 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀, b₀} : Finset α) ∪ ({a₁, b₀} ∪ {a₂, b₀}) = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_cutT1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, b₀} : Finset α) ∪ ({a₀, b₁} ∪ {a₁, b₁}) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_intT12 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ ({a₀, b₀} ∪ {a₁, b₁}) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_cutT2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, b₀} : Finset α) ∪ ({a₁, b₀} ∪ {a₁, b₁}) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_intT23 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ ({a₁, b₀} ∪ {a₁, b₁}) = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

  have hPairwise_lt_eq : ∀ {n : ℕ} {l₁ l₂ : List (Fin n)},
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro n l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hmem
      cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
    | cons a as ih =>
      intro l₂ h₁ h₂ hmem
      cases l₂ with
      | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
      | cons b bs =>
        rw [List.pairwise_cons] at h₁ h₂
        have hab : a = b := by
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_bs
          · rfl
          · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_as
            · rfl
            · exact absurd (h₁.1 b hb_as) (not_lt_of_gt (h₂.1 a ha_bs))
        subst hab
        congr 1
        apply ih h₁.2 h₂.2
        intro x
        constructor
        · intro hx
          have hxa : x ≠ a := ne_of_gt (h₁.1 x hx)
          rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx_bs
          · exact absurd rfl hxa
          · exact hx_bs
        · intro hx
          have hxa : x ≠ a := ne_of_gt (h₂.1 x hx)
          rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx_as
          · exact absurd rfl hxa
          · exact hx_as

  have hSub4_card3 : ∀ {α : Type} [DecidableEq α] {s₀ s₁ s₂ s₃ : α},
      s₀ ≠ s₁ → s₀ ≠ s₂ → s₀ ≠ s₃ → s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
      ∀ {S : Finset α}, S ⊆ {s₀, s₁, s₂, s₃} → S.card = 3 →
        S = {s₁, s₂, s₃} ∨ S = {s₀, s₂, s₃} ∨ S = {s₀, s₁, s₃} ∨ S = {s₀, s₁, s₂} := by
    intro α _ s₀ s₁ s₂ s₃ h01 h02 h03 h12 h13 h23 S hsub hcard
    let T : Finset α := {s₀, s₁, s₂, s₃}
    have hT_card : T.card = 4 := by simp [T, h01, h02, h03, h12, h13, h23]
    have hsdiff_card : (T \ S).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      change (T \ S).card + S.card = T.card at h
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff_card
    have hx_mem : x ∈ T \ S := hx ▸ Finset.mem_singleton_self x
    have hxT : x ∈ T := (Finset.mem_sdiff.mp hx_mem).1
    have hmemS : ∀ y, y ∈ S ↔ y ∈ T ∧ y ≠ x := by
      intro y
      constructor
      · intro hyS
        refine ⟨hsub hyS, fun hyx => ?_⟩
        have : y ∈ T \ S := hx ▸ Finset.mem_singleton.mpr hyx
        exact (Finset.mem_sdiff.mp this).2 hyS
      · rintro ⟨hyT, hyx⟩
        by_cases hyS : y ∈ S
        · exact hyS
        · exfalso
          have : y ∈ T \ S := Finset.mem_sdiff.mpr ⟨hyT, hyS⟩
          rw [hx, Finset.mem_singleton] at this
          exact hyx this
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl | rfl
    · refine Or.inl (Finset.ext fun y => ?_)
      rw [hmemS y]; simp only [T, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h01.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h02.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h03.symm⟩
    · refine Or.inr (Or.inl (Finset.ext fun y => ?_))
      rw [hmemS y]; simp only [T, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h01⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h12.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h13.symm⟩
    · refine Or.inr (Or.inr (Or.inl (Finset.ext fun y => ?_)))
      rw [hmemS y]; simp only [T, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hne
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h02⟩
        · exact ⟨Or.inr (Or.inl rfl), h12⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h23.symm⟩
    · refine Or.inr (Or.inr (Or.inr (Finset.ext fun y => ?_)))
      rw [hmemS y]; simp only [T, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hne
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h03⟩
        · exact ⟨Or.inr (Or.inl rfl), h13⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h23⟩

  have hSum_single : ∀ {α : Type} (L : List α), L.Nodup → ∀ {x₀ : α}, x₀ ∈ L →
      ∀ (g : α → ℕ), (∀ x ∈ L, x ≠ x₀ → g x = 0) → (L.map g).sum = g x₀ := by
    intro α L
    induction L with
    | nil => intro _ _ hx₀; exact absurd hx₀ List.not_mem_nil
    | cons a as ih =>
      intro hnd x₀ hx₀ g hzero
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons]
      by_cases hax : a = x₀
      · subst hax
        have hrest : (as.map g).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
          exact hzero x (List.mem_cons_of_mem a hx) (fun hEq => hnd.1 (hEq ▸ hx))
        rw [hrest, add_zero]
      · rcases List.mem_cons.mp hx₀ with rfl | hx_as
        · exact absurd rfl hax
        · rw [hzero a List.mem_cons_self hax, zero_add]
          exact ih hnd.2 hx_as g (fun x hx => hzero x (List.mem_cons_of_mem a hx))

  have hSum_ite_filter : ∀ {α : Type} (L : List α) (P : α → Prop) [DecidablePred P],
      (L.map (fun x => if P x then (1 : ℕ) else 0)).sum =
        (L.filter (fun x => decide (P x))).length := by
    intro α L P _
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
      by_cases hP : P a
      · simp [hP, Nat.add_comm]
      · simp [hP]

  have hLen1 : ∀ {α : Type} {l : List α}, l.length = 1 → ∃ x₀, l = [x₀] := by
    intro α l h; rcases l with _ | ⟨x₀, _ | _⟩ <;> simp at h; exact ⟨x₀, rfl⟩
  have hLen2 : ∀ {α : Type} {l : List α}, l.length = 2 → ∃ x₀ x₁, l = [x₀, x₁] := by
    intro α l h; rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | _⟩⟩ <;> simp at h; exact ⟨x₀, x₁, rfl⟩
  have hLen3 : ∀ {α : Type} {l : List α}, l.length = 3 → ∃ x₀ x₁ x₂, l = [x₀, x₁, x₂] := by
    intro α l h; rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;> simp at h; exact ⟨x₀, x₁, x₂, rfl⟩
  have hLen4 : ∀ {α : Type} {l : List α}, l.length = 4 → ∃ x₀ x₁ x₂ x₃, l = [x₀, x₁, x₂, x₃] := by
    intro α l h; rcases l with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;> simp at h
    exact ⟨x₀, x₁, x₂, x₃, rfl⟩

  have hDet_lin_comb : ∀ (u₁ u₂ u₃ : R3)
      (α₁₁ α₁₂ α₁₃ α₂₁ α₂₂ α₂₃ α₃₁ α₃₂ α₃₃ : ℝ),
      det3Vec (α₁₁ • u₁ + α₁₂ • u₂ + α₁₃ • u₃)
              (α₂₁ • u₁ + α₂₂ • u₂ + α₂₃ • u₃)
              (α₃₁ • u₁ + α₃₂ • u₂ + α₃₃ • u₃) =
      (α₁₁ * (α₂₂ * α₃₃ - α₂₃ * α₃₂) -
       α₁₂ * (α₂₁ * α₃₃ - α₂₃ * α₃₁) +
       α₁₃ * (α₂₁ * α₃₂ - α₂₂ * α₃₁)) * det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃ α₁₁ α₁₂ α₁₃ α₂₁ α₂₂ α₂₃ α₃₁ α₃₂ α₃₃
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hOrient_tetFinset : ∀ {n : ℕ} (pos : Fin n → R3)
      (q : Fin n × Fin n × Fin n × Fin n),
      tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
    intro n pos q
    unfold truncNhdOrientTet
    split_ifs
    · rfl
    · ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto

  have hOrient_det : ∀ {n : ℕ} (pos : Fin n → R3)
      (q : Fin n × Fin n × Fin n × Fin n),
      det3Vec (pos q.2.1 - pos q.1) (pos q.2.2.1 - pos q.1) (pos q.2.2.2 - pos q.1) ≠ 0 →
      let r := truncNhdOrientTet pos q
      0 < det3Vec (pos r.2.1 - pos r.1) (pos r.2.2.1 - pos r.1) (pos r.2.2.2 - pos r.1) := by
    intro n pos q hne
    dsimp only
    unfold truncNhdOrientTet
    split_ifs with hpos
    · exact hpos
    · have hlt : det3Vec (pos q.2.1 - pos q.1) (pos q.2.2.1 - pos q.1) (pos q.2.2.2 - pos q.1) < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) hne
      have hswap : det3Vec (pos q.2.2.1 - pos q.1) (pos q.2.1 - pos q.1) (pos q.2.2.2 - pos q.1) =
          -det3Vec (pos q.2.1 - pos q.1) (pos q.2.2.1 - pos q.1) (pos q.2.2.2 - pos q.1) := by
        simp only [det3Vec]; ring
      dsimp only
      linarith

  
  
  
  let nV := truncNhdVertCard m K' f'
  let posV := truncNhdPos m K' f'
  let tetsV := truncNhdTets m K' f'
  let X₀ := truncNhdX0 m K' f'
  let vSupp := truncNhdVertSupp m K' f'
  let mk := truncNhdMkVert m K' f'
  let L_A := fun t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n =>
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let L_B := fun t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n =>
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))

  have hvSupp_inj : Function.Injective vSupp :=
    Subtype.val_injective.comp (truncNhdVertEquiv m K' f').symm.injective
  have hvSupp_mem : ∀ u : Fin nV, vSupp u ∈ truncNhdVertFinset m K' f' :=
    fun u => ((truncNhdVertEquiv m K' f').symm u).2
  have hmk_vSupp : ∀ u : Fin nV, mk (vSupp u) = u := by
    intro u
    dsimp only [mk, vSupp, truncNhdMkVert, truncNhdVertSupp]
    rw [dif_pos ((truncNhdVertEquiv m K' f').symm u).2]
    exact (truncNhdVertEquiv m K' f').apply_symm_apply u
  have hvSupp_mk : ∀ {s : Finset (Fin K'.n)},
      s ∈ truncNhdVertFinset m K' f' → vSupp (mk s) = s := by
    intro s hs
    dsimp only [mk, vSupp, truncNhdMkVert, truncNhdVertSupp]
    rw [dif_pos hs, Equiv.symm_apply_apply]

  have hVert_sing : ∀ {a : Fin K'.n}, a ∈ X₀ →
      ({a} : Finset (Fin K'.n)) ∈ truncNhdVertFinset m K' f' :=
    fun ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)

  have hVert_pair : ∀ {a b : Fin K'.n} {t},
      a ∈ X₀ → b ∉ X₀ → t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t →
      ({a, b} : Finset (Fin K'.n)) ∈ truncNhdVertFinset m K' f' := by
    intro a b t ha hb ht hat hbt
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩,
      decide_eq_true ⟨t, ht, hat, hbt⟩⟩

  have hVert_cases : ∀ s ∈ truncNhdVertFinset m K' f',
      (∃ a ∈ X₀, s = {a}) ∨
      (∃ a ∈ X₀, ∃ b ∉ X₀, (∃ t ∈ K'.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧ s = {a, b}) := by
    intro s hs
    rcases Finset.mem_union.mp hs with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, ha, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hp, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp
      exact Or.inr ⟨a, hp.1.1, b, hp.1.2.2, of_decide_eq_true hp.2, rfl⟩

  have hSing_ne_pair : ∀ {x a b : Fin K'.n}, a ∈ X₀ → b ∉ X₀ →
      ({x} : Finset (Fin K'.n)) ≠ {a, b} := by
    intro x a b ha hb hEq
    have hax : a = x := Finset.mem_singleton.mp (hEq.symm ▸ Finset.mem_insert_self a {b})
    have hbx : b = x := Finset.mem_singleton.mp
      (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact hb (hbx.trans hax.symm ▸ ha)

  have hPair_eq_iff : ∀ {a₁ b₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ X₀ → b₁ ∉ X₀ → a₂ ∈ X₀ → b₂ ∉ X₀ →
      (({a₁, b₁} : Finset (Fin K'.n)) = {a₂, b₂} ↔ a₁ = a₂ ∧ b₁ = b₂) := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
    constructor
    · intro hEq
      have ha : a₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := hEq ▸ Finset.mem_insert_self a₁ {b₁}
      have hb : b₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      refine ⟨?_, ?_⟩
      · rcases ha with rfl | rfl
        · rfl
        · exact absurd ha₁ hb₂
      · rcases hb with rfl | rfl
        · exact absurd ha₂ hb₁
        · rfl
    · rintro ⟨rfl, rfl⟩; rfl

  have hPos_sing : ∀ {a : Fin K'.n}, a ∈ X₀ → posV (mk {a}) = K'.pos a := by
    intro a ha
    change ((vSupp (mk {a})).card : ℝ)⁻¹ • ∑ i ∈ vSupp (mk {a}), K'.pos i = K'.pos a
    rw [hvSupp_mk (hVert_sing ha), Finset.card_singleton, Nat.cast_one, inv_one,
      Finset.sum_singleton, one_smul]

  have hPos_pair : ∀ {a b : Fin K'.n} {t},
      a ∈ X₀ → b ∉ X₀ → t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t →
      posV (mk {a, b}) = (2 : ℝ)⁻¹ • (K'.pos a + K'.pos b) := by
    intro a b t ha hb ht hat hbt
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    change ((vSupp (mk {a, b})).card : ℝ)⁻¹ • ∑ i ∈ vSupp (mk {a, b}), K'.pos i =
      (2 : ℝ)⁻¹ • (K'.pos a + K'.pos b)
    rw [hvSupp_mk (hVert_pair ha hb ht hat hbt), Finset.card_pair hab, Nat.cast_ofNat,
      Finset.sum_pair hab]

  have hImg_tet4 : ∀ {s₀ s₁ s₂ s₃ : Finset (Fin K'.n)}
      (hs₀ : s₀ ∈ truncNhdVertFinset m K' f') (hs₁ : s₁ ∈ truncNhdVertFinset m K' f')
      (hs₂ : s₂ ∈ truncNhdVertFinset m K' f') (hs₃ : s₃ ∈ truncNhdVertFinset m K' f'),
      (tetFinset (truncNhdOrientTet posV (mk s₀, mk s₁, mk s₂, mk s₃))).image vSupp =
        {s₀, s₁, s₂, s₃} := by
    intro s₀ s₁ s₂ s₃ hs₀ hs₁ hs₂ hs₃
    rw [hOrient_tetFinset]
    change ({mk s₀, mk s₁, mk s₂, mk s₃} : Finset (Fin nV)).image vSupp = {s₀, s₁, s₂, s₃}
    simp only [Finset.image_insert, Finset.image_singleton,
      hvSupp_mk hs₀, hvSupp_mk hs₁, hvSupp_mk hs₂, hvSupp_mk hs₃]

  have hBiUnion_img : ∀ S : Finset (Fin nV), S.biUnion vSupp = (S.image vSupp).biUnion id := by
    intro S
    ext x
    rw [Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hx⟩
      exact ⟨vSupp u, Finset.mem_image_of_mem vSupp hu, hx⟩
    · rintro ⟨s, hs, hx⟩
      rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
      exact ⟨u, hu, hx⟩

  have hBiUnion_sub : ∀ {S₁ S₂ : Finset (Fin nV)}, S₁ ⊆ S₂ → S₁.biUnion vSupp ⊆ S₂.biUnion vSupp := by
    intro S₁ S₂ hsub x hx
    rcases Finset.mem_biUnion.mp hx with ⟨u, hu, hxu⟩
    exact Finset.mem_biUnion.mpr ⟨u, hsub hu, hxu⟩

  
  
  
  have hTet_card4 : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have h01 : t.1 ≠ t.2.1 := fun h => by
      have : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by rw [h]; simp [det3Vec]
      linarith
    have h02 : t.1 ≠ t.2.2.1 := fun h => by
      have : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by rw [h]; simp [det3Vec]
      linarith
    have h03 : t.1 ≠ t.2.2.2 := fun h => by
      have : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by rw [h]; simp [det3Vec]
      linarith
    have h12 : t.2.1 ≠ t.2.2.1 := fun h => by
      have : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by rw [h]; unfold det3Vec; ring
      linarith
    have h13 : t.2.1 ≠ t.2.2.2 := fun h => by
      have : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by rw [h]; unfold det3Vec; ring
      linarith
    have h23 : t.2.2.1 ≠ t.2.2.2 := fun h => by
      have : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by rw [h]; unfold det3Vec; ring
      linarith
    simp [tetFinset, h01, h02, h03, h12, h13, h23]

  have hEmit_eq : ∀ t, truncNhdTetEmit m K' f' t =
      (match L_A t, L_B t with
      | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
      | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
      | [a₀, a₁, a₂], [b₀] =>
          [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
           (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
           (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
      | [a₀, a₁], [b₀, b₁] =>
          [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
           (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
           (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
      | _, _ => []).map (truncNhdOrientTet posV) := fun _ => rfl

  have hLA_mem : ∀ t v, v ∈ L_A t ↔ v ∈ tetFinset t ∧ v ∈ X₀ := by
    intro t v; simp [L_A, List.mem_finRange]
  have hLB_mem : ∀ t v, v ∈ L_B t ↔ v ∈ tetFinset t ∧ v ∉ X₀ := by
    intro t v; simp [L_B, List.mem_finRange]
  have hLA_pw : ∀ t, List.Pairwise (· < ·) (L_A t) :=
    fun _ => List.Pairwise.filter _ (List.sortedLT_finRange K'.n).pairwise
  have hLB_pw : ∀ t, List.Pairwise (· < ·) (L_B t) :=
    fun _ => List.Pairwise.filter _ (List.sortedLT_finRange K'.n).pairwise

  have hTetArms : ∀ t ∈ K'.tets,
      (L_A t = [] ∧ ∃ b₀ b₁ b₂ b₃, L_B t = [b₀, b₁, b₂, b₃]) ∨
      (∃ a₀ a₁ a₂ a₃, L_A t = [a₀, a₁, a₂, a₃] ∧ L_B t = [] ∧
        a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧
        a₀ ∈ X₀ ∧ a₁ ∈ X₀ ∧ a₂ ∈ X₀ ∧ a₃ ∈ X₀ ∧
        tetFinset t = {a₀, a₁, a₂, a₃}) ∨
      (∃ a₀ b₀ b₁ b₂, L_A t = [a₀] ∧ L_B t = [b₀, b₁, b₂] ∧
        b₀ < b₁ ∧ b₁ < b₂ ∧
        a₀ ∈ X₀ ∧ b₀ ∉ X₀ ∧ b₁ ∉ X₀ ∧ b₂ ∉ X₀ ∧
        tetFinset t = {a₀, b₀, b₁, b₂}) ∨
      (∃ a₀ a₁ a₂ b₀, L_A t = [a₀, a₁, a₂] ∧ L_B t = [b₀] ∧
        a₀ < a₁ ∧ a₁ < a₂ ∧
        a₀ ∈ X₀ ∧ a₁ ∈ X₀ ∧ a₂ ∈ X₀ ∧ b₀ ∉ X₀ ∧
        tetFinset t = {a₀, a₁, a₂, b₀}) ∨
      (∃ a₀ a₁ b₀ b₁, L_A t = [a₀, a₁] ∧ L_B t = [b₀, b₁] ∧
        a₀ < a₁ ∧ b₀ < b₁ ∧
        a₀ ∈ X₀ ∧ a₁ ∈ X₀ ∧ b₀ ∉ X₀ ∧ b₁ ∉ X₀ ∧
        tetFinset t = {a₀, a₁, b₀, b₁}) := by
    intro t ht
    have hndA : (L_A t).Nodup := List.Nodup.filter _ (List.nodup_finRange K'.n)
    have hndB : (L_B t).Nodup := List.Nodup.filter _ (List.nodup_finRange K'.n)
    have htoA : (L_A t).toFinset = tetFinset t ∩ X₀ := by
      ext v; simp only [List.mem_toFinset, hLA_mem, Finset.mem_inter]
    have htoB : (L_B t).toFinset = tetFinset t \ X₀ := by
      ext v; simp only [List.mem_toFinset, hLB_mem, Finset.mem_sdiff]
    have hlen : (L_A t).length + (L_B t).length = 4 := by
      rw [← List.toFinset_card_of_nodup hndA, ← List.toFinset_card_of_nodup hndB,
        htoA, htoB, Finset.card_inter_add_card_sdiff, hTet_card4 t ht]
    have hUnion : (L_A t).toFinset ∪ (L_B t).toFinset = tetFinset t := by
      rw [htoA, htoB]; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hpwA := hLA_pw t
    have hpwB := hLB_pw t
    have hmemA := fun v => (hLA_mem t v).mp
    have hmemB := fun v => (hLB_mem t v).mp
    have hcases : (L_A t).length = 0 ∨ (L_A t).length = 4 ∨ (L_A t).length = 1 ∨
        (L_A t).length = 3 ∨ (L_A t).length = 2 := by omega
    rcases hcases with h0 | h4 | h1 | h3 | h2
    · obtain ⟨b₀, b₁, b₂, b₃, hB⟩ := hLen4 (l := L_B t) (by omega)
      exact Or.inl ⟨List.eq_nil_of_length_eq_zero h0, b₀, b₁, b₂, b₃, hB⟩
    · obtain ⟨a₀, a₁, a₂, a₃, hA⟩ := hLen4 h4
      have hB : L_B t = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hA] at hpwA hmemA hUnion; rw [hB] at hUnion
      rw [List.pairwise_cons] at hpwA; obtain ⟨hA0, hpwA1⟩ := hpwA
      rw [List.pairwise_cons] at hpwA1; obtain ⟨hA1, hpwA2⟩ := hpwA1
      rw [List.pairwise_cons] at hpwA2; obtain ⟨hA2, _⟩ := hpwA2
      refine Or.inr (Or.inl ⟨a₀, a₁, a₂, a₃, hA, hB,
        hA0 a₁ (by simp), hA1 a₂ (by simp), hA2 a₃ (by simp),
        (hmemA a₀ (by simp)).2, (hmemA a₁ (by simp)).2,
        (hmemA a₂ (by simp)).2, (hmemA a₃ (by simp)).2, ?_⟩)
      rw [← hUnion]; ext v; simp
    · obtain ⟨a₀, hA⟩ := hLen1 h1
      obtain ⟨b₀, b₁, b₂, hB⟩ := hLen3 (l := L_B t) (by omega)
      rw [hA] at hmemA hUnion; rw [hB] at hpwB hmemB hUnion
      rw [List.pairwise_cons] at hpwB; obtain ⟨hB0, hpwB1⟩ := hpwB
      rw [List.pairwise_cons] at hpwB1; obtain ⟨hB1, _⟩ := hpwB1
      refine Or.inr (Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, hA, hB,
        hB0 b₁ (by simp), hB1 b₂ (by simp),
        (hmemA a₀ (by simp)).2, (hmemB b₀ (by simp)).2,
        (hmemB b₁ (by simp)).2, (hmemB b₂ (by simp)).2, ?_⟩))
      rw [← hUnion]; ext v; simp; tauto
    · obtain ⟨a₀, a₁, a₂, hA⟩ := hLen3 h3
      obtain ⟨b₀, hB⟩ := hLen1 (l := L_B t) (by omega)
      rw [hA] at hpwA hmemA hUnion; rw [hB] at hmemB hUnion
      rw [List.pairwise_cons] at hpwA; obtain ⟨hA0, hpwA1⟩ := hpwA
      rw [List.pairwise_cons] at hpwA1; obtain ⟨hA1, _⟩ := hpwA1
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, hA, hB,
        hA0 a₁ (by simp), hA1 a₂ (by simp),
        (hmemA a₀ (by simp)).2, (hmemA a₁ (by simp)).2,
        (hmemA a₂ (by simp)).2, (hmemB b₀ (by simp)).2, ?_⟩)))
      rw [← hUnion]; ext v; simp
    · obtain ⟨a₀, a₁, hA⟩ := hLen2 h2
      obtain ⟨b₀, b₁, hB⟩ := hLen2 (l := L_B t) (by omega)
      rw [hA] at hpwA hmemA hUnion; rw [hB] at hpwB hmemB hUnion
      rw [List.pairwise_cons] at hpwA; obtain ⟨hA0, _⟩ := hpwA
      rw [List.pairwise_cons] at hpwB; obtain ⟨hB0, _⟩ := hpwB
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, b₀, b₁, hA, hB,
        hA0 a₁ (by simp), hB0 b₁ (by simp),
        (hmemA a₀ (by simp)).2, (hmemA a₁ (by simp)).2,
        (hmemB b₀ (by simp)).2, (hmemB b₁ (by simp)).2, ?_⟩)))
      rw [← hUnion]; ext v; simp; tauto

  
  
  
  have hSupp_recover : ∀ t ∈ K'.tets,
      ((truncNhdTetEmit m K' f' t).map tetFinset).Nodup ∧
      (∀ t_V ∈ truncNhdTetEmit m K' f' t, (tetFinset t_V).biUnion vSupp = tetFinset t) := by
    intro t ht
    have hne_of_img : ∀ {q₁ q₂ : Fin nV × Fin nV × Fin nV × Fin nV},
        (tetFinset q₁).image vSupp ≠ (tetFinset q₂).image vSupp → tetFinset q₁ ≠ tetFinset q₂ :=
      fun hne hEq => hne (hEq ▸ rfl)
    rcases hTetArms t ht with ⟨hLA, _, _, _, _, hLB⟩ |
      ⟨a₀, a₁, a₂, a₃, hLA, hLB, _, _, _, ha₀, ha₁, ha₂, ha₃, htet⟩ |
      ⟨a₀, b₀, b₁, b₂, hLA, hLB, _, _, ha₀, hb₀, hb₁, hb₂, htet⟩ |
      ⟨a₀, a₁, a₂, b₀, hLA, hLB, ha01, ha12, ha₀, ha₁, ha₂, hb₀, htet⟩ |
      ⟨a₀, a₁, b₀, b₁, hLA, hLB, ha01, hb01, ha₀, ha₁, hb₀, hb₁, htet⟩
    · rw [hEmit_eq t, hLA, hLB]; simp
    · rw [hEmit_eq t, hLA, hLB]
      simp only [List.map_cons, List.map_nil, List.nodup_singleton, true_and, List.mem_singleton,
        forall_eq]
      rw [hBiUnion_img, hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_sing ha₂) (hVert_sing ha₃),
        hBiU4, hU_Q4, htet]
    · rw [hEmit_eq t, hLA, hLB]
      have ht_a0 : a₀ ∈ tetFinset t := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t := htet ▸ by simp
      have ht_b1 : b₁ ∈ tetFinset t := htet ▸ by simp
      have ht_b2 : b₂ ∈ tetFinset t := htet ▸ by simp
      simp only [List.map_cons, List.map_nil, List.nodup_singleton, true_and, List.mem_singleton,
        forall_eq]
      rw [hBiUnion_img, hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0)
        (hVert_pair ha₀ hb₁ ht ht_a0 ht_b1) (hVert_pair ha₀ hb₂ ht ht_a0 ht_b2),
        hBiU4, hU_Q1, htet]
    · rw [hEmit_eq t, hLA, hLB]
      have ht_a0 : a₀ ∈ tetFinset t := htet ▸ by simp
      have ht_a1 : a₁ ∈ tetFinset t := htet ▸ by simp
      have ht_a2 : a₂ ∈ tetFinset t := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t := htet ▸ by simp
      have hs_a0 := hVert_sing ha₀; have hs_a1 := hVert_sing ha₁; have hs_a2 := hVert_sing ha₂
      have hs_m0 := hVert_pair ha₀ hb₀ ht ht_a0 ht_b0
      have hs_m1 := hVert_pair ha₁ hb₀ ht ht_a1 ht_b0
      have hs_m2 := hVert_pair ha₂ hb₀ ht ht_a2 ht_b0
      have himg1 := hImg_tet4 hs_a0 hs_a1 hs_a2 hs_m2
      have himg2 := hImg_tet4 hs_a0 hs_a1 hs_m1 hs_m2
      have himg3 := hImg_tet4 hs_a0 hs_m0 hs_m1 hs_m2
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne_of_img fun hEq => ?_, hne_of_img fun hEq => ?_⟩, hne_of_img fun hEq => ?_⟩
        · rw [himg1, himg2] at hEq
          have hm : ({a₂} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₁}, {a₁, b₀}, {a₂, b₀}} : Finset _) :=
            hEq ▸ by simp
          exact hNotMem4 (Finset.singleton_injective.ne (ne_of_gt ha02))
            (Finset.singleton_injective.ne (ne_of_gt ha12))
            (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₂ hb₀) hm
        · rw [himg1, himg3] at hEq
          have hm : ({a₂} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₀, b₀}, {a₁, b₀}, {a₂, b₀}} : Finset _) :=
            hEq ▸ by simp
          exact hNotMem4 (Finset.singleton_injective.ne (ne_of_gt ha02))
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₂ hb₀) hm
        · rw [himg2, himg3] at hEq
          have hm : ({a₁} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₀, b₀}, {a₁, b₀}, {a₂, b₀}} : Finset _) :=
            hEq ▸ by simp
          exact hNotMem4 (Finset.singleton_injective.ne (ne_of_gt ha01))
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₂ hb₀) hm
      · intro t_V ht_V
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht_V
        rcases ht_V with rfl | rfl | rfl
        · rw [hBiUnion_img, himg1, hBiU4, hU_P1, htet]
        · rw [hBiUnion_img, himg2, hBiU4, hU_P2, htet]
        · rw [hBiUnion_img, himg3, hBiU4, hU_P3, htet]
    · rw [hEmit_eq t, hLA, hLB]
      have ht_a0 : a₀ ∈ tetFinset t := htet ▸ by simp
      have ht_a1 : a₁ ∈ tetFinset t := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t := htet ▸ by simp
      have ht_b1 : b₁ ∈ tetFinset t := htet ▸ by simp
      have hs_a0 := hVert_sing ha₀; have hs_a1 := hVert_sing ha₁
      have hs_00 := hVert_pair ha₀ hb₀ ht ht_a0 ht_b0
      have hs_01 := hVert_pair ha₀ hb₁ ht ht_a0 ht_b1
      have hs_10 := hVert_pair ha₁ hb₀ ht ht_a1 ht_b0
      have hs_11 := hVert_pair ha₁ hb₁ ht ht_a1 ht_b1
      have himg1 := hImg_tet4 hs_a0 hs_00 hs_01 hs_11
      have himg2 := hImg_tet4 hs_a0 hs_00 hs_10 hs_11
      have himg3 := hImg_tet4 hs_a0 hs_a1 hs_10 hs_11
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨hne_of_img fun hEq => ?_, hne_of_img fun hEq => ?_⟩, hne_of_img fun hEq => ?_⟩
        · rw [himg1, himg2] at hEq
          have hm : ({a₀, b₁} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₀, b₀}, {a₁, b₀}, {a₁, b₁}} : Finset _) :=
            hEq ▸ by simp
          exact hNotMem4 (hSing_ne_pair ha₀ hb₁).symm
            (fun h => ne_of_gt hb01 ((hPair_eq_iff ha₀ hb₁ ha₀ hb₀).mp h).2)
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₀).mp h).1)
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₁).mp h).1) hm
        · rw [himg1, himg3] at hEq
          have hm : ({a₀, b₁} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₁}, {a₁, b₀}, {a₁, b₁}} : Finset _) :=
            hEq ▸ by simp
          exact hNotMem4 (hSing_ne_pair ha₀ hb₁).symm (hSing_ne_pair ha₀ hb₁).symm
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₀).mp h).1)
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₁).mp h).1) hm
        · rw [himg2, himg3] at hEq
          have hm : ({a₁} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₀, b₀}, {a₁, b₀}, {a₁, b₁}} : Finset _) :=
            hEq ▸ by simp
          exact hNotMem4 (Finset.singleton_injective.ne (ne_of_gt ha01))
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₁ hb₁) hm
      · intro t_V ht_V
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht_V
        rcases ht_V with rfl | rfl | rfl
        · rw [hBiUnion_img, himg1, hBiU4, hU_T1, htet]
        · rw [hBiUnion_img, himg2, hBiU4, hU_T2, htet]
        · rw [hBiUnion_img, himg3, hBiU4, hU_T3, htet]

  have hPairwise_K : List.Pairwise (fun t₁ t₂ => tetFinset t₁ ≠ tetFinset t₂) K'.tets := by
    have haux : ∀ l : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        (l.map tetFinset).Nodup → List.Pairwise (fun t₁ t₂ => tetFinset t₁ ≠ tetFinset t₂) l := by
      intro l
      induction l with
      | nil => intro _; exact List.Pairwise.nil
      | cons t₀ ts ih =>
        intro hnd
        rw [List.map_cons, List.nodup_cons] at hnd
        exact List.pairwise_cons.mpr
          ⟨fun t₁ ht₁ hEq => hnd.1 (hEq ▸ List.mem_map_of_mem ht₁), ih hnd.2⟩
    exact haux K'.tets hValid.2.1

  have hNodup : (tetsV.map tetFinset).Nodup := by
    change ((K'.tets.flatMap (truncNhdTetEmit m K' f')).map tetFinset).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t ht => (hSupp_recover t ht).1, ?_⟩
    rw [List.pairwise_iff_getElem] at hPairwise_K ⊢
    intro i j hi hj hij S hS₁ hS₂
    rcases List.mem_map.mp hS₁ with ⟨q₁, hq₁, rfl⟩
    rcases List.mem_map.mp hS₂ with ⟨q₂, hq₂, hEq⟩
    have hrec₁ := (hSupp_recover K'.tets[i] (List.getElem_mem hi)).2 q₁ hq₁
    have hrec₂ := (hSupp_recover K'.tets[j] (List.getElem_mem hj)).2 q₂ hq₂
    exact hPairwise_K i j hi hj hij (by rw [← hrec₁, ← hEq, hrec₂])

  have hTop_tet : ∀ t ∈ K'.tets, L_A t ≠ [] →
      ∃ t_V ∈ truncNhdTetEmit m K' f' t, ∀ a ∈ L_A t, mk {a} ∈ tetFinset t_V := by
    intro t ht hne
    rcases hTetArms t ht with ⟨hLA, _⟩ |
      ⟨a₀, a₁, a₂, a₃, hLA, hLB, _⟩ |
      ⟨a₀, b₀, b₁, b₂, hLA, hLB, _⟩ |
      ⟨a₀, a₁, a₂, b₀, hLA, hLB, _⟩ |
      ⟨a₀, a₁, b₀, b₁, hLA, hLB, _⟩
    · exact absurd hLA hne
    · refine ⟨truncNhdOrientTet posV (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃}), ?_, ?_⟩
      · rw [hEmit_eq t, hLA, hLB]; simp
      · intro a ha; rw [hLA] at ha; rw [hOrient_tetFinset]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> simp [tetFinset]
    · refine ⟨truncNhdOrientTet posV (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}), ?_, ?_⟩
      · rw [hEmit_eq t, hLA, hLB]; simp
      · intro a ha; rw [hLA] at ha; rw [hOrient_tetFinset]
        simp only [List.mem_singleton] at ha; subst ha; simp [tetFinset]
    · refine ⟨truncNhdOrientTet posV (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}), ?_, ?_⟩
      · rw [hEmit_eq t, hLA, hLB]; simp
      · intro a ha; rw [hLA] at ha; rw [hOrient_tetFinset]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [tetFinset]
    · refine ⟨truncNhdOrientTet posV (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁}), ?_, ?_⟩
      · rw [hEmit_eq t, hLA, hLB]; simp
      · intro a ha; rw [hLA] at ha; rw [hOrient_tetFinset]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp [tetFinset]

  have hMid_tet : ∀ {a b : Fin K'.n} {t},
      a ∈ X₀ → b ∉ X₀ → t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t →
      ∃ a₀ ∈ X₀, ∃ t_V ∈ truncNhdTetEmit m K' f' t,
        mk {a₀} ∈ tetFinset t_V ∧ mk {a, b} ∈ tetFinset t_V := by
    intro a b t ha hb ht hat hbt
    have haL : a ∈ L_A t := (hLA_mem t a).mpr ⟨hat, ha⟩
    have hbL : b ∈ L_B t := (hLB_mem t b).mpr ⟨hbt, hb⟩
    rcases hTetArms t ht with ⟨hLA, _⟩ |
      ⟨_, _, _, _, _, hLB, _⟩ |
      ⟨a₀, b₀, b₁, b₂, hLA, hLB, _, _, ha₀, _⟩ |
      ⟨a₀, a₁, a₂, b₀, hLA, hLB, _, _, ha₀, _⟩ |
      ⟨a₀, a₁, b₀, b₁, hLA, hLB, _, _, ha₀, _⟩
    · rw [hLA] at haL; exact absurd haL List.not_mem_nil
    · rw [hLB] at hbL; exact absurd hbL List.not_mem_nil
    · rw [hLA] at haL; rw [hLB] at hbL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at haL hbL
      subst haL
      refine ⟨a, ha₀, truncNhdOrientTet posV (mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a, b₂}), ?_, ?_⟩
      · rw [hEmit_eq t, hLA, hLB]; simp
      · rw [hOrient_tetFinset]
        rcases hbL with rfl | rfl | rfl <;> simp [tetFinset]
    · rw [hLA] at haL; rw [hLB] at hbL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at haL hbL
      subst hbL
      refine ⟨a₀, ha₀, truncNhdOrientTet posV (mk {a₀}, mk {a₀, b}, mk {a₁, b}, mk {a₂, b}), ?_, ?_⟩
      · rw [hEmit_eq t, hLA, hLB]; simp
      · rw [hOrient_tetFinset]
        rcases haL with rfl | rfl | rfl <;> simp [tetFinset]
    · rw [hLA] at haL; rw [hLB] at hbL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at haL hbL
      rcases haL with rfl | rfl <;> rcases hbL with rfl | rfl
      · refine ⟨a, ha₀, truncNhdOrientTet posV (mk {a}, mk {a, b}, mk {a, b₁}, mk {a₁, b₁}), ?_, ?_⟩
        · rw [hEmit_eq t, hLA, hLB]; simp
        · rw [hOrient_tetFinset]; simp [tetFinset]
      · refine ⟨a, ha₀, truncNhdOrientTet posV (mk {a}, mk {a, b₀}, mk {a, b}, mk {a₁, b}), ?_, ?_⟩
        · rw [hEmit_eq t, hLA, hLB]; simp
        · rw [hOrient_tetFinset]; simp [tetFinset]
      · refine ⟨a₀, ha₀, truncNhdOrientTet posV (mk {a₀}, mk {a₀, b}, mk {a, b}, mk {a, b₁}), ?_, ?_⟩
        · rw [hEmit_eq t, hLA, hLB]; simp
        · rw [hOrient_tetFinset]; simp [tetFinset]
      · refine ⟨a₀, ha₀, truncNhdOrientTet posV (mk {a₀}, mk {a₀, b₀}, mk {a₀, b}, mk {a, b}), ?_, ?_⟩
        · rw [hEmit_eq t, hLA, hLB]; simp
        · rw [hOrient_tetFinset]; simp [tetFinset]

  have hNonOrphan : ∀ v : Fin nV, ∃ t_V ∈ tetsV, v ∈ tetFinset t_V := by
    intro v
    rw [← hmk_vSupp v]
    rcases hVert_cases (vSupp v) (hvSupp_mem v) with ⟨a, ha, hs⟩ | ⟨a, ha, b, hb, ⟨t, ht, hat, hbt⟩, hs⟩
    · rw [hs]
      obtain ⟨t, ht, hat⟩ := hValid.2.2.1 a
      have haL : a ∈ L_A t := (hLA_mem t a).mpr ⟨hat, ha⟩
      obtain ⟨t_V, ht_V, hall⟩ := hTop_tet t ht (List.ne_nil_of_mem haL)
      exact ⟨t_V, List.mem_flatMap.mpr ⟨t, ht, ht_V⟩, hall a haL⟩
    · rw [hs]
      obtain ⟨_, _, t_V, ht_V, _, hv⟩ := hMid_tet ha hb ht hat hbt
      exact ⟨t_V, List.mem_flatMap.mpr ⟨t, ht, ht_V⟩, hv⟩

  have hTetsNe : tetsV ≠ [] := by
    let u₀ : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
    obtain ⟨t_V, ht_V, _⟩ := hNonOrphan (mk {f' u₀})
    exact List.ne_nil_of_mem ht_V

  
  
  
  have hBasis_ne_zero : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n}
      {w₀ w₁ w₂ w₃ : Fin K'.n},
      t ∈ K'.tets → tetFinset t = {w₀, w₁, w₂, w₃} →
      det3Vec (K'.pos w₁ - K'.pos w₀) (K'.pos w₂ - K'.pos w₀) (K'.pos w₃ - K'.pos w₀) ≠ 0 := by
    intro t w₀ w₁ w₂ w₃ ht htet hzero
    let u₁ := K'.pos w₁ - K'.pos w₀
    let u₂ := K'.pos w₂ - K'.pos w₀
    let u₃ := K'.pos w₃ - K'.pos w₀
    have hexp : ∀ v ∈ tetFinset t, ∃ c₁ c₂ c₃ : ℝ,
        K'.pos v - K'.pos w₀ = c₁ • u₁ + c₂ • u₂ + c₃ • u₃ := by
      intro v hv
      rw [htet] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · refine ⟨0, 0, 0, ?_⟩; ext i; simp [u₁, u₂, u₃]
      · refine ⟨1, 0, 0, ?_⟩; ext i; simp [u₁, u₂, u₃]
      · refine ⟨0, 1, 0, ?_⟩; ext i; simp [u₁, u₂, u₃]
      · refine ⟨0, 0, 1, ?_⟩; ext i; simp [u₁, u₂, u₃]
    obtain ⟨d₁, d₂, d₃, hd⟩ := hexp t.1 (by simp [tetFinset])
    obtain ⟨a₁, a₂, a₃, ha⟩ := hexp t.2.1 (by simp [tetFinset])
    obtain ⟨b₁, b₂, b₃, hb⟩ := hexp t.2.2.1 (by simp [tetFinset])
    obtain ⟨c₁, c₂, c₃, hc⟩ := hexp t.2.2.2 (by simp [tetFinset])
    have he1 : K'.pos t.2.1 - K'.pos t.1 = (a₁ - d₁) • u₁ + (a₂ - d₂) • u₂ + (a₃ - d₃) • u₃ := by
      have : K'.pos t.2.1 - K'.pos t.1 = (K'.pos t.2.1 - K'.pos w₀) - (K'.pos t.1 - K'.pos w₀) := by abel
      rw [this, ha, hd]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have he2 : K'.pos t.2.2.1 - K'.pos t.1 = (b₁ - d₁) • u₁ + (b₂ - d₂) • u₂ + (b₃ - d₃) • u₃ := by
      have : K'.pos t.2.2.1 - K'.pos t.1 = (K'.pos t.2.2.1 - K'.pos w₀) - (K'.pos t.1 - K'.pos w₀) := by abel
      rw [this, hb, hd]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have he3 : K'.pos t.2.2.2 - K'.pos t.1 = (c₁ - d₁) • u₁ + (c₂ - d₂) • u₂ + (c₃ - d₃) • u₃ := by
      have : K'.pos t.2.2.2 - K'.pos t.1 = (K'.pos t.2.2.2 - K'.pos w₀) - (K'.pos t.1 - K'.pos w₀) := by abel
      rw [this, hc, hd]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdet := hValid.2.2.2.1 t ht
    rw [he1, he2, he3, hDet_lin_comb, hzero, mul_zero] at hdet
    exact lt_irrefl 0 hdet

  have hDet : ∀ t_V ∈ tetsV,
      0 < det3Vec (posV t_V.2.1 - posV t_V.1)
        (posV t_V.2.2.1 - posV t_V.1) (posV t_V.2.2.2 - posV t_V.1) := by
    intro t_V ht_V
    rcases List.mem_flatMap.mp ht_V with ⟨t, ht, ht_emit⟩
    rcases hTetArms t ht with ⟨hLA, _, _, _, _, hLB⟩ |
      ⟨a₀, a₁, a₂, a₃, hLA, hLB, _, _, _, ha₀, ha₁, ha₂, ha₃, htet⟩ |
      ⟨a₀, b₀, b₁, b₂, hLA, hLB, _, _, ha₀, hb₀, hb₁, hb₂, htet⟩ |
      ⟨a₀, a₁, a₂, b₀, hLA, hLB, _, _, ha₀, ha₁, ha₂, hb₀, htet⟩ |
      ⟨a₀, a₁, b₀, b₁, hLA, hLB, _, _, ha₀, ha₁, hb₀, hb₁, htet⟩
    · rw [hEmit_eq t, hLA, hLB] at ht_emit; exact absurd ht_emit List.not_mem_nil
    · rw [hEmit_eq t, hLA, hLB] at ht_emit
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht_emit
      subst ht_emit
      apply hOrient_det
      rw [hPos_sing ha₀, hPos_sing ha₁, hPos_sing ha₂, hPos_sing ha₃]
      exact hBasis_ne_zero ht htet
    · rw [hEmit_eq t, hLA, hLB] at ht_emit
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht_emit
      subst ht_emit
      apply hOrient_det
      have ht_a0 : a₀ ∈ tetFinset t := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t := htet ▸ by simp
      have ht_b1 : b₁ ∈ tetFinset t := htet ▸ by simp
      have ht_b2 : b₂ ∈ tetFinset t := htet ▸ by simp
      have hDAB := hBasis_ne_zero ht htet
      let u₁ := K'.pos b₀ - K'.pos a₀
      let u₂ := K'.pos b₁ - K'.pos a₀
      let u₃ := K'.pos b₂ - K'.pos a₀
      have he1 : posV (mk {a₀, b₀}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (0 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
        rw [hPos_pair ha₀ hb₀ ht ht_a0 ht_b0, hPos_sing ha₀]
        ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have he2 : posV (mk {a₀, b₁}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
        rw [hPos_pair ha₀ hb₁ ht ht_a0 ht_b1, hPos_sing ha₀]
        ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have he3 : posV (mk {a₀, b₂}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
        rw [hPos_pair ha₀ hb₂ ht ht_a0 ht_b2, hPos_sing ha₀]
        ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      dsimp only
      rw [he1, he2, he3, hDet_lin_comb]
      exact mul_ne_zero (by norm_num) hDAB
    · rw [hEmit_eq t, hLA, hLB] at ht_emit
      have ht_a0 : a₀ ∈ tetFinset t := htet ▸ by simp
      have ht_a1 : a₁ ∈ tetFinset t := htet ▸ by simp
      have ht_a2 : a₂ ∈ tetFinset t := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t := htet ▸ by simp
      have hDAB := hBasis_ne_zero ht htet
      let u₁ := K'.pos a₁ - K'.pos a₀
      let u₂ := K'.pos a₂ - K'.pos a₀
      let u₃ := K'.pos b₀ - K'.pos a₀
      have hp0 := hPos_sing ha₀; have hp1 := hPos_sing ha₁; have hp2 := hPos_sing ha₂
      have hm0 := hPos_pair ha₀ hb₀ ht ht_a0 ht_b0
      have hm1 := hPos_pair ha₁ hb₀ ht ht_a1 ht_b0
      have hm2 := hPos_pair ha₂ hb₀ ht ht_a2 ht_b0
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht_emit
      rcases ht_emit with rfl | rfl | rfl
      · apply hOrient_det; dsimp only
        have he1 : posV (mk {a₁}) - posV (mk {a₀}) = (1 : ℝ) • u₁ + (0 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hp1, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he2 : posV (mk {a₂}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (1 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hp2, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he3 : posV (mk {a₂, b₀}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm2, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he1, he2, he3, hDet_lin_comb]
        exact mul_ne_zero (by norm_num) hDAB
      · apply hOrient_det; dsimp only
        have he1 : posV (mk {a₁}) - posV (mk {a₀}) = (1 : ℝ) • u₁ + (0 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hp1, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he2 : posV (mk {a₁, b₀}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm1, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he3 : posV (mk {a₂, b₀}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm2, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he1, he2, he3, hDet_lin_comb]
        exact mul_ne_zero (by norm_num) hDAB
      · apply hOrient_det; dsimp only
        have he1 : posV (mk {a₀, b₀}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm0, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he2 : posV (mk {a₁, b₀}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm1, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he3 : posV (mk {a₂, b₀}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm2, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he1, he2, he3, hDet_lin_comb]
        exact mul_ne_zero (by norm_num) hDAB
    · rw [hEmit_eq t, hLA, hLB] at ht_emit
      have ht_a0 : a₀ ∈ tetFinset t := htet ▸ by simp
      have ht_a1 : a₁ ∈ tetFinset t := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t := htet ▸ by simp
      have ht_b1 : b₁ ∈ tetFinset t := htet ▸ by simp
      have hDAB := hBasis_ne_zero ht htet
      let u₁ := K'.pos a₁ - K'.pos a₀
      let u₂ := K'.pos b₀ - K'.pos a₀
      let u₃ := K'.pos b₁ - K'.pos a₀
      have hp0 := hPos_sing ha₀; have hp1 := hPos_sing ha₁
      have hm00 := hPos_pair ha₀ hb₀ ht ht_a0 ht_b0
      have hm01 := hPos_pair ha₀ hb₁ ht ht_a0 ht_b1
      have hm10 := hPos_pair ha₁ hb₀ ht ht_a1 ht_b0
      have hm11 := hPos_pair ha₁ hb₁ ht ht_a1 ht_b1
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht_emit
      rcases ht_emit with rfl | rfl | rfl
      · apply hOrient_det; dsimp only
        have he1 : posV (mk {a₀, b₀}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hm00, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he2 : posV (mk {a₀, b₁}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm01, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he3 : posV (mk {a₁, b₁}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm11, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he1, he2, he3, hDet_lin_comb]
        exact mul_ne_zero (by norm_num) hDAB
      · apply hOrient_det; dsimp only
        have he1 : posV (mk {a₀, b₀}) - posV (mk {a₀}) = (0 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hm00, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he2 : posV (mk {a₁, b₀}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hm10, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he3 : posV (mk {a₁, b₁}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm11, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he1, he2, he3, hDet_lin_comb]
        exact mul_ne_zero (by norm_num) hDAB
      · apply hOrient_det; dsimp only
        have he1 : posV (mk {a₁}) - posV (mk {a₀}) = (1 : ℝ) • u₁ + (0 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hp1, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he2 : posV (mk {a₁, b₀}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ + (0 : ℝ) • u₃ := by
          rw [hm10, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have he3 : posV (mk {a₁, b₁}) - posV (mk {a₀}) = (1 / 2 : ℝ) • u₁ + (0 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
          rw [hm11, hp0]; ext i; simp only [u₁, u₂, u₃, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [he1, he2, he3, hDet_lin_comb]
        exact mul_ne_zero (by norm_num) hDAB

  
  
  
  let cntV := fun (L : List (Fin nV × Fin nV × Fin nV × Fin nV)) (f : Finset (Fin nV)) =>
    (L.filter (fun t => decide (f ⊆ tetFinset t))).length

  have hCnt_flatMap : ∀ f : Finset (Fin nV),
      cntV tetsV f = (K'.tets.map (fun t => cntV (truncNhdTetEmit m K' f' t) f)).sum := by
    intro f
    dsimp only [cntV, tetsV, truncNhdTets]
    rw [List.filter_flatMap, List.length_flatMap]

  have hCnt1 : ∀ (q₁ : Fin nV × Fin nV × Fin nV × Fin nV) (f : Finset (Fin nV)),
      cntV [q₁] f = if (f.image vSupp ⊆ (tetFinset q₁).image vSupp) then 1 else 0 := by
    intro q₁ f
    dsimp only [cntV, List.filter]
    simp only [← Finset.image_subset_image_iff hvSupp_inj]
    by_cases h : f.image vSupp ⊆ (tetFinset q₁).image vSupp <;> simp [h]

  have hCnt3 : ∀ (q₁ q₂ q₃ : Fin nV × Fin nV × Fin nV × Fin nV) (f : Finset (Fin nV)),
      cntV [q₁, q₂, q₃] f =
        (if (f.image vSupp ⊆ (tetFinset q₁).image vSupp) then 1 else 0) +
        (if (f.image vSupp ⊆ (tetFinset q₂).image vSupp) then 1 else 0) +
        (if (f.image vSupp ⊆ (tetFinset q₃).image vSupp) then 1 else 0) := by
    intro q₁ q₂ q₃ f
    dsimp only [cntV, List.filter]
    simp only [← Finset.image_subset_image_iff hvSupp_inj]
    by_cases h1 : f.image vSupp ⊆ (tetFinset q₁).image vSupp <;>
      by_cases h2 : f.image vSupp ⊆ (tetFinset q₂).image vSupp <;>
      by_cases h3 : f.image vSupp ⊆ (tetFinset q₃).image vSupp <;>
      simp [h1, h2, h3]

  have hK_nodup_tets : K'.tets.Nodup :=
    hPairwise_K.imp (fun h hEq => h (congrArg tetFinset hEq))

  have hK_tet_inj : ∀ {t₁ t₂}, t₁ ∈ K'.tets → t₂ ∈ K'.tets → t₁ ≠ t₂ →
      tetFinset t₁ ≠ tetFinset t₂ := by
    have haux : ∀ (l : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
        List.Pairwise (fun a b => tetFinset a ≠ tetFinset b) l →
        ∀ {t₁ t₂}, t₁ ∈ l → t₂ ∈ l → t₁ ≠ t₂ → tetFinset t₁ ≠ tetFinset t₂ := by
      intro l hl
      induction hl with
      | nil => intro _ _ ht₁; exact absurd ht₁ List.not_mem_nil
      | @cons a as ha_as _ ih =>
        intro t₁ t₂ ht₁ ht₂ hne
        rcases List.mem_cons.mp ht₁ with rfl | h1 <;> rcases List.mem_cons.mp ht₂ with rfl | h2
        · exact absurd rfl hne
        · exact ha_as t₂ h2
        · exact (ha_as t₁ h1).symm
        · exact ih h1 h2 hne
    intro t₁ t₂
    exact haux K'.tets hPairwise_K

  have hIntCut_cnt : ∀ {t₀} (ht₀ : t₀ ∈ K'.tets) {f : Finset (Fin nV)},
      f.biUnion vSupp = tetFinset t₀ →
      cntV tetsV f = cntV (truncNhdTetEmit m K' f' t₀) f := by
    intro t₀ ht₀ f hf_supp
    rw [hCnt_flatMap f]
    refine hSum_single K'.tets hK_nodup_tets ht₀ _ ?_
    intro t ht hne
    dsimp only [cntV]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t_V ht_V hdec
    have hf_sub : f ⊆ tetFinset t_V := of_decide_eq_true hdec
    have hF_sub : tetFinset t₀ ⊆ tetFinset t := by
      rw [← hf_supp, ← (hSupp_recover t ht).2 t_V ht_V]
      exact hBiUnion_sub hf_sub
    have hEq := Finset.eq_of_subset_of_card_le hF_sub
      (by rw [hTet_card4 t ht, hTet_card4 t₀ ht₀])
    exact hK_tet_inj ht ht₀ hne hEq.symm

  have hCnt_zero_not_sub : ∀ {t} (ht : t ∈ K'.tets) {f : Finset (Fin nV)},
      ¬ (f.biUnion vSupp ⊆ tetFinset t) → cntV (truncNhdTetEmit m K' f' t) f = 0 := by
    intro t ht f hnot
    dsimp only [cntV]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t_V ht_V hdec
    apply hnot
    rw [← (hSupp_recover t ht).2 t_V ht_V]
    exact hBiUnion_sub (of_decide_eq_true hdec)

  have hFourth_vert : ∀ {t} (ht : t ∈ K'.tets) {F : Finset (Fin K'.n)},
      F.card = 3 → F ⊆ tetFinset t → ∃ w ∉ F, tetFinset t = insert w F := by
    intro t ht F hF_card hF_sub
    have hsdiff : (tetFinset t \ F).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hF_sub
      rw [hTet_card4 t ht, hF_card] at h
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff
    have hw_mem : w ∈ tetFinset t \ F := hw ▸ Finset.mem_singleton_self w
    rw [Finset.mem_sdiff] at hw_mem
    refine ⟨w, hw_mem.2, Finset.ext fun x => ?_⟩
    rw [Finset.mem_insert]
    constructor
    · intro hxt
      by_cases hxF : x ∈ F
      · exact Or.inr hxF
      · have : x ∈ tetFinset t \ F := Finset.mem_sdiff.mpr ⟨hxt, hxF⟩
        rw [hw, Finset.mem_singleton] at this
        exact Or.inl this
    · rintro (rfl | hxF)
      · exact hw_mem.1
      · exact hF_sub hxF

  have hPw1 : ∀ (x₀ : Fin K'.n), List.Pairwise (· < ·) [x₀] := fun _ => by simp
  have hPw2 : ∀ {x₀ x₁ : Fin K'.n}, x₀ < x₁ → List.Pairwise (· < ·) [x₀, x₁] :=
    fun h01 => by simp [h01]
  have hPw3 : ∀ {x₀ x₁ x₂ : Fin K'.n}, x₀ < x₁ → x₁ < x₂ →
      List.Pairwise (· < ·) [x₀, x₁, x₂] :=
    fun h01 h12 => by simp [h01, h12, lt_trans h01 h12]

  have hExt_reduce : ∀ {f : Finset (Fin nV)} {F : Finset (Fin K'.n)},
      F.card = 3 → K'.isSimplexOf F → f.biUnion vSupp = F →
      (∀ t ∈ K'.tets, F ⊆ tetFinset t → cntV (truncNhdTetEmit m K' f' t) f = 1) →
      cntV tetsV f = 1 ∨ cntV tetsV f = 2 := by
    intro f F hF_card hF_simp hfF hloc
    have heq : cntV tetsV f = (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length := by
      rw [hCnt_flatMap f, ← hSum_ite_filter K'.tets (fun t => F ⊆ tetFinset t)]
      congr 1
      apply List.map_congr_left
      intro t ht
      by_cases hsub : F ⊆ tetFinset t
      · rw [hIte1 hsub, hloc t ht hsub]
      · rw [hIte0 hsub, hCnt_zero_not_sub ht (hfF ▸ hsub)]
    rw [heq]
    exact hValid.2.2.2.2.2.1 F hF_card hF_simp

  
  have hExt_E30 : ∀ {α₀ α₁ α₂ : Fin K'.n} {t₀} {f : Finset (Fin nV)},
      t₀ ∈ K'.tets → ({α₀, α₁, α₂} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
      α₀ < α₁ → α₁ < α₂ → α₀ ∈ X₀ → α₁ ∈ X₀ → α₂ ∈ X₀ →
      f.image vSupp = {{α₀}, {α₁}, {α₂}} →
      cntV tetsV f = 1 ∨ cntV tetsV f = 2 := by
    intro α₀ α₁ α₂ t₀ f ht₀ hF_t₀ h01 h12 ha₀ ha₁ ha₂ hSf
    let F : Finset (Fin K'.n) := {α₀, α₁, α₂}
    have h02 : α₀ < α₂ := lt_trans h01 h12
    have hF_card : F.card = 3 := by simp [F, ne_of_lt h01, ne_of_lt h02, ne_of_lt h12]
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t₀⟩
    have hfF : f.biUnion vSupp = F := by rw [hBiUnion_img, hSf, hBiU3, hU_E30]
    refine hExt_reduce hF_card hF_simp hfF ?_
    intro t ht hF_sub
    obtain ⟨w, hwF, htet_w⟩ := hFourth_vert ht hF_card hF_sub
    by_cases hwX : w ∈ X₀
    · have hLB_nil : L_B t = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro v hv
        rcases (hLB_mem t v).mp hv with ⟨hvt, hvnX⟩
        rw [htet_w] at hvt
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl | rfl <;> contradiction
      rcases hTetArms t ht with ⟨_, _, _, _, _, hLB⟩ |
        ⟨a₀, a₁, a₂, a₃, hLA, hLB, _, _, _, ha_0, ha_1, ha_2, ha_3, htet⟩ |
        ⟨_, _, _, _, _, hLB, _⟩ | ⟨_, _, _, _, _, hLB, _⟩ | ⟨_, _, _, _, _, hLB, _⟩
      · rw [hLB_nil] at hLB; simp at hLB
      · rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_nil, hCnt1, hSf,
          hImg_tet4 (hVert_sing ha_0) (hVert_sing ha_1) (hVert_sing ha_2) (hVert_sing ha_3)]
        apply hIte1
        have hF_in : ({α₀, α₁, α₂} : Finset (Fin K'.n)) ⊆ {a₀, a₁, a₂, a₃} := htet ▸ hF_sub
        have h0_in : ({α₀} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₁}, {a₂}, {a₃}} : Finset _) := by
          have hm : α₀ ∈ ({a₀, a₁, a₂, a₃} : Finset _) := hF_in (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl <;> tauto
        have h1_in : ({α₁} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₁}, {a₂}, {a₃}} : Finset _) := by
          have hm : α₁ ∈ ({a₀, a₁, a₂, a₃} : Finset _) := hF_in (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl <;> tauto
        have h2_in : ({α₂} : Finset (Fin K'.n)) ∈ ({{a₀}, {a₁}, {a₂}, {a₃}} : Finset _) := by
          have hm : α₂ ∈ ({a₀, a₁, a₂, a₃} : Finset _) := hF_in (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl <;> tauto
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption
      · rw [hLB_nil] at hLB; simp at hLB
      · rw [hLB_nil] at hLB; simp at hLB
      · rw [hLB_nil] at hLB; simp at hLB
    · have hLA : L_A t = [α₀, α₁, α₂] := by
        apply hPairwise_lt_eq (hLA_pw t) (hPw3 h01 h12)
        intro v; rw [hLA_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
          · exact absurd hvX hwX
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha₂⟩
      have hLB : L_B t = [w] := by
        apply hPairwise_lt_eq (hLB_pw t) (hPw1 w)
        intro v; rw [hLB_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
          · rfl
          · exact absurd ha₀ hvnX
          · exact absurd ha₁ hvnX
          · exact absurd ha₂ hvnX
        · rintro rfl; exact ⟨Or.inl rfl, hwX⟩
      have ht_0 : α₀ ∈ tetFinset t := hF_sub (by simp [F])
      have ht_1 : α₁ ∈ tetFinset t := hF_sub (by simp [F])
      have ht_2 : α₂ ∈ tetFinset t := hF_sub (by simp [F])
      have ht_w : w ∈ tetFinset t := htet_w ▸ by simp
      rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
        hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_sing ha₂) (hVert_pair ha₂ hwX ht ht_2 ht_w),
        hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hwX ht ht_1 ht_w) (hVert_pair ha₂ hwX ht ht_2 ht_w),
        hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hwX ht ht_0 ht_w) (hVert_pair ha₁ hwX ht ht_1 ht_w) (hVert_pair ha₂ hwX ht ht_2 ht_w)]
      rw [hIte1 hSub_012,
        hIte0 (hNotSub4 (r := {α₂}) (by simp)
          (Finset.singleton_injective.ne (ne_of_gt h02))
          (Finset.singleton_injective.ne (ne_of_gt h12))
          (hSing_ne_pair ha₁ hwX) (hSing_ne_pair ha₂ hwX)),
        hIte0 (hNotSub4 (r := {α₂}) (by simp)
          (Finset.singleton_injective.ne (ne_of_gt h02))
          (hSing_ne_pair ha₀ hwX) (hSing_ne_pair ha₁ hwX) (hSing_ne_pair ha₂ hwX))]

  
  have hExt_E12 : ∀ {α₀ β₀ β₁ : Fin K'.n} {t₀} {f : Finset (Fin nV)},
      t₀ ∈ K'.tets → ({α₀, β₀, β₁} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
      β₀ < β₁ → α₀ ∈ X₀ → β₀ ∉ X₀ → β₁ ∉ X₀ →
      f.image vSupp = {{α₀}, {α₀, β₀}, {α₀, β₁}} →
      cntV tetsV f = 1 ∨ cntV tetsV f = 2 := by
    intro α₀ β₀ β₁ t₀ f ht₀ hF_t₀ hb01 ha₀ hb₀ hb₁ hSf
    let F : Finset (Fin K'.n) := {α₀, β₀, β₁}
    have hab0 : α₀ ≠ β₀ := fun h => hb₀ (h ▸ ha₀)
    have hab1 : α₀ ≠ β₁ := fun h => hb₁ (h ▸ ha₀)
    have hF_card : F.card = 3 := by simp [F, hab0, hab1, ne_of_lt hb01]
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t₀⟩
    have hfF : f.biUnion vSupp = F := by rw [hBiUnion_img, hSf, hBiU3, hU_E12]
    refine hExt_reduce hF_card hF_simp hfF ?_
    intro t ht hF_sub
    obtain ⟨w, hwF, htet_w⟩ := hFourth_vert ht hF_card hF_sub
    have hw_a0 : w ≠ α₀ := fun h => hwF (h ▸ by simp [F])
    by_cases hwX : w ∈ X₀
    · have hLB : L_B t = [β₀, β₁] := by
        apply hPairwise_lt_eq (hLB_pw t) (hPw2 hb01)
        intro v; rw [hLB_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
          · exact absurd hwX hvnX
          · exact absurd ha₀ hvnX
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hb₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb₁⟩
      have ht_a0 : α₀ ∈ tetFinset t := hF_sub (by simp [F])
      have ht_b0 : β₀ ∈ tetFinset t := hF_sub (by simp [F])
      have ht_b1 : β₁ ∈ tetFinset t := hF_sub (by simp [F])
      have ht_w : w ∈ tetFinset t := htet_w ▸ by simp
      rcases lt_or_gt_of_ne hw_a0 with hw_lt | hw_gt
      · have hLA : L_A t = [w, α₀] := by
          apply hPairwise_lt_eq (hLA_pw t) (hPw2 hw_lt)
          intro v; rw [hLA_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hvX hb₀
            · exact absurd hvX hb₁
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair hwX hb₁ ht ht_w ht_b1) (hVert_pair ha₀ hb₁ ht ht_a0 ht_b1),
          hImg_tet4 (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₀ hb₁ ht ht_a0 ht_b1),
          hImg_tet4 (hVert_sing hwX) (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₀ hb₁ ht ht_a0 ht_b1)]
        rw [hIte0 (hNotSub4 (r := {α₀}) (by simp)
            (Finset.singleton_injective.ne hw_a0.symm)
            (hSing_ne_pair hwX hb₀) (hSing_ne_pair hwX hb₁) (hSing_ne_pair ha₀ hb₁)),
          hIte0 (hNotSub4 (r := {α₀}) (by simp)
            (Finset.singleton_injective.ne hw_a0.symm)
            (hSing_ne_pair hwX hb₀) (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₀ hb₁)),
          hIte1 hSub_123]
      · have hLA : L_A t = [α₀, w] := by
          apply hPairwise_lt_eq (hLA_pw t) (hPw2 hw_gt)
          intro v; rw [hLA_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact absurd hvX hb₀
            · exact absurd hvX hb₁
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
            · exact ⟨Or.inl rfl, hwX⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₀ hb₁ ht ht_a0 ht_b1) (hVert_pair hwX hb₁ ht ht_w ht_b1),
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair hwX hb₁ ht ht_w ht_b1),
          hImg_tet4 (hVert_sing ha₀) (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair hwX hb₁ ht ht_w ht_b1)]
        rw [hIte1 hSub_012,
          hIte0 (hNotSub4 (r := {α₀, β₁}) (by simp)
            (hSing_ne_pair ha₀ hb₁).symm
            (fun h => ne_of_gt hb01 ((hPair_eq_iff ha₀ hb₁ ha₀ hb₀).mp h).2)
            (fun h => hw_a0.symm ((hPair_eq_iff ha₀ hb₁ hwX hb₀).mp h).1)
            (fun h => hw_a0.symm ((hPair_eq_iff ha₀ hb₁ hwX hb₁).mp h).1)),
          hIte0 (hNotSub4 (r := {α₀, β₁}) (by simp)
            (hSing_ne_pair ha₀ hb₁).symm (hSing_ne_pair ha₀ hb₁).symm
            (fun h => hw_a0.symm ((hPair_eq_iff ha₀ hb₁ hwX hb₀).mp h).1)
            (fun h => hw_a0.symm ((hPair_eq_iff ha₀ hb₁ hwX hb₁).mp h).1))]
    · have hLA_one : L_A t = [α₀] := by
        apply hPairwise_lt_eq (hLA_pw t) (hPw1 α₀)
        intro v; rw [hLA_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
          · exact absurd hvX hwX
          · rfl
          · exact absurd hvX hb₀
          · exact absurd hvX hb₁
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), ha₀⟩
      rcases hTetArms t ht with ⟨hLA, _⟩ | ⟨_, _, _, _, hLA, _⟩ |
        ⟨a₀, b₀, b₁, b₂, hLA, hLB, _, _, ha_0, hb_0, hb_1, hb_2, htet⟩ |
        ⟨_, _, _, _, hLA, _⟩ | ⟨_, _, _, _, hLA, _⟩
      · rw [hLA_one] at hLA; simp at hLA
      · rw [hLA_one] at hLA; simp at hLA
      · have ha_eq : a₀ = α₀ := by rw [hLA_one] at hLA; exact List.singleton_inj.mp hLA.symm
        subst ha_eq
        have ht_a0 : a₀ ∈ tetFinset t := htet ▸ by simp
        have ht_0 : b₀ ∈ tetFinset t := htet ▸ by simp
        have ht_1 : b₁ ∈ tetFinset t := htet ▸ by simp
        have ht_2 : b₂ ∈ tetFinset t := htet ▸ by simp
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_nil, hCnt1, hSf,
          hImg_tet4 (hVert_sing ha_0) (hVert_pair ha_0 hb_0 ht ht_a0 ht_0)
            (hVert_pair ha_0 hb_1 ht ht_a0 ht_1) (hVert_pair ha_0 hb_2 ht ht_a0 ht_2)]
        apply hIte1
        have hF_in : ({a₀, β₀, β₁} : Finset (Fin K'.n)) ⊆ {a₀, b₀, b₁, b₂} := htet ▸ hF_sub
        have hb0_mem : ({a₀, β₀} : Finset (Fin K'.n)) ∈
            ({{a₀}, {a₀, b₀}, {a₀, b₁}, {a₀, b₂}} : Finset _) := by
          have hm : β₀ ∈ ({a₀, b₀, b₁, b₂} : Finset _) := hF_in (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · exact absurd ha_0 hb₀
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hb1_mem : ({a₀, β₁} : Finset (Fin K'.n)) ∈
            ({{a₀}, {a₀, b₀}, {a₀, b₁}, {a₀, b₂}} : Finset _) := by
          have hm : β₁ ∈ ({a₀, b₀, b₁, b₂} : Finset _) := hF_in (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · exact absurd ha_0 hb₁
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact hb0_mem
        · exact hb1_mem
      · rw [hLA_one] at hLA; simp at hLA
      · rw [hLA_one] at hLA; simp at hLA

  
  have hExt_E21_hi : ∀ {α₀ α₁ β₀ : Fin K'.n} {t₀} {f : Finset (Fin nV)},
      t₀ ∈ K'.tets → ({α₀, α₁, β₀} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
      α₀ < α₁ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      f.image vSupp = {{α₀}, {α₁}, {α₁, β₀}} →
      cntV tetsV f = 1 ∨ cntV tetsV f = 2 := by
    intro α₀ α₁ β₀ t₀ f ht₀ hF_t₀ ha01 ha₀ ha₁ hb₀ hSf
    let F : Finset (Fin K'.n) := {α₀, α₁, β₀}
    have ha0b : α₀ ≠ β₀ := fun h => hb₀ (h ▸ ha₀)
    have ha1b : α₁ ≠ β₀ := fun h => hb₀ (h ▸ ha₁)
    have hF_card : F.card = 3 := by simp [F, ne_of_lt ha01, ha0b, ha1b]
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t₀⟩
    have hfF : f.biUnion vSupp = F := by rw [hBiUnion_img, hSf, hBiU3, hU_E21h]
    refine hExt_reduce hF_card hF_simp hfF ?_
    intro t ht hF_sub
    obtain ⟨w, hwF, htet_w⟩ := hFourth_vert ht hF_card hF_sub
    have hw_a0 : w ≠ α₀ := fun h => hwF (h ▸ by simp [F])
    have hw_a1 : w ≠ α₁ := fun h => hwF (h ▸ by simp [F])
    have hw_b0 : w ≠ β₀ := fun h => hwF (h ▸ by simp [F])
    have ht_a0 : α₀ ∈ tetFinset t := hF_sub (by simp [F])
    have ht_a1 : α₁ ∈ tetFinset t := hF_sub (by simp [F])
    have ht_b0 : β₀ ∈ tetFinset t := hF_sub (by simp [F])
    have ht_w : w ∈ tetFinset t := htet_w ▸ by simp
    by_cases hwX : w ∈ X₀
    · have hLB : L_B t = [β₀] := by
        apply hPairwise_lt_eq (hLB_pw t) (hPw1 β₀)
        intro v; rw [hLB_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
          · exact absurd hwX hvnX
          · exact absurd ha₀ hvnX
          · exact absurd ha₁ hvnX
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb₀⟩
      rcases lt_or_gt_of_ne hw_a0 with hw_lt0 | hw_gt0
      · have hLA : L_A t = [w, α₀, α₁] := by
          apply hPairwise_lt_eq (hLA_pw t) (hPw3 hw_lt0 ha01)
          intro v; rw [hLA_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hvX hb₀
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing hwX) (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing hwX) (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0)]
        rw [hIte1 hSub_123,
          hIte0 (hNotSub4 (r := {α₁}) (by simp)
            (Finset.singleton_injective.ne hw_a1.symm)
            (Finset.singleton_injective.ne (ne_of_gt ha01))
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀)),
          hIte0 (hNotSub4 (r := {α₁}) (by simp)
            (Finset.singleton_injective.ne hw_a1.symm)
            (hSing_ne_pair hwX hb₀) (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀))]
      · rcases lt_or_gt_of_ne hw_a1 with hw_lt1 | hw_gt1
        · have hLA : L_A t = [α₀, w, α₁] := by
            apply hPairwise_lt_eq (hLA_pw t) (hPw3 hw_gt0 hw_lt1)
            intro v; rw [hLA_mem, htet_w]
            simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
              · exact absurd hvX hb₀
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
              · exact ⟨Or.inl rfl, hwX⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
          rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
            hImg_tet4 (hVert_sing ha₀) (hVert_sing hwX) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0)]
          rw [hIte1 hSub_023,
            hIte0 (hNotSub4 (r := {α₁}) (by simp)
              (Finset.singleton_injective.ne (ne_of_gt ha01))
              (Finset.singleton_injective.ne hw_a1.symm)
              (hSing_ne_pair hwX hb₀) (hSing_ne_pair ha₁ hb₀)),
            hIte0 (hNotSub4 (r := {α₁}) (by simp)
              (Finset.singleton_injective.ne (ne_of_gt ha01))
              (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair hwX hb₀) (hSing_ne_pair ha₁ hb₀))]
        · have hLA : L_A t = [α₀, α₁, w] := by
            apply hPairwise_lt_eq (hLA_pw t) (hPw3 ha01 hw_gt1)
            intro v; rw [hLA_mem, htet_w]
            simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact absurd hvX hb₀
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
              · exact ⟨Or.inl rfl, hwX⟩
          rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
            hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair hwX hb₀ ht ht_w ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair hwX hb₀ ht ht_w ht_b0)]
          rw [hIte0 (hNotSub4 (r := {α₁, β₀}) (by simp)
              (hSing_ne_pair ha₁ hb₀).symm (hSing_ne_pair ha₁ hb₀).symm (hSing_ne_pair ha₁ hb₀).symm
              (fun h => hw_a1.symm ((hPair_eq_iff ha₁ hb₀ hwX hb₀).mp h).1)),
            hIte1 hSub_012,
            hIte0 (hNotSub4 (r := {α₁}) (by simp)
              (Finset.singleton_injective.ne (ne_of_gt ha01))
              (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair hwX hb₀))]
    · have hLA : L_A t = [α₀, α₁] := by
        apply hPairwise_lt_eq (hLA_pw t) (hPw2 ha01)
        intro v; rw [hLA_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
          · exact absurd hvX hwX
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hvX hb₀
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
      rcases lt_or_gt_of_ne hw_b0 with hw_lt | hw_gt
      · have hLB : L_B t = [w, β₀] := by
          apply hPairwise_lt_eq (hLB_pw t) (hPw2 hw_lt)
          intro v; rw [hLB_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
            · exact Or.inl rfl
            · exact absurd ha₀ hvnX
            · exact absurd ha₁ hvnX
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb₀⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hwX ht ht_a0 ht_w) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hwX ht ht_a0 ht_w) (hVert_pair ha₁ hwX ht ht_a1 ht_w) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hwX ht ht_a1 ht_w) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0)]
        rw [hIte0 (hNotSub4 (r := {α₁}) (by simp)
            (Finset.singleton_injective.ne (ne_of_gt ha01))
            (hSing_ne_pair ha₀ hwX) (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀)),
          hIte0 (hNotSub4 (r := {α₁}) (by simp)
            (Finset.singleton_injective.ne (ne_of_gt ha01))
            (hSing_ne_pair ha₀ hwX) (hSing_ne_pair ha₁ hwX) (hSing_ne_pair ha₁ hb₀)),
          hIte1 hSub_013]
      · have hLB : L_B t = [β₀, w] := by
          apply hPairwise_lt_eq (hLB_pw t) (hPw2 hw_gt)
          intro v; rw [hLB_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
            · exact Or.inr rfl
            · exact absurd ha₀ hvnX
            · exact absurd ha₁ hvnX
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb₀⟩
            · exact ⟨Or.inl rfl, hwX⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₀ hwX ht ht_a0 ht_w) (hVert_pair ha₁ hwX ht ht_a1 ht_w),
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair ha₁ hwX ht ht_a1 ht_w),
          hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair ha₁ hwX ht ht_a1 ht_w)]
        rw [hIte0 (hNotSub4 (r := {α₁}) (by simp)
            (Finset.singleton_injective.ne (ne_of_gt ha01))
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₀ hwX) (hSing_ne_pair ha₁ hwX)),
          hIte0 (hNotSub4 (r := {α₁}) (by simp)
            (Finset.singleton_injective.ne (ne_of_gt ha01))
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₁ hwX)),
          hIte1 hSub_012]

  
  have hExt_E21_lo : ∀ {α₀ α₁ β₀ : Fin K'.n} {t₀} {f : Finset (Fin nV)},
      t₀ ∈ K'.tets → ({α₀, α₁, β₀} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
      α₀ < α₁ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      f.image vSupp = {{α₀}, {α₀, β₀}, {α₁, β₀}} →
      cntV tetsV f = 1 ∨ cntV tetsV f = 2 := by
    intro α₀ α₁ β₀ t₀ f ht₀ hF_t₀ ha01 ha₀ ha₁ hb₀ hSf
    let F : Finset (Fin K'.n) := {α₀, α₁, β₀}
    have ha0b : α₀ ≠ β₀ := fun h => hb₀ (h ▸ ha₀)
    have ha1b : α₁ ≠ β₀ := fun h => hb₀ (h ▸ ha₁)
    have hF_card : F.card = 3 := by simp [F, ne_of_lt ha01, ha0b, ha1b]
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t₀⟩
    have hfF : f.biUnion vSupp = F := by rw [hBiUnion_img, hSf, hBiU3, hU_E21l]
    refine hExt_reduce hF_card hF_simp hfF ?_
    intro t ht hF_sub
    obtain ⟨w, hwF, htet_w⟩ := hFourth_vert ht hF_card hF_sub
    have hw_a0 : w ≠ α₀ := fun h => hwF (h ▸ by simp [F])
    have hw_a1 : w ≠ α₁ := fun h => hwF (h ▸ by simp [F])
    have hw_b0 : w ≠ β₀ := fun h => hwF (h ▸ by simp [F])
    have ht_a0 : α₀ ∈ tetFinset t := hF_sub (by simp [F])
    have ht_a1 : α₁ ∈ tetFinset t := hF_sub (by simp [F])
    have ht_b0 : β₀ ∈ tetFinset t := hF_sub (by simp [F])
    have ht_w : w ∈ tetFinset t := htet_w ▸ by simp
    by_cases hwX : w ∈ X₀
    · have hLB : L_B t = [β₀] := by
        apply hPairwise_lt_eq (hLB_pw t) (hPw1 β₀)
        intro v; rw [hLB_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
          · exact absurd hwX hvnX
          · exact absurd ha₀ hvnX
          · exact absurd ha₁ hvnX
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb₀⟩
      rcases lt_or_gt_of_ne hw_a0 with hw_lt0 | hw_gt0
      · have hLA : L_A t = [w, α₀, α₁] := by
          apply hPairwise_lt_eq (hLA_pw t) (hPw3 hw_lt0 ha01)
          intro v; rw [hLA_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hvX hb₀
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing hwX) (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing hwX) (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0)]
        rw [hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
            (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)),
          hIte1 hSub_123,
          hIte0 (hNotSub4 (r := {α₀}) (by simp)
            (Finset.singleton_injective.ne hw_a0.symm)
            (hSing_ne_pair hwX hb₀) (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀))]
      · rcases lt_or_gt_of_ne hw_a1 with hw_lt1 | hw_gt1
        · have hLA : L_A t = [α₀, w, α₁] := by
            apply hPairwise_lt_eq (hLA_pw t) (hPw3 hw_gt0 hw_lt1)
            intro v; rw [hLA_mem, htet_w]
            simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
              · exact absurd hvX hb₀
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
              · exact ⟨Or.inl rfl, hwX⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
          rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
            hImg_tet4 (hVert_sing ha₀) (hVert_sing hwX) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair hwX hb₀ ht ht_w ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0)]
          rw [hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)),
            hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => hw_a0.symm ((hPair_eq_iff ha₀ hb₀ hwX hb₀).mp h).1)
              (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)),
            hIte1 hSub_013]
        · have hLA : L_A t = [α₀, α₁, w] := by
            apply hPairwise_lt_eq (hLA_pw t) (hPw3 ha01 hw_gt1)
            intro v; rw [hLA_mem, htet_w]
            simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact absurd hvX hb₀
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
              · exact ⟨Or.inl rfl, hwX⟩
          rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
            hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_sing hwX) (hVert_pair hwX hb₀ ht ht_w ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair hwX hb₀ ht ht_w ht_b0),
            hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair hwX hb₀ ht ht_w ht_b0)]
          rw [hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => hw_a0.symm ((hPair_eq_iff ha₀ hb₀ hwX hb₀).mp h).1)),
            hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
              (fun h => hw_a0.symm ((hPair_eq_iff ha₀ hb₀ hwX hb₀).mp h).1)),
            hIte1 hSub_012]
    · have hLA : L_A t = [α₀, α₁] := by
        apply hPairwise_lt_eq (hLA_pw t) (hPw2 ha01)
        intro v; rw [hLA_mem, htet_w]
        simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
          · exact absurd hvX hwX
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hvX hb₀
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), ha₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₁⟩
      rcases lt_or_gt_of_ne hw_b0 with hw_lt | hw_gt
      · have hLB : L_B t = [w, β₀] := by
          apply hPairwise_lt_eq (hLB_pw t) (hPw2 hw_lt)
          intro v; rw [hLB_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
            · exact Or.inl rfl
            · exact absurd ha₀ hvnX
            · exact absurd ha₁ hvnX
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb₀⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hwX ht ht_a0 ht_w) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hwX ht ht_a0 ht_w) (hVert_pair ha₁ hwX ht ht_a1 ht_w) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0),
          hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hwX ht ht_a1 ht_w) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0)]
        rw [hIte1 hSub_023,
          hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
            (hSing_ne_pair ha₀ hb₀).symm
            (fun h => hw_b0.symm ((hPair_eq_iff ha₀ hb₀ ha₀ hwX).mp h).2)
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hwX).mp h).1)
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)),
          hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
            (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hwX).mp h).1)
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1))]
      · have hLB : L_B t = [β₀, w] := by
          apply hPairwise_lt_eq (hLB_pw t) (hPw2 hw_gt)
          intro v; rw [hLB_mem, htet_w]
          simp only [F, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvnX⟩
            · exact Or.inr rfl
            · exact absurd ha₀ hvnX
            · exact absurd ha₁ hvnX
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb₀⟩
            · exact ⟨Or.inl rfl, hwX⟩
        rw [hEmit_eq t, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hCnt3, hSf,
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₀ hwX ht ht_a0 ht_w) (hVert_pair ha₁ hwX ht ht_a1 ht_w),
          hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht ht_a0 ht_b0) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair ha₁ hwX ht ht_a1 ht_w),
          hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_pair ha₁ hb₀ ht ht_a1 ht_b0) (hVert_pair ha₁ hwX ht ht_a1 ht_w)]
        rw [hIte0 (hNotSub4 (r := {α₁, β₀}) (by simp)
            (hSing_ne_pair ha₁ hb₀).symm
            (fun h => ne_of_gt ha01 ((hPair_eq_iff ha₁ hb₀ ha₀ hb₀).mp h).1)
            (fun h => ne_of_gt ha01 ((hPair_eq_iff ha₁ hb₀ ha₀ hwX).mp h).1)
            (fun h => hw_b0.symm ((hPair_eq_iff ha₁ hb₀ ha₁ hwX).mp h).2)),
          hIte1 hSub_012,
          hIte0 (hNotSub4 (r := {α₀, β₀}) (by simp)
            (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
            (fun h => ne_of_lt ha01 ((hPair_eq_iff ha₀ hb₀ ha₁ hwX).mp h).1))]

  
  have hFaceCnt : ∀ f : Finset (Fin nV), f.card = 3 →
      (f.Nonempty ∧ ∃ t_V0 ∈ tetsV, f ⊆ tetFinset t_V0) →
      cntV tetsV f = 1 ∨ cntV tetsV f = 2 := by
    intro f hf_card ⟨_, t_V0, ht_V0, hf_sub0⟩
    have hSf_card : (f.image vSupp).card = 3 := by
      rw [Finset.card_image_of_injective _ hvSupp_inj, hf_card]
    have hSf_sub0 : f.image vSupp ⊆ (tetFinset t_V0).image vSupp :=
      (Finset.image_subset_image_iff hvSupp_inj).mpr hf_sub0
    rcases List.mem_flatMap.mp ht_V0 with ⟨t₀, ht₀, ht_emit0⟩
    rcases hTetArms t₀ ht₀ with ⟨hLA, _, _, _, _, hLB⟩ |
      ⟨a₀, a₁, a₂, a₃, hLA, hLB, h01, h12, h23, ha₀, ha₁, ha₂, ha₃, htet⟩ |
      ⟨a₀, b₀, b₁, b₂, hLA, hLB, hb01, hb12, ha₀, hb₀, hb₁, hb₂, htet⟩ |
      ⟨a₀, a₁, a₂, b₀, hLA, hLB, h01, h12, ha₀, ha₁, ha₂, hb₀, htet⟩ |
      ⟨a₀, a₁, b₀, b₁, hLA, hLB, h01, hb01, ha₀, ha₁, hb₀, hb₁, htet⟩
    · rw [hEmit_eq t₀, hLA, hLB] at ht_emit0; exact absurd ht_emit0 List.not_mem_nil
    
    · rw [hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_nil, List.mem_singleton] at ht_emit0
      subst ht_emit0
      rw [hImg_tet4 (hVert_sing ha₀) (hVert_sing ha₁) (hVert_sing ha₂) (hVert_sing ha₃)] at hSf_sub0
      have h02 := lt_trans h01 h12; have h03 := lt_trans h02 h23; have h13 := lt_trans h12 h23
      rcases hSub4_card3
          (Finset.singleton_injective.ne (ne_of_lt h01))
          (Finset.singleton_injective.ne (ne_of_lt h02))
          (Finset.singleton_injective.ne (ne_of_lt h03))
          (Finset.singleton_injective.ne (ne_of_lt h12))
          (Finset.singleton_injective.ne (ne_of_lt h13))
          (Finset.singleton_injective.ne (ne_of_lt h23)) hSf_sub0 hSf_card with
        hSf | hSf | hSf | hSf
      · exact hExt_E30 ht₀ (htet ▸ hSub_123) h12 h23 ha₁ ha₂ ha₃ hSf
      · exact hExt_E30 ht₀ (htet ▸ hSub_023) h02 h23 ha₀ ha₂ ha₃ hSf
      · exact hExt_E30 ht₀ (htet ▸ hSub_013) h01 h13 ha₀ ha₁ ha₃ hSf
      · exact hExt_E30 ht₀ (htet ▸ hSub_012) h01 h12 ha₀ ha₁ ha₂ hSf
    
    · rw [hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_nil, List.mem_singleton] at ht_emit0
      subst ht_emit0
      have ht_a0 : a₀ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_b1 : b₁ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_b2 : b₂ ∈ tetFinset t₀ := htet ▸ by simp
      have himg := hImg_tet4 (hVert_sing ha₀) (hVert_pair ha₀ hb₀ ht₀ ht_a0 ht_b0)
        (hVert_pair ha₀ hb₁ ht₀ ht_a0 ht_b1) (hVert_pair ha₀ hb₂ ht₀ ht_a0 ht_b2)
      rw [himg] at hSf_sub0
      have hb02 := lt_trans hb01 hb12
      rcases hSub4_card3
          (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₀ hb₁) (hSing_ne_pair ha₀ hb₂)
          (fun h => ne_of_lt hb01 ((hPair_eq_iff ha₀ hb₀ ha₀ hb₁).mp h).2)
          (fun h => ne_of_lt hb02 ((hPair_eq_iff ha₀ hb₀ ha₀ hb₂).mp h).2)
          (fun h => ne_of_lt hb12 ((hPair_eq_iff ha₀ hb₁ ha₀ hb₂).mp h).2)
          hSf_sub0 hSf_card with hSf | hSf | hSf | hSf
      · left
        rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_cutQ1, htet]),
          hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_nil, hCnt1, himg, hSf,
          hIte1 hSub_123]
      · exact hExt_E12 ht₀ (htet ▸ hSub_023) hb12 ha₀ hb₁ hb₂ hSf
      · exact hExt_E12 ht₀ (htet ▸ hSub_013) hb02 ha₀ hb₀ hb₂ hSf
      · exact hExt_E12 ht₀ (htet ▸ hSub_012) hb01 ha₀ hb₀ hb₁ hSf
    
    · have ht_a0 : a₀ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_a1 : a₁ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_a2 : a₂ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t₀ := htet ▸ by simp
      have hs_a0 := hVert_sing ha₀; have hs_a1 := hVert_sing ha₁; have hs_a2 := hVert_sing ha₂
      have hs_m0 := hVert_pair ha₀ hb₀ ht₀ ht_a0 ht_b0
      have hs_m1 := hVert_pair ha₁ hb₀ ht₀ ht_a1 ht_b0
      have hs_m2 := hVert_pair ha₂ hb₀ ht₀ ht_a2 ht_b0
      have himg1 := hImg_tet4 hs_a0 hs_a1 hs_a2 hs_m2
      have himg2 := hImg_tet4 hs_a0 hs_a1 hs_m1 hs_m2
      have himg3 := hImg_tet4 hs_a0 hs_m0 hs_m1 hs_m2
      have h02 := lt_trans h01 h12
      rw [hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil] at ht_emit0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_emit0
      rcases ht_emit0 with rfl | rfl | rfl
      · rw [himg1] at hSf_sub0
        rcases hSub4_card3
            (Finset.singleton_injective.ne (ne_of_lt h01))
            (Finset.singleton_injective.ne (ne_of_lt h02))
            (hSing_ne_pair ha₂ hb₀)
            (Finset.singleton_injective.ne (ne_of_lt h12))
            (hSing_ne_pair ha₂ hb₀)
            (hSing_ne_pair ha₂ hb₀) hSf_sub0 hSf_card with hSf | hSf | hSf | hSf
        · exact hExt_E21_hi ht₀ (htet ▸ hSub_123) h12 ha₁ ha₂ hb₀ hSf
        · exact hExt_E21_hi ht₀ (htet ▸ hSub_023) h02 ha₀ ha₂ hb₀ hSf
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intP12, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte1 hSub_013, hIte1 hSub_013,
            hIte0 (hNotSub4 (r := {a₁}) (by simp)
              (Finset.singleton_injective.ne (ne_of_gt h01))
              (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₂ hb₀))]
        · exact hExt_E30 ht₀ (htet ▸ hSub_012) h01 h12 ha₀ ha₁ ha₂ hSf
      · rw [himg2] at hSf_sub0
        rcases hSub4_card3
            (Finset.singleton_injective.ne (ne_of_lt h01))
            (hSing_ne_pair ha₁ hb₀)
            (hSing_ne_pair ha₂ hb₀)
            (hSing_ne_pair ha₁ hb₀)
            (hSing_ne_pair ha₂ hb₀)
            (fun h => ne_of_lt h12 ((hPair_eq_iff ha₁ hb₀ ha₂ hb₀).mp h).1)
            hSf_sub0 hSf_card with hSf | hSf | hSf | hSf
        · exact hExt_E21_lo ht₀ (htet ▸ hSub_123) h12 ha₁ ha₂ hb₀ hSf
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intP23, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte0 (hNotSub4 (r := {a₁, b₀}) (by simp)
              (hSing_ne_pair ha₁ hb₀).symm (hSing_ne_pair ha₁ hb₀).symm (hSing_ne_pair ha₁ hb₀).symm
              (fun h => ne_of_lt h12 ((hPair_eq_iff ha₁ hb₀ ha₂ hb₀).mp h).1)),
            hIte1 hSub_023, hIte1 hSub_023]
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intP12, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte1 hSub_013, hIte1 hSub_013,
            hIte0 (hNotSub4 (r := {a₁}) (by simp)
              (Finset.singleton_injective.ne (ne_of_gt h01))
              (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₂ hb₀))]
        · exact hExt_E21_hi ht₀ (htet ▸ hSub_013) h01 ha₀ ha₁ hb₀ hSf
      · rw [himg3] at hSf_sub0
        rcases hSub4_card3
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₂ hb₀)
            (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
            (fun h => ne_of_lt h02 ((hPair_eq_iff ha₀ hb₀ ha₂ hb₀).mp h).1)
            (fun h => ne_of_lt h12 ((hPair_eq_iff ha₁ hb₀ ha₂ hb₀).mp h).1)
            hSf_sub0 hSf_card with hSf | hSf | hSf | hSf
        · left
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_cutP3, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte0 (hNotSub4 (r := {a₀, b₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => ne_of_lt h02 ((hPair_eq_iff ha₀ hb₀ ha₂ hb₀).mp h).1)),
            hIte0 (hNotSub4 (r := {a₀, b₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
              (fun h => ne_of_lt h02 ((hPair_eq_iff ha₀ hb₀ ha₂ hb₀).mp h).1)),
            hIte1 hSub_123]
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intP23, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte0 (hNotSub4 (r := {a₁, b₀}) (by simp)
              (hSing_ne_pair ha₁ hb₀).symm (hSing_ne_pair ha₁ hb₀).symm (hSing_ne_pair ha₁ hb₀).symm
              (fun h => ne_of_lt h12 ((hPair_eq_iff ha₁ hb₀ ha₂ hb₀).mp h).1)),
            hIte1 hSub_023, hIte1 hSub_023]
        · exact hExt_E21_lo ht₀ (htet ▸ hSub_023) h02 ha₀ ha₂ hb₀ hSf
        · exact hExt_E21_lo ht₀ (htet ▸ hSub_013) h01 ha₀ ha₁ hb₀ hSf
    
    · have ht_a0 : a₀ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_a1 : a₁ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_b0 : b₀ ∈ tetFinset t₀ := htet ▸ by simp
      have ht_b1 : b₁ ∈ tetFinset t₀ := htet ▸ by simp
      have hs_a0 := hVert_sing ha₀; have hs_a1 := hVert_sing ha₁
      have hs_00 := hVert_pair ha₀ hb₀ ht₀ ht_a0 ht_b0
      have hs_01 := hVert_pair ha₀ hb₁ ht₀ ht_a0 ht_b1
      have hs_10 := hVert_pair ha₁ hb₀ ht₀ ht_a1 ht_b0
      have hs_11 := hVert_pair ha₁ hb₁ ht₀ ht_a1 ht_b1
      have himg1 := hImg_tet4 hs_a0 hs_00 hs_01 hs_11
      have himg2 := hImg_tet4 hs_a0 hs_00 hs_10 hs_11
      have himg3 := hImg_tet4 hs_a0 hs_a1 hs_10 hs_11
      rw [hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil] at ht_emit0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_emit0
      rcases ht_emit0 with rfl | rfl | rfl
      · rw [himg1] at hSf_sub0
        rcases hSub4_card3
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₀ hb₁) (hSing_ne_pair ha₁ hb₁)
            (fun h => ne_of_lt hb01 ((hPair_eq_iff ha₀ hb₀ ha₀ hb₁).mp h).2)
            (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₁).mp h).1)
            (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₁).mp h).1)
            hSf_sub0 hSf_card with hSf | hSf | hSf | hSf
        · left
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_cutT1, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte1 hSub_123,
            hIte0 (hNotSub4 (r := {a₀, b₁}) (by simp)
              (hSing_ne_pair ha₀ hb₁).symm
              (fun h => ne_of_gt hb01 ((hPair_eq_iff ha₀ hb₁ ha₀ hb₀).mp h).2)
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₀).mp h).1)
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₁).mp h).1)),
            hIte0 (hNotSub4 (r := {a₀, b₁}) (by simp)
              (hSing_ne_pair ha₀ hb₁).symm (hSing_ne_pair ha₀ hb₁).symm
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₀).mp h).1)
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₁ ha₁ hb₁).mp h).1))]
        · exact hExt_E21_lo ht₀ (htet ▸ hSub_013) h01 ha₀ ha₁ hb₁ hSf
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intT12, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte1 hSub_013, hIte1 hSub_013,
            hIte0 (hNotSub4 (r := {a₀, b₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₁).mp h).1))]
        · exact hExt_E12 ht₀ (htet ▸ hSub_023) hb01 ha₀ hb₀ hb₁ hSf
      · rw [himg2] at hSf_sub0
        rcases hSub4_card3
            (hSing_ne_pair ha₀ hb₀) (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₁ hb₁)
            (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
            (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₁).mp h).1)
            (fun h => ne_of_lt hb01 ((hPair_eq_iff ha₁ hb₀ ha₁ hb₁).mp h).2)
            hSf_sub0 hSf_card with hSf | hSf | hSf | hSf
        · left
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_cutT2, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte0 (hNotSub4 (r := {a₁, b₀}) (by simp)
              (hSing_ne_pair ha₁ hb₀).symm
              (fun h => ne_of_gt h01 ((hPair_eq_iff ha₁ hb₀ ha₀ hb₀).mp h).1)
              (fun h => ne_of_gt h01 ((hPair_eq_iff ha₁ hb₀ ha₀ hb₁).mp h).1)
              (fun h => ne_of_lt hb01 ((hPair_eq_iff ha₁ hb₀ ha₁ hb₁).mp h).2)),
            hIte1 hSub_123,
            hIte0 (hNotSub4 (r := {a₀, b₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₁).mp h).1))]
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intT23, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte0 (hNotSub4 (r := {a₁, b₀}) (by simp)
              (hSing_ne_pair ha₁ hb₀).symm
              (fun h => ne_of_gt h01 ((hPair_eq_iff ha₁ hb₀ ha₀ hb₀).mp h).1)
              (fun h => ne_of_gt h01 ((hPair_eq_iff ha₁ hb₀ ha₀ hb₁).mp h).1)
              (fun h => ne_of_lt hb01 ((hPair_eq_iff ha₁ hb₀ ha₁ hb₁).mp h).2)),
            hIte1 hSub_023, hIte1 hSub_023]
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intT12, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte1 hSub_013, hIte1 hSub_013,
            hIte0 (hNotSub4 (r := {a₀, b₀}) (by simp)
              (hSing_ne_pair ha₀ hb₀).symm (hSing_ne_pair ha₀ hb₀).symm
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₀).mp h).1)
              (fun h => ne_of_lt h01 ((hPair_eq_iff ha₀ hb₀ ha₁ hb₁).mp h).1))]
        · exact hExt_E21_lo ht₀ (htet ▸ hSub_012) h01 ha₀ ha₁ hb₀ hSf
      · rw [himg3] at hSf_sub0
        rcases hSub4_card3
            (Finset.singleton_injective.ne (ne_of_lt h01))
            (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₁ hb₁)
            (hSing_ne_pair ha₁ hb₀) (hSing_ne_pair ha₁ hb₁)
            (fun h => ne_of_lt hb01 ((hPair_eq_iff ha₁ hb₀ ha₁ hb₁).mp h).2)
            hSf_sub0 hSf_card with hSf | hSf | hSf | hSf
        · exact hExt_E12 ht₀ (htet ▸ hSub_123) hb01 ha₁ hb₀ hb₁ hSf
        · right
          rw [hIntCut_cnt ht₀ (by rw [hBiUnion_img, hSf, hBiU3, hU_intT23, htet]),
            hEmit_eq t₀, hLA, hLB, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            hCnt3, himg1, himg2, himg3, hSf,
            hIte0 (hNotSub4 (r := {a₁, b₀}) (by simp)
              (hSing_ne_pair ha₁ hb₀).symm
              (fun h => ne_of_gt h01 ((hPair_eq_iff ha₁ hb₀ ha₀ hb₀).mp h).1)
              (fun h => ne_of_gt h01 ((hPair_eq_iff ha₁ hb₀ ha₀ hb₁).mp h).1)
              (fun h => ne_of_lt hb01 ((hPair_eq_iff ha₁ hb₀ ha₁ hb₁).mp h).2)),
            hIte1 hSub_023, hIte1 hSub_023]
        · exact hExt_E21_hi ht₀ (htet ▸ hSub_013) h01 ha₀ ha₁ hb₁ hSf
        · exact hExt_E21_hi ht₀ (htet ▸ hSub_012) h01 ha₀ ha₁ hb₀ hSf

  
  
  
  let AdjV := fun (u v : Fin nV) => ∃ t_V ∈ tetsV, u ∈ tetFinset t_V ∧ v ∈ tetFinset t_V

  have hAdj_top : ∀ {t} (ht : t ∈ K'.tets) {a a' : Fin K'.n},
      a ∈ tetFinset t → a ∈ X₀ → a' ∈ tetFinset t → a' ∈ X₀ →
      AdjV (mk {a}) (mk {a'}) := by
    intro t ht a a' hat haX hat' haX'
    have haL : a ∈ L_A t := (hLA_mem t a).mpr ⟨hat, haX⟩
    have haL' : a' ∈ L_A t := (hLA_mem t a').mpr ⟨hat', haX'⟩
    obtain ⟨t_V, ht_V, hall⟩ := hTop_tet t ht (List.ne_nil_of_mem haL)
    exact ⟨t_V, List.mem_flatMap.mpr ⟨t, ht, ht_V⟩, hall a haL, hall a' haL'⟩

  have hm1 : 1 ≤ m := hDisk.1
  have h0_lt : 0 < 2 * m + 1 := Nat.zero_lt_succ (2 * m)
  let u₀ : GridVert m := (⟨0, h0_lt⟩, ⟨0, h0_lt⟩)
  let v₀ : Fin nV := mk {f' u₀}

  have hRow0 : ∀ (ix : ℕ) (hix : ix < 2 * m + 1),
      Relation.ReflTransGen AdjV v₀ (mk {f' (⟨ix, hix⟩, ⟨0, h0_lt⟩)}) := by
    intro ix
    induction ix with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk1
      have hk0 : k < 2 * m + 1 := Nat.lt_of_succ_lt hk1
      have h01_lt : 0 + 1 < 2 * m + 1 := by omega
      obtain ⟨t, ht, hsub⟩ := (hDisk.2.1 k 0 hk1 h01_lt).1
      have ha : f' (⟨k, hk0⟩, ⟨0, h0_lt⟩) ∈ tetFinset t := hsub (by simp)
      have hb : f' (⟨k + 1, hk1⟩, ⟨0, h0_lt⟩) ∈ tetFinset t := hsub (by simp)
      exact Relation.ReflTransGen.tail (ih hk0)
        (hAdj_top ht ha (Finset.mem_image_of_mem f' (Finset.mem_univ _))
          hb (Finset.mem_image_of_mem f' (Finset.mem_univ _)))

  have hCol : ∀ (ix : ℕ) (hix : ix < 2 * m + 1) (iy : ℕ) (hiy : iy < 2 * m + 1),
      Relation.ReflTransGen AdjV
        (mk {f' (⟨ix, hix⟩, ⟨0, h0_lt⟩)}) (mk {f' (⟨ix, hix⟩, ⟨iy, hiy⟩)}) := by
    intro ix hix iy
    induction iy with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ j ih =>
      intro hj1
      have hj0 : j < 2 * m + 1 := Nat.lt_of_succ_lt hj1
      have hstep : AdjV (mk {f' (⟨ix, hix⟩, ⟨j, hj0⟩)}) (mk {f' (⟨ix, hix⟩, ⟨j + 1, hj1⟩)}) := by
        by_cases hix_lt : ix < 2 * m
        · have hix1 : ix + 1 < 2 * m + 1 := by omega
          obtain ⟨t, ht, hsub⟩ := (hDisk.2.1 ix j hix1 hj1).2
          exact hAdj_top ht (hsub (by simp)) (Finset.mem_image_of_mem f' (Finset.mem_univ _))
            (hsub (by simp)) (Finset.mem_image_of_mem f' (Finset.mem_univ _))
        · have hix_eq : ix = 2 * m := by omega
          let ix' : ℕ := 2 * m - 1
          have hix'1 : ix' + 1 < 2 * m + 1 := by omega
          have hix'_eq : ix' + 1 = ix := by omega
          obtain ⟨t, ht, hsub⟩ := (hDisk.2.1 ix' j hix'1 hj1).1
          have hv1 : (⟨ix, hix⟩, ⟨j, hj0⟩) =
              ((⟨ix' + 1, hix'1⟩, ⟨j, hj0⟩) : GridVert m) :=
            Prod.ext (Fin.ext hix'_eq.symm) rfl
          have hv2 : (⟨ix, hix⟩, ⟨j + 1, hj1⟩) =
              ((⟨ix' + 1, hix'1⟩, ⟨j + 1, hj1⟩) : GridVert m) :=
            Prod.ext (Fin.ext hix'_eq.symm) rfl
          rw [hv1, hv2]
          exact hAdj_top ht (hsub (by simp)) (Finset.mem_image_of_mem f' (Finset.mem_univ _))
            (hsub (by simp)) (Finset.mem_image_of_mem f' (Finset.mem_univ _))
      exact Relation.ReflTransGen.tail (ih hj0) hstep

  have hGrid_reach : ∀ u : GridVert m, Relation.ReflTransGen AdjV v₀ (mk {f' u}) :=
    fun ⟨⟨ix, hix⟩, ⟨iy, hiy⟩⟩ => Relation.ReflTransGen.trans (hRow0 ix hix) (hCol ix hix iy hiy)

  have hAll_reach : ∀ v : Fin nV, Relation.ReflTransGen AdjV v₀ v := by
    intro v
    rw [← hmk_vSupp v]
    rcases hVert_cases (vSupp v) (hvSupp_mem v) with ⟨a, ha, hs⟩ | ⟨a, ha, b, hb, ⟨t, ht, hat, hbt⟩, hs⟩
    · rw [hs]
      rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
      exact hGrid_reach u
    · rw [hs]
      obtain ⟨a₀, ha₀, t_V, ht_V, hm_a0, hm_ab⟩ := hMid_tet ha hb ht hat hbt
      rcases Finset.mem_image.mp ha₀ with ⟨u, _, rfl⟩
      exact Relation.ReflTransGen.tail (hGrid_reach u)
        ⟨t_V, List.mem_flatMap.mpr ⟨t, ht, ht_V⟩, hm_a0, hm_ab⟩

  have hSimplex_conv : ∀ S : Finset (Fin nV), Convex ℝ (simplexCarrier nV S) := by
    intro S x hx y hy α β hα hβ hαβ
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg hα (hx.1 i)) (mul_nonneg hβ (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hx.2.1, hy.2.1]
      linarith
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  let δ : Fin nV → (Fin nV → ℝ) := fun u i => if i = u then 1 else 0
  have hDelta_mem : ∀ {S : Finset (Fin nV)} {u : Fin nV}, u ∈ S → δ u ∈ simplexCarrier nV S := by
    intro S u hu
    refine ⟨fun i => by dsimp [δ]; split_ifs <;> norm_num, ?_, ?_⟩
    · simp [δ]
    · intro i hi; dsimp [δ]; split_ifs with hEq
      · exact absurd (hEq ▸ hu) hi
      · rfl

  have hPropagate : ∀ (A B : Set (Fin nV → ℝ)),
      IsOpen A → IsOpen B →
      (truncNhdCombMan m K' f').carrier ⊆ A ∪ B →
      (truncNhdCombMan m K' f').carrier ∩ (A ∩ B) = ∅ →
      δ v₀ ∈ A →
      (truncNhdCombMan m K' f').carrier ⊆ A := by
    intro A B hOA hOB hSubAB hDisjAB hv0A
    have hTet_in_A : ∀ {t_V}, t_V ∈ tetsV → ∀ {u}, u ∈ tetFinset t_V → δ u ∈ A →
        simplexCarrier nV (tetFinset t_V) ⊆ A := by
      intro t_V ht_V u hu hduA
      let s := simplexCarrier nV (tetFinset t_V)
      have hs_car : s ⊆ (truncNhdCombMan m K' f').carrier := fun w hw => ⟨t_V, ht_V, hw⟩
      have hs_pre : IsPreconnected s := (hSimplex_conv (tetFinset t_V)).isPreconnected
      have hs_disj : s ∩ (A ∩ B) = ∅ :=
        _root_.Set.eq_empty_of_subset_empty (hDisjAB ▸ _root_.Set.inter_subset_inter_left _ hs_car)
      rcases isPreconnected_iff_subset_of_disjoint.mp hs_pre A B hOA hOB
          (hs_car.trans hSubAB) hs_disj with hsA | hsB
      · exact hsA
      · exfalso
        have hdu_s : δ u ∈ s := hDelta_mem hu
        have hmem : δ u ∈ (truncNhdCombMan m K' f').carrier ∩ (A ∩ B) :=
          ⟨hs_car hdu_s, hduA, hsB hdu_s⟩
        rw [hDisjAB] at hmem
        exact hmem
    have hStep : ∀ {u v : Fin nV}, δ u ∈ A → AdjV u v → δ v ∈ A := by
      rintro u v hduA ⟨t_V, ht_V, hu, hv⟩
      exact hTet_in_A ht_V hu hduA (hDelta_mem hv)
    have hAllA : ∀ v : Fin nV, δ v ∈ A := by
      intro v
      induction hAll_reach v with
      | refl => exact hv0A
      | tail _ hbc ih => exact hStep ih hbc
    rintro w ⟨t_V, ht_V, hw⟩
    have ht1 : t_V.1 ∈ tetFinset t_V := by simp [tetFinset]
    exact hTet_in_A ht_V ht1 (hAllA t_V.1) hw

  have hPreconn : IsPreconnected (truncNhdCombMan m K' f').carrier := by
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U₁ U₂ hO₁ hO₂ hSub hDisj
    obtain ⟨t_V0, ht_V0, hv0_mem⟩ := hNonOrphan v₀
    have hv0_car : δ v₀ ∈ (truncNhdCombMan m K' f').carrier :=
      ⟨t_V0, ht_V0, hDelta_mem hv0_mem⟩
    rcases hSub hv0_car with hv0_1 | hv0_2
    · exact Or.inl (hPropagate U₁ U₂ hO₁ hO₂ hSub hDisj hv0_1)
    · have hSub' : (truncNhdCombMan m K' f').carrier ⊆ U₂ ∪ U₁ :=
        _root_.Set.union_comm U₁ U₂ ▸ hSub
      have hDisj' : (truncNhdCombMan m K' f').carrier ∩ (U₂ ∩ U₁) = ∅ :=
        _root_.Set.inter_comm U₁ U₂ ▸ hDisj
      exact Or.inr (hPropagate U₂ U₁ hO₂ hO₁ hSub' hDisj' hv0_2)

  
  
  
  have hvSupp_card_pos : ∀ u : Fin nV, 0 < (vSupp u).card := by
    intro u
    rw [Finset.card_pos]
    rcases hVert_cases (vSupp u) (hvSupp_mem u) with ⟨a, _, hs⟩ | ⟨a, _, b, _, _, hs⟩
    · exact ⟨a, hs ▸ Finset.mem_singleton_self a⟩
    · exact ⟨a, hs ▸ Finset.mem_insert_self a {b}⟩

  have hOldBdry : ∀ f ∈ truncNhdOldBdry m K' f',
      (f.card = 3 ∧ cntV tetsV f = 1) ∧
      (truncNhdCombMan m K' f').geomMap '' (simplexCarrier nV f) ⊆ M \ interior M := by
    intro f hf
    unfold truncNhdOldBdry at hf
    dsimp only at hf
    rw [Finset.mem_toList, Finset.mem_filter] at hf
    obtain ⟨_, hf_card, hf_len, hF_old⟩ := hf
    refine ⟨⟨hf_card, hf_len⟩, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    let F : Finset (Fin K'.n) := f.biUnion vSupp
    let ι₂ := truncNhdInclusion m K' f'
    let z : Fin K'.n → ℝ := ι₂ w
    have hwt_sum : ∀ u : Fin nV,
        ∑ i : Fin K'.n, (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) = 1 := by
      intro u
      have hne : ((vSupp u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hvSupp_card_pos u))
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Fin K'.n)).filter (fun i => i ∈ vSupp u) = vSupp u := by
        ext i; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]
    have hz_mem : z ∈ simplexCarrier K'.n F := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        change 0 ≤ ∑ u : Fin nV, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)
        apply Finset.sum_nonneg
        intro u _
        refine mul_nonneg (hw.1 u) ?_
        split_ifs
        · exact inv_nonneg.mpr (Nat.cast_nonneg _)
        · norm_num
      · change ∑ i : Fin K'.n, ∑ u : Fin nV,
            w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) = 1
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hwt_sum, mul_one]
        exact hw.2.1
      · intro i hiF
        change ∑ u : Fin nV, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) = 0
        apply Finset.sum_eq_zero
        intro u _
        by_cases huf : u ∈ f
        · have hi_not : i ∉ vSupp u := fun hi => hiF (Finset.mem_biUnion.mpr ⟨u, huf, hi⟩)
          rw [if_neg hi_not, mul_zero]
        · rw [hw.2.2 u huf, zero_mul]
    have hgeom_eq : K'.geomMap z = (truncNhdCombMan m K' f').geomMap w := by
      change ∑ i : Fin K'.n,
          (∑ u : Fin nV, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) • K'.pos i =
        ∑ u : Fin nV, (w u) • posV u
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [mul_smul, ← Finset.smul_sum]
      congr 1
      have hite : ∀ i : Fin K'.n,
          (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) • K'.pos i =
          if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ • K'.pos i else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Fin K'.n)).filter (fun i => i ∈ vSupp u) = vSupp u := by
        ext i; simp
      rw [hfilt, ← Finset.smul_sum]
      rfl
    rw [← hgeom_eq]
    exact (hValid.2.2.2.2.2.2.2.2.2.2 F hF_old).2 (_root_.Set.mem_image_of_mem _ hz_mem)

  exact ⟨hTetsNe, hNodup, hNonOrphan, hDet, hFaceCnt, hPreconn, hOldBdry⟩


theorem trunc_nhd_subdiv_edge_bdry_iff : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      let V := truncNhdCombMan m K' f'
      ∀ e : Finset (Fin V.n), e.card = 2 → V.isSimplexOf e →
        (e.biUnion (truncNhdVertSupp m K' f')).card = 2 →
        let e₀ := e.biUnion (truncNhdVertSupp m K' f')
        K'.isSimplexOf e₀ ∧
        ((∃ fb : Finset (Fin V.n), V.isBdryFace fb ∧ e ⊆ fb) ↔
          (∃ F : Finset (Fin K'.n), K'.isBdryFace F ∧ e₀ ⊆ F)) :=
by
  
  have hMem3_0 : ∀ {α : Type} [DecidableEq α] (x y z : α), x ∈ ({x, y, z} : Finset α) := by
    intro α _ x y z; simp
  have hMem3_1 : ∀ {α : Type} [DecidableEq α] (x y z : α), y ∈ ({x, y, z} : Finset α) := by
    intro α _ x y z; simp
  have hMem3_2 : ∀ {α : Type} [DecidableEq α] (x y z : α), z ∈ ({x, y, z} : Finset α) := by
    intro α _ x y z; simp
  have hSub23_01 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({a, b} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> tauto
  have hSub23_02 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({a, c} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> tauto
  have hSub23_12 : ∀ {α : Type} [DecidableEq α] (a b c : α), ({b, c} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl <;> tauto
  have hSub34_012 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> tauto
  have hSub34_013 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, d} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> tauto
  have hSub34_023 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, c, d} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> tauto
  have hSub34_123 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({b, c, d} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> tauto
  have hTripleSub4 : ∀ {α : Type} [DecidableEq α] {x y z a b c d : α},
      (x = a ∨ x = b ∨ x = c ∨ x = d) →
      (y = a ∨ y = b ∨ y = c ∨ y = d) →
      (z = a ∨ z = b ∨ z = c ∨ z = d) →
      ({x, y, z} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ x y z a b c d hx hy hz u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> tauto
  have hNotMem4 : ∀ {α : Type} [DecidableEq α] {u a b c d : α},
      u ≠ a → u ≠ b → u ≠ c → u ≠ d → u ∉ ({a, b, c, d} : Finset α) := by
    intro α _ u a b c d ha hb hc hd h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> contradiction
  have hNotSubOfNotMem : ∀ {α : Type} {fb S : Finset α} {u : α},
      u ∈ fb → u ∉ S → ¬ (fb ⊆ S) :=
    fun hu hnot hsub => hnot (hsub hu)
  have hCard3OfNe : ∀ {α : Type} [DecidableEq α] {a b c : α},
      a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset α).card = 3 := by
    intro α _ a b c hab hac hbc
    have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
    rw [Finset.card_insert_of_notMem ha, Finset.card_pair hbc]
  have hCard4OfNe : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset α).card = 4 := by
    intro α _ a b c d hab hac had hbc hbd hcd
    have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
    rw [Finset.card_insert_of_notMem ha, hCard3OfNe hbc hbd hcd]
  have hSub4 : ∀ {α : Type} [DecidableEq α] {fb : Finset α} {v₀ v₁ v₂ v₃ : α},
      fb.card = 3 → fb ⊆ {v₀, v₁, v₂, v₃} →
      fb = {v₁, v₂, v₃} ∨ fb = {v₀, v₂, v₃} ∨ fb = {v₀, v₁, v₃} ∨ fb = {v₀, v₁, v₂} := by
    intro α _ fb v₀ v₁ v₂ v₃ hcard hsub
    have hCardLe3 : ∀ (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := by
      intro x y z
      calc ({x, y, z} : Finset α).card
          ≤ ({y, z} : Finset α).card + 1 := Finset.card_insert_le x {y, z}
        _ ≤ ({z} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le y {z}) 1
        _ = 3 := by rw [Finset.card_singleton]
    by_cases h0 : v₀ ∈ fb
    · by_cases h1 : v₁ ∈ fb
      · by_cases h2 : v₂ ∈ fb
        · by_cases h3 : v₃ ∈ fb
          · have hfb_eq : fb = {v₀, v₁, v₂, v₃} := by
              refine Finset.Subset.antisymm hsub ?_
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl <;> assumption
            by_cases e01 : v₀ = v₁
            · left; rw [hfb_eq, e01]; ext u; simp
            · by_cases e02 : v₀ = v₂
              · left; rw [hfb_eq, e02]; ext u; simp
              · by_cases e03 : v₀ = v₃
                · left; rw [hfb_eq, e03]; ext u; simp
                · by_cases e12 : v₁ = v₂
                  · right; left; rw [hfb_eq, e12]; ext u; simp
                  · by_cases e13 : v₁ = v₃
                    · right; left; rw [hfb_eq, e13]; ext u; simp
                    · by_cases e23 : v₂ = v₃
                      · right; right; left; rw [hfb_eq, e23]; ext u; simp
                      · exfalso
                        have hc4 := hCard4OfNe e01 e02 e03 e12 e13 e23
                        rw [← hfb_eq, hcard] at hc4
                        omega
          · right; right; right
            refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hcard]; exact hCardLe3 _ _ _)
            have hu4 := hsub hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 ⊢
            rcases hu4 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hu h3
        · right; right; left
          refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hcard]; exact hCardLe3 _ _ _)
          have hu4 := hsub hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 ⊢
          rcases hu4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hu h2
          · exact Or.inr (Or.inr rfl)
      · right; left
        refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hcard]; exact hCardLe3 _ _ _)
        have hu4 := hsub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 ⊢
        rcases hu4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · left
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hcard]; exact hCardLe3 _ _ _)
      have hu4 := hsub hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu4 ⊢
      rcases hu4 with rfl | rfl | rfl | rfl
      · exact absurd hu h0
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hBiUMono : ∀ {α β : Type} [DecidableEq β] {A B : Finset α} (g : α → Finset β),
      A ⊆ B → A.biUnion g ⊆ B.biUnion g := by
    intro α β _ A B g hAB x hx
    rcases Finset.mem_biUnion.mp hx with ⟨u, hu, hxg⟩
    exact Finset.mem_biUnion.mpr ⟨u, hAB hu, hxg⟩
  have hBiU3 : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (g : α → Finset β) (u₀ u₁ u₂ : α),
      ({u₀, u₁, u₂} : Finset α).biUnion g = g u₀ ∪ g u₁ ∪ g u₂ := by
    intro α β _ _ g u₀ u₁ u₂
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, ← Finset.union_assoc]
  have hU_T30 : ∀ {β : Type} [DecidableEq β] (a b c : β),
      ({a} : Finset β) ∪ {b} ∪ {c} = {a, b, c} := by
    intro β _ a b c; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_T12 : ∀ {β : Type} [DecidableEq β] (a b c : β),
      ({a} : Finset β) ∪ {a, b} ∪ {a, c} = {a, b, c} := by
    intro β _ a b c; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_T21t : ∀ {β : Type} [DecidableEq β] (a b c : β),
      ({a} : Finset β) ∪ {b} ∪ {b, c} = {a, b, c} := by
    intro β _ a b c; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hU_T21b : ∀ {β : Type} [DecidableEq β] (a b c : β),
      ({a} : Finset β) ∪ {a, c} ∪ {b, c} = {a, b, c} := by
    intro β _ a b c; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hIns2_102 : ∀ {β : Type} [DecidableEq β] (w a b : β),
      insert w ({a, b} : Finset β) = {a, w, b} := by
    intro β _ w a b; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hIns2_120 : ∀ {β : Type} [DecidableEq β] (w a b : β),
      insert w ({a, b} : Finset β) = {a, b, w} := by
    intro β _ w a b; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hSdiffSingle : ∀ {α : Type} [DecidableEq α] {A B : Finset α} {k : ℕ},
      A.card = k → B.card = k + 1 → A ⊆ B → ∃ w ∉ A, B = insert w A := by
    intro α _ A B k hA hB hAB
    have hsdiff : (B \ A).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hAB
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff
    have hw_mem : w ∈ B \ A := by rw [hw_eq]; exact Finset.mem_singleton_self w
    rcases Finset.mem_sdiff.mp hw_mem with ⟨hwB, hwNotA⟩
    refine ⟨w, hwNotA, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huA
      · exact hwB
      · exact hAB huA
    · rw [Finset.card_insert_of_notMem hwNotA, hA, hB]
  have hSortedUnique : ∀ {α : Type} [LinearOrder α] {L₁ L₂ : List α},
      L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
    intro α _ L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hiff
      cases L₂ with
      | nil => rfl
      | cons b bs => exfalso; exact List.not_mem_nil ((hiff b).mpr List.mem_cons_self)
    | cons a as ih =>
      intro L₂ hp1 hp2 hiff
      cases L₂ with
      | nil => exfalso; exact List.not_mem_nil ((hiff a).mp List.mem_cons_self)
      | cons b bs =>
        rcases List.pairwise_cons.mp hp1 with ⟨ha_lt, hpas⟩
        rcases List.pairwise_cons.mp hp2 with ⟨hb_lt, hpbs⟩
        have hab : a = b := by
          rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with h | ha_bs
          · exact h
          · rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with h | hb_as
            · exact h.symm
            · exact absurd (lt_trans (ha_lt b hb_as) (hb_lt a ha_bs)) (lt_irrefl a)
        subst hab
        congr 1
        refine ih hpas hpbs (fun x => ?_)
        constructor
        · intro hx
          have hne : x ≠ a := ne_of_gt (ha_lt x hx)
          rcases List.mem_cons.mp ((hiff x).mp (List.mem_cons_of_mem a hx)) with rfl | hx_bs
          · exact absurd rfl hne
          · exact hx_bs
        · intro hx
          have hne : x ≠ a := ne_of_gt (hb_lt x hx)
          rcases List.mem_cons.mp ((hiff x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx_as
          · exact absurd rfl hne
          · exact hx_as
  have hFilt1_sub : ∀ {γ : Type} [DecidableEq γ] {fb S₁ : Finset γ},
      fb ⊆ S₁ → ([S₁].filter (fun S => decide (fb ⊆ S))).length = 1 := by
    intro γ _ fb S₁ h1
    simp only [List.filter, decide_eq_true h1, List.length_cons, List.length_nil]
  have hFilt3_sub0 : ∀ {γ : Type} [DecidableEq γ] {fb S₁ S₂ S₃ : Finset γ},
      fb ⊆ S₁ → ¬ (fb ⊆ S₂) → ¬ (fb ⊆ S₃) →
      ([S₁, S₂, S₃].filter (fun S => decide (fb ⊆ S))).length = 1 := by
    intro γ _ fb S₁ S₂ S₃ h1 h2 h3
    simp only [List.filter, decide_eq_true h1, decide_eq_false h2, decide_eq_false h3,
      List.length_cons, List.length_nil]
  have hFilt3_sub1 : ∀ {γ : Type} [DecidableEq γ] {fb S₁ S₂ S₃ : Finset γ},
      ¬ (fb ⊆ S₁) → fb ⊆ S₂ → ¬ (fb ⊆ S₃) →
      ([S₁, S₂, S₃].filter (fun S => decide (fb ⊆ S))).length = 1 := by
    intro γ _ fb S₁ S₂ S₃ h1 h2 h3
    simp only [List.filter, decide_eq_false h1, decide_eq_true h2, decide_eq_false h3,
      List.length_cons, List.length_nil]
  have hFilt3_sub2 : ∀ {γ : Type} [DecidableEq γ] {fb S₁ S₂ S₃ : Finset γ},
      ¬ (fb ⊆ S₁) → ¬ (fb ⊆ S₂) → fb ⊆ S₃ →
      ([S₁, S₂, S₃].filter (fun S => decide (fb ⊆ S))).length = 1 := by
    intro γ _ fb S₁ S₂ S₃ h1 h2 h3
    simp only [List.filter, decide_eq_false h1, decide_eq_false h2, decide_eq_true h3,
      List.length_cons, List.length_nil]
  have hFilt0_sub : ∀ {γ : Type} [DecidableEq γ] {fb : Finset γ} (L : List (Finset γ)),
      (∀ S ∈ L, ¬ (fb ⊆ S)) → (L.filter (fun S => decide (fb ⊆ S))).length = 0 := by
    intro γ _ fb L hnone
    induction L with
    | nil => rfl
    | cons S Ss ih =>
      simp only [List.filter, decide_eq_false (hnone S List.mem_cons_self)]
      exact ih (fun S' hS' => hnone S' (List.mem_cons_of_mem S hS'))
  have hNoTwoIn3_sub : ∀ {γ : Type} [DecidableEq γ] {fb S₁ S₂ S₃ : Finset γ},
      ([S₁, S₂, S₃].filter (fun S => decide (fb ⊆ S))).length ≤ 1 →
      ¬ (fb ⊆ S₁ ∧ fb ⊆ S₂) ∧ ¬ (fb ⊆ S₂ ∧ fb ⊆ S₃) := by
    intro γ _ fb S₁ S₂ S₃ hle
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : fb ⊆ S₃ <;>
        simp [List.filter, decide_eq_true h1, decide_eq_true h2, h3] at hle
    · rintro ⟨h2, h3⟩
      by_cases h1 : fb ⊆ S₁ <;>
        simp [List.filter, decide_eq_true h2, decide_eq_true h3, h1] at hle
  have hFilterMapLen : ∀ {α β : Type} (L : List α) (g : α → β) (p : β → Bool),
      (L.filter (fun x => p (g x))).length = ((L.map g).filter p).length := by
    intro α β L g p
    rw [List.filter_map, List.length_map]
    rfl
  have hFlatMapFilterLen : ∀ {α β : Type} (L : List α) (emit : α → List β) (p : β → Bool),
      ((L.flatMap emit).filter p).length = (L.map (fun x => ((emit x).filter p).length)).sum := by
    intro α β L emit p
    rw [List.filter_flatMap, List.length_flatMap]
  have hSumIteOne : ∀ {α : Type} (L : List α) (p : α → Bool),
      (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
    intro α L p
    induction L with
    | nil => rfl
    | cons x xs ih =>
      cases hx : p x <;> simp [List.map, List.filter, hx, ih, Nat.add_comm]
  have hLeSum : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.sum := by
    intro L x hx
    induction L with
    | nil => cases hx
    | cons a as ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have := ih hmem; omega
  have hLen1 : ∀ {α : Type} {L : List α}, L.length = 1 → ∃ x₀, L = [x₀] := by
    intro α L h; rcases L with _ | ⟨x₀, _ | _⟩ <;> simp at h; exact ⟨x₀, rfl⟩
  have hLen2 : ∀ {α : Type} {L : List α}, L.length = 2 → ∃ x₀ x₁, L = [x₀, x₁] := by
    intro α L h; rcases L with _ | ⟨x₀, _ | ⟨x₁, _ | _⟩⟩ <;> simp at h; exact ⟨x₀, x₁, rfl⟩
  have hLen3 : ∀ {α : Type} {L : List α}, L.length = 3 → ∃ x₀ x₁ x₂, L = [x₀, x₁, x₂] := by
    intro α L h; rcases L with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;> simp at h
    exact ⟨x₀, x₁, x₂, rfl⟩
  have hLen4 : ∀ {α : Type} {L : List α}, L.length = 4 → ∃ x₀ x₁ x₂ x₃, L = [x₀, x₁, x₂, x₃] := by
    intro α L h; rcases L with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;> simp at h
    exact ⟨x₀, x₁, x₂, x₃, rfl⟩

  intro M m K' f' hValid
  dsimp only [truncNhdCombMan, CombMan3.isSimplexOf, CombMan3.isBdryFace]
  intro e he_card he_simp he₀_card

  let X₀ := truncNhdX0 m K' f'
  let VF := truncNhdVertFinset m K' f'
  let tetLA : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let tetLB : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
  let rawEmitOf : ∀ {nV : ℕ}, (Finset (Fin K'.n) → Fin nV) →
      List (Fin K'.n) → List (Fin K'.n) → List (Finset (Fin nV)) :=
    fun mk L_A L_B =>
      match L_A, L_B with
      | [a₀, a₁, a₂, a₃], [] =>
          [{mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃}}]
      | [a₀], [b₀, b₁, b₂] =>
          [{mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}}]
      | [a₀, a₁, a₂], [b₀] =>
          let m₀ := mk {a₀, b₀}
          let m₁ := mk {a₁, b₀}
          let m₂ := mk {a₂, b₀}
          [{mk {a₀}, mk {a₁}, mk {a₂}, m₂},
           {mk {a₀}, mk {a₁}, m₁, m₂},
           {mk {a₀}, m₀, m₁, m₂}]
      | [a₀, a₁], [b₀, b₁] =>
          let m₀₀ := mk {a₀, b₀}
          let m₀₁ := mk {a₀, b₁}
          let m₁₀ := mk {a₁, b₀}
          let m₁₁ := mk {a₁, b₁}
          [{mk {a₀}, m₀₀, m₀₁, m₁₁},
           {mk {a₀}, m₀₀, m₁₀, m₁₁},
           {mk {a₀}, mk {a₁}, m₁₀, m₁₁}]
      | _, _ => []

  
  have hSingVF : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ VF := by
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hPairVF : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {a b : Fin K'.n},
      t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t → a ∈ X₀ → b ∉ X₀ →
      ({a, b} : Finset (Fin K'.n)) ∈ VF := by
    intro t a b ht ha_t hb_t ha hb
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩,
      decide_eq_true ⟨t, ht, ha_t, hb_t⟩⟩
  have hVFCases : ∀ {s : Finset (Fin K'.n)}, s ∈ VF →
      (∃ a ∈ X₀, s = {a}) ∨ (∃ a ∈ X₀, ∃ b ∉ X₀, s = {a, b}) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hSing | hPair
    · rcases Finset.mem_image.mp hSing with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, ha, rfl⟩
    · rcases Finset.mem_image.mp hPair with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨ha, hb⟩
      exact Or.inr ⟨a, ha, b, (Finset.mem_sdiff.mp hb).2, rfl⟩
  have hMemLA : ∀ t v, v ∈ tetLA t ↔ v ∈ tetFinset t ∧ v ∈ X₀ := by
    intro t v; simp [tetLA, List.mem_finRange]
  have hMemLB : ∀ t v, v ∈ tetLB t ↔ v ∈ tetFinset t ∧ v ∉ X₀ := by
    intro t v; simp [tetLB, List.mem_finRange]
  have hPairwiseLA : ∀ t, (tetLA t).Pairwise (· < ·) :=
    fun t => List.Pairwise.filter _ (List.pairwise_lt_finRange K'.n)
  have hPairwiseLB : ∀ t, (tetLB t).Pairwise (· < ·) :=
    fun t => List.Pairwise.filter _ (List.pairwise_lt_finRange K'.n)
  have hTetCard4 : ∀ {t}, t ∈ K'.tets → (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have h01 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h02 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h03 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have h12 : t.2.1 ≠ t.2.2.1 := by
      intro h
      have hz : det3Vec (K'.pos t.2.1 - K'.pos t.1)
          (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h13 : t.2.1 ≠ t.2.2.2 := by
      intro h
      have hz : det3Vec (K'.pos t.2.1 - K'.pos t.1)
          (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro h
      have hz : det3Vec (K'.pos t.2.1 - K'.pos t.1)
          (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by
        rw [h]; unfold det3Vec; ring
      linarith
    exact hCard4OfNe h01 h02 h03 h12 h13 h23
  have hLenLALB : ∀ {t}, t ∈ K'.tets → (tetLA t).length + (tetLB t).length = 4 := by
    intro t ht
    have hNodupA : (tetLA t).Nodup := List.Nodup.filter _ (List.nodup_finRange K'.n)
    have hNodupB : (tetLB t).Nodup := List.Nodup.filter _ (List.nodup_finRange K'.n)
    have hFinA : (tetLA t).toFinset = (tetFinset t).filter (· ∈ X₀) := by
      ext v; simp [hMemLA]
    have hFinB : (tetLB t).toFinset = (tetFinset t).filter (· ∉ X₀) := by
      ext v; simp [hMemLB]
    have hcA : (tetLA t).length = ((tetFinset t).filter (· ∈ X₀)).card := by
      rw [← hFinA, List.toFinset_card_of_nodup hNodupA]
    have hcB : (tetLB t).length = ((tetFinset t).filter (· ∉ X₀)).card := by
      rw [← hFinB, List.toFinset_card_of_nodup hNodupB]
    rw [hcA, hcB, Finset.card_filter_add_card_filter_not, hTetCard4 ht]
  have hFiveArms : ∀ {t}, t ∈ K'.tets →
      (∃ b₀ b₁ b₂ b₃, tetLA t = [] ∧ tetLB t = [b₀, b₁, b₂, b₃]) ∨
      (∃ a₀ b₀ b₁ b₂, tetLA t = [a₀] ∧ tetLB t = [b₀, b₁, b₂]) ∨
      (∃ a₀ a₁ b₀ b₁, tetLA t = [a₀, a₁] ∧ tetLB t = [b₀, b₁]) ∨
      (∃ a₀ a₁ a₂ b₀, tetLA t = [a₀, a₁, a₂] ∧ tetLB t = [b₀]) ∨
      (∃ a₀ a₁ a₂ a₃, tetLA t = [a₀, a₁, a₂, a₃] ∧ tetLB t = []) := by
    intro t ht
    have hsum := hLenLALB ht
    have hcases :
        ((tetLA t).length = 0 ∧ (tetLB t).length = 4) ∨
        ((tetLA t).length = 1 ∧ (tetLB t).length = 3) ∨
        ((tetLA t).length = 2 ∧ (tetLB t).length = 2) ∨
        ((tetLA t).length = 3 ∧ (tetLB t).length = 1) ∨
        ((tetLA t).length = 4 ∧ (tetLB t).length = 0) := by omega
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · obtain ⟨b₀, b₁, b₂, b₃, hb_eq⟩ := hLen4 hB
      exact Or.inl ⟨b₀, b₁, b₂, b₃, List.eq_nil_of_length_eq_zero hA, hb_eq⟩
    · obtain ⟨a₀, ha_eq⟩ := hLen1 hA
      obtain ⟨b₀, b₁, b₂, hb_eq⟩ := hLen3 hB
      exact Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, ha_eq, hb_eq⟩)
    · obtain ⟨a₀, a₁, ha_eq⟩ := hLen2 hA
      obtain ⟨b₀, b₁, hb_eq⟩ := hLen2 hB
      exact Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₀, b₁, ha_eq, hb_eq⟩))
    · obtain ⟨a₀, a₁, a₂, ha_eq⟩ := hLen3 hA
      obtain ⟨b₀, hb_eq⟩ := hLen1 hB
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, ha_eq, hb_eq⟩)))
    · obtain ⟨a₀, a₁, a₂, a₃, ha_eq⟩ := hLen4 hA
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, a₂, a₃, ha_eq, List.eq_nil_of_length_eq_zero hB⟩)))

  
  suffices hMain : ∀ (nV : ℕ)
      (vSupp : Fin nV → Finset (Fin K'.n))
      (mk : Finset (Fin K'.n) → Fin nV)
      (cntGlobal : Finset (Fin nV) → ℕ),
      (∀ u : Fin nV, vSupp u ∈ VF) →
      (∀ u : Fin nV, mk (vSupp u) = u) →
      (∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s) →
      (∀ fb : Finset (Fin nV),
        cntGlobal fb = (K'.tets.map (fun t =>
          (((rawEmitOf mk (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length))).sum) →
      ∀ (eV : Finset (Fin nV)), eV.card = 2 →
        (∃ t₀ ∈ K'.tets, ∃ S₀ ∈ rawEmitOf mk (tetLA t₀) (tetLB t₀), eV ⊆ S₀) →
        (eV.biUnion vSupp).card = 2 →
        (K'.isSimplexOf (eV.biUnion vSupp)) ∧
        ((∃ fb : Finset (Fin nV), (fb.card = 3 ∧ cntGlobal fb = 1) ∧ eV ⊆ fb) ↔
          (∃ F : Finset (Fin K'.n),
            (F.card = 3 ∧ (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length = 1) ∧
            eV.biUnion vSupp ⊆ F)) by
    have hOrientSet : ∀ (pos : Fin (truncNhdVertCard m K' f') → R3)
        (q : Fin (truncNhdVertCard m K' f') × Fin (truncNhdVertCard m K' f') ×
             Fin (truncNhdVertCard m K' f') × Fin (truncNhdVertCard m K' f')),
        tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
      intro pos q
      dsimp only [truncNhdOrientTet]
      split_ifs
      · rfl
      · ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hEmitMap : ∀ {t}, t ∈ K'.tets →
        (truncNhdTetEmit m K' f' t).map tetFinset =
          rawEmitOf (truncNhdMkVert m K' f') (tetLA t) (tetLB t) := by
      intro t ht
      dsimp only [truncNhdTetEmit]
      rw [List.map_map]
      have hcomp : (tetFinset ∘ truncNhdOrientTet (truncNhdPos m K' f')) = tetFinset :=
        funext (hOrientSet (truncNhdPos m K' f'))
      rw [hcomp]
      let mk0 := truncNhdMkVert m K' f'
      change List.map tetFinset (match tetLA t, tetLB t with
        | [a₀, a₁, a₂, a₃], [] => [(mk0 {a₀}, mk0 {a₁}, mk0 {a₂}, mk0 {a₃})]
        | [a₀], [b₀, b₁, b₂] => [(mk0 {a₀}, mk0 {a₀, b₀}, mk0 {a₀, b₁}, mk0 {a₀, b₂})]
        | [a₀, a₁, a₂], [b₀] =>
            [(mk0 {a₀}, mk0 {a₁}, mk0 {a₂}, mk0 {a₂, b₀}),
             (mk0 {a₀}, mk0 {a₁}, mk0 {a₁, b₀}, mk0 {a₂, b₀}),
             (mk0 {a₀}, mk0 {a₀, b₀}, mk0 {a₁, b₀}, mk0 {a₂, b₀})]
        | [a₀, a₁], [b₀, b₁] =>
            [(mk0 {a₀}, mk0 {a₀, b₀}, mk0 {a₀, b₁}, mk0 {a₁, b₁}),
             (mk0 {a₀}, mk0 {a₀, b₀}, mk0 {a₁, b₀}, mk0 {a₁, b₁}),
             (mk0 {a₀}, mk0 {a₁}, mk0 {a₁, b₀}, mk0 {a₁, b₁})]
        | _, _ => []) = rawEmitOf mk0 (tetLA t) (tetLB t)
      rcases hFiveArms ht with
        ⟨b₀, b₁, b₂, b₃, hA, hB⟩ |
        ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
        ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
        ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
        ⟨a₀, a₁, a₂, a₃, hA, hB⟩ <;> rw [hA, hB] <;> rfl
    have hSuppVF0 : ∀ u : Fin (truncNhdVertCard m K' f'), truncNhdVertSupp m K' f' u ∈ VF :=
      fun u => ((truncNhdVertEquiv m K' f').symm u).2
    have hMkSupp0 : ∀ u : Fin (truncNhdVertCard m K' f'),
        truncNhdMkVert m K' f' (truncNhdVertSupp m K' f' u) = u := by
      intro u
      dsimp only [truncNhdMkVert, truncNhdVertSupp]
      simp only [((truncNhdVertEquiv m K' f').symm u).2, ↓reduceDIte, Subtype.eta]
      exact (truncNhdVertEquiv m K' f').apply_symm_apply u
    have hSuppMk0 : ∀ {s : Finset (Fin K'.n)}, s ∈ VF →
        truncNhdVertSupp m K' f' (truncNhdMkVert m K' f' s) = s := by
      intro s hs
      unfold truncNhdMkVert truncNhdVertSupp
      split_ifs with h
      · exact congrArg Subtype.val ((truncNhdVertEquiv m K' f').symm_apply_apply ⟨s, h⟩)
      · exact absurd hs h
    have hCntGlobal0 : ∀ fb : Finset (Fin (truncNhdVertCard m K' f')),
        ((truncNhdTets m K' f').filter (fun q => decide (fb ⊆ tetFinset q))).length =
          (K'.tets.map (fun t =>
            (((rawEmitOf (truncNhdMkVert m K' f') (tetLA t) (tetLB t)).filter
              (fun S => decide (fb ⊆ S))).length))).sum := by
      intro fb
      dsimp only [truncNhdTets]
      rw [hFlatMapFilterLen]
      congr 1
      refine List.map_congr_left (fun t ht => ?_)
      rw [hFilterMapLen (truncNhdTetEmit m K' f' t) tetFinset (fun S => decide (fb ⊆ S)),
          hEmitMap ht]
    obtain ⟨_, q₀, hq₀_mem, he_q₀⟩ := he_simp
    dsimp only [truncNhdTets] at hq₀_mem
    obtain ⟨t₀, ht₀, hq₀_emit⟩ := List.mem_flatMap.mp hq₀_mem
    have hS₀ : tetFinset q₀ ∈ rawEmitOf (truncNhdMkVert m K' f') (tetLA t₀) (tetLB t₀) := by
      rw [← hEmitMap ht₀]
      exact List.mem_map_of_mem hq₀_emit
    exact hMain (truncNhdVertCard m K' f') (truncNhdVertSupp m K' f') (truncNhdMkVert m K' f')
      (fun fb => ((truncNhdTets m K' f').filter (fun q => decide (fb ⊆ tetFinset q))).length)
      hSuppVF0 hMkSupp0 hSuppMk0 hCntGlobal0 e he_card ⟨t₀, ht₀, tetFinset q₀, hS₀, he_q₀⟩ he₀_card

  
  intro nV vSupp mk cntGlobal hSuppVF hMkSupp hSuppMk hCntGlobal eV he_card he_parent he₀_card
  let rawEmitSets := rawEmitOf mk
  let e₀ := eV.biUnion vSupp

  have hSuppInj : Function.Injective vSupp := by
    intro u₁ u₂ h
    rw [← hMkSupp u₁, ← hMkSupp u₂, h]
  have hSingSuppCard : ∀ {a : Fin K'.n}, a ∈ X₀ → (vSupp (mk {a})).card = 1 := by
    intro a ha
    rw [hSuppMk (hSingVF ha), Finset.card_singleton]
  have hPairSuppCard : ∀ {a b : Fin K'.n}, a ∈ X₀ → b ∉ X₀ →
      ({a, b} : Finset (Fin K'.n)) ∈ VF → (vSupp (mk {a, b})).card = 2 := by
    intro a b ha hb hvf
    have hne : a ≠ b := fun h => hb (h ▸ ha)
    rw [hSuppMk hvf, Finset.card_pair hne]
  have hMkSingNe : ∀ {a₁ a₂ : Fin K'.n}, a₁ ∈ X₀ → a₂ ∈ X₀ → a₁ ≠ a₂ →
      mk {a₁} ≠ mk {a₂} := by
    intro a₁ a₂ ha₁ ha₂ hne hEq
    have hs : ({a₁} : Finset (Fin K'.n)) = {a₂} := by
      rw [← hSuppMk (hSingVF ha₁), ← hSuppMk (hSingVF ha₂), hEq]
    exact hne (Finset.singleton_inj.mp hs)
  have hMkSingNePair : ∀ {a₁ a₂ b₂ : Fin K'.n}, a₁ ∈ X₀ → a₂ ∈ X₀ → b₂ ∉ X₀ →
      ({a₂, b₂} : Finset (Fin K'.n)) ∈ VF → mk {a₁} ≠ mk {a₂, b₂} := by
    intro a₁ a₂ b₂ ha₁ ha₂ hb₂ hvf hEq
    have hc1 := hSingSuppCard ha₁
    have hc2 := hPairSuppCard ha₂ hb₂ hvf
    rw [hEq] at hc1
    omega
  have hMkPairNe : ∀ {a₁ b₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ X₀ → b₁ ∉ X₀ → a₂ ∈ X₀ → b₂ ∉ X₀ →
      ({a₁, b₁} : Finset (Fin K'.n)) ∈ VF → ({a₂, b₂} : Finset (Fin K'.n)) ∈ VF →
      (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → mk {a₁, b₁} ≠ mk {a₂, b₂} := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hvf₁ hvf₂ hne hEq
    have hs : ({a₁, b₁} : Finset (Fin K'.n)) = {a₂, b₂} := by
      rw [← hSuppMk hvf₁, ← hSuppMk hvf₂, hEq]
    have ha_mem : a₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by rw [← hs]; simp
    have hb_mem : b₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by rw [← hs]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have ha_eq : a₁ = a₂ := by
      rcases ha_mem with h | h
      · exact h
      · exact absurd (h ▸ ha₁) hb₂
    have hb_eq : b₁ = b₂ := by
      rcases hb_mem with h | h
      · exact absurd (h ▸ ha₂) hb₁
      · exact h
    rcases hne with hna | hnb
    · exact hna ha_eq
    · exact hnb hb_eq

  have hEmitSuppSub : ∀ {t S}, t ∈ K'.tets → S ∈ rawEmitSets (tetLA t) (tetLB t) →
      S.biUnion vSupp ⊆ tetFinset t := by
    intro t S ht hS
    have hSingSub : ∀ {a}, a ∈ tetLA t → vSupp (mk {a}) ⊆ tetFinset t := by
      intro a ha
      rcases (hMemLA t a).mp ha with ⟨hat, haX⟩
      rw [hSuppMk (hSingVF haX), Finset.singleton_subset_iff]
      exact hat
    have hPairSub : ∀ {a b}, a ∈ tetLA t → b ∈ tetLB t → vSupp (mk {a, b}) ⊆ tetFinset t := by
      intro a b ha hb
      rcases (hMemLA t a).mp ha with ⟨hat, haX⟩
      rcases (hMemLB t b).mp hb with ⟨hbt, hbX⟩
      rw [hSuppMk (hPairVF ht hat hbt haX hbX)]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4Sub : ∀ {u₀ u₁ u₂ u₃ : Fin nV},
        vSupp u₀ ⊆ tetFinset t → vSupp u₁ ⊆ tetFinset t →
        vSupp u₂ ⊆ tetFinset t → vSupp u₃ ⊆ tetFinset t →
        ({u₀, u₁, u₂, u₃} : Finset (Fin nV)).biUnion vSupp ⊆ tetFinset t := by
      intro u₀ u₁ u₂ u₃ h0 h1 h2 h3
      refine Finset.biUnion_subset.mpr (fun u hu => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    rcases hFiveArms ht with
      ⟨b₀, b₁, b₂, b₃, hA, hB⟩ |
      ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
      ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
      ⟨a₀, a₁, a₂, a₃, hA, hB⟩
    · rw [hA, hB] at hS; cases hS
    · have ha₀ : a₀ ∈ tetLA t := by rw [hA]; simp
      have hb₀ : b₀ ∈ tetLB t := by rw [hB]; simp
      have hb₁ : b₁ ∈ tetLB t := by rw [hB]; simp
      have hb₂ : b₂ ∈ tetLB t := by rw [hB]; simp
      rw [hA, hB] at hS
      rcases List.mem_singleton.mp hS with rfl
      exact h4Sub (hSingSub ha₀) (hPairSub ha₀ hb₀) (hPairSub ha₀ hb₁) (hPairSub ha₀ hb₂)
    · have ha₀ : a₀ ∈ tetLA t := by rw [hA]; simp
      have ha₁ : a₁ ∈ tetLA t := by rw [hA]; simp
      have hb₀ : b₀ ∈ tetLB t := by rw [hB]; simp
      have hb₁ : b₁ ∈ tetLB t := by rw [hB]; simp
      rw [hA, hB] at hS
      simp only [rawEmitSets, rawEmitOf, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact h4Sub (hSingSub ha₀) (hPairSub ha₀ hb₀) (hPairSub ha₀ hb₁) (hPairSub ha₁ hb₁)
      · exact h4Sub (hSingSub ha₀) (hPairSub ha₀ hb₀) (hPairSub ha₁ hb₀) (hPairSub ha₁ hb₁)
      · exact h4Sub (hSingSub ha₀) (hSingSub ha₁) (hPairSub ha₁ hb₀) (hPairSub ha₁ hb₁)
    · have ha₀ : a₀ ∈ tetLA t := by rw [hA]; simp
      have ha₁ : a₁ ∈ tetLA t := by rw [hA]; simp
      have ha₂ : a₂ ∈ tetLA t := by rw [hA]; simp
      have hb₀ : b₀ ∈ tetLB t := by rw [hB]; simp
      rw [hA, hB] at hS
      simp only [rawEmitSets, rawEmitOf, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact h4Sub (hSingSub ha₀) (hSingSub ha₁) (hSingSub ha₂) (hPairSub ha₂ hb₀)
      · exact h4Sub (hSingSub ha₀) (hSingSub ha₁) (hPairSub ha₁ hb₀) (hPairSub ha₂ hb₀)
      · exact h4Sub (hSingSub ha₀) (hPairSub ha₀ hb₀) (hPairSub ha₁ hb₀) (hPairSub ha₂ hb₀)
    · have ha₀ : a₀ ∈ tetLA t := by rw [hA]; simp
      have ha₁ : a₁ ∈ tetLA t := by rw [hA]; simp
      have ha₂ : a₂ ∈ tetLA t := by rw [hA]; simp
      have ha₃ : a₃ ∈ tetLA t := by rw [hA]; simp
      rw [hA, hB] at hS
      rcases List.mem_singleton.mp hS with rfl
      exact h4Sub (hSingSub ha₀) (hSingSub ha₁) (hSingSub ha₂) (hSingSub ha₃)

  let ExtTpl : Finset (Fin nV) → Finset (Fin K'.n) → Prop :=
    fun fb F =>
      (∃ α₀ α₁ α₂ : Fin K'.n, α₀ ∈ X₀ ∧ α₁ ∈ X₀ ∧ α₂ ∈ X₀ ∧ α₀ < α₁ ∧ α₁ < α₂ ∧
        F = {α₀, α₁, α₂} ∧ fb = {mk {α₀}, mk {α₁}, mk {α₂}}) ∨
      (∃ α₀ β₀ β₁ : Fin K'.n, α₀ ∈ X₀ ∧ β₀ ∉ X₀ ∧ β₁ ∉ X₀ ∧ β₀ < β₁ ∧
        F = {α₀, β₀, β₁} ∧ fb = {mk {α₀}, mk {α₀, β₀}, mk {α₀, β₁}}) ∨
      (∃ α₀ α₁ β₀ : Fin K'.n, α₀ ∈ X₀ ∧ α₁ ∈ X₀ ∧ β₀ ∉ X₀ ∧ α₀ < α₁ ∧
        F = {α₀, α₁, β₀} ∧ fb = {mk {α₀}, mk {α₁}, mk {α₁, β₀}}) ∨
      (∃ α₀ α₁ β₀ : Fin K'.n, α₀ ∈ X₀ ∧ α₁ ∈ X₀ ∧ β₀ ∉ X₀ ∧ α₀ < α₁ ∧
        F = {α₀, α₁, β₀} ∧ fb = {mk {α₀}, mk {α₀, β₀}, mk {α₁, β₀}})

  
  have he₀_simp : K'.isSimplexOf e₀ := by
    obtain ⟨t₀, ht₀, S₀, hS₀, he_S₀⟩ := he_parent
    have he₀_sub : e₀ ⊆ tetFinset t₀ :=
      Finset.Subset.trans (hBiUMono vSupp he_S₀) (hEmitSuppSub ht₀ hS₀)
    have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by dsimp only [e₀]; omega)
    exact ⟨he₀_ne, t₀, ht₀, he₀_sub⟩

  have hEdgeTypes :
      (∃ a₀ a₁ : Fin K'.n, a₀ ∈ X₀ ∧ a₁ ∈ X₀ ∧ a₀ < a₁ ∧
        eV = {mk {a₀}, mk {a₁}} ∧ e₀ = {a₀, a₁}) ∨
      (∃ a b : Fin K'.n, a ∈ X₀ ∧ b ∉ X₀ ∧ ({a, b} : Finset (Fin K'.n)) ∈ VF ∧
        eV = {mk {a}, mk {a, b}} ∧ e₀ = {a, b}) := by
    obtain ⟨u₁, u₂, hu_ne, he_eq⟩ := Finset.card_eq_two.mp he_card
    have he₀_union : e₀ = vSupp u₁ ∪ vSupp u₂ := by
      dsimp only [e₀]
      rw [he_eq, Finset.biUnion_insert, Finset.singleton_biUnion]
    rcases hVFCases (hSuppVF u₁) with ⟨x₁, hx₁, hs₁⟩ | ⟨a₁, ha₁, b₁, hb₁, hs₁⟩ <;>
    rcases hVFCases (hSuppVF u₂) with ⟨x₂, hx₂, hs₂⟩ | ⟨a₂, ha₂, b₂, hb₂, hs₂⟩
    · have hx_ne : x₁ ≠ x₂ := fun h => hu_ne (hSuppInj (by rw [hs₁, hs₂, h]))
      rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
      · left
        refine ⟨x₁, x₂, hx₁, hx₂, hlt, ?_, ?_⟩
        · rw [he_eq, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂]
        · rw [he₀_union, hs₁, hs₂]; ext z; simp
      · exact absurd heq hx_ne
      · left
        refine ⟨x₂, x₁, hx₂, hx₁, hgt, ?_, ?_⟩
        · rw [he_eq, Finset.pair_comm, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂]
        · rw [he₀_union, hs₁, hs₂]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    · right
      have hvf₂ : ({a₂, b₂} : Finset (Fin K'.n)) ∈ VF := hs₂ ▸ hSuppVF u₂
      have hab_ne : a₂ ≠ b₂ := fun h => hb₂ (h ▸ ha₂)
      have hab_eq : ({a₂, b₂} : Finset (Fin K'.n)) = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union, hs₂]; exact Finset.subset_union_right)
          (by dsimp only [e₀]; rw [he₀_card, Finset.card_pair hab_ne])
      have hx₁_mem : x₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by
        rw [hab_eq, he₀_union, hs₁]; simp
      have hx₁_eq : x₁ = a₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem
        rcases hx₁_mem with rfl | rfl
        · rfl
        · exact absurd hx₁ hb₂
      refine ⟨a₂, b₂, ha₂, hb₂, hvf₂, ?_, hab_eq.symm⟩
      rw [he_eq, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂, hx₁_eq]
    · right
      have hvf₁ : ({a₁, b₁} : Finset (Fin K'.n)) ∈ VF := hs₁ ▸ hSuppVF u₁
      have hab_ne : a₁ ≠ b₁ := fun h => hb₁ (h ▸ ha₁)
      have hab_eq : ({a₁, b₁} : Finset (Fin K'.n)) = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union, hs₁]; exact Finset.subset_union_left)
          (by dsimp only [e₀]; rw [he₀_card, Finset.card_pair hab_ne])
      have hx₂_mem : x₂ ∈ ({a₁, b₁} : Finset (Fin K'.n)) := by
        rw [hab_eq, he₀_union, hs₂]; simp
      have hx₂_eq : x₂ = a₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_mem
        rcases hx₂_mem with rfl | rfl
        · rfl
        · exact absurd hx₂ hb₁
      refine ⟨a₁, b₁, ha₁, hb₁, hvf₁, ?_, hab_eq.symm⟩
      rw [he_eq, Finset.pair_comm, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂, hx₂_eq]
    · exfalso
      have hne1 : a₁ ≠ b₁ := fun h => hb₁ (h ▸ ha₁)
      have hne2 : a₂ ≠ b₂ := fun h => hb₂ (h ▸ ha₂)
      have heq1 : vSupp u₁ = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union]; exact Finset.subset_union_left)
          (by dsimp only [e₀]; rw [he₀_card, hs₁, Finset.card_pair hne1])
      have heq2 : vSupp u₂ = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union]; exact Finset.subset_union_right)
          (by dsimp only [e₀]; rw [he₀_card, hs₂, Finset.card_pair hne2])
      exact hu_ne (hSuppInj (heq1.trans heq2.symm))

  have hSingInEdge : ∃ u_sing ∈ eV, (vSupp u_sing).card = 1 := by
    rcases hEdgeTypes with ⟨a₀, a₁, ha₀, _, _, he_eq, _⟩ | ⟨a, b, ha, _, _, he_eq, _⟩
    · exact ⟨mk {a₀}, by rw [he_eq]; simp, hSingSuppCard ha₀⟩
    · exact ⟨mk {a}, by rw [he_eq]; simp, hSingSuppCard ha⟩

  have hLiftTemplate : ∀ (F : Finset (Fin K'.n)), F.card = 3 → e₀ ⊆ F →
      ∃ fb : Finset (Fin nV), eV ⊆ fb ∧ ExtTpl fb F := by
    intro F hF3 he₀_F
    have he₀_c2 : e₀.card = 2 := he₀_card
    obtain ⟨w, hw_not_e₀, hF_ins⟩ := hSdiffSingle he₀_c2 hF3 he₀_F
    rcases hEdgeTypes with ⟨a₀, a₁, ha₀, ha₁, ha01, he_eq, he₀_eq⟩ | ⟨a, b, ha, hb, _, he_eq, he₀_eq⟩
    · rw [he₀_eq] at hw_not_e₀ hF_ins
      have hw_ne0 : w ≠ a₀ := fun h => hw_not_e₀ (by rw [h]; simp)
      have hw_ne1 : w ≠ a₁ := fun h => hw_not_e₀ (by rw [h]; simp)
      by_cases hwX : w ∈ X₀
      · rcases lt_trichotomy w a₀ with hwa₀ | rfl | ha₀w
        · refine ⟨{mk {w}, mk {a₀}, mk {a₁}}, (by rw [he_eq]; exact hSub23_12 _ _ _),
            Or.inl ⟨w, a₀, a₁, hwX, ha₀, ha₁, hwa₀, ha01, hF_ins, rfl⟩⟩
        · exact absurd rfl hw_ne0
        · rcases lt_trichotomy w a₁ with hwa₁ | rfl | ha₁w
          · refine ⟨{mk {a₀}, mk {w}, mk {a₁}}, he_eq ▸ hSub23_02 _ _ _,
              Or.inl ⟨a₀, w, a₁, ha₀, hwX, ha₁, ha₀w, hwa₁, hF_ins.trans (hIns2_102 w a₀ a₁), rfl⟩⟩
          · exact absurd rfl hw_ne1
          · refine ⟨{mk {a₀}, mk {a₁}, mk {w}}, he_eq ▸ hSub23_01 _ _ _,
              Or.inl ⟨a₀, a₁, w, ha₀, ha₁, hwX, ha01, ha₁w, hF_ins.trans (hIns2_120 w a₀ a₁), rfl⟩⟩
      · refine ⟨{mk {a₀}, mk {a₁}, mk {a₁, w}}, he_eq ▸ hSub23_01 _ _ _,
          Or.inr (Or.inr (Or.inl ⟨a₀, a₁, w, ha₀, ha₁, hwX, ha01,
            hF_ins.trans (hIns2_120 w a₀ a₁), rfl⟩))⟩
    · rw [he₀_eq] at hw_not_e₀ hF_ins
      have hw_nea : w ≠ a := fun h => hw_not_e₀ (by rw [h]; simp)
      have hw_neb : w ≠ b := fun h => hw_not_e₀ (by rw [h]; simp)
      by_cases hwX : w ∈ X₀
      · rcases lt_trichotomy w a with hwa | rfl | haw
        · refine ⟨{mk {w}, mk {a}, mk {a, b}}, (by rw [he_eq]; exact hSub23_12 _ _ _),
            Or.inr (Or.inr (Or.inl ⟨w, a, b, hwX, ha, hb, hwa, hF_ins, rfl⟩))⟩
        · exact absurd rfl hw_nea
        · refine ⟨{mk {a}, mk {a, b}, mk {w, b}}, he_eq ▸ hSub23_01 _ _ _,
            Or.inr (Or.inr (Or.inr ⟨a, w, b, ha, hwX, hb, haw,
              hF_ins.trans (hIns2_102 w a b), rfl⟩))⟩
      · rcases lt_trichotomy w b with hwb | rfl | hbw
        · refine ⟨{mk {a}, mk {a, w}, mk {a, b}}, he_eq ▸ hSub23_02 _ _ _,
            Or.inr (Or.inl ⟨a, w, b, ha, hwX, hb, hwb, hF_ins.trans (hIns2_102 w a b), rfl⟩)⟩
        · exact absurd rfl hw_neb
        · refine ⟨{mk {a}, mk {a, b}, mk {a, w}}, he_eq ▸ hSub23_01 _ _ _,
            Or.inr (Or.inl ⟨a, b, w, ha, hb, hwX, hbw, hF_ins.trans (hIns2_120 w a b), rfl⟩)⟩

  
  have hTplBdryIff : ∀ (fb : Finset (Fin nV)) (F : Finset (Fin K'.n)),
      K'.isSimplexOf F → ExtTpl fb F →
      fb.biUnion vSupp = F ∧
      ((fb.card = 3 ∧ cntGlobal fb = 1) ↔
        (F.card = 3 ∧ (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length = 1)) := by
    intro fb F hSimpF hTpl
    obtain ⟨_, tF, htF, hF_sub_tF⟩ := hSimpF
    have hCore : F.card = 3 ∧ fb.card = 3 ∧ fb.biUnion vSupp = F ∧
        ∀ t ∈ K'.tets, F ⊆ tetFinset t →
          ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length = 1 := by
      rcases hTpl with
        ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, h01, h12, hF_eq, hfb_eq⟩ |
        ⟨α₀, β₀, β₁, hα₀, hβ₀, hβ₁, h01, hF_eq, hfb_eq⟩ |
        ⟨α₀, α₁, β₀, hα₀, hα₁, hβ₀, h01, hF_eq, hfb_eq⟩ |
        ⟨α₀, α₁, β₀, hα₀, hα₁, hβ₀, h01, hF_eq, hfb_eq⟩
      · 
        have h02 : α₀ < α₂ := lt_trans h01 h12
        have hF3 : F.card = 3 := by
          rw [hF_eq]; exact hCard3OfNe (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h12)
        have hfb3 : fb.card = 3 := by
          rw [hfb_eq]
          exact hCard3OfNe (hMkSingNe hα₀ hα₁ (ne_of_lt h01))
            (hMkSingNe hα₀ hα₂ (ne_of_lt h02)) (hMkSingNe hα₁ hα₂ (ne_of_lt h12))
        have hfbSupp : fb.biUnion vSupp = F := by
          rw [hfb_eq, hF_eq, hBiU3, hSuppMk (hSingVF hα₀), hSuppMk (hSingVF hα₁),
            hSuppMk (hSingVF hα₂), hU_T30]
        refine ⟨hF3, hfb3, hfbSupp, ?_⟩
        intro t ht hF_t
        obtain ⟨w, hw_not_F, ht_ins⟩ := hSdiffSingle hF3 (hTetCard4 ht) hF_t
        rw [hF_eq] at hw_not_F ht_ins
        by_cases hwX : w ∈ X₀
        · have hLB_nil : tetLB t = [] := by
            refine hSortedUnique (hPairwiseLB t) List.Pairwise.nil (fun v => ?_)
            rw [hMemLB, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.not_mem_nil, iff_false, not_and]
            rintro (rfl | rfl | rfl | rfl) hnotX <;> exact hnotX ‹_›
          have hLA_len : (tetLA t).length = 4 := by
            have h := hLenLALB ht; rw [hLB_nil] at h; simpa using h
          obtain ⟨x₀, x₁, x₂, x₃, hLA_eq⟩ := hLen4 hLA_len
          have hInX : ∀ {z}, z ∈ ({α₀, α₁, α₂} : Finset (Fin K'.n)) → z ∈ X₀ →
              mk {z} = mk {x₀} ∨ mk {z} = mk {x₁} ∨ mk {z} = mk {x₂} ∨ mk {z} = mk {x₃} := by
            intro z hzF hzX
            have hzLA : z ∈ tetLA t :=
              (hMemLA t z).mpr ⟨ht_ins ▸ Finset.mem_insert_of_mem hzF, hzX⟩
            rw [hLA_eq] at hzLA
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hzLA
            rcases hzLA with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          rw [hLA_eq, hLB_nil]
          exact hFilt1_sub (hfb_eq ▸ hTripleSub4
            (hInX (hMem3_0 _ _ _) hα₀) (hInX (hMem3_1 _ _ _) hα₁) (hInX (hMem3_2 _ _ _) hα₂))
        · have hLA_eq : tetLA t = [α₀, α₁, α₂] := by
            refine hSortedUnique (hPairwiseLA t) (by simp [h01, h12, h02]) (fun v => ?_)
            rw [hMemLA, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact absurd hvX hwX
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hα₂⟩
          have hLB_eq : tetLB t = [w] := by
            refine hSortedUnique (hPairwiseLB t) (List.pairwise_singleton _ _) (fun v => ?_)
            rw [hMemLB, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · rfl
              · exact absurd hα₀ hvX
              · exact absurd hα₁ hvX
              · exact absurd hα₂ hvX
            · rintro rfl; exact ⟨Or.inl rfl, hwX⟩
          have hvf0w : ({α₀, w} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hα₀ hwX
          have hvf1w : ({α₁, w} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hα₁ hwX
          have hvf2w : ({α₂, w} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hα₂ hwX
          rw [hLA_eq, hLB_eq]
          exact hFilt3_sub0 (hfb_eq ▸ hSub34_012 _ _ _ _)
            (hNotSubOfNotMem (hfb_eq ▸ hMem3_2 _ _ _) (hNotMem4
              (hMkSingNe hα₂ hα₀ (ne_of_gt h02)) (hMkSingNe hα₂ hα₁ (ne_of_gt h12))
              (hMkSingNePair hα₂ hα₁ hwX hvf1w) (hMkSingNePair hα₂ hα₂ hwX hvf2w)))
            (hNotSubOfNotMem (hfb_eq ▸ hMem3_2 _ _ _) (hNotMem4
              (hMkSingNe hα₂ hα₀ (ne_of_gt h02)) (hMkSingNePair hα₂ hα₀ hwX hvf0w)
              (hMkSingNePair hα₂ hα₁ hwX hvf1w) (hMkSingNePair hα₂ hα₂ hwX hvf2w)))
      · 
        have hαβ₀ : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
        have hαβ₁ : α₀ ≠ β₁ := fun h => hβ₁ (h ▸ hα₀)
        have hF3 : F.card = 3 := by
          rw [hF_eq]; exact hCard3OfNe hαβ₀ hαβ₁ (ne_of_lt h01)
        have hvf00 : ({α₀, β₀} : Finset (Fin K'.n)) ∈ VF :=
          hPairVF htF (hF_sub_tF (by rw [hF_eq]; simp)) (hF_sub_tF (by rw [hF_eq]; simp)) hα₀ hβ₀
        have hvf01 : ({α₀, β₁} : Finset (Fin K'.n)) ∈ VF :=
          hPairVF htF (hF_sub_tF (by rw [hF_eq]; simp)) (hF_sub_tF (by rw [hF_eq]; simp)) hα₀ hβ₁
        have hfb3 : fb.card = 3 := by
          rw [hfb_eq]
          exact hCard3OfNe (hMkSingNePair hα₀ hα₀ hβ₀ hvf00)
            (hMkSingNePair hα₀ hα₀ hβ₁ hvf01)
            (hMkPairNe hα₀ hβ₀ hα₀ hβ₁ hvf00 hvf01 (Or.inr (ne_of_lt h01)))
        have hfbSupp : fb.biUnion vSupp = F := by
          rw [hfb_eq, hF_eq, hBiU3, hSuppMk (hSingVF hα₀), hSuppMk hvf00, hSuppMk hvf01, hU_T12]
        refine ⟨hF3, hfb3, hfbSupp, ?_⟩
        intro t ht hF_t
        obtain ⟨w, hw_not_F, ht_ins⟩ := hSdiffSingle hF3 (hTetCard4 ht) hF_t
        rw [hF_eq] at hw_not_F ht_ins
        have hw_neα : w ≠ α₀ := fun h => hw_not_F (by rw [h]; simp)
        by_cases hwX : w ∈ X₀
        · have hLB_eq : tetLB t = [β₀, β₁] := by
            refine hSortedUnique (hPairwiseLB t) (by simp [h01]) (fun v => ?_)
            rw [hMemLB, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact absurd hwX hvX
              · exact absurd hα₀ hvX
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hβ₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₁⟩
          have hvfw0 : ({w, β₀} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hwX hβ₀
          have hvfw1 : ({w, β₁} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hwX hβ₁
          rcases lt_trichotomy w α₀ with hwα | rfl | hαw
          · have hLA_eq : tetLA t = [w, α₀] := by
              refine hSortedUnique (hPairwiseLA t) (by simp [hwα]) (fun v => ?_)
              rw [hMemLA, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hvX hβ₀
                · exact absurd hvX hβ₁
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub2
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_0 _ _ _) (hNotMem4
                (hMkSingNe hα₀ hwX hw_neα.symm) (hMkSingNePair hα₀ hwX hβ₀ hvfw0)
                (hMkSingNePair hα₀ hwX hβ₁ hvfw1) (hMkSingNePair hα₀ hα₀ hβ₁ hvf01)))
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_0 _ _ _) (hNotMem4
                (hMkSingNe hα₀ hwX hw_neα.symm) (hMkSingNePair hα₀ hwX hβ₀ hvfw0)
                (hMkSingNePair hα₀ hα₀ hβ₀ hvf00) (hMkSingNePair hα₀ hα₀ hβ₁ hvf01)))
              (by rw [hfb_eq]; exact hSub34_123 _ _ _ _)
          · exact absurd rfl hw_neα
          · have hLA_eq : tetLA t = [α₀, w] := by
              refine hSortedUnique (hPairwiseLA t) (by simp [hαw]) (fun v => ?_)
              rw [hMemLA, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact absurd hvX hβ₀
                · exact absurd hvX hβ₁
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                · exact ⟨Or.inl rfl, hwX⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub0 (hfb_eq ▸ hSub34_012 _ _ _ _)
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_2 _ _ _) (hNotMem4
                (hMkSingNePair hα₀ hα₀ hβ₁ hvf01).symm
                (hMkPairNe hα₀ hβ₁ hα₀ hβ₀ hvf01 hvf00 (Or.inr (ne_of_gt h01)))
                (hMkPairNe hα₀ hβ₁ hwX hβ₀ hvf01 hvfw0 (Or.inl hw_neα.symm))
                (hMkPairNe hα₀ hβ₁ hwX hβ₁ hvf01 hvfw1 (Or.inl hw_neα.symm))))
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_2 _ _ _) (hNotMem4
                (hMkSingNePair hα₀ hα₀ hβ₁ hvf01).symm
                (hMkSingNePair hwX hα₀ hβ₁ hvf01).symm
                (hMkPairNe hα₀ hβ₁ hwX hβ₀ hvf01 hvfw0 (Or.inl hw_neα.symm))
                (hMkPairNe hα₀ hβ₁ hwX hβ₁ hvf01 hvfw1 (Or.inl hw_neα.symm))))
        · have hLA_eq : tetLA t = [α₀] := by
            refine hSortedUnique (hPairwiseLA t) (List.pairwise_singleton _ _) (fun v => ?_)
            rw [hMemLA, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact absurd hvX hwX
              · rfl
              · exact absurd hvX hβ₀
              · exact absurd hvX hβ₁
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hα₀⟩
          have hLB_len : (tetLB t).length = 3 := by
            have h := hLenLALB ht; rw [hLA_eq] at h; simp at h; omega
          obtain ⟨y₀, y₁, y₂, hLB_eq⟩ := hLen3 hLB_len
          have hInNotX : ∀ {z}, z ∈ ({α₀, β₀, β₁} : Finset (Fin K'.n)) → z ∉ X₀ →
              mk {α₀, z} = mk {α₀} ∨ mk {α₀, z} = mk {α₀, y₀} ∨
              mk {α₀, z} = mk {α₀, y₁} ∨ mk {α₀, z} = mk {α₀, y₂} := by
            intro z hzF hzX
            have hzLB : z ∈ tetLB t :=
              (hMemLB t z).mpr ⟨ht_ins ▸ Finset.mem_insert_of_mem hzF, hzX⟩
            rw [hLB_eq] at hzLB
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hzLB
            rcases hzLB with rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          rw [hLA_eq, hLB_eq]
          exact hFilt1_sub (hfb_eq ▸ hTripleSub4
            (Or.inl rfl) (hInNotX (hMem3_1 _ _ _) hβ₀) (hInNotX (hMem3_2 _ _ _) hβ₁))
      · 
        have hα₀β : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
        have hα₁β : α₁ ≠ β₀ := fun h => hβ₀ (h ▸ hα₁)
        have hF3 : F.card = 3 := by
          rw [hF_eq]; exact hCard3OfNe (ne_of_lt h01) hα₀β hα₁β
        have hvf00 : ({α₀, β₀} : Finset (Fin K'.n)) ∈ VF :=
          hPairVF htF (hF_sub_tF (by rw [hF_eq]; simp)) (hF_sub_tF (by rw [hF_eq]; simp)) hα₀ hβ₀
        have hvf10 : ({α₁, β₀} : Finset (Fin K'.n)) ∈ VF :=
          hPairVF htF (hF_sub_tF (by rw [hF_eq]; simp)) (hF_sub_tF (by rw [hF_eq]; simp)) hα₁ hβ₀
        have hfb3 : fb.card = 3 := by
          rw [hfb_eq]
          exact hCard3OfNe (hMkSingNe hα₀ hα₁ (ne_of_lt h01))
            (hMkSingNePair hα₀ hα₁ hβ₀ hvf10) (hMkSingNePair hα₁ hα₁ hβ₀ hvf10)
        have hfbSupp : fb.biUnion vSupp = F := by
          rw [hfb_eq, hF_eq, hBiU3, hSuppMk (hSingVF hα₀), hSuppMk (hSingVF hα₁),
            hSuppMk hvf10, hU_T21t]
        refine ⟨hF3, hfb3, hfbSupp, ?_⟩
        intro t ht hF_t
        obtain ⟨w, hw_not_F, ht_ins⟩ := hSdiffSingle hF3 (hTetCard4 ht) hF_t
        rw [hF_eq] at hw_not_F ht_ins
        have hw_ne0 : w ≠ α₀ := fun h => hw_not_F (by rw [h]; simp)
        have hw_ne1 : w ≠ α₁ := fun h => hw_not_F (by rw [h]; simp)
        have hw_neβ : w ≠ β₀ := fun h => hw_not_F (by rw [h]; simp)
        by_cases hwX : w ∈ X₀
        · have hLB_eq : tetLB t = [β₀] := by
            refine hSortedUnique (hPairwiseLB t) (List.pairwise_singleton _ _) (fun v => ?_)
            rw [hMemLB, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact absurd hwX hvX
              · exact absurd hα₀ hvX
              · exact absurd hα₁ hvX
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
          have hvfw0 : ({w, β₀} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hwX hβ₀
          rcases lt_trichotomy w α₀ with hw0 | rfl | h0w
          · have hLA_eq : tetLA t = [w, α₀, α₁] := by
              refine hSortedUnique (hPairwiseLA t) (by simp [hw0, h01, lt_trans hw0 h01]) (fun v => ?_)
              rw [hMemLA, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd hvX hβ₀
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub0 (by rw [hfb_eq]; exact hSub34_123 _ _ _ _)
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNe hα₁ hwX hw_ne1.symm) (hMkSingNe hα₁ hα₀ (ne_of_gt h01))
                (hMkSingNePair hα₁ hα₀ hβ₀ hvf00) (hMkSingNePair hα₁ hα₁ hβ₀ hvf10)))
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNe hα₁ hwX hw_ne1.symm) (hMkSingNePair hα₁ hwX hβ₀ hvfw0)
                (hMkSingNePair hα₁ hα₀ hβ₀ hvf00) (hMkSingNePair hα₁ hα₁ hβ₀ hvf10)))
          · exact absurd rfl hw_ne0
          · rcases lt_trichotomy w α₁ with hw1 | rfl | h1w
            · have hLA_eq : tetLA t = [α₀, w, α₁] := by
                refine hSortedUnique (hPairwiseLA t) (by simp [h0w, hw1, h01]) (fun v => ?_)
                rw [hMemLA, ht_ins]
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact absurd hvX hβ₀
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                  · exact ⟨Or.inl rfl, hwX⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
              rw [hLA_eq, hLB_eq]
              exact hFilt3_sub0 (hfb_eq ▸ hSub34_023 _ _ _ _)
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                  (hMkSingNe hα₁ hα₀ (ne_of_gt h01)) (hMkSingNe hα₁ hwX hw_ne1.symm)
                  (hMkSingNePair hα₁ hwX hβ₀ hvfw0) (hMkSingNePair hα₁ hα₁ hβ₀ hvf10)))
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                  (hMkSingNe hα₁ hα₀ (ne_of_gt h01)) (hMkSingNePair hα₁ hα₀ hβ₀ hvf00)
                  (hMkSingNePair hα₁ hwX hβ₀ hvfw0) (hMkSingNePair hα₁ hα₁ hβ₀ hvf10)))
            · exact absurd rfl hw_ne1
            · have hLA_eq : tetLA t = [α₀, α₁, w] := by
                refine hSortedUnique (hPairwiseLA t) (by simp [h01, h1w, lt_trans h01 h1w]) (fun v => ?_)
                rw [hMemLA, ht_ins]
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact absurd hvX hβ₀
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
                  · exact ⟨Or.inl rfl, hwX⟩
              rw [hLA_eq, hLB_eq]
              exact hFilt3_sub1
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_2 _ _ _) (hNotMem4
                  (hMkSingNePair hα₀ hα₁ hβ₀ hvf10).symm
                  (hMkSingNePair hα₁ hα₁ hβ₀ hvf10).symm
                  (hMkSingNePair hwX hα₁ hβ₀ hvf10).symm
                  (hMkPairNe hα₁ hβ₀ hwX hβ₀ hvf10 hvfw0 (Or.inl hw_ne1.symm))))
                (hfb_eq ▸ hSub34_012 _ _ _ _)
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                  (hMkSingNe hα₁ hα₀ (ne_of_gt h01)) (hMkSingNePair hα₁ hα₀ hβ₀ hvf00)
                  (hMkSingNePair hα₁ hα₁ hβ₀ hvf10) (hMkSingNePair hα₁ hwX hβ₀ hvfw0)))
        · have hLA_eq : tetLA t = [α₀, α₁] := by
            refine hSortedUnique (hPairwiseLA t) (by simp [h01]) (fun v => ?_)
            rw [hMemLA, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact absurd hvX hwX
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hvX hβ₀
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
          have hvf0w : ({α₀, w} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hα₀ hwX
          have hvf1w : ({α₁, w} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hα₁ hwX
          rcases lt_trichotomy w β₀ with hwβ | rfl | hβw
          · have hLB_eq : tetLB t = [w, β₀] := by
              refine hSortedUnique (hPairwiseLB t) (by simp [hwβ]) (fun v => ?_)
              rw [hMemLB, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact absurd hα₀ hvX
                · exact absurd hα₁ hvX
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub2
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNe hα₁ hα₀ (ne_of_gt h01)) (hMkSingNePair hα₁ hα₀ hwX hvf0w)
                (hMkSingNePair hα₁ hα₀ hβ₀ hvf00) (hMkSingNePair hα₁ hα₁ hβ₀ hvf10)))
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNe hα₁ hα₀ (ne_of_gt h01)) (hMkSingNePair hα₁ hα₀ hwX hvf0w)
                (hMkSingNePair hα₁ hα₁ hwX hvf1w) (hMkSingNePair hα₁ hα₁ hβ₀ hvf10)))
              (hfb_eq ▸ hSub34_013 _ _ _ _)
          · exact absurd rfl hw_neβ
          · have hLB_eq : tetLB t = [β₀, w] := by
              refine hSortedUnique (hPairwiseLB t) (by simp [hβw]) (fun v => ?_)
              rw [hMemLB, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inr rfl
                · exact absurd hα₀ hvX
                · exact absurd hα₁ hvX
                · exact Or.inl rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
                · exact ⟨Or.inl rfl, hwX⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub2
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNe hα₁ hα₀ (ne_of_gt h01)) (hMkSingNePair hα₁ hα₀ hβ₀ hvf00)
                (hMkSingNePair hα₁ hα₀ hwX hvf0w) (hMkSingNePair hα₁ hα₁ hwX hvf1w)))
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNe hα₁ hα₀ (ne_of_gt h01)) (hMkSingNePair hα₁ hα₀ hβ₀ hvf00)
                (hMkSingNePair hα₁ hα₁ hβ₀ hvf10) (hMkSingNePair hα₁ hα₁ hwX hvf1w)))
              (hfb_eq ▸ hSub34_012 _ _ _ _)
      · 
        have hα₀β : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
        have hα₁β : α₁ ≠ β₀ := fun h => hβ₀ (h ▸ hα₁)
        have hF3 : F.card = 3 := by
          rw [hF_eq]; exact hCard3OfNe (ne_of_lt h01) hα₀β hα₁β
        have hvf00 : ({α₀, β₀} : Finset (Fin K'.n)) ∈ VF :=
          hPairVF htF (hF_sub_tF (by rw [hF_eq]; simp)) (hF_sub_tF (by rw [hF_eq]; simp)) hα₀ hβ₀
        have hvf10 : ({α₁, β₀} : Finset (Fin K'.n)) ∈ VF :=
          hPairVF htF (hF_sub_tF (by rw [hF_eq]; simp)) (hF_sub_tF (by rw [hF_eq]; simp)) hα₁ hβ₀
        have hfb3 : fb.card = 3 := by
          rw [hfb_eq]
          exact hCard3OfNe (hMkSingNePair hα₀ hα₀ hβ₀ hvf00)
            (hMkSingNePair hα₀ hα₁ hβ₀ hvf10)
            (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))
        have hfbSupp : fb.biUnion vSupp = F := by
          rw [hfb_eq, hF_eq, hBiU3, hSuppMk (hSingVF hα₀), hSuppMk hvf00, hSuppMk hvf10, hU_T21b]
        refine ⟨hF3, hfb3, hfbSupp, ?_⟩
        intro t ht hF_t
        obtain ⟨w, hw_not_F, ht_ins⟩ := hSdiffSingle hF3 (hTetCard4 ht) hF_t
        rw [hF_eq] at hw_not_F ht_ins
        have hw_ne0 : w ≠ α₀ := fun h => hw_not_F (by rw [h]; simp)
        have hw_ne1 : w ≠ α₁ := fun h => hw_not_F (by rw [h]; simp)
        have hw_neβ : w ≠ β₀ := fun h => hw_not_F (by rw [h]; simp)
        by_cases hwX : w ∈ X₀
        · have hLB_eq : tetLB t = [β₀] := by
            refine hSortedUnique (hPairwiseLB t) (List.pairwise_singleton _ _) (fun v => ?_)
            rw [hMemLB, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact absurd hwX hvX
              · exact absurd hα₀ hvX
              · exact absurd hα₁ hvX
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
          have hvfw0 : ({w, β₀} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hwX hβ₀
          rcases lt_trichotomy w α₀ with hw0 | rfl | h0w
          · have hLA_eq : tetLA t = [w, α₀, α₁] := by
              refine hSortedUnique (hPairwiseLA t) (by simp [hw0, h01, lt_trans hw0 h01]) (fun v => ?_)
              rw [hMemLA, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact absurd hvX hβ₀
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub1
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNePair hwX hα₀ hβ₀ hvf00).symm
                (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                (hMkSingNePair hα₁ hα₀ hβ₀ hvf00).symm
                (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))))
              (by rw [hfb_eq]; exact hSub34_123 _ _ _ _)
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_0 _ _ _) (hNotMem4
                (hMkSingNe hα₀ hwX hw_ne0.symm) (hMkSingNePair hα₀ hwX hβ₀ hvfw0)
                (hMkSingNePair hα₀ hα₀ hβ₀ hvf00) (hMkSingNePair hα₀ hα₁ hβ₀ hvf10)))
          · exact absurd rfl hw_ne0
          · rcases lt_trichotomy w α₁ with hw1 | rfl | h1w
            · have hLA_eq : tetLA t = [α₀, w, α₁] := by
                refine hSortedUnique (hPairwiseLA t) (by simp [h0w, hw1, h01]) (fun v => ?_)
                rw [hMemLA, ht_ins]
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact absurd hvX hβ₀
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                  · exact ⟨Or.inl rfl, hwX⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
              rw [hLA_eq, hLB_eq]
              exact hFilt3_sub2
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                  (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                  (hMkSingNePair hwX hα₀ hβ₀ hvf00).symm
                  (hMkSingNePair hα₁ hα₀ hβ₀ hvf00).symm
                  (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))))
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                  (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                  (hMkSingNePair hwX hα₀ hβ₀ hvf00).symm
                  (hMkPairNe hα₀ hβ₀ hwX hβ₀ hvf00 hvfw0 (Or.inl hw_ne0.symm))
                  (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))))
                (hfb_eq ▸ hSub34_013 _ _ _ _)
            · exact absurd rfl hw_ne1
            · have hLA_eq : tetLA t = [α₀, α₁, w] := by
                refine hSortedUnique (hPairwiseLA t) (by simp [h01, h1w, lt_trans h01 h1w]) (fun v => ?_)
                rw [hMemLA, ht_ins]
                simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact absurd hvX hβ₀
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
                  · exact ⟨Or.inl rfl, hwX⟩
              rw [hLA_eq, hLB_eq]
              exact hFilt3_sub2
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                  (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                  (hMkSingNePair hα₁ hα₀ hβ₀ hvf00).symm
                  (hMkSingNePair hwX hα₀ hβ₀ hvf00).symm
                  (hMkPairNe hα₀ hβ₀ hwX hβ₀ hvf00 hvfw0 (Or.inl hw_ne0.symm))))
                (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                  (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                  (hMkSingNePair hα₁ hα₀ hβ₀ hvf00).symm
                  (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))
                  (hMkPairNe hα₀ hβ₀ hwX hβ₀ hvf00 hvfw0 (Or.inl hw_ne0.symm))))
                (hfb_eq ▸ hSub34_012 _ _ _ _)
        · have hLA_eq : tetLA t = [α₀, α₁] := by
            refine hSortedUnique (hPairwiseLA t) (by simp [h01]) (fun v => ?_)
            rw [hMemLA, ht_ins]
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact absurd hvX hwX
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hvX hβ₀
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
          have hvf0w : ({α₀, w} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hα₀ hwX
          have hvf1w : ({α₁, w} : Finset (Fin K'.n)) ∈ VF :=
            hPairVF ht (by rw [ht_ins]; simp) (by rw [ht_ins]; simp) hα₁ hwX
          rcases lt_trichotomy w β₀ with hwβ | rfl | hβw
          · have hLB_eq : tetLB t = [w, β₀] := by
              refine hSortedUnique (hPairwiseLB t) (by simp [hwβ]) (fun v => ?_)
              rw [hMemLB, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact absurd hα₀ hvX
                · exact absurd hα₁ hvX
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub0 (hfb_eq ▸ hSub34_023 _ _ _ _)
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                (hMkPairNe hα₀ hβ₀ hα₀ hwX hvf00 hvf0w (Or.inr hw_neβ.symm))
                (hMkPairNe hα₀ hβ₀ hα₁ hwX hvf00 hvf1w (Or.inl (ne_of_lt h01)))
                (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))))
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                (hMkSingNePair hα₁ hα₀ hβ₀ hvf00).symm
                (hMkPairNe hα₀ hβ₀ hα₁ hwX hvf00 hvf1w (Or.inl (ne_of_lt h01)))
                (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))))
          · exact absurd rfl hw_neβ
          · have hLB_eq : tetLB t = [β₀, w] := by
              refine hSortedUnique (hPairwiseLB t) (by simp [hβw]) (fun v => ?_)
              rw [hMemLB, ht_ins]
              simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inr rfl
                · exact absurd hα₀ hvX
                · exact absurd hα₁ hvX
                · exact Or.inl rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
                · exact ⟨Or.inl rfl, hwX⟩
            rw [hLA_eq, hLB_eq]
            exact hFilt3_sub1
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_2 _ _ _) (hNotMem4
                (hMkSingNePair hα₀ hα₁ hβ₀ hvf10).symm
                (hMkPairNe hα₁ hβ₀ hα₀ hβ₀ hvf10 hvf00 (Or.inl (ne_of_gt h01)))
                (hMkPairNe hα₁ hβ₀ hα₀ hwX hvf10 hvf0w (Or.inl (ne_of_gt h01)))
                (hMkPairNe hα₁ hβ₀ hα₁ hwX hvf10 hvf1w (Or.inr hw_neβ.symm))))
              (hfb_eq ▸ hSub34_012 _ _ _ _)
              (hNotSubOfNotMem (hfb_eq ▸ hMem3_1 _ _ _) (hNotMem4
                (hMkSingNePair hα₀ hα₀ hβ₀ hvf00).symm
                (hMkSingNePair hα₁ hα₀ hβ₀ hvf00).symm
                (hMkPairNe hα₀ hβ₀ hα₁ hβ₀ hvf00 hvf10 (Or.inl (ne_of_lt h01)))
                (hMkPairNe hα₀ hβ₀ hα₁ hwX hvf00 hvf1w (Or.inl (ne_of_lt h01)))))
    rcases hCore with ⟨hF3, hfb3, hfbSupp, hLocOne⟩
    have hGlobalLen :
        cntGlobal fb = (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length := by
      rw [hCntGlobal fb]
      have hCongr :
          K'.tets.map (fun t => ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length) =
          K'.tets.map (fun t => if decide (F ⊆ tetFinset t) then 1 else 0) := by
        refine List.map_congr_left (fun t ht => ?_)
        by_cases hFt : F ⊆ tetFinset t
        · simp only [decide_eq_true hFt, ↓reduceIte]
          exact hLocOne t ht hFt
        · simp only [decide_eq_false hFt, Bool.false_eq_true, ↓reduceIte]
          refine hFilt0_sub _ (fun S hS hfbS => hFt ?_)
          rw [← hfbSupp]
          exact Finset.Subset.trans (hBiUMono vSupp hfbS) (hEmitSuppSub ht hS)
      rw [hCongr, hSumIteOne]
    refine ⟨hfbSupp, ?_⟩
    rw [hGlobalLen]
    exact ⟨fun ⟨_, hlen⟩ => ⟨hF3, hlen⟩, fun ⟨_, hlen⟩ => ⟨hfb3, hlen⟩⟩

  
  have hBdryFaceIsTpl : ∀ (fb : Finset (Fin nV)),
      fb.card = 3 →
      cntGlobal fb = 1 →
      (∃ u_sing ∈ fb, (vSupp u_sing).card = 1) →
      ∃ F : Finset (Fin K'.n), K'.isSimplexOf F ∧ ExtTpl fb F := by
    intro fb hfb3 hfb_len1 ⟨u_sing, hu_sing_fb, hu_sing_card1⟩
    have hNoAllMid : ∀ {m₁ m₂ m₃ : Fin nV},
        (vSupp m₁).card = 2 → (vSupp m₂).card = 2 → (vSupp m₃).card = 2 →
        fb ≠ {m₁, m₂, m₃} := by
      intro m₁ m₂ m₃ hc1 hc2 hc3 hEq
      have hmem : u_sing ∈ ({m₁, m₂, m₃} : Finset (Fin nV)) := hEq ▸ hu_sing_fb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> omega
    have hSumEq1 : (K'.tets.map (fun t =>
        ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length)).sum = 1 := by
      dsimp only [rawEmitSets]
      rw [← hCntGlobal fb, hfb_len1]
    have hSumPos : 0 < (K'.tets.map (fun t =>
        ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length)).sum := by
      rw [hSumEq1]; omega
    have hExPos : ∃ tStar ∈ K'.tets,
        0 < ((rawEmitSets (tetLA tStar) (tetLB tStar)).filter (fun S => decide (fb ⊆ S))).length := by
      by_contra hAllZero
      have hAllLe : ∀ t ∈ K'.tets,
          ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length ≤ 0 :=
        fun t ht => Nat.le_of_not_lt (fun hpos => hAllZero ⟨t, ht, hpos⟩)
      have hZeroSum : ∀ (L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
          (∀ t ∈ L, ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length ≤ 0) →
          (L.map (fun t => ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length)).sum = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a as ih =>
          have ha0 : ((rawEmitSets (tetLA a) (tetLB a)).filter (fun S => decide (fb ⊆ S))).length = 0 :=
            Nat.eq_zero_of_le_zero (hL a List.mem_cons_self)
          simp only [List.map_cons, List.sum_cons, ha0, Nat.zero_add]
          exact ih (fun b hb => hL b (List.mem_cons_of_mem a hb))
      have hz := hZeroSum K'.tets hAllLe
      omega
    obtain ⟨tStar, htStar, hPosStar⟩ := hExPos
    have hNonNilStar : (rawEmitSets (tetLA tStar) (tetLB tStar)).filter (fun S => decide (fb ⊆ S)) ≠ [] := by
      intro hnil; rw [hnil] at hPosStar; simp at hPosStar
    obtain ⟨SStar, hSStar_filt⟩ := List.exists_mem_of_ne_nil _ hNonNilStar
    rcases List.mem_filter.mp hSStar_filt with ⟨hSStar, hfb_SStar_dec⟩
    have hfb_qStar : fb ⊆ SStar := of_decide_eq_true hfb_SStar_dec
    have hLocLe1 :
        ((rawEmitSets (tetLA tStar) (tetLB tStar)).filter (fun S => decide (fb ⊆ S))).length ≤ 1 := by
      rw [← hSumEq1]
      exact hLeSum (List.mem_map_of_mem (f := fun t =>
        ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (fb ⊆ S))).length) htStar)
    have hSimpSub3 : ∀ {x y z : Fin K'.n},
        x ∈ tetFinset tStar → y ∈ tetFinset tStar → z ∈ tetFinset tStar →
        K'.isSimplexOf ({x, y, z} : Finset (Fin K'.n)) := by
      intro x y z hx hy hz
      refine ⟨⟨x, hMem3_0 x y z⟩, tStar, htStar, ?_⟩
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hMidCard2 : ∀ {a b : Fin K'.n}, a ∈ tetLA tStar → b ∈ tetLB tStar →
        (vSupp (mk {a, b})).card = 2 := by
      intro a b ha hb
      rcases (hMemLA tStar a).mp ha with ⟨hat, haX⟩
      rcases (hMemLB tStar b).mp hb with ⟨hbt, hbX⟩
      exact hPairSuppCard haX hbX (hPairVF htStar hat hbt haX hbX)
    rcases hFiveArms htStar with
      ⟨b₀, b₁, b₂, b₃, hA, hB⟩ |
      ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
      ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
      ⟨a₀, a₁, a₂, a₃, hA, hB⟩
    · rw [hA, hB] at hSStar; cases hSStar
    · 
      have ha₀L : a₀ ∈ tetLA tStar := by rw [hA]; simp
      have hb₀L : b₀ ∈ tetLB tStar := by rw [hB]; simp
      have hb₁L : b₁ ∈ tetLB tStar := by rw [hB]; simp
      have hb₂L : b₂ ∈ tetLB tStar := by rw [hB]; simp
      rcases (hMemLA tStar a₀).mp ha₀L with ⟨ha₀t, ha₀X⟩
      rcases (hMemLB tStar b₀).mp hb₀L with ⟨hb₀t, hb₀X⟩
      rcases (hMemLB tStar b₁).mp hb₁L with ⟨hb₁t, hb₁X⟩
      rcases (hMemLB tStar b₂).mp hb₂L with ⟨hb₂t, hb₂X⟩
      have hpB := hPairwiseLB tStar; rw [hB] at hpB
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hpB).1 b₁ (by simp)
      have hb12 : b₁ < b₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpB).2).1 b₂ (by simp)
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      rw [hA, hB] at hSStar
      rcases List.mem_singleton.mp hSStar with hSeq
      rw [hSeq] at hfb_qStar
      rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
      · exact absurd hfb (hNoAllMid (hMidCard2 ha₀L hb₀L) (hMidCard2 ha₀L hb₁L) (hMidCard2 ha₀L hb₂L))
      · exact ⟨{a₀, b₁, b₂}, hSimpSub3 ha₀t hb₁t hb₂t,
          Or.inr (Or.inl ⟨a₀, b₁, b₂, ha₀X, hb₁X, hb₂X, hb12, rfl, hfb⟩)⟩
      · exact ⟨{a₀, b₀, b₂}, hSimpSub3 ha₀t hb₀t hb₂t,
          Or.inr (Or.inl ⟨a₀, b₀, b₂, ha₀X, hb₀X, hb₂X, hb02, rfl, hfb⟩)⟩
      · exact ⟨{a₀, b₀, b₁}, hSimpSub3 ha₀t hb₀t hb₁t,
          Or.inr (Or.inl ⟨a₀, b₀, b₁, ha₀X, hb₀X, hb₁X, hb01, rfl, hfb⟩)⟩
    · 
      have ha₀L : a₀ ∈ tetLA tStar := by rw [hA]; simp
      have ha₁L : a₁ ∈ tetLA tStar := by rw [hA]; simp
      have hb₀L : b₀ ∈ tetLB tStar := by rw [hB]; simp
      have hb₁L : b₁ ∈ tetLB tStar := by rw [hB]; simp
      rcases (hMemLA tStar a₀).mp ha₀L with ⟨ha₀t, ha₀X⟩
      rcases (hMemLA tStar a₁).mp ha₁L with ⟨ha₁t, ha₁X⟩
      rcases (hMemLB tStar b₀).mp hb₀L with ⟨hb₀t, hb₀X⟩
      rcases (hMemLB tStar b₁).mp hb₁L with ⟨hb₁t, hb₁X⟩
      have hpA := hPairwiseLA tStar; rw [hA] at hpA
      have hpB := hPairwiseLB tStar; rw [hB] at hpB
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hpA).1 a₁ (by simp)
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hpB).1 b₁ (by simp)
      rw [hA, hB] at hSStar hLocLe1
      have hNo2 := hNoTwoIn3_sub hLocLe1
      simp only [rawEmitSets, rawEmitOf, List.mem_cons, List.not_mem_nil, or_false] at hSStar
      rcases hSStar with hSeq | hSeq | hSeq
      · rw [hSeq] at hfb_qStar
        rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
        · exact absurd hfb (hNoAllMid (hMidCard2 ha₀L hb₀L) (hMidCard2 ha₀L hb₁L) (hMidCard2 ha₁L hb₁L))
        · exact ⟨{a₀, a₁, b₁}, hSimpSub3 ha₀t ha₁t hb₁t,
            Or.inr (Or.inr (Or.inr ⟨a₀, a₁, b₁, ha₀X, ha₁X, hb₁X, ha01, rfl, hfb⟩))⟩
        · exact absurd ⟨hfb ▸ hSub34_013 _ _ _ _, hfb ▸ hSub34_013 _ _ _ _⟩ hNo2.1
        · exact ⟨{a₀, b₀, b₁}, hSimpSub3 ha₀t hb₀t hb₁t,
            Or.inr (Or.inl ⟨a₀, b₀, b₁, ha₀X, hb₀X, hb₁X, hb01, rfl, hfb⟩)⟩
      · rw [hSeq] at hfb_qStar
        rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
        · exact absurd hfb (hNoAllMid (hMidCard2 ha₀L hb₀L) (hMidCard2 ha₁L hb₀L) (hMidCard2 ha₁L hb₁L))
        · exact absurd ⟨hfb ▸ hSub34_023 _ _ _ _, hfb ▸ hSub34_023 _ _ _ _⟩ hNo2.2
        · exact absurd ⟨hfb ▸ hSub34_013 _ _ _ _, hfb ▸ hSub34_013 _ _ _ _⟩ hNo2.1
        · exact ⟨{a₀, a₁, b₀}, hSimpSub3 ha₀t ha₁t hb₀t,
            Or.inr (Or.inr (Or.inr ⟨a₀, a₁, b₀, ha₀X, ha₁X, hb₀X, ha01, rfl, hfb⟩))⟩
      · rw [hSeq] at hfb_qStar
        rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
        · exact ⟨{a₁, b₀, b₁}, hSimpSub3 ha₁t hb₀t hb₁t,
            Or.inr (Or.inl ⟨a₁, b₀, b₁, ha₁X, hb₀X, hb₁X, hb01, rfl, hfb⟩)⟩
        · exact absurd ⟨hfb ▸ hSub34_023 _ _ _ _, hfb ▸ hSub34_023 _ _ _ _⟩ hNo2.2
        · exact ⟨{a₀, a₁, b₁}, hSimpSub3 ha₀t ha₁t hb₁t,
            Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₁, ha₀X, ha₁X, hb₁X, ha01, rfl, hfb⟩))⟩
        · exact ⟨{a₀, a₁, b₀}, hSimpSub3 ha₀t ha₁t hb₀t,
            Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₀, ha₀X, ha₁X, hb₀X, ha01, rfl, hfb⟩))⟩
    · 
      have ha₀L : a₀ ∈ tetLA tStar := by rw [hA]; simp
      have ha₁L : a₁ ∈ tetLA tStar := by rw [hA]; simp
      have ha₂L : a₂ ∈ tetLA tStar := by rw [hA]; simp
      have hb₀L : b₀ ∈ tetLB tStar := by rw [hB]; simp
      rcases (hMemLA tStar a₀).mp ha₀L with ⟨ha₀t, ha₀X⟩
      rcases (hMemLA tStar a₁).mp ha₁L with ⟨ha₁t, ha₁X⟩
      rcases (hMemLA tStar a₂).mp ha₂L with ⟨ha₂t, ha₂X⟩
      rcases (hMemLB tStar b₀).mp hb₀L with ⟨hb₀t, hb₀X⟩
      have hpA := hPairwiseLA tStar; rw [hA] at hpA
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hpA).1 a₁ (by simp)
      have ha12 : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpA).2).1 a₂ (by simp)
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      rw [hA, hB] at hSStar hLocLe1
      have hNo2 := hNoTwoIn3_sub hLocLe1
      simp only [rawEmitSets, rawEmitOf, List.mem_cons, List.not_mem_nil, or_false] at hSStar
      rcases hSStar with hSeq | hSeq | hSeq
      · rw [hSeq] at hfb_qStar
        rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
        · exact ⟨{a₁, a₂, b₀}, hSimpSub3 ha₁t ha₂t hb₀t,
            Or.inr (Or.inr (Or.inl ⟨a₁, a₂, b₀, ha₁X, ha₂X, hb₀X, ha12, rfl, hfb⟩))⟩
        · exact ⟨{a₀, a₂, b₀}, hSimpSub3 ha₀t ha₂t hb₀t,
            Or.inr (Or.inr (Or.inl ⟨a₀, a₂, b₀, ha₀X, ha₂X, hb₀X, ha02, rfl, hfb⟩))⟩
        · exact absurd ⟨hfb ▸ hSub34_013 _ _ _ _, hfb ▸ hSub34_013 _ _ _ _⟩ hNo2.1
        · exact ⟨{a₀, a₁, a₂}, hSimpSub3 ha₀t ha₁t ha₂t,
            Or.inl ⟨a₀, a₁, a₂, ha₀X, ha₁X, ha₂X, ha01, ha12, rfl, hfb⟩⟩
      · rw [hSeq] at hfb_qStar
        rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
        · exact ⟨{a₁, a₂, b₀}, hSimpSub3 ha₁t ha₂t hb₀t,
            Or.inr (Or.inr (Or.inr ⟨a₁, a₂, b₀, ha₁X, ha₂X, hb₀X, ha12, rfl, hfb⟩))⟩
        · exact absurd ⟨hfb ▸ hSub34_023 _ _ _ _, hfb ▸ hSub34_023 _ _ _ _⟩ hNo2.2
        · exact absurd ⟨hfb ▸ hSub34_013 _ _ _ _, hfb ▸ hSub34_013 _ _ _ _⟩ hNo2.1
        · exact ⟨{a₀, a₁, b₀}, hSimpSub3 ha₀t ha₁t hb₀t,
            Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₀, ha₀X, ha₁X, hb₀X, ha01, rfl, hfb⟩))⟩
      · rw [hSeq] at hfb_qStar
        rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
        · exact absurd hfb (hNoAllMid (hMidCard2 ha₀L hb₀L) (hMidCard2 ha₁L hb₀L) (hMidCard2 ha₂L hb₀L))
        · exact absurd ⟨hfb ▸ hSub34_023 _ _ _ _, hfb ▸ hSub34_023 _ _ _ _⟩ hNo2.2
        · exact ⟨{a₀, a₂, b₀}, hSimpSub3 ha₀t ha₂t hb₀t,
            Or.inr (Or.inr (Or.inr ⟨a₀, a₂, b₀, ha₀X, ha₂X, hb₀X, ha02, rfl, hfb⟩))⟩
        · exact ⟨{a₀, a₁, b₀}, hSimpSub3 ha₀t ha₁t hb₀t,
            Or.inr (Or.inr (Or.inr ⟨a₀, a₁, b₀, ha₀X, ha₁X, hb₀X, ha01, rfl, hfb⟩))⟩
    · 
      have ha₀L : a₀ ∈ tetLA tStar := by rw [hA]; simp
      have ha₁L : a₁ ∈ tetLA tStar := by rw [hA]; simp
      have ha₂L : a₂ ∈ tetLA tStar := by rw [hA]; simp
      have ha₃L : a₃ ∈ tetLA tStar := by rw [hA]; simp
      rcases (hMemLA tStar a₀).mp ha₀L with ⟨ha₀t, ha₀X⟩
      rcases (hMemLA tStar a₁).mp ha₁L with ⟨ha₁t, ha₁X⟩
      rcases (hMemLA tStar a₂).mp ha₂L with ⟨ha₂t, ha₂X⟩
      rcases (hMemLA tStar a₃).mp ha₃L with ⟨ha₃t, ha₃X⟩
      have hpA := hPairwiseLA tStar; rw [hA] at hpA
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hpA).1 a₁ (by simp)
      have ha12 : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpA).2).1 a₂ (by simp)
      have ha23 : a₂ < a₃ :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpA).2).2).1 a₃ (by simp)
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      have ha13 : a₁ < a₃ := lt_trans ha12 ha23
      rw [hA, hB] at hSStar
      rcases List.mem_singleton.mp hSStar with hSeq
      rw [hSeq] at hfb_qStar
      rcases hSub4 hfb3 hfb_qStar with hfb | hfb | hfb | hfb
      · exact ⟨{a₁, a₂, a₃}, hSimpSub3 ha₁t ha₂t ha₃t,
          Or.inl ⟨a₁, a₂, a₃, ha₁X, ha₂X, ha₃X, ha12, ha23, rfl, hfb⟩⟩
      · exact ⟨{a₀, a₂, a₃}, hSimpSub3 ha₀t ha₂t ha₃t,
          Or.inl ⟨a₀, a₂, a₃, ha₀X, ha₂X, ha₃X, ha02, ha23, rfl, hfb⟩⟩
      · exact ⟨{a₀, a₁, a₃}, hSimpSub3 ha₀t ha₁t ha₃t,
          Or.inl ⟨a₀, a₁, a₃, ha₀X, ha₁X, ha₃X, ha01, ha13, rfl, hfb⟩⟩
      · exact ⟨{a₀, a₁, a₂}, hSimpSub3 ha₀t ha₁t ha₂t,
          Or.inl ⟨a₀, a₁, a₂, ha₀X, ha₁X, ha₂X, ha01, ha12, rfl, hfb⟩⟩

  
  refine ⟨he₀_simp, ?_⟩
  constructor
  · rintro ⟨fb, ⟨hfb3, hfb_len1⟩, he_fb⟩
    obtain ⟨u_sing, hu_sing_e, hu_sing_card1⟩ := hSingInEdge
    obtain ⟨F, hSimpF, hTpl⟩ := hBdryFaceIsTpl fb hfb3 hfb_len1 ⟨u_sing, he_fb hu_sing_e, hu_sing_card1⟩
    obtain ⟨hfbSupp, hBdryIff⟩ := hTplBdryIff fb F hSimpF hTpl
    refine ⟨F, hBdryIff.mp ⟨hfb3, hfb_len1⟩, ?_⟩
    rw [← hfbSupp]
    exact hBiUMono vSupp he_fb
  · rintro ⟨F, ⟨hF3, hF_len1⟩, he₀_F⟩
    have hNonNilF : K'.tets.filter (fun t => decide (F ⊆ tetFinset t)) ≠ [] := by
      intro hnil; rw [hnil] at hF_len1; simp at hF_len1
    obtain ⟨tF, htF_filt⟩ := List.exists_mem_of_ne_nil _ hNonNilF
    rcases List.mem_filter.mp htF_filt with ⟨htF, hF_tF_dec⟩
    have hSimpF : K'.isSimplexOf F :=
      ⟨Finset.card_pos.mp (by rw [hF3]; omega), tF, htF, of_decide_eq_true hF_tF_dec⟩
    obtain ⟨fb, he_fb, hTpl⟩ := hLiftTemplate F hF3 he₀_F
    obtain ⟨_, hBdryIff⟩ := hTplBdryIff fb F hSimpF hTpl
    exact ⟨fb, hBdryIff.mpr ⟨hF3, hF_len1⟩, he_fb⟩


theorem trunc_nhd_x0_edge_lk_subdiv : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      let V := truncNhdCombMan m K' f'
      let X₀ := truncNhdX0 m K' f'
      let mk : Finset (Fin K'.n) → Fin V.n := truncNhdMkVert m K' f'
      ∀ a₀ a₁ : Fin K'.n, a₀ ∈ X₀ → a₁ ∈ X₀ → a₀ < a₁ →
        let e : Finset (Fin V.n) := {mk {a₀}, mk {a₁}}
        let e₀ : Finset (Fin K'.n) := {a₀, a₁}
        V.isSimplexOf e →
        let lkEdges₀ := (K'.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
        let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        ∃ (ι : Fin K'.n → Fin V.n) (Sub : Finset (Fin K'.n) → Prop)
          (emit : Finset (Fin K'.n) → List (Finset (Fin V.n))),
          IsOneDimLinkSubdiv lkEdges₀ lkEdges ι Sub mk emit :=
by
  
  have hOrientFinset : ∀ {n : ℕ} (pos : Fin n → R3) (q : Fin n × Fin n × Fin n × Fin n),
      tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
    intro n pos q
    unfold truncNhdOrientTet
    split_ifs
    · rfl
    · ext u
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hFlatFilter : ∀ {α β : Type} (L : List α) (P : α → Bool) (g : α → List β),
      (L.filter P).flatMap g = L.flatMap (fun x => if P x then g x else []) := by
    intro α β L P g
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      cases hP : P hd <;> simp [List.flatMap_cons, hP, ih]
  have hFilterMapTet : ∀ {n : ℕ} (e' : Finset (Fin n))
      (L : List (Fin n × Fin n × Fin n × Fin n)),
      (L.filter (fun q => decide (e' ⊆ tetFinset q))).map (fun q => tetFinset q \ e') =
        ((L.map tetFinset).filter (fun S => decide (e' ⊆ S))).map (fun S => S \ e') := by
    intro n e' L
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      cases h : decide (e' ⊆ tetFinset hd) <;> simp [h, ih]
  have hCard4OfNe : ∀ {α : Type} [DecidableEq α] {v₀ v₁ v₂ v₃ : α},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ({v₀, v₁, v₂, v₃} : Finset α).card = 4 := by
    intro α _ v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]
  have hNotPairSub : ∀ {α : Type} [DecidableEq α] {u₀ u₁ : α} {S : Finset α},
      u₁ ∉ S → ¬ (({u₀, u₁} : Finset α) ⊆ S) :=
    fun hnot hsub => hnot (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hSdiffPair : ∀ {α : Type} [DecidableEq α] {S : Finset α} {u₀ u₁ v₀ v₁ : α},
      (∀ z, z ∈ S ↔ z = u₀ ∨ z = u₁ ∨ z = v₀ ∨ z = v₁) →
      v₀ ≠ u₀ → v₀ ≠ u₁ → v₁ ≠ u₀ → v₁ ≠ u₁ →
      ({u₀, u₁} : Finset α) ⊆ S ∧ S \ {u₀, u₁} = {v₀, v₁} := by
    intro α _ S u₀ u₁ v₀ v₁ hS hv0u0 hv0u1 hv1u0 hv1u1
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · ext z
      simp only [Finset.mem_sdiff, hS, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)),
            by rintro (rfl | rfl); exact hv0u0 rfl; exact hv0u1 rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)),
            by rintro (rfl | rfl); exact hv1u0 rfl; exact hv1u1 rfl⟩
  have hSdiff_uuvv : ∀ {α : Type} [DecidableEq α] {u₀ u₁ v₀ v₁ : α},
      v₀ ≠ u₀ → v₀ ≠ u₁ → v₁ ≠ u₀ → v₁ ≠ u₁ →
      ({u₀, u₁} : Finset α) ⊆ ({u₀, u₁, v₀, v₁} : Finset α) ∧
        ({u₀, u₁, v₀, v₁} : Finset α) \ {u₀, u₁} = {v₀, v₁} :=
    fun h1 h2 h3 h4 =>
      hSdiffPair (fun z => by simp only [Finset.mem_insert, Finset.mem_singleton]) h1 h2 h3 h4
  have hSdiff_vuuv : ∀ {α : Type} [DecidableEq α] {u₀ u₁ v₀ v₁ : α},
      v₀ ≠ u₀ → v₀ ≠ u₁ → v₁ ≠ u₀ → v₁ ≠ u₁ →
      ({u₀, u₁} : Finset α) ⊆ ({v₀, u₀, u₁, v₁} : Finset α) ∧
        ({v₀, u₀, u₁, v₁} : Finset α) \ {u₀, u₁} = {v₀, v₁} :=
    fun h1 h2 h3 h4 => hSdiffPair (fun z => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) h1 h2 h3 h4
  have hSdiff_uvuv : ∀ {α : Type} [DecidableEq α] {u₀ u₁ v₀ v₁ : α},
      v₀ ≠ u₀ → v₀ ≠ u₁ → v₁ ≠ u₀ → v₁ ≠ u₁ →
      ({u₀, u₁} : Finset α) ⊆ ({u₀, v₀, u₁, v₁} : Finset α) ∧
        ({u₀, v₀, u₁, v₁} : Finset α) \ {u₀, u₁} = {v₀, v₁} :=
    fun h1 h2 h3 h4 => hSdiffPair (fun z => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) h1 h2 h3 h4

  intro M m K' f' hValid V X₀ mk a₀ a₁ ha₀ ha₁ hlt e e₀ _he_simp lkEdges₀ lkEdges
  let VF := truncNhdVertFinset m K' f'
  let vSupp : Fin V.n → Finset (Fin K'.n) := truncNhdVertSupp m K' f'

  
  have hCardTet : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have hne12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hne13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hne14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hne23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have hne24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K'.pos t.2.2.2 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have hne34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    exact hCard4OfNe hne12 hne13 hne14 hne23 hne24 hne34

  have ha01_ne : a₀ ≠ a₁ := ne_of_lt hlt
  have he₀_card : e₀.card = 2 := Finset.card_pair ha01_ne
  have hS₀Card : ∀ {t}, t ∈ K'.tets → e₀ ⊆ tetFinset t → (tetFinset t \ e₀).card = 2 := by
    intro t ht he₀_sub
    have hadd := Finset.card_sdiff_add_card_eq_card he₀_sub
    rw [he₀_card, hCardTet t ht] at hadd
    omega

  
  have hSuppMk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    dsimp only [mk, vSupp, VF, V, truncNhdCombMan, truncNhdMkVert, truncNhdVertSupp] at hs ⊢
    simp only [hs, ↓reduceDIte, Equiv.symm_apply_apply]
  have hMkInj : ∀ {s₁ s₂ : Finset (Fin K'.n)}, s₁ ∈ VF → s₂ ∈ VF → (mk s₁ = mk s₂ ↔ s₁ = s₂) :=
    fun h₁ h₂ => ⟨fun h => by rw [← hSuppMk h₁, ← hSuppMk h₂, h], fun h => congrArg mk h⟩
  have hSingVF : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ VF :=
    fun ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hPairVF : ∀ {t}, t ∈ K'.tets → ∀ {x y : Fin K'.n},
      x ∈ tetFinset t → x ∈ X₀ → y ∈ tetFinset t → y ∉ X₀ →
      ({x, y} : Finset (Fin K'.n)) ∈ VF := by
    intro t ht x y hx hxX hy hyX
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyX⟩⟩,
        decide_eq_true ⟨t, ht, hx, hy⟩⟩, rfl⟩)
  have hSingEq : ∀ {x₁ x₂ : Fin K'.n}, x₁ ∈ X₀ → x₂ ∈ X₀ → (mk {x₁} = mk {x₂} ↔ x₁ = x₂) := by
    intro x₁ x₂ h₁ h₂
    rw [hMkInj (hSingVF h₁) (hSingVF h₂), Finset.singleton_inj]
  have hSingNePair : ∀ {a x y : Fin K'.n}, a ∈ X₀ → x ∈ X₀ → y ∉ X₀ →
      ({x, y} : Finset (Fin K'.n)) ∈ VF → mk {a} ≠ mk {x, y} := by
    intro a x y ha _ hy hxy hEq
    have hs : ({a} : Finset (Fin K'.n)) = {x, y} := (hMkInj (hSingVF ha) hxy).mp hEq
    have hy_mem : y ∈ ({a} : Finset (Fin K'.n)) := by rw [hs]; simp
    rw [Finset.mem_singleton] at hy_mem
    exact hy (hy_mem ▸ ha)
  have hPairNeSing : ∀ {a x y : Fin K'.n}, a ∈ X₀ → x ∈ X₀ → y ∉ X₀ →
      ({x, y} : Finset (Fin K'.n)) ∈ VF → mk {x, y} ≠ mk {a} :=
    fun ha hx hy hxy hEq => hSingNePair ha hx hy hxy hEq.symm

  
  let ι₁ : Fin K'.n → Fin V.n := fun w => if w ∈ X₀ then mk {w} else mk {a₁, w}
  let Sub₁ : Finset (Fin K'.n) → Prop :=
    fun s₀ => ∃ x ∈ s₀, ∃ y ∈ s₀, x ∈ X₀ ∧ y ∉ X₀ ∧ a₁ < x ∧ s₀ = {x, y}
  let emit₁ : Finset (Fin K'.n) → List (Finset (Fin V.n)) :=
    fun s₀ =>
      if Sub₁ s₀ then
        [((s₀ ∩ X₀).image ι₁) ∪ {mk s₀}, ((s₀ \ X₀).image ι₁) ∪ {mk s₀}]
      else
        [s₀.image ι₁]
  let lkVerts₀ := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)

  have hEmitUnsub : ∀ {s₀ : Finset (Fin K'.n)} {p q : Fin K'.n},
      ¬ Sub₁ s₀ → s₀ = {p, q} → emit₁ s₀ = [{ι₁ p, ι₁ q}] := by
    intro s₀ p q hNotS hs₀
    dsimp only [emit₁]
    simp only [hNotS, ↓reduceIte]
    rw [hs₀, Finset.image_insert, Finset.image_singleton]

  have hEmitSub : ∀ {s₀ : Finset (Fin K'.n)} {x y : Fin K'.n},
      x ∈ X₀ → y ∉ X₀ → a₁ < x → s₀ = {x, y} →
      Sub₁ s₀ ∧ emit₁ s₀ = [{ι₁ x, mk s₀}, {ι₁ y, mk s₀}] := by
    intro s₀ x y hxX hyX ha₁x hs₀
    have hS : Sub₁ s₀ := ⟨x, by rw [hs₀]; simp, y, by rw [hs₀]; simp, hxX, hyX, ha₁x, hs₀⟩
    refine ⟨hS, ?_⟩
    have hInter : s₀ ∩ X₀ = {x} := by
      ext z
      simp only [hs₀, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzX⟩
        · rfl
        · exact absurd hzX hyX
      · rintro rfl
        exact ⟨Or.inl rfl, hxX⟩
    have hSdiff : s₀ \ X₀ = {y} := by
      ext z
      simp only [hs₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzX⟩
        · exact absurd hxX hzX
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hyX⟩
    dsimp only [emit₁]
    simp only [hS, ↓reduceIte, hInter, hSdiff, Finset.image_singleton, Finset.singleton_union]

  have hPuncIota : ∀ w ∈ lkVerts₀, vSupp (ι₁ w) \ {a₁} = {w} := by
    intro w hw
    obtain ⟨_, ⟨s₀, hs₀_mem, hw_s₀⟩⟩ := Finset.mem_filter.mp hw
    obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hs₀_mem
    have ht : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
    have he₀_sub : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    have hw_tet : w ∈ tetFinset t := (Finset.mem_sdiff.mp hw_s₀).1
    have hw_not_e₀ : w ∉ e₀ := (Finset.mem_sdiff.mp hw_s₀).2
    have ha₁_ne_w : a₁ ≠ w := fun h => hw_not_e₀ (by rw [← h]; simp [e₀])
    have ha₁_not_w : a₁ ∉ ({w} : Finset (Fin K'.n)) := by simp [ha₁_ne_w]
    by_cases hwX : w ∈ X₀
    · dsimp only [ι₁]
      simp only [hwX, ↓reduceIte]
      rw [hSuppMk (hSingVF hwX), Finset.sdiff_singleton_eq_erase,
          Finset.erase_eq_of_notMem ha₁_not_w]
    · have ha₁_tet : a₁ ∈ tetFinset t := he₀_sub (by simp [e₀])
      have hvf : ({a₁, w} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha₁_tet ha₁ hw_tet hwX
      dsimp only [ι₁]
      simp only [hwX, ↓reduceIte]
      rw [hSuppMk hvf, Finset.sdiff_singleton_eq_erase,
          Finset.erase_insert ha₁_not_w]

  have hPuncMid : ∀ s₀ ∈ lkEdges₀, Sub₁ s₀ →
      vSupp (mk s₀) = s₀ ∧ (vSupp (mk s₀) \ {a₁}).card = 2 := by
    intro s₀ hs₀_mem ⟨x, hx_s₀, y, hy_s₀, hxX, hyX, _, hs₀_eq⟩
    obtain ⟨t, ht_filt, hs₀_def⟩ := List.mem_map.mp hs₀_mem
    have ht : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
    have he₀_sub : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    have hx_tet : x ∈ tetFinset t := (Finset.mem_sdiff.mp (hs₀_def ▸ hx_s₀)).1
    have hy_tet : y ∈ tetFinset t := (Finset.mem_sdiff.mp (hs₀_def ▸ hy_s₀)).1
    have hs₀_vf : s₀ ∈ VF := hs₀_eq ▸ hPairVF ht hx_tet hxX hy_tet hyX
    have hsupp : vSupp (mk s₀) = s₀ := hSuppMk hs₀_vf
    have ha₁_not_s₀ : a₁ ∉ s₀ := by
      rw [← hs₀_def]
      intro hmem
      exact (Finset.mem_sdiff.mp hmem).2 (by simp [e₀])
    refine ⟨hsupp, ?_⟩
    rw [hsupp, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem ha₁_not_s₀,
        ← hs₀_def]
    exact hS₀Card ht he₀_sub

  have hInj_ι : Set.InjOn ι₁ (lkVerts₀ : Set (Fin K'.n)) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have h := hPuncIota w₁ hw₁
    rw [hEq, hPuncIota w₂ hw₂] at h
    exact Finset.singleton_inj.mp h.symm

  have hInj_mk : ∀ s₁ ∈ lkEdges₀, ∀ s₂ ∈ lkEdges₀, Sub₁ s₁ → Sub₁ s₂ →
      mk s₁ = mk s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hS₁ hS₂ hEq
    rw [← (hPuncMid s₁ hs₁ hS₁).1, ← (hPuncMid s₂ hs₂ hS₂).1, hEq]

  have hNe_ιmk : ∀ w ∈ lkVerts₀, ∀ s₀ ∈ lkEdges₀, Sub₁ s₀ → ι₁ w ≠ mk s₀ := by
    intro w hw s₀ hs₀ hS hEq
    have hc := congrArg Finset.card (hPuncIota w hw)
    rw [hEq, (hPuncMid s₀ hs₀ hS).2, Finset.card_singleton] at hc
    omega

  have hUnsubClause : ∀ s₀ ∈ lkEdges₀, ¬ Sub₁ s₀ →
      ∃ p q : Fin K'.n, p ≠ q ∧ s₀ = {p, q} ∧ emit₁ s₀ = [{ι₁ p, ι₁ q}] := by
    intro s₀ hs₀_mem hNotS
    obtain ⟨t, ht_filt, hs₀_def⟩ := List.mem_map.mp hs₀_mem
    have ht : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
    have he₀_sub : e₀ ⊆ tetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    have hcard : s₀.card = 2 := hs₀_def ▸ hS₀Card ht he₀_sub
    obtain ⟨p, q, hpq, hs₀_eq⟩ := Finset.card_eq_two.mp hcard
    exact ⟨p, q, hpq, hs₀_eq, hEmitUnsub hNotS hs₀_eq⟩

  have hSubClause : ∀ s₀ ∈ lkEdges₀, Sub₁ s₀ →
      ∃ p q : Fin K'.n, p ≠ q ∧ s₀ = {p, q} ∧ emit₁ s₀ = [{ι₁ p, mk s₀}, {ι₁ q, mk s₀}] := by
    intro s₀ _ ⟨x, _, y, _, hxX, hyX, ha₁x, hs₀_eq⟩
    have hxy : x ≠ y := fun h => hyX (h ▸ hxX)
    exact ⟨x, y, hxy, hs₀_eq, (hEmitSub hxX hyX ha₁x hs₀_eq).2⟩

  
  let tetLA (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Fin K'.n) :=
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let tetLB (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Fin K'.n) :=
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
  have hPairLA : ∀ t, (tetLA t).Pairwise (· < ·) :=
    fun _ => List.Pairwise.filter _ (List.pairwise_lt_finRange K'.n)
  have hPairLB : ∀ t, (tetLB t).Pairwise (· < ·) :=
    fun _ => List.Pairwise.filter _ (List.pairwise_lt_finRange K'.n)
  have hNodupLA : ∀ t, (tetLA t).Nodup :=
    fun _ => List.Nodup.filter _ (List.nodup_finRange K'.n)
  have hNodupLB : ∀ t, (tetLB t).Nodup :=
    fun _ => List.Nodup.filter _ (List.nodup_finRange K'.n)
  have hMemLA : ∀ t v, v ∈ tetLA t ↔ v ∈ tetFinset t ∧ v ∈ X₀ := by
    intro t v; simp [tetLA, List.mem_finRange]
  have hMemLB : ∀ t v, v ∈ tetLB t ↔ v ∈ tetFinset t ∧ v ∉ X₀ := by
    intro t v; simp [tetLB, List.mem_finRange]
  have hLenLALB : ∀ t ∈ K'.tets, (tetLA t).length + (tetLB t).length = 4 := by
    intro t ht
    have htoA : (tetLA t).toFinset = (tetFinset t).filter (· ∈ X₀) := by
      ext v; simp [hMemLA]
    have htoB : (tetLB t).toFinset = (tetFinset t).filter (· ∉ X₀) := by
      ext v; simp [hMemLB]
    rw [← List.toFinset_card_of_nodup (hNodupLA t), ← List.toFinset_card_of_nodup (hNodupLB t),
        htoA, htoB, Finset.card_filter_add_card_filter_not, hCardTet t ht]
  have hSort0 : ∀ {L : List (Fin K'.n)}, (∀ v, v ∉ L) → L = [] := by
    intro L h
    cases L with
    | nil => rfl
    | cons u _ => exact absurd List.mem_cons_self (h u)
  have hSort1 : ∀ {L : List (Fin K'.n)} {x₀ : Fin K'.n},
      L.Pairwise (· < ·) → (∀ v, v ∈ L ↔ v = x₀) → L = [x₀] := by
    intro L x₀ hP hM
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _⟩⟩
    · exact absurd ((hM x₀).mpr rfl) (by simp)
    · rw [(hM u₀).mp List.mem_cons_self]
    · exfalso
      have hlt' : u₀ < u₁ := (List.pairwise_cons.mp hP).1 u₁ List.mem_cons_self
      rw [(hM u₀).mp List.mem_cons_self,
          (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)] at hlt'
      exact lt_irrefl x₀ hlt'
  have hSort2 : ∀ {L : List (Fin K'.n)} {x₀ x₁ : Fin K'.n},
      L.Pairwise (· < ·) → x₀ < x₁ →
      (∀ v, v ∈ L ↔ v = x₀ ∨ v = x₁) → L = [x₀, x₁] := by
    intro L x₀ x₁ hP hx01 hM
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _⟩⟩⟩
    · exact absurd ((hM x₀).mpr (Or.inl rfl)) (by simp)
    · exfalso
      have h0 : x₀ ∈ [u₀] := (hM x₀).mpr (Or.inl rfl)
      have h1 : x₁ ∈ [u₀] := (hM x₁).mpr (Or.inr rfl)
      simp only [List.mem_singleton] at h0 h1
      rw [h0, ← h1] at hx01
      exact lt_irrefl _ hx01
    · have hu01 : u₀ < u₁ := (List.pairwise_cons.mp hP).1 u₁ List.mem_cons_self
      have hm0 : u₀ = x₀ ∨ u₀ = x₁ := (hM u₀).mp List.mem_cons_self
      have hm1 : u₁ = x₀ ∨ u₁ = x₁ := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hu01 hm0 hm1
      rw [show u₀ = x₀ from Fin.ext (by omega), show u₁ = x₁ from Fin.ext (by omega)]
    · exfalso
      obtain ⟨h0rest, hP1⟩ := List.pairwise_cons.mp hP
      have hu01 : u₀ < u₁ := h0rest u₁ List.mem_cons_self
      have hu12 : u₁ < u₂ := (List.pairwise_cons.mp hP1).1 u₂ List.mem_cons_self
      have hm0 : u₀ = x₀ ∨ u₀ = x₁ := (hM u₀).mp List.mem_cons_self
      have hm1 : u₁ = x₀ ∨ u₁ = x₁ := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm2 : u₂ = x₀ ∨ u₂ = x₁ :=
        (hM u₂).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hu01 hu12 hm0 hm1 hm2
      omega
  have hSort3 : ∀ {L : List (Fin K'.n)} {x₀ x₁ x₂ : Fin K'.n},
      L.Pairwise (· < ·) → x₀ < x₁ → x₁ < x₂ →
      (∀ v, v ∈ L ↔ v = x₀ ∨ v = x₁ ∨ v = x₂) → L = [x₀, x₁, x₂] := by
    intro L x₀ x₁ x₂ hP hx01 hx12 hM
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _⟩⟩⟩⟩
    · exact absurd ((hM x₀).mpr (Or.inl rfl)) (by simp)
    · exfalso
      have h0 : x₀ ∈ [u₀] := (hM x₀).mpr (Or.inl rfl)
      have h1 : x₁ ∈ [u₀] := (hM x₁).mpr (Or.inr (Or.inl rfl))
      simp only [List.mem_singleton] at h0 h1
      rw [h0, ← h1] at hx01
      exact lt_irrefl _ hx01
    · exfalso
      have h0 : x₀ ∈ [u₀, u₁] := (hM x₀).mpr (Or.inl rfl)
      have h1 : x₁ ∈ [u₀, u₁] := (hM x₁).mpr (Or.inr (Or.inl rfl))
      have h2 : x₂ ∈ [u₀, u₁] := (hM x₂).mpr (Or.inr (Or.inr rfl))
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.lt_def, Fin.ext_iff] at h0 h1 h2 hx01 hx12
      omega
    · obtain ⟨h0rest, hP1⟩ := List.pairwise_cons.mp hP
      have hu01 : u₀ < u₁ := h0rest u₁ List.mem_cons_self
      have hu12 : u₁ < u₂ := (List.pairwise_cons.mp hP1).1 u₂ List.mem_cons_self
      have hm0 := (hM u₀).mp List.mem_cons_self
      have hm1 := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm2 := (hM u₂).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hx12 hu01 hu12 hm0 hm1 hm2
      rw [show u₀ = x₀ from Fin.ext (by omega), show u₁ = x₁ from Fin.ext (by omega),
          show u₂ = x₂ from Fin.ext (by omega)]
    · exfalso
      obtain ⟨h0rest, hP1⟩ := List.pairwise_cons.mp hP
      obtain ⟨h1rest, hP2⟩ := List.pairwise_cons.mp hP1
      have hu01 : u₀ < u₁ := h0rest u₁ List.mem_cons_self
      have hu12 : u₁ < u₂ := h1rest u₂ List.mem_cons_self
      have hu23 : u₂ < u₃ := (List.pairwise_cons.mp hP2).1 u₃ List.mem_cons_self
      have hm0 := (hM u₀).mp List.mem_cons_self
      have hm1 := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm2 := (hM u₂).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hm3 := (hM u₃).mp (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hx12 hu01 hu12 hu23 hm0 hm1 hm2 hm3
      omega

  let rawEmitSets (L_A L_B : List (Fin K'.n)) : List (Finset (Fin V.n)) :=
    match L_A, L_B with
    | [x₀, x₁, x₂, x₃], [] =>
        [{mk {x₀}, mk {x₁}, mk {x₂}, mk {x₃}}]
    | [x₀], [y₀, y₁, y₂] =>
        [{mk {x₀}, mk {x₀, y₀}, mk {x₀, y₁}, mk {x₀, y₂}}]
    | [x₀, x₁, x₂], [y₀] =>
        [{mk {x₀}, mk {x₁}, mk {x₂}, mk {x₂, y₀}},
         {mk {x₀}, mk {x₁}, mk {x₁, y₀}, mk {x₂, y₀}},
         {mk {x₀}, mk {x₀, y₀}, mk {x₁, y₀}, mk {x₂, y₀}}]
    | [x₀, x₁], [y₀, y₁] =>
        [{mk {x₀}, mk {x₀, y₀}, mk {x₀, y₁}, mk {x₁, y₁}},
         {mk {x₀}, mk {x₀, y₀}, mk {x₁, y₀}, mk {x₁, y₁}},
         {mk {x₀}, mk {x₁}, mk {x₁, y₀}, mk {x₁, y₁}}]
    | _, _ => []

  have hEmitMapEq : ∀ t,
      (truncNhdTetEmit m K' f' t).map tetFinset = rawEmitSets (tetLA t) (tetLB t) := by
    intro t
    dsimp only [truncNhdTetEmit, tetLA, tetLB, rawEmitSets, V, truncNhdCombMan, X₀, mk]
    rw [List.map_map]
    have hcomp : (tetFinset ∘ truncNhdOrientTet (truncNhdPos m K' f')) = tetFinset :=
      funext (hOrientFinset _)
    rw [hcomp]
    rcases (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ truncNhdX0 m K' f')) with
      _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
    rcases (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ truncNhdX0 m K' f')) with
      _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩⟩ <;>
    rfl

  have hVLkFlat : lkEdges = K'.tets.flatMap (fun t =>
      ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (e ⊆ S))).map
        (fun S => S \ e)) := by
    let e_card : Finset (Fin (truncNhdVertCard m K' f')) := e
    let rawEmitSets_card : List (Fin K'.n) → List (Fin K'.n) →
        List (Finset (Fin (truncNhdVertCard m K' f'))) := rawEmitSets
    have hEmitMapEq' : ∀ t,
        (truncNhdTetEmit m K' f' t).map tetFinset = rawEmitSets_card (tetLA t) (tetLB t) :=
      hEmitMapEq
    change ((K'.tets.flatMap (truncNhdTetEmit m K' f')).filter
      (fun q => decide (e_card ⊆ tetFinset q))).map (fun q => tetFinset q \ e_card) =
      K'.tets.flatMap (fun t =>
        ((rawEmitSets_card (tetLA t) (tetLB t)).filter (fun S => decide (e_card ⊆ S))).map
          (fun S => S \ e_card))
    rw [List.filter_flatMap, List.map_flatMap]
    refine List.flatMap_congr (fun t _ => ?_)
    rw [hFilterMapTet e_card (truncNhdTetEmit m K' f' t), hEmitMapEq' t]

  
  have hMixed31 : ∀ {t}, t ∈ K'.tets → e₀ ⊆ tetFinset t →
      ∀ {x b₀ : Fin K'.n}, x ∈ X₀ → b₀ ∉ X₀ → tetFinset t \ e₀ = {x, b₀} →
      ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (e ⊆ S))).map
        (fun S => S \ e) = emit₁ (tetFinset t \ e₀) := by
    intro t ht he₀_sub x b₀ hxX hb₀X hs₀_eq
    have hx_sdiff : x ∈ tetFinset t \ e₀ := by rw [hs₀_eq]; simp
    have hb₀_sdiff : b₀ ∈ tetFinset t \ e₀ := by rw [hs₀_eq]; simp
    have hx_tet : x ∈ tetFinset t := (Finset.mem_sdiff.mp hx_sdiff).1
    have hx_not_e₀ : x ∉ e₀ := (Finset.mem_sdiff.mp hx_sdiff).2
    have hb₀_tet : b₀ ∈ tetFinset t := (Finset.mem_sdiff.mp hb₀_sdiff).1
    have ha₀_tet : a₀ ∈ tetFinset t := he₀_sub (by simp [e₀])
    have ha₁_tet : a₁ ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hx_ne_a₀ : x ≠ a₀ := fun h => hx_not_e₀ (by rw [h]; simp [e₀])
    have hx_ne_a₁ : x ≠ a₁ := fun h => hx_not_e₀ (by rw [h]; simp [e₀])
    have hTetEq : tetFinset t = {x, b₀} ∪ {a₀, a₁} := by
      rw [← hs₀_eq]
      exact (Finset.sdiff_union_of_subset he₀_sub).symm
    have hMemTet : ∀ v : Fin K'.n, v ∈ tetFinset t ↔ v = x ∨ v = b₀ ∨ v = a₀ ∨ v = a₁ := by
      intro v
      rw [hTetEq]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hLB : tetLB t = [b₀] := hSort1 (hPairLB t) (fun v => by
      rw [hMemLB, hMemTet]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · exact absurd hxX hvX
        · rfl
        · exact absurd ha₀ hvX
        · exact absurd ha₁ hvX
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), hb₀X⟩)
    have hMemLA_31 : ∀ v : Fin K'.n, v ∈ tetLA t ↔ v = x ∨ v = a₀ ∨ v = a₁ := by
      intro v
      rw [hMemLA, hMemTet]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · exact Or.inl rfl
        · exact absurd hvX hb₀X
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, hxX⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₀⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha₁⟩
    have hm_a₀ : ({a₀, b₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha₀_tet ha₀ hb₀_tet hb₀X
    have hm_a₁ : ({a₁, b₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha₁_tet ha₁ hb₀_tet hb₀X
    have hm_x : ({x, b₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hx_tet hxX hb₀_tet hb₀X
    have hmk_x_ne_a₀ : mk {x} ≠ mk {a₀} := fun h => hx_ne_a₀ ((hSingEq hxX ha₀).mp h)
    have hmk_x_ne_a₁ : mk {x} ≠ mk {a₁} := fun h => hx_ne_a₁ ((hSingEq hxX ha₁).mp h)
    have hmk_a₁_ne_a₀ : mk {a₁} ≠ mk {a₀} := fun h => ha01_ne.symm ((hSingEq ha₁ ha₀).mp h)
    have hNotSub_of_lt : x < a₁ → ¬ Sub₁ (tetFinset t \ e₀) := by
      intro hxa₁ ⟨x', hx', _, _, hx'X, _, ha₁x', _⟩
      rw [hs₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact lt_asymm hxa₁ ha₁x'
      · exact hb₀X hx'X
    rcases lt_trichotomy x a₁ with hxa₁ | rfl | ha₁x
    · rcases lt_trichotomy x a₀ with hxa₀ | rfl | ha₀x
      · 
        have hLA : tetLA t = [x, a₀, a₁] := hSort3 (hPairLA t) hxa₀ hlt hMemLA_31
        have hP₁ := hSdiff_vuuv hmk_x_ne_a₀ hmk_x_ne_a₁
          (hPairNeSing ha₀ ha₁ hb₀X hm_a₁) (hPairNeSing ha₁ ha₁ hb₀X hm_a₁)
        have hNotP₂ : ¬ (e ⊆ {mk {x}, mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}}) :=
          hNotPairSub (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · exact hmk_x_ne_a₁ h.symm
            · exact hmk_a₁_ne_a₀ h
            · exact hSingNePair ha₁ ha₀ hb₀X hm_a₀ h
            · exact hSingNePair ha₁ ha₁ hb₀X hm_a₁ h)
        have hNotP₃ : ¬ (e ⊆ {mk {x}, mk {x, b₀}, mk {a₀, b₀}, mk {a₁, b₀}}) :=
          hNotPairSub (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · exact hmk_x_ne_a₁ h.symm
            · exact hSingNePair ha₁ hxX hb₀X hm_x h
            · exact hSingNePair ha₁ ha₀ hb₀X hm_a₀ h
            · exact hSingNePair ha₁ ha₁ hb₀X hm_a₁ h)
        rw [hLA, hLB]
        dsimp only [rawEmitSets, e] at hNotP₂ hNotP₃ ⊢
        simp only [List.filter_cons, List.filter_nil, decide_eq_true hP₁.1,
          decide_eq_false hNotP₂, decide_eq_false hNotP₃, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, hP₁.2]
        rw [hEmitUnsub (hNotSub_of_lt hxa₁) hs₀_eq]
        dsimp only [ι₁]
        simp only [hxX, hb₀X, ↓reduceIte]
      · exact absurd rfl hx_ne_a₀
      · 
        have hLA : tetLA t = [a₀, x, a₁] := hSort3 (hPairLA t) ha₀x hxa₁ (fun v => by
          rw [hMemLA_31]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp))
        have hP₁ := hSdiff_uvuv hmk_x_ne_a₀ hmk_x_ne_a₁
          (hPairNeSing ha₀ ha₁ hb₀X hm_a₁) (hPairNeSing ha₁ ha₁ hb₀X hm_a₁)
        have hNotP₂ : ¬ (e ⊆ {mk {a₀}, mk {x}, mk {x, b₀}, mk {a₁, b₀}}) :=
          hNotPairSub (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · exact hmk_a₁_ne_a₀ h
            · exact hmk_x_ne_a₁ h.symm
            · exact hSingNePair ha₁ hxX hb₀X hm_x h
            · exact hSingNePair ha₁ ha₁ hb₀X hm_a₁ h)
        have hNotP₃ : ¬ (e ⊆ {mk {a₀}, mk {a₀, b₀}, mk {x, b₀}, mk {a₁, b₀}}) :=
          hNotPairSub (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · exact hmk_a₁_ne_a₀ h
            · exact hSingNePair ha₁ ha₀ hb₀X hm_a₀ h
            · exact hSingNePair ha₁ hxX hb₀X hm_x h
            · exact hSingNePair ha₁ ha₁ hb₀X hm_a₁ h)
        rw [hLA, hLB]
        dsimp only [rawEmitSets, e] at hNotP₂ hNotP₃ ⊢
        simp only [List.filter_cons, List.filter_nil, decide_eq_true hP₁.1,
          decide_eq_false hNotP₂, decide_eq_false hNotP₃, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, hP₁.2]
        rw [hEmitUnsub (hNotSub_of_lt hxa₁) hs₀_eq]
        dsimp only [ι₁]
        simp only [hxX, hb₀X, ↓reduceIte]
    · exact absurd rfl hx_ne_a₁
    · 
      have hLA : tetLA t = [a₀, a₁, x] := hSort3 (hPairLA t) hlt ha₁x (fun v => by
        rw [hMemLA_31]
        constructor <;> (rintro (rfl | rfl | rfl) <;> simp))
      have hP₁ := hSdiff_uuvv hmk_x_ne_a₀ hmk_x_ne_a₁
        (hPairNeSing ha₀ hxX hb₀X hm_x) (hPairNeSing ha₁ hxX hb₀X hm_x)
      have hP₂ := hSdiff_uuvv
        (hPairNeSing ha₀ ha₁ hb₀X hm_a₁) (hPairNeSing ha₁ ha₁ hb₀X hm_a₁)
        (hPairNeSing ha₀ hxX hb₀X hm_x) (hPairNeSing ha₁ hxX hb₀X hm_x)
      have hNotP₃ : ¬ (e ⊆ {mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {x, b₀}}) :=
        hNotPairSub (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h)
          · exact hmk_a₁_ne_a₀ h
          · exact hSingNePair ha₁ ha₀ hb₀X hm_a₀ h
          · exact hSingNePair ha₁ ha₁ hb₀X hm_a₁ h
          · exact hSingNePair ha₁ hxX hb₀X hm_x h)
      rw [hLA, hLB]
      dsimp only [rawEmitSets, e] at hNotP₃ ⊢
      simp only [List.filter_cons, List.filter_nil, decide_eq_true hP₁.1,
        decide_eq_true hP₂.1, decide_eq_false hNotP₃, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil, hP₁.2, hP₂.2]
      rw [(hEmitSub hxX hb₀X ha₁x hs₀_eq).2]
      dsimp only [ι₁]
      simp only [hxX, hb₀X, ↓reduceIte, hs₀_eq]

  
  have hPerTet : ∀ t ∈ K'.tets,
      ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (e ⊆ S))).map
        (fun S => S \ e) =
      if decide (e₀ ⊆ tetFinset t) then emit₁ (tetFinset t \ e₀) else [] := by
    intro t ht
    by_cases he₀_sub : e₀ ⊆ tetFinset t
    · simp only [decide_eq_true he₀_sub, ↓reduceIte]
      obtain ⟨p₀, q₀, hpq₀_ne, hs₀_pair⟩ := Finset.card_eq_two.mp (hS₀Card ht he₀_sub)
      obtain ⟨p, q, hpq_lt, hs₀_eq⟩ :
          ∃ p q : Fin K'.n, p < q ∧ tetFinset t \ e₀ = {p, q} := by
        rcases lt_trichotomy p₀ q₀ with hlt₀ | rfl | hgt₀
        · exact ⟨p₀, q₀, hlt₀, hs₀_pair⟩
        · exact absurd rfl hpq₀_ne
        · exact ⟨q₀, p₀, hgt₀, by rw [hs₀_pair, Finset.pair_comm]⟩
      have hp_sdiff : p ∈ tetFinset t \ e₀ := by rw [hs₀_eq]; simp
      have hq_sdiff : q ∈ tetFinset t \ e₀ := by rw [hs₀_eq]; simp
      have hp_tet : p ∈ tetFinset t := (Finset.mem_sdiff.mp hp_sdiff).1
      have hp_not_e₀ : p ∉ e₀ := (Finset.mem_sdiff.mp hp_sdiff).2
      have hq_tet : q ∈ tetFinset t := (Finset.mem_sdiff.mp hq_sdiff).1
      have hq_not_e₀ : q ∉ e₀ := (Finset.mem_sdiff.mp hq_sdiff).2
      have ha₀_tet : a₀ ∈ tetFinset t := he₀_sub (by simp [e₀])
      have ha₁_tet : a₁ ∈ tetFinset t := he₀_sub (by simp [e₀])
      have hp_ne_a₀ : p ≠ a₀ := fun h => hp_not_e₀ (by rw [h]; simp [e₀])
      have hp_ne_a₁ : p ≠ a₁ := fun h => hp_not_e₀ (by rw [h]; simp [e₀])
      have hq_ne_a₀ : q ≠ a₀ := fun h => hq_not_e₀ (by rw [h]; simp [e₀])
      have hq_ne_a₁ : q ≠ a₁ := fun h => hq_not_e₀ (by rw [h]; simp [e₀])
      have hTetEq : tetFinset t = {p, q} ∪ {a₀, a₁} := by
        rw [← hs₀_eq]
        exact (Finset.sdiff_union_of_subset he₀_sub).symm
      have hMemTet : ∀ v : Fin K'.n, v ∈ tetFinset t ↔ v = p ∨ v = q ∨ v = a₀ ∨ v = a₁ := by
        intro v
        rw [hTetEq]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      by_cases hpX : p ∈ X₀ <;> by_cases hqX : q ∈ X₀
      · 
        have hAllX : ∀ v ∈ tetFinset t, v ∈ X₀ := by
          intro v hv
          rcases (hMemTet v).mp hv with rfl | rfl | rfl | rfl <;> assumption
        have hLB : tetLB t = [] := hSort0 (fun v hv => by
          obtain ⟨hv_tet, hv_not⟩ := (hMemLB t v).mp hv
          exact hv_not (hAllX v hv_tet))
        have hLenA : (tetLA t).length = 4 := by
          have h := hLenLALB t ht
          rw [hLB] at h
          simpa using h
        rcases hLA : tetLA t with _ | ⟨w₀, _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, rest⟩⟩⟩⟩
        · simp [hLA] at hLenA
        · simp [hLA] at hLenA
        · simp [hLA] at hLenA
        · simp [hLA] at hLenA
        · cases rest with
          | cons _ _ => simp [hLA] at hLenA
          | nil =>
            have hS₄Mem : ∀ u : Fin V.n,
                u ∈ ({mk {w₀}, mk {w₁}, mk {w₂}, mk {w₃}} : Finset (Fin V.n)) ↔
                u = mk {a₀} ∨ u = mk {a₁} ∨ u = mk {p} ∨ u = mk {q} := by
              intro u
              have hLA_iff : ∀ v : Fin K'.n,
                  (v = w₀ ∨ v = w₁ ∨ v = w₂ ∨ v = w₃) ↔ v ∈ tetFinset t := by
                intro v
                have hm := hMemLA t v
                rw [hLA] at hm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                exact ⟨fun hv => (hm.mp hv).1, fun hv => hm.mpr ⟨hv, hAllX v hv⟩⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl | rfl)
                · rcases (hMemTet w₀).mp ((hLA_iff w₀).mp (Or.inl rfl)) with rfl | rfl | rfl | rfl <;> simp
                · rcases (hMemTet w₁).mp ((hLA_iff w₁).mp (Or.inr (Or.inl rfl))) with rfl | rfl | rfl | rfl <;> simp
                · rcases (hMemTet w₂).mp ((hLA_iff w₂).mp (Or.inr (Or.inr (Or.inl rfl)))) with rfl | rfl | rfl | rfl <;> simp
                · rcases (hMemTet w₃).mp ((hLA_iff w₃).mp (Or.inr (Or.inr (Or.inr rfl)))) with rfl | rfl | rfl | rfl <;> simp
              · rintro (rfl | rfl | rfl | rfl)
                · rcases (hLA_iff a₀).mpr ha₀_tet with rfl | rfl | rfl | rfl <;> simp
                · rcases (hLA_iff a₁).mpr ha₁_tet with rfl | rfl | rfl | rfl <;> simp
                · rcases (hLA_iff p).mpr hp_tet with rfl | rfl | rfl | rfl <;> simp
                · rcases (hLA_iff q).mpr hq_tet with rfl | rfl | rfl | rfl <;> simp
            have hS₄ := hSdiffPair hS₄Mem
              (fun h => hp_ne_a₀ ((hSingEq hpX ha₀).mp h))
              (fun h => hp_ne_a₁ ((hSingEq hpX ha₁).mp h))
              (fun h => hq_ne_a₀ ((hSingEq hqX ha₀).mp h))
              (fun h => hq_ne_a₁ ((hSingEq hqX ha₁).mp h))
            have hNotS : ¬ Sub₁ (tetFinset t \ e₀) := by
              rintro ⟨_, _, y, hy, _, hyX, _, _⟩
              rw [hs₀_eq, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact hyX hpX
              · exact hyX hqX
            rw [hLB]
            dsimp only [rawEmitSets, e]
            simp only [List.filter_cons, List.filter_nil, decide_eq_true hS₄.1, ↓reduceIte,
              List.map_cons, List.map_nil, hS₄.2]
            rw [hEmitUnsub hNotS hs₀_eq]
            dsimp only [ι₁]
            simp only [hpX, hqX, ↓reduceIte]
      · 
        exact hMixed31 ht he₀_sub hpX hqX hs₀_eq
      · 
        exact hMixed31 ht he₀_sub hqX hpX (by rw [hs₀_eq, Finset.pair_comm])
      · 
        have hLA : tetLA t = [a₀, a₁] := hSort2 (hPairLA t) hlt (fun v => by
          rw [hMemLA, hMemTet]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
            · exact absurd hvX hpX
            · exact absurd hvX hqX
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₀⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha₁⟩)
        have hLB : tetLB t = [p, q] := hSort2 (hPairLB t) hpq_lt (fun v => by
          rw [hMemLB, hMemTet]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd ha₀ hvX
            · exact absurd ha₁ hvX
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hpX⟩
            · exact ⟨Or.inr (Or.inl rfl), hqX⟩)
        have hm00 : ({a₀, p} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha₀_tet ha₀ hp_tet hpX
        have hm01 : ({a₀, q} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha₀_tet ha₀ hq_tet hqX
        have hm10 : ({a₁, p} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha₁_tet ha₁ hp_tet hpX
        have hm11 : ({a₁, q} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha₁_tet ha₁ hq_tet hqX
        have hmk_a₁_ne_a₀ : mk {a₁} ≠ mk {a₀} := fun h => ha01_ne.symm ((hSingEq ha₁ ha₀).mp h)
        have hNotT₁ : ¬ (e ⊆ {mk {a₀}, mk {a₀, p}, mk {a₀, q}, mk {a₁, q}}) :=
          hNotPairSub (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · exact hmk_a₁_ne_a₀ h
            · exact hSingNePair ha₁ ha₀ hpX hm00 h
            · exact hSingNePair ha₁ ha₀ hqX hm01 h
            · exact hSingNePair ha₁ ha₁ hqX hm11 h)
        have hNotT₂ : ¬ (e ⊆ {mk {a₀}, mk {a₀, p}, mk {a₁, p}, mk {a₁, q}}) :=
          hNotPairSub (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · exact hmk_a₁_ne_a₀ h
            · exact hSingNePair ha₁ ha₀ hpX hm00 h
            · exact hSingNePair ha₁ ha₁ hpX hm10 h
            · exact hSingNePair ha₁ ha₁ hqX hm11 h)
        have hT₃ := hSdiff_uuvv
          (hPairNeSing ha₀ ha₁ hpX hm10) (hPairNeSing ha₁ ha₁ hpX hm10)
          (hPairNeSing ha₀ ha₁ hqX hm11) (hPairNeSing ha₁ ha₁ hqX hm11)
        have hNotS : ¬ Sub₁ (tetFinset t \ e₀) := by
          rintro ⟨x, hx, _, _, hxX, _, _, _⟩
          rw [hs₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpX hxX
          · exact hqX hxX
        rw [hLA, hLB]
        dsimp only [rawEmitSets, e] at hNotT₁ hNotT₂ ⊢
        simp only [List.filter_cons, List.filter_nil, decide_eq_false hNotT₁,
          decide_eq_false hNotT₂, decide_eq_true hT₃.1, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, hT₃.2]
        rw [hEmitUnsub hNotS hs₀_eq]
        dsimp only [ι₁]
        simp only [hpX, hqX, ↓reduceIte]
    · 
      simp only [decide_eq_false he₀_sub, Bool.false_eq_true, ↓reduceIte]
      have hSingSub : ∀ {x : Fin K'.n}, x ∈ tetLA t → vSupp (mk {x}) ⊆ tetFinset t := by
        intro x hx
        obtain ⟨hx_tet, hxX⟩ := (hMemLA t x).mp hx
        rw [hSuppMk (hSingVF hxX)]
        exact Finset.singleton_subset_iff.mpr hx_tet
      have hPairSub : ∀ {x y : Fin K'.n}, x ∈ tetLA t → y ∈ tetLB t →
          vSupp (mk {x, y}) ⊆ tetFinset t := by
        intro x y hx hy
        obtain ⟨hx_tet, hxX⟩ := (hMemLA t x).mp hx
        obtain ⟨hy_tet, hyX⟩ := (hMemLB t y).mp hy
        rw [hSuppMk (hPairVF ht hx_tet hxX hy_tet hyX)]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hSuppSub : ∀ S ∈ rawEmitSets (tetLA t) (tetLB t), ∀ u ∈ S,
          vSupp u ⊆ tetFinset t := by
        intro S hS u hu
        rcases hLA : tetLA t with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
        rcases hLB : tetLB t with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩⟩ <;>
        rw [hLA, hLB] at hS <;>
        dsimp only [rawEmitSets] at hS <;>
        try (exact absurd hS List.not_mem_nil)
        · 
          rw [List.mem_singleton] at hS; subst hS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · 
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
          rcases hS with rfl | rfl | rfl <;>
          (simp only [Finset.mem_insert, Finset.mem_singleton] at hu;
           rcases hu with rfl | rfl | rfl | rfl)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · 
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
          rcases hS with rfl | rfl | rfl <;>
          (simp only [Finset.mem_insert, Finset.mem_singleton] at hu;
           rcases hu with rfl | rfl | rfl | rfl)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hSingSub (by rw [hLA]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
          · exact hPairSub (by rw [hLA]; simp) (by rw [hLB]; simp)
        · 
          rw [List.mem_singleton] at hS; subst hS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> exact hSingSub (by rw [hLA]; simp)
      have hFiltNil : (rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (e ⊆ S)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro S hS hdec
        have he_sub : e ⊆ S := of_decide_eq_true hdec
        have ha₀_in : a₀ ∈ tetFinset t :=
          hSuppSub S hS (mk {a₀}) (he_sub (by simp [e])) (by rw [hSuppMk (hSingVF ha₀)]; simp)
        have ha₁_in : a₁ ∈ tetFinset t :=
          hSuppSub S hS (mk {a₁}) (he_sub (by simp [e])) (by rw [hSuppMk (hSingVF ha₁)]; simp)
        exact he₀_sub (fun z hz => by
          simp only [e₀, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
      rw [hFiltNil, List.map_nil]

  
  have hLkEdgesEq : lkEdges = lkEdges₀.flatMap emit₁ := by
    rw [hVLkFlat, List.flatMap_congr hPerTet, ← hFlatFilter]
    dsimp only [lkEdges₀]
    rw [List.flatMap_map]

  exact ⟨ι₁, Sub₁, emit₁, hLkEdgesEq, hInj_ι, hInj_mk, hNe_ιmk, hUnsubClause, hSubClause⟩


theorem trunc_nhd_cross_half_edge_lk_subdiv : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
      IsValidCombMan3 M K' →
      let V := truncNhdCombMan m K' f'
      let X₀ := truncNhdX0 m K' f'
      let mk : Finset (Fin K'.n) → Fin V.n := truncNhdMkVert m K' f'
      ∀ a b : Fin K'.n, a ∈ X₀ → b ∉ X₀ →
        ({a, b} : Finset (Fin K'.n)) ∈ truncNhdVertFinset m K' f' →
        let e : Finset (Fin V.n) := {mk {a}, mk {a, b}}
        let e₀ : Finset (Fin K'.n) := {a, b}
        V.isSimplexOf e →
        let lkEdges₀ := (K'.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
        let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        ∃ (ι : Fin K'.n → Fin V.n) (Sub : Finset (Fin K'.n) → Prop)
          (emit : Finset (Fin K'.n) → List (Finset (Fin V.n))),
          IsOneDimLinkSubdiv lkEdges₀ lkEdges ι Sub mk emit :=
by
  intro M m K' f' hValid

  
  have hCard4OfNe : ∀ {α : Type} [DecidableEq α] {v₀ v₁ v₂ v₃ : α},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      ({v₀, v₁, v₂, v₃} : Finset α).card = 4 := by
    intro α _ v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]

  have hPerm02 : ∀ {α : Type} [DecidableEq α] (u v w₁ w₂ : α),
      ({u, w₁, v, w₂} : Finset α) = {u, v, w₁, w₂} := by
    intro α _ u v w₁ w₂
    rw [Finset.insert_comm w₁ v]

  have hPerm12 : ∀ {α : Type} [DecidableEq α] (u v w₁ w₂ : α),
      ({w₁, u, v, w₂} : Finset α) = {u, v, w₁, w₂} := by
    intro α _ u v w₁ w₂
    rw [Finset.insert_comm w₁ u, Finset.insert_comm w₁ v]

  have hPerm13 : ∀ {α : Type} [DecidableEq α] (u v w₁ w₂ : α),
      ({w₁, u, w₂, v} : Finset α) = {u, v, w₁, w₂} := by
    intro α _ u v w₁ w₂
    rw [Finset.pair_comm w₂ v, hPerm12]

  have hPerm23 : ∀ {α : Type} [DecidableEq α] (u v w₁ w₂ : α),
      ({w₁, w₂, u, v} : Finset α) = {u, v, w₁, w₂} := by
    intro α _ u v w₁ w₂
    rw [Finset.insert_comm w₂ u, Finset.insert_comm w₁ u,
        Finset.pair_comm w₂ v, Finset.insert_comm w₁ v]

  have hSubDiff01 : ∀ {α : Type} [DecidableEq α] {u v w₁ w₂ : α},
      w₁ ≠ u → w₁ ≠ v → w₂ ≠ u → w₂ ≠ v →
      decide (({u, v} : Finset α) ⊆ {u, v, w₁, w₂}) = true ∧
      ({u, v, w₁, w₂} : Finset α) \ {u, v} = {w₁, w₂} := by
    intro α _ u v w₁ w₂ h1u h1v h2u h2v
    refine ⟨decide_eq_true (fun z hz => ?_), ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => h.elim h1u h1v⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => h.elim h2u h2v⟩

  have hSubDiff02 : ∀ {α : Type} [DecidableEq α] {u v w₁ w₂ : α},
      w₁ ≠ u → w₁ ≠ v → w₂ ≠ u → w₂ ≠ v →
      decide (({u, v} : Finset α) ⊆ {u, w₁, v, w₂}) = true ∧
      ({u, w₁, v, w₂} : Finset α) \ {u, v} = {w₁, w₂} := by
    intro α _ u v w₁ w₂ h1u h1v h2u h2v
    rw [hPerm02]
    exact hSubDiff01 h1u h1v h2u h2v

  have hSubDiff12 : ∀ {α : Type} [DecidableEq α] {u v w₁ w₂ : α},
      w₁ ≠ u → w₁ ≠ v → w₂ ≠ u → w₂ ≠ v →
      decide (({u, v} : Finset α) ⊆ {w₁, u, v, w₂}) = true ∧
      ({w₁, u, v, w₂} : Finset α) \ {u, v} = {w₁, w₂} := by
    intro α _ u v w₁ w₂ h1u h1v h2u h2v
    rw [hPerm12]
    exact hSubDiff01 h1u h1v h2u h2v

  have hSubDiff13 : ∀ {α : Type} [DecidableEq α] {u v w₁ w₂ : α},
      w₁ ≠ u → w₁ ≠ v → w₂ ≠ u → w₂ ≠ v →
      decide (({u, v} : Finset α) ⊆ {w₁, u, w₂, v}) = true ∧
      ({w₁, u, w₂, v} : Finset α) \ {u, v} = {w₁, w₂} := by
    intro α _ u v w₁ w₂ h1u h1v h2u h2v
    rw [hPerm13]
    exact hSubDiff01 h1u h1v h2u h2v

  have hSubDiff23 : ∀ {α : Type} [DecidableEq α] {u v w₁ w₂ : α},
      w₁ ≠ u → w₁ ≠ v → w₂ ≠ u → w₂ ≠ v →
      decide (({u, v} : Finset α) ⊆ {w₁, w₂, u, v}) = true ∧
      ({w₁, w₂, u, v} : Finset α) \ {u, v} = {w₁, w₂} := by
    intro α _ u v w₁ w₂ h1u h1v h2u h2v
    rw [hPerm23]
    exact hSubDiff01 h1u h1v h2u h2v

  have hNotSubLeft : ∀ {α : Type} [DecidableEq α] {u v v₀ v₁ v₂ v₃ : α},
      u ≠ v₀ → u ≠ v₁ → u ≠ v₂ → u ≠ v₃ →
      decide (({u, v} : Finset α) ⊆ {v₀, v₁, v₂, v₃}) = false := by
    intro α _ u v v₀ v₁ v₂ v₃ h0 h1 h2 h3
    rw [decide_eq_false_iff_not]
    intro hsub
    have hu : u ∈ ({v₀, v₁, v₂, v₃} : Finset α) := hsub (Finset.mem_insert_self u {v})
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl

  have hNotSubRight : ∀ {α : Type} [DecidableEq α] {u v v₀ v₁ v₂ v₃ : α},
      v ≠ v₀ → v ≠ v₁ → v ≠ v₂ → v ≠ v₃ →
      decide (({u, v} : Finset α) ⊆ {v₀, v₁, v₂, v₃}) = false := by
    intro α _ u v v₀ v₁ v₂ v₃ h0 h1 h2 h3
    rw [decide_eq_false_iff_not]
    intro hsub
    have hv : v ∈ ({v₀, v₁, v₂, v₃} : Finset α) :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl

  have hEval1_1 : ∀ {α : Type} [DecidableEq α] {e S₁ R₁ : Finset α},
      (decide (e ⊆ S₁) = true ∧ S₁ \ e = R₁) →
      (([S₁]).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e) = [R₁] := by
    rintro α _ e S₁ R₁ ⟨h1, hd1⟩
    simp [h1, hd1]

  have hEval3_100 : ∀ {α : Type} [DecidableEq α] {e S₁ S₂ S₃ R₁ : Finset α},
      (decide (e ⊆ S₁) = true ∧ S₁ \ e = R₁) →
      decide (e ⊆ S₂) = false →
      decide (e ⊆ S₃) = false →
      (([S₁, S₂, S₃]).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e) = [R₁] := by
    rintro α _ e S₁ S₂ S₃ R₁ ⟨h1, hd1⟩ h2 h3
    simp [h1, h2, h3, hd1]

  have hEval3_010 : ∀ {α : Type} [DecidableEq α] {e S₁ S₂ S₃ R₂ : Finset α},
      decide (e ⊆ S₁) = false →
      (decide (e ⊆ S₂) = true ∧ S₂ \ e = R₂) →
      decide (e ⊆ S₃) = false →
      (([S₁, S₂, S₃]).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e) = [R₂] := by
    rintro α _ e S₁ S₂ S₃ R₂ h1 ⟨h2, hd2⟩ h3
    simp [h1, h2, h3, hd2]

  have hEval3_001 : ∀ {α : Type} [DecidableEq α] {e S₁ S₂ S₃ R₃ : Finset α},
      decide (e ⊆ S₁) = false →
      decide (e ⊆ S₂) = false →
      (decide (e ⊆ S₃) = true ∧ S₃ \ e = R₃) →
      (([S₁, S₂, S₃]).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e) = [R₃] := by
    rintro α _ e S₁ S₂ S₃ R₃ h1 h2 ⟨h3, hd3⟩
    simp [h1, h2, h3, hd3]

  have hEval3_110 : ∀ {α : Type} [DecidableEq α] {e S₁ S₂ S₃ R₁ R₂ : Finset α},
      (decide (e ⊆ S₁) = true ∧ S₁ \ e = R₁) →
      (decide (e ⊆ S₂) = true ∧ S₂ \ e = R₂) →
      decide (e ⊆ S₃) = false →
      (([S₁, S₂, S₃]).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e) = [R₁, R₂] := by
    rintro α _ e S₁ S₂ S₃ R₁ R₂ ⟨h1, hd1⟩ ⟨h2, hd2⟩ h3
    simp [h1, h2, h3, hd1, hd2]

  have hFilterFalse : ∀ {α : Type} {L : List α} {p : α → Bool},
      (∀ x ∈ L, p x = false) → L.filter p = [] := by
    intro α L p h
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.filter_cons, h hd List.mem_cons_self, if_neg Bool.false_ne_true]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

  have hFlatMapFilterMap : ∀ {α β γ : Type} (L : List α) (p : α → Bool)
      (g : α → β) (em : β → List γ),
      ((L.filter p).map g).flatMap em =
        L.flatMap (fun x => if p x then em (g x) else []) := by
    intro α β γ L p g em
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      cases h : p hd <;> simp [h, ih]

  have hOrientFinset : ∀ {n : ℕ} (pos : Fin n → R3) (q : Fin n × Fin n × Fin n × Fin n),
      tetFinset (truncNhdOrientTet pos q) = tetFinset q := by
    intro n pos q
    unfold truncNhdOrientTet
    split_ifs
    · rfl
    · ext z
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))

  
  dsimp only [truncNhdCombMan]
  intro a b ha hb hab _he_simp

  let nV : ℕ := truncNhdVertCard m K' f'
  let X₀ : Finset (Fin K'.n) := truncNhdX0 m K' f'
  let VF : Finset (Finset (Fin K'.n)) := truncNhdVertFinset m K' f'
  let vSupp : Fin nV → Finset (Fin K'.n) := truncNhdVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin nV := truncNhdMkVert m K' f'
  let e : Finset (Fin nV) := {mk {a}, mk {a, b}}
  let e₀ : Finset (Fin K'.n) := {a, b}
  let lkEdges₀ : List (Finset (Fin K'.n)) :=
    (K'.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
  let lkEdges : List (Finset (Fin nV)) :=
    ((truncNhdTets m K' f').filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)

  
  have hab_ne : a ≠ b := fun h => hb (h ▸ ha)
  have he₀_card : e₀.card = 2 := Finset.card_pair hab_ne

  have hCardTet : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hValid.2.2.2.1 t ht
    have hne12 : t.1 ≠ t.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hne13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hne14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h, sub_self] at hdet; simp [det3Vec] at hdet
    have hne23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K'.pos t.2.2.1 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have hne24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K'.pos t.2.2.2 - K'.pos t.1) (K'.pos t.2.2.1 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have hne34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have h0 : det3Vec (K'.pos t.2.1 - K'.pos t.1) (K'.pos t.2.2.2 - K'.pos t.1)
          (K'.pos t.2.2.2 - K'.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    exact hCard4OfNe hne12 hne13 hne14 hne23 hne24 hne34

  have hSuppMk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    dsimp only [mk, vSupp, VF, truncNhdMkVert, truncNhdVertSupp] at hs ⊢
    simp only [hs, ↓reduceDIte, Equiv.symm_apply_apply]

  have hMkInj : ∀ {s₁ s₂ : Finset (Fin K'.n)}, s₁ ∈ VF → s₂ ∈ VF → (mk s₁ = mk s₂ ↔ s₁ = s₂) :=
    fun h₁ h₂ => ⟨fun h => by rw [← hSuppMk h₁, ← hSuppMk h₂, h], fun h => congrArg mk h⟩

  have hSingVF : ∀ {x : Fin K'.n}, x ∈ X₀ → ({x} : Finset (Fin K'.n)) ∈ VF :=
    fun hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)

  have hPairVF : ∀ {t} (_ht : t ∈ K'.tets) {x y : Fin K'.n},
      x ∈ tetFinset t → x ∈ X₀ → y ∈ tetFinset t → y ∉ X₀ →
      ({x, y} : Finset (Fin K'.n)) ∈ VF := by
    intro t ht x y hx hxX hy hyX
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyX⟩⟩,
        decide_eq_true ⟨t, ht, hx, hy⟩⟩, rfl⟩)

  have hSingEq : ∀ {x₁ x₂ : Fin K'.n}, x₁ ∈ X₀ → x₂ ∈ X₀ → (mk {x₁} = mk {x₂} ↔ x₁ = x₂) := by
    intro x₁ x₂ h₁ h₂
    rw [hMkInj (hSingVF h₁) (hSingVF h₂), Finset.singleton_inj]

  have hSingNePair : ∀ {x₁ x₂ y₂ : Fin K'.n}, x₁ ∈ X₀ → x₂ ∈ X₀ → y₂ ∉ X₀ →
      ({x₂, y₂} : Finset (Fin K'.n)) ∈ VF → mk {x₁} ≠ mk {x₂, y₂} := by
    intro x₁ x₂ y₂ hx₁ _ hy₂ hxy hEq
    have hs : ({x₁} : Finset (Fin K'.n)) = {x₂, y₂} := (hMkInj (hSingVF hx₁) hxy).mp hEq
    have hy_mem : y₂ ∈ ({x₁} : Finset (Fin K'.n)) := by rw [hs]; simp
    rw [Finset.mem_singleton] at hy_mem
    exact hy₂ (hy_mem ▸ hx₁)

  have hPairEq : ∀ {x₁ y₁ x₂ y₂ : Fin K'.n},
      x₁ ∈ X₀ → y₁ ∉ X₀ → ({x₁, y₁} : Finset (Fin K'.n)) ∈ VF →
      x₂ ∈ X₀ → y₂ ∉ X₀ → ({x₂, y₂} : Finset (Fin K'.n)) ∈ VF →
      (mk {x₁, y₁} = mk {x₂, y₂} ↔ x₁ = x₂ ∧ y₁ = y₂) := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ h₁ hx₂ hy₂ h₂
    rw [hMkInj h₁ h₂]
    constructor
    · intro hEq
      have hx₁_mem : x₁ ∈ ({x₂, y₂} : Finset (Fin K'.n)) := by rw [← hEq]; simp
      have hy₁_mem : y₁ ∈ ({x₂, y₂} : Finset (Fin K'.n)) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
      refine ⟨?_, ?_⟩
      · rcases hx₁_mem with rfl | rfl
        · rfl
        · exact absurd hx₁ hy₂
      · rcases hy₁_mem with rfl | rfl
        · exact absurd hx₂ hy₁
        · rfl
    · rintro ⟨rfl, rfl⟩; rfl

  
  let ι : Fin K'.n → Fin nV :=
    fun w => if w ∈ X₀ then (if w < a then mk {w} else mk {w, b}) else mk {a, w}
  let Sub : Finset (Fin K'.n) → Prop :=
    fun s₀ => ∃ u ∈ X₀, ∃ y ∉ X₀, a < u ∧ b < y ∧ s₀ = {u, y}
  let emit : Finset (Fin K'.n) → List (Finset (Fin nV)) :=
    fun s₀ => @ite _ (Sub s₀) (Classical.propDecidable _)
      [((s₀ \ X₀).image ι) ∪ {mk s₀}, ((s₀ ∩ X₀).image ι) ∪ {mk s₀}]
      [s₀.image ι]

  let lkVerts₀ : Finset (Fin K'.n) := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)

  have hLkEdgeProps : ∀ {s₀ : Finset (Fin K'.n)}, s₀ ∈ lkEdges₀ →
      s₀.card = 2 ∧ ∃ t ∈ K'.tets, e₀ ⊆ tetFinset t ∧ s₀ = tetFinset t \ e₀ := by
    intro s₀ hs₀
    rcases List.mem_map.mp hs₀ with ⟨t, ht_filt, rfl⟩
    rcases List.mem_filter.mp ht_filt with ⟨ht, hdec⟩
    have he₀_sub : e₀ ⊆ tetFinset t := of_decide_eq_true hdec
    have hsum := Finset.card_sdiff_add_card_eq_card he₀_sub
    rw [hCardTet t ht, he₀_card] at hsum
    exact ⟨by omega, t, ht, he₀_sub, rfl⟩

  have hPuncIota : ∀ {w : Fin K'.n}, w ∈ lkVerts₀ → vSupp (ι w) \ e₀ = {w} := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨s₀, hs₀, hw_s₀⟩
    obtain ⟨_, t, ht, he₀_sub, rfl⟩ := hLkEdgeProps hs₀
    have hw_tet : w ∈ tetFinset t := (Finset.mem_sdiff.mp hw_s₀).1
    have hw_not_e₀ : w ∉ e₀ := (Finset.mem_sdiff.mp hw_s₀).2
    have hwa : w ≠ a := fun h => hw_not_e₀ (by rw [h]; simp [e₀])
    have hwb : w ≠ b := fun h => hw_not_e₀ (by rw [h]; simp [e₀])
    have ha_tet : a ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hb_tet : b ∈ tetFinset t := he₀_sub (by simp [e₀])
    by_cases hwX : w ∈ X₀
    · by_cases hwa_lt : w < a
      · have hi : ι w = mk {w} := by simp [ι, hwX, hwa_lt]
        rw [hi, hSuppMk (hSingVF hwX)]
        ext z; simp only [e₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rintro (rfl | rfl); exact hwa h.symm; exact hwb h.symm⟩⟩
      · have hi : ι w = mk {w, b} := by simp [ι, hwX, hwa_lt]
        rw [hi, hSuppMk (hPairVF ht hw_tet hwX hb_tet hb)]
        ext z; simp only [e₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hnot⟩
          · rfl
          · exact absurd (Or.inr rfl) hnot
        · rintro rfl
          exact ⟨Or.inl rfl, by rintro (rfl | rfl); exact hwa rfl; exact hwb rfl⟩
    · have hi : ι w = mk {a, w} := by simp [ι, hwX]
      rw [hi, hSuppMk (hPairVF ht ha_tet ha hw_tet hwX)]
      ext z; simp only [e₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, by rintro (rfl | rfl); exact hwa rfl; exact hwb rfl⟩

  have hSubSupp : ∀ {s₀ : Finset (Fin K'.n)}, s₀ ∈ lkEdges₀ → Sub s₀ →
      vSupp (mk s₀) = s₀ ∧ vSupp (mk s₀) \ e₀ = s₀ := by
    intro s₀ hs₀ ⟨u, huX, y, hyX, _, _, hs₀_eq⟩
    obtain ⟨_, t, ht, _, hs₀_def⟩ := hLkEdgeProps hs₀
    have hu_s₀ : u ∈ s₀ := by rw [hs₀_eq]; simp
    have hy_s₀ : y ∈ s₀ := by rw [hs₀_eq]; simp
    have hu_tet : u ∈ tetFinset t := by rw [hs₀_def] at hu_s₀; exact (Finset.mem_sdiff.mp hu_s₀).1
    have hy_tet : y ∈ tetFinset t := by rw [hs₀_def] at hy_s₀; exact (Finset.mem_sdiff.mp hy_s₀).1
    have hs₀_vf : s₀ ∈ VF := hs₀_eq ▸ hPairVF ht hu_tet huX hy_tet hyX
    have hsupp : vSupp (mk s₀) = s₀ := hSuppMk hs₀_vf
    refine ⟨hsupp, ?_⟩
    rw [hsupp, hs₀_def]
    ext z; simp only [Finset.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

  have hSplitPairX0 : ∀ {u y : Fin K'.n}, u ∈ X₀ → y ∉ X₀ →
      (({u, y} : Finset (Fin K'.n)) \ X₀ = {y}) ∧
      (({u, y} : Finset (Fin K'.n)) ∩ X₀ = {u}) := by
    intro u y huX hyX
    refine ⟨?_, ?_⟩
    · ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzX⟩
        · exact absurd huX hzX
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hyX⟩
    · ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzX⟩
        · rfl
        · exact absurd hzX hyX
      · rintro rfl
        exact ⟨Or.inl rfl, huX⟩

  have h_s2 :
      Set.InjOn ι (lkVerts₀ : Set (Fin K'.n)) ∧
      (∀ s₁ ∈ lkEdges₀, ∀ s₂ ∈ lkEdges₀, Sub s₁ → Sub s₂ → mk s₁ = mk s₂ → s₁ = s₂) ∧
      (∀ w ∈ lkVerts₀, ∀ s₀ ∈ lkEdges₀, Sub s₀ → ι w ≠ mk s₀) ∧
      (∀ s₀ ∈ lkEdges₀, ¬ Sub s₀ →
        ∃ p q : Fin K'.n, p ≠ q ∧ s₀ = {p, q} ∧ emit s₀ = [{ι p, ι q}]) ∧
      (∀ s₀ ∈ lkEdges₀, Sub s₀ →
        ∃ p q : Fin K'.n, p ≠ q ∧ s₀ = {p, q} ∧ emit s₀ = [{ι p, mk s₀}, {ι q, mk s₀}]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have h1 : vSupp (ι w₁) \ e₀ = {w₁} := hPuncIota hw₁
      have h2 : vSupp (ι w₂) \ e₀ = {w₂} := hPuncIota hw₂
      rw [hEq, h2] at h1
      exact Finset.singleton_inj.mp h1.symm
    · intro s₁ hs₁ s₂ hs₂ hSub₁ hSub₂ hEq
      rw [← (hSubSupp hs₁ hSub₁).1, ← (hSubSupp hs₂ hSub₂).1, hEq]
    · intro w hw s₀ hs₀ hSub hEq
      have hc1 : (vSupp (ι w) \ e₀).card = 1 := by rw [hPuncIota hw, Finset.card_singleton]
      have hc2 : (vSupp (mk s₀) \ e₀).card = 2 := by
        rw [(hSubSupp hs₀ hSub).2, (hLkEdgeProps hs₀).1]
      rw [hEq, hc2] at hc1
      omega
    · intro s₀ hs₀ hNotSub
      obtain ⟨p, q, hpq, hs₀_eq⟩ := Finset.card_eq_two.mp (hLkEdgeProps hs₀).1
      refine ⟨p, q, hpq, hs₀_eq, ?_⟩
      dsimp only [emit]
      rw [if_neg hNotSub, hs₀_eq, Finset.image_insert, Finset.image_singleton]
    · intro s₀ _ hSub
      rcases hSub with ⟨u, huX, y, hyX, hau, hby, hs₀_eq⟩
      have hSub' : Sub s₀ := ⟨u, huX, y, hyX, hau, hby, hs₀_eq⟩
      obtain ⟨hsdiff, hinter⟩ := hSplitPairX0 huX hyX
      refine ⟨y, u, fun h => hyX (h ▸ huX), hs₀_eq.trans (Finset.pair_comm u y), ?_⟩
      dsimp only [emit]
      rw [if_pos hSub', hs₀_eq, hsdiff, hinter, Finset.image_singleton, Finset.image_singleton]
      rfl

  
  let tetLA (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Fin K'.n) :=
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let tetLB (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Fin K'.n) :=
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))

  have hPairLA : ∀ t, (tetLA t).Pairwise (· < ·) :=
    fun _ => List.Pairwise.filter _ (List.pairwise_lt_finRange K'.n)
  have hPairLB : ∀ t, (tetLB t).Pairwise (· < ·) :=
    fun _ => List.Pairwise.filter _ (List.pairwise_lt_finRange K'.n)
  have hNodupLA : ∀ t, (tetLA t).Nodup :=
    fun _ => List.Nodup.filter _ (List.nodup_finRange K'.n)
  have hNodupLB : ∀ t, (tetLB t).Nodup :=
    fun _ => List.Nodup.filter _ (List.nodup_finRange K'.n)
  have hMemLA : ∀ t v, v ∈ tetLA t ↔ v ∈ tetFinset t ∧ v ∈ X₀ := by
    intro t v; simp [tetLA, List.mem_finRange]
  have hMemLB : ∀ t v, v ∈ tetLB t ↔ v ∈ tetFinset t ∧ v ∉ X₀ := by
    intro t v; simp [tetLB, List.mem_finRange]

  have hLenLALB : ∀ t ∈ K'.tets, (tetLA t).length + (tetLB t).length = 4 := by
    intro t ht
    have htoA : (tetLA t).toFinset = (tetFinset t).filter (· ∈ X₀) := by
      ext v; simp [hMemLA]
    have htoB : (tetLB t).toFinset = (tetFinset t).filter (· ∉ X₀) := by
      ext v; simp [hMemLB]
    rw [← List.toFinset_card_of_nodup (hNodupLA t), ← List.toFinset_card_of_nodup (hNodupLB t),
        htoA, htoB, Finset.card_filter_add_card_filter_not, hCardTet t ht]

  have hSort1 : ∀ {L : List (Fin K'.n)} {x₀ : Fin K'.n},
      L.Pairwise (· < ·) → (∀ v, v ∈ L ↔ v = x₀) → L = [x₀] := by
    intro L x₀ hP hM
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _⟩⟩
    · exact absurd ((hM x₀).mpr rfl) (by simp)
    · rw [(hM u₀).mp List.mem_cons_self]
    · exfalso
      have hlt : u₀ < u₁ := (List.pairwise_cons.mp hP).1 u₁ List.mem_cons_self
      rw [(hM u₀).mp List.mem_cons_self,
          (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)] at hlt
      exact lt_irrefl x₀ hlt

  have hSort2 : ∀ {L : List (Fin K'.n)} {x₀ x₁ : Fin K'.n},
      L.Pairwise (· < ·) → x₀ < x₁ →
      (∀ v, v ∈ L ↔ v = x₀ ∨ v = x₁) → L = [x₀, x₁] := by
    intro L x₀ x₁ hP hx01 hM
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _⟩⟩⟩
    · exact absurd ((hM x₀).mpr (Or.inl rfl)) (by simp)
    · exfalso
      have h0 : x₀ ∈ [u₀] := (hM x₀).mpr (Or.inl rfl)
      have h1 : x₁ ∈ [u₀] := (hM x₁).mpr (Or.inr rfl)
      simp only [List.mem_singleton] at h0 h1
      rw [h0, ← h1] at hx01
      exact lt_irrefl _ hx01
    · have hu01 : u₀ < u₁ := (List.pairwise_cons.mp hP).1 u₁ List.mem_cons_self
      have hm0 : u₀ = x₀ ∨ u₀ = x₁ := (hM u₀).mp List.mem_cons_self
      have hm1 : u₁ = x₀ ∨ u₁ = x₁ := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hu01 hm0 hm1
      rw [show u₀ = x₀ from Fin.ext (by omega), show u₁ = x₁ from Fin.ext (by omega)]
    · exfalso
      obtain ⟨h0rest, hP1⟩ := List.pairwise_cons.mp hP
      have hu01 : u₀ < u₁ := h0rest u₁ List.mem_cons_self
      have hu12 : u₁ < u₂ := (List.pairwise_cons.mp hP1).1 u₂ List.mem_cons_self
      have hm0 : u₀ = x₀ ∨ u₀ = x₁ := (hM u₀).mp List.mem_cons_self
      have hm1 : u₁ = x₀ ∨ u₁ = x₁ := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm2 : u₂ = x₀ ∨ u₂ = x₁ :=
        (hM u₂).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hu01 hu12 hm0 hm1 hm2
      omega

  have hSort3 : ∀ {L : List (Fin K'.n)} {x₀ x₁ x₂ : Fin K'.n},
      L.Pairwise (· < ·) → x₀ < x₁ → x₁ < x₂ →
      (∀ v, v ∈ L ↔ v = x₀ ∨ v = x₁ ∨ v = x₂) → L = [x₀, x₁, x₂] := by
    intro L x₀ x₁ x₂ hP hx01 hx12 hM
    rcases L with _ | ⟨u₀, _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, _⟩⟩⟩⟩
    · exact absurd ((hM x₀).mpr (Or.inl rfl)) (by simp)
    · exfalso
      have h0 : x₀ ∈ [u₀] := (hM x₀).mpr (Or.inl rfl)
      have h1 : x₁ ∈ [u₀] := (hM x₁).mpr (Or.inr (Or.inl rfl))
      simp only [List.mem_singleton] at h0 h1
      rw [h0, ← h1] at hx01
      exact lt_irrefl _ hx01
    · exfalso
      have h0 : x₀ ∈ [u₀, u₁] := (hM x₀).mpr (Or.inl rfl)
      have h1 : x₁ ∈ [u₀, u₁] := (hM x₁).mpr (Or.inr (Or.inl rfl))
      have h2 : x₂ ∈ [u₀, u₁] := (hM x₂).mpr (Or.inr (Or.inr rfl))
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.lt_def, Fin.ext_iff] at h0 h1 h2 hx01 hx12
      omega
    · obtain ⟨h0rest, hP1⟩ := List.pairwise_cons.mp hP
      have hu01 : u₀ < u₁ := h0rest u₁ List.mem_cons_self
      have hu12 : u₁ < u₂ := (List.pairwise_cons.mp hP1).1 u₂ List.mem_cons_self
      have hm0 := (hM u₀).mp List.mem_cons_self
      have hm1 := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm2 := (hM u₂).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hx12 hu01 hu12 hm0 hm1 hm2
      rw [show u₀ = x₀ from Fin.ext (by omega), show u₁ = x₁ from Fin.ext (by omega),
          show u₂ = x₂ from Fin.ext (by omega)]
    · exfalso
      obtain ⟨h0rest, hP1⟩ := List.pairwise_cons.mp hP
      obtain ⟨h1rest, hP2⟩ := List.pairwise_cons.mp hP1
      have hu01 : u₀ < u₁ := h0rest u₁ List.mem_cons_self
      have hu12 : u₁ < u₂ := h1rest u₂ List.mem_cons_self
      have hu23 : u₂ < u₃ := (List.pairwise_cons.mp hP2).1 u₃ List.mem_cons_self
      have hm0 := (hM u₀).mp List.mem_cons_self
      have hm1 := (hM u₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      have hm2 := (hM u₂).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hm3 := (hM u₃).mp (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      simp only [Fin.lt_def, Fin.ext_iff] at hx01 hx12 hu01 hu12 hu23 hm0 hm1 hm2 hm3
      omega

  let rawEmitSets (L_A L_B : List (Fin K'.n)) : List (Finset (Fin nV)) :=
    match L_A, L_B with
    | [a₀, a₁, a₂, a₃], [] =>
        [{mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃}}]
    | [a₀], [b₀, b₁, b₂] =>
        [{mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}}]
    | [a₀, a₁, a₂], [b₀] =>
        [{mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}},
         {mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}},
         {mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀}}]
    | [a₀, a₁], [b₀, b₁] =>
        [{mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}},
         {mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}},
         {mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁}}]
    | _, _ => []

  let emitSets (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Finset (Fin nV)) :=
    (truncNhdTetEmit m K' f' t).map tetFinset

  have hEmitSetsEq : ∀ t, emitSets t = rawEmitSets (tetLA t) (tetLB t) := by
    intro t
    dsimp only [emitSets, truncNhdTetEmit, tetLA, tetLB, rawEmitSets, X₀, mk]
    rw [List.map_map]
    have hcomp : (tetFinset ∘ truncNhdOrientTet (truncNhdPos m K' f')) = tetFinset :=
      funext (hOrientFinset _)
    rw [hcomp]
    rcases (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ truncNhdX0 m K' f')) with
      _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
    rcases (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ truncNhdX0 m K' f')) with
      _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
    rfl

  let tetLk (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) : List (Finset (Fin nV)) :=
    ((emitSets t).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e)

  have hLkEdgesFlatMap : lkEdges = K'.tets.flatMap tetLk := by
    have hloc : ∀ (L : List (Fin nV × Fin nV × Fin nV × Fin nV)),
        (L.filter (fun q => decide (e ⊆ tetFinset q))).map (fun q => tetFinset q \ e) =
          ((L.map tetFinset).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e) := by
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        cases h : decide (e ⊆ tetFinset hd) <;> simp [h, ih]
    dsimp only [lkEdges, truncNhdTets, tetLk, emitSets]
    rw [List.filter_flatMap, List.map_flatMap]
    exact List.flatMap_congr (fun t _ => hloc _)

  
  have hEmitSuppSub : ∀ {t} (_ht : t ∈ K'.tets), ∀ S ∈ emitSets t, ∀ z ∈ S,
      vSupp z ⊆ tetFinset t := by
    intro t ht S hS z hz
    rw [hEmitSetsEq t] at hS
    have hSingSub : ∀ {x : Fin K'.n}, x ∈ tetLA t → vSupp (mk {x}) ⊆ tetFinset t := by
      intro x hx
      obtain ⟨hxt, hxX⟩ := (hMemLA t x).mp hx
      rw [hSuppMk (hSingVF hxX)]
      intro w hw; rw [Finset.mem_singleton.mp hw]; exact hxt
    have hPairSub : ∀ {x y : Fin K'.n}, x ∈ tetLA t → y ∈ tetLB t →
        vSupp (mk {x, y}) ⊆ tetFinset t := by
      intro x y hx hy
      obtain ⟨hxt, hxX⟩ := (hMemLA t x).mp hx
      obtain ⟨hyt, hyX⟩ := (hMemLB t y).mp hy
      rw [hSuppMk (hPairVF ht hxt hxX hyt hyX)]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl; exact hxt; exact hyt
    rcases hLA : tetLA t with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
    rcases hLB : tetLB t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
    rw [hLA, hLB] at hS <;>
    dsimp only [rawEmitSets] at hS <;>
    try exact False.elim (List.not_mem_nil hS)
    · simp only [List.mem_singleton] at hS; subst hS
      have ha0 : a₀ ∈ tetLA t := by rw [hLA]; simp
      have hb0 : b₀ ∈ tetLB t := by rw [hLB]; simp
      have hb1 : b₁ ∈ tetLB t := by rw [hLB]; simp
      have hb2 : b₂ ∈ tetLB t := by rw [hLB]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hSingSub ha0
      · exact hPairSub ha0 hb0
      · exact hPairSub ha0 hb1
      · exact hPairSub ha0 hb2
    · have ha0 : a₀ ∈ tetLA t := by rw [hLA]; simp
      have ha1 : a₁ ∈ tetLA t := by rw [hLA]; simp
      have hb0 : b₀ ∈ tetLB t := by rw [hLB]; simp
      have hb1 : b₁ ∈ tetLB t := by rw [hLB]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hz;
       rcases hz with rfl | rfl | rfl | rfl)
      · exact hSingSub ha0
      · exact hPairSub ha0 hb0
      · exact hPairSub ha0 hb1
      · exact hPairSub ha1 hb1
      · exact hSingSub ha0
      · exact hPairSub ha0 hb0
      · exact hPairSub ha1 hb0
      · exact hPairSub ha1 hb1
      · exact hSingSub ha0
      · exact hSingSub ha1
      · exact hPairSub ha1 hb0
      · exact hPairSub ha1 hb1
    · have ha0 : a₀ ∈ tetLA t := by rw [hLA]; simp
      have ha1 : a₁ ∈ tetLA t := by rw [hLA]; simp
      have ha2 : a₂ ∈ tetLA t := by rw [hLA]; simp
      have hb0 : b₀ ∈ tetLB t := by rw [hLB]; simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hz;
       rcases hz with rfl | rfl | rfl | rfl)
      · exact hSingSub ha0
      · exact hSingSub ha1
      · exact hSingSub ha2
      · exact hPairSub ha2 hb0
      · exact hSingSub ha0
      · exact hSingSub ha1
      · exact hPairSub ha1 hb0
      · exact hPairSub ha2 hb0
      · exact hSingSub ha0
      · exact hPairSub ha0 hb0
      · exact hPairSub ha1 hb0
      · exact hPairSub ha2 hb0
    · simp only [List.mem_singleton] at hS; subst hS
      have ha0 : a₀ ∈ tetLA t := by rw [hLA]; simp
      have ha1 : a₁ ∈ tetLA t := by rw [hLA]; simp
      have ha2 : a₂ ∈ tetLA t := by rw [hLA]; simp
      have ha3 : a₃ ∈ tetLA t := by rw [hLA]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hSingSub ha0
      · exact hSingSub ha1
      · exact hSingSub ha2
      · exact hSingSub ha3

  have h_s3_noninc : ∀ {t}, t ∈ K'.tets → ¬ (e₀ ⊆ tetFinset t) → tetLk t = [] := by
    intro t ht hnot
    dsimp only [tetLk]
    rw [hFilterFalse]
    · rfl
    · intro S hS
      rw [decide_eq_false_iff_not]
      intro heS
      apply hnot
      have hm_in : mk {a, b} ∈ S := heS (by simp [e])
      have hsub := hEmitSuppSub ht S hS (mk {a, b}) hm_in
      rwa [hSuppMk hab] at hsub

  have h_s3_13 : ∀ {t}, t ∈ K'.tets → e₀ ⊆ tetFinset t →
      Disjoint (tetFinset t \ e₀) X₀ →
      tetLk t = [(tetFinset t \ e₀).image ι] := by
    intro t ht he₀_sub hDisj
    let s₀ := tetFinset t \ e₀
    have hsum := Finset.card_sdiff_add_card_eq_card he₀_sub
    rw [hCardTet t ht, he₀_card] at hsum
    have hs₀_card : s₀.card = 2 := by change (tetFinset t \ e₀).card = 2; omega
    obtain ⟨y₁, y₂, _, hs₀_eq⟩ := Finset.card_eq_two.mp hs₀_card
    have hy₁_s₀ : y₁ ∈ s₀ := by rw [hs₀_eq]; simp
    have hy₂_s₀ : y₂ ∈ s₀ := by rw [hs₀_eq]; simp
    have hy₁_tet : y₁ ∈ tetFinset t := (Finset.mem_sdiff.mp hy₁_s₀).1
    have hy₂_tet : y₂ ∈ tetFinset t := (Finset.mem_sdiff.mp hy₂_s₀).1
    have hy₁b : y₁ ≠ b := fun h => (Finset.mem_sdiff.mp hy₁_s₀).2 (by rw [h]; simp [e₀])
    have hy₂b : y₂ ≠ b := fun h => (Finset.mem_sdiff.mp hy₂_s₀).2 (by rw [h]; simp [e₀])
    have hy₁X : y₁ ∉ X₀ := Finset.disjoint_left.mp hDisj hy₁_s₀
    have hy₂X : y₂ ∉ X₀ := Finset.disjoint_left.mp hDisj hy₂_s₀
    have ha_tet : a ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hb_tet : b ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hTetEq : tetFinset t = {y₁, y₂} ∪ {a, b} := by
      rw [← hs₀_eq]; exact (Finset.sdiff_union_of_subset he₀_sub).symm
    have hLA_eq : tetLA t = [a] := by
      refine hSort1 (hPairLA t) (fun v => ?_)
      rw [hMemLA, hTetEq]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
        · exact absurd hvX hy₁X
        · exact absurd hvX hy₂X
        · rfl
        · exact absurd hvX hb
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), ha⟩
    have hLen := hLenLALB t ht
    rw [hLA_eq] at hLen
    rcases hLB_eq : tetLB t with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, restB⟩⟩⟩
    · rw [hLB_eq] at hLen; simp at hLen
    · rw [hLB_eq] at hLen; simp at hLen
    · rw [hLB_eq] at hLen; simp at hLen
    · cases restB with
      | cons _ _ => rw [hLB_eq] at hLen; simp at hLen; omega
      | nil =>
        have hLB_finset : ({b₀, b₁, b₂} : Finset (Fin K'.n)) = {b, y₁, y₂} := by
          have hto : ([b₀, b₁, b₂] : List (Fin K'.n)).toFinset = {b₀, b₁, b₂} := by simp
          rw [← hto, ← hLB_eq]
          ext v
          rw [List.mem_toFinset, hMemLB, hTetEq]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd ha hvX
            · exact Or.inl rfl
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), hb⟩
            · exact ⟨Or.inl (Or.inl rfl), hy₁X⟩
            · exact ⟨Or.inl (Or.inr rfl), hy₂X⟩
        have hS_eq : ({mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a, b₂}} : Finset (Fin nV)) =
            {mk {a}, mk {a, b}, mk {a, y₁}, mk {a, y₂}} := by
          have hcongr := congrArg
            (fun B : Finset (Fin K'.n) => insert (mk {a}) (B.image (fun z => mk {a, z})))
            hLB_finset
          simpa only [Finset.image_insert, Finset.image_singleton] using hcongr
        have hvf1 := hPairVF ht ha_tet ha hy₁_tet hy₁X
        have hvf2 := hPairVF ht ha_tet ha hy₂_tet hy₂X
        have hsd := hSubDiff01
          (u := mk {a}) (v := mk {a, b}) (w₁ := mk {a, y₁}) (w₂ := mk {a, y₂})
          (hSingNePair ha ha hy₁X hvf1).symm
          (fun h => hy₁b ((hPairEq ha hy₁X hvf1 ha hb hab).mp h).2)
          (hSingNePair ha ha hy₂X hvf2).symm
          (fun h => hy₂b ((hPairEq ha hy₂X hvf2 ha hb hab).mp h).2)
        dsimp only [tetLk]
        rw [hEmitSetsEq t, hLA_eq, hLB_eq]
        dsimp only [rawEmitSets]
        rw [hS_eq, hEval1_1 hsd]
        have hi1 : ι y₁ = mk {a, y₁} := by simp [ι, hy₁X]
        have hi2 : ι y₂ = mk {a, y₂} := by simp [ι, hy₂X]
        change [{mk {a, y₁}, mk {a, y₂}}] = [s₀.image ι]
        rw [hs₀_eq, Finset.image_insert, Finset.image_singleton, hi1, hi2]

  have h_s3_31 : ∀ {t}, t ∈ K'.tets → e₀ ⊆ tetFinset t →
      (tetFinset t \ e₀) ⊆ X₀ →
      tetLk t = [(tetFinset t \ e₀).image ι] := by
    intro t ht he₀_sub hSubX
    let s₀ := tetFinset t \ e₀
    have hsum := Finset.card_sdiff_add_card_eq_card he₀_sub
    rw [hCardTet t ht, he₀_card] at hsum
    have hs₀_card : s₀.card = 2 := by change (tetFinset t \ e₀).card = 2; omega
    obtain ⟨p₀, q₀, hpq₀, hs₀_pq⟩ := Finset.card_eq_two.mp hs₀_card
    have hOrdPair : ∃ x₁ x₂ : Fin K'.n, x₁ < x₂ ∧ s₀ = {x₁, x₂} := by
      rcases lt_trichotomy p₀ q₀ with hlt | heq | hgt
      · exact ⟨p₀, q₀, hlt, hs₀_pq⟩
      · exact absurd heq hpq₀
      · exact ⟨q₀, p₀, hgt, hs₀_pq.trans (Finset.pair_comm p₀ q₀)⟩
    obtain ⟨x₁, x₂, hx12, hs₀_eq⟩ := hOrdPair
    have hx₁_s₀ : x₁ ∈ s₀ := by rw [hs₀_eq]; simp
    have hx₂_s₀ : x₂ ∈ s₀ := by rw [hs₀_eq]; simp
    have hx₁_tet : x₁ ∈ tetFinset t := (Finset.mem_sdiff.mp hx₁_s₀).1
    have hx₂_tet : x₂ ∈ tetFinset t := (Finset.mem_sdiff.mp hx₂_s₀).1
    have hx₁a : x₁ ≠ a := fun h => (Finset.mem_sdiff.mp hx₁_s₀).2 (by rw [h]; simp [e₀])
    have hx₂a : x₂ ≠ a := fun h => (Finset.mem_sdiff.mp hx₂_s₀).2 (by rw [h]; simp [e₀])
    have hx₁X : x₁ ∈ X₀ := hSubX hx₁_s₀
    have hx₂X : x₂ ∈ X₀ := hSubX hx₂_s₀
    have ha_tet : a ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hb_tet : b ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hTetEq : tetFinset t = {x₁, x₂} ∪ {a, b} := by
      rw [← hs₀_eq]; exact (Finset.sdiff_union_of_subset he₀_sub).symm
    have hLB_eq : tetLB t = [b] := by
      refine hSort1 (hPairLB t) (fun v => ?_)
      rw [hMemLB, hTetEq]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
        · exact absurd hx₁X hvX
        · exact absurd hx₂X hvX
        · exact absurd ha hvX
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hb⟩
    have hLAMem : ∀ v, v ∈ tetLA t ↔ v = a ∨ v = x₁ ∨ v = x₂ := by
      intro v
      rw [hMemLA, hTetEq]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact absurd hvX hb
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), ha⟩
        · exact ⟨Or.inl (Or.inl rfl), hx₁X⟩
        · exact ⟨Or.inl (Or.inr rfl), hx₂X⟩
    have hvf1 := hPairVF ht hx₁_tet hx₁X hb_tet hb
    have hvf2 := hPairVF ht hx₂_tet hx₂X hb_tet hb
    change tetLk t = [s₀.image ι]
    rw [hs₀_eq, Finset.image_insert, Finset.image_singleton]
    rcases lt_trichotomy a x₁ with hax1 | rfl | hx1a_lt
    · 
      have hax2 : a < x₂ := lt_trans hax1 hx12
      have hLA_eq : tetLA t = [a, x₁, x₂] := hSort3 (hPairLA t) hax1 hx12 hLAMem
      have hi1 : ι x₁ = mk {x₁, b} := by simp [ι, hx₁X, not_lt.mpr (le_of_lt hax1)]
      have hi2 : ι x₂ = mk {x₂, b} := by simp [ι, hx₂X, not_lt.mpr (le_of_lt hax2)]
      rw [hi1, hi2]
      dsimp only [tetLk]
      rw [hEmitSetsEq t, hLA_eq, hLB_eq]
      dsimp only [rawEmitSets]
      exact hEval3_001
        (hNotSubRight
          (hSingNePair ha ha hb hab).symm
          (hSingNePair hx₁X ha hb hab).symm
          (hSingNePair hx₂X ha hb hab).symm
          (fun h => hx₂a.symm ((hPairEq ha hb hab hx₂X hb hvf2).mp h).1))
        (hNotSubRight
          (hSingNePair ha ha hb hab).symm
          (hSingNePair hx₁X ha hb hab).symm
          (fun h => hx₁a.symm ((hPairEq ha hb hab hx₁X hb hvf1).mp h).1)
          (fun h => hx₂a.symm ((hPairEq ha hb hab hx₂X hb hvf2).mp h).1))
        (hSubDiff01
          (hSingNePair ha hx₁X hb hvf1).symm
          (fun h => hx₁a ((hPairEq hx₁X hb hvf1 ha hb hab).mp h).1)
          (hSingNePair ha hx₂X hb hvf2).symm
          (fun h => hx₂a ((hPairEq hx₂X hb hvf2 ha hb hab).mp h).1))
    · exact absurd rfl hx₁a
    · rcases lt_trichotomy a x₂ with hax2 | rfl | hx2a_lt
      · 
        have hLA_eq : tetLA t = [x₁, a, x₂] := hSort3 (hPairLA t) hx1a_lt hax2
          (fun v => (hLAMem v).trans ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
            by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩)
        have hi1 : ι x₁ = mk {x₁} := by simp [ι, hx₁X, hx1a_lt]
        have hi2 : ι x₂ = mk {x₂, b} := by simp [ι, hx₂X, not_lt.mpr (le_of_lt hax2)]
        rw [hi1, hi2]
        dsimp only [tetLk]
        rw [hEmitSetsEq t, hLA_eq, hLB_eq]
        dsimp only [rawEmitSets]
        exact hEval3_010
          (hNotSubRight
            (hSingNePair hx₁X ha hb hab).symm
            (hSingNePair ha ha hb hab).symm
            (hSingNePair hx₂X ha hb hab).symm
            (fun h => hx₂a.symm ((hPairEq ha hb hab hx₂X hb hvf2).mp h).1))
          (hSubDiff12
            (fun h => hx₁a ((hSingEq hx₁X ha).mp h))
            (hSingNePair hx₁X ha hb hab)
            (hSingNePair ha hx₂X hb hvf2).symm
            (fun h => hx₂a ((hPairEq hx₂X hb hvf2 ha hb hab).mp h).1))
          (hNotSubLeft
            (fun h => hx₁a.symm ((hSingEq ha hx₁X).mp h))
            (hSingNePair ha hx₁X hb hvf1)
            (hSingNePair ha ha hb hab)
            (hSingNePair ha hx₂X hb hvf2))
      · exact absurd rfl hx₂a
      · 
        have hLA_eq : tetLA t = [x₁, x₂, a] := hSort3 (hPairLA t) hx12 hx2a_lt
          (fun v => (hLAMem v).trans ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl),
            by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl⟩)
        have hi1 : ι x₁ = mk {x₁} := by simp [ι, hx₁X, hx1a_lt]
        have hi2 : ι x₂ = mk {x₂} := by simp [ι, hx₂X, hx2a_lt]
        rw [hi1, hi2]
        dsimp only [tetLk]
        rw [hEmitSetsEq t, hLA_eq, hLB_eq]
        dsimp only [rawEmitSets]
        exact hEval3_100
          (hSubDiff23
            (fun h => hx₁a ((hSingEq hx₁X ha).mp h))
            (hSingNePair hx₁X ha hb hab)
            (fun h => hx₂a ((hSingEq hx₂X ha).mp h))
            (hSingNePair hx₂X ha hb hab))
          (hNotSubLeft
            (fun h => hx₁a.symm ((hSingEq ha hx₁X).mp h))
            (fun h => hx₂a.symm ((hSingEq ha hx₂X).mp h))
            (hSingNePair ha hx₂X hb hvf2)
            (hSingNePair ha ha hb hab))
          (hNotSubLeft
            (fun h => hx₁a.symm ((hSingEq ha hx₁X).mp h))
            (hSingNePair ha hx₁X hb hvf1)
            (hSingNePair ha hx₂X hb hvf2)
            (hSingNePair ha ha hb hab))

  
  have h_s4 : ∀ {t}, t ∈ K'.tets → e₀ ⊆ tetFinset t →
      ∀ {u y : Fin K'.n}, u ∈ X₀ → y ∉ X₀ → tetFinset t \ e₀ = {u, y} →
      tetLk t = @ite _ (a < u ∧ b < y) (Classical.propDecidable _)
        [{ι y, mk {u, y}}, {ι u, mk {u, y}}] [{ι u, ι y}] := by
    intro t ht he₀_sub u y huX hyX hs₀_eq
    have hu_s₀ : u ∈ tetFinset t \ e₀ := by rw [hs₀_eq]; simp
    have hy_s₀ : y ∈ tetFinset t \ e₀ := by rw [hs₀_eq]; simp
    have hu_tet : u ∈ tetFinset t := (Finset.mem_sdiff.mp hu_s₀).1
    have hy_tet : y ∈ tetFinset t := (Finset.mem_sdiff.mp hy_s₀).1
    have hua : u ≠ a := fun h => (Finset.mem_sdiff.mp hu_s₀).2 (by rw [h]; simp [e₀])
    have hyb : y ≠ b := fun h => (Finset.mem_sdiff.mp hy_s₀).2 (by rw [h]; simp [e₀])
    have ha_tet : a ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hb_tet : b ∈ tetFinset t := he₀_sub (by simp [e₀])
    have hTetEq : tetFinset t = {u, y} ∪ {a, b} := by
      rw [← hs₀_eq]; exact (Finset.sdiff_union_of_subset he₀_sub).symm
    have hLAMem : ∀ v, v ∈ tetLA t ↔ v = a ∨ v = u := by
      intro v
      rw [hMemLA, hTetEq]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
        · exact Or.inr rfl
        · exact absurd hvX hyX
        · exact Or.inl rfl
        · exact absurd hvX hb
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), ha⟩
        · exact ⟨Or.inl (Or.inl rfl), huX⟩
    have hLBMem : ∀ v, v ∈ tetLB t ↔ v = b ∨ v = y := by
      intro v
      rw [hMemLB, hTetEq]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
        · exact absurd huX hvX
        · exact Or.inr rfl
        · exact absurd ha hvX
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr rfl), hb⟩
        · exact ⟨Or.inl (Or.inr rfl), hyX⟩
    have hvf_ay := hPairVF ht ha_tet ha hy_tet hyX
    have hvf_ub := hPairVF ht hu_tet huX hb_tet hb
    have hvf_uy := hPairVF ht hu_tet huX hy_tet hyX
    have hiy : ι y = mk {a, y} := by simp [ι, hyX]
    rcases lt_trichotomy u a with hua_lt | rfl | hau_lt
    · 
      have hLA_eq : tetLA t = [u, a] := hSort2 (hPairLA t) hua_lt
        (fun v => (hLAMem v).trans or_comm)
      have hiu : ι u = mk {u} := by simp [ι, huX, hua_lt]
      rcases lt_trichotomy y b with hyb_lt | rfl | hby_lt
      · 
        have hNotQ : ¬ (a < u ∧ b < y) := fun h => not_lt_of_gt hua_lt h.1
        rw [if_neg hNotQ, hiu, hiy]
        have hLB_eq : tetLB t = [y, b] := hSort2 (hPairLB t) hyb_lt
          (fun v => (hLBMem v).trans or_comm)
        dsimp only [tetLk]
        rw [hEmitSetsEq t, hLA_eq, hLB_eq]
        dsimp only [rawEmitSets]
        exact hEval3_001
          (hNotSubLeft
            (fun h => hua.symm ((hSingEq ha huX).mp h))
            (hSingNePair ha huX hyX hvf_uy)
            (hSingNePair ha huX hb hvf_ub)
            (hSingNePair ha ha hb hab))
          (hNotSubLeft
            (fun h => hua.symm ((hSingEq ha huX).mp h))
            (hSingNePair ha huX hyX hvf_uy)
            (hSingNePair ha ha hyX hvf_ay)
            (hSingNePair ha ha hb hab))
          (hSubDiff13
            (fun h => hua ((hSingEq huX ha).mp h))
            (hSingNePair huX ha hb hab)
            (hSingNePair ha ha hyX hvf_ay).symm
            (fun h => hyb ((hPairEq ha hyX hvf_ay ha hb hab).mp h).2))
      · exact absurd rfl hyb
      · 
        have hNotQ : ¬ (a < u ∧ b < y) := fun h => not_lt_of_gt hua_lt h.1
        rw [if_neg hNotQ, hiu, hiy]
        have hLB_eq : tetLB t = [b, y] := hSort2 (hPairLB t) hby_lt hLBMem
        dsimp only [tetLk]
        rw [hEmitSetsEq t, hLA_eq, hLB_eq]
        dsimp only [rawEmitSets]
        exact hEval3_001
          (hNotSubLeft
            (fun h => hua.symm ((hSingEq ha huX).mp h))
            (hSingNePair ha huX hb hvf_ub)
            (hSingNePair ha huX hyX hvf_uy)
            (hSingNePair ha ha hyX hvf_ay))
          (hNotSubLeft
            (fun h => hua.symm ((hSingEq ha huX).mp h))
            (hSingNePair ha huX hb hvf_ub)
            (hSingNePair ha ha hb hab)
            (hSingNePair ha ha hyX hvf_ay))
          (hSubDiff12
            (fun h => hua ((hSingEq huX ha).mp h))
            (hSingNePair huX ha hb hab)
            (hSingNePair ha ha hyX hvf_ay).symm
            (fun h => hyb ((hPairEq ha hyX hvf_ay ha hb hab).mp h).2))
    · exact absurd rfl hua
    · 
      have hLA_eq : tetLA t = [a, u] := hSort2 (hPairLA t) hau_lt hLAMem
      have hiu : ι u = mk {u, b} := by simp [ι, huX, not_lt.mpr (le_of_lt hau_lt)]
      rcases lt_trichotomy y b with hyb_lt | rfl | hby_lt
      · 
        have hNotQ : ¬ (a < u ∧ b < y) := fun h => not_lt_of_gt hyb_lt h.2
        rw [if_neg hNotQ, hiu, hiy, Finset.pair_comm (mk {u, b}) (mk {a, y})]
        have hLB_eq : tetLB t = [y, b] := hSort2 (hPairLB t) hyb_lt
          (fun v => (hLBMem v).trans or_comm)
        dsimp only [tetLk]
        rw [hEmitSetsEq t, hLA_eq, hLB_eq]
        dsimp only [rawEmitSets]
        exact hEval3_100
          (hSubDiff02
            (hSingNePair ha ha hyX hvf_ay).symm
            (fun h => hyb ((hPairEq ha hyX hvf_ay ha hb hab).mp h).2)
            (hSingNePair ha huX hb hvf_ub).symm
            (fun h => hua ((hPairEq huX hb hvf_ub ha hb hab).mp h).1))
          (hNotSubRight
            (hSingNePair ha ha hb hab).symm
            (fun h => hyb.symm ((hPairEq ha hb hab ha hyX hvf_ay).mp h).2)
            (fun h => hua.symm ((hPairEq ha hb hab huX hyX hvf_uy).mp h).1)
            (fun h => hua.symm ((hPairEq ha hb hab huX hb hvf_ub).mp h).1))
          (hNotSubRight
            (hSingNePair ha ha hb hab).symm
            (hSingNePair huX ha hb hab).symm
            (fun h => hua.symm ((hPairEq ha hb hab huX hyX hvf_uy).mp h).1)
            (fun h => hua.symm ((hPairEq ha hb hab huX hb hvf_ub).mp h).1))
      · exact absurd rfl hyb
      · 
        have hQ : a < u ∧ b < y := ⟨hau_lt, hby_lt⟩
        rw [if_pos hQ, hiu, hiy]
        have hLB_eq : tetLB t = [b, y] := hSort2 (hPairLB t) hby_lt hLBMem
        dsimp only [tetLk]
        rw [hEmitSetsEq t, hLA_eq, hLB_eq]
        dsimp only [rawEmitSets]
        exact hEval3_110
          (hSubDiff01
            (hSingNePair ha ha hyX hvf_ay).symm
            (fun h => hyb ((hPairEq ha hyX hvf_ay ha hb hab).mp h).2)
            (hSingNePair ha huX hyX hvf_uy).symm
            (fun h => hua ((hPairEq huX hyX hvf_uy ha hb hab).mp h).1))
          (hSubDiff01
            (hSingNePair ha huX hb hvf_ub).symm
            (fun h => hua ((hPairEq huX hb hvf_ub ha hb hab).mp h).1)
            (hSingNePair ha huX hyX hvf_uy).symm
            (fun h => hua ((hPairEq huX hyX hvf_uy ha hb hab).mp h).1))
          (hNotSubRight
            (hSingNePair ha ha hb hab).symm
            (hSingNePair huX ha hb hab).symm
            (fun h => hua.symm ((hPairEq ha hb hab huX hb hvf_ub).mp h).1)
            (fun h => hua.symm ((hPairEq ha hb hab huX hyX hvf_uy).mp h).1))

  
  have hEmitMixed : ∀ {u y : Fin K'.n}, u ∈ X₀ → y ∉ X₀ →
      emit {u, y} = @ite _ (a < u ∧ b < y) (Classical.propDecidable _)
        [{ι y, mk {u, y}}, {ι u, mk {u, y}}] [{ι u, ι y}] := by
    intro u y huX hyX
    have hSubIff : Sub {u, y} ↔ a < u ∧ b < y := by
      constructor
      · rintro ⟨u', hu'X, y', hy'X, hau', hby', hEq⟩
        have hu'_mem : u' ∈ ({u, y} : Finset (Fin K'.n)) := by rw [hEq]; simp
        have hy'_mem : y' ∈ ({u, y} : Finset (Fin K'.n)) := by rw [hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_mem hy'_mem
        have hu_eq : u' = u := by
          rcases hu'_mem with rfl | rfl; rfl; exact absurd hu'X hyX
        have hy_eq : y' = y := by
          rcases hy'_mem with rfl | rfl; exact absurd huX hy'X; rfl
        exact ⟨hu_eq ▸ hau', hy_eq ▸ hby'⟩
      · rintro ⟨hau, hby⟩
        exact ⟨u, huX, y, hyX, hau, hby, rfl⟩
    obtain ⟨hsdiff, hinter⟩ := hSplitPairX0 huX hyX
    by_cases hQ : a < u ∧ b < y
    · dsimp only [emit]
      rw [if_pos (hSubIff.mpr hQ), if_pos hQ, hsdiff, hinter,
          Finset.image_singleton, Finset.image_singleton]
      rfl
    · dsimp only [emit]
      rw [if_neg (fun h => hQ (hSubIff.mp h)), if_neg hQ,
          Finset.image_insert, Finset.image_singleton]

  refine ⟨ι, Sub, emit, ?_, h_s2.1, h_s2.2.1, h_s2.2.2.1, h_s2.2.2.2.1, h_s2.2.2.2.2⟩
  change lkEdges = lkEdges₀.flatMap emit
  rw [hLkEdgesFlatMap]
  dsimp only [lkEdges₀]
  rw [hFlatMapFilterMap]
  refine List.flatMap_congr (fun t ht => ?_)
  by_cases he₀_sub : e₀ ⊆ tetFinset t
  · rw [decide_eq_true he₀_sub, if_pos rfl]
    let s₀ := tetFinset t \ e₀
    have hsum := Finset.card_sdiff_add_card_eq_card he₀_sub
    rw [hCardTet t ht, he₀_card] at hsum
    have hs₀_card : s₀.card = 2 := by change (tetFinset t \ e₀).card = 2; omega
    obtain ⟨p, q, _, hs₀_eq⟩ := Finset.card_eq_two.mp hs₀_card
    by_cases hp : p ∈ X₀ <;> by_cases hq : q ∈ X₀
    · 
      have hs₀_subX : s₀ ⊆ X₀ := by
        rw [hs₀_eq]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hp; exact hq
      have hNotSub : ¬ Sub s₀ := by
        rintro ⟨_, _, y, hyX, _, _, hEq⟩
        exact hyX (hs₀_subX (by rw [hEq]; simp))
      change tetLk t = emit s₀
      rw [h_s3_31 ht he₀_sub hs₀_subX]
      dsimp only [emit]
      rw [if_neg hNotSub]
    · 
      change tetLk t = emit s₀
      rw [h_s4 ht he₀_sub hp hq hs₀_eq, hs₀_eq, hEmitMixed hp hq]
    · 
      have hs₀_eq' : s₀ = {q, p} := hs₀_eq.trans (Finset.pair_comm p q)
      change tetLk t = emit s₀
      rw [h_s4 ht he₀_sub hq hp hs₀_eq', hs₀_eq', hEmitMixed hq hp]
    · 
      have hs₀_disj : Disjoint s₀ X₀ := by
        rw [hs₀_eq, Finset.disjoint_left]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hp; exact hq
      have hNotSub : ¬ Sub s₀ := by
        rintro ⟨u, huX, _, _, _, _, hEq⟩
        exact Finset.disjoint_left.mp hs₀_disj (by rw [hEq]; simp) huX
      change tetLk t = emit s₀
      rw [h_s3_13 ht he₀_sub hs₀_disj]
      dsimp only [emit]
      rw [if_neg hNotSub]
  · rw [decide_eq_false he₀_sub, if_neg Bool.false_ne_true]
    exact h_s3_noninc ht he₀_sub


theorem trunc_nhd_subdiv_edge_links : ∀ (M : Set R3) (m : ℕ) (K' : CombMan3) (f' : GridVert m → Fin K'.n),
    IsValidCombMan3 M K' →
    let V := truncNhdCombMan m K' f'
    ∀ e : Finset (Fin V.n), e.card = 2 → V.isSimplexOf e →
      (e.biUnion (truncNhdVertSupp m K' f')).card = 2 →
      let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro M m K' f' hValid V e he_card he_simp he₀_card lkEdges lkVerts
  let X₀ := truncNhdX0 m K' f'
  let VF := truncNhdVertFinset m K' f'
  let vSupp : Fin V.n → Finset (Fin K'.n) := truncNhdVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin V.n := truncNhdMkVert m K' f'
  let e₀ := e.biUnion vSupp
  let lkEdges₀ := (K'.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)

  obtain ⟨he₀_simp, hBdryIff⟩ :=
    trunc_nhd_subdiv_edge_bdry_iff M m K' f' hValid e he_card he_simp he₀_card
  obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hValid.2.2.2.2.2.2.1 e₀ he₀_card he₀_simp

  have hNodup₀ : lkEdges₀.Nodup := by
    have hMapEq : lkEdges₀ =
        ((K'.tets.map tetFinset).filter (fun S => decide (e₀ ⊆ S))).map (fun S => S \ e₀) := by
      dsimp only [lkEdges₀]
      rw [List.filter_map, List.map_map]
      rfl
    rw [hMapEq]
    refine List.Nodup.map_on ?_ (List.Nodup.filter _ hValid.2.1)
    intro S₁ hS₁ S₂ hS₂ hEq
    have hsub₁ : e₀ ⊆ S₁ := of_decide_eq_true (List.mem_filter.mp hS₁).2
    have hsub₂ : e₀ ⊆ S₂ := of_decide_eq_true (List.mem_filter.mp hS₂).2
    calc S₁ = (S₁ \ e₀) ∪ e₀ := (Finset.sdiff_union_of_subset hsub₁).symm
      _ = (S₂ \ e₀) ∪ e₀ := by rw [hEq]
      _ = S₂ := Finset.sdiff_union_of_subset hsub₂

  have hSuppVF : ∀ u : Fin V.n, vSupp u ∈ VF :=
    fun u => ((truncNhdVertEquiv m K' f').symm u).2
  have hMkSupp : ∀ u : Fin V.n, mk (vSupp u) = u := by
    intro u
    dsimp only [mk, vSupp, V, truncNhdCombMan, truncNhdMkVert, truncNhdVertSupp]
    simp only [((truncNhdVertEquiv m K' f').symm u).2, ↓reduceDIte, Subtype.eta]
    exact (truncNhdVertEquiv m K' f').apply_symm_apply u
  have hSuppInj : Function.Injective vSupp := by
    intro u₁ u₂ h
    rw [← hMkSupp u₁, ← hMkSupp u₂, h]
  have hVFCases : ∀ {s : Finset (Fin K'.n)}, s ∈ VF →
      (∃ a ∈ X₀, s = {a}) ∨ (∃ a ∈ X₀, ∃ b ∉ X₀, s = {a, b}) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hSing | hPair
    · rcases Finset.mem_image.mp hSing with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, ha, rfl⟩
    · rcases Finset.mem_image.mp hPair with ⟨⟨a, b⟩, hp, rfl⟩
      have hprod := (Finset.mem_filter.mp hp).1
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact Or.inr ⟨a, ha, b, (Finset.mem_sdiff.mp hb).2, rfl⟩

  have hSubdivEx : ∃ (ι : Fin K'.n → Fin V.n) (Sub : Finset (Fin K'.n) → Prop)
      (emit : Finset (Fin K'.n) → List (Finset (Fin V.n))),
      IsOneDimLinkSubdiv lkEdges₀ lkEdges ι Sub mk emit := by
    obtain ⟨u₁, u₂, hu_ne, he_eq⟩ := Finset.card_eq_two.mp he_card
    have he₀_union : e₀ = vSupp u₁ ∪ vSupp u₂ := by
      dsimp only [e₀]
      rw [he_eq]
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion]
    rcases hVFCases (hSuppVF u₁) with ⟨x₁, hx₁, hs₁⟩ | ⟨a₁, ha₁, b₁, hb₁, hs₁⟩ <;>
    rcases hVFCases (hSuppVF u₂) with ⟨x₂, hx₂, hs₂⟩ | ⟨a₂, ha₂, b₂, hb₂, hs₂⟩
    · have hx_ne : x₁ ≠ x₂ := fun h => hu_ne (hSuppInj (by rw [hs₁, hs₂, h]))
      rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
      · have he' : e = {mk {x₁}, mk {x₂}} := by
          rw [he_eq, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂]
        have he₀' : e₀ = {x₁, x₂} := by
          rw [he₀_union, hs₁, hs₂]; ext z; simp
        dsimp only [lkEdges₀, lkEdges]
        rw [he', he₀']
        exact trunc_nhd_x0_edge_lk_subdiv M m K' f' hValid x₁ x₂ hx₁ hx₂ hlt (he' ▸ he_simp)
      · exact absurd heq hx_ne
      · have he' : e = {mk {x₂}, mk {x₁}} := by
          rw [he_eq, Finset.pair_comm, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂]
        have he₀' : e₀ = {x₂, x₁} := by
          rw [he₀_union, hs₁, hs₂]; ext z; simp; tauto
        dsimp only [lkEdges₀, lkEdges]
        rw [he', he₀']
        exact trunc_nhd_x0_edge_lk_subdiv M m K' f' hValid x₂ x₁ hx₂ hx₁ hgt (he' ▸ he_simp)
    · have hab_vf : ({a₂, b₂} : Finset (Fin K'.n)) ∈ VF := hs₂ ▸ hSuppVF u₂
      have hab_ne : a₂ ≠ b₂ := fun h => hb₂ (h ▸ ha₂)
      have hab_eq : ({a₂, b₂} : Finset (Fin K'.n)) = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union, hs₂]; exact Finset.subset_union_right)
          (by rw [show e₀.card = 2 from he₀_card, Finset.card_pair hab_ne])
      have hx₁_mem : x₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by
        rw [hab_eq, he₀_union, hs₁]; simp
      have hx₁_eq : x₁ = a₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem
        rcases hx₁_mem with rfl | rfl
        · rfl
        · exact absurd hx₁ hb₂
      have he' : e = {mk {a₂}, mk {a₂, b₂}} := by
        rw [he_eq, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂, hx₁_eq]
      dsimp only [lkEdges₀, lkEdges]
      rw [he', ← hab_eq]
      exact trunc_nhd_cross_half_edge_lk_subdiv M m K' f' hValid a₂ b₂ ha₂ hb₂ hab_vf (he' ▸ he_simp)
    · have hab_vf : ({a₁, b₁} : Finset (Fin K'.n)) ∈ VF := hs₁ ▸ hSuppVF u₁
      have hab_ne : a₁ ≠ b₁ := fun h => hb₁ (h ▸ ha₁)
      have hab_eq : ({a₁, b₁} : Finset (Fin K'.n)) = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union, hs₁]; exact Finset.subset_union_left)
          (by rw [show e₀.card = 2 from he₀_card, Finset.card_pair hab_ne])
      have hx₂_mem : x₂ ∈ ({a₁, b₁} : Finset (Fin K'.n)) := by
        rw [hab_eq, he₀_union, hs₂]; simp
      have hx₂_eq : x₂ = a₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_mem
        rcases hx₂_mem with rfl | rfl
        · rfl
        · exact absurd hx₂ hb₁
      have he' : e = {mk {a₁}, mk {a₁, b₁}} := by
        rw [he_eq, Finset.pair_comm, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂, hx₂_eq]
      dsimp only [lkEdges₀, lkEdges]
      rw [he', ← hab_eq]
      exact trunc_nhd_cross_half_edge_lk_subdiv M m K' f' hValid a₁ b₁ ha₁ hb₁ hab_vf (he' ▸ he_simp)
    · exfalso
      have hne1 : a₁ ≠ b₁ := fun h => hb₁ (h ▸ ha₁)
      have hne2 : a₂ ≠ b₂ := fun h => hb₂ (h ▸ ha₂)
      have heq1 : vSupp u₁ = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union]; exact Finset.subset_union_left)
          (by rw [show e₀.card = 2 from he₀_card, hs₁, Finset.card_pair hne1])
      have heq2 : vSupp u₂ = e₀ :=
        Finset.eq_of_subset_of_card_le (by rw [he₀_union]; exact Finset.subset_union_right)
          (by rw [show e₀.card = 2 from he₀_card, hs₂, Finset.card_pair hne2])
      exact hu_ne (hSuppInj (heq1.trans heq2.symm))

  obtain ⟨ι, Sub, emit, hSubdiv⟩ := hSubdivEx
  obtain ⟨hConn, hTransBdry, hTransInt⟩ :=
    subdiv_edge_link_graph_transfer lkEdges₀ lkEdges ι Sub mk emit hNodup₀ hSubdiv hConn₀
  exact ⟨hConn,
    fun hExV => hTransBdry (hBdry₀ (hBdryIff.mp hExV)),
    fun hNotExV => hTransInt (hInt₀ (fun hExK => hNotExV (hBdryIff.mpr hExK)))⟩

