import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_trunc_nhd_simplicial_det_and_facets : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ)) (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n), IsValidZHLoopMan3 M_carr M_bdry K' → IsValidZHGridDiskMap O_B M_bdry m K' f' → let V := zhTruncMan m K' f'; V.tets ≠ [] ∧ (V.tets.map tetFinset).Nodup ∧ (∀ t ∈ V.tets, (tetFinset t).card = 4) ∧ (∀ v : Fin V.n, ∃ t ∈ V.tets, v ∈ tetFinset t) ∧ (∀ t₁ ∈ V.tets, ∀ t₂ ∈ V.tets, t₁ ≠ t₂ → ∀ a b c : Fin V.n, ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧ (∀ v : Fin V.n, ∀ t ∈ V.tets, v ∈ tetFinset t → 0 < det3Vec (V.starPos v t.2.1 - V.starPos v t.1) (V.starPos v t.2.2.1 - V.starPos v t.1) (V.starPos v t.2.2.2 - V.starPos v t.1)) ∧ (∀ f : Finset (Fin V.n), f.card = 3 → V.isSimplexOf f → (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨ (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧ IsPreconnected V.carrier ∧ (∀ f ∈ V.oldBdry, V.isBdryFace f ∧ V.baseMap '' (simplexCarrier V.n f) ⊆ M_bdry) :=
by
  intro N_base M_carr M_bdry O_B m K' f' hValid hDisk
  obtain ⟨hK_ne, hK_nodup, hK_card4, hK_nonorph, hU1, hK_star, hK_face, hU2, hU3, hU4, hU5, hK_old⟩ := hValid
  clear hU1 hU2 hU3 hU4 hU5

  
  have hCard4_of_ne : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({a, b, c, d} : Finset α).card = 4 := by
    intro α _ a b c d hab hac had hbc hbd hcd
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]),
        Finset.card_singleton]
  have hCard3_of_ne : ∀ {α : Type} [DecidableEq α] {a b c : α},
      a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset α).card = 3 := by
    intro α _ a b c hab hac hbc
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]),
        Finset.card_singleton]
  have hNe_of_card4 : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      ({a, b, c, d} : Finset α).card = 4 →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro α _ a b c d hc4
    have hle2 : ∀ x y : α, ({x, y} : Finset α).card ≤ 2 := fun x y =>
      le_trans (Finset.card_insert_le x {y}) (by simp)
    have hle3 : ∀ x y z : α, ({x, y, z} : Finset α).card ≤ 3 := fun x y z =>
      le_trans (Finset.card_insert_le x {y, z}) (Nat.succ_le_succ (hle2 y z))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; simp only [Finset.insert_idem] at hc4; have := hle3 a c d; omega
    · rintro rfl; have h : ({a, b, a, d} : Finset α) = {a, b, d} := by ext x; simp <;> tauto
      rw [h] at hc4; have := hle3 a b d; omega
    · rintro rfl; have h : ({a, b, c, a} : Finset α) = {a, b, c} := by ext x; simp <;> tauto
      rw [h] at hc4; have := hle3 a b c; omega
    · rintro rfl; have h : ({a, b, b, d} : Finset α) = {a, b, d} := by ext x; simp <;> tauto
      rw [h] at hc4; have := hle3 a b d; omega
    · rintro rfl; have h : ({a, b, c, b} : Finset α) = {a, b, c} := by ext x; simp <;> tauto
      rw [h] at hc4; have := hle3 a b c; omega
    · rintro rfl; have h : ({a, b, c, c} : Finset α) = {a, b, c} := by ext x; simp <;> tauto
      rw [h] at hc4; have := hle3 a b c; omega
  have hNotMem4 : ∀ {α : Type} [DecidableEq α] {x a b c d : α},
      x ≠ a → x ≠ b → x ≠ c → x ≠ d → x ∉ ({a, b, c, d} : Finset α) := by
    intro α _ x a b c d h1 h2 h3 h4; simp [h1, h2, h3, h4]
  have hNotSub_of_mem : ∀ {α : Type} [DecidableEq α] {f S : Finset α} (x : α),
      x ∈ f → x ∉ S → ¬ (f ⊆ S) := fun _ hxf hxS hsub => hxS (hsub hxf)
  have hSub3_of_mem : ∀ {α : Type} [DecidableEq α] {u₁ u₂ u₃ : α} {S : Finset α},
      u₁ ∈ S → u₂ ∈ S → u₃ ∈ S → ({u₁, u₂, u₃} : Finset α) ⊆ S := by
    intro α _ u₁ u₂ u₃ S h1 h2 h3 x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hMem3_0 : ∀ {α : Type} [DecidableEq α] (a b c : α), a ∈ ({a, b, c} : Finset α) := by simp
  have hMem3_1 : ∀ {α : Type} [DecidableEq α] (a b c : α), b ∈ ({a, b, c} : Finset α) := by simp
  have hMem3_2 : ∀ {α : Type} [DecidableEq α] (a b c : α), c ∈ ({a, b, c} : Finset α) := by simp
  have hBiU4 : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (a b c d : α) (g : α → Finset β),
      ({a, b, c, d} : Finset α).biUnion g = g a ∪ g b ∪ g c ∪ g d := by
    intro α β _ _ a b c d g
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
    ext x; simp only [Finset.mem_union] <;> tauto
  have hBiU3 : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (a b c : α) (g : α → Finset β),
      ({a, b, c} : Finset α).biUnion g = g a ∪ g b ∪ g c := by
    intro α β _ _ a b c g
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
    ext x; simp only [Finset.mem_union] <;> tauto
  have hBiU4_eq : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      {u₀ u₁ u₂ u₃ : α} {s₀ s₁ s₂ s₃ : Finset β} {g : α → Finset β},
      g u₀ = s₀ → g u₁ = s₁ → g u₂ = s₂ → g u₃ = s₃ →
      ({u₀, u₁, u₂, u₃} : Finset α).biUnion g = s₀ ∪ s₁ ∪ s₂ ∪ s₃ := by
    intro α β _ _ u₀ u₁ u₂ u₃ s₀ s₁ s₂ s₃ g h0 h1 h2 h3
    rw [hBiU4, h0, h1, h2, h3]
  have hBiU3_eq : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      {u₀ u₁ u₂ : α} {s₀ s₁ s₂ : Finset β} {g : α → Finset β},
      g u₀ = s₀ → g u₁ = s₁ → g u₂ = s₂ →
      ({u₀, u₁, u₂} : Finset α).biUnion g = s₀ ∪ s₁ ∪ s₂ := by
    intro α β _ _ u₀ u₁ u₂ s₀ s₁ s₂ g h0 h1 h2
    rw [hBiU3, h0, h1, h2]
  have hUnion_1_3 : ∀ {α : Type} [DecidableEq α] (a₀ b₀ b₁ b₂ : α),
      [a₀].toFinset ∪ [b₀, b₁, b₂].toFinset = ({a₀, b₀, b₁, b₂} : Finset α) := by
    intro α _ a₀ b₀ b₁ b₂; ext x; simp <;> tauto
  have hUnion_2_2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      [a₀, a₁].toFinset ∪ [b₀, b₁].toFinset = ({a₀, a₁, b₀, b₁} : Finset α) := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp <;> tauto
  have hUnion_3_1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      [a₀, a₁, a₂].toFinset ∪ [b₀].toFinset = ({a₀, a₁, a₂, b₀} : Finset α) := by
    intro α _ a₀ a₁ a₂ b₀; ext x; simp <;> tauto
  have hUnion_4_0 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ a₃ : α),
      [a₀, a₁, a₂, a₃].toFinset ∪ ([] : List α).toFinset = ({a₀, a₁, a₂, a₃} : Finset α) := by
    intro α _ a₀ a₁ a₂ a₃; ext x; simp <;> tauto
  have hNodup3_of_notMem : ∀ {α : Type} {S₁ S₂ S₃ : Finset α} {x y : α},
      x ∈ S₁ → x ∉ S₂ → x ∉ S₃ → y ∈ S₂ → y ∉ S₃ →
      ([S₁, S₂, S₃] : List (Finset α)).Nodup := by
    intro α S₁ S₂ S₃ x y hx1 hx2 hx3 hy2 hy3
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hx2 (h ▸ hx1), fun h => hx3 (h ▸ hx1)⟩
    · simp only [List.mem_singleton]
      exact fun h => hy3 (h ▸ hy2)
  have hPw2_iff : ∀ {n : ℕ} {a b : Fin n}, List.Pairwise (· < ·) [a, b] → a < b :=
    fun h => (List.pairwise_cons.mp h).1 _ List.mem_cons_self
  have hPw3_iff : ∀ {n : ℕ} {a b c : Fin n},
      List.Pairwise (· < ·) [a, b, c] → a < b ∧ a < c ∧ b < c := by
    intro n a b c h
    rcases List.pairwise_cons.mp h with ⟨ha, hbc⟩
    exact ⟨ha b List.mem_cons_self,
           ha c (List.mem_cons_of_mem _ List.mem_cons_self),
           (List.pairwise_cons.mp hbc).1 c List.mem_cons_self⟩
  have hPw4_iff : ∀ {n : ℕ} {a b c d : Fin n},
      List.Pairwise (· < ·) [a, b, c, d] →
      a < b ∧ a < c ∧ a < d ∧ b < c ∧ b < d ∧ c < d := by
    intro n a b c d h
    rcases List.pairwise_cons.mp h with ⟨ha, hbcd⟩
    rcases List.pairwise_cons.mp hbcd with ⟨hb, hcd⟩
    exact ⟨ha b List.mem_cons_self,
           ha c (List.mem_cons_of_mem _ List.mem_cons_self),
           ha d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
           hb c List.mem_cons_self,
           hb d (List.mem_cons_of_mem _ List.mem_cons_self),
           (List.pairwise_cons.mp hcd).1 d List.mem_cons_self⟩
  have hSub4_card3 : ∀ {α : Type} [DecidableEq α] {a b c d : α} {f : Finset α},
      ({a, b, c, d} : Finset α).card = 4 →
      f ⊆ {a, b, c, d} →
      f.card = 3 →
      f = {b, c, d} ∨ f = {a, c, d} ∨ f = {a, b, d} ∨ f = {a, b, c} := by
    intro α _ a b c d f hc4 hsub hc3
    have hle3 : ∀ x y z : α, ({x, y, z} : Finset α).card ≤ 3 := fun x y z =>
      le_trans (Finset.card_insert_le x {y, z})
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le y {z}) (by simp)))
    by_cases ha : a ∈ f
    · by_cases hb : b ∈ f
      · by_cases hc : c ∈ f
        · by_cases hd : d ∈ f
          · exfalso
            have h4 : ({a, b, c, d} : Finset α) ⊆ f := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> assumption
            have := Finset.card_le_card h4; omega
          · right; right; right
            refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by have := hle3 a b c; omega)
            have hx4 := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
            rcases hx4 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd hx hd
        · right; right; left
          refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by have := hle3 a b d; omega)
          have hx4 := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
          rcases hx4 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hx hc
          · exact Or.inr (Or.inr rfl)
      · right; left
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by have := hle3 a c d; omega)
        have hx4 := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
        rcases hx4 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx hb
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · left
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by have := hle3 b c d; omega)
      have hx4 := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact absurd hx ha
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hDet_lin_comb : ∀ (u₁ u₂ u₃ : R3) (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ : ℝ),
      det3Vec (a₁₁ • u₁ + a₁₂ • u₂ + a₁₃ • u₃)
              (a₂₁ • u₁ + a₂₂ • u₂ + a₂₃ • u₃)
              (a₃₁ • u₁ + a₃₂ • u₂ + a₃₃ • u₃) =
      (a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) -
       a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
       a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)) * det3Vec u₁ u₂ u₃ := by
    intro u₁ u₂ u₃ a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃
    simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hDet_swap12 : ∀ A B C : R3, det3Vec B A C = - det3Vec A B C := by
    intro A B C; unfold det3Vec; ring
  have hTetPerm_acbd : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, c, b, d) = tetFinset (a, b, c, d) := by
    intro n a b c d; ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hTetPerm_bdac : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = ({b, d, a, c} : Finset (Fin n)) := by
    intro n a b c d; ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hTetPerm_adbc : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = ({a, d, b, c} : Finset (Fin n)) := by
    intro n a b c d; ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hTetPerm_acdb : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = ({a, c, d, b} : Finset (Fin n)) := by
    intro n a b c d; ext x; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hSub3_of_eq4 : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b, c} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]
  have hU4_13 : ∀ {α : Type} [DecidableEq α] (a₀ b₀ b₁ b₂ : α),
      ({a₀} : Finset α) ∪ {a₀, b₀} ∪ {a₀, b₁} ∪ {a₀, b₂} = {a₀, b₀, b₁, b₂} := by
    intro α _ a₀ b₀ b₁ b₂; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU4_T1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ {a₀, b₀} ∪ {a₀, b₁} ∪ {a₁, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU4_T2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ {a₀, b₀} ∪ {a₁, b₀} ∪ {a₁, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU4_T3 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ {a₁} ∪ {a₁, b₀} ∪ {a₁, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU4_P1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ {a₁} ∪ {a₂} ∪ {a₂, b₀} = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU4_P2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ {a₁} ∪ {a₁, b₀} ∪ {a₂, b₀} = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU4_P3 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ {a₀, b₀} ∪ {a₁, b₀} ∪ {a₂, b₀} = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU4_40 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ a₃ : α),
      ({a₀} : Finset α) ∪ {a₁} ∪ {a₂} ∪ {a₃} = {a₀, a₁, a₂, a₃} := by
    intro α _ a₀ a₁ a₂ a₃; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_E30 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ : α),
      ({a₀} : Finset α) ∪ {a₁} ∪ {a₂} = {a₀, a₁, a₂} := by
    intro α _ a₀ a₁ a₂; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_E12 : ∀ {α : Type} [DecidableEq α] (a₀ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ {a₀, b₀} ∪ {a₀, b₁} = {a₀, b₀, b₁} := by
    intro α _ a₀ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_E21_hi : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ : α),
      ({a₀} : Finset α) ∪ {a₁} ∪ {a₁, b₀} = {a₀, a₁, b₀} := by
    intro α _ a₀ a₁ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_E21_lo : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ : α),
      ({a₀} : Finset α) ∪ {a₀, b₀} ∪ {a₁, b₀} = {a₀, a₁, b₀} := by
    intro α _ a₀ a₁ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_cut13 : ∀ {α : Type} [DecidableEq α] (a₀ b₀ b₁ b₂ : α),
      ({a₀, b₀} : Finset α) ∪ {a₀, b₁} ∪ {a₀, b₂} = {a₀, b₀, b₁, b₂} := by
    intro α _ a₀ b₀ b₁ b₂; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_wT12 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ {a₀, b₀} ∪ {a₁, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_wT23 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀} : Finset α) ∪ {a₁, b₀} ∪ {a₁, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_cutT1 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, b₀} : Finset α) ∪ {a₀, b₁} ∪ {a₁, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_cutT2 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, b₀} : Finset α) ∪ {a₁, b₀} ∪ {a₁, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_wP12 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ {a₁} ∪ {a₂, b₀} = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_wP23 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀} : Finset α) ∪ {a₁, b₀} ∪ {a₂, b₀} = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hU3_cutP3 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b₀ : α),
      ({a₀, b₀} : Finset α) ∪ {a₁, b₀} ∪ {a₂, b₀} = {a₀, a₁, a₂, b₀} := by
    intro α _ a₀ a₁ a₂ b₀; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hCyc3_det : ∀ {n : ℕ} (P : Fin n → R3) (x y z d α β γ : Fin n),
      zhEvenCycle3 x y z α β γ = true →
      ({α, β, γ, d} : Finset (Fin n)) = {x, y, z, d} ∧
      det3Vec (P β - P α) (P γ - P α) (P d - P α) =
        det3Vec (P y - P x) (P z - P x) (P d - P x) := by
    intro n P x y z d α β γ hcyc
    rcases of_decide_eq_true hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨by ext u; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto, ?_⟩
      unfold det3Vec; simp only [PiLp.sub_apply]; ring
    · refine ⟨by ext u; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto, ?_⟩
      unfold det3Vec; simp only [PiLp.sub_apply]; ring
  have hOrientFace_fourth : ∀ {n : ℕ} (P : Fin n → R3) (q : Fin n × Fin n × Fin n × Fin n)
      (α β γ : Fin n),
      zhTetHasOrientedFace q α β γ = true →
      ∃ d : Fin n, tetFinset q = {α, β, γ, d} ∧
        det3Vec (P β - P α) (P γ - P α) (P d - P α) =
          - det3Vec (P q.2.1 - P q.1) (P q.2.2.1 - P q.1) (P q.2.2.2 - P q.1) := by
    intro n P ⟨v₀, v₁, v₂, v₃⟩ α β γ hface
    unfold zhTetHasOrientedFace at hface
    simp only [Bool.or_eq_true] at hface
    rcases hface with ((hc1 | hc2) | hc3) | hc4
    · obtain ⟨hset, hdet⟩ := hCyc3_det P v₁ v₂ v₃ v₀ α β γ hc1
      refine ⟨v₀, by ext u; change u ∈ ({v₀, v₁, v₂, v₃} : Finset _) ↔ _; rw [hset]; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto, ?_⟩
      rw [hdet]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
    · obtain ⟨hset, hdet⟩ := hCyc3_det P v₀ v₃ v₂ v₁ α β γ hc2
      refine ⟨v₁, by ext u; change u ∈ ({v₀, v₁, v₂, v₃} : Finset _) ↔ _; rw [hset]; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto, ?_⟩
      rw [hdet]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
    · obtain ⟨hset, hdet⟩ := hCyc3_det P v₀ v₁ v₃ v₂ α β γ hc3
      refine ⟨v₂, by ext u; change u ∈ ({v₀, v₁, v₂, v₃} : Finset _) ↔ _; rw [hset]; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto, ?_⟩
      rw [hdet]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
    · obtain ⟨hset, hdet⟩ := hCyc3_det P v₀ v₂ v₁ v₃ α β γ hc4
      refine ⟨v₃, by ext u; change u ∈ ({v₀, v₁, v₂, v₃} : Finset _) ↔ _; rw [hset]; simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto, ?_⟩
      rw [hdet]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
  
  obtain ⟨X₀, hX₀_def⟩ : ∃ s : Finset (Fin K'.n), s = zhTruncX0 m K' f' := ⟨_, rfl⟩
  obtain ⟨VSet, hVSet_def⟩ : ∃ S : Finset (Finset (Fin K'.n)), S = zhTruncVertFinset m K' f' := ⟨_, rfl⟩
  obtain ⟨vSupp, hvSupp_def⟩ :
      ∃ g : Fin (zhTruncVertCard m K' f') → Finset (Fin K'.n), g = zhTruncVertSupp m K' f' := ⟨_, rfl⟩
  obtain ⟨mk, hmk_def⟩ :
      ∃ g : Finset (Fin K'.n) → Fin (zhTruncVertCard m K' f'), g = zhTruncMkVert m K' f' := ⟨_, rfl⟩
  obtain ⟨aX, haX_def⟩ :
      ∃ g : Fin (zhTruncVertCard m K' f') → Fin K'.n, g = zhTruncAnchorX m K' f' := ⟨_, rfl⟩
  obtain ⟨orientTet, horient_def⟩ :
      ∃ g : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
            (Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
             Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')) →
            (Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
             Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')),
        g = zhTruncOrientByTet m K' f' := ⟨_, rfl⟩
  obtain ⟨emitTet, hemit_def⟩ :
      ∃ g : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
            List (Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
                  Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')),
        g = zhTruncTetEmit m K' f' := ⟨_, rfl⟩
  obtain ⟨tetCoord, htetCoord_def⟩ :
      ∃ g : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
            Fin (zhTruncVertCard m K' f') → R3,
        g = zhTruncTetCoord m K' f' := ⟨_, rfl⟩
  obtain ⟨starPosV, hstarPosV_def⟩ :
      ∃ g : Fin (zhTruncVertCard m K' f') → Fin (zhTruncVertCard m K' f') → R3,
        g = zhTruncStarPos m K' f' := ⟨_, rfl⟩
  obtain ⟨baseVertV, hbaseVertV_def⟩ :
      ∃ g : Fin (zhTruncVertCard m K' f') → (Fin N_base → ℝ),
        g = zhTruncBaseVert m K' f' := ⟨_, rfl⟩
  obtain ⟨oldBdryV, holdBdryV_def⟩ :
      ∃ L : List (Finset (Fin (zhTruncVertCard m K' f'))),
        L = zhTruncOldBdry m K' f' := ⟨_, rfl⟩
  obtain ⟨ι₂, hι₂_def⟩ :
      ∃ g : (Fin (zhTruncVertCard m K' f') → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ),
        g = zhTruncInclusion m K' f' := ⟨_, rfl⟩

  have hX₀_mem_iff : ∀ a : Fin K'.n, a ∈ X₀ ↔ ∃ u : GridVert m, f' u = a := by
    intro a; rw [hX₀_def]; dsimp only [zhTruncX0]
    exact Finset.mem_image.trans ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨u, Finset.mem_univ u, h⟩⟩
  have hVSet_cases : ∀ {s : Finset (Fin K'.n)}, s ∈ VSet →
      (∃ a ∈ X₀, s = {a}) ∨
      (∃ a ∈ X₀, ∃ b : Fin K'.n, b ∉ X₀ ∧
        (∃ t ∈ K'.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t) ∧ s = {a, b}) := by
    intro s hs; rw [hVSet_def] at hs; dsimp only [zhTruncVertFinset] at hs
    rw [← hX₀_def] at hs
    rcases Finset.mem_union.mp hs with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, ha, rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hprod, hdec⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact Or.inr ⟨a, ha, b, (Finset.mem_sdiff.mp hb).2, of_decide_eq_true hdec, rfl⟩
  have hSing_mem_VSet : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ VSet := by
    intro a ha; rw [hVSet_def]; dsimp only [zhTruncVertFinset]; rw [← hX₀_def]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hPair_mem_VSet : ∀ {a b : Fin K'.n} {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t → a ∈ X₀ → b ∉ X₀ →
      ({a, b} : Finset (Fin K'.n)) ∈ VSet := by
    intro a b t ht ha_t hb_t ha hb
    rw [hVSet_def]; dsimp only [zhTruncVertFinset]; rw [← hX₀_def]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩,
       decide_eq_true ⟨t, ht, ha_t, hb_t⟩⟩

  have hvSupp_mem : ∀ u : Fin (zhTruncVertCard m K' f'), vSupp u ∈ VSet := by
    intro u; rw [hvSupp_def, hVSet_def]; exact ((zhTruncVertEquiv m K' f').symm u).2
  have hvSupp_mk : ∀ {s : Finset (Fin K'.n)}, s ∈ VSet → vSupp (mk s) = s := by
    intro s hs; rw [hVSet_def] at hs; rw [hvSupp_def, hmk_def]
    dsimp only [zhTruncVertSupp, zhTruncMkVert]
    rw [dif_pos hs, Equiv.symm_apply_apply]
  have hmk_vSupp : ∀ u : Fin (zhTruncVertCard m K' f'), mk (vSupp u) = u := by
    intro u; rw [hvSupp_def, hmk_def]
    dsimp only [zhTruncMkVert, zhTruncVertSupp]
    rw [dif_pos (((zhTruncVertEquiv m K' f').symm u).2)]
    exact (zhTruncVertEquiv m K' f').apply_symm_apply u
  have hvSupp_nonempty : ∀ u : Fin (zhTruncVertCard m K' f'), (vSupp u).Nonempty := by
    intro u
    rcases hVSet_cases (hvSupp_mem u) with ⟨a, _, h⟩ | ⟨a, _, _, _, _, h⟩ <;>
      { rw [h]; exact ⟨a, by simp⟩ }
  have haX_mem : ∀ w : Fin (zhTruncVertCard m K' f'), aX w ∈ vSupp w ∧ aX w ∈ X₀ := by
    intro w
    have hne : (vSupp w ∩ X₀).Nonempty := by
      rcases hVSet_cases (hvSupp_mem w) with ⟨a, ha, h⟩ | ⟨a, ha, _, _, _, h⟩ <;>
        exact ⟨a, Finset.mem_inter.mpr ⟨by rw [h]; simp, ha⟩⟩
    have hne' : (zhTruncVertSupp m K' f' w ∩ zhTruncX0 m K' f').Nonempty := by
      rwa [← hvSupp_def, ← hX₀_def]
    rw [haX_def]; dsimp only [zhTruncAnchorX]
    rw [dif_pos hne']
    have hmem := Finset.mem_inter.mp (Finset.min'_mem _ hne')
    exact ⟨by rw [hvSupp_def]; exact hmem.1, by rw [hX₀_def]; exact hmem.2⟩
  have hOrient_tetFinset : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (q : Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
           Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')),
      tetFinset (orientTet t q) = tetFinset q := by
    intro t q; rw [horient_def]
    unfold zhTruncOrientByTet; dsimp only
    split_ifs
    · rfl
    · exact hTetPerm_acbd q.1 q.2.1 q.2.2.1 q.2.2.2
  have hOrient_pos_gen : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (q_raw : Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
               Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')),
      let Φ_t := tetCoord t
      det3Vec (Φ_t q_raw.2.1 - Φ_t q_raw.1) (Φ_t q_raw.2.2.1 - Φ_t q_raw.1)
        (Φ_t q_raw.2.2.2 - Φ_t q_raw.1) ≠ 0 →
      let q' := orientTet t q_raw
      0 < det3Vec (Φ_t q'.2.1 - Φ_t q'.1) (Φ_t q'.2.2.1 - Φ_t q'.1)
        (Φ_t q'.2.2.2 - Φ_t q'.1) := by
    intro t q_raw Φ_t hne
    dsimp only [Φ_t] at hne ⊢
    rw [htetCoord_def] at hne ⊢
    rw [horient_def]; dsimp only [zhTruncOrientByTet]
    split_ifs with hpos
    · exact hpos
    · rw [hDet_swap12]; linarith [lt_of_le_of_ne (not_lt.mp hpos) hne]
  have hTetCoord_def : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (u : Fin (zhTruncVertCard m K' f')),
      tetCoord t u =
        let s := vSupp u
        let c : Fin K'.n → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
        BraidClosure.mkR3 (c t.2.1) (c t.2.2.1) (c t.2.2.2) := by
    intro t u; simp only [htetCoord_def, zhTruncTetCoord, hvSupp_def]
  have hStarPosV_def : ∀ (w u : Fin (zhTruncVertCard m K' f')),
      starPosV w u = ((vSupp u).card : ℝ)⁻¹ • ∑ i ∈ vSupp u, K'.starPos (aX w) i := by
    intro w u; simp only [hstarPosV_def, zhTruncStarPos, hvSupp_def, haX_def]
  have hbaseVert_raw : ∀ (u : Fin (zhTruncVertCard m K' f')),
      baseVertV u = ((vSupp u).card : ℝ)⁻¹ • ∑ i ∈ vSupp u, K'.baseVert i := by
    intro u; simp only [hbaseVertV_def, zhTruncBaseVert, hvSupp_def]
  have hIncl_def : ∀ (w : Fin (zhTruncVertCard m K' f') → ℝ) (i : Fin K'.n),
      ι₂ w i = ∑ u : Fin (zhTruncVertCard m K' f'),
        w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) := by
    intro w i; simp only [hι₂_def, zhTruncInclusion, LinearMap.coe_mk, AddHom.coe_mk, hvSupp_def]
  have hOldBdry_iff : ∀ f : Finset (Fin (zhTruncVertCard m K' f')), f ∈ oldBdryV ↔
      f.card = 3 ∧
      ((K'.tets.flatMap emitTet).filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∧
      f.biUnion vSupp ∈ K'.oldBdry := by
    intro f; rw [holdBdryV_def]; unfold zhTruncOldBdry
    rw [Finset.mem_toList, Finset.mem_filter]
    dsimp only [zhTruncTets]
    rw [← hemit_def, ← hvSupp_def]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ f, h⟩⟩

  let LAOf := fun t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n =>
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let LBOf := fun t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n =>
    (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
  have hEmit_raw : ∀ t, emitTet t =
      (match LAOf t, LBOf t with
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
       | _, _ => []).map (orientTet t) := by
    intro t; rw [hemit_def]
    dsimp only [zhTruncTetEmit, LAOf, LBOf]
    simp only [hX₀_def, hmk_def, horient_def] <;> rfl

  let V_pre : ZHLoopMan3 N_base :=
    { n := zhTruncVertCard m K' f'
      starPos := starPosV
      baseVert := baseVertV
      tets := K'.tets.flatMap emitTet
      oldBdry := oldBdryV }
  have hV_eq : zhTruncMan m K' f' = V_pre := by
    simp only [zhTruncMan, V_pre, zhTruncTets, hemit_def, hstarPosV_def, hbaseVertV_def, holdBdryV_def]
  suffices hGoal :
      let V := V_pre
      V.tets ≠ [] ∧
      (V.tets.map tetFinset).Nodup ∧
      (∀ t ∈ V.tets, (tetFinset t).card = 4) ∧
      (∀ v : Fin V.n, ∃ t ∈ V.tets, v ∈ tetFinset t) ∧
      (∀ t₁ ∈ V.tets, ∀ t₂ ∈ V.tets, t₁ ≠ t₂ →
        ∀ a b c : Fin V.n, ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
      (∀ v : Fin V.n, ∀ t ∈ V.tets, v ∈ tetFinset t →
        0 < det3Vec (V.starPos v t.2.1 - V.starPos v t.1)
          (V.starPos v t.2.2.1 - V.starPos v t.1)
          (V.starPos v t.2.2.2 - V.starPos v t.1)) ∧
      (∀ f : Finset (Fin V.n), f.card = 3 → V.isSimplexOf f →
        (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (V.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2) ∧
      IsPreconnected V.carrier ∧
      (∀ f ∈ V.oldBdry, V.isBdryFace f ∧ V.baseMap '' (simplexCarrier V.n f) ⊆ M_bdry) by
    rwa [hV_eq]
  dsimp only [V_pre]

  
  clear V_pre hV_eq hX₀_def hVSet_def hvSupp_def hmk_def haX_def horient_def hemit_def
    htetCoord_def hstarPosV_def hbaseVertV_def holdBdryV_def hι₂_def
  revert vSupp mk aX orientTet emitTet tetCoord starPosV baseVertV oldBdryV ι₂
    hvSupp_mem hvSupp_mk hmk_vSupp hvSupp_nonempty haX_mem hOrient_tetFinset hOrient_pos_gen
    hTetCoord_def hStarPosV_def hbaseVert_raw hIncl_def hOldBdry_iff hEmit_raw
  generalize zhTruncVertCard m K' f' = nV
  intro vSupp mk aX orientTet emitTet tetCoord starPosV baseVertV oldBdryV ι₂
    hvSupp_mem hvSupp_mk hmk_vSupp hvSupp_nonempty haX_mem hOrient_tetFinset hOrient_pos_gen
    hTetCoord_def hStarPosV_def hbaseVert_raw hIncl_def hOldBdry_iff hEmit_raw

  let tetsV := K'.tets.flatMap emitTet
  let V_op : ZHLoopMan3 N_base :=
    { n := nV, starPos := starPosV, baseVert := baseVertV, tets := tetsV, oldBdry := oldBdryV }
  let rawEmitOf := fun (LA LB : List (Fin K'.n)) =>
    match LA, LB with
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
    | _, _ => []
  have hEmit_eq_map : ∀ t, emitTet t = (rawEmitOf (LAOf t) (LBOf t)).map (orientTet t) := hEmit_raw
  have hBaseVert_def : ∀ u : Fin nV,
      V_op.baseVert u = ((vSupp u).card : ℝ)⁻¹ • ∑ i ∈ vSupp u, K'.baseVert i := hbaseVert_raw
  clear hEmit_raw hbaseVert_raw
  have hMk_sing_ne : ∀ {a₁ a₂ : Fin K'.n}, a₁ ∈ X₀ → a₂ ∈ X₀ → a₁ ≠ a₂ →
      mk {a₁} ≠ mk {a₂} := by
    intro a₁ a₂ ha₁ ha₂ hne hEq
    have hS : ({a₁} : Finset (Fin K'.n)) = {a₂} := by
      rw [← hvSupp_mk (hSing_mem_VSet ha₁), ← hvSupp_mk (hSing_mem_VSet ha₂), hEq]
    exact hne (Finset.singleton_injective hS)
  have hMk_sing_ne_pair : ∀ {a₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ X₀ → b₂ ∉ X₀ → ({a₂, b₂} : Finset (Fin K'.n)) ∈ VSet →
      mk {a₁} ≠ mk {a₂, b₂} := by
    intro a₁ a₂ b₂ ha₁ hb₂ hp₂ hEq
    have hS : ({a₁} : Finset (Fin K'.n)) = {a₂, b₂} := by
      rw [← hvSupp_mk (hSing_mem_VSet ha₁), ← hvSupp_mk hp₂, hEq]
    have hb_in : b₂ ∈ ({a₁} : Finset (Fin K'.n)) := by rw [hS]; simp
    exact hb₂ (Finset.mem_singleton.mp hb_in ▸ ha₁)
  have hMk_pair_ne_pair : ∀ {a₁ b₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ X₀ → b₁ ∉ X₀ → a₂ ∈ X₀ → b₂ ∉ X₀ →
      ({a₁, b₁} : Finset (Fin K'.n)) ∈ VSet →
      ({a₂, b₂} : Finset (Fin K'.n)) ∈ VSet →
      (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      mk {a₁, b₁} ≠ mk {a₂, b₂} := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hp₁ hp₂ hne hEq
    have hS : ({a₁, b₁} : Finset (Fin K'.n)) = {a₂, b₂} := by
      rw [← hvSupp_mk hp₁, ← hvSupp_mk hp₂, hEq]
    have ha₁_in : a₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by rw [← hS]; simp
    have hb₁_in : b₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by rw [← hS]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁_in hb₁_in
    have ha_eq : a₁ = a₂ := ha₁_in.resolve_right (fun h => hb₂ (h ▸ ha₁))
    have hb_eq : b₁ = b₂ := hb₁_in.resolve_left (fun h => hb₁ (h ▸ ha₂))
    rcases hne with h1 | h2
    · exact h1 ha_eq
    · exact h2 hb_eq

  have hLALB_props : ∀ t ∈ K'.tets,
      List.Pairwise (· < ·) (LAOf t) ∧
      List.Pairwise (· < ·) (LBOf t) ∧
      (LAOf t).toFinset = tetFinset t ∩ X₀ ∧
      (LBOf t).toFinset = tetFinset t \ X₀ ∧
      (LAOf t).toFinset ∪ (LBOf t).toFinset = tetFinset t ∧
      (LAOf t).length + (LBOf t).length = 4 := by
    intro t ht
    have hpA : List.Pairwise (· < ·) (LAOf t) :=
      List.Pairwise.filter _ (List.sortedLT_finRange K'.n).pairwise
    have hpB : List.Pairwise (· < ·) (LBOf t) :=
      List.Pairwise.filter _ (List.sortedLT_finRange K'.n).pairwise
    have hndA : (LAOf t).Nodup := List.Nodup.filter _ (List.nodup_finRange K'.n)
    have hndB : (LBOf t).Nodup := List.Nodup.filter _ (List.nodup_finRange K'.n)
    have hsetA : (LAOf t).toFinset = tetFinset t ∩ X₀ := by ext x; simp [LAOf, List.mem_finRange]
    have hsetB : (LBOf t).toFinset = tetFinset t \ X₀ := by ext x; simp [LBOf, List.mem_finRange]
    have hunion : (LAOf t).toFinset ∪ (LBOf t).toFinset = tetFinset t := by
      rw [hsetA, hsetB]; ext x; by_cases hx : x ∈ X₀ <;> simp [hx]
    have hlen : (LAOf t).length + (LBOf t).length = 4 := by
      rw [← List.toFinset_card_of_nodup hndA, ← List.toFinset_card_of_nodup hndB,
          hsetA, hsetB, Finset.card_inter_add_card_sdiff, hK_card4 t ht]
    exact ⟨hpA, hpB, hsetA, hsetB, hunion, hlen⟩

  have hLen4_split : ∀ {α : Type} (A B : List α), A.length + B.length = 4 →
      (∃ b₀ b₁ b₂ b₃, A = [] ∧ B = [b₀, b₁, b₂, b₃]) ∨
      (∃ a₀ b₀ b₁ b₂, A = [a₀] ∧ B = [b₀, b₁, b₂]) ∨
      (∃ a₀ a₁ b₀ b₁, A = [a₀, a₁] ∧ B = [b₀, b₁]) ∨
      (∃ a₀ a₁ a₂ b₀, A = [a₀, a₁, a₂] ∧ B = [b₀]) ∨
      (∃ a₀ a₁ a₂ a₃, A = [a₀, a₁, a₂, a₃] ∧ B = []) := by
    intro α A B hlen
    rcases A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩
    · rcases B with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · exact Or.inl ⟨b₀, b₁, b₂, b₃, rfl, rfl⟩
      · simp only [List.length_cons, List.length_nil] at hlen; omega
    · rcases B with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · exact Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, rfl, rfl⟩)
      · simp only [List.length_cons, List.length_nil] at hlen; omega
    · rcases B with _ | ⟨b₀, _ | ⟨b₁, _ | _⟩⟩
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · exact Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₀, b₁, rfl, rfl⟩))
      · simp only [List.length_cons, List.length_nil] at hlen; omega
    · rcases B with _ | ⟨b₀, _ | _⟩
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, rfl, rfl⟩)))
      · simp only [List.length_cons, List.length_nil] at hlen; omega
    · rcases B with _ | _
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, a₂, a₃, rfl, rfl⟩)))
      · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega

  have hTetArms : ∀ t ∈ K'.tets,
      (∃ b₀ b₁ b₂ b₃, LAOf t = [] ∧ LBOf t = [b₀, b₁, b₂, b₃]) ∨
      (∃ a₀ b₀ b₁ b₂, LAOf t = [a₀] ∧ LBOf t = [b₀, b₁, b₂]) ∨
      (∃ a₀ a₁ b₀ b₁, LAOf t = [a₀, a₁] ∧ LBOf t = [b₀, b₁]) ∨
      (∃ a₀ a₁ a₂ b₀, LAOf t = [a₀, a₁, a₂] ∧ LBOf t = [b₀]) ∨
      (∃ a₀ a₁ a₂ a₃, LAOf t = [a₀, a₁, a₂, a₃] ∧ LBOf t = []) :=
    fun t ht => hLen4_split (LAOf t) (LBOf t) (hLALB_props t ht).2.2.2.2.2
  
  have hEmit_card_and_supp : ∀ t ∈ K'.tets,
      ((emitTet t).map tetFinset).Nodup ∧
      ∀ q ∈ emitTet t,
        (tetFinset q).card = 4 ∧ (tetFinset q).biUnion vSupp = tetFinset t := by
    intro t ht
    obtain ⟨hpA, hpB, hsetA, hsetB, hUnionAB, _⟩ := hLALB_props t ht
    have hMemA : ∀ x ∈ LAOf t, x ∈ tetFinset t ∧ x ∈ X₀ :=
      fun x hx => Finset.mem_inter.mp (hsetA ▸ List.mem_toFinset.mpr hx)
    have hMemB : ∀ x ∈ LBOf t, x ∈ tetFinset t ∧ x ∉ X₀ :=
      fun x hx => Finset.mem_sdiff.mp (hsetB ▸ List.mem_toFinset.mpr hx)
    rw [hEmit_eq_map t]
    rcases hTetArms t ht with
      ⟨b₀, b₁, b₂, b₃, hA, hB⟩ |
      ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
      ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
      ⟨a₀, a₁, a₂, a₃, hA, hB⟩
    · rw [hA, hB]; simp [rawEmitOf]
    · have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have hb₀ := hMemB b₀ (by rw [hB]; simp)
      have hb₁ := hMemB b₁ (by rw [hB]; simp)
      have hb₂ := hMemB b₂ (by rw [hB]; simp)
      obtain ⟨hb01, hb02, hb12⟩ := hPw3_iff (hB ▸ hpB)
      have hp0 := hPair_mem_VSet ht ha₀.1 hb₀.1 ha₀.2 hb₀.2
      have hp1 := hPair_mem_VSet ht ha₀.1 hb₁.1 ha₀.2 hb₁.2
      have hp2 := hPair_mem_VSet ht ha₀.1 hb₂.1 ha₀.2 hb₂.2
      have htet_eq : tetFinset t = {a₀, b₀, b₁, b₂} := by
        rw [← hUnionAB, hA, hB, hUnion_1_3]
      rw [hA, hB]; dsimp only [rawEmitOf]
      refine ⟨by simp, ?_⟩
      intro q hq; rw [List.map_singleton, List.mem_singleton] at hq; subst hq
      rw [hOrient_tetFinset]
      refine ⟨hCard4_of_ne
        (hMk_sing_ne_pair ha₀.2 hb₀.2 hp0)
        (hMk_sing_ne_pair ha₀.2 hb₁.2 hp1)
        (hMk_sing_ne_pair ha₀.2 hb₂.2 hp2)
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₀.2 hb₁.2 hp0 hp1 (Or.inr (ne_of_lt hb01)))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₀.2 hb₂.2 hp0 hp2 (Or.inr (ne_of_lt hb02)))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₀.2 hb₂.2 hp1 hp2 (Or.inr (ne_of_lt hb12))), ?_⟩
      change ({mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}} : Finset (Fin nV)).biUnion vSupp = _
      rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk hp0) (hvSupp_mk hp1) (hvSupp_mk hp2),
          htet_eq, hU4_13]
    · have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have ha₁ := hMemA a₁ (by rw [hA]; simp)
      have hb₀ := hMemB b₀ (by rw [hB]; simp)
      have hb₁ := hMemB b₁ (by rw [hB]; simp)
      have ha01 := hPw2_iff (hA ▸ hpA)
      have hb01 := hPw2_iff (hB ▸ hpB)
      have hp00 := hPair_mem_VSet ht ha₀.1 hb₀.1 ha₀.2 hb₀.2
      have hp01 := hPair_mem_VSet ht ha₀.1 hb₁.1 ha₀.2 hb₁.2
      have hp10 := hPair_mem_VSet ht ha₁.1 hb₀.1 ha₁.2 hb₀.2
      have hp11 := hPair_mem_VSet ht ha₁.1 hb₁.1 ha₁.2 hb₁.2
      have htet_eq : tetFinset t = {a₀, a₁, b₀, b₁} := by
        rw [← hUnionAB, hA, hB, hUnion_2_2]
      let T₁ := (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁})
      let T₂ := (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁})
      let T₃ := (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})
      have hm01_not_T2 : mk {a₀, b₁} ∉ tetFinset T₂ := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₁.2 hp01))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₀.2 hb₀.2 hp01 hp00 (Or.inr (ne_of_gt hb01)))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₀.2 hp01 hp10 (Or.inl (ne_of_lt ha01)))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₁.2 hp01 hp11 (Or.inl (ne_of_lt ha01)))
      have hm01_not_T3 : mk {a₀, b₁} ∉ tetFinset T₃ := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₁.2 hp01))
        (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₁.2 hp01))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₀.2 hp01 hp10 (Or.inl (ne_of_lt ha01)))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₁.2 hp01 hp11 (Or.inl (ne_of_lt ha01)))
      have hm00_not_T3 : mk {a₀, b₀} ∉ tetFinset T₃ := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₀.2 hp00))
        (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₀.2 hp00))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₀.2 hp00 hp10 (Or.inl (ne_of_lt ha01)))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₁.2 hp00 hp11 (Or.inl (ne_of_lt ha01)))
      rw [hA, hB]; dsimp only [rawEmitOf]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, hOrient_tetFinset]
        exact hNodup3_of_notMem (by simp [T₁, tetFinset]) hm01_not_T2 hm01_not_T3
          (by simp [T₂, tetFinset]) hm00_not_T3
      · intro q hq
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hOrient_tetFinset]
          refine ⟨hCard4_of_ne
            (hMk_sing_ne_pair ha₀.2 hb₀.2 hp00) (hMk_sing_ne_pair ha₀.2 hb₁.2 hp01)
            (hMk_sing_ne_pair ha₀.2 hb₁.2 hp11)
            (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₀.2 hb₁.2 hp00 hp01 (Or.inr (ne_of_lt hb01)))
            (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₁.2 hp00 hp11 (Or.inl (ne_of_lt ha01)))
            (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₁.2 hp01 hp11 (Or.inl (ne_of_lt ha01))), ?_⟩
          change ({mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}} : Finset (Fin nV)).biUnion vSupp = _
          rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk hp00) (hvSupp_mk hp01) (hvSupp_mk hp11),
              htet_eq, hU4_T1]
        · rw [hOrient_tetFinset]
          refine ⟨hCard4_of_ne
            (hMk_sing_ne_pair ha₀.2 hb₀.2 hp00) (hMk_sing_ne_pair ha₀.2 hb₀.2 hp10)
            (hMk_sing_ne_pair ha₀.2 hb₁.2 hp11)
            (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₀.2 hp00 hp10 (Or.inl (ne_of_lt ha01)))
            (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₁.2 hp00 hp11 (Or.inl (ne_of_lt ha01)))
            (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₁.2 hb₁.2 hp10 hp11 (Or.inr (ne_of_lt hb01))), ?_⟩
          change ({mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}} : Finset (Fin nV)).biUnion vSupp = _
          rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk hp00) (hvSupp_mk hp10) (hvSupp_mk hp11),
              htet_eq, hU4_T2]
        · rw [hOrient_tetFinset]
          refine ⟨hCard4_of_ne
            (hMk_sing_ne ha₀.2 ha₁.2 (ne_of_lt ha01)) (hMk_sing_ne_pair ha₀.2 hb₀.2 hp10)
            (hMk_sing_ne_pair ha₀.2 hb₁.2 hp11) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp10)
            (hMk_sing_ne_pair ha₁.2 hb₁.2 hp11)
            (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₁.2 hb₁.2 hp10 hp11 (Or.inr (ne_of_lt hb01))), ?_⟩
          change ({mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁}} : Finset (Fin nV)).biUnion vSupp = _
          rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk (hSing_mem_VSet ha₁.2))
              (hvSupp_mk hp10) (hvSupp_mk hp11), htet_eq, hU4_T3]
    · have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have ha₁ := hMemA a₁ (by rw [hA]; simp)
      have ha₂ := hMemA a₂ (by rw [hA]; simp)
      have hb₀ := hMemB b₀ (by rw [hB]; simp)
      obtain ⟨ha01, ha02, ha12⟩ := hPw3_iff (hA ▸ hpA)
      have hp0 := hPair_mem_VSet ht ha₀.1 hb₀.1 ha₀.2 hb₀.2
      have hp1 := hPair_mem_VSet ht ha₁.1 hb₀.1 ha₁.2 hb₀.2
      have hp2 := hPair_mem_VSet ht ha₂.1 hb₀.1 ha₂.2 hb₀.2
      have htet_eq : tetFinset t = {a₀, a₁, a₂, b₀} := by
        rw [← hUnionAB, hA, hB, hUnion_3_1]
      let P₁ := (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀})
      let P₂ := (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀})
      let P₃ := (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})
      have ha2_not_P2 : mk {a₂} ∉ tetFinset P₂ := hNotMem4
        (hMk_sing_ne ha₂.2 ha₀.2 (ne_of_gt ha02)) (hMk_sing_ne ha₂.2 ha₁.2 (ne_of_gt ha12))
        (hMk_sing_ne_pair ha₂.2 hb₀.2 hp1) (hMk_sing_ne_pair ha₂.2 hb₀.2 hp2)
      have ha2_not_P3 : mk {a₂} ∉ tetFinset P₃ := hNotMem4
        (hMk_sing_ne ha₂.2 ha₀.2 (ne_of_gt ha02)) (hMk_sing_ne_pair ha₂.2 hb₀.2 hp0)
        (hMk_sing_ne_pair ha₂.2 hb₀.2 hp1) (hMk_sing_ne_pair ha₂.2 hb₀.2 hp2)
      have ha1_not_P3 : mk {a₁} ∉ tetFinset P₃ := hNotMem4
        (hMk_sing_ne ha₁.2 ha₀.2 (ne_of_gt ha01)) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp0)
        (hMk_sing_ne_pair ha₁.2 hb₀.2 hp1) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp2)
      rw [hA, hB]; dsimp only [rawEmitOf]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, hOrient_tetFinset]
        exact hNodup3_of_notMem (by simp [P₁, tetFinset]) ha2_not_P2 ha2_not_P3
          (by simp [P₂, tetFinset]) ha1_not_P3
      · intro q hq
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rw [hOrient_tetFinset]
          refine ⟨hCard4_of_ne
            (hMk_sing_ne ha₀.2 ha₁.2 (ne_of_lt ha01)) (hMk_sing_ne ha₀.2 ha₂.2 (ne_of_lt ha02))
            (hMk_sing_ne_pair ha₀.2 hb₀.2 hp2) (hMk_sing_ne ha₁.2 ha₂.2 (ne_of_lt ha12))
            (hMk_sing_ne_pair ha₁.2 hb₀.2 hp2) (hMk_sing_ne_pair ha₂.2 hb₀.2 hp2), ?_⟩
          change ({mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}} : Finset (Fin nV)).biUnion vSupp = _
          rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk (hSing_mem_VSet ha₁.2))
              (hvSupp_mk (hSing_mem_VSet ha₂.2)) (hvSupp_mk hp2), htet_eq, hU4_P1]
        · rw [hOrient_tetFinset]
          refine ⟨hCard4_of_ne
            (hMk_sing_ne ha₀.2 ha₁.2 (ne_of_lt ha01)) (hMk_sing_ne_pair ha₀.2 hb₀.2 hp1)
            (hMk_sing_ne_pair ha₀.2 hb₀.2 hp2) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp1)
            (hMk_sing_ne_pair ha₁.2 hb₀.2 hp2)
            (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₂.2 hb₀.2 hp1 hp2 (Or.inl (ne_of_lt ha12))), ?_⟩
          change ({mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}} : Finset (Fin nV)).biUnion vSupp = _
          rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk (hSing_mem_VSet ha₁.2))
              (hvSupp_mk hp1) (hvSupp_mk hp2), htet_eq, hU4_P2]
        · rw [hOrient_tetFinset]
          refine ⟨hCard4_of_ne
            (hMk_sing_ne_pair ha₀.2 hb₀.2 hp0) (hMk_sing_ne_pair ha₀.2 hb₀.2 hp1)
            (hMk_sing_ne_pair ha₀.2 hb₀.2 hp2)
            (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₀.2 hp0 hp1 (Or.inl (ne_of_lt ha01)))
            (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₂.2 hb₀.2 hp0 hp2 (Or.inl (ne_of_lt ha02)))
            (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₂.2 hb₀.2 hp1 hp2 (Or.inl (ne_of_lt ha12))), ?_⟩
          change ({mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀}} : Finset (Fin nV)).biUnion vSupp = _
          rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk hp0) (hvSupp_mk hp1) (hvSupp_mk hp2),
              htet_eq, hU4_P3]
    · have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have ha₁ := hMemA a₁ (by rw [hA]; simp)
      have ha₂ := hMemA a₂ (by rw [hA]; simp)
      have ha₃ := hMemA a₃ (by rw [hA]; simp)
      obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23⟩ := hPw4_iff (hA ▸ hpA)
      have htet_eq : tetFinset t = {a₀, a₁, a₂, a₃} := by
        rw [← hUnionAB, hA, hB, hUnion_4_0]
      rw [hA, hB]; dsimp only [rawEmitOf]
      refine ⟨by simp, ?_⟩
      intro q hq; rw [List.map_singleton, List.mem_singleton] at hq; subst hq
      rw [hOrient_tetFinset]
      refine ⟨hCard4_of_ne
        (hMk_sing_ne ha₀.2 ha₁.2 (ne_of_lt ha01)) (hMk_sing_ne ha₀.2 ha₂.2 (ne_of_lt ha02))
        (hMk_sing_ne ha₀.2 ha₃.2 (ne_of_lt ha03)) (hMk_sing_ne ha₁.2 ha₂.2 (ne_of_lt ha12))
        (hMk_sing_ne ha₁.2 ha₃.2 (ne_of_lt ha13)) (hMk_sing_ne ha₂.2 ha₃.2 (ne_of_lt ha23)), ?_⟩
      change ({mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃}} : Finset (Fin nV)).biUnion vSupp = _
      rw [hBiU4_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk (hSing_mem_VSet ha₁.2))
          (hvSupp_mk (hSing_mem_VSet ha₂.2)) (hvSupp_mk (hSing_mem_VSet ha₃.2)), htet_eq, hU4_40]

  have hCard4 : ∀ q ∈ tetsV, (tetFinset q).card = 4 := by
    intro q hq
    rcases List.mem_flatMap.mp hq with ⟨t, ht, hqt⟩
    exact ((hEmit_card_and_supp t ht).2 q hqt).1

  have hNodup : (tetsV.map tetFinset).Nodup := by
    dsimp only [tetsV]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t ht => (hEmit_card_and_supp t ht).1, ?_⟩
    have hK_nd : K'.tets.Nodup := List.Nodup.of_map tetFinset hK_nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij S hSi hSj
    have ht_ne : K'.tets[i] ≠ K'.tets[j] :=
      fun hEq => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hK_nd).mp hEq)
    have ht_set_ne : tetFinset K'.tets[i] ≠ tetFinset K'.tets[j] :=
      fun hEq => ht_ne (List.inj_on_of_nodup_map hK_nodup (List.getElem_mem hi) (List.getElem_mem hj) hEq)
    rcases List.mem_map.mp hSi with ⟨q₁, hq₁, rfl⟩
    rcases List.mem_map.mp hSj with ⟨q₂, hq₂, hS_eq⟩
    have hrec₁ := ((hEmit_card_and_supp _ (List.getElem_mem hi)).2 q₁ hq₁).2
    have hrec₂ := ((hEmit_card_and_supp _ (List.getElem_mem hj)).2 q₂ hq₂).2
    rw [← hS_eq, hrec₂] at hrec₁
    exact ht_set_ne hrec₁.symm

  have hTop_tet : ∀ t ∈ K'.tets, (∃ a ∈ tetFinset t, a ∈ X₀) →
      ∃ q ∈ emitTet t, ∀ x ∈ tetFinset t, x ∈ X₀ → mk {x} ∈ tetFinset q := by
    intro t ht ⟨a_wit, ha_wit_t, ha_wit_X⟩
    obtain ⟨_, _, hsetA, _, _⟩ := hLALB_props t ht
    have hInLA : ∀ x ∈ tetFinset t, x ∈ X₀ → x ∈ LAOf t :=
      fun x hxt hxX => List.mem_toFinset.mp (hsetA.symm ▸ Finset.mem_inter.mpr ⟨hxt, hxX⟩)
    have ha_in_LA := hInLA a_wit ha_wit_t ha_wit_X
    rw [hEmit_eq_map t]
    rcases hTetArms t ht with
      ⟨b₀, b₁, b₂, b₃, hA, _⟩ |
      ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
      ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
      ⟨a₀, a₁, a₂, a₃, hA, hB⟩
    · rw [hA] at ha_in_LA; simp at ha_in_LA
    · rw [hA, hB]
      refine ⟨orientTet t (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂}), by simp [rawEmitOf], ?_⟩
      intro x hxt hxX; rw [hOrient_tetFinset]
      have hx := hInLA x hxt hxX; rw [hA, List.mem_singleton] at hx; subst hx; simp [tetFinset]
    · rw [hA, hB]
      refine ⟨orientTet t (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁}), by simp [rawEmitOf], ?_⟩
      intro x hxt hxX; rw [hOrient_tetFinset]
      have hx := hInLA x hxt hxX; rw [hA] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [tetFinset]
    · rw [hA, hB]
      refine ⟨orientTet t (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}), by simp [rawEmitOf], ?_⟩
      intro x hxt hxX; rw [hOrient_tetFinset]
      have hx := hInLA x hxt hxX; rw [hA] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [tetFinset]
    · rw [hA, hB]
      refine ⟨orientTet t (mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃}), by simp [rawEmitOf], ?_⟩
      intro x hxt hxX; rw [hOrient_tetFinset]
      have hx := hInLA x hxt hxX; rw [hA] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [tetFinset]

  have hMid_tet : ∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t,
      a ∈ X₀ → b ∉ X₀ →
      ∃ q ∈ emitTet t,
        (∃ a₀ ∈ tetFinset t, a₀ ∈ X₀ ∧ mk {a₀} ∈ tetFinset q) ∧
        mk {a, b} ∈ tetFinset q := by
    intro t ht a ha_t b hb_t ha_X hb_X
    obtain ⟨_, _, hsetA, hsetB, _⟩ := hLALB_props t ht
    have ha_LA : a ∈ LAOf t := List.mem_toFinset.mp (hsetA.symm ▸ Finset.mem_inter.mpr ⟨ha_t, ha_X⟩)
    have hb_LB : b ∈ LBOf t := List.mem_toFinset.mp (hsetB.symm ▸ Finset.mem_sdiff.mpr ⟨hb_t, hb_X⟩)
    have hMemA : ∀ x ∈ LAOf t, x ∈ tetFinset t ∧ x ∈ X₀ :=
      fun x hx => Finset.mem_inter.mp (hsetA ▸ List.mem_toFinset.mpr hx)
    rw [hEmit_eq_map t]
    rcases hTetArms t ht with
      ⟨b₀, b₁, b₂, b₃, hA, _⟩ |
      ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
      ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
      ⟨a₀, a₁, a₂, a₃, _, hB⟩
    · rw [hA] at ha_LA; simp at ha_LA
    · have ha₀ := hMemA a₀ (by rw [hA]; simp)
      rw [hA, List.mem_singleton] at ha_LA; subst ha_LA
      rw [hA, hB]; rw [hB] at hb_LB
      refine ⟨orientTet t (mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a, b₂}), by simp [rawEmitOf], ?_⟩
      rw [hOrient_tetFinset]
      refine ⟨⟨a, ha₀.1, ha₀.2, by simp [tetFinset]⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_LB
      rcases hb_LB with rfl | rfl | rfl <;> simp [tetFinset]
    · have ha₀ := hMemA a₀ (by rw [hA]; simp)
      rw [hA, hB]
      rw [hA] at ha_LA; rw [hB] at hb_LB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_LA hb_LB
      rcases ha_LA with rfl | rfl <;> rcases hb_LB with rfl | rfl
      · refine ⟨orientTet t (mk {a}, mk {a, b}, mk {a, b₁}, mk {a₁, b₁}), by simp [rawEmitOf], ?_⟩
        rw [hOrient_tetFinset]; exact ⟨⟨a, ha₀.1, ha₀.2, by simp [tetFinset]⟩, by simp [tetFinset]⟩
      · refine ⟨orientTet t (mk {a}, mk {a, b₀}, mk {a, b}, mk {a₁, b}), by simp [rawEmitOf], ?_⟩
        rw [hOrient_tetFinset]; exact ⟨⟨a, ha₀.1, ha₀.2, by simp [tetFinset]⟩, by simp [tetFinset]⟩
      · refine ⟨orientTet t (mk {a₀}, mk {a₀, b}, mk {a, b}, mk {a, b₁}), by simp [rawEmitOf], ?_⟩
        rw [hOrient_tetFinset]; exact ⟨⟨a₀, ha₀.1, ha₀.2, by simp [tetFinset]⟩, by simp [tetFinset]⟩
      · refine ⟨orientTet t (mk {a₀}, mk {a₀, b₀}, mk {a₀, b}, mk {a, b}), by simp [rawEmitOf], ?_⟩
        rw [hOrient_tetFinset]; exact ⟨⟨a₀, ha₀.1, ha₀.2, by simp [tetFinset]⟩, by simp [tetFinset]⟩
    · have ha₀ := hMemA a₀ (by rw [hA]; simp)
      rw [hB, List.mem_singleton] at hb_LB; subst hb_LB
      rw [hA, hB]; rw [hA] at ha_LA
      refine ⟨orientTet t (mk {a₀}, mk {a₀, b}, mk {a₁, b}, mk {a₂, b}), by simp [rawEmitOf], ?_⟩
      rw [hOrient_tetFinset]
      refine ⟨⟨a₀, ha₀.1, ha₀.2, by simp [tetFinset]⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_LA
      rcases ha_LA with rfl | rfl | rfl <;> simp [tetFinset]
    · rw [hB] at hb_LB; simp at hb_LB

  have hNonOrphan : ∀ v : Fin nV, ∃ q ∈ tetsV, v ∈ tetFinset q := by
    intro v
    have hv_eq := (hmk_vSupp v).symm
    rcases hVSet_cases (hvSupp_mem v) with ⟨a, haX, hs⟩ | ⟨a, haX, b, hbX, ⟨t, ht, hat, hbt⟩, hs⟩
    · obtain ⟨t, ht, hat⟩ := hK_nonorph a
      obtain ⟨q, hq, hmem⟩ := hTop_tet t ht ⟨a, hat, haX⟩
      exact ⟨q, List.mem_flatMap.mpr ⟨t, ht, hq⟩, by rw [hv_eq, hs]; exact hmem a hat haX⟩
    · obtain ⟨q, hq, _, hmem⟩ := hMid_tet t ht a hat b hbt haX hbX
      exact ⟨q, List.mem_flatMap.mpr ⟨t, ht, hq⟩, by rw [hv_eq, hs]; exact hmem⟩

  have hTetsNe : tetsV ≠ [] := by
    let u₀ : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
    obtain ⟨q, hq, _⟩ := hNonOrphan (mk {f' u₀})
    exact List.ne_nil_of_mem hq
  
  have hDet : ∀ v : Fin nV, ∀ q ∈ tetsV, v ∈ tetFinset q →
      0 < det3Vec (starPosV v q.2.1 - starPosV v q.1)
        (starPosV v q.2.2.1 - starPosV v q.1)
        (starPosV v q.2.2.2 - starPosV v q.1) := by
    intro v q hq hv_q
    rcases List.mem_flatMap.mp hq with ⟨t, ht, hqt⟩
    obtain ⟨u₀, u₁, u₂, u₃⟩ := t
    obtain ⟨hu01, hu02, hu03, hu12, hu13, hu23⟩ :=
      hNe_of_card4 (show ({u₀, u₁, u₂, u₃} : Finset (Fin K'.n)).card = 4 from hK_card4 (u₀, u₁, u₂, u₃) ht)
    let Φ_vert : Fin K'.n → R3 := fun i =>
      BraidClosure.mkR3 (if i = u₁ then 1 else 0) (if i = u₂ then 1 else 0) (if i = u₃ then 1 else 0)
    have hΦ_avg : ∀ u : Fin nV,
        tetCoord (u₀, u₁, u₂, u₃) u = ((vSupp u).card : ℝ)⁻¹ • ∑ i ∈ vSupp u, Φ_vert i := by
      intro u; ext k
      simp only [hTetCoord_def, Φ_vert, PiLp.smul_apply, smul_eq_mul]
      have hsum_app : ∀ s : Finset (Fin K'.n),
          (∑ i ∈ s, Φ_vert i) k = ∑ i ∈ s, (Φ_vert i) k := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons x s' _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
      rw [hsum_app]
      fin_cases k <;> {
        dsimp only [BraidClosure.mkR3, Φ_vert]
        simp only [↓reduceIte, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Finset.sum_ite_eq',
          mul_ite, mul_one, mul_zero] }
    have hΦ_sing : ∀ {x : Fin K'.n}, x ∈ X₀ → tetCoord (u₀, u₁, u₂, u₃) (mk {x}) = Φ_vert x := by
      intro x hx
      rw [hΦ_avg, hvSupp_mk (hSing_mem_VSet hx), Finset.card_singleton, Nat.cast_one,
          inv_one, one_smul, Finset.sum_singleton]
    have hΦ_pair : ∀ {a b : Fin K'.n}, ({a, b} : Finset (Fin K'.n)) ∈ VSet → a ≠ b →
        tetCoord (u₀, u₁, u₂, u₃) (mk {a, b}) = (2 : ℝ)⁻¹ • (Φ_vert a + Φ_vert b) := by
      intro a b hp hab
      rw [hΦ_avg, hvSupp_mk hp, Finset.card_pair hab, Nat.cast_two, Finset.sum_pair hab]
    have hΦ_vert_det1 : det3Vec (Φ_vert u₁ - Φ_vert u₀) (Φ_vert u₂ - Φ_vert u₀)
        (Φ_vert u₃ - Φ_vert u₀) = 1 := by
      unfold det3Vec
      have h0 : ∀ i : Fin K'.n, Φ_vert i 0 = if i = u₁ then 1 else 0 := fun _ => rfl
      have h1 : ∀ i : Fin K'.n, Φ_vert i 1 = if i = u₂ then 1 else 0 := fun _ => rfl
      have h2 : ∀ i : Fin K'.n, Φ_vert i 2 = if i = u₃ then 1 else 0 := fun _ => rfl
      simp only [PiLp.sub_apply, h0, h1, h2, ↓reduceIte,
        hu01, hu02, hu03, hu12, hu13, hu23,
        Ne.symm hu12, Ne.symm hu13, Ne.symm hu23]
      norm_num
    have hBasis_ne : ∀ w₀ w₁ w₂ w₃ : Fin K'.n,
        ({w₀, w₁, w₂, w₃} : Finset (Fin K'.n)) = {u₀, u₁, u₂, u₃} →
        det3Vec (Φ_vert w₁ - Φ_vert w₀) (Φ_vert w₂ - Φ_vert w₀) (Φ_vert w₃ - Φ_vert w₀) ≠ 0 := by
      intro w₀ w₁ w₂ w₃ hEq hZero
      let e₁ := Φ_vert w₁ - Φ_vert w₀; let e₂ := Φ_vert w₂ - Φ_vert w₀; let e₃ := Φ_vert w₃ - Φ_vert w₀
      have hSpan : ∀ x ∈ ({u₀, u₁, u₂, u₃} : Finset (Fin K'.n)),
          ∃ c₁ c₂ c₃ : ℝ, Φ_vert x - Φ_vert w₀ = c₁ • e₁ + c₂ • e₂ + c₃ • e₃ := by
        intro x hx; rw [← hEq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, 0, by simp⟩
        · exact ⟨1, 0, 0, by simp [e₁]⟩
        · exact ⟨0, 1, 0, by simp [e₂]⟩
        · exact ⟨0, 0, 1, by simp [e₃]⟩
      obtain ⟨c₀₁, c₀₂, c₀₃, hc₀⟩ := hSpan u₀ (by simp)
      obtain ⟨c₁₁, c₁₂, c₁₃, hc₁⟩ := hSpan u₁ (by simp)
      obtain ⟨c₂₁, c₂₂, c₂₃, hc₂⟩ := hSpan u₂ (by simp)
      obtain ⟨c₃₁, c₃₂, c₃₃, hc₃⟩ := hSpan u₃ (by simp)
      have hd₁ : Φ_vert u₁ - Φ_vert u₀ = (c₁₁ - c₀₁) • e₁ + (c₁₂ - c₀₂) • e₂ + (c₁₃ - c₀₃) • e₃ := by
        calc Φ_vert u₁ - Φ_vert u₀ = (Φ_vert u₁ - Φ_vert w₀) - (Φ_vert u₀ - Φ_vert w₀) := by abel
          _ = _ := by rw [hc₁, hc₀]; ext k; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
      have hd₂ : Φ_vert u₂ - Φ_vert u₀ = (c₂₁ - c₀₁) • e₁ + (c₂₂ - c₀₂) • e₂ + (c₂₃ - c₀₃) • e₃ := by
        calc Φ_vert u₂ - Φ_vert u₀ = (Φ_vert u₂ - Φ_vert w₀) - (Φ_vert u₀ - Φ_vert w₀) := by abel
          _ = _ := by rw [hc₂, hc₀]; ext k; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
      have hd₃ : Φ_vert u₃ - Φ_vert u₀ = (c₃₁ - c₀₁) • e₁ + (c₃₂ - c₀₂) • e₂ + (c₃₃ - c₀₃) • e₃ := by
        calc Φ_vert u₃ - Φ_vert u₀ = (Φ_vert u₃ - Φ_vert w₀) - (Φ_vert u₀ - Φ_vert w₀) := by abel
          _ = _ := by rw [hc₃, hc₀]; ext k; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
      rw [hd₁, hd₂, hd₃, hDet_lin_comb, hZero, mul_zero] at hΦ_vert_det1
      norm_num at hΦ_vert_det1

    let Φ_t := tetCoord (u₀, u₁, u₂, u₃)
    let hOrient_pos := hOrient_pos_gen (u₀, u₁, u₂, u₃)

    have hDet_rel_pos : 0 < det3Vec (Φ_t q.2.1 - Φ_t q.1) (Φ_t q.2.2.1 - Φ_t q.1)
        (Φ_t q.2.2.2 - Φ_t q.1) := by
      obtain ⟨_, _, hsetA, hsetB, hUnionAB, _⟩ := hLALB_props (u₀, u₁, u₂, u₃) ht
      have hMemA : ∀ x ∈ LAOf (u₀, u₁, u₂, u₃), x ∈ tetFinset (u₀, u₁, u₂, u₃) ∧ x ∈ X₀ :=
        fun x hx => Finset.mem_inter.mp (hsetA ▸ List.mem_toFinset.mpr hx)
      have hMemB : ∀ x ∈ LBOf (u₀, u₁, u₂, u₃), x ∈ tetFinset (u₀, u₁, u₂, u₃) ∧ x ∉ X₀ :=
        fun x hx => Finset.mem_sdiff.mp (hsetB ▸ List.mem_toFinset.mpr hx)
      have hqt_raw := hqt; rw [hEmit_eq_map] at hqt_raw
      rcases hTetArms (u₀, u₁, u₂, u₃) ht with
        ⟨b₀, b₁, b₂, b₃, hA, hB⟩ |
        ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
        ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
        ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
        ⟨a₀, a₁, a₂, a₃, hA, hB⟩
      · rw [hA, hB] at hqt_raw; simp [rawEmitOf] at hqt_raw
      · have ha₀ := hMemA a₀ (by rw [hA]; simp)
        have hb₀ := hMemB b₀ (by rw [hB]; simp); have hb₁ := hMemB b₁ (by rw [hB]; simp)
        have hb₂ := hMemB b₂ (by rw [hB]; simp)
        have hp0 := hPair_mem_VSet ht ha₀.1 hb₀.1 ha₀.2 hb₀.2
        have hp1 := hPair_mem_VSet ht ha₀.1 hb₁.1 ha₀.2 hb₁.2
        have hp2 := hPair_mem_VSet ht ha₀.1 hb₂.1 ha₀.2 hb₂.2
        have hab0 : a₀ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₀.2)
        have hab1 : a₀ ≠ b₁ := fun h => hb₁.2 (h ▸ ha₀.2)
        have hab2 : a₀ ≠ b₂ := fun h => hb₂.2 (h ▸ ha₀.2)
        have hDne : det3Vec (Φ_vert b₀ - Φ_vert a₀) (Φ_vert b₁ - Φ_vert a₀) (Φ_vert b₂ - Φ_vert a₀) ≠ 0 := by
          refine hBasis_ne a₀ b₀ b₁ b₂ ?_
          change _ = tetFinset (u₀, u₁, u₂, u₃)
          rw [← hUnionAB, hA, hB, hUnion_1_3]
        rw [hA, hB] at hqt_raw; dsimp only [rawEmitOf] at hqt_raw
        rw [List.map_singleton, List.mem_singleton] at hqt_raw; subst hqt_raw
        apply hOrient_pos; dsimp only
        rw [hΦ_sing ha₀.2, hΦ_pair hp0 hab0, hΦ_pair hp1 hab1, hΦ_pair hp2 hab2]
        let e₁ := Φ_vert b₀ - Φ_vert a₀; let e₂ := Φ_vert b₁ - Φ_vert a₀; let e₃ := Φ_vert b₂ - Φ_vert a₀
        rw [show (2 : ℝ)⁻¹ • (Φ_vert a₀ + Φ_vert b₀) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (0 : ℝ) • e₂ + (0 : ℝ) • e₃ by
              ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
            show (2 : ℝ)⁻¹ • (Φ_vert a₀ + Φ_vert b₁) - Φ_vert a₀ = (0 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (0 : ℝ) • e₃ by
              ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
            show (2 : ℝ)⁻¹ • (Φ_vert a₀ + Φ_vert b₂) - Φ_vert a₀ = (0 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
              ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
            hDet_lin_comb]
        exact mul_ne_zero (by norm_num) hDne
      · have ha₀ := hMemA a₀ (by rw [hA]; simp); have ha₁ := hMemA a₁ (by rw [hA]; simp)
        have hb₀ := hMemB b₀ (by rw [hB]; simp); have hb₁ := hMemB b₁ (by rw [hB]; simp)
        have hp00 := hPair_mem_VSet ht ha₀.1 hb₀.1 ha₀.2 hb₀.2
        have hp01 := hPair_mem_VSet ht ha₀.1 hb₁.1 ha₀.2 hb₁.2
        have hp10 := hPair_mem_VSet ht ha₁.1 hb₀.1 ha₁.2 hb₀.2
        have hp11 := hPair_mem_VSet ht ha₁.1 hb₁.1 ha₁.2 hb₁.2
        have hab00 : a₀ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₀.2)
        have hab01 : a₀ ≠ b₁ := fun h => hb₁.2 (h ▸ ha₀.2)
        have hab10 : a₁ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₁.2)
        have hab11 : a₁ ≠ b₁ := fun h => hb₁.2 (h ▸ ha₁.2)
        have hDne : det3Vec (Φ_vert a₁ - Φ_vert a₀) (Φ_vert b₀ - Φ_vert a₀) (Φ_vert b₁ - Φ_vert a₀) ≠ 0 := by
          refine hBasis_ne a₀ a₁ b₀ b₁ ?_
          change _ = tetFinset (u₀, u₁, u₂, u₃)
          rw [← hUnionAB, hA, hB, hUnion_2_2]
        let e₁ := Φ_vert a₁ - Φ_vert a₀; let e₂ := Φ_vert b₀ - Φ_vert a₀; let e₃ := Φ_vert b₁ - Φ_vert a₀
        rw [hA, hB] at hqt_raw; dsimp only [rawEmitOf] at hqt_raw
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hqt_raw
        rcases hqt_raw with rfl | rfl | rfl
        · apply hOrient_pos; dsimp only
          rw [hΦ_sing ha₀.2, hΦ_pair hp00 hab00, hΦ_pair hp01 hab01, hΦ_pair hp11 hab11,
              show (2 : ℝ)⁻¹ • (Φ_vert a₀ + Φ_vert b₀) - Φ_vert a₀ = (0 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₀ + Φ_vert b₁) - Φ_vert a₀ = (0 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₁ + Φ_vert b₁) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              hDet_lin_comb]
          exact mul_ne_zero (by norm_num) hDne
        · apply hOrient_pos; dsimp only
          rw [hΦ_sing ha₀.2, hΦ_pair hp00 hab00, hΦ_pair hp10 hab10, hΦ_pair hp11 hab11,
              show (2 : ℝ)⁻¹ • (Φ_vert a₀ + Φ_vert b₀) - Φ_vert a₀ = (0 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₁ + Φ_vert b₀) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₁ + Φ_vert b₁) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              hDet_lin_comb]
          exact mul_ne_zero (by norm_num) hDne
        · apply hOrient_pos; dsimp only
          rw [hΦ_sing ha₀.2, hΦ_sing ha₁.2, hΦ_pair hp10 hab10, hΦ_pair hp11 hab11,
              show Φ_vert a₁ - Φ_vert a₀ = (1 : ℝ) • e₁ + (0 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₁ + Φ_vert b₀) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₁ + Φ_vert b₁) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              hDet_lin_comb]
          exact mul_ne_zero (by norm_num) hDne
      · have ha₀ := hMemA a₀ (by rw [hA]; simp); have ha₁ := hMemA a₁ (by rw [hA]; simp)
        have ha₂ := hMemA a₂ (by rw [hA]; simp); have hb₀ := hMemB b₀ (by rw [hB]; simp)
        have hp0 := hPair_mem_VSet ht ha₀.1 hb₀.1 ha₀.2 hb₀.2
        have hp1 := hPair_mem_VSet ht ha₁.1 hb₀.1 ha₁.2 hb₀.2
        have hp2 := hPair_mem_VSet ht ha₂.1 hb₀.1 ha₂.2 hb₀.2
        have hab0 : a₀ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₀.2)
        have hab1 : a₁ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₁.2)
        have hab2 : a₂ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₂.2)
        have hDne : det3Vec (Φ_vert a₁ - Φ_vert a₀) (Φ_vert a₂ - Φ_vert a₀) (Φ_vert b₀ - Φ_vert a₀) ≠ 0 := by
          refine hBasis_ne a₀ a₁ a₂ b₀ ?_
          change _ = tetFinset (u₀, u₁, u₂, u₃)
          rw [← hUnionAB, hA, hB, hUnion_3_1]
        let e₁ := Φ_vert a₁ - Φ_vert a₀; let e₂ := Φ_vert a₂ - Φ_vert a₀; let e₃ := Φ_vert b₀ - Φ_vert a₀
        rw [hA, hB] at hqt_raw; dsimp only [rawEmitOf] at hqt_raw
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hqt_raw
        rcases hqt_raw with rfl | rfl | rfl
        · apply hOrient_pos; dsimp only
          rw [hΦ_sing ha₀.2, hΦ_sing ha₁.2, hΦ_sing ha₂.2, hΦ_pair hp2 hab2,
              show Φ_vert a₁ - Φ_vert a₀ = (1 : ℝ) • e₁ + (0 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              show Φ_vert a₂ - Φ_vert a₀ = (0 : ℝ) • e₁ + (1 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₂ + Φ_vert b₀) - Φ_vert a₀ = (0 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              hDet_lin_comb]
          exact mul_ne_zero (by norm_num) hDne
        · apply hOrient_pos; dsimp only
          rw [hΦ_sing ha₀.2, hΦ_sing ha₁.2, hΦ_pair hp1 hab1, hΦ_pair hp2 hab2,
              show Φ_vert a₁ - Φ_vert a₀ = (1 : ℝ) • e₁ + (0 : ℝ) • e₂ + (0 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₁ + Φ_vert b₀) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₂ + Φ_vert b₀) - Φ_vert a₀ = (0 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring,
              hDet_lin_comb]
          exact mul_ne_zero (by norm_num) hDne
        · apply hOrient_pos; dsimp only
          rw [hΦ_sing ha₀.2, hΦ_pair hp0 hab0, hΦ_pair hp1 hab1, hΦ_pair hp2 hab2,
              show (2 : ℝ)⁻¹ • (Φ_vert a₀ + Φ_vert b₀) - Φ_vert a₀ = (0 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₁ + Φ_vert b₀) - Φ_vert a₀ = (1/2 : ℝ) • e₁ + (0 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              show (2 : ℝ)⁻¹ • (Φ_vert a₂ + Φ_vert b₀) - Φ_vert a₀ = (0 : ℝ) • e₁ + (1/2 : ℝ) • e₂ + (1/2 : ℝ) • e₃ by
                ext k; simp [e₁, e₂, e₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring,
              hDet_lin_comb]
          exact mul_ne_zero (by norm_num) hDne
      · have ha₀ := hMemA a₀ (by rw [hA]; simp); have ha₁ := hMemA a₁ (by rw [hA]; simp)
        have ha₂ := hMemA a₂ (by rw [hA]; simp); have ha₃ := hMemA a₃ (by rw [hA]; simp)
        have hDne : det3Vec (Φ_vert a₁ - Φ_vert a₀) (Φ_vert a₂ - Φ_vert a₀) (Φ_vert a₃ - Φ_vert a₀) ≠ 0 := by
          refine hBasis_ne a₀ a₁ a₂ a₃ ?_
          change _ = tetFinset (u₀, u₁, u₂, u₃)
          rw [← hUnionAB, hA, hB, hUnion_4_0]
        rw [hA, hB] at hqt_raw; dsimp only [rawEmitOf] at hqt_raw
        rw [List.map_singleton, List.mem_singleton] at hqt_raw; subst hqt_raw
        apply hOrient_pos; dsimp only
        rw [hΦ_sing ha₀.2, hΦ_sing ha₁.2, hΦ_sing ha₂.2, hΦ_sing ha₃.2]
        exact hDne

    have hq_supp : (tetFinset q).biUnion vSupp = {u₀, u₁, u₂, u₃} :=
      ((hEmit_card_and_supp (u₀, u₁, u₂, u₃) ht).2 q hqt).2
    let p := K'.starPos (aX v)
    have haX_in_t : aX v ∈ tetFinset (u₀, u₁, u₂, u₃) := by
      change aX v ∈ ({u₀, u₁, u₂, u₃} : Finset (Fin K'.n))
      rw [← hq_supp, Finset.mem_biUnion]
      exact ⟨v, hv_q, (haX_mem v).1⟩
    have hStar_u : ∀ u ∈ tetFinset q,
        starPosV v u = p u₀ + (Φ_t u 0) • (p u₁ - p u₀) +
          (Φ_t u 1) • (p u₂ - p u₀) + (Φ_t u 2) • (p u₃ - p u₀) := by
      intro u hu
      have hs_sub : vSupp u ⊆ {u₀, u₁, u₂, u₃} := by
        intro x hx; rw [← hq_supp, Finset.mem_biUnion]; exact ⟨u, hu, hx⟩
      let c : Fin K'.n → ℝ := fun i => if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0
      have hc_nonempty : ((vSupp u).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hvSupp_nonempty u))
      have hc_sum1 : ∑ i ∈ ({u₀, u₁, u₂, u₃} : Finset (Fin K'.n)), c i = 1 := by
        rw [← Finset.sum_subset hs_sub (fun x _ hxs => by simp [c, hxs]),
            Finset.sum_congr rfl (fun x hx => show c x = ((vSupp u).card : ℝ)⁻¹ from if_pos hx),
            Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_nonempty]
      have hc4 : c u₀ + c u₁ + c u₂ + c u₃ = 1 := by
        rw [Finset.sum_insert (by simp [hu01, hu02, hu03]),
            Finset.sum_insert (by simp [hu12, hu13]),
            Finset.sum_insert (by simp [hu23]),
            Finset.sum_singleton] at hc_sum1
        linarith
      have hvec_eq : starPosV v u = ∑ i ∈ ({u₀, u₁, u₂, u₃} : Finset (Fin K'.n)), c i • p i := by
        rw [hStarPosV_def, Finset.smul_sum,
            ← Finset.sum_subset hs_sub (fun x _ hxs => by simp [c, hxs])]
        exact Finset.sum_congr rfl (fun x hx => by simp [c, p, hx])
      rw [hvec_eq,
          Finset.sum_insert (by simp [hu01, hu02, hu03]),
          Finset.sum_insert (by simp [hu12, hu13]),
          Finset.sum_insert (by simp [hu23]),
          Finset.sum_singleton]
      have hΦ0 : Φ_t u 0 = c u₁ := by dsimp only [Φ_t]; rw [hTetCoord_def]; rfl
      have hΦ1 : Φ_t u 1 = c u₂ := by dsimp only [Φ_t]; rw [hTetCoord_def]; rfl
      have hΦ2 : Φ_t u 2 = c u₃ := by dsimp only [Φ_t]; rw [hTetCoord_def]; rfl
      rw [hΦ0, hΦ1, hΦ2, show c u₀ = 1 - c u₁ - c u₂ - c u₃ by linarith]
      ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hq0 := hStar_u q.1 (by simp [tetFinset])
    have hq1 := hStar_u q.2.1 (by simp [tetFinset])
    have hq2 := hStar_u q.2.2.1 (by simp [tetFinset])
    have hq3 := hStar_u q.2.2.2 (by simp [tetFinset])
    let U₁ := p u₁ - p u₀; let U₂ := p u₂ - p u₀; let U₃ := p u₃ - p u₀
    have hd1 : starPosV v q.2.1 - starPosV v q.1 =
        (Φ_t q.2.1 0 - Φ_t q.1 0) • U₁ + (Φ_t q.2.1 1 - Φ_t q.1 1) • U₂ +
        (Φ_t q.2.1 2 - Φ_t q.1 2) • U₃ := by
      rw [hq1, hq0]; ext k; simp [U₁, U₂, U₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
    have hd2 : starPosV v q.2.2.1 - starPosV v q.1 =
        (Φ_t q.2.2.1 0 - Φ_t q.1 0) • U₁ + (Φ_t q.2.2.1 1 - Φ_t q.1 1) • U₂ +
        (Φ_t q.2.2.1 2 - Φ_t q.1 2) • U₃ := by
      rw [hq2, hq0]; ext k; simp [U₁, U₂, U₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
    have hd3 : starPosV v q.2.2.2 - starPosV v q.1 =
        (Φ_t q.2.2.2 0 - Φ_t q.1 0) • U₁ + (Φ_t q.2.2.2 1 - Φ_t q.1 1) • U₂ +
        (Φ_t q.2.2.2 2 - Φ_t q.1 2) • U₃ := by
      rw [hq3, hq0]; ext k; simp [U₁, U₂, U₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
    rw [hd1, hd2, hd3, hDet_lin_comb]
    have hFactor_eq :
        ((Φ_t q.2.1 0 - Φ_t q.1 0) * ((Φ_t q.2.2.1 1 - Φ_t q.1 1) * (Φ_t q.2.2.2 2 - Φ_t q.1 2) -
          (Φ_t q.2.2.1 2 - Φ_t q.1 2) * (Φ_t q.2.2.2 1 - Φ_t q.1 1)) -
         (Φ_t q.2.1 1 - Φ_t q.1 1) * ((Φ_t q.2.2.1 0 - Φ_t q.1 0) * (Φ_t q.2.2.2 2 - Φ_t q.1 2) -
          (Φ_t q.2.2.1 2 - Φ_t q.1 2) * (Φ_t q.2.2.2 0 - Φ_t q.1 0)) +
         (Φ_t q.2.1 2 - Φ_t q.1 2) * ((Φ_t q.2.2.1 0 - Φ_t q.1 0) * (Φ_t q.2.2.2 1 - Φ_t q.1 1) -
          (Φ_t q.2.2.1 1 - Φ_t q.1 1) * (Φ_t q.2.2.2 0 - Φ_t q.1 0))) =
        det3Vec (Φ_t q.2.1 - Φ_t q.1) (Φ_t q.2.2.1 - Φ_t q.1) (Φ_t q.2.2.2 - Φ_t q.1) := by
      simp only [det3Vec, PiLp.sub_apply]
    rw [hFactor_eq]
    exact mul_pos hDet_rel_pos ((hK_star (aX v)).1 (u₀, u₁, u₂, u₃) ht haX_in_t)

  
  have hIncl_simplex : ∀ (S : Finset (Fin nV)) (w : Fin nV → ℝ),
      w ∈ simplexCarrier nV S →
      ι₂ w ∈ simplexCarrier K'.n (S.biUnion vSupp) := by
    intro S w ⟨hw_nn, hw_sum, hw_supp⟩
    have hwt_sum1 : ∀ u : Fin nV,
        ∑ i : Fin K'.n, (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) = 1 := by
      intro u
      have hne : ((vSupp u).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hvSupp_nonempty u))
      rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]
    refine ⟨?_, ?_, ?_⟩
    · intro i; rw [hIncl_def]
      exact Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u)
        (by split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl])
    · simp_rw [hIncl_def]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hwt_sum1, mul_one]
      exact hw_sum
    · intro i hi_not; rw [hIncl_def]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ S
      · have hi_u : i ∉ vSupp u := fun h => hi_not (Finset.mem_biUnion.mpr ⟨u, hu, h⟩)
        simp [hi_u]
      · simp [hw_supp u hu]
  
  have hOrientCancel : ∀ q₁ ∈ tetsV, ∀ q₂ ∈ tetsV, q₁ ≠ q₂ →
      ∀ α β γ : Fin nV,
        ¬ (zhTetHasOrientedFace q₁ α β γ = true ∧ zhTetHasOrientedFace q₂ α β γ = true) := by
    intro q₁ hq₁ q₂ hq₂ hq_ne α β γ ⟨hf₁, hf₂⟩
    let P := starPosV α
    obtain ⟨d₁, hset₁, hdet₁⟩ := hOrientFace_fourth P q₁ α β γ hf₁
    obtain ⟨d₂, hset₂, hdet₂⟩ := hOrientFace_fourth P q₂ α β γ hf₂
    have hq_set_ne : tetFinset q₁ ≠ tetFinset q₂ :=
      fun hEq => hq_ne (List.inj_on_of_nodup_map hNodup hq₁ hq₂ hEq)
    have hc4_1 : ({α, β, γ, d₁} : Finset (Fin nV)).card = 4 := hset₁ ▸ hCard4 q₁ hq₁
    have hc4_2 : ({α, β, γ, d₂} : Finset (Fin nV)).card = 4 := hset₂ ▸ hCard4 q₂ hq₂
    obtain ⟨hαβ, hαγ, hαd₁, hβγ, hβd₁, hγd₁⟩ := hNe_of_card4 hc4_1
    obtain ⟨_, _, hαd₂, _, hβd₂, hγd₂⟩ := hNe_of_card4 hc4_2
    let f : Finset (Fin nV) := {α, β, γ}
    have hf_card : f.card = 3 := hCard3_of_ne hαβ hαγ hβγ
    have hα_in1 : α ∈ tetFinset q₁ := by rw [hset₁]; simp
    have hα_in2 : α ∈ tetFinset q₂ := by rw [hset₂]; simp
    have hD₁ : det3Vec (P β - P α) (P γ - P α) (P d₁ - P α) < 0 :=
      by linarith [hdet₁, hDet α q₁ hq₁ hα_in1]
    have hD₂ : det3Vec (P β - P α) (P γ - P α) (P d₂ - P α) < 0 :=
      by linarith [hdet₂, hDet α q₂ hq₂ hα_in2]
    let gDet : R3 → ℝ := fun X => det3Vec (P β - P α) (P γ - P α) X
    have hgDet_add : ∀ X Y : R3, gDet (X + Y) = gDet X + gDet Y := by
      intro X Y; simp only [gDet, det3Vec, PiLp.add_apply]; ring
    have hgDet_smul : ∀ (c : ℝ) (X : R3), gDet (c • X) = c * gDet X := by
      intro c X; simp only [gDet, det3Vec, PiLp.smul_apply, smul_eq_mul]; ring
    have hgDet_f_zero : ∀ x ∈ f, gDet (P x - P α) = 0 := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> { simp only [gDet, det3Vec, PiLp.sub_apply]; ring }

    rcases List.mem_flatMap.mp hq₁ with ⟨t₁, ht₁, hqt₁⟩
    rcases List.mem_flatMap.mp hq₂ with ⟨t₂, ht₂, hqt₂⟩
    by_cases ht_eq : t₁ = t₂
    · subst ht_eq
      obtain ⟨hpA, hpB, hsetA, hsetB, _⟩ := hLALB_props t₁ ht₁
      have hMemA : ∀ x ∈ LAOf t₁, x ∈ tetFinset t₁ ∧ x ∈ X₀ :=
        fun x hx => Finset.mem_inter.mp (hsetA ▸ List.mem_toFinset.mpr hx)
      have hMemB : ∀ x ∈ LBOf t₁, x ∈ tetFinset t₁ ∧ x ∉ X₀ :=
        fun x hx => Finset.mem_sdiff.mp (hsetB ▸ List.mem_toFinset.mpr hx)
      let p := K'.starPos (aX α)
      have hP_sing : ∀ {x : Fin K'.n}, x ∈ X₀ → P (mk {x}) = p x := by
        intro x hx; dsimp only [P, p]; rw [hStarPosV_def]
        rw [hvSupp_mk (hSing_mem_VSet hx), Finset.card_singleton, Nat.cast_one,
            inv_one, one_smul, Finset.sum_singleton]
      have hP_pair : ∀ {a b : Fin K'.n}, ({a, b} : Finset (Fin K'.n)) ∈ VSet → a ≠ b →
          P (mk {a, b}) = (2 : ℝ)⁻¹ • (p a + p b) := by
        intro a b hp hab; dsimp only [P, p]; rw [hStarPosV_def]
        rw [hvSupp_mk hp, Finset.card_pair hab, Nat.cast_two, Finset.sum_pair hab]
      have hNonAdj2 : ∀ (w₁ w₂ u₁ u₂ v₁ v₂ : Fin nV),
          (tetFinset q₁ = {w₁, w₂, u₁, u₂} ∧ tetFinset q₂ = {w₁, w₂, v₁, v₂} ∨
           tetFinset q₁ = {w₁, w₂, v₁, v₂} ∧ tetFinset q₂ = {w₁, w₂, u₁, u₂}) →
          u₁ ∉ ({w₁, w₂, v₁, v₂} : Finset (Fin nV)) →
          u₂ ∉ ({w₁, w₂, v₁, v₂} : Finset (Fin nV)) → False := by
        intro w₁ w₂ u₁ u₂ v₁ v₂ hSets hu₁ hu₂
        have hf_sub1 : f ⊆ tetFinset q₁ := by rw [hset₁]; exact hSub3_of_eq4 α β γ d₁
        have hf_sub2 : f ⊆ tetFinset q₂ := by rw [hset₂]; exact hSub3_of_eq4 α β γ d₂
        have hf_sub_W : f ⊆ {w₁, w₂} := by
          intro x hx; have hx1 := hf_sub1 hx; have hx2 := hf_sub2 hx
          rcases hSets with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
          · rw [hs1] at hx1; rw [hs2] at hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx2 hu₁
            · exact absurd hx2 hu₂
          · rw [hs1] at hx1; rw [hs2] at hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
            rcases hx2 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx1 hu₁
            · exact absurd hx1 hu₂
        have hle2 : ({w₁, w₂} : Finset (Fin nV)).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        have := Finset.card_le_card hf_sub_W; omega
      have hWall3 : ∀ (w₁ w₂ w₃ u_a u_b : Fin nV) (κ₁ κ₂ c₁ c₂ : ℝ),
          0 < κ₁ → 0 < κ₂ →
          (tetFinset q₁ = {w₁, w₂, w₃, u_a} ∧ tetFinset q₂ = {w₁, w₂, w₃, u_b} ∨
           tetFinset q₁ = {w₁, w₂, w₃, u_b} ∧ tetFinset q₂ = {w₁, w₂, w₃, u_a}) →
          κ₁ • (P u_a - P α) + κ₂ • (P u_b - P α) =
            c₁ • (P w₁ - P α) + c₂ • (P w₂ - P α) → False := by
        intro w₁ w₂ w₃ u_a u_b κ₁ κ₂ c₁ c₂ hκ₁ hκ₂ hSets hVec
        have hub_ne : u_a ≠ u_b := by
          rintro rfl
          rcases hSets with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> exact hq_set_ne (hs1.trans hs2.symm)
        have hf_sub1 : f ⊆ tetFinset q₁ := by rw [hset₁]; exact hSub3_of_eq4 α β γ d₁
        have hf_sub2 : f ⊆ tetFinset q₂ := by rw [hset₂]; exact hSub3_of_eq4 α β γ d₂
        have hf_sub_W : f ⊆ {w₁, w₂, w₃} := by
          intro x hx; have hx1 := hf_sub1 hx; have hx2 := hf_sub2 hx
          rcases hSets with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
          · rw [hs1] at hx1; rw [hs2] at hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 ⊢
            rcases hx1 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · rcases hx2 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact absurd h hub_ne
          · rw [hs1] at hx1; rw [hs2] at hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 ⊢
            rcases hx2 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · rcases hx1 with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact absurd h hub_ne
        have hW_card_le : ({w₁, w₂, w₃} : Finset (Fin nV)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        have hf_eq_W : f = {w₁, w₂, w₃} := Finset.eq_of_subset_of_card_le hf_sub_W (by omega)
        have hw1_f : w₁ ∈ f := by rw [hf_eq_W]; simp
        have hw2_f : w₂ ∈ f := by rw [hf_eq_W]; simp
        have hEq_det := congrArg gDet hVec
        rw [hgDet_add, hgDet_smul, hgDet_smul, hgDet_add, hgDet_smul, hgDet_smul,
            hgDet_f_zero w₁ hw1_f, hgDet_f_zero w₂ hw2_f, mul_zero, mul_zero, add_zero] at hEq_det
        have hInsert_inj : ∀ {x y : Fin nV},
            ({α, β, γ, x} : Finset (Fin nV)) = {w₁, w₂, w₃, y} → x ∉ f → x = y := by
          intro x y hEq_s hx_not
          have hx_in : x ∈ ({w₁, w₂, w₃, y} : Finset (Fin nV)) := by rw [← hEq_s]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
          rcases hx_in with rfl | rfl | rfl | rfl
          · exact absurd (by rw [hf_eq_W]; simp) hx_not
          · exact absurd (by rw [hf_eq_W]; simp) hx_not
          · exact absurd (by rw [hf_eq_W]; simp) hx_not
          · rfl
        have hd1_not : d₁ ∉ f := by simp [f, Ne.symm hαd₁, Ne.symm hβd₁, Ne.symm hγd₁]
        have hd2_not : d₂ ∉ f := by simp [f, Ne.symm hαd₂, Ne.symm hβd₂, Ne.symm hγd₂]
        rcases hSets with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
        · have r1 := hInsert_inj (hset₁.symm.trans hs1) hd1_not
          have r2 := hInsert_inj (hset₂.symm.trans hs2) hd2_not
          subst r1; subst r2; nlinarith [hD₁, hD₂]
        · have r1 := hInsert_inj (hset₁.symm.trans hs1) hd1_not
          have r2 := hInsert_inj (hset₂.symm.trans hs2) hd2_not
          subst r1; subst r2; nlinarith [hD₁, hD₂]

      rw [hEmit_eq_map t₁] at hqt₁ hqt₂
      rcases hTetArms t₁ ht₁ with
        ⟨b₀, b₁, b₂, b₃, hA, hB⟩ |
        ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
        ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
        ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
        ⟨a₀, a₁, a₂, a₃, hA, hB⟩
      · rw [hA, hB] at hqt₁; simp [rawEmitOf] at hqt₁
      · rw [hA, hB] at hqt₁ hqt₂; dsimp only [rawEmitOf] at hqt₁ hqt₂
        rw [List.map_singleton, List.mem_singleton] at hqt₁ hqt₂
        exact hq_ne (hqt₁.trans hqt₂.symm)
      · have ha₀ := hMemA a₀ (by rw [hA]; simp); have ha₁ := hMemA a₁ (by rw [hA]; simp)
        have hb₀ := hMemB b₀ (by rw [hB]; simp); have hb₁ := hMemB b₁ (by rw [hB]; simp)
        have ha01 := hPw2_iff (hA ▸ hpA)
        have hp00 := hPair_mem_VSet ht₁ ha₀.1 hb₀.1 ha₀.2 hb₀.2
        have hp01 := hPair_mem_VSet ht₁ ha₀.1 hb₁.1 ha₀.2 hb₁.2
        have hp10 := hPair_mem_VSet ht₁ ha₁.1 hb₀.1 ha₁.2 hb₀.2
        have hp11 := hPair_mem_VSet ht₁ ha₁.1 hb₁.1 ha₁.2 hb₁.2
        have hab00 : a₀ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₀.2)
        have hab01 : a₀ ≠ b₁ := fun h => hb₁.2 (h ▸ ha₀.2)
        have hab10 : a₁ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₁.2)
        have hab11 : a₁ ≠ b₁ := fun h => hb₁.2 (h ▸ ha₁.2)
        let m₀₀ := mk {a₀, b₀}; let m₀₁ := mk {a₀, b₁}; let m₁₀ := mk {a₁, b₀}; let m₁₁ := mk {a₁, b₁}
        have hVec_T12 : (1 : ℝ) • (P m₀₁ - P α) + (1 : ℝ) • (P m₁₀ - P α) =
            (1 : ℝ) • (P m₀₀ - P α) + (1 : ℝ) • (P m₁₁ - P α) := by
          dsimp only [m₀₀, m₀₁, m₁₀, m₁₁]
          rw [hP_pair hp01 hab01, hP_pair hp10 hab10, hP_pair hp00 hab00, hP_pair hp11 hab11]
          ext k; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
        have hVec_T23 : (2 : ℝ) • (P m₀₀ - P α) + (1 : ℝ) • (P (mk {a₁}) - P α) =
            (1 : ℝ) • (P (mk {a₀}) - P α) + (2 : ℝ) • (P m₁₀ - P α) := by
          dsimp only [m₀₀, m₁₀]
          rw [hP_pair hp00 hab00, hP_sing ha₁.2, hP_sing ha₀.2, hP_pair hp10 hab10]
          ext k; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
        have hm00_not_T3 : m₀₀ ∉ ({mk {a₀}, m₁₁, mk {a₁}, m₁₀} : Finset (Fin nV)) := hNotMem4
          (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₀.2 hp00))
          (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₁.2 hp00 hp11 (Or.inl (ne_of_lt ha01)))
          (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₀.2 hp00))
          (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₀.2 hp00 hp10 (Or.inl (ne_of_lt ha01)))
        have hm01_not_T3 : m₀₁ ∉ ({mk {a₀}, m₁₁, mk {a₁}, m₁₀} : Finset (Fin nV)) := hNotMem4
          (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₁.2 hp01))
          (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₁.2 hp01 hp11 (Or.inl (ne_of_lt ha01)))
          (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₁.2 hp01))
          (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₀.2 hp01 hp10 (Or.inl (ne_of_lt ha01)))
        rw [hA, hB] at hqt₁ hqt₂; dsimp only [rawEmitOf] at hqt₁ hqt₂
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hqt₁ hqt₂
        rcases hqt₁ with h1 | h1 | h1 <;> rcases hqt₂ with h2 | h2 | h2
        · exact hq_ne (h1.trans h2.symm)
        · refine hWall3 m₀₀ m₁₁ (mk {a₀}) m₀₁ m₁₀ 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨?_, ?_⟩) hVec_T12
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
        · refine hNonAdj2 (mk {a₀}) m₁₁ m₀₀ m₀₁ (mk {a₁}) m₁₀ (Or.inl ⟨?_, ?_⟩) hm00_not_T3 hm01_not_T3
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
        · refine hWall3 m₀₀ m₁₁ (mk {a₀}) m₀₁ m₁₀ 1 1 1 1 zero_lt_one zero_lt_one (Or.inr ⟨?_, ?_⟩) hVec_T12
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
        · exact hq_ne (h1.trans h2.symm)
        · refine hWall3 (mk {a₀}) m₁₀ m₁₁ m₀₀ (mk {a₁}) 2 1 1 2 zero_lt_two zero_lt_one (Or.inl ⟨?_, ?_⟩) hVec_T23
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
        · refine hNonAdj2 (mk {a₀}) m₁₁ m₀₀ m₀₁ (mk {a₁}) m₁₀ (Or.inr ⟨?_, ?_⟩) hm00_not_T3 hm01_not_T3
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
        · refine hWall3 (mk {a₀}) m₁₀ m₁₁ m₀₀ (mk {a₁}) 2 1 1 2 zero_lt_two zero_lt_one (Or.inr ⟨?_, ?_⟩) hVec_T23
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
        · exact hq_ne (h1.trans h2.symm)
      · have ha₀ := hMemA a₀ (by rw [hA]; simp); have ha₁ := hMemA a₁ (by rw [hA]; simp)
        have ha₂ := hMemA a₂ (by rw [hA]; simp); have hb₀ := hMemB b₀ (by rw [hB]; simp)
        obtain ⟨ha01, ha02, ha12⟩ := hPw3_iff (hA ▸ hpA)
        have hp0 := hPair_mem_VSet ht₁ ha₀.1 hb₀.1 ha₀.2 hb₀.2
        have hp1 := hPair_mem_VSet ht₁ ha₁.1 hb₀.1 ha₁.2 hb₀.2
        have hp2 := hPair_mem_VSet ht₁ ha₂.1 hb₀.1 ha₂.2 hb₀.2
        have hab0 : a₀ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₀.2)
        have hab1 : a₁ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₁.2)
        have hab2 : a₂ ≠ b₀ := fun h => hb₀.2 (h ▸ ha₂.2)
        let m₀ := mk {a₀, b₀}; let m₁ := mk {a₁, b₀}; let m₂ := mk {a₂, b₀}
        have hVec_P12 : (1 : ℝ) • (P (mk {a₂}) - P α) + (2 : ℝ) • (P m₁ - P α) =
            (1 : ℝ) • (P (mk {a₁}) - P α) + (2 : ℝ) • (P m₂ - P α) := by
          dsimp only [m₁, m₂]
          rw [hP_sing ha₂.2, hP_pair hp1 hab1, hP_sing ha₁.2, hP_pair hp2 hab2]
          ext k; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
        have hVec_P23 : (1 : ℝ) • (P (mk {a₁}) - P α) + (2 : ℝ) • (P m₀ - P α) =
            (1 : ℝ) • (P (mk {a₀}) - P α) + (2 : ℝ) • (P m₁ - P α) := by
          dsimp only [m₀, m₁]
          rw [hP_sing ha₁.2, hP_pair hp0 hab0, hP_sing ha₀.2, hP_pair hp1 hab1]
          ext k; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
        have ha1_not_P3 : mk {a₁} ∉ ({mk {a₀}, m₂, m₀, m₁} : Finset (Fin nV)) := hNotMem4
          (hMk_sing_ne ha₁.2 ha₀.2 (ne_of_gt ha01)) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp2)
          (hMk_sing_ne_pair ha₁.2 hb₀.2 hp0) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp1)
        have ha2_not_P3 : mk {a₂} ∉ ({mk {a₀}, m₂, m₀, m₁} : Finset (Fin nV)) := hNotMem4
          (hMk_sing_ne ha₂.2 ha₀.2 (ne_of_gt ha02)) (hMk_sing_ne_pair ha₂.2 hb₀.2 hp2)
          (hMk_sing_ne_pair ha₂.2 hb₀.2 hp0) (hMk_sing_ne_pair ha₂.2 hb₀.2 hp1)
        rw [hA, hB] at hqt₁ hqt₂; dsimp only [rawEmitOf] at hqt₁ hqt₂
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hqt₁ hqt₂
        rcases hqt₁ with h1 | h1 | h1 <;> rcases hqt₂ with h2 | h2 | h2
        · exact hq_ne (h1.trans h2.symm)
        · refine hWall3 (mk {a₁}) m₂ (mk {a₀}) (mk {a₂}) m₁ 1 2 1 2 zero_lt_one zero_lt_two (Or.inl ⟨?_, ?_⟩) hVec_P12
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
        · refine hNonAdj2 (mk {a₀}) m₂ (mk {a₁}) (mk {a₂}) m₀ m₁ (Or.inl ⟨?_, ?_⟩) ha1_not_P3 ha2_not_P3
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
        · refine hWall3 (mk {a₁}) m₂ (mk {a₀}) (mk {a₂}) m₁ 1 2 1 2 zero_lt_one zero_lt_two (Or.inr ⟨?_, ?_⟩) hVec_P12
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_bdac _ _ _ _
        · exact hq_ne (h1.trans h2.symm)
        · refine hWall3 (mk {a₀}) m₁ m₂ (mk {a₁}) m₀ 1 2 1 2 zero_lt_one zero_lt_two (Or.inl ⟨?_, ?_⟩) hVec_P23
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
        · refine hNonAdj2 (mk {a₀}) m₂ (mk {a₁}) (mk {a₂}) m₀ m₁ (Or.inr ⟨?_, ?_⟩) ha1_not_P3 ha2_not_P3
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_adbc _ _ _ _
        · refine hWall3 (mk {a₀}) m₁ m₂ (mk {a₁}) m₀ 1 2 1 2 zero_lt_one zero_lt_two (Or.inr ⟨?_, ?_⟩) hVec_P23
          · rw [h1, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
          · rw [h2, hOrient_tetFinset]; exact hTetPerm_acdb _ _ _ _
        · exact hq_ne (h1.trans h2.symm)
      · rw [hA, hB] at hqt₁ hqt₂; dsimp only [rawEmitOf] at hqt₁ hqt₂
        rw [List.map_singleton, List.mem_singleton] at hqt₁ hqt₂
        exact hq_ne (hqt₁.trans hqt₂.symm)

    · have ht_set_ne : tetFinset t₁ ≠ tetFinset t₂ :=
        fun hEq => ht_eq (List.inj_on_of_nodup_map hK_nodup ht₁ ht₂ hEq)
      have hnot_sub : ¬ (tetFinset t₂ ⊆ tetFinset t₁) := by
        intro hsub
        exact ht_set_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hK_card4 t₁ ht₁, hK_card4 t₂ ht₂])).symm
      obtain ⟨v₂, hv₂_t2, hv₂_not_t1⟩ := Finset.not_subset.mp hnot_sub
      have hrec₁ := ((hEmit_card_and_supp t₁ ht₁).2 q₁ hqt₁).2
      have hrec₂ := ((hEmit_card_and_supp t₂ ht₂).2 q₂ hqt₂).2
      have hv₂_not_q1 : ∀ u ∈ tetFinset q₁, v₂ ∉ vSupp u :=
        fun u hu hmem => hv₂_not_t1 (hrec₁ ▸ Finset.mem_biUnion.mpr ⟨u, hu, hmem⟩)
      have hv₂_in_d2 : v₂ ∈ vSupp d₂ := by
        rcases Finset.mem_biUnion.mp (hrec₂.symm ▸ hv₂_t2) with ⟨u, hu_q2, hv₂_u⟩
        rw [hset₂] at hu_q2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_q2
        rcases hu_q2 with hu | hu | hu | hu
        · exact absurd (hu ▸ hv₂_u) (hv₂_not_q1 α hα_in1)
        · exact absurd (hu ▸ hv₂_u) (hv₂_not_q1 β (by rw [hset₁]; simp))
        · exact absurd (hu ▸ hv₂_u) (hv₂_not_q1 γ (by rw [hset₁]; simp))
        · exact hu ▸ hv₂_u
      let U₁ := P β - P α; let U₂ := P γ - P α; let U₃ := P d₁ - P α; let W := P d₂ - P α
      let D₁ := det3Vec U₁ U₂ U₃; let D₂ := det3Vec U₁ U₂ W
      have hD₁_ne : D₁ ≠ 0 := ne_of_lt hD₁
      let c₁ : ℝ := det3Vec W U₂ U₃ / D₁
      let c₂ : ℝ := det3Vec U₁ W U₃ / D₁
      let c₃ : ℝ := D₂ / D₁
      let c₀ : ℝ := 1 - c₁ - c₂ - c₃
      have hc₃_pos : 0 < c₃ := div_pos_of_neg_of_neg hD₂ hD₁
      have hCramer : W = c₁ • U₁ + c₂ • U₂ + c₃ • U₃ := by
        have hFin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by intro j; fin_cases j <;> simp
        ext k
        rcases hFin3 k with rfl | rfl | rfl <;> {
          simp only [c₁, c₂, c₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          apply mul_right_cancel₀ hD₁_ne
          rw [add_mul, add_mul, mul_right_comm _ (U₁ _), mul_right_comm _ (U₂ _),
              mul_right_comm _ (U₃ _), div_mul_cancel₀ _ hD₁_ne,
              div_mul_cancel₀ _ hD₁_ne, div_mul_cancel₀ _ hD₁_ne]
          dsimp only [D₁, D₂, det3Vec]; ring }
      have hPd₂ : P d₂ = c₀ • P α + c₁ • P β + c₂ • P γ + c₃ • P d₁ := by
        calc P d₂ = P α + (P d₂ - P α) := by abel
          _ = P α + W := rfl
          _ = P α + (c₁ • (P β - P α) + c₂ • (P γ - P α) + c₃ • (P d₁ - P α)) := by rw [hCramer]
          _ = c₀ • P α + c₁ • P β + c₂ • P γ + c₃ • P d₁ := by
              dsimp only [c₀]
              ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      let c₀p := max c₀ 0; let c₀m := max (-c₀) 0
      let c₁p := max c₁ 0; let c₁m := max (-c₁) 0
      let c₂p := max c₂ 0; let c₂m := max (-c₂) 0
      have hc_diff : ∀ r : ℝ, max r 0 - max (-r) 0 = r := by
        intro r; rcases le_total 0 r with hr | hr
        · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]; ring
        · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]; ring
      have hc₀_diff := hc_diff c₀; have hc₁_diff := hc_diff c₁; have hc₂_diff := hc_diff c₂
      let S : ℝ := c₀m + c₁m + c₂m + 1
      have hS_pos : 0 < S := by
        dsimp only [S]; linarith [le_max_right (-c₀) 0, le_max_right (-c₁) 0, le_max_right (-c₂) 0]
      have hS_ne : S ≠ 0 := ne_of_gt hS_pos
      have hSum_p : c₀p + c₁p + c₂p + c₃ = S := by
        dsimp only [c₀p, c₁p, c₂p, c₀m, c₁m, c₂m, S, c₀] at hc₀_diff hc₁_diff hc₂_diff ⊢
        linarith
      let y₁ : Fin nV → ℝ := fun u =>
        S⁻¹ * ((if u = α then c₀p else 0) + (if u = β then c₁p else 0) +
               (if u = γ then c₂p else 0) + (if u = d₁ then c₃ else 0))
      let y₂ : Fin nV → ℝ := fun u =>
        S⁻¹ * ((if u = α then c₀m else 0) + (if u = β then c₁m else 0) +
               (if u = γ then c₂m else 0) + (if u = d₂ then 1 else 0))
      have hy₁_simp : y₁ ∈ simplexCarrier nV (tetFinset q₁) := by
        refine ⟨?_, ?_, ?_⟩
        · intro u; dsimp only [y₁]; refine mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) ?_
          have h0 : 0 ≤ if u = α then c₀p else 0 := by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
          have h1 : 0 ≤ if u = β then c₁p else 0 := by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
          have h2 : 0 ≤ if u = γ then c₂p else 0 := by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
          have h3 : 0 ≤ if u = d₁ then c₃ else 0 := by split_ifs <;> linarith
          linarith
        · dsimp only [y₁]; rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hSum_p, inv_mul_cancel₀ hS_ne]
        · intro u hu; rw [hset₁] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          rcases hu with ⟨h1, h2, h3, h4⟩; simp [y₁, h1, h2, h3, h4]
      have hy₂_simp : y₂ ∈ simplexCarrier nV (tetFinset q₂) := by
        refine ⟨?_, ?_, ?_⟩
        · intro u; dsimp only [y₂]; refine mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) ?_
          have h0 : 0 ≤ if u = α then c₀m else 0 := by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
          have h1 : 0 ≤ if u = β then c₁m else 0 := by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
          have h2 : 0 ≤ if u = γ then c₂m else 0 := by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
          have h3 : 0 ≤ if u = d₂ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          linarith
        · dsimp only [y₂]; rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact inv_mul_cancel₀ hS_ne
        · intro u hu; rw [hset₂] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          rcases hu with ⟨h1, h2, h3, h4⟩; simp [y₂, h1, h2, h3, h4]
      let a₀_anc := aX α
      have ha₀_t1 : a₀_anc ∈ tetFinset t₁ :=
        hrec₁ ▸ Finset.mem_biUnion.mpr ⟨α, hα_in1, (haX_mem α).1⟩
      have ha₀_t2 : a₀_anc ∈ tetFinset t₂ :=
        hrec₂ ▸ Finset.mem_biUnion.mpr ⟨α, hα_in2, (haX_mem α).1⟩
      have hStarGeom_incl : ∀ w : Fin nV → ℝ,
          K'.starGeom a₀_anc (ι₂ w) = V_op.starGeom α w := by
        intro w; ext k
        have hsum_app1 : ∀ (n : ℕ) (f_v : Fin n → R3),
            (∑ i : Fin n, f_v i) k = ∑ i : Fin n, (f_v i) k := by
          intro n f_v
          have : ∀ s : Finset (Fin n), (∑ i ∈ s, f_v i) k = ∑ i ∈ s, (f_v i) k := by
            intro s; induction s using Finset.cons_induction with
            | empty => simp
            | cons x s' _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
          exact this Finset.univ
        unfold ZHLoopMan3.starGeom
        rw [hsum_app1, hsum_app1]
        simp only [PiLp.smul_apply, smul_eq_mul]
        change ∑ i : Fin K'.n, (ι₂ w i) * (K'.starPos a₀_anc i) k = ∑ u : Fin nV, w u * (P u) k
        simp_rw [hIncl_def, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        have hPu : (P u) k = ((vSupp u).card : ℝ)⁻¹ * ∑ i ∈ vSupp u, (K'.starPos a₀_anc i) k := by
          dsimp only [P, a₀_anc]; rw [hStarPosV_def, PiLp.smul_apply, smul_eq_mul]; congr 1
          induction (vSupp u) using Finset.cons_induction with
          | empty => simp
          | cons x s' _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
        rw [hPu, Finset.mul_sum]; simp only [ite_mul, zero_mul, Fintype.sum_ite_mem]
      have hV_geom_eq : V_op.starGeom α y₁ = V_op.starGeom α y₂ := by
        unfold ZHLoopMan3.starGeom
        change ∑ u : Fin nV, (y₁ u) • P u = ∑ u : Fin nV, (y₂ u) • P u
        have hEval_ite : ∀ (v_target : Fin nV) (c_val : ℝ),
            ∑ u : Fin nV, (if u = v_target then c_val else 0) • P u = c_val • P v_target := by
          intro v_target c_val
          simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hy₁_eval : ∑ u : Fin nV, (y₁ u) • P u =
            S⁻¹ • (c₀p • P α + c₁p • P β + c₂p • P γ + c₃ • P d₁) := by
          dsimp only [y₁]; simp_rw [mul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib, hEval_ite]
        have hy₂_eval : ∑ u : Fin nV, (y₂ u) • P u =
            S⁻¹ • (c₀m • P α + c₁m • P β + c₂m • P γ + (1 : ℝ) • P d₂) := by
          dsimp only [y₂]; simp_rw [mul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib, hEval_ite]
        have hc₀_eq : c₀ = c₀p - c₀m := hc₀_diff.symm
        have hc₁_eq : c₁ = c₁p - c₁m := hc₁_diff.symm
        have hc₂_eq : c₂ = c₂p - c₂m := hc₂_diff.symm
        rw [hy₁_eval, hy₂_eval, hPd₂, hc₀_eq, hc₁_eq, hc₂_eq]; congr 1; ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hz₁_star : ι₂ y₁ ∈ K'.closedStar a₀_anc :=
        ⟨t₁, ht₁, ha₀_t1, hrec₁ ▸ hIncl_simplex (tetFinset q₁) y₁ hy₁_simp⟩
      have hz₂_star : ι₂ y₂ ∈ K'.closedStar a₀_anc :=
        ⟨t₂, ht₂, ha₀_t2, hrec₂ ▸ hIncl_simplex (tetFinset q₂) y₂ hy₂_simp⟩
      have hz_eq : ι₂ y₁ = ι₂ y₂ := (hK_star a₀_anc).2 hz₁_star hz₂_star
        (by rw [hStarGeom_incl y₁, hStarGeom_incl y₂, hV_geom_eq])
      have hz₁_v2 : (ι₂ y₁) v₂ = 0 :=
        (hrec₁ ▸ hIncl_simplex (tetFinset q₁) y₁ hy₁_simp).2.2 v₂ hv₂_not_t1
      have hy₂_d2 : y₂ d₂ = S⁻¹ := by
        dsimp only [y₂]; simp [Ne.symm hαd₂, Ne.symm hβd₂, Ne.symm hγd₂]
      have hz₂_v2_pos : 0 < (ι₂ y₂) v₂ := by
        rw [hIncl_def]
        have hterm_pos : 0 < y₂ d₂ * (if v₂ ∈ vSupp d₂ then ((vSupp d₂).card : ℝ)⁻¹ else 0) := by
          rw [hy₂_d2, if_pos hv₂_in_d2]
          exact mul_pos (inv_pos.mpr hS_pos)
            (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr (hvSupp_nonempty d₂))))
        refine lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum
            (f := fun u => y₂ u * (if v₂ ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0))
            (fun u _ => ?_) (Finset.mem_univ d₂))
        exact mul_nonneg (hy₂_simp.1 u)
          (by split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl])
      rw [hz_eq] at hz₁_v2
      linarith
  
  let locCnt := fun (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (f : Finset (Fin nV)) =>
    ((emitTet t).filter (fun q => decide (f ⊆ tetFinset q))).length

  have hFlatMap_filter_len : ∀ {α β : Type} (L : List α) (emit : α → List β) (p : β → Bool),
      ((L.flatMap emit).filter p).length = (L.map (fun a => ((emit a).filter p).length)).sum := by
    intro α β L emit p
    induction L with
    | nil => rfl
    | cons a as ih => simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

  have hSum_single_of_nodup : ∀ {α : Type} {L : List α} {x₀ : α} (g : α → ℕ),
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, x ≠ x₀ → g x = 0) → (L.map g).sum = g x₀ := by
    intro α L x₀ g hnd hx₀ hzero
    induction L with
    | nil => cases hx₀
    | cons a as ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_as⟩
      rcases List.mem_cons.mp hx₀ with rfl | hx_as
      · simp only [List.map_cons, List.sum_cons]
        have h0 : (as.map g).sum = 0 := List.sum_eq_zero (by
          intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact hzero x (List.mem_cons_of_mem _ hx) (fun h => ha_not (h ▸ hx)))
        omega
      · have hne : a ≠ x₀ := fun h => ha_not (h ▸ hx_as)
        simp only [List.map_cons, List.sum_cons, hzero a List.mem_cons_self hne, zero_add]
        exact ih hnd_as hx_as (fun x hx => hzero x (List.mem_cons_of_mem _ hx))

  have hSum_ite_eq_filter_len : ∀ {α : Type} (L : List α) (g : α → ℕ) (p : α → Bool),
      (∀ x ∈ L, g x = if p x then 1 else 0) →
      (L.map g).sum = (L.filter p).length := by
    intro α L g p hEq
    induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, hEq a List.mem_cons_self,
          ih (fun x hx => hEq x (List.mem_cons_of_mem _ hx)), List.filter_cons]
      cases p a <;> simp <;> omega

  have hLocCnt_raw : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (f : Finset (Fin nV)),
      locCnt t f = ((rawEmitOf (LAOf t) (LBOf t)).filter (fun q => decide (f ⊆ tetFinset q))).length := by
    intro t f
    dsimp only [locCnt]; rw [hEmit_eq_map t]
    generalize rawEmitOf (LAOf t) (LBOf t) = raw
    induction raw with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, List.filter_cons, hOrient_tetFinset]
      cases decide (f ⊆ tetFinset q) <;> simp [ih]

  have hLen1_true : ∀ {q : Fin nV × Fin nV × Fin nV × Fin nV} {f : Finset (Fin nV)},
      f ⊆ tetFinset q →
      (([q]).filter (fun r => decide (f ⊆ tetFinset r))).length = 1 := by
    intro q f h; simp [List.filter_cons, decide_eq_true h]

  have hLen3_eval : ∀ {q₁ q₂ q₃ : Fin nV × Fin nV × Fin nV × Fin nV} {f : Finset (Fin nV)}
      {b₁ b₂ b₃ : Bool},
      decide (f ⊆ tetFinset q₁) = b₁ →
      decide (f ⊆ tetFinset q₂) = b₂ →
      decide (f ⊆ tetFinset q₃) = b₃ →
      (([q₁, q₂, q₃]).filter (fun r => decide (f ⊆ tetFinset r))).length =
        (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) := by
    intro q₁ q₂ q₃ f b₁ b₂ b₃ h1 h2 h3
    simp only [List.filter_cons, List.filter_nil, h1, h2, h3]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

  have hMem4_0 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n), v₀ ∈ tetFinset (v₀, v₁, v₂, v₃) := by simp [tetFinset]
  have hMem4_1 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n), v₁ ∈ tetFinset (v₀, v₁, v₂, v₃) := by simp [tetFinset]
  have hMem4_2 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n), v₂ ∈ tetFinset (v₀, v₁, v₂, v₃) := by simp [tetFinset]
  have hMem4_3 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n), v₃ ∈ tetFinset (v₀, v₁, v₂, v₃) := by simp [tetFinset]

  have hPairwise_lt_eq : ∀ {n : ℕ} {L₁ L₂ : List (Fin n)},
      List.Pairwise (· < ·) L₁ → List.Pairwise (· < ·) L₂ →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
    intro n L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hiff
      cases L₂ with
      | nil => rfl
      | cons b _ => exfalso; exact List.not_mem_nil ((hiff b).mpr List.mem_cons_self)
    | cons a as ih =>
      intro L₂ hp₁ hp₂ hiff
      cases L₂ with
      | nil => exfalso; exact List.not_mem_nil ((hiff a).mp List.mem_cons_self)
      | cons b bs =>
        rcases List.pairwise_cons.mp hp₁ with ⟨ha_lt, hp_as⟩
        rcases List.pairwise_cons.mp hp₂ with ⟨hb_lt, hp_bs⟩
        have hab : a = b := by
          rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with h | ha_bs
          · exact h
          · exfalso
            have hba : b < a := hb_lt a ha_bs
            rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with rfl | hb_as
            · exact lt_irrefl _ hba
            · exact lt_asymm hba (ha_lt b hb_as)
        subst hab; congr 1
        refine ih hp_as hp_bs (fun x => ?_)
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun h => absurd (ha_lt x h) (lt_irrefl x),
                 fun h => absurd (hb_lt x h) (lt_irrefl x)⟩
        · have h := hiff x; simp only [List.mem_cons, hxa, false_or] at h; exact h

  have hLA_eq_of : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {S : Finset (Fin K'.n)}
      {L : List (Fin K'.n)},
      tetFinset t = S → List.Pairwise (· < ·) L →
      (∀ x, x ∈ L ↔ (x ∈ S ∧ x ∈ X₀)) → LAOf t = L := by
    intro t S L htet hpL hmem
    refine hPairwise_lt_eq (List.Pairwise.filter _ (List.sortedLT_finRange K'.n).pairwise) hpL (fun x => ?_)
    simp only [LAOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, htet, hmem]

  have hLB_eq_of : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {S : Finset (Fin K'.n)}
      {L : List (Fin K'.n)},
      tetFinset t = S → List.Pairwise (· < ·) L →
      (∀ x, x ∈ L ↔ (x ∈ S ∧ x ∉ X₀)) → LBOf t = L := by
    intro t S L htet hpL hmem
    refine hPairwise_lt_eq (List.Pairwise.filter _ (List.sortedLT_finRange K'.n).pairwise) hpL (fun x => ?_)
    simp only [LBOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, htet, hmem]

  have hPw0 : List.Pairwise (· < ·) ([] : List (Fin K'.n)) := List.Pairwise.nil
  have hPw1 : ∀ a : Fin K'.n, List.Pairwise (· < ·) [a] := List.pairwise_singleton _
  have hPw2 : ∀ {a b : Fin K'.n}, a < b → List.Pairwise (· < ·) [a, b] := by
    intro a b h; simp [h]
  have hPw3 : ∀ {a b c : Fin K'.n}, a < b → b < c → List.Pairwise (· < ·) [a, b, c] := by
    intro a b c h1 h2; simp [h1, h2, lt_trans h1 h2]
  have hPw4 : ∀ {a b c d : Fin K'.n}, a < b → b < c → c < d → List.Pairwise (· < ·) [a, b, c, d] := by
    intro a b c d h1 h2 h3
    simp [h1, h2, h3, lt_trans h1 h2, lt_trans h2 h3, lt_trans (lt_trans h1 h2) h3]

  have hBiU_sub : ∀ {α β : Type} [DecidableEq β] {s₁ s₂ : Finset α} (g : α → Finset β),
      s₁ ⊆ s₂ → s₁.biUnion g ⊆ s₂.biUnion g :=
    fun g hsub _ hx =>
      let ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      Finset.mem_biUnion.mpr ⟨u, hsub hu, hxu⟩

  have hIntCut_cnt : ∀ t₀ ∈ K'.tets, ∀ f : Finset (Fin nV),
      f.biUnion vSupp = tetFinset t₀ →
      (locCnt t₀ f = 1 ∨ locCnt t₀ f = 2) →
      (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 1 ∨
      (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 2 := by
    intro t₀ ht₀ f hf_supp hloc
    have hK_nd : K'.tets.Nodup := List.Nodup.of_map tetFinset hK_nodup
    have hZero_other : ∀ t ∈ K'.tets, t ≠ t₀ → locCnt t f = 0 := by
      intro t ht hne
      dsimp only [locCnt]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hqt hdec
      have hf_sub : f ⊆ tetFinset q := of_decide_eq_true hdec
      have hsub_t : tetFinset t₀ ⊆ tetFinset t := by
        rw [← hf_supp, ← ((hEmit_card_and_supp t ht).2 q hqt).2]
        exact hBiU_sub vSupp hf_sub
      have hEq_set : tetFinset t = tetFinset t₀ :=
        (Finset.eq_of_subset_of_card_le hsub_t (by rw [hK_card4 t ht, hK_card4 t₀ ht₀])).symm
      exact hne (List.inj_on_of_nodup_map hK_nodup ht ht₀ hEq_set)
    have hEq_tot : (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = locCnt t₀ f := by
      dsimp only [tetsV]
      rw [hFlatMap_filter_len]
      exact hSum_single_of_nodup (fun t => locCnt t f) hK_nd ht₀ hZero_other
    rwa [hEq_tot]

  have hExt_master : ∀ (f : Finset (Fin nV)) (F : Finset (Fin K'.n)),
      F.card = 3 →
      K'.isSimplexOf F →
      f.biUnion vSupp = F →
      (∀ t ∈ K'.tets, ∀ w : Fin K'.n, w ∈ tetFinset t → w ∉ F →
        tetFinset t = insert w F → locCnt t f = 1) →
      (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 1 ∨
      (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 2 := by
    intro f F hF_card hF_simp hf_supp hLoc1
    have hEach : ∀ t ∈ K'.tets, locCnt t f = if decide (F ⊆ tetFinset t) then 1 else 0 := by
      intro t ht
      by_cases hSub : F ⊆ tetFinset t
      · rw [decide_eq_true hSub, if_pos rfl]
        have hsdiff_card : (tetFinset t \ F).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hSub
          rw [hF_card, hK_card4 t ht] at this; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
        have hw_mem : w ∈ tetFinset t \ F := by rw [hw_eq]; simp
        obtain ⟨hw_t, hw_not_F⟩ := Finset.mem_sdiff.mp hw_mem
        have hins_sub : insert w F ⊆ tetFinset t :=
          Finset.insert_subset_iff.mpr ⟨hw_t, hSub⟩
        have hins_card : (insert w F).card = 4 := by
          rw [Finset.card_insert_of_notMem hw_not_F, hF_card]
        have htet_eq : tetFinset t = insert w F :=
          (Finset.eq_of_subset_of_card_le hins_sub (by rw [hK_card4 t ht, hins_card])).symm
        exact hLoc1 t ht w hw_t hw_not_F htet_eq
      · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
        dsimp only [locCnt]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hqt hdec
        have hf_sub : f ⊆ tetFinset q := of_decide_eq_true hdec
        apply hSub
        rw [← hf_supp, ← ((hEmit_card_and_supp t ht).2 q hqt).2]
        exact hBiU_sub vSupp hf_sub
    have hEq_tot : (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length =
        (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length := by
      dsimp only [tetsV]
      rw [hFlatMap_filter_len]
      exact hSum_ite_eq_filter_len K'.tets (fun t => locCnt t f) _ hEach
    rw [hEq_tot]
    exact hK_face F hF_card hF_simp

  
  have hExt_E30 : ∀ (t₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n), t₀ ∈ K'.tets →
      ∀ (α₀ α₁ α₂ : Fin K'.n),
        α₀ < α₁ → α₁ < α₂ →
        α₀ ∈ X₀ → α₁ ∈ X₀ → α₂ ∈ X₀ →
        ({α₀, α₁, α₂} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
        let f : Finset (Fin nV) := {mk {α₀}, mk {α₁}, mk {α₂}}
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 1 ∨
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 2 := by
    intro t₀ ht₀ α₀ α₁ α₂ h01 h12 hα₀ hα₁ hα₂ hF_t0 f
    have h02 : α₀ < α₂ := lt_trans h01 h12
    let F : Finset (Fin K'.n) := {α₀, α₁, α₂}
    have hF_card : F.card = 3 := hCard3_of_ne (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h12)
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t0⟩
    have hf_supp : f.biUnion vSupp = F := by
      dsimp only [f, F]
      rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet hα₀)) (hvSupp_mk (hSing_mem_VSet hα₁))
          (hvSupp_mk (hSing_mem_VSet hα₂)), hU3_E30]
    refine hExt_master f F hF_card hF_simp hf_supp (fun t ht w hw_t hw_not htet_eq => ?_)
    have hw_ne0 : w ≠ α₀ := fun h => hw_not (by simp [F, h])
    have hw_ne1 : w ≠ α₁ := fun h => hw_not (by simp [F, h])
    have hw_ne2 : w ≠ α₂ := fun h => hw_not (by simp [F, h])
    by_cases hwX : w ∈ X₀
    · have hB : LBOf t = [] := hLB_eq_of htet_eq hPw0 (fun x => by
        simp only [List.not_mem_nil, Finset.mem_insert, Finset.mem_singleton, F, false_iff, not_and]
        rintro (rfl | rfl | rfl | rfl) hxnot <;>
          [exact hxnot hwX; exact hxnot hα₀; exact hxnot hα₁; exact hxnot hα₂])
      rcases lt_or_gt_of_ne hw_ne0 with hw0 | hw0
      · have hA : LAOf t = [w, α₀, α₁, α₂] := hLA_eq_of htet_eq (hPw4 hw0 h01 h12) (fun x => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hα₂⟩
          · exact fun h => h.1)
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen1_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _))
      · rcases lt_or_gt_of_ne hw_ne1 with hw1 | hw1
        · have hA : LAOf t = [α₀, w, α₁, α₂] := hLA_eq_of htet_eq (hPw4 hw0 hw1 h12) (fun x => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
            constructor
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
              · exact ⟨Or.inl rfl, hwX⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hα₂⟩
            · rintro ⟨rfl | rfl | rfl | rfl, _⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl)))
          rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen1_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _))
        · rcases lt_or_gt_of_ne hw_ne2 with hw2 | hw2
          · have hA : LAOf t = [α₀, α₁, w, α₂] := hLA_eq_of htet_eq (hPw4 h01 hw1 hw2) (fun x => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
              constructor
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hα₂⟩
              · rintro ⟨rfl | rfl | rfl | rfl, _⟩
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr rfl)))
            rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
            exact hLen1_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _))
          · have hA : LAOf t = [α₀, α₁, α₂, w] := hLA_eq_of htet_eq (hPw4 h01 h12 hw2) (fun x => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
              constructor
              · rintro (rfl | rfl | rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hα₂⟩
                · exact ⟨Or.inl rfl, hwX⟩
              · rintro ⟨rfl | rfl | rfl | rfl, _⟩
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl)))
            rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
            exact hLen1_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _))
    · have hA : LAOf t = [α₀, α₁, α₂] := hLA_eq_of htet_eq (hPw3 h01 h12) (fun x => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hα₂⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
          · exact absurd hxX hwX
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl))
      have hB : LBOf t = [w] := hLB_eq_of htet_eq (hPw1 w) (fun x => by
        simp only [List.mem_singleton, Finset.mem_insert, Finset.mem_singleton, F]
        constructor
        · rintro rfl; exact ⟨Or.inl rfl, hwX⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
          · rfl
          · exact absurd hα₀ hxn
          · exact absurd hα₁ hxn
          · exact absurd hα₂ hxn)
      have hα₀_t : α₀ ∈ tetFinset t := by rw [htet_eq]; simp [F]
      have hα₁_t : α₁ ∈ tetFinset t := by rw [htet_eq]; simp [F]
      have hα₂_t : α₂ ∈ tetFinset t := by rw [htet_eq]; simp [F]
      have hp0 := hPair_mem_VSet ht hα₀_t hw_t hα₀ hwX
      have hp1 := hPair_mem_VSet ht hα₁_t hw_t hα₁ hwX
      have hp2 := hPair_mem_VSet ht hα₂_t hw_t hα₂ hwX
      rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
      exact hLen3_eval (b₁ := true) (b₂ := false) (b₃ := false)
        (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)))
        (decide_eq_false (hNotSub_of_mem (mk {α₂}) (hMem3_2 _ _ _)
          (hNotMem4 (hMk_sing_ne hα₂ hα₀ (ne_of_gt h02)) (hMk_sing_ne hα₂ hα₁ (ne_of_gt h12))
            (hMk_sing_ne_pair hα₂ hwX hp1) (hMk_sing_ne_pair hα₂ hwX hp2))))
        (decide_eq_false (hNotSub_of_mem (mk {α₂}) (hMem3_2 _ _ _)
          (hNotMem4 (hMk_sing_ne hα₂ hα₀ (ne_of_gt h02)) (hMk_sing_ne_pair hα₂ hwX hp0)
            (hMk_sing_ne_pair hα₂ hwX hp1) (hMk_sing_ne_pair hα₂ hwX hp2))))

  
  have hExt_E12 : ∀ (t₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n), t₀ ∈ K'.tets →
      ∀ (α₀ β₀ β₁ : Fin K'.n),
        β₀ < β₁ →
        α₀ ∈ X₀ → β₀ ∉ X₀ → β₁ ∉ X₀ →
        ({α₀, β₀, β₁} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
        let f : Finset (Fin nV) := {mk {α₀}, mk {α₀, β₀}, mk {α₀, β₁}}
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 1 ∨
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 2 := by
    intro t₀ ht₀ α₀ β₀ β₁ hβ01 hα₀ hβ₀ hβ₁ hF_t0 f
    let F : Finset (Fin K'.n) := {α₀, β₀, β₁}
    have hαβ₀ : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
    have hαβ₁ : α₀ ≠ β₁ := fun h => hβ₁ (h ▸ hα₀)
    have hF_card : F.card = 3 := hCard3_of_ne hαβ₀ hαβ₁ (ne_of_lt hβ01)
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t0⟩
    have hp_αβ0 : ({α₀, β₀} : Finset (Fin K'.n)) ∈ VSet :=
      hPair_mem_VSet ht₀ (hF_t0 (by simp [F])) (hF_t0 (by simp [F])) hα₀ hβ₀
    have hp_αβ1 : ({α₀, β₁} : Finset (Fin K'.n)) ∈ VSet :=
      hPair_mem_VSet ht₀ (hF_t0 (by simp [F])) (hF_t0 (by simp [F])) hα₀ hβ₁
    have hf_supp : f.biUnion vSupp = F := by
      dsimp only [f, F]
      rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet hα₀)) (hvSupp_mk hp_αβ0) (hvSupp_mk hp_αβ1), hU3_E12]
    refine hExt_master f F hF_card hF_simp hf_supp (fun t ht w hw_t hw_not htet_eq => ?_)
    have hw_neα : w ≠ α₀ := fun h => hw_not (by simp [F, h])
    have hw_ne0 : w ≠ β₀ := fun h => hw_not (by simp [F, h])
    have hw_ne1 : w ≠ β₁ := fun h => hw_not (by simp [F, h])
    by_cases hwX : w ∈ X₀
    · have hB : LBOf t = [β₀, β₁] := hLB_eq_of htet_eq (hPw2 hβ01) (fun x => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hβ₀⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₁⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
          · exact absurd hwX hxn
          · exact absurd hα₀ hxn
          · exact Or.inl rfl
          · exact Or.inr rfl)
      have hβ₀_t : β₀ ∈ tetFinset t := by rw [htet_eq]; simp [F]
      have hβ₁_t : β₁ ∈ tetFinset t := by rw [htet_eq]; simp [F]
      have hp_wβ0 := hPair_mem_VSet ht hw_t hβ₀_t hwX hβ₀
      have hp_wβ1 := hPair_mem_VSet ht hw_t hβ₁_t hwX hβ₁
      rcases lt_or_gt_of_ne hw_neα with hwα | hwα
      · have hA : LAOf t = [w, α₀] := hLA_eq_of htet_eq (hPw2 hwα) (fun x => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
          · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxX hβ₀
            · exact absurd hxX hβ₁)
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := false) (b₂ := false) (b₃ := true)
          (decide_eq_false (hNotSub_of_mem (mk {α₀}) (hMem3_0 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₀ hwX (ne_of_gt hwα)) (hMk_sing_ne_pair hα₀ hβ₀ hp_wβ0)
              (hMk_sing_ne_pair hα₀ hβ₁ hp_wβ1) (hMk_sing_ne_pair hα₀ hβ₁ hp_αβ1))))
          (decide_eq_false (hNotSub_of_mem (mk {α₀}) (hMem3_0 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₀ hwX (ne_of_gt hwα)) (hMk_sing_ne_pair hα₀ hβ₀ hp_wβ0)
              (hMk_sing_ne_pair hα₀ hβ₀ hp_αβ0) (hMk_sing_ne_pair hα₀ hβ₁ hp_αβ1))))
          (decide_eq_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
      · have hA : LAOf t = [α₀, w] := hLA_eq_of htet_eq (hPw2 hwα) (fun x => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
            · exact ⟨Or.inl rfl, hwX⟩
          · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact absurd hxX hβ₀
            · exact absurd hxX hβ₁)
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := true) (b₂ := false) (b₃ := false)
          (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)))
          (decide_eq_false (hNotSub_of_mem (mk {α₀, β₁}) (hMem3_2 _ _ _)
            (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₁ hp_αβ1))
              (hMk_pair_ne_pair hα₀ hβ₁ hα₀ hβ₀ hp_αβ1 hp_αβ0 (Or.inr (ne_of_gt hβ01)))
              (hMk_pair_ne_pair hα₀ hβ₁ hwX hβ₀ hp_αβ1 hp_wβ0 (Or.inl (ne_of_lt hwα)))
              (hMk_pair_ne_pair hα₀ hβ₁ hwX hβ₁ hp_αβ1 hp_wβ1 (Or.inl (ne_of_lt hwα))))))
          (decide_eq_false (hNotSub_of_mem (mk {α₀, β₁}) (hMem3_2 _ _ _)
            (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₁ hp_αβ1))
              (Ne.symm (hMk_sing_ne_pair hwX hβ₁ hp_αβ1))
              (hMk_pair_ne_pair hα₀ hβ₁ hwX hβ₀ hp_αβ1 hp_wβ0 (Or.inl (ne_of_lt hwα)))
              (hMk_pair_ne_pair hα₀ hβ₁ hwX hβ₁ hp_αβ1 hp_wβ1 (Or.inl (ne_of_lt hwα))))))
    · have hA : LAOf t = [α₀] := hLA_eq_of htet_eq (hPw1 α₀) (fun x => by
        simp only [List.mem_singleton, Finset.mem_insert, Finset.mem_singleton, F]
        constructor
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hα₀⟩
        · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
          · exact absurd hxX hwX
          · rfl
          · exact absurd hxX hβ₀
          · exact absurd hxX hβ₁)
      rcases lt_or_gt_of_ne hw_ne0 with hw0 | hw0
      · have hB : LBOf t = [w, β₀, β₁] := hLB_eq_of htet_eq (hPw3 hw0 hβ01) (fun x => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨Or.inl rfl, hwX⟩
            · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hβ₀⟩
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₁⟩
          · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
            · exact Or.inl rfl
            · exact absurd hα₀ hxn
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl))
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen1_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _))
      · rcases lt_or_gt_of_ne hw_ne1 with hw1 | hw1
        · have hB : LBOf t = [β₀, w, β₁] := hLB_eq_of htet_eq (hPw3 hw0 hw1) (fun x => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hβ₀⟩
              · exact ⟨Or.inl rfl, hwX⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₁⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
              · exact Or.inr (Or.inl rfl)
              · exact absurd hα₀ hxn
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl))
          rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen1_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _))
        · have hB : LBOf t = [β₀, β₁, w] := hLB_eq_of htet_eq (hPw3 hβ01 hw1) (fun x => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, F]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hβ₀⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₁⟩
              · exact ⟨Or.inl rfl, hwX⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
              · exact Or.inr (Or.inr rfl)
              · exact absurd hα₀ hxn
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl))
          rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen1_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _))
  
  have hE21_wIn_B : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {w α₀ α₁ β₀ : Fin K'.n},
      tetFinset t = insert w {α₀, α₁, β₀} → w ∈ X₀ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      LBOf t = [β₀] := by
    intro t w α₀ α₁ β₀ htet hwX hα₀ hα₁ hβ₀
    refine hLB_eq_of htet (hPw1 β₀) (fun x => ?_)
    simp only [List.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
      · exact absurd hwX hxn
      · exact absurd hα₀ hxn
      · exact absurd hα₁ hxn
      · rfl
  have hE21_wIn_A0 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {w α₀ α₁ β₀ : Fin K'.n},
      tetFinset t = insert w {α₀, α₁, β₀} → w < α₀ → α₀ < α₁ →
      w ∈ X₀ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      LAOf t = [w, α₀, α₁] := by
    intro t w α₀ α₁ β₀ htet hw0 hα01 hwX hα₀ hα₁ hβ₀
    refine hLA_eq_of htet (hPw3 hw0 hα01) (fun x => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hwX⟩
      · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hxX hβ₀
  have hE21_wIn_A1 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {w α₀ α₁ β₀ : Fin K'.n},
      tetFinset t = insert w {α₀, α₁, β₀} → α₀ < w → w < α₁ →
      w ∈ X₀ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      LAOf t = [α₀, w, α₁] := by
    intro t w α₀ α₁ β₀ htet hw0 hw1 hwX hα₀ hα₁ hβ₀
    refine hLA_eq_of htet (hPw3 hw0 hw1) (fun x => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
      · exact ⟨Or.inl rfl, hwX⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact absurd hxX hβ₀
  have hE21_wIn_A2 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {w α₀ α₁ β₀ : Fin K'.n},
      tetFinset t = insert w {α₀, α₁, β₀} → α₀ < α₁ → α₁ < w →
      w ∈ X₀ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      LAOf t = [α₀, α₁, w] := by
    intro t w α₀ α₁ β₀ htet hα01 hw1 hwX hα₀ hα₁ hβ₀
    refine hLA_eq_of htet (hPw3 hα01 hw1) (fun x => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
      · exact ⟨Or.inl rfl, hwX⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hxX hβ₀
  have hE21_wOut_A : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {w α₀ α₁ β₀ : Fin K'.n},
      tetFinset t = insert w {α₀, α₁, β₀} → α₀ < α₁ →
      w ∉ X₀ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      LAOf t = [α₀, α₁] := by
    intro t w α₀ α₁ β₀ htet hα01 hwX hα₀ hα₁ hβ₀
    refine hLA_eq_of htet (hPw2 hα01) (fun x => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hα₀⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hα₁⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxX⟩
      · exact absurd hxX hwX
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hxX hβ₀
  have hE21_wOut_B0 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {w α₀ α₁ β₀ : Fin K'.n},
      tetFinset t = insert w {α₀, α₁, β₀} → w < β₀ →
      w ∉ X₀ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      LBOf t = [w, β₀] := by
    intro t w α₀ α₁ β₀ htet hwβ hwX hα₀ hα₁ hβ₀
    refine hLB_eq_of htet (hPw2 hwβ) (fun x => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hwX⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
      · exact Or.inl rfl
      · exact absurd hα₀ hxn
      · exact absurd hα₁ hxn
      · exact Or.inr rfl
  have hE21_wOut_B1 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {w α₀ α₁ β₀ : Fin K'.n},
      tetFinset t = insert w {α₀, α₁, β₀} → β₀ < w →
      w ∉ X₀ → α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
      LBOf t = [β₀, w] := by
    intro t w α₀ α₁ β₀ htet hwβ hwX hα₀ hα₁ hβ₀
    refine hLB_eq_of htet (hPw2 hwβ) (fun x => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hβ₀⟩
      · exact ⟨Or.inl rfl, hwX⟩
    · rintro ⟨rfl | rfl | rfl | rfl, hxn⟩
      · exact Or.inr rfl
      · exact absurd hα₀ hxn
      · exact absurd hα₁ hxn
      · exact Or.inl rfl

  
  have hExt_E21_hi : ∀ (t₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n), t₀ ∈ K'.tets →
      ∀ (α₀ α₁ β₀ : Fin K'.n),
        α₀ < α₁ →
        α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
        ({α₀, α₁, β₀} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
        let f : Finset (Fin nV) := {mk {α₀}, mk {α₁}, mk {α₁, β₀}}
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 1 ∨
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 2 := by
    intro t₀ ht₀ α₀ α₁ β₀ hα01 hα₀ hα₁ hβ₀ hF_t0 f
    let F : Finset (Fin K'.n) := {α₀, α₁, β₀}
    have hα₀β : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
    have hα₁β : α₁ ≠ β₀ := fun h => hβ₀ (h ▸ hα₁)
    have hF_card : F.card = 3 := hCard3_of_ne (ne_of_lt hα01) hα₀β hα₁β
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t0⟩
    have hp_α1β : ({α₁, β₀} : Finset (Fin K'.n)) ∈ VSet :=
      hPair_mem_VSet ht₀ (hF_t0 (by simp [F])) (hF_t0 (by simp [F])) hα₁ hβ₀
    have hf_supp : f.biUnion vSupp = F := by
      dsimp only [f, F]
      rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet hα₀)) (hvSupp_mk (hSing_mem_VSet hα₁)) (hvSupp_mk hp_α1β),
          hU3_E21_hi]
    refine hExt_master f F hF_card hF_simp hf_supp (fun t ht w hw_t hw_not htet_eq => ?_)
    have hw_ne0 : w ≠ α₀ := fun h => hw_not (by simp [F, h])
    have hw_ne1 : w ≠ α₁ := fun h => hw_not (by simp [F, h])
    have hw_neβ : w ≠ β₀ := fun h => hw_not (by simp [F, h])
    have hα₀_t : α₀ ∈ tetFinset t := by rw [htet_eq]; simp [F]
    have hα₁_t : α₁ ∈ tetFinset t := by rw [htet_eq]; simp [F]
    have hβ₀_t : β₀ ∈ tetFinset t := by rw [htet_eq]; simp [F]
    have hp_α0β := hPair_mem_VSet ht hα₀_t hβ₀_t hα₀ hβ₀
    by_cases hwX : w ∈ X₀
    · have hB := hE21_wIn_B htet_eq hwX hα₀ hα₁ hβ₀
      have hp_wβ := hPair_mem_VSet ht hw_t hβ₀_t hwX hβ₀
      rcases lt_or_gt_of_ne hw_ne0 with hw0 | hw0
      · have hA := hE21_wIn_A0 htet_eq hw0 hα01 hwX hα₀ hα₁ hβ₀
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := true) (b₂ := false) (b₃ := false)
          (decide_eq_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
          (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₁ hwX (ne_of_gt (lt_trans hw0 hα01)))
              (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01))
              (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β) (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β))))
          (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₁ hwX (ne_of_gt (lt_trans hw0 hα01)))
              (hMk_sing_ne_pair hα₁ hβ₀ hp_wβ)
              (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β) (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β))))
      · rcases lt_or_gt_of_ne hw_ne1 with hw1 | hw1
        · have hA := hE21_wIn_A1 htet_eq hw0 hw1 hwX hα₀ hα₁ hβ₀
          rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := true) (b₂ := false) (b₃ := false)
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
            (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
              (hNotMem4 (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01))
                (hMk_sing_ne hα₁ hwX (ne_of_gt hw1))
                (hMk_sing_ne_pair hα₁ hβ₀ hp_wβ) (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β))))
            (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
              (hNotMem4 (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01))
                (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β)
                (hMk_sing_ne_pair hα₁ hβ₀ hp_wβ) (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β))))
        · have hA := hE21_wIn_A2 htet_eq hα01 hw1 hwX hα₀ hα₁ hβ₀
          rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := false) (b₂ := true) (b₃ := false)
            (decide_eq_false (hNotSub_of_mem (mk {α₁, β₀}) (hMem3_2 _ _ _)
              (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α1β))
                (Ne.symm (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β))
                (Ne.symm (hMk_sing_ne_pair hwX hβ₀ hp_α1β))
                (hMk_pair_ne_pair hα₁ hβ₀ hwX hβ₀ hp_α1β hp_wβ (Or.inl (ne_of_lt hw1))))))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)))
            (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
              (hNotMem4 (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01))
                (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β)
                (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β) (hMk_sing_ne_pair hα₁ hβ₀ hp_wβ))))
    · have hA := hE21_wOut_A htet_eq hα01 hwX hα₀ hα₁ hβ₀
      have hp_α0w := hPair_mem_VSet ht hα₀_t hw_t hα₀ hwX
      have hp_α1w := hPair_mem_VSet ht hα₁_t hw_t hα₁ hwX
      rcases lt_or_gt_of_ne hw_neβ with hwβ | hwβ
      · have hB := hE21_wOut_B0 htet_eq hwβ hwX hα₀ hα₁ hβ₀
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := false) (b₂ := false) (b₃ := true)
          (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01)) (hMk_sing_ne_pair hα₁ hwX hp_α0w)
              (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β) (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β))))
          (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01)) (hMk_sing_ne_pair hα₁ hwX hp_α0w)
              (hMk_sing_ne_pair hα₁ hwX hp_α1w) (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β))))
          (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)))
      · have hB := hE21_wOut_B1 htet_eq hwβ hwX hα₀ hα₁ hβ₀
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := false) (b₂ := false) (b₃ := true)
          (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01)) (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β)
              (hMk_sing_ne_pair hα₁ hwX hp_α0w) (hMk_sing_ne_pair hα₁ hwX hp_α1w))))
          (decide_eq_false (hNotSub_of_mem (mk {α₁}) (hMem3_1 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₁ hα₀ (ne_of_gt hα01)) (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β)
              (hMk_sing_ne_pair hα₁ hβ₀ hp_α1β) (hMk_sing_ne_pair hα₁ hwX hp_α1w))))
          (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)))

  
  have hExt_E21_lo : ∀ (t₀ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n), t₀ ∈ K'.tets →
      ∀ (α₀ α₁ β₀ : Fin K'.n),
        α₀ < α₁ →
        α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ →
        ({α₀, α₁, β₀} : Finset (Fin K'.n)) ⊆ tetFinset t₀ →
        let f : Finset (Fin nV) := {mk {α₀}, mk {α₀, β₀}, mk {α₁, β₀}}
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 1 ∨
        (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 2 := by
    intro t₀ ht₀ α₀ α₁ β₀ hα01 hα₀ hα₁ hβ₀ hF_t0 f
    let F : Finset (Fin K'.n) := {α₀, α₁, β₀}
    have hα₀β : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
    have hα₁β : α₁ ≠ β₀ := fun h => hβ₀ (h ▸ hα₁)
    have hF_card : F.card = 3 := hCard3_of_ne (ne_of_lt hα01) hα₀β hα₁β
    have hF_simp : K'.isSimplexOf F := ⟨⟨α₀, by simp [F]⟩, t₀, ht₀, hF_t0⟩
    have hp_α0β0 : ({α₀, β₀} : Finset (Fin K'.n)) ∈ VSet :=
      hPair_mem_VSet ht₀ (hF_t0 (by simp [F])) (hF_t0 (by simp [F])) hα₀ hβ₀
    have hp_α1β0 : ({α₁, β₀} : Finset (Fin K'.n)) ∈ VSet :=
      hPair_mem_VSet ht₀ (hF_t0 (by simp [F])) (hF_t0 (by simp [F])) hα₁ hβ₀
    have hf_supp : f.biUnion vSupp = F := by
      dsimp only [f, F]
      rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet hα₀)) (hvSupp_mk hp_α0β0) (hvSupp_mk hp_α1β0),
          hU3_E21_lo]
    refine hExt_master f F hF_card hF_simp hf_supp (fun t ht w hw_t hw_not htet_eq => ?_)
    have hw_ne0 : w ≠ α₀ := fun h => hw_not (by simp [F, h])
    have hw_ne1 : w ≠ α₁ := fun h => hw_not (by simp [F, h])
    have hw_neβ : w ≠ β₀ := fun h => hw_not (by simp [F, h])
    have hα₀_t : α₀ ∈ tetFinset t := by rw [htet_eq]; simp [F]
    have hα₁_t : α₁ ∈ tetFinset t := by rw [htet_eq]; simp [F]
    have hβ₀_t : β₀ ∈ tetFinset t := by rw [htet_eq]; simp [F]
    by_cases hwX : w ∈ X₀
    · have hB := hE21_wIn_B htet_eq hwX hα₀ hα₁ hβ₀
      have hp_wβ := hPair_mem_VSet ht hw_t hβ₀_t hwX hβ₀
      rcases lt_or_gt_of_ne hw_ne0 with hw0 | hw0
      · have hA := hE21_wIn_A0 htet_eq hw0 hα01 hwX hα₀ hα₁ hβ₀
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := false) (b₂ := true) (b₃ := false)
          (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
            (hNotMem4 (Ne.symm (hMk_sing_ne_pair hwX hβ₀ hp_α0β0))
              (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
              (Ne.symm (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β0))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hβ₀ hp_α0β0 hp_α1β0 (Or.inl (ne_of_lt hα01))))))
          (decide_eq_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
          (decide_eq_false (hNotSub_of_mem (mk {α₀}) (hMem3_0 _ _ _)
            (hNotMem4 (hMk_sing_ne hα₀ hwX (ne_of_gt hw0)) (hMk_sing_ne_pair hα₀ hβ₀ hp_wβ)
              (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0) (hMk_sing_ne_pair hα₀ hβ₀ hp_α1β0))))
      · rcases lt_or_gt_of_ne hw_ne1 with hw1 | hw1
        · have hA := hE21_wIn_A1 htet_eq hw0 hw1 hwX hα₀ hα₁ hβ₀
          rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := false) (b₂ := false) (b₃ := true)
            (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
              (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
                (Ne.symm (hMk_sing_ne_pair hwX hβ₀ hp_α0β0))
                (Ne.symm (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β0))
                (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hβ₀ hp_α0β0 hp_α1β0 (Or.inl (ne_of_lt hα01))))))
            (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
              (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
                (Ne.symm (hMk_sing_ne_pair hwX hβ₀ hp_α0β0))
                (hMk_pair_ne_pair hα₀ hβ₀ hwX hβ₀ hp_α0β0 hp_wβ (Or.inl (ne_of_lt hw0)))
                (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hβ₀ hp_α0β0 hp_α1β0 (Or.inl (ne_of_lt hα01))))))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)))
        · have hA := hE21_wIn_A2 htet_eq hα01 hw1 hwX hα₀ hα₁ hβ₀
          rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := false) (b₂ := false) (b₃ := true)
            (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
              (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
                (Ne.symm (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β0))
                (Ne.symm (hMk_sing_ne_pair hwX hβ₀ hp_α0β0))
                (hMk_pair_ne_pair hα₀ hβ₀ hwX hβ₀ hp_α0β0 hp_wβ (Or.inl (ne_of_lt (lt_trans hα01 hw1)))))))
            (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
              (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
                (Ne.symm (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β0))
                (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hβ₀ hp_α0β0 hp_α1β0 (Or.inl (ne_of_lt hα01)))
                (hMk_pair_ne_pair hα₀ hβ₀ hwX hβ₀ hp_α0β0 hp_wβ (Or.inl (ne_of_lt (lt_trans hα01 hw1)))))))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)))
    · have hA := hE21_wOut_A htet_eq hα01 hwX hα₀ hα₁ hβ₀
      have hp_α0w := hPair_mem_VSet ht hα₀_t hw_t hα₀ hwX
      have hp_α1w := hPair_mem_VSet ht hα₁_t hw_t hα₁ hwX
      rcases lt_or_gt_of_ne hw_neβ with hwβ | hwβ
      · have hB := hE21_wOut_B0 htet_eq hwβ hwX hα₀ hα₁ hβ₀
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := true) (b₂ := false) (b₃ := false)
          (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
          (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
            (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₀ hwX hp_α0β0 hp_α0w (Or.inr (ne_of_gt hwβ)))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hwX hp_α0β0 hp_α1w (Or.inl (ne_of_lt hα01)))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hβ₀ hp_α0β0 hp_α1β0 (Or.inl (ne_of_lt hα01))))))
          (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
            (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
              (Ne.symm (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β0))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hwX hp_α0β0 hp_α1w (Or.inl (ne_of_lt hα01)))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hβ₀ hp_α0β0 hp_α1β0 (Or.inl (ne_of_lt hα01))))))
      · have hB := hE21_wOut_B1 htet_eq hwβ hwX hα₀ hα₁ hβ₀
        rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
        exact hLen3_eval (b₁ := false) (b₂ := true) (b₃ := false)
          (decide_eq_false (hNotSub_of_mem (mk {α₁, β₀}) (hMem3_2 _ _ _)
            (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α1β0))
              (hMk_pair_ne_pair hα₁ hβ₀ hα₀ hβ₀ hp_α1β0 hp_α0β0 (Or.inl (ne_of_gt hα01)))
              (hMk_pair_ne_pair hα₁ hβ₀ hα₀ hwX hp_α1β0 hp_α0w (Or.inl (ne_of_gt hα01)))
              (hMk_pair_ne_pair hα₁ hβ₀ hα₁ hwX hp_α1β0 hp_α1w (Or.inr (ne_of_lt hwβ))))))
          (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _)))
          (decide_eq_false (hNotSub_of_mem (mk {α₀, β₀}) (hMem3_1 _ _ _)
            (hNotMem4 (Ne.symm (hMk_sing_ne_pair hα₀ hβ₀ hp_α0β0))
              (Ne.symm (hMk_sing_ne_pair hα₁ hβ₀ hp_α0β0))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hβ₀ hp_α0β0 hp_α1β0 (Or.inl (ne_of_lt hα01)))
              (hMk_pair_ne_pair hα₀ hβ₀ hα₁ hwX hp_α0β0 hp_α1w (Or.inl (ne_of_lt hα01))))))
  
  have hFaceCnt : ∀ f : Finset (Fin nV), f.card = 3 → V_op.isSimplexOf f →
      (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 1 ∨
      (tetsV.filter (fun q => decide (f ⊆ tetFinset q))).length = 2 := by
    intro f hf_card ⟨_, q₀, hq₀_V, hf_sub_q₀⟩
    have hq₀_card : (tetFinset q₀).card = 4 := hCard4 q₀ hq₀_V
    rcases List.mem_flatMap.mp hq₀_V with ⟨t₀, ht₀, hq₀_emit⟩
    obtain ⟨hpA, hpB, hsetA, hsetB, hUnionAB, _⟩ := hLALB_props t₀ ht₀
    have hMemA : ∀ x ∈ LAOf t₀, x ∈ tetFinset t₀ ∧ x ∈ X₀ :=
      fun x hx => Finset.mem_inter.mp (hsetA ▸ List.mem_toFinset.mpr hx)
    have hMemB : ∀ x ∈ LBOf t₀, x ∈ tetFinset t₀ ∧ x ∉ X₀ :=
      fun x hx => Finset.mem_sdiff.mp (hsetB ▸ List.mem_toFinset.mpr hx)
    rw [hEmit_eq_map t₀] at hq₀_emit
    rcases hTetArms t₀ ht₀ with
      ⟨b₀, b₁, b₂, b₃, hA, hB⟩ |
      ⟨a₀, b₀, b₁, b₂, hA, hB⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB⟩ |
      ⟨a₀, a₁, a₂, b₀, hA, hB⟩ |
      ⟨a₀, a₁, a₂, a₃, hA, hB⟩
    · rw [hA, hB] at hq₀_emit; simp [rawEmitOf] at hq₀_emit
    · 
      have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have hb₀ := hMemB b₀ (by rw [hB]; simp)
      have hb₁ := hMemB b₁ (by rw [hB]; simp)
      have hb₂ := hMemB b₂ (by rw [hB]; simp)
      obtain ⟨hb01, hb02, hb12⟩ := hPw3_iff (hB ▸ hpB)
      have hp0 := hPair_mem_VSet ht₀ ha₀.1 hb₀.1 ha₀.2 hb₀.2
      have hp1 := hPair_mem_VSet ht₀ ha₀.1 hb₁.1 ha₀.2 hb₁.2
      have hp2 := hPair_mem_VSet ht₀ ha₀.1 hb₂.1 ha₀.2 hb₂.2
      have htet_eq : tetFinset t₀ = {a₀, b₀, b₁, b₂} := by
        rw [← hUnionAB, hA, hB, hUnion_1_3]
      rw [hA, hB] at hq₀_emit; dsimp only [rawEmitOf] at hq₀_emit
      rw [List.map_singleton, List.mem_singleton] at hq₀_emit; subst hq₀_emit
      rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
      rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
      · 
        refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inl ?_)
        · rw [hBiU3_eq (hvSupp_mk hp0) (hvSupp_mk hp1) (hvSupp_mk hp2), htet_eq, hU3_cut13]
        · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen1_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _))
      · exact hExt_E12 t₀ ht₀ a₀ b₁ b₂ hb12 ha₀.2 hb₁.2 hb₂.2
          (hSub3_of_mem ha₀.1 hb₁.1 hb₂.1)
      · exact hExt_E12 t₀ ht₀ a₀ b₀ b₂ hb02 ha₀.2 hb₀.2 hb₂.2
          (hSub3_of_mem ha₀.1 hb₀.1 hb₂.1)
      · exact hExt_E12 t₀ ht₀ a₀ b₀ b₁ hb01 ha₀.2 hb₀.2 hb₁.2
          (hSub3_of_mem ha₀.1 hb₀.1 hb₁.1)
    · 
      have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have ha₁ := hMemA a₁ (by rw [hA]; simp)
      have hb₀ := hMemB b₀ (by rw [hB]; simp)
      have hb₁ := hMemB b₁ (by rw [hB]; simp)
      replace hpA : a₀ < a₁ := hPw2_iff (hA ▸ hpA)
      replace hpB : b₀ < b₁ := hPw2_iff (hB ▸ hpB)
      have hp00 := hPair_mem_VSet ht₀ ha₀.1 hb₀.1 ha₀.2 hb₀.2
      have hp01 := hPair_mem_VSet ht₀ ha₀.1 hb₁.1 ha₀.2 hb₁.2
      have hp10 := hPair_mem_VSet ht₀ ha₁.1 hb₀.1 ha₁.2 hb₀.2
      have hp11 := hPair_mem_VSet ht₀ ha₁.1 hb₁.1 ha₁.2 hb₁.2
      have htet_eq : tetFinset t₀ = {a₀, a₁, b₀, b₁} := by
        rw [← hUnionAB, hA, hB, hUnion_2_2]
      let m₀₀ := mk {a₀, b₀}; let m₀₁ := mk {a₀, b₁}; let m₁₀ := mk {a₁, b₀}; let m₁₁ := mk {a₁, b₁}
      have hm01_not_T2 : m₀₁ ∉ tetFinset (mk {a₀}, m₀₀, m₁₀, m₁₁) := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₁.2 hp01))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₀.2 hb₀.2 hp01 hp00 (Or.inr (ne_of_gt hpB)))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₀.2 hp01 hp10 (Or.inl (ne_of_lt hpA)))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₁.2 hp01 hp11 (Or.inl (ne_of_lt hpA)))
      have hm01_not_T3 : m₀₁ ∉ tetFinset (mk {a₀}, mk {a₁}, m₁₀, m₁₁) := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₁.2 hp01))
        (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₁.2 hp01))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₀.2 hp01 hp10 (Or.inl (ne_of_lt hpA)))
        (hMk_pair_ne_pair ha₀.2 hb₁.2 ha₁.2 hb₁.2 hp01 hp11 (Or.inl (ne_of_lt hpA)))
      have hm00_not_T3 : m₀₀ ∉ tetFinset (mk {a₀}, mk {a₁}, m₁₀, m₁₁) := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₀.2 hp00))
        (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₀.2 hp00))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₀.2 hp00 hp10 (Or.inl (ne_of_lt hpA)))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₁.2 hp00 hp11 (Or.inl (ne_of_lt hpA)))
      have hm10_not_T1 : m₁₀ ∉ tetFinset (mk {a₀}, m₀₀, m₀₁, m₁₁) := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₀.2 hp10))
        (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₀.2 hb₀.2 hp10 hp00 (Or.inl (ne_of_gt hpA)))
        (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₀.2 hb₁.2 hp10 hp01 (Or.inl (ne_of_gt hpA)))
        (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₁.2 hb₁.2 hp10 hp11 (Or.inr (ne_of_lt hpB)))
      have hWall_T12 : (tetsV.filter (fun q => decide (({mk {a₀}, m₀₀, m₁₁} : Finset (Fin nV)) ⊆ tetFinset q))).length = 1 ∨
          (tetsV.filter (fun q => decide (({mk {a₀}, m₀₀, m₁₁} : Finset (Fin nV)) ⊆ tetFinset q))).length = 2 := by
        refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inr ?_)
        · dsimp only [m₀₀, m₁₁]
          rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk hp00) (hvSupp_mk hp11), htet_eq, hU3_wT12]
        · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := true) (b₂ := true) (b₃ := false)
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)))
            (decide_eq_false (hNotSub_of_mem m₀₀ (hMem3_1 _ _ _) hm00_not_T3))
      have hWall_T23 : (tetsV.filter (fun q => decide (({mk {a₀}, m₁₀, m₁₁} : Finset (Fin nV)) ⊆ tetFinset q))).length = 1 ∨
          (tetsV.filter (fun q => decide (({mk {a₀}, m₁₀, m₁₁} : Finset (Fin nV)) ⊆ tetFinset q))).length = 2 := by
        refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inr ?_)
        · dsimp only [m₁₀, m₁₁]
          rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk hp10) (hvSupp_mk hp11), htet_eq, hU3_wT23]
        · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := false) (b₂ := true) (b₃ := true)
            (decide_eq_false (hNotSub_of_mem m₁₀ (hMem3_1 _ _ _) hm10_not_T1))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
      rw [hA, hB] at hq₀_emit; dsimp only [rawEmitOf] at hq₀_emit
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq₀_emit
      rcases hq₀_emit with rfl | rfl | rfl
      · 
        rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
        rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
        · 
          refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inl ?_)
          · dsimp only [m₀₀, m₀₁, m₁₁]
            rw [hBiU3_eq (hvSupp_mk hp00) (hvSupp_mk hp01) (hvSupp_mk hp11), htet_eq, hU3_cutT1]
          · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
            exact hLen3_eval (b₁ := true) (b₂ := false) (b₃ := false)
              (decide_eq_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
              (decide_eq_false (hNotSub_of_mem m₀₁ (hMem3_1 _ _ _) hm01_not_T2))
              (decide_eq_false (hNotSub_of_mem m₀₁ (hMem3_1 _ _ _) hm01_not_T3))
        · exact hExt_E21_lo t₀ ht₀ a₀ a₁ b₁ hpA ha₀.2 ha₁.2 hb₁.2 (hSub3_of_mem ha₀.1 ha₁.1 hb₁.1)
        · exact hWall_T12
        · exact hExt_E12 t₀ ht₀ a₀ b₀ b₁ hpB ha₀.2 hb₀.2 hb₁.2 (hSub3_of_mem ha₀.1 hb₀.1 hb₁.1)
      · 
        rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
        rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
        · 
          refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inl ?_)
          · dsimp only [m₀₀, m₁₀, m₁₁]
            rw [hBiU3_eq (hvSupp_mk hp00) (hvSupp_mk hp10) (hvSupp_mk hp11), htet_eq, hU3_cutT2]
          · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
            exact hLen3_eval (b₁ := false) (b₂ := true) (b₃ := false)
              (decide_eq_false (hNotSub_of_mem m₁₀ (hMem3_1 _ _ _) hm10_not_T1))
              (decide_eq_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
              (decide_eq_false (hNotSub_of_mem m₀₀ (hMem3_0 _ _ _) hm00_not_T3))
        · exact hWall_T23
        · exact hWall_T12
        · exact hExt_E21_lo t₀ ht₀ a₀ a₁ b₀ hpA ha₀.2 ha₁.2 hb₀.2 (hSub3_of_mem ha₀.1 ha₁.1 hb₀.1)
      · 
        rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
        rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
        · exact hExt_E12 t₀ ht₀ a₁ b₀ b₁ hpB ha₁.2 hb₀.2 hb₁.2 (hSub3_of_mem ha₁.1 hb₀.1 hb₁.1)
        · exact hWall_T23
        · exact hExt_E21_hi t₀ ht₀ a₀ a₁ b₁ hpA ha₀.2 ha₁.2 hb₁.2 (hSub3_of_mem ha₀.1 ha₁.1 hb₁.1)
        · exact hExt_E21_hi t₀ ht₀ a₀ a₁ b₀ hpA ha₀.2 ha₁.2 hb₀.2 (hSub3_of_mem ha₀.1 ha₁.1 hb₀.1)
    · 
      have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have ha₁ := hMemA a₁ (by rw [hA]; simp)
      have ha₂ := hMemA a₂ (by rw [hA]; simp)
      have hb₀ := hMemB b₀ (by rw [hB]; simp)
      obtain ⟨ha01, ha02, ha12⟩ := hPw3_iff (hA ▸ hpA)
      have hp0 := hPair_mem_VSet ht₀ ha₀.1 hb₀.1 ha₀.2 hb₀.2
      have hp1 := hPair_mem_VSet ht₀ ha₁.1 hb₀.1 ha₁.2 hb₀.2
      have hp2 := hPair_mem_VSet ht₀ ha₂.1 hb₀.1 ha₂.2 hb₀.2
      have htet_eq : tetFinset t₀ = {a₀, a₁, a₂, b₀} := by
        rw [← hUnionAB, hA, hB, hUnion_3_1]
      let m₀ := mk {a₀, b₀}; let m₁ := mk {a₁, b₀}; let m₂ := mk {a₂, b₀}
      have ha1_not_P3 : mk {a₁} ∉ tetFinset (mk {a₀}, m₀, m₁, m₂) := hNotMem4
        (hMk_sing_ne ha₁.2 ha₀.2 (ne_of_gt ha01)) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp0)
        (hMk_sing_ne_pair ha₁.2 hb₀.2 hp1) (hMk_sing_ne_pair ha₁.2 hb₀.2 hp2)
      have hm1_not_P1 : m₁ ∉ tetFinset (mk {a₀}, mk {a₁}, mk {a₂}, m₂) := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₀.2 hp1)) (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₀.2 hp1))
        (Ne.symm (hMk_sing_ne_pair ha₂.2 hb₀.2 hp1))
        (hMk_pair_ne_pair ha₁.2 hb₀.2 ha₂.2 hb₀.2 hp1 hp2 (Or.inl (ne_of_lt ha12)))
      have hm0_not_P1 : m₀ ∉ tetFinset (mk {a₀}, mk {a₁}, mk {a₂}, m₂) := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₀.2 hp0)) (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₀.2 hp0))
        (Ne.symm (hMk_sing_ne_pair ha₂.2 hb₀.2 hp0))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₂.2 hb₀.2 hp0 hp2 (Or.inl (ne_of_lt ha02)))
      have hm0_not_P2 : m₀ ∉ tetFinset (mk {a₀}, mk {a₁}, m₁, m₂) := hNotMem4
        (Ne.symm (hMk_sing_ne_pair ha₀.2 hb₀.2 hp0)) (Ne.symm (hMk_sing_ne_pair ha₁.2 hb₀.2 hp0))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₁.2 hb₀.2 hp0 hp1 (Or.inl (ne_of_lt ha01)))
        (hMk_pair_ne_pair ha₀.2 hb₀.2 ha₂.2 hb₀.2 hp0 hp2 (Or.inl (ne_of_lt ha02)))
      have hWall_P12 : (tetsV.filter (fun q => decide (({mk {a₀}, mk {a₁}, m₂} : Finset (Fin nV)) ⊆ tetFinset q))).length = 1 ∨
          (tetsV.filter (fun q => decide (({mk {a₀}, mk {a₁}, m₂} : Finset (Fin nV)) ⊆ tetFinset q))).length = 2 := by
        refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inr ?_)
        · dsimp only [m₂]
          rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk (hSing_mem_VSet ha₁.2)) (hvSupp_mk hp2),
              htet_eq, hU3_wP12]
        · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := true) (b₂ := true) (b₃ := false)
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_1 _ _ _ _) (hMem4_3 _ _ _ _)))
            (decide_eq_false (hNotSub_of_mem (mk {a₁}) (hMem3_1 _ _ _) ha1_not_P3))
      have hWall_P23 : (tetsV.filter (fun q => decide (({mk {a₀}, m₁, m₂} : Finset (Fin nV)) ⊆ tetFinset q))).length = 1 ∨
          (tetsV.filter (fun q => decide (({mk {a₀}, m₁, m₂} : Finset (Fin nV)) ⊆ tetFinset q))).length = 2 := by
        refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inr ?_)
        · dsimp only [m₁, m₂]
          rw [hBiU3_eq (hvSupp_mk (hSing_mem_VSet ha₀.2)) (hvSupp_mk hp1) (hvSupp_mk hp2),
              htet_eq, hU3_wP23]
        · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
          exact hLen3_eval (b₁ := false) (b₂ := true) (b₃ := true)
            (decide_eq_false (hNotSub_of_mem m₁ (hMem3_1 _ _ _) hm1_not_P1))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
            (decide_eq_true (hSub3_of_mem (hMem4_0 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
      rw [hA, hB] at hq₀_emit; dsimp only [rawEmitOf] at hq₀_emit
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq₀_emit
      rcases hq₀_emit with rfl | rfl | rfl
      · 
        rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
        rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
        · exact hExt_E21_hi t₀ ht₀ a₁ a₂ b₀ ha12 ha₁.2 ha₂.2 hb₀.2 (hSub3_of_mem ha₁.1 ha₂.1 hb₀.1)
        · exact hExt_E21_hi t₀ ht₀ a₀ a₂ b₀ ha02 ha₀.2 ha₂.2 hb₀.2 (hSub3_of_mem ha₀.1 ha₂.1 hb₀.1)
        · exact hWall_P12
        · exact hExt_E30 t₀ ht₀ a₀ a₁ a₂ ha01 ha12 ha₀.2 ha₁.2 ha₂.2 (hSub3_of_mem ha₀.1 ha₁.1 ha₂.1)
      · 
        rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
        rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
        · exact hExt_E21_lo t₀ ht₀ a₁ a₂ b₀ ha12 ha₁.2 ha₂.2 hb₀.2 (hSub3_of_mem ha₁.1 ha₂.1 hb₀.1)
        · exact hWall_P23
        · exact hWall_P12
        · exact hExt_E21_hi t₀ ht₀ a₀ a₁ b₀ ha01 ha₀.2 ha₁.2 hb₀.2 (hSub3_of_mem ha₀.1 ha₁.1 hb₀.1)
      · 
        rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
        rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
        · 
          refine hIntCut_cnt t₀ ht₀ _ ?_ (Or.inl ?_)
          · dsimp only [m₀, m₁, m₂]
            rw [hBiU3_eq (hvSupp_mk hp0) (hvSupp_mk hp1) (hvSupp_mk hp2), htet_eq, hU3_cutP3]
          · rw [hLocCnt_raw, hA, hB]; dsimp only [rawEmitOf]
            exact hLen3_eval (b₁ := false) (b₂ := false) (b₃ := true)
              (decide_eq_false (hNotSub_of_mem m₀ (hMem3_0 _ _ _) hm0_not_P1))
              (decide_eq_false (hNotSub_of_mem m₀ (hMem3_0 _ _ _) hm0_not_P2))
              (decide_eq_true (hSub3_of_mem (hMem4_1 _ _ _ _) (hMem4_2 _ _ _ _) (hMem4_3 _ _ _ _)))
        · exact hWall_P23
        · exact hExt_E21_lo t₀ ht₀ a₀ a₂ b₀ ha02 ha₀.2 ha₂.2 hb₀.2 (hSub3_of_mem ha₀.1 ha₂.1 hb₀.1)
        · exact hExt_E21_lo t₀ ht₀ a₀ a₁ b₀ ha01 ha₀.2 ha₁.2 hb₀.2 (hSub3_of_mem ha₀.1 ha₁.1 hb₀.1)
    · 
      have ha₀ := hMemA a₀ (by rw [hA]; simp)
      have ha₁ := hMemA a₁ (by rw [hA]; simp)
      have ha₂ := hMemA a₂ (by rw [hA]; simp)
      have ha₃ := hMemA a₃ (by rw [hA]; simp)
      obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23⟩ := hPw4_iff (hA ▸ hpA)
      rw [hA, hB] at hq₀_emit; dsimp only [rawEmitOf] at hq₀_emit
      rw [List.map_singleton, List.mem_singleton] at hq₀_emit; subst hq₀_emit
      rw [hOrient_tetFinset] at hf_sub_q₀ hq₀_card
      rcases hSub4_card3 hq₀_card hf_sub_q₀ hf_card with rfl | rfl | rfl | rfl
      · exact hExt_E30 t₀ ht₀ a₁ a₂ a₃ ha12 ha23 ha₁.2 ha₂.2 ha₃.2 (hSub3_of_mem ha₁.1 ha₂.1 ha₃.1)
      · exact hExt_E30 t₀ ht₀ a₀ a₂ a₃ ha02 ha23 ha₀.2 ha₂.2 ha₃.2 (hSub3_of_mem ha₀.1 ha₂.1 ha₃.1)
      · exact hExt_E30 t₀ ht₀ a₀ a₁ a₃ ha01 ha13 ha₀.2 ha₁.2 ha₃.2 (hSub3_of_mem ha₀.1 ha₁.1 ha₃.1)
      · exact hExt_E30 t₀ ht₀ a₀ a₁ a₂ ha01 ha12 ha₀.2 ha₁.2 ha₂.2 (hSub3_of_mem ha₀.1 ha₁.1 ha₂.1)

  
  have hPreconn : IsPreconnected V_op.carrier := by
    obtain ⟨hm1, hGridTris, _⟩ := hDisk
    let AdjV : Fin nV → Fin nV → Prop :=
      fun u v => ∃ q ∈ tetsV, u ∈ tetFinset q ∧ v ∈ tetFinset q
    have hAdj_top : ∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ a' ∈ tetFinset t,
        a ∈ X₀ → a' ∈ X₀ → AdjV (mk {a}) (mk {a'}) := by
      intro t ht a hat a' ha't haX ha'X
      obtain ⟨q, hq_emit, hmem⟩ := hTop_tet t ht ⟨a, hat, haX⟩
      exact ⟨q, List.mem_flatMap.mpr ⟨t, ht, hq_emit⟩, hmem a hat haX, hmem a' ha't ha'X⟩
    have hf'_mem_X0 : ∀ u : GridVert m, f' u ∈ X₀ :=
      fun u => (hX₀_mem_iff (f' u)).mpr ⟨u, rfl⟩
    let gVert : ∀ (ix iy : ℕ), ix < 2 * m + 1 → iy < 2 * m + 1 → GridVert m :=
      fun ix iy hix hiy => (⟨ix, hix⟩, ⟨iy, hiy⟩)
    let v₀ : Fin nV := mk {f' (gVert 0 0 (by omega) (by omega))}

    have hRow0 : ∀ (ix : ℕ) (hix : ix < 2 * m + 1),
        Relation.ReflTransGen AdjV v₀ (mk {f' (gVert ix 0 hix (by omega))}) := by
      intro ix
      induction ix with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk1
        have hk : k < 2 * m + 1 := by omega
        refine (ih hk).tail ?_
        obtain ⟨t, ht, hsub⟩ := (hGridTris k 0 hk1 (by omega)).1
        refine hAdj_top t ht _ (hsub (by simp [gVert])) _ (hsub (by simp [gVert]))
          (hf'_mem_X0 _) (hf'_mem_X0 _)

    have hCol : ∀ (ix : ℕ) (hix : ix < 2 * m + 1) (iy : ℕ) (hiy : iy < 2 * m + 1),
        Relation.ReflTransGen AdjV v₀ (mk {f' (gVert ix iy hix hiy)}) := by
      intro ix hix iy
      induction iy with
      | zero => intro _; exact hRow0 ix hix
      | succ k ih =>
        intro hk1
        have hk : k < 2 * m + 1 := by omega
        refine (ih hk).tail ?_
        by_cases hix1 : ix + 1 < 2 * m + 1
        · obtain ⟨t, ht, hsub⟩ := (hGridTris ix k hix1 hk1).2
          exact hAdj_top t ht _ (hsub (by simp [gVert])) _ (hsub (by simp [gVert]))
            (hf'_mem_X0 _) (hf'_mem_X0 _)
        · have hix_eq : ix = 2 * m := by omega
          let ix' : ℕ := 2 * m - 1
          have hix'1 : ix' + 1 < 2 * m + 1 := by dsimp [ix']; omega
          obtain ⟨t, ht, hsub⟩ := (hGridTris ix' k hix'1 hk1).1
          have hv1 : gVert ix k hix hk = (⟨ix' + 1, hix'1⟩, ⟨k, hk⟩) := by
            ext <;> simp [gVert, ix'] <;> omega
          have hv2 : gVert ix (k + 1) hix hk1 = (⟨ix' + 1, hix'1⟩, ⟨k + 1, hk1⟩) := by
            ext <;> simp [gVert, ix'] <;> omega
          rw [hv1, hv2]
          exact hAdj_top t ht _ (hsub (by simp)) _ (hsub (by simp))
            (hf'_mem_X0 _) (hf'_mem_X0 _)

    have hGrid_reach : ∀ u : GridVert m, Relation.ReflTransGen AdjV v₀ (mk {f' u}) := by
      rintro ⟨⟨ix, hix⟩, ⟨iy, hiy⟩⟩
      exact hCol ix hix iy hiy

    have hAll_reach : ∀ v : Fin nV, Relation.ReflTransGen AdjV v₀ v := by
      intro v
      have hv_eq := (hmk_vSupp v).symm
      rcases hVSet_cases (hvSupp_mem v) with ⟨a, haX, hs⟩ | ⟨a, haX, b, hbX, ⟨t, ht, hat, hbt⟩, hs⟩
      · rcases (hX₀_mem_iff a).mp haX with ⟨u, rfl⟩
        rw [hv_eq, hs]; exact hGrid_reach u
      · obtain ⟨q, hq_emit, ⟨a₀_w, ha₀_t, ha₀_X, ha₀_q⟩, hmid_q⟩ := hMid_tet t ht a hat b hbt haX hbX
        rcases (hX₀_mem_iff a₀_w).mp ha₀_X with ⟨u, rfl⟩
        rw [hv_eq, hs]
        exact (hGrid_reach u).tail ⟨q, List.mem_flatMap.mpr ⟨t, ht, hq_emit⟩, ha₀_q, hmid_q⟩

    have hSimp_conv : ∀ S : Finset (Fin nV), IsPreconnected (simplexCarrier nV S) := by
      intro S
      refine (show Convex ℝ (simplexCarrier nV S) from ?_).isPreconnected
      rintro x ⟨hx_nn, hx_sum, hx_supp⟩ y ⟨hy_nn, hy_sum, hy_supp⟩ a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx_nn i)) (mul_nonneg hb (hy_nn i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx_sum, hy_sum, mul_one, hab]
      · intro i hi
        simp [hx_supp i hi, hy_supp i hi]

    have hSingle_in_simp : ∀ (S : Finset (Fin nV)) (u : Fin nV),
        u ∈ S → Pi.single u (1 : ℝ) ∈ simplexCarrier nV S := by
      intro S u hu
      refine ⟨fun i => by by_cases h : i = u <;> simp [h],
              by simp [Fintype.sum_pi_single'],
              fun i hi => Pi.single_eq_of_ne (fun h : i = u => hi (h ▸ hu)) 1⟩

    rw [isPreconnected_iff_subset_of_disjoint]
    intro U₁ U₂ hU₁ hU₂ hCov hDisj
    have hProp : ∀ (A B : Set (Fin nV → ℝ)),
        IsOpen A → IsOpen B →
        V_op.carrier ⊆ A ∪ B →
        V_op.carrier ∩ (A ∩ B) = ∅ →
        Pi.single v₀ (1 : ℝ) ∈ A →
        V_op.carrier ⊆ A := by
      intro A B hA_op hB_op hAB_cov hAB_disj hv₀_A
      have hTet_sub_of_vert : ∀ q ∈ tetsV, ∀ u ∈ tetFinset q,
          Pi.single u (1 : ℝ) ∈ A → simplexCarrier nV (tetFinset q) ⊆ A := by
        intro q hq u hu_q hu_A
        have hSub_carr : simplexCarrier nV (tetFinset q) ⊆ V_op.carrier :=
          fun w hw => ⟨q, hq, hw⟩
        have hDisj_q : simplexCarrier nV (tetFinset q) ∩ (A ∩ B) = ∅ :=
          Set.subset_eq_empty (Set.inter_subset_inter_left _ hSub_carr) hAB_disj
        rcases isPreconnected_iff_subset_of_disjoint.mp (hSimp_conv (tetFinset q))
          A B hA_op hB_op (hSub_carr.trans hAB_cov) hDisj_q with hSubA | hSubB
        · exact hSubA
        · exfalso
          have hu_simp := hSingle_in_simp (tetFinset q) u hu_q
          have hu_mem : Pi.single u (1 : ℝ) ∈ V_op.carrier ∩ (A ∩ B) :=
            ⟨hSub_carr hu_simp, hu_A, hSubB hu_simp⟩
          rw [hAB_disj] at hu_mem; exact hu_mem
      have hStep : ∀ u w : Fin nV, AdjV u w → Pi.single u (1 : ℝ) ∈ A → Pi.single w (1 : ℝ) ∈ A := by
        rintro u w ⟨q, hq, hu_q, hw_q⟩ hu_A
        exact hTet_sub_of_vert q hq u hu_q hu_A (hSingle_in_simp (tetFinset q) w hw_q)
      have hAll_A : ∀ v : Fin nV, Pi.single v (1 : ℝ) ∈ A := by
        intro v
        induction (hAll_reach v) with
        | refl => exact hv₀_A
        | tail _ hAdj ih => exact hStep _ _ hAdj ih
      rintro w ⟨q, hq, hw_q⟩
      exact hTet_sub_of_vert q hq q.1 (hMem4_0 _ _ _ _) (hAll_A q.1) hw_q

    obtain ⟨q₀_v0, hq₀_v0, hv₀_in_q0⟩ := hNonOrphan v₀
    have hv₀_carr : Pi.single v₀ (1 : ℝ) ∈ V_op.carrier :=
      ⟨q₀_v0, hq₀_v0, hSingle_in_simp (tetFinset q₀_v0) v₀ hv₀_in_q0⟩
    rcases hCov hv₀_carr with hv₀_U1 | hv₀_U2
    · exact Or.inl (hProp U₁ U₂ hU₁ hU₂ hCov hDisj hv₀_U1)
    · have hCov' : V_op.carrier ⊆ U₂ ∪ U₁ := by
        rw [Set.union_comm]; exact hCov
      have hDisj' : V_op.carrier ∩ (U₂ ∩ U₁) = ∅ := by
        rw [Set.inter_comm U₂ U₁]; exact hDisj
      exact Or.inr (hProp U₂ U₁ hU₂ hU₁ hCov' hDisj' hv₀_U2)

  
  have hOldBdry : ∀ f ∈ oldBdryV,
      V_op.isBdryFace f ∧
      V_op.baseMap '' (simplexCarrier nV f) ⊆ M_bdry := by
    intro f hf_mem
    obtain ⟨hf_card, hf_len, hF_old⟩ := (hOldBdry_iff f).mp hf_mem
    refine ⟨⟨hf_card, hf_len⟩, ?_⟩
    rintro y ⟨w, hw_simp, rfl⟩
    let F := f.biUnion vSupp
    have hz_simp : ι₂ w ∈ simplexCarrier K'.n F := hIncl_simplex f w hw_simp
    have hBase_eq : K'.baseMap (ι₂ w) = V_op.baseMap w := by
      ext j
      unfold ZHLoopMan3.baseMap
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hIncl_def, hBaseVert_def]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hite : ∑ x : Fin K'.n,
          (if x ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) * K'.baseVert x j =
          ((vSupp u).card : ℝ)⁻¹ * ∑ x ∈ vSupp u, K'.baseVert x j := by
        rw [Finset.mul_sum]
        simp only [ite_mul, zero_mul, Fintype.sum_ite_mem]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hite]
    rw [← hBase_eq]
    exact (hK_old F hF_old).2 ⟨ι₂ w, hz_simp, rfl⟩

  exact ⟨hTetsNe, hNodup, hCard4, hNonOrphan, hOrientCancel, hDet, hFaceCnt, hPreconn, hOldBdry⟩


theorem zh_trunc_nhd_subdiv_edge_bdry_iff : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n),
      IsValidZHLoopMan3 M_carr M_bdry K' →
      let V := zhTruncMan m K' f'
      ∀ e : Finset (Fin V.n), e.card = 2 → V.isSimplexOf e →
        (e.biUnion (zhTruncVertSupp m K' f')).card = 2 →
        let e₀ := e.biUnion (zhTruncVertSupp m K' f')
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

  intro N_base M_carr M_bdry m K' f' hValid
  dsimp only [zhTruncMan, ZHLoopMan3.isSimplexOf, ZHLoopMan3.isBdryFace]
  intro e he_card he_simp he₀_card

  let X₀ := zhTruncX0 m K' f'
  let VF := zhTruncVertFinset m K' f'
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
  have hTetCard4 : ∀ {t}, t ∈ K'.tets → (tetFinset t).card = 4 :=
    fun ht => hValid.2.2.1 _ ht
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
    have hOrientSet : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (q : Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
             Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')),
        tetFinset (zhTruncOrientByTet m K' f' t q) = tetFinset q := by
      intro t q
      dsimp only [zhTruncOrientByTet]
      split_ifs
      · rfl
      · ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hEmitMap : ∀ {t}, t ∈ K'.tets →
        (zhTruncTetEmit m K' f' t).map tetFinset =
          rawEmitOf (zhTruncMkVert m K' f') (tetLA t) (tetLB t) := by
      intro t ht
      dsimp only [zhTruncTetEmit]
      rw [List.map_map]
      have hcomp : (tetFinset ∘ zhTruncOrientByTet m K' f' t) = tetFinset :=
        funext (hOrientSet t)
      rw [hcomp]
      let mk0 := zhTruncMkVert m K' f'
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
    have hSuppVF0 : ∀ u : Fin (zhTruncVertCard m K' f'), zhTruncVertSupp m K' f' u ∈ VF :=
      fun u => ((zhTruncVertEquiv m K' f').symm u).2
    have hMkSupp0 : ∀ u : Fin (zhTruncVertCard m K' f'),
        zhTruncMkVert m K' f' (zhTruncVertSupp m K' f' u) = u := by
      intro u
      dsimp only [zhTruncMkVert, zhTruncVertSupp]
      simp only [((zhTruncVertEquiv m K' f').symm u).2, ↓reduceDIte, Subtype.eta]
      exact (zhTruncVertEquiv m K' f').apply_symm_apply u
    have hSuppMk0 : ∀ {s : Finset (Fin K'.n)}, s ∈ VF →
        zhTruncVertSupp m K' f' (zhTruncMkVert m K' f' s) = s := by
      intro s hs
      unfold zhTruncMkVert zhTruncVertSupp
      split_ifs with h
      · exact congrArg Subtype.val ((zhTruncVertEquiv m K' f').symm_apply_apply ⟨s, h⟩)
      · exact absurd hs h
    have hCntGlobal0 : ∀ fb : Finset (Fin (zhTruncVertCard m K' f')),
        ((zhTruncTets m K' f').filter (fun q => decide (fb ⊆ tetFinset q))).length =
          (K'.tets.map (fun t =>
            (((rawEmitOf (zhTruncMkVert m K' f') (tetLA t) (tetLB t)).filter
              (fun S => decide (fb ⊆ S))).length))).sum := by
      intro fb
      dsimp only [zhTruncTets]
      rw [hFlatMapFilterLen]
      congr 1
      refine List.map_congr_left (fun t ht => ?_)
      rw [hFilterMapLen (zhTruncTetEmit m K' f' t) tetFinset (fun S => decide (fb ⊆ S)),
          hEmitMap ht]
    obtain ⟨_, q₀, hq₀_mem, he_q₀⟩ := he_simp
    dsimp only [zhTruncTets] at hq₀_mem
    obtain ⟨t₀, ht₀, hq₀_emit⟩ := List.mem_flatMap.mp hq₀_mem
    have hS₀ : tetFinset q₀ ∈ rawEmitOf (zhTruncMkVert m K' f') (tetLA t₀) (tetLB t₀) := by
      rw [← hEmitMap ht₀]
      exact List.mem_map_of_mem hq₀_emit
    exact hMain (zhTruncVertCard m K' f') (zhTruncVertSupp m K' f') (zhTruncMkVert m K' f')
      (fun fb => ((zhTruncTets m K' f').filter (fun q => decide (fb ⊆ tetFinset q))).length)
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


theorem zh_trunc_nhd_x0_edge_lk_subdiv : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n),
      IsValidZHLoopMan3 M_carr M_bdry K' →
      let V := zhTruncMan m K' f'
      let X₀ := zhTruncX0 m K' f'
      let mk : Finset (Fin K'.n) → Fin V.n := zhTruncMkVert m K' f'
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
  
  have hOrientFinset : ∀ {N_base : ℕ} (m : ℕ) (K' : ZHLoopMan3 N_base)
      (f' : GridVert m → Fin K'.n)
      (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (q : Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
        Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')),
      tetFinset (zhTruncOrientByTet m K' f' t q) = tetFinset q := by
    intro N_base m K' f' t q
    unfold zhTruncOrientByTet
    dsimp only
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

  intro N_base M_carr M_bdry m K' f' hValid V X₀ mk a₀ a₁ ha₀ ha₁ hlt e e₀ _he_simp lkEdges₀ lkEdges
  let VF := zhTruncVertFinset m K' f'
  let vSupp : Fin V.n → Finset (Fin K'.n) := zhTruncVertSupp m K' f'

  
  have hCardTet : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := hValid.2.2.1
  have ha01_ne : a₀ ≠ a₁ := ne_of_lt hlt
  have he₀_card : e₀.card = 2 := Finset.card_pair ha01_ne
  have hS₀Card : ∀ {t}, t ∈ K'.tets → e₀ ⊆ tetFinset t → (tetFinset t \ e₀).card = 2 := by
    intro t ht he₀_sub
    have hadd := Finset.card_sdiff_add_card_eq_card he₀_sub
    rw [he₀_card, hCardTet t ht] at hadd
    omega

  
  have hSuppMk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    dsimp only [mk, vSupp, VF, V, zhTruncMan, zhTruncMkVert, zhTruncVertSupp] at hs ⊢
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
      (zhTruncTetEmit m K' f' t).map tetFinset = rawEmitSets (tetLA t) (tetLB t) := by
    intro t
    dsimp only [zhTruncTetEmit, tetLA, tetLB, rawEmitSets, V, zhTruncMan, X₀, mk]
    rw [List.map_map]
    have hcomp : (tetFinset ∘ zhTruncOrientByTet m K' f' t) = tetFinset :=
      funext (hOrientFinset m K' f' t)
    rw [hcomp]
    rcases (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ zhTruncX0 m K' f')) with
      _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
    rcases (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ zhTruncX0 m K' f')) with
      _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩⟩ <;>
    rfl

  have hVLkFlat : lkEdges = K'.tets.flatMap (fun t =>
      ((rawEmitSets (tetLA t) (tetLB t)).filter (fun S => decide (e ⊆ S))).map
        (fun S => S \ e)) := by
    let e_card : Finset (Fin (zhTruncVertCard m K' f')) := e
    let rawEmitSets_card : List (Fin K'.n) → List (Fin K'.n) →
        List (Finset (Fin (zhTruncVertCard m K' f'))) := rawEmitSets
    have hEmitMapEq' : ∀ t,
        (zhTruncTetEmit m K' f' t).map tetFinset = rawEmitSets_card (tetLA t) (tetLB t) :=
      hEmitMapEq
    change ((K'.tets.flatMap (zhTruncTetEmit m K' f')).filter
      (fun q => decide (e_card ⊆ tetFinset q))).map (fun q => tetFinset q \ e_card) =
      K'.tets.flatMap (fun t =>
        ((rawEmitSets_card (tetLA t) (tetLB t)).filter (fun S => decide (e_card ⊆ S))).map
          (fun S => S \ e_card))
    rw [List.filter_flatMap, List.map_flatMap]
    refine List.flatMap_congr (fun t _ => ?_)
    rw [hFilterMapTet e_card (zhTruncTetEmit m K' f' t), hEmitMapEq' t]

  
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

