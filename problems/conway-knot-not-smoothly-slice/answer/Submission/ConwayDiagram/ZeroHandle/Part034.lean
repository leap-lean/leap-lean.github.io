import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part029
import Submission.ConwayDiagram.ZeroHandle.Part032
import Submission.ConwayDiagram.ZeroHandle.Part033

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbc_kst_faces_bdry_and_orientation : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      let M_cut := kstCutMan M u c
      let π_cut := kstIotaCarr M u c
      (M.tets.map zhTetFinset).Nodup →
      (∀ t ∈ M.tets, (zhTetFinset t).card = 4) →
      (∀ v : Fin M.n, ∃ t ∈ M.tets, v ∈ zhTetFinset t) →
      (∀ f : Finset (Fin M.n), f.card = 3 → (∃ t ∈ M.tets, f ⊆ zhTetFinset t) →
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      (∀ t₁ ∈ M.tets, ∀ t₂ ∈ M.tets, t₁ ≠ t₂ → ∀ a b d : Fin M.n,
        ¬ (zhTetHasOrientedFace t₁ a b d = true ∧ zhTetHasOrientedFace t₂ a b d = true)) →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      (∀ f : Finset (Fin M_cut.n), f.card = 3 → (∃ t' ∈ M_cut.tets, f ⊆ zhTetFinset t') →
        (M_cut.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
        (M_cut.tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) ∧
      (∀ t₁ ∈ M_cut.tets, ∀ t₂ ∈ M_cut.tets, t₁ ≠ t₂ → ∀ a b d : Fin M_cut.n,
        ¬ (zhTetHasOrientedFace t₁ a b d = true ∧ zhTetHasOrientedFace t₂ a b d = true)) ∧
      π_cut '' M_cut.bdryCarrier =
        {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} ∧
      (∀ z : Fin M_cut.n, kstIsCut M u c z = true →
        ∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f) ∧
      (∀ z : Fin M_cut.n, kstIsCut M u c z = false →
        ∀ b : Fin M.n, π_cut (Pi.single z 1) = Pi.single b 1 →
          ((∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f) ↔
           (∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ b ∈ f_M))) :=
by
  
  
  
  
  have hSwap23 : ∀ {α : Type} [DecidableEq α] (x y z : α),
      ({x, y, z} : Finset α) = {x, z, y} := by
    intro α _ x y z; ext w; simp; tauto
  have hSub3Iff : ∀ {α : Type} [DecidableEq α] (x y z : α) (S : Finset α),
      ({x, y, z} : Finset α) ⊆ S ↔ x ∈ S ∧ y ∈ S ∧ z ∈ S := by
    intro α _ x y z S; simp [Finset.insert_subset_iff]
  have hBiU_03 : ∀ {α : Type} [DecidableEq α] (y₀ y₁ y₂ : α),
      ({{y₀}, {y₁}, {y₂}} : Finset (Finset α)).biUnion id = {y₀, y₁, y₂} := by
    intro α _ y₀ y₁ y₂; ext x; simp; tauto
  have hBiU_21 : ∀ {α : Type} [DecidableEq α] (x₀ x₁ y₀ : α),
      ({{x₀, y₀}, {x₁, y₀}, {y₀}} : Finset (Finset α)).biUnion id = {x₀, x₁, y₀} := by
    intro α _ x₀ x₁ y₀; ext x; simp; tauto
  have hBiU_12_lo : ∀ {α : Type} [DecidableEq α] (x₀ y₀ y₁ : α),
      ({{x₀, y₀}, {y₀}, {y₁}} : Finset (Finset α)).biUnion id = {x₀, y₀, y₁} := by
    intro α _ x₀ y₀ y₁; ext x; simp
  have hBiU_12_hi : ∀ {α : Type} [DecidableEq α] (x₀ y₀ y₁ : α),
      ({{x₀, y₀}, {x₀, y₁}, {y₁}} : Finset (Finset α)).biUnion id = {x₀, y₀, y₁} := by
    intro α _ x₀ y₀ y₁; ext x; simp
  have hBiU_04 : ∀ {α : Type} [DecidableEq α] (b₀ b₁ b₂ b₃ : α),
      ({{b₀}, {b₁}, {b₂}, {b₃}} : Finset (Finset α)).biUnion id = {b₀, b₁, b₂, b₃} := by
    intro α _ b₀ b₁ b₂ b₃; ext x; simp; tauto
  have hBiU_31 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b : α),
      ({{a₀, b}, {a₁, b}, {a₂, b}, {b}} : Finset (Finset α)).biUnion id = {a₀, a₁, a₂, b} ∧
      ({{a₀, b}, {a₁, b}, {a₂, b}} : Finset (Finset α)).biUnion id = {a₀, a₁, a₂, b} := by
    intro α _ a₀ a₁ a₂ b
    exact ⟨by ext x; simp; tauto, by ext x; simp; tauto⟩
  have hBiU_13 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ({{a, b₀}, {a, b₁}, {a, b₂}, {b₂}} : Finset (Finset α)).biUnion id = {a, b₀, b₁, b₂} ∧
      ({{a, b₀}, {a, b₁}, {b₂}, {b₁}} : Finset (Finset α)).biUnion id = {a, b₀, b₁, b₂} ∧
      ({{a, b₀}, {b₀}, {b₁}, {b₂}} : Finset (Finset α)).biUnion id = {a, b₀, b₁, b₂} ∧
      ({{a, b₀}, {a, b₁}, {b₂}} : Finset (Finset α)).biUnion id = {a, b₀, b₁, b₂} ∧
      ({{a, b₀}, {b₁}, {b₂}} : Finset (Finset α)).biUnion id = {a, b₀, b₁, b₂} ∧
      ({{a, b₀}, {a, b₁}, {a, b₂}} : Finset (Finset α)).biUnion id = {a, b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂
    refine ⟨by ext x; simp; tauto, by ext x; simp; tauto, by ext x; simp; tauto,
            by ext x; simp; tauto, by ext x; simp; tauto, by ext x; simp; tauto⟩
  have hBiU_22 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}} : Finset (Finset α)).biUnion id = {a₀, a₁, b₀, b₁} ∧
      ({{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}} : Finset (Finset α)).biUnion id = {a₀, a₁, b₀, b₁} ∧
      ({{a₀, b₀}, {a₀, b₁}, {a₁, b₁}, {b₁}} : Finset (Finset α)).biUnion id = {a₀, a₁, b₀, b₁} ∧
      ({{a₀, b₀}, {a₁, b₀}, {b₁}} : Finset (Finset α)).biUnion id = {a₀, a₁, b₀, b₁} ∧
      ({{a₀, b₀}, {a₁, b₁}, {b₁}} : Finset (Finset α)).biUnion id = {a₀, a₁, b₀, b₁} ∧
      ({{a₀, b₀}, {a₁, b₀}, {a₁, b₁}} : Finset (Finset α)).biUnion id = {a₀, a₁, b₀, b₁} ∧
      ({{a₀, b₀}, {a₀, b₁}, {a₁, b₁}} : Finset (Finset α)).biUnion id = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁
    refine ⟨by ext x; simp; tauto, by ext x; simp; tauto, by ext x; simp; tauto,
            by ext x; simp; tauto, by ext x; simp; tauto, by ext x; simp; tauto,
            by ext x; simp; tauto⟩
  have hUnion31 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ a₂ b : α),
      ({a₀, a₁, a₂} : Finset α) ∪ {b} = {a₀, a₁, a₂, b} := by
    intro α _ a₀ a₁ a₂ b; ext x; simp
  have hListLen3 : ∀ {α : Type} (l : List α), l.length = 3 →
      ∃ y₀ y₁ y₂, l = [y₀, y₁, y₂] := by
    intro α l
    rcases l with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩⟩ <;> intro h <;> try (simp at h)
    exact ⟨y₀, y₁, y₂, rfl⟩
  have hListLenSum4 : ∀ {α : Type} (l₁ l₂ : List α), l₁.length + l₂.length = 4 →
      (∃ b₀ b₁ b₂ b₃, l₁ = [] ∧ l₂ = [b₀, b₁, b₂, b₃]) ∨
      (∃ a₀ b₀ b₁ b₂, l₁ = [a₀] ∧ l₂ = [b₀, b₁, b₂]) ∨
      (∃ a₀ a₁ b₀ b₁, l₁ = [a₀, a₁] ∧ l₂ = [b₀, b₁]) ∨
      (∃ a₀ a₁ a₂ b₀, l₁ = [a₀, a₁, a₂] ∧ l₂ = [b₀]) ∨
      (∃ a₀ a₁ a₂ a₃, l₁ = [a₀, a₁, a₂, a₃] ∧ l₂ = []) := by
    intro α l₁ l₂
    rcases l₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩ <;>
      rcases l₂ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩⟩ <;>
      intro h <;> simp only [List.length_cons, List.length_nil] at h <;> try omega
    · exact Or.inl ⟨b₀, b₁, b₂, b₃, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a₀, b₀, b₁, b₂, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a₀, a₁, b₀, b₁, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, b₀, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a₀, a₁, a₂, a₃, rfl, rfl⟩)))
  have hUnion13 : ∀ {α : Type} [DecidableEq α] (a b₀ b₁ b₂ : α),
      ({a} : Finset α) ∪ {b₀, b₁, b₂} = {a, b₀, b₁, b₂} := by
    intro α _ a b₀ b₁ b₂; ext x; simp; tauto
  have hUnion22 : ∀ {α : Type} [DecidableEq α] (a₀ a₁ b₀ b₁ : α),
      ({a₀, a₁} : Finset α) ∪ {b₀, b₁} = {a₀, a₁, b₀, b₁} := by
    intro α _ a₀ a₁ b₀ b₁; ext x; simp; tauto
  have hSubTet012 : ∀ {α : Type} [DecidableEq α] (a b d e : α),
      ({a, b, d} : Finset α) ⊆ {a, b, d, e} := by
    intro α _ a b d e x hx; simp at hx ⊢; tauto
  have hSubTet013 : ∀ {α : Type} [DecidableEq α] (a b d e : α),
      ({a, b, e} : Finset α) ⊆ {a, b, d, e} := by
    intro α _ a b d e x hx; simp at hx ⊢; tauto
  have hCard2Le : ∀ {α : Type} [DecidableEq α] (x y : α), ({x, y} : Finset α).card ≤ 2 := by
    intro α _ x y
    exact le_trans (Finset.card_insert_le x {y}) (by simp)
  have hCard3Le : ∀ {α : Type} [DecidableEq α] (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := by
    intro α _ x y z
    exact le_trans (Finset.card_insert_le x {y, z}) (Nat.succ_le_succ (hCard2Le y z))
  have hCard3Iff : ∀ {α : Type} [DecidableEq α] (a b d : α),
      ({a, b, d} : Finset α).card = 3 ↔ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
    intro α _ a b d
    constructor
    · intro hc
      refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · have : ({a, a, d} : Finset α) = {a, d} := by ext; simp
        rw [this] at hc; linarith [hCard2Le a d]
      · have : ({a, b, a} : Finset α) = {a, b} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard2Le a b]
      · have : ({a, b, b} : Finset α) = {a, b} := by ext; simp
        rw [this] at hc; linarith [hCard2Le a b]
    · rintro ⟨hab, had, hbd⟩
      rw [Finset.card_insert_of_notMem (by simp [hab, had]),
          Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
  have hCard4Iff : ∀ {α : Type} [DecidableEq α] (a b d e : α),
      ({a, b, d, e} : Finset α).card = 4 ↔
        a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e := by
    intro α _ a b d e
    constructor
    · intro hc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · have : ({a, a, d, e} : Finset α) = {a, d, e} := by ext; simp
        rw [this] at hc; linarith [hCard3Le a d e]
      · have : ({a, b, a, e} : Finset α) = {a, b, e} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard3Le a b e]
      · have : ({a, b, d, a} : Finset α) = {a, b, d} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard3Le a b d]
      · have : ({a, b, b, e} : Finset α) = {a, b, e} := by ext; simp
        rw [this] at hc; linarith [hCard3Le a b e]
      · have : ({a, b, d, b} : Finset α) = {a, b, d} := by ext; simp; tauto
        rw [this] at hc; linarith [hCard3Le a b d]
      · have : ({a, b, d, d} : Finset α) = {a, b, d} := by ext; simp
        rw [this] at hc; linarith [hCard3Le a b d]
    · rintro ⟨hab, had, hae, hbd, hbe, hde⟩
      rw [Finset.card_insert_of_notMem (by simp [hab, had, hae]),
          Finset.card_insert_of_notMem (by simp [hbd, hbe]),
          Finset.card_insert_of_notMem (by simp [hde]), Finset.card_singleton]
  have hSub3OfCard4 : ∀ {α : Type} [DecidableEq α] (a b d e : α) (F : Finset α),
      ({a, b, d, e} : Finset α).card = 4 → F.card = 3 → F ⊆ {a, b, d, e} →
      F = {b, d, e} ∨ F = {a, d, e} ∨ F = {a, b, e} ∨ F = {a, b, d} := by
    intro α _ a b d e F hS4 hF3 hSub
    rcases (hCard4Iff a b d e).mp hS4 with ⟨hab, had, hae, hbd, hbe, hde⟩
    have hDiff1 : (({a, b, d, e} : Finset α) \ F).card = 1 := by
      rw [Finset.card_sdiff_of_subset hSub, hS4, hF3]
    rcases Finset.card_eq_one.mp hDiff1 with ⟨x, hx⟩
    have hx_mem : x ∈ ({a, b, d, e} : Finset α) \ F := by
      rw [hx]; exact Finset.mem_singleton_self x
    rcases Finset.mem_sdiff.mp hx_mem with ⟨hx_in, hx_notF⟩
    have hFEq : F = ({a, b, d, e} : Finset α).erase x := by
      ext y
      constructor
      · intro hy
        exact Finset.mem_erase.mpr ⟨fun hyx => hx_notF (hyx ▸ hy), hSub hy⟩
      · intro hy
        rcases Finset.mem_erase.mp hy with ⟨hy_ne, hy_in⟩
        by_contra hy_notF
        have : y ∈ ({x} : Finset α) := hx ▸ Finset.mem_sdiff.mpr ⟨hy_in, hy_notF⟩
        exact hy_ne (Finset.mem_singleton.mp this)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | rfl | rfl | rfl
    · left; rw [hFEq]; ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨had.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hae.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    · right; left; rw [hFEq]; ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact False.elim (hne rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hab, Or.inl rfl⟩
        · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hbe.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    · right; right; left; rw [hFEq]; ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hne rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨had, Or.inl rfl⟩
        · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
        · exact ⟨hde.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    · right; right; right; rw [hFEq]; ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hne rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hae, Or.inl rfl⟩
        · exact ⟨hbe, Or.inr (Or.inl rfl)⟩
        · exact ⟨hde, Or.inr (Or.inr (Or.inl rfl))⟩
  have hPrism3Count : ∀ {β : Type} [DecidableEq β] (B₀ B₁ B₂ T₀ T₁ T₂ : β),
      B₀ ≠ B₁ → B₀ ≠ B₂ → B₀ ≠ T₀ → B₀ ≠ T₁ → B₀ ≠ T₂ →
      B₁ ≠ B₂ → B₁ ≠ T₀ → B₁ ≠ T₁ → B₁ ≠ T₂ →
      B₂ ≠ T₀ → B₂ ≠ T₁ → B₂ ≠ T₂ →
      T₀ ≠ T₁ → T₀ ≠ T₂ → T₁ ≠ T₂ →
      let L : List (Finset β) := [{B₀, B₁, B₂, T₂}, {B₀, B₁, T₂, T₁}, {B₀, T₀, T₁, T₂}]
      (∀ S ∈ L, S.card = 4) ∧
      (∀ F ∈ ([{B₀, B₁, T₂}, {B₀, T₁, T₂}] : List (Finset β)),
        (L.filter (fun S => decide (F ⊆ S))).length = 2) ∧
      (∀ F ∈ ([{B₀, B₁, B₂}, {B₀, B₁, T₁}, {B₀, T₀, T₁},
               {B₁, B₂, T₂}, {B₀, B₂, T₂}, {B₁, T₂, T₁},
               {T₀, T₁, T₂}, {B₀, T₀, T₂}] : List (Finset β)),
        (L.filter (fun S => decide (F ⊆ S))).length = 1) ∧
      (∀ F : Finset β, F.card = 3 → (∃ S ∈ L, F ⊆ S) →
        F ∈ ([{B₀, B₁, T₂}, {B₀, T₁, T₂}] : List (Finset β)) ∨
        F ∈ ([{B₀, B₁, B₂}, {B₀, B₁, T₁}, {B₀, T₀, T₁},
              {B₁, B₂, T₂}, {B₀, B₂, T₂}, {B₁, T₂, T₁},
              {T₀, T₁, T₂}, {B₀, T₀, T₂}] : List (Finset β))) := by
    intro β _ B₀ B₁ B₂ T₀ T₁ T₂
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 L
    have hS0 : ({B₀, B₁, B₂, T₂} : Finset β).card = 4 :=
      (hCard4Iff B₀ B₁ B₂ T₂).mpr ⟨h01, h02, h05, h12, h15, h25⟩
    have hS1 : ({B₀, B₁, T₂, T₁} : Finset β).card = 4 :=
      (hCard4Iff B₀ B₁ T₂ T₁).mpr ⟨h01, h05, h04, h15, h14, h45.symm⟩
    have hS2 : ({B₀, T₀, T₁, T₂} : Finset β).card = 4 :=
      (hCard4Iff B₀ T₀ T₁ T₂).mpr ⟨h03, h04, h05, h34, h35, h45⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact hS0
      · exact hS1
      · exact hS2
    · intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl <;>
        simp only [L, List.filter, hSub3Iff, Finset.mem_insert, Finset.mem_singleton,
          h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
          h01.symm, h02.symm, h03.symm, h04.symm, h05.symm,
          h12.symm, h13.symm, h14.symm, h15.symm,
          h23.symm, h24.symm, h25.symm, h34.symm, h35.symm, h45.symm,
          true_or, or_true, false_or, or_false, and_self, true_and, and_true, false_and, and_false,
          decide_true, decide_false, List.length_cons, List.length_nil]
    · intro F hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [L, List.filter, hSub3Iff, Finset.mem_insert, Finset.mem_singleton,
          h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45,
          h01.symm, h02.symm, h03.symm, h04.symm, h05.symm,
          h12.symm, h13.symm, h14.symm, h15.symm,
          h23.symm, h24.symm, h25.symm, h34.symm, h35.symm, h45.symm,
          true_or, or_true, false_or, or_false, and_self, true_and, and_true, false_and, and_false,
          decide_true, decide_false, List.length_cons, List.length_nil]
    · rintro F hF3 ⟨S, hS, hFSub⟩
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · rcases hSub3OfCard4 B₀ B₁ B₂ T₂ F hS0 hF3 hFSub with rfl | rfl | rfl | rfl
        · right; simp
        · right; simp
        · left; simp
        · right; simp
      · rcases hSub3OfCard4 B₀ B₁ T₂ T₁ F hS1 hF3 hFSub with rfl | rfl | rfl | rfl
        · right; simp
        · left; rw [hSwap23 B₀ T₂ T₁]; simp
        · right; simp
        · left; simp
      · rcases hSub3OfCard4 B₀ T₀ T₁ T₂ F hS2 hF3 hFSub with rfl | rfl | rfl | rfl
        · right; simp
        · left; simp
        · right; simp
        · right; simp
  have hFilterMapLen : ∀ {α β : Type} (l : List α) (φ : α → β) (p₁ : α → Bool) (p₂ : β → Bool),
      (∀ x ∈ l, p₁ x = p₂ (φ x)) →
      (l.filter p₁).length = ((l.map φ).filter p₂).length := by
    intro α β l φ p₁ p₂ hEq
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.filter_cons,
        hEq hd (List.mem_cons_self ..)]
      cases p₂ (φ hd) <;> simp [ih (fun x hx => hEq x (List.mem_cons_of_mem _ hx))]
  have hListSumSingle : ∀ {α : Type} (l : List α) (hl : l.Nodup) (x₀ : α) (hx₀ : x₀ ∈ l)
      (g : α → ℕ), (∀ x ∈ l, x ≠ x₀ → g x = 0) → (l.map g).sum = g x₀ := by
    intro α l hl x₀ hx₀ g hzero
    induction l with
    | nil => cases hx₀
    | cons a as ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, has_nodup⟩
      rcases List.mem_cons.mp hx₀ with rfl | hx_as
      · simp only [List.map_cons, List.sum_cons]
        have hsum0 : (as.map g).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro n hn
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          exact hzero x (List.mem_cons_of_mem _ hx) (fun h => ha_not (h ▸ hx))
        rw [hsum0, add_zero]
      · simp only [List.map_cons, List.sum_cons]
        have ha0 : g a = 0 := hzero a (List.mem_cons_self ..) (fun h => ha_not (h ▸ hx_as))
        rw [ha0, zero_add]
        exact ih has_nodup hx_as (fun x hx => hzero x (List.mem_cons_of_mem _ hx))
  have hListSumInd : ∀ {α : Type} (l : List α) (p : α → Bool),
      (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
    intro α l p
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p a <;> simp [ih, Nat.add_comm]
  have hKstFindFin : ∀ {α : Type} [DecidableEq α] (l : List α), l.Nodup →
      (∀ (x : α) (i : Fin l.length), kstFindFin l x = some i ↔ l[i.val]'i.isLt = x) ∧
      (∀ x : α, x ∈ l ↔ ∃ i : Fin l.length, kstFindFin l x = some i) := by
    intro α _ l hl
    have hSome : ∀ (x : α) (i : Fin l.length), kstFindFin l x = some i ↔ l[i.val]'i.isLt = x := by
      intro x i
      constructor
      · intro hfind
        have hp := @List.find?_some (Fin l.length)
          (fun k => l[k.val]'k.isLt == x) i (List.finRange l.length) hfind
        exact beq_iff_eq.mp hp
      · intro hget
        cases hopt : kstFindFin l x with
        | none =>
          exfalso
          dsimp [kstFindFin] at hopt
          have hnone := List.find?_eq_none.mp hopt i (List.mem_finRange i)
          exact hnone (beq_iff_eq.mpr hget)
        | some j =>
          have hp := @List.find?_some (Fin l.length)
            (fun k => l[k.val]'k.isLt == x) j (List.finRange l.length) hopt
          have hj : l[j.val]'j.isLt = x := beq_iff_eq.mp hp
          have hij : j.val = i.val := (hl.getElem_inj_iff).mp (hj.trans hget.symm)
          exact congrArg some (Fin.ext hij)
    refine ⟨hSome, fun x => ⟨fun hx => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨k, hk, hget⟩
      exact ⟨⟨k, hk⟩, (hSome x ⟨k, hk⟩).mpr hget⟩
    · rw [← (hSome x i).mp hi]
      exact List.getElem_mem _
  have hOrientFixFinset : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro N tet posPar
    cases posPar
    · ext x; simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
             fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
    · simp [kstOrientFix]

  
  have hCycleFlip : ∀ {α : Type} [DecidableEq α] (x y z a b d : α),
      zhEvenCycle3 x z y a b d = zhEvenCycle3 x y z a d b := by
    intro α _ x y z a b d
    rw [Bool.eq_iff_iff]
    simp only [zhEvenCycle3, decide_eq_true_eq]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hOrientFixFace : ∀ {N : ℕ} (tet : Fin N × Fin N × Fin N × Fin N) (q₀ q₁ q₂ : Fin N),
      zhTetHasOrientedFace (kstOrientFix tet false) q₀ q₁ q₂ =
      zhTetHasOrientedFace tet q₀ q₂ q₁ := by
    intro N ⟨v₀, v₁, v₂, v₃⟩ q₀ q₁ q₂
    simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetHasOrientedFace]
    rw [hCycleFlip v₁ v₂ v₃, hCycleFlip v₀ v₃ v₂, hCycleFlip v₀ v₂ v₁, hCycleFlip v₀ v₁ v₃]
    ac_rfl
  have hCycleDisj : ∀ {α : Type} [DecidableEq α] (x y z a b d : α),
      x ≠ y → x ≠ z → y ≠ z →
      zhEvenCycle3 x y z a b d = true → zhEvenCycle3 x z y a b d = true → False := by
    intro α _ x y z a b d hxy hxz hyz h1 h2
    simp only [zhEvenCycle3, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm] at h2
  have hCycleSet : ∀ {α : Type} [DecidableEq α] (x y z a b d : α),
      zhEvenCycle3 x y z a b d = true → ({a, b, d} : Finset α) = {x, y, z} := by
    intro α _ x y z a b d h
    simp only [zhEvenCycle3, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rfl
    · ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hw => by rcases hw with rfl | rfl | rfl <;> simp,
             fun hw => by rcases hw with rfl | rfl | rfl <;> simp⟩
    · ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hw => by rcases hw with rfl | rfl | rfl <;> simp,
             fun hw => by rcases hw with rfl | rfl | rfl <;> simp⟩
  have hFaceSubTet : ∀ {N : ℕ} (t : Fin N × Fin N × Fin N × Fin N) (q₀ q₁ q₂ : Fin N),
      zhTetHasOrientedFace t q₀ q₁ q₂ = true →
      ({q₀, q₁, q₂} : Finset (Fin N)) ⊆ zhTetFinset t := by
    rintro N ⟨v₀, v₁, v₂, v₃⟩ q₀ q₁ q₂ h
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h <;>
      (rw [hCycleSet _ _ _ _ _ _ h]; intro x hx;
       simp only [Finset.mem_insert, Finset.mem_singleton] at hx;
       rcases hx with rfl | rfl | rfl <;> simp [zhTetFinset])
  have hPrism3NoClashTrue : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N),
      B₀ ≠ B₁ → B₀ ≠ B₂ → B₀ ≠ T₀ → B₀ ≠ T₁ → B₀ ≠ T₂ →
      B₁ ≠ B₂ → B₁ ≠ T₀ → B₁ ≠ T₁ → B₁ ≠ T₂ →
      B₂ ≠ T₀ → B₂ ≠ T₁ → B₂ ≠ T₂ →
      T₀ ≠ T₁ → T₀ ≠ T₂ → T₁ ≠ T₂ →
      ∀ τ₁ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) true,
      ∀ τ₂ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) true,
      τ₁ ≠ τ₂ → ∀ q₀ q₁ q₂ : Fin N,
        ¬ (zhTetHasOrientedFace τ₁ q₀ q₁ q₂ = true ∧
           zhTetHasOrientedFace τ₂ q₀ q₁ q₂ = true) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      τ₁ hτ₁ τ₂ hτ₂ hne q₀ q₁ q₂ ⟨hf₁, hf₂⟩
    have hPair01 : zhTetHasOrientedFace (B₀, B₁, B₂, T₂) q₀ q₁ q₂ = true →
        zhTetHasOrientedFace (B₀, B₁, T₂, T₁) q₀ q₁ q₂ = true → False := by
      intro hA hB
      have hSubA := hFaceSubTet (B₀, B₁, B₂, T₂) q₀ q₁ q₂ hA
      have hSubB := hFaceSubTet (B₀, B₁, T₂, T₁) q₀ q₁ q₂ hB
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hA hB
      have hNoB₂ : B₂ ∉ ({q₀, q₁, q₂} : Finset (Fin N)) := by
        intro hm; have := hSubB hm
        simp [zhTetFinset, h02.symm, h12.symm, h25, h24] at this
      have hNoT₁ : T₁ ∉ ({q₀, q₁, q₂} : Finset (Fin N)) := by
        intro hm; have := hSubA hm
        simp [zhTetFinset, h04.symm, h14.symm, h24.symm, h45] at this
      have hcA : zhEvenCycle3 B₀ B₁ T₂ q₀ q₁ q₂ = true := by
        rcases hA with ((h | h) | h) | h
        · exfalso; exact hNoB₂ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exfalso; exact hNoB₂ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exact h
        · exfalso; exact hNoB₂ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
      have hcB : zhEvenCycle3 B₀ T₂ B₁ q₀ q₁ q₂ = true := by
        rcases hB with ((h | h) | h) | h
        · exfalso; exact hNoT₁ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exfalso; exact hNoT₁ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exfalso; exact hNoT₁ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exact h
      exact hCycleDisj B₀ B₁ T₂ q₀ q₁ q₂ h01 h05 h15 hcA hcB
    have hPair12 : zhTetHasOrientedFace (B₀, B₁, T₂, T₁) q₀ q₁ q₂ = true →
        zhTetHasOrientedFace (B₀, T₀, T₁, T₂) q₀ q₁ q₂ = true → False := by
      intro hB hC
      have hSubB := hFaceSubTet (B₀, B₁, T₂, T₁) q₀ q₁ q₂ hB
      have hSubC := hFaceSubTet (B₀, T₀, T₁, T₂) q₀ q₁ q₂ hC
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hB hC
      have hNoB₁ : B₁ ∉ ({q₀, q₁, q₂} : Finset (Fin N)) := by
        intro hm; have := hSubC hm
        simp [zhTetFinset, h01.symm, h13, h14, h15] at this
      have hNoT₀ : T₀ ∉ ({q₀, q₁, q₂} : Finset (Fin N)) := by
        intro hm; have := hSubB hm
        simp [zhTetFinset, h03.symm, h13.symm, h35, h34] at this
      have hcB : zhEvenCycle3 B₀ T₁ T₂ q₀ q₁ q₂ = true := by
        rcases hB with ((h | h) | h) | h
        · exfalso; exact hNoB₁ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exact h
        · exfalso; exact hNoB₁ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exfalso; exact hNoB₁ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
      have hcC : zhEvenCycle3 B₀ T₂ T₁ q₀ q₁ q₂ = true := by
        rcases hC with ((h | h) | h) | h
        · exfalso; exact hNoT₀ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exact h
        · exfalso; exact hNoT₀ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
        · exfalso; exact hNoT₀ (by rw [hCycleSet _ _ _ _ _ _ h]; simp)
      exact hCycleDisj B₀ T₁ T₂ q₀ q₁ q₂ h04 h05 h45 hcB hcC
    have hPair02 : zhTetHasOrientedFace (B₀, B₁, B₂, T₂) q₀ q₁ q₂ = true →
        zhTetHasOrientedFace (B₀, T₀, T₁, T₂) q₀ q₁ q₂ = true → False := by
      intro hA hC
      have hSubA := hFaceSubTet (B₀, B₁, B₂, T₂) q₀ q₁ q₂ hA
      have hSubC := hFaceSubTet (B₀, T₀, T₁, T₂) q₀ q₁ q₂ hC
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hA
      have hCard3_q : ({q₀, q₁, q₂} : Finset (Fin N)).card = 3 := by
        rcases hA with ((h | h) | h) | h <;> rw [hCycleSet _ _ _ _ _ _ h]
        · exact (hCard3Iff _ _ _).mpr ⟨h12, h15, h25⟩
        · exact (hCard3Iff _ _ _).mpr ⟨h05, h02, h25.symm⟩
        · exact (hCard3Iff _ _ _).mpr ⟨h01, h05, h15⟩
        · exact (hCard3Iff _ _ _).mpr ⟨h02, h01, h12.symm⟩
      have hSub2 : ({q₀, q₁, q₂} : Finset (Fin N)) ⊆ {B₀, T₂} := by
        intro x hx
        have hxA := hSubA hx
        have hxC := hSubC hx
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hxA hxC ⊢
        rcases hxA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; rcases hxC with h | h | h | h
          · exact h01 h.symm
          · exact h13 h
          · exact h14 h
          · exact h15 h
        · exfalso; rcases hxC with h | h | h | h
          · exact h02 h.symm
          · exact h23 h
          · exact h24 h
          · exact h25 h
        · exact Or.inr rfl
      have hle := Finset.card_le_card hSub2
      rw [hCard3_q] at hle
      linarith [hCard2Le B₀ T₂]
    simp only [kstPrism3, kstOrientFix, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      at hτ₁ hτ₂
    rcases hτ₁ with rfl | rfl | rfl <;> rcases hτ₂ with rfl | rfl | rfl
    · exact hne rfl
    · exact hPair01 hf₁ hf₂
    · exact hPair02 hf₁ hf₂
    · exact hPair01 hf₂ hf₁
    · exact hne rfl
    · exact hPair12 hf₁ hf₂
    · exact hPair02 hf₂ hf₁
    · exact hPair12 hf₂ hf₁
    · exact hne rfl
  have hPrism3NoClash : ∀ {N : ℕ} (B₀ B₁ B₂ T₀ T₁ T₂ : Fin N) (posPar : Bool),
      B₀ ≠ B₁ → B₀ ≠ B₂ → B₀ ≠ T₀ → B₀ ≠ T₁ → B₀ ≠ T₂ →
      B₁ ≠ B₂ → B₁ ≠ T₀ → B₁ ≠ T₁ → B₁ ≠ T₂ →
      B₂ ≠ T₀ → B₂ ≠ T₁ → B₂ ≠ T₂ →
      T₀ ≠ T₁ → T₀ ≠ T₂ → T₁ ≠ T₂ →
      ∀ τ₁ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
      ∀ τ₂ ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar,
      τ₁ ≠ τ₂ → ∀ q₀ q₁ q₂ : Fin N,
        ¬ (zhTetHasOrientedFace τ₁ q₀ q₁ q₂ = true ∧
           zhTetHasOrientedFace τ₂ q₀ q₁ q₂ = true) := by
    intro N B₀ B₁ B₂ T₀ T₁ T₂ posPar
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      τ₁ hτ₁ τ₂ hτ₂ hne q₀ q₁ q₂ hboth
    cases posPar
    · have hInv : ∀ (x : Fin N × Fin N × Fin N × Fin N),
          kstOrientFix (kstOrientFix x false) false = x := by
        rintro ⟨v₀, v₁, v₂, v₃⟩; rfl
      have hm₁ : kstOrientFix τ₁ false ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) true := by
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ₁ ⊢
        rcases hτ₁ with rfl | rfl | rfl <;> simp [hInv, kstOrientFix]
      have hm₂ : kstOrientFix τ₂ false ∈ kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) true := by
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ₂ ⊢
        rcases hτ₂ with rfl | rfl | rfl <;> simp [hInv, kstOrientFix]
      have hne' : kstOrientFix τ₁ false ≠ kstOrientFix τ₂ false := by
        intro hEq; apply hne
        rw [← hInv τ₁, ← hInv τ₂, hEq]
      exact hPrism3NoClashTrue B₀ B₁ B₂ T₀ T₁ T₂
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        _ hm₁ _ hm₂ hne' q₀ q₂ q₁
        ⟨by rw [← hOrientFixFace, hInv]; exact hboth.1,
         by rw [← hOrientFixFace, hInv]; exact hboth.2⟩
    · exact hPrism3NoClashTrue B₀ B₁ B₂ T₀ T₁ T₂
        h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        τ₁ hτ₁ τ₂ hτ₂ hne q₀ q₁ q₂ hboth
  have hDet12R3 : ∀ (W X Y Z : R3),
      det3Vec (X - W) (Y - W) (Z - W) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (Z - W) (X - W) (Y - W) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (Y - W) (Z - W) (X - W) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (W - X) (Z - X) (Y - X) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (W - Z) (Y - Z) (X - Z) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (W - Y) (X - Y) (Z - Y) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (Y - X) (W - X) (Z - X) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (X - Z) (W - Z) (Y - Z) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (Z - Y) (W - Y) (X - Y) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (Z - X) (Y - X) (W - X) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (Y - Z) (X - Z) (W - Z) = - det3Vec (Y - X) (Z - X) (W - X) ∧
      det3Vec (X - Y) (Z - Y) (W - Y) = - det3Vec (Y - X) (Z - X) (W - X) := by
    intro W X Y Z
    unfold det3Vec
    simp only [PiLp.sub_apply]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
            by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hPerm3Cycle : ∀ {α : Type} [DecidableEq α] (v₁ v₂ v₃ a b d : α),
      ({a, b, d} : Finset α).card = 3 →
      ({v₁, v₂, v₃} : Finset α) = {a, b, d} →
      zhEvenCycle3 v₁ v₂ v₃ a b d = true ∨ zhEvenCycle3 v₁ v₂ v₃ a d b = true := by
    intro α _ v₁ v₂ v₃ a b d hc3 hEq
    have hv3 : ({v₁, v₂, v₃} : Finset α).card = 3 := hEq.symm ▸ hc3
    rcases (hCard3Iff v₁ v₂ v₃).mp hv3 with ⟨hv12, hv13, hv23⟩
    have ha_in : a ∈ ({v₁, v₂, v₃} : Finset α) := by rw [hEq]; simp
    have hb_in : b ∈ ({v₁, v₂, v₃} : Finset α) := by rw [hEq]; simp
    have hd_in : d ∈ ({v₁, v₂, v₃} : Finset α) := by rw [hEq]; simp
    rcases (hCard3Iff a b d).mp hc3 with ⟨hab, had, hbd⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in hd_in
    simp only [zhEvenCycle3, decide_eq_true_eq]
    rcases ha_in with rfl | rfl | rfl <;>
      rcases hb_in with rfl | rfl | rfl <;>
      rcases hd_in with rfl | rfl | rfl <;>
      simp at hab had hbd ⊢
  have hTetDetOfFourthAndFace : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3)
      (t : Fin n × Fin n × Fin n × Fin n) (y a b d : Fin n),
      ({y, a, b, d} : Finset (Fin n)).card = 4 →
      zhTetFinset t = {y, a, b, d} →
      (zhTetHasOrientedFace t a b d = true ∨ zhTetHasOrientedFace t a d b = true) ∧
      (zhTetHasOrientedFace t a b d = true →
        pkstTetDetL L t =
          - det3Vec (L (Pi.single b 1) - L (Pi.single a 1))
                    (L (Pi.single d 1) - L (Pi.single a 1))
                    (L (Pi.single y 1) - L (Pi.single a 1))) := by
    intro n L ⟨v₀, v₁, v₂, v₃⟩ y a b d hc4 hSet
    have hv4 : ({v₀, v₁, v₂, v₃} : Finset (Fin n)).card = 4 := by
      change (zhTetFinset (v₀, v₁, v₂, v₃)).card = 4
      rw [hSet]; exact hc4
    rcases (hCard4Iff v₀ v₁ v₂ v₃).mp hv4 with ⟨hv01, hv02, hv03, hv12, hv13, hv23⟩
    rcases (hCard4Iff y a b d).mp hc4 with ⟨hya, hyb, hyd, hab, had, hbd⟩
    have hc3_abd : ({a, b, d} : Finset (Fin n)).card = 3 := (hCard3Iff a b d).mpr ⟨hab, had, hbd⟩
    have hEraseEq : ∀ (u₁ u₂ u₃ : Fin n),
        y ∉ ({u₁, u₂, u₃} : Finset (Fin n)) →
        insert y ({u₁, u₂, u₃} : Finset (Fin n)) = {y, a, b, d} →
        ({u₁, u₂, u₃} : Finset (Fin n)) = {a, b, d} := by
      intro u₁ u₂ u₃ hy_not hIns
      have h1 : (insert y ({u₁, u₂, u₃} : Finset (Fin n))).erase y =
          ({y, a, b, d} : Finset (Fin n)).erase y :=
        congrArg (fun s : Finset (Fin n) => s.erase y) hIns
      rw [Finset.erase_insert hy_not] at h1
      have h2 : ({y, a, b, d} : Finset (Fin n)).erase y = {a, b, d} :=
        Finset.erase_insert (by simp [hya, hyb, hyd])
      exact h1.trans h2
    refine ⟨?_, ?_⟩
    · have hy_in : y ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin n)) := by
        change y ∈ zhTetFinset (v₀, v₁, v₂, v₃); rw [hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
      simp only [zhTetHasOrientedFace, Bool.or_eq_true]
      rcases hy_in with rfl | rfl | rfl | rfl
      · have h3 : ({v₁, v₂, v₃} : Finset (Fin n)) = {a, b, d} :=
          hEraseEq v₁ v₂ v₃ (by simp [hv01, hv02, hv03]) hSet
        rcases hPerm3Cycle v₁ v₂ v₃ a b d hc3_abd h3 with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
      · have hIns : insert y ({v₀, v₃, v₂} : Finset (Fin n)) = {y, a, b, d} := by
          have : insert y ({v₀, v₃, v₂} : Finset (Fin n)) = zhTetFinset (v₀, y, v₂, v₃) := by
            ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
                   fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
          exact this.trans hSet
        have h3 : ({v₀, v₃, v₂} : Finset (Fin n)) = {a, b, d} :=
          hEraseEq v₀ v₃ v₂ (by simp [hv01.symm, hv13, hv12]) hIns
        rcases hPerm3Cycle v₀ v₃ v₂ a b d hc3_abd h3 with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
      · have hIns : insert y ({v₀, v₁, v₃} : Finset (Fin n)) = {y, a, b, d} := by
          have : insert y ({v₀, v₁, v₃} : Finset (Fin n)) = zhTetFinset (v₀, v₁, y, v₃) := by
            ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
                   fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
          exact this.trans hSet
        have h3 : ({v₀, v₁, v₃} : Finset (Fin n)) = {a, b, d} :=
          hEraseEq v₀ v₁ v₃ (by simp [hv02.symm, hv12.symm, hv23]) hIns
        rcases hPerm3Cycle v₀ v₁ v₃ a b d hc3_abd h3 with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr (Or.inl (Or.inr h))
      · have hIns : insert y ({v₀, v₂, v₁} : Finset (Fin n)) = {y, a, b, d} := by
          have : insert y ({v₀, v₂, v₁} : Finset (Fin n)) = zhTetFinset (v₀, v₁, v₂, y) := by
            ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
                   fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
          exact this.trans hSet
        have h3 : ({v₀, v₂, v₁} : Finset (Fin n)) = {a, b, d} :=
          hEraseEq v₀ v₂ v₁ (by simp [hv03.symm, hv23.symm, hv13.symm]) hIns
        rcases hPerm3Cycle v₀ v₂ v₁ a b d hc3_abd h3 with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
    · intro hFace
      have hy_in : y ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin n)) := by
        change y ∈ zhTetFinset (v₀, v₁, v₂, v₃); rw [hSet]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
      rcases hDet12R3 (L (Pi.single y 1)) (L (Pi.single a 1))
          (L (Pi.single b 1)) (L (Pi.single d 1)) with
        ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12⟩
      simp only [zhTetHasOrientedFace, Bool.or_eq_true, zhEvenCycle3, decide_eq_true_eq] at hFace
      rcases hFace with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                         (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                        (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · have : y = v₀ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd1
      · have : y = v₀ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd2
      · have : y = v₀ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd3
      · have : y = v₁ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd4
      · have : y = v₁ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd5
      · have : y = v₁ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd6
      · have : y = v₂ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd7
      · have : y = v₂ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd8
      · have : y = v₂ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd9
      · have : y = v₃ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd10
      · have : y = v₃ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd11
      · have : y = v₃ := by simp [hya, hyb, hyd] at hy_in; exact hy_in
        subst this; exact hd12
  have hSwapDet01 : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3) (a b d e : Fin n),
      b < a →
      kstInvCount4 a.val b.val d.val e.val = kstInvCount4 b.val a.val d.val e.val + 1 ∧
      pkstTetDetL L (a, b, d, e) = - pkstTetDetL L (b, a, d, e) := by
    intro n L a b d e hba
    have hlt : b.val < a.val := hba
    have hnot : ¬ (a.val < b.val) := Nat.not_lt.mpr (le_of_lt hlt)
    refine ⟨?_, ?_⟩
    · unfold kstInvCount4; rw [if_pos hlt, if_neg hnot]; omega
    · unfold pkstTetDetL det3Vec; simp only [PiLp.sub_apply]; ring
  have hSwapDet12 : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3) (a b d e : Fin n),
      d < b →
      kstInvCount4 a.val b.val d.val e.val = kstInvCount4 a.val d.val b.val e.val + 1 ∧
      pkstTetDetL L (a, b, d, e) = - pkstTetDetL L (a, d, b, e) := by
    intro n L a b d e hdb
    have hlt : d.val < b.val := hdb
    have hnot : ¬ (b.val < d.val) := Nat.not_lt.mpr (le_of_lt hlt)
    refine ⟨?_, ?_⟩
    · unfold kstInvCount4; rw [if_pos hlt, if_neg hnot]; omega
    · unfold pkstTetDetL det3Vec; simp only [PiLp.sub_apply]; ring
  have hSwapDet23 : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3) (a b d e : Fin n),
      e < d →
      kstInvCount4 a.val b.val d.val e.val = kstInvCount4 a.val b.val e.val d.val + 1 ∧
      pkstTetDetL L (a, b, d, e) = - pkstTetDetL L (a, b, e, d) := by
    intro n L a b d e hed
    have hlt : e.val < d.val := hed
    have hnot : ¬ (d.val < e.val) := Nat.not_lt.mpr (le_of_lt hlt)
    refine ⟨?_, ?_⟩
    · unfold kstInvCount4; rw [if_pos hlt, if_neg hnot]; omega
    · unfold pkstTetDetL det3Vec; simp only [PiLp.sub_apply]; ring
  have hBubbleSort4 : ∀ (m : ℕ) {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3)
      (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val = m →
      ∃ s : Fin n × Fin n × Fin n × Fin n,
        s.1 < s.2.1 ∧ s.2.1 < s.2.2.1 ∧ s.2.2.1 < s.2.2.2 ∧
        zhTetFinset s = zhTetFinset t ∧
        pkstTetDetL L t = (if m % 2 = 0 then (1 : ℝ) else -1) * pkstTetDetL L s := by
    intro m
    induction m with
    | zero =>
      intro n L ⟨a, b, d, e⟩ hc4 hinv0
      rcases (hCard4Iff a b d e).mp hc4 with ⟨hab, _, _, hbd, _, hde⟩
      unfold kstInvCount4 at hinv0
      have hba : ¬ (b.val < a.val) := fun h => by rw [if_pos h] at hinv0; omega
      have hdb : ¬ (d.val < b.val) := fun h => by rw [if_pos h] at hinv0; omega
      have hed : ¬ (e.val < d.val) := fun h => by rw [if_pos h] at hinv0; omega
      have hab_lt : a < b := lt_of_le_of_ne (Nat.not_lt.mp hba) hab
      have hbd_lt : b < d := lt_of_le_of_ne (Nat.not_lt.mp hdb) hbd
      have hde_lt : d < e := lt_of_le_of_ne (Nat.not_lt.mp hed) hde
      exact ⟨(a, b, d, e), hab_lt, hbd_lt, hde_lt, rfl, by simp⟩
    | succ k ih =>
      intro n L ⟨a, b, d, e⟩ hc4 hinv
      by_cases hba : b < a
      · rcases hSwapDet01 L a b d e hba with ⟨hcnt, hdet⟩
        have hSet : zhTetFinset (b, a, d, e) = zhTetFinset (a, b, d, e) := by
          ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
                 fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
        rcases ih L (b, a, d, e) (hSet.symm ▸ hc4) (by dsimp only at hinv ⊢; omega) with
          ⟨s, hs1, hs2, hs3, hsSet, hsDet⟩
        refine ⟨s, hs1, hs2, hs3, hsSet.trans hSet, ?_⟩
        rw [hdet, hsDet]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · have hk1 : (k + 1) % 2 = 1 := by omega
          rw [hk, hk1]; norm_num
        · have hk1 : (k + 1) % 2 = 0 := by omega
          rw [hk, hk1]; norm_num
      · by_cases hdb : d < b
        · rcases hSwapDet12 L a b d e hdb with ⟨hcnt, hdet⟩
          have hSet : zhTetFinset (a, d, b, e) = zhTetFinset (a, b, d, e) := by
            ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
                   fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
          rcases ih L (a, d, b, e) (hSet.symm ▸ hc4) (by dsimp only at hinv ⊢; omega) with
            ⟨s, hs1, hs2, hs3, hsSet, hsDet⟩
          refine ⟨s, hs1, hs2, hs3, hsSet.trans hSet, ?_⟩
          rw [hdet, hsDet]
          rcases Nat.mod_two_eq_zero_or_one k with hk | hk
          · have hk1 : (k + 1) % 2 = 1 := by omega
            rw [hk, hk1]; norm_num
          · have hk1 : (k + 1) % 2 = 0 := by omega
            rw [hk, hk1]; norm_num
        · by_cases hed : e < d
          · rcases hSwapDet23 L a b d e hed with ⟨hcnt, hdet⟩
            have hSet : zhTetFinset (a, b, e, d) = zhTetFinset (a, b, d, e) := by
              ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp,
                     fun hx => by rcases hx with rfl | rfl | rfl | rfl <;> simp⟩
            rcases ih L (a, b, e, d) (hSet.symm ▸ hc4) (by dsimp only at hinv ⊢; omega) with
              ⟨s, hs1, hs2, hs3, hsSet, hsDet⟩
            refine ⟨s, hs1, hs2, hs3, hsSet.trans hSet, ?_⟩
            rw [hdet, hsDet]
            rcases Nat.mod_two_eq_zero_or_one k with hk | hk
            · have hk1 : (k + 1) % 2 = 1 := by omega
              rw [hk, hk1]; norm_num
            · have hk1 : (k + 1) % 2 = 0 := by omega
              rw [hk, hk1]; norm_num
          · exfalso
            have hab_le : a.val ≤ b.val := Nat.not_lt.mp hba
            have hbd_le : b.val ≤ d.val := Nat.not_lt.mp hdb
            have hde_le : d.val ≤ e.val := Nat.not_lt.mp hed
            have hnb : ¬ (b.val < a.val) := by omega
            have hnd1 : ¬ (d.val < a.val) := by omega
            have hne1 : ¬ (e.val < a.val) := by omega
            have hnd2 : ¬ (d.val < b.val) := by omega
            have hne2 : ¬ (e.val < b.val) := by omega
            have hne3 : ¬ (e.val < d.val) := by omega
            dsimp only at hinv
            unfold kstInvCount4 at hinv
            simp [hnb, hnd1, hne1, hnd2, hne2, hne3] at hinv
  have hSortedUnique4 : ∀ {n : ℕ} (s s' : Fin n × Fin n × Fin n × Fin n),
      s.1 < s.2.1 → s.2.1 < s.2.2.1 → s.2.2.1 < s.2.2.2 →
      s'.1 < s'.2.1 → s'.2.1 < s'.2.2.1 → s'.2.2.1 < s'.2.2.2 →
      zhTetFinset s = zhTetFinset s' → s = s' := by
    rintro n ⟨a₀, a₁, a₂, a₃⟩ ⟨b₀, b₁, b₂, b₃⟩ ha01 ha12 ha23 hb01 hb12 hb23 hEq
    have hMin : ∀ (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : Fin n),
        x₀ < x₁ → x₁ < x₂ → x₂ < x₃ →
        y₀ < y₁ → y₁ < y₂ → y₂ < y₃ →
        ({x₀, x₁, x₂, x₃} : Finset (Fin n)) = {y₀, y₁, y₂, y₃} → x₀ ≤ y₀ := by
      intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx01 hx12 hx23 _ _ _ hS
      have hy_in : y₀ ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin n)) := by rw [hS]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
      rcases hy_in with rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hx01
      · exact le_of_lt (lt_trans hx01 hx12)
      · exact le_of_lt (lt_trans (lt_trans hx01 hx12) hx23)
    have h0 : a₀ = b₀ := le_antisymm
      (hMin a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ ha01 ha12 ha23 hb01 hb12 hb23 hEq)
      (hMin b₀ b₁ b₂ b₃ a₀ a₁ a₂ a₃ hb01 hb12 hb23 ha01 ha12 ha23 hEq.symm)
    subst h0
    have hEq3 : ({a₁, a₂, a₃} : Finset (Fin n)) = {b₁, b₂, b₃} := by
      have h1 := congrArg (fun S : Finset (Fin n) => S.erase a₀) hEq
      dsimp [zhTetFinset] at h1
      rw [Finset.erase_insert (by simp [Fin.ne_of_lt ha01, Fin.ne_of_lt (lt_trans ha01 ha12),
            Fin.ne_of_lt (lt_trans (lt_trans ha01 ha12) ha23)]),
          Finset.erase_insert (by simp [Fin.ne_of_lt hb01, Fin.ne_of_lt (lt_trans hb01 hb12),
            Fin.ne_of_lt (lt_trans (lt_trans hb01 hb12) hb23)])] at h1
      exact h1
    have hMin3 : ∀ (x₁ x₂ x₃ y₁ y₂ y₃ : Fin n),
        x₁ < x₂ → x₂ < x₃ → ({x₁, x₂, x₃} : Finset (Fin n)) = {y₁, y₂, y₃} → x₁ ≤ y₁ := by
      intro x₁ x₂ x₃ y₁ y₂ y₃ hx12 hx23 hS
      have hy_in : y₁ ∈ ({x₁, x₂, x₃} : Finset (Fin n)) := by rw [hS]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
      rcases hy_in with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt hx12
      · exact le_of_lt (lt_trans hx12 hx23)
    have h1 : a₁ = b₁ := le_antisymm
      (hMin3 a₁ a₂ a₃ b₁ b₂ b₃ ha12 ha23 hEq3)
      (hMin3 b₁ b₂ b₃ a₁ a₂ a₃ hb12 hb23 hEq3.symm)
    subst h1
    have hEq2 : ({a₂, a₃} : Finset (Fin n)) = {b₂, b₃} := by
      have h2 : (({a₁, a₂, a₃} : Finset (Fin n))).erase a₁ =
          (({a₁, b₂, b₃} : Finset (Fin n))).erase a₁ :=
        congrArg (fun S : Finset (Fin n) => S.erase a₁) hEq3
      rw [Finset.erase_insert (by simp [Fin.ne_of_lt ha12, Fin.ne_of_lt (lt_trans ha12 ha23)]),
          Finset.erase_insert (by simp [Fin.ne_of_lt hb12, Fin.ne_of_lt (lt_trans hb12 hb23)])] at h2
      exact h2
    have hb₂_in : b₂ ∈ ({a₂, a₃} : Finset (Fin n)) := by rw [hEq2]; simp
    have hb₃_in : b₃ ∈ ({a₂, a₃} : Finset (Fin n)) := by rw [hEq2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₂_in hb₃_in
    rcases hb₂_in with rfl | rfl <;> rcases hb₃_in with rfl | rfl
    · exact False.elim (lt_irrefl _ hb23)
    · rfl
    · exact False.elim (lt_asymm ha23 hb23)
    · exact False.elim (lt_irrefl _ hb23)
  have hTetDetPermInvCount4 : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3)
      (t t' : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 →
      zhTetFinset t = zhTetFinset t' →
      pkstTetDetL L t' =
        (if kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
            kstInvCount4 t'.1.val t'.2.1.val t'.2.2.1.val t'.2.2.2.val % 2
         then (1 : ℝ) else -1) * pkstTetDetL L t := by
    intro n L t t' hc4 hEq
    rcases hBubbleSort4 _ L t hc4 rfl with ⟨s, hs1, hs2, hs3, hsSet, hsDet⟩
    rcases hBubbleSort4 _ L t' (hEq ▸ hc4) rfl with ⟨s', hs'1, hs'2, hs'3, hs'Set, hs'Det⟩
    have hss' : s = s' := hSortedUnique4 s s' hs1 hs2 hs3 hs'1 hs'2 hs'3
      (hsSet.trans (hEq.trans hs'Set.symm))
    subst hss'
    rw [hsDet, hs'Det]
    set p₁ := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
    set p₂ := kstInvCount4 t'.1.val t'.2.1.val t'.2.2.1.val t'.2.2.2.val % 2
    have hp₁ : p₁ = 0 ∨ p₁ = 1 := Nat.mod_two_eq_zero_or_one _
    have hp₂ : p₂ = 0 ∨ p₂ = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2 <;>
      (rw [h1, h2]; norm_num)
  have hOrientFixDet : ∀ {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] R3)
      (tet : Fin n × Fin n × Fin n × Fin n) (posPar : Bool),
      pkstTetDetL L (kstOrientFix tet posPar) =
        (if posPar then (1 : ℝ) else -1) * pkstTetDetL L tet := by
    intro n L ⟨v₀, v₁, v₂, v₃⟩ posPar
    cases posPar
    · unfold kstOrientFix pkstTetDetL det3Vec
      simp only [Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply]
      ring
    · simp [kstOrientFix]
  have hRatio31 : ∀ (A₀ A₁ A₂ B : R3) (s₀ s₁ s₂ : ℝ),
      let E₀ := (1 - s₀) • A₀ + s₀ • B
      let E₁ := (1 - s₁) • A₁ + s₁ • B
      let E₂ := (1 - s₂) • A₂ + s₂ • B
      det3Vec (E₁ - E₀) (E₂ - E₀) (B - E₀) =
        (1 - s₀) * (1 - s₁) * (1 - s₂) * det3Vec (A₁ - A₀) (A₂ - A₀) (B - A₀) := by
    intro A₀ A₁ A₂ B s₀ s₁ s₂
    dsimp only; unfold det3Vec
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hRatio13' : ∀ (Q B₀ B₁ B₂ : R3) (s₀ s₁ s₂ : ℝ),
      let E₀ := (1 - s₀) • Q + s₀ • B₀
      let E₁ := (1 - s₁) • Q + s₁ • B₁
      let E₂ := (1 - s₂) • Q + s₂ • B₂
      det3Vec (E₁ - E₀) (E₂ - E₀) (B₂ - E₀) =
        s₀ * s₁ * (1 - s₂) * det3Vec (B₀ - Q) (B₁ - Q) (B₂ - Q) ∧
      det3Vec (E₁ - E₀) (B₂ - E₀) (B₁ - E₀) =
        s₀ * (1 - s₁) * det3Vec (B₀ - Q) (B₁ - Q) (B₂ - Q) ∧
      det3Vec (B₀ - E₀) (B₁ - E₀) (B₂ - E₀) =
        (1 - s₀) * det3Vec (B₀ - Q) (B₁ - Q) (B₂ - Q) := by
    intro Q B₀ B₁ B₂ s₀ s₁ s₂
    dsimp only; unfold det3Vec
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by ring, by ring, by ring⟩
  have hRatio22 : ∀ (Q₀ Q₁ R₀ R₁ : R3) (s00 s10 s01 s11 : ℝ),
      let E00 := (1 - s00) • Q₀ + s00 • R₀
      let E10 := (1 - s10) • Q₁ + s10 • R₀
      let E01 := (1 - s01) • Q₀ + s01 • R₁
      let E11 := (1 - s11) • Q₁ + s11 • R₁
      det3Vec (E10 - E00) (R₀ - E00) (R₁ - E00) =
        (1 - s00) * (1 - s10) * det3Vec (Q₁ - Q₀) (R₀ - Q₀) (R₁ - Q₀) ∧
      det3Vec (E10 - E00) (R₁ - E00) (E11 - E00) =
        (1 - s00) * s10 * (1 - s11) * det3Vec (Q₁ - Q₀) (R₀ - Q₀) (R₁ - Q₀) ∧
      det3Vec (E01 - E00) (E11 - E00) (R₁ - E00) =
        s00 * (1 - s01) * (1 - s11) * det3Vec (Q₁ - Q₀) (R₀ - Q₀) (R₁ - Q₀) := by
    intro Q₀ Q₁ R₀ R₁ s00 s10 s01 s11
    dsimp only; unfold det3Vec
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by ring, by ring, by ring⟩
  have hCoplanarDet : ∀ (X Y Z W : R3),
      X 0 + X 1 + X 2 = 1 →
      Y 0 + Y 1 + Y 2 = 1 →
      Z 0 + Z 1 + Z 2 = 1 →
      - det3Vec (Y - X) (Z - X) (W - X) =
        (1 - W 0 - W 1 - W 2) * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) := by
    intro X Y Z W hX hY hZ
    have hX2 : X 2 = 1 - X 0 - X 1 := by linarith
    have hY2 : Y 2 = 1 - Y 0 - Y 1 := by linarith
    have hZ2 : Z 2 = 1 - Z 0 - Z 1 := by linarith
    unfold det3Vec
    simp only [PiLp.sub_apply, hX2, hY2, hZ2]
    ring

  
  have hSumSingle : ∀ {n : ℕ} (v : Fin n), ∑ i : Fin n, (Pi.single v (1 : ℝ)) i = 1 := by
    intro n v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; exact Pi.single_eq_of_ne hne 1
    · intro hm; exact False.elim (hm (Finset.mem_univ v))
  have hSumApply : ∀ {n₁ n₂ : ℕ} (s : Finset (Fin n₁)) (f : Fin n₁ → (Fin n₂ → ℝ)) (i : Fin n₂),
      (∑ z ∈ s, f z) i = ∑ z ∈ s, f z i := by
    intro n₁ n₂ s f i
    exact Finset.sum_apply i s f
  have hSimplexConv : ∀ {n₁ n₂ : ℕ} (f : Finset (Fin n₁)) (s : Finset (Fin n₂))
      (w' : Fin n₁ → ℝ) (g : Fin n₁ → (Fin n₂ → ℝ)),
      w' ∈ zhSimplexCarrier n₁ f →
      (∀ z ∈ f, g z ∈ zhSimplexCarrier n₂ s) →
      (∑ z : Fin n₁, w' z • g z) ∈ zhSimplexCarrier n₂ s := by
    intro n₁ n₂ f s w' g ⟨hw'_nn, hw'_sum, hw'_out⟩ hg
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hSumApply]
      refine Finset.sum_nonneg (fun z _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hzf : z ∈ f
      · exact mul_nonneg (hw'_nn z) ((hg z hzf).1 i)
      · rw [hw'_out z hzf, zero_mul]
    · have h1 : (∑ i : Fin n₂, (∑ z : Fin n₁, w' z • g z) i) =
          ∑ z : Fin n₁, w' z * (∑ i : Fin n₂, g z i) := by
        simp_rw [hSumApply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun z _ => (Finset.mul_sum _ _ _).symm)
      rw [h1]
      have h2 : (∑ z : Fin n₁, w' z * (∑ i : Fin n₂, g z i)) = ∑ z : Fin n₁, w' z := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        by_cases hzf : z ∈ f
        · rw [(hg z hzf).2.1, mul_one]
        · rw [hw'_out z hzf, zero_mul]
      rw [h2, hw'_sum]
    · intro i hi_not
      rw [hSumApply]
      refine Finset.sum_eq_zero (fun z _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hzf : z ∈ f
      · rw [(hg z hzf).2.2 i hi_not, mul_zero]
      · rw [hw'_out z hzf, zero_mul]
  have hCutProps : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (s : Finset (Fin n)) (a b : Fin n),
      u a < c → c < u b → a ∈ s → b ∈ s →
      let vc : Fin n → ℝ :=
        ((u b - c) / (u b - u a)) • Pi.single a (1 : ℝ) +
        ((c - u a) / (u b - u a)) • Pi.single b (1 : ℝ)
      vc ∈ zhSimplexCarrier n s ∧
      pecsLinEval u vc = c ∧
      (∀ M_sc : ℝ,
        (M_sc * (1 / (c - u a) + 1 / (u b - c))) • vc =
          (M_sc / (c - u a)) • Pi.single a 1 + (M_sc / (u b - c)) • Pi.single b 1) := by
    intro n u c s a b ha hb ha_s hb_s vc
    have hdu : 0 < u b - u a := by linarith
    have hpa : 0 < c - u a := by linarith
    have hqb : 0 < u b - c := by linarith
    have hdu_ne : u b - u a ≠ 0 := ne_of_gt hdu
    have hpa_ne : c - u a ≠ 0 := ne_of_gt hpa
    have hqb_ne : u b - c ≠ 0 := ne_of_gt hqb
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i
      change 0 ≤ ((u b - c) / (u b - u a)) * (Pi.single a (1 : ℝ) : Fin n → ℝ) i +
        ((c - u a) / (u b - u a)) * (Pi.single b (1 : ℝ) : Fin n → ℝ) i
      have h1 : 0 ≤ (u b - c) / (u b - u a) := div_nonneg (le_of_lt hqb) (le_of_lt hdu)
      have h2 : 0 ≤ (c - u a) / (u b - u a) := div_nonneg (le_of_lt hpa) (le_of_lt hdu)
      have hp1 : 0 ≤ (Pi.single a (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = a <;> simp [h]
      have hp2 : 0 ≤ (Pi.single b (1 : ℝ) : Fin n → ℝ) i := by by_cases h : i = b <;> simp [h]
      exact add_nonneg (mul_nonneg h1 hp1) (mul_nonneg h2 hp2)
    · dsimp [vc]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle, mul_one]
      field_simp [hdu_ne]
      ring
    · intro i hi_not
      have hia : i ≠ a := fun h => hi_not (h ▸ ha_s)
      have hib : i ≠ b := fun h => hi_not (h ▸ hb_s)
      dsimp [vc]
      simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
    · dsimp [pecsLinEval, vc]
      have hEvSingle : ∀ v : Fin n,
          ∑ i : Fin n, u i * (Pi.single v (1 : ℝ) : Fin n → ℝ) i = u v := by
        intro v
        rw [Finset.sum_eq_single v]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hm; exact False.elim (hm (Finset.mem_univ v))
      have hSplit : (∑ i : Fin n,
          u i * (((u b - c) / (u b - u a)) * (Pi.single a (1 : ℝ) : Fin n → ℝ) i +
                 ((c - u a) / (u b - u a)) * (Pi.single b (1 : ℝ) : Fin n → ℝ) i)) =
          ((u b - c) / (u b - u a)) * (∑ i : Fin n, u i * (Pi.single a (1 : ℝ) : Fin n → ℝ) i) +
          ((c - u a) / (u b - u a)) * (∑ i : Fin n, u i * (Pi.single b (1 : ℝ) : Fin n → ℝ) i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hSplit, hEvSingle, hEvSingle]
      field_simp [hdu_ne]
      ring
    · intro M_sc
      ext i
      change (M_sc * (1 / (c - u a) + 1 / (u b - c))) *
          (((u b - c) / (u b - u a)) * (Pi.single a (1 : ℝ) : Fin n → ℝ) i +
           ((c - u a) / (u b - u a)) * (Pi.single b (1 : ℝ) : Fin n → ℝ) i) =
        (M_sc / (c - u a)) * (Pi.single a (1 : ℝ) : Fin n → ℝ) i +
        (M_sc / (u b - c)) * (Pi.single b (1 : ℝ) : Fin n → ℝ) i
      field_simp [hdu_ne, hpa_ne, hqb_ne]
      ring
  have hLiftThreeCutEdges : ∀ {N₀ n : ℕ} (u : Fin n → ℝ) (c : ℝ) (s : Finset (Fin n))
      (g : Fin N₀ → (Fin n → ℝ))
      (z₀ z₁ z₂ : Fin N₀) (a₀ b₀ a₁ b₁ a₂ b₂ : Fin n) (M₀ M₁ M₂ : ℝ) (w : Fin n → ℝ),
      (∀ z : Fin N₀, ∑ i : Fin n, g z i = 1) →
      z₀ ≠ z₁ → z₀ ≠ z₂ → z₁ ≠ z₂ →
      u a₀ < c → c < u b₀ → u a₁ < c → c < u b₁ → u a₂ < c → c < u b₂ →
      g z₀ = ((u b₀ - c) / (u b₀ - u a₀)) • Pi.single a₀ 1 +
             ((c - u a₀) / (u b₀ - u a₀)) • Pi.single b₀ 1 →
      g z₁ = ((u b₁ - c) / (u b₁ - u a₁)) • Pi.single a₁ 1 +
             ((c - u a₁) / (u b₁ - u a₁)) • Pi.single b₁ 1 →
      g z₂ = ((u b₂ - c) / (u b₂ - u a₂)) • Pi.single a₂ 1 +
             ((c - u a₂) / (u b₂ - u a₂)) • Pi.single b₂ 1 →
      0 ≤ M₀ → 0 ≤ M₁ → 0 ≤ M₂ →
      w ∈ zhSimplexCarrier n s →
      (M₀ / (c - u a₀)) • Pi.single a₀ (1 : ℝ) + (M₀ / (u b₀ - c)) • Pi.single b₀ 1 +
      ((M₁ / (c - u a₁)) • Pi.single a₁ 1 + (M₁ / (u b₁ - c)) • Pi.single b₁ 1) +
      ((M₂ / (c - u a₂)) • Pi.single a₂ 1 + (M₂ / (u b₂ - c)) • Pi.single b₂ 1) = w →
      ∃ w' ∈ zhSimplexCarrier N₀ {z₀, z₁, z₂},
        (Fintype.linearCombination ℝ g) w' = w := by
    intro N₀ n u c s g z₀ z₁ z₂ a₀ b₀ a₁ b₁ a₂ b₂ M₀ M₁ M₂ w
      hg_sum hz01 hz02 hz12 ha₀ hb₀ ha₁ hb₁ ha₂ hb₂ hg0 hg1 hg2
      hM0 hM1 hM2 hw hVecEq
    let lam₀ : ℝ := M₀ * (1 / (c - u a₀) + 1 / (u b₀ - c))
    let lam₁ : ℝ := M₁ * (1 / (c - u a₁) + 1 / (u b₁ - c))
    let lam₂ : ℝ := M₂ * (1 / (c - u a₂) + 1 / (u b₂ - c))
    have hlam0_nn : 0 ≤ lam₀ := mul_nonneg hM0
      (add_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
    have hlam1_nn : 0 ≤ lam₁ := mul_nonneg hM1
      (add_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
    have hlam2_nn : 0 ≤ lam₂ := mul_nonneg hM2
      (add_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
    let w' : Fin N₀ → ℝ :=
      lam₀ • Pi.single z₀ (1 : ℝ) + lam₁ • Pi.single z₁ (1 : ℝ) + lam₂ • Pi.single z₂ (1 : ℝ)
    have hLinEq : (Fintype.linearCombination ℝ g) w' = w := by
      dsimp [w']
      rw [map_add, map_add, map_smul, map_smul, map_smul,
          Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
          Fintype.linearCombination_apply_single, one_smul, one_smul, one_smul,
          hg0, hg1, hg2]
      have hr0 := (hCutProps u c {a₀, b₀} a₀ b₀ ha₀ hb₀ (by simp) (by simp)).2.2 M₀
      have hr1 := (hCutProps u c {a₁, b₁} a₁ b₁ ha₁ hb₁ (by simp) (by simp)).2.2 M₁
      have hr2 := (hCutProps u c {a₂, b₂} a₂ b₂ ha₂ hb₂ (by simp) (by simp)).2.2 M₂
      dsimp [lam₀, lam₁, lam₂]
      rw [hr0, hr1, hr2]
      exact hVecEq
    have hSum_w' : ∑ z : Fin N₀, w' z = 1 := by
      have hw'_sum : ∑ z : Fin N₀, w' z = lam₀ + lam₁ + lam₂ := by
        dsimp [w']
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle, mul_one]
      have hImgSum : ∑ i : Fin n, ((Fintype.linearCombination ℝ g) w') i = lam₀ + lam₁ + lam₂ := by
        dsimp [w']
        rw [map_add, map_add, map_smul, map_smul, map_smul,
            Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
            Fintype.linearCombination_apply_single, one_smul, one_smul, one_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hg_sum, mul_one]
      rw [hw'_sum, ← hImgSum, hLinEq, hw.2.1]
    refine ⟨w', ⟨?_, hSum_w', ?_⟩, hLinEq⟩
    · intro z
      change 0 ≤ lam₀ * (Pi.single z₀ (1 : ℝ) : Fin N₀ → ℝ) z +
        lam₁ * (Pi.single z₁ (1 : ℝ) : Fin N₀ → ℝ) z +
        lam₂ * (Pi.single z₂ (1 : ℝ) : Fin N₀ → ℝ) z
      have hp0 : 0 ≤ (Pi.single z₀ (1 : ℝ) : Fin N₀ → ℝ) z := by by_cases h : z = z₀ <;> simp [h]
      have hp1 : 0 ≤ (Pi.single z₁ (1 : ℝ) : Fin N₀ → ℝ) z := by by_cases h : z = z₁ <;> simp [h]
      have hp2 : 0 ≤ (Pi.single z₂ (1 : ℝ) : Fin N₀ → ℝ) z := by by_cases h : z = z₂ <;> simp [h]
      exact add_nonneg (add_nonneg (mul_nonneg hlam0_nn hp0) (mul_nonneg hlam1_nn hp1))
        (mul_nonneg hlam2_nn hp2)
    · intro z hz_not
      have hne0 : z ≠ z₀ := fun h => hz_not (by simp [h])
      have hne1 : z ≠ z₁ := fun h => hz_not (by simp [h])
      have hne2 : z ≠ z₂ := fun h => hz_not (by simp [h])
      dsimp [w']
      simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  have hNegEval : ∀ {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (s : Finset (Fin n)) (w : Fin n → ℝ),
      w ∈ zhSimplexCarrier n s →
      (∀ x ∈ s, u x < c) →
      pecsLinEval u w < c := by
    intro n u c s w ⟨hw_nn, hw_sum, hw_out⟩ hAllLt
    have hs_sum : ∑ x ∈ s, w x = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => hw_out x hx)]
      exact hw_sum
    have hex_pos : ∃ x₁ ∈ s, 0 < w x₁ := by
      by_contra hnot
      push_neg at hnot
      have h0 : ∑ x ∈ s, w x = 0 :=
        Finset.sum_eq_zero (fun x hx => le_antisymm (hnot x hx) (hw_nn x))
      linarith
    rcases hex_pos with ⟨x₁, hx₁_s, hx₁_pos⟩
    have hDiff : pecsLinEval u w - c = ∑ x ∈ s, (u x - c) * w x := by
      dsimp [pecsLinEval]
      have hEval_s : (∑ i : Fin n, u i * w i) = ∑ x ∈ s, u x * w x := by
        symm
        exact Finset.sum_subset (Finset.subset_univ s) (fun x _ hx => by rw [hw_out x hx, mul_zero])
      rw [hEval_s]
      calc (∑ x ∈ s, u x * w x) - c
          = (∑ x ∈ s, u x * w x) - c * (∑ x ∈ s, w x) := by rw [hs_sum, mul_one]
        _ = (∑ x ∈ s, u x * w x) - ∑ x ∈ s, c * w x := by rw [Finset.mul_sum]
        _ = ∑ x ∈ s, (u x - c) * w x := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun x _ => by ring)
    have hRestNonpos : ∑ x ∈ s.erase x₁, (u x - c) * w x ≤ 0 := by
      refine Finset.sum_nonpos (fun x hx => ?_)
      have hxs : x ∈ s := Finset.mem_of_mem_erase hx
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hAllLt x hxs]) (hw_nn x)
    have hTermNeg : (u x₁ - c) * w x₁ < 0 :=
      mul_neg_of_neg_of_pos (by linarith [hAllLt x₁ hx₁_s]) hx₁_pos
    have hSplit := Finset.add_sum_erase s (fun x => (u x - c) * w x) hx₁_s
    linarith

  
  
  
  intro M u c M_cut π_cut hNodup hCard4 _hNoIsoVert hFaceMult hNoClash hAv hIso
  change
    (∀ f : Finset (Fin (kstCutMan M u c).n), f.card = 3 →
      (∃ t' ∈ (kstCutMan M u c).tets, f ⊆ zhTetFinset t') →
      ((kstCutMan M u c).tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
      ((kstCutMan M u c).tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2) ∧
    (∀ t₁ ∈ (kstCutMan M u c).tets, ∀ t₂ ∈ (kstCutMan M u c).tets, t₁ ≠ t₂ →
      ∀ a b d : Fin (kstCutMan M u c).n,
      ¬ (zhTetHasOrientedFace t₁ a b d = true ∧ zhTetHasOrientedFace t₂ a b d = true)) ∧
    (kstIotaCarr M u c) '' (kstCutMan M u c).bdryCarrier =
      {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} ∧
    (∀ z : Fin (kstCutMan M u c).n, kstIsCut M u c z = true →
      ∃ f : Finset (Fin (kstCutMan M u c).n), (kstCutMan M u c).isBdryFace f ∧ z ∈ f) ∧
    (∀ z : Fin (kstCutMan M u c).n, kstIsCut M u c z = false →
      ∀ b : Fin M.n, (kstIotaCarr M u c) (Pi.single z 1) = Pi.single b 1 →
        ((∃ f : Finset (Fin (kstCutMan M u c).n), (kstCutMan M u c).isBdryFace f ∧ z ∈ f) ↔
         (∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ b ∈ f_M)))
  clear M_cut π_cut

  
  obtain ⟨suppRaw, hSupp_inj, hSupp_cut_idx, hSupp_orig_idx,
      hSupp_of_isCut_true, hSupp_of_isCut_false, hCutIdx_exists, hOrigIdx_exists⟩ :
      ∃ suppRaw : Fin (kstNumVerts M u c) → Finset (Fin M.n),
        Function.Injective suppRaw ∧
        (∀ (ab : Fin M.n × Fin M.n) (z : Fin (kstNumVerts M u c)), kstCutIdx M u c ab = some z →
          suppRaw z = {ab.1, ab.2} ∧ kstIsCut M u c z = true ∧
          kstVertCarrier M u c z =
            ((u ab.2 - c) / (u ab.2 - u ab.1)) • Pi.single ab.1 1 +
            ((c - u ab.1) / (u ab.2 - u ab.1)) • Pi.single ab.2 1) ∧
        (∀ (v : Fin M.n) (z : Fin (kstNumVerts M u c)), kstOrigIdx M u c v = some z →
          suppRaw z = {v} ∧ kstIsCut M u c z = false ∧
          kstVertCarrier M u c z = Pi.single v 1) ∧
        (∀ z : Fin (kstNumVerts M u c), kstIsCut M u c z = true →
          ∃ a b : Fin M.n, u a < c ∧ c < u b ∧
            (∃ t ∈ M.tets, a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t) ∧
            kstCutIdx M u c (a, b) = some z ∧ suppRaw z = {a, b} ∧
            kstVertCarrier M u c z =
              ((u b - c) / (u b - u a)) • Pi.single a 1 +
              ((c - u a) / (u b - u a)) • Pi.single b 1) ∧
        (∀ z : Fin (kstNumVerts M u c), kstIsCut M u c z = false →
          ∃ b : Fin M.n, c < u b ∧ kstOrigIdx M u c b = some z ∧
            suppRaw z = {b} ∧ kstVertCarrier M u c z = Pi.single b 1) ∧
        (∀ t ∈ M.tets, ∀ a ∈ zhTetFinset t, ∀ b ∈ zhTetFinset t,
          u a < c → c < u b → ∃ z : Fin (kstNumVerts M u c), kstCutIdx M u c (a, b) = some z) ∧
        (∀ b : Fin M.n, c < u b → ∃ z : Fin (kstNumVerts M u c), kstOrigIdx M u c b = some z) := by
    have hOrig_mem : ∀ v : Fin M.n, v ∈ kstOrigVerts M u c ↔ c < u v := by
      intro v
      simp [kstOrigVerts, List.mem_filter, List.mem_finRange]
    have hOrig_nodup : (kstOrigVerts M u c).Nodup :=
      (List.nodup_finRange M.n).filter _
    have hCut_mem : ∀ ab : Fin M.n × Fin M.n, ab ∈ kstCutEdges M u c ↔
        u ab.1 < c ∧ c < u ab.2 ∧ ∃ t ∈ M.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t := by
      intro ⟨a, b⟩
      simp [kstCutEdges, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange]
    have hCut_nodup : (kstCutEdges M u c).Nodup := by
      refine (List.nodup_flatMap.mpr ⟨?_, ?_⟩).filter _
      · intro a _
        exact (List.nodup_finRange M.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2)
      · refine (List.nodup_finRange M.n).pairwise_of_forall_ne (fun a₁ _ a₂ _ hne => ?_)
        intro p hp₁ hp₂
        rcases List.mem_map.mp hp₁ with ⟨b₁, _, rfl⟩
        rcases List.mem_map.mp hp₂ with ⟨b₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rcases hKstFindFin (kstCutEdges M u c) hCut_nodup with ⟨hFindCut, hMemCut⟩
    rcases hKstFindFin (kstOrigVerts M u c) hOrig_nodup with ⟨hFindOrig, hMemOrig⟩
    let n_cut := (kstCutEdges M u c).length
    let sRaw : Fin (kstNumVerts M u c) → Finset (Fin M.n) := fun z =>
      if h : z.val < n_cut then
        let ab := (kstCutEdges M u c)[z.val]'h
        {ab.1, ab.2}
      else
        have h' : z.val - n_cut < (kstOrigVerts M u c).length := by
          have hz := z.isLt; dsimp [kstNumVerts, n_cut] at hz; omega
        {(kstOrigVerts M u c)[z.val - n_cut]'h'}
    refine ⟨sRaw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z₁ z₂ hEq
      by_cases h1 : z₁.val < n_cut <;> by_cases h2 : z₂.val < n_cut
      · simp only [sRaw, h1, h2, ↓reduceDIte] at hEq
        let ab₁ := (kstCutEdges M u c)[z₁.val]'h1
        let ab₂ := (kstCutEdges M u c)[z₂.val]'h2
        have hEq' : ({ab₁.1, ab₁.2} : Finset (Fin M.n)) = {ab₂.1, ab₂.2} := hEq
        have hm₁ := (hCut_mem ab₁).mp (List.getElem_mem h1)
        have hm₂ := (hCut_mem ab₂).mp (List.getElem_mem h2)
        have ha₁_in : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by
          rw [← hEq']; exact Finset.mem_insert_self _ _
        have hb₁_in : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin M.n)) := by
          rw [← hEq']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have ha₁_ne_b₂ : ab₁.1 ≠ ab₂.2 := fun h => by rw [h] at hm₁; linarith [hm₁.1, hm₂.2.1]
        have hb₁_ne_a₂ : ab₁.2 ≠ ab₂.1 := fun h => by rw [h] at hm₁; linarith [hm₁.2.1, hm₂.1]
        have ha_eq : ab₁.1 = ab₂.1 := by
          rcases Finset.mem_insert.mp ha₁_in with h | h
          · exact h
          · exact False.elim (ha₁_ne_b₂ (Finset.mem_singleton.mp h))
        have hb_eq : ab₁.2 = ab₂.2 := by
          rcases Finset.mem_insert.mp hb₁_in with h | h
          · exact False.elim (hb₁_ne_a₂ h)
          · exact Finset.mem_singleton.mp h
        have hab_eq : ab₁ = ab₂ := Prod.ext ha_eq hb_eq
        exact Fin.ext ((hCut_nodup.getElem_inj_iff).mp hab_eq)
      · exfalso
        simp only [sRaw, h1, h2, ↓reduceDIte] at hEq
        let ab₁ := (kstCutEdges M u c)[z₁.val]'h1
        have hm₁ := (hCut_mem ab₁).mp (List.getElem_mem h1)
        have hne : ab₁.1 ≠ ab₁.2 := fun h => by rw [h] at hm₁; linarith [hm₁.1, hm₁.2.1]
        have hc2 : ({ab₁.1, ab₁.2} : Finset (Fin M.n)).card = 2 := Finset.card_pair hne
        rw [hEq, Finset.card_singleton] at hc2
        omega
      · exfalso
        simp only [sRaw, h1, h2, ↓reduceDIte] at hEq
        let ab₂ := (kstCutEdges M u c)[z₂.val]'h2
        have hm₂ := (hCut_mem ab₂).mp (List.getElem_mem h2)
        have hne : ab₂.1 ≠ ab₂.2 := fun h => by rw [h] at hm₂; linarith [hm₂.1, hm₂.2.1]
        have hc2 : ({ab₂.1, ab₂.2} : Finset (Fin M.n)).card = 2 := Finset.card_pair hne
        rw [← hEq, Finset.card_singleton] at hc2
        omega
      · simp only [sRaw, h1, h2, ↓reduceDIte] at hEq
        have hv_eq := Finset.singleton_injective hEq
        have hidx := (hOrig_nodup.getElem_inj_iff).mp hv_eq
        exact Fin.ext (by omega)
    · intro ab z hz
      dsimp [kstCutIdx] at hz
      cases hopt : kstFindFin (kstCutEdges M u c) ab with
      | none => rw [hopt] at hz; cases hz
      | some i =>
        rw [hopt] at hz
        injection hz with hz_eq
        subst hz_eq
        have hget : (kstCutEdges M u c)[i.val]'i.isLt = ab := (hFindCut ab i).mp hopt
        refine ⟨?_, ?_, ?_⟩
        · simp [sRaw, n_cut, i.isLt, hget]
        · simp [kstIsCut, i.isLt]
        · simp [kstVertCarrier, i.isLt, hget]
    · intro v z hz
      dsimp [kstOrigIdx] at hz
      cases hopt : kstFindFin (kstOrigVerts M u c) v with
      | none => rw [hopt] at hz; cases hz
      | some j =>
        rw [hopt] at hz
        injection hz with hz_eq
        subst hz_eq
        have hget : (kstOrigVerts M u c)[j.val]'j.isLt = v := (hFindOrig v j).mp hopt
        have hnot : ¬ (n_cut + j.val < n_cut) := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp [sRaw, n_cut, hnot, hget]
        · simp [kstIsCut]
        · simp [kstVertCarrier, n_cut, hnot, hget]
    · intro z hz
      have hlt : z.val < n_cut := of_decide_eq_true hz
      let ab := (kstCutEdges M u c)[z.val]'hlt
      rcases (hCut_mem ab).mp (List.getElem_mem hlt) with ⟨ha, hb, htet⟩
      have hfind : kstFindFin (kstCutEdges M u c) ab = some ⟨z.val, hlt⟩ :=
        (hFindCut ab ⟨z.val, hlt⟩).mpr rfl
      refine ⟨ab.1, ab.2, ha, hb, htet, ?_, ?_, ?_⟩
      · dsimp [kstCutIdx]; rw [hfind]
      · simp [sRaw, n_cut, hlt, ab]
      · simp [kstVertCarrier, n_cut, hlt, ab]
    · intro z hz
      have hnot : ¬ (z.val < n_cut) := by simpa [kstIsCut, n_cut] using hz
      have hlt : z.val - n_cut < (kstOrigVerts M u c).length := by
        have hz_lt := z.isLt; dsimp [kstNumVerts, n_cut] at hz_lt; omega
      let b := (kstOrigVerts M u c)[z.val - n_cut]'hlt
      have hb : c < u b := (hOrig_mem b).mp (List.getElem_mem hlt)
      have hfind : kstFindFin (kstOrigVerts M u c) b = some ⟨z.val - n_cut, hlt⟩ :=
        (hFindOrig b ⟨z.val - n_cut, hlt⟩).mpr rfl
      refine ⟨b, hb, ?_, ?_, ?_⟩
      · dsimp [kstOrigIdx]; rw [hfind]
        exact congrArg some (Fin.ext (by dsimp; omega))
      · simp [sRaw, n_cut, hnot, b]
      · simp [kstVertCarrier, n_cut, hnot, b]
    · intro t ht a ha_t b hb_t ha hb
      have hmem : (a, b) ∈ kstCutEdges M u c := (hCut_mem (a, b)).mpr ⟨ha, hb, t, ht, ha_t, hb_t⟩
      rcases (hMemCut (a, b)).mp hmem with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, by dsimp [kstCutIdx]; rw [hi]⟩
    · intro b hb
      have hmem : b ∈ kstOrigVerts M u c := (hOrig_mem b).mpr hb
      rcases (hMemOrig b).mp hmem with ⟨j, hj⟩
      exact ⟨⟨n_cut + j.val, Nat.add_lt_add_left j.isLt _⟩, by dsimp [kstOrigIdx]; rw [hj]⟩

  have hCutPairNeSingle : ∀ {x y v : Fin M.n}, u x < c → c < u y →
      ({x, y} : Finset (Fin M.n)) ≠ {v} := by
    intro x y v hx hy hEq
    have hxv : x = v := Finset.mem_singleton.mp (hEq ▸ Finset.mem_insert_self x {y})
    have hyv : y = v := Finset.mem_singleton.mp
      (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rw [hxv, ← hyv] at hx
    linarith
  have hCutPairInj : ∀ {x₁ y₁ x₂ y₂ : Fin M.n},
      u x₁ < c → c < u y₁ → u x₂ < c → c < u y₂ →
      (({x₁, y₁} : Finset (Fin M.n)) = {x₂, y₂} ↔ x₁ = x₂ ∧ y₁ = y₂) := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
    constructor
    · intro hEq
      have hx_in : x₁ ∈ ({x₂, y₂} : Finset (Fin M.n)) := hEq ▸ Finset.mem_insert_self _ _
      have hy_in : y₁ ∈ ({x₂, y₂} : Finset (Fin M.n)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hx_eq : x₁ = x₂ := by
        rcases Finset.mem_insert.mp hx_in with h | h
        · exact h
        · exfalso; rw [Finset.mem_singleton.mp h] at hx₁; linarith
      have hy_eq : y₁ = y₂ := by
        rcases Finset.mem_insert.mp hy_in with h | h
        · exfalso; rw [h] at hy₁; linarith
        · exact Finset.mem_singleton.mp h
      exact ⟨hx_eq, hy_eq⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hPrism13Inst := fun (a b₀ b₁ b₂ : Fin M.n)
      (ha : u a < c) (hb₀ : c < u b₀) (hb₁ : c < u b₁) (hb₂ : c < u b₂)
      (hb01 : b₀ < b₁) (hb12 : b₁ < b₂) =>
    hPrism3Count ({a, b₀} : Finset (Fin M.n)) {a, b₁} {a, b₂} {b₀} {b₁} {b₂}
      (fun h => (Fin.ne_of_lt hb01) ((hCutPairInj ha hb₀ ha hb₁).mp h).2)
      (fun h => (Fin.ne_of_lt (lt_trans hb01 hb12)) ((hCutPairInj ha hb₀ ha hb₂).mp h).2)
      (hCutPairNeSingle ha hb₀) (hCutPairNeSingle ha hb₀) (hCutPairNeSingle ha hb₀)
      (fun h => (Fin.ne_of_lt hb12) ((hCutPairInj ha hb₁ ha hb₂).mp h).2)
      (hCutPairNeSingle ha hb₁) (hCutPairNeSingle ha hb₁) (hCutPairNeSingle ha hb₁)
      (hCutPairNeSingle ha hb₂) (hCutPairNeSingle ha hb₂) (hCutPairNeSingle ha hb₂)
      (fun h => (Fin.ne_of_lt hb01) (Finset.singleton_injective h))
      (fun h => (Fin.ne_of_lt (lt_trans hb01 hb12)) (Finset.singleton_injective h))
      (fun h => (Fin.ne_of_lt hb12) (Finset.singleton_injective h))
  have hPrism22Inst := fun (a₀ a₁ b₀ b₁ : Fin M.n)
      (ha₀ : u a₀ < c) (ha₁ : u a₁ < c) (hb₀ : c < u b₀) (hb₁ : c < u b₁)
      (ha01 : a₀ < a₁) (hb01 : b₀ < b₁) =>
    hPrism3Count ({a₀, b₀} : Finset (Fin M.n)) {a₁, b₀} {b₀} {a₀, b₁} {a₁, b₁} {b₁}
      (fun h => (Fin.ne_of_lt ha01) ((hCutPairInj ha₀ hb₀ ha₁ hb₀).mp h).1)
      (hCutPairNeSingle ha₀ hb₀)
      (fun h => (Fin.ne_of_lt hb01) ((hCutPairInj ha₀ hb₀ ha₀ hb₁).mp h).2)
      (fun h => (Fin.ne_of_lt ha01) ((hCutPairInj ha₀ hb₀ ha₁ hb₁).mp h).1)
      (hCutPairNeSingle ha₀ hb₀)
      (hCutPairNeSingle ha₁ hb₀)
      (fun h => (Fin.ne_of_gt ha01) ((hCutPairInj ha₁ hb₀ ha₀ hb₁).mp h).1)
      (fun h => (Fin.ne_of_lt hb01) ((hCutPairInj ha₁ hb₀ ha₁ hb₁).mp h).2)
      (hCutPairNeSingle ha₁ hb₀)
      (Ne.symm (hCutPairNeSingle ha₀ hb₁))
      (Ne.symm (hCutPairNeSingle ha₁ hb₁))
      (fun h => (Fin.ne_of_lt hb01) (Finset.singleton_injective h))
      (fun h => (Fin.ne_of_lt ha01) ((hCutPairInj ha₀ hb₁ ha₁ hb₁).mp h).1)
      (hCutPairNeSingle ha₀ hb₁)
      (hCutPairNeSingle ha₁ hb₁)
  have hSuppCard2Iff : ∀ z : Fin (kstNumVerts M u c),
      kstIsCut M u c z = true ↔ (suppRaw z).card = 2 := by
    intro z
    cases hcut : kstIsCut M u c z
    · rcases hSupp_of_isCut_false z hcut with ⟨b, _, _, hs, _⟩
      rw [hs, Finset.card_singleton]; simp
    · rcases hSupp_of_isCut_true z hcut with ⟨a, b, ha, hb, _, _, hs, _⟩
      have hab : a ≠ b := fun h => by subst h; linarith
      rw [hs, Finset.card_pair hab]; simp

  
  obtain ⟨A_of, Bp_of, emitSupp, hEmitSuppDef, hAB_props, hEmitSuppEq⟩ :
      ∃ (A_of Bp_of : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (Fin M.n))
        (emitSupp : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (Finset (Finset (Fin M.n)))),
        (∀ t, emitSupp t = (kstEmitTets M u c t).map (fun τ => (zhTetFinset τ).image suppRaw)) ∧
        (∀ t ∈ M.tets,
          (A_of t).Pairwise (· < ·) ∧ (Bp_of t).Pairwise (· < ·) ∧
          (∀ v : Fin M.n, v ∈ A_of t ↔ v ∈ zhTetFinset t ∧ u v < c) ∧
          (∀ v : Fin M.n, v ∈ Bp_of t ↔ v ∈ zhTetFinset t ∧ c < u v) ∧
          (A_of t).toFinset ∪ (Bp_of t).toFinset = zhTetFinset t ∧
          (A_of t).length + (Bp_of t).length = 4) ∧
        (∀ t ∈ M.tets,
          ((∃ a₀ a₁ a₂ a₃, A_of t = [a₀, a₁, a₂, a₃] ∧ Bp_of t = [] ∧
              kstEmitTets M u c t = [] ∧ emitSupp t = []) ∨
           (∃ b₀ b₁ b₂ b₃, A_of t = [] ∧ Bp_of t = [b₀, b₁, b₂, b₃] ∧
              b₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
              (∃ z₀ z₁ z₂ z₃,
                kstOrigIdx M u c t.1 = some z₀ ∧ kstOrigIdx M u c t.2.1 = some z₁ ∧
                kstOrigIdx M u c t.2.2.1 = some z₂ ∧ kstOrigIdx M u c t.2.2.2 = some z₃ ∧
                kstEmitTets M u c t = [(z₀, z₁, z₂, z₃)]) ∧
              emitSupp t = [{{b₀}, {b₁}, {b₂}, {b₃}}]) ∨
           (∃ a₀ a₁ a₂ b, A_of t = [a₀, a₁, a₂] ∧ Bp_of t = [b] ∧
              a₀ < a₁ ∧ a₁ < a₂ ∧
              (∃ e₀ e₁ e₂ zb posPar,
                kstCutIdx M u c (a₀, b) = some e₀ ∧ kstCutIdx M u c (a₁, b) = some e₁ ∧
                kstCutIdx M u c (a₂, b) = some e₂ ∧ kstOrigIdx M u c b = some zb ∧
                posPar = decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                  kstInvCount4 a₀.val a₁.val a₂.val b.val % 2) ∧
                kstEmitTets M u c t = [kstOrientFix (e₀, e₁, e₂, zb) posPar]) ∧
              emitSupp t = [{{a₀, b}, {a₁, b}, {a₂, b}, {b}}]) ∨
           (∃ a b₀ b₁ b₂, A_of t = [a] ∧ Bp_of t = [b₀, b₁, b₂] ∧
              b₀ < b₁ ∧ b₁ < b₂ ∧
              (∃ B₀ B₁ B₂ T₀ T₁ T₂ posPar,
                kstCutIdx M u c (a, b₀) = some B₀ ∧ kstCutIdx M u c (a, b₁) = some B₁ ∧
                kstCutIdx M u c (a, b₂) = some B₂ ∧
                kstOrigIdx M u c b₀ = some T₀ ∧ kstOrigIdx M u c b₁ = some T₁ ∧
                kstOrigIdx M u c b₂ = some T₂ ∧
                posPar = decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                  kstInvCount4 a.val b₀.val b₁.val b₂.val % 2) ∧
                kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) ∧
              emitSupp t =
                [{{a, b₀}, {a, b₁}, {a, b₂}, {b₂}},
                 {{a, b₀}, {a, b₁}, {b₂}, {b₁}},
                 {{a, b₀}, {b₀}, {b₁}, {b₂}}]) ∨
           (∃ a₀ a₁ b₀ b₁, A_of t = [a₀, a₁] ∧ Bp_of t = [b₀, b₁] ∧
              a₀ < a₁ ∧ b₀ < b₁ ∧
              (∃ B₀ B₁ B₂ T₀ T₁ T₂ posPar,
                kstCutIdx M u c (a₀, b₀) = some B₀ ∧ kstCutIdx M u c (a₁, b₀) = some B₁ ∧
                kstOrigIdx M u c b₀ = some B₂ ∧
                kstCutIdx M u c (a₀, b₁) = some T₀ ∧ kstCutIdx M u c (a₁, b₁) = some T₁ ∧
                kstOrigIdx M u c b₁ = some T₂ ∧
                posPar = decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
                  kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2) ∧
                kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar) ∧
              emitSupp t =
                [{{a₀, b₀}, {a₁, b₀}, {b₀}, {b₁}},
                 {{a₀, b₀}, {a₁, b₀}, {b₁}, {a₁, b₁}},
                 {{a₀, b₀}, {a₀, b₁}, {a₁, b₁}, {b₁}}]))) := by
    let A_fn := fun (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) =>
      (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ u v < c) (Classical.propDecidable _))
    let Bp_fn := fun (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) =>
      (List.finRange M.n).filter
        (fun v => @decide (v ∈ zhTetFinset t ∧ c < u v) (Classical.propDecidable _))
    let em_fn := fun (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) =>
      (kstEmitTets M u c t).map (fun τ => (zhTetFinset τ).image suppRaw)
    have hAB : ∀ t ∈ M.tets,
        (A_fn t).Pairwise (· < ·) ∧ (Bp_fn t).Pairwise (· < ·) ∧
        (∀ v : Fin M.n, v ∈ A_fn t ↔ v ∈ zhTetFinset t ∧ u v < c) ∧
        (∀ v : Fin M.n, v ∈ Bp_fn t ↔ v ∈ zhTetFinset t ∧ c < u v) ∧
        (A_fn t).toFinset ∪ (Bp_fn t).toFinset = zhTetFinset t ∧
        (A_fn t).length + (Bp_fn t).length = 4 := by
      intro t ht
      have hApw : (A_fn t).Pairwise (· < ·) := (List.pairwise_lt_finRange M.n).filter _
      have hBpw : (Bp_fn t).Pairwise (· < ·) := (List.pairwise_lt_finRange M.n).filter _
      have hAnd : (A_fn t).Nodup := (List.nodup_finRange M.n).filter _
      have hBnd : (Bp_fn t).Nodup := (List.nodup_finRange M.n).filter _
      have hAmem : ∀ v : Fin M.n, v ∈ A_fn t ↔ v ∈ zhTetFinset t ∧ u v < c := by
        intro v; simp [A_fn, List.mem_filter, List.mem_finRange]
      have hBmem : ∀ v : Fin M.n, v ∈ Bp_fn t ↔ v ∈ zhTetFinset t ∧ c < u v := by
        intro v; simp [Bp_fn, List.mem_filter, List.mem_finRange]
      have hDisj : Disjoint (A_fn t).toFinset (Bp_fn t).toFinset := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        have h1 := ((hAmem v).mp (List.mem_toFinset.mp hvA)).2
        have h2 := ((hBmem v).mp (List.mem_toFinset.mp hvB)).2
        linarith
      have hUnion : (A_fn t).toFinset ∪ (Bp_fn t).toFinset = zhTetFinset t := by
        ext v
        simp only [Finset.mem_union, List.mem_toFinset, hAmem, hBmem]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        · intro hv
          rcases lt_or_gt_of_ne (hAv v) with hlt | hgt
          · exact Or.inl ⟨hv, hlt⟩
          · exact Or.inr ⟨hv, hgt⟩
      have hLen : (A_fn t).length + (Bp_fn t).length = 4 := by
        rw [← List.toFinset_card_of_nodup hAnd, ← List.toFinset_card_of_nodup hBnd,
            ← Finset.card_union_of_disjoint hDisj, hUnion, hCard4 t ht]
      exact ⟨hApw, hBpw, hAmem, hBmem, hUnion, hLen⟩
    refine ⟨A_fn, Bp_fn, em_fn, fun _ => rfl, hAB, ?_⟩
    intro t ht
    rcases hAB t ht with ⟨hApw, hBpw, hAmem, hBmem, hUnion, hLen⟩
    have hEmitUnfold : kstEmitTets M u c t =
        (let rawPar := kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2
         match A_fn t, Bp_fn t with
         | [], [_, _, _, _] =>
             match kstOrigIdx M u c t.1, kstOrigIdx M u c t.2.1,
                   kstOrigIdx M u c t.2.2.1, kstOrigIdx M u c t.2.2.2 with
             | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
             | _, _, _, _ => []
         | [a₀, a₁, a₂], [b] =>
             let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
             match kstCutIdx M u c (a₀, b), kstCutIdx M u c (a₁, b),
                   kstCutIdx M u c (a₂, b), kstOrigIdx M u c b with
             | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
             | _, _, _, _ => []
         | [a], [b₀, b₁, b₂] =>
             let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
             match kstCutIdx M u c (a, b₀), kstCutIdx M u c (a, b₁),
                   kstCutIdx M u c (a, b₂),
                   kstOrigIdx M u c b₀, kstOrigIdx M u c b₁, kstOrigIdx M u c b₂ with
             | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                 kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
             | _, _, _, _, _, _ => []
         | [a₀, a₁], [b₀, b₁] =>
             let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
             match kstCutIdx M u c (a₀, b₀), kstCutIdx M u c (a₁, b₀), kstOrigIdx M u c b₀,
                   kstCutIdx M u c (a₀, b₁), kstCutIdx M u c (a₁, b₁), kstOrigIdx M u c b₁ with
             | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
                 kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
             | _, _, _, _, _, _ => []
         | _, _ => []) := rfl
    rcases hListLenSum4 (A_fn t) (Bp_fn t) hLen with
      ⟨b₀, b₁, b₂, b₃, hA_eq, hB_eq⟩ |
      ⟨a₀, b₀, b₁, b₂, hA_eq, hB_eq⟩ |
      ⟨a₀, a₁, b₀, b₁, hA_eq, hB_eq⟩ |
      ⟨a₀, a₁, a₂, b₀, hA_eq, hB_eq⟩ |
      ⟨a₀, a₁, a₂, a₃, hA_eq, hB_eq⟩
    · rw [hB_eq] at hBpw
      rcases List.pairwise_cons.mp hBpw with ⟨hb₀_lt, hBpw1⟩
      rcases List.pairwise_cons.mp hBpw1 with ⟨hb₁_lt, hBpw2⟩
      rcases List.pairwise_cons.mp hBpw2 with ⟨hb₂_lt, _⟩
      have hb01 : b₀ < b₁ := hb₀_lt b₁ (by simp)
      have hb12 : b₁ < b₂ := hb₁_lt b₂ (by simp)
      have hb23 : b₂ < b₃ := hb₂_lt b₃ (by simp)
      have ht_all : ∀ v ∈ zhTetFinset t, c < u v := by
        intro v hv
        rw [← hUnion, hA_eq, List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hv
        exact ((hBmem v).mp hv).2
      rcases hOrigIdx_exists t.1 (ht_all t.1 (by simp [zhTetFinset])) with ⟨z₀, hz₀⟩
      rcases hOrigIdx_exists t.2.1 (ht_all t.2.1 (by simp [zhTetFinset])) with ⟨z₁, hz₁⟩
      rcases hOrigIdx_exists t.2.2.1 (ht_all t.2.2.1 (by simp [zhTetFinset])) with ⟨z₂, hz₂⟩
      rcases hOrigIdx_exists t.2.2.2 (ht_all t.2.2.2 (by simp [zhTetFinset])) with ⟨z₃, hz₃⟩
      have hEmit : kstEmitTets M u c t = [(z₀, z₁, z₂, z₃)] := by
        rw [hEmitUnfold, hA_eq, hB_eq]; dsimp only; rw [hz₀, hz₁, hz₂, hz₃]
      have hSetEq : zhTetFinset t = {b₀, b₁, b₂, b₃} := by
        rw [← hUnion, hA_eq, hB_eq]; simp
      have hImgEq : (zhTetFinset (z₀, z₁, z₂, z₃)).image suppRaw =
          {{b₀}, {b₁}, {b₂}, {b₃}} := by
        have h1 : (zhTetFinset (z₀, z₁, z₂, z₃)).image suppRaw =
            (zhTetFinset t).image (fun v => ({v} : Finset (Fin M.n))) := by
          simp [zhTetFinset, (hSupp_orig_idx _ _ hz₀).1, (hSupp_orig_idx _ _ hz₁).1,
            (hSupp_orig_idx _ _ hz₂).1, (hSupp_orig_idx _ _ hz₃).1]
        rw [h1, hSetEq]; simp
      right; left
      exact ⟨b₀, b₁, b₂, b₃, hA_eq, hB_eq, hb01, hb12, hb23,
        ⟨z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEmit⟩,
        by dsimp [em_fn]; rw [hEmit]; simp [hImgEq]⟩
    · rw [hB_eq] at hBpw
      rcases List.pairwise_cons.mp hBpw with ⟨hb₀_lt, hBpw1⟩
      rcases List.pairwise_cons.mp hBpw1 with ⟨hb₁_lt, _⟩
      have hb01 : b₀ < b₁ := hb₀_lt b₁ (by simp)
      have hb12 : b₁ < b₂ := hb₁_lt b₂ (by simp)
      have ha_m := (hAmem a₀).mp (by rw [hA_eq]; simp)
      have hb₀_m := (hBmem b₀).mp (by rw [hB_eq]; simp)
      have hb₁_m := (hBmem b₁).mp (by rw [hB_eq]; simp)
      have hb₂_m := (hBmem b₂).mp (by rw [hB_eq]; simp)
      rcases hCutIdx_exists t ht a₀ ha_m.1 b₀ hb₀_m.1 ha_m.2 hb₀_m.2 with ⟨B₀, hB₀⟩
      rcases hCutIdx_exists t ht a₀ ha_m.1 b₁ hb₁_m.1 ha_m.2 hb₁_m.2 with ⟨B₁, hB₁⟩
      rcases hCutIdx_exists t ht a₀ ha_m.1 b₂ hb₂_m.1 ha_m.2 hb₂_m.2 with ⟨B₂, hB₂⟩
      rcases hOrigIdx_exists b₀ hb₀_m.2 with ⟨T₀, hT₀⟩
      rcases hOrigIdx_exists b₁ hb₁_m.2 with ⟨T₁, hT₁⟩
      rcases hOrigIdx_exists b₂ hb₂_m.2 with ⟨T₂, hT₂⟩
      let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
      have hEmit : kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar := by
        rw [hEmitUnfold, hA_eq, hB_eq]; dsimp only; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
      right; right; right; left
      refine ⟨a₀, b₀, b₁, b₂, hA_eq, hB_eq, hb01, hb12,
        ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, rfl, hEmit⟩, ?_⟩
      dsimp [em_fn]; rw [hEmit, kstPrism3]
      simp only [List.map, hOrientFixFinset]
      simp only [zhTetFinset, Finset.image_insert, Finset.image_singleton,
        (hSupp_cut_idx _ _ hB₀).1, (hSupp_cut_idx _ _ hB₁).1, (hSupp_cut_idx _ _ hB₂).1,
        (hSupp_orig_idx _ _ hT₀).1, (hSupp_orig_idx _ _ hT₁).1, (hSupp_orig_idx _ _ hT₂).1]
    · rw [hA_eq] at hApw; rw [hB_eq] at hBpw
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hApw).1 a₁ (by simp)
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBpw).1 b₁ (by simp)
      have ha₀_m := (hAmem a₀).mp (by rw [hA_eq]; simp)
      have ha₁_m := (hAmem a₁).mp (by rw [hA_eq]; simp)
      have hb₀_m := (hBmem b₀).mp (by rw [hB_eq]; simp)
      have hb₁_m := (hBmem b₁).mp (by rw [hB_eq]; simp)
      rcases hCutIdx_exists t ht a₀ ha₀_m.1 b₀ hb₀_m.1 ha₀_m.2 hb₀_m.2 with ⟨B₀, hB₀⟩
      rcases hCutIdx_exists t ht a₁ ha₁_m.1 b₀ hb₀_m.1 ha₁_m.2 hb₀_m.2 with ⟨B₁, hB₁⟩
      rcases hOrigIdx_exists b₀ hb₀_m.2 with ⟨B₂, hB₂⟩
      rcases hCutIdx_exists t ht a₀ ha₀_m.1 b₁ hb₁_m.1 ha₀_m.2 hb₁_m.2 with ⟨T₀, hT₀⟩
      rcases hCutIdx_exists t ht a₁ ha₁_m.1 b₁ hb₁_m.1 ha₁_m.2 hb₁_m.2 with ⟨T₁, hT₁⟩
      rcases hOrigIdx_exists b₁ hb₁_m.2 with ⟨T₂, hT₂⟩
      let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      have hEmit : kstEmitTets M u c t = kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar := by
        rw [hEmitUnfold, hA_eq, hB_eq]; dsimp only; rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
      right; right; right; right
      refine ⟨a₀, a₁, b₀, b₁, hA_eq, hB_eq, ha01, hb01,
        ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, rfl, hEmit⟩, ?_⟩
      dsimp [em_fn]; rw [hEmit, kstPrism3]
      simp only [List.map, hOrientFixFinset]
      simp only [zhTetFinset, Finset.image_insert, Finset.image_singleton,
        (hSupp_cut_idx _ _ hB₀).1, (hSupp_cut_idx _ _ hB₁).1, (hSupp_orig_idx _ _ hB₂).1,
        (hSupp_cut_idx _ _ hT₀).1, (hSupp_cut_idx _ _ hT₁).1, (hSupp_orig_idx _ _ hT₂).1]
    · rw [hA_eq] at hApw
      rcases List.pairwise_cons.mp hApw with ⟨ha₀_lt, hApw1⟩
      rcases List.pairwise_cons.mp hApw1 with ⟨ha₁_lt, _⟩
      have ha01 : a₀ < a₁ := ha₀_lt a₁ (by simp)
      have ha12 : a₁ < a₂ := ha₁_lt a₂ (by simp)
      have ha₀_m := (hAmem a₀).mp (by rw [hA_eq]; simp)
      have ha₁_m := (hAmem a₁).mp (by rw [hA_eq]; simp)
      have ha₂_m := (hAmem a₂).mp (by rw [hA_eq]; simp)
      have hb_m := (hBmem b₀).mp (by rw [hB_eq]; simp)
      rcases hCutIdx_exists t ht a₀ ha₀_m.1 b₀ hb_m.1 ha₀_m.2 hb_m.2 with ⟨e₀, he₀⟩
      rcases hCutIdx_exists t ht a₁ ha₁_m.1 b₀ hb_m.1 ha₁_m.2 hb_m.2 with ⟨e₁, he₁⟩
      rcases hCutIdx_exists t ht a₂ ha₂_m.1 b₀ hb_m.1 ha₂_m.2 hb_m.2 with ⟨e₂, he₂⟩
      rcases hOrigIdx_exists b₀ hb_m.2 with ⟨zb, hzb⟩
      let posPar := decide (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2 =
        kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)
      have hEmit : kstEmitTets M u c t = [kstOrientFix (e₀, e₁, e₂, zb) posPar] := by
        rw [hEmitUnfold, hA_eq, hB_eq]; dsimp only; rw [he₀, he₁, he₂, hzb]
      right; right; left
      refine ⟨a₀, a₁, a₂, b₀, hA_eq, hB_eq, ha01, ha12,
        ⟨e₀, e₁, e₂, zb, posPar, he₀, he₁, he₂, hzb, rfl, hEmit⟩, ?_⟩
      dsimp [em_fn]; rw [hEmit]
      simp only [List.map, hOrientFixFinset]
      simp only [zhTetFinset, Finset.image_insert, Finset.image_singleton,
        (hSupp_cut_idx _ _ he₀).1, (hSupp_cut_idx _ _ he₁).1,
        (hSupp_cut_idx _ _ he₂).1, (hSupp_orig_idx _ _ hzb).1]
    · have hEmit : kstEmitTets M u c t = [] := by
        rw [hEmitUnfold, hA_eq, hB_eq]
      left
      exact ⟨a₀, a₁, a₂, a₃, hA_eq, hB_eq, hEmit, by dsimp [em_fn]; rw [hEmit]; rfl⟩

  have hEmitSuppCardAndUnion : ∀ t ∈ M.tets, ∀ S ∈ emitSupp t,
      S.card = 4 ∧ S.biUnion id = zhTetFinset t := by
    intro t ht S hS
    rcases hAB_props t ht with ⟨_, _, hAmem, hBmem, hUnion, _⟩
    rcases hEmitSuppEq t ht with
      ⟨_, _, _, _, _, _, _, hEm⟩ |
      ⟨b₀, b₁, b₂, b₃, hA, hB, hb01, hb12, hb23, _, hEm⟩ |
      ⟨a₀, a₁, a₂, b, hA, hB, ha01, ha12, _, hEm⟩ |
      ⟨a, b₀, b₁, b₂, hA, hB, hb01, hb12, _, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01, _, hEm⟩
    · rw [hEm] at hS; cases hS
    · rw [hEm, List.mem_singleton] at hS; subst hS
      have hSetEq : zhTetFinset t = {b₀, b₁, b₂, b₃} := by
        rw [← hUnion, hA, hB]; simp
      refine ⟨(hCard4Iff _ _ _ _).mpr ?_, by rw [hSetEq, hBiU_04]⟩
      simp [Fin.ne_of_lt hb01, Fin.ne_of_lt hb12, Fin.ne_of_lt hb23,
        Fin.ne_of_lt (lt_trans hb01 hb12), Fin.ne_of_lt (lt_trans hb12 hb23),
        Fin.ne_of_lt (lt_trans (lt_trans hb01 hb12) hb23)]
    · rw [hEm, List.mem_singleton] at hS; subst hS
      have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have ha₂ := ((hAmem a₂).mp (by rw [hA]; simp)).2
      have hb := ((hBmem b).mp (by rw [hB]; simp)).2
      have hSetEq : zhTetFinset t = {a₀, a₁, a₂, b} := by
        rw [← hUnion, hA, hB]; simp
      refine ⟨(hCard4Iff _ _ _ _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hSetEq, (hBiU_31 a₀ a₁ a₂ b).1]⟩
      · exact fun h => (Fin.ne_of_lt ha01) ((hCutPairInj ha₀ hb ha₁ hb).mp h).1
      · exact fun h => (Fin.ne_of_lt (lt_trans ha01 ha12)) ((hCutPairInj ha₀ hb ha₂ hb).mp h).1
      · exact hCutPairNeSingle ha₀ hb
      · exact fun h => (Fin.ne_of_lt ha12) ((hCutPairInj ha₁ hb ha₂ hb).mp h).1
      · exact hCutPairNeSingle ha₁ hb
      · exact hCutPairNeSingle ha₂ hb
    · rw [hEm] at hS
      have ha := ((hAmem a).mp (by rw [hA]; simp)).2
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
      have hSetEq : zhTetFinset t = {a, b₀, b₁, b₂} := by
        rw [← hUnion, hA, hB]; simpa using hUnion13 a b₀ b₁ b₂
      refine ⟨(hPrism13Inst a b₀ b₁ b₂ ha hb₀ hb₁ hb₂ hb01 hb12).1 S hS, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hBiU_13 a b₀ b₁ b₂ with ⟨hu0, hu1, hu2, _⟩
      rcases hS with rfl | rfl | rfl
      · rw [hSetEq, hu0]
      · rw [hSetEq, hu1]
      · rw [hSetEq, hu2]
    · rw [hEm] at hS
      have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      have hSetEq : zhTetFinset t = {a₀, a₁, b₀, b₁} := by
        rw [← hUnion, hA, hB]; simpa using hUnion22 a₀ a₁ b₀ b₁
      refine ⟨(hPrism22Inst a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ ha01 hb01).1 S hS, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hBiU_22 a₀ a₁ b₀ b₁ with ⟨hu0, hu1, hu2, _⟩
      rcases hS with rfl | rfl | rfl
      · rw [hSetEq, hu0]
      · rw [hSetEq, hu1]
      · rw [hSetEq, hu2]

  
  obtain ⟨IsExtShape, hExtShapeDef, hExtShapeLocal⟩ :
      ∃ IsExtShape : Finset (Finset (Fin M.n)) → Finset (Fin M.n) → Prop,
        (∀ F U, IsExtShape F U ↔
          (∃ y₀ y₁ y₂, y₀ < y₁ ∧ y₁ < y₂ ∧ c < u y₀ ∧ c < u y₁ ∧ c < u y₂ ∧
            F = {{y₀}, {y₁}, {y₂}} ∧ U = {y₀, y₁, y₂}) ∨
          (∃ x₀ x₁ y₀, x₀ < x₁ ∧ u x₀ < c ∧ u x₁ < c ∧ c < u y₀ ∧
            F = {{x₀, y₀}, {x₁, y₀}, {y₀}} ∧ U = {x₀, x₁, y₀}) ∨
          (∃ x₀ y₀ y₁, y₀ < y₁ ∧ u x₀ < c ∧ c < u y₀ ∧ c < u y₁ ∧
            (F = {{x₀, y₀}, {y₀}, {y₁}} ∨ F = {{x₀, y₀}, {x₀, y₁}, {y₁}}) ∧
            U = {x₀, y₀, y₁})) ∧
        (∀ (F : Finset (Finset (Fin M.n))) (U : Finset (Fin M.n)),
          IsExtShape F U →
          U.card = 3 ∧ F.biUnion id = U ∧ (∃ b ∈ U, c < u b) ∧
          ∀ t ∈ M.tets,
            ((emitSupp t).filter (fun S => decide (F ⊆ S))).length =
              if decide (U ⊆ zhTetFinset t) then 1 else 0) := by
    let Sh_fn : Finset (Finset (Fin M.n)) → Finset (Fin M.n) → Prop := fun F U =>
      (∃ y₀ y₁ y₂, y₀ < y₁ ∧ y₁ < y₂ ∧ c < u y₀ ∧ c < u y₁ ∧ c < u y₂ ∧
        F = {{y₀}, {y₁}, {y₂}} ∧ U = {y₀, y₁, y₂}) ∨
      (∃ x₀ x₁ y₀, x₀ < x₁ ∧ u x₀ < c ∧ u x₁ < c ∧ c < u y₀ ∧
        F = {{x₀, y₀}, {x₁, y₀}, {y₀}} ∧ U = {x₀, x₁, y₀}) ∨
      (∃ x₀ y₀ y₁, y₀ < y₁ ∧ u x₀ < c ∧ c < u y₀ ∧ c < u y₁ ∧
        (F = {{x₀, y₀}, {y₀}, {y₁}} ∨ F = {{x₀, y₀}, {x₀, y₁}, {y₁}}) ∧
        U = {x₀, y₀, y₁})
    refine ⟨Sh_fn, fun _ _ => Iff.rfl, ?_⟩
    intro F U hShape
    have hCard_and_U : U.card = 3 ∧ F.biUnion id = U ∧ (∃ b ∈ U, c < u b) := by
      rcases hShape with
        ⟨y₀, y₁, y₂, h01, h12, hy₀, _, _, rfl, rfl⟩ |
        ⟨x₀, x₁, y₀, h01, hx₀, _, hy₀, rfl, rfl⟩ |
        ⟨x₀, y₀, y₁, h01, hx₀, hy₀, _, hFor, rfl⟩
      · refine ⟨(hCard3Iff _ _ _).mpr ⟨Fin.ne_of_lt h01, Fin.ne_of_lt (lt_trans h01 h12),
            Fin.ne_of_lt h12⟩, hBiU_03 y₀ y₁ y₂, ⟨y₀, by simp, hy₀⟩⟩
      · refine ⟨(hCard3Iff _ _ _).mpr ⟨Fin.ne_of_lt h01,
            fun h => by subst h; linarith, fun h => by subst h; linarith⟩,
            hBiU_21 x₀ x₁ y₀, ⟨y₀, by simp, hy₀⟩⟩
      · refine ⟨(hCard3Iff _ _ _).mpr ⟨fun h => by subst h; linarith,
            fun h => by subst h; linarith, Fin.ne_of_lt h01⟩, ?_, ⟨y₀, by simp, hy₀⟩⟩
        rcases hFor with rfl | rfl
        · exact hBiU_12_lo x₀ y₀ y₁
        · exact hBiU_12_hi x₀ y₀ y₁
    refine ⟨hCard_and_U.1, hCard_and_U.2.1, hCard_and_U.2.2, ?_⟩
    intro t ht
    by_cases hUsub : U ⊆ zhTetFinset t
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h (decide_eq_true hUsub)))]
      rcases hAB_props t ht with ⟨_, _, hAmem, hBmem, _, _⟩
      rcases hEmitSuppEq t ht with
        ⟨_, _, _, _, _, hB, _, _⟩ |
        ⟨b₀, b₁, b₂, b₃, hA, hB, hb01, hb12, hb23, _, hEm⟩ |
        ⟨a₀, a₁, a₂, b, hA, hB, ha01, ha12, _, hEm⟩ |
        ⟨a, b₀, b₁, b₂, hA, hB, hb01, hb12, _, hEm⟩ |
        ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01, _, hEm⟩
      · exfalso
        rcases hCard_and_U.2.2 with ⟨b, hbU, hb_gt⟩
        have hbB : b ∈ Bp_of t := (hBmem b).mpr ⟨hUsub hbU, hb_gt⟩
        rw [hB] at hbB; cases hbB
      · rcases hShape with
          ⟨y₀, y₁, y₂, _, _, hy₀, hy₁, hy₂, rfl, rfl⟩ |
          ⟨x₀, _, _, _, hx₀, _, _, _, rfl⟩ |
          ⟨x₀, _, _, _, hx₀, _, _, _, rfl⟩
        · have hy₀_in : y₀ ∈ ([b₀, b₁, b₂, b₃] : List (Fin M.n)) :=
            hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩
          have hy₁_in : y₁ ∈ ([b₀, b₁, b₂, b₃] : List (Fin M.n)) :=
            hB ▸ (hBmem y₁).mpr ⟨hUsub (by simp), hy₁⟩
          have hy₂_in : y₂ ∈ ([b₀, b₁, b₂, b₃] : List (Fin M.n)) :=
            hB ▸ (hBmem y₂).mpr ⟨hUsub (by simp), hy₂⟩
          rw [hEm]
          have hSub_ok : ({{y₀}, {y₁}, {y₂}} : Finset (Finset (Fin M.n))) ⊆
              {{b₀}, {b₁}, {b₂}, {b₃}} := by
            rw [hSub3Iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy₀_in hy₁_in hy₂_in
            refine ⟨?_, ?_, ?_⟩
            · rcases hy₀_in with rfl | rfl | rfl | rfl <;> simp
            · rcases hy₁_in with rfl | rfl | rfl | rfl <;> simp
            · rcases hy₂_in with rfl | rfl | rfl | rfl <;> simp
          simp [List.filter, hSub_ok]
        · exfalso
          have hxA : x₀ ∈ A_of t := (hAmem x₀).mpr ⟨hUsub (by simp), hx₀⟩
          rw [hA] at hxA; cases hxA
        · exfalso
          have hxA : x₀ ∈ A_of t := (hAmem x₀).mpr ⟨hUsub (by simp), hx₀⟩
          rw [hA] at hxA; cases hxA
      · rcases hShape with
          ⟨y₀, y₁, _, h01, _, hy₀, hy₁, _, _, rfl⟩ |
          ⟨x₀, x₁, y₀, _, hx₀, hx₁, hy₀, rfl, rfl⟩ |
          ⟨_, y₀, y₁, h01, _, hy₀, hy₁, _, rfl⟩
        · exfalso
          have h0 : y₀ = b := by
            have := hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩; simpa using this
          have h1 : y₁ = b := by
            have := hB ▸ (hBmem y₁).mpr ⟨hUsub (by simp), hy₁⟩; simpa using this
          rw [h0, h1] at h01; exact lt_irrefl b h01
        · have hy_eq : y₀ = b := by
            have := hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩; simpa using this
          subst hy_eq
          have hx₀_in : x₀ ∈ ([a₀, a₁, a₂] : List (Fin M.n)) :=
            hA ▸ (hAmem x₀).mpr ⟨hUsub (by simp), hx₀⟩
          have hx₁_in : x₁ ∈ ([a₀, a₁, a₂] : List (Fin M.n)) :=
            hA ▸ (hAmem x₁).mpr ⟨hUsub (by simp), hx₁⟩
          rw [hEm]
          have hSub_ok : ({{x₀, y₀}, {x₁, y₀}, {y₀}} : Finset (Finset (Fin M.n))) ⊆
              {{a₀, y₀}, {a₁, y₀}, {a₂, y₀}, {y₀}} := by
            rw [hSub3Iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₀_in hx₁_in
            refine ⟨?_, ?_, by simp⟩
            · rcases hx₀_in with rfl | rfl | rfl <;> simp
            · rcases hx₁_in with rfl | rfl | rfl <;> simp
          simp [List.filter, hSub_ok]
        · exfalso
          have h0 : y₀ = b := by
            have := hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩; simpa using this
          have h1 : y₁ = b := by
            have := hB ▸ (hBmem y₁).mpr ⟨hUsub (by simp), hy₁⟩; simpa using this
          rw [h0, h1] at h01; exact lt_irrefl b h01
      · have ha := ((hAmem a).mp (by rw [hA]; simp)).2
        have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
        have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
        have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
        have hP1 := (hPrism13Inst a b₀ b₁ b₂ ha hb₀ hb₁ hb₂ hb01 hb12).2.2.1
        rw [hEm]
        rcases hShape with
          ⟨y₀, y₁, y₂, h01, h12, hy₀, hy₁, hy₂, rfl, rfl⟩ |
          ⟨x₀, x₁, _, h01, hx₀, hx₁, _, _, rfl⟩ |
          ⟨x₀, y₀, y₁, h01, hx₀, hy₀, hy₁, hFor, rfl⟩
        · have hy_sub : ({y₀, y₁, y₂} : Finset (Fin M.n)) ⊆ {b₀, b₁, b₂} := by
            intro v hv
            have hvB : v ∈ ([b₀, b₁, b₂] : List (Fin M.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with h | h | h <;> rw [h]
              · exact hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩
              · exact hB ▸ (hBmem y₁).mpr ⟨hUsub (by simp), hy₁⟩
              · exact hB ▸ (hBmem y₂).mpr ⟨hUsub (by simp), hy₂⟩
            simpa using hvB
          have hy_eq : ({y₀, y₁, y₂} : Finset (Fin M.n)) = {b₀, b₁, b₂} :=
            Finset.eq_of_subset_of_card_le hy_sub
              (by rw [(hCard3Iff b₀ b₁ b₂).mpr ⟨Fin.ne_of_lt hb01,
                    Fin.ne_of_lt (lt_trans hb01 hb12), Fin.ne_of_lt hb12⟩,
                  (hCard3Iff y₀ y₁ y₂).mpr ⟨Fin.ne_of_lt h01,
                    Fin.ne_of_lt (lt_trans h01 h12), Fin.ne_of_lt h12⟩])
          have hF_eq : ({{y₀}, {y₁}, {y₂}} : Finset (Finset (Fin M.n))) = {{b₀}, {b₁}, {b₂}} := by
            have : ({{y₀}, {y₁}, {y₂}} : Finset (Finset (Fin M.n))) =
                ({y₀, y₁, y₂} : Finset (Fin M.n)).image (fun v => {v}) := by simp
            rw [this, hy_eq]; simp
          rw [hF_eq]; exact hP1 _ (by simp)
        · exfalso
          have h0 : x₀ = a := by
            have := hA ▸ (hAmem x₀).mpr ⟨hUsub (by simp), hx₀⟩; simpa using this
          have h1 : x₁ = a := by
            have := hA ▸ (hAmem x₁).mpr ⟨hUsub (by simp), hx₁⟩; simpa using this
          rw [h0, h1] at h01; exact lt_irrefl a h01
        · have hx_eq : x₀ = a := by
            have := hA ▸ (hAmem x₀).mpr ⟨hUsub (by simp), hx₀⟩; simpa using this
          subst hx_eq
          have hy₀_in : y₀ ∈ ([b₀, b₁, b₂] : List (Fin M.n)) :=
            hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩
          have hy₁_in : y₁ ∈ ([b₀, b₁, b₂] : List (Fin M.n)) :=
            hB ▸ (hBmem y₁).mpr ⟨hUsub (by simp), hy₁⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy₀_in hy₁_in
          have hPair : (y₀ = b₀ ∧ y₁ = b₁) ∨ (y₀ = b₀ ∧ y₁ = b₂) ∨ (y₀ = b₁ ∧ y₁ = b₂) := by
            rcases hy₀_in with rfl | rfl | rfl <;> rcases hy₁_in with rfl | rfl | rfl
            · exact False.elim (lt_irrefl _ h01)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact False.elim (lt_asymm h01 hb01)
            · exact False.elim (lt_irrefl _ h01)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact False.elim (lt_asymm h01 (lt_trans hb01 hb12))
            · exact False.elim (lt_asymm h01 hb12)
            · exact False.elim (lt_irrefl _ h01)
          rcases hFor with rfl | rfl
          · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hP1 _ (by simp)
            · exact hP1 _ (by simp)
            · have hEqF : ({{x₀, y₀}, {y₀}, {y₁}} : Finset (Finset (Fin M.n))) =
                  {{x₀, y₀}, {y₁}, {y₀}} := by
                ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
                       fun h => by rcases h with h | h | h <;> simp [h]⟩
              rw [hEqF]; exact hP1 _ (by simp)
          · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hP1 _ (by simp)
            · exact hP1 _ (by simp)
            · exact hP1 _ (by simp)
      · have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
        have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
        have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
        have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
        have hP1 := (hPrism22Inst a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ ha01 hb01).2.2.1
        rw [hEm]
        rcases hShape with
          ⟨y₀, y₁, y₂, h01, h12, hy₀, hy₁, hy₂, _, rfl⟩ |
          ⟨x₀, x₁, y₀, h01, hx₀, hx₁, hy₀, rfl, rfl⟩ |
          ⟨x₀, y₀, y₁, h01, hx₀, hy₀, hy₁, hFor, rfl⟩
        · exfalso
          have hy_sub : ({y₀, y₁, y₂} : Finset (Fin M.n)) ⊆ {b₀, b₁} := by
            intro v hv
            have hvB : v ∈ ([b₀, b₁] : List (Fin M.n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with h | h | h <;> rw [h]
              · exact hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩
              · exact hB ▸ (hBmem y₁).mpr ⟨hUsub (by simp), hy₁⟩
              · exact hB ▸ (hBmem y₂).mpr ⟨hUsub (by simp), hy₂⟩
            simpa using hvB
          have hle := Finset.card_le_card hy_sub
          rw [(hCard3Iff y₀ y₁ y₂).mpr ⟨Fin.ne_of_lt h01,
              Fin.ne_of_lt (lt_trans h01 h12), Fin.ne_of_lt h12⟩] at hle
          linarith [hCard2Le b₀ b₁]
        · have hx₀_in : x₀ ∈ ([a₀, a₁] : List (Fin M.n)) :=
            hA ▸ (hAmem x₀).mpr ⟨hUsub (by simp), hx₀⟩
          have hx₁_in : x₁ ∈ ([a₀, a₁] : List (Fin M.n)) :=
            hA ▸ (hAmem x₁).mpr ⟨hUsub (by simp), hx₁⟩
          have hy₀_in : y₀ ∈ ([b₀, b₁] : List (Fin M.n)) :=
            hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₀_in hx₁_in hy₀_in
          have hx_eq : x₀ = a₀ ∧ x₁ = a₁ := by
            rcases hx₀_in with rfl | rfl <;> rcases hx₁_in with rfl | rfl
            · exact False.elim (lt_irrefl _ h01)
            · exact ⟨rfl, rfl⟩
            · exact False.elim (lt_asymm h01 ha01)
            · exact False.elim (lt_irrefl _ h01)
          rcases hx_eq with ⟨rfl, rfl⟩
          rcases hy₀_in with rfl | rfl
          · exact hP1 _ (by simp)
          · exact hP1 _ (by simp)
        · have hx₀_in : x₀ ∈ ([a₀, a₁] : List (Fin M.n)) :=
            hA ▸ (hAmem x₀).mpr ⟨hUsub (by simp), hx₀⟩
          have hy₀_in : y₀ ∈ ([b₀, b₁] : List (Fin M.n)) :=
            hB ▸ (hBmem y₀).mpr ⟨hUsub (by simp), hy₀⟩
          have hy₁_in : y₁ ∈ ([b₀, b₁] : List (Fin M.n)) :=
            hB ▸ (hBmem y₁).mpr ⟨hUsub (by simp), hy₁⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₀_in hy₀_in hy₁_in
          have hy_eq : y₀ = b₀ ∧ y₁ = b₁ := by
            rcases hy₀_in with rfl | rfl <;> rcases hy₁_in with rfl | rfl
            · exact False.elim (lt_irrefl _ h01)
            · exact ⟨rfl, rfl⟩
            · exact False.elim (lt_asymm h01 hb01)
            · exact False.elim (lt_irrefl _ h01)
          rcases hy_eq with ⟨rfl, rfl⟩
          rcases hFor with rfl | rfl <;> rcases hx₀_in with rfl | rfl
          · exact hP1 _ (by simp)
          · exact hP1 _ (by simp)
          · exact hP1 _ (by simp)
          · have hEqF : ({{x₀, y₀}, {x₀, y₁}, {y₁}} : Finset (Finset (Fin M.n))) =
                {{x₀, y₀}, {y₁}, {x₀, y₁}} := by
              ext s; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
                     fun h => by rcases h with h | h | h <;> simp [h]⟩
            rw [hEqF]; exact hP1 _ (by simp)
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hUsub (of_decide_eq_true h)))]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro S hS hFSub
      have hFsub' : F ⊆ S := of_decide_eq_true hFSub
      have hSub_t : U ⊆ zhTetFinset t := by
        rw [← hCard_and_U.2.1, ← (hEmitSuppCardAndUnion t ht S hS).2]
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨s, hsF, hvs⟩
        exact Finset.mem_biUnion.mpr ⟨s, hFsub' hsF, hvs⟩
      exact hUsub hSub_t

  
  have hMaster3Regime : ∀ (t₀ : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t₀ ∈ M.tets →
      ∀ (f : Finset (Fin (kstNumVerts M u c))), f.card = 3 →
      (∃ τ₀ ∈ kstEmitTets M u c t₀, f ⊆ zhTetFinset τ₀) →
      ((∀ z ∈ f, kstIsCut M u c z = true) ∧
        (f.image suppRaw).biUnion id = zhTetFinset t₀ ∧
        ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length = 1) ∨
      ((∃ z ∈ f, kstIsCut M u c z = false) ∧
        (f.image suppRaw).biUnion id = zhTetFinset t₀ ∧
        ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length = 2) ∨
      ((∃ z ∈ f, kstIsCut M u c z = false) ∧
        ∃ U : Finset (Fin M.n), IsExtShape (f.image suppRaw) U ∧ U ⊆ zhTetFinset t₀ ∧
          ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length =
            (M.tets.filter (fun t => decide (U ⊆ zhTetFinset t))).length) := by
    intro t₀ ht₀ f hf3 ⟨τ₀, hτ₀, hf_sub⟩
    obtain ⟨F, hF_def⟩ : ∃ F : Finset (Finset (Fin M.n)), F = f.image suppRaw := ⟨_, rfl⟩
    rw [← hF_def]
    have hF3 : F.card = 3 := by
      rw [hF_def, Finset.card_image_of_injective _ hSupp_inj]; exact hf3
    have hS₀_ex : ∃ S₀ ∈ emitSupp t₀, F ⊆ S₀ :=
      ⟨(zhTetFinset τ₀).image suppRaw,
        by rw [hEmitSuppDef]; exact List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩,
        by rw [hF_def]; exact Finset.image_subset_image hf_sub⟩
    have hGlobalSum : ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length =
        (M.tets.map (fun t => ((emitSupp t).filter (fun S => decide (F ⊆ S))).length)).sum := by
      dsimp [kstCutMan]
      rw [List.filter_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left (fun t _ => ?_)
      rw [hEmitSuppDef]
      exact hFilterMapLen (kstEmitTets M u c t) (fun τ => (zhTetFinset τ).image suppRaw) _ _
        (fun τ _ => by rw [hF_def]; simp [Finset.image_subset_image_iff hSupp_inj])
    have hSingleTetCount : F.biUnion id = zhTetFinset t₀ →
        ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length =
          ((emitSupp t₀).filter (fun S => decide (F ⊆ S))).length := by
      intro hU4
      rw [hGlobalSum]
      refine hListSumSingle M.tets (List.Nodup.of_map zhTetFinset hNodup) t₀ ht₀ _ ?_
      intro t ht hne
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro S hS hFSub
      have hFsub' : F ⊆ S := of_decide_eq_true hFSub
      have hSub_t : zhTetFinset t₀ ⊆ zhTetFinset t := by
        rw [← hU4, ← (hEmitSuppCardAndUnion t ht S hS).2]
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨s, hsF, hvs⟩
        exact Finset.mem_biUnion.mpr ⟨s, hFsub' hsF, hvs⟩
      have hEq_set : zhTetFinset t₀ = zhTetFinset t :=
        Finset.eq_of_subset_of_card_le hSub_t (by rw [hCard4 t ht, hCard4 t₀ ht₀])
      exact hne (List.inj_on_of_nodup_map hNodup ht ht₀ hEq_set.symm)
    have hFinishExt : ∀ U : Finset (Fin M.n), IsExtShape F U →
        (∃ z ∈ f, kstIsCut M u c z = false) ∧
        ∃ U' : Finset (Fin M.n), IsExtShape F U' ∧ U' ⊆ zhTetFinset t₀ ∧
          ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length =
            (M.tets.filter (fun t => decide (U' ⊆ zhTetFinset t))).length := by
      intro U hSh
      rcases hExtShapeLocal F U hSh with ⟨_, hFU, _, hLoc⟩
      have hHasOrig : ∃ z ∈ f, kstIsCut M u c z = false := by
        have hEx1 : ∃ s ∈ F, s.card = 1 := by
          rcases (hExtShapeDef F U).mp hSh with
            ⟨y₀, _, _, _, _, _, _, _, hFEq, _⟩ |
            ⟨_, _, y₀, _, _, _, _, hFEq, _⟩ |
            ⟨_, y₀, y₁, _, _, _, _, hFor, _⟩
          · exact ⟨{y₀}, by rw [hFEq]; simp, Finset.card_singleton y₀⟩
          · exact ⟨{y₀}, by rw [hFEq]; simp, Finset.card_singleton y₀⟩
          · rcases hFor with hFEq | hFEq
            · exact ⟨{y₀}, by rw [hFEq]; simp, Finset.card_singleton y₀⟩
            · exact ⟨{y₁}, by rw [hFEq]; simp, Finset.card_singleton y₁⟩
        rcases hEx1 with ⟨s, hsF, hs1⟩
        rw [hF_def] at hsF
        rcases Finset.mem_image.mp hsF with ⟨z, hzf, rfl⟩
        refine ⟨z, hzf, ?_⟩
        cases hc_z : kstIsCut M u c z
        · rfl
        · exfalso; have := (hSuppCard2Iff z).mp hc_z; omega
      have hUSub0 : U ⊆ zhTetFinset t₀ := by
        rcases hS₀_ex with ⟨S₀, hS₀, hFS₀⟩
        rw [← hFU, ← (hEmitSuppCardAndUnion t₀ ht₀ S₀ hS₀).2]
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨s, hsF, hvs⟩
        exact Finset.mem_biUnion.mpr ⟨s, hFS₀ hsF, hvs⟩
      refine ⟨hHasOrig, U, hSh, hUSub0, ?_⟩
      rw [hGlobalSum]
      have hMapEq : M.tets.map (fun t => ((emitSupp t).filter (fun S => decide (F ⊆ S))).length) =
          M.tets.map (fun t => if decide (U ⊆ zhTetFinset t) then 1 else 0) :=
        List.map_congr_left (fun t ht => hLoc t ht)
      rw [hMapEq, hListSumInd]
    have hAllCutOfPairs : (∀ s ∈ F, s.card = 2) → ∀ z ∈ f, kstIsCut M u c z = true := by
      intro h2 z hzf
      exact (hSuppCard2Iff z).mpr (h2 (suppRaw z) (by rw [hF_def]; exact Finset.mem_image_of_mem _ hzf))
    have hHasOrigOfSingle : (∃ v, ({v} : Finset (Fin M.n)) ∈ F) →
        ∃ z ∈ f, kstIsCut M u c z = false := by
      rintro ⟨v, hvF⟩
      rw [hF_def] at hvF
      rcases Finset.mem_image.mp hvF with ⟨z, hzf, hzEq⟩
      refine ⟨z, hzf, ?_⟩
      cases hc_z : kstIsCut M u c z
      · rfl
      · exfalso
        have h2 := (hSuppCard2Iff z).mp hc_z
        rw [hzEq, Finset.card_singleton] at h2; omega
    rcases hAB_props t₀ ht₀ with ⟨_, _, hAmem, hBmem, hUnion, _⟩
    rcases hS₀_ex with ⟨S₀, hS₀, hFS₀⟩
    have hS₀_card := (hEmitSuppCardAndUnion t₀ ht₀ S₀ hS₀).1
    rcases hEmitSuppEq t₀ ht₀ with
      ⟨_, _, _, _, _, _, _, hEm⟩ |
      ⟨b₀, b₁, b₂, b₃, hA, hB, hb01, hb12, hb23, _, hEm⟩ |
      ⟨a₀, a₁, a₂, b, hA, hB, ha01, ha12, _, hEm⟩ |
      ⟨a, b₀, b₁, b₂, hA, hB, hb01, hb12, _, hEm⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01, _, hEm⟩
    · rw [hEm] at hS₀; cases hS₀
    · rw [hEm, List.mem_singleton] at hS₀; subst hS₀
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
      have hb₃ := ((hBmem b₃).mp (by rw [hB]; simp)).2
      rcases @hSub3OfCard4 (Finset (Fin M.n)) _ {b₀} {b₁} {b₂} {b₃} F hS₀_card hF3 hFS₀ with
        hFEq | hFEq | hFEq | hFEq
      · right; right; exact hFinishExt {b₁, b₂, b₃}
          ((hExtShapeDef _ _).mpr (Or.inl ⟨b₁, b₂, b₃, hb12, hb23, hb₁, hb₂, hb₃, hFEq, rfl⟩))
      · right; right; exact hFinishExt {b₀, b₂, b₃}
          ((hExtShapeDef _ _).mpr
            (Or.inl ⟨b₀, b₂, b₃, lt_trans hb01 hb12, hb23, hb₀, hb₂, hb₃, hFEq, rfl⟩))
      · right; right; exact hFinishExt {b₀, b₁, b₃}
          ((hExtShapeDef _ _).mpr
            (Or.inl ⟨b₀, b₁, b₃, hb01, lt_trans hb12 hb23, hb₀, hb₁, hb₃, hFEq, rfl⟩))
      · right; right; exact hFinishExt {b₀, b₁, b₂}
          ((hExtShapeDef _ _).mpr (Or.inl ⟨b₀, b₁, b₂, hb01, hb12, hb₀, hb₁, hb₂, hFEq, rfl⟩))
    · rw [hEm, List.mem_singleton] at hS₀; subst hS₀
      have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have ha₂ := ((hAmem a₂).mp (by rw [hA]; simp)).2
      have hb := ((hBmem b).mp (by rw [hB]; simp)).2
      have hSetEq : zhTetFinset t₀ = {a₀, a₁, a₂, b} := by
        rw [← hUnion, hA, hB]; simp
      rcases @hSub3OfCard4 (Finset (Fin M.n)) _ {a₀, b} {a₁, b} {a₂, b} {b} F hS₀_card hF3 hFS₀ with
        hFEq | hFEq | hFEq | hFEq
      · right; right; exact hFinishExt {a₁, a₂, b}
          ((hExtShapeDef _ _).mpr (Or.inr (Or.inl ⟨a₁, a₂, b, ha12, ha₁, ha₂, hb, hFEq, rfl⟩)))
      · right; right; exact hFinishExt {a₀, a₂, b}
          ((hExtShapeDef _ _).mpr
            (Or.inr (Or.inl ⟨a₀, a₂, b, lt_trans ha01 ha12, ha₀, ha₂, hb, hFEq, rfl⟩)))
      · right; right; exact hFinishExt {a₀, a₁, b}
          ((hExtShapeDef _ _).mpr (Or.inr (Or.inl ⟨a₀, a₁, b, ha01, ha₀, ha₁, hb, hFEq, rfl⟩)))
      · left
        have hU4 : F.biUnion id = zhTetFinset t₀ := by
          rw [hFEq, hSetEq, (hBiU_31 a₀ a₁ a₂ b).2]
        refine ⟨hAllCutOfPairs ?_, hU4, ?_⟩
        · intro s hs
          rw [hFEq] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
        · rw [hSingleTetCount hU4, hEm, hFEq]
          have hSub_ok := hSubTet012 ({a₀, b} : Finset (Fin M.n)) {a₁, b} {a₂, b} {b}
          simp [List.filter, hSub_ok]
    · have ha := ((hAmem a).mp (by rw [hA]; simp)).2
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
      have hSetEq : zhTetFinset t₀ = {a, b₀, b₁, b₂} := by
        rw [← hUnion, hA, hB]; simpa using hUnion13 a b₀ b₁ b₂
      have hP := hPrism13Inst a b₀ b₁ b₂ ha hb₀ hb₁ hb₂ hb01 hb12
      rcases hBiU_13 a b₀ b₁ b₂ with ⟨_, _, _, hu_w1, hu_w2, hu_pc⟩
      have hInP := hP.2.2.2 F hF3 ⟨S₀, hEm ▸ hS₀, hFS₀⟩
      rcases hInP with hMult2 | hMult1
      · right; left
        have hCount2 : ((emitSupp t₀).filter (fun S => decide (F ⊆ S))).length = 2 := by
          rw [hEm]; exact hP.2.1 F hMult2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMult2
        rcases hMult2 with hFEq | hFEq
        · have hU4 : F.biUnion id = zhTetFinset t₀ := by rw [hFEq, hSetEq, hu_w1]
          exact ⟨hHasOrigOfSingle ⟨b₂, by rw [hFEq]; simp⟩, hU4,
            (hSingleTetCount hU4).trans hCount2⟩
        · have hU4 : F.biUnion id = zhTetFinset t₀ := by rw [hFEq, hSetEq, hu_w2]
          exact ⟨hHasOrigOfSingle ⟨b₁, by rw [hFEq]; simp⟩, hU4,
            (hSingleTetCount hU4).trans hCount2⟩
      · have hCount1 : ((emitSupp t₀).filter (fun S => decide (F ⊆ S))).length = 1 := by
          rw [hEm]; exact hP.2.2.1 F hMult1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMult1
        rcases hMult1 with hFEq | hFEq | hFEq | hFEq | hFEq | hFEq | hFEq | hFEq
        · left
          have hU4 : F.biUnion id = zhTetFinset t₀ := by rw [hFEq, hSetEq, hu_pc]
          refine ⟨hAllCutOfPairs ?_, hU4, (hSingleTetCount hU4).trans hCount1⟩
          intro s hs; rw [hFEq] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
        · right; right; exact hFinishExt {a, b₀, b₁}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a, b₀, b₁, hb01, ha, hb₀, hb₁, Or.inr hFEq, rfl⟩)))
        · right; right; exact hFinishExt {a, b₀, b₁}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a, b₀, b₁, hb01, ha, hb₀, hb₁, Or.inl hFEq, rfl⟩)))
        · right; right; exact hFinishExt {a, b₁, b₂}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a, b₁, b₂, hb12, ha, hb₁, hb₂, Or.inr hFEq, rfl⟩)))
        · right; right; exact hFinishExt {a, b₀, b₂}
            ((hExtShapeDef _ _).mpr
              (Or.inr (Or.inr ⟨a, b₀, b₂, lt_trans hb01 hb12, ha, hb₀, hb₂, Or.inr hFEq, rfl⟩)))
        · right; right; exact hFinishExt {a, b₁, b₂}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a, b₁, b₂, hb12, ha, hb₁, hb₂,
              Or.inl (hFEq.trans (@hSwap23 (Finset (Fin M.n)) _ {a, b₁} {b₂} {b₁})), rfl⟩)))
        · right; right; exact hFinishExt {b₀, b₁, b₂}
            ((hExtShapeDef _ _).mpr (Or.inl ⟨b₀, b₁, b₂, hb01, hb12, hb₀, hb₁, hb₂, hFEq, rfl⟩))
        · right; right; exact hFinishExt {a, b₀, b₂}
            ((hExtShapeDef _ _).mpr
              (Or.inr (Or.inr ⟨a, b₀, b₂, lt_trans hb01 hb12, ha, hb₀, hb₂, Or.inl hFEq, rfl⟩)))
    · have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      have hSetEq : zhTetFinset t₀ = {a₀, a₁, b₀, b₁} := by
        rw [← hUnion, hA, hB]; simpa using hUnion22 a₀ a₁ b₀ b₁
      have hP := hPrism22Inst a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁ ha01 hb01
      rcases hBiU_22 a₀ a₁ b₀ b₁ with ⟨_, _, _, hu_w1, hu_w2, hu_pc1, hu_pc2⟩
      have hInP := hP.2.2.2 F hF3 ⟨S₀, hEm ▸ hS₀, hFS₀⟩
      rcases hInP with hMult2 | hMult1
      · right; left
        have hCount2 : ((emitSupp t₀).filter (fun S => decide (F ⊆ S))).length = 2 := by
          rw [hEm]; exact hP.2.1 F hMult2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMult2
        rcases hMult2 with hFEq | hFEq
        · have hU4 : F.biUnion id = zhTetFinset t₀ := by rw [hFEq, hSetEq, hu_w1]
          exact ⟨hHasOrigOfSingle ⟨b₁, by rw [hFEq]; simp⟩, hU4,
            (hSingleTetCount hU4).trans hCount2⟩
        · have hU4 : F.biUnion id = zhTetFinset t₀ := by rw [hFEq, hSetEq, hu_w2]
          exact ⟨hHasOrigOfSingle ⟨b₁, by rw [hFEq]; simp⟩, hU4,
            (hSingleTetCount hU4).trans hCount2⟩
      · have hCount1 : ((emitSupp t₀).filter (fun S => decide (F ⊆ S))).length = 1 := by
          rw [hEm]; exact hP.2.2.1 F hMult1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMult1
        rcases hMult1 with hFEq | hFEq | hFEq | hFEq | hFEq | hFEq | hFEq | hFEq
        · right; right; exact hFinishExt {a₀, a₁, b₀}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inl ⟨a₀, a₁, b₀, ha01, ha₀, ha₁, hb₀, hFEq, rfl⟩)))
        · left
          have hU4 : F.biUnion id = zhTetFinset t₀ := by rw [hFEq, hSetEq, hu_pc1]
          refine ⟨hAllCutOfPairs ?_, hU4, (hSingleTetCount hU4).trans hCount1⟩
          intro s hs; rw [hFEq] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
        · left
          have hU4 : F.biUnion id = zhTetFinset t₀ := by rw [hFEq, hSetEq, hu_pc2]
          refine ⟨hAllCutOfPairs ?_, hU4, (hSingleTetCount hU4).trans hCount1⟩
          intro s hs; rw [hFEq] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
          · exact Finset.card_pair (fun h => by subst h; linarith)
        · right; right; exact hFinishExt {a₁, b₀, b₁}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a₁, b₀, b₁, hb01, ha₁, hb₀, hb₁, Or.inl hFEq, rfl⟩)))
        · right; right; exact hFinishExt {a₀, b₀, b₁}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a₀, b₀, b₁, hb01, ha₀, hb₀, hb₁, Or.inl hFEq, rfl⟩)))
        · right; right; exact hFinishExt {a₁, b₀, b₁}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a₁, b₀, b₁, hb01, ha₁, hb₀, hb₁,
              Or.inr (hFEq.trans (@hSwap23 (Finset (Fin M.n)) _ {a₁, b₀} {b₁} {a₁, b₁})), rfl⟩)))
        · right; right; exact hFinishExt {a₀, a₁, b₁}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inl ⟨a₀, a₁, b₁, ha01, ha₀, ha₁, hb₁, hFEq, rfl⟩)))
        · right; right; exact hFinishExt {a₀, b₀, b₁}
            ((hExtShapeDef _ _).mpr (Or.inr (Or.inr ⟨a₀, b₀, b₁, hb01, ha₀, hb₀, hb₁, Or.inr hFEq, rfl⟩)))

  
  have hFaceMult_cut : ∀ f : Finset (Fin (kstNumVerts M u c)), f.card = 3 →
      (∃ t' ∈ (kstCutMan M u c).tets, f ⊆ zhTetFinset t') →
      ((kstCutMan M u c).tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 1 ∨
      ((kstCutMan M u c).tets.filter (fun t' => decide (f ⊆ zhTetFinset t'))).length = 2 := by
    rintro f hf3 ⟨τ₀, hτ₀_mem, hf_sub⟩
    rcases List.mem_flatMap.mp hτ₀_mem with ⟨t₀, ht₀, hτ₀⟩
    rcases hMaster3Regime t₀ ht₀ f hf3 ⟨τ₀, hτ₀, hf_sub⟩ with
      ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨_, U, hSh, hUsub, hEqM⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · rw [hEqM]
      exact hFaceMult U (hExtShapeLocal _ U hSh).1 ⟨t₀, ht₀, hUsub⟩

  
  have hBdryRev_cut : ∀ t ∈ M.tets, ∀ τ ∈ kstEmitTets M u c t,
      ∀ f : Finset (Fin (kstNumVerts M u c)),
      f.card = 3 → f ⊆ zhTetFinset τ → (∀ z ∈ f, kstIsCut M u c z = true) →
      (kstCutMan M u c).isBdryFace f := by
    intro t ht τ hτ f hf3 hf_sub hf_cut
    refine ⟨hf3, ?_⟩
    rcases hMaster3Regime t ht f hf3 ⟨τ, hτ, hf_sub⟩ with
      ⟨_, _, h1⟩ | ⟨⟨z, hzf, hfalse⟩, _, _⟩ | ⟨⟨z, hzf, hfalse⟩, _, _⟩
    · exact h1
    · exfalso; rw [hf_cut z hzf] at hfalse; cases hfalse
    · exfalso; rw [hf_cut z hzf] at hfalse; cases hfalse

  have hBdryFwd : ∀ f : Finset (Fin (kstNumVerts M u c)), (kstCutMan M u c).isBdryFace f →
      ((∀ z ∈ f, kstIsCut M u c z = true) ∧
        ∃ t ∈ M.tets, ∃ τ ∈ kstEmitTets M u c t, f ⊆ zhTetFinset τ) ∨
      (∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ (∀ x ∈ f_M, c < u x) ∧
        ∀ z ∈ f, ∃ x ∈ f_M, suppRaw z = {x} ∧ kstVertCarrier M u c z = Pi.single x 1) := by
    rintro f ⟨hf3, hlen1⟩
    have hlen1' : ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length = 1 :=
      hlen1
    have hPos : 0 < ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length := by
      rw [hlen1']; exact Nat.zero_lt_one
    rcases List.length_pos_iff_exists_mem.mp hPos with ⟨τ₀, hτ₀_flt⟩
    rcases List.mem_filter.mp hτ₀_flt with ⟨hτ₀_mem, hf_sub_b⟩
    have hf_sub : f ⊆ zhTetFinset τ₀ := of_decide_eq_true hf_sub_b
    rcases List.mem_flatMap.mp hτ₀_mem with ⟨t₀, ht₀, hτ₀⟩
    rcases hMaster3Regime t₀ ht₀ f hf3 ⟨τ₀, hτ₀, hf_sub⟩ with
      ⟨hf_cut, _, _⟩ | ⟨_, _, hlen2⟩ | ⟨_, U, hSh, hUsub, hEqM⟩
    · exact Or.inl ⟨hf_cut, t₀, ht₀, τ₀, hτ₀, hf_sub⟩
    · exfalso; rw [hlen1'] at hlen2; cases hlen2
    · right
      rcases hExtShapeLocal _ U hSh with ⟨hU3, hFU, ⟨b_star, hb_U, hb_gt⟩, _⟩
      have hfM_bdry : M.isBdryFace U := ⟨hU3, by rw [← hEqM]; exact hlen1'⟩
      have hAllAbove : ∀ v ∈ zhTetFinset t₀, c < u v := by
        intro v hv
        rcases lt_or_gt_of_ne (hAv v) with hv_lt | hv_gt
        · exfalso
          exact hIso t₀ ht₀ ⟨v, hv, hv_lt⟩ ⟨b_star, hUsub hb_U, hb_gt⟩
            b_star (hUsub hb_U) U hfM_bdry hb_U
        · exact hv_gt
      refine ⟨U, hfM_bdry, fun x hx => hAllAbove x (hUsub hx), ?_⟩
      intro z hzf
      cases hcz : kstIsCut M u c z
      · rcases hSupp_of_isCut_false z hcz with ⟨x, _, _, hsx, hvc⟩
        have hx_in_U : x ∈ U := by
          rw [← hFU]
          exact Finset.mem_biUnion.mpr ⟨{x}, hsx ▸ Finset.mem_image_of_mem _ hzf, by simp⟩
        exact ⟨x, hx_in_U, hsx, hvc⟩
      · exfalso
        rcases hSupp_of_isCut_true z hcz with ⟨a, b_c, ha_lt, _, _, _, hsa, _⟩
        have ha_in_U : a ∈ U := by
          rw [← hFU]
          exact Finset.mem_biUnion.mpr ⟨{a, b_c}, hsa ▸ Finset.mem_image_of_mem _ hzf, by simp⟩
        linarith [hAllAbove a (hUsub ha_in_U)]

  have hBdryRev_orig : ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → (∃ x₀ ∈ f_M, c < u x₀) →
      ∃ f : Finset (Fin (kstNumVerts M u c)), (kstCutMan M u c).isBdryFace f ∧
        ∀ x ∈ f_M, ∃ z ∈ f, suppRaw z = {x} ∧ kstVertCarrier M u c z = Pi.single x 1 := by
    rintro f_M ⟨hfM3, hfM_len1⟩ ⟨x₀, hx₀_fM, hx₀_gt⟩
    have hfM_len1' : (M.tets.filter (fun t => decide (f_M ⊆ zhTetFinset t))).length = 1 := hfM_len1
    have hPos : 0 < (M.tets.filter (fun t => decide (f_M ⊆ zhTetFinset t))).length := by
      rw [hfM_len1']; exact Nat.zero_lt_one
    rcases List.length_pos_iff_exists_mem.mp hPos with ⟨t₀, ht₀_flt⟩
    rcases List.mem_filter.mp ht₀_flt with ⟨ht₀, hfM_sub_b⟩
    have hfM_sub : f_M ⊆ zhTetFinset t₀ := of_decide_eq_true hfM_sub_b
    have hAllAbove : ∀ v ∈ zhTetFinset t₀, c < u v := by
      intro v hv
      rcases lt_or_gt_of_ne (hAv v) with hv_lt | hv_gt
      · exfalso
        exact hIso t₀ ht₀ ⟨v, hv, hv_lt⟩ ⟨x₀, hfM_sub hx₀_fM, hx₀_gt⟩
          x₀ (hfM_sub hx₀_fM) f_M ⟨hfM3, hfM_len1⟩ hx₀_fM
      · exact hv_gt
    have hA_empty : A_of t₀ = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro v hvA
      rcases ((hAB_props t₀ ht₀).2.2.1 v).mp hvA with ⟨hvt, hv_lt⟩
      linarith [hAllAbove v hvt]
    rcases hEmitSuppEq t₀ ht₀ with
      ⟨a₀, _, _, _, hA, _⟩ |
      ⟨b₀, b₁, b₂, b₃, _, _, _, _, _,
        ⟨z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEmit⟩, _⟩ |
      ⟨a₀, _, _, _, hA, _⟩ |
      ⟨a, _, _, _, hA, _⟩ |
      ⟨a₀, _, _, _, hA, _⟩
    · rw [hA_empty] at hA; cases hA
    · obtain ⟨L_fM, hL_def⟩ : ∃ L_fM : List (Fin M.n),
          L_fM = (List.finRange M.n).filter (fun v => decide (v ∈ f_M)) := ⟨_, rfl⟩
      have hL_pw : L_fM.Pairwise (· < ·) := by
        rw [hL_def]; exact (List.pairwise_lt_finRange M.n).filter _
      have hL_nd : L_fM.Nodup := by
        rw [hL_def]; exact (List.nodup_finRange M.n).filter _
      have hL_toF : L_fM.toFinset = f_M := by
        ext v; rw [hL_def]; simp
      have hL_len : L_fM.length = 3 := by
        rw [← List.toFinset_card_of_nodup hL_nd, hL_toF, hfM3]
      rcases hListLen3 L_fM hL_len with ⟨y₀, y₁, y₂, hL_eq⟩
      rw [hL_eq] at hL_pw hL_toF
      rcases List.pairwise_cons.mp hL_pw with ⟨hy₀_lt, hL_pw1⟩
      rcases List.pairwise_cons.mp hL_pw1 with ⟨hy₁_lt, _⟩
      have hy01 : y₀ < y₁ := hy₀_lt y₁ (by simp)
      have hy12 : y₁ < y₂ := hy₁_lt y₂ (by simp)
      have hfM_eq : f_M = {y₀, y₁, y₂} := by rw [← hL_toF]; simp
      have hy₀_gt := hAllAbove y₀ (hfM_sub (by rw [hfM_eq]; simp))
      have hy₁_gt := hAllAbove y₁ (hfM_sub (by rw [hfM_eq]; simp))
      have hy₂_gt := hAllAbove y₂ (hfM_sub (by rw [hfM_eq]; simp))
      rcases hOrigIdx_exists y₀ hy₀_gt with ⟨w₀, hw₀⟩
      rcases hOrigIdx_exists y₁ hy₁_gt with ⟨w₁, hw₁⟩
      rcases hOrigIdx_exists y₂ hy₂_gt with ⟨w₂, hw₂⟩
      let f : Finset (Fin (kstNumVerts M u c)) := {w₀, w₁, w₂}
      have hF_eq : f.image suppRaw = {{y₀}, {y₁}, {y₂}} := by
        simp [f, (hSupp_orig_idx _ _ hw₀).1, (hSupp_orig_idx _ _ hw₁).1, (hSupp_orig_idx _ _ hw₂).1]
      have hf3 : f.card = 3 := by
        rw [← Finset.card_image_of_injective f hSupp_inj, hF_eq]
        exact (hCard3Iff _ _ _).mpr
          ⟨fun h => (Fin.ne_of_lt hy01) (Finset.singleton_injective h),
           fun h => (Fin.ne_of_lt (lt_trans hy01 hy12)) (Finset.singleton_injective h),
           fun h => (Fin.ne_of_lt hy12) (Finset.singleton_injective h)⟩
      have hf_sub_τ : f ⊆ zhTetFinset (z₀, z₁, z₂, z₃) := by
        rw [← Finset.image_subset_image_iff hSupp_inj, hF_eq]
        have hτ_img : (zhTetFinset (z₀, z₁, z₂, z₃)).image suppRaw =
            (zhTetFinset t₀).image (fun v => ({v} : Finset (Fin M.n))) := by
          simp [zhTetFinset, (hSupp_orig_idx _ _ hz₀).1, (hSupp_orig_idx _ _ hz₁).1,
            (hSupp_orig_idx _ _ hz₂).1, (hSupp_orig_idx _ _ hz₃).1]
        rw [hτ_img]
        have : ({{y₀}, {y₁}, {y₂}} : Finset (Finset (Fin M.n))) =
            f_M.image (fun v => {v}) := by rw [hfM_eq]; simp
        rw [this]
        exact Finset.image_subset_image hfM_sub
      have hSh : IsExtShape (f.image suppRaw) f_M :=
        (hExtShapeDef _ _).mpr
          (Or.inl ⟨y₀, y₁, y₂, hy01, hy12, hy₀_gt, hy₁_gt, hy₂_gt, hF_eq, hfM_eq⟩)
      have hf_bdry : (kstCutMan M u c).isBdryFace f := by
        refine ⟨hf3, ?_⟩
        rcases hMaster3Regime t₀ ht₀ f hf3
            ⟨(z₀, z₁, z₂, z₃), by rw [hEmit]; simp, hf_sub_τ⟩ with
          ⟨hf_cut, _, _⟩ | ⟨_, hU4, _⟩ | ⟨_, U', hSh', _, hEqM⟩
        · exfalso
          have hc_w₀ := (hSupp_orig_idx _ _ hw₀).2.1
          rw [hf_cut w₀ (by simp [f])] at hc_w₀; cases hc_w₀
        · exfalso
          have hcard3 : ((f.image suppRaw).biUnion id).card = 3 := by
            rw [(hExtShapeLocal _ f_M hSh).2.1, hfM3]
          rw [hU4, hCard4 t₀ ht₀] at hcard3; omega
        · have hU'_eq : U' = f_M := by
            rw [← (hExtShapeLocal _ U' hSh').2.1, (hExtShapeLocal _ f_M hSh).2.1]
          change ((kstCutMan M u c).tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length = 1
          rw [hEqM, hU'_eq, hfM_len1]
      refine ⟨f, hf_bdry, ?_⟩
      intro x hx
      rw [hfM_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨w₀, by simp [f], (hSupp_orig_idx _ _ hw₀).1, (hSupp_orig_idx _ _ hw₀).2.2⟩
      · exact ⟨w₁, by simp [f], (hSupp_orig_idx _ _ hw₁).1, (hSupp_orig_idx _ _ hw₁).2.2⟩
      · exact ⟨w₂, by simp [f], (hSupp_orig_idx _ _ hw₂).1, (hSupp_orig_idx _ _ hw₂).2.2⟩
    · rw [hA_empty] at hA; cases hA
    · rw [hA_empty] at hA; cases hA
    · rw [hA_empty] at hA; cases hA

  have hPureCutFaceBdry : ∀ t₀ ∈ M.tets,
      ∀ (τ : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
             Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c))
        (p q r : Fin (kstNumVerts M u c)) (a' b' a'' b'' a''' b''' : Fin M.n),
      τ ∈ kstEmitTets M u c t₀ →
      ({p, q, r} : Finset (Fin (kstNumVerts M u c))) ⊆ zhTetFinset τ →
      kstCutIdx M u c (a', b') = some p →
      kstCutIdx M u c (a'', b'') = some q →
      kstCutIdx M u c (a''', b''') = some r →
      u a' < c → c < u b' → u a'' < c → c < u b'' → u a''' < c → c < u b''' →
      (a', b') ≠ (a'', b'') → (a', b') ≠ (a''', b''') → (a'', b'') ≠ (a''', b''') →
      (kstCutMan M u c).isBdryFace {p, q, r} := by
    intro t₀ ht₀ τ p q r a' b' a'' b'' a''' b''' hτ hsub hp hq hr
      ha' hb' ha'' hb'' ha''' hb''' hne01 hne02 hne12
    have hc3 : ({p, q, r} : Finset (Fin (kstNumVerts M u c))).card = 3 := by
      refine (hCard3Iff p q r).mpr ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq
      · have := (hCutPairInj ha' hb' ha'' hb'').mp
          (((hSupp_cut_idx _ _ hp).1).symm.trans (hSupp_cut_idx _ _ hq).1)
        exact hne01 (Prod.ext this.1 this.2)
      · have := (hCutPairInj ha' hb' ha''' hb''').mp
          (((hSupp_cut_idx _ _ hp).1).symm.trans (hSupp_cut_idx _ _ hr).1)
        exact hne02 (Prod.ext this.1 this.2)
      · have := (hCutPairInj ha'' hb'' ha''' hb''').mp
          (((hSupp_cut_idx _ _ hq).1).symm.trans (hSupp_cut_idx _ _ hr).1)
        exact hne12 (Prod.ext this.1 this.2)
    refine hBdryRev_cut t₀ ht₀ τ hτ {p, q, r} hc3 hsub ?_
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hSupp_cut_idx _ _ hp).2.1
    · exact (hSupp_cut_idx _ _ hq).2.1
    · exact (hSupp_cut_idx _ _ hr).2.1

  
  have hCutIsBdry : ∀ z : Fin (kstNumVerts M u c), kstIsCut M u c z = true →
      ∃ f : Finset (Fin (kstNumVerts M u c)), (kstCutMan M u c).isBdryFace f ∧ z ∈ f := by
    intro z hz
    rcases hSupp_of_isCut_true z hz with ⟨a, b, ha_lt, hb_gt, ⟨t₀, ht₀, ha_t, hb_t⟩, hz_idx, _, _⟩
    rcases hAB_props t₀ ht₀ with ⟨_, _, hAmem, hBmem, _, _⟩
    have haA : a ∈ A_of t₀ := (hAmem a).mpr ⟨ha_t, ha_lt⟩
    have hbB : b ∈ Bp_of t₀ := (hBmem b).mpr ⟨hb_t, hb_gt⟩
    rcases hEmitSuppEq t₀ ht₀ with
      ⟨_, _, _, _, _, hB, _⟩ |
      ⟨_, _, _, _, hA, _⟩ |
      ⟨a₀, a₁, a₂, b₀, hA, hB, ha01, ha12,
        ⟨e₀, e₁, e₂, zb, posPar, he₀, he₁, he₂, _, _, hEmit⟩, _⟩ |
      ⟨a₀, b₀, b₁, b₂, hA, hB, hb01, hb12,
        ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, _, _, _, _, hEmit⟩, _⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01,
        ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, _, hT₀, hT₁, hT₂, _, hEmit⟩, _⟩
    · rw [hB] at hbB; cases hbB
    · rw [hA] at haA; cases haA
    · have hb_eq : b = b₀ := by rw [hB] at hbB; simpa using hbB
      subst hb_eq
      have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have ha₂ := ((hAmem a₂).mp (by rw [hA]; simp)).2
      refine ⟨{e₀, e₁, e₂}, ?_, ?_⟩
      · exact hPureCutFaceBdry t₀ ht₀ (kstOrientFix (e₀, e₁, e₂, zb) posPar) e₀ e₁ e₂
          a₀ b a₁ b a₂ b (by rw [hEmit]; simp)
          (by rw [hOrientFixFinset]; exact hSubTet012 e₀ e₁ e₂ zb)
          he₀ he₁ he₂ ha₀ hb_gt ha₁ hb_gt ha₂ hb_gt
          (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
          (fun h => (Fin.ne_of_lt (lt_trans ha01 ha12)) (Prod.mk.inj h).1)
          (fun h => (Fin.ne_of_lt ha12) (Prod.mk.inj h).1)
      · rw [hA] at haA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at haA
        rcases haA with rfl | rfl | rfl
        · have : z = e₀ := Option.some.inj (hz_idx.symm.trans he₀); simp [this]
        · have : z = e₁ := Option.some.inj (hz_idx.symm.trans he₁); simp [this]
        · have : z = e₂ := Option.some.inj (hz_idx.symm.trans he₂); simp [this]
    · have ha_eq : a = a₀ := by rw [hA] at haA; simpa using haA
      subst ha_eq
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
      refine ⟨{B₀, B₁, B₂}, ?_, ?_⟩
      · exact hPureCutFaceBdry t₀ ht₀ (kstOrientFix (B₀, B₁, B₂, T₂) posPar) B₀ B₁ B₂
          a b₀ a b₁ a b₂ (by rw [hEmit]; simp [kstPrism3])
          (by rw [hOrientFixFinset]; exact hSubTet012 B₀ B₁ B₂ T₂)
          hB₀ hB₁ hB₂ ha_lt hb₀ ha_lt hb₁ ha_lt hb₂
          (fun h => (Fin.ne_of_lt hb01) (Prod.mk.inj h).2)
          (fun h => (Fin.ne_of_lt (lt_trans hb01 hb12)) (Prod.mk.inj h).2)
          (fun h => (Fin.ne_of_lt hb12) (Prod.mk.inj h).2)
      · rw [hB] at hbB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbB
        rcases hbB with rfl | rfl | rfl
        · have : z = B₀ := Option.some.inj (hz_idx.symm.trans hB₀); simp [this]
        · have : z = B₁ := Option.some.inj (hz_idx.symm.trans hB₁); simp [this]
        · have : z = B₂ := Option.some.inj (hz_idx.symm.trans hB₂); simp [this]
    · have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      rw [hA] at haA; rw [hB] at hbB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at haA hbB
      by_cases hab01 : a = a₀ ∧ b = b₁
      · rcases hab01 with ⟨rfl, rfl⟩
        refine ⟨{B₀, T₀, T₁}, ?_, ?_⟩
        · exact hPureCutFaceBdry t₀ ht₀ (kstOrientFix (B₀, T₀, T₁, T₂) posPar) B₀ T₀ T₁
            a b₀ a b a₁ b (by rw [hEmit]; simp [kstPrism3])
            (by rw [hOrientFixFinset]; exact hSubTet012 B₀ T₀ T₁ T₂)
            hB₀ hT₀ hT₁ ha₀ hb₀ ha₀ hb₁ ha₁ hb₁
            (fun h => (Fin.ne_of_lt hb01) (Prod.mk.inj h).2)
            (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
            (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
        · have : z = T₀ := Option.some.inj (hz_idx.symm.trans hT₀); simp [this]
      · refine ⟨{B₀, B₁, T₁}, ?_, ?_⟩
        · exact hPureCutFaceBdry t₀ ht₀ (kstOrientFix (B₀, B₁, T₂, T₁) posPar) B₀ B₁ T₁
            a₀ b₀ a₁ b₀ a₁ b₁ (by rw [hEmit]; simp [kstPrism3])
            (by rw [hOrientFixFinset]; exact hSubTet013 B₀ B₁ T₂ T₁)
            hB₀ hB₁ hT₁ ha₀ hb₀ ha₁ hb₀ ha₁ hb₁
            (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
            (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
            (fun h => (Fin.ne_of_lt hb01) (Prod.mk.inj h).2)
        · rcases haA with rfl | rfl <;> rcases hbB with rfl | rfl
          · have : z = B₀ := Option.some.inj (hz_idx.symm.trans hB₀); simp [this]
          · exact False.elim (hab01 ⟨rfl, rfl⟩)
          · have : z = B₁ := Option.some.inj (hz_idx.symm.trans hB₁); simp [this]
          · have : z = T₁ := Option.some.inj (hz_idx.symm.trans hT₁); simp [this]

  have hOrigBdryIff_raw : ∀ z : Fin (kstNumVerts M u c), kstIsCut M u c z = false →
      ∀ b : Fin M.n, kstVertCarrier M u c z = Pi.single b 1 →
        ((∃ f : Finset (Fin (kstNumVerts M u c)), (kstCutMan M u c).isBdryFace f ∧ z ∈ f) ↔
         (∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ b ∈ f_M)) := by
    intro z hz b hvc
    rcases hSupp_of_isCut_false z hz with ⟨b', hb'_gt, _, hsz, hvc'⟩
    have hbb' : b = b' := by
      have hval := congrFun (hvc.symm.trans hvc') b
      by_contra hne
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    subst hbb'
    constructor
    · rintro ⟨f, hf_bdry, hzf⟩
      rcases hBdryFwd f hf_bdry with ⟨hf_cut, _⟩ | ⟨f_M, hfM_bdry, _, hVerts⟩
      · exfalso; rw [hf_cut z hzf] at hz; cases hz
      · rcases hVerts z hzf with ⟨x, hx_fM, hsx, _⟩
        have hbx : b = x := Finset.singleton_injective (hsz.symm.trans hsx)
        exact ⟨f_M, hfM_bdry, hbx ▸ hx_fM⟩
    · rintro ⟨f_M, hfM_bdry, hb_fM⟩
      rcases hBdryRev_orig f_M hfM_bdry ⟨b, hb_fM, hb'_gt⟩ with ⟨f, hf_bdry, hLift⟩
      rcases hLift b hb_fM with ⟨z', hz'_f, hsz', _⟩
      have hzz' : z' = z := hSupp_inj (hsz'.trans hsz.symm)
      exact ⟨f, hf_bdry, hzz' ▸ hz'_f⟩

  
  
  
  clear hSwap23 hSub3Iff hBiU_03 hBiU_21 hBiU_12_lo hBiU_12_hi hBiU_04 hBiU_31 hBiU_13 hBiU_22
    hListLenSum4 hSub3OfCard4 hPrism3Count hPrism13Inst hPrism22Inst
    hFilterMapLen hListSumSingle hListSumInd hKstFindFin
    hCycleFlip hOrientFixFace hCycleDisj hPrism3NoClashTrue hDet12R3 hPerm3Cycle
    hSwapDet01 hSwapDet12 hSwapDet23 hBubbleSort4 hSortedUnique4
    hCutIdx_exists hOrigIdx_exists hSuppCard2Iff hExtShapeDef

  obtain ⟨π₀, hπ₀_def⟩ : ∃ π₀ : (Fin (kstNumVerts M u c) → ℝ) →ₗ[ℝ] (Fin M.n → ℝ),
      π₀ = Fintype.linearCombination ℝ (kstVertCarrier M u c) := ⟨_, rfl⟩

  have hIotaSingle : ∀ z : Fin (kstNumVerts M u c),
      π₀ (Pi.single z 1) = kstVertCarrier M u c z := by
    intro z
    rw [hπ₀_def, Fintype.linearCombination_apply_single, one_smul]

  have hIotaEqSum : ∀ w' : Fin (kstNumVerts M u c) → ℝ,
      π₀ w' = ∑ z : Fin (kstNumVerts M u c), w' z • kstVertCarrier M u c z := by
    intro w'
    have hw' : w' = ∑ z : Fin (kstNumVerts M u c), w' z • Pi.single z (1 : ℝ) := by
      ext z; rw [hSumApply, Finset.sum_eq_single z]
      · simp
      · intro z' _ hne; simp [Pi.single_eq_of_ne hne.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ z))
    conv_lhs => rw [hw']
    rw [map_sum]
    exact Finset.sum_congr rfl (fun z _ => by rw [map_smul, hIotaSingle z])

  have hSimplexMono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)} {w : Fin n → ℝ},
      s₁ ⊆ s₂ → w ∈ zhSimplexCarrier n s₁ → w ∈ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ w hsub ⟨hnn, hsum, hout⟩
    exact ⟨hnn, hsum, fun i hi => hout i (fun h => hi (hsub h))⟩

  have hVertCarrierSimplex : ∀ z : Fin (kstNumVerts M u c),
      kstVertCarrier M u c z ∈ zhSimplexCarrier M.n (suppRaw z) := by
    intro z
    cases hcz : kstIsCut M u c z
    · rcases hSupp_of_isCut_false z hcz with ⟨b, _, _, hsz, hvc⟩
      rw [hsz, hvc]
      refine ⟨fun i => by by_cases h : i = b <;> simp [h], hSumSingle b, ?_⟩
      intro i hi
      exact Pi.single_eq_of_ne (Finset.notMem_singleton.mp hi) 1
    · rcases hSupp_of_isCut_true z hcz with ⟨a, b, ha, hb, _, _, hsz, hvc⟩
      rw [hsz, hvc]
      exact (hCutProps u c {a, b} a b ha hb (by simp) (by simp)).1

  have hFourthVertOfSub3 : ∀ {α : Type} [DecidableEq α] (S T : Finset α),
      S.card = 4 → T.card = 3 → T ⊆ S →
      ∃ y, y ∉ T ∧ S = insert y T ∧ (insert y T).card = 4 := by
    intro α _ S T hS4 hT3 hSub
    have hNotSub : ¬ (S ⊆ T) := fun h => by
      have := Finset.card_le_card h; omega
    rcases Finset.not_subset.mp hNotSub with ⟨y, hyS, hyNotT⟩
    have hInsSub : insert y T ⊆ S := Finset.insert_subset_iff.mpr ⟨hyS, hSub⟩
    have hInsCard : (insert y T).card = 4 := by
      rw [Finset.card_insert_of_notMem hyNotT, hT3]
    exact ⟨y, hyNotT, (Finset.eq_of_subset_of_card_le hInsSub (by omega)).symm, hInsCard⟩

  have hCard3Unpack : ∀ {n : ℕ} (U : Finset (Fin n)), U.card = 3 →
      ∃ x₀ x₁ x₂ : Fin n, x₀ < x₁ ∧ x₁ < x₂ ∧ U = {x₀, x₁, x₂} := by
    intro n U hU3
    obtain ⟨L_U, hL_def⟩ : ∃ L_U : List (Fin n),
        L_U = (List.finRange n).filter (fun v => decide (v ∈ U)) := ⟨_, rfl⟩
    have hL_pw : L_U.Pairwise (· < ·) := by
      rw [hL_def]; exact (List.pairwise_lt_finRange n).filter _
    have hL_nd : L_U.Nodup := by
      rw [hL_def]; exact (List.nodup_finRange n).filter _
    have hL_toF : L_U.toFinset = U := by ext v; rw [hL_def]; simp
    have hL_len : L_U.length = 3 := by
      rw [← List.toFinset_card_of_nodup hL_nd, hL_toF, hU3]
    rcases hListLen3 L_U hL_len with ⟨x₀, x₁, x₂, hL_eq⟩
    rw [hL_eq] at hL_pw hL_toF
    rcases List.pairwise_cons.mp hL_pw with ⟨hx₀_lt, hL_pw1⟩
    rcases List.pairwise_cons.mp hL_pw1 with ⟨hx₁_lt, _⟩
    exact ⟨x₀, x₁, x₂, hx₀_lt x₁ (by simp), hx₁_lt x₂ (by simp), by rw [← hL_toF]; simp⟩

  have hFaceCard3OfTetCard4 : ∀ {N : ℕ} (τ : Fin N × Fin N × Fin N × Fin N) (q₀ q₁ q₂ : Fin N),
      (zhTetFinset τ).card = 4 →
      zhTetHasOrientedFace τ q₀ q₁ q₂ = true →
      ({q₀, q₁, q₂} : Finset (Fin N)).card = 3 := by
    rintro N ⟨v₀, v₁, v₂, v₃⟩ q₀ q₁ q₂ hc4 hFace
    rcases (hCard4Iff v₀ v₁ v₂ v₃).mp hc4 with ⟨hv01, hv02, hv03, hv12, hv13, hv23⟩
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hFace
    rcases hFace with ((h | h) | h) | h <;> rw [hCycleSet _ _ _ _ _ _ h]
    · exact (hCard3Iff _ _ _).mpr ⟨hv12, hv13, hv23⟩
    · exact (hCard3Iff _ _ _).mpr ⟨hv03, hv02, hv23.symm⟩
    · exact (hCard3Iff _ _ _).mpr ⟨hv01, hv03, hv13⟩
    · exact (hCard3Iff _ _ _).mpr ⟨hv02, hv01, hv12.symm⟩

  
  have hEmitPosDetRatio : ∀ (L : (Fin M.n → ℝ) →ₗ[ℝ] R3)
      (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t ∈ M.tets →
      ∀ τ ∈ kstEmitTets M u c t,
      ∃ ρ : ℝ, 0 < ρ ∧
        pkstTetDetL (L.comp π₀) τ = ρ * pkstTetDetL L t := by
    intro L t ht τ hτ
    have hCompOrig : ∀ (v : Fin M.n) (z : Fin (kstNumVerts M u c)),
        kstOrigIdx M u c v = some z →
        (L.comp π₀) (Pi.single z 1) = L (Pi.single v 1) := by
      intro v z hz
      rw [LinearMap.comp_apply, hIotaSingle z, (hSupp_orig_idx v z hz).2.2]
    have hCompCut : ∀ (a b : Fin M.n) (z : Fin (kstNumVerts M u c)),
        u a < c → c < u b → kstCutIdx M u c (a, b) = some z →
        let s : ℝ := (c - u a) / (u b - u a)
        0 < s ∧ 0 < 1 - s ∧
        (L.comp π₀) (Pi.single z 1) =
          (1 - s) • L (Pi.single a 1) + s • L (Pi.single b 1) := by
      intro a b z ha hb hz s
      have hdu : 0 < u b - u a := by linarith
      have h1ms : 1 - s = (u b - c) / (u b - u a) := by
        dsimp [s]; field_simp [ne_of_gt hdu]; ring
      refine ⟨div_pos (by linarith) hdu, by rw [h1ms]; exact div_pos (by linarith) hdu, ?_⟩
      rw [LinearMap.comp_apply, hIotaSingle z, (hSupp_cut_idx (a, b) z hz).2.2,
          map_add, map_smul, map_smul, ← h1ms]
    have hSignSq : ∀ (p₁ p₂ : ℕ),
        (if decide (p₁ = p₂) then (1 : ℝ) else -1) *
          (if p₁ = p₂ then (1 : ℝ) else -1) = 1 := by
      intro p₁ p₂; by_cases h : p₁ = p₂ <;> simp [h]
    rcases hAB_props t ht with ⟨_, _, hAmem, hBmem, hUnion, _⟩
    rcases hEmitSuppEq t ht with
      ⟨_, _, _, _, _, _, hEmit, _⟩ |
      ⟨b₀, b₁, b₂, b₃, _, _, _, _, _,
        ⟨z₀, z₁, z₂, z₃, hz₀, hz₁, hz₂, hz₃, hEmit⟩, _⟩ |
      ⟨a₀, a₁, a₂, b, hA, hB, _, _,
        ⟨e₀, e₁, e₂, zb, posPar, he₀, he₁, he₂, hzb, hPar, hEmit⟩, _⟩ |
      ⟨a, b₀, b₁, b₂, hA, hB, _, _,
        ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hPar, hEmit⟩, _⟩ |
      ⟨a₀, a₁, b₀, b₁, hA, hB, _, _,
        ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, hPar, hEmit⟩, _⟩
    · rw [hEmit] at hτ; cases hτ
    · rw [hEmit, List.mem_singleton] at hτ; subst hτ
      refine ⟨1, zero_lt_one, ?_⟩
      unfold pkstTetDetL
      rw [hCompOrig _ _ hz₀, hCompOrig _ _ hz₁, hCompOrig _ _ hz₂, hCompOrig _ _ hz₃, one_mul]
    · rw [hEmit, List.mem_singleton] at hτ; subst hτ
      have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have ha₂ := ((hAmem a₂).mp (by rw [hA]; simp)).2
      have hb := ((hBmem b).mp (by rw [hB]; simp)).2
      rcases hCompCut a₀ b e₀ ha₀ hb he₀ with ⟨_, hs₀', hE₀⟩
      rcases hCompCut a₁ b e₁ ha₁ hb he₁ with ⟨_, hs₁', hE₁⟩
      rcases hCompCut a₂ b e₂ ha₂ hb he₂ with ⟨_, hs₂', hE₂⟩
      have hZB := hCompOrig b zb hzb
      have hSet : zhTetFinset t = zhTetFinset (a₀, a₁, a₂, b) := by
        rw [← hUnion, hA, hB]
        have h1 : ([a₀, a₁, a₂] : List (Fin M.n)).toFinset = {a₀, a₁, a₂} := by ext v; simp
        have h2 : ([b] : List (Fin M.n)).toFinset = {b} := by ext v; simp
        rw [h1, h2]; exact hUnion31 a₀ a₁ a₂ b
      have hPerm := hTetDetPermInvCount4 L t (a₀, a₁, a₂, b) (hCard4 t ht) hSet
      refine ⟨(1 - (c - u a₀) / (u b - u a₀)) * (1 - (c - u a₁) / (u b - u a₁)) *
              (1 - (c - u a₂) / (u b - u a₂)),
              mul_pos (mul_pos hs₀' hs₁') hs₂', ?_⟩
      rw [hOrientFixDet, hPar]
      have hDetRaw : pkstTetDetL (L.comp π₀) (e₀, e₁, e₂, zb) =
          (1 - (c - u a₀) / (u b - u a₀)) * (1 - (c - u a₁) / (u b - u a₁)) *
          (1 - (c - u a₂) / (u b - u a₂)) * pkstTetDetL L (a₀, a₁, a₂, b) := by
        unfold pkstTetDetL
        rw [hE₀, hE₁, hE₂, hZB]
        exact hRatio31 _ _ _ _ _ _ _
      rw [hDetRaw, hPerm]
      have hSq := hSignSq (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2)
                          (kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
      linear_combination (((1 - (c - u a₀) / (u b - u a₀)) *
        (1 - (c - u a₁) / (u b - u a₁)) * (1 - (c - u a₂) / (u b - u a₂))) *
        pkstTetDetL L t) * hSq
    · rw [hEmit] at hτ
      have ha := ((hAmem a).mp (by rw [hA]; simp)).2
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
      rcases hCompCut a b₀ B₀ ha hb₀ hB₀ with ⟨hs₀, hs₀', hEB₀⟩
      rcases hCompCut a b₁ B₁ ha hb₁ hB₁ with ⟨hs₁, hs₁', hEB₁⟩
      rcases hCompCut a b₂ B₂ ha hb₂ hB₂ with ⟨_, hs₂', hEB₂⟩
      have hET₀ := hCompOrig b₀ T₀ hT₀
      have hET₁ := hCompOrig b₁ T₁ hT₁
      have hET₂ := hCompOrig b₂ T₂ hT₂
      have hSet : zhTetFinset t = zhTetFinset (a, b₀, b₁, b₂) := by
        rw [← hUnion, hA, hB]
        have h1 : ([a] : List (Fin M.n)).toFinset = {a} := by ext v; simp
        have h3 : ([b₀, b₁, b₂] : List (Fin M.n)).toFinset = {b₀, b₁, b₂} := by ext v; simp
        rw [h1, h3]; exact hUnion13 a b₀ b₁ b₂
      have hPerm := hTetDetPermInvCount4 L t (a, b₀, b₁, b₂) (hCard4 t ht) hSet
      have hSq := hSignSq (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2)
                          (kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
      rcases hRatio13' (L (Pi.single a 1)) (L (Pi.single b₀ 1))
          (L (Pi.single b₁ 1)) (L (Pi.single b₂ 1))
          ((c - u a) / (u b₀ - u a)) ((c - u a) / (u b₁ - u a)) ((c - u a) / (u b₂ - u a)) with
        ⟨hR1, hR2, hR3⟩
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      · refine ⟨((c - u a) / (u b₀ - u a)) * ((c - u a) / (u b₁ - u a)) *
                (1 - (c - u a) / (u b₂ - u a)),
                mul_pos (mul_pos hs₀ hs₁) hs₂', ?_⟩
        rw [hOrientFixDet, hPar]
        have hDetRaw : pkstTetDetL (L.comp π₀) (B₀, B₁, B₂, T₂) =
            ((c - u a) / (u b₀ - u a)) * ((c - u a) / (u b₁ - u a)) *
            (1 - (c - u a) / (u b₂ - u a)) * pkstTetDetL L (a, b₀, b₁, b₂) := by
          unfold pkstTetDetL; rw [hEB₀, hEB₁, hEB₂, hET₂]; exact hR1
        rw [hDetRaw, hPerm]
        linear_combination (((c - u a) / (u b₀ - u a)) * ((c - u a) / (u b₁ - u a)) *
          (1 - (c - u a) / (u b₂ - u a)) * pkstTetDetL L t) * hSq
      · refine ⟨((c - u a) / (u b₀ - u a)) * (1 - (c - u a) / (u b₁ - u a)),
                mul_pos hs₀ hs₁', ?_⟩
        rw [hOrientFixDet, hPar]
        have hDetRaw : pkstTetDetL (L.comp π₀) (B₀, B₁, T₂, T₁) =
            ((c - u a) / (u b₀ - u a)) * (1 - (c - u a) / (u b₁ - u a)) *
            pkstTetDetL L (a, b₀, b₁, b₂) := by
          unfold pkstTetDetL; rw [hEB₀, hEB₁, hET₂, hET₁]; exact hR2
        rw [hDetRaw, hPerm]
        linear_combination (((c - u a) / (u b₀ - u a)) * (1 - (c - u a) / (u b₁ - u a)) *
          pkstTetDetL L t) * hSq
      · refine ⟨1 - (c - u a) / (u b₀ - u a), hs₀', ?_⟩
        rw [hOrientFixDet, hPar]
        have hDetRaw : pkstTetDetL (L.comp π₀) (B₀, T₀, T₁, T₂) =
            (1 - (c - u a) / (u b₀ - u a)) * pkstTetDetL L (a, b₀, b₁, b₂) := by
          unfold pkstTetDetL; rw [hEB₀, hET₀, hET₁, hET₂]; exact hR3
        rw [hDetRaw, hPerm]
        linear_combination ((1 - (c - u a) / (u b₀ - u a)) * pkstTetDetL L t) * hSq
    · rw [hEmit] at hτ
      have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
      have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
      have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
      have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
      rcases hCompCut a₀ b₀ B₀ ha₀ hb₀ hB₀ with ⟨hs00, hs00', hEB₀⟩
      rcases hCompCut a₁ b₀ B₁ ha₁ hb₀ hB₁ with ⟨hs10, hs10', hEB₁⟩
      have hEB₂ := hCompOrig b₀ B₂ hB₂
      rcases hCompCut a₀ b₁ T₀ ha₀ hb₁ hT₀ with ⟨_, hs01', hET₀⟩
      rcases hCompCut a₁ b₁ T₁ ha₁ hb₁ hT₁ with ⟨_, hs11', hET₁⟩
      have hET₂ := hCompOrig b₁ T₂ hT₂
      have hSet : zhTetFinset t = zhTetFinset (a₀, a₁, b₀, b₁) := by
        rw [← hUnion, hA, hB]
        have h1 : ([a₀, a₁] : List (Fin M.n)).toFinset = {a₀, a₁} := by ext v; simp
        have h2 : ([b₀, b₁] : List (Fin M.n)).toFinset = {b₀, b₁} := by ext v; simp
        rw [h1, h2]; exact hUnion22 a₀ a₁ b₀ b₁
      have hPerm := hTetDetPermInvCount4 L t (a₀, a₁, b₀, b₁) (hCard4 t ht) hSet
      have hSq := hSignSq (kstInvCount4 t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val % 2)
                          (kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      rcases hRatio22 (L (Pi.single a₀ 1)) (L (Pi.single a₁ 1))
          (L (Pi.single b₀ 1)) (L (Pi.single b₁ 1))
          ((c - u a₀) / (u b₀ - u a₀)) ((c - u a₁) / (u b₀ - u a₁))
          ((c - u a₀) / (u b₁ - u a₀)) ((c - u a₁) / (u b₁ - u a₁)) with
        ⟨hR1, hR2, hR3⟩
      simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      · refine ⟨(1 - (c - u a₀) / (u b₀ - u a₀)) * (1 - (c - u a₁) / (u b₀ - u a₁)),
                mul_pos hs00' hs10', ?_⟩
        rw [hOrientFixDet, hPar]
        have hDetRaw : pkstTetDetL (L.comp π₀) (B₀, B₁, B₂, T₂) =
            (1 - (c - u a₀) / (u b₀ - u a₀)) * (1 - (c - u a₁) / (u b₀ - u a₁)) *
            pkstTetDetL L (a₀, a₁, b₀, b₁) := by
          unfold pkstTetDetL; rw [hEB₀, hEB₁, hEB₂, hET₂]; exact hR1
        rw [hDetRaw, hPerm]
        linear_combination ((1 - (c - u a₀) / (u b₀ - u a₀)) *
          (1 - (c - u a₁) / (u b₀ - u a₁)) * pkstTetDetL L t) * hSq
      · refine ⟨(1 - (c - u a₀) / (u b₀ - u a₀)) * ((c - u a₁) / (u b₀ - u a₁)) *
                (1 - (c - u a₁) / (u b₁ - u a₁)),
                mul_pos (mul_pos hs00' hs10) hs11', ?_⟩
        rw [hOrientFixDet, hPar]
        have hDetRaw : pkstTetDetL (L.comp π₀) (B₀, B₁, T₂, T₁) =
            (1 - (c - u a₀) / (u b₀ - u a₀)) * ((c - u a₁) / (u b₀ - u a₁)) *
            (1 - (c - u a₁) / (u b₁ - u a₁)) * pkstTetDetL L (a₀, a₁, b₀, b₁) := by
          unfold pkstTetDetL; rw [hEB₀, hEB₁, hET₂, hET₁]; exact hR2
        rw [hDetRaw, hPerm]
        linear_combination ((1 - (c - u a₀) / (u b₀ - u a₀)) *
          ((c - u a₁) / (u b₀ - u a₁)) * (1 - (c - u a₁) / (u b₁ - u a₁)) *
          pkstTetDetL L t) * hSq
      · refine ⟨((c - u a₀) / (u b₀ - u a₀)) * (1 - (c - u a₀) / (u b₁ - u a₀)) *
                (1 - (c - u a₁) / (u b₁ - u a₁)),
                mul_pos (mul_pos hs00 hs01') hs11', ?_⟩
        rw [hOrientFixDet, hPar]
        have hDetRaw : pkstTetDetL (L.comp π₀) (B₀, T₀, T₁, T₂) =
            ((c - u a₀) / (u b₀ - u a₀)) * (1 - (c - u a₀) / (u b₁ - u a₀)) *
            (1 - (c - u a₁) / (u b₁ - u a₁)) * pkstTetDetL L (a₀, a₁, b₀, b₁) := by
          unfold pkstTetDetL; rw [hEB₀, hET₀, hET₁, hET₂]; exact hR3
        rw [hDetRaw, hPerm]
        linear_combination (((c - u a₀) / (u b₀ - u a₀)) *
          (1 - (c - u a₀) / (u b₁ - u a₀)) * (1 - (c - u a₁) / (u b₁ - u a₁)) *
          pkstTetDetL L t) * hSq

  have hNoClash_cut : ∀ τ₁ ∈ M.tets.flatMap (kstEmitTets M u c),
      ∀ τ₂ ∈ M.tets.flatMap (kstEmitTets M u c),
      τ₁ ≠ τ₂ → ∀ q₀ q₁ q₂ : Fin (kstNumVerts M u c),
      ¬ (zhTetHasOrientedFace τ₁ q₀ q₁ q₂ = true ∧ zhTetHasOrientedFace τ₂ q₀ q₁ q₂ = true) := by
    intro τ₁ hτ₁_mem τ₂ hτ₂_mem hne q₀ q₁ q₂ ⟨hf₁, hf₂⟩
    rcases List.mem_flatMap.mp hτ₁_mem with ⟨t₁, ht₁, hτ₁⟩
    rcases List.mem_flatMap.mp hτ₂_mem with ⟨t₂, ht₂, hτ₂⟩
    by_cases ht_eq : t₁ = t₂
    · subst ht_eq
      rcases hAB_props t₁ ht₁ with ⟨_, _, hAmem, hBmem, _, _⟩
      rcases hEmitSuppEq t₁ ht₁ with
        ⟨_, _, _, _, _, _, hEmit, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, ⟨z₀, z₁, z₂, z₃, _, _, _, _, hEmit⟩, _⟩ |
        ⟨_, _, _, _, _, _, _, _, ⟨e₀, e₁, e₂, zb, posPar, _, _, _, _, _, hEmit⟩, _⟩ |
        ⟨a, b₀, b₁, b₂, hA, hB, hb01, hb12,
          ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, _, hEmit⟩, _⟩ |
        ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01,
          ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, hT₀, hT₁, hT₂, _, hEmit⟩, _⟩
      · rw [hEmit] at hτ₁; cases hτ₁
      · rw [hEmit, List.mem_singleton] at hτ₁ hτ₂; exact hne (hτ₁.trans hτ₂.symm)
      · rw [hEmit, List.mem_singleton] at hτ₁ hτ₂; exact hne (hτ₁.trans hτ₂.symm)
      · rw [hEmit] at hτ₁ hτ₂
        have ha := ((hAmem a).mp (by rw [hA]; simp)).2
        have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
        have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
        have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
        have hsB₀ := (hSupp_cut_idx _ _ hB₀).1
        have hsB₁ := (hSupp_cut_idx _ _ hB₁).1
        have hsB₂ := (hSupp_cut_idx _ _ hB₂).1
        have hsT₀ := (hSupp_orig_idx _ _ hT₀).1
        have hsT₁ := (hSupp_orig_idx _ _ hT₁).1
        have hsT₂ := (hSupp_orig_idx _ _ hT₂).1
        exact hPrism3NoClash B₀ B₁ B₂ T₀ T₁ T₂ posPar
          (fun h => (Fin.ne_of_lt hb01) ((hCutPairInj ha hb₀ ha hb₁).mp (hsB₀.symm.trans (h ▸ hsB₁))).2)
          (fun h => (Fin.ne_of_lt (lt_trans hb01 hb12)) ((hCutPairInj ha hb₀ ha hb₂).mp (hsB₀.symm.trans (h ▸ hsB₂))).2)
          (fun h => hCutPairNeSingle ha hb₀ (hsB₀.symm.trans (h ▸ hsT₀)))
          (fun h => hCutPairNeSingle ha hb₀ (hsB₀.symm.trans (h ▸ hsT₁)))
          (fun h => hCutPairNeSingle ha hb₀ (hsB₀.symm.trans (h ▸ hsT₂)))
          (fun h => (Fin.ne_of_lt hb12) ((hCutPairInj ha hb₁ ha hb₂).mp (hsB₁.symm.trans (h ▸ hsB₂))).2)
          (fun h => hCutPairNeSingle ha hb₁ (hsB₁.symm.trans (h ▸ hsT₀)))
          (fun h => hCutPairNeSingle ha hb₁ (hsB₁.symm.trans (h ▸ hsT₁)))
          (fun h => hCutPairNeSingle ha hb₁ (hsB₁.symm.trans (h ▸ hsT₂)))
          (fun h => hCutPairNeSingle ha hb₂ (hsB₂.symm.trans (h ▸ hsT₀)))
          (fun h => hCutPairNeSingle ha hb₂ (hsB₂.symm.trans (h ▸ hsT₁)))
          (fun h => hCutPairNeSingle ha hb₂ (hsB₂.symm.trans (h ▸ hsT₂)))
          (fun h => (Fin.ne_of_lt hb01) (Finset.singleton_injective (hsT₀.symm.trans (h ▸ hsT₁))))
          (fun h => (Fin.ne_of_lt (lt_trans hb01 hb12)) (Finset.singleton_injective (hsT₀.symm.trans (h ▸ hsT₂))))
          (fun h => (Fin.ne_of_lt hb12) (Finset.singleton_injective (hsT₁.symm.trans (h ▸ hsT₂))))
          τ₁ hτ₁ τ₂ hτ₂ hne q₀ q₁ q₂ ⟨hf₁, hf₂⟩
      · rw [hEmit] at hτ₁ hτ₂
        have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
        have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
        have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
        have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
        have hsB₀ := (hSupp_cut_idx _ _ hB₀).1
        have hsB₁ := (hSupp_cut_idx _ _ hB₁).1
        have hsB₂ := (hSupp_orig_idx _ _ hB₂).1
        have hsT₀ := (hSupp_cut_idx _ _ hT₀).1
        have hsT₁ := (hSupp_cut_idx _ _ hT₁).1
        have hsT₂ := (hSupp_orig_idx _ _ hT₂).1
        exact hPrism3NoClash B₀ B₁ B₂ T₀ T₁ T₂ posPar
          (fun h => (Fin.ne_of_lt ha01) ((hCutPairInj ha₀ hb₀ ha₁ hb₀).mp (hsB₀.symm.trans (h ▸ hsB₁))).1)
          (fun h => hCutPairNeSingle ha₀ hb₀ (hsB₀.symm.trans (h ▸ hsB₂)))
          (fun h => (Fin.ne_of_lt hb01) ((hCutPairInj ha₀ hb₀ ha₀ hb₁).mp (hsB₀.symm.trans (h ▸ hsT₀))).2)
          (fun h => (Fin.ne_of_lt ha01) ((hCutPairInj ha₀ hb₀ ha₁ hb₁).mp (hsB₀.symm.trans (h ▸ hsT₁))).1)
          (fun h => hCutPairNeSingle ha₀ hb₀ (hsB₀.symm.trans (h ▸ hsT₂)))
          (fun h => hCutPairNeSingle ha₁ hb₀ (hsB₁.symm.trans (h ▸ hsB₂)))
          (fun h => (Fin.ne_of_gt ha01) ((hCutPairInj ha₁ hb₀ ha₀ hb₁).mp (hsB₁.symm.trans (h ▸ hsT₀))).1)
          (fun h => (Fin.ne_of_lt hb01) ((hCutPairInj ha₁ hb₀ ha₁ hb₁).mp (hsB₁.symm.trans (h ▸ hsT₁))).2)
          (fun h => hCutPairNeSingle ha₁ hb₀ (hsB₁.symm.trans (h ▸ hsT₂)))
          (fun h => (Ne.symm (hCutPairNeSingle ha₀ hb₁)) (hsB₂.symm.trans (h ▸ hsT₀)))
          (fun h => (Ne.symm (hCutPairNeSingle ha₁ hb₁)) (hsB₂.symm.trans (h ▸ hsT₁)))
          (fun h => (Fin.ne_of_lt hb01) (Finset.singleton_injective (hsB₂.symm.trans (h ▸ hsT₂))))
          (fun h => (Fin.ne_of_lt ha01) ((hCutPairInj ha₀ hb₁ ha₁ hb₁).mp (hsT₀.symm.trans (h ▸ hsT₁))).1)
          (fun h => hCutPairNeSingle ha₀ hb₁ (hsT₀.symm.trans (h ▸ hsT₂)))
          (fun h => hCutPairNeSingle ha₁ hb₁ (hsT₁.symm.trans (h ▸ hsT₂)))
          τ₁ hτ₁ τ₂ hτ₂ hne q₀ q₁ q₂ ⟨hf₁, hf₂⟩
    · 
      have hτ₁_c4 : (zhTetFinset τ₁).card = 4 := by
        rw [← Finset.card_image_of_injective _ hSupp_inj]
        exact (hEmitSuppCardAndUnion t₁ ht₁ _
          (by rw [hEmitSuppDef]; exact List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩)).1
      have hτ₂_c4 : (zhTetFinset τ₂).card = 4 := by
        rw [← Finset.card_image_of_injective _ hSupp_inj]
        exact (hEmitSuppCardAndUnion t₂ ht₂ _
          (by rw [hEmitSuppDef]; exact List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩)).1
      have hf_sub₁ : ({q₀, q₁, q₂} : Finset (Fin (kstNumVerts M u c))) ⊆ zhTetFinset τ₁ :=
        hFaceSubTet τ₁ q₀ q₁ q₂ hf₁
      have hf_sub₂ : ({q₀, q₁, q₂} : Finset (Fin (kstNumVerts M u c))) ⊆ zhTetFinset τ₂ :=
        hFaceSubTet τ₂ q₀ q₁ q₂ hf₂
      have hf3 : ({q₀, q₁, q₂} : Finset (Fin (kstNumVerts M u c))).card = 3 :=
        hFaceCard3OfTetCard4 τ₁ q₀ q₁ q₂ hτ₁_c4 hf₁
      have hBiUSub₂ : (({q₀, q₁, q₂} : Finset (Fin (kstNumVerts M u c))).image suppRaw).biUnion id ⊆
          zhTetFinset t₂ := by
        have hS₂ := (hEmitSuppCardAndUnion t₂ ht₂ ((zhTetFinset τ₂).image suppRaw)
          (by rw [hEmitSuppDef]; exact List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩)).2
        rw [← hS₂]
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨s, hs, hvs⟩
        exact Finset.mem_biUnion.mpr ⟨s, Finset.image_subset_image hf_sub₂ hs, hvs⟩
      rcases hMaster3Regime t₁ ht₁ {q₀, q₁, q₂} hf3 ⟨τ₁, hτ₁, hf_sub₁⟩ with
        ⟨_, hU4, _⟩ | ⟨_, hU4, _⟩ | ⟨_, U, hSh, hUsub₁, _⟩
      · rw [hU4] at hBiUSub₂
        have hEqSet : zhTetFinset t₁ = zhTetFinset t₂ :=
          Finset.eq_of_subset_of_card_le hBiUSub₂ (by rw [hCard4 t₁ ht₁, hCard4 t₂ ht₂])
        exact ht_eq (List.inj_on_of_nodup_map hNodup ht₁ ht₂ hEqSet)
      · rw [hU4] at hBiUSub₂
        have hEqSet : zhTetFinset t₁ = zhTetFinset t₂ :=
          Finset.eq_of_subset_of_card_le hBiUSub₂ (by rw [hCard4 t₁ ht₁, hCard4 t₂ ht₂])
        exact ht_eq (List.inj_on_of_nodup_map hNodup ht₁ ht₂ hEqSet)
      · rcases hExtShapeLocal _ U hSh with ⟨hU3, hFU, _, _⟩
        have hUsub₂ : U ⊆ zhTetFinset t₂ := hFU ▸ hBiUSub₂
        rcases hCard3Unpack U hU3 with ⟨x₀, x₁, x₂, hx01, hx12, hU_eq⟩
        have hx02 : x₀ < x₂ := lt_trans hx01 hx12
        rcases hFourthVertOfSub3 (zhTetFinset t₁) U (hCard4 t₁ ht₁) hU3 hUsub₁ with
          ⟨y₁, hy₁_notU, ht₁_set, ht₁_c4⟩
        rcases hFourthVertOfSub3 (zhTetFinset t₂) U (hCard4 t₂ ht₂) hU3 hUsub₂ with
          ⟨y₂, hy₂_notU, ht₂_set, ht₂_c4⟩
        rcases hFourthVertOfSub3 (zhTetFinset τ₁) {q₀, q₁, q₂} hτ₁_c4 hf3 hf_sub₁ with
          ⟨z₁, _, hτ₁_set, hτ₁_ins4⟩
        rcases hFourthVertOfSub3 (zhTetFinset τ₂) {q₀, q₁, q₂} hτ₂_c4 hf3 hf_sub₂ with
          ⟨z₂, _, hτ₂_set, hτ₂_ins4⟩
        rw [hU_eq] at hy₁_notU hy₂_notU ht₁_set ht₂_set ht₁_c4 ht₂_c4
        obtain ⟨Φ_U, hΦ_def⟩ : ∃ Φ_U : (Fin M.n → ℝ) →ₗ[ℝ] R3,
            Φ_U = fc1sbTetCoordProj (x₀, x₀, x₁, x₂) := ⟨_, rfl⟩
        have hΦ_coord : ∀ w : Fin M.n → ℝ,
            (Φ_U w) 0 = w x₀ ∧ (Φ_U w) 1 = w x₁ ∧ (Φ_U w) 2 = w x₂ := by
          intro w; rw [hΦ_def]; simp [fc1sbTetCoordProj, BraidClosure.mkR3]
        have hDet_t : ∀ (t_r : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (y_r : Fin M.n),
            y_r ∉ ({x₀, x₁, x₂} : Finset (Fin M.n)) →
            zhTetFinset t_r = {y_r, x₀, x₁, x₂} →
            ({y_r, x₀, x₁, x₂} : Finset (Fin M.n)).card = 4 →
            (zhTetHasOrientedFace t_r x₀ x₁ x₂ = true ∧ pkstTetDetL Φ_U t_r = 1) ∨
            (zhTetHasOrientedFace t_r x₀ x₂ x₁ = true ∧ pkstTetDetL Φ_U t_r = -1) := by
          intro t_r y_r hy_not ht_s hc4_s
          have hyx₀ : y_r ≠ x₀ := fun h => hy_not (by simp [h])
          have hyx₁ : y_r ≠ x₁ := fun h => hy_not (by simp [h])
          have hyx₂ : y_r ≠ x₂ := fun h => hy_not (by simp [h])
          rcases (hTetDetOfFourthAndFace Φ_U t_r y_r x₀ x₁ x₂ hc4_s ht_s).1 with hF1 | hF2
          · left; refine ⟨hF1, ?_⟩
            rw [(hTetDetOfFourthAndFace Φ_U t_r y_r x₀ x₁ x₂ hc4_s ht_s).2 hF1]
            unfold det3Vec
            simp only [PiLp.sub_apply, (hΦ_coord _).1, (hΦ_coord _).2.1, (hΦ_coord _).2.2,
              Pi.single_eq_same,
              Pi.single_eq_of_ne (Fin.ne_of_lt hx01),
              Pi.single_eq_of_ne (Fin.ne_of_gt hx01),
              Pi.single_eq_of_ne (Fin.ne_of_lt hx02),
              Pi.single_eq_of_ne (Fin.ne_of_gt hx02),
              Pi.single_eq_of_ne (Fin.ne_of_lt hx12),
              Pi.single_eq_of_ne (Fin.ne_of_gt hx12),
              Pi.single_eq_of_ne hyx₀.symm,
              Pi.single_eq_of_ne hyx₁.symm,
              Pi.single_eq_of_ne hyx₂.symm]
            ring
          · right; refine ⟨hF2, ?_⟩
            have ht_s' : zhTetFinset t_r = {y_r, x₀, x₂, x₁} := by
              rw [ht_s]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
                     fun h => by rcases h with h | h | h | h <;> simp [h]⟩
            have hc4_s' : ({y_r, x₀, x₂, x₁} : Finset (Fin M.n)).card = 4 := by
              rw [← ht_s', ht_s]; exact hc4_s
            rw [(hTetDetOfFourthAndFace Φ_U t_r y_r x₀ x₂ x₁ hc4_s' ht_s').2 hF2]
            unfold det3Vec
            simp only [PiLp.sub_apply, (hΦ_coord _).1, (hΦ_coord _).2.1, (hΦ_coord _).2.2,
              Pi.single_eq_same,
              Pi.single_eq_of_ne (Fin.ne_of_lt hx01),
              Pi.single_eq_of_ne (Fin.ne_of_gt hx01),
              Pi.single_eq_of_ne (Fin.ne_of_lt hx02),
              Pi.single_eq_of_ne (Fin.ne_of_gt hx02),
              Pi.single_eq_of_ne (Fin.ne_of_lt hx12),
              Pi.single_eq_of_ne (Fin.ne_of_gt hx12),
              Pi.single_eq_of_ne hyx₀.symm,
              Pi.single_eq_of_ne hyx₁.symm,
              Pi.single_eq_of_ne hyx₂.symm]
            ring
        have hProdParent : pkstTetDetL Φ_U t₁ * pkstTetDetL Φ_U t₂ = -1 := by
          rcases hDet_t t₁ y₁ hy₁_notU ht₁_set ht₁_c4 with ⟨hF1, hD1⟩ | ⟨hF1, hD1⟩ <;>
            rcases hDet_t t₂ y₂ hy₂_notU ht₂_set ht₂_c4 with ⟨hF2, hD2⟩ | ⟨hF2, hD2⟩
          · exact False.elim (hNoClash t₁ ht₁ t₂ ht₂ ht_eq x₀ x₁ x₂ ⟨hF1, hF2⟩)
          · rw [hD1, hD2]; norm_num
          · rw [hD1, hD2]; norm_num
          · exact False.elim (hNoClash t₁ ht₁ t₂ ht₂ ht_eq x₀ x₂ x₁ ⟨hF1, hF2⟩)
        rcases hEmitPosDetRatio Φ_U t₁ ht₁ τ₁ hτ₁ with ⟨ρ₁, hρ₁_pos, hDetτ₁_pos⟩
        rcases hEmitPosDetRatio Φ_U t₂ ht₂ τ₂ hτ₂ with ⟨ρ₂, hρ₂_pos, hDetτ₂_pos⟩
        have hProdNeg : pkstTetDetL (Φ_U.comp π₀) τ₁ * pkstTetDetL (Φ_U.comp π₀) τ₂ < 0 := by
          have hEqProd : pkstTetDetL (Φ_U.comp π₀) τ₁ *
              pkstTetDetL (Φ_U.comp π₀) τ₂ = - (ρ₁ * ρ₂) := by
            rw [hDetτ₁_pos, hDetτ₂_pos]
            linear_combination (ρ₁ * ρ₂) * hProdParent
          rw [hEqProd]
          linarith [mul_pos hρ₁_pos hρ₂_pos]
        have hSum3U : ∀ q ∈ ({q₀, q₁, q₂} : Finset (Fin (kstNumVerts M u c))),
            let V := Φ_U (kstVertCarrier M u c q)
            V 0 + V 1 + V 2 = 1 := by
          intro q hqf V
          have hSubU : suppRaw q ⊆ ({x₀, x₁, x₂} : Finset (Fin M.n)) := by
            rw [← hU_eq, ← hFU]
            intro v hv
            exact Finset.mem_biUnion.mpr ⟨suppRaw q, Finset.mem_image_of_mem _ hqf, hv⟩
          rcases hSimplexMono hSubU (hVertCarrierSimplex q) with ⟨_, hsum, hout⟩
          have hSumEq : ∑ v ∈ ({x₀, x₁, x₂} : Finset (Fin M.n)), kstVertCarrier M u c q v = 1 := by
            rw [Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hout v hv)]
            exact hsum
          rw [Finset.sum_insert (by simp [Fin.ne_of_lt hx01, Fin.ne_of_lt hx02]),
              Finset.sum_insert (by simp [Fin.ne_of_lt hx12]),
              Finset.sum_singleton] at hSumEq
          dsimp [V]
          rw [(hΦ_coord _).1, (hΦ_coord _).2.1, (hΦ_coord _).2.2]
          linarith
        have hRem4th : ∀ (t_r : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
            (τ_r : Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c) ×
                   Fin (kstNumVerts M u c) × Fin (kstNumVerts M u c))
            (y_r : Fin M.n) (z_r : Fin (kstNumVerts M u c)),
            t_r ∈ M.tets → τ_r ∈ kstEmitTets M u c t_r →
            y_r ∉ ({x₀, x₁, x₂} : Finset (Fin M.n)) →
            zhTetFinset t_r = {y_r, x₀, x₁, x₂} →
            z_r ∈ zhTetFinset τ_r →
            let W := Φ_U (kstVertCarrier M u c z_r)
            1 - W 0 - W 1 - W 2 = kstVertCarrier M u c z_r y_r := by
          intro t_r τ_r y_r z_r ht_r hτ_r hy_not ht_s hz_in W
          have hSubT : suppRaw z_r ⊆ {y_r, x₀, x₁, x₂} := by
            rw [← ht_s, ← (hEmitSuppCardAndUnion t_r ht_r ((zhTetFinset τ_r).image suppRaw)
              (by rw [hEmitSuppDef]; exact List.mem_map.mpr ⟨τ_r, hτ_r, rfl⟩)).2]
            intro v hv
            exact Finset.mem_biUnion.mpr ⟨suppRaw z_r, Finset.mem_image_of_mem _ hz_in, hv⟩
          rcases hSimplexMono hSubT (hVertCarrierSimplex z_r) with ⟨_, hsum, hout⟩
          have hSumEq : ∑ v ∈ ({y_r, x₀, x₁, x₂} : Finset (Fin M.n)),
              kstVertCarrier M u c z_r v = 1 := by
            rw [Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hout v hv)]
            exact hsum
          rw [Finset.sum_insert hy_not,
              Finset.sum_insert (by simp [Fin.ne_of_lt hx01, Fin.ne_of_lt hx02]),
              Finset.sum_insert (by simp [Fin.ne_of_lt hx12]),
              Finset.sum_singleton] at hSumEq
          dsimp [W]
          rw [(hΦ_coord _).1, (hΦ_coord _).2.1, (hΦ_coord _).2.2]
          linarith
        have hCopl₁ : pkstTetDetL (Φ_U.comp π₀) τ₁ =
            kstVertCarrier M u c z₁ y₁ *
            (((Φ_U (kstVertCarrier M u c q₁)) 0 - (Φ_U (kstVertCarrier M u c q₀)) 0) *
             ((Φ_U (kstVertCarrier M u c q₂)) 1 - (Φ_U (kstVertCarrier M u c q₀)) 1) -
             ((Φ_U (kstVertCarrier M u c q₁)) 1 - (Φ_U (kstVertCarrier M u c q₀)) 1) *
             ((Φ_U (kstVertCarrier M u c q₂)) 0 - (Φ_U (kstVertCarrier M u c q₀)) 0)) := by
          rw [(hTetDetOfFourthAndFace (Φ_U.comp π₀) τ₁ z₁ q₀ q₁ q₂
                hτ₁_ins4 hτ₁_set).2 hf₁]
          simp only [LinearMap.comp_apply, hIotaSingle]
          rw [hCoplanarDet _ _ _ _ (hSum3U q₀ (by simp)) (hSum3U q₁ (by simp)) (hSum3U q₂ (by simp)),
              hRem4th t₁ τ₁ y₁ z₁ ht₁ hτ₁ hy₁_notU ht₁_set (by rw [hτ₁_set]; simp)]
        have hCopl₂ : pkstTetDetL (Φ_U.comp π₀) τ₂ =
            kstVertCarrier M u c z₂ y₂ *
            (((Φ_U (kstVertCarrier M u c q₁)) 0 - (Φ_U (kstVertCarrier M u c q₀)) 0) *
             ((Φ_U (kstVertCarrier M u c q₂)) 1 - (Φ_U (kstVertCarrier M u c q₀)) 1) -
             ((Φ_U (kstVertCarrier M u c q₁)) 1 - (Φ_U (kstVertCarrier M u c q₀)) 1) *
             ((Φ_U (kstVertCarrier M u c q₂)) 0 - (Φ_U (kstVertCarrier M u c q₀)) 0)) := by
          rw [(hTetDetOfFourthAndFace (Φ_U.comp π₀) τ₂ z₂ q₀ q₁ q₂
                hτ₂_ins4 hτ₂_set).2 hf₂]
          simp only [LinearMap.comp_apply, hIotaSingle]
          rw [hCoplanarDet _ _ _ _ (hSum3U q₀ (by simp)) (hSum3U q₁ (by simp)) (hSum3U q₂ (by simp)),
              hRem4th t₂ τ₂ y₂ z₂ ht₂ hτ₂ hy₂_notU ht₂_set (by rw [hτ₂_set]; simp)]
        have hProdNonneg : 0 ≤ pkstTetDetL (Φ_U.comp π₀) τ₁ * pkstTetDetL (Φ_U.comp π₀) τ₂ := by
          rw [hCopl₁, hCopl₂]
          set D₀₁ : ℝ :=
            ((Φ_U (kstVertCarrier M u c q₁)) 0 - (Φ_U (kstVertCarrier M u c q₀)) 0) *
            ((Φ_U (kstVertCarrier M u c q₂)) 1 - (Φ_U (kstVertCarrier M u c q₀)) 1) -
            ((Φ_U (kstVertCarrier M u c q₁)) 1 - (Φ_U (kstVertCarrier M u c q₀)) 1) *
            ((Φ_U (kstVertCarrier M u c q₂)) 0 - (Φ_U (kstVertCarrier M u c q₀)) 0)
          have hEqSq : (kstVertCarrier M u c z₁ y₁ * D₀₁) * (kstVertCarrier M u c z₂ y₂ * D₀₁) =
              (kstVertCarrier M u c z₁ y₁ * kstVertCarrier M u c z₂ y₂) * (D₀₁ * D₀₁) := by ring
          rw [hEqSq]
          exact mul_nonneg
            (mul_nonneg ((hVertCarrierSimplex z₁).1 y₁) ((hVertCarrierSimplex z₂).1 y₂))
            (mul_self_nonneg D₀₁)
        linarith

  
  have hNegEvalNeg : ∀ (s : Finset (Fin M.n)) (w : Fin M.n → ℝ),
      w ∈ zhSimplexCarrier M.n s →
      (∀ x ∈ s, c < u x) →
      c < pecsLinEval u w := by
    intro s w hw hAllGt
    have hlt := hNegEval (-u) (-c) s w hw (fun x hx => by simp [Pi.neg_apply, hAllGt x hx])
    have hNegEq : pecsLinEval (-u) w = - pecsLinEval u w := by
      dsimp [pecsLinEval]
      simp_rw [neg_mul]
      exact Finset.sum_neg_distrib _
    linarith

  have hBary4Decomp : ∀ (v₀ v₁ v₂ v₃ : Fin M.n) (w : Fin M.n → ℝ),
      ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)).card = 4 →
      w ∈ zhSimplexCarrier M.n {v₀, v₁, v₂, v₃} →
      w = w v₀ • Pi.single v₀ 1 + w v₁ • Pi.single v₁ 1 +
          w v₂ • Pi.single v₂ 1 + w v₃ • Pi.single v₃ 1 ∧
      w v₀ + w v₁ + w v₂ + w v₃ = 1 ∧
      u v₀ * w v₀ + u v₁ * w v₁ + u v₂ * w v₂ + u v₃ * w v₃ = pecsLinEval u w := by
    intro v₀ v₁ v₂ v₃ w hc4 ⟨_, hsum, hout⟩
    rcases (hCard4Iff v₀ v₁ v₂ v₃).mp hc4 with ⟨hv01, hv02, hv03, hv12, hv13, hv23⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = v₀
      · subst hi0; simp [Pi.single_eq_same, Pi.single_eq_of_ne hv01,
          Pi.single_eq_of_ne hv02, Pi.single_eq_of_ne hv03]
      · by_cases hi1 : i = v₁
        · subst hi1; simp [Pi.single_eq_same, Pi.single_eq_of_ne hv01.symm,
            Pi.single_eq_of_ne hv12, Pi.single_eq_of_ne hv13]
        · by_cases hi2 : i = v₂
          · subst hi2; simp [Pi.single_eq_same, Pi.single_eq_of_ne hv02.symm,
              Pi.single_eq_of_ne hv12.symm, Pi.single_eq_of_ne hv23]
          · by_cases hi3 : i = v₃
            · subst hi3; simp [Pi.single_eq_same, Pi.single_eq_of_ne hv03.symm,
                Pi.single_eq_of_ne hv13.symm, Pi.single_eq_of_ne hv23.symm]
            · rw [hout i (by simp [hi0, hi1, hi2, hi3])]
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
    · have hS : ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)), w i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hout i hi)]
        exact hsum
      rw [Finset.sum_insert (by simp [hv01, hv02, hv03]),
          Finset.sum_insert (by simp [hv12, hv13]),
          Finset.sum_insert (by simp [hv23]),
          Finset.sum_singleton] at hS
      linarith
    · dsimp [pecsLinEval]
      have hS : ∑ i ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin M.n)), u i * w i =
          ∑ i : Fin M.n, u i * w i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hout i hi, mul_zero])
      rw [Finset.sum_insert (by simp [hv01, hv02, hv03]),
          Finset.sum_insert (by simp [hv12, hv13]),
          Finset.sum_insert (by simp [hv23]),
          Finset.sum_singleton] at hS
      linarith

  have hBdryImg_cut : (kstIotaCarr M u c) '' (kstCutMan M u c).bdryCarrier =
      {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} := by
    change (⇑(Fintype.linearCombination ℝ (kstVertCarrier M u c))) ''
        {w' : Fin (kstNumVerts M u c) → ℝ |
          ∃ f : Finset (Fin (kstNumVerts M u c)),
            (kstCutMan M u c).isBdryFace f ∧ w' ∈ zhSimplexCarrier (kstNumVerts M u c) f} =
      {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c}
    rw [← hπ₀_def]
    refine Set.Subset.antisymm ?_ ?_
    · rintro w ⟨w', ⟨f, hf_bdry, hw'_f⟩, rfl⟩
      rcases hBdryFwd f hf_bdry with
        ⟨hf_cut, t, ht, τ, hτ, hf_sub⟩ | ⟨f_M, hfM_bdry, hfM_gt, hVerts⟩
      · right
        have hSubVerts : ∀ z ∈ f, kstVertCarrier M u c z ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
          intro z hzf
          have hSubT : suppRaw z ⊆ zhTetFinset t := by
            rw [← (hEmitSuppCardAndUnion t ht ((zhTetFinset τ).image suppRaw)
              (by rw [hEmitSuppDef]; exact List.mem_map.mpr ⟨τ, hτ, rfl⟩)).2]
            intro v hv
            exact Finset.mem_biUnion.mpr
              ⟨suppRaw z, Finset.mem_image_of_mem _ (hf_sub hzf), hv⟩
          exact hSimplexMono hSubT (hVertCarrierSimplex z)
        have hw_t : π₀ w' ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
          rw [hIotaEqSum w']
          exact hSimplexConv f (zhTetFinset t) w' (kstVertCarrier M u c) hw'_f hSubVerts
        refine ⟨⟨t, ht, hw_t⟩, ?_⟩
        rw [hIotaEqSum w']
        have hLinEval : pecsLinEval u (∑ z : Fin (kstNumVerts M u c), w' z • kstVertCarrier M u c z) =
            ∑ z : Fin (kstNumVerts M u c), w' z * pecsLinEval u (kstVertCarrier M u c z) := by
          dsimp [pecsLinEval]
          simp_rw [hSumApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun z _ =>
            Finset.sum_congr rfl (fun i _ => by ring))
        rw [hLinEval]
        have hTermEq : (∑ z : Fin (kstNumVerts M u c), w' z * pecsLinEval u (kstVertCarrier M u c z)) =
            ∑ z : Fin (kstNumVerts M u c), w' z * c := by
          refine Finset.sum_congr rfl (fun z _ => ?_)
          by_cases hzf : z ∈ f
          · rcases hSupp_of_isCut_true z (hf_cut z hzf) with ⟨a, b, ha, hb, _, _, _, hvc⟩
            rw [hvc, (hCutProps u c {a, b} a b ha hb (by simp) (by simp)).2.1]
          · rw [hw'_f.2.2 z hzf, zero_mul, zero_mul]
        rw [hTermEq, ← Finset.sum_mul, hw'_f.2.1, one_mul]
      · left
        have hSubVerts : ∀ z ∈ f, kstVertCarrier M u c z ∈ zhSimplexCarrier M.n f_M := by
          intro z hzf
          rcases hVerts z hzf with ⟨x, hx_fM, hsx, _⟩
          have hSub_fM : suppRaw z ⊆ f_M := by
            rw [hsx]; exact Finset.singleton_subset_iff.mpr hx_fM
          exact hSimplexMono hSub_fM (hVertCarrierSimplex z)
        have hw_fM : π₀ w' ∈ zhSimplexCarrier M.n f_M := by
          rw [hIotaEqSum w']
          exact hSimplexConv f f_M w' (kstVertCarrier M u c) hw'_f hSubVerts
        exact ⟨⟨f_M, hfM_bdry, hw_fM⟩, le_of_lt (hNegEvalNeg f_M _ hw_fM hfM_gt)⟩
    · rintro w (⟨⟨f_M, hfM_bdry, hw_fM⟩, hw_ge⟩ | ⟨⟨t, ht, hw_t⟩, hw_eq⟩)
      · have hex_gt : ∃ x₀ ∈ f_M, c < u x₀ := by
          by_contra hnot
          push_neg at hnot
          have hAllLt : ∀ x ∈ f_M, u x < c := fun x hx =>
            lt_of_le_of_ne (hnot x hx) (hAv x)
          linarith [hNegEval u c f_M w hw_fM hAllLt]
        rcases hBdryRev_orig f_M hfM_bdry hex_gt with ⟨f, hf_bdry, hLift⟩
        rcases hCard3Unpack f_M hfM_bdry.1 with ⟨y₀, y₁, y₂, hy01, hy12, hfM_eq⟩
        have hy02 : y₀ < y₂ := lt_trans hy01 hy12
        rcases hLift y₀ (by rw [hfM_eq]; simp) with ⟨z₀, hz₀_f, _, hvc₀⟩
        rcases hLift y₁ (by rw [hfM_eq]; simp) with ⟨z₁, hz₁_f, _, hvc₁⟩
        rcases hLift y₂ (by rw [hfM_eq]; simp) with ⟨z₂, hz₂_f, _, hvc₂⟩
        let w' : Fin (kstNumVerts M u c) → ℝ :=
          w y₀ • Pi.single z₀ (1 : ℝ) + w y₁ • Pi.single z₁ (1 : ℝ) + w y₂ • Pi.single z₂ (1 : ℝ)
        rcases hw_fM with ⟨hw_nn, hw_sum, hw_out⟩
        have hw_sum3 : w y₀ + w y₁ + w y₂ = 1 := by
          have hS : ∑ i ∈ f_M, w i = 1 := by
            rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw_out i hi)]
            exact hw_sum
          rw [hfM_eq, Finset.sum_insert (by simp [Fin.ne_of_lt hy01, Fin.ne_of_lt hy02]),
              Finset.sum_insert (by simp [Fin.ne_of_lt hy12]),
              Finset.sum_singleton, ← add_assoc] at hS
          exact hS
        have hw'_f : w' ∈ zhSimplexCarrier (kstNumVerts M u c) f := by
          refine ⟨?_, ?_, ?_⟩
          · intro z
            change 0 ≤ w y₀ * (Pi.single z₀ (1 : ℝ) : Fin _ → ℝ) z +
              w y₁ * (Pi.single z₁ (1 : ℝ) : Fin _ → ℝ) z +
              w y₂ * (Pi.single z₂ (1 : ℝ) : Fin _ → ℝ) z
            have hp₀ : 0 ≤ (Pi.single z₀ (1 : ℝ) : Fin _ → ℝ) z := by by_cases h : z = z₀ <;> simp [h]
            have hp₁ : 0 ≤ (Pi.single z₁ (1 : ℝ) : Fin _ → ℝ) z := by by_cases h : z = z₁ <;> simp [h]
            have hp₂ : 0 ≤ (Pi.single z₂ (1 : ℝ) : Fin _ → ℝ) z := by by_cases h : z = z₂ <;> simp [h]
            exact add_nonneg (add_nonneg (mul_nonneg (hw_nn y₀) hp₀) (mul_nonneg (hw_nn y₁) hp₁))
              (mul_nonneg (hw_nn y₂) hp₂)
          · dsimp [w']
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle, mul_one]
            exact hw_sum3
          · intro z hz_not
            have hne0 : z ≠ z₀ := fun h => hz_not (h ▸ hz₀_f)
            have hne1 : z ≠ z₁ := fun h => hz_not (h ▸ hz₁_f)
            have hne2 : z ≠ z₂ := fun h => hz_not (h ▸ hz₂_f)
            dsimp [w']
            simp [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
        refine ⟨w', ⟨f, hf_bdry, hw'_f⟩, ?_⟩
        dsimp [w']
        rw [map_add, map_add, map_smul, map_smul, map_smul,
            hIotaSingle z₀, hIotaSingle z₁, hIotaSingle z₂, hvc₀, hvc₁, hvc₂]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi0 : i = y₀
        · subst hi0; simp [Pi.single_eq_same,
            Pi.single_eq_of_ne (Fin.ne_of_lt hy01), Pi.single_eq_of_ne (Fin.ne_of_lt hy02)]
        · by_cases hi1 : i = y₁
          · subst hi1; simp [Pi.single_eq_same,
              Pi.single_eq_of_ne (Fin.ne_of_gt hy01), Pi.single_eq_of_ne (Fin.ne_of_lt hy12)]
          · by_cases hi2 : i = y₂
            · subst hi2; simp [Pi.single_eq_same,
                Pi.single_eq_of_ne (Fin.ne_of_gt hy02), Pi.single_eq_of_ne (Fin.ne_of_gt hy12)]
            · rw [hw_out i (by rw [hfM_eq]; simp [hi0, hi1, hi2])]
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]
      · have hg_sum : ∀ z : Fin (kstNumVerts M u c), ∑ i : Fin M.n, kstVertCarrier M u c z i = 1 :=
          fun z => (hVertCarrierSimplex z).2.1
        rcases hAB_props t ht with ⟨_, _, hAmem, hBmem, hUnion, _⟩
        rcases hEmitSuppEq t ht with
          ⟨a₀, a₁, a₂, a₃, hA, hB, _, _⟩ |
          ⟨b₀, b₁, b₂, b₃, hA, hB, _, _⟩ |
          ⟨a₀, a₁, a₂, b, hA, hB, ha01, ha12,
            ⟨e₀, e₁, e₂, zb, posPar, he₀, he₁, he₂, _, _, hEmit⟩, _⟩ |
          ⟨a, b₀, b₁, b₂, hA, hB, hb01, hb12,
            ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, hB₂, _, _, _, _, hEmit⟩, _⟩ |
          ⟨a₀, a₁, b₀, b₁, hA, hB, ha01, hb01,
            ⟨B₀, B₁, B₂, T₀, T₁, T₂, posPar, hB₀, hB₁, _, hT₀, hT₁, hT₂, _, hEmit⟩, _⟩
        · exfalso
          have hAllLt : ∀ v ∈ zhTetFinset t, u v < c := by
            intro v hv
            rw [← hUnion, hB, List.toFinset_nil, Finset.union_empty, List.mem_toFinset] at hv
            exact ((hAmem v).mp hv).2
          linarith [hNegEval u c (zhTetFinset t) w hw_t hAllLt]
        · exfalso
          have hAllGt : ∀ v ∈ zhTetFinset t, c < u v := by
            intro v hv
            rw [← hUnion, hA, List.toFinset_nil, Finset.empty_union, List.mem_toFinset] at hv
            exact ((hBmem v).mp hv).2
          linarith [hNegEvalNeg (zhTetFinset t) w hw_t hAllGt]
        · have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
          have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
          have ha₂ := ((hAmem a₂).mp (by rw [hA]; simp)).2
          have hb := ((hBmem b).mp (by rw [hB]; simp)).2
          have hSet : zhTetFinset t = {a₀, a₁, a₂, b} := by
            rw [← hUnion, hA, hB]
            have h1 : ([a₀, a₁, a₂] : List (Fin M.n)).toFinset = {a₀, a₁, a₂} := by ext v; simp
            have h2 : ([b] : List (Fin M.n)).toFinset = {b} := by ext v; simp
            rw [h1, h2]; exact hUnion31 a₀ a₁ a₂ b
          rcases hBary4Decomp a₀ a₁ a₂ b w (hSet ▸ hCard4 t ht) (hSet ▸ hw_t) with
            ⟨hw_vec, hw_s4, hw_ev4⟩
          have hBal : (c - u a₀) * w a₀ + (c - u a₁) * w a₁ + (c - u a₂) * w a₂ =
              (u b - c) * w b := by linear_combination c * hw_s4 - hw_ev4 - hw_eq
          have hBdryFace : (kstCutMan M u c).isBdryFace {e₀, e₁, e₂} :=
            hPureCutFaceBdry t ht (kstOrientFix (e₀, e₁, e₂, zb) posPar) e₀ e₁ e₂
              a₀ b a₁ b a₂ b (by rw [hEmit]; simp)
              (by rw [hOrientFixFinset]; exact hSubTet012 e₀ e₁ e₂ zb)
              he₀ he₁ he₂ ha₀ hb ha₁ hb ha₂ hb
              (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
              (fun h => (Fin.ne_of_lt (lt_trans ha01 ha12)) (Prod.mk.inj h).1)
              (fun h => (Fin.ne_of_lt ha12) (Prod.mk.inj h).1)
          rcases (hCard3Iff e₀ e₁ e₂).mp hBdryFace.1 with ⟨he01, he02, he12⟩
          have hVecEq :
              (((c - u a₀) * w a₀) / (c - u a₀)) • Pi.single a₀ (1 : ℝ) +
              (((c - u a₀) * w a₀) / (u b - c)) • Pi.single b 1 +
              ((((c - u a₁) * w a₁) / (c - u a₁)) • Pi.single a₁ 1 +
               (((c - u a₁) * w a₁) / (u b - c)) • Pi.single b 1) +
              ((((c - u a₂) * w a₂) / (c - u a₂)) • Pi.single a₂ 1 +
               (((c - u a₂) * w a₂) / (u b - c)) • Pi.single b 1) = w := by
            conv_rhs => rw [hw_vec]
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hc0 : c - u a₀ ≠ 0 := ne_of_gt (by linarith)
            have hc1 : c - u a₁ ≠ 0 := ne_of_gt (by linarith)
            have hc2 : c - u a₂ ≠ 0 := ne_of_gt (by linarith)
            have hcb : u b - c ≠ 0 := ne_of_gt (by linarith)
            have hSumB : ((c - u a₀) * w a₀) / (u b - c) +
                ((c - u a₁) * w a₁) / (u b - c) +
                ((c - u a₂) * w a₂) / (u b - c) = w b := by
              rw [← add_div, ← add_div, hBal, mul_div_cancel_left₀ _ hcb]
            rw [mul_div_cancel_left₀ _ hc0, mul_div_cancel_left₀ _ hc1,
                mul_div_cancel_left₀ _ hc2, ← hSumB]
            ring
          rcases hLiftThreeCutEdges u c (zhTetFinset t) (kstVertCarrier M u c)
              e₀ e₁ e₂ a₀ b a₁ b a₂ b
              ((c - u a₀) * w a₀) ((c - u a₁) * w a₁) ((c - u a₂) * w a₂) w
              hg_sum he01 he02 he12 ha₀ hb ha₁ hb ha₂ hb
              (hSupp_cut_idx _ _ he₀).2.2 (hSupp_cut_idx _ _ he₁).2.2 (hSupp_cut_idx _ _ he₂).2.2
              (mul_nonneg (by linarith) (hw_t.1 a₀))
              (mul_nonneg (by linarith) (hw_t.1 a₁))
              (mul_nonneg (by linarith) (hw_t.1 a₂))
              hw_t hVecEq with ⟨w', hw'_f, hw'_eq⟩
          exact ⟨w', ⟨{e₀, e₁, e₂}, hBdryFace, hw'_f⟩, hπ₀_def ▸ hw'_eq⟩
        · have ha := ((hAmem a).mp (by rw [hA]; simp)).2
          have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
          have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
          have hb₂ := ((hBmem b₂).mp (by rw [hB]; simp)).2
          have hSet : zhTetFinset t = {a, b₀, b₁, b₂} := by
            rw [← hUnion, hA, hB]
            have h1 : ([a] : List (Fin M.n)).toFinset = {a} := by ext v; simp
            have h3 : ([b₀, b₁, b₂] : List (Fin M.n)).toFinset = {b₀, b₁, b₂} := by ext v; simp
            rw [h1, h3]; exact hUnion13 a b₀ b₁ b₂
          rcases hBary4Decomp a b₀ b₁ b₂ w (hSet ▸ hCard4 t ht) (hSet ▸ hw_t) with
            ⟨hw_vec, hw_s4, hw_ev4⟩
          have hBal : (u b₀ - c) * w b₀ + (u b₁ - c) * w b₁ + (u b₂ - c) * w b₂ =
              (c - u a) * w a := by linear_combination hw_ev4 + hw_eq - c * hw_s4
          have hBdryFace : (kstCutMan M u c).isBdryFace {B₀, B₁, B₂} :=
            hPureCutFaceBdry t ht (kstOrientFix (B₀, B₁, B₂, T₂) posPar) B₀ B₁ B₂
              a b₀ a b₁ a b₂ (by rw [hEmit]; simp [kstPrism3])
              (by rw [hOrientFixFinset]; exact hSubTet012 B₀ B₁ B₂ T₂)
              hB₀ hB₁ hB₂ ha hb₀ ha hb₁ ha hb₂
              (fun h => (Fin.ne_of_lt hb01) (Prod.mk.inj h).2)
              (fun h => (Fin.ne_of_lt (lt_trans hb01 hb12)) (Prod.mk.inj h).2)
              (fun h => (Fin.ne_of_lt hb12) (Prod.mk.inj h).2)
          rcases (hCard3Iff B₀ B₁ B₂).mp hBdryFace.1 with ⟨hB01, hB02, hB12⟩
          have hVecEq :
              (((u b₀ - c) * w b₀) / (c - u a)) • Pi.single a (1 : ℝ) +
              (((u b₀ - c) * w b₀) / (u b₀ - c)) • Pi.single b₀ 1 +
              ((((u b₁ - c) * w b₁) / (c - u a)) • Pi.single a 1 +
               (((u b₁ - c) * w b₁) / (u b₁ - c)) • Pi.single b₁ 1) +
              ((((u b₂ - c) * w b₂) / (c - u a)) • Pi.single a 1 +
               (((u b₂ - c) * w b₂) / (u b₂ - c)) • Pi.single b₂ 1) = w := by
            conv_rhs => rw [hw_vec]
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hca : c - u a ≠ 0 := ne_of_gt (by linarith)
            have hcb0 : u b₀ - c ≠ 0 := ne_of_gt (by linarith)
            have hcb1 : u b₁ - c ≠ 0 := ne_of_gt (by linarith)
            have hcb2 : u b₂ - c ≠ 0 := ne_of_gt (by linarith)
            have hSumA : ((u b₀ - c) * w b₀) / (c - u a) +
                ((u b₁ - c) * w b₁) / (c - u a) +
                ((u b₂ - c) * w b₂) / (c - u a) = w a := by
              rw [← add_div, ← add_div, hBal, mul_div_cancel_left₀ _ hca]
            rw [mul_div_cancel_left₀ _ hcb0, mul_div_cancel_left₀ _ hcb1,
                mul_div_cancel_left₀ _ hcb2, ← hSumA]
            ring
          rcases hLiftThreeCutEdges u c (zhTetFinset t) (kstVertCarrier M u c)
              B₀ B₁ B₂ a b₀ a b₁ a b₂
              ((u b₀ - c) * w b₀) ((u b₁ - c) * w b₁) ((u b₂ - c) * w b₂) w
              hg_sum hB01 hB02 hB12 ha hb₀ ha hb₁ ha hb₂
              (hSupp_cut_idx _ _ hB₀).2.2 (hSupp_cut_idx _ _ hB₁).2.2 (hSupp_cut_idx _ _ hB₂).2.2
              (mul_nonneg (by linarith) (hw_t.1 b₀))
              (mul_nonneg (by linarith) (hw_t.1 b₁))
              (mul_nonneg (by linarith) (hw_t.1 b₂))
              hw_t hVecEq with ⟨w', hw'_f, hw'_eq⟩
          exact ⟨w', ⟨{B₀, B₁, B₂}, hBdryFace, hw'_f⟩, hπ₀_def ▸ hw'_eq⟩
        · have ha₀ := ((hAmem a₀).mp (by rw [hA]; simp)).2
          have ha₁ := ((hAmem a₁).mp (by rw [hA]; simp)).2
          have hb₀ := ((hBmem b₀).mp (by rw [hB]; simp)).2
          have hb₁ := ((hBmem b₁).mp (by rw [hB]; simp)).2
          have hSet : zhTetFinset t = {a₀, a₁, b₀, b₁} := by
            rw [← hUnion, hA, hB]
            have h1 : ([a₀, a₁] : List (Fin M.n)).toFinset = {a₀, a₁} := by ext v; simp
            have h2 : ([b₀, b₁] : List (Fin M.n)).toFinset = {b₀, b₁} := by ext v; simp
            rw [h1, h2]; exact hUnion22 a₀ a₁ b₀ b₁
          rcases hBary4Decomp a₀ a₁ b₀ b₁ w (hSet ▸ hCard4 t ht) (hSet ▸ hw_t) with
            ⟨hw_vec, hw_s4, hw_ev4⟩
          set r₀ : ℝ := (c - u a₀) * w a₀
          set r₁ : ℝ := (c - u a₁) * w a₁
          set c₀ : ℝ := (u b₀ - c) * w b₀
          set c₁ : ℝ := (u b₁ - c) * w b₁
          have hr₀_nn : 0 ≤ r₀ := mul_nonneg (by linarith) (hw_t.1 a₀)
          have hr₁_nn : 0 ≤ r₁ := mul_nonneg (by linarith) (hw_t.1 a₁)
          have hc₀_nn : 0 ≤ c₀ := mul_nonneg (by linarith) (hw_t.1 b₀)
          have hc₁_nn : 0 ≤ c₁ := mul_nonneg (by linarith) (hw_t.1 b₁)
          have hBal : r₀ + r₁ = c₀ + c₁ := by
            dsimp [r₀, r₁, c₀, c₁]; linear_combination c * hw_s4 - hw_ev4 - hw_eq
          have hca0 : c - u a₀ ≠ 0 := ne_of_gt (by linarith)
          have hca1 : c - u a₁ ≠ 0 := ne_of_gt (by linarith)
          have hcb0 : u b₀ - c ≠ 0 := ne_of_gt (by linarith)
          have hcb1 : u b₁ - c ≠ 0 := ne_of_gt (by linarith)
          by_cases hrc : r₀ ≤ c₀
          · have hBdryFace : (kstCutMan M u c).isBdryFace {B₀, B₁, T₁} :=
              hPureCutFaceBdry t ht (kstOrientFix (B₀, B₁, T₂, T₁) posPar) B₀ B₁ T₁
                a₀ b₀ a₁ b₀ a₁ b₁ (by rw [hEmit]; simp [kstPrism3])
                (by rw [hOrientFixFinset]; exact hSubTet013 B₀ B₁ T₂ T₁)
                hB₀ hB₁ hT₁ ha₀ hb₀ ha₁ hb₀ ha₁ hb₁
                (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
                (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
                (fun h => (Fin.ne_of_lt hb01) (Prod.mk.inj h).2)
            rcases (hCard3Iff B₀ B₁ T₁).mp hBdryFace.1 with ⟨hne01, hne02, hne12⟩
            have hVecEq :
                (r₀ / (c - u a₀)) • Pi.single a₀ (1 : ℝ) + (r₀ / (u b₀ - c)) • Pi.single b₀ 1 +
                (((c₀ - r₀) / (c - u a₁)) • Pi.single a₁ 1 + ((c₀ - r₀) / (u b₀ - c)) • Pi.single b₀ 1) +
                ((c₁ / (c - u a₁)) • Pi.single a₁ 1 + (c₁ / (u b₁ - c)) • Pi.single b₁ 1) = w := by
              conv_rhs => rw [hw_vec]
              ext i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hwa0 : r₀ / (c - u a₀) = w a₀ := mul_div_cancel_left₀ _ hca0
              have hwa1 : (c₀ - r₀) / (c - u a₁) + c₁ / (c - u a₁) = w a₁ := by
                rw [← add_div, show c₀ - r₀ + c₁ = r₁ by linarith]; exact mul_div_cancel_left₀ _ hca1
              have hwb0 : r₀ / (u b₀ - c) + (c₀ - r₀) / (u b₀ - c) = w b₀ := by
                rw [← add_div, show r₀ + (c₀ - r₀) = c₀ by ring]; exact mul_div_cancel_left₀ _ hcb0
              have hwb1 : c₁ / (u b₁ - c) = w b₁ := mul_div_cancel_left₀ _ hcb1
              rw [hwa0, hwb1, ← hwa1, ← hwb0]
              ring
            rcases hLiftThreeCutEdges u c (zhTetFinset t) (kstVertCarrier M u c)
                B₀ B₁ T₁ a₀ b₀ a₁ b₀ a₁ b₁ r₀ (c₀ - r₀) c₁ w
                hg_sum hne01 hne02 hne12 ha₀ hb₀ ha₁ hb₀ ha₁ hb₁
                (hSupp_cut_idx _ _ hB₀).2.2 (hSupp_cut_idx _ _ hB₁).2.2 (hSupp_cut_idx _ _ hT₁).2.2
                hr₀_nn (by linarith) hc₁_nn hw_t hVecEq with ⟨w', hw'_f, hw'_eq⟩
            exact ⟨w', ⟨{B₀, B₁, T₁}, hBdryFace, hw'_f⟩, hπ₀_def ▸ hw'_eq⟩
          · have hBdryFace : (kstCutMan M u c).isBdryFace {B₀, T₀, T₁} :=
              hPureCutFaceBdry t ht (kstOrientFix (B₀, T₀, T₁, T₂) posPar) B₀ T₀ T₁
                a₀ b₀ a₀ b₁ a₁ b₁ (by rw [hEmit]; simp [kstPrism3])
                (by rw [hOrientFixFinset]; exact hSubTet012 B₀ T₀ T₁ T₂)
                hB₀ hT₀ hT₁ ha₀ hb₀ ha₀ hb₁ ha₁ hb₁
                (fun h => (Fin.ne_of_lt hb01) (Prod.mk.inj h).2)
                (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
                (fun h => (Fin.ne_of_lt ha01) (Prod.mk.inj h).1)
            rcases (hCard3Iff B₀ T₀ T₁).mp hBdryFace.1 with ⟨hne01, hne02, hne12⟩
            have hVecEq :
                (c₀ / (c - u a₀)) • Pi.single a₀ (1 : ℝ) + (c₀ / (u b₀ - c)) • Pi.single b₀ 1 +
                (((r₀ - c₀) / (c - u a₀)) • Pi.single a₀ 1 + ((r₀ - c₀) / (u b₁ - c)) • Pi.single b₁ 1) +
                ((r₁ / (c - u a₁)) • Pi.single a₁ 1 + (r₁ / (u b₁ - c)) • Pi.single b₁ 1) = w := by
              conv_rhs => rw [hw_vec]
              ext i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hwa0 : c₀ / (c - u a₀) + (r₀ - c₀) / (c - u a₀) = w a₀ := by
                rw [← add_div, show c₀ + (r₀ - c₀) = r₀ by ring]; exact mul_div_cancel_left₀ _ hca0
              have hwa1 : r₁ / (c - u a₁) = w a₁ := mul_div_cancel_left₀ _ hca1
              have hwb0 : c₀ / (u b₀ - c) = w b₀ := mul_div_cancel_left₀ _ hcb0
              have hwb1 : (r₀ - c₀) / (u b₁ - c) + r₁ / (u b₁ - c) = w b₁ := by
                rw [← add_div, show r₀ - c₀ + r₁ = c₁ by linarith]; exact mul_div_cancel_left₀ _ hcb1
              rw [hwa1, hwb0, ← hwa0, ← hwb1]
              ring
            rcases hLiftThreeCutEdges u c (zhTetFinset t) (kstVertCarrier M u c)
                B₀ T₀ T₁ a₀ b₀ a₀ b₁ a₁ b₁ c₀ (r₀ - c₀) r₁ w
                hg_sum hne01 hne02 hne12 ha₀ hb₀ ha₀ hb₁ ha₁ hb₁
                (hSupp_cut_idx _ _ hB₀).2.2 (hSupp_cut_idx _ _ hT₀).2.2 (hSupp_cut_idx _ _ hT₁).2.2
                hc₀_nn (by linarith) hr₁_nn hw_t hVecEq with ⟨w', hw'_f, hw'_eq⟩
            exact ⟨w', ⟨{B₀, T₀, T₁}, hBdryFace, hw'_f⟩, hπ₀_def ▸ hw'_eq⟩

  
  have hOrigBdryIff : ∀ z : Fin (kstCutMan M u c).n, kstIsCut M u c z = false →
      ∀ b : Fin M.n, (kstIotaCarr M u c) (Pi.single z 1) = Pi.single b 1 →
        ((∃ f : Finset (Fin (kstCutMan M u c).n), (kstCutMan M u c).isBdryFace f ∧ z ∈ f) ↔
         (∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ b ∈ f_M)) := by
    intro (z : Fin (kstNumVerts M u c)) hz b hvc
    have hvc' : π₀ (Pi.single z 1) = Pi.single b 1 := by
      rw [hπ₀_def]; exact hvc
    exact hOrigBdryIff_raw z hz b ((hIotaSingle z).symm.trans hvc')

  exact ⟨hFaceMult_cut, hNoClash_cut, hBdryImg_cut, hCutIsBdry, hOrigBdryIff⟩


theorem ssbc_interior_isolated_halfspace_prism_cut : ∀ (M : ZHCombMan3) (u : Fin M.n → ℝ) (c : ℝ),
      IsSSBCCombStarAffineMan3 M →
      (∀ v : Fin M.n, u v ≠ c) →
      (∀ t ∈ M.tets,
        (∃ v₁ ∈ zhTetFinset t, u v₁ < c) →
        (∃ v₂ ∈ zhTetFinset t, c < u v₂) →
        ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M.n), M.isBdryFace f → v ∉ f) →
      (∃ w₀ ∈ M.carrier, c < pecsLinEval u w₀) →
      ∃ (M_cut : ZHCombMan3) (π_cut : (Fin M_cut.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ)),
        IsSSBCCombStarAffineMan3 M_cut ∧
        Set.InjOn π_cut M_cut.carrier ∧
        π_cut '' M_cut.carrier = {w ∈ M.carrier | c ≤ pecsLinEval u w} ∧
        π_cut '' M_cut.bdryCarrier =
          {w ∈ M.bdryCarrier | c ≤ pecsLinEval u w} ∪ {w ∈ M.carrier | pecsLinEval u w = c} ∧
        (∀ t' ∈ M_cut.tets, ∃ t ∈ M.tets,
          π_cut '' zhSimplexCarrier M_cut.n (zhTetFinset t') ⊆
            zhSimplexCarrier M.n (zhTetFinset t)) :=
by
  intro M u c hM hAv hIso hSuper
  rcases hM with ⟨_, hNodup_M, hCard4_M, hNoOrph_M, hFaceMult_M, hNoClash_M, hStars_M⟩

  let M_cut : ZHCombMan3 := kstCutMan M u c
  let π_cut : (Fin M_cut.n → ℝ) →ₗ[ℝ] (Fin M.n → ℝ) := kstIotaCarr M u c

  obtain ⟨hNe_cut, hNodup_cut, hCard4_cut, hNoOrph_cut, hRef_cut,
      hInj_cut, hCarr_cut, hOrigLift, hCutLift⟩ :=
    ssbc_kst_carrier_bij_and_star_lift_criteria M u c
      hNodup_M hCard4_M hNoOrph_M hAv hSuper

  obtain ⟨hFaceMult_cut, hNoClash_cut, hBdry_cut, hCutIsBdry, hOrigBdryIff⟩ :=
    ssbc_kst_faces_bdry_and_orientation M u c
      hNodup_M hCard4_M hNoOrph_M hFaceMult_M hNoClash_M hAv hIso

  
  have hSingleSimp : ∀ {k : ℕ} {s : Finset (Fin k)} {v : Fin k},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier k s := by
    intro k s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = v <;> simp [h]
    · simp
    · intro i hi
      have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hSumSingle : ∀ {k : ℕ} (v : Fin k), ∑ i : Fin k, (Pi.single v 1 : Fin k → ℝ) i = 1 := by
    intro k v
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  have hBdrySubCarr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hne : (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
      intro hnil; rw [hnil] at hlen; exact Nat.zero_ne_one hlen
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at ht_mem
    exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (ht_mem.2 hif))⟩

  have hStarSubCarr : ∀ (K : ZHCombMan3) (v : Fin K.n), K.closedStar v ⊆ K.carrier :=
    fun _ _ _ ⟨t, ht, _, hw⟩ => ⟨t, ht, hw⟩

  have hCompSimp : ∀ (k : ℕ) (s : Finset (Fin k)), IsCompact (zhSimplexCarrier k s) := by
    intro k s
    have hClosed : IsClosed (zhSimplexCarrier k s) := by
      have h1 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, 0 ≤ w i} := by
        rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin k → ℝ | ∑ i : Fin k, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, i ∉ s → w i = 0} := by
        rw [Set.setOf_forall]
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ s
        · have hEq : {w : Fin k → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hEq]; exact isClosed_univ
        · have hEq : {w : Fin k → ℝ | i ∉ s → w i = 0} = {w : Fin k → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq]; exact isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

  have hCompStar : ∀ (K : ZHCombMan3) (v : Fin K.n), IsCompact (K.closedStar v) := by
    intro K v
    let S_tets := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
    have hEq : K.closedStar v = ⋃ t ∈ S_tets, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w
      simp only [ZHCombMan3.closedStar, Set.mem_setOf_eq, Set.mem_iUnion, S_tets,
        List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, hv, hw⟩; exact ⟨t, ⟨ht, hv⟩, hw⟩
      · rintro ⟨t, ⟨ht, hv⟩, hw⟩; exact ⟨t, ht, hv, hw⟩
    rw [hEq]
    exact S_tets.finite_toSet.isCompact_biUnion fun t _ => hCompSimp K.n (zhTetFinset t)

  have hLinComp : ∀ {m k : ℕ} (Φ : (Fin m → ℝ) →ₗ[ℝ] R3) (π : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ))
      (w' : Fin k → ℝ),
      (∑ i : Fin k, w' i • Φ (π (Pi.single i 1))) = Φ (π w') := by
    intro m k Φ π w'
    have hw_sum : w' = ∑ i : Fin k, w' i • Pi.single i (1 : ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hw_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [π.map_smul, Φ.map_smul]

  have hEvalSingle : ∀ {k : ℕ} (f : Fin k → ℝ) (v : Fin k),
      pecsLinEval f (Pi.single v 1) = f v := by
    intro k f v
    dsimp [pecsLinEval]
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  have hEvalAdd : ∀ {k : ℕ} (f w₁ w₂ : Fin k → ℝ),
      pecsLinEval f (w₁ + w₂) = pecsLinEval f w₁ + pecsLinEval f w₂ := by
    intro k f w₁ w₂
    dsimp [pecsLinEval]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

  have hEvalSmul : ∀ {k : ℕ} (f : Fin k → ℝ) (r : ℝ) (w : Fin k → ℝ),
      pecsLinEval f (r • w) = r * pecsLinEval f w := by
    intro k f r w
    dsimp [pecsLinEval]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

  have hEvalGtOfAllGt : ∀ {s : Finset (Fin M.n)} {w : Fin M.n → ℝ},
      w ∈ zhSimplexCarrier M.n s → (∀ x ∈ s, c < u x) → c < pecsLinEval u w := by
    intro s w ⟨hw0, hw1, hwsupp⟩ hall
    have hsum_s : ∑ x ∈ s, w x = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ s) fun x _ hx => hwsupp x hx
    have hex_pos : ∃ x₀ ∈ s, 0 < w x₀ := by
      by_contra hnot
      push_neg at hnot
      have hzero : ∑ x ∈ s, w x = 0 :=
        Finset.sum_eq_zero fun x hx => le_antisymm (hnot x hx) (hw0 x)
      linarith
    rcases hex_pos with ⟨x₀, hx₀_s, hwx₀_pos⟩
    have heval_s : pecsLinEval u w = ∑ x ∈ s, u x * w x := by
      dsimp [pecsLinEval]
      exact (Finset.sum_subset (Finset.subset_univ s) fun x _ hx => by
        rw [hwsupp x hx, mul_zero]).symm
    have hdiff : pecsLinEval u w - c = ∑ x ∈ s, (u x - c) * w x := by
      rw [heval_s]
      calc (∑ x ∈ s, u x * w x) - c
          = (∑ x ∈ s, u x * w x) - c * (∑ x ∈ s, w x) := by rw [hsum_s, mul_one]
        _ = (∑ x ∈ s, u x * w x) - ∑ x ∈ s, c * w x := by rw [Finset.mul_sum]
        _ = ∑ x ∈ s, (u x - c) * w x := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
    have hterm_pos : 0 < (u x₀ - c) * w x₀ :=
      mul_pos (sub_pos.mpr (hall x₀ hx₀_s)) hwx₀_pos
    have hle_sum : (u x₀ - c) * w x₀ ≤ ∑ x ∈ s, (u x - c) * w x :=
      Finset.single_le_sum
        (fun x hx => mul_nonneg (le_of_lt (sub_pos.mpr (hall x hx))) (hw0 x)) hx₀_s
    linarith

  let coord3 : Fin 3 → (R3 →ₗ[ℝ] ℝ) := fun j => {
    toFun := fun x => x j
    map_add' := fun x y => by simp [PiLp.add_apply]
    map_smul' := fun r x => by simp [PiLp.smul_apply, smul_eq_mul]
  }

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext j; fin_cases j
    · exact h0
    · exact h1
    · exact h2

  have hMk0 : ∀ a₀ a₁ a₂ : ℝ, (BraidClosure.mkR3 a₀ a₁ a₂) 0 = a₀ := by
    intro a₀ a₁ a₂; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a₀ a₁ a₂ : ℝ, (BraidClosure.mkR3 a₀ a₁ a₂) 1 = a₁ := by
    intro a₀ a₁ a₂; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a₀ a₁ a₂ : ℝ, (BraidClosure.mkR3 a₀ a₁ a₂) 2 = a₂ := by
    intro a₀ a₁ a₂; simp [BraidClosure.mkR3]

  refine ⟨M_cut, π_cut,
    ⟨hNe_cut, hNodup_cut, hCard4_cut, hNoOrph_cut, hFaceMult_cut, hNoClash_cut, ?_⟩,
    hInj_cut, hCarr_cut, hBdry_cut, hRef_cut⟩

  
  intro z
  cases hCut : kstIsCut M u c z
  · 
    obtain ⟨b, hb_gt, hz_pi, hStarToTet, hLiftUncut, hLiftOsc⟩ := hOrigLift z hCut
    rcases hStars_M b with ⟨starPos_b, hb0, hInj_b, hInt_b, hBdry_b⟩
    let L_b : (Fin M.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ starPos_b
    have hLb_apply : ∀ w : Fin M.n → ℝ, L_b w = ∑ i : Fin M.n, w i • starPos_b i :=
      Fintype.linearCombination_apply ℝ starPos_b
    have hLb_single : ∀ v : Fin M.n, L_b (Pi.single v 1) = starPos_b v := by
      intro v
      dsimp [L_b]
      rw [Fintype.linearCombination_apply_single, one_smul]
    have hInj_Lb : Set.InjOn L_b (M.closedStar b) := by
      intro x₁ hx₁ x₂ hx₂ hxEq
      rw [hLb_apply, hLb_apply] at hxEq
      exact hInj_b hx₁ hx₂ hxEq
    let starPos_z : Fin M_cut.n → R3 := fun i => L_b (π_cut (Pi.single i 1))
    have hMapEq : ∀ w' : Fin M_cut.n → ℝ,
        (∑ i : Fin M_cut.n, w' i • starPos_z i) = L_b (π_cut w') :=
      hLinComp L_b π_cut
    have hMapsStar : ∀ w' ∈ M_cut.closedStar z, π_cut w' ∈ M.closedStar b := by
      intro w' hw'
      rcases hStarToTet w' hw' with ⟨t, ht, hb_t, hwt⟩
      exact ⟨t, ht, hb_t, hwt⟩
    refine ⟨starPos_z, ?_, ?_, ?_, ?_⟩
    · 
      dsimp [starPos_z]
      rw [hz_pi, hLb_single, hb0]
    · 
      intro w'₁ hw'₁ w'₂ hw'₂ hEq
      dsimp only at hEq
      rw [hMapEq w'₁, hMapEq w'₂] at hEq
      have hπ_eq : π_cut w'₁ = π_cut w'₂ :=
        hInj_Lb (hMapsStar w'₁ hw'₁) (hMapsStar w'₂ hw'₂) hEq
      exact hInj_cut (hStarSubCarr M_cut z hw'₁) (hStarSubCarr M_cut z hw'₂) hπ_eq
    · 
      intro hNoBdry_z
      have hNoBdry_b : ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → b ∉ f_M := by
        intro f_M hf_M hb_fM
        rcases (hOrigBdryIff z hCut b hz_pi).mpr ⟨f_M, hf_M, hb_fM⟩ with ⟨f, hf, hz_f⟩
        exact hNoBdry_z f hf hz_f
      obtain ⟨ε₀, hε₀, hBall₀⟩ := hInt_b hNoBdry_b
      let K_bad : Set (Fin M.n → ℝ) :=
        M.closedStar b ∩
          {w : Fin M.n → ℝ | w b * (u b - c) ≤ ∑ x : Fin M.n, w x * max 0 (c - u x)}
      have hClosed_ineq :
          IsClosed {w : Fin M.n → ℝ | w b * (u b - c) ≤ ∑ x : Fin M.n, w x * max 0 (c - u x)} :=
        isClosed_le ((continuous_apply b).mul continuous_const)
          (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)
      have hComp_Kbad : IsCompact K_bad :=
        IsCompact.of_isClosed_subset (hCompStar M b)
          ((hCompStar M b).isClosed.inter hClosed_ineq) Set.inter_subset_left
      have hComp_Img : IsCompact (L_b '' K_bad) :=
        hComp_Kbad.image (LinearMap.continuous_of_finiteDimensional L_b)
      have hOpen_compl : IsOpen (L_b '' K_bad)ᶜ := hComp_Img.isClosed.isOpen_compl
      have hZero_not_mem : (0 : R3) ∉ L_b '' K_bad := by
        rintro ⟨w, ⟨hw_star, hw_ineq⟩, hw_zero⟩
        rcases hNoOrph_M b with ⟨t_b, ht_b, hb_tb⟩
        have hSingle_star : (Pi.single b 1 : Fin M.n → ℝ) ∈ M.closedStar b :=
          ⟨t_b, ht_b, hb_tb, hSingleSimp hb_tb⟩
        have hLb_b0 : L_b (Pi.single b 1) = 0 := by rw [hLb_single, hb0]
        have hw_eq : w = (Pi.single b 1 : Fin M.n → ℝ) := by
          apply hInj_Lb hw_star hSingle_star
          rw [hw_zero, hLb_b0]
        subst hw_eq
        change ((Pi.single b 1 : Fin M.n → ℝ) b) * (u b - c) ≤
          ∑ x : Fin M.n, ((Pi.single b 1 : Fin M.n → ℝ) x) * max 0 (c - u x) at hw_ineq
        rw [Finset.sum_eq_single b] at hw_ineq
        · simp only [Pi.single_eq_same, one_mul] at hw_ineq
          have hmax0 : max (0 : ℝ) (c - u b) = 0 := max_eq_left (by linarith)
          linarith
        · intro x _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ b))
      obtain ⟨r₁, hr₁, hBall_r₁⟩ := Metric.isOpen_iff.mp hOpen_compl 0 hZero_not_mem
      refine ⟨min ε₀ r₁, lt_min hε₀ hr₁, ?_⟩
      intro y hy
      have hy_ε₀ : y ∈ Metric.ball (0 : R3) ε₀ :=
        Metric.ball_subset_ball (min_le_left ε₀ r₁) hy
      have hy_r₁ : y ∈ Metric.ball (0 : R3) r₁ :=
        Metric.ball_subset_ball (min_le_right ε₀ r₁) hy
      obtain ⟨w, hw_star, hw_eq⟩ := hBall₀ hy_ε₀
      dsimp only at hw_eq
      rw [← hLb_apply] at hw_eq
      have hw_not_bad : w ∉ K_bad := by
        intro hbad
        exact hBall_r₁ hy_r₁ ⟨w, hbad, hw_eq⟩
      have h_strict : (∑ x : Fin M.n, w x * max 0 (c - u x)) < w b * (u b - c) := by
        by_contra hnot
        exact hw_not_bad ⟨hw_star, le_of_not_gt hnot⟩
      rcases hw_star with ⟨t, ht, hb_t, hw_t⟩
      obtain ⟨w', hw'_star, hw'_pi⟩ := hLiftOsc t ht hb_t w hw_t h_strict
      refine ⟨w', hw'_star, ?_⟩
      dsimp only
      rw [hMapEq, hw'_pi, hw_eq]
    · 
      intro hExBdry_z
      have hExBdry_b : ∃ f_M : Finset (Fin M.n), M.isBdryFace f_M ∧ b ∈ f_M :=
        (hOrigBdryIff z hCut b hz_pi).mp hExBdry_z
      obtain ⟨hPos_b, hZero_b, ⟨ε₀, hε₀, hHalfBall₀⟩⟩ := hBdry_b hExBdry_b
      have hStarAllAbove : ∀ t ∈ M.tets, b ∈ zhTetFinset t → ∀ x ∈ zhTetFinset t, c < u x := by
        rcases hExBdry_b with ⟨f_M, hf_M, hb_fM⟩
        intro t ht hb_t x hx
        by_contra hnot
        have hux_lt : u x < c := lt_of_le_of_ne (le_of_not_gt hnot) (hAv x)
        exact hIso t ht ⟨x, hx, hux_lt⟩ ⟨b, hb_t, hb_gt⟩ b hb_t f_M hf_M hb_fM
      refine ⟨?_, ?_, ε₀, hε₀, ?_⟩
      · intro w' hw'
        dsimp only
        rw [hMapEq, hLb_apply]
        exact hPos_b (π_cut w') (hMapsStar w' hw')
      · intro w' hw'
        dsimp only
        rw [hMapEq, hLb_apply, hZero_b (π_cut w') (hMapsStar w' hw')]
        rcases hStarToTet w' hw' with ⟨t, ht, hb_t, hwt⟩
        have hgt_eval : c < pecsLinEval u (π_cut w') :=
          hEvalGtOfAllGt hwt (hStarAllAbove t ht hb_t)
        constructor
        · intro hπ_bdry
          have hmem_img : π_cut w' ∈ π_cut '' M_cut.bdryCarrier := by
            rw [hBdry_cut]
            exact Or.inl ⟨hπ_bdry, le_of_lt hgt_eval⟩
          rcases hmem_img with ⟨w'', hw''_bdry, hw''_eq⟩
          have heq : w' = w'' :=
            hInj_cut (hStarSubCarr M_cut z hw') (hBdrySubCarr M_cut hw''_bdry) hw''_eq.symm
          exact heq ▸ hw''_bdry
        · intro hw'_bdry
          have hmem_img : π_cut w' ∈ π_cut '' M_cut.bdryCarrier :=
            Set.mem_image_of_mem _ hw'_bdry
          rw [hBdry_cut] at hmem_img
          rcases hmem_img with ⟨hπ_bdry, _⟩ | ⟨_, heq_c⟩
          · exact hπ_bdry
          · linarith
      · rintro x ⟨hx_norm, hx2⟩
        obtain ⟨w, hw_star, hw_eq⟩ := hHalfBall₀ ⟨hx_norm, hx2⟩
        rcases hw_star with ⟨t, ht, hb_t, hw_t⟩
        obtain ⟨w', hw'_star, hw'_pi⟩ :=
          hLiftUncut t ht hb_t (hStarAllAbove t ht hb_t) w hw_t
        refine ⟨w', hw'_star, ?_⟩
        dsimp only
        rw [hMapEq, hw'_pi, hLb_apply]
        exact hw_eq

  · 
    obtain ⟨a, b, ha_lt, hb_gt, ⟨t₀, ht₀, ha_t₀, hb_t₀⟩, hz_pi, hStarToTet, hLiftCut⟩ :=
      hCutLift z hCut
    have hExBdry_z : ∃ f : Finset (Fin M_cut.n), M_cut.isBdryFace f ∧ z ∈ f :=
      hCutIsBdry z hCut
    have hNoBdry_a : ∀ f_M : Finset (Fin M.n), M.isBdryFace f_M → a ∉ f_M :=
      hIso t₀ ht₀ ⟨a, ha_t₀, ha_lt⟩ ⟨b, hb_t₀, hb_gt⟩ a ha_t₀
    rcases hStars_M a with ⟨starPos_a, ha0, hInj_a, hInt_a, _⟩
    obtain ⟨ε_a, hε_a, hBall_a⟩ := hInt_a hNoBdry_a
    let L_a : (Fin M.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ starPos_a
    have hLa_apply : ∀ w : Fin M.n → ℝ, L_a w = ∑ i : Fin M.n, w i • starPos_a i :=
      Fintype.linearCombination_apply ℝ starPos_a
    have hLa_single : ∀ v : Fin M.n, L_a (Pi.single v 1) = starPos_a v := by
      intro v
      dsimp [L_a]
      rw [Fintype.linearCombination_apply_single, one_smul]
    have hInj_La : Set.InjOn L_a (M.closedStar a) := by
      intro x₁ hx₁ x₂ hx₂ hxEq
      rw [hLa_apply, hLa_apply] at hxEq
      exact hInj_a hx₁ hx₂ hxEq
    have hLa_a0 : L_a (Pi.single a 1) = 0 := by rw [hLa_single, ha0]
    have hab_ne : a ≠ b := fun h => by subst h; linarith

    
    have hStarEvalGe : ∀ w' ∈ M_cut.closedStar z, c ≤ pecsLinEval u (π_cut w') := by
      intro w' hw'
      have hmem : π_cut w' ∈ π_cut '' M_cut.carrier :=
        Set.mem_image_of_mem _ (hStarSubCarr M_cut z hw')
      rw [hCarr_cut] at hmem
      exact hmem.2

    have hStarBdryIff : ∀ w' ∈ M_cut.closedStar z,
        pecsLinEval u (π_cut w') = c ↔ w' ∈ M_cut.bdryCarrier := by
      intro w' hw'
      rcases hStarToTet w' hw' with ⟨t, ht, ha_t, hb_t, hwt⟩
      constructor
      · intro heq_c
        have hmem_img : π_cut w' ∈ π_cut '' M_cut.bdryCarrier := by
          rw [hBdry_cut]
          exact Or.inr ⟨⟨t, ht, hwt⟩, heq_c⟩
        rcases hmem_img with ⟨w'', hw''_bdry, hw''_eq⟩
        have heq : w' = w'' :=
          hInj_cut (hStarSubCarr M_cut z hw') (hBdrySubCarr M_cut hw''_bdry) hw''_eq.symm
        exact heq ▸ hw''_bdry
      · intro hw'_bdry
        have hmem_img : π_cut w' ∈ π_cut '' M_cut.bdryCarrier :=
          Set.mem_image_of_mem _ hw'_bdry
        rw [hBdry_cut] at hmem_img
        rcases hmem_img with ⟨⟨f_M, hf_M, hwf_M⟩, _⟩ | ⟨_, heq_c⟩
        · exfalso
          have hex_pos : ∃ v₀ : Fin M.n, 0 < (π_cut w') v₀ := by
            by_contra hnot
            push_neg at hnot
            have hzero : ∑ i : Fin M.n, (π_cut w') i = 0 :=
              Finset.sum_eq_zero fun i _ => le_antisymm (hnot i) (hwt.1 i)
            linarith [hwt.2.1]
          rcases hex_pos with ⟨v₀, hv₀_pos⟩
          have hv₀_t : v₀ ∈ zhTetFinset t := by
            by_contra hnot_t
            linarith [hwt.2.2 v₀ hnot_t]
          have hv₀_fM : v₀ ∈ f_M := by
            by_contra hnot_fM
            linarith [hwf_M.2.2 v₀ hnot_fM]
          exact hIso t ht ⟨a, ha_t, ha_lt⟩ ⟨b, hb_t, hb_gt⟩ v₀ hv₀_t f_M hf_M hv₀_fM
        · exact heq_c

    
    let dot3 : R3 → R3 → ℝ := fun x y => x 0 * y 0 + x 1 * y 1 + x 2 * y 2
    let normSq3 : R3 → ℝ := fun x => dot3 x x
    have hDot_add_right : ∀ x y₁ y₂ : R3, dot3 x (y₁ + y₂) = dot3 x y₁ + dot3 x y₂ := by
      intro x y₁ y₂; dsimp [dot3]; ring
    have hDot_sub_right : ∀ x y₁ y₂ : R3, dot3 x (y₁ - y₂) = dot3 x y₁ - dot3 x y₂ := by
      intro x y₁ y₂; dsimp [dot3]; ring
    have hDot_smul_right : ∀ (x : R3) (r : ℝ) (y : R3), dot3 x (r • y) = r * dot3 x y := by
      intro x r y; dsimp [dot3]; ring
    have hDot_zero_right : ∀ x : R3, dot3 x 0 = 0 := by
      intro x; dsimp [dot3]; simp

    let Q_b : R3 := starPos_a b
    have hLa_b : L_a (Pi.single b 1) = Q_b := hLa_single b
    have hQb_ne : Q_b ≠ 0 := by
      intro hQ0
      have ha_star : (Pi.single a 1 : Fin M.n → ℝ) ∈ M.closedStar a :=
        ⟨t₀, ht₀, ha_t₀, hSingleSimp ha_t₀⟩
      have hb_star : (Pi.single b 1 : Fin M.n → ℝ) ∈ M.closedStar a :=
        ⟨t₀, ht₀, ha_t₀, hSingleSimp hb_t₀⟩
      have heq_ab : (Pi.single b 1 : Fin M.n → ℝ) = (Pi.single a 1 : Fin M.n → ℝ) := by
        apply hInj_La hb_star ha_star
        rw [hLa_b, hQ0, hLa_a0]
      have h10 := congrFun heq_ab a
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne] at h10

    have hNormQ_pos : 0 < normSq3 Q_b := by
      dsimp [normSq3, dot3]
      by_contra hle
      have h0 : Q_b 0 = 0 := by nlinarith [sq_nonneg (Q_b 0), sq_nonneg (Q_b 1), sq_nonneg (Q_b 2)]
      have h1 : Q_b 1 = 0 := by nlinarith [sq_nonneg (Q_b 0), sq_nonneg (Q_b 1), sq_nonneg (Q_b 2)]
      have h2 : Q_b 2 = 0 := by nlinarith [sq_nonneg (Q_b 0), sq_nonneg (Q_b 1), sq_nonneg (Q_b 2)]
      apply hQb_ne
      ext j; fin_cases j
      · exact h0
      · exact h1
      · exact h2

    have hOrthoFrame : ∃ u₁ u₂ : R3,
        0 < normSq3 u₁ ∧ 0 < normSq3 u₂ ∧
        dot3 u₁ Q_b = 0 ∧ dot3 u₂ Q_b = 0 ∧ dot3 u₁ u₂ = 0 ∧
        ∀ x : R3, x = (dot3 Q_b x / normSq3 Q_b) • Q_b +
          (dot3 u₁ x / normSq3 u₁) • u₁ + (dot3 u₂ x / normSq3 u₂) • u₂ := by
      by_cases hQ01 : Q_b 0 = 0 ∧ Q_b 1 = 0
      · rcases hQ01 with ⟨hQ0, hQ1⟩
        have hQ2_ne : Q_b 2 ≠ 0 := by
          intro hQ2
          apply hQb_ne
          ext j; fin_cases j
          · exact hQ0
          · exact hQ1
          · exact hQ2
        refine ⟨BraidClosure.mkR3 1 0 0, BraidClosure.mkR3 0 1 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [normSq3, dot3]; simp [BraidClosure.mkR3]
        · dsimp [normSq3, dot3]; simp [BraidClosure.mkR3]
        · dsimp [dot3]; simp [BraidClosure.mkR3, hQ0]
        · dsimp [dot3]; simp [BraidClosure.mkR3, hQ1]
        · dsimp [dot3]; simp [BraidClosure.mkR3]
        · intro x
          have hNormQ_eq : normSq3 Q_b = Q_b 2 * Q_b 2 := by
            dsimp [normSq3, dot3]; rw [hQ0, hQ1]; ring
          have hNormE1 : normSq3 (BraidClosure.mkR3 1 0 0) = 1 := by
            dsimp [normSq3, dot3]; rw [hMk0, hMk1, hMk2]; ring
          have hNormE2 : normSq3 (BraidClosure.mkR3 0 1 0) = 1 := by
            dsimp [normSq3, dot3]; rw [hMk0, hMk1, hMk2]; ring
          rw [hNormQ_eq, hNormE1, hNormE2]
          refine hR3_ext ?_ ?_ ?_
          · simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hMk0, hMk1, hMk2, hQ0, hQ1]
            field_simp [hQ2_ne]; ring
          · simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hMk0, hMk1, hMk2, hQ0, hQ1]
            field_simp [hQ2_ne]; ring
          · simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hMk0, hMk1, hMk2, hQ0, hQ1]
            field_simp [hQ2_ne]; ring
      · have hs_xy : 0 < (Q_b 0) ^ 2 + (Q_b 1) ^ 2 := by
          by_contra hle
          apply hQ01
          exact ⟨by nlinarith [sq_nonneg (Q_b 0), sq_nonneg (Q_b 1)],
                 by nlinarith [sq_nonneg (Q_b 0), sq_nonneg (Q_b 1)]⟩
        let u₁_c : R3 := BraidClosure.mkR3 (-Q_b 1) (Q_b 0) 0
        let u₂_c : R3 :=
          BraidClosure.mkR3 (-Q_b 0 * Q_b 2) (-Q_b 1 * Q_b 2) ((Q_b 0) ^ 2 + (Q_b 1) ^ 2)
        have hNorm1_eq : normSq3 u₁_c = (Q_b 0) ^ 2 + (Q_b 1) ^ 2 := by
          dsimp [normSq3, dot3, u₁_c]; simp [BraidClosure.mkR3]; ring
        have hNorm2_eq : normSq3 u₂_c = ((Q_b 0) ^ 2 + (Q_b 1) ^ 2) * normSq3 Q_b := by
          dsimp [normSq3, dot3, u₂_c]; simp [BraidClosure.mkR3]; ring
        refine ⟨u₁_c, u₂_c, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hNorm1_eq]; exact hs_xy
        · rw [hNorm2_eq]; exact mul_pos hs_xy hNormQ_pos
        · dsimp [dot3, u₁_c]; simp [BraidClosure.mkR3]; ring
        · dsimp [dot3, u₂_c]; simp [BraidClosure.mkR3]; ring
        · dsimp [dot3, u₁_c, u₂_c]; simp [BraidClosure.mkR3]; ring
        · intro x
          have hs_ne : (Q_b 0) ^ 2 + (Q_b 1) ^ 2 ≠ 0 := ne_of_gt hs_xy
          have hN_ne : (Q_b 0) ^ 2 + (Q_b 1) ^ 2 + (Q_b 2) ^ 2 ≠ 0 := by
            have h := ne_of_gt hNormQ_pos
            dsimp [normSq3, dot3] at h
            linarith
          have hN_eq : normSq3 Q_b = (Q_b 0) ^ 2 + (Q_b 1) ^ 2 + (Q_b 2) ^ 2 := by
            dsimp [normSq3, dot3]; ring
          rw [hNorm1_eq, hNorm2_eq, hN_eq]
          refine hR3_ext ?_ ?_ ?_
          · simp only [dot3, u₁_c, u₂_c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hMk0, hMk1, hMk2]
            field_simp [hs_ne, hN_ne]; ring
          · simp only [dot3, u₁_c, u₂_c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hMk0, hMk1, hMk2]
            field_simp [hs_ne, hN_ne]; ring
          · simp only [dot3, u₁_c, u₂_c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              hMk0, hMk1, hMk2]
            field_simp [hs_ne, hN_ne]; ring

    obtain ⟨u₁, u₂, hU1_pos, hU2_pos, hDot_u1Q, hDot_u2Q, hDot_u12, hExpand⟩ := hOrthoFrame

    
    let g_pos : Fin M.n → R3 := fun x =>
      BraidClosure.mkR3 (dot3 u₁ (starPos_a x)) (dot3 u₂ (starPos_a x)) (u x - c)
    let G_raw : (Fin M.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ g_pos
    have hGraw_apply : ∀ w : Fin M.n → ℝ, G_raw w = ∑ x : Fin M.n, w x • g_pos x :=
      Fintype.linearCombination_apply ℝ g_pos

    have hGraw_coords : ∀ w : Fin M.n → ℝ,
        (G_raw w) 0 = dot3 u₁ (L_a w) ∧
        (G_raw w) 1 = dot3 u₂ (L_a w) ∧
        (G_raw w) 2 = pecsLinEval u w - (∑ x : Fin M.n, w x) * c := by
      intro w
      have hGraw_coord : ∀ j : Fin 3, (G_raw w) j = ∑ x : Fin M.n, w x * (g_pos x) j := by
        intro j
        change coord3 j (G_raw w) = _
        rw [hGraw_apply, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      have hLa_coord : ∀ j : Fin 3, (L_a w) j = ∑ x : Fin M.n, w x * (starPos_a x) j := by
        intro j
        change coord3 j (L_a w) = _
        rw [hLa_apply, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul]; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hGraw_coord 0]
        dsimp [dot3, g_pos]
        simp only [hMk0, hLa_coord 0, hLa_coord 1, hLa_coord 2,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      · rw [hGraw_coord 1]
        dsimp [dot3, g_pos]
        simp only [hMk1, hLa_coord 0, hLa_coord 1, hLa_coord 2,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      · rw [hGraw_coord 2]
        dsimp [pecsLinEval, g_pos]
        simp only [hMk2, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring

    let starPos_z : Fin M_cut.n → R3 := fun i => G_raw (π_cut (Pi.single i 1))
    have hMapEq : ∀ w' : Fin M_cut.n → ℝ,
        (∑ i : Fin M_cut.n, w' i • starPos_z i) = G_raw (π_cut w') :=
      hLinComp G_raw π_cut

    have hΔu_pos : 0 < u b - u a := by linarith
    have hΔu_ne : u b - u a ≠ 0 := ne_of_gt hΔu_pos

    refine ⟨starPos_z, ?_, ?_, ?_, ?_⟩
    · 
      dsimp [starPos_z]
      have hz_sum1 : ∑ x : Fin M.n, (π_cut (Pi.single z 1)) x = 1 := by
        rw [hz_pi]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hSumSingle, mul_one]
        field_simp [hΔu_ne]
        ring
      have hz_La : L_a (π_cut (Pi.single z 1)) = ((c - u a) / (u b - u a)) • Q_b := by
        rw [hz_pi, map_add, map_smul, map_smul, hLa_a0, hLa_b, smul_zero, zero_add]
      have hz_eval : pecsLinEval u (π_cut (Pi.single z 1)) = c := by
        rw [hz_pi, hEvalAdd, hEvalSmul, hEvalSmul, hEvalSingle, hEvalSingle]
        field_simp [hΔu_ne]
        ring
      rcases hGraw_coords (π_cut (Pi.single z 1)) with ⟨hc0, hc1, hc2⟩
      refine hR3_ext ?_ ?_ ?_
      · change (G_raw (π_cut (Pi.single z 1))) 0 = 0
        rw [hc0, hz_La, hDot_smul_right, hDot_u1Q, mul_zero]
      · change (G_raw (π_cut (Pi.single z 1))) 1 = 0
        rw [hc1, hz_La, hDot_smul_right, hDot_u2Q, mul_zero]
      · change (G_raw (π_cut (Pi.single z 1))) 2 = 0
        rw [hc2, hz_sum1, hz_eval]; ring

    · 
      intro w'₁ hw'₁ w'₂ hw'₂ hEq
      dsimp only at hEq
      rw [hMapEq w'₁, hMapEq w'₂] at hEq
      let z₁ : Fin M.n → ℝ := π_cut w'₁
      let z₂ : Fin M.n → ℝ := π_cut w'₂
      rcases hStarToTet w'₁ hw'₁ with ⟨T₁, hT₁, ha_T₁, hb_T₁, hz₁_T₁⟩
      rcases hStarToTet w'₂ hw'₂ with ⟨T₂, hT₂, ha_T₂, hb_T₂, hz₂_T₂⟩
      let r₁ : Fin M.n → ℝ := fun i => if i = a ∨ i = b then 0 else z₁ i
      let r₂ : Fin M.n → ℝ := fun i => if i = a ∨ i = b then 0 else z₂ i
      let S₁ : ℝ := ∑ i : Fin M.n, r₁ i
      let S₂ : ℝ := ∑ i : Fin M.n, r₂ i

      have hz_decomp : ∀ (z_m r_m : Fin M.n → ℝ),
          (∀ i, r_m i = if i = a ∨ i = b then 0 else z_m i) →
          z_m = z_m a • (Pi.single a 1 : Fin M.n → ℝ) +
            z_m b • (Pi.single b 1 : Fin M.n → ℝ) + r_m := by
        intro z_m r_m hr
        ext i
        rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hr i]
        by_cases hia : i = a
        · rw [hia]
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne]
        · by_cases hib : i = b
          · rw [hib]
            simp [Pi.single_eq_of_ne hab_ne.symm, Pi.single_eq_same]
          · simp [hia, hib, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]

      have hz₁_eq : z₁ = z₁ a • (Pi.single a 1 : Fin M.n → ℝ) +
          z₁ b • (Pi.single b 1 : Fin M.n → ℝ) + r₁ :=
        hz_decomp z₁ r₁ (fun _ => rfl)
      have hz₂_eq : z₂ = z₂ a • (Pi.single a 1 : Fin M.n → ℝ) +
          z₂ b • (Pi.single b 1 : Fin M.n → ℝ) + r₂ :=
        hz_decomp z₂ r₂ (fun _ => rfl)

      have hS_sum : ∀ (z_m r_m : Fin M.n → ℝ),
          z_m = z_m a • (Pi.single a 1 : Fin M.n → ℝ) +
            z_m b • (Pi.single b 1 : Fin M.n → ℝ) + r_m →
          ∑ i : Fin M.n, z_m i = 1 →
          z_m a + z_m b + ∑ i : Fin M.n, r_m i = 1 := by
        intro z_m r_m hdecomp hsum1
        have h1 : ∑ i : Fin M.n, z_m i =
            z_m a + z_m b + ∑ i : Fin M.n, r_m i := by
          conv_lhs => rw [hdecomp]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSumSingle, mul_one]
        linarith

      have hS₁_eq : z₁ a + z₁ b + S₁ = 1 := hS_sum z₁ r₁ hz₁_eq hz₁_T₁.2.1
      have hS₂_eq : z₂ a + z₂ b + S₂ = 1 := hS_sum z₂ r₂ hz₂_eq hz₂_T₂.2.1
      have hr₁_nonneg : ∀ i : Fin M.n, 0 ≤ r₁ i := by
        intro i; dsimp [r₁]
        by_cases h : i = a ∨ i = b
        · rw [if_pos h]
        · rw [if_neg h]; exact hz₁_T₁.1 i
      have hr₂_nonneg : ∀ i : Fin M.n, 0 ≤ r₂ i := by
        intro i; dsimp [r₂]
        by_cases h : i = a ∨ i = b
        · rw [if_pos h]
        · rw [if_neg h]; exact hz₂_T₂.1 i
      have hS₁_bounds : 0 ≤ S₁ ∧ S₁ ≤ 1 :=
        ⟨Finset.sum_nonneg fun i _ => hr₁_nonneg i, by linarith [hz₁_T₁.1 a, hz₁_T₁.1 b]⟩
      have hS₂_bounds : 0 ≤ S₂ ∧ S₂ ≤ 1 :=
        ⟨Finset.sum_nonneg fun i _ => hr₂_nonneg i, by linarith [hz₂_T₂.1 a, hz₂_T₂.1 b]⟩

      have hLa_z₁ : L_a z₁ = z₁ b • Q_b + L_a r₁ := by
        conv_lhs => rw [hz₁_eq]
        rw [map_add, map_add, map_smul, map_smul, hLa_a0, hLa_b, smul_zero, zero_add]
      have hLa_z₂ : L_a z₂ = z₂ b • Q_b + L_a r₂ := by
        conv_lhs => rw [hz₂_eq]
        rw [map_add, map_add, map_smul, map_smul, hLa_a0, hLa_b, smul_zero, zero_add]

      rcases hGraw_coords z₁ with ⟨hG1_0, hG1_1, hG1_2⟩
      rcases hGraw_coords z₂ with ⟨hG2_0, hG2_1, hG2_2⟩
      have hEq0 : (G_raw z₁) 0 = (G_raw z₂) 0 := congrArg (fun x : R3 => x 0) hEq
      have hEq1 : (G_raw z₁) 1 = (G_raw z₂) 1 := congrArg (fun x : R3 => x 1) hEq
      have hEq2 : (G_raw z₁) 2 = (G_raw z₂) 2 := congrArg (fun x : R3 => x 2) hEq

      have hDot1_diff : dot3 u₁ (L_a r₁ - L_a r₂) = 0 := by
        rw [hG1_0, hG2_0, hLa_z₁, hLa_z₂, hDot_add_right, hDot_add_right,
          hDot_smul_right, hDot_smul_right, hDot_u1Q] at hEq0
        rw [hDot_sub_right]
        linarith
      have hDot2_diff : dot3 u₂ (L_a r₁ - L_a r₂) = 0 := by
        rw [hG1_1, hG2_1, hLa_z₁, hLa_z₂, hDot_add_right, hDot_add_right,
          hDot_smul_right, hDot_smul_right, hDot_u2Q] at hEq1
        rw [hDot_sub_right]
        linarith

      let k_sc : ℝ := dot3 Q_b (L_a r₁ - L_a r₂) / normSq3 Q_b
      have hDiff_col : L_a r₁ - L_a r₂ = k_sc • Q_b := by
        have hex := hExpand (L_a r₁ - L_a r₂)
        rw [hDot1_diff, hDot2_diff, zero_div, zero_div, zero_smul, zero_smul,
          add_zero, add_zero] at hex
        exact hex

      let lam : ℝ := 1 / (4 * (1 + |k_sc|))
      have h1k_pos : 0 < 1 + |k_sc| := by linarith [abs_nonneg k_sc]
      have hlam_pos : 0 < lam := div_pos one_pos (by linarith)
      have hlam_le : lam ≤ 1 / 4 := by
        dsimp [lam]
        have h4 : (4 : ℝ) ≤ 4 * (1 + |k_sc|) := by linarith [abs_nonneg k_sc]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
      have hlam_k_abs : |lam * k_sc| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hlam_pos]
        dsimp [lam]
        have hlt : |k_sc| < 1 + |k_sc| := by linarith
        calc 1 / (4 * (1 + |k_sc|)) * |k_sc|
            < 1 / (4 * (1 + |k_sc|)) * (1 + |k_sc|) :=
              mul_lt_mul_of_pos_left hlt hlam_pos
          _ = 1 / 4 := by field_simp [ne_of_gt h1k_pos]
      rcases abs_lt.mp hlam_k_abs with ⟨hlam_k_gt, hlam_k_lt⟩

      let zt₁ : Fin M.n → ℝ :=
        (1 / 2 - lam * S₁ + lam * k_sc) • (Pi.single a 1 : Fin M.n → ℝ) +
        (1 / 2 - lam * k_sc) • (Pi.single b 1 : Fin M.n → ℝ) + lam • r₁
      let zt₂ : Fin M.n → ℝ :=
        (1 / 2 - lam * S₂) • (Pi.single a 1 : Fin M.n → ℝ) +
        (1 / 2 : ℝ) • (Pi.single b 1 : Fin M.n → ℝ) + lam • r₂

      have hzt₁_star : zt₁ ∈ M.closedStar a := by
        refine ⟨T₁, hT₁, ha_T₁, ?_, ?_, ?_⟩
        · intro i
          simp only [zt₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hia : i = a
          · rw [hia]
            have hr_a : r₁ a = 0 := if_pos (Or.inl rfl)
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne, hr_a, mul_one, mul_zero,
              add_zero]
            nlinarith [hS₁_bounds.2, hlam_le]
          · by_cases hib : i = b
            · rw [hib]
              have hr_b : r₁ b = 0 := if_pos (Or.inr rfl)
              simp only [Pi.single_eq_of_ne hab_ne.symm, Pi.single_eq_same, hr_b, mul_one,
                mul_zero, zero_add, add_zero]
              linarith
            · simp only [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, mul_zero, add_zero,
                zero_add]
              exact mul_nonneg (le_of_lt hlam_pos) (hr₁_nonneg i)
        · dsimp [zt₁]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSumSingle, mul_one]
          change (1 / 2 - lam * S₁ + lam * k_sc) + (1 / 2 - lam * k_sc) + lam * S₁ = 1
          ring
        · intro i hi_not
          have hia : i ≠ a := fun h => hi_not (h ▸ ha_T₁)
          have hib : i ≠ b := fun h => hi_not (h ▸ hb_T₁)
          have hr_i : r₁ i = 0 := by
            dsimp [r₁]; rw [if_neg (not_or.mpr ⟨hia, hib⟩)]; exact hz₁_T₁.2.2 i hi_not
          dsimp [zt₁]
          simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hr_i]

      have hzt₂_star : zt₂ ∈ M.closedStar a := by
        refine ⟨T₂, hT₂, ha_T₂, ?_, ?_, ?_⟩
        · intro i
          simp only [zt₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hia : i = a
          · rw [hia]
            have hr_a : r₂ a = 0 := if_pos (Or.inl rfl)
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne, hr_a, mul_one, mul_zero,
              add_zero]
            nlinarith [hS₂_bounds.2, hlam_le]
          · by_cases hib : i = b
            · rw [hib]
              have hr_b : r₂ b = 0 := if_pos (Or.inr rfl)
              simp only [Pi.single_eq_of_ne hab_ne.symm, Pi.single_eq_same, hr_b, mul_one,
                mul_zero, zero_add, add_zero]
              norm_num
            · simp only [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, mul_zero, add_zero,
                zero_add]
              exact mul_nonneg (le_of_lt hlam_pos) (hr₂_nonneg i)
        · dsimp [zt₂]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSumSingle, mul_one]
          change (1 / 2 - lam * S₂) + 1 / 2 + lam * S₂ = 1
          ring
        · intro i hi_not
          have hia : i ≠ a := fun h => hi_not (h ▸ ha_T₂)
          have hib : i ≠ b := fun h => hi_not (h ▸ hb_T₂)
          have hr_i : r₂ i = 0 := by
            dsimp [r₂]; rw [if_neg (not_or.mpr ⟨hia, hib⟩)]; exact hz₂_T₂.2.2 i hi_not
          dsimp [zt₂]
          simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, hr_i]

      have hLa_zt_eq : L_a zt₁ = L_a zt₂ := by
        have hLar1 : L_a r₁ = k_sc • Q_b + L_a r₂ := sub_eq_iff_eq_add.mp hDiff_col
        dsimp [zt₁, zt₂]
        simp only [map_add, map_smul, hLa_a0, hLa_b, smul_zero, zero_add]
        rw [hLar1, smul_add, smul_smul, ← add_assoc, ← add_smul]
        have hsc : 1 / 2 - lam * k_sc + lam * k_sc = (1 / 2 : ℝ) := by ring
        rw [hsc]

      have hzt_eq : zt₁ = zt₂ := hInj_La hzt₁_star hzt₂_star hLa_zt_eq

      have hr_eq : r₁ = r₂ := by
        ext i
        by_cases hiab : i = a ∨ i = b
        · simp [r₁, r₂, hiab]
        · rcases not_or.mp hiab with ⟨hia, hib⟩
          have hval := congrFun hzt_eq i
          dsimp [zt₁, zt₂] at hval
          simp only [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, mul_zero, zero_add] at hval
          exact mul_left_cancel₀ (ne_of_gt hlam_pos) hval

      have hS_eq : S₁ = S₂ := by dsimp [S₁, S₂]; rw [hr_eq]
      have hEval_eq : pecsLinEval u z₁ = pecsLinEval u z₂ := by
        rw [hG1_2, hG2_2, hz₁_T₁.2.1, hz₂_T₂.2.1] at hEq2
        linarith
      have hEval_z₁ : pecsLinEval u z₁ =
          (1 - S₁ - z₁ b) * u a + z₁ b * u b + pecsLinEval u r₁ := by
        have hza : z₁ a = 1 - S₁ - z₁ b := by linarith [hS₁_eq]
        conv_lhs => rw [hz₁_eq, hza]
        rw [hEvalAdd, hEvalAdd, hEvalSmul, hEvalSmul, hEvalSingle, hEvalSingle]
      have hEval_z₂ : pecsLinEval u z₂ =
          (1 - S₂ - z₂ b) * u a + z₂ b * u b + pecsLinEval u r₂ := by
        have hza : z₂ a = 1 - S₂ - z₂ b := by linarith [hS₂_eq]
        conv_lhs => rw [hz₂_eq, hza]
        rw [hEvalAdd, hEvalAdd, hEvalSmul, hEvalSmul, hEvalSingle, hEvalSingle]
      rw [hEval_z₁, hEval_z₂, hr_eq, hS_eq] at hEval_eq
      have hzb_mul : (z₁ b - z₂ b) * (u b - u a) = 0 := by linarith
      have hzb_eq : z₁ b = z₂ b := sub_eq_zero.mp ((mul_eq_zero.mp hzb_mul).resolve_right hΔu_ne)
      have hza_eq : z₁ a = z₂ a := by linarith [hS₁_eq, hS₂_eq, hS_eq, hzb_eq]
      have hz_eq : z₁ = z₂ := by
        rw [hz₁_eq, hz₂_eq, hza_eq, hzb_eq, hr_eq]
      exact hInj_cut (hStarSubCarr M_cut z hw'₁) (hStarSubCarr M_cut z hw'₂) hz_eq

    · 
      intro hNoBdry_z
      rcases hExBdry_z with ⟨f, hf, hz_f⟩
      exact False.elim (hNoBdry_z f hf hz_f)

    · 
      intro _
      refine ⟨?_, ?_, ?_⟩
      · intro w' hw'
        rcases hStarToTet w' hw' with ⟨_, _, _, _, hwt⟩
        dsimp only
        rw [hMapEq, (hGraw_coords (π_cut w')).2.2, hwt.2.1, one_mul]
        linarith [hStarEvalGe w' hw']
      · intro w' hw'
        rcases hStarToTet w' hw' with ⟨_, _, _, _, hwt⟩
        dsimp only
        rw [hMapEq, (hGraw_coords (π_cut w')).2.2, hwt.2.1, one_mul, sub_eq_zero]
        exact hStarBdryIff w' hw'
      · 
        let p_a : ℝ := c - u a
        let q_b : ℝ := u b - c
        let Δu : ℝ := u b - u a
        have hp_a : 0 < p_a := sub_pos.mpr ha_lt
        have hq_b : 0 < q_b := sub_pos.mpr hb_gt
        have hΔu : 0 < Δu := hΔu_pos
        let t_star : ℝ := p_a / Δu
        have ht_pos : 0 < t_star := div_pos hp_a hΔu
        have h1t_eq : 1 - t_star = q_b / Δu := by
          dsimp [t_star, p_a, q_b, Δu]; field_simp [ne_of_gt hΔu]; ring
        have h1t_pos : 0 < 1 - t_star := by rw [h1t_eq]; exact div_pos hq_b hΔu
        let μ_star : ℝ := min t_star (1 - t_star)
        have hμ_pos : 0 < μ_star := lt_min ht_pos h1t_pos
        have hμ_le_t : μ_star ≤ t_star := min_le_left _ _
        have hμ_le_1t : μ_star ≤ 1 - t_star := min_le_right _ _
        have hpq_min_pos : 0 < min p_a q_b := lt_min hp_a hq_b

        let M_diff : ℝ := 1 + ∑ x : Fin M.n, (|u x - u a| + |u x - c|)
        have hSum_nonneg : 0 ≤ ∑ x : Fin M.n, (|u x - u a| + |u x - c|) :=
          Finset.sum_nonneg fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
        have hMdiff_pos : 0 < M_diff := by dsimp [M_diff]; linarith
        have hBound_ua : ∀ x : Fin M.n, |u x - u a| ≤ M_diff := by
          intro x
          have hsingle : |u x - u a| + |u x - c| ≤
              ∑ y : Fin M.n, (|u y - u a| + |u y - c|) :=
            Finset.single_le_sum (f := fun y : Fin M.n => |u y - u a| + |u y - c|)
              (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ x)
          dsimp [M_diff]
          linarith [abs_nonneg (u x - c)]
        have hBound_uc : ∀ x : Fin M.n, |u x - c| ≤ M_diff := by
          intro x
          have hsingle : |u x - u a| + |u x - c| ≤
              ∑ y : Fin M.n, (|u y - u a| + |u y - c|) :=
            Finset.single_le_sum (f := fun y : Fin M.n => |u y - u a| + |u y - c|)
              (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ x)
          dsimp [M_diff]
          linarith [abs_nonneg (u x - u a)]

        let lam0 : ℝ := min (1 / 2 : ℝ) (ε_a / (4 * (‖Q_b‖ + 1)))
        have hQnorm1_pos : 0 < ‖Q_b‖ + 1 := by linarith [norm_nonneg Q_b]
        have hlam0_pos : 0 < lam0 := lt_min (by norm_num) (div_pos hε_a (by linarith))
        have hlam0_le : lam0 ≤ 1 / 2 := min_le_left _ _
        have hlam0_norm : ‖lam0 • Q_b‖ < ε_a / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0_pos]
          have hle : lam0 ≤ ε_a / (4 * (‖Q_b‖ + 1)) := min_le_right _ _
          have hprod : (ε_a / (4 * (‖Q_b‖ + 1))) * ‖Q_b‖ <
              (ε_a / (4 * (‖Q_b‖ + 1))) * (‖Q_b‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε_a (by linarith))
          have hsimp : (ε_a / (4 * (‖Q_b‖ + 1))) * (‖Q_b‖ + 1) = ε_a / 4 := by
            field_simp [ne_of_gt hQnorm1_pos]
          have hle_mul : lam0 * ‖Q_b‖ ≤ (ε_a / (4 * (‖Q_b‖ + 1))) * ‖Q_b‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg Q_b)
          linarith

        let w₀_pt : Fin M.n → ℝ :=
          (1 - lam0) • (Pi.single a 1 : Fin M.n → ℝ) + lam0 • (Pi.single b 1 : Fin M.n → ℝ)
        have hw₀_star : w₀_pt ∈ M.closedStar a := by
          refine ⟨t₀, ht₀, ha_t₀, ?_, ?_, ?_⟩
          · intro i
            simp only [w₀_pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hia : i = a
            · rw [hia]
              simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab_ne, mul_one, mul_zero, add_zero]
              linarith
            · by_cases hib : i = b
              · rw [hib]
                simp only [Pi.single_eq_of_ne hab_ne.symm, Pi.single_eq_same, mul_one, mul_zero,
                  zero_add]
                linarith
              · simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
          · dsimp [w₀_pt]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSumSingle, mul_one]
            ring
          · intro i hi_not
            have hia : i ≠ a := fun h => hi_not (h ▸ ha_t₀)
            have hib : i ≠ b := fun h => hi_not (h ▸ hb_t₀)
            dsimp [w₀_pt]
            simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]
        have hLa_w₀ : L_a w₀_pt = lam0 • Q_b := by
          dsimp [w₀_pt]
          rw [map_add, map_smul, map_smul, hLa_a0, hLa_b, smul_zero, zero_add]

        let restSet : Finset (Fin M.n) := Finset.univ \ ({a, b} : Finset (Fin M.n))
        let ρ : ℝ :=
          min (min (lam0 / 2) (μ_star / 8))
              (min (μ_star * Δu / (8 * M_diff)) (μ_star * min p_a q_b / (8 * M_diff)))
        have hρ_pos : 0 < ρ :=
          lt_min (lt_min (by linarith) (by linarith))
            (lt_min (div_pos (mul_pos hμ_pos hΔu) (by linarith))
              (div_pos (mul_pos hμ_pos hpq_min_pos) (by linarith)))
        have hρ_le1 : ρ ≤ lam0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hρ_le2 : ρ ≤ μ_star / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hρ_le3 : ρ * M_diff ≤ μ_star * Δu / 8 := by
          have hle : ρ ≤ μ_star * Δu / (8 * M_diff) :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          calc ρ * M_diff
              ≤ (μ_star * Δu / (8 * M_diff)) * M_diff :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hMdiff_pos)
            _ = μ_star * Δu / 8 := by field_simp [ne_of_gt hMdiff_pos]
        have hρ_le4 : ρ * M_diff ≤ μ_star * min p_a q_b / 8 := by
          have hle : ρ ≤ μ_star * min p_a q_b / (8 * M_diff) :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          calc ρ * M_diff
              ≤ (μ_star * min p_a q_b / (8 * M_diff)) * M_diff :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hMdiff_pos)
            _ = μ_star * min p_a q_b / 8 := by field_simp [ne_of_gt hMdiff_pos]

        let K_bad0 : Set (Fin M.n → ℝ) :=
          M.closedStar a ∩
            ({w : Fin M.n → ℝ | ρ ≤ |w b - lam0|} ∪
             {w : Fin M.n → ℝ | ρ ≤ ∑ x ∈ restSet, w x})
        have hClosed_bad0 :
            IsClosed ({w : Fin M.n → ℝ | ρ ≤ |w b - lam0|} ∪
              {w : Fin M.n → ℝ | ρ ≤ ∑ x ∈ restSet, w x}) :=
          (isClosed_le continuous_const ((continuous_apply b).sub continuous_const).abs).union
            (isClosed_le continuous_const (continuous_finsetSum _ fun x _ => continuous_apply x))
        have hComp_bad0 : IsCompact K_bad0 :=
          IsCompact.of_isClosed_subset (hCompStar M a)
            ((hCompStar M a).isClosed.inter hClosed_bad0) Set.inter_subset_left
        have hOpen_compl0 : IsOpen (L_a '' K_bad0)ᶜ :=
          (hComp_bad0.image (LinearMap.continuous_of_finiteDimensional L_a)).isClosed.isOpen_compl
        have hTarget_not_bad0 : lam0 • Q_b ∉ L_a '' K_bad0 := by
          rintro ⟨w, ⟨hw_star, hw_cond⟩, hw_eq⟩
          have hw_eq0 : w = w₀_pt := by
            apply hInj_La hw_star hw₀_star
            rw [hw_eq, hLa_w₀]
          subst hw_eq0
          rcases hw_cond with hwb | hsum
          · change ρ ≤ |w₀_pt b - lam0| at hwb
            have hwb_val : w₀_pt b = lam0 := by
              dsimp [w₀_pt]
              simp [Pi.single_eq_of_ne hab_ne.symm, Pi.single_eq_same]
            rw [hwb_val, sub_self, abs_zero] at hwb
            linarith
          · change ρ ≤ ∑ x ∈ restSet, w₀_pt x at hsum
            have hrest0 : ∑ x ∈ restSet, w₀_pt x = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hx_not : x ≠ a ∧ x ≠ b := by
                simp only [restSet, Finset.mem_sdiff, Finset.mem_insert,
                  Finset.mem_singleton, not_or] at hx
                exact hx.2
              dsimp [w₀_pt]
              simp [Pi.single_eq_of_ne hx_not.1, Pi.single_eq_of_ne hx_not.2]
            linarith

        obtain ⟨r_raw, hr_raw, hBall_raw⟩ :=
          Metric.isOpen_iff.mp hOpen_compl0 (lam0 • Q_b) hTarget_not_bad0
        let r₀ : ℝ := min r_raw (ε_a / 2)
        have hr₀_pos : 0 < r₀ := lt_min hr_raw (by linarith)

        let C_frame : ℝ := 1 + ‖u₁‖ / normSq3 u₁ + ‖u₂‖ / normSq3 u₂
        have hCframe_pos : 0 < C_frame := by
          dsimp [C_frame]
          have h1 : 0 ≤ ‖u₁‖ / normSq3 u₁ := div_nonneg (norm_nonneg u₁) (le_of_lt hU1_pos)
          have h2 : 0 ≤ ‖u₂‖ / normSq3 u₂ := div_nonneg (norm_nonneg u₂) (le_of_lt hU2_pos)
          linarith
        let ε' : ℝ := min (r₀ / (2 * C_frame)) (μ_star * Δu / 8)
        have hε'_pos : 0 < ε' :=
          lt_min (div_pos hr₀_pos (by linarith)) (div_pos (mul_pos hμ_pos hΔu) (by norm_num))

        refine ⟨ε', hε'_pos, ?_⟩
        rintro y ⟨hy_norm, hy2_nonneg⟩
        have hy_coord : ∀ j : Fin 3, |y j| ≤ ‖y‖ := by
          intro j
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j

        let x_perp : R3 :=
          lam0 • Q_b + (y 0 / normSq3 u₁) • u₁ + (y 1 / normSq3 u₂) • u₂
        have hx_dist : ‖x_perp - lam0 • Q_b‖ < r₀ := by
          have hsub : x_perp - lam0 • Q_b =
              (y 0 / normSq3 u₁) • u₁ + (y 1 / normSq3 u₂) • u₂ := by
            dsimp [x_perp]; abel
          rw [hsub]
          have htri : ‖(y 0 / normSq3 u₁) • u₁ + (y 1 / normSq3 u₂) • u₂‖ ≤
              ‖y‖ * (‖u₁‖ / normSq3 u₁ + ‖u₂‖ / normSq3 u₂) := by
            have h0 := hy_coord 0
            have h1 := hy_coord 1
            have hn1 : ‖(y 0 / normSq3 u₁) • u₁‖ = |y 0| * (‖u₁‖ / normSq3 u₁) := by
              rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hU1_pos]
              ring
            have hn2 : ‖(y 1 / normSq3 u₂) • u₂‖ = |y 1| * (‖u₂‖ / normSq3 u₂) := by
              rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hU2_pos]
              ring
            calc ‖(y 0 / normSq3 u₁) • u₁ + (y 1 / normSq3 u₂) • u₂‖
                ≤ ‖(y 0 / normSq3 u₁) • u₁‖ + ‖(y 1 / normSq3 u₂) • u₂‖ := norm_add_le _ _
              _ = |y 0| * (‖u₁‖ / normSq3 u₁) + |y 1| * (‖u₂‖ / normSq3 u₂) := by rw [hn1, hn2]
              _ ≤ ‖y‖ * (‖u₁‖ / normSq3 u₁) + ‖y‖ * (‖u₂‖ / normSq3 u₂) :=
                  add_le_add
                    (mul_le_mul_of_nonneg_right h0 (div_nonneg (norm_nonneg u₁) (le_of_lt hU1_pos)))
                    (mul_le_mul_of_nonneg_right h1 (div_nonneg (norm_nonneg u₂) (le_of_lt hU2_pos)))
              _ = ‖y‖ * (‖u₁‖ / normSq3 u₁ + ‖u₂‖ / normSq3 u₂) := by ring
          have hle_Cf : ‖u₁‖ / normSq3 u₁ + ‖u₂‖ / normSq3 u₂ ≤ C_frame := by
            dsimp [C_frame]; linarith
          have hle1 : ‖y‖ * (‖u₁‖ / normSq3 u₁ + ‖u₂‖ / normSq3 u₂) ≤ ‖y‖ * C_frame :=
            mul_le_mul_of_nonneg_left hle_Cf (norm_nonneg y)
          have hlt2 : ‖y‖ * C_frame < ε' * C_frame :=
            mul_lt_mul_of_pos_right hy_norm hCframe_pos
          have hle3 : ε' * C_frame ≤ r₀ / 2 := by
            have hε_le : ε' ≤ r₀ / (2 * C_frame) := min_le_left _ _
            calc ε' * C_frame
                ≤ (r₀ / (2 * C_frame)) * C_frame :=
                  mul_le_mul_of_nonneg_right hε_le (le_of_lt hCframe_pos)
              _ = r₀ / 2 := by field_simp [ne_of_gt hCframe_pos]
          linarith

        have hx_in_r0 : x_perp ∈ Metric.ball (lam0 • Q_b) r₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          exact hx_dist
        have hx_in_εa : x_perp ∈ Metric.ball (0 : R3) ε_a := by
          rw [Metric.mem_ball, dist_zero_right]
          have hsum_norm : ‖x_perp‖ ≤ ‖x_perp - lam0 • Q_b‖ + ‖lam0 • Q_b‖ := by
            have heq : x_perp = (x_perp - lam0 • Q_b) + lam0 • Q_b := by abel
            conv_lhs => rw [heq]
            exact norm_add_le _ _
          have hr₀_le : r₀ ≤ ε_a / 2 := min_le_right _ _
          linarith
        have hx_not_bad0 : x_perp ∉ L_a '' K_bad0 :=
          hBall_raw (Metric.ball_subset_ball (min_le_left r_raw (ε_a / 2)) hx_in_r0)

        obtain ⟨w_base, hw_base_star, hw_base_eq⟩ := hBall_a hx_in_εa
        dsimp only at hw_base_eq
        rw [← hLa_apply] at hw_base_eq
        have hw_base_not_bad : w_base ∉ K_bad0 := fun hb =>
          hx_not_bad0 ⟨w_base, hb, hw_base_eq⟩
        have hwb_close : |w_base b - lam0| < ρ := by
          by_contra hnot
          exact hw_base_not_bad ⟨hw_base_star, Or.inl (le_of_not_gt hnot)⟩
        let S_rest : ℝ := ∑ x ∈ restSet, w_base x
        have hSrest_lt : S_rest < ρ := by
          by_contra hnot
          exact hw_base_not_bad ⟨hw_base_star, Or.inr (le_of_not_gt hnot)⟩

        rcases hw_base_star with ⟨T, hT, ha_T, hw_base_T⟩
        have hwb_pos : 0 < w_base b := by
          linarith [(abs_lt.mp hwb_close).1, hρ_le1]
        have hb_T : b ∈ zhTetFinset T := by
          by_contra hnot_T
          linarith [hw_base_T.2.2 b hnot_T]
        have hSrest_nonneg : 0 ≤ S_rest :=
          Finset.sum_nonneg fun x _ => hw_base_T.1 x

        have hab_sub_univ : ({a, b} : Finset (Fin M.n)) ⊆ Finset.univ := Finset.subset_univ _
        have hw_base_part : w_base a + w_base b + S_rest = 1 := by
          have hsdiff := Finset.sum_sdiff (f := w_base) hab_sub_univ
          rw [Finset.sum_pair hab_ne, hw_base_T.2.1] at hsdiff
          dsimp [S_rest, restSet]
          linarith

        let R_u : ℝ := ∑ x ∈ restSet, w_base x * (u x - u a)
        have hRu_abs : |R_u| < μ_star * Δu / 8 := by
          have hle1 : |R_u| ≤ ∑ x ∈ restSet, |w_base x * (u x - u a)| :=
            Finset.abs_sum_le_sum_abs _ _
          have hle2 : (∑ x ∈ restSet, |w_base x * (u x - u a)|) ≤ S_rest * M_diff := by
            calc (∑ x ∈ restSet, |w_base x * (u x - u a)|)
                = ∑ x ∈ restSet, w_base x * |u x - u a| := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [abs_mul, abs_of_nonneg (hw_base_T.1 x)]
              _ ≤ ∑ x ∈ restSet, w_base x * M_diff :=
                  Finset.sum_le_sum fun x _ =>
                    mul_le_mul_of_nonneg_left (hBound_ua x) (hw_base_T.1 x)
              _ = S_rest * M_diff := (Finset.sum_mul restSet w_base M_diff).symm
          have hlt3 : S_rest * M_diff < ρ * M_diff :=
            mul_lt_mul_of_pos_right hSrest_lt hMdiff_pos
          linarith

        have hy2_lt : |y 2| < μ_star * Δu / 8 := by
          have hε_le : ε' ≤ μ_star * Δu / 8 := min_le_right _ _
          linarith [hy_coord 2]

        let β : ℝ := t_star + (y 2 - R_u) / Δu
        have hβ_diff : |β - t_star| < μ_star / 4 := by
          have heq : β - t_star = (y 2 - R_u) / Δu := by dsimp [β]; ring
          rw [heq, abs_div, abs_of_pos hΔu]
          rcases abs_lt.mp hy2_lt with ⟨hy2_lo, hy2_hi⟩
          rcases abs_lt.mp hRu_abs with ⟨hRu_lo, hRu_hi⟩
          have hnum : |y 2 - R_u| < μ_star * Δu / 4 :=
            abs_lt.mpr ⟨by linarith, by linarith⟩
          calc |y 2 - R_u| / Δu
              < (μ_star * Δu / 4) / Δu := div_lt_div_of_pos_right hnum hΔu
            _ = μ_star / 4 := by field_simp [ne_of_gt hΔu]
        rcases abs_lt.mp hβ_diff with ⟨hβ_lo, hβ_hi⟩

        let s_sh : ℝ := β - w_base b
        let w_sh : Fin M.n → ℝ :=
          w_base + s_sh • ((Pi.single b 1 : Fin M.n → ℝ) - (Pi.single a 1 : Fin M.n → ℝ))

        have hwsh_b : w_sh b = β := by
          dsimp [w_sh, s_sh]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hab_ne.symm, smul_eq_mul]
          ring
        have hwsh_a : w_sh a = (1 - t_star) - S_rest - (β - t_star) := by
          dsimp [w_sh, s_sh]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hab_ne, smul_eq_mul]
          linarith [hw_base_part]
        have hwsh_rest : ∀ x : Fin M.n, x ≠ a → x ≠ b → w_sh x = w_base x := by
          intro x hxa hxb
          dsimp [w_sh]
          simp [Pi.single_eq_of_ne hxb, Pi.single_eq_of_ne hxa]

        have hwsh_b_gt : μ_star / 2 < w_sh b := by
          rw [hwsh_b]; linarith [hμ_le_t]
        have hwsh_a_gt : μ_star / 2 < w_sh a := by
          rw [hwsh_a]; linarith [hμ_le_1t, hSrest_lt, hρ_le2]

        have hwsh_T : w_sh ∈ zhSimplexCarrier M.n (zhTetFinset T) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            by_cases hia : i = a
            · rw [hia]; linarith
            · by_cases hib : i = b
              · rw [hib]; linarith
              · rw [hwsh_rest i hia hib]; exact hw_base_T.1 i
          · dsimp [w_sh]
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hSumSingle]
            linarith [hw_base_T.2.1]
          · intro i hi_not
            have hia : i ≠ a := fun h => hi_not (h ▸ ha_T)
            have hib : i ≠ b := fun h => hi_not (h ▸ hb_T)
            rw [hwsh_rest i hia hib]
            exact hw_base_T.2.2 i hi_not

        have hEval_wbase : pecsLinEval u w_base = u a + w_base b * Δu + R_u := by
          have h1 : pecsLinEval u w_base - u a =
              ∑ x : Fin M.n, w_base x * (u x - u a) := by
            dsimp [pecsLinEval]
            calc (∑ x : Fin M.n, u x * w_base x) - u a
                = (∑ x : Fin M.n, u x * w_base x) - u a * (∑ x : Fin M.n, w_base x) := by
                  rw [hw_base_T.2.1, mul_one]
              _ = (∑ x : Fin M.n, u x * w_base x) - ∑ x : Fin M.n, u a * w_base x := by
                  rw [Finset.mul_sum]
              _ = ∑ x : Fin M.n, w_base x * (u x - u a) := by
                  rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun x _ => by ring
          have hsdiff :=
            Finset.sum_sdiff (f := fun x => w_base x * (u x - u a)) hab_sub_univ
          rw [Finset.sum_pair hab_ne, sub_self, mul_zero, zero_add] at hsdiff
          dsimp [R_u, restSet, Δu] at hsdiff ⊢
          linarith

        have hEval_wsh : pecsLinEval u w_sh = c + y 2 := by
          have hlin : pecsLinEval u w_sh = pecsLinEval u w_base + s_sh * Δu := by
            dsimp [w_sh, Δu]
            rw [hEvalAdd, hEvalSmul]
            have hsub_eq : (Pi.single b 1 : Fin M.n → ℝ) - (Pi.single a 1 : Fin M.n → ℝ) =
                (Pi.single b 1 : Fin M.n → ℝ) + (-1 : ℝ) • (Pi.single a 1 : Fin M.n → ℝ) := by
              ext i; simp [sub_eq_add_neg]
            rw [hsub_eq, hEvalAdd, hEvalSmul, hEvalSingle, hEvalSingle]
            ring
          have hβ_mul : β * Δu = p_a + (y 2 - R_u) := by
            dsimp [β, t_star]
            field_simp [ne_of_gt hΔu]
          have hs_mul : s_sh * Δu = p_a + (y 2 - R_u) - w_base b * Δu := by
            calc s_sh * Δu = β * Δu - w_base b * Δu := by dsimp [s_sh]; ring
              _ = p_a + (y 2 - R_u) - w_base b * Δu := by rw [hβ_mul]
          rw [hlin, hEval_wbase, hs_mul]
          dsimp [p_a]
          ring

        have hEval_wsh_ge : c ≤ pecsLinEval u w_sh := by linarith

        have hMargin_wsh :
            (∑ x ∈ zhTetFinset T \ {a, b}, w_sh x * |u x - c|) <
              min (w_sh a * (c - u a)) (w_sh b * (u b - c)) := by
          have hsub_rest : zhTetFinset T \ {a, b} ⊆ restSet := by
            intro x hx
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨Finset.mem_univ x, hx.2⟩
          have hlhs_le :
              (∑ x ∈ zhTetFinset T \ {a, b}, w_sh x * |u x - c|) ≤ S_rest * M_diff := by
            calc (∑ x ∈ zhTetFinset T \ {a, b}, w_sh x * |u x - c|)
                ≤ ∑ x ∈ restSet, w_sh x * |u x - c| :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_rest
                    fun x _ _ => mul_nonneg (hwsh_T.1 x) (abs_nonneg _)
              _ = ∑ x ∈ restSet, w_base x * |u x - c| := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  simp only [restSet, Finset.mem_sdiff, Finset.mem_insert,
                    Finset.mem_singleton, not_or] at hx
                  rw [hwsh_rest x hx.2.1 hx.2.2]
              _ ≤ ∑ x ∈ restSet, w_base x * M_diff :=
                  Finset.sum_le_sum fun x _ =>
                    mul_le_mul_of_nonneg_left (hBound_uc x) (hw_base_T.1 x)
              _ = S_rest * M_diff := (Finset.sum_mul restSet w_base M_diff).symm
          have hlhs_lt : S_rest * M_diff < μ_star * min p_a q_b / 8 := by
            have hlt : S_rest * M_diff < ρ * M_diff :=
              mul_lt_mul_of_pos_right hSrest_lt hMdiff_pos
            linarith
          have hrhs1 : μ_star * min p_a q_b / 2 < w_sh a * p_a := by
            have h1 : (μ_star / 2) * p_a < w_sh a * p_a :=
              mul_lt_mul_of_pos_right hwsh_a_gt hp_a
            have h2 : (μ_star / 2) * min p_a q_b ≤ (μ_star / 2) * p_a :=
              mul_le_mul_of_nonneg_left (min_le_left p_a q_b) (by linarith)
            linarith
          have hrhs2 : μ_star * min p_a q_b / 2 < w_sh b * q_b := by
            have h1 : (μ_star / 2) * q_b < w_sh b * q_b :=
              mul_lt_mul_of_pos_right hwsh_b_gt hq_b
            have h2 : (μ_star / 2) * min p_a q_b ≤ (μ_star / 2) * q_b :=
              mul_le_mul_of_nonneg_left (min_le_right p_a q_b) (by linarith)
            linarith
          have hpos_prod : 0 < μ_star * min p_a q_b := mul_pos hμ_pos hpq_min_pos
          exact lt_min (by dsimp [p_a] at hrhs1; linarith) (by dsimp [q_b] at hrhs2; linarith)

        obtain ⟨w', hw'_star, hw'_pi⟩ :=
          hLiftCut T hT ha_T hb_T w_sh hwsh_T hEval_wsh_ge hMargin_wsh

        have hLa_wsh : L_a w_sh = x_perp + s_sh • Q_b := by
          dsimp [w_sh]
          rw [map_add, map_smul, map_sub, hLa_b, hLa_a0, sub_zero, hw_base_eq]

        refine ⟨w', hw'_star, ?_⟩
        dsimp only
        rw [hMapEq, hw'_pi]
        rcases hGraw_coords w_sh with ⟨hc0, hc1, hc2⟩
        refine hR3_ext ?_ ?_ ?_
        · rw [hc0, hLa_wsh]
          dsimp [x_perp]
          rw [hDot_add_right, hDot_add_right, hDot_add_right,
            hDot_smul_right, hDot_smul_right, hDot_smul_right, hDot_smul_right,
            hDot_u1Q, hDot_u12]
          have h1_eq : dot3 u₁ u₁ = normSq3 u₁ := rfl
          rw [h1_eq]
          simp only [mul_zero, add_zero, zero_add]
          field_simp [ne_of_gt hU1_pos]
        · rw [hc1, hLa_wsh]
          dsimp [x_perp]
          rw [hDot_add_right, hDot_add_right, hDot_add_right,
            hDot_smul_right, hDot_smul_right, hDot_smul_right, hDot_smul_right,
            hDot_u2Q]
          have h12_sym : dot3 u₂ u₁ = 0 := by
            dsimp [dot3] at hDot_u12 ⊢; linarith
          have h2_eq : dot3 u₂ u₂ = normSq3 u₂ := rfl
          rw [h12_sym, h2_eq]
          simp only [mul_zero, add_zero, zero_add]
          field_simp [ne_of_gt hU2_pos]
        · rw [hc2, hwsh_T.2.1, hEval_wsh]
          ring


theorem ssbc_star_affine_upgrade_and_cut_handle : SSBCStarAffineUpgradeProp ∧
    (∀ (N : ZHCombMan3)
       (B_in B_out : Set (Fin N.n → ℝ))
       (m : ℕ)
       (S_fam : Fin m → PBTCCombSurf2)
       (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
       (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
       (U_in U_out : Set (Fin N.n → ℝ))
       (u_N : Fin N.n → ℝ)
       (c_in c_out : ℝ)
       (j_a : Fin m)
       (γ₀ : ℝ → (Fin N.n → ℝ)),
       ZHCombLoopDiskProp →
       IsPECSStarAffineMan3 N →
       IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
       (∀ w ∈ B_in, pecsLinEval u_N w < c_in) →
       (∀ w ∈ B_out, c_out < pecsLinEval u_N w) →
       (∃ w₀ ∈ N.carrier, pecsLinEval u_N w₀ ∈ Set.Ioo c_in c_out ∧
         w₀ ∉ ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) →
       (∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
         pecsLinEval u_N (bic_fam j q) ∈ Set.Ioo c_in c_out) →
       ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
       γ₀ 0 = γ₀ 1 →
       Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)})) →
       ¬ IsZHNullhomotopicLoopIn (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)})) γ₀ →
       IsZHNullhomotopicLoopIn
         ({w ∈ N.carrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} \
           (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)))
         γ₀ →
       ∃ E_N : R3 → (Fin N.n → ℝ),
         IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N) :=
by
  have hUpgrade : SSBCStarAffineUpgradeProp := by
    intro M hM
    rcases hM with ⟨hNe, hNodup, hCard4, hVertMem, hFaceMult, hNoClash, hStars⟩
    have hCubeNorm : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ closedCube3 (ε / 3), ‖x‖ < ε := by
      intro ε hε x hx
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ (ε / 3) ^ 2 := by
        intro i
        have hi : |x i| ≤ ε / 3 := hx i
        have h0 : 0 ≤ |x i| := abs_nonneg _
        nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0
      have hsq1 := hsq 1
      have hsq2 := hsq 2
      have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    refine ⟨⟨hNe, hNodup, hCard4, hVertMem, hFaceMult, hNoClash, ?_⟩, hStars⟩
    intro v
    rcases hStars v with ⟨starPos, hv0, hInj, hInt, hBdry⟩
    let L_v : (Fin M.n → ℝ) →ₗ[ℝ] R3 := {
      toFun := fun w => ∑ i : Fin M.n, w i • starPos i
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    have hLv_single : ∀ u : Fin M.n, L_v (Pi.single u 1) = starPos u := by
      intro u
      change ∑ i : Fin M.n, ((Pi.single u (1 : ℝ) : Fin M.n → ℝ) i) • starPos i = starPos u
      rw [Finset.sum_eq_single u]
      · simp
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne]
      · intro hu
        exact False.elim (hu (Finset.mem_univ u))
    have hLv_v : L_v (Pi.single v 1) = 0 := by rw [hLv_single, hv0]
    have hInj_Lv : Set.InjOn L_v (M.closedStar v) := hInj
    have hDetNe : ∀ t ∈ M.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0 := by
      intro t ht hv_t hDet0
      classical
      let vert : Fin 4 → Fin M.n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      have hImg_eq : Finset.univ.image vert = zhTetFinset t := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨a, rfl⟩
          fin_cases a <;> simp [vert]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have hCard_img : (Finset.univ.image vert).card = (Finset.univ : Finset (Fin 4)).card := by
        rw [hImg_eq, hCard4 t ht]
        rfl
      have hInj_vert_on : Set.InjOn vert ↑(Finset.univ : Finset (Fin 4)) :=
        Finset.card_image_iff.mp hCard_img
      have hInj_vert : Function.Injective vert :=
        fun r₁ r₂ hEq => hInj_vert_on (Finset.mem_coe.mpr (Finset.mem_univ r₁))
          (Finset.mem_coe.mpr (Finset.mem_univ r₂)) hEq
      let p : Fin 4 → R3 := fun r => L_v (Pi.single (vert r) 1)
      let A : Matrix (Fin 3) (Fin 3) ℝ := fun j k => (p k.succ - p 0) j
      have hAdet : A.det = pkstTetDetL L_v t := by
        rw [Matrix.det_fin_three]
        dsimp [A, p, vert, pkstTetDetL, det3Vec]
        ring
      rw [← hAdet] at hDet0
      obtain ⟨c, hc_ne, hMul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet0
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hc_ne
      have hComb0 : c 0 • (p 1 - p 0) + c 1 • (p 2 - p 0) + c 2 • (p 3 - p 0) = 0 := by
        ext j
        have hj : (A.mulVec c) j = 0 := congrFun hMul j
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, A] at hj
        have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
        have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
        rw [hs0, hs1, hs2] at hj
        simp only [PiLp.sub_apply] at hj
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
        linarith
      let d : Fin 4 → ℝ := ![-(c 0 + c 1 + c 2), c 0, c 1, c 2]
      have hd_sum : ∑ r : Fin 4, d r = 0 := by
        rw [Fin.sum_univ_four]; dsimp [d]; ring
      have hd_vec : d 0 • p 0 + d 1 • p 1 + d 2 • p 2 + d 3 • p 3 = 0 := by
        ext j
        have hj := congrArg (fun x : R3 => x j) hComb0
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, d] at hj ⊢
        dsimp at hj ⊢
        linarith
      let S_d : ℝ := 1 + |d 0| + |d 1| + |d 2| + |d 3|
      have hSd_pos : 0 < S_d := by
        dsimp [S_d]
        linarith [abs_nonneg (d 0), abs_nonneg (d 1), abs_nonneg (d 2), abs_nonneg (d 3)]
      let α : ℝ := 1 / (8 * S_d)
      have hα_pos : 0 < α := div_pos one_pos (by linarith)
      have hα_bound : ∀ r : Fin 4, |α * d r| ≤ 1 / 8 := by
        intro r
        have hdr : |d r| ≤ S_d := by
          fin_cases r <;>
            (dsimp [S_d]; linarith [abs_nonneg (d 0), abs_nonneg (d 1), abs_nonneg (d 2), abs_nonneg (d 3)])
        rw [abs_mul, abs_of_pos hα_pos]
        calc α * |d r| ≤ α * S_d := mul_le_mul_of_nonneg_left hdr (le_of_lt hα_pos)
          _ = 1 / 8 := by dsimp [α]; field_simp [ne_of_gt hSd_pos]
      let lam_pos : Fin 4 → ℝ := fun r => 1 / 4 + α * d r
      let lam_neg : Fin 4 → ℝ := fun r => 1 / 4 - α * d r
      have hBaryMem : ∀ lam : Fin 4 → ℝ, (∀ r, 0 ≤ lam r) → ∑ r, lam r = 1 →
          zhTetBaryComb M.n t lam ∈ M.closedStar v := by
        intro lam hlam0 hlam1
        have hPi0 : ∀ u i : Fin M.n, 0 ≤ (Pi.single u (1 : ℝ) : Fin M.n → ℝ) i := by
          intro u i; by_cases h : i = u <;> simp [h]
        have hPiSum : ∀ u : Fin M.n, ∑ i : Fin M.n, (Pi.single u (1 : ℝ) : Fin M.n → ℝ) i = 1 := by
          intro u; simp
        refine ⟨t, ht, hv_t, ?_, ?_, ?_⟩
        · intro i
          dsimp [zhTetBaryComb]
          nlinarith [hlam0 0, hlam0 1, hlam0 2, hlam0 3,
            hPi0 t.1 i, hPi0 t.2.1 i, hPi0 t.2.2.1 i, hPi0 t.2.2.2 i]
        · dsimp [zhTetBaryComb]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hPiSum, hPiSum, hPiSum, hPiSum]
          rw [Fin.sum_univ_four] at hlam1
          linarith
        · intro i hi
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hi0, hi1, hi2, hi3⟩
          dsimp [zhTetBaryComb]
          simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3]
      have hw_pos : zhTetBaryComb M.n t lam_pos ∈ M.closedStar v := by
        refine hBaryMem lam_pos (fun r => ?_) ?_
        · dsimp [lam_pos]; linarith [(abs_le.mp (hα_bound r)).1]
        · rw [Fin.sum_univ_four] at hd_sum ⊢; dsimp [lam_pos]; nlinarith
      have hw_neg : zhTetBaryComb M.n t lam_neg ∈ M.closedStar v := by
        refine hBaryMem lam_neg (fun r => ?_) ?_
        · dsimp [lam_neg]; linarith [(abs_le.mp (hα_bound r)).2]
        · rw [Fin.sum_univ_four] at hd_sum ⊢; dsimp [lam_neg]; nlinarith
      have hLv_bary : ∀ lam : Fin 4 → ℝ,
          L_v (zhTetBaryComb M.n t lam) = lam 0 • p 0 + lam 1 • p 1 + lam 2 • p 2 + lam 3 • p 3 := by
        intro lam
        dsimp [zhTetBaryComb, p, vert]
        simp only [map_add, map_smul]
      have hLv_eq : L_v (zhTetBaryComb M.n t lam_pos) = L_v (zhTetBaryComb M.n t lam_neg) := by
        rw [hLv_bary, hLv_bary]
        ext j
        have hj := congrArg (fun x : R3 => x j) hd_vec
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, lam_pos, lam_neg] at hj ⊢
        calc (1 / 4 + α * d 0) * (p 0) j + (1 / 4 + α * d 1) * (p 1) j +
            (1 / 4 + α * d 2) * (p 2) j + (1 / 4 + α * d 3) * (p 3) j
            = (1 / 4 - α * d 0) * (p 0) j + (1 / 4 - α * d 1) * (p 1) j +
              (1 / 4 - α * d 2) * (p 2) j + (1 / 4 - α * d 3) * (p 3) j +
              (2 * α) * (d 0 * (p 0) j + d 1 * (p 1) j + d 2 * (p 2) j + d 3 * (p 3) j) := by ring
          _ = (1 / 4 - α * d 0) * (p 0) j + (1 / 4 - α * d 1) * (p 1) j +
              (1 / 4 - α * d 2) * (p 2) j + (1 / 4 - α * d 3) * (p 3) j := by rw [hj]; ring
      have hw_eq : zhTetBaryComb M.n t lam_pos = zhTetBaryComb M.n t lam_neg :=
        hInj_Lv hw_pos hw_neg hLv_eq
      have hEval_vert : ∀ (lam : Fin 4 → ℝ) (r : Fin 4),
          zhTetBaryComb M.n t lam (vert r) = lam r := by
        intro lam r
        have hne : ∀ a b : Fin 4, a ≠ b → vert a ≠ vert b := fun a b hab h => hab (hInj_vert h)
        have h01 : vert 1 ≠ vert 0 := hne 1 0 (by decide)
        have h02 : vert 2 ≠ vert 0 := hne 2 0 (by decide)
        have h03 : vert 3 ≠ vert 0 := hne 3 0 (by decide)
        have h12 : vert 2 ≠ vert 1 := hne 2 1 (by decide)
        have h13 : vert 3 ≠ vert 1 := hne 3 1 (by decide)
        have h23 : vert 3 ≠ vert 2 := hne 3 2 (by decide)
        have ht0 : t.1 = vert 0 := rfl
        have ht1 : t.2.1 = vert 1 := rfl
        have ht2 : t.2.2.1 = vert 2 := rfl
        have ht3 : t.2.2.2 = vert 3 := rfl
        dsimp [zhTetBaryComb]
        rw [ht0, ht1, ht2, ht3]
        fin_cases r
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h02.symm,
            Pi.single_eq_of_ne h03.symm]
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h12.symm,
            Pi.single_eq_of_ne h13.symm]
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h12,
            Pi.single_eq_of_ne h23.symm]
        · simp [Pi.single_eq_same, Pi.single_eq_of_ne h03, Pi.single_eq_of_ne h13,
            Pi.single_eq_of_ne h23]
      have hlam_eq : lam_pos k₀.succ = lam_neg k₀.succ := by
        rw [← hEval_vert lam_pos k₀.succ, ← hEval_vert lam_neg k₀.succ, hw_eq]
      have hdk : d k₀.succ = c k₀ := by fin_cases k₀ <;> rfl
      dsimp [lam_pos, lam_neg] at hlam_eq
      rw [hdk] at hlam_eq
      have hmul0 : α * c k₀ = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with hα0 | hc0
      · linarith
      · exact hk₀ hc0
    constructor
    · intro hv_int
      rcases hInt hv_int with ⟨ε, hε, hBall⟩
      have hδ : 0 < ε / 3 := by linarith
      have hSub : closedCube3 (ε / 3) ⊆ L_v '' M.closedStar v := by
        intro x hx
        refine hBall ?_
        rw [Metric.mem_ball, dist_zero_right]
        exact hCubeNorm hε x hx
      exact (star_shaped_simplicial_cone_cube_and_halfcube_charts M v L_v (ε / 3)
        hNodup hCard4 (hVertMem v) hδ hLv_v hInj_Lv hDetNe).1 hSub
    · intro hv_bdry
      rcases hBdry hv_bdry with ⟨hPos, hZero, ε, hε, hHalfBall⟩
      have hδ : 0 < ε / 3 := by linarith
      refine (star_shaped_simplicial_cone_cube_and_halfcube_charts M v L_v (ε / 3)
        hNodup hCard4 (hVertMem v) hδ hLv_v hInj_Lv hDetNe).2 ⟨?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact hPos w hw
      · rintro x ⟨hx_cube, hx2⟩
        exact hHalfBall ⟨hCubeNorm hε x hx_cube, hx2⟩
      · ext w
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact and_congr_right fun hw => (hZero w hw).symm

  refine ⟨hUpgrade, ?_⟩
  intro N B_in B_out m S_fam ι_fam bic_fam U_in U_out u_N c_in c_out j_a γ₀
    hLoop hStarN hSep hBin_lt hBout_gt hw₀_ex hBic_in
    hCont_γ₀ hPer_γ₀ hMaps_γ₀ hNotNull_γ₀ hNull_γ₀
  classical

  let O_bic : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)
  let S_bdry : Set (Fin N.n → ℝ) :=
    ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ))
  let S_ja_pos : Set (Fin N.n → ℝ) :=
    bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)})

  have ⟨_, _, _, hBdryN_eq, _, _, _, _, _, hSurf10, hDisj_bic, _⟩ := hSep
  rcases hw₀_ex with ⟨w₀, hw₀_carr, hw₀_eval, hw₀_not⟩
  rcases hNull_γ₀ with ⟨H_null, p₀, hp₀_mem, hCont_H, hMem_H, hPer_H, hEnds_H⟩

  obtain ⟨N_ext, π_ext, hMan_ext, hInj_ext, hCarr_ext, hBdry_ext⟩ :=
    ssbc_delete_open_bicollars_subcomplex N B_in B_out m S_fam ι_fam bic_fam U_in U_out
      hStarN hSep ⟨w₀, hw₀_carr, hw₀_not⟩

  have hCompSimp : ∀ (k : ℕ) (s : Finset (Fin k)), IsCompact (zhSimplexCarrier k s) := by
    intro k s
    have hClosed : IsClosed (zhSimplexCarrier k s) := by
      have h1 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, 0 ≤ w i} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin k → ℝ | ∑ i : Fin k, w i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      have h3 : IsClosed {w : Fin k → ℝ | ∀ i : Fin k, i ∉ s → w i = 0} := by
        rw [Set.ofPred_forall]
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ s
        · have hEq : {w : Fin k → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hEq]; exact isClosed_univ
        · have hEq : {w : Fin k → ℝ | i ∉ s → w i = 0} = {w : Fin k → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq]; exact isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩

  have hCompSurf : ∀ S : PBTCCombSurf2, IsCompact S.carrier := by
    intro S
    have hEq : S.carrier = ⋃ f ∈ S.tris.toFinset, zhSimplexCarrier S.n (pbtcTriFinset f) := by
      ext w; simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact S.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ => hCompSimp S.n (pbtcTriFinset f)

  have hCompMan : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion fun t _ => hCompSimp K.n (zhTetFinset t)

  have hBdrySubCarr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen⟩, hw_f⟩
    have hne : (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))) ≠ [] := by
      intro hnil; rw [hnil] at hlen; exact Nat.zero_ne_one hlen
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter, decide_eq_true_eq] at ht_mem
    exact ⟨t, ht_mem.1, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hif => hi (ht_mem.2 hif))⟩

  have hSingleSimp : ∀ {k : ℕ} {s : Finset (Fin k)} {v : Fin k},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier k s := by
    intro k s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i; by_cases h : i = v <;> simp [h]
    · simp
    · intro i hi
      have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hCompSlice : ∀ (j : Fin m) (s₀ : ℝ), s₀ ∈ Set.Icc (-2 : ℝ) 2 →
      IsCompact (bic_fam j '' ((S_fam j).carrier ×ˢ {s₀})) := by
    intro j s₀ hs₀
    have hCont_j := (hSurf10 j).2.2.2.2.1
    have hSub : (S_fam j).carrier ×ˢ {s₀} ⊆ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2 := by
      rintro ⟨u, s⟩ ⟨hu, hs⟩
      rw [Set.mem_singleton_iff] at hs
      exact ⟨hu, hs ▸ hs₀⟩
    exact ((hCompSurf (S_fam j)).prod isCompact_singleton).image_of_continuousOn (hCont_j.mono hSub)

  have hPairEq : ∀ j : Fin m,
      bic_fam j '' ((S_fam j).carrier ×ˢ ({-1, 1} : Set ℝ)) =
        bic_fam j '' ((S_fam j).carrier ×ˢ {(-1 : ℝ)}) ∪
        bic_fam j '' ((S_fam j).carrier ×ˢ {(1 : ℝ)}) := by
    intro j
    ext z
    simp only [Set.mem_image, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    constructor
    · rintro ⟨⟨u, s⟩, ⟨hu, rfl | rfl⟩, rfl⟩
      · exact Or.inl ⟨(u, -1), ⟨hu, rfl⟩, rfl⟩
      · exact Or.inr ⟨(u, 1), ⟨hu, rfl⟩, rfl⟩
    · rintro (⟨⟨u, s⟩, ⟨hu, rfl⟩, rfl⟩ | ⟨⟨u, s⟩, ⟨hu, rfl⟩, rfl⟩)
      · exact ⟨(u, -1), ⟨hu, Or.inl rfl⟩, rfl⟩
      · exact ⟨(u, 1), ⟨hu, Or.inr rfl⟩, rfl⟩

  have hCompS : IsCompact S_bdry := by
    have hEq : S_bdry = ⋃ j : Fin m,
        (bic_fam j '' ((S_fam j).carrier ×ˢ {(-1 : ℝ)}) ∪
         bic_fam j '' ((S_fam j).carrier ×ˢ {(1 : ℝ)})) :=
      Set.iUnion_congr hPairEq
    rw [hEq]
    exact isCompact_iUnion fun j =>
      (hCompSlice j (-1) ⟨by norm_num, by norm_num⟩).union
      (hCompSlice j 1 ⟨by norm_num, by norm_num⟩)

  let Box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hCompBoxImg : IsCompact (H_null '' Box) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hCont_H

  let K_keep : Set (Fin N.n → ℝ) := (S_bdry ∪ H_null '' Box) ∪ {w₀}
  have hCompKeep : IsCompact K_keep := (hCompS.union hCompBoxImg).union isCompact_singleton
  have hNeKeep : K_keep.Nonempty := ⟨w₀, Or.inr (Set.mem_singleton w₀)⟩
  have hContEval : Continuous (pecsLinEval u_N) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

  have hKeepIoo : ∀ z ∈ K_keep, pecsLinEval u_N z ∈ Set.Ioo c_in c_out := by
    rintro z ((hzS | ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩) | rfl)
    · rcases Set.mem_iUnion.mp hzS with ⟨j, ⟨u, s⟩, ⟨hu, hs_pair⟩, rfl⟩
      have hs_icc : s ∈ Set.Icc (-2 : ℝ) 2 := by
        rcases hs_pair with rfl | h1
        · exact ⟨by norm_num, by norm_num⟩
        · rw [Set.mem_singleton_iff] at h1; subst h1; exact ⟨by norm_num, by norm_num⟩
      exact hBic_in j (u, s) ⟨hu, hs_icc⟩
    · exact (hMem_H s hs t ht).1.2
    · exact hw₀_eval

  obtain ⟨z_lo, hz_lo_mem, hMin_lo⟩ :=
    hCompKeep.exists_isMinOn hNeKeep hContEval.continuousOn
  obtain ⟨z_hi, hz_hi_mem, hMax_hi⟩ :=
    hCompKeep.exists_isMaxOn hNeKeep hContEval.continuousOn
  let m_lo : ℝ := pecsLinEval u_N z_lo
  let m_hi : ℝ := pecsLinEval u_N z_hi
  have hm_lo_gt : c_in < m_lo := (hKeepIoo z_lo hz_lo_mem).1
  have hm_hi_lt : m_hi < c_out := (hKeepIoo z_hi hz_hi_mem).2
  have hKeepLo : ∀ z ∈ K_keep, m_lo ≤ pecsLinEval u_N z := isMinOn_iff.mp hMin_lo
  have hKeepHi : ∀ z ∈ K_keep, pecsLinEval u_N z ≤ m_hi := isMaxOn_iff.mp hMax_hi
  have hm_le : m_lo ≤ m_hi :=
    le_trans (hKeepLo w₀ (Or.inr (Set.mem_singleton w₀)))
      (hKeepHi w₀ (Or.inr (Set.mem_singleton w₀)))

  have hEvalComp : ∀ {k l : ℕ} (u : Fin l → ℝ) (L : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ)) (w : Fin k → ℝ),
      pecsLinEval (fun i => pecsLinEval u (L (Pi.single i 1))) w = pecsLinEval u (L w) := by
    intro k l u L w
    have hw_sum : w = ∑ i : Fin k, w i • Pi.single i (1 : ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hLw : L w = ∑ i : Fin k, w i • L (Pi.single i 1) := by
      conv_lhs => rw [hw_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => L.map_smul (w i) (Pi.single i 1)
    rw [hLw]
    dsimp [pecsLinEval]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring

  have hEvalSingle : ∀ {k : ℕ} (u : Fin k → ℝ) (v : Fin k),
      pecsLinEval u (Pi.single v 1) = u v := by
    intro k u v
    dsimp [pecsLinEval]
    rw [Finset.sum_eq_single v]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  let δ_osc : ℝ := min (m_lo - c_in) (c_out - m_hi) / 4
  have hδ_pos : 0 < δ_osc := by
    dsimp [δ_osc]
    have h1 : 0 < min (m_lo - c_in) (c_out - m_hi) := lt_min (by linarith) (by linarith)
    linarith
  have hδ_lo : 4 * δ_osc ≤ m_lo - c_in := by
    dsimp [δ_osc]; linarith [min_le_left (m_lo - c_in) (c_out - m_hi)]
  have hδ_hi : 4 * δ_osc ≤ c_out - m_hi := by
    dsimp [δ_osc]; linarith [min_le_right (m_lo - c_in) (c_out - m_hi)]

  let u_ext : Fin N_ext.n → ℝ := fun v => pecsLinEval u_N (π_ext (Pi.single v 1))
  obtain ⟨M_fine, π_fine, hMan_fine, hInj_fine, hCarr_fine, hBdry_fine, hOsc_fine⟩ :=
    ssbc_iterated_edge_bisect_functional_osc N_ext u_ext δ_osc hMan_ext hδ_pos

  let u_fine : Fin M_fine.n → ℝ := fun v => pecsLinEval u_ext (π_fine (Pi.single v 1))
  have hEval_fine : ∀ w : Fin M_fine.n → ℝ,
      pecsLinEval u_fine w = pecsLinEval u_N (π_ext (π_fine w)) := by
    intro w
    rw [hEvalComp u_ext π_fine w, hEvalComp u_N π_ext (π_fine w)]

  have hlt_in : (3 * c_in + m_lo) / 4 < (c_in + 3 * m_lo) / 4 := by linarith
  obtain ⟨c_in', hc_in'_ioo, hc_in'_notmem⟩ :=
    (Set.Ioo_infinite hlt_in).exists_notMem_finset (Finset.univ.image u_fine)
  have hc_in'_gt_in : c_in < c_in' := by linarith [hc_in'_ioo.1]
  have hc_in'_lt_lo : c_in' < m_lo := by linarith [hc_in'_ioo.2]
  have hc_in'_av : ∀ v : Fin M_fine.n, u_fine v ≠ c_in' := by
    intro v hEq
    exact hc_in'_notmem (hEq ▸ Finset.mem_image_of_mem u_fine (Finset.mem_univ v))

  have hIso_in : ∀ t ∈ M_fine.tets,
      (∃ v₁ ∈ zhTetFinset t, u_fine v₁ < c_in') →
      (∃ v₂ ∈ zhTetFinset t, c_in' < u_fine v₂) →
      ∀ v ∈ zhTetFinset t, ∀ f : Finset (Fin M_fine.n), M_fine.isBdryFace f → v ∉ f := by
    rintro t ht ⟨v₁, hv₁, hlt₁⟩ ⟨v₂, hv₂, hgt₂⟩ v hv f hf hv_f
    have hd1 : |u_fine v - u_fine v₁| < δ_osc := by
      have h := hOsc_fine t ht (Pi.single v 1) (hSingleSimp hv) (Pi.single v₁ 1) (hSingleSimp hv₁)
      simpa only [u_fine] using h
    have hd2 : |u_fine v - u_fine v₂| < δ_osc := by
      have h := hOsc_fine t ht (Pi.single v 1) (hSingleSimp hv) (Pi.single v₂ 1) (hSingleSimp hv₂)
      simpa only [u_fine] using h
    have hv_gt : c_in < u_fine v := by
      linarith [(abs_lt.mp hd2).1, hc_in'_ioo.1, hδ_lo]
    have hv_lt : u_fine v < m_lo := by
      linarith [(abs_lt.mp hd1).2, hc_in'_ioo.2, hδ_lo]
    have hv_bdry : Pi.single v (1 : ℝ) ∈ M_fine.bdryCarrier := ⟨f, hf, hSingleSimp hv_f⟩
    have hz_mem : π_ext (π_fine (Pi.single v 1)) ∈ N.bdryCarrier ∪ S_bdry := by
      rw [← hBdry_ext, ← hBdry_fine]
      exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hv_bdry)
    have hz_eval : pecsLinEval u_N (π_ext (π_fine (Pi.single v 1))) = u_fine v := by
      rw [← hEval_fine, hEvalSingle]
    rcases hz_mem with hz_N | hz_S
    · rw [← hBdryN_eq] at hz_N
      rcases hz_N with hz_in | hz_out
      · linarith [hBin_lt _ hz_in]
      · linarith [hBout_gt _ hz_out]
    · have hz_lo : m_lo ≤ pecsLinEval u_N (π_ext (π_fine (Pi.single v 1))) :=
        hKeepLo _ (Or.inl (Or.inl hz_S))
      linarith

  have hw₀_not_obic : w₀ ∉ O_bic := by
    intro hm
    rcases Set.mem_iUnion.mp hm with ⟨j, ⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    exact hw₀_not (Set.mem_iUnion.mpr ⟨j, ⟨(u, s), ⟨hu, by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩⟩)

  have hw₀_ext_mem : w₀ ∈ π_ext '' N_ext.carrier := by
    rw [hCarr_ext]; exact ⟨hw₀_carr, hw₀_not_obic⟩
  rcases hw₀_ext_mem with ⟨w₀_ext, hw₀_ext_carr, hw₀_ext_eq⟩
  rw [← hCarr_fine] at hw₀_ext_carr
  rcases hw₀_ext_carr with ⟨w₀_fine, hw₀_fine_carr, hw₀_fine_eq⟩
  have hw₀_fine_eval : pecsLinEval u_fine w₀_fine = pecsLinEval u_N w₀ := by
    rw [hEval_fine, hw₀_fine_eq, hw₀_ext_eq]
  have hw₀_fine_gt : c_in' < pecsLinEval u_fine w₀_fine := by
    have hw₀_ge_lo : m_lo ≤ pecsLinEval u_N w₀ := hKeepLo w₀ (Or.inr (Set.mem_singleton w₀))
    linarith [hc_in'_lt_lo]

  obtain ⟨M_mid, π_cut1, hMan_mid, hInj_cut1, hCarr_cut1, hBdry_cut1, hRef_cut1⟩ :=
    ssbc_interior_isolated_halfspace_prism_cut M_fine u_fine c_in'
      hMan_fine hc_in'_av hIso_in ⟨w₀_fine, hw₀_fine_carr, hw₀_fine_gt⟩

  let u_mid : Fin M_mid.n → ℝ := fun v => pecsLinEval u_fine (π_cut1 (Pi.single v 1))
  let neg_u_mid : Fin M_mid.n → ℝ := fun v => -u_mid v
  have hEval_mid : ∀ w : Fin M_mid.n → ℝ,
      pecsLinEval u_mid w = pecsLinEval u_fine (π_cut1 w) :=
    hEvalComp u_fine π_cut1
  have hEval_neg_mid : ∀ w : Fin M_mid.n → ℝ,
      pecsLinEval neg_u_mid w = -pecsLinEval u_mid w := by
    intro w
    dsimp [pecsLinEval, neg_u_mid]
    simp only [neg_mul, Finset.sum_neg_distrib]

  have hlt_out : (3 * m_hi + c_out) / 4 < (m_hi + 3 * c_out) / 4 := by linarith
  obtain ⟨c_out', hc_out'_ioo, hc_out'_notmem⟩ :=
    (Set.Ioo_infinite hlt_out).exists_notMem_finset (Finset.univ.image u_mid)
  have hc_out'_gt_hi : m_hi < c_out' := by linarith [hc_out'_ioo.1]
  have hc_out'_lt_out : c_out' < c_out := by linarith [hc_out'_ioo.2]
  have hc_out'_av : ∀ v : Fin M_mid.n, neg_u_mid v ≠ -c_out' := by
    intro v hEq
    have hEq' : u_mid v = c_out' := by dsimp [neg_u_mid] at hEq; linarith
    exact hc_out'_notmem (hEq' ▸ Finset.mem_image_of_mem u_mid (Finset.mem_univ v))

  have hIso_out : ∀ t' ∈ M_mid.tets,
      (∃ v₁ ∈ zhTetFinset t', neg_u_mid v₁ < -c_out') →
      (∃ v₂ ∈ zhTetFinset t', -c_out' < neg_u_mid v₂) →
      ∀ v ∈ zhTetFinset t', ∀ f : Finset (Fin M_mid.n), M_mid.isBdryFace f → v ∉ f := by
    rintro t' ht' ⟨v₁, hv₁, hlt₁⟩ ⟨v₂, hv₂, hgt₂⟩ v hv f hf hv_f
    rcases hRef_cut1 t' ht' with ⟨t, ht, hSub_t⟩
    have hp_v : π_cut1 (Pi.single v 1) ∈ zhSimplexCarrier M_fine.n (zhTetFinset t) :=
      hSub_t (Set.mem_image_of_mem _ (hSingleSimp hv))
    have hp_v1 : π_cut1 (Pi.single v₁ 1) ∈ zhSimplexCarrier M_fine.n (zhTetFinset t) :=
      hSub_t (Set.mem_image_of_mem _ (hSingleSimp hv₁))
    have hp_v2 : π_cut1 (Pi.single v₂ 1) ∈ zhSimplexCarrier M_fine.n (zhTetFinset t) :=
      hSub_t (Set.mem_image_of_mem _ (hSingleSimp hv₂))
    have hd1 : |u_mid v - u_mid v₁| < δ_osc := by
      have h := hOsc_fine t ht _ hp_v _ hp_v1
      simpa only [u_mid, u_fine, hEvalComp u_ext π_fine] using h
    have hd2 : |u_mid v - u_mid v₂| < δ_osc := by
      have h := hOsc_fine t ht _ hp_v _ hp_v2
      simpa only [u_mid, u_fine, hEvalComp u_ext π_fine] using h
    have hv1_gt : c_out' < u_mid v₁ := by dsimp [neg_u_mid] at hlt₁; linarith
    have hv2_lt : u_mid v₂ < c_out' := by dsimp [neg_u_mid] at hgt₂; linarith
    have hv_gt : m_hi < u_mid v := by
      linarith [(abs_lt.mp hd1).1, hc_out'_ioo.1, hδ_hi]
    have hv_lt : u_mid v < c_out := by
      linarith [(abs_lt.mp hd2).2, hc_out'_ioo.2, hδ_hi]
    have hv_bdry : Pi.single v (1 : ℝ) ∈ M_mid.bdryCarrier := ⟨f, hf, hSingleSimp hv_f⟩
    have hwf_mem : π_cut1 (Pi.single v 1) ∈ π_cut1 '' M_mid.bdryCarrier :=
      Set.mem_image_of_mem _ hv_bdry
    rw [hBdry_cut1] at hwf_mem
    rcases hwf_mem with ⟨hwf_bdry, _⟩ | ⟨_, hwf_eq⟩
    · have hz_mem : π_ext (π_fine (π_cut1 (Pi.single v 1))) ∈ N.bdryCarrier ∪ S_bdry := by
        rw [← hBdry_ext, ← hBdry_fine]
        exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hwf_bdry)
      have hz_eval : pecsLinEval u_N (π_ext (π_fine (π_cut1 (Pi.single v 1)))) = u_mid v := by
        dsimp [u_mid]; rw [hEval_fine]
      rcases hz_mem with hz_N | hz_S
      · rw [← hBdryN_eq] at hz_N
        rcases hz_N with hz_in | hz_out
        · linarith [hBin_lt _ hz_in]
        · linarith [hBout_gt _ hz_out]
      · have hz_hi : pecsLinEval u_N (π_ext (π_fine (π_cut1 (Pi.single v 1)))) ≤ m_hi :=
          hKeepHi _ (Or.inl (Or.inl hz_S))
        linarith
    · have hEq_mid : u_mid v = c_in' := hwf_eq
      linarith [hc_in'_ioo.2]

  have hw₀_mid_mem : w₀_fine ∈ π_cut1 '' M_mid.carrier := by
    rw [hCarr_cut1]; exact ⟨hw₀_fine_carr, le_of_lt hw₀_fine_gt⟩
  rcases hw₀_mid_mem with ⟨w₀_mid, hw₀_mid_carr, hw₀_mid_eq⟩
  have hw₀_mid_gt : -c_out' < pecsLinEval neg_u_mid w₀_mid := by
    rw [hEval_neg_mid, hEval_mid, hw₀_mid_eq, hw₀_fine_eval]
    have hw₀_le_hi : pecsLinEval u_N w₀ ≤ m_hi := hKeepHi w₀ (Or.inr (Set.mem_singleton w₀))
    linarith [hc_out'_ioo.1]

  obtain ⟨W, π_cut2, hMan_W, hInj_cut2, hCarr_cut2, hBdry_cut2, _⟩ :=
    ssbc_interior_isolated_halfspace_prism_cut M_mid neg_u_mid (-c_out')
      hMan_mid hc_out'_av hIso_out ⟨w₀_mid, hw₀_mid_carr, hw₀_mid_gt⟩

  have hPL_W : IsZHOrientablePLMan3 W := (hUpgrade W hMan_W).1
  let π_W : (Fin W.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ) :=
    π_ext.comp (π_fine.comp (π_cut1.comp π_cut2))
  have hCont_πW : Continuous π_W := LinearMap.continuous_of_finiteDimensional π_W

  have hW_to_mid : ∀ w ∈ W.carrier, π_cut2 w ∈ M_mid.carrier ∧ pecsLinEval u_mid (π_cut2 w) ≤ c_out' := by
    intro w hw
    have hm : π_cut2 w ∈ π_cut2 '' W.carrier := Set.mem_image_of_mem _ hw
    rw [hCarr_cut2] at hm
    rcases hm with ⟨hm_carr, hm_le⟩
    rw [hEval_neg_mid] at hm_le
    exact ⟨hm_carr, by linarith⟩

  have hMid_to_fine : ∀ w ∈ M_mid.carrier, π_cut1 w ∈ M_fine.carrier ∧ c_in' ≤ pecsLinEval u_fine (π_cut1 w) := by
    intro w hw
    have hm : π_cut1 w ∈ π_cut1 '' M_mid.carrier := Set.mem_image_of_mem _ hw
    rwa [hCarr_cut1] at hm

  have hFine_to_ext : ∀ w ∈ M_fine.carrier, π_fine w ∈ N_ext.carrier := by
    intro w hw
    rw [← hCarr_fine]; exact Set.mem_image_of_mem _ hw

  have hInj_W : Set.InjOn π_W W.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hm₁ := (hW_to_mid w₁ hw₁).1
    have hm₂ := (hW_to_mid w₂ hw₂).1
    have hf₁ := (hMid_to_fine _ hm₁).1
    have hf₂ := (hMid_to_fine _ hm₂).1
    have he₁ := hFine_to_ext _ hf₁
    have he₂ := hFine_to_ext _ hf₂
    exact hInj_cut2 hw₁ hw₂ (hInj_cut1 hm₁ hm₂ (hInj_fine hf₁ hf₂ (hInj_ext he₁ he₂ hEq)))

  let C_W : Set (Fin N.n → ℝ) :=
    {z ∈ N.carrier \ O_bic | pecsLinEval u_N z ∈ Set.Icc c_in' c_out'}

  have hCarr_W : π_W '' W.carrier = C_W := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hW_to_mid w hw with ⟨hm, hle_out⟩
      rcases hMid_to_fine _ hm with ⟨hf, hge_in⟩
      have he := hFine_to_ext _ hf
      have hz_carr : π_W w ∈ N.carrier \ O_bic := by
        rw [← hCarr_ext]; exact Set.mem_image_of_mem _ he
      have hz_eval : pecsLinEval u_N (π_W w) = pecsLinEval u_fine (π_cut1 (π_cut2 w)) :=
        (hEval_fine _).symm
      rw [hEval_mid] at hle_out
      exact ⟨hz_carr, by rw [hz_eval]; exact ⟨hge_in, hle_out⟩⟩
    · rintro ⟨hz_carr, hge_in, hle_out⟩
      rw [← hCarr_ext] at hz_carr
      rcases hz_carr with ⟨w_e, hwe, rfl⟩
      rw [← hCarr_fine] at hwe
      rcases hwe with ⟨w_f, hwf, rfl⟩
      have hge_f : c_in' ≤ pecsLinEval u_fine w_f := by rwa [hEval_fine]
      have hwf_img : w_f ∈ π_cut1 '' M_mid.carrier := by
        rw [hCarr_cut1]; exact ⟨hwf, hge_f⟩
      rcases hwf_img with ⟨w_m, hwm, rfl⟩
      have hle_m : -c_out' ≤ pecsLinEval neg_u_mid w_m := by
        rw [hEval_neg_mid, hEval_mid, hEval_fine]
        linarith
      have hwm_img : w_m ∈ π_cut2 '' W.carrier := by
        rw [hCarr_cut2]; exact ⟨hwm, hle_m⟩
      rcases hwm_img with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩

  have hBdryW_fwd : ∀ w ∈ W.bdryCarrier,
      π_W w ∈ S_bdry ∨ pecsLinEval u_N (π_W w) = c_in' ∨ pecsLinEval u_N (π_W w) = c_out' := by
    intro w hw
    have hw_carr : w ∈ W.carrier := hBdrySubCarr W hw
    have hz_CW : π_W w ∈ C_W := by rw [← hCarr_W]; exact Set.mem_image_of_mem _ hw_carr
    have hm : π_cut2 w ∈ π_cut2 '' W.bdryCarrier := Set.mem_image_of_mem _ hw
    rw [hBdry_cut2] at hm
    rcases hm with ⟨hm_bdry, _⟩ | ⟨_, hm_eq⟩
    · have hf : π_cut1 (π_cut2 w) ∈ π_cut1 '' M_mid.bdryCarrier :=
        Set.mem_image_of_mem _ hm_bdry
      rw [hBdry_cut1] at hf
      rcases hf with ⟨hf_bdry, _⟩ | ⟨_, hf_eq⟩
      · have hz_ext : π_W w ∈ N.bdryCarrier ∪ S_bdry := by
          rw [← hBdry_ext, ← hBdry_fine]
          exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hf_bdry)
        rcases hz_ext with hz_N | hz_S
        · exfalso
          rw [← hBdryN_eq] at hz_N
          rcases hz_N with hz_in | hz_out
          · linarith [hBin_lt _ hz_in, hz_CW.2.1, hc_in'_gt_in]
          · linarith [hBout_gt _ hz_out, hz_CW.2.2, hc_out'_lt_out]
        · exact Or.inl hz_S
      · right; left
        dsimp [π_W]
        rw [← hEval_fine]; exact hf_eq
    · right; right
      dsimp [π_W]
      rw [hEval_neg_mid, hEval_mid, hEval_fine] at hm_eq
      linarith

  have hS_sub_bdryW : S_bdry ⊆ π_W '' W.bdryCarrier := by
    intro z hz
    have hz_lo : m_lo ≤ pecsLinEval u_N z := hKeepLo z (Or.inl (Or.inl hz))
    have hz_hi : pecsLinEval u_N z ≤ m_hi := hKeepHi z (Or.inl (Or.inl hz))
    have hz_ext : z ∈ π_ext '' N_ext.bdryCarrier := by
      rw [hBdry_ext]; exact Or.inr hz
    rcases hz_ext with ⟨w_e, hwe, rfl⟩
    rw [← hBdry_fine] at hwe
    rcases hwe with ⟨w_f, hwf, rfl⟩
    have hwf_ge : c_in' ≤ pecsLinEval u_fine w_f := by
      rw [hEval_fine]; linarith [hc_in'_lt_lo]
    have hwf_img : w_f ∈ π_cut1 '' M_mid.bdryCarrier := by
      rw [hBdry_cut1]; exact Or.inl ⟨hwf, hwf_ge⟩
    rcases hwf_img with ⟨w_m, hwm, rfl⟩
    have hwm_ge : -c_out' ≤ pecsLinEval neg_u_mid w_m := by
      rw [hEval_neg_mid, hEval_mid, hEval_fine]; linarith [hc_out'_gt_hi]
    have hwm_img : w_m ∈ π_cut2 '' W.bdryCarrier := by
      rw [hBdry_cut2]; exact Or.inl ⟨hwm, hwm_ge⟩
    rcases hwm_img with ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

  let S_other : Set (Fin N.n → ℝ) :=
    (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(-1 : ℝ)})) ∪
    (⋃ j ∈ Finset.univ.erase j_a,
      (bic_fam j '' ((S_fam j).carrier ×ˢ {(-1 : ℝ)}) ∪
       bic_fam j '' ((S_fam j).carrier ×ˢ {(1 : ℝ)})))

  have hClosed_Sother : IsClosed S_other := by
    refine (hCompSlice j_a (-1) ⟨by norm_num, by norm_num⟩).isClosed.union ?_
    exact (Finset.univ.erase j_a).finite_toSet.isClosed_biUnion fun j _ =>
      (hCompSlice j (-1) ⟨by norm_num, by norm_num⟩).isClosed.union
      (hCompSlice j 1 ⟨by norm_num, by norm_num⟩).isClosed

  have hS_decomp : S_bdry = S_ja_pos ∪ S_other := by
    ext z
    constructor
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
      rw [hPairEq j] at hj
      by_cases hja : j = j_a
      · subst hja
        rcases hj with hj_neg | hj_pos
        · exact Or.inr (Or.inl hj_neg)
        · exact Or.inl hj_pos
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩, hj⟩))
    · rintro (hz_pos | (hz_neg | hz_rem))
      · exact Set.mem_iUnion.mpr ⟨j_a, (hPairEq j_a).symm ▸ Or.inr hz_pos⟩
      · exact Set.mem_iUnion.mpr ⟨j_a, (hPairEq j_a).symm ▸ Or.inl hz_neg⟩
      · rcases Set.mem_iUnion₂.mp hz_rem with ⟨j, _, hj⟩
        exact Set.mem_iUnion.mpr ⟨j, (hPairEq j).symm ▸ hj⟩

  have hDisj_ja_other : Disjoint S_ja_pos S_other := by
    rw [Set.disjoint_left]
    rintro z ⟨⟨u₁, s₁⟩, ⟨hu₁, hs₁⟩, rfl⟩ hz_other
    rw [Set.mem_singleton_iff] at hs₁; subst hs₁
    rcases hz_other with ⟨⟨u₂, s₂⟩, ⟨hu₂, hs₂⟩, hEq⟩ | hz_rem
    · rw [Set.mem_singleton_iff] at hs₂; subst hs₂
      have hInj_a := (hSurf10 j_a).2.2.2.2.2.1
      have hp := hInj_a ⟨hu₂, by norm_num, by norm_num⟩ ⟨hu₁, by norm_num, by norm_num⟩ hEq
      have hs_eq : (-1 : ℝ) = 1 := congrArg Prod.snd hp
      norm_num at hs_eq
    · rcases Set.mem_iUnion₂.mp hz_rem with ⟨j, hj_er, hj_mem⟩
      have hne : j_a ≠ j := (Finset.mem_erase.mp hj_er).1.symm
      have hz1 : bic_fam j_a (u₁, 1) ∈ bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
        ⟨(u₁, 1), ⟨hu₁, by norm_num, by norm_num⟩, rfl⟩
      have hz2 : bic_fam j_a (u₁, 1) ∈ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
        rcases hj_mem with ⟨⟨u₂, s₂⟩, ⟨hu₂, hs₂⟩, hEq⟩ | ⟨⟨u₂, s₂⟩, ⟨hu₂, hs₂⟩, hEq⟩
        · rw [Set.mem_singleton_iff] at hs₂; subst hs₂
          exact ⟨(u₂, -1), ⟨hu₂, by norm_num, by norm_num⟩, hEq⟩
        · rw [Set.mem_singleton_iff] at hs₂; subst hs₂
          exact ⟨(u₂, 1), ⟨hu₂, by norm_num, by norm_num⟩, hEq⟩
      exact Set.disjoint_left.mp (hDisj_bic j_a j hne) hz1 hz2

  let K_other : Set (Fin N.n → ℝ) :=
    {z | pecsLinEval u_N z ≤ c_in'} ∪ {z | c_out' ≤ pecsLinEval u_N z} ∪ S_other
  have hClosed_Kother : IsClosed K_other :=
    ((isClosed_le hContEval continuous_const).union
      (isClosed_le continuous_const hContEval)).union hClosed_Sother

  let O_B : Set (Fin W.n → ℝ) := (π_W ⁻¹' K_other)ᶜ
  have hOpen_OB : IsOpen O_B := isOpen_compl_iff.mpr (hClosed_Kother.preimage hCont_πW)

  have hOB_bdry_iff : ∀ w ∈ W.bdryCarrier, w ∈ O_B ↔ π_W w ∈ S_ja_pos := by
    intro w hw
    constructor
    · intro hw_OB
      have hnot : π_W w ∉ K_other := hw_OB
      rcases hBdryW_fwd w hw with hz_S | hEq_in | hEq_out
      · rw [hS_decomp] at hz_S
        rcases hz_S with hz_pos | hz_oth
        · exact hz_pos
        · exact False.elim (hnot (Or.inr hz_oth))
      · exact False.elim (hnot (Or.inl (Or.inl (le_of_eq hEq_in))))
      · exact False.elim (hnot (Or.inl (Or.inr (le_of_eq hEq_out.symm))))
    · intro hz_pos hmem_K
      have hz_S : π_W w ∈ S_bdry := by rw [hS_decomp]; exact Or.inl hz_pos
      have hlo : m_lo ≤ pecsLinEval u_N (π_W w) := hKeepLo _ (Or.inl (Or.inl hz_S))
      have hhi : pecsLinEval u_N (π_W w) ≤ m_hi := hKeepHi _ (Or.inl (Or.inl hz_S))
      rcases hmem_K with (hle_in | hge_out) | hz_oth
      · change pecsLinEval u_N (π_W w) ≤ c_in' at hle_in
        linarith [hc_in'_lt_lo]
      · change c_out' ≤ pecsLinEval u_N (π_W w) at hge_out
        linarith [hc_out'_gt_hi]
      · exact Set.disjoint_left.mp hDisj_ja_other hz_pos hz_oth

  have hImg_OB_bdry : π_W '' (O_B ∩ W.bdryCarrier) = S_ja_pos := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw_OB, hw_bdry⟩, rfl⟩
      exact (hOB_bdry_iff w hw_bdry).mp hw_OB
    · intro hz_pos
      have hz_S : z ∈ S_bdry := by rw [hS_decomp]; exact Or.inl hz_pos
      rcases hS_sub_bdryW hz_S with ⟨w, hw_bdry, rfl⟩
      exact ⟨w, ⟨(hOB_bdry_iff w hw_bdry).mpr hz_pos, hw_bdry⟩, rfl⟩

  have : CompactSpace ↥W.carrier := isCompact_iff_compactSpace.mp (hCompMan W)
  let g_W : ↥W.carrier → ↥C_W :=
    fun x => ⟨π_W x.1, hCarr_W ▸ Set.mem_image_of_mem π_W x.2⟩
  have hBij_gW : Function.Bijective g_W := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hInj_W x.2 y.2 (Subtype.ext_iff.mp hxy))
    · rintro ⟨z, hz⟩
      rw [← hCarr_W] at hz
      rcases hz with ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have hCont_gW : Continuous g_W :=
    (hCont_πW.comp continuous_subtype_val).subtype_mk _
  let e_W : ↥W.carrier ≃ ↥C_W := Equiv.ofBijective g_W hBij_gW
  have hCont_esymm : Continuous e_W.symm :=
    (show Continuous ⇑e_W from hCont_gW).continuous_symm_of_equiv_compact_to_t2
  have heW_apply : ∀ w (hw : w ∈ W.carrier) (hz : π_W w ∈ C_W),
      (e_W.symm ⟨π_W w, hz⟩).1 = w := by
    intro w hw hz
    have hEq : e_W ⟨w, hw⟩ = ⟨π_W w, hz⟩ := rfl
    rw [← hEq, e_W.symm_apply_apply]
  have heW_right : ∀ z (hz : z ∈ C_W), π_W (e_W.symm ⟨z, hz⟩).1 = z := by
    intro z hz
    exact congrArg Subtype.val (e_W.apply_symm_apply ⟨z, hz⟩)

  have hS_sub_CW : S_ja_pos ⊆ C_W := by
    intro z hz
    rw [← hImg_OB_bdry] at hz
    rcases hz with ⟨w, ⟨_, hw_bdry⟩, rfl⟩
    rw [← hCarr_W]
    exact Set.mem_image_of_mem _ (hBdrySubCarr W hw_bdry)

  have heW_ja_bdry : ∀ z (hz : z ∈ S_ja_pos),
      (e_W.symm ⟨z, hS_sub_CW hz⟩).1 ∈ O_B ∩ W.bdryCarrier := by
    intro z hz
    have hz' : z ∈ π_W '' (O_B ∩ W.bdryCarrier) := by rwa [hImg_OB_bdry]
    rcases hz' with ⟨w, ⟨hw_OB, hw_bdry⟩, rfl⟩
    rw [heW_apply w (hBdrySubCarr W hw_bdry) (hS_sub_CW hz)]
    exact ⟨hw_OB, hw_bdry⟩

  have hBox_sub_CW : ∀ p ∈ Box, H_null p ∈ C_W := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hm := hMem_H s hs t ht
    have hmem_keep : H_null (s, t) ∈ K_keep :=
      Or.inl (Or.inr ⟨(s, t), ⟨hs, ht⟩, rfl⟩)
    exact ⟨⟨hm.1.1, hm.2⟩,
      le_trans (le_of_lt hc_in'_lt_lo) (hKeepLo _ hmem_keep),
      le_trans (hKeepHi _ hmem_keep) (le_of_lt hc_out'_gt_hi)⟩

  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let w_base : Fin W.n → ℝ := (e_W.symm ⟨γ₀ 0, hS_sub_CW (hMaps_γ₀ h0_mem)⟩).1
  let γ₀_W : ℝ → (Fin W.n → ℝ) := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      (e_W.symm ⟨γ₀ t, hS_sub_CW (hMaps_γ₀ ht)⟩).1
    else w_base

  have hCont_γ₀W : ContinuousOn γ₀_W (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Set.Icc (0 : ℝ) 1).domRestrict γ₀_W =
        fun x : ↥(Set.Icc (0 : ℝ) 1) => (e_W.symm ⟨γ₀ x.1, hS_sub_CW (hMaps_γ₀ x.2)⟩).1 := by
      funext x; exact dif_pos x.2
    rw [hEq]
    exact continuous_subtype_val.comp
      (hCont_esymm.comp ((continuousOn_iff_continuous_domRestrict.mp hCont_γ₀).subtype_mk _))

  have hPer_γ₀W : γ₀_W 0 = γ₀_W 1 := by
    dsimp [γ₀_W]
    rw [dif_pos h0_mem, dif_pos h1_mem]
    exact congrArg (fun x => (e_W.symm x).1) (Subtype.ext hPer_γ₀)

  have hMaps_γ₀W : Set.MapsTo γ₀_W (Set.Icc (0 : ℝ) 1) (O_B ∩ W.bdryCarrier) := by
    intro t ht
    dsimp [γ₀_W]
    rw [dif_pos ht]
    exact heW_ja_bdry (γ₀ t) (hMaps_γ₀ ht)

  have hNull_γ₀W : IsZHNullhomotopicLoopIn W.carrier γ₀_W := by
    have hp10_box : ((1 : ℝ), (0 : ℝ)) ∈ Box := ⟨h1_mem, h0_mem⟩
    have hp₀_CW : p₀ ∈ C_W := by
      rw [← (hEnds_H 0 h0_mem).2]
      exact hBox_sub_CW (1, 0) hp10_box
    let p₀_W : Fin W.n → ℝ := (e_W.symm ⟨p₀, hp₀_CW⟩).1
    let H_W : ℝ × ℝ → (Fin W.n → ℝ) := fun p =>
      if hp : p ∈ Box then (e_W.symm ⟨H_null p, hBox_sub_CW p hp⟩).1 else p₀_W
    have hCont_HW : ContinuousOn H_W Box := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Box.domRestrict H_W =
          fun x : ↥Box => (e_W.symm ⟨H_null x.1, hBox_sub_CW x.1 x.2⟩).1 := by
        funext x; exact dif_pos x.2
      rw [hEq]
      exact continuous_subtype_val.comp
        (hCont_esymm.comp ((continuousOn_iff_continuous_domRestrict.mp hCont_H).subtype_mk _))
    refine ⟨H_W, p₀_W, (e_W.symm ⟨p₀, hp₀_CW⟩).2, hCont_HW, ?_, ?_, ?_⟩
    · intro s hs t ht
      have hp : (s, t) ∈ Box := ⟨hs, ht⟩
      dsimp [H_W]; rw [dif_pos hp]
      exact (e_W.symm _).2
    · intro s hs
      have hp0 : (s, (0 : ℝ)) ∈ Box := ⟨hs, h0_mem⟩
      have hp1 : (s, (1 : ℝ)) ∈ Box := ⟨hs, h1_mem⟩
      dsimp [H_W]; rw [dif_pos hp0, dif_pos hp1]
      exact congrArg (fun x => (e_W.symm x).1) (Subtype.ext (hPer_H s hs))
    · intro t ht
      have hp0 : ((0 : ℝ), t) ∈ Box := ⟨h0_mem, ht⟩
      have hp1 : ((1 : ℝ), t) ∈ Box := ⟨h1_mem, ht⟩
      constructor
      · dsimp [H_W, γ₀_W]; rw [dif_pos hp0, dif_pos ht]
        exact congrArg (fun x => (e_W.symm x).1) (Subtype.ext (hEnds_H t ht).1)
      · dsimp [H_W]; rw [dif_pos hp1]
        exact congrArg (fun x => (e_W.symm x).1) (Subtype.ext (hEnds_H t ht).2)

  have hNotNull_γ₀W : ¬ IsZHNullhomotopicLoopIn (O_B ∩ W.bdryCarrier) γ₀_W := by
    rintro ⟨H_b, q₀, hq₀, hCont_Hb, hMem_Hb, hPer_Hb, hEnds_Hb⟩
    apply hNotNull_γ₀
    refine ⟨fun p => π_W (H_b p), π_W q₀, ?_, hCont_πW.comp_continuousOn hCont_Hb, ?_, ?_, ?_⟩
    · change π_W q₀ ∈ S_ja_pos
      rw [← hImg_OB_bdry]; exact Set.mem_image_of_mem _ hq₀
    · intro s hs t ht
      change π_W (H_b (s, t)) ∈ S_ja_pos
      rw [← hImg_OB_bdry]; exact Set.mem_image_of_mem _ (hMem_Hb s hs t ht)
    · intro s hs; exact congrArg π_W (hPer_Hb s hs)
    · intro t ht
      refine ⟨?_, congrArg π_W (hEnds_Hb t ht).2⟩
      dsimp only
      rw [(hEnds_Hb t ht).1]
      dsimp [γ₀_W]; rw [dif_pos ht]
      exact heW_right (γ₀ t) (hS_sub_CW (hMaps_γ₀ ht))

  obtain ⟨E_Δ, hPA_Δ, hInj_Δ, hSub_Δ, hBdry_Δ, hRim_Δ, hNotNull_Δ⟩ :=
    hLoop W O_B γ₀_W hPL_W hOpen_OB hCont_γ₀W hPer_γ₀W hMaps_γ₀W hNull_γ₀W hNotNull_γ₀W

  let E_N : R3 → (Fin N.n → ℝ) := fun x => π_W (E_Δ x)
  refine ⟨E_N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hPA_Δ with ⟨hCont_Δ, cells, hPart, hAff⟩
    refine ⟨hCont_πW.comp_continuousOn hCont_Δ, cells, hPart, ?_⟩
    intro H hH
    rcases hAff H hH with ⟨A_H, hEq_H⟩
    refine ⟨π_W.toAffineMap.comp A_H, ?_⟩
    intro x hx
    change π_W (E_Δ x) = π_W (A_H x)
    rw [hEq_H hx]
  · intro x₁ hx₁ x₂ hx₂ hEq
    exact hInj_Δ hx₁ hx₂
      (hInj_W (hSub_Δ (Set.mem_image_of_mem _ hx₁)) (hSub_Δ (Set.mem_image_of_mem _ hx₂)) hEq)
  · intro x hx
    have hw_carr : E_Δ x ∈ W.carrier := hSub_Δ (Set.mem_image_of_mem _ hx)
    have hz_CW : E_N x ∈ C_W := by
      rw [← hCarr_W]; exact Set.mem_image_of_mem _ hw_carr
    refine ⟨⟨hz_CW.1.1, ?_⟩, hz_CW.1.2⟩
    intro hz_bdryN
    rw [← hBdryN_eq] at hz_bdryN
    rcases hz_bdryN with hz_in | hz_out
    · linarith [hBin_lt _ hz_in, hz_CW.2.1, hc_in'_gt_in]
    · linarith [hBout_gt _ hz_out, hz_CW.2.2, hc_out'_lt_out]
  · intro x hx
    have hw_carr : E_Δ x ∈ W.carrier := hSub_Δ (Set.mem_image_of_mem _ hx)
    have hz_CW : E_N x ∈ C_W := by
      rw [← hCarr_W]; exact Set.mem_image_of_mem _ hw_carr
    exact ⟨by linarith [hz_CW.2.1, hc_in'_gt_in], by linarith [hz_CW.2.2, hc_out'_lt_out]⟩
  · intro x hx
    constructor
    · intro hz_S
      rcases hS_sub_bdryW hz_S with ⟨w_b, hwb_bdry, hwb_eq⟩
      have hw_carr : E_Δ x ∈ W.carrier := hSub_Δ (Set.mem_image_of_mem _ hx)
      have hEq_w : E_Δ x = w_b := hInj_W hw_carr (hBdrySubCarr W hwb_bdry) hwb_eq.symm
      exact (hBdry_Δ x hx).mp (hEq_w ▸ hwb_bdry)
    · intro hmax
      have hw_OB : E_Δ x ∈ O_B ∩ W.bdryCarrier := hRim_Δ x hx hmax
      have hz_pos : E_N x ∈ S_ja_pos := by
        rw [← hImg_OB_bdry]; exact Set.mem_image_of_mem _ hw_OB
      change E_N x ∈ S_bdry
      rw [hS_decomp]; exact Or.inl hz_pos
  · intro x hx hmax
    have hw_OB : E_Δ x ∈ O_B ∩ W.bdryCarrier := hRim_Δ x hx hmax
    change E_N x ∈ S_ja_pos
    rw [← hImg_OB_bdry]; exact Set.mem_image_of_mem _ hw_OB
  · rintro ⟨H_rim, q_rim, hq_rim, hCont_Hrim, hMem_Hrim, hPer_Hrim, hEnds_Hrim⟩
    apply hNotNull_Δ
    have hRim_cube : ∀ t ∈ Set.Icc (0 : ℝ) 1, zhSqRim t ∈ closedCube3 1 := by
      rintro t ⟨ht0, ht1⟩ i
      unfold zhSqRim
      split_ifs with h14 h12 h34
      · fin_cases i
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp [BraidClosure.mkR3]
      · fin_cases i
        · simp [BraidClosure.mkR3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]
      · fin_cases i
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp [BraidClosure.mkR3]
      · fin_cases i
        · simp [BraidClosure.mkR3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]
    let q_W : Fin W.n → ℝ := (e_W.symm ⟨q_rim, hS_sub_CW hq_rim⟩).1
    let H_lift : ℝ × ℝ → (Fin W.n → ℝ) := fun p =>
      if hp : p ∈ Box then
        (e_W.symm ⟨H_rim p, hS_sub_CW (hMem_Hrim p.1 hp.1 p.2 hp.2)⟩).1
      else q_W
    have hCont_Hlift : ContinuousOn H_lift Box := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Box.domRestrict H_lift =
          fun x : ↥Box =>
            (e_W.symm ⟨H_rim x.1, hS_sub_CW (hMem_Hrim x.1.1 x.2.1 x.1.2 x.2.2)⟩).1 := by
        funext x; exact dif_pos x.2
      rw [hEq]
      exact continuous_subtype_val.comp
        (hCont_esymm.comp ((continuousOn_iff_continuous_domRestrict.mp hCont_Hrim).subtype_mk _))
    refine ⟨H_lift, q_W, heW_ja_bdry q_rim hq_rim, hCont_Hlift, ?_, ?_, ?_⟩
    · intro s hs t ht
      have hp : (s, t) ∈ Box := ⟨hs, ht⟩
      dsimp [H_lift]; rw [dif_pos hp]
      exact heW_ja_bdry _ (hMem_Hrim s hs t ht)
    · intro s hs
      have hp0 : (s, (0 : ℝ)) ∈ Box := ⟨hs, h0_mem⟩
      have hp1 : (s, (1 : ℝ)) ∈ Box := ⟨hs, h1_mem⟩
      dsimp [H_lift]; rw [dif_pos hp0, dif_pos hp1]
      exact congrArg (fun x => (e_W.symm x).1) (Subtype.ext (hPer_Hrim s hs))
    · intro t ht
      have hp0 : ((0 : ℝ), t) ∈ Box := ⟨h0_mem, ht⟩
      have hp1 : ((1 : ℝ), t) ∈ Box := ⟨h1_mem, ht⟩
      constructor
      · dsimp [H_lift]; rw [dif_pos hp0]
        have hw_carr : E_Δ (zhSqRim t) ∈ W.carrier :=
          hSub_Δ (Set.mem_image_of_mem _ (hRim_cube t ht))
        have hEq0 : H_rim (0, t) = π_W (E_Δ (zhSqRim t)) := (hEnds_Hrim t ht).1
        have hz_CW : π_W (E_Δ (zhSqRim t)) ∈ C_W :=
          hEq0 ▸ hS_sub_CW (hMem_Hrim 0 h0_mem t ht)
        have hSubEq : (⟨H_rim (0, t), hS_sub_CW (hMem_Hrim 0 h0_mem t ht)⟩ : ↥C_W) =
            ⟨π_W (E_Δ (zhSqRim t)), hz_CW⟩ := Subtype.ext hEq0
        rw [hSubEq]
        exact heW_apply (E_Δ (zhSqRim t)) hw_carr hz_CW
      · dsimp [H_lift]; rw [dif_pos hp1]
        exact congrArg (fun x => (e_W.symm x).1) (Subtype.ext (hEnds_Hrim t ht).2)

