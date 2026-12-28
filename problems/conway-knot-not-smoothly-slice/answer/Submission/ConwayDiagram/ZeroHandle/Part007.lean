import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_trunc_nhd_vertex_links : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n), IsValidZHLoopMan3 M_carr M_bdry K' → let V := zhTruncMan m K' f'; ∀ v : Fin V.n, let lkTris := (V.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v}); let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f); let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f); IsSimpleGraphConn lkVerts lkTris ∧ ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) → (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧ ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) → (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) :=
by
  
  have hSortedEq : ∀ {α : Type} [LinearOrder α] {l₁ l₂ : List α},
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro α _ l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hm
      cases l₂ with
      | nil => rfl
      | cons b bs => exact False.elim (List.not_mem_nil ((hm b).mpr List.mem_cons_self))
    | cons a as ih =>
      intro l₂ h₁ h₂ hm
      cases l₂ with
      | nil => exact False.elim (List.not_mem_nil ((hm a).mp List.mem_cons_self))
      | cons b bs =>
        rcases List.pairwise_cons.mp h₁ with ⟨ha_lt, has_pw⟩
        rcases List.pairwise_cons.mp h₂ with ⟨hb_lt, hbs_pw⟩
        have hab : a = b := by
          rcases List.mem_cons.mp ((hm a).mp List.mem_cons_self) with h | habs
          · exact h
          · rcases List.mem_cons.mp ((hm b).mpr List.mem_cons_self) with h | hbas
            · exact h.symm
            · exact False.elim (lt_asymm (hb_lt a habs) (ha_lt b hbas))
        subst hab
        congr 1
        refine ih has_pw hbs_pw (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
        · have hne : x ≠ a := ne_of_gt (ha_lt x hx)
          rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with rfl | h
          · exact False.elim (hne rfl)
          · exact h
        · have hne : x ≠ a := ne_of_gt (hb_lt x hx)
          rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with rfl | h
          · exact False.elim (hne rfl)
          · exact h

  have hPairEqIff : ∀ {α : Type} [DecidableEq α] {x₁ y₁ x₂ y₂ : α},
      x₁ ≠ y₁ →
      (({x₁, y₁} : Finset α) = {x₂, y₂} ↔ (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂)) := by
    clear *-
    intro α _ x₁ y₁ x₂ y₂ hne
    constructor
    · intro h
      have hx₁ : x₁ ∈ ({x₂, y₂} : Finset α) := h ▸ Finset.mem_insert_self x₁ {y₁}
      have hy₁ : y₁ ∈ ({x₂, y₂} : Finset α) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hy₁
      rcases hx₁ with rfl | rfl <;> rcases hy₁ with hy | hy
      · exact False.elim (hne hy.symm)
      · exact Or.inl ⟨rfl, hy⟩
      · exact Or.inr ⟨rfl, hy⟩
      · exact False.elim (hne hy.symm)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Finset.pair_comm _ _

  have hSubTriPair : ∀ {α : Type} [DecidableEq α] {x y u₀ u₁ u₂ : α},
      ({x, y} : Finset α) ⊆ ({u₀, u₁, u₂} : Finset α) ↔
        (x = u₀ ∨ x = u₁ ∨ x = u₂) ∧ (y = u₀ ∨ y = u₁ ∨ y = u₂) := by
    clear *-
    intro α _ x y u₀ u₁ u₂
    constructor
    · intro h
      have hx := h (Finset.mem_insert_self x {y})
      have hy := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩ z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> assumption

  have hTwoSubTri : ∀ {α : Type} [DecidableEq α] {u₀ u₁ u₂ : α},
      u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ →
      ∀ c : Finset α, (c.card = 2 ∧ c ⊆ ({u₀, u₁, u₂} : Finset α)) ↔
        c ∈ ({{u₀, u₁}, {u₀, u₂}, {u₁, u₂}} : Finset (Finset α)) := by
    clear *-
    intro α _ u₀ u₁ u₂ h01 h02 h12 c
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc2, hsub⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      have hx := hsub (Finset.mem_insert_self x {y})
      have hy := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Finset.pair_comm _ _)
      · exact False.elim (hxy rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact False.elim (hxy rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Finset.card_pair h01, by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
      · exact ⟨Finset.card_pair h02, by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩
      · exact ⟨Finset.card_pair h12, by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩

  have hTetSdiff0 : ∀ {n : ℕ} {v u₁ u₂ u₃ : Fin n},
      u₁ ≠ v → u₂ ≠ v → u₃ ≠ v →
      tetFinset (v, u₁, u₂, u₃) \ {v} = ({u₁, u₂, u₃} : Finset (Fin n)) := by
    clear *-
    intro n v u₁ u₂ u₃ h1 h2 h3
    ext z; simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), h1⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h3⟩

  have hTetSdiff1 : ∀ {n : ℕ} {u₀ v u₂ u₃ : Fin n},
      u₀ ≠ v → u₂ ≠ v → u₃ ≠ v →
      tetFinset (u₀, v, u₂, u₃) \ {v} = ({u₀, u₂, u₃} : Finset (Fin n)) := by
    clear *-
    intro n u₀ v u₂ u₃ h0 h2 h3
    ext z; simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact False.elim (hne rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h0⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h3⟩

  have hTetSdiff2 : ∀ {n : ℕ} {u₀ u₁ v u₃ : Fin n},
      u₀ ≠ v → u₁ ≠ v → u₃ ≠ v →
      tetFinset (u₀, u₁, v, u₃) \ {v} = ({u₀, u₁, u₃} : Finset (Fin n)) := by
    clear *-
    intro n u₀ u₁ v u₃ h0 h1 h3
    ext z; simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (hne rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h0⟩
      · exact ⟨Or.inr (Or.inl rfl), h1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h3⟩

  have hTetSdiff3 : ∀ {n : ℕ} {u₀ u₁ u₂ v : Fin n},
      u₀ ≠ v → u₁ ≠ v → u₂ ≠ v →
      tetFinset (u₀, u₁, u₂, v) \ {v} = ({u₀, u₁, u₂} : Finset (Fin n)) := by
    clear *-
    intro n u₀ u₁ u₂ v h0 h1 h2
    ext z; simp only [tetFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hne rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, h0⟩
      · exact ⟨Or.inr (Or.inl rfl), h1⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h2⟩

  have hPairBiUnion : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → Finset β) (x y : α),
      ({x, y} : Finset α).biUnion f = f x ∪ f y := by
    clear *-
    intro α β _ _ f x y
    ext z; simp

  have hFilterFlatMap : ∀ {α β : Type} (l : List α) (f : α → List β) (p : β → Bool),
      (l.flatMap f).filter p = l.flatMap (fun x => (f x).filter p) := by
    clear *-
    intro α β l f p
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.filter_append, ih]

  have hMapFlatMap : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ),
      (l.flatMap f).map g = l.flatMap (fun x => (f x).map g) := by
    clear *-
    intro α β γ l f g
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.map_append, ih]

  have hLengthFlatMap : ∀ {α β : Type} (l : List α) (f : α → List β),
      (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
    clear *-
    intro α β l f
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.length_append, ih]

  have hPairwiseFilter : ∀ {α : Type} {R : α → α → Prop} {l : List α} (p : α → Bool),
      l.Pairwise R → (l.filter p).Pairwise R := by
    clear *-
    intro α R l p hpw
    induction hpw with
    | nil => exact List.Pairwise.nil
    | @cons x xs hrel _ ih =>
      cases hp : p x <;> simp [hp, List.pairwise_cons, ih]
      intro y hy _; exact hrel y hy

  have hNodupFilterMap : ∀ {α β : Type} {l : List α} (p : α → Bool) (f : α → β),
      (l.map f).Nodup → ((l.filter p).map f).Nodup := by
    clear *-
    intro α β l p f
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      rcases List.nodup_cons.mp h with ⟨hnot, hnd⟩
      cases hp : p x <;> simp [hp, List.nodup_cons, ih hnd]
      intro y hy _ hfeq
      exact hnot (List.mem_map.mpr ⟨y, hy, hfeq⟩)

  have hFilterMapFlatMap : ∀ {α β γ : Type} (l : List α) (p : α → Bool) (g : α → β) (h : β → List γ),
      ((l.filter p).map g).flatMap h = l.flatMap (fun x => if p x then h (g x) else []) := by
    clear *-
    intro α β γ l p g h
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases hp : p x <;> simp [hp, ih]

  have hSumIteOneLen : ∀ {α : Type} (l : List α) (p : α → Bool),
      (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
    clear *-
    intro α l p
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases hp : p x <;> simp [hp, ih]
      omega

  have hBdryIffLkEdge1 : ∀ {N : ℕ} (K : ZHLoopMan3 N) (z : Fin K.n),
      (∃ f : Finset (Fin K.n), K.isBdryFace f ∧ z ∈ f) ↔
        (∃ c : Finset (Fin K.n), c.card = 2 ∧ z ∉ c ∧
          (((K.tets.filter (fun t => decide (z ∈ tetFinset t))).map
            (fun t => tetFinset t \ {z})).filter (fun σ => decide (c ⊆ σ))).length = 1) := by
    clear *-
    intro N K z
    let L_z := (K.tets.filter (fun t => decide (z ∈ tetFinset t))).map (fun t => tetFinset t \ {z})
    have hLenEq : ∀ c : Finset (Fin K.n), z ∉ c →
        (K.tets.filter (fun t => decide (insert z c ⊆ tetFinset t))).length =
          (L_z.filter (fun σ => decide (c ⊆ σ))).length := by
      intro c hzc
      dsimp only [L_z]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr (fun t _ => ?_)
      simp only [Function.comp_apply]
      rw [← Bool.decide_and, decide_eq_decide, Finset.insert_subset_iff, Finset.subset_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, Finset.disjoint_singleton_right.mpr hzc⟩, h1⟩,
             fun ⟨⟨h2, _⟩, h1⟩ => ⟨h1, h2⟩⟩
    constructor
    · rintro ⟨f, ⟨hf3, hflen⟩, hzf⟩
      refine ⟨f \ {z}, ?_, Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self z), ?_⟩
      · have hins : insert z (f \ {z}) = f := Finset.insert_sdiff_self_of_mem hzf
        have hcard := Finset.card_insert_of_notMem
          (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self z) : z ∉ f \ {z})
        rw [hins] at hcard
        omega
      · rw [← hLenEq (f \ {z}) (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self z)),
            Finset.insert_sdiff_self_of_mem hzf]
        exact hflen
    · rintro ⟨c, hc2, hzc, hclen⟩
      refine ⟨insert z c, ⟨?_, ?_⟩, Finset.mem_insert_self z c⟩
      · rw [Finset.card_insert_of_notMem hzc, hc2]
      · rw [hLenEq c hzc]; exact hclen

  
  have hFan0 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (Φ : β → α) (mkE : Finset β → α) (ψ1 : α → Finset β) (subB : Finset β → Bool)
      (w₀ w₁ w₂ : β),
      w₀ ≠ w₁ → w₀ ≠ w₂ → w₁ ≠ w₂ →
      ψ1 (Φ w₀) = {w₀} → ψ1 (Φ w₁) = {w₁} → ψ1 (Φ w₂) = {w₂} →
      subB {w₀, w₁} = false → subB {w₀, w₂} = false → subB {w₁, w₂} = false →
      let τ : Finset β := {w₀, w₁, w₂}
      let L : List (Finset α) := [{Φ w₀, Φ w₁, Φ w₂}]
      let edgeFibL := fun e : Finset β =>
        if subB e then (e.image Φ).image (fun u => ({u, mkE e} : Finset α)) else {e.image Φ}
      let chords := (Finset.univ : Finset (Finset α)).filter
        (fun c => c.card = 2 ∧ (∃ σ ∈ L, c ⊆ σ) ∧ c.biUnion ψ1 = τ)
      (∃ h_hub : α, ∀ σ ∈ L, h_hub ∈ σ) ∧
      (∀ σ ∈ L, ∀ u ∈ σ, ψ1 u ⊆ τ ∧
        ((∃ w ∈ τ, u = Φ w) ∨ (∃ e : Finset β, e.card = 2 ∧ e ⊆ τ ∧ subB e = true ∧ u = mkE e))) ∧
      ((∀ w ∈ τ, ∃ σ ∈ L, Φ w ∈ σ) ∧
       (∀ e : Finset β, e.card = 2 → e ⊆ τ → subB e = true → ∃ σ ∈ L, mkE e ∈ σ)) ∧
      (∀ σ ∈ L, ∀ c : Finset α, c.card = 2 → c ⊆ σ →
        ((∃ e : Finset β, e.card = 2 ∧ e ⊆ τ ∧ c ∈ edgeFibL e) ∨
         (c.biUnion ψ1 = τ ∧ (L.filter (fun σ' => decide (c ⊆ σ'))).length = 2))) ∧
      (∀ e : Finset β, e.card = 2 → e ⊆ τ → ∀ c ∈ edgeFibL e,
        (L.filter (fun σ' => decide (c ⊆ σ'))).length = 1) ∧
      L.length = 1 + chords.card := by
    clear *- hTwoSubTri hSubTriPair hPairBiUnion
    intro α β _ _ _ Φ mkE ψ1 subB w₀ w₁ w₂ hw01 hw02 hw12 hΦ0 hΦ1 hΦ2 hs01 hs02 hs12 τ L edgeFibL chords
    have hu01 : Φ w₀ ≠ Φ w₁ := fun h => hw01 (Finset.singleton_injective (by rw [← hΦ0, ← hΦ1, h]))
    have hu02 : Φ w₀ ≠ Φ w₂ := fun h => hw02 (Finset.singleton_injective (by rw [← hΦ0, ← hΦ2, h]))
    have hu12 : Φ w₁ ≠ Φ w₂ := fun h => hw12 (Finset.singleton_injective (by rw [← hΦ1, ← hΦ2, h]))
    have hτ_card : τ.card = 3 := by
      dsimp [τ]
      rw [Finset.card_insert_of_notMem (by simp [hw01, hw02]), Finset.card_pair hw12]
    have heF01 : edgeFibL {w₀, w₁} = {{Φ w₀, Φ w₁}} := by
      dsimp [edgeFibL]; rw [hs01]; simp [Finset.image_insert, Finset.image_singleton]
    have heF02 : edgeFibL {w₀, w₂} = {{Φ w₀, Φ w₂}} := by
      dsimp [edgeFibL]; rw [hs02]; simp [Finset.image_insert, Finset.image_singleton]
    have heF12 : edgeFibL {w₁, w₂} = {{Φ w₁, Φ w₂}} := by
      dsimp [edgeFibL]; rw [hs12]; simp [Finset.image_insert, Finset.image_singleton]
    refine ⟨⟨Φ w₀, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro σ hσ; rw [List.mem_singleton.mp hσ]; simp
    · intro σ hσ u hu
      rw [List.mem_singleton.mp hσ] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨by rw [hΦ0]; intro x hx; simp [τ, Finset.mem_singleton.mp hx], Or.inl ⟨w₀, by simp [τ], rfl⟩⟩
      · exact ⟨by rw [hΦ1]; intro x hx; simp [τ, Finset.mem_singleton.mp hx], Or.inl ⟨w₁, by simp [τ], rfl⟩⟩
      · exact ⟨by rw [hΦ2]; intro x hx; simp [τ, Finset.mem_singleton.mp hx], Or.inl ⟨w₂, by simp [τ], rfl⟩⟩
    · intro w hw
      simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hw
      exact ⟨{Φ w₀, Φ w₁, Φ w₂}, by simp [L], by rcases hw with rfl | rfl | rfl <;> simp⟩
    · intro e he2 he_sub hse
      have he_mem := (hTwoSubTri hw01 hw02 hw12 e).mp ⟨he2, he_sub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · rw [hs01] at hse; exact False.elim (Bool.false_ne_true hse)
      · rw [hs02] at hse; exact False.elim (Bool.false_ne_true hse)
      · rw [hs12] at hse; exact False.elim (Bool.false_ne_true hse)
    · intro σ hσ c hc2 hc_sub
      rw [List.mem_singleton.mp hσ] at hc_sub
      have hc_mem := (hTwoSubTri hu01 hu02 hu12 c).mp ⟨hc2, hc_sub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
      rcases hc_mem with rfl | rfl | rfl
      · exact Or.inl ⟨{w₀, w₁}, Finset.card_pair hw01,
          by intro z hz; simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
          by rw [heF01]; simp⟩
      · exact Or.inl ⟨{w₀, w₂}, Finset.card_pair hw02,
          by intro z hz; simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
          by rw [heF02]; simp⟩
      · exact Or.inl ⟨{w₁, w₂}, Finset.card_pair hw12,
          by intro z hz; simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto,
          by rw [heF12]; simp⟩
    · intro e he2 he_sub c hc
      have he_mem := (hTwoSubTri hw01 hw02 hw12 e).mp ⟨he2, he_sub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · rw [heF01, Finset.mem_singleton] at hc; subst hc
        dsimp [L]; rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]; rfl
      · rw [heF02, Finset.mem_singleton] at hc; subst hc
        dsimp [L]; rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]; rfl
      · rw [heF12, Finset.mem_singleton] at hc; subst hc
        dsimp [L]; rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]; rfl
    · have hChEmpty : chords = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        simp only [chords, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton,
          exists_eq_left] at hc
        rcases hc with ⟨hc2, hc_sub, hc_bi⟩
        have hc_mem := (hTwoSubTri hu01 hu02 hu12 c).mp ⟨hc2, hc_sub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        have hbad : (c.biUnion ψ1).card = 2 := by
          rcases hc_mem with rfl | rfl | rfl
          · rw [hPairBiUnion, hΦ0, hΦ1]; exact Finset.card_pair hw01
          · rw [hPairBiUnion, hΦ0, hΦ2]; exact Finset.card_pair hw02
          · rw [hPairBiUnion, hΦ1, hΦ2]; exact Finset.card_pair hw12
        rw [hc_bi, hτ_card] at hbad; omega
      rw [hChEmpty]; rfl

  have hFan1 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (Φ : β → α) (mkE : Finset β → α) (ψ1 : α → Finset β) (subB : Finset β → Bool)
      (w₀ w₁ w₂ : β),
      w₀ ≠ w₁ → w₀ ≠ w₂ → w₁ ≠ w₂ →
      ψ1 (Φ w₀) = {w₀} → ψ1 (Φ w₁) = {w₁} → ψ1 (Φ w₂) = {w₂} →
      subB {w₀, w₁} = false → subB {w₀, w₂} = false → subB {w₁, w₂} = true →
      ψ1 (mkE {w₁, w₂}) = {w₁, w₂} →
      let τ : Finset β := {w₀, w₁, w₂}
      let L : List (Finset α) := [{Φ w₀, Φ w₁, mkE {w₁, w₂}}, {Φ w₀, Φ w₂, mkE {w₁, w₂}}]
      let edgeFibL := fun e : Finset β =>
        if subB e then (e.image Φ).image (fun u => ({u, mkE e} : Finset α)) else {e.image Φ}
      let chords := (Finset.univ : Finset (Finset α)).filter
        (fun c => c.card = 2 ∧ (∃ σ ∈ L, c ⊆ σ) ∧ c.biUnion ψ1 = τ)
      (∃ h_hub : α, ∀ σ ∈ L, h_hub ∈ σ) ∧
      (∀ σ ∈ L, ∀ u ∈ σ, ψ1 u ⊆ τ ∧
        ((∃ w ∈ τ, u = Φ w) ∨ (∃ e : Finset β, e.card = 2 ∧ e ⊆ τ ∧ subB e = true ∧ u = mkE e))) ∧
      ((∀ w ∈ τ, ∃ σ ∈ L, Φ w ∈ σ) ∧
       (∀ e : Finset β, e.card = 2 → e ⊆ τ → subB e = true → ∃ σ ∈ L, mkE e ∈ σ)) ∧
      (∀ σ ∈ L, ∀ c : Finset α, c.card = 2 → c ⊆ σ →
        ((∃ e : Finset β, e.card = 2 ∧ e ⊆ τ ∧ c ∈ edgeFibL e) ∨
         (c.biUnion ψ1 = τ ∧ (L.filter (fun σ' => decide (c ⊆ σ'))).length = 2))) ∧
      (∀ e : Finset β, e.card = 2 → e ⊆ τ → ∀ c ∈ edgeFibL e,
        (L.filter (fun σ' => decide (c ⊆ σ'))).length = 1) ∧
      L.length = 1 + chords.card := by
    clear *- hTwoSubTri hSubTriPair hPairBiUnion
    intro α β _ _ _ Φ mkE ψ1 subB w₀ w₁ w₂ hw01 hw02 hw12 hΦ0 hΦ1 hΦ2 hs01 hs02 hs12 hm12 τ L edgeFibL chords
    let u₀ := Φ w₀; let u₁ := Φ w₁; let u₂ := Φ w₂; let m₁₂ := mkE {w₁, w₂}
    have hL_eq : L = [{u₀, u₁, m₁₂}, {u₀, u₂, m₁₂}] := rfl
    have hu01 : u₀ ≠ u₁ := fun h => hw01 (Finset.singleton_injective (by rw [← hΦ0, ← hΦ1]; exact congrArg ψ1 h))
    have hu02 : u₀ ≠ u₂ := fun h => hw02 (Finset.singleton_injective (by rw [← hΦ0, ← hΦ2]; exact congrArg ψ1 h))
    have hu12 : u₁ ≠ u₂ := fun h => hw12 (Finset.singleton_injective (by rw [← hΦ1, ← hΦ2]; exact congrArg ψ1 h))
    have hc12 : ({w₁, w₂} : Finset β).card = 2 := Finset.card_pair hw12
    have hu0m : u₀ ≠ m₁₂ := fun h => by
      have hc := congrArg Finset.card (hΦ0.symm.trans (congrArg ψ1 h |>.trans hm12))
      rw [Finset.card_singleton, hc12] at hc; omega
    have hu1m : u₁ ≠ m₁₂ := fun h => by
      have hc := congrArg Finset.card (hΦ1.symm.trans (congrArg ψ1 h |>.trans hm12))
      rw [Finset.card_singleton, hc12] at hc; omega
    have hu2m : u₂ ≠ m₁₂ := fun h => by
      have hc := congrArg Finset.card (hΦ2.symm.trans (congrArg ψ1 h |>.trans hm12))
      rw [Finset.card_singleton, hc12] at hc; omega
    have hτ_card : τ.card = 3 := by
      dsimp [τ]; rw [Finset.card_insert_of_notMem (by simp [hw01, hw02]), hc12]
    have heF01 : edgeFibL {w₀, w₁} = {{u₀, u₁}} := by
      dsimp [edgeFibL, u₀, u₁]; rw [hs01]; simp [Finset.image_insert, Finset.image_singleton]
    have heF02 : edgeFibL {w₀, w₂} = {{u₀, u₂}} := by
      dsimp [edgeFibL, u₀, u₂]; rw [hs02]; simp [Finset.image_insert, Finset.image_singleton]
    have heF12 : edgeFibL {w₁, w₂} = {{u₁, m₁₂}, {u₂, m₁₂}} := by
      dsimp [edgeFibL, u₁, u₂, m₁₂]; rw [hs12]; simp [Finset.image_insert, Finset.image_singleton]
    have hψ_u0m : ({u₀, m₁₂} : Finset α).biUnion ψ1 = τ := by
      rw [hPairBiUnion]; dsimp only [u₀, m₁₂]; rw [hΦ0, hm12]
      ext z; simp [τ]; tauto
    have hLen_u0m : (L.filter (fun σ' => decide (({u₀, m₁₂} : Finset α) ⊆ σ'))).length = 2 := by
      rw [hL_eq,
          List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
          List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]
      rfl
    refine ⟨⟨u₀, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro σ hσ; rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl <;> simp
    · intro σ hσ u hu
      have h12_sub : ({w₁, w₂} : Finset β) ⊆ τ := by
        intro z hz; simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl)
      · exact ⟨by change ψ1 (Φ w₀) ⊆ τ; rw [hΦ0]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₀, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (Φ w₁) ⊆ τ; rw [hΦ1]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₁, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (mkE {w₁, w₂}) ⊆ τ; rw [hm12]; exact h12_sub, Or.inr ⟨{w₁, w₂}, hc12, h12_sub, hs12, rfl⟩⟩
      · exact ⟨by change ψ1 (Φ w₀) ⊆ τ; rw [hΦ0]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₀, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (Φ w₂) ⊆ τ; rw [hΦ2]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₂, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (mkE {w₁, w₂}) ⊆ τ; rw [hm12]; exact h12_sub, Or.inr ⟨{w₁, w₂}, hc12, h12_sub, hs12, rfl⟩⟩
    · intro w hw
      simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h <;> subst h
      · exact ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by simp [u₀]⟩
      · exact ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by simp [u₁]⟩
      · exact ⟨{u₀, u₂, m₁₂}, by rw [hL_eq]; simp, by simp [u₂]⟩
    · intro e he2 he_sub hse
      have he_mem := (hTwoSubTri hw01 hw02 hw12 e).mp ⟨he2, he_sub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · rw [hs01] at hse; exact False.elim (Bool.false_ne_true hse)
      · rw [hs02] at hse; exact False.elim (Bool.false_ne_true hse)
      · exact ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by simp [m₁₂]⟩
    · intro σ hσ c hc2 hc_sub
      have h01_sub : ({w₀, w₁} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      have h02_sub : ({w₀, w₂} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      have h12_sub : ({w₁, w₂} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · have hc_mem := (hTwoSubTri hu01 hu0m hu1m c).mp ⟨hc2, hc_sub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl | rfl
        · exact Or.inl ⟨{w₀, w₁}, Finset.card_pair hw01, h01_sub, by rw [heF01]; simp⟩
        · exact Or.inr ⟨hψ_u0m, hLen_u0m⟩
        · exact Or.inl ⟨{w₁, w₂}, hc12, h12_sub, by rw [heF12]; simp⟩
      · have hc_mem := (hTwoSubTri hu02 hu0m hu2m c).mp ⟨hc2, hc_sub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl | rfl
        · exact Or.inl ⟨{w₀, w₂}, Finset.card_pair hw02, h02_sub, by rw [heF02]; simp⟩
        · exact Or.inr ⟨hψ_u0m, hLen_u0m⟩
        · exact Or.inl ⟨{w₁, w₂}, hc12, h12_sub, by rw [heF12]; simp⟩
    · intro e he2 he_sub c hc
      have he_mem := (hTwoSubTri hw01 hw02 hw12 e).mp ⟨he2, he_sub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · rw [heF01, Finset.mem_singleton] at hc; subst hc
        rw [hL_eq,
            List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
            List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨_, h2⟩; rcases h2 with h2 | h2 | h2; exact hu01 h2.symm; exact hu12 h2; exact hu1m h2)]
        rfl
      · rw [heF02, Finset.mem_singleton] at hc; subst hc
        rw [hL_eq,
            List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨_, h2⟩; rcases h2 with h2 | h2 | h2; exact hu02 h2.symm; exact hu12 h2.symm; exact hu2m h2),
            List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]
        rfl
      · rw [heF12, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · rw [hL_eq,
              List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu01 h1.symm; exact hu12 h1; exact hu1m h1)]
          rfl
        · rw [hL_eq,
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1.symm; exact hu12 h1.symm; exact hu2m h1),
              List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]
          rfl
    · have hChEq : chords = {{u₀, m₁₂}} := by
        ext c
        simp only [chords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hc2, ⟨σ, hσ, hc_sub⟩, hc_bi⟩
          rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
          have hcard2_ne : ∀ s : Finset β, s.card = 2 → s ≠ τ := fun s hs h => by
            rw [h, hτ_card] at hs; omega
          rcases hσ with rfl | rfl
          · have hc_mem := (hTwoSubTri hu01 hu0m hu1m c).mp ⟨hc2, hc_sub⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
            rcases hc_mem with rfl | rfl | rfl
            · exfalso; apply hcard2_ne ({w₀, w₁}) (Finset.card_pair hw01)
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₀, u₁]; rw [hΦ0, hΦ1]; ext z; simp
            · rfl
            · exfalso; apply hcard2_ne ({w₁, w₂}) hc12
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₁, m₁₂]; rw [hΦ1, hm12]; ext z; simp
          · have hc_mem := (hTwoSubTri hu02 hu0m hu2m c).mp ⟨hc2, hc_sub⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
            rcases hc_mem with rfl | rfl | rfl
            · exfalso; apply hcard2_ne ({w₀, w₂}) (Finset.card_pair hw02)
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₀, u₂]; rw [hΦ0, hΦ2]; ext z; simp
            · rfl
            · exfalso; apply hcard2_ne ({w₁, w₂}) hc12
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₂, m₁₂]; rw [hΦ2, hm12]; ext z; simp
        · rintro rfl
          exact ⟨Finset.card_pair hu0m, ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by rw [hSubTriPair]; tauto⟩, hψ_u0m⟩
      rw [hChEq, Finset.card_singleton]; rfl

  have hFan2 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (Φ : β → α) (mkE : Finset β → α) (ψ1 : α → Finset β) (subB : Finset β → Bool)
      (w₀ w₁ w₂ : β),
      w₀ ≠ w₁ → w₀ ≠ w₂ → w₁ ≠ w₂ →
      ψ1 (Φ w₀) = {w₀} → ψ1 (Φ w₁) = {w₁} → ψ1 (Φ w₂) = {w₂} →
      subB {w₀, w₁} = false → subB {w₀, w₂} = true → subB {w₁, w₂} = true →
      ψ1 (mkE {w₀, w₂}) = {w₀, w₂} → ψ1 (mkE {w₁, w₂}) = {w₁, w₂} →
      let τ : Finset β := {w₀, w₁, w₂}
      let L : List (Finset α) :=
        [{Φ w₀, Φ w₁, mkE {w₁, w₂}}, {Φ w₀, mkE {w₀, w₂}, mkE {w₁, w₂}}, {Φ w₂, mkE {w₀, w₂}, mkE {w₁, w₂}}]
      let edgeFibL := fun e : Finset β =>
        if subB e then (e.image Φ).image (fun u => ({u, mkE e} : Finset α)) else {e.image Φ}
      let chords := (Finset.univ : Finset (Finset α)).filter
        (fun c => c.card = 2 ∧ (∃ σ ∈ L, c ⊆ σ) ∧ c.biUnion ψ1 = τ)
      (∃ h_hub : α, ∀ σ ∈ L, h_hub ∈ σ) ∧
      (∀ σ ∈ L, ∀ u ∈ σ, ψ1 u ⊆ τ ∧
        ((∃ w ∈ τ, u = Φ w) ∨ (∃ e : Finset β, e.card = 2 ∧ e ⊆ τ ∧ subB e = true ∧ u = mkE e))) ∧
      ((∀ w ∈ τ, ∃ σ ∈ L, Φ w ∈ σ) ∧
       (∀ e : Finset β, e.card = 2 → e ⊆ τ → subB e = true → ∃ σ ∈ L, mkE e ∈ σ)) ∧
      (∀ σ ∈ L, ∀ c : Finset α, c.card = 2 → c ⊆ σ →
        ((∃ e : Finset β, e.card = 2 ∧ e ⊆ τ ∧ c ∈ edgeFibL e) ∨
         (c.biUnion ψ1 = τ ∧ (L.filter (fun σ' => decide (c ⊆ σ'))).length = 2))) ∧
      (∀ e : Finset β, e.card = 2 → e ⊆ τ → ∀ c ∈ edgeFibL e,
        (L.filter (fun σ' => decide (c ⊆ σ'))).length = 1) ∧
      L.length = 1 + chords.card := by
    clear *- hTwoSubTri hSubTriPair hPairBiUnion hPairEqIff
    intro α β _ _ _ Φ mkE ψ1 subB w₀ w₁ w₂ hw01 hw02 hw12 hΦ0 hΦ1 hΦ2 hs01 hs02 hs12 hm02 hm12 τ L edgeFibL chords
    let u₀ := Φ w₀; let u₁ := Φ w₁; let u₂ := Φ w₂
    let m₀₂ := mkE {w₀, w₂}; let m₁₂ := mkE {w₁, w₂}
    have hL_eq : L = [{u₀, u₁, m₁₂}, {u₀, m₀₂, m₁₂}, {u₂, m₀₂, m₁₂}] := rfl
    have hu01 : u₀ ≠ u₁ := fun h => hw01 (Finset.singleton_injective (by rw [← hΦ0, ← hΦ1]; exact congrArg ψ1 h))
    have hu02 : u₀ ≠ u₂ := fun h => hw02 (Finset.singleton_injective (by rw [← hΦ0, ← hΦ2]; exact congrArg ψ1 h))
    have hu12 : u₁ ≠ u₂ := fun h => hw12 (Finset.singleton_injective (by rw [← hΦ1, ← hΦ2]; exact congrArg ψ1 h))
    have hc02 : ({w₀, w₂} : Finset β).card = 2 := Finset.card_pair hw02
    have hc12 : ({w₁, w₂} : Finset β).card = 2 := Finset.card_pair hw12
    have hu0_m02 : u₀ ≠ m₀₂ := fun h => by
      have hc := congrArg Finset.card (hΦ0.symm.trans (congrArg ψ1 h |>.trans hm02))
      rw [Finset.card_singleton, hc02] at hc; omega
    have hu1_m02 : u₁ ≠ m₀₂ := fun h => by
      have hc := congrArg Finset.card (hΦ1.symm.trans (congrArg ψ1 h |>.trans hm02))
      rw [Finset.card_singleton, hc02] at hc; omega
    have hu2_m02 : u₂ ≠ m₀₂ := fun h => by
      have hc := congrArg Finset.card (hΦ2.symm.trans (congrArg ψ1 h |>.trans hm02))
      rw [Finset.card_singleton, hc02] at hc; omega
    have hu0_m12 : u₀ ≠ m₁₂ := fun h => by
      have hc := congrArg Finset.card (hΦ0.symm.trans (congrArg ψ1 h |>.trans hm12))
      rw [Finset.card_singleton, hc12] at hc; omega
    have hu1_m12 : u₁ ≠ m₁₂ := fun h => by
      have hc := congrArg Finset.card (hΦ1.symm.trans (congrArg ψ1 h |>.trans hm12))
      rw [Finset.card_singleton, hc12] at hc; omega
    have hu2_m12 : u₂ ≠ m₁₂ := fun h => by
      have hc := congrArg Finset.card (hΦ2.symm.trans (congrArg ψ1 h |>.trans hm12))
      rw [Finset.card_singleton, hc12] at hc; omega
    have hm02_m12 : m₀₂ ≠ m₁₂ := fun h => by
      have hset : ({w₀, w₂} : Finset β) = {w₁, w₂} := hm02.symm.trans (congrArg ψ1 h |>.trans hm12)
      have hw0_in : w₀ ∈ ({w₁, w₂} : Finset β) := hset ▸ Finset.mem_insert_self w₀ {w₂}
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw0_in
      rcases hw0_in with rfl | rfl
      · exact hw01 rfl
      · exact hw02 rfl
    have hτ_card : τ.card = 3 := by
      dsimp [τ]; rw [Finset.card_insert_of_notMem (by simp [hw01, hw02]), hc12]
    have heF01 : edgeFibL {w₀, w₁} = {{u₀, u₁}} := by
      dsimp [edgeFibL, u₀, u₁]; rw [hs01]; simp [Finset.image_insert, Finset.image_singleton]
    have heF02 : edgeFibL {w₀, w₂} = {{u₀, m₀₂}, {u₂, m₀₂}} := by
      dsimp [edgeFibL, u₀, u₂, m₀₂]; rw [hs02]; simp [Finset.image_insert, Finset.image_singleton]
    have heF12 : edgeFibL {w₁, w₂} = {{u₁, m₁₂}, {u₂, m₁₂}} := by
      dsimp [edgeFibL, u₁, u₂, m₁₂]; rw [hs12]; simp [Finset.image_insert, Finset.image_singleton]
    have hψ_u0m12 : ({u₀, m₁₂} : Finset α).biUnion ψ1 = τ := by
      rw [hPairBiUnion]; dsimp only [u₀, m₁₂]; rw [hΦ0, hm12]; ext z; simp [τ]; tauto
    have hψ_mm : ({m₀₂, m₁₂} : Finset α).biUnion ψ1 = τ := by
      rw [hPairBiUnion]; dsimp only [m₀₂, m₁₂]; rw [hm02, hm12]; ext z; simp [τ]; tauto
    have hLen_u0m12 : (L.filter (fun σ' => decide (({u₀, m₁₂} : Finset α) ⊆ σ'))).length = 2 := by
      rw [hL_eq,
          List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
          List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
          List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1; exact hu0_m02 h1; exact hu0_m12 h1)]
      rfl
    have hLen_mm : (L.filter (fun σ' => decide (({m₀₂, m₁₂} : Finset α) ⊆ σ'))).length = 2 := by
      rw [hL_eq,
          List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu0_m02 h1.symm; exact hu1_m02 h1.symm; exact hm02_m12 h1),
          List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
          List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]
      rfl
    refine ⟨⟨m₁₂, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro σ hσ; rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl <;> simp
    · intro σ hσ u hu
      have h02_sub : ({w₀, w₂} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      have h12_sub : ({w₁, w₂} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl)
      · exact ⟨by change ψ1 (Φ w₀) ⊆ τ; rw [hΦ0]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₀, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (Φ w₁) ⊆ τ; rw [hΦ1]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₁, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (mkE {w₁, w₂}) ⊆ τ; rw [hm12]; exact h12_sub, Or.inr ⟨{w₁, w₂}, hc12, h12_sub, hs12, rfl⟩⟩
      · exact ⟨by change ψ1 (Φ w₀) ⊆ τ; rw [hΦ0]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₀, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (mkE {w₀, w₂}) ⊆ τ; rw [hm02]; exact h02_sub, Or.inr ⟨{w₀, w₂}, hc02, h02_sub, hs02, rfl⟩⟩
      · exact ⟨by change ψ1 (mkE {w₁, w₂}) ⊆ τ; rw [hm12]; exact h12_sub, Or.inr ⟨{w₁, w₂}, hc12, h12_sub, hs12, rfl⟩⟩
      · exact ⟨by change ψ1 (Φ w₂) ⊆ τ; rw [hΦ2]; intro z hz; simp [τ, Finset.mem_singleton.mp hz], Or.inl ⟨w₂, by simp [τ], rfl⟩⟩
      · exact ⟨by change ψ1 (mkE {w₀, w₂}) ⊆ τ; rw [hm02]; exact h02_sub, Or.inr ⟨{w₀, w₂}, hc02, h02_sub, hs02, rfl⟩⟩
      · exact ⟨by change ψ1 (mkE {w₁, w₂}) ⊆ τ; rw [hm12]; exact h12_sub, Or.inr ⟨{w₁, w₂}, hc12, h12_sub, hs12, rfl⟩⟩
    · intro w hw
      simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h <;> subst h
      · exact ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by simp [u₀]⟩
      · exact ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by simp [u₁]⟩
      · exact ⟨{u₂, m₀₂, m₁₂}, by rw [hL_eq]; simp, by simp [u₂]⟩
    · intro e he2 he_sub hse
      have he_mem := (hTwoSubTri hw01 hw02 hw12 e).mp ⟨he2, he_sub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · rw [hs01] at hse; exact False.elim (Bool.false_ne_true hse)
      · exact ⟨{u₀, m₀₂, m₁₂}, by rw [hL_eq]; simp, by simp [m₀₂]⟩
      · exact ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by simp [m₁₂]⟩
    · intro σ hσ c hc2 hc_sub
      have h01_sub : ({w₀, w₁} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      have h02_sub : ({w₀, w₂} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      have h12_sub : ({w₁, w₂} : Finset β) ⊆ τ := by intro z hz; simp [τ] at hz ⊢; tauto
      rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · have hc_mem := (hTwoSubTri hu01 hu0_m12 hu1_m12 c).mp ⟨hc2, hc_sub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl | rfl
        · exact Or.inl ⟨{w₀, w₁}, Finset.card_pair hw01, h01_sub, by rw [heF01]; simp⟩
        · exact Or.inr ⟨hψ_u0m12, hLen_u0m12⟩
        · exact Or.inl ⟨{w₁, w₂}, hc12, h12_sub, by rw [heF12]; simp⟩
      · have hc_mem := (hTwoSubTri hu0_m02 hu0_m12 hm02_m12 c).mp ⟨hc2, hc_sub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl | rfl
        · exact Or.inl ⟨{w₀, w₂}, hc02, h02_sub, by rw [heF02]; simp⟩
        · exact Or.inr ⟨hψ_u0m12, hLen_u0m12⟩
        · exact Or.inr ⟨hψ_mm, hLen_mm⟩
      · have hc_mem := (hTwoSubTri hu2_m02 hu2_m12 hm02_m12 c).mp ⟨hc2, hc_sub⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl | rfl
        · exact Or.inl ⟨{w₀, w₂}, hc02, h02_sub, by rw [heF02]; simp⟩
        · exact Or.inl ⟨{w₁, w₂}, hc12, h12_sub, by rw [heF12]; simp⟩
        · exact Or.inr ⟨hψ_mm, hLen_mm⟩
    · intro e he2 he_sub c hc
      have he_mem := (hTwoSubTri hw01 hw02 hw12 e).mp ⟨he2, he_sub⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
      rcases he_mem with rfl | rfl | rfl
      · rw [heF01, Finset.mem_singleton] at hc; subst hc
        rw [hL_eq,
            List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
            List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨_, h2⟩; rcases h2 with h2 | h2 | h2; exact hu01 h2.symm; exact hu1_m02 h2; exact hu1_m12 h2),
            List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1; exact hu0_m02 h1; exact hu0_m12 h1)]
        rfl
      · rw [heF02, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · rw [hL_eq,
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨_, h2⟩; rcases h2 with h2 | h2 | h2; exact hu0_m02 h2.symm; exact hu1_m02 h2.symm; exact hm02_m12 h2),
              List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1; exact hu0_m02 h1; exact hu0_m12 h1)]
          rfl
        · rw [hL_eq,
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1.symm; exact hu12 h1.symm; exact hu2_m12 h1),
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1.symm; exact hu2_m02 h1; exact hu2_m12 h1),
              List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]
          rfl
      · rw [heF12, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · rw [hL_eq,
              List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto),
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu01 h1.symm; exact hu1_m02 h1; exact hu1_m12 h1),
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu12 h1; exact hu1_m02 h1; exact hu1_m12 h1)]
          rfl
        · rw [hL_eq,
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1.symm; exact hu12 h1.symm; exact hu2_m12 h1),
              List.filter_cons_of_neg (by rw [decide_eq_true_eq, hSubTriPair]; rintro ⟨h1, _⟩; rcases h1 with h1 | h1 | h1; exact hu02 h1.symm; exact hu2_m02 h1; exact hu2_m12 h1),
              List.filter_cons_of_pos (by rw [decide_eq_true_eq, hSubTriPair]; tauto)]
          rfl
    · have hChEq : chords = {{u₀, m₁₂}, {m₀₂, m₁₂}} := by
        ext c
        simp only [chords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hc2, ⟨σ, hσ, hc_sub⟩, hc_bi⟩
          have hcard2_ne : ∀ s : Finset β, s.card = 2 → s ≠ τ := fun s hs h => by
            rw [h, hτ_card] at hs; omega
          rw [hL_eq] at hσ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
          rcases hσ with rfl | rfl | rfl
          · have hc_mem := (hTwoSubTri hu01 hu0_m12 hu1_m12 c).mp ⟨hc2, hc_sub⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
            rcases hc_mem with rfl | rfl | rfl
            · exfalso; apply hcard2_ne ({w₀, w₁}) (Finset.card_pair hw01)
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₀, u₁]; rw [hΦ0, hΦ1]; ext z; simp
            · exact Or.inl rfl
            · exfalso; apply hcard2_ne ({w₁, w₂}) hc12
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₁, m₁₂]; rw [hΦ1, hm12]; ext z; simp
          · have hc_mem := (hTwoSubTri hu0_m02 hu0_m12 hm02_m12 c).mp ⟨hc2, hc_sub⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
            rcases hc_mem with rfl | rfl | rfl
            · exfalso; apply hcard2_ne ({w₀, w₂}) hc02
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₀, m₀₂]; rw [hΦ0, hm02]; ext z; simp
            · exact Or.inl rfl
            · exact Or.inr rfl
          · have hc_mem := (hTwoSubTri hu2_m02 hu2_m12 hm02_m12 c).mp ⟨hc2, hc_sub⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
            rcases hc_mem with rfl | rfl | rfl
            · exfalso; apply hcard2_ne ({w₀, w₂}) hc02
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₂, m₀₂]; rw [hΦ2, hm02]; ext z; simp
            · exfalso; apply hcard2_ne ({w₁, w₂}) hc12
              rw [← hc_bi, hPairBiUnion]; dsimp only [u₂, m₁₂]; rw [hΦ2, hm12]; ext z; simp
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Finset.card_pair hu0_m12, ⟨{u₀, u₁, m₁₂}, by rw [hL_eq]; simp, by rw [hSubTriPair]; tauto⟩, hψ_u0m12⟩
          · exact ⟨Finset.card_pair hm02_m12, ⟨{u₀, m₀₂, m₁₂}, by rw [hL_eq]; simp, by rw [hSubTriPair]; tauto⟩, hψ_mm⟩
      have hPairsNe : ({u₀, m₁₂} : Finset α) ≠ {m₀₂, m₁₂} := by
        intro h; rcases (hPairEqIff hu0_m12).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hu0_m02 h1
        · exact hu0_m12 h1
      rw [hChEq, Finset.card_insert_of_notMem (by simp [hPairsNe]), Finset.card_singleton]; rfl

  
  have hFourBuckets : ∀ {β : Type} [DecidableEq β] {w₁ w₂ : β}, w₁ ≠ w₂ →
      (∅ : Finset β) ≠ {w₁} ∧ (∅ : Finset β) ≠ {w₂} ∧ (∅ : Finset β) ≠ {w₁, w₂} ∧
      ({w₁} : Finset β) ≠ {w₂} ∧ ({w₁} : Finset β) ≠ {w₁, w₂} ∧ ({w₂} : Finset β) ≠ {w₁, w₂} := by
    clear *-
    intro β _ w₁ w₂ hw
    have hc2 : ({w₁, w₂} : Finset β).card = 2 := Finset.card_pair hw
    refine ⟨(Finset.singleton_ne_empty w₁).symm, (Finset.singleton_ne_empty w₂).symm, ?_, ?_, ?_, ?_⟩
    · intro h; have hc := congrArg Finset.card h; simp [hc2] at hc
    · intro h; exact hw (Finset.singleton_injective h)
    · intro h; have hc := congrArg Finset.card h; simp [hc2] at hc
    · intro h; have hc := congrArg Finset.card h; simp [hc2] at hc

  have hTpl1 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (ψ : α → Finset β) (c_ap m₁ m₂ : α) (w₁ w₂ : β),
      w₁ ≠ w₂ → ψ c_ap = ∅ → ψ m₁ = {w₁} → ψ m₂ = {w₂} →
      let η : Finset β := {w₁, w₂}
      let L : List (Finset α) := [{c_ap, m₁, m₂}]
      let V_L := Finset.univ.filter (fun u : α => ∃ f ∈ L, u ∈ f)
      let E_L := (Finset.univ : Finset (Finset α)).filter (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
      let ψ2 := fun c : Finset α => c.biUnion ψ
      (∀ u ∈ V_L, ψ u = ∅ ∨ ψ u = {w₁} ∨ ψ u = {w₂} ∨ ψ u = η) ∧
      (∀ c ∈ E_L, ψ2 c = ∅ ∨ ψ2 c = {w₁} ∨ ψ2 c = {w₂} ∨ ψ2 c = η) ∧
      (V_L.filter (fun u => ψ u = ∅) = {c_ap} ∧ E_L.filter (fun c => ψ2 c = ∅) = ∅) ∧
      (V_L.filter (fun u => ψ u = {w₁}) = {m₁} ∧ E_L.filter (fun c => ψ2 c = {w₁}) = {{c_ap, m₁}}) ∧
      (V_L.filter (fun u => ψ u = {w₂}) = {m₂} ∧ E_L.filter (fun c => ψ2 c = {w₂}) = {{c_ap, m₂}}) ∧
      ((V_L.filter (fun u => ψ u = η)).card : ℤ) - ((E_L.filter (fun c => ψ2 c = η)).card : ℤ) +
        (L.length : ℤ) = 0 := by
    clear *- hFourBuckets hTwoSubTri hPairBiUnion
    intro α β _ _ _ ψ c_ap m₁ m₂ w₁ w₂ hw h0 hm1 hm2 η L V_L E_L ψ2
    obtain ⟨b01, b02, b0η, b12, b1η, b2η⟩ := hFourBuckets hw
    have hc_m1 : c_ap ≠ m₁ := fun h => b01 (h0.symm.trans (congrArg ψ h |>.trans hm1))
    have hc_m2 : c_ap ≠ m₂ := fun h => b02 (h0.symm.trans (congrArg ψ h |>.trans hm2))
    have hm1_m2 : m₁ ≠ m₂ := fun h => b12 (hm1.symm.trans (congrArg ψ h |>.trans hm2))
    have hV : V_L = {c_ap, m₁, m₂} := by ext u; simp [V_L, L]
    have hE : E_L = {{c_ap, m₁}, {c_ap, m₂}, {m₁, m₂}} := by
      ext c; simp [E_L, L, hTwoSubTri hc_m1 hc_m2 hm1_m2 c]
    have hp1 : ψ2 {c_ap, m₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hm1, Finset.empty_union]
    have hp2 : ψ2 {c_ap, m₂} = {w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hm2, Finset.empty_union]
    have hp3 : ψ2 {m₁, m₂} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hm1, hm2]; ext z; simp
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro u hu; rw [hV] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (Or.inl hm2))
    · intro c hc; rw [hE] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl hp1)
      · exact Or.inr (Or.inr (Or.inl hp2))
      · exact Or.inr (Or.inr (Or.inr hp3))
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2,
        b01.symm, b02.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3,
        b01.symm, b02.symm, b0η.symm, ↓reduceIte]
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2,
        b01, b12.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3,
        b12.symm, b1η.symm, ↓reduceIte]; rfl
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2,
        b02, b12, ↓reduceIte]
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3,
        b12, b2η.symm, ↓reduceIte]; rfl
    · have hVf : V_L.filter (fun u => ψ u = η) = ∅ := by
        dsimp only [η]; rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2,
          b0η, b1η, b2η, ↓reduceIte]
      have hEf : E_L.filter (fun c => ψ2 c = η) = {{m₁, m₂}} := by
        dsimp only [η]; rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3,
          b1η, b2η, ↓reduceIte]
      rw [hVf, hEf, Finset.card_empty, Finset.card_singleton]; rfl

  have hTpl2 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (ψ : α → Finset β) (c_ap s₁ m₁ m₂ : α) (w₁ w₂ : β) (L : List (Finset α)),
      w₁ ≠ w₂ → ψ c_ap = ∅ → ψ s₁ = {w₁} → ψ m₁ = {w₁} → s₁ ≠ m₁ → ψ m₂ = {w₂} →
      (L = [{s₁, c_ap, m₂}, {s₁, m₁, m₂}] ∨ L = [{s₁, m₁, m₂}, {s₁, c_ap, m₂}]) →
      let η : Finset β := {w₁, w₂}
      let V_L := Finset.univ.filter (fun u : α => ∃ f ∈ L, u ∈ f)
      let E_L := (Finset.univ : Finset (Finset α)).filter (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
      let ψ2 := fun c : Finset α => c.biUnion ψ
      (∀ u ∈ V_L, ψ u = ∅ ∨ ψ u = {w₁} ∨ ψ u = {w₂} ∨ ψ u = η) ∧
      (∀ c ∈ E_L, ψ2 c = ∅ ∨ ψ2 c = {w₁} ∨ ψ2 c = {w₂} ∨ ψ2 c = η) ∧
      (V_L.filter (fun u => ψ u = ∅) = {c_ap} ∧ E_L.filter (fun c => ψ2 c = ∅) = ∅) ∧
      (V_L.filter (fun u => ψ u = {w₁}) = {s₁, m₁} ∧
       E_L.filter (fun c => ψ2 c = {w₁}) = {{c_ap, s₁}, {s₁, m₁}}) ∧
      (V_L.filter (fun u => ψ u = {w₂}) = {m₂} ∧ E_L.filter (fun c => ψ2 c = {w₂}) = {{c_ap, m₂}}) ∧
      ((V_L.filter (fun u => ψ u = η)).card : ℤ) - ((E_L.filter (fun c => ψ2 c = η)).card : ℤ) +
        (L.length : ℤ) = 0 := by
    clear *- hFourBuckets hTwoSubTri hPairBiUnion hPairEqIff
    intro α β _ _ _ ψ c_ap s₁ m₁ m₂ w₁ w₂ L hw h0 hs1 hm1 hsm1 hm2 hL η V_L E_L ψ2
    obtain ⟨b01, b02, b0η, b12, b1η, b2η⟩ := hFourBuckets hw
    have hc_s1 : c_ap ≠ s₁ := fun h => b01 (h0.symm.trans (congrArg ψ h |>.trans hs1))
    have hc_m2 : c_ap ≠ m₂ := fun h => b02 (h0.symm.trans (congrArg ψ h |>.trans hm2))
    have hs1_m2 : s₁ ≠ m₂ := fun h => b12 (hs1.symm.trans (congrArg ψ h |>.trans hm2))
    have hm1_m2 : m₁ ≠ m₂ := fun h => b12 (hm1.symm.trans (congrArg ψ h |>.trans hm2))
    have hL_len : L.length = 2 := by rcases hL with rfl | rfl <;> rfl
    have hV : V_L = {c_ap, s₁, m₁, m₂} := by
      ext u
      rcases hL with rfl | rfl <;>
        (simp only [V_L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
           List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Finset.mem_insert,
           Finset.mem_singleton]
         constructor
         · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
         · rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hE : E_L = {{c_ap, s₁}, {s₁, m₁}, {c_ap, m₂}, {s₁, m₂}, {m₁, m₂}} := by
      ext c
      have h1 := hTwoSubTri hc_s1.symm hs1_m2 hc_m2 c
      have h2 := hTwoSubTri hsm1 hs1_m2 hm1_m2 c
      rcases hL with rfl | rfl
      · simp only [E_L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, and_or_left,
          h1, h2, Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.pair_comm s₁ c_ap]
        constructor
        · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
      · simp only [E_L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, and_or_left,
          h1, h2, Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.pair_comm s₁ c_ap]
        constructor
        · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
    have hp1 : ψ2 {c_ap, s₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hs1, Finset.empty_union]
    have hp2 : ψ2 {s₁, m₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hm1, Finset.union_idempotent]
    have hp3 : ψ2 {c_ap, m₂} = {w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hm2, Finset.empty_union]
    have hp4 : ψ2 {s₁, m₂} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hm2]; ext z; simp
    have hp5 : ψ2 {m₁, m₂} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hm1, hm2]; ext z; simp
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro u hu; rw [hV] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr (Or.inl hs1)
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (Or.inl hm2))
    · intro c hc; rw [hE] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hp1)
      · exact Or.inr (Or.inl hp2)
      · exact Or.inr (Or.inr (Or.inl hp3))
      · exact Or.inr (Or.inr (Or.inr hp4))
      · exact Or.inr (Or.inr (Or.inr hp5))
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2,
        b01.symm, b02.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
        b01.symm, b02.symm, b0η.symm, ↓reduceIte]
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2,
        b01, b12.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
        b12.symm, b1η.symm, ↓reduceIte]; rfl
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2,
        b02, b12, ↓reduceIte]
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
        b12, b2η.symm, ↓reduceIte]; rfl
    · have hVf : V_L.filter (fun u => ψ u = η) = ∅ := by
        dsimp only [η]; rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2,
          b0η, b1η, b2η, ↓reduceIte]
      have hEf : E_L.filter (fun c => ψ2 c = η) = {{s₁, m₂}, {m₁, m₂}} := by
        dsimp only [η]; rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
          b1η, b2η, ↓reduceIte]
      have hNePair : ({s₁, m₂} : Finset α) ≠ {m₁, m₂} := by
        intro h; rcases (hPairEqIff hs1_m2).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hsm1 h1
        · exact hs1_m2 h1
      rw [hVf, hEf, hL_len, Finset.card_empty,
          Finset.card_insert_of_notMem (by simp [hNePair]), Finset.card_singleton]
      norm_num

  have hTpl3 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (ψ : α → Finset β) (c_ap m₁ m₂ r : α) (w₁ w₂ : β),
      w₁ ≠ w₂ → ψ c_ap = ∅ → ψ m₁ = {w₁} → ψ m₂ = {w₂} → ψ r = {w₁, w₂} →
      let η : Finset β := {w₁, w₂}
      let L : List (Finset α) := [{c_ap, m₂, r}, {c_ap, m₁, r}]
      let V_L := Finset.univ.filter (fun u : α => ∃ f ∈ L, u ∈ f)
      let E_L := (Finset.univ : Finset (Finset α)).filter (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
      let ψ2 := fun c : Finset α => c.biUnion ψ
      (∀ u ∈ V_L, ψ u = ∅ ∨ ψ u = {w₁} ∨ ψ u = {w₂} ∨ ψ u = η) ∧
      (∀ c ∈ E_L, ψ2 c = ∅ ∨ ψ2 c = {w₁} ∨ ψ2 c = {w₂} ∨ ψ2 c = η) ∧
      (V_L.filter (fun u => ψ u = ∅) = {c_ap} ∧ E_L.filter (fun c => ψ2 c = ∅) = ∅) ∧
      (V_L.filter (fun u => ψ u = {w₁}) = {m₁} ∧ E_L.filter (fun c => ψ2 c = {w₁}) = {{c_ap, m₁}}) ∧
      (V_L.filter (fun u => ψ u = {w₂}) = {m₂} ∧ E_L.filter (fun c => ψ2 c = {w₂}) = {{c_ap, m₂}}) ∧
      ((V_L.filter (fun u => ψ u = η)).card : ℤ) - ((E_L.filter (fun c => ψ2 c = η)).card : ℤ) +
        (L.length : ℤ) = 0 := by
    clear *- hFourBuckets hTwoSubTri hPairBiUnion hPairEqIff
    intro α β _ _ _ ψ c_ap m₁ m₂ r w₁ w₂ hw h0 hm1 hm2 hr η L V_L E_L ψ2
    obtain ⟨b01, b02, b0η, b12, b1η, b2η⟩ := hFourBuckets hw
    have hc_m1 : c_ap ≠ m₁ := fun h => b01 (h0.symm.trans (congrArg ψ h |>.trans hm1))
    have hc_m2 : c_ap ≠ m₂ := fun h => b02 (h0.symm.trans (congrArg ψ h |>.trans hm2))
    have hc_r : c_ap ≠ r := fun h => b0η (h0.symm.trans (congrArg ψ h |>.trans hr))
    have hm1_m2 : m₁ ≠ m₂ := fun h => b12 (hm1.symm.trans (congrArg ψ h |>.trans hm2))
    have hm1_r : m₁ ≠ r := fun h => b1η (hm1.symm.trans (congrArg ψ h |>.trans hr))
    have hm2_r : m₂ ≠ r := fun h => b2η (hm2.symm.trans (congrArg ψ h |>.trans hr))
    have hV : V_L = {c_ap, m₁, m₂, r} := by
      ext u
      simp only [V_L, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hE : E_L = {{c_ap, m₁}, {c_ap, m₂}, {c_ap, r}, {m₁, r}, {m₂, r}} := by
      ext c
      have h1 := hTwoSubTri hc_m2 hc_r hm2_r c
      have h2 := hTwoSubTri hc_m1 hc_r hm1_r c
      simp only [E_L, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, and_or_left,
        h1, h2, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
    have hp1 : ψ2 {c_ap, m₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hm1, Finset.empty_union]
    have hp2 : ψ2 {c_ap, m₂} = {w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hm2, Finset.empty_union]
    have hp3 : ψ2 {c_ap, r} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hr, Finset.empty_union]
    have hp4 : ψ2 {m₁, r} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hm1, hr]; ext z; simp
    have hp5 : ψ2 {m₂, r} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hm2, hr]; ext z; simp
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro u hu; rw [hV] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (Or.inl hm2))
      · exact Or.inr (Or.inr (Or.inr hr))
    · intro c hc; rw [hE] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hp1)
      · exact Or.inr (Or.inr (Or.inl hp2))
      · exact Or.inr (Or.inr (Or.inr hp3))
      · exact Or.inr (Or.inr (Or.inr hp4))
      · exact Or.inr (Or.inr (Or.inr hp5))
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2, hr,
        b01.symm, b02.symm, b0η.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
        b01.symm, b02.symm, b0η.symm, ↓reduceIte]
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2, hr,
        b01, b12.symm, b1η.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
        b12.symm, b1η.symm, ↓reduceIte]; rfl
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2, hr,
        b02, b12, b2η.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
        b12, b2η.symm, ↓reduceIte]; rfl
    · have hVf : V_L.filter (fun u => ψ u = η) = {r} := by
        dsimp only [η]; rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hm1, hm2, hr,
          b0η, b1η, b2η, ↓reduceIte]
      have hEf : E_L.filter (fun c => ψ2 c = η) = {{c_ap, r}, {m₁, r}, {m₂, r}} := by
        dsimp only [η]; rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5,
          b1η, b2η, ↓reduceIte]
      have hne1 : ({c_ap, r} : Finset α) ≠ {m₁, r} := by
        intro h; rcases (hPairEqIff hc_r).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hc_m1 h1
        · exact hc_r h1
      have hne2 : ({c_ap, r} : Finset α) ≠ {m₂, r} := by
        intro h; rcases (hPairEqIff hc_r).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hc_m2 h1
        · exact hc_r h1
      have hne3 : ({m₁, r} : Finset α) ≠ {m₂, r} := by
        intro h; rcases (hPairEqIff hm1_r).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hm1_m2 h1
        · exact hm1_r h1
      rw [hVf, hEf, Finset.card_singleton,
          Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      rfl

  have hTpl4 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (ψ : α → Finset β) (c_ap s₁ m₁ s₂ m₂ : α) (w₁ w₂ : β),
      w₁ ≠ w₂ → ψ c_ap = ∅ → ψ s₁ = {w₁} → ψ m₁ = {w₁} → s₁ ≠ m₁ →
      ψ s₂ = {w₂} → ψ m₂ = {w₂} → s₂ ≠ m₂ →
      let η : Finset β := {w₁, w₂}
      let L : List (Finset α) := [{s₁, s₂, c_ap}, {s₁, s₂, m₂}, {s₁, m₁, m₂}]
      let V_L := Finset.univ.filter (fun u : α => ∃ f ∈ L, u ∈ f)
      let E_L := (Finset.univ : Finset (Finset α)).filter (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
      let ψ2 := fun c : Finset α => c.biUnion ψ
      (∀ u ∈ V_L, ψ u = ∅ ∨ ψ u = {w₁} ∨ ψ u = {w₂} ∨ ψ u = η) ∧
      (∀ c ∈ E_L, ψ2 c = ∅ ∨ ψ2 c = {w₁} ∨ ψ2 c = {w₂} ∨ ψ2 c = η) ∧
      (V_L.filter (fun u => ψ u = ∅) = {c_ap} ∧ E_L.filter (fun c => ψ2 c = ∅) = ∅) ∧
      (V_L.filter (fun u => ψ u = {w₁}) = {s₁, m₁} ∧
       E_L.filter (fun c => ψ2 c = {w₁}) = {{c_ap, s₁}, {s₁, m₁}}) ∧
      (V_L.filter (fun u => ψ u = {w₂}) = {s₂, m₂} ∧
       E_L.filter (fun c => ψ2 c = {w₂}) = {{c_ap, s₂}, {s₂, m₂}}) ∧
      ((V_L.filter (fun u => ψ u = η)).card : ℤ) - ((E_L.filter (fun c => ψ2 c = η)).card : ℤ) +
        (L.length : ℤ) = 0 := by
    clear *- hFourBuckets hTwoSubTri hPairBiUnion hPairEqIff
    intro α β _ _ _ ψ c_ap s₁ m₁ s₂ m₂ w₁ w₂ hw h0 hs1 hm1 hsm1 hs2 hm2 hsm2 η L V_L E_L ψ2
    obtain ⟨b01, b02, b0η, b12, b1η, b2η⟩ := hFourBuckets hw
    have hc_s1 : c_ap ≠ s₁ := fun h => b01 (h0.symm.trans (congrArg ψ h |>.trans hs1))
    have hc_s2 : c_ap ≠ s₂ := fun h => b02 (h0.symm.trans (congrArg ψ h |>.trans hs2))
    have hs1_s2 : s₁ ≠ s₂ := fun h => b12 (hs1.symm.trans (congrArg ψ h |>.trans hs2))
    have hs1_m2 : s₁ ≠ m₂ := fun h => b12 (hs1.symm.trans (congrArg ψ h |>.trans hm2))
    have hm1_m2 : m₁ ≠ m₂ := fun h => b12 (hm1.symm.trans (congrArg ψ h |>.trans hm2))
    have hm1_s2 : m₁ ≠ s₂ := fun h => b12 (hm1.symm.trans (congrArg ψ h |>.trans hs2))
    have hV : V_L = {c_ap, s₁, m₁, s₂, m₂} := by
      ext u
      simp only [V_L, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
    have hE : E_L = {{c_ap, s₁}, {s₁, m₁}, {c_ap, s₂}, {s₂, m₂}, {s₁, s₂}, {s₁, m₂}, {m₁, m₂}} := by
      ext c
      have h1 := hTwoSubTri hs1_s2 hc_s1.symm hc_s2.symm c
      have h2 := hTwoSubTri hs1_s2 hs1_m2 hsm2 c
      have h3 := hTwoSubTri hsm1 hs1_m2 hm1_m2 c
      simp only [E_L, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, and_or_left,
        h1, h2, h3, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.pair_comm s₁ c_ap, Finset.pair_comm s₂ c_ap]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    have hp1 : ψ2 {c_ap, s₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hs1, Finset.empty_union]
    have hp2 : ψ2 {s₁, m₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hm1, Finset.union_idempotent]
    have hp3 : ψ2 {c_ap, s₂} = {w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hs2, Finset.empty_union]
    have hp4 : ψ2 {s₂, m₂} = {w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hs2, hm2, Finset.union_idempotent]
    have hp5 : ψ2 {s₁, s₂} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hs2]; ext z; simp
    have hp6 : ψ2 {s₁, m₂} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hm2]; ext z; simp
    have hp7 : ψ2 {m₁, m₂} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hm1, hm2]; ext z; simp
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro u hu; rw [hV] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr (Or.inl hs1)
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (Or.inl hs2))
      · exact Or.inr (Or.inr (Or.inl hm2))
    · intro c hc; rw [hE] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hp1)
      · exact Or.inr (Or.inl hp2)
      · exact Or.inr (Or.inr (Or.inl hp3))
      · exact Or.inr (Or.inr (Or.inl hp4))
      · exact Or.inr (Or.inr (Or.inr hp5))
      · exact Or.inr (Or.inr (Or.inr hp6))
      · exact Or.inr (Or.inr (Or.inr hp7))
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hs2, hm2,
        b01.symm, b02.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
        b01.symm, b02.symm, b0η.symm, ↓reduceIte]
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hs2, hm2,
        b01, b12.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
        b12.symm, b1η.symm, ↓reduceIte]; rfl
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hs2, hm2,
        b02, b12, ↓reduceIte]
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
        b12, b2η.symm, ↓reduceIte]; rfl
    · have hVf : V_L.filter (fun u => ψ u = η) = ∅ := by
        dsimp only [η]; rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hs2, hm2,
          b0η, b1η, b2η, ↓reduceIte]
      have hEf : E_L.filter (fun c => ψ2 c = η) = {{s₁, s₂}, {s₁, m₂}, {m₁, m₂}} := by
        dsimp only [η]; rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
          b1η, b2η, ↓reduceIte]
      have hne1 : ({s₁, s₂} : Finset α) ≠ {s₁, m₂} := by
        intro h; rcases (hPairEqIff hs1_s2).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hsm2 h2
        · exact hs1_s2 h2.symm
      have hne2 : ({s₁, s₂} : Finset α) ≠ {m₁, m₂} := by
        intro h; rcases (hPairEqIff hs1_s2).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hsm1 h1
        · exact hs1_m2 h1
      have hne3 : ({s₁, m₂} : Finset α) ≠ {m₁, m₂} := by
        intro h; rcases (hPairEqIff hs1_m2).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hsm1 h1
        · exact hs1_m2 h1
      rw [hVf, hEf, Finset.card_empty,
          Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      rfl

  have hTpl5 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (ψ : α → Finset β) (c_ap s₁ m₁ m₂ r : α) (w₁ w₂ : β),
      w₁ ≠ w₂ → ψ c_ap = ∅ → ψ s₁ = {w₁} → ψ m₁ = {w₁} → s₁ ≠ m₁ →
      ψ m₂ = {w₂} → ψ r = {w₁, w₂} →
      let η : Finset β := {w₁, w₂}
      let L : List (Finset α) := [{s₁, r, m₁}, {s₁, r, m₂}, {s₁, c_ap, m₂}]
      let V_L := Finset.univ.filter (fun u : α => ∃ f ∈ L, u ∈ f)
      let E_L := (Finset.univ : Finset (Finset α)).filter (fun c => c.card = 2 ∧ ∃ f ∈ L, c ⊆ f)
      let ψ2 := fun c : Finset α => c.biUnion ψ
      (∀ u ∈ V_L, ψ u = ∅ ∨ ψ u = {w₁} ∨ ψ u = {w₂} ∨ ψ u = η) ∧
      (∀ c ∈ E_L, ψ2 c = ∅ ∨ ψ2 c = {w₁} ∨ ψ2 c = {w₂} ∨ ψ2 c = η) ∧
      (V_L.filter (fun u => ψ u = ∅) = {c_ap} ∧ E_L.filter (fun c => ψ2 c = ∅) = ∅) ∧
      (V_L.filter (fun u => ψ u = {w₁}) = {s₁, m₁} ∧
       E_L.filter (fun c => ψ2 c = {w₁}) = {{c_ap, s₁}, {s₁, m₁}}) ∧
      (V_L.filter (fun u => ψ u = {w₂}) = {m₂} ∧ E_L.filter (fun c => ψ2 c = {w₂}) = {{c_ap, m₂}}) ∧
      ((V_L.filter (fun u => ψ u = η)).card : ℤ) - ((E_L.filter (fun c => ψ2 c = η)).card : ℤ) +
        (L.length : ℤ) = 0 := by
    clear *- hFourBuckets hTwoSubTri hPairBiUnion hPairEqIff
    intro α β _ _ _ ψ c_ap s₁ m₁ m₂ r w₁ w₂ hw h0 hs1 hm1 hsm1 hm2 hr η L V_L E_L ψ2
    obtain ⟨b01, b02, b0η, b12, b1η, b2η⟩ := hFourBuckets hw
    have hc_s1 : c_ap ≠ s₁ := fun h => b01 (h0.symm.trans (congrArg ψ h |>.trans hs1))
    have hc_m2 : c_ap ≠ m₂ := fun h => b02 (h0.symm.trans (congrArg ψ h |>.trans hm2))
    have hs1_m2 : s₁ ≠ m₂ := fun h => b12 (hs1.symm.trans (congrArg ψ h |>.trans hm2))
    have hs1_r : s₁ ≠ r := fun h => b1η (hs1.symm.trans (congrArg ψ h |>.trans hr))
    have hm1_r : m₁ ≠ r := fun h => b1η (hm1.symm.trans (congrArg ψ h |>.trans hr))
    have hm2_r : m₂ ≠ r := fun h => b2η (hm2.symm.trans (congrArg ψ h |>.trans hr))
    have hm1_m2 : m₁ ≠ m₂ := fun h => b12 (hm1.symm.trans (congrArg ψ h |>.trans hm2))
    have hV : V_L = {c_ap, s₁, m₁, m₂, r} := by
      ext u
      simp only [V_L, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
    have hE : E_L = {{c_ap, s₁}, {s₁, m₁}, {c_ap, m₂}, {s₁, r}, {m₁, r}, {m₂, r}, {s₁, m₂}} := by
      ext c
      have h1 := hTwoSubTri hs1_r hsm1 hm1_r.symm c
      have h2 := hTwoSubTri hs1_r hs1_m2 hm2_r.symm c
      have h3 := hTwoSubTri hc_s1.symm hs1_m2 hc_m2 c
      simp only [E_L, L, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, and_or_left,
        h1, h2, h3, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.pair_comm s₁ c_ap, Finset.pair_comm r m₁, Finset.pair_comm r m₂]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    have hp1 : ψ2 {c_ap, s₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hs1, Finset.empty_union]
    have hp2 : ψ2 {s₁, m₁} = {w₁} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hm1, Finset.union_idempotent]
    have hp3 : ψ2 {c_ap, m₂} = {w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, h0, hm2, Finset.empty_union]
    have hp4 : ψ2 {s₁, r} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hr]; ext z; simp
    have hp5 : ψ2 {m₁, r} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hm1, hr]; ext z; simp
    have hp6 : ψ2 {m₂, r} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hm2, hr]; ext z; simp
    have hp7 : ψ2 {s₁, m₂} = {w₁, w₂} := by dsimp only [ψ2]; rw [hPairBiUnion, hs1, hm2]; ext z; simp
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro u hu; rw [hV] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl h0
      · exact Or.inr (Or.inl hs1)
      · exact Or.inr (Or.inl hm1)
      · exact Or.inr (Or.inr (Or.inl hm2))
      · exact Or.inr (Or.inr (Or.inr hr))
    · intro c hc; rw [hE] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hp1)
      · exact Or.inr (Or.inl hp2)
      · exact Or.inr (Or.inr (Or.inl hp3))
      · exact Or.inr (Or.inr (Or.inr hp4))
      · exact Or.inr (Or.inr (Or.inr hp5))
      · exact Or.inr (Or.inr (Or.inr hp6))
      · exact Or.inr (Or.inr (Or.inr hp7))
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2, hr,
        b01.symm, b02.symm, b0η.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
        b01.symm, b02.symm, b0η.symm, ↓reduceIte]
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2, hr,
        b01, b12.symm, b1η.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
        b12.symm, b1η.symm, ↓reduceIte]; rfl
    · rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2, hr,
        b02, b12, b2η.symm, ↓reduceIte]; rfl
    · rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
        b12, b2η.symm, ↓reduceIte]; rfl
    · have hVf : V_L.filter (fun u => ψ u = η) = {r} := by
        dsimp only [η]; rw [hV]; simp only [Finset.filter_insert, Finset.filter_singleton, h0, hs1, hm1, hm2, hr,
          b0η, b1η, b2η, ↓reduceIte]
      have hEf : E_L.filter (fun c => ψ2 c = η) = {{s₁, r}, {m₁, r}, {m₂, r}, {s₁, m₂}} := by
        dsimp only [η]; rw [hE]; simp only [Finset.filter_insert, Finset.filter_singleton, hp1, hp2, hp3, hp4, hp5, hp6, hp7,
          b1η, b2η, ↓reduceIte]
      have hne1 : ({s₁, r} : Finset α) ≠ {m₁, r} := by
        intro h; rcases (hPairEqIff hs1_r).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hsm1 h1
        · exact hs1_r h1
      have hne2 : ({s₁, r} : Finset α) ≠ {m₂, r} := by
        intro h; rcases (hPairEqIff hs1_r).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hs1_m2 h1
        · exact hs1_r h1
      have hne3 : ({s₁, r} : Finset α) ≠ {s₁, m₂} := by
        intro h; rcases (hPairEqIff hs1_r).mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hm2_r h2.symm
        · exact hs1_r h2.symm
      have hne4 : ({m₁, r} : Finset α) ≠ {m₂, r} := by
        intro h; rcases (hPairEqIff hm1_r).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hm1_m2 h1
        · exact hm1_r h1
      have hne5 : ({m₁, r} : Finset α) ≠ {s₁, m₂} := by
        intro h; rcases (hPairEqIff hm1_r).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hsm1 h1.symm
        · exact hm1_m2 h1
      have hne6 : ({m₂, r} : Finset α) ≠ {s₁, m₂} := by
        intro h; rcases (hPairEqIff hm2_r).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hs1_m2 h1.symm
        · exact hs1_r h2.symm
      rw [hVf, hEf, Finset.card_singleton,
          Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
          Finset.card_insert_of_notMem (by simp [hne4, hne5]),
          Finset.card_insert_of_notMem (by simp [hne6]), Finset.card_singleton]
      rfl

  have hConeEulerAbstract : ∀ {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      (T_ab : Finset γ) (V_t : γ → Finset α) (E_t : γ → Finset (Finset α))
      (len_t : γ → ℕ) (η : γ → Finset β) (ψ_V : α → Finset β) (ψ_E : Finset α → Finset β)
      (c_ap : α) (spokeV : β → Finset α) (spokeE : β → Finset (Finset α)),
      T_ab.Nonempty →
      Set.InjOn η ↑T_ab →
      (∀ t ∈ T_ab,
        (η t).card = 2 ∧
        (∀ u ∈ V_t t, ψ_V u = ∅ ∨ (∃ w ∈ η t, ψ_V u = {w}) ∨ ψ_V u = η t) ∧
        (∀ c ∈ E_t t, ψ_E c = ∅ ∨ (∃ w ∈ η t, ψ_E c = {w}) ∨ ψ_E c = η t) ∧
        ((V_t t).filter (fun u => ψ_V u = ∅) = {c_ap} ∧ (E_t t).filter (fun c => ψ_E c = ∅) = ∅) ∧
        (∀ w ∈ η t,
          (V_t t).filter (fun u => ψ_V u = {w}) = spokeV w ∧
          (E_t t).filter (fun c => ψ_E c = {w}) = spokeE w ∧
          (spokeV w).card = (spokeE w).card) ∧
        (((V_t t).filter (fun u => ψ_V u = η t)).card : ℤ) -
          (((E_t t).filter (fun c => ψ_E c = η t)).card : ℤ) + (len_t t : ℤ) = 0) →
      (((T_ab.biUnion V_t).card : ℤ) - ((T_ab.biUnion E_t).card : ℤ) +
        ∑ t ∈ T_ab, (len_t t : ℤ)) = 1 := by
    clear *-
    intro α β γ _ _ _ T_ab V_t E_t len_t η ψ_V ψ_E c_ap spokeV spokeE hT_ne hInj_η hLoc
    let S₀ : Finset (Finset β) := {∅}
    let V_L : Finset β := T_ab.biUnion η
    let S₁ : Finset (Finset β) := V_L.image (fun w => ({w} : Finset β))
    let S₂ : Finset (Finset β) := T_ab.image η
    let B_set : Finset (Finset β) := (S₀ ∪ S₁) ∪ S₂
    let V_glob := T_ab.biUnion V_t
    let E_glob := T_ab.biUnion E_t
    have hCardS₀ : ∀ s ∈ S₀, s.card = 0 := by intro s hs; rw [Finset.mem_singleton.mp hs]; rfl
    have hCardS₁ : ∀ s ∈ S₁, s.card = 1 := by
      intro s hs; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs; exact Finset.card_singleton w
    have hCardS₂ : ∀ s ∈ S₂, s.card = 2 := by
      intro s hs; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs; exact (hLoc t ht).1
    have hDisj01 : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]; intro s hs0 hs1
      have h0 := hCardS₀ s hs0; have h1 := hCardS₁ s hs1; omega
    have hDisj01_2 : Disjoint (S₀ ∪ S₁) S₂ := by
      rw [Finset.disjoint_left]; intro s hs01 hs2
      have h2 := hCardS₂ s hs2
      rcases Finset.mem_union.mp hs01 with hs0 | hs1
      · have h0 := hCardS₀ s hs0; omega
      · have h1 := hCardS₁ s hs1; omega
    have hSub_V : ∀ t ∈ T_ab, ∀ u ∈ V_t t, ψ_V u ⊆ η t ∧ ψ_V u ∈ B_set := by
      intro t ht u hu
      rcases (hLoc t ht).2.1 u hu with h_emp | ⟨w, hw, h_w⟩ | h_η
      · rw [h_emp]; exact ⟨Finset.empty_subset _, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [S₀]))⟩
      · rw [h_w]; refine ⟨Finset.singleton_subset_iff.mpr hw, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨t, ht, hw⟩)
      · rw [h_η]; exact ⟨Finset.Subset.rfl, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩
    have hSub_E : ∀ t ∈ T_ab, ∀ c ∈ E_t t, ψ_E c ⊆ η t ∧ ψ_E c ∈ B_set := by
      intro t ht c hc
      rcases (hLoc t ht).2.2.1 c hc with h_emp | ⟨w, hw, h_w⟩ | h_η
      · rw [h_emp]; exact ⟨Finset.empty_subset _, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [S₀]))⟩
      · rw [h_w]; refine ⟨Finset.singleton_subset_iff.mpr hw, Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨t, ht, hw⟩)
      · rw [h_η]; exact ⟨Finset.Subset.rfl, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩
    have hMapsV : Set.MapsTo ψ_V ↑V_glob ↑B_set := by
      intro u hu; obtain ⟨t, ht, hu_t⟩ := Finset.mem_biUnion.mp hu; exact (hSub_V t ht u hu_t).2
    have hMapsE : Set.MapsTo ψ_E ↑E_glob ↑B_set := by
      intro c hc; obtain ⟨t, ht, hc_t⟩ := Finset.mem_biUnion.mp hc; exact (hSub_E t ht c hc_t).2
    have hFib0_V : V_glob.filter (fun u => ψ_V u = ∅) = {c_ap} := by
      dsimp [V_glob]; rw [Finset.filter_biUnion]
      obtain ⟨t₀, ht₀⟩ := hT_ne
      ext u; simp only [Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨t, ht, hu⟩; exact Finset.mem_singleton.mp ((hLoc t ht).2.2.2.1.1 ▸ hu)
      · rintro rfl; exact ⟨t₀, ht₀, (hLoc t₀ ht₀).2.2.2.1.1 ▸ Finset.mem_singleton_self _⟩
    have hFib0_E : E_glob.filter (fun c => ψ_E c = ∅) = ∅ := by
      ext c
      simp only [E_glob, Finset.mem_filter, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨t, ht, hc⟩ hp
      have he : c ∈ (E_t t).filter (fun c => ψ_E c = ∅) := Finset.mem_filter.mpr ⟨hc, hp⟩
      rw [(hLoc t ht).2.2.2.1.2] at he
      exact Finset.notMem_empty c he
    have hFib1 : ∀ w ∈ V_L,
        (V_glob.filter (fun u => ψ_V u = {w})).card = (E_glob.filter (fun c => ψ_E c = {w})).card := by
      intro w hw
      obtain ⟨t_w, ht_w, hw_t⟩ := Finset.mem_biUnion.mp hw
      have hVFib : V_glob.filter (fun u => ψ_V u = {w}) = spokeV w := by
        dsimp [V_glob]; rw [Finset.filter_biUnion]
        apply Finset.Subset.antisymm
        · intro u hu; obtain ⟨t', ht', hu'⟩ := Finset.mem_biUnion.mp hu
          obtain ⟨hu_t', hu_eq⟩ := Finset.mem_filter.mp hu'
          have hw_in : w ∈ η t' := Finset.singleton_subset_iff.mp (hu_eq ▸ (hSub_V t' ht' u hu_t').1)
          exact (hLoc t' ht').2.2.2.2.1 w hw_in |>.1 ▸ hu'
        · intro u hu
          exact Finset.mem_biUnion.mpr ⟨t_w, ht_w, ((hLoc t_w ht_w).2.2.2.2.1 w hw_t).1.symm ▸ hu⟩
      have hEFib : E_glob.filter (fun c => ψ_E c = {w}) = spokeE w := by
        dsimp [E_glob]; rw [Finset.filter_biUnion]
        apply Finset.Subset.antisymm
        · intro c hc; obtain ⟨t', ht', hc'⟩ := Finset.mem_biUnion.mp hc
          obtain ⟨hc_t', hc_eq⟩ := Finset.mem_filter.mp hc'
          have hw_in : w ∈ η t' := Finset.singleton_subset_iff.mp (hc_eq ▸ (hSub_E t' ht' c hc_t').1)
          exact (hLoc t' ht').2.2.2.2.1 w hw_in |>.2.1 ▸ hc'
        · intro c hc
          exact Finset.mem_biUnion.mpr ⟨t_w, ht_w, ((hLoc t_w ht_w).2.2.2.2.1 w hw_t).2.1.symm ▸ hc⟩
      rw [hVFib, hEFib]; exact ((hLoc t_w ht_w).2.2.2.2.1 w hw_t).2.2
    have hFib2_V : ∀ t ∈ T_ab, V_glob.filter (fun u => ψ_V u = η t) = (V_t t).filter (fun u => ψ_V u = η t) := by
      intro t ht
      dsimp [V_glob]; rw [Finset.filter_biUnion]
      apply Finset.Subset.antisymm
      · intro u hu; obtain ⟨t', ht', hu'⟩ := Finset.mem_biUnion.mp hu
        obtain ⟨hu_t', hu_eq⟩ := Finset.mem_filter.mp hu'
        have hsub : η t ⊆ η t' := hu_eq ▸ (hSub_V t' ht' u hu_t').1
        have heq_η : η t = η t' := Finset.eq_of_subset_of_card_le hsub (by rw [(hLoc t ht).1, (hLoc t' ht').1])
        have htt' : t = t' := hInj_η ht ht' heq_η
        subst htt'; exact hu'
      · intro u hu; exact Finset.mem_biUnion.mpr ⟨t, ht, hu⟩
    have hFib2_E : ∀ t ∈ T_ab, E_glob.filter (fun c => ψ_E c = η t) = (E_t t).filter (fun c => ψ_E c = η t) := by
      intro t ht
      dsimp [E_glob]; rw [Finset.filter_biUnion]
      apply Finset.Subset.antisymm
      · intro c hc; obtain ⟨t', ht', hc'⟩ := Finset.mem_biUnion.mp hc
        obtain ⟨hc_t', hc_eq⟩ := Finset.mem_filter.mp hc'
        have hsub : η t ⊆ η t' := hc_eq ▸ (hSub_E t' ht' c hc_t').1
        have heq_η : η t = η t' := Finset.eq_of_subset_of_card_le hsub (by rw [(hLoc t ht).1, (hLoc t' ht').1])
        have htt' : t = t' := hInj_η ht ht' heq_η
        subst htt'; exact hc'
      · intro c hc; exact Finset.mem_biUnion.mpr ⟨t, ht, hc⟩
    have hCardV := Finset.card_eq_sum_card_fiberwise hMapsV
    have hCardE := Finset.card_eq_sum_card_fiberwise hMapsE
    change (V_glob.card : ℤ) - (E_glob.card : ℤ) + ∑ t ∈ T_ab, (len_t t : ℤ) = 1
    rw [hCardV, hCardE, Nat.cast_sum, Nat.cast_sum]
    dsimp only [B_set]
    rw [Finset.sum_union hDisj01_2, Finset.sum_union hDisj01,
        Finset.sum_union hDisj01_2, Finset.sum_union hDisj01]
    have hSum0_V : (∑ b ∈ S₀, ((V_glob.filter (fun u => ψ_V u = b)).card : ℤ)) = 1 := by
      dsimp [S₀]; rw [Finset.sum_singleton, hFib0_V, Finset.card_singleton]; rfl
    have hSum0_E : (∑ b ∈ S₀, ((E_glob.filter (fun c => ψ_E c = b)).card : ℤ)) = 0 := by
      dsimp [S₀]; rw [Finset.sum_singleton, hFib0_E, Finset.card_empty]; rfl
    have hSingInj : Set.InjOn (fun w : β => ({w} : Finset β)) ↑V_L :=
      fun _ _ _ _ h => Finset.singleton_injective h
    have hSum1_eq : (∑ b ∈ S₁, ((V_glob.filter (fun u => ψ_V u = b)).card : ℤ)) =
        ∑ b ∈ S₁, ((E_glob.filter (fun c => ψ_E c = b)).card : ℤ) := by
      dsimp [S₁]; rw [Finset.sum_image hSingInj, Finset.sum_image hSingInj]
      exact Finset.sum_congr rfl (fun w hw => congrArg Nat.cast (hFib1 w hw))
    have hSum2_V : (∑ b ∈ S₂, ((V_glob.filter (fun u => ψ_V u = b)).card : ℤ)) =
        ∑ t ∈ T_ab, (((V_t t).filter (fun u => ψ_V u = η t)).card : ℤ) := by
      dsimp [S₂]; rw [Finset.sum_image hInj_η]
      exact Finset.sum_congr rfl (fun t ht => by rw [hFib2_V t ht])
    have hSum2_E : (∑ b ∈ S₂, ((E_glob.filter (fun c => ψ_E c = b)).card : ℤ)) =
        ∑ t ∈ T_ab, (((E_t t).filter (fun c => ψ_E c = η t)).card : ℤ) := by
      dsimp [S₂]; rw [Finset.sum_image hInj_η]
      exact Finset.sum_congr rfl (fun t ht => by rw [hFib2_E t ht])
    rw [hSum0_V, hSum0_E, hSum1_eq, hSum2_V, hSum2_E]
    have hZeroSum : ∑ t ∈ T_ab,
        ((((V_t t).filter (fun u => ψ_V u = η t)).card : ℤ) -
         (((E_t t).filter (fun c => ψ_E c = η t)).card : ℤ) + (len_t t : ℤ)) = 0 := by
      rw [Finset.sum_congr rfl (fun t ht => (hLoc t ht).2.2.2.2.2), Finset.sum_const_zero]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hZeroSum
    linarith

  suffices hAbstractMain : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (K' : ZHLoopMan3 N_base)
      (V : ZHLoopMan3 N_base)
      (X₀ : Finset (Fin K'.n))
      (VF : Finset (Finset (Fin K'.n)))
      (vSupp : Fin V.n → Finset (Fin K'.n))
      (mk : Finset (Fin K'.n) → Fin V.n)
      (orient : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
        (Fin V.n × Fin V.n × Fin V.n × Fin V.n) →
        (Fin V.n × Fin V.n × Fin V.n × Fin V.n)),
      IsValidZHLoopMan3 M_carr M_bdry K' →
      (∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s) →
      (∀ {x : Fin K'.n}, x ∈ X₀ → ({x} : Finset (Fin K'.n)) ∈ VF) →
      (∀ {x y : Fin K'.n} {t},
        x ∈ X₀ → y ∉ X₀ → t ∈ K'.tets → x ∈ tetFinset t → y ∈ tetFinset t →
        ({x, y} : Finset (Fin K'.n)) ∈ VF) →
      (∀ u : Fin V.n,
        (∃ a ∈ X₀, vSupp u = {a} ∧ u = mk {a}) ∨
        (∃ a b : Fin K'.n, a ∈ X₀ ∧ b ∉ X₀ ∧
          (∃ t₀ ∈ K'.tets, a ∈ tetFinset t₀ ∧ b ∈ tetFinset t₀) ∧
          vSupp u = {a, b} ∧ u = mk {a, b})) →
      (∀ t q, tetFinset (orient t q) = tetFinset q) →
      (V.tets = K'.tets.flatMap (fun t =>
        let raw :=
          match
              (List.finRange K'.n).filter (fun w => decide (w ∈ tetFinset t ∧ w ∈ X₀)),
              (List.finRange K'.n).filter (fun w => decide (w ∈ tetFinset t ∧ w ∉ X₀)) with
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
        raw.map (orient t))) →
      ∀ v : Fin V.n,
      let lkTris := (V.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v});
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f);
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f);
      IsSimpleGraphConn lkVerts lkTris ∧
      ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) →
        (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1) ∧
      ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) →
        (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 2) by
    intro N_base M_carr M_bdry m K' f' hValid V v
    have hSupp_mk₀ : ∀ {s : Finset (Fin K'.n)},
        s ∈ zhTruncVertFinset m K' f' → zhTruncVertSupp m K' f' (zhTruncMkVert m K' f' s) = s := by
      intro s hs; dsimp [zhTruncMkVert, zhTruncVertSupp]; rw [dif_pos hs, Equiv.symm_apply_apply]
    have hSupp_inj₀ : Function.Injective (zhTruncVertSupp m K' f') :=
      Subtype.val_injective.comp (zhTruncVertEquiv m K' f').symm.injective
    refine hAbstractMain N_base M_carr M_bdry K' V
      (zhTruncX0 m K' f')
      (zhTruncVertFinset m K' f')
      (zhTruncVertSupp m K' f')
      (zhTruncMkVert m K' f')
      (zhTruncOrientByTet m K' f')
      hValid
      hSupp_mk₀
      (fun hx => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      (fun hx hy ht hxt hyt => Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(_, _), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩,
           decide_eq_true ⟨_, ht, hxt, hyt⟩⟩, rfl⟩))
      ?_ ?_ rfl v
    · intro u
      have hmem : zhTruncVertSupp m K' f' u ∈ zhTruncVertFinset m K' f' :=
        ((zhTruncVertEquiv m K' f').symm u).2
      have hu_eq : zhTruncMkVert m K' f' (zhTruncVertSupp m K' f' u) = u :=
        hSupp_inj₀ (by rw [hSupp_mk₀ hmem])
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, ha, ha_eq⟩
        exact Or.inl ⟨a, ha, ha_eq.symm, by rw [← hu_eq, ha_eq]⟩
      · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hp, hab_eq⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and, decide_eq_true_eq] at hp
        exact Or.inr ⟨a, b, hp.1.1, hp.1.2, hp.2, hab_eq.symm, by rw [← hu_eq, hab_eq]⟩
    · intro t q
      dsimp only [zhTruncOrientByTet]
      split_ifs
      · rfl
      · ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

  intro N_base M_carr M_bdry K' V X₀ VF vSupp mk orient hValid
    hSupp_mk hSing_VF hCross_VF hVertCases_fn hOrient_finset hVtets
    v lkTris lkEdgesSet lkVerts
  obtain ⟨_, hTetsMapNodup, hTetCard4, _, _, _, _, _, hVertLkK, _, _, _⟩ := hValid
  have hTetsNodup : K'.tets.Nodup := List.Nodup.of_map tetFinset hTetsMapNodup
  have hTetFinsetInj : ∀ {t₁}, t₁ ∈ K'.tets → ∀ {t₂}, t₂ ∈ K'.tets →
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun ht₁ _ ht₂ hEq => (List.nodup_map_iff_inj_on hTetsNodup).mp hTetsMapNodup _ ht₁ _ ht₂ hEq
  have hMk_inj : ∀ {s₁ s₂ : Finset (Fin K'.n)}, s₁ ∈ VF → s₂ ∈ VF → mk s₁ = mk s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ h; rw [← hSupp_mk hs₁, ← hSupp_mk hs₂, h]
  have hVertCases := hVertCases_fn v

  let partA : Finset (Fin K'.n) → List (Fin K'.n) := fun S =>
    (List.finRange K'.n).filter (fun w => decide (w ∈ S ∧ w ∈ X₀))
  let partB : Finset (Fin K'.n) → List (Fin K'.n) := fun S =>
    (List.finRange K'.n).filter (fun w => decide (w ∈ S ∧ w ∉ X₀))
  let rawEmit : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
      List (Fin V.n × Fin V.n × Fin V.n × Fin V.n) := fun t =>
    match partA (tetFinset t), partB (tetFinset t) with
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
  let emit : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
      List (Fin V.n × Fin V.n × Fin V.n × Fin V.n) := fun t =>
    (rawEmit t).map (orient t)
  have hVtets_emit : V.tets = K'.tets.flatMap emit := hVtets

  
  have hPartA_mem : ∀ S w, w ∈ partA S ↔ w ∈ S ∧ w ∈ X₀ := by
    intro S w; simp [partA, List.mem_finRange]
  have hPartB_mem : ∀ S w, w ∈ partB S ↔ w ∈ S ∧ w ∉ X₀ := by
    intro S w; simp [partB, List.mem_finRange]
  have hPartA_pw : ∀ S, (partA S).Pairwise (· < ·) :=
    fun _ => hPairwiseFilter _ (List.sortedLT_finRange K'.n).pairwise
  have hPartB_pw : ∀ S, (partB S).Pairwise (· < ·) :=
    fun _ => hPairwiseFilter _ (List.sortedLT_finRange K'.n).pairwise
  have hPart_len : ∀ S, (partA S).length + (partB S).length = S.card := by
    intro S
    have hndA : (partA S).Nodup := List.Nodup.filter _ (List.sortedLT_finRange K'.n).nodup
    have hndB : (partB S).Nodup := List.Nodup.filter _ (List.sortedLT_finRange K'.n).nodup
    have htoA : (partA S).toFinset = S ∩ X₀ := by ext w; simp [hPartA_mem]
    have htoB : (partB S).toFinset = S \ X₀ := by ext w; simp [hPartB_mem]
    rw [← List.toFinset_card_of_nodup hndA, ← List.toFinset_card_of_nodup hndB, htoA, htoB]
    exact Finset.card_inter_add_card_sdiff S X₀

  have hRawSupp_sub : ∀ {t}, t ∈ K'.tets → ∀ q ∈ rawEmit t, ∀ u ∈ tetFinset q, vSupp u ⊆ tetFinset t := by
    intro t ht q hq u hu
    dsimp only [rawEmit] at hq
    split at hq
    · rename_i a₀ a₁ a₂ a₃ hLA hLB
      rw [List.mem_singleton] at hq; subst hq
      have hmemA : ∀ x ∈ [a₀, a₁, a₂, a₃], x ∈ tetFinset t ∧ x ∈ X₀ :=
        fun x hx => (hPartA_mem _ x).mp (hLA ▸ hx)
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · obtain ⟨h1, h2⟩ := hmemA a₀ (by simp); rw [hSupp_mk (hSing_VF h2)]; exact Finset.singleton_subset_iff.mpr h1
      · obtain ⟨h1, h2⟩ := hmemA a₁ (by simp); rw [hSupp_mk (hSing_VF h2)]; exact Finset.singleton_subset_iff.mpr h1
      · obtain ⟨h1, h2⟩ := hmemA a₂ (by simp); rw [hSupp_mk (hSing_VF h2)]; exact Finset.singleton_subset_iff.mpr h1
      · obtain ⟨h1, h2⟩ := hmemA a₃ (by simp); rw [hSupp_mk (hSing_VF h2)]; exact Finset.singleton_subset_iff.mpr h1
    · rename_i a₀ b₀ b₁ b₂ hLA hLB
      rw [List.mem_singleton] at hq; subst hq
      obtain ⟨ha0_t, ha0_X⟩ := (hPartA_mem _ a₀).mp (by rw [hLA]; simp)
      have hmemB : ∀ y ∈ [b₀, b₁, b₂], y ∈ tetFinset t ∧ y ∉ X₀ :=
        fun y hy => (hPartB_mem _ y).mp (hLB ▸ hy)
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hSupp_mk (hSing_VF ha0_X)]; exact Finset.singleton_subset_iff.mpr ha0_t
      · obtain ⟨hb, hnX⟩ := hmemB b₀ (by simp)
        rw [hSupp_mk (hCross_VF ha0_X hnX ht ha0_t hb)]
        exact Finset.insert_subset_iff.mpr ⟨ha0_t, Finset.singleton_subset_iff.mpr hb⟩
      · obtain ⟨hb, hnX⟩ := hmemB b₁ (by simp)
        rw [hSupp_mk (hCross_VF ha0_X hnX ht ha0_t hb)]
        exact Finset.insert_subset_iff.mpr ⟨ha0_t, Finset.singleton_subset_iff.mpr hb⟩
      · obtain ⟨hb, hnX⟩ := hmemB b₂ (by simp)
        rw [hSupp_mk (hCross_VF ha0_X hnX ht ha0_t hb)]
        exact Finset.insert_subset_iff.mpr ⟨ha0_t, Finset.singleton_subset_iff.mpr hb⟩
    · rename_i a₀ a₁ a₂ b₀ hLA hLB
      obtain ⟨hb0_t, hb0_nX⟩ := (hPartB_mem _ b₀).mp (by rw [hLB]; simp)
      have hmemA : ∀ x ∈ [a₀, a₁, a₂], x ∈ tetFinset t ∧ x ∈ X₀ :=
        fun x hx => (hPartA_mem _ x).mp (hLA ▸ hx)
      obtain ⟨ha0_t, ha0_X⟩ := hmemA a₀ (by simp)
      obtain ⟨ha1_t, ha1_X⟩ := hmemA a₁ (by simp)
      obtain ⟨ha2_t, ha2_X⟩ := hmemA a₂ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu;
         rcases hu with rfl | rfl | rfl | rfl)
      · rw [hSupp_mk (hSing_VF ha0_X)]; exact Finset.singleton_subset_iff.mpr ha0_t
      · rw [hSupp_mk (hSing_VF ha1_X)]; exact Finset.singleton_subset_iff.mpr ha1_t
      · rw [hSupp_mk (hSing_VF ha2_X)]; exact Finset.singleton_subset_iff.mpr ha2_t
      · rw [hSupp_mk (hCross_VF ha2_X hb0_nX ht ha2_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha2_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hSing_VF ha0_X)]; exact Finset.singleton_subset_iff.mpr ha0_t
      · rw [hSupp_mk (hSing_VF ha1_X)]; exact Finset.singleton_subset_iff.mpr ha1_t
      · rw [hSupp_mk (hCross_VF ha1_X hb0_nX ht ha1_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha1_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hCross_VF ha2_X hb0_nX ht ha2_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha2_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hSing_VF ha0_X)]; exact Finset.singleton_subset_iff.mpr ha0_t
      · rw [hSupp_mk (hCross_VF ha0_X hb0_nX ht ha0_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha0_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hCross_VF ha1_X hb0_nX ht ha1_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha1_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hCross_VF ha2_X hb0_nX ht ha2_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha2_t, Finset.singleton_subset_iff.mpr hb0_t⟩
    · rename_i a₀ a₁ b₀ b₁ hLA hLB
      have hmemA : ∀ x ∈ [a₀, a₁], x ∈ tetFinset t ∧ x ∈ X₀ :=
        fun x hx => (hPartA_mem _ x).mp (hLA ▸ hx)
      have hmemB : ∀ y ∈ [b₀, b₁], y ∈ tetFinset t ∧ y ∉ X₀ :=
        fun y hy => (hPartB_mem _ y).mp (hLB ▸ hy)
      obtain ⟨ha0_t, ha0_X⟩ := hmemA a₀ (by simp)
      obtain ⟨ha1_t, ha1_X⟩ := hmemA a₁ (by simp)
      obtain ⟨hb0_t, hb0_nX⟩ := hmemB b₀ (by simp)
      obtain ⟨hb1_t, hb1_nX⟩ := hmemB b₁ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        (simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu;
         rcases hu with rfl | rfl | rfl | rfl)
      · rw [hSupp_mk (hSing_VF ha0_X)]; exact Finset.singleton_subset_iff.mpr ha0_t
      · rw [hSupp_mk (hCross_VF ha0_X hb0_nX ht ha0_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha0_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hCross_VF ha0_X hb1_nX ht ha0_t hb1_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha0_t, Finset.singleton_subset_iff.mpr hb1_t⟩
      · rw [hSupp_mk (hCross_VF ha1_X hb1_nX ht ha1_t hb1_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha1_t, Finset.singleton_subset_iff.mpr hb1_t⟩
      · rw [hSupp_mk (hSing_VF ha0_X)]; exact Finset.singleton_subset_iff.mpr ha0_t
      · rw [hSupp_mk (hCross_VF ha0_X hb0_nX ht ha0_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha0_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hCross_VF ha1_X hb0_nX ht ha1_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha1_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hCross_VF ha1_X hb1_nX ht ha1_t hb1_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha1_t, Finset.singleton_subset_iff.mpr hb1_t⟩
      · rw [hSupp_mk (hSing_VF ha0_X)]; exact Finset.singleton_subset_iff.mpr ha0_t
      · rw [hSupp_mk (hSing_VF ha1_X)]; exact Finset.singleton_subset_iff.mpr ha1_t
      · rw [hSupp_mk (hCross_VF ha1_X hb0_nX ht ha1_t hb0_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha1_t, Finset.singleton_subset_iff.mpr hb0_t⟩
      · rw [hSupp_mk (hCross_VF ha1_X hb1_nX ht ha1_t hb1_t)]
        exact Finset.insert_subset_iff.mpr ⟨ha1_t, Finset.singleton_subset_iff.mpr hb1_t⟩
    · exact False.elim (List.not_mem_nil hq)

  have hEmitLk_raw : ∀ t,
      ((emit t).filter (fun q => decide (v ∈ tetFinset q))).map
        (fun q => tetFinset q \ {v}) =
      ((rawEmit t).filter (fun q => decide (v ∈ tetFinset q))).map
        (fun q => tetFinset q \ {v}) := by
    intro t
    dsimp only [emit]
    rw [List.filter_map, List.map_map]
    have hcomp1 : ((fun q => decide (v ∈ tetFinset q)) ∘ orient t) =
        fun q => decide (v ∈ tetFinset q) := by
      funext q; simp [Function.comp_apply, hOrient_finset]
    have hcomp2 : ((fun q => tetFinset q \ {v}) ∘ orient t) =
        fun q => tetFinset q \ {v} := by
      funext q; simp [Function.comp_apply, hOrient_finset]
    rw [hcomp1, hcomp2]

  
  rcases hVertCases with ⟨a, ha_X₀, hv_supp, hv_mk⟩ | ⟨a, b, ha_X₀, hb_nX₀, ⟨t₀, ht₀_mem, ha_t₀, hb_t₀⟩, hv_supp, hv_mk⟩
  · 
    
    
    clear hTpl1 hTpl2 hTpl3 hTpl4 hTpl5 hConeEulerAbstract hFourBuckets
    let lkTris₀ := (K'.tets.filter (fun t => decide (a ∈ tetFinset t))).map (fun t => tetFinset t \ {a})
    let lkEdgesSet₀ := (Finset.univ : Finset (Finset (Fin K'.n))).filter
      (fun s => s.card = 2 ∧ ∃ f ∈ lkTris₀, s ⊆ f)
    let lkVerts₀ := Finset.univ.filter (fun w => ∃ f ∈ lkTris₀, w ∈ f)
    obtain ⟨hConn₀, hChiBdry₀, hChiInt₀⟩ := hVertLkK a

    let singEmit : Finset (Fin K'.n) → List (Finset (Fin V.n)) := fun τ =>
      match partA τ, partB τ with
      | [x₀, x₁, x₂], [] => [{mk {x₀}, mk {x₁}, mk {x₂}}]
      | [], [b₀, b₁, b₂] => [{mk {a, b₀}, mk {a, b₁}, mk {a, b₂}}]
      | [x], [b₀, b₁] =>
          if x < a then
            [{mk {x}, mk {a, b₀}, mk {a, b₁}}]
          else
            [{mk {a, b₀}, mk {a, b₁}, mk {x, b₁}},
             {mk {a, b₀}, mk {x, b₀}, mk {x, b₁}},
             {mk {x}, mk {x, b₀}, mk {x, b₁}}]
      | [x₀, x₁], [b₀] =>
          if x₁ < a then
            [{mk {x₀}, mk {x₁}, mk {a, b₀}}]
          else if x₀ < a then
            [{mk {x₀}, mk {x₁}, mk {x₁, b₀}},
             {mk {x₀}, mk {a, b₀}, mk {x₁, b₀}}]
          else
            [{mk {x₀}, mk {x₁}, mk {x₁, b₀}},
             {mk {x₀}, mk {x₀, b₀}, mk {x₁, b₀}},
             {mk {a, b₀}, mk {x₀, b₀}, mk {x₁, b₀}}]
      | _, _ => []

    
    have hSingNe : ∀ {x : Fin K'.n}, x ∈ X₀ → x ≠ a → mk {x} ≠ v := by
      intro x hx hne heq
      rw [hv_mk] at heq
      exact hne (Finset.singleton_injective (hMk_inj (hSing_VF hx) (hSing_VF ha_X₀) heq))
    have hCrossNeV : ∀ {x y : Fin K'.n} {t},
        x ∈ X₀ → y ∉ X₀ → t ∈ K'.tets → x ∈ tetFinset t → y ∈ tetFinset t →
        mk {x, y} ≠ v := by
      intro x y t hx hy ht hxt hyt heq
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      have hc := congrArg Finset.card
        ((hSupp_mk (hCross_VF hx hy ht hxt hyt)).symm.trans (congrArg vSupp heq |>.trans hv_supp))
      rw [Finset.card_pair hxy, Finset.card_singleton] at hc; omega

    have hLkTris_eq_flatMap : lkTris = lkTris₀.flatMap singEmit := by
      dsimp only [lkTris, lkTris₀]
      rw [hVtets_emit, hFilterFlatMap, hMapFlatMap, hFilterMapFlatMap]
      refine List.flatMap_congr (fun t ht => ?_)
      rw [hEmitLk_raw t]
      by_cases ha_in : a ∈ tetFinset t
      · rw [if_pos (decide_eq_true ha_in)]
        set τ := tetFinset t \ {a}
        have hτ_ins : insert a τ = tetFinset t := Finset.insert_sdiff_self_of_mem ha_in
        have ha_not_τ : a ∉ τ := Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self a)
        have hτ_card : τ.card = 3 := by
          have hc := Finset.card_insert_of_notMem ha_not_τ
          rw [hτ_ins, hTetCard4 t ht] at hc; omega
        have hLB_eq : partB (tetFinset t) = partB τ := by
          refine List.filter_congr (fun w _ => ?_)
          simp only [decide_eq_decide]
          exact ⟨fun ⟨hw, hnX⟩ => ⟨Finset.mem_sdiff.mpr ⟨hw, Finset.notMem_singleton.mpr (fun h => hnX (h ▸ ha_X₀))⟩, hnX⟩,
                 fun ⟨hw, hnX⟩ => ⟨(Finset.mem_sdiff.mp hw).1, hnX⟩⟩
        have hLA_iff : ∀ w, w ∈ partA (tetFinset t) ↔ w = a ∨ w ∈ partA τ := by
          intro w
          rw [hPartA_mem, hPartA_mem, ← hτ_ins, Finset.mem_insert]
          constructor
          · exact fun ⟨h1, h2⟩ => h1.imp_right (fun h => ⟨h, h2⟩)
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inl rfl, ha_X₀⟩
            · exact ⟨Or.inr h1, h2⟩
        have hlen3 : (partA τ).length + (partB τ).length = 3 := by rw [hPart_len, hτ_card]
        match hA : partA τ, hB : partB τ with
        | [x₀, x₁, x₂], [] =>
          dsimp only [singEmit]; rw [hA, hB]; dsimp only
          have hpwA := hA ▸ hPartA_pw τ
          rcases List.pairwise_cons.mp hpwA with ⟨hx0_lt, hpw1⟩
          rcases List.pairwise_cons.mp hpw1 with ⟨hx1_lt, _⟩
          have hx01 : x₀ < x₁ := hx0_lt x₁ (by simp)
          have hx12 : x₁ < x₂ := hx1_lt x₂ (by simp)
          have hx02 : x₀ < x₂ := lt_trans hx01 hx12
          have hx0_ne : x₀ ≠ a := fun h => ha_not_τ (h ▸ ((hPartA_mem τ x₀).mp (by rw [hA]; simp)).1)
          have hx1_ne : x₁ ≠ a := fun h => ha_not_τ (h ▸ ((hPartA_mem τ x₁).mp (by rw [hA]; simp)).1)
          have hx2_ne : x₂ ≠ a := fun h => ha_not_τ (h ▸ ((hPartA_mem τ x₂).mp (by rw [hA]; simp)).1)
          have hu0_ne : mk {x₀} ≠ v := hSingNe ((hPartA_mem τ x₀).mp (by rw [hA]; simp)).2 hx0_ne
          have hu1_ne : mk {x₁} ≠ v := hSingNe ((hPartA_mem τ x₁).mp (by rw [hA]; simp)).2 hx1_ne
          have hu2_ne : mk {x₂} ≠ v := hSingNe ((hPartA_mem τ x₂).mp (by rw [hA]; simp)).2 hx2_ne
          by_cases hc0 : a < x₀
          · have hLA_t : partA (tetFinset t) = [a, x₀, x₁, x₂] := by
              refine hSortedEq (hPartA_pw _) ?_ (fun w => by rw [hLA_iff, hA]; simp)
              simp [List.pairwise_cons, hc0, lt_trans hc0 hx01, lt_trans hc0 hx02, hx01, hx02, hx12]
            dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only; rw [← hv_mk]
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq]; simp [tetFinset])]
            simp [hTetSdiff0 hu0_ne hu1_ne hu2_ne]
          · have hx0_lt_a : x₀ < a := lt_of_le_of_ne (not_lt.mp hc0) hx0_ne
            by_cases hc1 : a < x₁
            · have hLA_t : partA (tetFinset t) = [x₀, a, x₁, x₂] := by
                refine hSortedEq (hPartA_pw _) ?_ (fun w => by
                  rw [hLA_iff, hA]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
                simp [List.pairwise_cons, hx0_lt_a, hx01, hx02, hc1, lt_trans hc1 hx12, hx12]
              dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only; rw [← hv_mk]
              rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq]; simp [tetFinset])]
              simp [hTetSdiff1 hu0_ne hu1_ne hu2_ne]
            · have hx1_lt_a : x₁ < a := lt_of_le_of_ne (not_lt.mp hc1) hx1_ne
              by_cases hc2 : a < x₂
              · have hLA_t : partA (tetFinset t) = [x₀, x₁, a, x₂] := by
                  refine hSortedEq (hPartA_pw _) ?_ (fun w => by
                    rw [hLA_iff, hA]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
                  simp [List.pairwise_cons, hx01, hx0_lt_a, hx02, hx1_lt_a, hx12, hc2]
                dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only; rw [← hv_mk]
                rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq]; simp [tetFinset])]
                simp [hTetSdiff2 hu0_ne hu1_ne hu2_ne]
              · have hx2_lt_a : x₂ < a := lt_of_le_of_ne (not_lt.mp hc2) hx2_ne
                have hLA_t : partA (tetFinset t) = [x₀, x₁, x₂, a] := by
                  refine hSortedEq (hPartA_pw _) ?_ (fun w => by
                    rw [hLA_iff, hA]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
                  simp [List.pairwise_cons, hx01, hx02, hx0_lt_a, hx12, hx1_lt_a, hx2_lt_a]
                dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only; rw [← hv_mk]
                rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq]; simp [tetFinset])]
                simp [hTetSdiff3 hu0_ne hu1_ne hu2_ne]
        | [], [b₀, b₁, b₂] =>
          dsimp only [singEmit]; rw [hA, hB]; dsimp only
          have hLA_t : partA (tetFinset t) = [a] :=
            hSortedEq (hPartA_pw _) (List.pairwise_singleton _ _) (fun w => by rw [hLA_iff, hA]; simp)
          obtain ⟨hb0_τ, hb0_nX⟩ := (hPartB_mem τ b₀).mp (by rw [hB]; simp)
          obtain ⟨hb1_τ, hb1_nX⟩ := (hPartB_mem τ b₁).mp (by rw [hB]; simp)
          obtain ⟨hb2_τ, hb2_nX⟩ := (hPartB_mem τ b₂).mp (by rw [hB]; simp)
          have hm0_ne := hCrossNeV ha_X₀ hb0_nX ht ha_in (Finset.mem_sdiff.mp hb0_τ).1
          have hm1_ne := hCrossNeV ha_X₀ hb1_nX ht ha_in (Finset.mem_sdiff.mp hb1_τ).1
          have hm2_ne := hCrossNeV ha_X₀ hb2_nX ht ha_in (Finset.mem_sdiff.mp hb2_τ).1
          dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only
          rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
              List.filter_nil, List.map_singleton]
          rw [hv_mk] at hm0_ne hm1_ne hm2_ne ⊢
          rw [hTetSdiff0 hm0_ne hm1_ne hm2_ne]
        | [x], [b₀, b₁] =>
          dsimp only [singEmit]; rw [hA, hB]; dsimp only
          obtain ⟨hx_τ, hx_X⟩ := (hPartA_mem τ x).mp (by rw [hA]; simp)
          obtain ⟨hb0_τ, hb0_nX⟩ := (hPartB_mem τ b₀).mp (by rw [hB]; simp)
          obtain ⟨hb1_τ, hb1_nX⟩ := (hPartB_mem τ b₁).mp (by rw [hB]; simp)
          have hx_t : x ∈ tetFinset t := (Finset.mem_sdiff.mp hx_τ).1
          have hb0_t : b₀ ∈ tetFinset t := (Finset.mem_sdiff.mp hb0_τ).1
          have hb1_t : b₁ ∈ tetFinset t := (Finset.mem_sdiff.mp hb1_τ).1
          have hx_ne : x ≠ a := fun h => ha_not_τ (h ▸ hx_τ)
          have hux_ne : mk {x} ≠ v := hSingNe hx_X hx_ne
          have hma0_ne := hCrossNeV ha_X₀ hb0_nX ht ha_in hb0_t
          have hma1_ne := hCrossNeV ha_X₀ hb1_nX ht ha_in hb1_t
          have hmx0_ne := hCrossNeV hx_X hb0_nX ht hx_t hb0_t
          have hmx1_ne := hCrossNeV hx_X hb1_nX ht hx_t hb1_t
          by_cases hxa : x < a
          · rw [if_pos hxa]
            have hLA_t : partA (tetFinset t) = [x, a] := by
              refine hSortedEq (hPartA_pw _) ?_ (fun w => by rw [hLA_iff, hA]; simp [or_comm])
              simp [List.pairwise_cons, hxa]
            dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only
            rw [List.filter_cons_of_neg (by simp [tetFinset, hux_ne.symm, hmx0_ne.symm, hmx1_ne.symm, hma1_ne.symm]),
                List.filter_cons_of_neg (by simp [tetFinset, hux_ne.symm, hmx0_ne.symm, hma0_ne.symm, hma1_ne.symm]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil, List.map_singleton]
            rw [hv_mk] at hux_ne hma0_ne hma1_ne ⊢
            rw [hTetSdiff1 hux_ne hma0_ne hma1_ne]
          · rw [if_neg hxa]
            have hax : a < x := lt_of_le_of_ne (not_lt.mp hxa) hx_ne.symm
            have hLA_t : partA (tetFinset t) = [a, x] := by
              refine hSortedEq (hPartA_pw _) ?_ (fun w => by rw [hLA_iff, hA]; simp)
              simp [List.pairwise_cons, hax]
            dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil]
            rw [hv_mk] at hux_ne hma0_ne hma1_ne hmx0_ne hmx1_ne ⊢
            simp [hTetSdiff0 hma0_ne hma1_ne hmx1_ne,
                  hTetSdiff0 hma0_ne hmx0_ne hmx1_ne,
                  hTetSdiff0 hux_ne hmx0_ne hmx1_ne]
        | [x₀, x₁], [b₀] =>
          dsimp only [singEmit]; rw [hA, hB]; dsimp only
          have hpwA := hA ▸ hPartA_pw τ
          rcases List.pairwise_cons.mp hpwA with ⟨hx0_lt, _⟩
          have hx01 : x₀ < x₁ := hx0_lt x₁ (by simp)
          obtain ⟨hx0_τ, hx0_X⟩ := (hPartA_mem τ x₀).mp (by rw [hA]; simp)
          obtain ⟨hx1_τ, hx1_X⟩ := (hPartA_mem τ x₁).mp (by rw [hA]; simp)
          obtain ⟨hb0_τ, hb0_nX⟩ := (hPartB_mem τ b₀).mp (by rw [hB]; simp)
          have hx0_t : x₀ ∈ tetFinset t := (Finset.mem_sdiff.mp hx0_τ).1
          have hx1_t : x₁ ∈ tetFinset t := (Finset.mem_sdiff.mp hx1_τ).1
          have hb0_t : b₀ ∈ tetFinset t := (Finset.mem_sdiff.mp hb0_τ).1
          have hx0_ne : x₀ ≠ a := fun h => ha_not_τ (h ▸ hx0_τ)
          have hx1_ne : x₁ ≠ a := fun h => ha_not_τ (h ▸ hx1_τ)
          have hu0_ne : mk {x₀} ≠ v := hSingNe hx0_X hx0_ne
          have hu1_ne : mk {x₁} ≠ v := hSingNe hx1_X hx1_ne
          have hma_ne := hCrossNeV ha_X₀ hb0_nX ht ha_in hb0_t
          have hmx0_ne := hCrossNeV hx0_X hb0_nX ht hx0_t hb0_t
          have hmx1_ne := hCrossNeV hx1_X hb0_nX ht hx1_t hb0_t
          by_cases hx1a : x₁ < a
          · rw [if_pos hx1a]
            have hLA_t : partA (tetFinset t) = [x₀, x₁, a] := by
              refine hSortedEq (hPartA_pw _) ?_ (fun w => by
                rw [hLA_iff, hA]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                constructor <;> (rintro (rfl | rfl | rfl) <;> simp))
              simp [List.pairwise_cons, hx01, lt_trans hx01 hx1a, hx1a]
            dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_neg (by simp [tetFinset, hu0_ne.symm, hu1_ne.symm, hmx1_ne.symm, hma_ne.symm]),
                List.filter_cons_of_neg (by simp [tetFinset, hu0_ne.symm, hmx0_ne.symm, hmx1_ne.symm, hma_ne.symm]),
                List.filter_nil, List.map_singleton]
            rw [hv_mk] at hu0_ne hu1_ne hma_ne ⊢
            rw [hTetSdiff2 hu0_ne hu1_ne hma_ne]
          · rw [if_neg hx1a]
            have hax1 : a < x₁ := lt_of_le_of_ne (not_lt.mp hx1a) hx1_ne.symm
            by_cases hx0a : x₀ < a
            · rw [if_pos hx0a]
              have hLA_t : partA (tetFinset t) = [x₀, a, x₁] := by
                refine hSortedEq (hPartA_pw _) ?_ (fun w => by
                  rw [hLA_iff, hA]; simp only [List.mem_cons, List.not_mem_nil, or_false]
                  constructor <;> (rintro (rfl | rfl | rfl) <;> simp))
                simp [List.pairwise_cons, hx0a, hx01, hax1]
              dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only
              rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                  List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                  List.filter_cons_of_neg (by simp [tetFinset, hu0_ne.symm, hmx0_ne.symm, hma_ne.symm, hmx1_ne.symm]),
                  List.filter_nil]
              rw [hv_mk] at hu0_ne hu1_ne hma_ne hmx1_ne ⊢
              simp [hTetSdiff1 hu0_ne hu1_ne hmx1_ne, hTetSdiff1 hu0_ne hma_ne hmx1_ne]
            · rw [if_neg hx0a]
              have hax0 : a < x₀ := lt_of_le_of_ne (not_lt.mp hx0a) hx0_ne.symm
              have hLA_t : partA (tetFinset t) = [a, x₀, x₁] := by
                refine hSortedEq (hPartA_pw _) ?_ (fun w => by rw [hLA_iff, hA]; simp)
                simp [List.pairwise_cons, hax0, hax1, hx01]
              dsimp only [rawEmit]; rw [hLA_t, hLB_eq, hB]; dsimp only
              rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                  List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                  List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                  List.filter_nil]
              rw [hv_mk] at hu0_ne hu1_ne hma_ne hmx0_ne hmx1_ne ⊢
              simp [hTetSdiff0 hu0_ne hu1_ne hmx1_ne,
                    hTetSdiff0 hu0_ne hmx0_ne hmx1_ne,
                    hTetSdiff0 hma_ne hmx0_ne hmx1_ne]
        | [], [] | [_], [] | [_, _], [] | _ :: _ :: _ :: _ :: _, _ =>
          rw [hA, hB] at hlen3; simp at hlen3; try omega
        | [], [_] | [], [_, _] | _, _ :: _ :: _ :: _ :: _ =>
          rw [hA, hB] at hlen3; simp at hlen3; try omega
        | [_], [_] | [_], [_, _, _] | [_, _], [_, _] | [_, _], [_, _, _] | [_, _, _], _ :: _ =>
          rw [hA, hB] at hlen3; simp at hlen3; try omega
      · rw [if_neg (by simpa using ha_in)]
        have hEmpty : (rawEmit t).filter (fun q => decide (v ∈ tetFinset q)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq hv_in
          rw [decide_eq_true_eq] at hv_in
          have hsub := hRawSupp_sub ht q hq v hv_in
          rw [hv_supp, Finset.singleton_subset_iff] at hsub
          exact ha_in hsub
        rw [hEmpty, List.map_nil]

    
    let Φ_a : Fin K'.n → Fin V.n := fun w =>
      if w ∈ X₀ then mk {w} else mk {a, w}
    let ψ1 : Fin V.n → Finset (Fin K'.n) := fun u => vSupp u \ {a}
    let subB : Finset (Fin K'.n) → Bool := fun e =>
      decide ((e ∩ X₀).card = 1 ∧ (e \ X₀).card = 1 ∧ ∀ x ∈ e ∩ X₀, a < x)
    let edgeFibL : Finset (Fin K'.n) → Finset (Finset (Fin V.n)) := fun e =>
      if subB e then (e.image Φ_a).image (fun u => ({u, mk e} : Finset _)) else {e.image Φ_a}
    let chordsOf : Finset (Fin K'.n) → Finset (Finset (Fin V.n)) := fun τ =>
      (Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun c => c.card = 2 ∧ (∃ σ ∈ singEmit τ, c ⊆ σ) ∧ c.biUnion ψ1 = τ)

    have hψ1_Φ : ∀ {w : Fin K'.n}, w ∈ lkVerts₀ → ψ1 (Φ_a w) = {w} := by
      intro w hw
      simp only [lkVerts₀, lkTris₀, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
      obtain ⟨_, ⟨t, ⟨ht, ha_t⟩, rfl⟩, hw_sdiff⟩ := hw
      obtain ⟨hw_t, hwa⟩ := Finset.mem_sdiff.mp hw_sdiff
      have hw_ne_a : w ≠ a := Finset.notMem_singleton.mp hwa
      dsimp only [Φ_a, ψ1]
      by_cases hwX : w ∈ X₀
      · rw [if_pos hwX, hSupp_mk (hSing_VF hwX)]
        ext z; simp; rintro rfl; exact hw_ne_a
      · rw [if_neg hwX, hSupp_mk (hCross_VF ha_X₀ hwX ht ha_t hw_t)]
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hne⟩; exact False.elim (hne rfl); rfl
        · rintro rfl; exact ⟨Or.inr rfl, hw_ne_a⟩

    have hSubEdge_VF : ∀ {e : Finset (Fin K'.n)} {τ},
        τ ∈ lkTris₀ → e ⊆ τ → subB e = true → e ∈ VF ∧ ψ1 (mk e) = e := by
      intro e τ hτ he_sub hsub
      simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ
      obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hτ
      have ha_not_e : a ∉ e := fun hae =>
        (Finset.mem_sdiff.mp (he_sub hae)).2 (Finset.mem_singleton_self a)
      dsimp only [subB] at hsub
      rw [decide_eq_true_eq] at hsub
      obtain ⟨hc_in, hc_out, _⟩ := hsub
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc_in
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc_out
      have hx_mem : x ∈ e ∩ X₀ := hx ▸ Finset.mem_singleton_self x
      have hy_mem : y ∈ e \ X₀ := hy ▸ Finset.mem_singleton_self y
      obtain ⟨hxe, hxX⟩ := Finset.mem_inter.mp hx_mem
      obtain ⟨hye, hynX⟩ := Finset.mem_sdiff.mp hy_mem
      have he_eq : e = {x, y} := by
        ext z
        by_cases hz : z ∈ X₀
        · have h1 := Finset.ext_iff.mp hx z
          simp only [Finset.mem_inter, Finset.mem_singleton, hz, and_true] at h1
          simp only [Finset.mem_insert, Finset.mem_singleton, h1]
          constructor
          · rintro rfl; exact Or.inl rfl
          · rintro (rfl | rfl)
            · rfl
            · exact False.elim (hynX hz)
        · have h2 := Finset.ext_iff.mp hy z
          simp only [Finset.mem_sdiff, Finset.mem_singleton, hz, not_false_eq_true, and_true] at h2
          simp only [Finset.mem_insert, Finset.mem_singleton, h2]
          constructor
          · rintro rfl; exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact False.elim (hz hxX)
            · rfl
      have heVF : e ∈ VF := by
        rw [he_eq]
        exact hCross_VF hxX hynX ht (Finset.mem_sdiff.mp (he_sub hxe)).1
          (Finset.mem_sdiff.mp (he_sub hye)).1
      refine ⟨heVF, ?_⟩
      dsimp only [ψ1]; rw [hSupp_mk heVF]
      exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr ha_not_e)

    have hSingTauSpec : ∀ τ ∈ lkTris₀,
        (∃ h_hub, ∀ σ ∈ singEmit τ, h_hub ∈ σ) ∧
        (∀ σ ∈ singEmit τ, ∀ u ∈ σ, ψ1 u ⊆ τ ∧
          ((∃ w ∈ τ, u = Φ_a w) ∨ (∃ e : Finset (Fin K'.n), e.card = 2 ∧ e ⊆ τ ∧ subB e = true ∧ u = mk e))) ∧
        ((∀ w ∈ τ, ∃ σ ∈ singEmit τ, Φ_a w ∈ σ) ∧
         (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ τ → subB e = true → ∃ σ ∈ singEmit τ, mk e ∈ σ)) ∧
        (∀ σ ∈ singEmit τ, ∀ c : Finset (Fin V.n), c.card = 2 → c ⊆ σ →
          ((∃ e : Finset (Fin K'.n), e.card = 2 ∧ e ⊆ τ ∧ c ∈ edgeFibL e) ∨
           (c.biUnion ψ1 = τ ∧ ((singEmit τ).filter (fun σ' => decide (c ⊆ σ'))).length = 2))) ∧
        (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ τ → ∀ c ∈ edgeFibL e,
          ((singEmit τ).filter (fun σ' => decide (c ⊆ σ'))).length = 1) ∧
        (singEmit τ).length = 1 + (chordsOf τ).card := by
      intro τ hτ
      have hτ_card : τ.card = 3 := by
        simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ
        obtain ⟨t, ⟨ht, ha_t⟩, rfl⟩ := hτ
        have hc := Finset.card_insert_of_notMem
          (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self a) : a ∉ tetFinset t \ {a})
        rw [Finset.insert_sdiff_self_of_mem ha_t, hTetCard4 t ht] at hc; omega
      have hlen3 : (partA τ).length + (partB τ).length = 3 := by rw [hPart_len, hτ_card]
      have hw_lk : ∀ w ∈ τ, w ∈ lkVerts₀ := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, τ, hτ, hw⟩
      have hτ_eq_parts : ∀ w, w ∈ τ ↔ w ∈ partA τ ∨ w ∈ partB τ := by
        intro w; rw [hPartA_mem, hPartB_mem]; by_cases h : w ∈ X₀ <;> simp [h]
      match hA : partA τ, hB : partB τ with
      | [x₀, x₁, x₂], [] =>
        have hpw := hA ▸ hPartA_pw τ
        rcases List.pairwise_cons.mp hpw with ⟨h0, hpw1⟩
        rcases List.pairwise_cons.mp hpw1 with ⟨h1, _⟩
        have hx01 : x₀ ≠ x₁ := ne_of_lt (h0 x₁ (by simp))
        have hx02 : x₀ ≠ x₂ := ne_of_lt (h0 x₂ (by simp))
        have hx12 : x₁ ≠ x₂ := ne_of_lt (h1 x₂ (by simp))
        obtain ⟨hx0_τ, hx0_X⟩ := (hPartA_mem τ x₀).mp (hA ▸ by simp)
        obtain ⟨hx1_τ, hx1_X⟩ := (hPartA_mem τ x₁).mp (hA ▸ by simp)
        obtain ⟨hx2_τ, hx2_X⟩ := (hPartA_mem τ x₂).mp (hA ▸ by simp)
        have hτ_set : τ = {x₀, x₁, x₂} := by ext w; rw [hτ_eq_parts, hA, hB]; simp
        have hsub_all_in : ∀ p q : Fin K'.n, p ∈ X₀ → q ∈ X₀ → subB {p, q} = false := by
          intro p q hp hq; dsimp [subB]; rw [decide_eq_false_iff_not]; rintro ⟨_, hc, _⟩
          have hempty : ({p, q} : Finset _) \ X₀ = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          rw [hempty, Finset.card_empty] at hc; omega
        have hEmitEq : singEmit τ = [{Φ_a x₀, Φ_a x₁, Φ_a x₂}] := by
          dsimp [singEmit, Φ_a]; rw [hA, hB]; dsimp only; rw [if_pos hx0_X, if_pos hx1_X, if_pos hx2_X]
        have hF := hFan0 Φ_a mk ψ1 subB x₀ x₁ x₂ hx01 hx02 hx12
          (hψ1_Φ (hw_lk x₀ hx0_τ)) (hψ1_Φ (hw_lk x₁ hx1_τ)) (hψ1_Φ (hw_lk x₂ hx2_τ))
          (hsub_all_in x₀ x₁ hx0_X hx1_X) (hsub_all_in x₀ x₂ hx0_X hx2_X) (hsub_all_in x₁ x₂ hx1_X hx2_X)
        dsimp only at hF
        simpa only [← hτ_set, ← hEmitEq] using hF
      | [], [b₀, b₁, b₂] =>
        have hpw := hB ▸ hPartB_pw τ
        rcases List.pairwise_cons.mp hpw with ⟨h0, hpw1⟩
        rcases List.pairwise_cons.mp hpw1 with ⟨h1, _⟩
        have hb01 : b₀ ≠ b₁ := ne_of_lt (h0 b₁ (by simp))
        have hb02 : b₀ ≠ b₂ := ne_of_lt (h0 b₂ (by simp))
        have hb12 : b₁ ≠ b₂ := ne_of_lt (h1 b₂ (by simp))
        obtain ⟨hb0_τ, hb0_nX⟩ := (hPartB_mem τ b₀).mp (by rw [hB]; simp)
        obtain ⟨hb1_τ, hb1_nX⟩ := (hPartB_mem τ b₁).mp (by rw [hB]; simp)
        obtain ⟨hb2_τ, hb2_nX⟩ := (hPartB_mem τ b₂).mp (by rw [hB]; simp)
        have hτ_set : τ = {b₀, b₁, b₂} := by ext w; rw [hτ_eq_parts, hA, hB]; simp
        have hsub_all_out : ∀ p q : Fin K'.n, p ∉ X₀ → q ∉ X₀ → subB {p, q} = false := by
          intro p q hp hq; dsimp [subB]; rw [decide_eq_false_iff_not]; rintro ⟨hc, _, _⟩
          have hempty : ({p, q} : Finset _) ∩ X₀ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz; obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl <;> [exact hp hz2; exact hq hz2]
          rw [hempty, Finset.card_empty] at hc; omega
        have hEmitEq : singEmit τ = [{Φ_a b₀, Φ_a b₁, Φ_a b₂}] := by
          dsimp [singEmit, Φ_a]; rw [hA, hB]; dsimp only; rw [if_neg hb0_nX, if_neg hb1_nX, if_neg hb2_nX]
        have hF := hFan0 Φ_a mk ψ1 subB b₀ b₁ b₂ hb01 hb02 hb12
          (hψ1_Φ (hw_lk b₀ hb0_τ)) (hψ1_Φ (hw_lk b₁ hb1_τ)) (hψ1_Φ (hw_lk b₂ hb2_τ))
          (hsub_all_out b₀ b₁ hb0_nX hb1_nX) (hsub_all_out b₀ b₂ hb0_nX hb2_nX) (hsub_all_out b₁ b₂ hb1_nX hb2_nX)
        dsimp only at hF
        simpa only [← hτ_set, ← hEmitEq] using hF
      | [x], [b₀, b₁] =>
        have hpw := hB ▸ hPartB_pw τ
        rcases List.pairwise_cons.mp hpw with ⟨h0, _⟩
        have hb01 : b₀ ≠ b₁ := ne_of_lt (h0 b₁ (by simp))
        obtain ⟨hx_τ, hx_X⟩ := (hPartA_mem τ x).mp (by rw [hA]; simp)
        obtain ⟨hb0_τ, hb0_nX⟩ := (hPartB_mem τ b₀).mp (by rw [hB]; simp)
        obtain ⟨hb1_τ, hb1_nX⟩ := (hPartB_mem τ b₁).mp (by rw [hB]; simp)
        have hxb0 : x ≠ b₀ := fun h => hb0_nX (h ▸ hx_X)
        have hxb1 : x ≠ b₁ := fun h => hb1_nX (h ▸ hx_X)
        have ha_not_τ : a ∉ τ := by
          simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ
          obtain ⟨t, _, rfl⟩ := hτ
          exact Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self a)
        have hx_ne_a : x ≠ a := fun h => ha_not_τ (h ▸ hx_τ)
        have hs_bb : subB {b₀, b₁} = false := by
          dsimp [subB]; rw [decide_eq_false_iff_not]; rintro ⟨hc, _, _⟩
          have hempty : ({b₀, b₁} : Finset _) ∩ X₀ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
            obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl <;> [exact hb0_nX hz2; exact hb1_nX hz2]
          rw [hempty, Finset.card_empty] at hc; omega
        by_cases hxa : x < a
        · have hτ_set : τ = {x, b₀, b₁} := by ext w; rw [hτ_eq_parts, hA, hB]; simp
          have hs_xb : ∀ b_i : Fin K'.n, b_i ∉ X₀ → subB {x, b_i} = false := by
            intro b_i hbi; dsimp [subB]; rw [decide_eq_false_iff_not]
            rintro ⟨_, _, hall⟩
            exact lt_asymm hxa (hall x (Finset.mem_inter.mpr ⟨Finset.mem_insert_self x _, hx_X⟩))
          have hEmitEq : singEmit τ = [{Φ_a x, Φ_a b₀, Φ_a b₁}] := by
            dsimp [singEmit, Φ_a]; rw [hA, hB]; dsimp only
            rw [if_pos hxa, if_pos hx_X, if_neg hb0_nX, if_neg hb1_nX]
          have hF := hFan0 Φ_a mk ψ1 subB x b₀ b₁ hxb0 hxb1 hb01
            (hψ1_Φ (hw_lk x hx_τ)) (hψ1_Φ (hw_lk b₀ hb0_τ)) (hψ1_Φ (hw_lk b₁ hb1_τ))
            (hs_xb b₀ hb0_nX) (hs_xb b₁ hb1_nX) hs_bb
          dsimp only at hF
          simpa only [← hτ_set, ← hEmitEq] using hF
        · have hax : a < x := lt_of_le_of_ne (not_lt.mp hxa) hx_ne_a.symm
          have hτ_set : τ = {b₀, b₁, x} := by
            ext w; rw [hτ_eq_parts, hA, hB]
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp
          have hs_bx : ∀ b_i : Fin K'.n, b_i ∉ X₀ → subB {b_i, x} = true := by
            intro b_i hbi; dsimp [subB]; rw [decide_eq_true_eq]
            have hin : ({b_i, x} : Finset _) ∩ X₀ = {x} := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h2⟩; exact False.elim (hbi h2); rfl
              · rintro rfl; exact ⟨Or.inr rfl, hx_X⟩
            have hout : ({b_i, x} : Finset _) \ X₀ = {b_i} := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h2⟩; rfl; exact False.elim (h2 hx_X)
              · rintro rfl; exact ⟨Or.inl rfl, hbi⟩
            rw [hin, hout, Finset.card_singleton, Finset.card_singleton]
            exact ⟨rfl, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hax⟩
          have hm0x : ψ1 (mk {b₀, x}) = {b₀, x} :=
            (hSubEdge_VF hτ (by rw [hτ_set]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp) (hs_bx b₀ hb0_nX)).2
          have hm1x : ψ1 (mk {b₁, x}) = {b₁, x} :=
            (hSubEdge_VF hτ (by rw [hτ_set]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp) (hs_bx b₁ hb1_nX)).2
          have hEmitEq : singEmit τ =
              [{Φ_a b₀, Φ_a b₁, mk {b₁, x}}, {Φ_a b₀, mk {b₀, x}, mk {b₁, x}}, {Φ_a x, mk {b₀, x}, mk {b₁, x}}] := by
            dsimp [singEmit, Φ_a]; rw [hA, hB]; dsimp only
            rw [if_neg hxa, if_neg hb0_nX, if_neg hb1_nX, if_pos hx_X,
                Finset.pair_comm x b₀, Finset.pair_comm x b₁]
          have hF := hFan2 Φ_a mk ψ1 subB b₀ b₁ x hb01 hxb0.symm hxb1.symm
            (hψ1_Φ (hw_lk b₀ hb0_τ)) (hψ1_Φ (hw_lk b₁ hb1_τ)) (hψ1_Φ (hw_lk x hx_τ))
            hs_bb (hs_bx b₀ hb0_nX) (hs_bx b₁ hb1_nX) hm0x hm1x
          dsimp only at hF
          simpa only [← hτ_set, ← hEmitEq] using hF
      | [x₀, x₁], [b₀] =>
        have hpw := hA ▸ hPartA_pw τ
        rcases List.pairwise_cons.mp hpw with ⟨h0, _⟩
        have hx01_lt : x₀ < x₁ := h0 x₁ (by simp)
        have hx01 : x₀ ≠ x₁ := ne_of_lt hx01_lt
        obtain ⟨hx0_τ, hx0_X⟩ := (hPartA_mem τ x₀).mp (by rw [hA]; simp)
        obtain ⟨hx1_τ, hx1_X⟩ := (hPartA_mem τ x₁).mp (by rw [hA]; simp)
        obtain ⟨hb0_τ, hb0_nX⟩ := (hPartB_mem τ b₀).mp (by rw [hB]; simp)
        have hx0b : x₀ ≠ b₀ := fun h => hb0_nX (h ▸ hx0_X)
        have hx1b : x₁ ≠ b₀ := fun h => hb0_nX (h ▸ hx1_X)
        have ha_not_τ : a ∉ τ := by
          simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ
          obtain ⟨t, _, rfl⟩ := hτ
          exact Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self a)
        have hx0_ne_a : x₀ ≠ a := fun h => ha_not_τ (h ▸ hx0_τ)
        have hx1_ne_a : x₁ ≠ a := fun h => ha_not_τ (h ▸ hx1_τ)
        have hτ_set : τ = {x₀, x₁, b₀} := by
          ext w; rw [hτ_eq_parts, hA, hB]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | rfl) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        have hs_xx : subB {x₀, x₁} = false := by
          dsimp [subB]; rw [decide_eq_false_iff_not]; rintro ⟨_, hc, _⟩
          have hempty : ({x₀, x₁} : Finset _) \ X₀ = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]; intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          rw [hempty, Finset.card_empty] at hc; omega
        have hs_xb_false : ∀ x_i : Fin K'.n, x_i ∈ X₀ → x_i < a → subB {x_i, b₀} = false := by
          intro x_i hxi hlt; dsimp [subB]; rw [decide_eq_false_iff_not]; rintro ⟨_, _, hall⟩
          exact lt_asymm hlt (hall x_i (Finset.mem_inter.mpr ⟨Finset.mem_insert_self x_i _, hxi⟩))
        have hs_xb_true : ∀ x_i : Fin K'.n, x_i ∈ X₀ → a < x_i → subB {x_i, b₀} = true := by
          intro x_i hxi hlt; dsimp [subB]; rw [decide_eq_true_eq]
          have hin : ({x_i, b₀} : Finset _) ∩ X₀ = {x_i} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h2⟩; rfl; exact False.elim (hb0_nX h2)
            · rintro rfl; exact ⟨Or.inl rfl, hxi⟩
          have hout : ({x_i, b₀} : Finset _) \ X₀ = {b₀} := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h2⟩; exact False.elim (h2 hxi); rfl
            · rintro rfl; exact ⟨Or.inr rfl, hb0_nX⟩
          rw [hin, hout, Finset.card_singleton, Finset.card_singleton]
          exact ⟨rfl, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hlt⟩
        by_cases hx1a : x₁ < a
        · have hx0a : x₀ < a := lt_trans hx01_lt hx1a
          have hEmitEq : singEmit τ = [{Φ_a x₀, Φ_a x₁, Φ_a b₀}] := by
            dsimp [singEmit, Φ_a]; rw [hA, hB]; dsimp only
            rw [if_pos hx1a, if_pos hx0_X, if_pos hx1_X, if_neg hb0_nX]
          have hF := hFan0 Φ_a mk ψ1 subB x₀ x₁ b₀ hx01 hx0b hx1b
            (hψ1_Φ (hw_lk x₀ hx0_τ)) (hψ1_Φ (hw_lk x₁ hx1_τ)) (hψ1_Φ (hw_lk b₀ hb0_τ))
            hs_xx (hs_xb_false x₀ hx0_X hx0a) (hs_xb_false x₁ hx1_X hx1a)
          dsimp only at hF
          simpa only [← hτ_set, ← hEmitEq] using hF
        · have hax1 : a < x₁ := lt_of_le_of_ne (not_lt.mp hx1a) hx1_ne_a.symm
          have hm1b : ψ1 (mk {x₁, b₀}) = {x₁, b₀} :=
            (hSubEdge_VF hτ (by rw [hτ_set]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp) (hs_xb_true x₁ hx1_X hax1)).2
          by_cases hx0a : x₀ < a
          · have hEmitEq : singEmit τ = [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}}, {Φ_a x₀, Φ_a b₀, mk {x₁, b₀}}] := by
              dsimp [singEmit, Φ_a]; rw [hA, hB]; dsimp only
              rw [if_neg hx1a, if_pos hx0a, if_pos hx0_X, if_pos hx1_X, if_neg hb0_nX]
            have hF := hFan1 Φ_a mk ψ1 subB x₀ x₁ b₀ hx01 hx0b hx1b
              (hψ1_Φ (hw_lk x₀ hx0_τ)) (hψ1_Φ (hw_lk x₁ hx1_τ)) (hψ1_Φ (hw_lk b₀ hb0_τ))
              hs_xx (hs_xb_false x₀ hx0_X hx0a) (hs_xb_true x₁ hx1_X hax1) hm1b
            dsimp only at hF
            simpa only [← hτ_set, ← hEmitEq] using hF
          · have hax0 : a < x₀ := lt_of_le_of_ne (not_lt.mp hx0a) hx0_ne_a.symm
            have hm0b : ψ1 (mk {x₀, b₀}) = {x₀, b₀} :=
              (hSubEdge_VF hτ (by rw [hτ_set]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp) (hs_xb_true x₀ hx0_X hax0)).2
            have hEmitEq : singEmit τ =
                [{Φ_a x₀, Φ_a x₁, mk {x₁, b₀}}, {Φ_a x₀, mk {x₀, b₀}, mk {x₁, b₀}}, {Φ_a b₀, mk {x₀, b₀}, mk {x₁, b₀}}] := by
              dsimp [singEmit, Φ_a]; rw [hA, hB]; dsimp only
              rw [if_neg hx1a, if_neg hx0a, if_pos hx0_X, if_pos hx1_X, if_neg hb0_nX]
            have hF := hFan2 Φ_a mk ψ1 subB x₀ x₁ b₀ hx01 hx0b hx1b
              (hψ1_Φ (hw_lk x₀ hx0_τ)) (hψ1_Φ (hw_lk x₁ hx1_τ)) (hψ1_Φ (hw_lk b₀ hb0_τ))
              hs_xx (hs_xb_true x₀ hx0_X hax0) (hs_xb_true x₁ hx1_X hax1) hm0b hm1b
            dsimp only at hF
            simpa only [← hτ_set, ← hEmitEq] using hF
      | [], [] | [_], [] | [_, _], [] | _ :: _ :: _ :: _ :: _, _ =>
        rw [hA, hB] at hlen3; simp at hlen3; try omega
      | [], [_] | [], [_, _] | _, _ :: _ :: _ :: _ :: _ =>
        rw [hA, hB] at hlen3; simp at hlen3; try omega
      | [_], [_] | [_], [_, _, _] | [_, _], [_, _] | [_, _], [_, _, _] | [_, _, _], _ :: _ =>
        rw [hA, hB] at hlen3; simp at hlen3; try omega

    
    have hTauConn : ∀ τ ∈ lkTris₀, ∀ z₁ z₂,
        (∃ σ₁ ∈ singEmit τ, z₁ ∈ σ₁) → (∃ σ₂ ∈ singEmit τ, z₂ ∈ σ₂) →
        Relation.ReflTransGen (fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f) z₁ z₂ := by
      rintro τ hτ z₁ z₂ ⟨σ₁, hσ₁, hz₁⟩ ⟨σ₂, hσ₂, hz₂⟩
      obtain ⟨h_hub, hhub_all⟩ := (hSingTauSpec τ hτ).1
      have hσ₁_lk : σ₁ ∈ lkTris := hLkTris_eq_flatMap ▸ List.mem_flatMap.mpr ⟨τ, hτ, hσ₁⟩
      have hσ₂_lk : σ₂ ∈ lkTris := hLkTris_eq_flatMap ▸ List.mem_flatMap.mpr ⟨τ, hτ, hσ₂⟩
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨σ₁, hσ₁_lk, hz₁, hhub_all σ₁ hσ₁⟩)
        (Relation.ReflTransGen.single ⟨σ₂, hσ₂_lk, hhub_all σ₂ hσ₂, hz₂⟩)

    have hLiftPath : ∀ {w₁ w₂ : Fin K'.n},
        Relation.ReflTransGen (fun x y => ∃ τ ∈ lkTris₀, x ∈ τ ∧ y ∈ τ) w₁ w₂ →
        Relation.ReflTransGen (fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f) (Φ_a w₁) (Φ_a w₂) := by
      intro w₁ w₂ hrel
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨τ, hτ, hx, hy⟩ := hstep
        exact Relation.ReflTransGen.trans ih
          (hTauConn τ hτ _ _ ((hSingTauSpec τ hτ).2.2.1.1 _ hx) ((hSingTauSpec τ hτ).2.2.1.1 _ hy))

    have hConnV : IsSimpleGraphConn lkVerts lkTris := by
      refine ⟨?_, ?_⟩
      · obtain ⟨w₀, hw₀⟩ := hConn₀.1
        obtain ⟨_, τ₀, hτ₀, hw₀_τ⟩ := Finset.mem_filter.mp hw₀
        obtain ⟨σ₀, hσ₀, hΦ_in⟩ := (hSingTauSpec τ₀ hτ₀).2.2.1.1 w₀ hw₀_τ
        exact ⟨Φ_a w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ₀,
          hLkTris_eq_flatMap ▸ List.mem_flatMap.mpr ⟨τ₀, hτ₀, hσ₀⟩, hΦ_in⟩⟩
      · intro z₁ hz₁ z₂ hz₂
        obtain ⟨_, σ₁, hσ₁_lk, hz₁_σ⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨_, σ₂, hσ₂_lk, hz₂_σ⟩ := Finset.mem_filter.mp hz₂
        rw [hLkTris_eq_flatMap, List.mem_flatMap] at hσ₁_lk hσ₂_lk
        obtain ⟨τ₁, hτ₁, hσ₁⟩ := hσ₁_lk
        obtain ⟨τ₂, hτ₂, hσ₂⟩ := hσ₂_lk
        have hτ₁_ne : τ₁.Nonempty := by
          simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ₁
          obtain ⟨t, ⟨ht, ha_t⟩, rfl⟩ := hτ₁
          refine Finset.card_pos.mp ?_
          have hc := Finset.card_insert_of_notMem
            (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self a) : a ∉ tetFinset t \ {a})
          rw [Finset.insert_sdiff_self_of_mem ha_t, hTetCard4 t ht] at hc; omega
        have hτ₂_ne : τ₂.Nonempty := by
          simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ₂
          obtain ⟨t, ⟨ht, ha_t⟩, rfl⟩ := hτ₂
          refine Finset.card_pos.mp ?_
          have hc := Finset.card_insert_of_notMem
            (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self a) : a ∉ tetFinset t \ {a})
          rw [Finset.insert_sdiff_self_of_mem ha_t, hTetCard4 t ht] at hc; omega
        obtain ⟨w₁, hw₁⟩ := hτ₁_ne
        obtain ⟨w₂, hw₂⟩ := hτ₂_ne
        have hw₁_lk : w₁ ∈ lkVerts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₁, hτ₁, hw₁⟩
        have hw₂_lk : w₂ ∈ lkVerts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₂, hτ₂, hw₂⟩
        exact Relation.ReflTransGen.trans
          (hTauConn τ₁ hτ₁ z₁ (Φ_a w₁) ⟨σ₁, hσ₁, hz₁_σ⟩ ((hSingTauSpec τ₁ hτ₁).2.2.1.1 w₁ hw₁))
          (Relation.ReflTransGen.trans
            (hLiftPath (hConn₀.2 w₁ hw₁_lk w₂ hw₂_lk))
            (hTauConn τ₂ hτ₂ (Φ_a w₂) z₂ ((hSingTauSpec τ₂ hτ₂).2.2.1.1 w₂ hw₂) ⟨σ₂, hσ₂, hz₂_σ⟩))

    
    have hEdgeFib_props : ∀ {e : Finset (Fin K'.n)}, e ∈ lkEdgesSet₀ →
        (edgeFibL e).Nonempty ∧
        (edgeFibL e).card = (if subB e then 2 else 1) ∧
        ∀ c ∈ edgeFibL e, c.card = 2 ∧ v ∉ c ∧ c.biUnion ψ1 = e := by
      intro e he
      obtain ⟨_, he2, τ₀, hτ₀, he_sub⟩ := Finset.mem_filter.mp he
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he2
      have hp_lk : p ∈ lkVerts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₀, hτ₀, he_sub (by simp)⟩
      have hq_lk : q ∈ lkVerts₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₀, hτ₀, he_sub (by simp)⟩
      have hp_ψ := hψ1_Φ hp_lk
      have hq_ψ := hψ1_Φ hq_lk
      have hu_pq : Φ_a p ≠ Φ_a q := fun h => hpq (Finset.singleton_injective (by rw [← hp_ψ, ← hq_ψ, h]))
      have hv_ψ : ψ1 v = ∅ := by dsimp [ψ1]; rw [hv_supp]; simp
      have hΦp_ne_v : Φ_a p ≠ v := fun h => by
        have := hp_ψ.symm.trans (congrArg ψ1 h |>.trans hv_ψ); simp at this
      have hΦq_ne_v : Φ_a q ≠ v := fun h => by
        have := hq_ψ.symm.trans (congrArg ψ1 h |>.trans hv_ψ); simp at this
      dsimp only [edgeFibL]
      cases hsb : subB {p, q}
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.image_insert, Finset.image_singleton]
        refine ⟨⟨{Φ_a p, Φ_a q}, Finset.mem_singleton_self _⟩, Finset.card_singleton _, ?_⟩
        intro c hc; rw [Finset.mem_singleton] at hc; subst hc
        refine ⟨Finset.card_pair hu_pq, by simp [hΦp_ne_v.symm, hΦq_ne_v.symm], ?_⟩
        rw [hPairBiUnion, hp_ψ, hq_ψ]
        ext z; simp
      · simp only [↓reduceIte, Finset.image_insert, Finset.image_singleton]
        have hm_ψ : ψ1 (mk {p, q}) = {p, q} := (hSubEdge_VF hτ₀ he_sub hsb).2
        have hmp_ne : Φ_a p ≠ mk {p, q} := fun h => by
          have hc := congrArg Finset.card (hp_ψ.symm.trans (congrArg ψ1 h |>.trans hm_ψ))
          rw [Finset.card_singleton, Finset.card_pair hpq] at hc; omega
        have hmq_ne : Φ_a q ≠ mk {p, q} := fun h => by
          have hc := congrArg Finset.card (hq_ψ.symm.trans (congrArg ψ1 h |>.trans hm_ψ))
          rw [Finset.card_singleton, Finset.card_pair hpq] at hc; omega
        have hmv_ne : mk {p, q} ≠ v := fun h => by
          have hc := congrArg Finset.card (hm_ψ.symm.trans (congrArg ψ1 h |>.trans hv_ψ))
          rw [Finset.card_pair hpq, Finset.card_empty] at hc; omega
        have hpairs_ne : ({Φ_a p, mk {p, q}} : Finset _) ≠ {Φ_a q, mk {p, q}} := by
          intro h; rcases (hPairEqIff hmp_ne).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu_pq h1
          · exact hmp_ne h1
        refine ⟨⟨{Φ_a p, mk {p, q}}, by simp⟩,
          by rw [Finset.card_insert_of_notMem (by simp [hpairs_ne]), Finset.card_singleton], ?_⟩
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · refine ⟨Finset.card_pair hmp_ne, by simp [hΦp_ne_v.symm, hmv_ne.symm], ?_⟩
          rw [hPairBiUnion, hp_ψ, hm_ψ]; ext z; simp
        · refine ⟨Finset.card_pair hmq_ne, by simp [hΦq_ne_v.symm, hmv_ne.symm], ?_⟩
          rw [hPairBiUnion, hq_ψ, hm_ψ]; ext z; simp

    have hMult_edgeFib : ∀ {e : Finset (Fin K'.n)}, e ∈ lkEdgesSet₀ → ∀ c ∈ edgeFibL e,
        (lkTris.filter (fun σ => decide (c ⊆ σ))).length =
          (lkTris₀.filter (fun τ => decide (e ⊆ τ))).length := by
      intro e he c hc
      have hc_ψ : c.biUnion ψ1 = e := ((hEdgeFib_props he).2.2 c hc).2.2
      have he2 : e.card = 2 := (Finset.mem_filter.mp he).2.1
      rw [hLkTris_eq_flatMap, hFilterFlatMap, hLengthFlatMap, ← hSumIteOneLen]
      congr 1
      refine List.map_congr_left (fun τ hτ => ?_)
      by_cases he_τ : e ⊆ τ
      · rw [if_pos (decide_eq_true he_τ)]
        exact (hSingTauSpec τ hτ).2.2.2.2.1 e he2 he_τ c hc
      · rw [if_neg (by simpa using he_τ), List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro σ hσ hc_sub
        rw [decide_eq_true_eq] at hc_sub
        apply he_τ
        rw [← hc_ψ]
        intro z hz
        obtain ⟨u, hu_c, hz_u⟩ := Finset.mem_biUnion.mp hz
        exact ((hSingTauSpec τ hτ).2.1 σ hσ u (hc_sub hu_c)).1 hz_u

    have hBdryIff : (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f) ↔
        (∃ F : Finset (Fin K'.n), K'.isBdryFace F ∧ a ∈ F) := by
      rw [hBdryIffLkEdge1 V v, hBdryIffLkEdge1 K' a]
      change (∃ c, c.card = 2 ∧ v ∉ c ∧ (lkTris.filter (fun σ => decide (c ⊆ σ))).length = 1) ↔
        (∃ e, e.card = 2 ∧ a ∉ e ∧ (lkTris₀.filter (fun σ => decide (e ⊆ σ))).length = 1)
      constructor
      · rintro ⟨c, hc2, _, hclen⟩
        cases hfl : lkTris.filter (fun σ => decide (c ⊆ σ)) with
        | nil => rw [hfl] at hclen; simp at hclen
        | cons σ₀ _ =>
          have hσ₀_mem : σ₀ ∈ lkTris.filter (fun σ => decide (c ⊆ σ)) := by simp [hfl]
          obtain ⟨hσ₀_lk, hc_σ₀⟩ := List.mem_filter.mp hσ₀_mem
          rw [decide_eq_true_eq] at hc_σ₀
          rw [hLkTris_eq_flatMap, List.mem_flatMap] at hσ₀_lk
          obtain ⟨τ₀, hτ₀, hσ₀⟩ := hσ₀_lk
          rcases (hSingTauSpec τ₀ hτ₀).2.2.2.1 σ₀ hσ₀ c hc2 hc_σ₀ with ⟨e, he2, he_τ₀, hc_ef⟩ | ⟨_, hlen2⟩
          · have he_lk : e ∈ lkEdgesSet₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, τ₀, hτ₀, he_τ₀⟩
            have ha_not_e : a ∉ e := by
              intro hae
              simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ₀
              obtain ⟨t, _, rfl⟩ := hτ₀
              exact (Finset.mem_sdiff.mp (he_τ₀ hae)).2 (Finset.mem_singleton_self a)
            exact ⟨e, he2, ha_not_e, by rw [← hMult_edgeFib he_lk c hc_ef]; exact hclen⟩
          · exfalso
            have hge2 : 2 ≤ (lkTris.filter (fun σ => decide (c ⊆ σ))).length := by
              rw [hLkTris_eq_flatMap, hFilterFlatMap, hLengthFlatMap, ← hlen2]
              exact List.le_sum_of_mem (List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩)
            omega
      · rintro ⟨e, he2, _, helen⟩
        cases hfl : lkTris₀.filter (fun τ => decide (e ⊆ τ)) with
        | nil => rw [hfl] at helen; simp at helen
        | cons τ₀ _ =>
          have hτ₀_mem : τ₀ ∈ lkTris₀.filter (fun τ => decide (e ⊆ τ)) := by simp [hfl]
          obtain ⟨hτ₀, he_τ₀⟩ := List.mem_filter.mp hτ₀_mem
          rw [decide_eq_true_eq] at he_τ₀
          have he_lk : e ∈ lkEdgesSet₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, τ₀, hτ₀, he_τ₀⟩
          obtain ⟨c, hc⟩ := (hEdgeFib_props he_lk).1
          obtain ⟨hc2, hvc, _⟩ := (hEdgeFib_props he_lk).2.2 c hc
          exact ⟨c, hc2, hvc, by rw [hMult_edgeFib he_lk c hc]; exact helen⟩

    
    have hNodup_lkTris₀ : lkTris₀.Nodup := by
      have hSubMap : ((K'.tets.filter (fun t => decide (a ∈ tetFinset t))).map tetFinset).Nodup :=
        hNodupFilterMap _ _ hTetsMapNodup
      have hMapEq : lkTris₀ =
          ((K'.tets.filter (fun t => decide (a ∈ tetFinset t))).map tetFinset).map (fun S => S \ {a}) := by
        dsimp only [lkTris₀]; rw [List.map_map]; rfl
      rw [hMapEq]
      refine List.Nodup.map_on (fun S₁ hS₁ S₂ hS₂ hEq => ?_) hSubMap
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hS₁ hS₂
      obtain ⟨t₁, ⟨_, ha₁⟩, rfl⟩ := hS₁
      obtain ⟨t₂, ⟨_, ha₂⟩, rfl⟩ := hS₂
      rw [← Finset.insert_sdiff_self_of_mem ha₁, ← Finset.insert_sdiff_self_of_mem ha₂, hEq]

    let E_sub := lkEdgesSet₀.filter (fun e => subB e = true)
    have hVerts_eq : lkVerts = lkVerts₀.image Φ_a ∪ E_sub.image mk := by
      ext u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨σ, hσ_lk, hu_σ⟩
        rw [hLkTris_eq_flatMap, List.mem_flatMap] at hσ_lk
        obtain ⟨τ, hτ, hσ⟩ := hσ_lk
        rcases ((hSingTauSpec τ hτ).2.1 σ hσ u hu_σ).2 with ⟨w, hw_τ, rfl⟩ | ⟨e, he2, he_τ, hse, rfl⟩
        · exact Or.inl ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ, hw_τ⟩, rfl⟩
        · exact Or.inr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, τ, hτ, he_τ⟩, hse⟩, rfl⟩
      · rintro (⟨w, hw_lk, rfl⟩ | ⟨e, he_sub, rfl⟩)
        · obtain ⟨_, τ, hτ, hw_τ⟩ := Finset.mem_filter.mp hw_lk
          obtain ⟨σ, hσ, hu_σ⟩ := (hSingTauSpec τ hτ).2.2.1.1 w hw_τ
          exact ⟨σ, hLkTris_eq_flatMap ▸ List.mem_flatMap.mpr ⟨τ, hτ, hσ⟩, hu_σ⟩
        · obtain ⟨he_lk, hse⟩ := Finset.mem_filter.mp he_sub
          obtain ⟨_, he2, τ, hτ, he_τ⟩ := Finset.mem_filter.mp he_lk
          obtain ⟨σ, hσ, hu_σ⟩ := (hSingTauSpec τ hτ).2.2.1.2 e he2 he_τ hse
          exact ⟨σ, hLkTris_eq_flatMap ▸ List.mem_flatMap.mpr ⟨τ, hτ, hσ⟩, hu_σ⟩

    have hVerts_card : lkVerts.card = lkVerts₀.card + E_sub.card := by
      have hInjΦ : Set.InjOn Φ_a ↑lkVerts₀ := fun w₁ hw₁ w₂ hw₂ h =>
        Finset.singleton_injective (by rw [← hψ1_Φ hw₁, ← hψ1_Φ hw₂, h])
      have hInjMk : Set.InjOn mk ↑E_sub := by
        intro e₁ he₁ e₂ he₂ h
        obtain ⟨he₁_lk, hs₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨he₂_lk, hs₂⟩ := Finset.mem_filter.mp he₂
        obtain ⟨_, _, τ₁, hτ₁, hsub₁⟩ := Finset.mem_filter.mp he₁_lk
        obtain ⟨_, _, τ₂, hτ₂, hsub₂⟩ := Finset.mem_filter.mp he₂_lk
        rw [← (hSubEdge_VF hτ₁ hsub₁ hs₁).2, ← (hSubEdge_VF hτ₂ hsub₂ hs₂).2, h]
      have hDisjV : Disjoint (lkVerts₀.image Φ_a) (E_sub.image mk) := by
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu₁
        obtain ⟨e, he, hm_eq⟩ := Finset.mem_image.mp hu₂
        obtain ⟨he_lk, hse⟩ := Finset.mem_filter.mp he
        obtain ⟨_, he2, τ, hτ, he_τ⟩ := Finset.mem_filter.mp he_lk
        have hc := congrArg Finset.card
          ((hψ1_Φ hw).symm.trans (congrArg ψ1 hm_eq.symm |>.trans (hSubEdge_VF hτ he_τ hse).2))
        rw [Finset.card_singleton, he2] at hc; omega
      rw [hVerts_eq, Finset.card_union_of_disjoint hDisjV,
          Finset.card_image_of_injOn hInjΦ, Finset.card_image_of_injOn hInjMk]

    let E_perim := lkEdgesSet₀.biUnion edgeFibL
    let E_chords := lkTris₀.toFinset.biUnion chordsOf
    have hEdges_eq : lkEdgesSet = E_perim ∪ E_chords := by
      ext c
      simp only [lkEdgesSet, E_perim, E_chords, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro ⟨hc2, σ, hσ_lk, hc_σ⟩
        rw [hLkTris_eq_flatMap, List.mem_flatMap] at hσ_lk
        obtain ⟨τ, hτ, hσ⟩ := hσ_lk
        rcases (hSingTauSpec τ hτ).2.2.2.1 σ hσ c hc2 hc_σ with ⟨e, he2, he_τ, hc_ef⟩ | ⟨hc_bi, _⟩
        · exact Or.inl ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, τ, hτ, he_τ⟩, hc_ef⟩
        · exact Or.inr ⟨τ, hτ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, ⟨σ, hσ, hc_σ⟩, hc_bi⟩⟩
      · rintro (⟨e, he_lk, hc_ef⟩ | ⟨τ, hτ, hc_ch⟩)
        · obtain ⟨hc2, _, _⟩ := (hEdgeFib_props he_lk).2.2 c hc_ef
          obtain ⟨_, he2, τ, hτ, he_τ⟩ := Finset.mem_filter.mp he_lk
          have hlen1 := (hSingTauSpec τ hτ).2.2.2.2.1 e he2 he_τ c hc_ef
          cases hfl : (singEmit τ).filter (fun σ' => decide (c ⊆ σ')) with
          | nil => rw [hfl] at hlen1; simp at hlen1
          | cons σ _ =>
            have hσ_f : σ ∈ (singEmit τ).filter (fun σ' => decide (c ⊆ σ')) := by simp [hfl]
            obtain ⟨hσ, hc_σ⟩ := List.mem_filter.mp hσ_f
            exact ⟨hc2, σ, hLkTris_eq_flatMap ▸ List.mem_flatMap.mpr ⟨τ, hτ, hσ⟩, decide_eq_true_eq.mp hc_σ⟩
        · obtain ⟨_, hc2, ⟨σ, hσ, hc_σ⟩, _⟩ := Finset.mem_filter.mp hc_ch
          exact ⟨hc2, σ, hLkTris_eq_flatMap ▸ List.mem_flatMap.mpr ⟨τ, hτ, hσ⟩, hc_σ⟩

    have hPerim_card : E_perim.card = lkEdgesSet₀.card + E_sub.card := by
      have hDisjP : (lkEdgesSet₀ : Set (Finset (Fin K'.n))).PairwiseDisjoint edgeFibL := by
        intro e₁ he₁ e₂ he₂ hne
        change Disjoint (edgeFibL e₁) (edgeFibL e₂)
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        exact hne (((hEdgeFib_props he₁).2.2 c hc₁).2.2.symm.trans ((hEdgeFib_props he₂).2.2 c hc₂).2.2)
      rw [Finset.card_biUnion hDisjP]
      have hSumEq : ∑ e ∈ lkEdgesSet₀, (edgeFibL e).card =
          ∑ e ∈ lkEdgesSet₀, (1 + if subB e = true then 1 else 0) := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        rw [(hEdgeFib_props he).2.1]
        cases subB e <;> rfl
      rw [hSumEq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      dsimp [E_sub]; rw [Finset.card_filter]

    have hChords_card : E_chords.card = ∑ τ ∈ lkTris₀.toFinset, (chordsOf τ).card := by
      refine Finset.card_biUnion (fun τ₁ _ τ₂ _ hne => ?_)
      change Disjoint (chordsOf τ₁) (chordsOf τ₂)
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      have h1 := (Finset.mem_filter.mp hc₁).2.2.2
      have h2 := (Finset.mem_filter.mp hc₂).2.2.2
      exact hne (h1.symm.trans h2)

    have hDisj_PE : Disjoint E_perim E_chords := by
      rw [Finset.disjoint_left]
      intro c hcP hcC
      obtain ⟨e, he_lk, hc_ef⟩ := Finset.mem_biUnion.mp hcP
      obtain ⟨τ, hτ_tf, hc_ch⟩ := Finset.mem_biUnion.mp hcC
      have hc_e : c.biUnion ψ1 = e := ((hEdgeFib_props he_lk).2.2 c hc_ef).2.2
      have hc_τ : c.biUnion ψ1 = τ := (Finset.mem_filter.mp hc_ch).2.2.2
      have he2 : e.card = 2 := (Finset.mem_filter.mp he_lk).2.1
      have hτ3 : τ.card = 3 := by
        have hτ := List.mem_toFinset.mp hτ_tf
        simp only [lkTris₀, List.mem_map, List.mem_filter, decide_eq_true_eq] at hτ
        obtain ⟨t, ⟨ht, ha_t⟩, rfl⟩ := hτ
        have hc := Finset.card_insert_of_notMem
          (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self a) : a ∉ tetFinset t \ {a})
        rw [Finset.insert_sdiff_self_of_mem ha_t, hTetCard4 t ht] at hc; omega
      rw [← hc_e, hc_τ, hτ3] at he2; omega

    have hEdges_card : lkEdgesSet.card = lkEdgesSet₀.card + E_sub.card + E_chords.card := by
      rw [hEdges_eq, Finset.card_union_of_disjoint hDisj_PE, hPerim_card]

    have hTris_len : lkTris.length = lkTris₀.length + E_chords.card := by
      rw [hLkTris_eq_flatMap, hLengthFlatMap, ← List.sum_toFinset _ hNodup_lkTris₀]
      have hSumT : ∑ τ ∈ lkTris₀.toFinset, (singEmit τ).length =
          ∑ τ ∈ lkTris₀.toFinset, (1 + (chordsOf τ).card) :=
        Finset.sum_congr rfl (fun τ hτ => (hSingTauSpec τ (List.mem_toFinset.mp hτ)).2.2.2.2.2)
      rw [hSumT, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          List.toFinset_card_of_nodup hNodup_lkTris₀, hChords_card]

    have hEulerEq : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) =
        (lkVerts₀.card : ℤ) - (lkEdgesSet₀.card : ℤ) + (lkTris₀.length : ℤ) := by
      rw [hVerts_card, hEdges_card, hTris_len]; omega

    exact ⟨hConnV,
      fun hB => hEulerEq.trans (hChiBdry₀ (hBdryIff.mp hB)),
      fun hnB => hEulerEq.trans (hChiInt₀ (mt hBdryIff.mpr hnB))⟩
  · 
    
    
    clear hFan0 hFan1 hFan2
    have hab_ne : a ≠ b := fun h => hb_nX₀ (h ▸ ha_X₀)
    have hv_card : (vSupp v).card = 2 := by rw [hv_supp]; exact Finset.card_pair hab_ne
    have hSingNeV : ∀ {x : Fin K'.n}, x ∈ X₀ → mk {x} ≠ v := by
      intro x hx heq
      have hc := congrArg Finset.card
        ((hSupp_mk (hSing_VF hx)).symm.trans (congrArg vSupp heq))
      rw [Finset.card_singleton, hv_card] at hc; omega
    have hSingNeCross : ∀ {x x' y' : Fin K'.n} {t},
        x ∈ X₀ → x' ∈ X₀ → y' ∉ X₀ → t ∈ K'.tets → x' ∈ tetFinset t → y' ∈ tetFinset t →
        mk {x} ≠ mk {x', y'} := by
      intro x x' y' t hx hx' hy' ht hxt hyt heq
      have hxy' : x' ≠ y' := fun h => hy' (h ▸ hx')
      have hc := congrArg Finset.card
        ((hSupp_mk (hSing_VF hx)).symm.trans
          (congrArg vSupp heq |>.trans (hSupp_mk (hCross_VF hx' hy' ht hxt hyt))))
      rw [Finset.card_singleton, Finset.card_pair hxy'] at hc; omega
    have hCrossEqCross : ∀ {x₁ y₁ x₂ y₂ : Fin K'.n} {t₁ t₂},
        x₁ ∈ X₀ → y₁ ∉ X₀ → t₁ ∈ K'.tets → x₁ ∈ tetFinset t₁ → y₁ ∈ tetFinset t₁ →
        x₂ ∈ X₀ → y₂ ∉ X₀ → t₂ ∈ K'.tets → x₂ ∈ tetFinset t₂ → y₂ ∈ tetFinset t₂ →
        (mk {x₁, y₁} = mk {x₂, y₂} ↔ x₁ = x₂ ∧ y₁ = y₂) := by
      intro x₁ y₁ x₂ y₂ t₁ t₂ hx₁ hy₁ ht₁ hx₁t hy₁t hx₂ hy₂ ht₂ hx₂t hy₂t
      have hxy₁ : x₁ ≠ y₁ := fun h => hy₁ (h ▸ hx₁)
      constructor
      · intro h
        have hset := hMk_inj (hCross_VF hx₁ hy₁ ht₁ hx₁t hy₁t) (hCross_VF hx₂ hy₂ ht₂ hx₂t hy₂t) h
        rcases (hPairEqIff hxy₁).mp hset with h1 | ⟨rfl, _⟩
        · exact h1
        · exact False.elim (hy₂ hx₁)
      · rintro ⟨rfl, rfl⟩; rfl
    have hCrossEqV : ∀ {x y : Fin K'.n} {t},
        x ∈ X₀ → y ∉ X₀ → t ∈ K'.tets → x ∈ tetFinset t → y ∈ tetFinset t →
        (mk {x, y} = v ↔ x = a ∧ y = b) := by
      intro x y t hx hy ht hxt hyt
      rw [hv_mk]
      exact hCrossEqCross hx hy ht hxt hyt ha_X₀ hb_nX₀ ht₀_mem ha_t₀ hb_t₀

    have hMemLkTris : ∀ σ, σ ∈ lkTris ↔
        ∃ t ∈ K'.tets, ∃ q ∈ rawEmit t, v ∈ tetFinset q ∧ tetFinset q \ {v} = σ := by
      intro σ
      dsimp only [lkTris]
      rw [hVtets_emit, hFilterFlatMap, hMapFlatMap, List.mem_flatMap]
      refine exists_congr (fun t => and_congr_right (fun _ => ?_))
      rw [hEmitLk_raw t, List.mem_map]
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨q, ⟨hq1, hq2⟩, hq3⟩ => ⟨q, hq1, hq2, hq3⟩,
             fun ⟨q, hq1, hq2, hq3⟩ => ⟨q, ⟨hq1, hq2⟩, hq3⟩⟩

    have hTetParts_eq : ∀ {t}, t ∈ K'.tets → ∀ z,
        z ∈ tetFinset t ↔ z ∈ partA (tetFinset t) ∨ z ∈ partB (tetFinset t) := by
      intro t _ z; rw [hPartA_mem, hPartB_mem]; by_cases hz : z ∈ X₀ <;> simp [hz]

    
    have hExBdry : ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v ∈ f := by
      have hCutLocal : ∃ f_cut : Finset (Fin V.n),
          f_cut.card = 3 ∧ v ∈ f_cut ∧ f_cut.biUnion vSupp = tetFinset t₀ ∧
          ((rawEmit t₀).filter (fun q => decide (f_cut ⊆ tetFinset q))).length = 1 := by
        have hlen4 : (partA (tetFinset t₀)).length + (partB (tetFinset t₀)).length = 4 := by
          rw [hPart_len, hTetCard4 t₀ ht₀_mem]
        have ha_pA : a ∈ partA (tetFinset t₀) := (hPartA_mem _ a).mpr ⟨ha_t₀, ha_X₀⟩
        have hb_pB : b ∈ partB (tetFinset t₀) := (hPartB_mem _ b).mpr ⟨hb_t₀, hb_nX₀⟩
        match hA : partA (tetFinset t₀), hB : partB (tetFinset t₀) with
        | [a₀], [b₀, b₁, b₂] =>
          rw [hA, List.mem_singleton] at ha_pA; subst ha_pA
          rw [hB] at hb_pB
          have hpwB := hB ▸ hPartB_pw (tetFinset t₀)
          rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, hpwB1⟩
          rcases List.pairwise_cons.mp hpwB1 with ⟨hb1_lt, _⟩
          have hb01 : b₀ ≠ b₁ := ne_of_lt (hb0_lt b₁ (by simp))
          have hb02 : b₀ ≠ b₂ := ne_of_lt (hb0_lt b₂ (by simp))
          have hb12 : b₁ ≠ b₂ := ne_of_lt (hb1_lt b₂ (by simp))
          obtain ⟨hb0_t, hb0_nX⟩ := (hPartB_mem _ b₀).mp (by rw [hB]; simp)
          obtain ⟨hb1_t, hb1_nX⟩ := (hPartB_mem _ b₁).mp (by rw [hB]; simp)
          obtain ⟨hb2_t, hb2_nX⟩ := (hPartB_mem _ b₂).mp (by rw [hB]; simp)
          let m₀ := mk {a, b₀}; let m₁ := mk {a, b₁}; let m₂ := mk {a, b₂}
          have hm01 : m₀ ≠ m₁ := fun h => hb01 ((hCrossEqCross ha_X₀ hb0_nX ht₀_mem ha_t₀ hb0_t ha_X₀ hb1_nX ht₀_mem ha_t₀ hb1_t).mp h).2
          have hm02 : m₀ ≠ m₂ := fun h => hb02 ((hCrossEqCross ha_X₀ hb0_nX ht₀_mem ha_t₀ hb0_t ha_X₀ hb2_nX ht₀_mem ha_t₀ hb2_t).mp h).2
          have hm12 : m₁ ≠ m₂ := fun h => hb12 ((hCrossEqCross ha_X₀ hb1_nX ht₀_mem ha_t₀ hb1_t ha_X₀ hb2_nX ht₀_mem ha_t₀ hb2_t).mp h).2
          refine ⟨{m₀, m₁, m₂}, ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (by simp [hm01, hm02]), Finset.card_pair hm12]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_pB
            rcases hb_pB with rfl | rfl | rfl <;> (rw [hv_mk]; simp [m₀, m₁, m₂])
          · ext z
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
              exists_eq_left, hTetParts_eq ht₀_mem, hA, hB, List.mem_cons, List.not_mem_nil, or_false]
            dsimp only [m₀, m₁, m₂]
            rw [hSupp_mk (hCross_VF ha_X₀ hb0_nX ht₀_mem ha_t₀ hb0_t),
                hSupp_mk (hCross_VF ha_X₀ hb1_nX ht₀_mem ha_t₀ hb1_t),
                hSupp_mk (hCross_VF ha_X₀ hb2_nX ht₀_mem ha_t₀ hb2_t)]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
            · rintro (rfl | rfl | rfl | rfl) <;> simp
          · dsimp only [rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by
              rw [decide_eq_true_eq]
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> simp [tetFinset, m₀, m₁, m₂])]
            rfl
        | [a₀, a₁, a₂], [b₀] =>
          rw [hB, List.mem_singleton] at hb_pB; subst hb_pB
          rw [hA] at ha_pA
          have hpwA := hA ▸ hPartA_pw (tetFinset t₀)
          rcases List.pairwise_cons.mp hpwA with ⟨ha0_lt, hpwA1⟩
          rcases List.pairwise_cons.mp hpwA1 with ⟨ha1_lt, _⟩
          have ha01 : a₀ ≠ a₁ := ne_of_lt (ha0_lt a₁ (by simp))
          have ha02 : a₀ ≠ a₂ := ne_of_lt (ha0_lt a₂ (by simp))
          have ha12 : a₁ ≠ a₂ := ne_of_lt (ha1_lt a₂ (by simp))
          obtain ⟨ha0_t, ha0_X⟩ := (hPartA_mem _ a₀).mp (by rw [hA]; simp)
          obtain ⟨ha1_t, ha1_X⟩ := (hPartA_mem _ a₁).mp (by rw [hA]; simp)
          obtain ⟨ha2_t, ha2_X⟩ := (hPartA_mem _ a₂).mp (by rw [hA]; simp)
          let m₀ := mk {a₀, b}; let m₁ := mk {a₁, b}; let m₂ := mk {a₂, b}
          have hm01 : m₀ ≠ m₁ := fun h => ha01 ((hCrossEqCross ha0_X hb_nX₀ ht₀_mem ha0_t hb_t₀ ha1_X hb_nX₀ ht₀_mem ha1_t hb_t₀).mp h).1
          have hm02 : m₀ ≠ m₂ := fun h => ha02 ((hCrossEqCross ha0_X hb_nX₀ ht₀_mem ha0_t hb_t₀ ha2_X hb_nX₀ ht₀_mem ha2_t hb_t₀).mp h).1
          have hm12 : m₁ ≠ m₂ := fun h => ha12 ((hCrossEqCross ha1_X hb_nX₀ ht₀_mem ha1_t hb_t₀ ha2_X hb_nX₀ ht₀_mem ha2_t hb_t₀).mp h).1
          have hs0_m0 := (hSingNeCross ha0_X ha0_X hb_nX₀ ht₀_mem ha0_t hb_t₀).symm
          have hs1_m0 := (hSingNeCross ha1_X ha0_X hb_nX₀ ht₀_mem ha0_t hb_t₀).symm
          have hs2_m0 := (hSingNeCross ha2_X ha0_X hb_nX₀ ht₀_mem ha0_t hb_t₀).symm
          refine ⟨{m₀, m₁, m₂}, ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (by simp [hm01, hm02]), Finset.card_pair hm12]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pA
            rcases ha_pA with rfl | rfl | rfl <;> (rw [hv_mk]; simp [m₀, m₁, m₂])
          · ext z
            simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
              exists_eq_left, hTetParts_eq ht₀_mem, hA, hB, List.mem_cons, List.not_mem_nil, or_false]
            dsimp only [m₀, m₁, m₂]
            rw [hSupp_mk (hCross_VF ha0_X hb_nX₀ ht₀_mem ha0_t hb_t₀),
                hSupp_mk (hCross_VF ha1_X hb_nX₀ ht₀_mem ha1_t hb_t₀),
                hSupp_mk (hCross_VF ha2_X hb_nX₀ ht₀_mem ha2_t hb_t₀)]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
            · rintro ((rfl | rfl | rfl) | rfl) <;> simp
          · dsimp only [rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_neg (by
                  rw [decide_eq_true_eq]; intro hsub
                  have hm := hsub (Finset.mem_insert_self m₀ _)
                  simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h | h | h
                  · exact hs0_m0 h
                  · exact hs1_m0 h
                  · exact hs2_m0 h
                  · exact hm02 h),
                List.filter_cons_of_neg (by
                  rw [decide_eq_true_eq]; intro hsub
                  have hm := hsub (Finset.mem_insert_self m₀ _)
                  simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h | h | h
                  · exact hs0_m0 h
                  · exact hs1_m0 h
                  · exact hm01 h
                  · exact hm02 h),
                List.filter_cons_of_pos (by
                  rw [decide_eq_true_eq]
                  intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl <;> simp [tetFinset, m₀, m₁, m₂])]
            rfl
        | [a₀, a₁], [b₀, b₁] =>
          rw [hA] at ha_pA; rw [hB] at hb_pB
          have hpwA := hA ▸ hPartA_pw (tetFinset t₀)
          have hpwB := hB ▸ hPartB_pw (tetFinset t₀)
          rcases List.pairwise_cons.mp hpwA with ⟨ha0_lt, _⟩
          rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, _⟩
          have ha01 : a₀ ≠ a₁ := ne_of_lt (ha0_lt a₁ (by simp))
          have hb01 : b₀ ≠ b₁ := ne_of_lt (hb0_lt b₁ (by simp))
          obtain ⟨ha0_t, ha0_X⟩ := (hPartA_mem _ a₀).mp (by rw [hA]; simp)
          obtain ⟨ha1_t, ha1_X⟩ := (hPartA_mem _ a₁).mp (by rw [hA]; simp)
          obtain ⟨hb0_t, hb0_nX⟩ := (hPartB_mem _ b₀).mp (by rw [hB]; simp)
          obtain ⟨hb1_t, hb1_nX⟩ := (hPartB_mem _ b₁).mp (by rw [hB]; simp)
          let m₀₀ := mk {a₀, b₀}; let m₀₁ := mk {a₀, b₁}
          let m₁₀ := mk {a₁, b₀}; let m₁₁ := mk {a₁, b₁}
          have hm00_01 : m₀₀ ≠ m₀₁ := fun h => hb01 ((hCrossEqCross ha0_X hb0_nX ht₀_mem ha0_t hb0_t ha0_X hb1_nX ht₀_mem ha0_t hb1_t).mp h).2
          have hm00_10 : m₀₀ ≠ m₁₀ := fun h => ha01 ((hCrossEqCross ha0_X hb0_nX ht₀_mem ha0_t hb0_t ha1_X hb0_nX ht₀_mem ha1_t hb0_t).mp h).1
          have hm00_11 : m₀₀ ≠ m₁₁ := fun h => ha01 ((hCrossEqCross ha0_X hb0_nX ht₀_mem ha0_t hb0_t ha1_X hb1_nX ht₀_mem ha1_t hb1_t).mp h).1
          have hm01_10 : m₀₁ ≠ m₁₀ := fun h => ha01 ((hCrossEqCross ha0_X hb1_nX ht₀_mem ha0_t hb1_t ha1_X hb0_nX ht₀_mem ha1_t hb0_t).mp h).1
          have hm01_11 : m₀₁ ≠ m₁₁ := fun h => ha01 ((hCrossEqCross ha0_X hb1_nX ht₀_mem ha0_t hb1_t ha1_X hb1_nX ht₀_mem ha1_t hb1_t).mp h).1
          have hm10_11 : m₁₀ ≠ m₁₁ := fun h => hb01 ((hCrossEqCross ha1_X hb0_nX ht₀_mem ha1_t hb0_t ha1_X hb1_nX ht₀_mem ha1_t hb1_t).mp h).2
          by_cases hv01 : v = m₀₁
          · refine ⟨{m₀₀, m₀₁, m₁₁}, ?_, by rw [hv01]; simp, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem (by simp [hm00_01, hm00_11]), Finset.card_pair hm01_11]
            · ext z
              simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
                exists_eq_left, hTetParts_eq ht₀_mem, hA, hB, List.mem_cons, List.not_mem_nil, or_false]
              dsimp only [m₀₀, m₀₁, m₁₁]
              rw [hSupp_mk (hCross_VF ha0_X hb0_nX ht₀_mem ha0_t hb0_t),
                  hSupp_mk (hCross_VF ha0_X hb1_nX ht₀_mem ha0_t hb1_t),
                  hSupp_mk (hCross_VF ha1_X hb1_nX ht₀_mem ha1_t hb1_t)]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
              · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
            · have hs0_01 := (hSingNeCross ha0_X ha0_X hb1_nX ht₀_mem ha0_t hb1_t).symm
              have hs1_01 := (hSingNeCross ha1_X ha0_X hb1_nX ht₀_mem ha0_t hb1_t).symm
              dsimp only [rawEmit]; rw [hA, hB]; dsimp only
              rw [List.filter_cons_of_pos (by
                    rw [decide_eq_true_eq]
                    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl <;> simp [tetFinset, m₀₀, m₀₁, m₁₁]),
                  List.filter_cons_of_neg (by
                    rw [decide_eq_true_eq]; intro hsub
                    have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀₁ _))
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h | h | h | h
                    · exact hs0_01 h
                    · exact hm00_01.symm h
                    · exact hm01_10 h
                    · exact hm01_11 h),
                  List.filter_cons_of_neg (by
                    rw [decide_eq_true_eq]; intro hsub
                    have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀₁ _))
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h | h | h | h
                    · exact hs0_01 h
                    · exact hs1_01 h
                    · exact hm01_10 h
                    · exact hm01_11 h)]
              rfl
          · refine ⟨{m₀₀, m₁₀, m₁₁}, ?_, ?_, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem (by simp [hm00_10, hm00_11]), Finset.card_pair hm10_11]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pA hb_pB
              rcases ha_pA with rfl | rfl <;> rcases hb_pB with rfl | rfl
              · rw [hv_mk]; simp [m₀₀]
              · exact False.elim (hv01 hv_mk)
              · rw [hv_mk]; simp [m₁₀]
              · rw [hv_mk]; simp [m₁₁]
            · ext z
              simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
                exists_eq_left, hTetParts_eq ht₀_mem, hA, hB, List.mem_cons, List.not_mem_nil, or_false]
              dsimp only [m₀₀, m₁₀, m₁₁]
              rw [hSupp_mk (hCross_VF ha0_X hb0_nX ht₀_mem ha0_t hb0_t),
                  hSupp_mk (hCross_VF ha1_X hb0_nX ht₀_mem ha1_t hb0_t),
                  hSupp_mk (hCross_VF ha1_X hb1_nX ht₀_mem ha1_t hb1_t)]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
              · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
            · have hs0_10 := (hSingNeCross ha0_X ha1_X hb0_nX ht₀_mem ha1_t hb0_t).symm
              have hs0_00 := (hSingNeCross ha0_X ha0_X hb0_nX ht₀_mem ha0_t hb0_t).symm
              have hs1_00 := (hSingNeCross ha1_X ha0_X hb0_nX ht₀_mem ha0_t hb0_t).symm
              dsimp only [rawEmit]; rw [hA, hB]; dsimp only
              rw [List.filter_cons_of_neg (by
                    rw [decide_eq_true_eq]; intro hsub
                    have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self m₁₀ _))
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h | h | h | h
                    · exact hs0_10 h
                    · exact hm00_10.symm h
                    · exact hm01_10.symm h
                    · exact hm10_11 h),
                  List.filter_cons_of_pos (by
                    rw [decide_eq_true_eq]
                    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl <;> simp [tetFinset, m₀₀, m₁₀, m₁₁]),
                  List.filter_cons_of_neg (by
                    rw [decide_eq_true_eq]; intro hsub
                    have hm := hsub (Finset.mem_insert_self m₀₀ _)
                    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h | h | h | h
                    · exact hs0_00 h
                    · exact hs1_00 h
                    · exact hm00_10 h
                    · exact hm00_11 h)]
              rfl
        | [], _ => rw [hA] at ha_pA; exact False.elim (List.not_mem_nil ha_pA)
        | _, [] => rw [hB] at hb_pB; exact False.elim (List.not_mem_nil hb_pB)
        | [_], [_] | [_], [_, _] | [_, _], [_] | [_, _, _], [_, _] | [_, _], [_, _, _]
        | [_, _, _], _ :: _ :: _ | _ :: _ :: _, [_, _, _]
        | _ :: _ :: _ :: _ :: _, _ :: _ | _ :: _, _ :: _ :: _ :: _ :: _ =>
          rw [hA, hB] at hlen4; simp at hlen4; try omega
      obtain ⟨f_cut, hf_card, hv_fcut, hf_supp, hf_loc⟩ := hCutLocal
      refine ⟨f_cut, ⟨hf_card, ?_⟩, hv_fcut⟩
      rw [hVtets_emit, hFilterFlatMap, hLengthFlatMap, ← List.sum_toFinset _ hTetsNodup]
      have hEmitLen : ∀ t, ((emit t).filter (fun q => decide (f_cut ⊆ tetFinset q))).length =
          ((rawEmit t).filter (fun q => decide (f_cut ⊆ tetFinset q))).length := by
        intro t; dsimp only [emit]; rw [List.filter_map, List.length_map]
        congr 1; refine List.filter_congr (fun q _ => ?_)
        simp [Function.comp_apply, hOrient_finset]
      rw [Finset.sum_eq_single t₀]
      · rw [hEmitLen t₀, hf_loc]
      · intro t ht_tf hne
        have ht := List.mem_toFinset.mp ht_tf
        rw [hEmitLen t, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro q hq hf_sub
        rw [decide_eq_true_eq] at hf_sub
        have hsub_t : tetFinset t₀ ⊆ tetFinset t := by
          rw [← hf_supp]
          intro z hz; obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
          exact hRawSupp_sub ht q hq u (hf_sub hu) hzu
        have heq_t : tetFinset t₀ = tetFinset t :=
          Finset.eq_of_subset_of_card_le hsub_t (by rw [hTetCard4 t ht, hTetCard4 t₀ ht₀_mem])
        exact hne (hTetFinsetInj ht ht₀_mem heq_t.symm)
      · intro hn; exact False.elim (hn (List.mem_toFinset.mpr ht₀_mem))

    
    let c_ap : Fin V.n := mk {a}
    have hCapNeV : c_ap ≠ v := hSingNeV ha_X₀
    have hStepToApex : ∀ {t}, t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t →
        ∃ u₀_t : Fin V.n,
          (∀ q ∈ rawEmit t, v ∈ tetFinset q → u₀_t ∈ tetFinset q \ {v}) ∧
          (∃ σ ∈ lkTris, u₀_t ∈ σ ∧ c_ap ∈ σ) := by
      intro t ht ha_t hb_t
      have hlen4 : (partA (tetFinset t)).length + (partB (tetFinset t)).length = 4 := by
        rw [hPart_len, hTetCard4 t ht]
      have ha_pA : a ∈ partA (tetFinset t) := (hPartA_mem _ a).mpr ⟨ha_t, ha_X₀⟩
      have hb_pB : b ∈ partB (tetFinset t) := (hPartB_mem _ b).mpr ⟨hb_t, hb_nX₀⟩
      match hA : partA (tetFinset t), hB : partB (tetFinset t) with
      | [a₀], [b₀, b₁, b₂] =>
        rw [hA, List.mem_singleton] at ha_pA; subst ha_pA
        rw [hB] at hb_pB
        refine ⟨c_ap, ?_, ?_⟩
        · intro q hq _
          dsimp only [rawEmit] at hq; rw [hA, hB] at hq; dsimp only at hq
          rw [List.mem_singleton] at hq; subst hq
          exact Finset.mem_sdiff.mpr ⟨by simp [tetFinset, c_ap], Finset.notMem_singleton.mpr hCapNeV⟩
        · let Q := (mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a, b₂})
          have hv_Q : v ∈ tetFinset Q := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_pB
            rcases hb_pB with rfl | rfl | rfl <;> (rw [hv_mk]; simp [tetFinset, Q])
          have hσ_lk : tetFinset Q \ {v} ∈ lkTris :=
            (hMemLkTris _).mpr ⟨t, ht, Q, by dsimp [rawEmit]; rw [hA, hB]; simp [Q], hv_Q, rfl⟩
          have hc_in : c_ap ∈ tetFinset Q \ {v} :=
            Finset.mem_sdiff.mpr ⟨by simp [tetFinset, Q, c_ap], Finset.notMem_singleton.mpr hCapNeV⟩
          exact ⟨tetFinset Q \ {v}, hσ_lk, hc_in, hc_in⟩
      | [a₀, a₁, a₂], [b₀] =>
        rw [hB, List.mem_singleton] at hb_pB; subst hb_pB
        rw [hA] at ha_pA
        obtain ⟨_, ha0_X⟩ := (hPartA_mem _ a₀).mp (by rw [hA]; simp)
        have hu0_ne_v : mk {a₀} ≠ v := hSingNeV ha0_X
        refine ⟨mk {a₀}, ?_, ?_⟩
        · intro q hq _
          dsimp only [rawEmit] at hq; rw [hA, hB] at hq; dsimp only at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;>
            exact Finset.mem_sdiff.mpr ⟨by simp [tetFinset], Finset.notMem_singleton.mpr hu0_ne_v⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pA
          rcases ha_pA with rfl | rfl | rfl
          · let qStar := (mk {a}, mk {a, b}, mk {a₁, b}, mk {a₂, b})
            have hv_q : v ∈ tetFinset qStar := by rw [hv_mk]; simp [tetFinset, qStar]
            have hc_in : mk {a} ∈ tetFinset qStar \ {v} :=
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar], Finset.notMem_singleton.mpr hu0_ne_v⟩
            exact ⟨tetFinset qStar \ {v},
              (hMemLkTris _).mpr ⟨t, ht, qStar, by dsimp [rawEmit]; rw [hA, hB]; simp [qStar], hv_q, rfl⟩,
              hc_in, hc_in⟩
          · let qStar := (mk {a₀}, mk {a}, mk {a, b}, mk {a₂, b})
            have hv_q : v ∈ tetFinset qStar := by rw [hv_mk]; simp [tetFinset, qStar]
            exact ⟨tetFinset qStar \ {v},
              (hMemLkTris _).mpr ⟨t, ht, qStar, by dsimp [rawEmit]; rw [hA, hB]; simp [qStar], hv_q, rfl⟩,
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar], Finset.notMem_singleton.mpr hu0_ne_v⟩,
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar, c_ap], Finset.notMem_singleton.mpr hCapNeV⟩⟩
          · let qStar := (mk {a₀}, mk {a₁}, mk {a}, mk {a, b})
            have hv_q : v ∈ tetFinset qStar := by rw [hv_mk]; simp [tetFinset, qStar]
            exact ⟨tetFinset qStar \ {v},
              (hMemLkTris _).mpr ⟨t, ht, qStar, by dsimp [rawEmit]; rw [hA, hB]; simp [qStar], hv_q, rfl⟩,
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar], Finset.notMem_singleton.mpr hu0_ne_v⟩,
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar, c_ap], Finset.notMem_singleton.mpr hCapNeV⟩⟩
      | [a₀, a₁], [b₀, b₁] =>
        rw [hA] at ha_pA; rw [hB] at hb_pB
        obtain ⟨_, ha0_X⟩ := (hPartA_mem _ a₀).mp (by rw [hA]; simp)
        have hu0_ne_v : mk {a₀} ≠ v := hSingNeV ha0_X
        refine ⟨mk {a₀}, ?_, ?_⟩
        · intro q hq _
          dsimp only [rawEmit] at hq; rw [hA, hB] at hq; dsimp only at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;>
            exact Finset.mem_sdiff.mpr ⟨by simp [tetFinset], Finset.notMem_singleton.mpr hu0_ne_v⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pA hb_pB
          rcases ha_pA with rfl | rfl
          · let qStar := (mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a₁, b₁})
            have hv_q : v ∈ tetFinset qStar := by
              rcases hb_pB with rfl | rfl <;> (rw [hv_mk]; simp [tetFinset, qStar])
            have hc_in : mk {a} ∈ tetFinset qStar \ {v} :=
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar], Finset.notMem_singleton.mpr hu0_ne_v⟩
            exact ⟨tetFinset qStar \ {v},
              (hMemLkTris _).mpr ⟨t, ht, qStar, by dsimp [rawEmit]; rw [hA, hB]; simp [qStar], hv_q, rfl⟩,
              hc_in, hc_in⟩
          · let qStar := (mk {a₀}, mk {a}, mk {a, b₀}, mk {a, b₁})
            have hv_q : v ∈ tetFinset qStar := by
              rcases hb_pB with rfl | rfl <;> (rw [hv_mk]; simp [tetFinset, qStar])
            exact ⟨tetFinset qStar \ {v},
              (hMemLkTris _).mpr ⟨t, ht, qStar, by dsimp [rawEmit]; rw [hA, hB]; simp [qStar], hv_q, rfl⟩,
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar], Finset.notMem_singleton.mpr hu0_ne_v⟩,
              Finset.mem_sdiff.mpr ⟨by simp [tetFinset, qStar, c_ap], Finset.notMem_singleton.mpr hCapNeV⟩⟩
      | [], _ => rw [hA] at ha_pA; exact False.elim (List.not_mem_nil ha_pA)
      | _, [] => rw [hB] at hb_pB; exact False.elim (List.not_mem_nil hb_pB)
      | [_], [_] | [_], [_, _] | [_, _], [_] | [_, _, _], [_, _] | [_, _], [_, _, _]
      | [_, _, _], _ :: _ :: _ | _ :: _ :: _, [_, _, _]
      | _ :: _ :: _ :: _ :: _, _ :: _ | _ :: _, _ :: _ :: _ :: _ :: _ =>
        rw [hA, hB] at hlen4; simp at hlen4; try omega

    have hConnMid : IsSimpleGraphConn lkVerts lkTris := by
      have hWalkApex : ∀ z ∈ lkVerts,
          Relation.ReflTransGen (fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f) z c_ap ∧
          Relation.ReflTransGen (fun x y => ∃ f ∈ lkTris, x ∈ f ∧ y ∈ f) c_ap z := by
        intro z hz
        obtain ⟨_, σ, hσ_lk, hz_σ⟩ := Finset.mem_filter.mp hz
        obtain ⟨t, ht, q, hq, hv_q, rfl⟩ := (hMemLkTris σ).mp hσ_lk
        have hsub_ab : ({a, b} : Finset (Fin K'.n)) ⊆ tetFinset t := by
          rw [← hv_supp]; exact hRawSupp_sub ht q hq v hv_q
        have ha_t : a ∈ tetFinset t := hsub_ab (by simp)
        have hb_t : b ∈ tetFinset t := hsub_ab (by simp)
        obtain ⟨u₀_t, hu0_all, σ_c, hσ_c, hu0_c, hcap_c⟩ := hStepToApex ht ha_t hb_t
        have hu0_q := hu0_all q hq hv_q
        exact ⟨Relation.ReflTransGen.trans
                 (Relation.ReflTransGen.single ⟨tetFinset q \ {v}, hσ_lk, hz_σ, hu0_q⟩)
                 (Relation.ReflTransGen.single ⟨σ_c, hσ_c, hu0_c, hcap_c⟩),
               Relation.ReflTransGen.trans
                 (Relation.ReflTransGen.single ⟨σ_c, hσ_c, hcap_c, hu0_c⟩)
                 (Relation.ReflTransGen.single ⟨tetFinset q \ {v}, hσ_lk, hu0_q, hz_σ⟩)⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨_, _, σ_c, hσ_c, _, hcap_c⟩ := hStepToApex ht₀_mem ha_t₀ hb_t₀
        exact ⟨c_ap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ_c, hσ_c, hcap_c⟩⟩
      · intro z₁ hz₁ z₂ hz₂
        exact Relation.ReflTransGen.trans (hWalkApex z₁ hz₁).1 (hWalkApex z₂ hz₂).2

    
    let ψ_V : Fin V.n → Finset (Fin K'.n) := fun u => vSupp u \ {a, b}
    let ψ_E : Finset (Fin V.n) → Finset (Fin K'.n) := fun c => c.biUnion ψ_V
    let μ : Fin K'.n → Fin V.n := fun w => if w ∈ X₀ then mk {w, b} else mk {a, w}
    let spokeV : Fin K'.n → Finset (Fin V.n) := fun w =>
      if w ∈ X₀ ∧ w < a then {mk {w}, μ w} else {μ w}
    let spokeE : Fin K'.n → Finset (Finset (Fin V.n)) := fun w =>
      if w ∈ X₀ ∧ w < a then {{c_ap, mk {w}}, {mk {w}, μ w}} else {{c_ap, μ w}}

    have hψV_cap : ψ_V c_ap = ∅ := by
      dsimp [ψ_V, c_ap]; rw [hSupp_mk (hSing_VF ha_X₀)]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, h⟩; exact h (Or.inl rfl)

    have hSpokeProps : ∀ {t} {w : Fin K'.n},
        t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t → w ∈ tetFinset t \ {a, b} →
        ψ_V (μ w) = {w} ∧
        (w ∈ X₀ → ψ_V (mk {w}) = {w} ∧ mk {w} ≠ μ w) ∧
        (spokeV w).card = (spokeE w).card := by
      intro t w ht ha_t hb_t hw_η
      obtain ⟨hw_t, hw_not_ab⟩ := Finset.mem_sdiff.mp hw_η
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not_ab
      obtain ⟨hwa, hwb⟩ := hw_not_ab
      have hψ_μ : ψ_V (μ w) = {w} := by
        dsimp only [μ, ψ_V]
        by_cases hwX : w ∈ X₀
        · rw [if_pos hwX, hSupp_mk (hCross_VF hwX hb_nX₀ ht hw_t hb_t)]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun ⟨h1, h2⟩ => h1.resolve_right (fun rfl => h2 (Or.inr rfl))
          · rintro rfl; exact ⟨Or.inl rfl, by simp [hwa, hwb]⟩
        · rw [if_neg hwX, hSupp_mk (hCross_VF ha_X₀ hwX ht ha_t hw_t)]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun ⟨h1, h2⟩ => h1.resolve_left (fun rfl => h2 (Or.inl rfl))
          · rintro rfl; exact ⟨Or.inr rfl, by simp [hwa, hwb]⟩
      have hSingW : w ∈ X₀ → ψ_V (mk {w}) = {w} ∧ mk {w} ≠ μ w := by
        intro hwX
        refine ⟨?_, ?_⟩
        · dsimp only [ψ_V]; rw [hSupp_mk (hSing_VF hwX)]
          ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · exact fun ⟨h1, _⟩ => h1
          · rintro rfl; exact ⟨rfl, by simp [hwa, hwb]⟩
        · dsimp only [μ]; rw [if_pos hwX]
          exact hSingNeCross hwX hwX hb_nX₀ ht hw_t hb_t
      refine ⟨hψ_μ, hSingW, ?_⟩
      dsimp only [spokeV, spokeE]
      by_cases hcond : w ∈ X₀ ∧ w < a
      · rw [if_pos hcond, if_pos hcond]
        obtain ⟨hψ_sw, hsw_ne_μ⟩ := hSingW hcond.1
        have hcap_ne_sw : c_ap ≠ mk {w} := fun h => by
          have := hψV_cap.symm.trans (congrArg ψ_V h |>.trans hψ_sw); simp at this
        have hcap_ne_μ : c_ap ≠ μ w := fun h => by
          have := hψV_cap.symm.trans (congrArg ψ_V h |>.trans hψ_μ); simp at this
        have hpairs_ne : ({c_ap, mk {w}} : Finset _) ≠ {mk {w}, μ w} := by
          intro h; rcases (hPairEqIff hcap_ne_sw).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hcap_ne_sw h1
          · exact hcap_ne_μ h1
        rw [Finset.card_pair hsw_ne_μ,
            Finset.card_insert_of_notMem (by simp [hpairs_ne]), Finset.card_singleton]
      · rw [if_neg hcond, if_neg hcond, Finset.card_singleton, Finset.card_singleton]

    let T_ab := (K'.tets.filter (fun t => decide (a ∈ tetFinset t ∧ b ∈ tetFinset t))).toFinset
    let lkTris_t := fun t =>
      ((rawEmit t).filter (fun q => decide (v ∈ tetFinset q))).map (fun q => tetFinset q \ {v})
    let V_t := fun t => Finset.univ.filter (fun u : Fin V.n => ∃ f ∈ lkTris_t t, u ∈ f)
    let E_t := fun t => (Finset.univ : Finset (Finset (Fin V.n))).filter
      (fun c => c.card = 2 ∧ ∃ f ∈ lkTris_t t, c ⊆ f)
    let η := fun t => tetFinset t \ {a, b}

    have ht₀_Tab : t₀ ∈ T_ab :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht₀_mem, decide_eq_true ⟨ha_t₀, hb_t₀⟩⟩)
    have hTab_ne : T_ab.Nonempty := ⟨t₀, ht₀_Tab⟩

    have hLk_empty_outside : ∀ {t}, t ∈ K'.tets → ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) →
        lkTris_t t = [] := by
      intro t ht hnot
      dsimp only [lkTris_t]
      have hf_nil : (rawEmit t).filter (fun q => decide (v ∈ tetFinset q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq hv_in
        rw [decide_eq_true_eq] at hv_in
        have hsub : ({a, b} : Finset _) ⊆ tetFinset t := hv_supp ▸ hRawSupp_sub ht q hq v hv_in
        exact hnot ⟨hsub (by simp), hsub (by simp)⟩
      rw [hf_nil, List.map_nil]

    have hMemLkTris_Tab : ∀ σ, σ ∈ lkTris ↔ ∃ t ∈ T_ab, σ ∈ lkTris_t t := by
      intro σ
      rw [hMemLkTris σ]
      constructor
      · rintro ⟨t, ht, q, hq, hv_q, rfl⟩
        have hsub : ({a, b} : Finset _) ⊆ tetFinset t := hv_supp ▸ hRawSupp_sub ht q hq v hv_q
        have ht_Tab : t ∈ T_ab :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht, decide_eq_true ⟨hsub (by simp), hsub (by simp)⟩⟩)
        refine ⟨t, ht_Tab, List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hv_q⟩, rfl⟩⟩
      · rintro ⟨t, ht_Tab, hσ_t⟩
        have ht_f := List.mem_toFinset.mp ht_Tab
        obtain ⟨ht, _⟩ := List.mem_filter.mp ht_f
        obtain ⟨q, hq_f, rfl⟩ := List.mem_map.mp hσ_t
        obtain ⟨hq, hv_q⟩ := List.mem_filter.mp hq_f
        exact ⟨t, ht, q, hq, decide_eq_true_eq.mp hv_q, rfl⟩

    have hVerts_eq_biUnion : lkVerts = T_ab.biUnion V_t := by
      ext u; simp only [lkVerts, V_t, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, hMemLkTris_Tab]
      exact ⟨fun ⟨f, ⟨t, ht, hf⟩, hu⟩ => ⟨t, ht, f, hf, hu⟩,
             fun ⟨t, ht, f, hf, hu⟩ => ⟨f, ⟨t, ht, hf⟩, hu⟩⟩

    have hEdges_eq_biUnion : lkEdgesSet = T_ab.biUnion E_t := by
      ext c; simp only [lkEdgesSet, E_t, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, hMemLkTris_Tab]
      exact ⟨fun ⟨hc2, f, ⟨t, ht, hf⟩, hc_f⟩ => ⟨t, ht, hc2, f, hf, hc_f⟩,
             fun ⟨t, ht, hc2, f, hf, hc_f⟩ => ⟨hc2, f, ⟨t, ht, hf⟩, hc_f⟩⟩

    have hTris_len_sum : (lkTris.length : ℤ) = ∑ t ∈ T_ab, ((lkTris_t t).length : ℤ) := by
      have hLenNat : lkTris.length = ∑ t ∈ T_ab, (lkTris_t t).length := by
        dsimp only [lkTris]
        rw [hVtets_emit, hFilterFlatMap, hMapFlatMap, hLengthFlatMap, ← List.sum_toFinset _ hTetsNodup]
        have hCon : ∑ t ∈ K'.tets.toFinset,
            (((emit t).filter (fun q => decide (v ∈ tetFinset q))).map
              (fun q => tetFinset q \ {v})).length =
            ∑ t ∈ K'.tets.toFinset, (lkTris_t t).length :=
          Finset.sum_congr rfl (fun t _ => by rw [hEmitLk_raw t])
        rw [hCon]
        refine (Finset.sum_subset (fun t ht => ?_) (fun t ht hnot => ?_)).symm
        · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp ht)).1
        · have ht_mem := List.mem_toFinset.mp ht
          have hnot_ab : ¬ (a ∈ tetFinset t ∧ b ∈ tetFinset t) := fun hab =>
            hnot (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_mem, decide_eq_true hab⟩))
          rw [hLk_empty_outside ht_mem hnot_ab]; rfl
      rw [hLenNat, Nat.cast_sum]

    have hInj_η : Set.InjOn η ↑T_ab := by
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨ht₁_mem, hab₁⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht₁)
      obtain ⟨ht₂_mem, hab₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht₂)
      rw [decide_eq_true_eq] at hab₁ hab₂
      have hsub₁ : ({a, b} : Finset _) ⊆ tetFinset t₁ :=
        Finset.insert_subset_iff.mpr ⟨hab₁.1, Finset.singleton_subset_iff.mpr hab₁.2⟩
      have hsub₂ : ({a, b} : Finset _) ⊆ tetFinset t₂ :=
        Finset.insert_subset_iff.mpr ⟨hab₂.1, Finset.singleton_subset_iff.mpr hab₂.2⟩
      have htet_eq : tetFinset t₁ = tetFinset t₂ := by
        rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂]
        exact congrArg (· ∪ {a, b}) hEq
      exact hTetFinsetInj ht₁_mem ht₂_mem htet_eq

    have hWrapPair : ∀ {t} {w₁ w₂ : Fin K'.n},
        t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t →
        w₁ ≠ w₂ → η t = {w₁, w₂} →
        ((∀ u ∈ V_t t, ψ_V u = ∅ ∨ ψ_V u = {w₁} ∨ ψ_V u = {w₂} ∨ ψ_V u = {w₁, w₂}) ∧
         (∀ c ∈ E_t t, ψ_E c = ∅ ∨ ψ_E c = {w₁} ∨ ψ_E c = {w₂} ∨ ψ_E c = {w₁, w₂}) ∧
         ((V_t t).filter (fun u => ψ_V u = ∅) = {c_ap} ∧ (E_t t).filter (fun c => ψ_E c = ∅) = ∅) ∧
         ((V_t t).filter (fun u => ψ_V u = {w₁}) = spokeV w₁ ∧
          (E_t t).filter (fun c => ψ_E c = {w₁}) = spokeE w₁) ∧
         ((V_t t).filter (fun u => ψ_V u = {w₂}) = spokeV w₂ ∧
          (E_t t).filter (fun c => ψ_E c = {w₂}) = spokeE w₂) ∧
         (((V_t t).filter (fun u => ψ_V u = {w₁, w₂})).card : ℤ) -
           (((E_t t).filter (fun c => ψ_E c = {w₁, w₂})).card : ℤ) + ((lkTris_t t).length : ℤ) = 0) →
        (η t).card = 2 ∧
        (∀ u ∈ V_t t, ψ_V u = ∅ ∨ (∃ w ∈ η t, ψ_V u = {w}) ∨ ψ_V u = η t) ∧
        (∀ c ∈ E_t t, ψ_E c = ∅ ∨ (∃ w ∈ η t, ψ_E c = {w}) ∨ ψ_E c = η t) ∧
        ((V_t t).filter (fun u => ψ_V u = ∅) = {c_ap} ∧ (E_t t).filter (fun c => ψ_E c = ∅) = ∅) ∧
        (∀ w ∈ η t,
          (V_t t).filter (fun u => ψ_V u = {w}) = spokeV w ∧
          (E_t t).filter (fun c => ψ_E c = {w}) = spokeE w ∧
          (spokeV w).card = (spokeE w).card) ∧
        (((V_t t).filter (fun u => ψ_V u = η t)).card : ℤ) -
          (((E_t t).filter (fun c => ψ_E c = η t)).card : ℤ) + ((lkTris_t t).length : ℤ) = 0 := by
      intro t w₁ w₂ ht ha_t hb_t hw12 hη_eq ⟨hU, hC, hEmp, hW1, hW2, hBal⟩
      have hw1_in : w₁ ∈ η t := hη_eq ▸ Finset.mem_insert_self w₁ {w₂}
      have hw2_in : w₂ ∈ η t := hη_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
      refine ⟨hη_eq ▸ Finset.card_pair hw12, ?_, ?_, hEmp, ?_, by rwa [hη_eq]⟩
      · intro u hu
        rcases hU u hu with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨w₁, hw1_in, h⟩)
        · exact Or.inr (Or.inl ⟨w₂, hw2_in, h⟩)
        · exact Or.inr (Or.inr (hη_eq ▸ h))
      · intro c hc
        rcases hC c hc with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨w₁, hw1_in, h⟩)
        · exact Or.inr (Or.inl ⟨w₂, hw2_in, h⟩)
        · exact Or.inr (Or.inr (hη_eq ▸ h))
      · intro w hw
        have hw_mem : w = w₁ ∨ w = w₂ := by simpa [hη_eq] using hw
        rcases hw_mem with rfl | rfl
        · exact ⟨hW1.1, hW1.2, (hSpokeProps ht ha_t hb_t hw1_in).2.2⟩
        · exact ⟨hW2.1, hW2.2, (hSpokeProps ht ha_t hb_t hw2_in).2.2⟩

    have hLocAll : ∀ t ∈ T_ab,
        (η t).card = 2 ∧
        (∀ u ∈ V_t t, ψ_V u = ∅ ∨ (∃ w ∈ η t, ψ_V u = {w}) ∨ ψ_V u = η t) ∧
        (∀ c ∈ E_t t, ψ_E c = ∅ ∨ (∃ w ∈ η t, ψ_E c = {w}) ∨ ψ_E c = η t) ∧
        ((V_t t).filter (fun u => ψ_V u = ∅) = {c_ap} ∧ (E_t t).filter (fun c => ψ_E c = ∅) = ∅) ∧
        (∀ w ∈ η t,
          (V_t t).filter (fun u => ψ_V u = {w}) = spokeV w ∧
          (E_t t).filter (fun c => ψ_E c = {w}) = spokeE w ∧
          (spokeV w).card = (spokeE w).card) ∧
        (((V_t t).filter (fun u => ψ_V u = η t)).card : ℤ) -
          (((E_t t).filter (fun c => ψ_E c = η t)).card : ℤ) + ((lkTris_t t).length : ℤ) = 0 := by
      intro t ht_Tab
      obtain ⟨ht, hab_dec⟩ := List.mem_filter.mp (List.mem_toFinset.mp ht_Tab)
      obtain ⟨ha_t, hb_t⟩ := decide_eq_true_eq.mp hab_dec
      have hlen4 : (partA (tetFinset t)).length + (partB (tetFinset t)).length = 4 := by
        rw [hPart_len, hTetCard4 t ht]
      have ha_pA : a ∈ partA (tetFinset t) := (hPartA_mem _ a).mpr ⟨ha_t, ha_X₀⟩
      have hb_pB : b ∈ partB (tetFinset t) := (hPartB_mem _ b).mpr ⟨hb_t, hb_nX₀⟩
      have hX_ne_nX : ∀ {x y : Fin K'.n}, x ∈ X₀ → y ∉ X₀ → x ≠ y := fun hx hy h => hy (h ▸ hx)
      match hA : partA (tetFinset t), hB : partB (tetFinset t) with
      | [a₀], [b₀, b₁, b₂] =>
        rw [hA, List.mem_singleton] at ha_pA; subst ha_pA
        rw [hB] at hb_pB
        have hpwB := hB ▸ hPartB_pw (tetFinset t)
        rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, hpwB1⟩
        rcases List.pairwise_cons.mp hpwB1 with ⟨hb1_lt, _⟩
        have hb01 : b₀ ≠ b₁ := ne_of_lt (hb0_lt b₁ (by simp))
        have hb02 : b₀ ≠ b₂ := ne_of_lt (hb0_lt b₂ (by simp))
        have hb12 : b₁ ≠ b₂ := ne_of_lt (hb1_lt b₂ (by simp))
        obtain ⟨hb0_t, hb0_nX⟩ := (hPartB_mem _ b₀).mp (by rw [hB]; simp)
        obtain ⟨hb1_t, hb1_nX⟩ := (hPartB_mem _ b₁).mp (by rw [hB]; simp)
        obtain ⟨hb2_t, hb2_nX⟩ := (hPartB_mem _ b₂).mp (by rw [hB]; simp)
        have htet_set : tetFinset t = {a, b₀, b₁, b₂} := by
          ext z; rw [hTetParts_eq ht, hA, hB]; simp
        have hSp_out : ∀ y : Fin K'.n, y ∉ X₀ → spokeV y = {μ y} ∧ spokeE y = {{c_ap, μ y}} := by
          intro y hy; dsimp [spokeV, spokeE]
          have hn : ¬ (y ∈ X₀ ∧ y < a) := fun h => hy h.1
          rw [if_neg hn, if_neg hn]; exact ⟨rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_pB
        rcases hb_pB with rfl | rfl | rfl
        · 
          have hη_eq : η t = {b₁, b₂} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact False.elim (hne (Or.inl rfl))
              · exact False.elim (hne (Or.inr rfl))
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [(hX_ne_nX ha_X₀ hb1_nX).symm, hb01.symm]⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [(hX_ne_nX ha_X₀ hb2_nX).symm, hb02.symm]⟩
          have hm1_ne_v : mk {a, b₁} ≠ v := fun h => hb01.symm ((hCrossEqV ha_X₀ hb1_nX ht ha_t hb1_t).mp h).2
          have hm2_ne_v : mk {a, b₂} ≠ v := fun h => hb02.symm ((hCrossEqV ha_X₀ hb2_nX ht ha_t hb2_t).mp h).2
          have hLkEq : lkTris_t t = [{c_ap, μ b₁, μ b₂}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil, List.map_singleton]
            rw [hv_mk] at hCapNeV hm1_ne_v hm2_ne_v ⊢
            rw [hTetSdiff1 hCapNeV hm1_ne_v hm2_ne_v]
            dsimp [c_ap, μ]; rw [if_neg hb1_nX, if_neg hb2_nX]
          have h1_in : b₁ ∈ η t := by rw [hη_eq]; simp
          have h2_in : b₂ ∈ η t := by rw [hη_eq]; simp
          have hT := hTpl1 ψ_V c_ap (μ b₁) (μ b₂) b₁ b₂ hb12 hψV_cap
            (hSpokeProps ht ha_t hb_t h1_in).1 (hSpokeProps ht ha_t hb_t h2_in).1
          dsimp only at hT
          rw [← hLkEq, ← (hSp_out b₁ hb1_nX).2, ← (hSp_out b₁ hb1_nX).1,
              ← (hSp_out b₂ hb2_nX).2, ← (hSp_out b₂ hb2_nX).1] at hT
          exact hWrapPair ht ha_t hb_t hb12 hη_eq hT
        · 
          have hη_eq : η t = {b₀, b₂} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact False.elim (hne (Or.inl rfl))
              · exact Or.inl rfl
              · exact False.elim (hne (Or.inr rfl))
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hb01, (hX_ne_nX ha_X₀ hb0_nX).symm]⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hb12.symm, (hX_ne_nX ha_X₀ hb2_nX).symm]⟩
          have hm0_ne_v : mk {a, b₀} ≠ v := fun h => hb01 ((hCrossEqV ha_X₀ hb0_nX ht ha_t hb0_t).mp h).2
          have hm2_ne_v : mk {a, b₂} ≠ v := fun h => hb12.symm ((hCrossEqV ha_X₀ hb2_nX ht ha_t hb2_t).mp h).2
          have hLkEq : lkTris_t t = [{c_ap, μ b₀, μ b₂}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil, List.map_singleton]
            rw [hv_mk] at hCapNeV hm0_ne_v hm2_ne_v ⊢
            rw [hTetSdiff2 hCapNeV hm0_ne_v hm2_ne_v]
            dsimp [c_ap, μ]; rw [if_neg hb0_nX, if_neg hb2_nX]
          have h0_in : b₀ ∈ η t := by rw [hη_eq]; simp
          have h2_in : b₂ ∈ η t := by rw [hη_eq]; simp
          have hT := hTpl1 ψ_V c_ap (μ b₀) (μ b₂) b₀ b₂ hb02 hψV_cap
            (hSpokeProps ht ha_t hb_t h0_in).1 (hSpokeProps ht ha_t hb_t h2_in).1
          dsimp only at hT
          rw [← hLkEq, ← (hSp_out b₀ hb0_nX).2, ← (hSp_out b₀ hb0_nX).1,
              ← (hSp_out b₂ hb2_nX).2, ← (hSp_out b₂ hb2_nX).1] at hT
          exact hWrapPair ht ha_t hb_t hb02 hη_eq hT
        · 
          have hη_eq : η t = {b₀, b₁} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact False.elim (hne (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hne (Or.inr rfl))
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hb02, (hX_ne_nX ha_X₀ hb0_nX).symm]⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [hb12, (hX_ne_nX ha_X₀ hb1_nX).symm]⟩
          have hm0_ne_v : mk {a, b₀} ≠ v := fun h => hb02 ((hCrossEqV ha_X₀ hb0_nX ht ha_t hb0_t).mp h).2
          have hm1_ne_v : mk {a, b₁} ≠ v := fun h => hb12 ((hCrossEqV ha_X₀ hb1_nX ht ha_t hb1_t).mp h).2
          have hLkEq : lkTris_t t = [{c_ap, μ b₀, μ b₁}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil, List.map_singleton]
            rw [hv_mk] at hCapNeV hm0_ne_v hm1_ne_v ⊢
            rw [hTetSdiff3 hCapNeV hm0_ne_v hm1_ne_v]
            dsimp [c_ap, μ]; rw [if_neg hb0_nX, if_neg hb1_nX]
          have h0_in : b₀ ∈ η t := by rw [hη_eq]; simp
          have h1_in : b₁ ∈ η t := by rw [hη_eq]; simp
          have hT := hTpl1 ψ_V c_ap (μ b₀) (μ b₁) b₀ b₁ hb01 hψV_cap
            (hSpokeProps ht ha_t hb_t h0_in).1 (hSpokeProps ht ha_t hb_t h1_in).1
          dsimp only at hT
          rw [← hLkEq, ← (hSp_out b₀ hb0_nX).2, ← (hSp_out b₀ hb0_nX).1,
              ← (hSp_out b₁ hb1_nX).2, ← (hSp_out b₁ hb1_nX).1] at hT
          exact hWrapPair ht ha_t hb_t hb01 hη_eq hT
      | [a₀, a₁, a₂], [b₀] =>
        rw [hB, List.mem_singleton] at hb_pB; subst hb_pB
        rw [hA] at ha_pA
        have hpwA := hA ▸ hPartA_pw (tetFinset t)
        rcases List.pairwise_cons.mp hpwA with ⟨ha0_lt, hpwA1⟩
        rcases List.pairwise_cons.mp hpwA1 with ⟨ha1_lt, _⟩
        have ha01_lt : a₀ < a₁ := ha0_lt a₁ (by simp)
        have ha02_lt : a₀ < a₂ := ha0_lt a₂ (by simp)
        have ha12_lt : a₁ < a₂ := ha1_lt a₂ (by simp)
        have ha01 : a₀ ≠ a₁ := ne_of_lt ha01_lt
        have ha02 : a₀ ≠ a₂ := ne_of_lt ha02_lt
        have ha12 : a₁ ≠ a₂ := ne_of_lt ha12_lt
        obtain ⟨ha0_t, ha0_X⟩ := (hPartA_mem _ a₀).mp (by rw [hA]; simp)
        obtain ⟨ha1_t, ha1_X⟩ := (hPartA_mem _ a₁).mp (by rw [hA]; simp)
        obtain ⟨ha2_t, ha2_X⟩ := (hPartA_mem _ a₂).mp (by rw [hA]; simp)
        have htet_set : tetFinset t = {a₀, a₁, a₂, b} := by
          ext z; rw [hTetParts_eq ht, hA, hB]; simp [or_assoc]
        have hs0_ne_v := hSingNeV ha0_X
        have hs1_ne_v := hSingNeV ha1_X
        have hs2_ne_v := hSingNeV ha2_X
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pA
        rcases ha_pA with rfl | rfl | rfl
        · 
          have hη_eq : η t = {a₁, a₂} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact False.elim (hne (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hne (Or.inr rfl))
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), by simp [ha01.symm, hX_ne_nX ha1_X hb_nX₀]⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [ha02.symm, hX_ne_nX ha2_X hb_nX₀]⟩
          have hm1_ne_v : mk {a₁, b} ≠ v := fun h => ha01.symm ((hCrossEqV ha1_X hb_nX₀ ht ha1_t hb_t).mp h).1
          have hm2_ne_v : mk {a₂, b} ≠ v := fun h => ha02.symm ((hCrossEqV ha2_X hb_nX₀ ht ha2_t hb_t).mp h).1
          have hLkEq : lkTris_t t = [{c_ap, μ a₁, μ a₂}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_neg (by simp [tetFinset, hs0_ne_v.symm, hs1_ne_v.symm, hs2_ne_v.symm, hm2_ne_v.symm]),
                List.filter_cons_of_neg (by simp [tetFinset, hs0_ne_v.symm, hs1_ne_v.symm, hm1_ne_v.symm, hm2_ne_v.symm]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil, List.map_singleton]
            rw [hv_mk] at hs0_ne_v hm1_ne_v hm2_ne_v ⊢
            rw [hTetSdiff1 hs0_ne_v hm1_ne_v hm2_ne_v]
            dsimp [c_ap, μ]; rw [if_pos ha1_X, if_pos ha2_X]
          have h1_in : a₁ ∈ η t := by rw [hη_eq]; simp
          have h2_in : a₂ ∈ η t := by rw [hη_eq]; simp
          have hn1 : ¬ (a₁ ∈ X₀ ∧ a₁ < a) := fun h => lt_asymm ha01_lt h.2
          have hn2 : ¬ (a₂ ∈ X₀ ∧ a₂ < a) := fun h => lt_asymm ha02_lt h.2
          have hsp1 : spokeV a₁ = {μ a₁} ∧ spokeE a₁ = {{c_ap, μ a₁}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn1, if_neg hn1]; exact ⟨rfl, rfl⟩
          have hsp2 : spokeV a₂ = {μ a₂} ∧ spokeE a₂ = {{c_ap, μ a₂}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn2, if_neg hn2]; exact ⟨rfl, rfl⟩
          have hT := hTpl1 ψ_V c_ap (μ a₁) (μ a₂) a₁ a₂ ha12 hψV_cap
            (hSpokeProps ht ha_t hb_t h1_in).1 (hSpokeProps ht ha_t hb_t h2_in).1
          dsimp only at hT
          rw [← hLkEq, ← hsp1.2, ← hsp1.1, ← hsp2.2, ← hsp2.1] at hT
          exact hWrapPair ht ha_t hb_t ha12 hη_eq hT
        · 
          have hη_eq : η t = {a₀, a₂} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact False.elim (hne (Or.inl rfl))
              · exact Or.inr rfl
              · exact False.elim (hne (Or.inr rfl))
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, by simp [ha01, hX_ne_nX ha0_X hb_nX₀]⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [ha12.symm, hX_ne_nX ha2_X hb_nX₀]⟩
          have hm0_ne_v : mk {a₀, b} ≠ v := fun h => ha01 ((hCrossEqV ha0_X hb_nX₀ ht ha0_t hb_t).mp h).1
          have hm2_ne_v : mk {a₂, b} ≠ v := fun h => ha12.symm ((hCrossEqV ha2_X hb_nX₀ ht ha2_t hb_t).mp h).1
          have hLkEq : lkTris_t t = [{mk {a₀}, c_ap, μ a₂}, {mk {a₀}, μ a₀, μ a₂}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_neg (by simp [tetFinset, hs0_ne_v.symm, hs1_ne_v.symm, hs2_ne_v.symm, hm2_ne_v.symm]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil]
            rw [hv_mk] at hs0_ne_v hs1_ne_v hm0_ne_v hm2_ne_v ⊢
            simp only [List.map_cons, List.map_nil,
              hTetSdiff2 hs0_ne_v hs1_ne_v hm2_ne_v, hTetSdiff2 hs0_ne_v hm0_ne_v hm2_ne_v]
            dsimp [c_ap, μ]; rw [if_pos ha0_X, if_pos ha2_X]
          have h0_in : a₀ ∈ η t := by rw [hη_eq]; simp
          have h2_in : a₂ ∈ η t := by rw [hη_eq]; simp
          obtain ⟨hψ_μ0, hSing0, _⟩ := hSpokeProps ht ha_t hb_t h0_in
          obtain ⟨hψ_s0, hs0_ne_μ0⟩ := hSing0 ha0_X
          have hn2 : ¬ (a₂ ∈ X₀ ∧ a₂ < a) := fun h => lt_asymm ha12_lt h.2
          have hsp0 : spokeV a₀ = {mk {a₀}, μ a₀} ∧ spokeE a₀ = {{c_ap, mk {a₀}}, {mk {a₀}, μ a₀}} := by
            dsimp [spokeV, spokeE]; rw [if_pos ⟨ha0_X, ha01_lt⟩, if_pos ⟨ha0_X, ha01_lt⟩]; exact ⟨rfl, rfl⟩
          have hsp2 : spokeV a₂ = {μ a₂} ∧ spokeE a₂ = {{c_ap, μ a₂}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn2, if_neg hn2]; exact ⟨rfl, rfl⟩
          have hT := hTpl2 ψ_V c_ap (mk {a₀}) (μ a₀) (μ a₂) a₀ a₂ (lkTris_t t) ha02 hψV_cap
            hψ_s0 hψ_μ0 hs0_ne_μ0 (hSpokeProps ht ha_t hb_t h2_in).1 (Or.inl hLkEq)
          dsimp only at hT
          rw [← hsp0.2, ← hsp0.1, ← hsp2.2, ← hsp2.1] at hT
          exact hWrapPair ht ha_t hb_t ha02 hη_eq hT
        · 
          have hη_eq : η t = {a₀, a₁} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hne (Or.inl rfl))
              · exact False.elim (hne (Or.inr rfl))
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, by simp [ha02, hX_ne_nX ha0_X hb_nX₀]⟩
              · exact ⟨Or.inr (Or.inl rfl), by simp [ha12, hX_ne_nX ha1_X hb_nX₀]⟩
          have hm0_ne_v : mk {a₀, b} ≠ v := fun h => ha02 ((hCrossEqV ha0_X hb_nX₀ ht ha0_t hb_t).mp h).1
          have hm1_ne_v : mk {a₁, b} ≠ v := fun h => ha12 ((hCrossEqV ha1_X hb_nX₀ ht ha1_t hb_t).mp h).1
          have hLkEq : lkTris_t t =
              [{mk {a₀}, mk {a₁}, c_ap}, {mk {a₀}, mk {a₁}, μ a₁}, {mk {a₀}, μ a₀, μ a₁}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil]
            rw [hv_mk] at hs0_ne_v hs1_ne_v hs2_ne_v hm0_ne_v hm1_ne_v ⊢
            simp only [List.map_cons, List.map_nil,
              hTetSdiff3 hs0_ne_v hs1_ne_v hs2_ne_v,
              hTetSdiff3 hs0_ne_v hs1_ne_v hm1_ne_v,
              hTetSdiff3 hs0_ne_v hm0_ne_v hm1_ne_v]
            dsimp [c_ap, μ]; rw [if_pos ha0_X, if_pos ha1_X]
          have h0_in : a₀ ∈ η t := by rw [hη_eq]; simp
          have h1_in : a₁ ∈ η t := by rw [hη_eq]; simp
          obtain ⟨hψ_μ0, hSing0, _⟩ := hSpokeProps ht ha_t hb_t h0_in
          obtain ⟨hψ_s0, hs0_ne_μ0⟩ := hSing0 ha0_X
          obtain ⟨hψ_μ1, hSing1, _⟩ := hSpokeProps ht ha_t hb_t h1_in
          obtain ⟨hψ_s1, hs1_ne_μ1⟩ := hSing1 ha1_X
          have hsp0 : spokeV a₀ = {mk {a₀}, μ a₀} ∧ spokeE a₀ = {{c_ap, mk {a₀}}, {mk {a₀}, μ a₀}} := by
            dsimp [spokeV, spokeE]; rw [if_pos ⟨ha0_X, ha02_lt⟩, if_pos ⟨ha0_X, ha02_lt⟩]; exact ⟨rfl, rfl⟩
          have hsp1 : spokeV a₁ = {mk {a₁}, μ a₁} ∧ spokeE a₁ = {{c_ap, mk {a₁}}, {mk {a₁}, μ a₁}} := by
            dsimp [spokeV, spokeE]; rw [if_pos ⟨ha1_X, ha12_lt⟩, if_pos ⟨ha1_X, ha12_lt⟩]; exact ⟨rfl, rfl⟩
          have hT := hTpl4 ψ_V c_ap (mk {a₀}) (μ a₀) (mk {a₁}) (μ a₁) a₀ a₁ ha01 hψV_cap
            hψ_s0 hψ_μ0 hs0_ne_μ0 hψ_s1 hψ_μ1 hs1_ne_μ1
          dsimp only at hT
          rw [← hLkEq, ← hsp0.2, ← hsp0.1, ← hsp1.2, ← hsp1.1] at hT
          exact hWrapPair ht ha_t hb_t ha01 hη_eq hT
      | [a₀, a₁], [b₀, b₁] =>
        rw [hA] at ha_pA; rw [hB] at hb_pB
        have hpwA := hA ▸ hPartA_pw (tetFinset t)
        have hpwB := hB ▸ hPartB_pw (tetFinset t)
        rcases List.pairwise_cons.mp hpwA with ⟨ha0_lt, _⟩
        rcases List.pairwise_cons.mp hpwB with ⟨hb0_lt, _⟩
        have ha01_lt : a₀ < a₁ := ha0_lt a₁ (by simp)
        have hb01_lt : b₀ < b₁ := hb0_lt b₁ (by simp)
        have ha01 : a₀ ≠ a₁ := ne_of_lt ha01_lt
        have hb01 : b₀ ≠ b₁ := ne_of_lt hb01_lt
        obtain ⟨ha0_t, ha0_X⟩ := (hPartA_mem _ a₀).mp (by rw [hA]; simp)
        obtain ⟨ha1_t, ha1_X⟩ := (hPartA_mem _ a₁).mp (by rw [hA]; simp)
        obtain ⟨hb0_t, hb0_nX⟩ := (hPartB_mem _ b₀).mp (by rw [hB]; simp)
        obtain ⟨hb1_t, hb1_nX⟩ := (hPartB_mem _ b₁).mp (by rw [hB]; simp)
        have htet_set : tetFinset t = {a₀, a₁, b₀, b₁} := by
          ext z; rw [hTetParts_eq ht, hA, hB]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        have hs0_ne_v := hSingNeV ha0_X
        have hs1_ne_v := hSingNeV ha1_X
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_pA hb_pB
        rcases ha_pA with rfl | rfl <;> rcases hb_pB with rfl | rfl
        · 
          have ha1b1 : a₁ ≠ b₁ := hX_ne_nX ha1_X hb1_nX
          have hη_eq : η t = {a₁, b₁} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact False.elim (hne (Or.inl rfl))
              · exact Or.inl rfl
              · exact False.elim (hne (Or.inr rfl))
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), by simp [ha01.symm, hX_ne_nX ha1_X hb0_nX]⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hb01.symm, (hX_ne_nX ha0_X hb1_nX).symm]⟩
          have hm01_ne_v : mk {a, b₁} ≠ v := fun h => hb01.symm ((hCrossEqV ha0_X hb1_nX ht ha0_t hb1_t).mp h).2
          have hm10_ne_v : mk {a₁, b} ≠ v := fun h => ha01.symm ((hCrossEqV ha1_X hb0_nX ht ha1_t hb0_t).mp h).1
          have hm11_ne_v : mk {a₁, b₁} ≠ v := fun h => ha01.symm ((hCrossEqV ha1_X hb1_nX ht ha1_t hb1_t).mp h).1
          have hLkEq : lkTris_t t = [{c_ap, μ b₁, mk {a₁, b₁}}, {c_ap, μ a₁, mk {a₁, b₁}}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_neg (by simp [tetFinset, hs0_ne_v.symm, hs1_ne_v.symm, hm10_ne_v.symm, hm11_ne_v.symm]),
                List.filter_nil]
            rw [hv_mk] at hs0_ne_v hm01_ne_v hm10_ne_v hm11_ne_v ⊢
            simp only [List.map_cons, List.map_nil,
              hTetSdiff1 hs0_ne_v hm01_ne_v hm11_ne_v,
              hTetSdiff1 hs0_ne_v hm10_ne_v hm11_ne_v]
            dsimp [c_ap, μ]; rw [if_neg hb1_nX, if_pos ha1_X]
          have hψ_r : ψ_V (mk {a₁, b₁}) = {a₁, b₁} := by
            dsimp [ψ_V]; rw [hSupp_mk (hCross_VF ha1_X hb1_nX ht ha1_t hb1_t)]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun ⟨h1, _⟩ => h1
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, by simp [ha01.symm, hX_ne_nX ha1_X hb0_nX]⟩
              · exact ⟨Or.inr rfl, by simp [hb01.symm, (hX_ne_nX ha0_X hb1_nX).symm]⟩
          have h1_in : a₁ ∈ η t := by rw [hη_eq]; simp
          have h2_in : b₁ ∈ η t := by rw [hη_eq]; simp
          have hn1 : ¬ (a₁ ∈ X₀ ∧ a₁ < a) := fun h => lt_asymm ha01_lt h.2
          have hn2 : ¬ (b₁ ∈ X₀ ∧ b₁ < a) := fun h => hb1_nX h.1
          have hsp1 : spokeV a₁ = {μ a₁} ∧ spokeE a₁ = {{c_ap, μ a₁}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn1, if_neg hn1]; exact ⟨rfl, rfl⟩
          have hsp2 : spokeV b₁ = {μ b₁} ∧ spokeE b₁ = {{c_ap, μ b₁}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn2, if_neg hn2]; exact ⟨rfl, rfl⟩
          have hT := hTpl3 ψ_V c_ap (μ a₁) (μ b₁) (mk {a₁, b₁}) a₁ b₁ ha1b1 hψV_cap
            (hSpokeProps ht ha_t hb_t h1_in).1 (hSpokeProps ht ha_t hb_t h2_in).1 hψ_r
          dsimp only at hT
          rw [← hLkEq, ← hsp1.2, ← hsp1.1, ← hsp2.2, ← hsp2.1] at hT
          exact hWrapPair ht ha_t hb_t ha1b1 hη_eq hT
        · 
          have ha1b0 : a₁ ≠ b₀ := hX_ne_nX ha1_X hb0_nX
          have hη_eq : η t = {a₁, b₀} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact False.elim (hne (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hne (Or.inr rfl))
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), by simp [ha01.symm, hX_ne_nX ha1_X hb1_nX]⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [hb01, (hX_ne_nX ha0_X hb0_nX).symm]⟩
          have hm00_ne_v : mk {a, b₀} ≠ v := fun h => hb01 ((hCrossEqV ha0_X hb0_nX ht ha0_t hb0_t).mp h).2
          have hm10_ne_v : mk {a₁, b₀} ≠ v := fun h => ha01.symm ((hCrossEqV ha1_X hb0_nX ht ha1_t hb0_t).mp h).1
          have hm11_ne_v : mk {a₁, b} ≠ v := fun h => ha01.symm ((hCrossEqV ha1_X hb1_nX ht ha1_t hb1_t).mp h).1
          have hLkEq : lkTris_t t = [{c_ap, μ a₁, μ b₀}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_neg (by simp [tetFinset, hs0_ne_v.symm, hm00_ne_v.symm, hm10_ne_v.symm, hm11_ne_v.symm]),
                List.filter_cons_of_neg (by simp [tetFinset, hs0_ne_v.symm, hs1_ne_v.symm, hm10_ne_v.symm, hm11_ne_v.symm]),
                List.filter_nil, List.map_singleton]
            rw [hv_mk] at hs0_ne_v hm00_ne_v hm11_ne_v ⊢
            rw [hTetSdiff2 hs0_ne_v hm00_ne_v hm11_ne_v]
            dsimp [c_ap, μ]; rw [if_pos ha1_X, if_neg hb0_nX, Finset.pair_comm (mk {a, b₀}) (mk {a₁, b})]
          have h1_in : a₁ ∈ η t := by rw [hη_eq]; simp
          have h2_in : b₀ ∈ η t := by rw [hη_eq]; simp
          have hn1 : ¬ (a₁ ∈ X₀ ∧ a₁ < a) := fun h => lt_asymm ha01_lt h.2
          have hn2 : ¬ (b₀ ∈ X₀ ∧ b₀ < a) := fun h => hb0_nX h.1
          have hsp1 : spokeV a₁ = {μ a₁} ∧ spokeE a₁ = {{c_ap, μ a₁}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn1, if_neg hn1]; exact ⟨rfl, rfl⟩
          have hsp2 : spokeV b₀ = {μ b₀} ∧ spokeE b₀ = {{c_ap, μ b₀}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn2, if_neg hn2]; exact ⟨rfl, rfl⟩
          have hT := hTpl1 ψ_V c_ap (μ a₁) (μ b₀) a₁ b₀ ha1b0 hψV_cap
            (hSpokeProps ht ha_t hb_t h1_in).1 (hSpokeProps ht ha_t hb_t h2_in).1
          dsimp only at hT
          rw [← hLkEq, ← hsp1.2, ← hsp1.1, ← hsp2.2, ← hsp2.1] at hT
          exact hWrapPair ht ha_t hb_t ha1b0 hη_eq hT
        · 
          have ha0b1 : a₀ ≠ b₁ := hX_ne_nX ha0_X hb1_nX
          have hη_eq : η t = {a₀, b₁} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact False.elim (hne (Or.inl rfl))
              · exact False.elim (hne (Or.inr rfl))
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, by simp [ha01, hX_ne_nX ha0_X hb0_nX]⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hb01.symm, (hX_ne_nX ha1_X hb1_nX).symm]⟩
          have hm00_ne_v : mk {a₀, b} ≠ v := fun h => ha01 ((hCrossEqV ha0_X hb0_nX ht ha0_t hb0_t).mp h).1
          have hm01_ne_v : mk {a₀, b₁} ≠ v := fun h => ha01 ((hCrossEqV ha0_X hb1_nX ht ha0_t hb1_t).mp h).1
          have hm11_ne_v : mk {a, b₁} ≠ v := fun h => hb01.symm ((hCrossEqV ha1_X hb1_nX ht ha1_t hb1_t).mp h).2
          have hLkEq : lkTris_t t = [{mk {a₀}, μ a₀, μ b₁}, {mk {a₀}, c_ap, μ b₁}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_neg (by simp [tetFinset, hs0_ne_v.symm, hm00_ne_v.symm, hm01_ne_v.symm, hm11_ne_v.symm]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil]
            rw [hv_mk] at hs0_ne_v hs1_ne_v hm00_ne_v hm11_ne_v ⊢
            simp only [List.map_cons, List.map_nil,
              hTetSdiff2 hs0_ne_v hm00_ne_v hm11_ne_v,
              hTetSdiff2 hs0_ne_v hs1_ne_v hm11_ne_v]
            dsimp [c_ap, μ]; rw [if_pos ha0_X, if_neg hb1_nX]
          have h1_in : a₀ ∈ η t := by rw [hη_eq]; simp
          have h2_in : b₁ ∈ η t := by rw [hη_eq]; simp
          obtain ⟨hψ_μ0, hSing0, _⟩ := hSpokeProps ht ha_t hb_t h1_in
          obtain ⟨hψ_s0, hs0_ne_μ0⟩ := hSing0 ha0_X
          have hn2 : ¬ (b₁ ∈ X₀ ∧ b₁ < a) := fun h => hb1_nX h.1
          have hsp1 : spokeV a₀ = {mk {a₀}, μ a₀} ∧ spokeE a₀ = {{c_ap, mk {a₀}}, {mk {a₀}, μ a₀}} := by
            dsimp [spokeV, spokeE]; rw [if_pos ⟨ha0_X, ha01_lt⟩, if_pos ⟨ha0_X, ha01_lt⟩]; exact ⟨rfl, rfl⟩
          have hsp2 : spokeV b₁ = {μ b₁} ∧ spokeE b₁ = {{c_ap, μ b₁}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn2, if_neg hn2]; exact ⟨rfl, rfl⟩
          have hT := hTpl2 ψ_V c_ap (mk {a₀}) (μ a₀) (μ b₁) a₀ b₁ (lkTris_t t) ha0b1 hψV_cap
            hψ_s0 hψ_μ0 hs0_ne_μ0 (hSpokeProps ht ha_t hb_t h2_in).1 (Or.inr hLkEq)
          dsimp only at hT
          rw [← hsp1.2, ← hsp1.1, ← hsp2.2, ← hsp2.1] at hT
          exact hWrapPair ht ha_t hb_t ha0b1 hη_eq hT
        · 
          have ha0b0 : a₀ ≠ b₀ := hX_ne_nX ha0_X hb0_nX
          have hη_eq : η t = {a₀, b₀} := by
            ext z; simp only [η, htet_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
              · exact Or.inl rfl
              · exact False.elim (hne (Or.inl rfl))
              · exact Or.inr rfl
              · exact False.elim (hne (Or.inr rfl))
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, by simp [ha01, hX_ne_nX ha0_X hb1_nX]⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [hb01, (hX_ne_nX ha1_X hb0_nX).symm]⟩
          have hm00_ne_v : mk {a₀, b₀} ≠ v := fun h => ha01 ((hCrossEqV ha0_X hb0_nX ht ha0_t hb0_t).mp h).1
          have hm01_ne_v : mk {a₀, b} ≠ v := fun h => ha01 ((hCrossEqV ha0_X hb1_nX ht ha0_t hb1_t).mp h).1
          have hm10_ne_v : mk {a, b₀} ≠ v := fun h => hb01 ((hCrossEqV ha1_X hb0_nX ht ha1_t hb0_t).mp h).2
          have hLkEq : lkTris_t t =
              [{mk {a₀}, mk {a₀, b₀}, μ a₀}, {mk {a₀}, mk {a₀, b₀}, μ b₀}, {mk {a₀}, c_ap, μ b₀}] := by
            dsimp only [lkTris_t, rawEmit]; rw [hA, hB]; dsimp only
            rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_cons_of_pos (by rw [decide_eq_true_eq, hv_mk]; simp [tetFinset]),
                List.filter_nil]
            rw [hv_mk] at hs0_ne_v hs1_ne_v hm00_ne_v hm01_ne_v hm10_ne_v ⊢
            simp only [List.map_cons, List.map_nil,
              hTetSdiff3 hs0_ne_v hm00_ne_v hm01_ne_v,
              hTetSdiff3 hs0_ne_v hm00_ne_v hm10_ne_v,
              hTetSdiff3 hs0_ne_v hs1_ne_v hm10_ne_v]
            dsimp [c_ap, μ]; rw [if_pos ha0_X, if_neg hb0_nX]
          have hψ_r : ψ_V (mk {a₀, b₀}) = {a₀, b₀} := by
            dsimp [ψ_V]; rw [hSupp_mk (hCross_VF ha0_X hb0_nX ht ha0_t hb0_t)]
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun ⟨h1, _⟩ => h1
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, by simp [ha01, hX_ne_nX ha0_X hb1_nX]⟩
              · exact ⟨Or.inr rfl, by simp [hb01, (hX_ne_nX ha1_X hb0_nX).symm]⟩
          have h1_in : a₀ ∈ η t := by rw [hη_eq]; simp
          have h2_in : b₀ ∈ η t := by rw [hη_eq]; simp
          obtain ⟨hψ_μ0, hSing0, _⟩ := hSpokeProps ht ha_t hb_t h1_in
          obtain ⟨hψ_s0, hs0_ne_μ0⟩ := hSing0 ha0_X
          have hn2 : ¬ (b₀ ∈ X₀ ∧ b₀ < a) := fun h => hb0_nX h.1
          have hsp1 : spokeV a₀ = {mk {a₀}, μ a₀} ∧ spokeE a₀ = {{c_ap, mk {a₀}}, {mk {a₀}, μ a₀}} := by
            dsimp [spokeV, spokeE]; rw [if_pos ⟨ha0_X, ha01_lt⟩, if_pos ⟨ha0_X, ha01_lt⟩]; exact ⟨rfl, rfl⟩
          have hsp2 : spokeV b₀ = {μ b₀} ∧ spokeE b₀ = {{c_ap, μ b₀}} := by
            dsimp [spokeV, spokeE]; rw [if_neg hn2, if_neg hn2]; exact ⟨rfl, rfl⟩
          have hT := hTpl5 ψ_V c_ap (mk {a₀}) (μ a₀) (μ b₀) (mk {a₀, b₀}) a₀ b₀ ha0b0 hψV_cap
            hψ_s0 hψ_μ0 hs0_ne_μ0 (hSpokeProps ht ha_t hb_t h2_in).1 hψ_r
          dsimp only at hT
          rw [← hLkEq, ← hsp1.2, ← hsp1.1, ← hsp2.2, ← hsp2.1] at hT
          exact hWrapPair ht ha_t hb_t ha0b0 hη_eq hT
      | [], _ => rw [hA] at ha_pA; exact False.elim (List.not_mem_nil ha_pA)
      | _, [] => rw [hB] at hb_pB; exact False.elim (List.not_mem_nil hb_pB)
      | [_], [_] | [_], [_, _] | [_, _], [_] | [_, _, _], [_, _] | [_, _], [_, _, _]
      | [_, _, _], _ :: _ :: _ | _ :: _ :: _, [_, _, _]
      | _ :: _ :: _ :: _ :: _, _ :: _ | _ :: _, _ :: _ :: _ :: _ :: _ =>
        rw [hA, hB] at hlen4; simp at hlen4; try omega

    have hMidChi : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 := by
      rw [hVerts_eq_biUnion, hEdges_eq_biUnion, hTris_len_sum]
      exact hConeEulerAbstract T_ab V_t E_t (fun t => (lkTris_t t).length) η ψ_V ψ_E
        c_ap spokeV spokeE hTab_ne hInj_η hLocAll

    exact ⟨hConnMid, fun _ => hMidChi, fun hnB => absurd hExBdry hnB⟩

