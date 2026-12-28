import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.ZeroHandle.Part005

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_trunc_nhd_cross_half_edge_lk_subdiv : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n),
      IsValidZHLoopMan3 M_carr M_bdry K' →
      let V := zhTruncMan m K' f'
      let X₀ := zhTruncX0 m K' f'
      let mk : Finset (Fin K'.n) → Fin V.n := zhTruncMkVert m K' f'
      ∀ a b : Fin K'.n, a ∈ X₀ → b ∉ X₀ →
        ({a, b} : Finset (Fin K'.n)) ∈ zhTruncVertFinset m K' f' →
        let e : Finset (Fin V.n) := {mk {a}, mk {a, b}}
        let e₀ : Finset (Fin K'.n) := {a, b}
        V.isSimplexOf e →
        let lkEdges₀ := (K'.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
        let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        ∃ (ι : Fin K'.n → Fin V.n) (Sub : Finset (Fin K'.n) → Prop)
          (emit : Finset (Fin K'.n) → List (Finset (Fin V.n))),
          IsOneDimLinkSubdiv lkEdges₀ lkEdges ι Sub mk emit :=
by
  have hTetSwap : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₂, x₁, x₃} : Finset α) = {x₀, x₁, x₂, x₃} :=
    fun x₀ x₁ x₂ x₃ => congrArg (insert x₀) (Finset.insert_comm x₂ x₁ {x₃})
  have hPerm_wuvw : ∀ {α : Type} [DecidableEq α] (u v w₁ w₂ : α),
      ({w₁, u, v, w₂} : Finset α) = {u, v, w₁, w₂} := by
    intro α _ u v w₁ w₂
    rw [Finset.insert_comm w₁ u, Finset.insert_comm w₁ v]
  have hPerm_wuwv : ∀ {α : Type} [DecidableEq α] (u v w₁ w₂ : α),
      ({w₁, u, w₂, v} : Finset α) = {u, v, w₁, w₂} := by
    intro α _ u v w₁ w₂
    rw [Finset.pair_comm w₂ v, Finset.insert_comm w₁ u, Finset.insert_comm w₁ v]
  have hPerm_wwuv : ∀ {α : Type} [DecidableEq α] (u v w₁ w₂ : α),
      ({w₁, w₂, u, v} : Finset α) = {u, v, w₁, w₂} := by
    intro α _ u v w₁ w₂
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hSubAndSdiff : ∀ {α : Type} [DecidableEq α] {S : Finset α} {u v w₁ w₂ : α},
      S = {u, v, w₁, w₂} → w₁ ≠ u → w₁ ≠ v → w₂ ≠ u → w₂ ≠ v →
      decide (({u, v} : Finset α) ⊆ S) = true ∧ S \ {u, v} = {w₁, w₂} := by
    rintro α _ S u v w₁ w₂ rfl hw₁u hw₁v hw₂u hw₂v
    refine ⟨decide_eq_true (fun z hz => ?_), ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnu, hnv⟩
        · exact absurd rfl hnu
        · exact absurd rfl hnv
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hw₁u, hw₁v⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw₂u, hw₂v⟩
  have hNotMem4 : ∀ {α : Type} [DecidableEq α] {z x₀ x₁ x₂ x₃ : α},
      z ≠ x₀ → z ≠ x₁ → z ≠ x₂ → z ≠ x₃ → z ∉ ({x₀, x₁, x₂, x₃} : Finset α) := by
    intro α _ z x₀ x₁ x₂ x₃ h₀ h₁ h₂ h₃ hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h₀ rfl
    · exact h₁ rfl
    · exact h₂ rfl
    · exact h₃ rfl
  have hNotSubLeft : ∀ {α : Type} [DecidableEq α] {S : Finset α} {u v : α},
      u ∉ S → decide (({u, v} : Finset α) ⊆ S) = false := by
    intro α _ S u v hu
    exact decide_eq_false (fun h => hu (h (Finset.mem_insert_self u {v})))
  have hNotSubRight : ∀ {α : Type} [DecidableEq α] {S : Finset α} {u v : α},
      v ∉ S → decide (({u, v} : Finset α) ⊆ S) = false := by
    intro α _ S u v hv
    exact decide_eq_false (fun h => hv (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))))
  have hSingSdiff2 : ∀ {α : Type} [DecidableEq α] {w a b : α},
      w ≠ a → w ≠ b → ({w} : Finset α) \ {a, b} = {w} := by
    intro α _ w a b hwa hwb
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hwa, h ▸ hwb⟩⟩
  have hPairSdiffRight : ∀ {α : Type} [DecidableEq α] {w a b : α},
      w ≠ a → w ≠ b → ({w, b} : Finset α) \ {a, b} = {w} := by
    intro α _ w a b hwa hwb
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | rfl, _, hzb⟩
      · rfl
      · exact absurd rfl hzb
    · rintro rfl
      exact ⟨Or.inl rfl, hwa, hwb⟩
  have hPairSdiffLeft : ∀ {α : Type} [DecidableEq α] {w a b : α},
      w ≠ a → w ≠ b → ({a, w} : Finset α) \ {a, b} = {w} := by
    intro α _ w a b hwa hwb
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | rfl, hza, _⟩
      · exact absurd rfl hza
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hwa, hwb⟩
  have hSort1 : ∀ {n : ℕ} {L : List (Fin n)} {x₀ : Fin n},
      L.Pairwise (· < ·) → (∀ v, v ∈ L ↔ v = x₀) → L = [x₀] := by
    intro n L x₀ hP hM
    rcases L with _ | ⟨y₀, tl⟩
    · exact absurd ((hM x₀).mpr rfl) List.not_mem_nil
    · have hy₀ : y₀ = x₀ := (hM y₀).mp List.mem_cons_self
      subst hy₀
      rcases tl with _ | ⟨y₁, tl'⟩
      · rfl
      · exfalso
        have hy₁ : y₁ = y₀ := (hM y₁).mp (List.mem_cons_of_mem y₀ List.mem_cons_self)
        have hlt : y₀ < y₁ := (List.pairwise_cons.mp hP).1 y₁ List.mem_cons_self
        exact lt_irrefl y₀ (hy₁ ▸ hlt)
  have hSort2 : ∀ {n : ℕ} {L : List (Fin n)} {x₀ x₁ : Fin n},
      L.Pairwise (· < ·) → x₀ < x₁ → (∀ v, v ∈ L ↔ v = x₀ ∨ v = x₁) → L = [x₀, x₁] := by
    intro n L x₀ x₁ hP h01 hM
    rcases L with _ | ⟨y₀, tl⟩
    · exact absurd ((hM x₀).mpr (Or.inl rfl)) List.not_mem_nil
    · obtain ⟨hhd, hP_tl⟩ := List.pairwise_cons.mp hP
      have hy₀ : y₀ = x₀ := by
        rcases List.mem_cons.mp ((hM x₀).mpr (Or.inl rfl)) with hEq | hx₀_tl
        · exact hEq.symm
        · exfalso
          have hlt := hhd x₀ hx₀_tl
          rcases (hM y₀).mp List.mem_cons_self with rfl | rfl
          · exact lt_irrefl _ hlt
          · exact lt_asymm h01 hlt
      subst hy₀
      refine congrArg (y₀ :: ·) (hSort1 hP_tl (fun v => ⟨fun hv => ?_, fun hv => ?_⟩))
      · rcases (hM v).mp (List.mem_cons_of_mem y₀ hv) with rfl | rfl
        · exact absurd (hhd _ hv) (lt_irrefl _)
        · rfl
      · subst hv
        rcases List.mem_cons.mp ((hM v).mpr (Or.inr rfl)) with hEq | hIn
        · exact absurd hEq (ne_of_gt h01)
        · exact hIn
  have hSort3 : ∀ {n : ℕ} {L : List (Fin n)} {x₀ x₁ x₂ : Fin n},
      L.Pairwise (· < ·) → x₀ < x₁ → x₁ < x₂ →
      (∀ v, v ∈ L ↔ v = x₀ ∨ v = x₁ ∨ v = x₂) → L = [x₀, x₁, x₂] := by
    intro n L x₀ x₁ x₂ hP h01 h12 hM
    have h02 : x₀ < x₂ := lt_trans h01 h12
    rcases L with _ | ⟨y₀, tl⟩
    · exact absurd ((hM x₀).mpr (Or.inl rfl)) List.not_mem_nil
    · obtain ⟨hhd, hP_tl⟩ := List.pairwise_cons.mp hP
      have hy₀ : y₀ = x₀ := by
        rcases List.mem_cons.mp ((hM x₀).mpr (Or.inl rfl)) with hEq | hx₀_tl
        · exact hEq.symm
        · exfalso
          have hlt := hhd x₀ hx₀_tl
          rcases (hM y₀).mp List.mem_cons_self with rfl | rfl | rfl
          · exact lt_irrefl _ hlt
          · exact lt_asymm h01 hlt
          · exact lt_asymm h02 hlt
      subst hy₀
      refine congrArg (y₀ :: ·) (hSort2 hP_tl h12 (fun v => ⟨fun hv => ?_, fun hv => ?_⟩))
      · rcases (hM v).mp (List.mem_cons_of_mem y₀ hv) with rfl | rfl | rfl
        · exact absurd (hhd _ hv) (lt_irrefl _)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hv with rfl | rfl
        · rcases List.mem_cons.mp ((hM v).mpr (Or.inr (Or.inl rfl))) with hEq | hIn
          · exact absurd hEq (ne_of_gt h01)
          · exact hIn
        · rcases List.mem_cons.mp ((hM v).mpr (Or.inr (Or.inr rfl))) with hEq | hIn
          · exact absurd hEq (ne_of_gt h02)
          · exact hIn
  have hList3Set : ∀ {n : ℕ} {L : List (Fin n)} {z₀ z₁ z₂ : Fin n},
      L.Nodup → z₀ ≠ z₁ → z₀ ≠ z₂ → z₁ ≠ z₂ →
      (∀ v, v ∈ L ↔ v = z₀ ∨ v = z₁ ∨ v = z₂) →
      ∃ b₀ b₁ b₂ : Fin n, L = [b₀, b₁, b₂] ∧ ({b₀, b₁, b₂} : Finset (Fin n)) = {z₀, z₁, z₂} := by
    intro n L z₀ z₁ z₂ hNod h01 h02 h12 hM
    have hTF : L.toFinset = {z₀, z₁, z₂} := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, hM]
    have hCard : ({z₀, z₁, z₂} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, h02⟩
    have hLen : L.length = 3 := by
      rw [← List.toFinset_card_of_nodup hNod, hTF, hCard]
    rcases L with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tl⟩⟩⟩⟩
    · simp at hLen
    · simp at hLen
    · simp at hLen
    · refine ⟨b₀, b₁, b₂, rfl, ?_⟩
      ext v
      simpa only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton] using hM v
    · simp at hLen
  have hFilterNil : ∀ {α : Type} {L : List α} {p : α → Bool},
      (∀ x ∈ L, p x = false) → L.filter p = [] := by
    intro α L p h
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.filter_cons, h hd List.mem_cons_self]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => h x (List.mem_cons_of_mem hd hx))

  
  intro N_base M_carr M_bdry m K' f' hValid
  dsimp only [zhTruncMan]
  intro a b ha hb hab _he_simp
  let X₀ := zhTruncX0 m K' f'
  let VF := zhTruncVertFinset m K' f'
  let vSupp := zhTruncVertSupp m K' f'
  let mk := zhTruncMkVert m K' f'
  let e : Finset (Fin (zhTruncVertCard m K' f')) := {mk {a}, mk {a, b}}
  let e₀ : Finset (Fin K'.n) := {a, b}
  let lkEdges₀ := (K'.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
  let lkEdges := ((zhTruncTets m K' f').filter (fun t => decide (e ⊆ tetFinset t))).map
    (fun t => tetFinset t \ e)

  have hSuppMk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    dsimp only [vSupp, mk, zhTruncVertSupp, zhTruncMkVert]
    split_ifs with hs'
    · exact congrArg Subtype.val ((zhTruncVertEquiv m K' f').symm_apply_apply ⟨s, hs'⟩)
    · exact absurd hs hs'
  have hSingVF : ∀ {x : Fin K'.n}, x ∈ X₀ → ({x} : Finset (Fin K'.n)) ∈ VF := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hPairVF : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n}, t ∈ K'.tets →
      ∀ {x y : Fin K'.n}, x ∈ tetFinset t → x ∈ X₀ → y ∈ tetFinset t → y ∉ X₀ →
      ({x, y} : Finset (Fin K'.n)) ∈ VF := by
    intro t ht x y hxt hxX hyt hynX
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hxX, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hynX⟩⟩, ?_⟩
    exact decide_eq_true ⟨t, ht, hxt, hyt⟩
  have hSingEq : ∀ {x₁ x₂ : Fin K'.n}, x₁ ∈ X₀ → x₂ ∈ X₀ → mk {x₁} = mk {x₂} → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hEq
    have hS : vSupp (mk {x₁}) = vSupp (mk {x₂}) := congrArg vSupp hEq
    rw [hSuppMk (hSingVF hx₁), hSuppMk (hSingVF hx₂)] at hS
    exact Finset.singleton_inj.mp hS
  have hSingNePair : ∀ {x₁ x₂ y₂ : Fin K'.n},
      x₁ ∈ X₀ → y₂ ∉ X₀ → ({x₂, y₂} : Finset (Fin K'.n)) ∈ VF → mk {x₁} ≠ mk {x₂, y₂} := by
    intro x₁ x₂ y₂ hx₁ hy₂ hvf hEq
    have hS : vSupp (mk {x₁}) = vSupp (mk {x₂, y₂}) := congrArg vSupp hEq
    rw [hSuppMk (hSingVF hx₁), hSuppMk hvf] at hS
    have hy_mem : y₂ ∈ ({x₁} : Finset (Fin K'.n)) := by
      rw [hS]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
    rw [Finset.mem_singleton] at hy_mem
    exact hy₂ (hy_mem ▸ hx₁)
  have hPairEq : ∀ {x₁ y₁ x₂ y₂ : Fin K'.n},
      x₁ ∈ X₀ → y₁ ∉ X₀ → ({x₁, y₁} : Finset (Fin K'.n)) ∈ VF →
      x₂ ∈ X₀ → y₂ ∉ X₀ → ({x₂, y₂} : Finset (Fin K'.n)) ∈ VF →
      mk {x₁, y₁} = mk {x₂, y₂} → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hvf₁ hx₂ hy₂ hvf₂ hEq
    have hS : vSupp (mk {x₁, y₁}) = vSupp (mk {x₂, y₂}) := congrArg vSupp hEq
    rw [hSuppMk hvf₁, hSuppMk hvf₂] at hS
    have hx₁_mem : x₁ ∈ ({x₂, y₂} : Finset (Fin K'.n)) := hS ▸ Finset.mem_insert_self x₁ {y₁}
    have hy₁_mem : y₁ ∈ ({x₂, y₂} : Finset (Fin K'.n)) :=
      hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
    refine ⟨?_, ?_⟩
    · rcases hx₁_mem with h | h
      · exact h
      · exact absurd (h ▸ hx₁) hy₂
    · rcases hy₁_mem with h | h
      · exact absurd (h.symm ▸ hx₂) hy₁
      · exact h
  have hOrientFinset : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (q : Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
        Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f')),
      tetFinset (zhTruncOrientByTet m K' f' t q) = tetFinset q := by
    intro t q
    unfold zhTruncOrientByTet
    dsimp only
    split_ifs
    · rfl
    · exact hTetSwap q.1 q.2.1 q.2.2.1 q.2.2.2
  have hEraseOrient : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (raw : List (Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
        Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f'))),
      (((raw.map (zhTruncOrientByTet m K' f' t)).filter (fun q => decide (e ⊆ tetFinset q))).map
        (fun q => tetFinset q \ e)) =
      ((raw.map tetFinset).filter (fun S => decide (e ⊆ S))).map (fun S => S \ e) := by
    intro t raw
    induction raw with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, List.filter_cons, hOrientFinset]
      split_ifs <;> simp only [List.map_cons, hOrientFinset, ih]

  
  let ι : Fin K'.n → Fin (zhTruncVertCard m K' f') :=
    fun w => if w ∈ X₀ then (if w < a then mk {w} else mk {w, b}) else mk {a, w}
  let Sub : Finset (Fin K'.n) → Prop :=
    fun s₀ => ∃ u ∈ s₀, ∃ y ∈ s₀, u ∈ X₀ ∧ y ∉ X₀ ∧ a < u ∧ b < y ∧ s₀ = {u, y}
  let emit : Finset (Fin K'.n) → List (Finset (Fin (zhTruncVertCard m K' f'))) :=
    fun s₀ =>
      if Sub s₀ then
        [((s₀ \ X₀).image ι) ∪ {mk s₀}, ((s₀ ∩ X₀).image ι) ∪ {mk s₀}]
      else
        [s₀.image ι]
  let lkVerts₀ := Finset.univ.filter (fun w => ∃ s₀ ∈ lkEdges₀, w ∈ s₀)

  have hab_ne : a ≠ b := fun h => hb (h ▸ ha)
  have he₀_card : e₀.card = 2 := Finset.card_pair hab_ne
  have hs₀_struct : ∀ {s₀ : Finset (Fin K'.n)}, s₀ ∈ lkEdges₀ →
      s₀.card = 2 ∧ ∃ t ∈ K'.tets, e₀ ⊆ tetFinset t ∧ s₀ = tetFinset t \ e₀ := by
    intro s₀ hs₀
    rcases List.mem_map.mp hs₀ with ⟨t, ht_filt, rfl⟩
    rcases List.mem_filter.mp ht_filt with ⟨ht, hdec⟩
    have he₀_sub : e₀ ⊆ tetFinset t := of_decide_eq_true hdec
    have ht_card : (tetFinset t).card = 4 := hValid.2.2.1 t ht
    have hsum := Finset.card_sdiff_add_card_eq_card he₀_sub
    rw [he₀_card, ht_card] at hsum
    exact ⟨by omega, t, ht, he₀_sub, rfl⟩

  have hIotaPunc : ∀ {w : Fin K'.n}, w ∈ lkVerts₀ → vSupp (ι w) \ e₀ = {w} := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨s₀, hs₀, hws₀⟩
    obtain ⟨_, t, ht, he₀_sub, rfl⟩ := hs₀_struct hs₀
    have hwt : w ∈ tetFinset t := (Finset.mem_sdiff.mp hws₀).1
    have hwnot : w ∉ e₀ := (Finset.mem_sdiff.mp hws₀).2
    have hwa : w ≠ a := fun h => hwnot (h ▸ Finset.mem_insert_self a {b})
    have hwb : w ≠ b := fun h => hwnot (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hat : a ∈ tetFinset t := he₀_sub (Finset.mem_insert_self a {b})
    have hbt : b ∈ tetFinset t := he₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    dsimp only [ι, e₀]
    split_ifs with hwX hlt
    · rw [hSuppMk (hSingVF hwX)]
      exact hSingSdiff2 hwa hwb
    · rw [hSuppMk (hPairVF ht hwt hwX hbt hb)]
      exact hPairSdiffRight hwa hwb
    · rw [hSuppMk (hPairVF ht hat ha hwt hwX)]
      exact hPairSdiffLeft hwa hwb

  have hSubSupp : ∀ {s₀ : Finset (Fin K'.n)}, s₀ ∈ lkEdges₀ → Sub s₀ →
      vSupp (mk s₀) = s₀ ∧ vSupp (mk s₀) \ e₀ = s₀ := by
    intro s₀ hs₀ hSub
    obtain ⟨_, t, ht, _, hs₀_eq⟩ := hs₀_struct hs₀
    rcases hSub with ⟨u, hu_s₀, y, hy_s₀, huX, hynX, _, _, hs₀_pair⟩
    have hut : u ∈ tetFinset t := (Finset.mem_sdiff.mp (hs₀_eq ▸ hu_s₀)).1
    have hyt : y ∈ tetFinset t := (Finset.mem_sdiff.mp (hs₀_eq ▸ hy_s₀)).1
    have hs₀_vf : s₀ ∈ VF := hs₀_pair ▸ hPairVF ht hut huX hyt hynX
    have hsupp : vSupp (mk s₀) = s₀ := hSuppMk hs₀_vf
    refine ⟨hsupp, ?_⟩
    rw [hsupp, hs₀_eq]
    ext z
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

  have hPairSdiffX : ∀ {u y : Fin K'.n}, u ∈ X₀ → y ∉ X₀ →
      ({u, y} : Finset (Fin K'.n)) \ X₀ = {y} := by
    intro u y hu hy
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hz⟩
      · exact absurd hu hz
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hy⟩
  have hPairInterX : ∀ {u y : Fin K'.n}, u ∈ X₀ → y ∉ X₀ →
      ({u, y} : Finset (Fin K'.n)) ∩ X₀ = {u} := by
    intro u y hu hy
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hz⟩
      · rfl
      · exact absurd hz hy
    · rintro rfl
      exact ⟨Or.inl rfl, hu⟩
  have hSubPairIff : ∀ {u y : Fin K'.n}, u ∈ X₀ → y ∉ X₀ →
      (Sub {u, y} ↔ a < u ∧ b < y) := by
    intro u y hu hy
    constructor
    · rintro ⟨u', hu'_mem, y', hy'_mem, hu'X, hy'nX, hau', hby', _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_mem hy'_mem
      have hu_eq : u' = u := by
        rcases hu'_mem with h | h
        · exact h
        · exact absurd (h ▸ hu'X) hy
      have hy_eq : y' = y := by
        rcases hy'_mem with h | h
        · exact absurd (h.symm ▸ hu) hy'nX
        · exact h
      exact ⟨hu_eq ▸ hau', hy_eq ▸ hby'⟩
    · rintro ⟨hau, hby⟩
      exact ⟨u, Finset.mem_insert_self u {y},
        y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y),
        hu, hy, hau, hby, rfl⟩
  have hEmitMixed : ∀ {u y : Fin K'.n}, u ∈ X₀ → y ∉ X₀ →
      emit {u, y} =
        if a < u ∧ b < y then [{ι y, mk {u, y}}, {ι u, mk {u, y}}] else [{ι u, ι y}] := by
    intro u y hu hy
    dsimp only [emit]
    split_ifs with h1 h2 h3
    · rw [hPairSdiffX hu hy, hPairInterX hu hy]
      simp only [Finset.image_singleton, Finset.singleton_union]
    · exact absurd ((hSubPairIff hu hy).mp h1) h2
    · exact absurd ((hSubPairIff hu hy).mpr h3) h1
    · simp only [Finset.image_insert, Finset.image_singleton]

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
      have hP : vSupp (ι w₁) \ e₀ = vSupp (ι w₂) \ e₀ := by rw [hEq]
      rw [hIotaPunc hw₁, hIotaPunc hw₂] at hP
      exact Finset.singleton_inj.mp hP
    · intro s₁ hs₁ s₂ hs₂ hSub₁ hSub₂ hEq
      rw [← (hSubSupp hs₁ hSub₁).1, ← (hSubSupp hs₂ hSub₂).1, hEq]
    · intro w hw s₀ hs₀ hSub hEq
      have hP : (vSupp (ι w) \ e₀).card = (vSupp (mk s₀) \ e₀).card := by rw [hEq]
      rw [hIotaPunc hw, (hSubSupp hs₀ hSub).2, Finset.card_singleton, (hs₀_struct hs₀).1] at hP
      omega
    · intro s₀ hs₀ hNotSub
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (hs₀_struct hs₀).1
      refine ⟨p, q, hpq, rfl, ?_⟩
      dsimp only [emit]
      split_ifs
      simp only [Finset.image_insert, Finset.image_singleton]
    · intro s₀ _ hSub
      rcases hSub with ⟨u, _, y, _, huX, hynX, hau, hby, rfl⟩
      refine ⟨y, u, fun h => hynX (h ▸ huX), Finset.pair_comm u y, ?_⟩
      rw [hEmitMixed huX hynX]
      simp only [hau, hby, and_self, ↓reduceIte]

  have hPosTet : ∀ (q : Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f') ×
      Fin (zhTruncVertCard m K' f') × Fin (zhTruncVertCard m K' f'))
      {w₁ w₂ : Fin (zhTruncVertCard m K' f')},
      tetFinset q = {mk {a}, mk {a, b}, w₁, w₂} →
      w₁ ≠ mk {a} → w₁ ≠ mk {a, b} → w₂ ≠ mk {a} → w₂ ≠ mk {a, b} →
      decide (e ⊆ tetFinset q) = true ∧ tetFinset q \ e = {w₁, w₂} :=
    fun _ {_ _} hq h1 h2 h3 h4 => hSubAndSdiff hq h1 h2 h3 h4

  
  let tetLk : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
      List (Finset (Fin (zhTruncVertCard m K' f'))) :=
    fun t =>
      ((zhTruncTetEmit m K' f' t).filter (fun q => decide (e ⊆ tetFinset q))).map
        (fun q => tetFinset q \ e)

  have hRawSuppGen : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n), t ∈ K'.tets →
      ∀ (LA LB : List (Fin K'.n)),
      (∀ x ∈ LA, x ∈ tetFinset t ∧ x ∈ X₀) →
      (∀ y ∈ LB, y ∈ tetFinset t ∧ y ∉ X₀) →
      let raw :=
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
      ∀ q₀ ∈ raw, ∀ z ∈ tetFinset q₀, vSupp z ⊆ tetFinset t := by
    intro t ht LA LB hA hB
    have hS1 : ∀ {x : Fin K'.n}, x ∈ LA → vSupp (mk {x}) ⊆ tetFinset t := by
      intro x hx w hw
      rw [hSuppMk (hSingVF (hA x hx).2), Finset.mem_singleton] at hw
      exact hw ▸ (hA x hx).1
    have hS2 : ∀ {x y : Fin K'.n}, x ∈ LA → y ∈ LB → vSupp (mk {x, y}) ⊆ tetFinset t := by
      intro x y hx hy w hw
      have hvf := hPairVF ht (hA x hx).1 (hA x hx).2 (hB y hy).1 (hB y hy).2
      rw [hSuppMk hvf, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwx | hwy
      · exact hwx ▸ (hA x hx).1
      · exact hwy ▸ (hB y hy).1
    dsimp only
    split
    · next a₀ a₁ a₂ a₃ =>
      have ha₀ : a₀ ∈ [a₀, a₁, a₂, a₃] := by simp
      have ha₁ : a₁ ∈ [a₀, a₁, a₂, a₃] := by simp
      have ha₂ : a₂ ∈ [a₀, a₁, a₂, a₃] := by simp
      have ha₃ : a₃ ∈ [a₀, a₁, a₂, a₃] := by simp
      rintro q₀ hq₀ z hz
      rw [List.mem_singleton.mp hq₀] at hz
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hS1 ha₀
      · exact hS1 ha₁
      · exact hS1 ha₂
      · exact hS1 ha₃
    · next a₀ b₀ b₁ b₂ =>
      have ha₀ : a₀ ∈ [a₀] := by simp
      have hb₀ : b₀ ∈ [b₀, b₁, b₂] := by simp
      have hb₁ : b₁ ∈ [b₀, b₁, b₂] := by simp
      have hb₂ : b₂ ∈ [b₀, b₁, b₂] := by simp
      rintro q₀ hq₀ z hz
      rw [List.mem_singleton.mp hq₀] at hz
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hS1 ha₀
      · exact hS2 ha₀ hb₀
      · exact hS2 ha₀ hb₁
      · exact hS2 ha₀ hb₂
    · next a₀ a₁ a₂ b₀ =>
      have ha₀ : a₀ ∈ [a₀, a₁, a₂] := by simp
      have ha₁ : a₁ ∈ [a₀, a₁, a₂] := by simp
      have ha₂ : a₂ ∈ [a₀, a₁, a₂] := by simp
      have hb₀ : b₀ ∈ [b₀] := by simp
      rintro q₀ hq₀ z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
      rcases hq₀ with rfl | rfl | rfl
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hS1 ha₀
        · exact hS1 ha₁
        · exact hS1 ha₂
        · exact hS2 ha₂ hb₀
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hS1 ha₀
        · exact hS1 ha₁
        · exact hS2 ha₁ hb₀
        · exact hS2 ha₂ hb₀
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hS1 ha₀
        · exact hS2 ha₀ hb₀
        · exact hS2 ha₁ hb₀
        · exact hS2 ha₂ hb₀
    · next a₀ a₁ b₀ b₁ =>
      have ha₀ : a₀ ∈ [a₀, a₁] := by simp
      have ha₁ : a₁ ∈ [a₀, a₁] := by simp
      have hb₀ : b₀ ∈ [b₀, b₁] := by simp
      have hb₁ : b₁ ∈ [b₀, b₁] := by simp
      rintro q₀ hq₀ z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
      rcases hq₀ with rfl | rfl | rfl
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hS1 ha₀
        · exact hS2 ha₀ hb₀
        · exact hS2 ha₀ hb₁
        · exact hS2 ha₁ hb₁
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hS1 ha₀
        · exact hS2 ha₀ hb₀
        · exact hS2 ha₁ hb₀
        · exact hS2 ha₁ hb₁
      · simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hS1 ha₀
        · exact hS1 ha₁
        · exact hS2 ha₁ hb₀
        · exact hS2 ha₁ hb₁
    · intro _ hq₀
      exact absurd hq₀ List.not_mem_nil

  have h_s3_noninc : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → ¬ (e₀ ⊆ tetFinset t) → tetLk t = [] := by
    intro t ht hne₀
    have hNil : (zhTruncTetEmit m K' f' t).filter (fun q => decide (e ⊆ tetFinset q)) = [] := by
      refine hFilterNil (fun q hq => decide_eq_false (fun hsub => hne₀ ?_))
      rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      rw [hOrientFinset] at hsub
      have hmk_mem : mk {a, b} ∈ tetFinset q₀ :=
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self (mk {a, b})))
      have hsupp_ab : vSupp (mk {a, b}) = e₀ := hSuppMk hab
      rw [← hsupp_ab]
      exact hRawSuppGen t ht
        ((List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀)))
        ((List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀)))
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
        (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)
        q₀ hq₀ (mk {a, b}) hmk_mem
    dsimp only [tetLk]
    rw [hNil]
    rfl

  have h_s3_13 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {p₀ q₀ : Fin K'.n},
      t ∈ K'.tets → e₀ ⊆ tetFinset t → p₀ ≠ q₀ → p₀ ∉ X₀ → q₀ ∉ X₀ →
      tetFinset t \ e₀ = {p₀, q₀} → tetLk t = [{ι p₀, ι q₀}] := by
    intro t p₀ q₀ ht he₀_sub hpq hp₀ hq₀ hs₀_eq
    have hp₀_mem : p₀ ∈ tetFinset t \ e₀ := hs₀_eq ▸ Finset.mem_insert_self p₀ {q₀}
    have hq₀_mem : q₀ ∈ tetFinset t \ e₀ :=
      hs₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₀)
    have hp₀t : p₀ ∈ tetFinset t := (Finset.mem_sdiff.mp hp₀_mem).1
    have hq₀t : q₀ ∈ tetFinset t := (Finset.mem_sdiff.mp hq₀_mem).1
    have hp₀_ne_b : p₀ ≠ b := fun h =>
      (Finset.mem_sdiff.mp hp₀_mem).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hq₀_ne_b : q₀ ≠ b := fun h =>
      (Finset.mem_sdiff.mp hq₀_mem).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hat : a ∈ tetFinset t := he₀_sub (Finset.mem_insert_self a {b})
    have hbt : b ∈ tetFinset t := he₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hTetEq : tetFinset t = {p₀, q₀} ∪ {a, b} := by
      rw [← hs₀_eq]
      exact (Finset.sdiff_union_of_subset he₀_sub).symm
    let LA := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
    let LB := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
    have hLA : LA = [a] := by
      refine hSort1 ((List.pairwise_lt_finRange K'.n).filter _) (fun v => ?_)
      simp only [LA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        hTetEq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
        · exact absurd hvX hp₀
        · exact absurd hvX hq₀
        · rfl
        · exact absurd hvX hb
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), ha⟩
    have hMemB : ∀ v, v ∈ LB ↔ v = b ∨ v = p₀ ∨ v = q₀ := by
      intro v
      simp only [LB, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        hTetEq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvnX⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd ha hvnX
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inr rfl), hb⟩
        · exact ⟨Or.inl (Or.inl rfl), hp₀⟩
        · exact ⟨Or.inl (Or.inr rfl), hq₀⟩
    obtain ⟨b₀, b₁, b₂, hLB, hBSet⟩ :=
      hList3Set ((List.nodup_finRange K'.n).filter _) hp₀_ne_b.symm hq₀_ne_b.symm hpq hMemB
    have hEmitEq : zhTruncTetEmit m K' f' t =
        [(mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a, b₂})].map (zhTruncOrientByTet m K' f' t) := by
      change (match LA, LB with
        | [a₀, a₁, a₂, a₃], [] => [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
        | [a₀], [b₀, b₁, b₂] => [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
        | [a₀, a₁, a₂], [b₀] => _
        | [a₀, a₁], [b₀, b₁] => _
        | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
      dsimp only [LA, LB] at hLA hLB ⊢
      rw [hLA, hLB]
    have hSetS : tetFinset (mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a, b₂}) =
        {mk {a}, mk {a, b}, mk {a, p₀}, mk {a, q₀}} := by
      have hImg : insert (mk {a}) (({b₀, b₁, b₂} : Finset (Fin K'.n)).image (fun z => mk {a, z})) =
          insert (mk {a}) (({b, p₀, q₀} : Finset (Fin K'.n)).image (fun z => mk {a, z})) := by
        rw [hBSet]
      simpa only [tetFinset, Finset.image_insert, Finset.image_singleton] using hImg
    have hap₀_vf : ({a, p₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hat ha hp₀t hp₀
    have haq₀_vf : ({a, q₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hat ha hq₀t hq₀
    obtain ⟨hDecS, hDiffS⟩ := hPosTet (mk {a}, mk {a, b₀}, mk {a, b₁}, mk {a, b₂}) hSetS
      (hSingNePair ha hp₀ hap₀_vf).symm
      (fun h => hp₀_ne_b (hPairEq ha hp₀ hap₀_vf ha hb hab h).2)
      (hSingNePair ha hq₀ haq₀_vf).symm
      (fun h => hq₀_ne_b (hPairEq ha hq₀ haq₀_vf ha hb hab h).2)
    have hιp₀ : ι p₀ = mk {a, p₀} := by dsimp only [ι]; simp only [hp₀, ↓reduceIte]
    have hιq₀ : ι q₀ = mk {a, q₀} := by dsimp only [ι]; simp only [hq₀, ↓reduceIte]
    dsimp only [tetLk]
    rw [hEmitEq, hEraseOrient]
    simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
      hDecS, ↓reduceIte, hDiffS, hιp₀, hιq₀]

  have h_s3_31 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {x₁ x₂ : Fin K'.n},
      t ∈ K'.tets → e₀ ⊆ tetFinset t → x₁ < x₂ → x₁ ∈ X₀ → x₂ ∈ X₀ →
      tetFinset t \ e₀ = {x₁, x₂} → tetLk t = [{ι x₁, ι x₂}] := by
    intro t x₁ x₂ ht he₀_sub hx₁₂ hx₁X hx₂X hs₀_eq
    have hx₁_mem : x₁ ∈ tetFinset t \ e₀ := hs₀_eq ▸ Finset.mem_insert_self x₁ {x₂}
    have hx₂_mem : x₂ ∈ tetFinset t \ e₀ :=
      hs₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
    have hx₁t : x₁ ∈ tetFinset t := (Finset.mem_sdiff.mp hx₁_mem).1
    have hx₂t : x₂ ∈ tetFinset t := (Finset.mem_sdiff.mp hx₂_mem).1
    have hx₁_ne_a : x₁ ≠ a := fun h =>
      (Finset.mem_sdiff.mp hx₁_mem).2 (h ▸ Finset.mem_insert_self a {b})
    have hx₂_ne_a : x₂ ≠ a := fun h =>
      (Finset.mem_sdiff.mp hx₂_mem).2 (h ▸ Finset.mem_insert_self a {b})
    have hat : a ∈ tetFinset t := he₀_sub (Finset.mem_insert_self a {b})
    have hbt : b ∈ tetFinset t := he₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hx₁b_vf : ({x₁, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hx₁t hx₁X hbt hb
    have hx₂b_vf : ({x₂, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hx₂t hx₂X hbt hb
    have hTetEq : tetFinset t = {x₁, x₂} ∪ {a, b} := by
      rw [← hs₀_eq]
      exact (Finset.sdiff_union_of_subset he₀_sub).symm
    let LA := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
    let LB := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
    have hLB : LB = [b] := by
      refine hSort1 ((List.pairwise_lt_finRange K'.n).filter _) (fun v => ?_)
      simp only [LB, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        hTetEq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvnX⟩
        · exact absurd hx₁X hvnX
        · exact absurd hx₂X hvnX
        · exact absurd ha hvnX
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hb⟩
    have hMemA : ∀ v, v ∈ LA ↔ v = a ∨ v = x₁ ∨ v = x₂ := by
      intro v
      simp only [LA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        hTetEq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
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
    have hPLA : LA.Pairwise (· < ·) := (List.pairwise_lt_finRange K'.n).filter _
    rcases lt_trichotomy a x₁ with hax₁ | rfl | hx₁a_lt
    · 
      have hax₂ : a < x₂ := lt_trans hax₁ hx₁₂
      have hLA : LA = [a, x₁, x₂] := hSort3 hPLA hax₁ hx₁₂ hMemA
      have hEmitEq : zhTruncTetEmit m K' f' t =
          [(mk {a}, mk {x₁}, mk {x₂}, mk {x₂, b}),
           (mk {a}, mk {x₁}, mk {x₁, b}, mk {x₂, b}),
           (mk {a}, mk {a, b}, mk {x₁, b}, mk {x₂, b})].map (zhTruncOrientByTet m K' f' t) := by
        change (match LA, LB with
          | [a₀, a₁, a₂, a₃], [] => _
          | [a₀], [b₀, b₁, b₂] => _
          | [a₀, a₁, a₂], [b₀] =>
              [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
               (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
               (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
          | [a₀, a₁], [b₀, b₁] => _
          | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
        dsimp only [LA, LB] at hLA hLB ⊢
        rw [hLA, hLB]
      have hP1 : decide (e ⊆ tetFinset (mk {a}, mk {x₁}, mk {x₂}, mk {x₂, b})) = false :=
        hNotSubRight (hNotMem4
          (hSingNePair ha hb hab).symm
          (hSingNePair hx₁X hb hab).symm
          (hSingNePair hx₂X hb hab).symm
          (fun h => hx₂_ne_a.symm (hPairEq ha hb hab hx₂X hb hx₂b_vf h).1))
      have hP2 : decide (e ⊆ tetFinset (mk {a}, mk {x₁}, mk {x₁, b}, mk {x₂, b})) = false :=
        hNotSubRight (hNotMem4
          (hSingNePair ha hb hab).symm
          (hSingNePair hx₁X hb hab).symm
          (fun h => hx₁_ne_a.symm (hPairEq ha hb hab hx₁X hb hx₁b_vf h).1)
          (fun h => hx₂_ne_a.symm (hPairEq ha hb hab hx₂X hb hx₂b_vf h).1))
      obtain ⟨hP3_dec, hP3_diff⟩ := hPosTet (mk {a}, mk {a, b}, mk {x₁, b}, mk {x₂, b}) rfl
        (hSingNePair ha hb hx₁b_vf).symm
        (fun h => hx₁_ne_a (hPairEq hx₁X hb hx₁b_vf ha hb hab h).1)
        (hSingNePair ha hb hx₂b_vf).symm
        (fun h => hx₂_ne_a (hPairEq hx₂X hb hx₂b_vf ha hb hab h).1)
      have hιx₁ : ι x₁ = mk {x₁, b} := by
        dsimp only [ι]; simp only [hx₁X, not_lt_of_gt hax₁, ↓reduceIte]
      have hιx₂ : ι x₂ = mk {x₂, b} := by
        dsimp only [ι]; simp only [hx₂X, not_lt_of_gt hax₂, ↓reduceIte]
      dsimp only [tetLk]
      rw [hEmitEq, hEraseOrient]
      simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
        hP1, hP2, hP3_dec, Bool.false_eq_true, ↓reduceIte, hP3_diff, hιx₁, hιx₂]
    · exact absurd rfl hx₁_ne_a.symm
    · rcases lt_trichotomy a x₂ with hax₂ | rfl | hx₂a_lt
      · 
        have hLA : LA = [x₁, a, x₂] := by
          refine hSort3 hPLA hx₁a_lt hax₂ (fun v => ?_)
          rw [hMemA]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
        have hEmitEq : zhTruncTetEmit m K' f' t =
            [(mk {x₁}, mk {a}, mk {x₂}, mk {x₂, b}),
             (mk {x₁}, mk {a}, mk {a, b}, mk {x₂, b}),
             (mk {x₁}, mk {x₁, b}, mk {a, b}, mk {x₂, b})].map (zhTruncOrientByTet m K' f' t) := by
          change (match LA, LB with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] =>
                [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
          dsimp only [LA, LB] at hLA hLB ⊢
          rw [hLA, hLB]
        have hP1 : decide (e ⊆ tetFinset (mk {x₁}, mk {a}, mk {x₂}, mk {x₂, b})) = false :=
          hNotSubRight (hNotMem4
            (hSingNePair hx₁X hb hab).symm
            (hSingNePair ha hb hab).symm
            (hSingNePair hx₂X hb hab).symm
            (fun h => hx₂_ne_a.symm (hPairEq ha hb hab hx₂X hb hx₂b_vf h).1))
        obtain ⟨hP2_dec, hP2_diff⟩ := hPosTet (mk {x₁}, mk {a}, mk {a, b}, mk {x₂, b})
          (hPerm_wuvw (mk {a}) (mk {a, b}) (mk {x₁}) (mk {x₂, b}))
          (fun h => hx₁_ne_a (hSingEq hx₁X ha h))
          (hSingNePair hx₁X hb hab)
          (hSingNePair ha hb hx₂b_vf).symm
          (fun h => hx₂_ne_a (hPairEq hx₂X hb hx₂b_vf ha hb hab h).1)
        have hP3 : decide (e ⊆ tetFinset (mk {x₁}, mk {x₁, b}, mk {a, b}, mk {x₂, b})) = false :=
          hNotSubLeft (hNotMem4
            (fun h => hx₁_ne_a.symm (hSingEq ha hx₁X h))
            (hSingNePair ha hb hx₁b_vf)
            (hSingNePair ha hb hab)
            (hSingNePair ha hb hx₂b_vf))
        have hιx₁ : ι x₁ = mk {x₁} := by
          dsimp only [ι]; simp only [hx₁X, hx₁a_lt, ↓reduceIte]
        have hιx₂ : ι x₂ = mk {x₂, b} := by
          dsimp only [ι]; simp only [hx₂X, not_lt_of_gt hax₂, ↓reduceIte]
        dsimp only [tetLk]
        rw [hEmitEq, hEraseOrient]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
          hP1, hP2_dec, hP3, Bool.false_eq_true, ↓reduceIte, hP2_diff, hιx₁, hιx₂]
      · exact absurd rfl hx₂_ne_a.symm
      · 
        have hLA : LA = [x₁, x₂, a] := by
          refine hSort3 hPLA hx₁₂ hx₂a_lt (fun v => ?_)
          rw [hMemA]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
        have hEmitEq : zhTruncTetEmit m K' f' t =
            [(mk {x₁}, mk {x₂}, mk {a}, mk {a, b}),
             (mk {x₁}, mk {x₂}, mk {x₂, b}, mk {a, b}),
             (mk {x₁}, mk {x₁, b}, mk {x₂, b}, mk {a, b})].map (zhTruncOrientByTet m K' f' t) := by
          change (match LA, LB with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] =>
                [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})]
            | [a₀, a₁], [b₀, b₁] => _
            | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
          dsimp only [LA, LB] at hLA hLB ⊢
          rw [hLA, hLB]
        obtain ⟨hP1_dec, hP1_diff⟩ := hPosTet (mk {x₁}, mk {x₂}, mk {a}, mk {a, b})
          (hPerm_wwuv (mk {a}) (mk {a, b}) (mk {x₁}) (mk {x₂}))
          (fun h => hx₁_ne_a (hSingEq hx₁X ha h))
          (hSingNePair hx₁X hb hab)
          (fun h => hx₂_ne_a (hSingEq hx₂X ha h))
          (hSingNePair hx₂X hb hab)
        have hP2 : decide (e ⊆ tetFinset (mk {x₁}, mk {x₂}, mk {x₂, b}, mk {a, b})) = false :=
          hNotSubLeft (hNotMem4
            (fun h => hx₁_ne_a.symm (hSingEq ha hx₁X h))
            (fun h => hx₂_ne_a.symm (hSingEq ha hx₂X h))
            (hSingNePair ha hb hx₂b_vf)
            (hSingNePair ha hb hab))
        have hP3 : decide (e ⊆ tetFinset (mk {x₁}, mk {x₁, b}, mk {x₂, b}, mk {a, b})) = false :=
          hNotSubLeft (hNotMem4
            (fun h => hx₁_ne_a.symm (hSingEq ha hx₁X h))
            (hSingNePair ha hb hx₁b_vf)
            (hSingNePair ha hb hx₂b_vf)
            (hSingNePair ha hb hab))
        have hιx₁ : ι x₁ = mk {x₁} := by
          dsimp only [ι]; simp only [hx₁X, hx₁a_lt, ↓reduceIte]
        have hιx₂ : ι x₂ = mk {x₂} := by
          dsimp only [ι]; simp only [hx₂X, hx₂a_lt, ↓reduceIte]
        dsimp only [tetLk]
        rw [hEmitEq, hEraseOrient]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
          hP1_dec, hP2, hP3, Bool.false_eq_true, ↓reduceIte, hP1_diff, hιx₁, hιx₂]

  
  have h_s4 : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {u y : Fin K'.n},
      t ∈ K'.tets → e₀ ⊆ tetFinset t → u ∈ X₀ → y ∉ X₀ →
      tetFinset t \ e₀ = {u, y} →
      tetLk t =
        if a < u ∧ b < y then [{ι y, mk {u, y}}, {ι u, mk {u, y}}] else [{ι u, ι y}] := by
    intro t u y ht he₀_sub huX hynX hs₀_eq
    have hu_mem : u ∈ tetFinset t \ e₀ := hs₀_eq ▸ Finset.mem_insert_self u {y}
    have hy_mem : y ∈ tetFinset t \ e₀ :=
      hs₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hut : u ∈ tetFinset t := (Finset.mem_sdiff.mp hu_mem).1
    have hyt : y ∈ tetFinset t := (Finset.mem_sdiff.mp hy_mem).1
    have hua : u ≠ a := fun h =>
      (Finset.mem_sdiff.mp hu_mem).2 (h ▸ Finset.mem_insert_self a {b})
    have hyb : y ≠ b := fun h =>
      (Finset.mem_sdiff.mp hy_mem).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hat : a ∈ tetFinset t := he₀_sub (Finset.mem_insert_self a {b})
    have hbt : b ∈ tetFinset t := he₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hay_vf : ({a, y} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hat ha hyt hynX
    have hub_vf : ({u, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hut huX hbt hb
    have huy_vf : ({u, y} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hut huX hyt hynX
    have hιy : ι y = mk {a, y} := by dsimp only [ι]; simp only [hynX, ↓reduceIte]
    have hTetEq : tetFinset t = {u, y} ∪ {a, b} := by
      rw [← hs₀_eq]
      exact (Finset.sdiff_union_of_subset he₀_sub).symm
    let LA := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
    let LB := (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
    have hMemA : ∀ v, v ∈ LA ↔ v = a ∨ v = u := by
      intro v
      simp only [LA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        hTetEq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvX⟩
        · exact Or.inr rfl
        · exact absurd hvX hynX
        · exact Or.inl rfl
        · exact absurd hvX hb
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), ha⟩
        · exact ⟨Or.inl (Or.inl rfl), huX⟩
    have hMemB : ∀ v, v ∈ LB ↔ v = b ∨ v = y := by
      intro v
      simp only [LB, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        hTetEq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | (rfl | rfl), hvnX⟩
        · exact absurd huX hvnX
        · exact Or.inr rfl
        · exact absurd ha hvnX
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr rfl), hb⟩
        · exact ⟨Or.inl (Or.inr rfl), hynX⟩
    have hPLA : LA.Pairwise (· < ·) := (List.pairwise_lt_finRange K'.n).filter _
    have hPLB : LB.Pairwise (· < ·) := (List.pairwise_lt_finRange K'.n).filter _
    rcases lt_trichotomy u a with hua_lt | rfl | hau
    · have hLA : LA = [u, a] := by
        refine hSort2 hPLA hua_lt (fun v => ?_)
        rw [hMemA, or_comm]
      have hιu : ι u = mk {u} := by dsimp only [ι]; simp only [huX, hua_lt, ↓reduceIte]
      rcases lt_trichotomy y b with hyb_lt | rfl | hby
      · 
        have hLB : LB = [y, b] := by
          refine hSort2 hPLB hyb_lt (fun v => ?_)
          rw [hMemB, or_comm]
        have hEmitEq : zhTruncTetEmit m K' f' t =
            [(mk {u}, mk {u, y}, mk {u, b}, mk {a, b}),
             (mk {u}, mk {u, y}, mk {a, y}, mk {a, b}),
             (mk {u}, mk {a}, mk {a, y}, mk {a, b})].map (zhTruncOrientByTet m K' f' t) := by
          change (match LA, LB with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] =>
                [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
            | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
          dsimp only [LA, LB] at hLA hLB ⊢
          rw [hLA, hLB]
        have hT1 : decide (e ⊆ tetFinset (mk {u}, mk {u, y}, mk {u, b}, mk {a, b})) = false :=
          hNotSubLeft (hNotMem4
            (fun h => hua.symm (hSingEq ha huX h))
            (hSingNePair ha hynX huy_vf)
            (hSingNePair ha hb hub_vf)
            (hSingNePair ha hb hab))
        have hT2 : decide (e ⊆ tetFinset (mk {u}, mk {u, y}, mk {a, y}, mk {a, b})) = false :=
          hNotSubLeft (hNotMem4
            (fun h => hua.symm (hSingEq ha huX h))
            (hSingNePair ha hynX huy_vf)
            (hSingNePair ha hynX hay_vf)
            (hSingNePair ha hb hab))
        obtain ⟨hT3_dec, hT3_diff⟩ := hPosTet (mk {u}, mk {a}, mk {a, y}, mk {a, b})
          (hPerm_wuwv (mk {a}) (mk {a, b}) (mk {u}) (mk {a, y}))
          (fun h => hua (hSingEq huX ha h))
          (hSingNePair huX hb hab)
          (hSingNePair ha hynX hay_vf).symm
          (fun h => hyb (hPairEq ha hynX hay_vf ha hb hab h).2)
        have hNotC4 : ¬ (a < u ∧ b < y) := fun h => lt_asymm hua_lt h.1
        simp only [hNotC4, ↓reduceIte]
        dsimp only [tetLk]
        rw [hEmitEq, hEraseOrient]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
          hT1, hT2, hT3_dec, Bool.false_eq_true, ↓reduceIte, hT3_diff, hιu, hιy]
      · exact absurd rfl hyb
      · 
        have hLB : LB = [b, y] := hSort2 hPLB hby hMemB
        have hEmitEq : zhTruncTetEmit m K' f' t =
            [(mk {u}, mk {u, b}, mk {u, y}, mk {a, y}),
             (mk {u}, mk {u, b}, mk {a, b}, mk {a, y}),
             (mk {u}, mk {a}, mk {a, b}, mk {a, y})].map (zhTruncOrientByTet m K' f' t) := by
          change (match LA, LB with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] =>
                [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
            | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
          dsimp only [LA, LB] at hLA hLB ⊢
          rw [hLA, hLB]
        have hT1 : decide (e ⊆ tetFinset (mk {u}, mk {u, b}, mk {u, y}, mk {a, y})) = false :=
          hNotSubLeft (hNotMem4
            (fun h => hua.symm (hSingEq ha huX h))
            (hSingNePair ha hb hub_vf)
            (hSingNePair ha hynX huy_vf)
            (hSingNePair ha hynX hay_vf))
        have hT2 : decide (e ⊆ tetFinset (mk {u}, mk {u, b}, mk {a, b}, mk {a, y})) = false :=
          hNotSubLeft (hNotMem4
            (fun h => hua.symm (hSingEq ha huX h))
            (hSingNePair ha hb hub_vf)
            (hSingNePair ha hb hab)
            (hSingNePair ha hynX hay_vf))
        obtain ⟨hT3_dec, hT3_diff⟩ := hPosTet (mk {u}, mk {a}, mk {a, b}, mk {a, y})
          (hPerm_wuvw (mk {a}) (mk {a, b}) (mk {u}) (mk {a, y}))
          (fun h => hua (hSingEq huX ha h))
          (hSingNePair huX hb hab)
          (hSingNePair ha hynX hay_vf).symm
          (fun h => hyb (hPairEq ha hynX hay_vf ha hb hab h).2)
        have hNotC4 : ¬ (a < u ∧ b < y) := fun h => lt_asymm hua_lt h.1
        simp only [hNotC4, ↓reduceIte]
        dsimp only [tetLk]
        rw [hEmitEq, hEraseOrient]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
          hT1, hT2, hT3_dec, Bool.false_eq_true, ↓reduceIte, hT3_diff, hιu, hιy]
    · exact absurd rfl hua
    · have hLA : LA = [a, u] := hSort2 hPLA hau hMemA
      have hιu : ι u = mk {u, b} := by
        dsimp only [ι]; simp only [huX, not_lt_of_gt hau, ↓reduceIte]
      rcases lt_trichotomy y b with hyb_lt | rfl | hby
      · 
        have hLB : LB = [y, b] := by
          refine hSort2 hPLB hyb_lt (fun v => ?_)
          rw [hMemB, or_comm]
        have hEmitEq : zhTruncTetEmit m K' f' t =
            [(mk {a}, mk {a, y}, mk {a, b}, mk {u, b}),
             (mk {a}, mk {a, y}, mk {u, y}, mk {u, b}),
             (mk {a}, mk {u}, mk {u, y}, mk {u, b})].map (zhTruncOrientByTet m K' f' t) := by
          change (match LA, LB with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] =>
                [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
            | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
          dsimp only [LA, LB] at hLA hLB ⊢
          rw [hLA, hLB]
        obtain ⟨hT1_dec, hT1_diff⟩ := hPosTet (mk {a}, mk {a, y}, mk {a, b}, mk {u, b})
          (hTetSwap (mk {a}) (mk {a, b}) (mk {a, y}) (mk {u, b}))
          (hSingNePair ha hynX hay_vf).symm
          (fun h => hyb (hPairEq ha hynX hay_vf ha hb hab h).2)
          (hSingNePair ha hb hub_vf).symm
          (fun h => hua (hPairEq huX hb hub_vf ha hb hab h).1)
        have hT2 : decide (e ⊆ tetFinset (mk {a}, mk {a, y}, mk {u, y}, mk {u, b})) = false :=
          hNotSubRight (hNotMem4
            (hSingNePair ha hb hab).symm
            (fun h => hyb.symm (hPairEq ha hb hab ha hynX hay_vf h).2)
            (fun h => hua.symm (hPairEq ha hb hab huX hynX huy_vf h).1)
            (fun h => hua.symm (hPairEq ha hb hab huX hb hub_vf h).1))
        have hT3 : decide (e ⊆ tetFinset (mk {a}, mk {u}, mk {u, y}, mk {u, b})) = false :=
          hNotSubRight (hNotMem4
            (hSingNePair ha hb hab).symm
            (hSingNePair huX hb hab).symm
            (fun h => hua.symm (hPairEq ha hb hab huX hynX huy_vf h).1)
            (fun h => hua.symm (hPairEq ha hb hab huX hb hub_vf h).1))
        have hNotC4 : ¬ (a < u ∧ b < y) := fun h => lt_asymm hyb_lt h.2
        simp only [hNotC4, ↓reduceIte]
        dsimp only [tetLk]
        rw [hEmitEq, hEraseOrient]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
          hT1_dec, hT2, hT3, Bool.false_eq_true, ↓reduceIte, hT1_diff, hιu, hιy,
          Finset.pair_comm (mk {a, y}) (mk {u, b})]
      · exact absurd rfl hyb
      · 
        have hLB : LB = [b, y] := hSort2 hPLB hby hMemB
        have hEmitEq : zhTruncTetEmit m K' f' t =
            [(mk {a}, mk {a, b}, mk {a, y}, mk {u, y}),
             (mk {a}, mk {a, b}, mk {u, b}, mk {u, y}),
             (mk {a}, mk {u}, mk {u, b}, mk {u, y})].map (zhTruncOrientByTet m K' f' t) := by
          change (match LA, LB with
            | [a₀, a₁, a₂, a₃], [] => _
            | [a₀], [b₀, b₁, b₂] => _
            | [a₀, a₁, a₂], [b₀] => _
            | [a₀, a₁], [b₀, b₁] =>
                [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                 (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})]
            | _, _ => []).map (zhTruncOrientByTet m K' f' t) = _
          dsimp only [LA, LB] at hLA hLB ⊢
          rw [hLA, hLB]
        obtain ⟨hT1_dec, hT1_diff⟩ := hPosTet (mk {a}, mk {a, b}, mk {a, y}, mk {u, y}) rfl
          (hSingNePair ha hynX hay_vf).symm
          (fun h => hyb (hPairEq ha hynX hay_vf ha hb hab h).2)
          (hSingNePair ha hynX huy_vf).symm
          (fun h => hua (hPairEq huX hynX huy_vf ha hb hab h).1)
        obtain ⟨hT2_dec, hT2_diff⟩ := hPosTet (mk {a}, mk {a, b}, mk {u, b}, mk {u, y}) rfl
          (hSingNePair ha hb hub_vf).symm
          (fun h => hua (hPairEq huX hb hub_vf ha hb hab h).1)
          (hSingNePair ha hynX huy_vf).symm
          (fun h => hua (hPairEq huX hynX huy_vf ha hb hab h).1)
        have hT3 : decide (e ⊆ tetFinset (mk {a}, mk {u}, mk {u, b}, mk {u, y})) = false :=
          hNotSubRight (hNotMem4
            (hSingNePair ha hb hab).symm
            (hSingNePair huX hb hab).symm
            (fun h => hua.symm (hPairEq ha hb hab huX hb hub_vf h).1)
            (fun h => hua.symm (hPairEq ha hb hab huX hynX huy_vf h).1))
        simp only [hau, hby, and_self, ↓reduceIte]
        dsimp only [tetLk]
        rw [hEmitEq, hEraseOrient]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil,
          hT1_dec, hT2_dec, hT3, Bool.false_eq_true, ↓reduceIte, hT1_diff, hT2_diff, hιu, hιy]

  
  have hFlatFilterMap : ∀ (L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
      (((L.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)).flatMap emit) =
      L.flatMap (fun t => if decide (e₀ ⊆ tetFinset t) then emit (tetFinset t \ e₀) else []) := by
    intro L
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      cases hdec : decide (e₀ ⊆ tetFinset hd) <;>
        simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.flatMap_cons, List.nil_append, ih]

  have hLkEdgesEq : lkEdges = lkEdges₀.flatMap emit := by
    have hLhs : lkEdges = K'.tets.flatMap tetLk := by
      dsimp only [lkEdges, zhTruncTets, tetLk]
      rw [List.filter_flatMap, List.map_flatMap]
    rw [hLhs, hFlatFilterMap]
    refine List.flatMap_congr (fun t ht => ?_)
    by_cases he₀_sub : e₀ ⊆ tetFinset t
    · rw [decide_eq_true he₀_sub]
      simp only [↓reduceIte]
      have hs₀_card : (tetFinset t \ e₀).card = 2 := by
        have hsum := Finset.card_sdiff_add_card_eq_card he₀_sub
        rw [he₀_card, hValid.2.2.1 t ht] at hsum
        omega
      obtain ⟨p₀, q₀, hpq, hs₀_eq⟩ := Finset.card_eq_two.mp hs₀_card
      by_cases hp : p₀ ∈ X₀ <;> by_cases hq : q₀ ∈ X₀
      · 
        have hNotSub : ¬ Sub (tetFinset t \ e₀) := by
          rw [hs₀_eq]
          rintro ⟨_, _, y, hy_mem, _, hynX, _⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
          rcases hy_mem with rfl | rfl
          · exact hynX hp
          · exact hynX hq
        have hEmitPure : emit (tetFinset t \ e₀) = [{ι p₀, ι q₀}] := by
          dsimp only [emit]
          split_ifs
          rw [hs₀_eq]
          simp only [Finset.image_insert, Finset.image_singleton]
        rw [hEmitPure]
        rcases lt_trichotomy p₀ q₀ with hlt | rfl | hgt
        · exact h_s3_31 ht he₀_sub hlt hp hq hs₀_eq
        · exact absurd rfl hpq
        · rw [Finset.pair_comm p₀ q₀] at hs₀_eq
          rw [Finset.pair_comm (ι p₀) (ι q₀)]
          exact h_s3_31 ht he₀_sub hgt hq hp hs₀_eq
      · 
        rw [hs₀_eq, hEmitMixed hp hq]
        exact h_s4 ht he₀_sub hp hq hs₀_eq
      · 
        have hs₀_eq' : tetFinset t \ e₀ = {q₀, p₀} := hs₀_eq.trans (Finset.pair_comm p₀ q₀)
        rw [hs₀_eq', hEmitMixed hq hp]
        exact h_s4 ht he₀_sub hq hp hs₀_eq'
      · 
        have hNotSub : ¬ Sub (tetFinset t \ e₀) := by
          rw [hs₀_eq]
          rintro ⟨u, hu_mem, _, _, huX, _⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with rfl | rfl
          · exact hp huX
          · exact hq huX
        have hEmitPure : emit (tetFinset t \ e₀) = [{ι p₀, ι q₀}] := by
          dsimp only [emit]
          split_ifs
          rw [hs₀_eq]
          simp only [Finset.image_insert, Finset.image_singleton]
        rw [hEmitPure]
        exact h_s3_13 ht he₀_sub hpq hp hq hs₀_eq
    · rw [decide_eq_false he₀_sub]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h_s3_noninc ht he₀_sub

  exact ⟨ι, Sub, emit, hLkEdgesEq, h_s2.1, h_s2.2.1, h_s2.2.2.1, h_s2.2.2.2.1, h_s2.2.2.2.2⟩


theorem zh_trunc_nhd_prism_diag_and_cut_edge_links : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ))
      (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n),
      IsValidZHLoopMan3 M_carr M_bdry K' →
      let V := zhTruncMan m K' f'
      ∀ e : Finset (Fin V.n), e.card = 2 → V.isSimplexOf e →
        3 ≤ (e.biUnion (zhTruncVertSupp m K' f')).card →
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
  
  
  
  let chainEdges : ∀ {n : ℕ}, List (Fin n) → List (Finset (Fin n)) :=
    fun W => List.zipWith (fun u v => ({u, v} : Finset _)) W W.tail

  have hCE_append_cons : ∀ {n : ℕ} (L₁ L₂ : List (Fin n)) (h : Fin n),
      chainEdges (L₁ ++ h :: L₂) = chainEdges (L₁ ++ [h]) ++ chainEdges (h :: L₂) := by
    intro n L₁ L₂ h
    induction L₁ with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tl =>
        change ({a, b} : Finset (Fin n)) :: chainEdges ((b :: tl) ++ h :: L₂) =
          ({a, b} : Finset (Fin n)) :: (chainEdges ((b :: tl) ++ [h]) ++ chainEdges (h :: L₂))
        rw [ih]

  have hCE_reverse : ∀ {n : ℕ} (L : List (Fin n)),
      chainEdges L.reverse = (chainEdges L).reverse := by
    intro n L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tl =>
        have hrev : (a :: b :: tl).reverse = tl.reverse ++ b :: [a] := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        have h1 : chainEdges [b, a] = [({b, a} : Finset (Fin n))] := rfl
        have h2 : chainEdges (a :: b :: tl) =
            ({a, b} : Finset (Fin n)) :: chainEdges (b :: tl) := rfl
        rw [hrev, hCE_append_cons, ← List.reverse_cons, ih, h1, h2, List.reverse_cons,
          Finset.pair_comm b a]

  have hTet02 : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = {a, c, b, d} := by
    intro n a b c d; ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hTet03 : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = {a, d, b, c} := by
    intro n a b c d; ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hTet12 : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = {b, c, a, d} := by
    intro n a b c d; ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hTet13 : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = {b, d, a, c} := by
    intro n a b c d; ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hTet23 : ∀ {n : ℕ} (a b c d : Fin n),
      tetFinset (a, b, c, d) = {c, d, a, b} := by
    intro n a b c d; ext z; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp

  have hIns0 : ∀ {n : ℕ} (w x y z : Fin n),
      insert w ({x, y, z} : Finset (Fin n)) = {w, x, y, z} := fun _ _ _ _ => rfl
  have hIns1 : ∀ {n : ℕ} (w x y z : Fin n),
      insert w ({x, y, z} : Finset (Fin n)) = {x, w, y, z} := by
    intro n w x y z; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hIns2 : ∀ {n : ℕ} (w x y z : Fin n),
      insert w ({x, y, z} : Finset (Fin n)) = {x, y, w, z} := by
    intro n w x y z; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hIns3 : ∀ {n : ℕ} (w x y z : Fin n),
      insert w ({x, y, z} : Finset (Fin n)) = {x, y, z, w} := by
    intro n w x y z; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hSwap23 : ∀ {n : ℕ} (x y z : Fin n),
      ({x, y, z} : Finset (Fin n)) = {x, z, y} := by
    intro n x y z; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hSwap12 : ∀ {n : ℕ} (x y z : Fin n),
      ({x, y, z} : Finset (Fin n)) = {y, x, z} := by
    intro n x y z; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hUnion22 : ∀ {n : ℕ} (x₁ y₁ x₂ y₂ : Fin n),
      ({x₁, y₁} : Finset (Fin n)) ∪ {x₂, y₂} = {x₁, x₂, y₁, y₂} := by
    intro n x₁ y₁ x₂ y₂; ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp

  have hHit : ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) (x y u v : Fin n),
      tetFinset q = {x, y, u, v} →
      u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      decide (({x, y} : Finset (Fin n)) ⊆ tetFinset q) = true ∧
      tetFinset q \ ({x, y} : Finset (Fin n)) = {u, v} := by
    intro n q x y u v hq hux huy hvx hvy
    rw [hq]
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
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rintro (h | h); exact hux h; exact huy h⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rintro (h | h); exact hvx h; exact hvy h⟩

  have hMissL : ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) (x y : Fin n),
      x ≠ q.1 → x ≠ q.2.1 → x ≠ q.2.2.1 → x ≠ q.2.2.2 →
      decide (({x, y} : Finset (Fin n)) ⊆ tetFinset q) = false := by
    intro n q x y h0 h1 h2 h3
    refine decide_eq_false (fun hsub => ?_)
    have hx : x ∈ tetFinset q := hsub (Finset.mem_insert_self x {y})
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h

  have hMissR : ∀ {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) (x y : Fin n),
      y ≠ q.1 → y ≠ q.2.1 → y ≠ q.2.2.1 → y ≠ q.2.2.2 →
      decide (({x, y} : Finset (Fin n)) ⊆ tetFinset q) = false := by
    intro n q x y h0 h1 h2 h3
    refine decide_eq_false (fun hsub => ?_)
    have hy : y ∈ tetFinset q :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h
    · exact h0 h
    · exact h1 h
    · exact h2 h
    · exact h3 h

  have hListLen1 : ∀ {α : Type} (L : List α), L.length = 1 → ∃ x, L = [x] := by
    intro α L h
    cases L with
    | nil => cases h
    | cons x tl =>
      cases tl with
      | nil => exact ⟨x, rfl⟩
      | cons y tl' => simp at h

  have hListLen2 : ∀ {α : Type} (L : List α), L.length = 2 → ∃ x y, L = [x, y] := by
    intro α L h
    cases L with
    | nil => cases h
    | cons x tl =>
      cases tl with
      | nil => cases h
      | cons y tl' =>
        cases tl' with
        | nil => exact ⟨x, y, rfl⟩
        | cons z _ => simp at h

  have hPairwiseLtEq : ∀ {n : ℕ} {L₁ L₂ : List (Fin n)},
      L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ v : Fin n, v ∈ L₁ ↔ v ∈ L₂) → L₁ = L₂ := by
    intro n L₁
    induction L₁ with
    | nil =>
      intro L₂ _ _ hiff
      cases L₂ with
      | nil => rfl
      | cons b bs => exfalso; exact List.not_mem_nil ((hiff b).mpr List.mem_cons_self)
    | cons a as ih =>
      intro L₂ hp₁ hp₂ hiff
      cases L₂ with
      | nil => exfalso; exact List.not_mem_nil ((hiff a).mp List.mem_cons_self)
      | cons b bs =>
        obtain ⟨ha_lt, hp₁'⟩ := List.pairwise_cons.mp hp₁
        obtain ⟨hb_lt, hp₂'⟩ := List.pairwise_cons.mp hp₂
        have hab : a = b := by
          have ha_mem : a ∈ b :: bs := (hiff a).mp List.mem_cons_self
          have hb_mem : b ∈ a :: as := (hiff b).mpr List.mem_cons_self
          rcases List.mem_cons.mp ha_mem with h_ab | ha_bs
          · exact h_ab
          · rcases List.mem_cons.mp hb_mem with h_ba | hb_as
            · exact h_ba.symm
            · exact absurd (lt_trans (ha_lt b hb_as) (hb_lt a ha_bs)) (lt_irrefl a)
        subst hab
        congr 1
        refine ih hp₁' hp₂' (fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
        · rcases List.mem_cons.mp ((hiff v).mp (List.mem_cons_of_mem a hv)) with rfl | hv'
          · exact absurd (ha_lt v hv) (lt_irrefl v)
          · exact hv'
        · rcases List.mem_cons.mp ((hiff v).mpr (List.mem_cons_of_mem a hv)) with rfl | hv'
          · exact absurd (hb_lt v hv) (lt_irrefl v)
          · exact hv'

  
  
  
  let vertsOf : ∀ {n : ℕ}, List (Finset (Fin n)) → Finset (Fin n) :=
    fun L => Finset.univ.filter (fun u => ∃ s ∈ L, u ∈ s)
  let degOf : ∀ {n : ℕ}, List (Finset (Fin n)) → Fin n → ℕ :=
    fun L u => (L.filter (fun s => decide (u ∈ s))).length
  let AdjOf : ∀ {n : ℕ}, List (Finset (Fin n)) → Fin n → Fin n → Prop :=
    fun L a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c

  have hMonoRTG : ∀ {n : ℕ} {L₁ L₂ : List (Finset (Fin n))} {x y : Fin n},
      (∀ s ∈ L₁, s ∈ L₂) →
      Relation.ReflTransGen (AdjOf L₁) x y →
      Relation.ReflTransGen (AdjOf L₂) x y := by
    intro n L₁ L₂ x y hSub hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc, ha, hb⟩
      exact ih.tail ⟨c, hSub c hc, ha, hb⟩

  have hSymmRTG : ∀ {n : ℕ} {L : List (Finset (Fin n))} {x y : Fin n},
      Relation.ReflTransGen (AdjOf L) x y → Relation.ReflTransGen (AdjOf L) y x := by
    intro n L x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨c, hc, ha, hb⟩
      exact (Relation.ReflTransGen.single ⟨c, hc, hb, ha⟩).trans ih

  have hChainInd : ∀ {n : ℕ} (tl : List (Fin n)) (a b : Fin n),
      (a :: b :: tl).Nodup →
      let W := a :: b :: tl
      let last := (b :: tl).getLast (List.cons_ne_nil b tl)
      a ≠ last ∧
      (∀ x : Fin n, x ∈ vertsOf (chainEdges W) ↔ x ∈ W) ∧
      (∀ x ∈ W, Relation.ReflTransGen (AdjOf (chainEdges W)) a x) ∧
      (∀ x : Fin n,
        ((x = a ∨ x = last) → degOf (chainEdges W) x = 1) ∧
        ((x ∈ W ∧ x ≠ a ∧ x ≠ last) → degOf (chainEdges W) x = 2) ∧
        (x ∉ W → degOf (chainEdges W) x = 0)) := by
    intro n tl
    induction tl with
    | nil =>
      intro a b hNodup
      obtain ⟨ha_not, _⟩ := List.nodup_cons.mp hNodup
      have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_singleton.mpr rfl)
      have hlast : ([b].getLast (List.cons_ne_nil b [])) = b := rfl
      refine ⟨hab, ?_, ?_, ?_⟩
      · intro x
        simp only [vertsOf, chainEdges, List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right,
          Finset.mem_filter, Finset.mem_univ, true_and, exists_eq_left,
          Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
      · intro x hx
        rcases List.mem_cons.mp hx with hxa | hx'
        · rw [hxa]
        · rw [List.mem_singleton.mp hx']
          exact Relation.ReflTransGen.single
            ⟨{a, b}, List.mem_singleton.mpr rfl, Finset.mem_insert_self a {b},
              Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      · intro x
        rw [hlast]
        refine ⟨?_, ?_, ?_⟩
        · intro hx
          have hmem : decide (x ∈ ({a, b} : Finset (Fin n))) = true := by
            refine decide_eq_true ?_
            rcases hx with hxa | hxb
            · rw [hxa]; exact Finset.mem_insert_self a {b}
            · rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          change (List.filter (fun s => decide (x ∈ s)) [{a, b}]).length = 1
          dsimp only [List.filter]
          rw [hmem]; rfl
        · rintro ⟨hxW, hxa, hxb⟩
          exfalso
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxW
          rcases hxW with h1 | h2
          · exact hxa h1
          · exact hxb h2
        · intro hxnot
          have hmem : decide (x ∈ ({a, b} : Finset (Fin n))) = false := by
            refine decide_eq_false (fun h => hxnot ?_)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact h
          change (List.filter (fun s => decide (x ∈ s)) [{a, b}]).length = 0
          dsimp only [List.filter]
          rw [hmem]; rfl
    | cons c tl' ih =>
      intro a b hNodup
      obtain ⟨ha_not, hNodup'⟩ := List.nodup_cons.mp hNodup
      obtain ⟨hb_not, _⟩ := List.nodup_cons.mp hNodup'
      obtain ⟨hb_ne_last', hVerts', hConn', hDeg'⟩ := ih b c hNodup'
      let last' := (c :: tl').getLast (List.cons_ne_nil c tl')
      have hLastEq : (b :: c :: tl').getLast (List.cons_ne_nil b (c :: tl')) = last' :=
        List.getLast_cons (List.cons_ne_nil c tl')
      have hlast_mem_ctl : last' ∈ c :: tl' := List.getLast_mem (List.cons_ne_nil c tl')
      have ha_ne_last : a ≠ last' := fun h => ha_not (List.mem_cons_of_mem b (h ▸ hlast_mem_ctl))
      have hCE_step : chainEdges (a :: b :: c :: tl') =
          ({a, b} : Finset (Fin n)) :: chainEdges (b :: c :: tl') := rfl
      refine ⟨hLastEq ▸ ha_ne_last, ?_, ?_, ?_⟩
      · intro x
        rw [hCE_step]
        constructor
        · intro hxV
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hxV
          rcases hxV with ⟨s, hs_mem, hxs⟩
          rcases List.mem_cons.mp hs_mem with rfl | hs_tl
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
            rcases hxs with hxa | hxb
            · rw [hxa]; exact List.mem_cons_self
            · rw [hxb]; exact List.mem_cons_of_mem a List.mem_cons_self
          · refine List.mem_cons_of_mem a ((hVerts' x).mp ?_)
            simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨s, hs_tl, hxs⟩
        · intro hxW
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases List.mem_cons.mp hxW with hxa | hxb_tl
          · rw [hxa]; exact ⟨{a, b}, List.mem_cons_self, Finset.mem_insert_self a {b}⟩
          · have hxV := (hVerts' x).mpr hxb_tl
            simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hxV
            rcases hxV with ⟨s, hs, hxs⟩
            exact ⟨s, List.mem_cons_of_mem _ hs, hxs⟩
      · intro x hx
        rw [hCE_step]
        rcases List.mem_cons.mp hx with hxa | hxb
        · rw [hxa]
        · have hab_step : Relation.ReflTransGen
              (AdjOf (({a, b} : Finset (Fin n)) :: chainEdges (b :: c :: tl'))) a b :=
            Relation.ReflTransGen.single
              ⟨{a, b}, List.mem_cons_self, Finset.mem_insert_self a {b},
                Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
          have hbx_step := hMonoRTG
            (fun s hs => List.mem_cons_of_mem ({a, b} : Finset (Fin n)) hs) (hConn' x hxb)
          exact hab_step.trans hbx_step
      · have hDegConsHit : ∀ {y : Fin n}, y ∈ ({a, b} : Finset (Fin n)) →
            degOf (({a, b} : Finset (Fin n)) :: chainEdges (b :: c :: tl')) y =
              degOf (chainEdges (b :: c :: tl')) y + 1 := by
          intro y hmem
          have hd : decide (y ∈ ({a, b} : Finset (Fin n))) = true := decide_eq_true hmem
          dsimp only [degOf, List.filter]
          rw [hd]; rfl
        have hDegConsMiss : ∀ {y : Fin n}, y ∉ ({a, b} : Finset (Fin n)) →
            degOf (({a, b} : Finset (Fin n)) :: chainEdges (b :: c :: tl')) y =
              degOf (chainEdges (b :: c :: tl')) y := by
          intro y hmem
          have hd : decide (y ∈ ({a, b} : Finset (Fin n))) = false := decide_eq_false hmem
          dsimp only [degOf, List.filter]
          rw [hd]
        intro x
        rw [hLastEq, hCE_step]
        refine ⟨?_, ?_, ?_⟩
        · rintro (hxa | hxl)
          · rw [hxa, hDegConsHit (Finset.mem_insert_self a {b}), (hDeg' a).2.2 ha_not]
          · rw [hxl]
            have hnot_ab : last' ∉ ({a, b} : Finset (Fin n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · exact ha_ne_last h.symm
              · exact hb_ne_last' h.symm
            rw [hDegConsMiss hnot_ab, (hDeg' last').1 (Or.inr rfl)]
        · rintro ⟨hxW, hxa, hxlast⟩
          rcases List.mem_cons.mp hxW with h_xa | hxb_tl
          · exact absurd h_xa hxa
          · rcases List.mem_cons.mp hxb_tl with h_xb | hx_ctl
            · rw [h_xb, hDegConsHit (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)),
                (hDeg' b).1 (Or.inl rfl)]
            · have hxb : x ≠ b := fun h => hb_not (h ▸ hx_ctl)
              have hnot_ab : x ∉ ({a, b} : Finset (Fin n)) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h)
                · exact hxa h
                · exact hxb h
              rw [hDegConsMiss hnot_ab,
                (hDeg' x).2.1 ⟨List.mem_cons_of_mem b hx_ctl, hxb, hxlast⟩]
        · intro hxnot
          have hnot_W' : x ∉ b :: c :: tl' := fun h => hxnot (List.mem_cons_of_mem a h)
          have hnot_ab : x ∉ ({a, b} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (hxa | hxb)
            · exact hxnot (hxa ▸ List.mem_cons_self)
            · exact hxnot (hxb ▸ List.mem_cons_of_mem a List.mem_cons_self)
          rw [hDegConsMiss hnot_ab, (hDeg' x).2.2 hnot_W']

  have h_s2 : ∀ {N_b : ℕ} (W_man : ZHLoopMan3 N_b) (e : Finset (Fin W_man.n)),
      e.card = 2 →
      let lkEdges := (W_man.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      ((∃ W : List (Fin W_man.n), W.Nodup ∧ 2 ≤ W.length ∧ lkEdges.Perm (chainEdges W)) ∨
       (∃ (W : List (Fin W_man.n)) (u₀ : Fin W_man.n),
         W.Nodup ∧ 3 ≤ W.length ∧ W.head? = some u₀ ∧ lkEdges.Perm (chainEdges (W ++ [u₀])))) →
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ f : Finset (Fin W_man.n), W_man.isBdryFace f ∧ e ⊆ f) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ f : Finset (Fin W_man.n), W_man.isBdryFace f ∧ e ⊆ f) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro N_b W_man e he_card lkEdges lkVerts hWitness
    have hPermVerts : ∀ {L₁ L₂ : List (Finset (Fin W_man.n))},
        L₁.Perm L₂ → vertsOf L₁ = vertsOf L₂ := by
      intro L₁ L₂ hP
      ext u
      simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mp hs, hu⟩,
             fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mpr hs, hu⟩⟩
    have hPermDeg : ∀ {L₁ L₂ : List (Finset (Fin W_man.n))},
        L₁.Perm L₂ → ∀ u : Fin W_man.n, degOf L₁ u = degOf L₂ u :=
      fun hP u => (hP.filter (fun s => decide (u ∈ s))).length_eq
    have hPermConn : ∀ {L₁ L₂ : List (Finset (Fin W_man.n))},
        L₁.Perm L₂ → IsSimpleGraphConn (vertsOf L₂) L₂ → IsSimpleGraphConn (vertsOf L₁) L₁ := by
      intro L₁ L₂ hP ⟨hNe, hPaths⟩
      rw [hPermVerts hP]
      exact ⟨hNe, fun u hu v hv => hMonoRTG (fun s hs => hP.mem_iff.mpr hs) (hPaths u hu v hv)⟩

    have hDegFilter : ∀ u : Fin W_man.n, u ∉ e →
        degOf lkEdges u =
          (W_man.tets.filter (fun t => decide (insert u e ⊆ tetFinset t))).length := by
      intro u hu_not_e
      dsimp only [degOf, lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr (fun t _ => ?_)
      rw [Function.comp_apply, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, decide_eq_true_eq, Finset.mem_sdiff, Finset.insert_subset_iff]
      exact ⟨fun ⟨⟨hut, _⟩, het⟩ => ⟨hut, het⟩, fun ⟨hut, het⟩ => ⟨⟨hut, hu_not_e⟩, het⟩⟩

    have hBdryIffDeg1 :
        (∃ f : Finset (Fin W_man.n), W_man.isBdryFace f ∧ e ⊆ f) ↔
          ∃ u ∈ lkVerts, degOf lkEdges u = 1 := by
      constructor
      · rintro ⟨f, ⟨hf_card, hf_len⟩, he_sub⟩
        have hsd_card : (f \ e).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card he_sub
          omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsd_card
        have hu_mem_sd : u ∈ f \ e := hu_eq ▸ Finset.mem_singleton_self u
        have hu_not_e : u ∉ e := (Finset.mem_sdiff.mp hu_mem_sd).2
        have hf_ins : insert u e = f := by
          rw [← Finset.singleton_union, ← hu_eq, Finset.sdiff_union_of_subset he_sub]
        have hdeg1 : degOf lkEdges u = 1 := by
          rw [hDegFilter u hu_not_e, hf_ins, hf_len]
        have hu_lk : u ∈ lkVerts := by
          dsimp only [lkVerts]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, ?_⟩
          cases hflt : lkEdges.filter (fun s => decide (u ∈ s)) with
          | nil =>
            have : degOf lkEdges u = 0 := by dsimp only [degOf]; rw [hflt]; rfl
            omega
          | cons s _ =>
            have hs : s ∈ lkEdges.filter (fun s => decide (u ∈ s)) := hflt ▸ List.mem_cons_self
            obtain ⟨hs_lk, hus⟩ := List.mem_filter.mp hs
            exact ⟨s, hs_lk, of_decide_eq_true hus⟩
        exact ⟨u, hu_lk, hdeg1⟩
      · rintro ⟨u, hu_lk, hdeg1⟩
        have hu_not_e : u ∉ e := by
          obtain ⟨_, s, hs_lk, hus⟩ := Finset.mem_filter.mp hu_lk
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs_lk
          exact (Finset.mem_sdiff.mp hus).2
        refine ⟨insert u e, ⟨?_, ?_⟩, Finset.subset_insert u e⟩
        · rw [Finset.card_insert_of_notMem hu_not_e, he_card]
        · rw [← hDegFilter u hu_not_e, hdeg1]

    rcases hWitness with ⟨W, hNodup, hLen2, hPerm⟩ | ⟨W, u₀, hNodup, hLen3, hHead, hPerm⟩
    · 
      match W, hLen2 with
      | a :: b :: tl, _ =>
        obtain ⟨ha_ne_last, hVertsW, hConnW, hDegW⟩ := hChainInd tl a b hNodup
        let last := (b :: tl).getLast (List.cons_ne_nil b tl)
        let CE := chainEdges (a :: b :: tl)
        have ha_mem_W : a ∈ a :: b :: tl := List.mem_cons_self
        have hlast_mem_W : last ∈ a :: b :: tl :=
          List.mem_cons_of_mem a (List.getLast_mem (List.cons_ne_nil b tl))
        have hConnCE : IsSimpleGraphConn (vertsOf CE) CE := by
          refine ⟨⟨a, (hVertsW a).mpr ha_mem_W⟩, fun u hu v hv => ?_⟩
          exact (hSymmRTG (hConnW u ((hVertsW u).mp hu))).trans (hConnW v ((hVertsW v).mp hv))
        have hConnLk : IsSimpleGraphConn lkVerts lkEdges := hPermConn hPerm hConnCE
        have hExDeg1 : ∃ u ∈ lkVerts, degOf lkEdges u = 1 := by
          refine ⟨a, ?_, ?_⟩
          · change a ∈ vertsOf lkEdges
            rw [hPermVerts hPerm]
            exact (hVertsW a).mpr ha_mem_W
          · rw [hPermDeg hPerm a]
            exact (hDegW a).1 (Or.inl rfl)
        have hExBdry : ∃ f : Finset (Fin W_man.n), W_man.isBdryFace f ∧ e ⊆ f :=
          hBdryIffDeg1.mpr hExDeg1
        refine ⟨hConnLk, fun _ => ⟨?_, ?_⟩, fun hNot => absurd hExBdry hNot⟩
        · have hSetEq : lkVerts.filter (fun u => degOf lkEdges u = 1) = ({a, last} : Finset _) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            change (u ∈ vertsOf lkEdges ∧ degOf lkEdges u = 1) ↔ (u = a ∨ u = last)
            rw [hPermVerts hPerm, hPermDeg hPerm u, hVertsW u]
            constructor
            · rintro ⟨huW, hd1⟩
              by_contra hnot
              have hne_a : u ≠ a := fun h => hnot (Or.inl h)
              have hne_l : u ≠ last := fun h => hnot (Or.inr h)
              have hd2 := (hDegW u).2.1 ⟨huW, hne_a, hne_l⟩
              omega
            · rintro (hua | hul)
              · rw [hua]; exact ⟨ha_mem_W, (hDegW a).1 (Or.inl rfl)⟩
              · rw [hul]; exact ⟨hlast_mem_W, (hDegW last).1 (Or.inr rfl)⟩
          change (lkVerts.filter (fun u => degOf lkEdges u = 1)).card = 2
          rw [hSetEq]
          exact Finset.card_pair ha_ne_last
        · intro u hu_lk
          change degOf lkEdges u = 1 ∨ degOf lkEdges u = 2
          rw [hPermDeg hPerm u]
          have huW : u ∈ a :: b :: tl := (hVertsW u).mp (by
            change u ∈ vertsOf CE
            rw [← hPermVerts hPerm]; exact hu_lk)
          by_cases h_end : u = a ∨ u = last
          · exact Or.inl ((hDegW u).1 h_end)
          · have hne_a : u ≠ a := fun h => h_end (Or.inl h)
            have hne_l : u ≠ last := fun h => h_end (Or.inr h)
            exact Or.inr ((hDegW u).2.1 ⟨huW, hne_a, hne_l⟩)
    · 
      match W, hLen3 with
      | a :: b :: c :: tl, _ =>
        have hu₀_eq : u₀ = a := Option.some.inj hHead.symm
        rw [hu₀_eq] at hPerm
        let W₀ := a :: b :: c :: tl
        let tailW := b :: c :: tl
        have htail_ne : tailW ≠ [] := List.cons_ne_nil b (c :: tl)
        let last := tailW.getLast htail_ne
        obtain ⟨ha_ne_last, hVertsW, hConnW, hDegW⟩ := hChainInd (c :: tl) a b hNodup
        have ha_mem_W : a ∈ W₀ := List.mem_cons_self
        have hlast_mem_W : last ∈ W₀ := List.mem_cons_of_mem a (List.getLast_mem htail_ne)
        have hW₀_split : W₀ = (a :: tailW.dropLast) ++ [last] := by
          change a :: tailW = a :: (tailW.dropLast ++ [last])
          rw [List.dropLast_append_getLast htail_ne]
        have hCYC_eq : chainEdges (W₀ ++ [a]) = chainEdges W₀ ++ [({last, a} : Finset _)] := by
          calc chainEdges (W₀ ++ [a])
              = chainEdges (((a :: tailW.dropLast) ++ [last]) ++ [a]) := by rw [← hW₀_split]
            _ = chainEdges ((a :: tailW.dropLast) ++ last :: [a]) := by
                rw [List.append_assoc, List.singleton_append]
            _ = chainEdges ((a :: tailW.dropLast) ++ [last]) ++ chainEdges [last, a] :=
                hCE_append_cons (a :: tailW.dropLast) [a] last
            _ = chainEdges W₀ ++ [({last, a} : Finset _)] := by
                rw [← hW₀_split]; rfl
        let CYC := chainEdges (W₀ ++ [a])
        have hVertsCYC : vertsOf CYC = vertsOf (chainEdges W₀) := by
          dsimp only [CYC]
          rw [hCYC_eq]
          ext u
          simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
            List.mem_singleton]
          constructor
          · rintro ⟨s, hs | hs_eq, hus⟩
            · exact ⟨s, hs, hus⟩
            · rw [hs_eq] at hus
              simp only [Finset.mem_insert, Finset.mem_singleton] at hus
              have huW : u ∈ W₀ := by
                rcases hus with hul | hua
                · rw [hul]; exact hlast_mem_W
                · rw [hua]; exact ha_mem_W
              have huV := (hVertsW u).mpr huW
              simp only [vertsOf, Finset.mem_filter, Finset.mem_univ, true_and] at huV
              exact huV
          · rintro ⟨s, hs, hus⟩
            exact ⟨s, Or.inl hs, hus⟩
        have hConnCYC : IsSimpleGraphConn (vertsOf CYC) CYC := by
          rw [hVertsCYC]
          refine ⟨⟨a, (hVertsW a).mpr ha_mem_W⟩, fun u hu v hv => ?_⟩
          have hPathW := (hSymmRTG (hConnW u ((hVertsW u).mp hu))).trans
            (hConnW v ((hVertsW v).mp hv))
          dsimp only [CYC]
          rw [hCYC_eq]
          exact hMonoRTG (fun s hs => List.mem_append_left _ hs) hPathW
        have hConnLk : IsSimpleGraphConn lkVerts lkEdges := hPermConn hPerm hConnCYC
        have hAllDeg2 : ∀ u ∈ lkVerts, degOf lkEdges u = 2 := by
          intro u hu_lk
          rw [hPermDeg hPerm u]
          have hu_cyc : u ∈ vertsOf CYC := by
            rw [← hPermVerts hPerm]; exact hu_lk
          have huW : u ∈ W₀ := (hVertsW u).mp (hVertsCYC ▸ hu_cyc)
          change degOf CYC u = 2
          dsimp only [CYC, degOf]
          rw [hCYC_eq, List.filter_append, List.length_append]
          change degOf (chainEdges W₀) u +
            (([({last, a} : Finset _)]).filter (fun s => decide (u ∈ s))).length = 2
          by_cases hua : u = a
          · rw [hua]
            have hd : decide (a ∈ ({last, a} : Finset _)) = true :=
              decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
            rw [(hDegW a).1 (Or.inl rfl)]
            dsimp only [List.filter]; rw [hd]; rfl
          · by_cases hul : u = last
            · rw [hul]
              have hd : decide (last ∈ ({last, a} : Finset _)) = true :=
                decide_eq_true (Finset.mem_insert_self last {a})
              rw [(hDegW last).1 (Or.inr rfl)]
              dsimp only [List.filter]; rw [hd]; rfl
            · have hd : decide (u ∈ ({last, a} : Finset _)) = false := by
                refine decide_eq_false ?_
                simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h)
                · exact hul h
                · exact hua h
              rw [(hDegW u).2.1 ⟨huW, hua, hul⟩]
              dsimp only [List.filter]; rw [hd]; rfl
        refine ⟨hConnLk, fun hEx => ?_, fun _ => hAllDeg2⟩
        exfalso
        obtain ⟨u, hu_lk, hd1⟩ := hBdryIffDeg1.mp hEx
        have hd2 := hAllDeg2 u hu_lk
        omega

  
  
  
  intro N_base M_carr M_bdry m K' f' hValid V e he_card he_simp hGe3
  have hNodupTets : (K'.tets.map tetFinset).Nodup := hValid.2.1
  have hTetCard4 : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := hValid.2.2.1
  have hFace12 : ∀ f : Finset (Fin K'.n), f.card = 3 → K'.isSimplexOf f →
      (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
      (K'.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2 :=
    hValid.2.2.2.2.2.2.1

  let X₀ := zhTruncX0 m K' f'
  let VF := zhTruncVertFinset m K' f'
  let vSupp : Fin V.n → Finset (Fin K'.n) := zhTruncVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin V.n := zhTruncMkVert m K' f'
  let lA : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let lB : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
  let rawTet : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
      List (Fin V.n × Fin V.n × Fin V.n × Fin V.n) :=
    fun t =>
      match lA t, lB t with
      | [a₀, a₁, a₂, a₃], [] =>
          [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₃})]
      | [a₀], [b₀, b₁, b₂] =>
          [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})]
      | [a₀, a₁, a₂], [b₀] =>
          let m₀ := mk {a₀, b₀}
          let m₁ := mk {a₁, b₀}
          let m₂ := mk {a₂, b₀}
          [(mk {a₀}, mk {a₁}, mk {a₂}, m₂),
           (mk {a₀}, mk {a₁}, m₁, m₂),
           (mk {a₀}, m₀, m₁, m₂)]
      | [a₀, a₁], [b₀, b₁] =>
          let m₀₀ := mk {a₀, b₀}
          let m₀₁ := mk {a₀, b₁}
          let m₁₀ := mk {a₁, b₀}
          let m₁₁ := mk {a₁, b₁}
          [(mk {a₀}, m₀₀, m₀₁, m₁₁),
           (mk {a₀}, m₀₀, m₁₀, m₁₁),
           (mk {a₀}, mk {a₁}, m₁₀, m₁₁)]
      | _, _ => []
  let emitLk : Finset (Fin V.n) → (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
      List (Finset (Fin V.n)) :=
    fun e' t => ((rawTet t).filter (fun q => decide (e' ⊆ tetFinset q))).map (fun q => tetFinset q \ e')

  have hEvalConsHit : ∀ (e' : Finset (Fin V.n)) (q : Fin V.n × Fin V.n × Fin V.n × Fin V.n)
      (qs : List (Fin V.n × Fin V.n × Fin V.n × Fin V.n)) (s : Finset (Fin V.n)),
      decide (e' ⊆ tetFinset q) = true → tetFinset q \ e' = s →
      ((q :: qs).filter (fun r => decide (e' ⊆ tetFinset r))).map (fun r => tetFinset r \ e') =
        s :: ((qs.filter (fun r => decide (e' ⊆ tetFinset r))).map (fun r => tetFinset r \ e')) := by
    intro e' q qs s hd hsd
    dsimp only [List.filter]
    rw [hd]
    simp only [List.map_cons, hsd]

  have hEvalConsMiss : ∀ (e' : Finset (Fin V.n)) (q : Fin V.n × Fin V.n × Fin V.n × Fin V.n)
      (qs : List (Fin V.n × Fin V.n × Fin V.n × Fin V.n)),
      decide (e' ⊆ tetFinset q) = false →
      ((q :: qs).filter (fun r => decide (e' ⊆ tetFinset r))).map (fun r => tetFinset r \ e') =
        ((qs.filter (fun r => decide (e' ⊆ tetFinset r))).map (fun r => tetFinset r \ e')) := by
    intro e' q qs hd
    dsimp only [List.filter]
    rw [hd]

  have hSuppVF : ∀ u : Fin V.n, vSupp u ∈ VF :=
    fun u => ((zhTruncVertEquiv m K' f').symm u).2
  have hMkSupp : ∀ u : Fin V.n, mk (vSupp u) = u := by
    intro u
    dsimp only [mk, vSupp, V, zhTruncMan, zhTruncMkVert, zhTruncVertSupp]
    simp only [((zhTruncVertEquiv m K' f').symm u).2, ↓reduceDIte, Subtype.eta]
    exact (zhTruncVertEquiv m K' f').apply_symm_apply u
  have hSuppInj : Function.Injective vSupp := by
    intro u₁ u₂ h
    rw [← hMkSupp u₁, ← hMkSupp u₂, h]
  have hSuppMk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    have hsh : s ∈ zhTruncVertFinset m K' f' := hs
    dsimp only [mk, vSupp, V, zhTruncMan, zhTruncMkVert, zhTruncVertSupp]
    simp only [hsh, ↓reduceDIte, (zhTruncVertEquiv m K' f').symm_apply_apply]

  have hSingVF : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ VF :=
    fun ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hPairVF : ∀ {t} {a b : Fin K'.n},
      t ∈ K'.tets → a ∈ tetFinset t → b ∈ tetFinset t → a ∈ X₀ → b ∉ X₀ →
      ({a, b} : Finset (Fin K'.n)) ∈ VF := by
    intro t a b ht hat hbt haX hbX
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨haX, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbX⟩⟩,
       decide_eq_true ⟨t, ht, hat, hbt⟩⟩

  have hVFCases : ∀ {s : Finset (Fin K'.n)}, s ∈ VF →
      (∃ a ∈ X₀, s = {a}) ∨ (∃ a ∈ X₀, ∃ b ∉ X₀, s = {a, b}) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hSing | hPair
    · rcases Finset.mem_image.mp hSing with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, ha, rfl⟩
    · rcases Finset.mem_image.mp hPair with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨ha, hb⟩
      exact Or.inr ⟨a, ha, b, (Finset.mem_sdiff.mp hb).2, rfl⟩

  have hSingCard : ∀ {a : Fin K'.n}, a ∈ X₀ → (vSupp (mk {a})).card = 1 := by
    intro a ha
    rw [hSuppMk (hSingVF ha), Finset.card_singleton]
  have hMidCard : ∀ {a b : Fin K'.n},
      a ∈ X₀ → b ∉ X₀ → ({a, b} : Finset (Fin K'.n)) ∈ VF →
      (vSupp (mk {a, b})).card = 2 := by
    intro a b ha hb hvf
    rw [hSuppMk hvf]
    exact Finset.card_pair (fun h => hb (h ▸ ha))

  have hSingNe : ∀ {a₁ a₂ : Fin K'.n},
      a₁ ∈ X₀ → a₂ ∈ X₀ → a₁ ≠ a₂ → mk {a₁} ≠ mk {a₂} := by
    intro a₁ a₂ ha₁ ha₂ hne heq
    have hs : ({a₁} : Finset (Fin K'.n)) = {a₂} := by
      rw [← hSuppMk (hSingVF ha₁), ← hSuppMk (hSingVF ha₂), heq]
    exact hne (Finset.singleton_inj.mp hs)

  have hSingNeMid : ∀ {a x y : Fin K'.n},
      a ∈ X₀ → x ∈ X₀ → y ∉ X₀ → ({x, y} : Finset (Fin K'.n)) ∈ VF →
      mk {a} ≠ mk {x, y} := by
    intro a x y ha hx hy hvf heq
    have hc1 := hSingCard ha
    have hc2 := hMidCard hx hy hvf
    rw [heq] at hc1
    omega

  have hMidNeSing : ∀ {x y a : Fin K'.n},
      x ∈ X₀ → y ∉ X₀ → ({x, y} : Finset (Fin K'.n)) ∈ VF → a ∈ X₀ →
      mk {x, y} ≠ mk {a} :=
    fun hx hy hvf ha heq => hSingNeMid ha hx hy hvf heq.symm

  have hMidEqPair : ∀ {x₁ y₁ x₂ y₂ : Fin K'.n},
      x₁ ∈ X₀ → y₁ ∉ X₀ → ({x₁, y₁} : Finset (Fin K'.n)) ∈ VF →
      x₂ ∈ X₀ → y₂ ∉ X₀ → ({x₂, y₂} : Finset (Fin K'.n)) ∈ VF →
      mk {x₁, y₁} = mk {x₂, y₂} → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hvf₁ hx₂ hy₂ hvf₂ heq
    have hs : ({x₁, y₁} : Finset (Fin K'.n)) = {x₂, y₂} := by
      rw [← hSuppMk hvf₁, ← hSuppMk hvf₂, heq]
    have hx₁_mem : x₁ ∈ ({x₂, y₂} : Finset (Fin K'.n)) := hs ▸ Finset.mem_insert_self x₁ {y₁}
    have hy₁_mem : y₁ ∈ ({x₂, y₂} : Finset (Fin K'.n)) :=
      hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem hy₁_mem
    refine ⟨?_, ?_⟩
    · rcases hx₁_mem with h1 | h2
      · exact h1
      · exact absurd (h2 ▸ hx₁) hy₂
    · rcases hy₁_mem with h1 | h2
      · exact absurd (h1 ▸ hx₂) hy₁
      · exact h2

  have hMidNeL : ∀ {x₁ y₁ x₂ y₂ : Fin K'.n},
      x₁ ∈ X₀ → y₁ ∉ X₀ → ({x₁, y₁} : Finset (Fin K'.n)) ∈ VF →
      x₂ ∈ X₀ → y₂ ∉ X₀ → ({x₂, y₂} : Finset (Fin K'.n)) ∈ VF →
      x₁ ≠ x₂ → mk {x₁, y₁} ≠ mk {x₂, y₂} :=
    fun hx₁ hy₁ hvf₁ hx₂ hy₂ hvf₂ hne heq =>
      hne (hMidEqPair hx₁ hy₁ hvf₁ hx₂ hy₂ hvf₂ heq).1

  have hMidNeR : ∀ {x₁ y₁ x₂ y₂ : Fin K'.n},
      x₁ ∈ X₀ → y₁ ∉ X₀ → ({x₁, y₁} : Finset (Fin K'.n)) ∈ VF →
      x₂ ∈ X₀ → y₂ ∉ X₀ → ({x₂, y₂} : Finset (Fin K'.n)) ∈ VF →
      y₁ ≠ y₂ → mk {x₁, y₁} ≠ mk {x₂, y₂} :=
    fun hx₁ hy₁ hvf₁ hx₂ hy₂ hvf₂ hne heq =>
      hne (hMidEqPair hx₁ hy₁ hvf₁ hx₂ hy₂ hvf₂ heq).2

  have hOrientByTet : ∀ t q, tetFinset (zhTruncOrientByTet m K' f' t q) = tetFinset q := by
    intro t q
    dsimp only [zhTruncOrientByTet]
    split_ifs
    · rfl
    · exact hTet02 q.1 q.2.2.1 q.2.1 q.2.2.2

  have hRawSuppSub : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → ∀ q ∈ rawTet t, ∀ u ∈ tetFinset q, vSupp u ⊆ tetFinset t := by
    intro t ht q hq u hu
    have hMemLA : ∀ {a : Fin K'.n}, a ∈ lA t → a ∈ tetFinset t ∧ a ∈ X₀ := by
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    have hMemLB : ∀ {b : Fin K'.n}, b ∈ lB t → b ∈ tetFinset t ∧ b ∉ X₀ := by
      intro b hb
      exact of_decide_eq_true (List.mem_filter.mp hb).2
    have hSingSub : ∀ {a : Fin K'.n}, a ∈ lA t → vSupp (mk {a}) ⊆ tetFinset t := by
      intro a ha
      obtain ⟨hat, haX⟩ := hMemLA ha
      rw [hSuppMk (hSingVF haX)]
      exact Finset.singleton_subset_iff.mpr hat
    have hMidSub : ∀ {a b : Fin K'.n}, a ∈ lA t → b ∈ lB t → vSupp (mk {a, b}) ⊆ tetFinset t := by
      intro a b ha hb
      obtain ⟨hat, haX⟩ := hMemLA ha
      obtain ⟨hbt, hbX⟩ := hMemLB hb
      rw [hSuppMk (hPairVF ht hat hbt haX hbX)]
      exact Finset.insert_subset_iff.mpr ⟨hat, Finset.singleton_subset_iff.mpr hbt⟩
    dsimp only [rawTet] at hq
    split at hq
    · rename_i a₀ a₁ a₂ a₃ hLA hLB
      have ha₀ : a₀ ∈ lA t := hLA ▸ List.mem_cons_self
      have ha₁ : a₁ ∈ lA t := hLA ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have ha₂ : a₂ ∈ lA t := hLA ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha₃ : a₃ ∈ lA t := hLA ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [List.mem_singleton.mp hq] at hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub ha₀
      · exact hSingSub ha₁
      · exact hSingSub ha₂
      · exact hSingSub ha₃
    · rename_i a₀ b₀ b₁ b₂ hLA hLB
      have ha₀ : a₀ ∈ lA t := hLA ▸ List.mem_cons_self
      have hb₀ : b₀ ∈ lB t := hLB ▸ List.mem_cons_self
      have hb₁ : b₁ ∈ lB t := hLB ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have hb₂ : b₂ ∈ lB t := hLB ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.mem_singleton.mp hq] at hu
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub ha₀
      · exact hMidSub ha₀ hb₀
      · exact hMidSub ha₀ hb₁
      · exact hMidSub ha₀ hb₂
    · rename_i a₀ a₁ a₂ b₀ hLA hLB
      have ha₀ : a₀ ∈ lA t := hLA ▸ List.mem_cons_self
      have ha₁ : a₁ ∈ lA t := hLA ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have ha₂ : a₂ ∈ lA t := hLA ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hb₀ : b₀ ∈ lB t := hLB ▸ List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu <;>
        rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub ha₀
      · exact hSingSub ha₁
      · exact hSingSub ha₂
      · exact hMidSub ha₂ hb₀
      · exact hSingSub ha₀
      · exact hSingSub ha₁
      · exact hMidSub ha₁ hb₀
      · exact hMidSub ha₂ hb₀
      · exact hSingSub ha₀
      · exact hMidSub ha₀ hb₀
      · exact hMidSub ha₁ hb₀
      · exact hMidSub ha₂ hb₀
    · rename_i a₀ a₁ b₀ b₁ hLA hLB
      have ha₀ : a₀ ∈ lA t := hLA ▸ List.mem_cons_self
      have ha₁ : a₁ ∈ lA t := hLA ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have hb₀ : b₀ ∈ lB t := hLB ▸ List.mem_cons_self
      have hb₁ : b₁ ∈ lB t := hLB ▸ List.mem_cons_of_mem _ List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;>
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu <;>
        rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub ha₀
      · exact hMidSub ha₀ hb₀
      · exact hMidSub ha₀ hb₁
      · exact hMidSub ha₁ hb₁
      · exact hSingSub ha₀
      · exact hMidSub ha₀ hb₀
      · exact hMidSub ha₁ hb₀
      · exact hMidSub ha₁ hb₁
      · exact hSingSub ha₀
      · exact hSingSub ha₁
      · exact hMidSub ha₁ hb₀
      · exact hMidSub ha₁ hb₁
    · exact absurd hq List.not_mem_nil

  have hLkFlatMap : ∀ (e' : Finset (Fin V.n)),
      let F₀ := e'.biUnion vSupp
      (V.tets.filter (fun q' => decide (e' ⊆ tetFinset q'))).map (fun q' => tetFinset q' \ e') =
        (K'.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))).flatMap (emitLk e') := by
    intro e' F₀
    change ((K'.tets.flatMap (zhTruncTetEmit m K' f')).filter
        (fun q' => decide (e' ⊆ tetFinset q'))).map (fun q' => tetFinset q' \ e') =
      (K'.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))).flatMap (emitLk e')
    rw [List.filter_flatMap, List.map_flatMap]
    have hPerTet : ∀ t,
        (((zhTruncTetEmit m K' f' t).filter (fun q' => decide (e' ⊆ tetFinset q'))).map
          (fun q' => tetFinset q' \ e')) = emitLk e' t := by
      intro t
      change ((((rawTet t).map (zhTruncOrientByTet m K' f' t)).filter
          (fun q' => decide (e' ⊆ tetFinset q'))).map (fun q' => tetFinset q' \ e')) = emitLk e' t
      rw [List.filter_map, List.map_map]
      dsimp only [emitLk]
      have hfg : ((fun q' => tetFinset q' \ e') ∘ zhTruncOrientByTet m K' f' t) =
          (fun q => tetFinset q \ e') := by
        funext q; dsimp only [Function.comp_apply]; rw [hOrientByTet]
      have hfp : ((fun q' => decide (e' ⊆ tetFinset q')) ∘ zhTruncOrientByTet m K' f' t) =
          (fun q => decide (e' ⊆ tetFinset q)) := by
        funext q; dsimp only [Function.comp_apply]; rw [hOrientByTet]
      rw [hfg, hfp]
    have hDropMiss : ∀ (L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
        (∀ t ∈ L, t ∈ K'.tets) →
        L.flatMap (fun t =>
          ((zhTruncTetEmit m K' f' t).filter (fun q' => decide (e' ⊆ tetFinset q'))).map
            (fun q' => tetFinset q' \ e')) =
        (L.filter (fun t => decide (F₀ ⊆ tetFinset t))).flatMap (emitLk e') := by
      intro L hSubL
      induction L with
      | nil => rfl
      | cons t tl ih =>
        rw [List.flatMap_cons, hPerTet t, ih (fun x hx => hSubL x (List.mem_cons_of_mem t hx))]
        by_cases hF : F₀ ⊆ tetFinset t
        · have hd : decide (F₀ ⊆ tetFinset t) = true := decide_eq_true hF
          dsimp only [List.filter]; rw [hd, List.flatMap_cons]
        · have hd : decide (F₀ ⊆ tetFinset t) = false := decide_eq_false hF
          have hEmpty : emitLk e' t = [] := by
            dsimp only [emitLk]
            suffices hflt : (rawTet t).filter (fun q => decide (e' ⊆ tetFinset q)) = [] by
              rw [hflt]; rfl
            rw [List.filter_eq_nil_iff]
            intro q hq hd_eq
            have he_sub : e' ⊆ tetFinset q := of_decide_eq_true hd_eq
            exact hF (Finset.biUnion_subset.mpr (fun u hu =>
              hRawSuppSub (hSubL t List.mem_cons_self) q hq u (he_sub hu)))
          dsimp only [List.filter]; rw [hd, hEmpty, List.nil_append]
    exact hDropMiss K'.tets (fun _ h => h)

  have hSimplexUnpack : ∀ {e' : Finset (Fin V.n)},
      V.isSimplexOf e' →
      ∃ t₀ ∈ K'.tets, ∃ q₀ ∈ rawTet t₀, e' ⊆ tetFinset q₀ ∧ e'.biUnion vSupp ⊆ tetFinset t₀ := by
    rintro e' ⟨_, q', hq', he_sub⟩
    obtain ⟨t₀, ht₀, hq'_emit⟩ := List.mem_flatMap.mp hq'
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq'_emit
    rw [hOrientByTet] at he_sub
    refine ⟨t₀, ht₀, q₀, hq₀, he_sub, ?_⟩
    exact Finset.biUnion_subset.mpr (fun u hu => hRawSuppSub ht₀ q₀ hq₀ u (he_sub hu))

  have hTsCases : ∀ {F₀ : Finset (Fin K'.n)} {t₀},
      F₀.card = 3 → t₀ ∈ K'.tets → F₀ ⊆ tetFinset t₀ →
      let ts := K'.tets.filter (fun t => decide (F₀ ⊆ tetFinset t))
      (∃ t₁ w₁, ts = [t₁] ∧ t₁ ∈ K'.tets ∧ w₁ ∉ F₀ ∧ tetFinset t₁ = insert w₁ F₀) ∨
      (∃ t₁ t₂ w₁ w₂, ts = [t₁, t₂] ∧ t₁ ∈ K'.tets ∧ t₂ ∈ K'.tets ∧
        w₁ ∉ F₀ ∧ w₂ ∉ F₀ ∧ w₁ ≠ w₂ ∧
        tetFinset t₁ = insert w₁ F₀ ∧ tetFinset t₂ = insert w₂ F₀) := by
    intro F₀ t₀ hF₀_card ht₀ hF₀_sub₀ ts
    have hFourth : ∀ {t}, t ∈ ts → ∃ w, t ∈ K'.tets ∧ w ∉ F₀ ∧ tetFinset t = insert w F₀ := by
      intro t ht_ts
      obtain ⟨ht, hd⟩ := List.mem_filter.mp ht_ts
      have hsub : F₀ ⊆ tetFinset t := of_decide_eq_true hd
      have hsd : (tetFinset t \ F₀).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hsub
        have := hTetCard4 t ht
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsd
      have hw_mem : w ∈ tetFinset t \ F₀ := hw_eq ▸ Finset.mem_singleton_self w
      have hw_not : w ∉ F₀ := (Finset.mem_sdiff.mp hw_mem).2
      have htet_eq : tetFinset t = insert w F₀ := by
        rw [← Finset.singleton_union, ← hw_eq, Finset.sdiff_union_of_subset hsub]
      exact ⟨w, ht, hw_not, htet_eq⟩
    have hSimpF₀ : K'.isSimplexOf F₀ := ⟨Finset.card_pos.mp (by omega), t₀, ht₀, hF₀_sub₀⟩
    have hNodupTs : (ts.map tetFinset).Nodup :=
      hNodupTets.sublist (List.Sublist.map tetFinset List.filter_sublist)
    rcases hFace12 F₀ hF₀_card hSimpF₀ with hL1 | hL2
    · obtain ⟨t₁, hts⟩ := hListLen1 ts hL1
      have ht₁_mem : t₁ ∈ ts := hts ▸ List.mem_singleton.mpr rfl
      obtain ⟨w₁, ht₁, hw₁, heq₁⟩ := hFourth ht₁_mem
      exact Or.inl ⟨t₁, w₁, hts, ht₁, hw₁, heq₁⟩
    · obtain ⟨t₁, t₂, hts⟩ := hListLen2 ts hL2
      have ht₁_mem : t₁ ∈ ts := hts ▸ List.mem_cons_self
      have ht₂_mem : t₂ ∈ ts := hts ▸ List.mem_cons_of_mem _ List.mem_cons_self
      obtain ⟨w₁, ht₁, hw₁, heq₁⟩ := hFourth ht₁_mem
      obtain ⟨w₂, ht₂, hw₂, heq₂⟩ := hFourth ht₂_mem
      have hNodup2 : [tetFinset t₁, tetFinset t₂].Nodup := by
        simpa only [hts, List.map_cons, List.map_nil] using hNodupTs
      have htet_ne : tetFinset t₁ ≠ tetFinset t₂ := fun h =>
        (List.nodup_cons.mp hNodup2).1 (List.mem_singleton.mpr h)
      have hw_ne : w₁ ≠ w₂ := fun h => htet_ne (by rw [heq₁, heq₂, h])
      exact Or.inr ⟨t₁, t₂, w₁, w₂, hts, ht₁, ht₂, hw₁, hw₂, hw_ne, heq₁, heq₂⟩

  have hLA_eq : ∀ {t} (L : List (Fin K'.n)),
      L.Pairwise (· < ·) →
      (∀ v : Fin K'.n, v ∈ L ↔ (v ∈ tetFinset t ∧ v ∈ X₀)) →
      lA t = L := by
    intro t L hP hIff
    refine hPairwiseLtEq ((List.sortedLT_finRange K'.n).pairwise.filter _) hP (fun v => ?_)
    simp only [lA, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact (hIff v).symm

  have hLB_eq : ∀ {t} (L : List (Fin K'.n)),
      L.Pairwise (· < ·) →
      (∀ v : Fin K'.n, v ∈ L ↔ (v ∈ tetFinset t ∧ v ∉ X₀)) →
      lB t = L := by
    intro t L hP hIff
    refine hPairwiseLtEq ((List.sortedLT_finRange K'.n).pairwise.filter _) hP (fun v => ?_)
    simp only [lB, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact (hIff v).symm

  have hSplit31 : ∀ {t} {x₀ x₁ x₂ y₀ : Fin K'.n},
      tetFinset t = {x₀, x₁, x₂, y₀} →
      x₀ ∈ X₀ → x₁ ∈ X₀ → x₂ ∈ X₀ → y₀ ∉ X₀ →
      x₀ < x₁ → x₁ < x₂ →
      lA t = [x₀, x₁, x₂] ∧ lB t = [y₀] := by
    intro t x₀ x₁ x₂ y₀ htet hx₀ hx₁ hx₂ hy₀ h01 h12
    refine ⟨hLA_eq [x₀, x₁, x₂] (by simp [h01, h12, lt_trans h01 h12]) (fun v => ?_),
            hLB_eq [y₀] (by simp) (fun v => ?_)⟩
    · rw [htet]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, hx₀⟩
        · exact ⟨Or.inr (Or.inl rfl), hx₁⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hx₂⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hvX hy₀
    · rw [htet]
      simp only [List.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Or.inr (Or.inr (Or.inr rfl)), hy₀⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · exact absurd hx₀ hvX
        · exact absurd hx₁ hvX
        · exact absurd hx₂ hvX
        · rfl

  have hSplit22 : ∀ {t} {x₀ x₁ y₀ y₁ : Fin K'.n},
      tetFinset t = {x₀, x₁, y₀, y₁} →
      x₀ ∈ X₀ → x₁ ∈ X₀ → y₀ ∉ X₀ → y₁ ∉ X₀ →
      x₀ < x₁ → y₀ < y₁ →
      lA t = [x₀, x₁] ∧ lB t = [y₀, y₁] := by
    intro t x₀ x₁ y₀ y₁ htet hx₀ hx₁ hy₀ hy₁ hx01 hy01
    refine ⟨hLA_eq [x₀, x₁] (by simp [hx01]) (fun v => ?_),
            hLB_eq [y₀, y₁] (by simp [hy01]) (fun v => ?_)⟩
    · rw [htet]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hx₀⟩
        · exact ⟨Or.inr (Or.inl rfl), hx₁⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hvX hy₀
        · exact absurd hvX hy₁
    · rw [htet]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hy₀⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hy₁⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · exact absurd hx₀ hvX
        · exact absurd hx₁ hvX
        · exact Or.inl rfl
        · exact Or.inr rfl

  have hSplit13 : ∀ {t} {x₀ y₀ y₁ y₂ : Fin K'.n},
      tetFinset t = {x₀, y₀, y₁, y₂} →
      x₀ ∈ X₀ → y₀ ∉ X₀ → y₁ ∉ X₀ → y₂ ∉ X₀ →
      y₀ < y₁ → y₁ < y₂ →
      lA t = [x₀] ∧ lB t = [y₀, y₁, y₂] := by
    intro t x₀ y₀ y₁ y₂ htet hx₀ hy₀ hy₁ hy₂ h01 h12
    refine ⟨hLA_eq [x₀] (by simp) (fun v => ?_),
            hLB_eq [y₀, y₁, y₂] (by simp [h01, h12, lt_trans h01 h12]) (fun v => ?_)⟩
    · rw [htet]
      simp only [List.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl, hx₀⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · rfl
        · exact absurd hvX hy₀
        · exact absurd hvX hy₁
        · exact absurd hvX hy₂
    · rw [htet]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hy₀⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hy₁⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hy₂⟩
      · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
        · exact absurd hx₀ hvX
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

  have hRaw31 : ∀ {t a₀ a₁ a₂ b₀},
      lA t = [a₀, a₁, a₂] → lB t = [b₀] →
      rawTet t = [(mk {a₀}, mk {a₁}, mk {a₂}, mk {a₂, b₀}),
                  (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₂, b₀}),
                  (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₂, b₀})] := by
    intro t a₀ a₁ a₂ b₀ hA hB
    dsimp only [rawTet]; rw [hA, hB]

  have hRaw22 : ∀ {t a₀ a₁ b₀ b₁},
      lA t = [a₀, a₁] → lB t = [b₀, b₁] →
      rawTet t = [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁}),
                  (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁}),
                  (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})] := by
    intro t a₀ a₁ b₀ b₁ hA hB
    dsimp only [rawTet]; rw [hA, hB]

  have hRaw13 : ∀ {t a₀ b₀ b₁ b₂},
      lA t = [a₀] → lB t = [b₀, b₁, b₂] →
      rawTet t = [(mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₀, b₂})] := by
    intro t a₀ b₀ b₁ b₂ hA hB
    dsimp only [rawTet]; rw [hA, hB]

  have hSdiffSingOut : ∀ {w : Fin K'.n} {F : Finset (Fin K'.n)},
      w ∉ F → ({w} : Finset (Fin K'.n)) \ F = {w} := by
    intro w F hw
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨hz, _⟩ => hz, fun hz => ⟨hz, hz ▸ hw⟩⟩

  have hSdiffMidL : ∀ {w y : Fin K'.n} {F : Finset (Fin K'.n)},
      w ∉ F → y ∈ F → ({w, y} : Finset (Fin K'.n)) \ F = {w} := by
    intro w y F hw hy
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz | hz, hnot⟩
      · exact hz
      · exact absurd (hz ▸ hy) hnot
    · intro hz
      exact ⟨Or.inl hz, hz ▸ hw⟩

  have hSdiffMidR : ∀ {x w : Fin K'.n} {F : Finset (Fin K'.n)},
      x ∈ F → w ∉ F → ({x, w} : Finset (Fin K'.n)) \ F = {w} := by
    intro x w F hx hw
    rw [Finset.pair_comm x w]
    exact hSdiffMidL hw hx

  have hSdiffSub : ∀ {s F : Finset (Fin K'.n)},
      s ⊆ F → s \ F = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr

  
  
  
  have hSpokeGlue : ∀ (e' : Finset (Fin V.n)) (F₀ : Finset (Fin K'.n)) (t₀) (hub : Fin V.n),
      F₀ = e'.biUnion vSupp →
      F₀.card = 3 → t₀ ∈ K'.tets → F₀ ⊆ tetFinset t₀ →
      vSupp hub \ F₀ = ∅ →
      (∀ t w, t ∈ K'.tets → w ∉ F₀ → tetFinset t = insert w F₀ →
        ∃ P : List (Fin V.n),
          1 ≤ P.length ∧ P.Nodup ∧
          (∀ u ∈ P, vSupp u \ F₀ = {w}) ∧
          (emitLk e' t).Perm (chainEdges (hub :: P))) →
      ∃ W : List (Fin V.n),
        W.Nodup ∧ 2 ≤ W.length ∧
        ((V.tets.filter (fun q' => decide (e' ⊆ tetFinset q'))).map
          (fun q' => tetFinset q' \ e')).Perm (chainEdges W) := by
    intro e' F₀ t₀ hub hF₀_def hF₀_card ht₀ hF₀_sub₀ hh_emp hEmit
    rw [hLkFlatMap e', ← hF₀_def]
    rcases hTsCases hF₀_card ht₀ hF₀_sub₀ with
      ⟨t₁, w₁, hts, ht₁, hw₁, htet₁⟩ |
      ⟨t₁, t₂, w₁, w₂, hts, ht₁, ht₂, hw₁, hw₂, hw_ne, htet₁, htet₂⟩
    · obtain ⟨P₁, hlen₁, hnd₁, hsupp₁, hperm₁⟩ := hEmit t₁ w₁ ht₁ hw₁ htet₁
      rw [hts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨hub :: P₁, List.nodup_cons.mpr ⟨fun hh => ?_, hnd₁⟩, by simp; omega, hperm₁⟩
      have := hsupp₁ hub hh
      rw [hh_emp] at this
      exact Finset.singleton_ne_empty w₁ this.symm
    · obtain ⟨P₁, hlen₁, hnd₁, hsupp₁, hperm₁⟩ := hEmit t₁ w₁ ht₁ hw₁ htet₁
      obtain ⟨P₂, hlen₂, hnd₂, hsupp₂, hperm₂⟩ := hEmit t₂ w₂ ht₂ hw₂ htet₂
      rw [hts, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨P₁.reverse ++ hub :: P₂, ?_, ?_, ?_⟩
      · refine List.nodup_append'.mpr ⟨List.nodup_reverse.mpr hnd₁,
          List.nodup_cons.mpr ⟨fun hh => ?_, hnd₂⟩, fun u hu hv => ?_⟩
        · have := hsupp₂ hub hh
          rw [hh_emp] at this
          exact Finset.singleton_ne_empty w₂ this.symm
        · have hu₁ : vSupp u \ F₀ = {w₁} := hsupp₁ u (List.mem_reverse.mp hu)
          rcases List.mem_cons.mp hv with huh | hv₂
          · rw [huh, hh_emp] at hu₁
            exact Finset.singleton_ne_empty w₁ hu₁.symm
          · have hv₂' : vSupp u \ F₀ = {w₂} := hsupp₂ u hv₂
            exact hw_ne (Finset.singleton_inj.mp (hu₁.symm.trans hv₂'))
      · rw [List.length_append, List.length_reverse, List.length_cons]
        omega
      · rw [hCE_append_cons P₁.reverse P₂ hub, ← List.reverse_cons, hCE_reverse (hub :: P₁)]
        exact List.Perm.append
          (hperm₁.trans (List.reverse_perm (chainEdges (hub :: P₁))).symm) hperm₂

  have h_s3 : ∀ (u₁ u₂ : Fin V.n),
      u₁ ≠ u₂ → (vSupp u₁).card = 2 → (vSupp u₂).card = 2 →
      V.isSimplexOf ({u₁, u₂} : Finset (Fin V.n)) →
      let e' : Finset (Fin V.n) := {u₁, u₂}
      ∃ W : List (Fin V.n),
        W.Nodup ∧ 2 ≤ W.length ∧
        ((V.tets.filter (fun q' => decide (e' ⊆ tetFinset q'))).map
          (fun q' => tetFinset q' \ e')).Perm (chainEdges W) := by
    intro u₁ u₂ hu_ne hc₁ hc₂ he'_simp e'
    have hVertCard2 : ∀ {u : Fin V.n}, (vSupp u).card = 2 →
        ∃ a ∈ X₀, ∃ b ∉ X₀, ({a, b} : Finset (Fin K'.n)) ∈ VF ∧
          vSupp u = {a, b} ∧ u = mk {a, b} := by
      intro u hcu
      rcases hVFCases (hSuppVF u) with ⟨a, _, hs⟩ | ⟨a, ha, b, hb, hs⟩
      · rw [hs, Finset.card_singleton] at hcu; omega
      · exact ⟨a, ha, b, hb, hs ▸ hSuppVF u, hs, (hMkSupp u).symm ▸ (hs ▸ rfl)⟩
    obtain ⟨x₁, hx₁X, y₁, hy₁X, hvf₁, hs₁, hu₁_mk⟩ := hVertCard2 hc₁
    obtain ⟨x₂, hx₂X, y₂, hy₂X, hvf₂, hs₂, hu₂_mk⟩ := hVertCard2 hc₂
    obtain ⟨t₀, ht₀, q₀, hq₀, he'_sub₀_raw, hF₀_sub₀_raw⟩ := hSimplexUnpack he'_simp
    let F₀ := e'.biUnion vSupp
    have he'_sub₀ : e' ⊆ tetFinset q₀ := he'_sub₀_raw
    have hF₀_sub₀ : F₀ ⊆ tetFinset t₀ := hF₀_sub₀_raw
    have hF₀_union : F₀ = vSupp u₁ ∪ vSupp u₂ := by
      dsimp only [F₀, e']
      rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    have hF₀_le4 : F₀.card ≤ 4 :=
      le_trans (Finset.card_le_card hF₀_sub₀) (by rw [hTetCard4 t₀ ht₀])
    have hF₀_ge3 : 3 ≤ F₀.card := by
      by_contra hlt3
      have heq1 : vSupp u₁ = F₀ :=
        Finset.eq_of_subset_of_card_le (hF₀_union ▸ Finset.subset_union_left) (by omega)
      have heq2 : vSupp u₂ = F₀ :=
        Finset.eq_of_subset_of_card_le (hF₀_union ▸ Finset.subset_union_right) (by omega)
      exact hu_ne (hSuppInj (heq1.trans heq2.symm))
    have hF₀_34 : F₀.card = 4 ∨ F₀.card = 3 := by omega
    rcases hF₀_34 with hCard4 | hCard3
    · 
      have hF₀_eq_t₀ : F₀ = tetFinset t₀ :=
        Finset.eq_of_subset_of_card_le hF₀_sub₀ (by rw [hTetCard4 t₀ ht₀, hCard4])
      have hFilterSingle : K'.tets.filter (fun t => decide (F₀ ⊆ tetFinset t)) = [t₀] := by
        have hUnique : ∀ t ∈ K'.tets, decide (F₀ ⊆ tetFinset t) = true ↔ t = t₀ := by
          intro t ht
          rw [decide_eq_true_eq]
          refine ⟨fun hsub => ?_, fun h => h ▸ hF₀_sub₀⟩
          have htet_eq : tetFinset t = tetFinset t₀ := by
            have := Finset.eq_of_subset_of_card_le hsub (by rw [hTetCard4 t ht, hCard4])
            exact this.symm.trans hF₀_eq_t₀
          have hInjOn : ∀ (L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
              (L.map tetFinset).Nodup →
              ∀ a ∈ L, ∀ b ∈ L, tetFinset a = tetFinset b → a = b := by
            intro L hnd
            induction L with
            | nil => intro a ha; exact absurd ha List.not_mem_nil
            | cons hd tl ihL =>
              obtain ⟨hhd_not, hnd'⟩ := List.nodup_cons.mp hnd
              intro a ha b hb heq
              rcases List.mem_cons.mp ha with rfl | ha' <;>
                rcases List.mem_cons.mp hb with rfl | hb'
              · rfl
              · exact absurd (heq ▸ List.mem_map_of_mem hb') hhd_not
              · exact absurd (heq.symm ▸ List.mem_map_of_mem ha') hhd_not
              · exact ihL hnd' a ha' b hb' heq
          exact hInjOn K'.tets hNodupTets t ht t₀ ht₀ htet_eq
        have hFltUnique : ∀ (L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
            (p : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Bool),
            L.Nodup → t₀ ∈ L → (∀ x ∈ L, p x = true ↔ x = t₀) → L.filter p = [t₀] := by
          intro L p hnd hmem hiff
          induction L with
          | nil => exact absurd hmem List.not_mem_nil
          | cons hd tl ihL =>
            obtain ⟨hhd_not, hnd'⟩ := List.nodup_cons.mp hnd
            rcases List.mem_cons.mp hmem with hhd_eq | hmem'
            · rw [← hhd_eq] at hhd_not hiff ⊢
              have hp_hd : p t₀ = true := (hiff t₀ List.mem_cons_self).mpr rfl
              have hnil : tl.filter p = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy hpy
                have hy_eq := (hiff y (List.mem_cons_of_mem t₀ hy)).mp hpy
                exact hhd_not (hy_eq ▸ hy)
              dsimp only [List.filter]; rw [hp_hd, hnil]
            · have hp_hd : p hd = false := by
                cases hph : p hd
                · rfl
                · exfalso
                  have := (hiff hd List.mem_cons_self).mp hph
                  exact hhd_not (this ▸ hmem')
              dsimp only [List.filter]; rw [hp_hd]
              exact ihL hnd' hmem' (fun x hx => hiff x (List.mem_cons_of_mem hd hx))
        exact hFltUnique K'.tets _ (List.Nodup.of_map tetFinset hNodupTets) ht₀ hUnique

      have hF₀_elems : F₀ = {x₁, x₂, y₁, y₂} := by
        rw [hF₀_union, hs₁, hs₂]; exact hUnion22 x₁ y₁ x₂ y₂
      have hx_ne : x₁ ≠ x₂ := by
        intro h; subst h
        have hEq3 : F₀ = {x₁, y₁, y₂} := by
          rw [hF₀_elems]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> [rintro (rfl | rfl | rfl | rfl); rintro (rfl | rfl | rfl)] <;> simp
        have hle3 : ({x₁, y₁, y₂} : Finset (Fin K'.n)).card ≤ 3 := Finset.card_le_three
        have hc4 := hCard4; rw [hEq3] at hc4; omega
      have hy_ne : y₁ ≠ y₂ := by
        intro h; subst h
        have hEq3 : F₀ = {x₁, x₂, y₁} := by
          rw [hF₀_elems]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> [rintro (rfl | rfl | rfl | rfl); rintro (rfl | rfl | rfl)] <;> simp
        have hle3 : ({x₁, x₂, y₁} : Finset (Fin K'.n)).card ≤ 3 := Finset.card_le_three
        have hc4 := hCard4; rw [hEq3] at hc4; omega
      have hOrderXY : ∃ a₀ a₁ b₀ b₁ : Fin K'.n,
          a₀ ∈ X₀ ∧ a₁ ∈ X₀ ∧ b₀ ∉ X₀ ∧ b₁ ∉ X₀ ∧
          a₀ < a₁ ∧ b₀ < b₁ ∧
          ({x₁, x₂} : Finset (Fin K'.n)) = {a₀, a₁} ∧
          ({y₁, y₂} : Finset (Fin K'.n)) = {b₀, b₁} := by
        rcases lt_trichotomy x₁ x₂ with hxlt | hxeq | hxgt
        · rcases lt_trichotomy y₁ y₂ with hylt | hyeq | hygt
          · exact ⟨x₁, x₂, y₁, y₂, hx₁X, hx₂X, hy₁X, hy₂X, hxlt, hylt, rfl, rfl⟩
          · exact absurd hyeq hy_ne
          · exact ⟨x₁, x₂, y₂, y₁, hx₁X, hx₂X, hy₂X, hy₁X, hxlt, hygt,
              rfl, Finset.pair_comm y₁ y₂⟩
        · exact absurd hxeq hx_ne
        · rcases lt_trichotomy y₁ y₂ with hylt | hyeq | hygt
          · exact ⟨x₂, x₁, y₁, y₂, hx₂X, hx₁X, hy₁X, hy₂X, hxgt, hylt,
              Finset.pair_comm x₁ x₂, rfl⟩
          · exact absurd hyeq hy_ne
          · exact ⟨x₂, x₁, y₂, y₁, hx₂X, hx₁X, hy₂X, hy₁X, hxgt, hygt,
              Finset.pair_comm x₁ x₂, Finset.pair_comm y₁ y₂⟩
      obtain ⟨a₀, a₁, b₀, b₁, ha₀X, ha₁X, hb₀X, hb₁X, ha_lt, hb_lt, hx_pair, hy_pair⟩ := hOrderXY
      have ha_ne : a₀ ≠ a₁ := ne_of_lt ha_lt
      have hb_ne : b₀ ≠ b₁ := ne_of_lt hb_lt
      have htet_t₀ : tetFinset t₀ = {a₀, a₁, b₀, b₁} := by
        rw [← hF₀_eq_t₀, hF₀_elems]
        calc ({x₁, x₂, y₁, y₂} : Finset _)
            = ({x₁, x₂} : Finset _) ∪ {y₁, y₂} := by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
              constructor
              · rintro (rfl | rfl | rfl | rfl) <;> simp
              · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
          _ = ({a₀, a₁} : Finset _) ∪ {b₀, b₁} := by rw [hx_pair, hy_pair]
          _ = {a₀, a₁, b₀, b₁} := by
              ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
              · rintro (rfl | rfl | rfl | rfl) <;> simp
      obtain ⟨hLA_t₀, hLB_t₀⟩ := hSplit22 htet_t₀ ha₀X ha₁X hb₀X hb₁X ha_lt hb_lt
      have hRaw_t₀ := hRaw22 hLA_t₀ hLB_t₀
      have ha₀_t₀ : a₀ ∈ tetFinset t₀ := htet_t₀ ▸ by simp
      have ha₁_t₀ : a₁ ∈ tetFinset t₀ := htet_t₀ ▸ by simp
      have hb₀_t₀ : b₀ ∈ tetFinset t₀ := htet_t₀ ▸ by simp
      have hb₁_t₀ : b₁ ∈ tetFinset t₀ := htet_t₀ ▸ by simp
      have hvf00 : ({a₀, b₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha₀_t₀ hb₀_t₀ ha₀X hb₀X
      have hvf01 : ({a₀, b₁} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha₀_t₀ hb₁_t₀ ha₀X hb₁X
      have hvf10 : ({a₁, b₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha₁_t₀ hb₀_t₀ ha₁X hb₀X
      have hvf11 : ({a₁, b₁} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha₁_t₀ hb₁_t₀ ha₁X hb₁X
      have he'_diag_or_anti :
          e' = {mk {a₀, b₀}, mk {a₁, b₁}} ∨ e' = {mk {a₀, b₁}, mk {a₁, b₀}} := by
        have hx₁_ab : x₁ = a₀ ∧ x₂ = a₁ ∨ x₁ = a₁ ∧ x₂ = a₀ := by
          have h1 : x₁ ∈ ({a₀, a₁} : Finset _) := hx_pair ▸ Finset.mem_insert_self x₁ {x₂}
          have h2 : x₂ ∈ ({a₀, a₁} : Finset _) :=
            hx_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2a | h2b
          · exact absurd h2a.symm hx_ne
          · exact Or.inl ⟨rfl, h2b⟩
          · exact Or.inr ⟨rfl, h2a⟩
          · exact absurd h2b.symm hx_ne
        have hy₁_ab : y₁ = b₀ ∧ y₂ = b₁ ∨ y₁ = b₁ ∧ y₂ = b₀ := by
          have h1 : y₁ ∈ ({b₀, b₁} : Finset _) := hy_pair ▸ Finset.mem_insert_self y₁ {y₂}
          have h2 : y₂ ∈ ({b₀, b₁} : Finset _) :=
            hy_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h2a | h2b
          · exact absurd h2a.symm hy_ne
          · exact Or.inl ⟨rfl, h2b⟩
          · exact Or.inr ⟨rfl, h2a⟩
          · exact absurd h2b.symm hy_ne
        dsimp only [e']
        rw [hu₁_mk, hu₂_mk]
        rcases hx₁_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hy₁_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr (Finset.pair_comm _ _)
        · exact Or.inl (Finset.pair_comm _ _)
      have he'_eq : e' = {mk {a₀, b₀}, mk {a₁, b₁}} := by
        rcases he'_diag_or_anti with hdiag | hanti
        · exact hdiag
        · exfalso
          rw [hRaw_t₀] at hq₀
          rw [hanti] at he'_sub₀
          have hd_true : decide (({mk {a₀, b₁}, mk {a₁, b₀}} : Finset (Fin V.n)) ⊆ tetFinset q₀) = true :=
            decide_eq_true he'_sub₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
          rcases hq₀ with rfl | rfl | rfl
          · have hmiss := hMissR (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁})
              (mk {a₀, b₁}) (mk {a₁, b₀})
              (hMidNeSing ha₁X hb₀X hvf10 ha₀X)
              (hMidNeL ha₁X hb₀X hvf10 ha₀X hb₀X hvf00 ha_ne.symm)
              (hMidNeL ha₁X hb₀X hvf10 ha₀X hb₁X hvf01 ha_ne.symm)
              (hMidNeR ha₁X hb₀X hvf10 ha₁X hb₁X hvf11 hb_ne)
            exact Bool.false_ne_true (hmiss.symm.trans hd_true)
          · have hmiss := hMissL (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁})
              (mk {a₀, b₁}) (mk {a₁, b₀})
              (hMidNeSing ha₀X hb₁X hvf01 ha₀X)
              (hMidNeR ha₀X hb₁X hvf01 ha₀X hb₀X hvf00 hb_ne.symm)
              (hMidNeL ha₀X hb₁X hvf01 ha₁X hb₀X hvf10 ha_ne)
              (hMidNeL ha₀X hb₁X hvf01 ha₁X hb₁X hvf11 ha_ne)
            exact Bool.false_ne_true (hmiss.symm.trans hd_true)
          · have hmiss := hMissL (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})
              (mk {a₀, b₁}) (mk {a₁, b₀})
              (hMidNeSing ha₀X hb₁X hvf01 ha₀X)
              (hMidNeSing ha₀X hb₁X hvf01 ha₁X)
              (hMidNeL ha₀X hb₁X hvf01 ha₁X hb₀X hvf10 ha_ne)
              (hMidNeL ha₀X hb₁X hvf01 ha₁X hb₁X hvf11 ha_ne)
            exact Bool.false_ne_true (hmiss.symm.trans hd_true)
      obtain ⟨hT1_dec, hT1_sd⟩ := hHit
        (mk {a₀}, mk {a₀, b₀}, mk {a₀, b₁}, mk {a₁, b₁})
        (mk {a₀, b₀}) (mk {a₁, b₁}) (mk {a₀}) (mk {a₀, b₁})
        (hTet13 (mk {a₀}) (mk {a₀, b₀}) (mk {a₀, b₁}) (mk {a₁, b₁}))
        (hSingNeMid ha₀X ha₀X hb₀X hvf00)
        (hSingNeMid ha₀X ha₁X hb₁X hvf11)
        (hMidNeR ha₀X hb₁X hvf01 ha₀X hb₀X hvf00 hb_ne.symm)
        (hMidNeL ha₀X hb₁X hvf01 ha₁X hb₁X hvf11 ha_ne)
      obtain ⟨hT2_dec, hT2_sd⟩ := hHit
        (mk {a₀}, mk {a₀, b₀}, mk {a₁, b₀}, mk {a₁, b₁})
        (mk {a₀, b₀}) (mk {a₁, b₁}) (mk {a₀}) (mk {a₁, b₀})
        (hTet13 (mk {a₀}) (mk {a₀, b₀}) (mk {a₁, b₀}) (mk {a₁, b₁}))
        (hSingNeMid ha₀X ha₀X hb₀X hvf00)
        (hSingNeMid ha₀X ha₁X hb₁X hvf11)
        (hMidNeL ha₁X hb₀X hvf10 ha₀X hb₀X hvf00 ha_ne.symm)
        (hMidNeR ha₁X hb₀X hvf10 ha₁X hb₁X hvf11 hb_ne)
      have hT3_dec := hMissL
        (mk {a₀}, mk {a₁}, mk {a₁, b₀}, mk {a₁, b₁})
        (mk {a₀, b₀}) (mk {a₁, b₁})
        (hMidNeSing ha₀X hb₀X hvf00 ha₀X)
        (hMidNeSing ha₀X hb₀X hvf00 ha₁X)
        (hMidNeL ha₀X hb₀X hvf00 ha₁X hb₀X hvf10 ha_ne)
        (hMidNeL ha₀X hb₀X hvf00 ha₁X hb₁X hvf11 ha_ne)
      have hEmitEq : emitLk e' t₀ = [{mk {a₀, b₁}, mk {a₀}}, {mk {a₀}, mk {a₁, b₀}}] := by
        dsimp only [emitLk]
        rw [hRaw_t₀, he'_eq,
          hEvalConsHit _ _ _ _ hT1_dec hT1_sd,
          hEvalConsHit _ _ _ _ hT2_dec hT2_sd,
          hEvalConsMiss _ _ _ hT3_dec,
          List.filter_nil, List.map_nil, Finset.pair_comm (mk {a₀}) (mk {a₀, b₁})]
      refine ⟨[mk {a₀, b₁}, mk {a₀}, mk {a₁, b₀}], ?_, by simp, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h | h)
          · exact hMidNeSing ha₀X hb₁X hvf01 ha₀X h
          · exact hMidNeL ha₀X hb₁X hvf01 ha₁X hb₀X hvf10 ha_ne h
        · rw [List.mem_singleton]
          exact hSingNeMid ha₀X ha₁X hb₀X hvf10
      · rw [hLkFlatMap e', hFilterSingle, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hEmitEq]
        exact List.Perm.refl _

    · 
      by_cases hx_eq : x₁ = x₂
      · 
        subst hx_eq
        have hy_ne : y₁ ≠ y₂ := fun h => hu_ne (by rw [hu₁_mk, hu₂_mk, h])
        have hF₀_12 : F₀ = {x₁, y₁, y₂} := by
          rw [hF₀_union, hs₁, hs₂]
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        have hOrderB : ∃ b b' : Fin K'.n,
            b ∉ X₀ ∧ b' ∉ X₀ ∧ b < b' ∧
            e' = {mk {x₁, b}, mk {x₁, b'}} ∧
            F₀ = {x₁, b, b'} := by
          rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
          · refine ⟨y₁, y₂, hy₁X, hy₂X, hlt, ?_, hF₀_12⟩
            dsimp only [e']; rw [hu₁_mk, hu₂_mk]
          · exact absurd heq hy_ne
          · refine ⟨y₂, y₁, hy₂X, hy₁X, hgt, ?_, hF₀_12.trans (hSwap23 x₁ y₁ y₂)⟩
            dsimp only [e']; rw [hu₁_mk, hu₂_mk, Finset.pair_comm]
        obtain ⟨b, b', hbX, hb'X, hbb', he'_eq, hF₀_eq⟩ := hOrderB
        have hh_emp : vSupp (mk {x₁}) \ F₀ = ∅ := by
          rw [hSuppMk (hSingVF hx₁X), hF₀_eq]
          exact hSdiffSub (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x₁ {b, b'}))
        refine hSpokeGlue e' F₀ t₀ (mk {x₁}) rfl hCard3 ht₀ hF₀_sub₀ hh_emp
          (fun t w ht hw_not htet => ?_)
        have hw_ne_a : w ≠ x₁ := fun hEq => hw_not (hF₀_eq ▸ hEq ▸ by simp)
        have hw_ne_b : w ≠ b := fun hEq => hw_not (hF₀_eq ▸ hEq ▸ by simp)
        have hw_ne_b' : w ≠ b' := fun hEq => hw_not (hF₀_eq ▸ hEq ▸ by simp)
        have hbb'_ne : b ≠ b' := ne_of_lt hbb'
        have hw_t : w ∈ tetFinset t := htet ▸ Finset.mem_insert_self w F₀
        have ha_t : x₁ ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
        have hb_t : b ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
        have hb'_t : b' ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
        have hvf_ab : ({x₁, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha_t hb_t hx₁X hbX
        have hvf_ab' : ({x₁, b'} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha_t hb'_t hx₁X hb'X
        by_cases hwX : w ∈ X₀
        · rcases lt_trichotomy w x₁ with hwa | hweq | haw
          · 
            have htet22 : tetFinset t = {w, x₁, b, b'} := htet.trans (hF₀_eq ▸ hIns0 w x₁ b b')
            obtain ⟨hA, hB⟩ := hSplit22 htet22 hwX hx₁X hbX hb'X hwa hbb'
            have hvf_wb : ({w, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hw_t hb_t hwX hbX
            have hvf_wb' : ({w, b'} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hw_t hb'_t hwX hb'X
            have hT1_dec := hMissL
              (mk {w}, mk {w, b}, mk {w, b'}, mk {x₁, b'})
              (mk {x₁, b}) (mk {x₁, b'})
              (hMidNeSing hx₁X hbX hvf_ab hwX)
              (hMidNeL hx₁X hbX hvf_ab hwX hbX hvf_wb hw_ne_a.symm)
              (hMidNeL hx₁X hbX hvf_ab hwX hb'X hvf_wb' hw_ne_a.symm)
              (hMidNeR hx₁X hbX hvf_ab hx₁X hb'X hvf_ab' hbb'_ne)
            obtain ⟨hT2_dec, hT2_sd⟩ := hHit
              (mk {w}, mk {w, b}, mk {x₁, b}, mk {x₁, b'})
              (mk {x₁, b}) (mk {x₁, b'}) (mk {w}) (mk {w, b})
              (hTet23 (mk {w}) (mk {w, b}) (mk {x₁, b}) (mk {x₁, b'}))
              (hSingNeMid hwX hx₁X hbX hvf_ab)
              (hSingNeMid hwX hx₁X hb'X hvf_ab')
              (hMidNeL hwX hbX hvf_wb hx₁X hbX hvf_ab hw_ne_a)
              (hMidNeL hwX hbX hvf_wb hx₁X hb'X hvf_ab' hw_ne_a)
            obtain ⟨hT3_dec, hT3_sd⟩ := hHit
              (mk {w}, mk {x₁}, mk {x₁, b}, mk {x₁, b'})
              (mk {x₁, b}) (mk {x₁, b'}) (mk {w}) (mk {x₁})
              (hTet23 (mk {w}) (mk {x₁}) (mk {x₁, b}) (mk {x₁, b'}))
              (hSingNeMid hwX hx₁X hbX hvf_ab)
              (hSingNeMid hwX hx₁X hb'X hvf_ab')
              (hSingNeMid hx₁X hx₁X hbX hvf_ab)
              (hSingNeMid hx₁X hx₁X hb'X hvf_ab')
            refine ⟨[mk {w}, mk {w, b}], by simp, ?_, ?_, ?_⟩
            · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
              rw [List.mem_singleton]
              exact hSingNeMid hwX hwX hbX hvf_wb
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · rw [hSuppMk (hSingVF hwX)]; exact hSdiffSingOut hw_not
              · rw [hSuppMk hvf_wb]; exact hSdiffMidL hw_not (hF₀_eq ▸ by simp)
            · dsimp only [emitLk]
              rw [hRaw22 hA hB, he'_eq,
                hEvalConsMiss _ _ _ hT1_dec,
                hEvalConsHit _ _ _ _ hT2_dec hT2_sd,
                hEvalConsHit _ _ _ _ hT3_dec hT3_sd,
                List.filter_nil, List.map_nil, Finset.pair_comm (mk {w}) (mk {x₁})]
              exact List.Perm.swap _ _ []
          · exact absurd hweq hw_ne_a
          · 
            have htet22 : tetFinset t = {x₁, w, b, b'} := htet.trans (hF₀_eq ▸ hIns1 w x₁ b b')
            obtain ⟨hA, hB⟩ := hSplit22 htet22 hx₁X hwX hbX hb'X haw hbb'
            have hvf_wb : ({w, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hw_t hb_t hwX hbX
            have hvf_wb' : ({w, b'} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hw_t hb'_t hwX hb'X
            obtain ⟨hT1_dec, hT1_sd⟩ := hHit
              (mk {x₁}, mk {x₁, b}, mk {x₁, b'}, mk {w, b'})
              (mk {x₁, b}) (mk {x₁, b'}) (mk {x₁}) (mk {w, b'})
              (hTet12 (mk {x₁}) (mk {x₁, b}) (mk {x₁, b'}) (mk {w, b'}))
              (hSingNeMid hx₁X hx₁X hbX hvf_ab)
              (hSingNeMid hx₁X hx₁X hb'X hvf_ab')
              (hMidNeL hwX hb'X hvf_wb' hx₁X hbX hvf_ab hw_ne_a)
              (hMidNeL hwX hb'X hvf_wb' hx₁X hb'X hvf_ab' hw_ne_a)
            have hT2_dec := hMissR
              (mk {x₁}, mk {x₁, b}, mk {w, b}, mk {w, b'})
              (mk {x₁, b}) (mk {x₁, b'})
              (hMidNeSing hx₁X hb'X hvf_ab' hx₁X)
              (hMidNeR hx₁X hb'X hvf_ab' hx₁X hbX hvf_ab hbb'_ne.symm)
              (hMidNeL hx₁X hb'X hvf_ab' hwX hbX hvf_wb hw_ne_a.symm)
              (hMidNeL hx₁X hb'X hvf_ab' hwX hb'X hvf_wb' hw_ne_a.symm)
            have hT3_dec := hMissR
              (mk {x₁}, mk {w}, mk {w, b}, mk {w, b'})
              (mk {x₁, b}) (mk {x₁, b'})
              (hMidNeSing hx₁X hb'X hvf_ab' hx₁X)
              (hMidNeSing hx₁X hb'X hvf_ab' hwX)
              (hMidNeL hx₁X hb'X hvf_ab' hwX hbX hvf_wb hw_ne_a.symm)
              (hMidNeL hx₁X hb'X hvf_ab' hwX hb'X hvf_wb' hw_ne_a.symm)
            refine ⟨[mk {w, b'}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu
              rw [List.mem_singleton.mp hu, hSuppMk hvf_wb']
              exact hSdiffMidL hw_not (hF₀_eq ▸ by simp)
            · dsimp only [emitLk]
              rw [hRaw22 hA hB, he'_eq,
                hEvalConsHit _ _ _ _ hT1_dec hT1_sd,
                hEvalConsMiss _ _ _ hT2_dec,
                hEvalConsMiss _ _ _ hT3_dec,
                List.filter_nil, List.map_nil]
              exact List.Perm.refl _
        · 
          have hvf_aw : ({x₁, w} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha_t hw_t hx₁X hwX
          have hQ_tet : ∃ q₁, rawTet t = [q₁] ∧
              tetFinset q₁ = {mk {x₁, b}, mk {x₁, b'}, mk {x₁}, mk {x₁, w}} := by
            rcases lt_trichotomy w b with hwb | hw_eq_b | hbw
            · have htet13 : tetFinset t = {x₁, w, b, b'} := htet.trans (hF₀_eq ▸ hIns1 w x₁ b b')
              obtain ⟨hA, hB⟩ := hSplit13 htet13 hx₁X hwX hbX hb'X hwb hbb'
              exact ⟨_, hRaw13 hA hB, hTet23 (mk {x₁}) (mk {x₁, w}) (mk {x₁, b}) (mk {x₁, b'})⟩
            · exact absurd hw_eq_b hw_ne_b
            · rcases lt_trichotomy w b' with hwb' | hw_eq_b' | hb'w
              · have htet13 : tetFinset t = {x₁, b, w, b'} := htet.trans (hF₀_eq ▸ hIns2 w x₁ b b')
                obtain ⟨hA, hB⟩ := hSplit13 htet13 hx₁X hbX hwX hb'X hbw hwb'
                exact ⟨_, hRaw13 hA hB, hTet13 (mk {x₁}) (mk {x₁, b}) (mk {x₁, w}) (mk {x₁, b'})⟩
              · exact absurd hw_eq_b' hw_ne_b'
              · have htet13 : tetFinset t = {x₁, b, b', w} := htet.trans (hF₀_eq ▸ hIns3 w x₁ b b')
                obtain ⟨hA, hB⟩ := hSplit13 htet13 hx₁X hbX hb'X hwX hbb' hb'w
                exact ⟨_, hRaw13 hA hB, hTet12 (mk {x₁}) (mk {x₁, b}) (mk {x₁, b'}) (mk {x₁, w})⟩
          obtain ⟨q₁, hRaw1, hq₁_set⟩ := hQ_tet
          obtain ⟨hQ_dec, hQ_sd⟩ := hHit q₁ (mk {x₁, b}) (mk {x₁, b'}) (mk {x₁}) (mk {x₁, w}) hq₁_set
            (hSingNeMid hx₁X hx₁X hbX hvf_ab)
            (hSingNeMid hx₁X hx₁X hb'X hvf_ab')
            (hMidNeR hx₁X hwX hvf_aw hx₁X hbX hvf_ab hw_ne_b)
            (hMidNeR hx₁X hwX hvf_aw hx₁X hb'X hvf_ab' hw_ne_b')
          refine ⟨[mk {x₁, w}], by simp, List.nodup_singleton _, ?_, ?_⟩
          · intro u hu
            rw [List.mem_singleton.mp hu, hSuppMk hvf_aw]
            exact hSdiffMidR (hF₀_eq ▸ by simp) hw_not
          · dsimp only [emitLk]
            rw [hRaw1, he'_eq, hEvalConsHit _ _ _ _ hQ_dec hQ_sd, List.filter_nil, List.map_nil]
            exact List.Perm.refl _
      · 
        have hy_eq : y₁ = y₂ := by
          by_contra hy_ne
          have hAllNe : x₁ ∉ ({x₂, y₁, y₂} : Finset _) ∧
              x₂ ∉ ({y₁, y₂} : Finset _) ∧ y₁ ∉ ({y₂} : Finset _) := by
            refine ⟨?_, ?_, by simp [hy_ne]⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h | h)
              · exact hx_eq h
              · exact hy₁X (h ▸ hx₁X)
              · exact hy₂X (h ▸ hx₁X)
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · exact hy₁X (h ▸ hx₂X)
              · exact hy₂X (h ▸ hx₂X)
          have hF₀_4 : F₀ = insert x₁ (insert x₂ (insert y₁ {y₂})) := by
            rw [hF₀_union, hs₁, hs₂]; exact hUnion22 x₁ y₁ x₂ y₂
          have hc4 : F₀.card = 4 := by
            rw [hF₀_4, Finset.card_insert_of_notMem hAllNe.1,
              Finset.card_insert_of_notMem hAllNe.2.1,
              Finset.card_insert_of_notMem hAllNe.2.2, Finset.card_singleton]
          omega
        subst hy_eq
        have hF₀_12 : F₀ = {x₁, x₂, y₁} := by
          rw [hF₀_union, hs₁, hs₂]
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
          · rintro (rfl | rfl | rfl) <;> simp
        have hOrderA : ∃ a a' : Fin K'.n,
            a ∈ X₀ ∧ a' ∈ X₀ ∧ a < a' ∧
            e' = {mk {a, y₁}, mk {a', y₁}} ∧
            F₀ = {a, a', y₁} := by
          rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
          · refine ⟨x₁, x₂, hx₁X, hx₂X, hlt, ?_, hF₀_12⟩
            dsimp only [e']; rw [hu₁_mk, hu₂_mk]
          · exact absurd heq hx_eq
          · refine ⟨x₂, x₁, hx₂X, hx₁X, hgt, ?_, hF₀_12.trans (hSwap12 x₁ x₂ y₁)⟩
            dsimp only [e']; rw [hu₁_mk, hu₂_mk, Finset.pair_comm]
        obtain ⟨a, a', haX, ha'X, haa', he'_eq, hF₀_eq⟩ := hOrderA
        have haa'_ne : a ≠ a' := ne_of_lt haa'
        have hh_emp : vSupp (mk {a}) \ F₀ = ∅ := by
          rw [hSuppMk (hSingVF haX), hF₀_eq]
          exact hSdiffSub (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {a', y₁}))
        refine hSpokeGlue e' F₀ t₀ (mk {a}) rfl hCard3 ht₀ hF₀_sub₀ hh_emp
          (fun t w ht hw_not htet => ?_)
        have hw_ne_a : w ≠ a := fun hEq => hw_not (hF₀_eq ▸ hEq ▸ by simp)
        have hw_ne_a' : w ≠ a' := fun hEq => hw_not (hF₀_eq ▸ hEq ▸ by simp)
        have hw_ne_b : w ≠ y₁ := fun hEq => hw_not (hF₀_eq ▸ hEq ▸ by simp)
        have hw_t : w ∈ tetFinset t := htet ▸ Finset.mem_insert_self w F₀
        have ha_t : a ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
        have ha'_t : a' ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
        have hb_t : y₁ ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
        have hvf_ab : ({a, y₁} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha_t hb_t haX hy₁X
        have hvf_a'b : ({a', y₁} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha'_t hb_t ha'X hy₁X
        by_cases hwX : w ∈ X₀
        · have hvf_wb : ({w, y₁} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hw_t hb_t hwX hy₁X
          rcases lt_trichotomy w a with hwa | hw_eq_a | haw
          · 
            have htet31 : tetFinset t = {w, a, a', y₁} := htet.trans (hF₀_eq ▸ hIns0 w a a' y₁)
            obtain ⟨hA, hB⟩ := hSplit31 htet31 hwX haX ha'X hy₁X hwa haa'
            have hP1_dec := hMissL
              (mk {w}, mk {a}, mk {a'}, mk {a', y₁})
              (mk {a, y₁}) (mk {a', y₁})
              (hMidNeSing haX hy₁X hvf_ab hwX)
              (hMidNeSing haX hy₁X hvf_ab haX)
              (hMidNeSing haX hy₁X hvf_ab ha'X)
              (hMidNeL haX hy₁X hvf_ab ha'X hy₁X hvf_a'b haa'_ne)
            obtain ⟨hP2_dec, hP2_sd⟩ := hHit
              (mk {w}, mk {a}, mk {a, y₁}, mk {a', y₁})
              (mk {a, y₁}) (mk {a', y₁}) (mk {w}) (mk {a})
              (hTet23 (mk {w}) (mk {a}) (mk {a, y₁}) (mk {a', y₁}))
              (hSingNeMid hwX haX hy₁X hvf_ab)
              (hSingNeMid hwX ha'X hy₁X hvf_a'b)
              (hSingNeMid haX haX hy₁X hvf_ab)
              (hSingNeMid haX ha'X hy₁X hvf_a'b)
            obtain ⟨hP3_dec, hP3_sd⟩ := hHit
              (mk {w}, mk {w, y₁}, mk {a, y₁}, mk {a', y₁})
              (mk {a, y₁}) (mk {a', y₁}) (mk {w}) (mk {w, y₁})
              (hTet23 (mk {w}) (mk {w, y₁}) (mk {a, y₁}) (mk {a', y₁}))
              (hSingNeMid hwX haX hy₁X hvf_ab)
              (hSingNeMid hwX ha'X hy₁X hvf_a'b)
              (hMidNeL hwX hy₁X hvf_wb haX hy₁X hvf_ab hw_ne_a)
              (hMidNeL hwX hy₁X hvf_wb ha'X hy₁X hvf_a'b hw_ne_a')
            refine ⟨[mk {w}, mk {w, y₁}], by simp, ?_, ?_, ?_⟩
            · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
              rw [List.mem_singleton]
              exact hSingNeMid hwX hwX hy₁X hvf_wb
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · rw [hSuppMk (hSingVF hwX)]; exact hSdiffSingOut hw_not
              · rw [hSuppMk hvf_wb]; exact hSdiffMidL hw_not (hF₀_eq ▸ by simp)
            · dsimp only [emitLk]
              rw [hRaw31 hA hB, he'_eq,
                hEvalConsMiss _ _ _ hP1_dec,
                hEvalConsHit _ _ _ _ hP2_dec hP2_sd,
                hEvalConsHit _ _ _ _ hP3_dec hP3_sd,
                List.filter_nil, List.map_nil, Finset.pair_comm (mk {w}) (mk {a})]
              exact List.Perm.refl _
          · exact absurd hw_eq_a hw_ne_a
          · rcases lt_trichotomy w a' with hwa' | hw_eq_a' | ha'w
            · 
              have htet31 : tetFinset t = {a, w, a', y₁} := htet.trans (hF₀_eq ▸ hIns1 w a a' y₁)
              obtain ⟨hA, hB⟩ := hSplit31 htet31 haX hwX ha'X hy₁X haw hwa'
              have hP1_dec := hMissL
                (mk {a}, mk {w}, mk {a'}, mk {a', y₁})
                (mk {a, y₁}) (mk {a', y₁})
                (hMidNeSing haX hy₁X hvf_ab haX)
                (hMidNeSing haX hy₁X hvf_ab hwX)
                (hMidNeSing haX hy₁X hvf_ab ha'X)
                (hMidNeL haX hy₁X hvf_ab ha'X hy₁X hvf_a'b haa'_ne)
              have hP2_dec := hMissL
                (mk {a}, mk {w}, mk {w, y₁}, mk {a', y₁})
                (mk {a, y₁}) (mk {a', y₁})
                (hMidNeSing haX hy₁X hvf_ab haX)
                (hMidNeSing haX hy₁X hvf_ab hwX)
                (hMidNeL haX hy₁X hvf_ab hwX hy₁X hvf_wb hw_ne_a.symm)
                (hMidNeL haX hy₁X hvf_ab ha'X hy₁X hvf_a'b haa'_ne)
              obtain ⟨hP3_dec, hP3_sd⟩ := hHit
                (mk {a}, mk {a, y₁}, mk {w, y₁}, mk {a', y₁})
                (mk {a, y₁}) (mk {a', y₁}) (mk {a}) (mk {w, y₁})
                (hTet13 (mk {a}) (mk {a, y₁}) (mk {w, y₁}) (mk {a', y₁}))
                (hSingNeMid haX haX hy₁X hvf_ab)
                (hSingNeMid haX ha'X hy₁X hvf_a'b)
                (hMidNeL hwX hy₁X hvf_wb haX hy₁X hvf_ab hw_ne_a)
                (hMidNeL hwX hy₁X hvf_wb ha'X hy₁X hvf_a'b hw_ne_a')
              refine ⟨[mk {w, y₁}], by simp, List.nodup_singleton _, ?_, ?_⟩
              · intro u hu
                rw [List.mem_singleton.mp hu, hSuppMk hvf_wb]
                exact hSdiffMidL hw_not (hF₀_eq ▸ by simp)
              · dsimp only [emitLk]
                rw [hRaw31 hA hB, he'_eq,
                  hEvalConsMiss _ _ _ hP1_dec,
                  hEvalConsMiss _ _ _ hP2_dec,
                  hEvalConsHit _ _ _ _ hP3_dec hP3_sd,
                  List.filter_nil, List.map_nil]
                exact List.Perm.refl _
            · exact absurd hw_eq_a' hw_ne_a'
            · 
              have htet31 : tetFinset t = {a, a', w, y₁} := htet.trans (hF₀_eq ▸ hIns2 w a a' y₁)
              obtain ⟨hA, hB⟩ := hSplit31 htet31 haX ha'X hwX hy₁X haa' ha'w
              have hP1_dec := hMissL
                (mk {a}, mk {a'}, mk {w}, mk {w, y₁})
                (mk {a, y₁}) (mk {a', y₁})
                (hMidNeSing haX hy₁X hvf_ab haX)
                (hMidNeSing haX hy₁X hvf_ab ha'X)
                (hMidNeSing haX hy₁X hvf_ab hwX)
                (hMidNeL haX hy₁X hvf_ab hwX hy₁X hvf_wb hw_ne_a.symm)
              have hP2_dec := hMissL
                (mk {a}, mk {a'}, mk {a', y₁}, mk {w, y₁})
                (mk {a, y₁}) (mk {a', y₁})
                (hMidNeSing haX hy₁X hvf_ab haX)
                (hMidNeSing haX hy₁X hvf_ab ha'X)
                (hMidNeL haX hy₁X hvf_ab ha'X hy₁X hvf_a'b haa'_ne)
                (hMidNeL haX hy₁X hvf_ab hwX hy₁X hvf_wb hw_ne_a.symm)
              obtain ⟨hP3_dec, hP3_sd⟩ := hHit
                (mk {a}, mk {a, y₁}, mk {a', y₁}, mk {w, y₁})
                (mk {a, y₁}) (mk {a', y₁}) (mk {a}) (mk {w, y₁})
                (hTet12 (mk {a}) (mk {a, y₁}) (mk {a', y₁}) (mk {w, y₁}))
                (hSingNeMid haX haX hy₁X hvf_ab)
                (hSingNeMid haX ha'X hy₁X hvf_a'b)
                (hMidNeL hwX hy₁X hvf_wb haX hy₁X hvf_ab hw_ne_a)
                (hMidNeL hwX hy₁X hvf_wb ha'X hy₁X hvf_a'b hw_ne_a')
              refine ⟨[mk {w, y₁}], by simp, List.nodup_singleton _, ?_, ?_⟩
              · intro u hu
                rw [List.mem_singleton.mp hu, hSuppMk hvf_wb]
                exact hSdiffMidL hw_not (hF₀_eq ▸ by simp)
              · dsimp only [emitLk]
                rw [hRaw31 hA hB, he'_eq,
                  hEvalConsMiss _ _ _ hP1_dec,
                  hEvalConsMiss _ _ _ hP2_dec,
                  hEvalConsHit _ _ _ _ hP3_dec hP3_sd,
                  List.filter_nil, List.map_nil]
                exact List.Perm.refl _
        · 
          have hvf_aw : ({a, w} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha_t hw_t haX hwX
          have hvf_a'w : ({a', w} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha'_t hw_t ha'X hwX
          rcases lt_trichotomy w y₁ with hwb | hw_eq_b | hbw
          · 
            have htet22 : tetFinset t = {a, a', w, y₁} := htet.trans (hF₀_eq ▸ hIns2 w a a' y₁)
            obtain ⟨hA, hB⟩ := hSplit22 htet22 haX ha'X hwX hy₁X haa' hwb
            obtain ⟨hT1_dec, hT1_sd⟩ := hHit
              (mk {a}, mk {a, w}, mk {a, y₁}, mk {a', y₁})
              (mk {a, y₁}) (mk {a', y₁}) (mk {a}) (mk {a, w})
              (hTet23 (mk {a}) (mk {a, w}) (mk {a, y₁}) (mk {a', y₁}))
              (hSingNeMid haX haX hy₁X hvf_ab)
              (hSingNeMid haX ha'X hy₁X hvf_a'b)
              (hMidNeR haX hwX hvf_aw haX hy₁X hvf_ab hw_ne_b)
              (hMidNeL haX hwX hvf_aw ha'X hy₁X hvf_a'b haa'_ne)
            have hT2_dec := hMissL
              (mk {a}, mk {a, w}, mk {a', w}, mk {a', y₁})
              (mk {a, y₁}) (mk {a', y₁})
              (hMidNeSing haX hy₁X hvf_ab haX)
              (hMidNeR haX hy₁X hvf_ab haX hwX hvf_aw hw_ne_b.symm)
              (hMidNeL haX hy₁X hvf_ab ha'X hwX hvf_a'w haa'_ne)
              (hMidNeL haX hy₁X hvf_ab ha'X hy₁X hvf_a'b haa'_ne)
            have hT3_dec := hMissL
              (mk {a}, mk {a'}, mk {a', w}, mk {a', y₁})
              (mk {a, y₁}) (mk {a', y₁})
              (hMidNeSing haX hy₁X hvf_ab haX)
              (hMidNeSing haX hy₁X hvf_ab ha'X)
              (hMidNeL haX hy₁X hvf_ab ha'X hwX hvf_a'w haa'_ne)
              (hMidNeL haX hy₁X hvf_ab ha'X hy₁X hvf_a'b haa'_ne)
            refine ⟨[mk {a, w}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu
              rw [List.mem_singleton.mp hu, hSuppMk hvf_aw]
              exact hSdiffMidR (hF₀_eq ▸ by simp) hw_not
            · dsimp only [emitLk]
              rw [hRaw22 hA hB, he'_eq,
                hEvalConsHit _ _ _ _ hT1_dec hT1_sd,
                hEvalConsMiss _ _ _ hT2_dec,
                hEvalConsMiss _ _ _ hT3_dec,
                List.filter_nil, List.map_nil]
              exact List.Perm.refl _
          · exact absurd hw_eq_b hw_ne_b
          · 
            have htet22 : tetFinset t = {a, a', y₁, w} := htet.trans (hF₀_eq ▸ hIns3 w a a' y₁)
            obtain ⟨hA, hB⟩ := hSplit22 htet22 haX ha'X hy₁X hwX haa' hbw
            have hT1_dec := hMissR
              (mk {a}, mk {a, y₁}, mk {a, w}, mk {a', w})
              (mk {a, y₁}) (mk {a', y₁})
              (hMidNeSing ha'X hy₁X hvf_a'b haX)
              (hMidNeL ha'X hy₁X hvf_a'b haX hy₁X hvf_ab haa'_ne.symm)
              (hMidNeL ha'X hy₁X hvf_a'b haX hwX hvf_aw haa'_ne.symm)
              (hMidNeR ha'X hy₁X hvf_a'b ha'X hwX hvf_a'w hw_ne_b.symm)
            obtain ⟨hT2_dec, hT2_sd⟩ := hHit
              (mk {a}, mk {a, y₁}, mk {a', y₁}, mk {a', w})
              (mk {a, y₁}) (mk {a', y₁}) (mk {a}) (mk {a', w})
              (hTet12 (mk {a}) (mk {a, y₁}) (mk {a', y₁}) (mk {a', w}))
              (hSingNeMid haX haX hy₁X hvf_ab)
              (hSingNeMid haX ha'X hy₁X hvf_a'b)
              (hMidNeL ha'X hwX hvf_a'w haX hy₁X hvf_ab haa'_ne.symm)
              (hMidNeR ha'X hwX hvf_a'w ha'X hy₁X hvf_a'b hw_ne_b)
            have hT3_dec := hMissL
              (mk {a}, mk {a'}, mk {a', y₁}, mk {a', w})
              (mk {a, y₁}) (mk {a', y₁})
              (hMidNeSing haX hy₁X hvf_ab haX)
              (hMidNeSing haX hy₁X hvf_ab ha'X)
              (hMidNeL haX hy₁X hvf_ab ha'X hy₁X hvf_a'b haa'_ne)
              (hMidNeL haX hy₁X hvf_ab ha'X hwX hvf_a'w haa'_ne)
            refine ⟨[mk {a', w}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu
              rw [List.mem_singleton.mp hu, hSuppMk hvf_a'w]
              exact hSdiffMidR (hF₀_eq ▸ by simp) hw_not
            · dsimp only [emitLk]
              rw [hRaw22 hA hB, he'_eq,
                hEvalConsMiss _ _ _ hT1_dec,
                hEvalConsHit _ _ _ _ hT2_dec hT2_sd,
                hEvalConsMiss _ _ _ hT3_dec,
                List.filter_nil, List.map_nil]
              exact List.Perm.refl _

  
  
  
  have h_s4 : ∀ (u₁ u₂ : Fin V.n),
      (vSupp u₁).card = 1 → (vSupp u₂).card = 2 →
      V.isSimplexOf ({u₁, u₂} : Finset (Fin V.n)) →
      3 ≤ (({u₁, u₂} : Finset (Fin V.n)).biUnion vSupp).card →
      let e' : Finset (Fin V.n) := {u₁, u₂}
      let lkEdges' := (V.tets.filter (fun q' => decide (e' ⊆ tetFinset q'))).map
        (fun q' => tetFinset q' \ e')
      (∃ W : List (Fin V.n), W.Nodup ∧ 2 ≤ W.length ∧ lkEdges'.Perm (chainEdges W)) ∨
      (∃ (W : List (Fin V.n)) (u₀ : Fin V.n),
        W.Nodup ∧ 3 ≤ W.length ∧ W.head? = some u₀ ∧ lkEdges'.Perm (chainEdges (W ++ [u₀]))) := by
    intro u₁ u₂ hc₁ hc₂ he'_simp hGe3' e' lkEdges'
    have hVert1 : ∃ a ∈ X₀, vSupp u₁ = {a} ∧ u₁ = mk {a} := by
      rcases hVFCases (hSuppVF u₁) with ⟨a, ha, hs⟩ | ⟨a, ha, b, hb, hs⟩
      · exact ⟨a, ha, hs, (hMkSupp u₁).symm ▸ (hs ▸ rfl)⟩
      · have hab_ne : a ≠ b := fun h => hb (h ▸ ha)
        rw [hs, Finset.card_pair hab_ne] at hc₁; omega
    have hVert2 : ∃ a' ∈ X₀, ∃ b ∉ X₀, ({a', b} : Finset (Fin K'.n)) ∈ VF ∧
        vSupp u₂ = {a', b} ∧ u₂ = mk {a', b} := by
      rcases hVFCases (hSuppVF u₂) with ⟨a, _, hs⟩ | ⟨a', ha', b, hb, hs⟩
      · rw [hs, Finset.card_singleton] at hc₂; omega
      · exact ⟨a', ha', b, hb, hs ▸ hSuppVF u₂, hs, (hMkSupp u₂).symm ▸ (hs ▸ rfl)⟩
    obtain ⟨a, haX, hs₁, hu₁_mk⟩ := hVert1
    obtain ⟨a', ha'X, b, hbX, hvf_a'b₀, hs₂, hu₂_mk⟩ := hVert2
    obtain ⟨t₀, ht₀, q₀, hq₀, he'_sub₀_raw, hF₀_sub₀_raw⟩ := hSimplexUnpack he'_simp
    let F₀ := e'.biUnion vSupp
    have he'_sub₀ : e' ⊆ tetFinset q₀ := he'_sub₀_raw
    have hF₀_sub₀ : F₀ ⊆ tetFinset t₀ := hF₀_sub₀_raw
    have he'_eq : e' = {mk {a}, mk {a', b}} := by
      dsimp only [e']; rw [hu₁_mk, hu₂_mk]
    have hF₀_eq : F₀ = {a, a', b} := by
      dsimp only [F₀, e']
      rw [Finset.biUnion_insert, Finset.singleton_biUnion, hs₁, hs₂, Finset.singleton_union]
    have hF₀_card : F₀.card = 3 := by
      have hle3 : F₀.card ≤ 3 := hF₀_eq ▸ Finset.card_le_three
      have hge3 : 3 ≤ F₀.card := hGe3'
      omega
    have haa'_ne : a ≠ a' := by
      intro h; subst h
      have hEq2 : F₀ = {a, b} := by
        rw [hF₀_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> [rintro (rfl | rfl | rfl); rintro (rfl | rfl)] <;> simp
      have hle2 : ({a, b} : Finset (Fin K'.n)).card ≤ 2 := Finset.card_le_two
      have hc3 := hF₀_card; rw [hEq2] at hc3; omega

    have ha_t₀ : a ∈ tetFinset t₀ := hF₀_sub₀ (by rw [hF₀_eq]; simp)
    have ha'_t₀ : a' ∈ tetFinset t₀ := hF₀_sub₀ (by rw [hF₀_eq]; simp)
    have hb_t₀ : b ∈ tetFinset t₀ := hF₀_sub₀ (by rw [hF₀_eq]; simp)
    have hvf_ab : ({a, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha_t₀ hb_t₀ haX hbX

    
    have haa' : a < a' := by
      rcases lt_trichotomy a a' with hlt | heq | ha'a
      · exact hlt
      · exact absurd heq haa'_ne
      · exfalso
        have hsd₀ : (tetFinset t₀ \ F₀).card = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card hF₀_sub₀
          have h2 := hTetCard4 t₀ ht₀
          omega
        obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hsd₀
        have hw₀_mem : w₀ ∈ tetFinset t₀ \ F₀ := hw₀_eq ▸ Finset.mem_singleton_self w₀
        have hw₀_not : w₀ ∉ F₀ := (Finset.mem_sdiff.mp hw₀_mem).2
        have htet₀ : tetFinset t₀ = insert w₀ F₀ := by
          rw [← Finset.singleton_union, ← hw₀_eq, Finset.sdiff_union_of_subset hF₀_sub₀]
        have hw₀_ne_a : w₀ ≠ a := fun h => hw₀_not (hF₀_eq ▸ h ▸ by simp)
        have hw₀_ne_a' : w₀ ≠ a' := fun h => hw₀_not (hF₀_eq ▸ h ▸ by simp)
        have hw₀_ne_b : w₀ ≠ b := fun h => hw₀_not (hF₀_eq ▸ h ▸ by simp)
        have hw₀_t₀ : w₀ ∈ tetFinset t₀ := htet₀ ▸ Finset.mem_insert_self w₀ F₀
        have hd_true : decide (({mk {a}, mk {a', b}} : Finset (Fin V.n)) ⊆ tetFinset q₀) = true :=
          decide_eq_true (he'_eq ▸ he'_sub₀)
        have hF₀_swap : F₀ = {a', a, b} := hF₀_eq.trans (hSwap12 a a' b)
        by_cases hw₀X : w₀ ∈ X₀
        · have hvf_w₀b : ({w₀, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ hw₀_t₀ hb_t₀ hw₀X hbX
          rcases lt_trichotomy w₀ a' with hwa' | hweq | ha'w
          · have ht31 : tetFinset t₀ = {w₀, a', a, b} := htet₀.trans (hF₀_swap ▸ hIns0 w₀ a' a b)
            obtain ⟨hA, hB⟩ := hSplit31 ht31 hw₀X ha'X haX hbX hwa' ha'a
            rw [hRaw31 hA hB] at hq₀
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
            rcases hq₀ with rfl | rfl | rfl
            · have hm := hMissR (mk {w₀}, mk {a'}, mk {a}, mk {a, b}) (mk {a}) (mk {a', b})
                (hMidNeSing ha'X hbX hvf_a'b₀ hw₀X)
                (hMidNeSing ha'X hbX hvf_a'b₀ ha'X)
                (hMidNeSing ha'X hbX hvf_a'b₀ haX)
                (hMidNeL ha'X hbX hvf_a'b₀ haX hbX hvf_ab haa'_ne.symm)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
            · have hm := hMissL (mk {w₀}, mk {a'}, mk {a', b}, mk {a, b}) (mk {a}) (mk {a', b})
                (hSingNe haX hw₀X hw₀_ne_a.symm)
                (hSingNe haX ha'X haa'_ne)
                (hSingNeMid haX ha'X hbX hvf_a'b₀)
                (hSingNeMid haX haX hbX hvf_ab)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
            · have hm := hMissL (mk {w₀}, mk {w₀, b}, mk {a', b}, mk {a, b}) (mk {a}) (mk {a', b})
                (hSingNe haX hw₀X hw₀_ne_a.symm)
                (hSingNeMid haX hw₀X hbX hvf_w₀b)
                (hSingNeMid haX ha'X hbX hvf_a'b₀)
                (hSingNeMid haX haX hbX hvf_ab)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
          · exact absurd hweq hw₀_ne_a'
          · rcases lt_trichotomy w₀ a with hwa | hweq | haw
            · have ht31 : tetFinset t₀ = {a', w₀, a, b} := htet₀.trans (hF₀_swap ▸ hIns1 w₀ a' a b)
              obtain ⟨hA, hB⟩ := hSplit31 ht31 ha'X hw₀X haX hbX ha'w hwa
              rw [hRaw31 hA hB] at hq₀
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
              rcases hq₀ with rfl | rfl | rfl
              · have hm := hMissR (mk {a'}, mk {w₀}, mk {a}, mk {a, b}) (mk {a}) (mk {a', b})
                  (hMidNeSing ha'X hbX hvf_a'b₀ ha'X)
                  (hMidNeSing ha'X hbX hvf_a'b₀ hw₀X)
                  (hMidNeSing ha'X hbX hvf_a'b₀ haX)
                  (hMidNeL ha'X hbX hvf_a'b₀ haX hbX hvf_ab haa'_ne.symm)
                exact Bool.false_ne_true (hm.symm.trans hd_true)
              · have hm := hMissL (mk {a'}, mk {w₀}, mk {w₀, b}, mk {a, b}) (mk {a}) (mk {a', b})
                  (hSingNe haX ha'X haa'_ne)
                  (hSingNe haX hw₀X hw₀_ne_a.symm)
                  (hSingNeMid haX hw₀X hbX hvf_w₀b)
                  (hSingNeMid haX haX hbX hvf_ab)
                exact Bool.false_ne_true (hm.symm.trans hd_true)
              · have hm := hMissL (mk {a'}, mk {a', b}, mk {w₀, b}, mk {a, b}) (mk {a}) (mk {a', b})
                  (hSingNe haX ha'X haa'_ne)
                  (hSingNeMid haX ha'X hbX hvf_a'b₀)
                  (hSingNeMid haX hw₀X hbX hvf_w₀b)
                  (hSingNeMid haX haX hbX hvf_ab)
                exact Bool.false_ne_true (hm.symm.trans hd_true)
            · exact absurd hweq hw₀_ne_a
            · have ht31 : tetFinset t₀ = {a', a, w₀, b} := htet₀.trans (hF₀_swap ▸ hIns2 w₀ a' a b)
              obtain ⟨hA, hB⟩ := hSplit31 ht31 ha'X haX hw₀X hbX ha'a haw
              rw [hRaw31 hA hB] at hq₀
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
              rcases hq₀ with rfl | rfl | rfl
              · have hm := hMissR (mk {a'}, mk {a}, mk {w₀}, mk {w₀, b}) (mk {a}) (mk {a', b})
                  (hMidNeSing ha'X hbX hvf_a'b₀ ha'X)
                  (hMidNeSing ha'X hbX hvf_a'b₀ haX)
                  (hMidNeSing ha'X hbX hvf_a'b₀ hw₀X)
                  (hMidNeL ha'X hbX hvf_a'b₀ hw₀X hbX hvf_w₀b hw₀_ne_a'.symm)
                exact Bool.false_ne_true (hm.symm.trans hd_true)
              · have hm := hMissR (mk {a'}, mk {a}, mk {a, b}, mk {w₀, b}) (mk {a}) (mk {a', b})
                  (hMidNeSing ha'X hbX hvf_a'b₀ ha'X)
                  (hMidNeSing ha'X hbX hvf_a'b₀ haX)
                  (hMidNeL ha'X hbX hvf_a'b₀ haX hbX hvf_ab haa'_ne.symm)
                  (hMidNeL ha'X hbX hvf_a'b₀ hw₀X hbX hvf_w₀b hw₀_ne_a'.symm)
                exact Bool.false_ne_true (hm.symm.trans hd_true)
              · have hm := hMissL (mk {a'}, mk {a', b}, mk {a, b}, mk {w₀, b}) (mk {a}) (mk {a', b})
                  (hSingNe haX ha'X haa'_ne)
                  (hSingNeMid haX ha'X hbX hvf_a'b₀)
                  (hSingNeMid haX haX hbX hvf_ab)
                  (hSingNeMid haX hw₀X hbX hvf_w₀b)
                exact Bool.false_ne_true (hm.symm.trans hd_true)
        · have hvf_a'w₀ : ({a', w₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha'_t₀ hw₀_t₀ ha'X hw₀X
          have hvf_aw₀ : ({a, w₀} : Finset (Fin K'.n)) ∈ VF := hPairVF ht₀ ha_t₀ hw₀_t₀ haX hw₀X
          rcases lt_trichotomy w₀ b with hwb | hweq | hbw
          · have ht22 : tetFinset t₀ = {a', a, w₀, b} := htet₀.trans (hF₀_swap ▸ hIns2 w₀ a' a b)
            obtain ⟨hA, hB⟩ := hSplit22 ht22 ha'X haX hw₀X hbX ha'a hwb
            rw [hRaw22 hA hB] at hq₀
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
            rcases hq₀ with rfl | rfl | rfl
            · have hm := hMissL (mk {a'}, mk {a', w₀}, mk {a', b}, mk {a, b}) (mk {a}) (mk {a', b})
                (hSingNe haX ha'X haa'_ne)
                (hSingNeMid haX ha'X hw₀X hvf_a'w₀)
                (hSingNeMid haX ha'X hbX hvf_a'b₀)
                (hSingNeMid haX haX hbX hvf_ab)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
            · have hm := hMissL (mk {a'}, mk {a', w₀}, mk {a, w₀}, mk {a, b}) (mk {a}) (mk {a', b})
                (hSingNe haX ha'X haa'_ne)
                (hSingNeMid haX ha'X hw₀X hvf_a'w₀)
                (hSingNeMid haX haX hw₀X hvf_aw₀)
                (hSingNeMid haX haX hbX hvf_ab)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
            · have hm := hMissR (mk {a'}, mk {a}, mk {a, w₀}, mk {a, b}) (mk {a}) (mk {a', b})
                (hMidNeSing ha'X hbX hvf_a'b₀ ha'X)
                (hMidNeSing ha'X hbX hvf_a'b₀ haX)
                (hMidNeL ha'X hbX hvf_a'b₀ haX hw₀X hvf_aw₀ haa'_ne.symm)
                (hMidNeL ha'X hbX hvf_a'b₀ haX hbX hvf_ab haa'_ne.symm)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
          · exact absurd hweq hw₀_ne_b
          · have ht22 : tetFinset t₀ = {a', a, b, w₀} := htet₀.trans (hF₀_swap ▸ hIns3 w₀ a' a b)
            obtain ⟨hA, hB⟩ := hSplit22 ht22 ha'X haX hbX hw₀X ha'a hbw
            rw [hRaw22 hA hB] at hq₀
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₀
            rcases hq₀ with rfl | rfl | rfl
            · have hm := hMissL (mk {a'}, mk {a', b}, mk {a', w₀}, mk {a, w₀}) (mk {a}) (mk {a', b})
                (hSingNe haX ha'X haa'_ne)
                (hSingNeMid haX ha'X hbX hvf_a'b₀)
                (hSingNeMid haX ha'X hw₀X hvf_a'w₀)
                (hSingNeMid haX haX hw₀X hvf_aw₀)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
            · have hm := hMissL (mk {a'}, mk {a', b}, mk {a, b}, mk {a, w₀}) (mk {a}) (mk {a', b})
                (hSingNe haX ha'X haa'_ne)
                (hSingNeMid haX ha'X hbX hvf_a'b₀)
                (hSingNeMid haX haX hbX hvf_ab)
                (hSingNeMid haX haX hw₀X hvf_aw₀)
              exact Bool.false_ne_true (hm.symm.trans hd_true)
            · have hm := hMissR (mk {a'}, mk {a}, mk {a, b}, mk {a, w₀}) (mk {a}) (mk {a', b})
                (hMidNeSing ha'X hbX hvf_a'b₀ ha'X)
                (hMidNeSing ha'X hbX hvf_a'b₀ haX)
                (hMidNeL ha'X hbX hvf_a'b₀ haX hbX hvf_ab haa'_ne.symm)
                (hMidNeL ha'X hbX hvf_a'b₀ haX hw₀X hvf_aw₀ haa'_ne.symm)
              exact Bool.false_ne_true (hm.symm.trans hd_true)

    
    have huPos_emp : vSupp (mk {a'}) \ F₀ = ∅ := by
      rw [hSuppMk (hSingVF ha'X), hF₀_eq]
      exact hSdiffSub (Finset.singleton_subset_iff.mpr (by simp))
    have huNeg_emp : vSupp (mk {a, b}) \ F₀ = ∅ := by
      rw [hSuppMk hvf_ab, hF₀_eq]
      exact hSdiffSub (Finset.insert_subset_iff.mpr ⟨by simp, Finset.singleton_subset_iff.mpr (by simp)⟩)
    have huPos_ne_uNeg : mk {a'} ≠ mk {a, b} := hSingNeMid ha'X haX hbX hvf_ab

    have hEmitArc : ∀ t w, t ∈ K'.tets → w ∉ F₀ → tetFinset t = insert w F₀ →
        ∃ I : List (Fin V.n),
          1 ≤ I.length ∧ I.Nodup ∧
          (∀ u ∈ I, vSupp u \ F₀ = {w}) ∧
          (emitLk e' t).Perm (chainEdges ((mk {a'} :: I) ++ [mk {a, b}])) := by
      intro t w ht hw_not htet
      have hw_ne_a : w ≠ a := fun h => hw_not (hF₀_eq ▸ h ▸ by simp)
      have hw_ne_a' : w ≠ a' := fun h => hw_not (hF₀_eq ▸ h ▸ by simp)
      have hw_ne_b : w ≠ b := fun h => hw_not (hF₀_eq ▸ h ▸ by simp)
      have hw_t : w ∈ tetFinset t := htet ▸ Finset.mem_insert_self w F₀
      have ha_t : a ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
      have ha'_t : a' ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
      have hb_t : b ∈ tetFinset t := htet ▸ Finset.mem_insert_of_mem (hF₀_eq ▸ by simp)
      by_cases hwX : w ∈ X₀
      · have hvf_wb : ({w, b} : Finset (Fin K'.n)) ∈ VF := hPairVF ht hw_t hb_t hwX hbX
        rcases lt_trichotomy w a with hwa | hweq | haw
        · 
          have ht31 : tetFinset t = {w, a, a', b} := htet.trans (hF₀_eq ▸ hIns0 w a a' b)
          obtain ⟨hA, hB⟩ := hSplit31 ht31 hwX haX ha'X hbX hwa haa'
          obtain ⟨hP1_dec, hP1_sd⟩ := hHit
            (mk {w}, mk {a}, mk {a'}, mk {a', b})
            (mk {a}) (mk {a', b}) (mk {w}) (mk {a'})
            (hTet13 (mk {w}) (mk {a}) (mk {a'}) (mk {a', b}))
            (hSingNe hwX haX hw_ne_a)
            (hSingNeMid hwX ha'X hbX hvf_a'b₀)
            (hSingNe ha'X haX haa'_ne.symm)
            (hSingNeMid ha'X ha'X hbX hvf_a'b₀)
          obtain ⟨hP2_dec, hP2_sd⟩ := hHit
            (mk {w}, mk {a}, mk {a, b}, mk {a', b})
            (mk {a}) (mk {a', b}) (mk {w}) (mk {a, b})
            (hTet13 (mk {w}) (mk {a}) (mk {a, b}) (mk {a', b}))
            (hSingNe hwX haX hw_ne_a)
            (hSingNeMid hwX ha'X hbX hvf_a'b₀)
            (hMidNeSing haX hbX hvf_ab haX)
            (hMidNeL haX hbX hvf_ab ha'X hbX hvf_a'b₀ haa'_ne)
          have hP3_dec := hMissL
            (mk {w}, mk {w, b}, mk {a, b}, mk {a', b})
            (mk {a}) (mk {a', b})
            (hSingNe haX hwX hw_ne_a.symm)
            (hSingNeMid haX hwX hbX hvf_wb)
            (hSingNeMid haX haX hbX hvf_ab)
            (hSingNeMid haX ha'X hbX hvf_a'b₀)
          refine ⟨[mk {w}], by simp, List.nodup_singleton _, ?_, ?_⟩
          · intro u hu
            rw [List.mem_singleton.mp hu, hSuppMk (hSingVF hwX)]
            exact hSdiffSingOut hw_not
          · dsimp only [emitLk]
            rw [hRaw31 hA hB, he'_eq,
              hEvalConsHit _ _ _ _ hP1_dec hP1_sd,
              hEvalConsHit _ _ _ _ hP2_dec hP2_sd,
              hEvalConsMiss _ _ _ hP3_dec,
              List.filter_nil, List.map_nil, Finset.pair_comm (mk {w}) (mk {a'})]
            exact List.Perm.refl _
        · exact absurd hweq hw_ne_a
        · rcases lt_trichotomy w a' with hwa' | hweq | ha'w
          · 
            have ht31 : tetFinset t = {a, w, a', b} := htet.trans (hF₀_eq ▸ hIns1 w a a' b)
            obtain ⟨hA, hB⟩ := hSplit31 ht31 haX hwX ha'X hbX haw hwa'
            obtain ⟨hP1_dec, hP1_sd⟩ := hHit
              (mk {a}, mk {w}, mk {a'}, mk {a', b})
              (mk {a}) (mk {a', b}) (mk {w}) (mk {a'})
              (hTet03 (mk {a}) (mk {w}) (mk {a'}) (mk {a', b}))
              (hSingNe hwX haX hw_ne_a)
              (hSingNeMid hwX ha'X hbX hvf_a'b₀)
              (hSingNe ha'X haX haa'_ne.symm)
              (hSingNeMid ha'X ha'X hbX hvf_a'b₀)
            obtain ⟨hP2_dec, hP2_sd⟩ := hHit
              (mk {a}, mk {w}, mk {w, b}, mk {a', b})
              (mk {a}) (mk {a', b}) (mk {w}) (mk {w, b})
              (hTet03 (mk {a}) (mk {w}) (mk {w, b}) (mk {a', b}))
              (hSingNe hwX haX hw_ne_a)
              (hSingNeMid hwX ha'X hbX hvf_a'b₀)
              (hMidNeSing hwX hbX hvf_wb haX)
              (hMidNeL hwX hbX hvf_wb ha'X hbX hvf_a'b₀ hw_ne_a')
            obtain ⟨hP3_dec, hP3_sd⟩ := hHit
              (mk {a}, mk {a, b}, mk {w, b}, mk {a', b})
              (mk {a}) (mk {a', b}) (mk {a, b}) (mk {w, b})
              (hTet03 (mk {a}) (mk {a, b}) (mk {w, b}) (mk {a', b}))
              (hMidNeSing haX hbX hvf_ab haX)
              (hMidNeL haX hbX hvf_ab ha'X hbX hvf_a'b₀ haa'_ne)
              (hMidNeSing hwX hbX hvf_wb haX)
              (hMidNeL hwX hbX hvf_wb ha'X hbX hvf_a'b₀ hw_ne_a')
            refine ⟨[mk {w}, mk {w, b}], by simp, ?_, ?_, ?_⟩
            · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
              rw [List.mem_singleton]
              exact hSingNeMid hwX hwX hbX hvf_wb
            · intro u hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · rw [hSuppMk (hSingVF hwX)]; exact hSdiffSingOut hw_not
              · rw [hSuppMk hvf_wb]; exact hSdiffMidL hw_not (hF₀_eq ▸ by simp)
            · dsimp only [emitLk]
              rw [hRaw31 hA hB, he'_eq,
                hEvalConsHit _ _ _ _ hP1_dec hP1_sd,
                hEvalConsHit _ _ _ _ hP2_dec hP2_sd,
                hEvalConsHit _ _ _ _ hP3_dec hP3_sd,
                List.filter_nil, List.map_nil,
                Finset.pair_comm (mk {w}) (mk {a'}), Finset.pair_comm (mk {a, b}) (mk {w, b})]
              exact List.Perm.refl _
          · exact absurd hweq hw_ne_a'
          · 
            have ht31 : tetFinset t = {a, a', w, b} := htet.trans (hF₀_eq ▸ hIns2 w a a' b)
            obtain ⟨hA, hB⟩ := hSplit31 ht31 haX ha'X hwX hbX haa' ha'w
            have hP1_dec := hMissR
              (mk {a}, mk {a'}, mk {w}, mk {w, b})
              (mk {a}) (mk {a', b})
              (hMidNeSing ha'X hbX hvf_a'b₀ haX)
              (hMidNeSing ha'X hbX hvf_a'b₀ ha'X)
              (hMidNeSing ha'X hbX hvf_a'b₀ hwX)
              (hMidNeL ha'X hbX hvf_a'b₀ hwX hbX hvf_wb hw_ne_a'.symm)
            obtain ⟨hP2_dec, hP2_sd⟩ := hHit
              (mk {a}, mk {a'}, mk {a', b}, mk {w, b})
              (mk {a}) (mk {a', b}) (mk {a'}) (mk {w, b})
              (hTet02 (mk {a}) (mk {a'}) (mk {a', b}) (mk {w, b}))
              (hSingNe ha'X haX haa'_ne.symm)
              (hSingNeMid ha'X ha'X hbX hvf_a'b₀)
              (hMidNeSing hwX hbX hvf_wb haX)
              (hMidNeL hwX hbX hvf_wb ha'X hbX hvf_a'b₀ hw_ne_a')
            obtain ⟨hP3_dec, hP3_sd⟩ := hHit
              (mk {a}, mk {a, b}, mk {a', b}, mk {w, b})
              (mk {a}) (mk {a', b}) (mk {a, b}) (mk {w, b})
              (hTet02 (mk {a}) (mk {a, b}) (mk {a', b}) (mk {w, b}))
              (hMidNeSing haX hbX hvf_ab haX)
              (hMidNeL haX hbX hvf_ab ha'X hbX hvf_a'b₀ haa'_ne)
              (hMidNeSing hwX hbX hvf_wb haX)
              (hMidNeL hwX hbX hvf_wb ha'X hbX hvf_a'b₀ hw_ne_a')
            refine ⟨[mk {w, b}], by simp, List.nodup_singleton _, ?_, ?_⟩
            · intro u hu
              rw [List.mem_singleton.mp hu, hSuppMk hvf_wb]
              exact hSdiffMidL hw_not (hF₀_eq ▸ by simp)
            · dsimp only [emitLk]
              rw [hRaw31 hA hB, he'_eq,
                hEvalConsMiss _ _ _ hP1_dec,
                hEvalConsHit _ _ _ _ hP2_dec hP2_sd,
                hEvalConsHit _ _ _ _ hP3_dec hP3_sd,
                List.filter_nil, List.map_nil, Finset.pair_comm (mk {a, b}) (mk {w, b})]
              exact List.Perm.refl _
      · 
        have hvf_aw : ({a, w} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha_t hw_t haX hwX
        have hvf_a'w : ({a', w} : Finset (Fin K'.n)) ∈ VF := hPairVF ht ha'_t hw_t ha'X hwX
        rcases lt_trichotomy w b with hwb | hweq | hbw
        · 
          have ht22 : tetFinset t = {a, a', w, b} := htet.trans (hF₀_eq ▸ hIns2 w a a' b)
          obtain ⟨hA, hB⟩ := hSplit22 ht22 haX ha'X hwX hbX haa' hwb
          obtain ⟨hT1_dec, hT1_sd⟩ := hHit
            (mk {a}, mk {a, w}, mk {a, b}, mk {a', b})
            (mk {a}) (mk {a', b}) (mk {a, w}) (mk {a, b})
            (hTet03 (mk {a}) (mk {a, w}) (mk {a, b}) (mk {a', b}))
            (hMidNeSing haX hwX hvf_aw haX)
            (hMidNeL haX hwX hvf_aw ha'X hbX hvf_a'b₀ haa'_ne)
            (hMidNeSing haX hbX hvf_ab haX)
            (hMidNeL haX hbX hvf_ab ha'X hbX hvf_a'b₀ haa'_ne)
          obtain ⟨hT2_dec, hT2_sd⟩ := hHit
            (mk {a}, mk {a, w}, mk {a', w}, mk {a', b})
            (mk {a}) (mk {a', b}) (mk {a, w}) (mk {a', w})
            (hTet03 (mk {a}) (mk {a, w}) (mk {a', w}) (mk {a', b}))
            (hMidNeSing haX hwX hvf_aw haX)
            (hMidNeL haX hwX hvf_aw ha'X hbX hvf_a'b₀ haa'_ne)
            (hMidNeSing ha'X hwX hvf_a'w haX)
            (hMidNeR ha'X hwX hvf_a'w ha'X hbX hvf_a'b₀ hw_ne_b)
          obtain ⟨hT3_dec, hT3_sd⟩ := hHit
            (mk {a}, mk {a'}, mk {a', w}, mk {a', b})
            (mk {a}) (mk {a', b}) (mk {a'}) (mk {a', w})
            (hTet03 (mk {a}) (mk {a'}) (mk {a', w}) (mk {a', b}))
            (hSingNe ha'X haX haa'_ne.symm)
            (hSingNeMid ha'X ha'X hbX hvf_a'b₀)
            (hMidNeSing ha'X hwX hvf_a'w haX)
            (hMidNeR ha'X hwX hvf_a'w ha'X hbX hvf_a'b₀ hw_ne_b)
          refine ⟨[mk {a', w}, mk {a, w}], by simp, ?_, ?_, ?_⟩
          · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
            rw [List.mem_singleton]
            exact hMidNeL ha'X hwX hvf_a'w haX hwX hvf_aw haa'_ne.symm
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · rw [hSuppMk hvf_a'w]; exact hSdiffMidR (hF₀_eq ▸ by simp) hw_not
            · rw [hSuppMk hvf_aw]; exact hSdiffMidR (hF₀_eq ▸ by simp) hw_not
          · have hEmitEq : emitLk e' t =
                (chainEdges ((mk {a'} :: [mk {a', w}, mk {a, w}]) ++ [mk {a, b}])).reverse := by
              dsimp only [emitLk]
              rw [hRaw22 hA hB, he'_eq,
                hEvalConsHit _ _ _ _ hT1_dec hT1_sd,
                hEvalConsHit _ _ _ _ hT2_dec hT2_sd,
                hEvalConsHit _ _ _ _ hT3_dec hT3_sd,
                List.filter_nil, List.map_nil, Finset.pair_comm (mk {a, w}) (mk {a', w})]
              simp only [chainEdges, List.cons_append, List.nil_append, List.tail_cons,
                List.zipWith_cons_cons, List.zipWith_nil_right, List.reverse_cons,
                List.reverse_nil]
            rw [hEmitEq]
            exact List.reverse_perm _
        · exact absurd hweq hw_ne_b
        · 
          have ht22 : tetFinset t = {a, a', b, w} := htet.trans (hF₀_eq ▸ hIns3 w a a' b)
          obtain ⟨hA, hB⟩ := hSplit22 ht22 haX ha'X hbX hwX haa' hbw
          have hT1_dec := hMissR
            (mk {a}, mk {a, b}, mk {a, w}, mk {a', w})
            (mk {a}) (mk {a', b})
            (hMidNeSing ha'X hbX hvf_a'b₀ haX)
            (hMidNeL ha'X hbX hvf_a'b₀ haX hbX hvf_ab haa'_ne.symm)
            (hMidNeL ha'X hbX hvf_a'b₀ haX hwX hvf_aw haa'_ne.symm)
            (hMidNeR ha'X hbX hvf_a'b₀ ha'X hwX hvf_a'w hw_ne_b.symm)
          obtain ⟨hT2_dec, hT2_sd⟩ := hHit
            (mk {a}, mk {a, b}, mk {a', b}, mk {a', w})
            (mk {a}) (mk {a', b}) (mk {a, b}) (mk {a', w})
            (hTet02 (mk {a}) (mk {a, b}) (mk {a', b}) (mk {a', w}))
            (hMidNeSing haX hbX hvf_ab haX)
            (hMidNeL haX hbX hvf_ab ha'X hbX hvf_a'b₀ haa'_ne)
            (hMidNeSing ha'X hwX hvf_a'w haX)
            (hMidNeR ha'X hwX hvf_a'w ha'X hbX hvf_a'b₀ hw_ne_b)
          obtain ⟨hT3_dec, hT3_sd⟩ := hHit
            (mk {a}, mk {a'}, mk {a', b}, mk {a', w})
            (mk {a}) (mk {a', b}) (mk {a'}) (mk {a', w})
            (hTet02 (mk {a}) (mk {a'}) (mk {a', b}) (mk {a', w}))
            (hSingNe ha'X haX haa'_ne.symm)
            (hSingNeMid ha'X ha'X hbX hvf_a'b₀)
            (hMidNeSing ha'X hwX hvf_a'w haX)
            (hMidNeR ha'X hwX hvf_a'w ha'X hbX hvf_a'b₀ hw_ne_b)
          refine ⟨[mk {a', w}], by simp, List.nodup_singleton _, ?_, ?_⟩
          · intro u hu
            rw [List.mem_singleton.mp hu, hSuppMk hvf_a'w]
            exact hSdiffMidR (hF₀_eq ▸ by simp) hw_not
          · have hEmitEq : emitLk e' t =
                (chainEdges ((mk {a'} :: [mk {a', w}]) ++ [mk {a, b}])).reverse := by
              dsimp only [emitLk]
              rw [hRaw22 hA hB, he'_eq,
                hEvalConsMiss _ _ _ hT1_dec,
                hEvalConsHit _ _ _ _ hT2_dec hT2_sd,
                hEvalConsHit _ _ _ _ hT3_dec hT3_sd,
                List.filter_nil, List.map_nil, Finset.pair_comm (mk {a, b}) (mk {a', w})]
              simp only [chainEdges, List.cons_append, List.nil_append, List.tail_cons,
                List.zipWith_cons_cons, List.zipWith_nil_right, List.reverse_cons,
                List.reverse_nil]
            rw [hEmitEq]
            exact List.reverse_perm _

    
    dsimp only [lkEdges']
    rw [hLkFlatMap e']
    rcases hTsCases hF₀_card ht₀ hF₀_sub₀ with
      ⟨t₁, w₁, hts, ht₁, hw₁, htet₁⟩ |
      ⟨t₁, t₂, w₁, w₂, hts, ht₁, ht₂, hw₁, hw₂, hw_ne, htet₁, htet₂⟩
    · obtain ⟨I₁, hlen₁, hnd₁, hsupp₁, hperm₁⟩ := hEmitArc t₁ w₁ ht₁ hw₁ htet₁
      rw [hts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine Or.inl ⟨(mk {a'} :: I₁) ++ [mk {a, b}], ?_, ?_, hperm₁⟩
      · refine List.nodup_append'.mpr ⟨List.nodup_cons.mpr ⟨fun hh => ?_, hnd₁⟩,
          List.nodup_singleton _, fun u hu hv => ?_⟩
        · have := hsupp₁ (mk {a'}) hh
          rw [huPos_emp] at this
          exact Finset.singleton_ne_empty w₁ this.symm
        · rw [List.mem_singleton.mp hv] at hu
          rcases List.mem_cons.mp hu with h_eq | hu₁
          · exact huPos_ne_uNeg h_eq.symm
          · have := hsupp₁ (mk {a, b}) hu₁
            rw [huNeg_emp] at this
            exact Finset.singleton_ne_empty w₁ this.symm
      · rw [List.length_append, List.length_cons, List.length_singleton]
        omega
    · obtain ⟨I₁, hlen₁, hnd₁, hsupp₁, hperm₁⟩ := hEmitArc t₁ w₁ ht₁ hw₁ htet₁
      obtain ⟨I₂, hlen₂, hnd₂, hsupp₂, hperm₂⟩ := hEmitArc t₂ w₂ ht₂ hw₂ htet₂
      rw [hts, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      let W := (mk {a'} :: I₁) ++ mk {a, b} :: I₂.reverse
      refine Or.inr ⟨W, mk {a'}, ?_, ?_, rfl, ?_⟩
      · refine List.nodup_append'.mpr
          ⟨List.nodup_cons.mpr ⟨fun hh => ?_, hnd₁⟩,
           List.nodup_cons.mpr ⟨fun hh => ?_, List.nodup_reverse.mpr hnd₂⟩,
           fun u hu hv => ?_⟩
        · have := hsupp₁ (mk {a'}) hh
          rw [huPos_emp] at this
          exact Finset.singleton_ne_empty w₁ this.symm
        · have := hsupp₂ (mk {a, b}) (List.mem_reverse.mp hh)
          rw [huNeg_emp] at this
          exact Finset.singleton_ne_empty w₂ this.symm
        · rcases List.mem_cons.mp hu with h_up | hu₁ <;>
            rcases List.mem_cons.mp hv with h_un | hv₂
          · exact huPos_ne_uNeg (h_up.symm.trans h_un)
          · rw [h_up] at hv₂
            have := hsupp₂ (mk {a'}) (List.mem_reverse.mp hv₂)
            rw [huPos_emp] at this
            exact Finset.singleton_ne_empty w₂ this.symm
          · rw [h_un] at hu₁
            have := hsupp₁ (mk {a, b}) hu₁
            rw [huNeg_emp] at this
            exact Finset.singleton_ne_empty w₁ this.symm
          · have h1 := hsupp₁ u hu₁
            have h2 := hsupp₂ u (List.mem_reverse.mp hv₂)
            exact hw_ne (Finset.singleton_inj.mp (h1.symm.trans h2))
      · dsimp only [W]
        rw [List.length_append, List.length_cons, List.length_cons, List.length_reverse]
        omega
      · have hW_app : W ++ [mk {a'}] =
            (mk {a'} :: I₁) ++ mk {a, b} :: (I₂.reverse ++ [mk {a'}]) := by
          simp only [W, List.cons_append, List.append_assoc]
        have hRevArc₂ : ((mk {a'} :: I₂) ++ [mk {a, b}]).reverse =
            mk {a, b} :: (I₂.reverse ++ [mk {a'}]) := by
          rw [List.reverse_append, List.reverse_singleton, List.reverse_cons, List.singleton_append]
        rw [hW_app, hCE_append_cons (mk {a'} :: I₁) (I₂.reverse ++ [mk {a'}]) (mk {a, b}),
          ← hRevArc₂, hCE_reverse ((mk {a'} :: I₂) ++ [mk {a, b}])]
        exact List.Perm.append hperm₁
          (hperm₂.trans (List.reverse_perm (chainEdges ((mk {a'} :: I₂) ++ [mk {a, b}]))).symm)

  
  
  
  have hVertCard12 : ∀ u : Fin V.n, (vSupp u).card = 1 ∨ (vSupp u).card = 2 := by
    intro u
    rcases hVFCases (hSuppVF u) with ⟨a, _, hs⟩ | ⟨a, ha, b, hb, hs⟩
    · rw [hs, Finset.card_singleton]; exact Or.inl rfl
    · have hab_ne : a ≠ b := fun h => hb (h ▸ ha)
      rw [hs, Finset.card_pair hab_ne]; exact Or.inr rfl

  obtain ⟨u₁, u₂, hu_ne, he_eq⟩ := Finset.card_eq_two.mp he_card
  rcases hVertCard12 u₁ with hc₁ | hc₁ <;> rcases hVertCard12 u₂ with hc₂ | hc₂
  · 
    exfalso
    have hUnion : (e.biUnion vSupp).card ≤ (vSupp u₁).card + (vSupp u₂).card := by
      rw [he_eq, Finset.biUnion_insert, Finset.singleton_biUnion]
      exact Finset.card_union_le _ _
    have hGe3' : 3 ≤ (e.biUnion vSupp).card := hGe3
    omega
  · 
    subst he_eq
    exact h_s2 V {u₁, u₂} he_card (h_s4 u₁ u₂ hc₁ hc₂ he_simp hGe3)
  · 
    have he_comm : e = {u₂, u₁} := he_eq.trans (Finset.pair_comm u₁ u₂)
    subst he_comm
    exact h_s2 V {u₂, u₁} he_card (h_s4 u₂ u₁ hc₂ hc₁ he_simp hGe3)
  · 
    subst he_eq
    exact h_s2 V {u₁, u₂} he_card (Or.inl (h_s3 u₁ u₂ hu_ne hc₁ hc₂ he_simp))


theorem zh_trunc_nhd_edge_links : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n), IsValidZHLoopMan3 M_carr M_bdry K' → let V := zhTruncMan m K' f'; ∀ e : Finset (Fin V.n), e.card = 2 → V.isSimplexOf e → let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e); let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s); IsSimpleGraphConn lkVerts lkEdges ∧ ((∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) → (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧ ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨ (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧ ((¬ ∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) → ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro N_base M_carr M_bdry m K' f' hValid V e he_card he_simp lkEdges lkVerts
  let X₀ := zhTruncX0 m K' f'
  let VF := zhTruncVertFinset m K' f'
  let vSupp : Fin V.n → Finset (Fin K'.n) := zhTruncVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin V.n := zhTruncMkVert m K' f'
  let e₀ := e.biUnion vSupp

  have hSuppVF : ∀ u : Fin V.n, vSupp u ∈ VF :=
    fun u => ((zhTruncVertEquiv m K' f').symm u).2
  have hMkSupp : ∀ u : Fin V.n, mk (vSupp u) = u := by
    intro u
    dsimp only [mk, vSupp, V, zhTruncMan, zhTruncMkVert, zhTruncVertSupp]
    simp only [((zhTruncVertEquiv m K' f').symm u).2, ↓reduceDIte, Subtype.eta]
    exact (zhTruncVertEquiv m K' f').apply_symm_apply u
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
  have hVFCardPos : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → 1 ≤ s.card := by
    intro s hs
    rcases hVFCases hs with ⟨a, _, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · simp only [Finset.card_singleton, le_rfl]
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      rw [Finset.card_pair hab]
      omega

  obtain ⟨u₁, u₂, hu_ne, he_eq⟩ := Finset.card_eq_two.mp he_card
  have he₀_union : e₀ = vSupp u₁ ∪ vSupp u₂ := by
    dsimp only [e₀]
    rw [he_eq]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion]
  have he₀_ge2 : 2 ≤ e₀.card := by
    by_contra hlt2
    have hle1 : e₀.card ≤ 1 := by omega
    have hc1 : 1 ≤ (vSupp u₁).card := hVFCardPos (hSuppVF u₁)
    have hc2 : 1 ≤ (vSupp u₂).card := hVFCardPos (hSuppVF u₂)
    have heq1 : vSupp u₁ = e₀ :=
      Finset.eq_of_subset_of_card_le (he₀_union ▸ Finset.subset_union_left) (by omega)
    have heq2 : vSupp u₂ = e₀ :=
      Finset.eq_of_subset_of_card_le (he₀_union ▸ Finset.subset_union_right) (by omega)
    exact hu_ne (hSuppInj (heq1.trans heq2.symm))

  rcases lt_or_eq_of_le he₀_ge2 with hGt2 | hEq2
  · have hGe3 : 3 ≤ (e.biUnion (zhTruncVertSupp m K' f')).card := hGt2
    exact zh_trunc_nhd_prism_diag_and_cut_edge_links
      N_base M_carr M_bdry m K' f' hValid e he_card he_simp hGe3
  · have he₀_card : (e.biUnion (zhTruncVertSupp m K' f')).card = 2 := hEq2.symm
    let lkEdges₀ := (K'.tets.filter (fun t => decide (e₀ ⊆ tetFinset t))).map (fun t => tetFinset t \ e₀)
    obtain ⟨he₀_simp, hBdryIff⟩ :=
      zh_trunc_nhd_subdiv_edge_bdry_iff
        N_base M_carr M_bdry m K' f' hValid e he_card he_simp he₀_card
    obtain ⟨hConn₀, hBdry₀, hInt₀⟩ := hValid.2.2.2.2.2.2.2.1 e₀ he₀_card he₀_simp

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

    have hSubdivEx : ∃ (ι : Fin K'.n → Fin V.n) (Sub : Finset (Fin K'.n) → Prop)
        (emit : Finset (Fin K'.n) → List (Finset (Fin V.n))),
        IsOneDimLinkSubdiv lkEdges₀ lkEdges ι Sub mk emit := by
      rcases hVFCases (hSuppVF u₁) with ⟨x₁, hx₁, hs₁⟩ | ⟨a₁, ha₁, b₁, hb₁, hs₁⟩ <;>
      rcases hVFCases (hSuppVF u₂) with ⟨x₂, hx₂, hs₂⟩ | ⟨a₂, ha₂, b₂, hb₂, hs₂⟩
      · have hx_ne : x₁ ≠ x₂ := fun h => hu_ne (hSuppInj (by rw [hs₁, hs₂, h]))
        rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
        · have he' : e = {mk {x₁}, mk {x₂}} := by
            rw [he_eq, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂]
          have he₀' : e₀ = {x₁, x₂} := by
            rw [he₀_union, hs₁, hs₂, Finset.singleton_union]
          dsimp only [lkEdges₀, lkEdges]
          rw [he', he₀']
          exact zh_trunc_nhd_x0_edge_lk_subdiv
            N_base M_carr M_bdry m K' f' hValid x₁ x₂ hx₁ hx₂ hlt (he' ▸ he_simp)
        · exact absurd heq hx_ne
        · have he' : e = {mk {x₂}, mk {x₁}} := by
            rw [he_eq, Finset.pair_comm, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂]
          have he₀' : e₀ = {x₂, x₁} := by
            rw [he₀_union, hs₁, hs₂, Finset.singleton_union, Finset.pair_comm]
          dsimp only [lkEdges₀, lkEdges]
          rw [he', he₀']
          exact zh_trunc_nhd_x0_edge_lk_subdiv
            N_base M_carr M_bdry m K' f' hValid x₂ x₁ hx₂ hx₁ hgt (he' ▸ he_simp)
      · have hab_vf : ({a₂, b₂} : Finset (Fin K'.n)) ∈ VF := hs₂ ▸ hSuppVF u₂
        have hab_ne : a₂ ≠ b₂ := fun h => hb₂ (h ▸ ha₂)
        have hab_eq : ({a₂, b₂} : Finset (Fin K'.n)) = e₀ :=
          Finset.eq_of_subset_of_card_le (by rw [he₀_union, hs₂]; exact Finset.subset_union_right)
            (by rw [show e₀.card = 2 from he₀_card, Finset.card_pair hab_ne])
        have hx₁_mem : x₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by
          rw [hab_eq, he₀_union, hs₁]
          exact Finset.mem_union_left _ (Finset.mem_singleton_self x₁)
        have hx₁_eq : x₁ = a₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_mem
          rcases hx₁_mem with rfl | rfl
          · rfl
          · exact absurd hx₁ hb₂
        have he' : e = {mk {a₂}, mk {a₂, b₂}} := by
          rw [he_eq, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂, hx₁_eq]
        dsimp only [lkEdges₀, lkEdges]
        rw [he', ← hab_eq]
        exact zh_trunc_nhd_cross_half_edge_lk_subdiv
          N_base M_carr M_bdry m K' f' hValid a₂ b₂ ha₂ hb₂ hab_vf (he' ▸ he_simp)
      · have hab_vf : ({a₁, b₁} : Finset (Fin K'.n)) ∈ VF := hs₁ ▸ hSuppVF u₁
        have hab_ne : a₁ ≠ b₁ := fun h => hb₁ (h ▸ ha₁)
        have hab_eq : ({a₁, b₁} : Finset (Fin K'.n)) = e₀ :=
          Finset.eq_of_subset_of_card_le (by rw [he₀_union, hs₁]; exact Finset.subset_union_left)
            (by rw [show e₀.card = 2 from he₀_card, Finset.card_pair hab_ne])
        have hx₂_mem : x₂ ∈ ({a₁, b₁} : Finset (Fin K'.n)) := by
          rw [hab_eq, he₀_union, hs₂]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self x₂)
        have hx₂_eq : x₂ = a₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_mem
          rcases hx₂_mem with rfl | rfl
          · rfl
          · exact absurd hx₂ hb₁
        have he' : e = {mk {a₁}, mk {a₁, b₁}} := by
          rw [he_eq, Finset.pair_comm, ← hMkSupp u₁, ← hMkSupp u₂, hs₁, hs₂, hx₂_eq]
        dsimp only [lkEdges₀, lkEdges]
        rw [he', ← hab_eq]
        exact zh_trunc_nhd_cross_half_edge_lk_subdiv
          N_base M_carr M_bdry m K' f' hValid a₁ b₁ ha₁ hb₁ hab_vf (he' ▸ he_simp)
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

