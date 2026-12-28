import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part004
import Submission.ConwayDiagram.ZeroHandle.Part006
import Submission.ConwayDiagram.ZeroHandle.Part007

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_trunc_nhd_staircase_star_and_inclusion : ∀ (N_base : ℕ) (M_carr M_bdry : Set (Fin N_base → ℝ)) (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n), IsValidZHLoopMan3 M_carr M_bdry K' → let V := zhTruncMan m K' f'; let ι₂ := zhTruncInclusion m K' f'; (∀ v : Fin V.n, Set.InjOn (V.starGeom v) (V.closedStar v)) ∧ IsZHSubmanifoldInclusion V K' ι₂ :=
by
  intro N_base M_carr M_bdry m K' f' hValid
  obtain ⟨_, _, hCard4, _, _, hStarK, _, _, _, _, _, hOldK⟩ := hValid
  
  have hPair2 : ∀ {α : Type} [LinearOrder α] {x₀ x₁ : α},
      List.Pairwise (· < ·) [x₀, x₁] → x₀ < x₁ := by
    intro α _ x₀ x₁ h; simpa using h
  have hPair3 : ∀ {α : Type} [LinearOrder α] {x₀ x₁ x₂ : α},
      List.Pairwise (· < ·) [x₀, x₁, x₂] → x₀ < x₁ ∧ x₁ < x₂ ∧ x₀ < x₂ := by
    intro α _ x₀ x₁ x₂ h
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at h
    exact ⟨h.1.1, h.2.1, h.1.2⟩
  have hPair4 : ∀ {α : Type} [LinearOrder α] {x₀ x₁ x₂ x₃ : α},
      List.Pairwise (· < ·) [x₀, x₁, x₂, x₃] →
      x₀ < x₁ ∧ x₀ < x₂ ∧ x₀ < x₃ ∧ x₁ < x₂ ∧ x₁ < x₃ ∧ x₂ < x₃ := by
    intro α _ x₀ x₁ x₂ x₃ h
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩
  have hTail0 : ∀ {α : Type} [DecidableEq α] (z : α → ℝ),
      ∑ x ∈ ([] : List α).toFinset, z x = 0 := fun _ => by simp
  have hTail1 : ∀ {α : Type} [LinearOrder α] {x₀ : α} (z : α → ℝ),
      ∑ x ∈ ([x₀] : List α).toFinset, z x = z x₀ ∧
      ∑ x ∈ ([x₀] : List α).toFinset.filter (fun x => x₀ < x), z x = 0 := by
    intro α _ x₀ z
    simp [Finset.filter_singleton]
  have hTail2 : ∀ {α : Type} [LinearOrder α] {x₀ x₁ : α},
      x₀ < x₁ → ∀ z : α → ℝ,
      ∑ x ∈ ([x₀, x₁] : List α).toFinset, z x = z x₀ + z x₁ ∧
      ∑ x ∈ ([x₀, x₁] : List α).toFinset.filter (fun x => x₀ < x), z x = z x₁ ∧
      ∑ x ∈ ([x₀, x₁] : List α).toFinset.filter (fun x => x₁ < x), z x = 0 := by
    intro α _ x₀ x₁ h01 z
    have hne01 : x₀ ≠ x₁ := ne_of_lt h01
    have hn10 : ¬ x₁ < x₀ := lt_asymm h01
    simp [Finset.filter_insert, Finset.filter_singleton, hne01, h01, hn10]
  have hTail3 : ∀ {α : Type} [LinearOrder α] {x₀ x₁ x₂ : α},
      x₀ < x₁ → x₁ < x₂ → ∀ z : α → ℝ,
      ∑ x ∈ ([x₀, x₁, x₂] : List α).toFinset, z x = z x₀ + z x₁ + z x₂ ∧
      ∑ x ∈ ([x₀, x₁, x₂] : List α).toFinset.filter (fun x => x₀ < x), z x = z x₁ + z x₂ ∧
      ∑ x ∈ ([x₀, x₁, x₂] : List α).toFinset.filter (fun x => x₁ < x), z x = z x₂ ∧
      ∑ x ∈ ([x₀, x₁, x₂] : List α).toFinset.filter (fun x => x₂ < x), z x = 0 := by
    intro α _ x₀ x₁ x₂ h01 h12 z
    have h02 : x₀ < x₂ := lt_trans h01 h12
    have hne01 : x₀ ≠ x₁ := ne_of_lt h01
    have hne02 : x₀ ≠ x₂ := ne_of_lt h02
    have hne12 : x₁ ≠ x₂ := ne_of_lt h12
    have hn10 : ¬ x₁ < x₀ := lt_asymm h01
    have hn20 : ¬ x₂ < x₀ := lt_asymm h02
    have hn21 : ¬ x₂ < x₁ := lt_asymm h12
    have hFin3 : ([x₀, x₁, x₂] : List α).toFinset = {x₀, x₁, x₂} := by ext y; simp
    rw [hFin3]
    simp only [Finset.filter_insert, Finset.filter_singleton,
      h01, h02, h12, hn10, hn20, hn21, lt_irrefl, ↓reduceIte]
    refine ⟨?_, ?_, Finset.sum_singleton z x₂, Finset.sum_empty⟩
    · rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
        Finset.sum_singleton, add_assoc]
    · rw [Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
  have hTail4 : ∀ {α : Type} [LinearOrder α] {x₀ x₁ x₂ x₃ : α},
      x₀ < x₁ → x₁ < x₂ → x₂ < x₃ → ∀ z : α → ℝ,
      ∑ x ∈ ([x₀, x₁, x₂, x₃] : List α).toFinset.filter (fun x => x₀ < x), z x =
        z x₁ + z x₂ + z x₃ ∧
      ∑ x ∈ ([x₀, x₁, x₂, x₃] : List α).toFinset.filter (fun x => x₁ < x), z x = z x₂ + z x₃ ∧
      ∑ x ∈ ([x₀, x₁, x₂, x₃] : List α).toFinset.filter (fun x => x₂ < x), z x = z x₃ ∧
      ∑ x ∈ ([x₀, x₁, x₂, x₃] : List α).toFinset.filter (fun x => x₃ < x), z x = 0 := by
    intro α _ x₀ x₁ x₂ x₃ h01 h12 h23 z
    have h02 : x₀ < x₂ := lt_trans h01 h12
    have h03 : x₀ < x₃ := lt_trans h02 h23
    have h13 : x₁ < x₃ := lt_trans h12 h23
    have hne12 : x₁ ≠ x₂ := ne_of_lt h12
    have hne13 : x₁ ≠ x₃ := ne_of_lt h13
    have hne23 : x₂ ≠ x₃ := ne_of_lt h23
    have hn10 : ¬ x₁ < x₀ := lt_asymm h01
    have hn20 : ¬ x₂ < x₀ := lt_asymm h02
    have hn30 : ¬ x₃ < x₀ := lt_asymm h03
    have hn21 : ¬ x₂ < x₁ := lt_asymm h12
    have hn31 : ¬ x₃ < x₁ := lt_asymm h13
    have hn32 : ¬ x₃ < x₂ := lt_asymm h23
    have hFin4 : ([x₀, x₁, x₂, x₃] : List α).toFinset = {x₀, x₁, x₂, x₃} := by ext y; simp
    rw [hFin4]
    simp only [Finset.filter_insert, Finset.filter_singleton,
      h01, h02, h03, h12, h13, h23, hn10, hn20, hn30, hn21, hn31, hn32, lt_irrefl, ↓reduceIte]
    refine ⟨?_, ?_, Finset.sum_singleton z x₃, Finset.sum_empty⟩
    · rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
        Finset.sum_singleton, add_assoc]
    · rw [Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
  have hSingPos : ∀ {X Y Z c : ℝ},
      0 ≤ c → c ≤ X - Y → c ≤ X - Z → (X - Y = c ∨ X - Z = c) →
      max 0 (X - max Y Z) = c := by
    intro X Y Z c hc hY hZ hEq
    have hval : X - max Y Z = c := by
      rcases le_total Y Z with hYZ | hZY
      · rw [max_eq_right hYZ]; rcases hEq with h | h <;> linarith
      · rw [max_eq_left hZY]; rcases hEq with h | h <;> linarith
    rw [hval, max_eq_right hc]
  have hSingZero : ∀ {X Y Z : ℝ},
      (X ≤ Y ∨ X ≤ Z) → max 0 (X - max Y Z) = 0 := by
    intro X Y Z h
    refine max_eq_left ?_
    rcases h with h | h
    · exact sub_nonpos.mpr (le_trans h (le_max_left Y Z))
    · exact sub_nonpos.mpr (le_trans h (le_max_right Y Z))
  have hPairPos : ∀ {X₁ X₂ Y₁ Y₂ d : ℝ},
      0 ≤ d →
      d / 2 ≤ X₁ - Y₁ → d / 2 ≤ X₁ - Y₂ → d / 2 ≤ X₂ - Y₁ → d / 2 ≤ X₂ - Y₂ →
      (X₁ - Y₁ = d / 2 ∨ X₁ - Y₂ = d / 2 ∨ X₂ - Y₁ = d / 2 ∨ X₂ - Y₂ = d / 2) →
      2 * max 0 (min X₁ X₂ - max Y₁ Y₂) = d := by
    intro X₁ X₂ Y₁ Y₂ d hd h11 h12 h21 h22 hEq
    have hmin_ge : max Y₁ Y₂ + d / 2 ≤ min X₁ X₂ := by
      refine le_min ?_ ?_
      · exact add_le_of_le_sub_right (max_le (by linarith) (by linarith))
      · exact add_le_of_le_sub_right (max_le (by linarith) (by linarith))
    have hmin_le : min X₁ X₂ - max Y₁ Y₂ ≤ d / 2 := by
      rcases hEq with h | h | h | h
      · linarith [min_le_left X₁ X₂, le_max_left Y₁ Y₂]
      · linarith [min_le_left X₁ X₂, le_max_right Y₁ Y₂]
      · linarith [min_le_right X₁ X₂, le_max_left Y₁ Y₂]
      · linarith [min_le_right X₁ X₂, le_max_right Y₁ Y₂]
    have hval : min X₁ X₂ - max Y₁ Y₂ = d / 2 := by linarith
    rw [hval, max_eq_right (by linarith)]
    ring
  have hPairZero : ∀ {X₁ X₂ Y₁ Y₂ : ℝ},
      (X₁ ≤ Y₁ ∨ X₁ ≤ Y₂ ∨ X₂ ≤ Y₁ ∨ X₂ ≤ Y₂) →
      2 * max 0 (min X₁ X₂ - max Y₁ Y₂) = 0 := by
    intro X₁ X₂ Y₁ Y₂ h
    have hle : min X₁ X₂ - max Y₁ Y₂ ≤ 0 := by
      rcases h with h | h | h | h
      · linarith [min_le_left X₁ X₂, le_max_left Y₁ Y₂]
      · linarith [min_le_left X₁ X₂, le_max_right Y₁ Y₂]
      · linarith [min_le_right X₁ X₂, le_max_left Y₁ Y₂]
      · linarith [min_le_right X₁ X₂, le_max_right Y₁ Y₂]
    rw [max_eq_left hle, mul_zero]
  have hFlatMapFilterUnique : ∀ {α β : Type} (L : List α) (emit : α → List β)
      (p : α → Bool) (q : β → Bool) (t₀ : α),
      L.filter p = [t₀] →
      (∀ t ∈ L, ∀ y ∈ emit t, q y = true → p t = true) →
      (L.flatMap emit).filter q = (emit t₀).filter q := by
    intro α β L emit p q t₀ hL hImp
    induction L with
    | nil => simp at hL
    | cons hd tl ih =>
      rw [List.filter_cons] at hL
      cases hp : p hd
      · rw [hp] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
        have hhd_nil : (emit hd).filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hqy
          have := hImp hd (List.mem_cons_self) y hy hqy
          rw [hp] at this; exact Bool.noConfusion this
        rw [List.flatMap_cons, List.filter_append, hhd_nil, List.nil_append]
        exact ih hL (fun t ht => hImp t (List.mem_cons_of_mem hd ht))
      · rw [hp] at hL; simp only [↓reduceIte, List.cons.injEq] at hL
        obtain ⟨rfl, htl_nil⟩ := hL
        have htl_flt : (tl.flatMap emit).filter q = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hqy
          obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
          have hpt : p t = true := hImp t (List.mem_cons_of_mem hd ht) y hyt hqy
          have hmem : t ∈ tl.filter p := List.mem_filter.mpr ⟨ht, hpt⟩
          rw [htl_nil] at hmem; exact List.not_mem_nil hmem
        rw [List.flatMap_cons, List.filter_append, htl_flt, List.append_nil]
  have hSubTet4_123 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n),
      ({v₁, v₂, v₃} : Finset (Fin n)) ⊆ tetFinset (v₀, v₁, v₂, v₃) := by
    intro n v₀ v₁ v₂ v₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have hSubTet4_023 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n),
      ({v₀, v₂, v₃} : Finset (Fin n)) ⊆ tetFinset (v₀, v₁, v₂, v₃) := by
    intro n v₀ v₁ v₂ v₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have hSubTet4_013 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n),
      ({v₀, v₁, v₃} : Finset (Fin n)) ⊆ tetFinset (v₀, v₁, v₂, v₃) := by
    intro n v₀ v₁ v₂ v₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have hSubTet4_012 : ∀ {n : ℕ} (v₀ v₁ v₂ v₃ : Fin n),
      ({v₀, v₁, v₂} : Finset (Fin n)) ⊆ tetFinset (v₀, v₁, v₂, v₃) := by
    intro n v₀ v₁ v₂ v₃ u hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
  have hNotSubTet4 : ∀ {n : ℕ} {u : Fin n} {fb : Finset (Fin n)} {v₀ v₁ v₂ v₃ : Fin n},
      u ∈ fb → u ≠ v₀ → u ≠ v₁ → u ≠ v₂ → u ≠ v₃ →
      ¬ (fb ⊆ tetFinset (v₀, v₁, v₂, v₃)) := by
    intro n u fb v₀ v₁ v₂ v₃ hu h0 h1 h2 h3 hsub
    have hmem := hsub hu
    simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> contradiction
  have hFlt1 : ∀ {n : ℕ} {q₀ : Fin n × Fin n × Fin n × Fin n} {fb : Finset (Fin n)},
      fb ⊆ tetFinset q₀ →
      (([q₀]).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro n q₀ fb h0; simp [h0]
  have hFlt3_1 : ∀ {n : ℕ} {q₁ q₂ q₃ : Fin n × Fin n × Fin n × Fin n} {fb : Finset (Fin n)},
      fb ⊆ tetFinset q₁ → ¬ fb ⊆ tetFinset q₂ → ¬ fb ⊆ tetFinset q₃ →
      (([q₁, q₂, q₃]).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro n q₁ q₂ q₃ fb h1 h2 h3; simp [h1, h2, h3]
  have hFlt3_2 : ∀ {n : ℕ} {q₁ q₂ q₃ : Fin n × Fin n × Fin n × Fin n} {fb : Finset (Fin n)},
      ¬ fb ⊆ tetFinset q₁ → fb ⊆ tetFinset q₂ → ¬ fb ⊆ tetFinset q₃ →
      (([q₁, q₂, q₃]).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro n q₁ q₂ q₃ fb h1 h2 h3; simp [h1, h2, h3]
  have hFlt3_3 : ∀ {n : ℕ} {q₁ q₂ q₃ : Fin n × Fin n × Fin n × Fin n} {fb : Finset (Fin n)},
      ¬ fb ⊆ tetFinset q₁ → ¬ fb ⊆ tetFinset q₂ → fb ⊆ tetFinset q₃ →
      (([q₁, q₂, q₃]).filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 := by
    intro n q₁ q₂ q₃ fb h1 h2 h3; simp [h1, h2, h3]
  have hFourSub3 : ∀ {α : Type} [DecidableEq α] {v₀ v₁ v₂ v₃ : α} {F : Finset α},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      F ⊆ ({v₀, v₁, v₂, v₃} : Finset α) → F.card = 3 →
      F = {v₁, v₂, v₃} ∨ F = {v₀, v₂, v₃} ∨ F = {v₀, v₁, v₃} ∨ F = {v₀, v₁, v₂} := by
    intro α _ v₀ v₁ v₂ v₃ F h01 h02 h03 h12 h13 h23 hSub hCard3
    let S : Finset α := {v₀, v₁, v₂, v₃}
    have hCardS : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]),
          Finset.card_singleton]
    have hDiff1 : (S \ F).card = 1 := by
      have h : (S \ F).card + F.card = S.card := Finset.card_sdiff_add_card_eq_card hSub
      rw [hCardS, hCard3] at h
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hDiff1
    have hx_mem : x ∈ S \ F := hx ▸ Finset.mem_singleton_self x
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx_mem).1
    have hxNotF : x ∉ F := (Finset.mem_sdiff.mp hx_mem).2
    have hMemF : ∀ y, y ∈ F ↔ y ∈ S ∧ y ≠ x := by
      intro y
      constructor
      · intro hy; exact ⟨hSub hy, fun hEq => hxNotF (hEq ▸ hy)⟩
      · rintro ⟨hyS, hyNe⟩
        by_contra hyNot
        have hyDiff : y ∈ S \ F := Finset.mem_sdiff.mpr ⟨hyS, hyNot⟩
        rw [hx, Finset.mem_singleton] at hyDiff
        exact hyNe hyDiff
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS hMemF
    rcases hxS with rfl | rfl | rfl | rfl
    · left; ext y; rw [hMemF y]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩; exact absurd rfl hne; exact Or.inl rfl
        exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h01.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h02.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h03.symm⟩
    · right; left; ext y; rw [hMemF y]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩; exact Or.inl rfl; exact absurd rfl hne
        exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h01⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h12.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h13.symm⟩
    · right; right; left; ext y; rw [hMemF y]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        exact absurd rfl hne; exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h02⟩
        · exact ⟨Or.inr (Or.inl rfl), h12⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h23.symm⟩
    · right; right; right; ext y; rw [hMemF y]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        exact Or.inr (Or.inr rfl); exact absurd rfl hne
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h03⟩
        · exact ⟨Or.inr (Or.inl rfl), h13⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h23⟩
  
  let V := zhTruncMan m K' f'
  let ι₂ := zhTruncInclusion m K' f'
  let X₀ := zhTruncX0 m K' f'
  let Y₀ : Finset (Fin K'.n) := Finset.univ \ X₀
  obtain ⟨vSupp, hVSuppDef⟩ : ∃ vSupp : Fin V.n → Finset (Fin K'.n),
      vSupp = zhTruncVertSupp m K' f' := ⟨_, rfl⟩
  obtain ⟨mk, hMkDef⟩ : ∃ mk : Finset (Fin K'.n) → Fin V.n,
      mk = zhTruncMkVert m K' f' := ⟨_, rfl⟩
  have hSuppMem : ∀ u : Fin V.n, vSupp u ∈ zhTruncVertFinset m K' f' := by
    intro u; rw [hVSuppDef]; exact ((zhTruncVertEquiv m K' f').symm u).2
  have hSuppInj : Function.Injective vSupp := by
    rw [hVSuppDef]; exact fun _ _ h => (zhTruncVertEquiv m K' f').symm.injective (Subtype.ext h)
  have hMkSupp : ∀ {s : Finset (Fin K'.n)},
      s ∈ zhTruncVertFinset m K' f' → vSupp (mk s) = s := by
    intro s hs
    rw [hVSuppDef, hMkDef]
    dsimp only [zhTruncMkVert, zhTruncVertSupp]
    rw [dif_pos hs, Equiv.symm_apply_apply]
  have hMkVertEq : ∀ u : Fin V.n, mk (vSupp u) = u :=
    fun u => hSuppInj (hMkSupp (hSuppMem u))
  have hMemSing : ∀ {a : Fin K'.n}, a ∈ X₀ →
      ({a} : Finset (Fin K'.n)) ∈ zhTruncVertFinset m K' f' :=
    fun ha => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hMemPair : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → ∀ {a b : Fin K'.n},
      a ∈ tetFinset t → b ∈ tetFinset t → a ∈ X₀ → b ∉ X₀ →
      ({a, b} : Finset (Fin K'.n)) ∈ zhTruncVertFinset m K' f' := by
    intro t ht a b ha_t hb_t ha hb
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨⟨ha, Finset.mem_univ b, hb⟩, decide_eq_true ⟨t, ht, ha_t, hb_t⟩⟩
  have hSingSupp : ∀ {a : Fin K'.n}, a ∈ X₀ → vSupp (mk {a}) = {a} :=
    fun ha => hMkSupp (hMemSing ha)
  have hPairSupp : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → ∀ {a b : Fin K'.n},
      a ∈ tetFinset t → b ∈ tetFinset t → a ∈ X₀ → b ∉ X₀ →
      vSupp (mk {a, b}) = {a, b} := by
    intro t ht a b ha_t hb_t ha hb
    exact hMkSupp (hMemPair ht ha_t hb_t ha hb)
  have hSingInj : ∀ {a₁ a₂ : Fin K'.n}, a₁ ∈ X₀ → a₂ ∈ X₀ →
      mk {a₁} = mk {a₂} → a₁ = a₂ := by
    intro a₁ a₂ h1 h2 hEq
    have hs := congrArg vSupp hEq
    rw [hSingSupp h1, hSingSupp h2] at hs
    exact Finset.singleton_injective hs
  have hSingNePair : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → ∀ {a₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ X₀ → a₂ ∈ tetFinset t → b₂ ∈ tetFinset t → a₂ ∈ X₀ → b₂ ∉ X₀ →
      mk {a₁} ≠ mk {a₂, b₂} := by
    intro t ht a₁ a₂ b₂ ha₁ ha₂_t hb₂_t ha₂ hb₂ hEq
    have hs := congrArg (fun u => (vSupp u).card) hEq
    have hab : a₂ ≠ b₂ := fun h => hb₂ (h ▸ ha₂)
    rw [hSingSupp ha₁, hPairSupp ht ha₂_t hb₂_t ha₂ hb₂,
        Finset.card_singleton, Finset.card_pair hab] at hs
    omega
  have hPairInj : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets → ∀ {a₁ b₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ tetFinset t → b₁ ∈ tetFinset t → a₁ ∈ X₀ → b₁ ∉ X₀ →
      a₂ ∈ tetFinset t → b₂ ∈ tetFinset t → a₂ ∈ X₀ → b₂ ∉ X₀ →
      mk {a₁, b₁} = mk {a₂, b₂} → a₁ = a₂ ∧ b₁ = b₂ := by
    intro t ht a₁ b₁ a₂ b₂ ha₁_t hb₁_t ha₁ hb₁ ha₂_t hb₂_t ha₂ hb₂ hEq
    have hs := congrArg vSupp hEq
    rw [hPairSupp ht ha₁_t hb₁_t ha₁ hb₁, hPairSupp ht ha₂_t hb₂_t ha₂ hb₂] at hs
    have hmemA : a₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := hs ▸ Finset.mem_insert_self a₁ {b₁}
    have hmemB : b₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) :=
      hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemA hmemB
    refine ⟨?_, ?_⟩
    · rcases hmemA with h | h; exact h; exact absurd (h ▸ ha₁) hb₂
    · rcases hmemB with h | h; exact absurd (h ▸ ha₂) hb₁; exact h
  have hDichot : ∀ u : Fin V.n,
      (∃ a ∈ X₀, vSupp u = {a}) ∨
      (∃ a ∈ X₀, ∃ b, b ∉ X₀ ∧ vSupp u = {a, b}) := by
    intro u
    have hmem := hSuppMem u
    dsimp only [zhTruncVertFinset] at hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · obtain ⟨a, ha, hEq⟩ := Finset.mem_image.mp h1
      exact Or.inl ⟨a, ha, hEq.symm⟩
    · obtain ⟨⟨a, b⟩, hp, hEq⟩ := Finset.mem_image.mp h2
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp
      exact Or.inr ⟨a, hp.1.1, b, hp.1.2.2, hEq.symm⟩
  have hCardPos : ∀ u : Fin V.n, ((vSupp u).card : ℝ) ≠ 0 ∧ 0 ≤ ((vSupp u).card : ℝ)⁻¹ := by
    intro u
    rcases hDichot u with ⟨a, _, hs⟩ | ⟨a, ha, b, hb, hs⟩
    · rw [hs, Finset.card_singleton]; norm_num
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      rw [hs, Finset.card_pair hab]; norm_num
  have hHalfRatio : ∀ u : Fin V.n,
      (1 / 2 : ℝ) ≤ ((X₀ ∩ vSupp u).card : ℝ) * ((vSupp u).card : ℝ)⁻¹ := by
    intro u
    rcases hDichot u with ⟨a, ha, hs⟩ | ⟨a, ha, b, hb, hs⟩
    · have hInt : X₀ ∩ {a} = {a} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
      rw [hs, hInt, Finset.card_singleton]; norm_num
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      have hInt : X₀ ∩ {a, b} = {a} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxX, rfl | rfl⟩; rfl; exact absurd hxX hb
        · rintro rfl; exact ⟨ha, Or.inl rfl⟩
      rw [hs, hInt, Finset.card_singleton, Finset.card_pair hab]; norm_num
  have hAnchorMem : ∀ v : Fin V.n, zhTruncAnchorX m K' f' v ∈ vSupp v := by
    intro v
    have hsX : (vSupp v ∩ X₀).Nonempty := by
      rcases hDichot v with ⟨a, ha, hs⟩ | ⟨a, ha, b, _, hs⟩
      · exact ⟨a, Finset.mem_inter.mpr ⟨hs ▸ Finset.mem_singleton_self a, ha⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr ⟨hs ▸ Finset.mem_insert_self a {b}, ha⟩⟩
    unfold zhTruncAnchorX; dsimp only
    rw [← hVSuppDef]
    change (if h : (vSupp v ∩ X₀).Nonempty then (vSupp v ∩ X₀).min' h else _) ∈ vSupp v
    rw [dif_pos hsX]
    exact (Finset.mem_inter.mp (Finset.min'_mem _ hsX)).1
  have hIotaApply : ∀ (w : Fin V.n → ℝ) (i : Fin K'.n),
      ι₂ w i = ∑ u : Fin V.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) := by
    intro w i
    change ∑ u : Fin V.n, w u * (if i ∈ zhTruncVertSupp m K' f' u then
      ((zhTruncVertSupp m K' f' u).card : ℝ)⁻¹ else 0) = _
    simp_rw [← hVSuppDef]
  have hLinPush : ∀ {E : Type} [AddCommMonoid E] [Module ℝ E]
      (P : Fin K'.n → E) (w : Fin V.n → ℝ),
      ∑ i : Fin K'.n, (ι₂ w i) • P i =
        ∑ u : Fin V.n, (w u) • (((vSupp u).card : ℝ)⁻¹ • ∑ i ∈ vSupp u, P i) := by
    intro E _ _ P w
    simp_rw [hIotaApply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hTerm : ∀ i : Fin K'.n,
        (w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) • P i =
        (w u) • (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ • P i else 0) := by
      intro i; by_cases hi : i ∈ vSupp u <;> simp [hi, mul_smul]
    simp_rw [hTerm, ← Finset.smul_sum, ← Finset.sum_filter]
    have hUnivFlt : Finset.univ.filter (fun i : Fin K'.n => i ∈ vSupp u) = vSupp u := by
      ext i; simp
    rw [hUnivFlt, ← Finset.smul_sum]
  have hBase : ∀ w : Fin V.n → ℝ, K'.baseMap (ι₂ w) = V.baseMap w := by
    intro w
    change ∑ i : Fin K'.n, (ι₂ w i) • K'.baseVert i =
      ∑ u : Fin V.n, (w u) • (((zhTruncVertSupp m K' f' u).card : ℝ)⁻¹ •
        ∑ i ∈ zhTruncVertSupp m K' f' u, K'.baseVert i)
    simp_rw [← hVSuppDef]
    exact hLinPush K'.baseVert w
  have hStarGeom : ∀ (v : Fin V.n) (w : Fin V.n → ℝ),
      K'.starGeom (zhTruncAnchorX m K' f' v) (ι₂ w) = V.starGeom v w := by
    intro v w
    change ∑ i : Fin K'.n, (ι₂ w i) • K'.starPos (zhTruncAnchorX m K' f' v) i =
      ∑ u : Fin V.n, (w u) • (((zhTruncVertSupp m K' f' u).card : ℝ)⁻¹ •
        ∑ i ∈ zhTruncVertSupp m K' f' u, K'.starPos (zhTruncAnchorX m K' f' v) i)
    simp_rw [← hVSuppDef]
    exact hLinPush (K'.starPos (zhTruncAnchorX m K' f' v)) w
  have hSimpHalf : ∀ (S : Finset (Fin V.n)) (w : Fin V.n → ℝ),
      w ∈ simplexCarrier V.n S →
      ι₂ w ∈ simplexCarrier K'.n (S.biUnion vSupp) ∧
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, ι₂ w a := by
    intro S w ⟨hw_nn, hw_sum, hw_out⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      rw [hIotaApply w i]
      refine Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) ?_
      split_ifs
      · exact (hCardPos u).2
      · exact le_rfl
    · simp_rw [hIotaApply]
      rw [Finset.sum_comm]
      have hInner1 : ∀ u : Fin V.n,
          ∑ i : Fin K'.n, (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) = 1 := by
        intro u
        rw [← Finset.sum_filter]
        have hUnivFlt : Finset.univ.filter (fun i : Fin K'.n => i ∈ vSupp u) = vSupp u := by
          ext i; simp
        rw [hUnivFlt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (hCardPos u).1]
      simp_rw [← Finset.mul_sum, hInner1, mul_one]
      exact hw_sum
    · intro i hi_not
      rw [hIotaApply w i]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : u ∈ S
      · have hi_u : i ∉ vSupp u := fun hiu => hi_not (Finset.mem_biUnion.mpr ⟨u, hu, hiu⟩)
        simp [hi_u]
      · simp [hw_out u hu]
    · simp_rw [hIotaApply]
      rw [Finset.sum_comm]
      have hInnerX : ∀ u : Fin V.n,
          ∑ a ∈ X₀, (if a ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0) =
            ((X₀ ∩ vSupp u).card : ℝ) * ((vSupp u).card : ℝ)⁻¹ := by
        intro u
        rw [← Finset.sum_filter]
        have hFltEq : X₀.filter (fun a => a ∈ vSupp u) = X₀ ∩ vSupp u := by
          ext a; simp [Finset.mem_inter]
        rw [hFltEq, Finset.sum_const, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum, hInnerX]
      calc (1 / 2 : ℝ) = (∑ u : Fin V.n, w u) * (1 / 2) := by rw [hw_sum, one_mul]
        _ = ∑ u : Fin V.n, w u * (1 / 2) := Finset.sum_mul _ _ _
        _ ≤ ∑ u : Fin V.n, w u * (((X₀ ∩ vSupp u).card : ℝ) * ((vSupp u).card : ℝ)⁻¹) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hHalfRatio u) (hw_nn u)
  have hSimpMono : ∀ {n : ℕ} {A B : Finset (Fin n)} {z : Fin n → ℝ},
      A ⊆ B → z ∈ simplexCarrier n A → z ∈ simplexCarrier n B :=
    fun hAB ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => h3 i (fun hiA => hi (hAB hiA))⟩
  have htet_orient : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
      (q : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      tetFinset (zhTruncOrientByTet m K' f' t q) = tetFinset q := by
    intro t q
    unfold zhTruncOrientByTet; dsimp only; split_ifs
    · rfl
    · ext u; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
  let mkLA : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀))
  let mkLB : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → List (Fin K'.n) :=
    fun t => (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀))
  have hMemLA : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {v : Fin K'.n},
      v ∈ mkLA t ↔ v ∈ tetFinset t ∧ v ∈ X₀ := by
    intro t v; simp [mkLA, List.mem_finRange]
  have hMemLB : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {v : Fin K'.n},
      v ∈ mkLB t ↔ v ∈ tetFinset t ∧ v ∉ X₀ := by
    intro t v; simp [mkLB, List.mem_finRange]
  have hLA1 : ∀ {t a₀}, mkLA t = [a₀] → a₀ ∈ tetFinset t ∧ a₀ ∈ X₀ := by
    intro t a₀ h; exact hMemLA.mp (by rw [h]; simp)
  have hLA2 : ∀ {t a₀ a₁}, mkLA t = [a₀, a₁] →
      (a₀ ∈ tetFinset t ∧ a₀ ∈ X₀) ∧ (a₁ ∈ tetFinset t ∧ a₁ ∈ X₀) := by
    intro t a₀ a₁ h
    exact ⟨hMemLA.mp (by rw [h]; simp), hMemLA.mp (by rw [h]; simp)⟩
  have hLA3 : ∀ {t a₀ a₁ a₂}, mkLA t = [a₀, a₁, a₂] →
      (a₀ ∈ tetFinset t ∧ a₀ ∈ X₀) ∧ (a₁ ∈ tetFinset t ∧ a₁ ∈ X₀) ∧
      (a₂ ∈ tetFinset t ∧ a₂ ∈ X₀) := by
    intro t a₀ a₁ a₂ h
    exact ⟨hMemLA.mp (by rw [h]; simp), hMemLA.mp (by rw [h]; simp), hMemLA.mp (by rw [h]; simp)⟩
  have hLA4 : ∀ {t a₀ a₁ a₂ a₃}, mkLA t = [a₀, a₁, a₂, a₃] →
      a₀ ∈ X₀ ∧ a₁ ∈ X₀ ∧ a₂ ∈ X₀ ∧ a₃ ∈ X₀ := by
    intro t a₀ a₁ a₂ a₃ h
    exact ⟨(hMemLA.mp (by rw [h]; simp)).2, (hMemLA.mp (by rw [h]; simp)).2,
      (hMemLA.mp (by rw [h]; simp)).2, (hMemLA.mp (by rw [h]; simp)).2⟩
  have hLB1 : ∀ {t b₀}, mkLB t = [b₀] → b₀ ∈ tetFinset t ∧ b₀ ∉ X₀ := by
    intro t b₀ h; exact hMemLB.mp (by rw [h]; simp)
  have hLB2 : ∀ {t b₀ b₁}, mkLB t = [b₀, b₁] →
      (b₀ ∈ tetFinset t ∧ b₀ ∉ X₀) ∧ (b₁ ∈ tetFinset t ∧ b₁ ∉ X₀) := by
    intro t b₀ b₁ h
    exact ⟨hMemLB.mp (by rw [h]; simp), hMemLB.mp (by rw [h]; simp)⟩
  have hLB3 : ∀ {t b₀ b₁ b₂}, mkLB t = [b₀, b₁, b₂] →
      (b₀ ∈ tetFinset t ∧ b₀ ∉ X₀) ∧ (b₁ ∈ tetFinset t ∧ b₁ ∉ X₀) ∧
      (b₂ ∈ tetFinset t ∧ b₂ ∉ X₀) := by
    intro t b₀ b₁ b₂ h
    exact ⟨hMemLB.mp (by rw [h]; simp), hMemLB.mp (by rw [h]; simp), hMemLB.mp (by rw [h]; simp)⟩
  have hEmitUnfold : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      zhTruncTetEmit m K' f' t =
      (match mkLA t, mkLB t with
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
      | _, _ => []).map (zhTruncOrientByTet m K' f' t) := by
    intro t; rw [hMkDef]; rfl
  have hEmitSupp : ∀ {t_K : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t_K ∈ K'.tets →
      ∀ {t_V : Fin V.n × Fin V.n × Fin V.n × Fin V.n},
        t_V ∈ zhTruncTetEmit m K' f' t_K →
        (tetFinset t_V).biUnion vSupp ⊆ tetFinset t_K := by
    intro t_K ht_K t_V ht_V
    rw [hEmitUnfold t_K] at ht_V
    obtain ⟨q, hq_raw, rfl⟩ := List.mem_map.mp ht_V
    rw [htet_orient, Finset.biUnion_subset_iff_forall_subset]
    have hSingSub : ∀ {a : Fin K'.n}, a ∈ mkLA t_K → vSupp (mk {a}) ⊆ tetFinset t_K := by
      intro a ha
      obtain ⟨ha_t, ha_X⟩ := hMemLA.mp ha
      rw [hSingSupp ha_X, Finset.singleton_subset_iff]; exact ha_t
    have hPairSub : ∀ {a b : Fin K'.n}, a ∈ mkLA t_K → b ∈ mkLB t_K →
        vSupp (mk {a, b}) ⊆ tetFinset t_K := by
      intro a b ha hb
      obtain ⟨ha_t, ha_X⟩ := hMemLA.mp ha
      obtain ⟨hb_t, hb_X⟩ := hMemLB.mp hb
      rw [hPairSupp ht_K ha_t hb_t ha_X hb_X]
      exact Finset.insert_subset ha_t (Finset.singleton_subset_iff.mpr hb_t)
    split at hq_raw
    · next a₀ a₁ a₂ a₃ hLA hLB =>
      have ha₀ : a₀ ∈ mkLA t_K := hLA ▸ by simp
      have ha₁ : a₁ ∈ mkLA t_K := hLA ▸ by simp
      have ha₂ : a₂ ∈ mkLA t_K := hLA ▸ by simp
      have ha₃ : a₃ ∈ mkLA t_K := hLA ▸ by simp
      rcases List.mem_singleton.mp hq_raw with rfl
      intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub ha₀
      · exact hSingSub ha₁
      · exact hSingSub ha₂
      · exact hSingSub ha₃
    · next a₀ b₀ b₁ b₂ hLA hLB =>
      have ha₀ : a₀ ∈ mkLA t_K := hLA ▸ by simp
      have hb₀ : b₀ ∈ mkLB t_K := hLB ▸ by simp
      have hb₁ : b₁ ∈ mkLB t_K := hLB ▸ by simp
      have hb₂ : b₂ ∈ mkLB t_K := hLB ▸ by simp
      rcases List.mem_singleton.mp hq_raw with rfl
      intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hSingSub ha₀
      · exact hPairSub ha₀ hb₀
      · exact hPairSub ha₀ hb₁
      · exact hPairSub ha₀ hb₂
    · next a₀ a₁ a₂ b₀ hLA hLB =>
      have ha₀ : a₀ ∈ mkLA t_K := hLA ▸ by simp
      have ha₁ : a₁ ∈ mkLA t_K := hLA ▸ by simp
      have ha₂ : a₂ ∈ mkLA t_K := hLA ▸ by simp
      have hb₀ : b₀ ∈ mkLB t_K := hLB ▸ by simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_raw
      rcases hq_raw with rfl | rfl | rfl
      · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub ha₀
        · exact hSingSub ha₁
        · exact hSingSub ha₂
        · exact hPairSub ha₂ hb₀
      · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub ha₀
        · exact hSingSub ha₁
        · exact hPairSub ha₁ hb₀
        · exact hPairSub ha₂ hb₀
      · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub ha₀
        · exact hPairSub ha₀ hb₀
        · exact hPairSub ha₁ hb₀
        · exact hPairSub ha₂ hb₀
    · next a₀ a₁ b₀ b₁ hLA hLB =>
      have ha₀ : a₀ ∈ mkLA t_K := hLA ▸ by simp
      have ha₁ : a₁ ∈ mkLA t_K := hLA ▸ by simp
      have hb₀ : b₀ ∈ mkLB t_K := hLB ▸ by simp
      have hb₁ : b₁ ∈ mkLB t_K := hLB ▸ by simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_raw
      rcases hq_raw with rfl | rfl | rfl
      · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub ha₀
        · exact hPairSub ha₀ hb₀
        · exact hPairSub ha₀ hb₁
        · exact hPairSub ha₁ hb₁
      · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub ha₀
        · exact hPairSub ha₀ hb₀
        · exact hPairSub ha₁ hb₀
        · exact hPairSub ha₁ hb₁
      · intro u hu; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hSingSub ha₀
        · exact hSingSub ha₁
        · exact hPairSub ha₁ hb₀
        · exact hPairSub ha₁ hb₁
    · exact False.elim (List.not_mem_nil hq_raw)
  have hTetMap : ∀ t_V ∈ V.tets, ∃ t_K ∈ K'.tets,
      ι₂ '' (simplexCarrier V.n (tetFinset t_V)) ⊆ simplexCarrier K'.n (tetFinset t_K) := by
    intro t_V ht_V
    obtain ⟨t_K, ht_K, htV_emit⟩ := List.mem_flatMap.mp ht_V
    refine ⟨t_K, ht_K, ?_⟩
    rintro z ⟨w, hw, rfl⟩
    exact hSimpMono (hEmitSupp ht_K htV_emit) (hSimpHalf (tetFinset t_V) w hw).1
  have hStarMap : ∀ v : Fin V.n,
      Set.MapsTo ι₂ (V.closedStar v) (K'.closedStar (zhTruncAnchorX m K' f' v)) := by
    rintro v w ⟨t_V, ht_V, hv_tV, hw_tV⟩
    obtain ⟨t_K, ht_K, htV_emit⟩ := List.mem_flatMap.mp ht_V
    have ha_mem : zhTruncAnchorX m K' f' v ∈ tetFinset t_K :=
      hEmitSupp ht_K htV_emit (Finset.mem_biUnion.mpr ⟨v, hv_tV, hAnchorMem v⟩)
    exact ⟨t_K, ht_K, ha_mem,
      hSimpMono (hEmitSupp ht_K htV_emit) (hSimpHalf (tetFinset t_V) w hw_tV).1⟩
  
  let sX_ge : (Fin K'.n → ℝ) → Fin K'.n → ℝ :=
    fun z a => ∑ a' ∈ X₀.filter (fun a' => a ≤ a'), z a'
  let sX_gt : (Fin K'.n → ℝ) → Fin K'.n → ℝ :=
    fun z a => ∑ a' ∈ X₀.filter (fun a' => a < a'), z a'
  let sY_ge : (Fin K'.n → ℝ) → Fin K'.n → ℝ :=
    fun z b => ∑ b' ∈ Y₀.filter (fun b' => b ≤ b'), z b'
  let sY_gt : (Fin K'.n → ℝ) → Fin K'.n → ℝ :=
    fun z b => ∑ b' ∈ Y₀.filter (fun b' => b < b'), z b'
  let sY_all : (Fin K'.n → ℝ) → ℝ :=
    fun z => ∑ b' ∈ Y₀, z b'
  let Ψ_V : (Fin K'.n → ℝ) → (Fin V.n → ℝ) := fun z u =>
    let s := vSupp u
    if s.card = 1 then
      ∑ a ∈ s, max 0 (sX_ge z a - max (sX_gt z a) (sY_all z))
    else
      2 * ∑ a ∈ s ∩ X₀, ∑ b ∈ s \ X₀,
        max 0 (min (sX_ge z a) (sY_ge z b) - max (sX_gt z a) (sY_gt z b))
  have hPsiSing : ∀ (z : Fin K'.n → ℝ) {u : Fin V.n} {a : Fin K'.n},
      vSupp u = {a} →
      Ψ_V z u = max 0 (sX_ge z a - max (sX_gt z a) (sY_all z)) := by
    intro z u a hs
    dsimp only [Ψ_V]
    rw [hs, if_pos (Finset.card_singleton a), Finset.sum_singleton]
  have hPsiPair : ∀ (z : Fin K'.n → ℝ) {u : Fin V.n} {a b : Fin K'.n},
      a ∈ X₀ → b ∉ X₀ → vSupp u = {a, b} →
      Ψ_V z u = 2 * max 0 (min (sX_ge z a) (sY_ge z b) - max (sX_gt z a) (sY_gt z b)) := by
    intro z u a b ha hb hs
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hcard : ({a, b} : Finset (Fin K'.n)).card ≠ 1 := by rw [Finset.card_pair hab]; omega
    have hInt : ({a, b} : Finset (Fin K'.n)) ∩ X₀ = {a} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_right (fun hxb => hb (hxb ▸ hx)), fun h => ⟨Or.inl h, h ▸ ha⟩⟩
    have hSdiff : ({a, b} : Finset (Fin K'.n)) \ X₀ = {b} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, hx⟩ => h.resolve_left (fun hxa => hx (hxa ▸ ha)), fun h => ⟨Or.inr h, h ▸ hb⟩⟩
    dsimp only [Ψ_V]
    rw [hs, if_neg hcard, hInt, hSdiff, Finset.sum_singleton, Finset.sum_singleton]
  have hSX_split : ∀ (z : Fin K'.n → ℝ) {a : Fin K'.n}, a ∈ X₀ →
      sX_ge z a = z a + sX_gt z a := by
    intro z a ha
    have hSet : X₀.filter (fun a' => a ≤ a') = insert a (X₀.filter (fun a' => a < a')) := by
      ext a'; simp only [Finset.mem_filter, Finset.mem_insert, le_iff_eq_or_lt]
      constructor
      · rintro ⟨ha', rfl | hlt⟩; exact Or.inl rfl; exact Or.inr ⟨ha', hlt⟩
      · rintro (rfl | ⟨ha', hlt⟩); exact ⟨ha, Or.inl rfl⟩; exact ⟨ha', Or.inr hlt⟩
    dsimp only [sX_ge, sX_gt]
    rw [hSet, Finset.sum_insert (by simp)]
  have hSY_split : ∀ (z : Fin K'.n → ℝ) {b : Fin K'.n}, b ∉ X₀ →
      sY_ge z b = z b + sY_gt z b := by
    intro z b hb
    have hbY : b ∈ Y₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
    have hSet : Y₀.filter (fun b' => b ≤ b') = insert b (Y₀.filter (fun b' => b < b')) := by
      ext b'; simp only [Finset.mem_filter, Finset.mem_insert, le_iff_eq_or_lt]
      constructor
      · rintro ⟨hb', rfl | hlt⟩; exact Or.inl rfl; exact Or.inr ⟨hb', hlt⟩
      · rintro (rfl | ⟨hb', hlt⟩); exact ⟨hbY, Or.inl rfl⟩; exact ⟨hb', Or.inr hlt⟩
    dsimp only [sY_ge, sY_gt]
    rw [hSet, Finset.sum_insert (by simp)]
  have hPsiZeroOut : ∀ {S₀ : Finset (Fin K'.n)} {z : Fin K'.n → ℝ},
      (∀ i : Fin K'.n, i ∉ S₀ → z i = 0) →
      ∀ u : Fin V.n, ¬ (vSupp u ⊆ S₀) → Ψ_V z u = 0 := by
    intro S₀ z hz_out u hnot_sub
    rcases hDichot u with ⟨a, ha, hs⟩ | ⟨a, ha, b, hb, hs⟩
    · have ha_not : a ∉ S₀ := fun haS => hnot_sub (hs ▸ Finset.singleton_subset_iff.mpr haS)
      rw [hPsiSing z hs]
      refine hSingZero (Or.inl ?_)
      rw [hSX_split z ha, hz_out a ha_not, zero_add]
    · rw [hPsiPair z ha hb hs]
      by_cases haS : a ∈ S₀
      · have hb_not : b ∉ S₀ := fun hbS =>
          hnot_sub (hs ▸ Finset.insert_subset haS (Finset.singleton_subset_iff.mpr hbS))
        refine hPairZero (Or.inr (Or.inr (Or.inr ?_)))
        rw [hSY_split z hb, hz_out b hb_not, zero_add]
      · refine hPairZero (Or.inl ?_)
        rw [hSX_split z ha, hz_out a haS, zero_add]
  have hLocalVert : ∀ {t_K : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {u : Fin V.n},
      vSupp u ⊆ tetFinset t_K →
      (∃ a ∈ mkLA t_K, u = mk {a}) ∨
      (∃ a ∈ mkLA t_K, ∃ b ∈ mkLB t_K, u = mk {a, b}) := by
    intro t_K u hsub
    rcases hDichot u with ⟨a, ha, hs⟩ | ⟨a, ha, b, hb, hs⟩
    · have ha_t : a ∈ tetFinset t_K := hsub (hs ▸ Finset.mem_singleton_self a)
      exact Or.inl ⟨a, hMemLA.mpr ⟨ha_t, ha⟩, by rw [← hMkVertEq u, hs]⟩
    · have ha_t : a ∈ tetFinset t_K := hsub (hs ▸ Finset.mem_insert_self a {b})
      have hb_t : b ∈ tetFinset t_K :=
        hsub (hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      exact Or.inr ⟨a, hMemLA.mpr ⟨ha_t, ha⟩, b, hMemLB.mpr ⟨hb_t, hb⟩,
        by rw [← hMkVertEq u, hs]⟩
  let cCoeff : Fin V.n → Fin K'.n → ℝ :=
    fun u i => if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0
  have hCSing : ∀ {a : Fin K'.n}, a ∈ X₀ → ∀ i : Fin K'.n,
      cCoeff (mk {a}) i = if i = a then 1 else 0 := by
    intro a ha i
    dsimp only [cCoeff]
    rw [hSingSupp ha, Finset.card_singleton]
    simp only [Finset.mem_singleton]; norm_num
  have hCPair : ∀ {t_K : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t_K ∈ K'.tets → ∀ {a b : Fin K'.n},
      a ∈ tetFinset t_K → b ∈ tetFinset t_K → a ∈ X₀ → b ∉ X₀ → ∀ i : Fin K'.n,
      cCoeff (mk {a, b}) i = if i = a ∨ i = b then (2 : ℝ)⁻¹ else 0 := by
    intro t_K ht_K a b ha_t hb_t ha hb i
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    dsimp only [cCoeff]
    rw [hPairSupp ht_K ha_t hb_t ha hb, Finset.card_pair hab]
    simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  have hIotaTet4 : ∀ {v₀ v₁ v₂ v₃ : Fin V.n} {w : Fin V.n → ℝ},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      w ∈ simplexCarrier V.n (tetFinset (v₀, v₁, v₂, v₃)) →
      (∀ i : Fin K'.n,
        ι₂ w i = w v₀ * cCoeff v₀ i + w v₁ * cCoeff v₁ i +
                 w v₂ * cCoeff v₂ i + w v₃ * cCoeff v₃ i) ∧
      (∀ u : Fin V.n, u ≠ v₀ → u ≠ v₁ → u ≠ v₂ → u ≠ v₃ → w u = 0) := by
    intro v₀ v₁ v₂ v₃ w h01 h02 h03 h12 h13 h23 ⟨_, _, hw_out⟩
    have hOut : ∀ u : Fin V.n, u ≠ v₀ → u ≠ v₁ → u ≠ v₂ → u ≠ v₃ → w u = 0 := by
      intro u n0 n1 n2 n3
      exact hw_out u (by simp [tetFinset, n0, n1, n2, n3])
    refine ⟨fun i => ?_, hOut⟩
    rw [hIotaApply w i]
    change ∑ u : Fin V.n, w u * cCoeff u i = _
    rw [← Finset.sum_subset (Finset.subset_univ (tetFinset (v₀, v₁, v₂, v₃)))]
    · dsimp only [tetFinset]
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
      ring
    · intro u _ hu_not
      rw [hw_out u hu_not, zero_mul]
  have hTailRedX : ∀ {t_K : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {z : Fin K'.n → ℝ},
      (∀ i : Fin K'.n, i ∉ tetFinset t_K → z i = 0) →
      ∀ a : Fin K'.n, sX_gt z a = ∑ a' ∈ (mkLA t_K).toFinset.filter (fun a' => a < a'), z a' := by
    intro t_K z hz_out a
    dsimp only [sX_gt]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro a' ha'
      rw [Finset.mem_filter, List.mem_toFinset, hMemLA] at ha'
      exact Finset.mem_filter.mpr ⟨ha'.1.2, ha'.2⟩
    · intro a' ha' hnot
      rw [Finset.mem_filter] at ha'
      rw [Finset.mem_filter, List.mem_toFinset, hMemLA] at hnot
      exact hz_out a' (fun hat => hnot ⟨⟨hat, ha'.1⟩, ha'.2⟩)
  have hTailRedY : ∀ {t_K : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {z : Fin K'.n → ℝ},
      (∀ i : Fin K'.n, i ∉ tetFinset t_K → z i = 0) →
      (∀ b : Fin K'.n,
        sY_gt z b = ∑ b' ∈ (mkLB t_K).toFinset.filter (fun b' => b < b'), z b') ∧
      sY_all z = ∑ b' ∈ (mkLB t_K).toFinset, z b' := by
    intro t_K z hz_out
    refine ⟨fun b => ?_, ?_⟩
    · dsimp only [sY_gt]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro b' hb'
        rw [Finset.mem_filter, List.mem_toFinset, hMemLB] at hb'
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b', hb'.1.2⟩, hb'.2⟩
      · intro b' hb' hnot
        rw [Finset.mem_filter, Finset.mem_sdiff] at hb'
        rw [Finset.mem_filter, List.mem_toFinset, hMemLB] at hnot
        exact hz_out b' (fun hbt => hnot ⟨⟨hbt, hb'.1.2⟩, hb'.2⟩)
    · dsimp only [sY_all]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro b' hb'
        rw [List.mem_toFinset, hMemLB] at hb'
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ b', hb'.2⟩
      · intro b' hb' hnot
        rw [Finset.mem_sdiff] at hb'
        rw [List.mem_toFinset, hMemLB] at hnot
        exact hz_out b' (fun hbt => hnot ⟨hbt, hb'.2⟩)
  have hLeftInv : ∀ w ∈ V.carrier, Ψ_V (ι₂ w) = w := by
    rintro w ⟨t_V, ht_V, hw_tV⟩
    obtain ⟨t_K, ht_K, htV_emit⟩ := List.mem_flatMap.mp ht_V
    let z := ι₂ w
    have hz_simp : z ∈ simplexCarrier K'.n (tetFinset t_K) :=
      hSimpMono (hEmitSupp ht_K htV_emit) (hSimpHalf (tetFinset t_V) w hw_tV).1
    have hz_out : ∀ i : Fin K'.n, i ∉ tetFinset t_K → z i = 0 := hz_simp.2.2
    have hOutEq : ∀ u : Fin V.n, ¬ (vSupp u ⊆ tetFinset t_K) → Ψ_V z u = w u := by
      intro u hnot_sub
      have hu_not : u ∉ tetFinset t_V := fun hu_in =>
        hnot_sub (fun i hiu => hEmitSupp ht_K htV_emit (Finset.mem_biUnion.mpr ⟨u, hu_in, hiu⟩))
      rw [hPsiZeroOut hz_out u hnot_sub, hw_tV.2.2 u hu_not]
    have hSortLA : List.Pairwise (· < ·) (mkLA t_K) :=
      (List.sortedLT_finRange K'.n).pairwise.filter _
    have hSortLB : List.Pairwise (· < ·) (mkLB t_K) :=
      (List.sortedLT_finRange K'.n).pairwise.filter _
    have hSX_red := hTailRedX hz_out
    obtain ⟨hSY_red, hSYall_red⟩ := hTailRedY hz_out
    rw [hEmitUnfold t_K] at htV_emit
    obtain ⟨q, hq_raw, htV_eq⟩ := List.mem_map.mp htV_emit
    rw [← htV_eq, htet_orient] at hw_tV
    funext u
    by_cases hu_sub : vSupp u ⊆ tetFinset t_K
    swap; · exact hOutEq u hu_sub
    split at hq_raw
    · 
      next a₀ a₁ a₂ a₃ hLA hLB =>
      rcases List.mem_singleton.mp hq_raw with rfl
      rw [hLA] at hSortLA
      obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23⟩ := hPair4 hSortLA
      obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ := hLA4 hLA
      let u₀ := mk {a₀}; let u₁ := mk {a₁}; let u₂ := mk {a₂}; let u₃ := mk {a₃}
      have hu01 : u₀ ≠ u₁ := fun h => (ne_of_lt ha01) (hSingInj ha₀ ha₁ h)
      have hu02 : u₀ ≠ u₂ := fun h => (ne_of_lt ha02) (hSingInj ha₀ ha₂ h)
      have hu03 : u₀ ≠ u₃ := fun h => (ne_of_lt ha03) (hSingInj ha₀ ha₃ h)
      have hu12 : u₁ ≠ u₂ := fun h => (ne_of_lt ha12) (hSingInj ha₁ ha₂ h)
      have hu13 : u₁ ≠ u₃ := fun h => (ne_of_lt ha13) (hSingInj ha₁ ha₃ h)
      have hu23 : u₂ ≠ u₃ := fun h => (ne_of_lt ha23) (hSingInj ha₂ ha₃ h)
      obtain ⟨hZ, _⟩ := hIotaTet4 hu01 hu02 hu03 hu12 hu13 hu23 hw_tV
      have hne01 := ne_of_lt ha01; have hne02 := ne_of_lt ha02; have hne03 := ne_of_lt ha03
      have hne12 := ne_of_lt ha12; have hne13 := ne_of_lt ha13; have hne23 := ne_of_lt ha23
      have hza₀ : z a₀ = w u₀ := by
        dsimp [z]; rw [hZ a₀, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCSing ha₃]
        simp [hne01, hne02, hne03]
      have hza₁ : z a₁ = w u₁ := by
        dsimp [z]; rw [hZ a₁, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCSing ha₃]
        simp [hne01.symm, hne12, hne13]
      have hza₂ : z a₂ = w u₂ := by
        dsimp [z]; rw [hZ a₂, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCSing ha₃]
        simp [hne02.symm, hne12.symm, hne23]
      have hza₃ : z a₃ = w u₃ := by
        dsimp [z]; rw [hZ a₃, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCSing ha₃]
        simp [hne03.symm, hne13.symm, hne23.symm]
      obtain ⟨htX₀, htX₁, htX₂, htX₃⟩ := hTail4 ha01 ha12 ha23 z
      have hsYall : sY_all z = 0 := by rw [hSYall_red, hLB, hTail0]
      have hsXgt₀ : sX_gt z a₀ = w u₁ + w u₂ + w u₃ := by
        rw [hSX_red a₀, hLA, htX₀, hza₁, hza₂, hza₃]
      have hsXgt₁ : sX_gt z a₁ = w u₂ + w u₃ := by rw [hSX_red a₁, hLA, htX₁, hza₂, hza₃]
      have hsXgt₂ : sX_gt z a₂ = w u₃ := by rw [hSX_red a₂, hLA, htX₂, hza₃]
      have hsXgt₃ : sX_gt z a₃ = 0 := by rw [hSX_red a₃, hLA, htX₃]
      have hsXge₀ : sX_ge z a₀ = w u₀ + (w u₁ + w u₂ + w u₃) := by
        rw [hSX_split z ha₀, hza₀, hsXgt₀]
      have hsXge₁ : sX_ge z a₁ = w u₁ + (w u₂ + w u₃) := by rw [hSX_split z ha₁, hza₁, hsXgt₁]
      have hsXge₂ : sX_ge z a₂ = w u₂ + w u₃ := by rw [hSX_split z ha₂, hza₂, hsXgt₂]
      have hsXge₃ : sX_ge z a₃ = w u₃ := by rw [hSX_split z ha₃, hza₃, hsXgt₃, add_zero]
      have hc₀ := hw_tV.1 u₀; have hc₁ := hw_tV.1 u₁; have hc₂ := hw_tV.1 u₂; have hc₃ := hw_tV.1 u₃
      rcases hLocalVert hu_sub with ⟨a, ha_mem, rfl⟩ | ⟨_, _, b, hb_mem, _⟩
      · rw [hLA] at ha_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
        rcases ha_mem with rfl | rfl | rfl | rfl
        · rw [hPsiSing z (hSingSupp ha₀)]; exact hSingPos hc₀ (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiSing z (hSingSupp ha₁)]; exact hSingPos hc₁ (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiSing z (hSingSupp ha₂)]; exact hSingPos hc₂ (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiSing z (hSingSupp ha₃)]; exact hSingPos hc₃ (by linarith) (by linarith) (Or.inl (by linarith))
      · rw [hLB] at hb_mem; exact False.elim (List.not_mem_nil hb_mem)
    · 
      next a₀ b₀ b₁ b₂ hLA hLB =>
      rcases List.mem_singleton.mp hq_raw with rfl
      rw [hLB] at hSortLB
      obtain ⟨hb01, hb12, hb02⟩ := hPair3 hSortLB
      obtain ⟨ha₀_t, ha₀⟩ := hLA1 hLA
      obtain ⟨⟨hb₀_t, hb₀⟩, ⟨hb₁_t, hb₁⟩, ⟨hb₂_t, hb₂⟩⟩ := hLB3 hLB
      let u₀ := mk {a₀}; let m₀ := mk {a₀, b₀}; let m₁ := mk {a₀, b₁}; let m₂ := mk {a₀, b₂}
      have hu0m0 : u₀ ≠ m₀ := hSingNePair ht_K ha₀ ha₀_t hb₀_t ha₀ hb₀
      have hu0m1 : u₀ ≠ m₁ := hSingNePair ht_K ha₀ ha₀_t hb₁_t ha₀ hb₁
      have hu0m2 : u₀ ≠ m₂ := hSingNePair ht_K ha₀ ha₀_t hb₂_t ha₀ hb₂
      have hm01 : m₀ ≠ m₁ := fun h => (ne_of_lt hb01)
        (hPairInj ht_K ha₀_t hb₀_t ha₀ hb₀ ha₀_t hb₁_t ha₀ hb₁ h).2
      have hm02 : m₀ ≠ m₂ := fun h => (ne_of_lt hb02)
        (hPairInj ht_K ha₀_t hb₀_t ha₀ hb₀ ha₀_t hb₂_t ha₀ hb₂ h).2
      have hm12 : m₁ ≠ m₂ := fun h => (ne_of_lt hb12)
        (hPairInj ht_K ha₀_t hb₁_t ha₀ hb₁ ha₀_t hb₂_t ha₀ hb₂ h).2
      obtain ⟨hZ, _⟩ := hIotaTet4 hu0m0 hu0m1 hu0m2 hm01 hm02 hm12 hw_tV
      have hab₀ : b₀ ≠ a₀ := fun h => hb₀ (h ▸ ha₀)
      have hab₁ : b₁ ≠ a₀ := fun h => hb₁ (h ▸ ha₀)
      have hab₂ : b₂ ≠ a₀ := fun h => hb₂ (h ▸ ha₀)
      have hnb01 := ne_of_lt hb01; have hnb02 := ne_of_lt hb02; have hnb12 := ne_of_lt hb12
      have hza₀ : z a₀ = w u₀ + (w m₀ + w m₁ + w m₂) / 2 := by
        dsimp [z]; rw [hZ a₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
          hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₀_t hb₂_t ha₀ hb₂]
        simp; ring
      have hzb₀ : z b₀ = w m₀ / 2 := by
        dsimp [z]; rw [hZ b₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
          hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₀_t hb₂_t ha₀ hb₂]
        simp [hab₀, hnb01, hnb02]; ring
      have hzb₁ : z b₁ = w m₁ / 2 := by
        dsimp [z]; rw [hZ b₁, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
          hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₀_t hb₂_t ha₀ hb₂]
        simp [hab₁, hnb01.symm, hnb12]; ring
      have hzb₂ : z b₂ = w m₂ / 2 := by
        dsimp [z]; rw [hZ b₂, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
          hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₀_t hb₂_t ha₀ hb₂]
        simp [hab₂, hnb02.symm, hnb12.symm]; ring
      have hsXgt₀ : sX_gt z a₀ = 0 := by rw [hSX_red a₀, hLA, (hTail1 z).2]
      have hsXge₀ : sX_ge z a₀ = w u₀ + (w m₀ + w m₁ + w m₂) / 2 := by
        rw [hSX_split z ha₀, hza₀, hsXgt₀, add_zero]
      obtain ⟨htYall, htY₀, htY₁, htY₂⟩ := hTail3 hb01 hb12 z
      have hsYall : sY_all z = (w m₀ + w m₁ + w m₂) / 2 := by
        rw [hSYall_red, hLB, htYall, hzb₀, hzb₁, hzb₂]; ring
      have hsYgt₀ : sY_gt z b₀ = (w m₁ + w m₂) / 2 := by rw [hSY_red b₀, hLB, htY₀, hzb₁, hzb₂]; ring
      have hsYgt₁ : sY_gt z b₁ = w m₂ / 2 := by rw [hSY_red b₁, hLB, htY₁, hzb₂]
      have hsYgt₂ : sY_gt z b₂ = 0 := by rw [hSY_red b₂, hLB, htY₂]
      have hsYge₀ : sY_ge z b₀ = (w m₀ + w m₁ + w m₂) / 2 := by
        rw [hSY_split z hb₀, hzb₀, hsYgt₀]; ring
      have hsYge₁ : sY_ge z b₁ = (w m₁ + w m₂) / 2 := by rw [hSY_split z hb₁, hzb₁, hsYgt₁]; ring
      have hsYge₂ : sY_ge z b₂ = w m₂ / 2 := by rw [hSY_split z hb₂, hzb₂, hsYgt₂, add_zero]
      have hc₀ := hw_tV.1 u₀; have hd₀ := hw_tV.1 m₀; have hd₁ := hw_tV.1 m₁; have hd₂ := hw_tV.1 m₂
      rcases hLocalVert hu_sub with ⟨a, ha_mem, rfl⟩ | ⟨a, ha_mem, b, hb_mem, rfl⟩
      · rw [hLA] at ha_mem; rcases List.mem_singleton.mp ha_mem with rfl
        rw [hPsiSing z (hSingSupp ha₀)]
        exact hSingPos hc₀ (by linarith) (by linarith) (Or.inr (by linarith))
      · rw [hLA] at ha_mem; rcases List.mem_singleton.mp ha_mem with rfl
        rw [hLB] at hb_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mem
        rcases hb_mem with rfl | rfl | rfl
        · rw [hPsiPair z ha₀ hb₀ (hPairSupp ht_K ha₀_t hb₀_t ha₀ hb₀)]
          exact hPairPos hd₀ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inr (by linarith))))
        · rw [hPsiPair z ha₀ hb₁ (hPairSupp ht_K ha₀_t hb₁_t ha₀ hb₁)]
          exact hPairPos hd₁ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inr (by linarith))))
        · rw [hPsiPair z ha₀ hb₂ (hPairSupp ht_K ha₀_t hb₂_t ha₀ hb₂)]
          exact hPairPos hd₂ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inr (by linarith))))
    · 
      next a₀ a₁ a₂ b₀ hLA hLB =>
      rw [hLA] at hSortLA
      obtain ⟨ha01, ha12, ha02⟩ := hPair3 hSortLA
      obtain ⟨⟨ha₀_t, ha₀⟩, ⟨ha₁_t, ha₁⟩, ⟨ha₂_t, ha₂⟩⟩ := hLA3 hLA
      obtain ⟨hb₀_t, hb₀⟩ := hLB1 hLB
      let u₀ := mk {a₀}; let u₁ := mk {a₁}; let u₂ := mk {a₂}
      let m₀ := mk {a₀, b₀}; let m₁ := mk {a₁, b₀}; let m₂ := mk {a₂, b₀}
      have hu01 : u₀ ≠ u₁ := fun h => (ne_of_lt ha01) (hSingInj ha₀ ha₁ h)
      have hu02 : u₀ ≠ u₂ := fun h => (ne_of_lt ha02) (hSingInj ha₀ ha₂ h)
      have hu12 : u₁ ≠ u₂ := fun h => (ne_of_lt ha12) (hSingInj ha₁ ha₂ h)
      have hm01 : m₀ ≠ m₁ := fun h => (ne_of_lt ha01)
        (hPairInj ht_K ha₀_t hb₀_t ha₀ hb₀ ha₁_t hb₀_t ha₁ hb₀ h).1
      have hm02 : m₀ ≠ m₂ := fun h => (ne_of_lt ha02)
        (hPairInj ht_K ha₀_t hb₀_t ha₀ hb₀ ha₂_t hb₀_t ha₂ hb₀ h).1
      have hm12 : m₁ ≠ m₂ := fun h => (ne_of_lt ha12)
        (hPairInj ht_K ha₁_t hb₀_t ha₁ hb₀ ha₂_t hb₀_t ha₂ hb₀ h).1
      have huSmP : ∀ {a x : Fin K'.n}, a ∈ X₀ → x ∈ tetFinset t_K → x ∈ X₀ →
          mk {a} ≠ mk {x, b₀} :=
        fun ha hx_t hx => hSingNePair ht_K ha hx_t hb₀_t hx hb₀
      have hne01 := ne_of_lt ha01; have hne02 := ne_of_lt ha02; have hne12 := ne_of_lt ha12
      have hab₀ : a₀ ≠ b₀ := fun h => hb₀ (h ▸ ha₀)
      have hab₁ : a₁ ≠ b₀ := fun h => hb₀ (h ▸ ha₁)
      have hab₂ : a₂ ≠ b₀ := fun h => hb₀ (h ▸ ha₂)
      obtain ⟨_, htX₀, htX₁, htX₂⟩ := hTail3 ha01 ha12 z
      obtain ⟨htYall, htY₀⟩ := hTail1 (x₀ := b₀) z
      have hsXgt₀ : sX_gt z a₀ = z a₁ + z a₂ := by rw [hSX_red a₀, hLA, htX₀]
      have hsXgt₁ : sX_gt z a₁ = z a₂ := by rw [hSX_red a₁, hLA, htX₁]
      have hsXgt₂ : sX_gt z a₂ = 0 := by rw [hSX_red a₂, hLA, htX₂]
      have hsXge₀ : sX_ge z a₀ = z a₀ + z a₁ + z a₂ := by rw [hSX_split z ha₀, hsXgt₀]; ring
      have hsXge₁ : sX_ge z a₁ = z a₁ + z a₂ := by rw [hSX_split z ha₁, hsXgt₁]
      have hsXge₂ : sX_ge z a₂ = z a₂ := by rw [hSX_split z ha₂, hsXgt₂, add_zero]
      have hsYall : sY_all z = z b₀ := by rw [hSYall_red, hLB, htYall]
      have hsYgt₀ : sY_gt z b₀ = 0 := by rw [hSY_red b₀, hLB, htY₀]
      have hsYge₀ : sY_ge z b₀ = z b₀ := by rw [hSY_split z hb₀, hsYgt₀, add_zero]
      have hc₀ := hw_tV.1 u₀; have hc₁ := hw_tV.1 u₁; have hc₂ := hw_tV.1 u₂
      have hd₀ := hw_tV.1 m₀; have hd₁ := hw_tV.1 m₁; have hd₂ := hw_tV.1 m₂
      have hLoc6 : u = u₀ ∨ u = u₁ ∨ u = u₂ ∨ u = m₀ ∨ u = m₁ ∨ u = m₂ := by
        rcases hLocalVert hu_sub with ⟨a, ha_mem, rfl⟩ | ⟨a, ha_mem, b, hb_mem, rfl⟩
        · rw [hLA] at ha_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
          rcases ha_mem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [hLB] at hb_mem; rcases List.mem_singleton.mp hb_mem with rfl
          rw [hLA] at ha_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
          rcases ha_mem with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_raw
      rcases hq_raw with rfl | rfl | rfl
      · 
        obtain ⟨hZ, hW0⟩ := hIotaTet4 hu01 hu02 (huSmP ha₀ ha₂_t ha₂) hu12
          (huSmP ha₁ ha₂_t ha₂) (huSmP ha₂ ha₂_t ha₂) hw_tV
        have hwm₀ : w m₀ = 0 := hW0 m₀ (huSmP ha₀ ha₀_t ha₀).symm (huSmP ha₁ ha₀_t ha₀).symm
          (huSmP ha₂ ha₀_t ha₀).symm hm02
        have hwm₁ : w m₁ = 0 := hW0 m₁ (huSmP ha₀ ha₁_t ha₁).symm (huSmP ha₁ ha₁_t ha₁).symm
          (huSmP ha₂ ha₁_t ha₁).symm hm12
        have hza₀ : z a₀ = w u₀ := by
          dsimp [z]; rw [hZ a₀, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne01, hne02, hab₀]
        have hza₁ : z a₁ = w u₁ := by
          dsimp [z]; rw [hZ a₁, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne01.symm, hne12, hab₁]
        have hza₂ : z a₂ = w u₂ + w m₂ / 2 := by
          dsimp [z]; rw [hZ a₂, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne02.symm, hne12.symm]; ring
        have hzb₀ : z b₀ = w m₂ / 2 := by
          dsimp [z]; rw [hZ b₀, hCSing ha₀, hCSing ha₁, hCSing ha₂, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hab₀.symm, hab₁.symm, hab₂.symm]; ring
        rcases hLoc6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPsiSing z (hSingSupp ha₀)]; exact hSingPos hc₀ (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiSing z (hSingSupp ha₁)]; exact hSingPos hc₁ (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiSing z (hSingSupp ha₂)]; exact hSingPos hc₂ (by linarith) (by linarith) (Or.inr (by linarith))
        · rw [hPsiPair z ha₀ hb₀ (hPairSupp ht_K ha₀_t hb₀_t ha₀ hb₀), hwm₀]
          exact hPairZero (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₁ hb₀ (hPairSupp ht_K ha₁_t hb₀_t ha₁ hb₀), hwm₁]
          exact hPairZero (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₂ hb₀ (hPairSupp ht_K ha₂_t hb₀_t ha₂ hb₀)]
          exact hPairPos hd₂ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inl (by linarith))))
      · 
        obtain ⟨hZ, hW0⟩ := hIotaTet4 hu01 (huSmP ha₀ ha₁_t ha₁) (huSmP ha₀ ha₂_t ha₂)
          (huSmP ha₁ ha₁_t ha₁) (huSmP ha₁ ha₂_t ha₂) hm12 hw_tV
        have hwu₂ : w u₂ = 0 := hW0 u₂ hu02.symm hu12.symm (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
        have hwm₀ : w m₀ = 0 := hW0 m₀ (huSmP ha₀ ha₀_t ha₀).symm (huSmP ha₁ ha₀_t ha₀).symm hm01 hm02
        have hza₀ : z a₀ = w u₀ := by
          dsimp [z]; rw [hZ a₀, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne01, hne02, hab₀]
        have hza₁ : z a₁ = w u₁ + w m₁ / 2 := by
          dsimp [z]; rw [hZ a₁, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne01.symm, hne12, hab₁]; ring
        have hza₂ : z a₂ = w m₂ / 2 := by
          dsimp [z]; rw [hZ a₂, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne02.symm, hne12.symm, hab₂]; ring
        have hzb₀ : z b₀ = (w m₁ + w m₂) / 2 := by
          dsimp [z]; rw [hZ b₀, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hab₀.symm, hab₁.symm]; ring
        rcases hLoc6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPsiSing z (hSingSupp ha₀)]; exact hSingPos hc₀ (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiSing z (hSingSupp ha₁)]; exact hSingPos hc₁ (by linarith) (by linarith) (Or.inr (by linarith))
        · rw [hPsiSing z (hSingSupp ha₂), hwu₂]; exact hSingZero (Or.inr (by linarith))
        · rw [hPsiPair z ha₀ hb₀ (hPairSupp ht_K ha₀_t hb₀_t ha₀ hb₀), hwm₀]
          exact hPairZero (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₁ hb₀ (hPairSupp ht_K ha₁_t hb₀_t ha₁ hb₀)]
          exact hPairPos hd₁ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₂ hb₀ (hPairSupp ht_K ha₂_t hb₀_t ha₂ hb₀)]
          exact hPairPos hd₂ (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      · 
        obtain ⟨hZ, hW0⟩ := hIotaTet4 (huSmP ha₀ ha₀_t ha₀) (huSmP ha₀ ha₁_t ha₁) (huSmP ha₀ ha₂_t ha₂)
          hm01 hm02 hm12 hw_tV
        have hwu₁ : w u₁ = 0 := hW0 u₁ hu01.symm (huSmP ha₁ ha₀_t ha₀) (huSmP ha₁ ha₁_t ha₁) (huSmP ha₁ ha₂_t ha₂)
        have hwu₂ : w u₂ = 0 := hW0 u₂ hu02.symm (huSmP ha₂ ha₀_t ha₀) (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
        have hza₀ : z a₀ = w u₀ + w m₀ / 2 := by
          dsimp [z]; rw [hZ a₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne01, hne02, hab₀]; ring
        have hza₁ : z a₁ = w m₁ / 2 := by
          dsimp [z]; rw [hZ a₁, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne01.symm, hne12, hab₁]; ring
        have hza₂ : z a₂ = w m₂ / 2 := by
          dsimp [z]; rw [hZ a₂, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hne02.symm, hne12.symm, hab₂]; ring
        have hzb₀ : z b₀ = (w m₀ + w m₁ + w m₂) / 2 := by
          dsimp [z]; rw [hZ b₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₂_t hb₀_t ha₂ hb₀]
          simp [hab₀.symm]; ring
        rcases hLoc6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPsiSing z (hSingSupp ha₀)]; exact hSingPos hc₀ (by linarith) (by linarith) (Or.inr (by linarith))
        · rw [hPsiSing z (hSingSupp ha₁), hwu₁]; exact hSingZero (Or.inr (by linarith))
        · rw [hPsiSing z (hSingSupp ha₂), hwu₂]; exact hSingZero (Or.inr (by linarith))
        · rw [hPsiPair z ha₀ hb₀ (hPairSupp ht_K ha₀_t hb₀_t ha₀ hb₀)]
          exact hPairPos hd₀ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₁ hb₀ (hPairSupp ht_K ha₁_t hb₀_t ha₁ hb₀)]
          exact hPairPos hd₁ (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiPair z ha₂ hb₀ (hPairSupp ht_K ha₂_t hb₀_t ha₂ hb₀)]
          exact hPairPos hd₂ (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
    · 
      next a₀ a₁ b₀ b₁ hLA hLB =>
      rw [hLA] at hSortLA; rw [hLB] at hSortLB
      have ha01 := hPair2 hSortLA; have hb01 := hPair2 hSortLB
      obtain ⟨⟨ha₀_t, ha₀⟩, ⟨ha₁_t, ha₁⟩⟩ := hLA2 hLA
      obtain ⟨⟨hb₀_t, hb₀⟩, ⟨hb₁_t, hb₁⟩⟩ := hLB2 hLB
      let u₀ := mk {a₀}; let u₁ := mk {a₁}
      let m₀₀ := mk {a₀, b₀}; let m₀₁ := mk {a₀, b₁}
      let m₁₀ := mk {a₁, b₀}; let m₁₁ := mk {a₁, b₁}
      have hu01 : u₀ ≠ u₁ := fun h => (ne_of_lt ha01) (hSingInj ha₀ ha₁ h)
      have hm00_01 : m₀₀ ≠ m₀₁ := fun h => (ne_of_lt hb01)
        (hPairInj ht_K ha₀_t hb₀_t ha₀ hb₀ ha₀_t hb₁_t ha₀ hb₁ h).2
      have hm00_10 : m₀₀ ≠ m₁₀ := fun h => (ne_of_lt ha01)
        (hPairInj ht_K ha₀_t hb₀_t ha₀ hb₀ ha₁_t hb₀_t ha₁ hb₀ h).1
      have hm00_11 : m₀₀ ≠ m₁₁ := fun h => (ne_of_lt ha01)
        (hPairInj ht_K ha₀_t hb₀_t ha₀ hb₀ ha₁_t hb₁_t ha₁ hb₁ h).1
      have hm01_10 : m₀₁ ≠ m₁₀ := fun h => (ne_of_lt ha01)
        (hPairInj ht_K ha₀_t hb₁_t ha₀ hb₁ ha₁_t hb₀_t ha₁ hb₀ h).1
      have hm01_11 : m₀₁ ≠ m₁₁ := fun h => (ne_of_lt ha01)
        (hPairInj ht_K ha₀_t hb₁_t ha₀ hb₁ ha₁_t hb₁_t ha₁ hb₁ h).1
      have hm10_11 : m₁₀ ≠ m₁₁ := fun h => (ne_of_lt hb01)
        (hPairInj ht_K ha₁_t hb₀_t ha₁ hb₀ ha₁_t hb₁_t ha₁ hb₁ h).2
      have huSmP : ∀ {a x y : Fin K'.n}, a ∈ X₀ →
          x ∈ tetFinset t_K → y ∈ tetFinset t_K → x ∈ X₀ → y ∉ X₀ →
          mk {a} ≠ mk {x, y} :=
        fun ha hx_t hy_t hx hy => hSingNePair ht_K ha hx_t hy_t hx hy
      have hneA := ne_of_lt ha01; have hneB := ne_of_lt hb01
      have ha0b0 : a₀ ≠ b₀ := fun h => hb₀ (h ▸ ha₀)
      have ha0b1 : a₀ ≠ b₁ := fun h => hb₁ (h ▸ ha₀)
      have ha1b0 : a₁ ≠ b₀ := fun h => hb₀ (h ▸ ha₁)
      have ha1b1 : a₁ ≠ b₁ := fun h => hb₁ (h ▸ ha₁)
      obtain ⟨_, htX₀, htX₁⟩ := hTail2 ha01 z
      obtain ⟨htYall, htY₀, htY₁⟩ := hTail2 hb01 z
      have hsXgt₀ : sX_gt z a₀ = z a₁ := by rw [hSX_red a₀, hLA, htX₀]
      have hsXgt₁ : sX_gt z a₁ = 0 := by rw [hSX_red a₁, hLA, htX₁]
      have hsXge₀ : sX_ge z a₀ = z a₀ + z a₁ := by rw [hSX_split z ha₀, hsXgt₀]
      have hsXge₁ : sX_ge z a₁ = z a₁ := by rw [hSX_split z ha₁, hsXgt₁, add_zero]
      have hsYall : sY_all z = z b₀ + z b₁ := by rw [hSYall_red, hLB, htYall]
      have hsYgt₀ : sY_gt z b₀ = z b₁ := by rw [hSY_red b₀, hLB, htY₀]
      have hsYgt₁ : sY_gt z b₁ = 0 := by rw [hSY_red b₁, hLB, htY₁]
      have hsYge₀ : sY_ge z b₀ = z b₀ + z b₁ := by rw [hSY_split z hb₀, hsYgt₀]
      have hsYge₁ : sY_ge z b₁ = z b₁ := by rw [hSY_split z hb₁, hsYgt₁, add_zero]
      have hc₀ := hw_tV.1 u₀; have hc₁ := hw_tV.1 u₁
      have hd₀₀ := hw_tV.1 m₀₀; have hd₀₁ := hw_tV.1 m₀₁
      have hd₁₀ := hw_tV.1 m₁₀; have hd₁₁ := hw_tV.1 m₁₁
      have hLoc6 : u = u₀ ∨ u = u₁ ∨ u = m₀₀ ∨ u = m₀₁ ∨ u = m₁₀ ∨ u = m₁₁ := by
        rcases hLocalVert hu_sub with ⟨a, ha_mem, rfl⟩ | ⟨a, ha_mem, b, hb_mem, rfl⟩
        · rw [hLA] at ha_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
          rcases ha_mem with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rw [hLA] at ha_mem; rw [hLB] at hb_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_raw
      rcases hq_raw with rfl | rfl | rfl
      · 
        obtain ⟨hZ, hW0⟩ := hIotaTet4 (huSmP ha₀ ha₀_t hb₀_t ha₀ hb₀)
          (huSmP ha₀ ha₀_t hb₁_t ha₀ hb₁) (huSmP ha₀ ha₁_t hb₁_t ha₁ hb₁)
          hm00_01 hm00_11 hm01_11 hw_tV
        have hwu₁ : w u₁ = 0 := hW0 u₁ hu01.symm (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀)
          (huSmP ha₁ ha₀_t hb₁_t ha₀ hb₁) (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
        have hwm₁₀ : w m₁₀ = 0 := hW0 m₁₀ (huSmP ha₀ ha₁_t hb₀_t ha₁ hb₀).symm
          hm00_10.symm hm01_10.symm hm10_11
        have hza₀ : z a₀ = w u₀ + (w m₀₀ + w m₀₁) / 2 := by
          dsimp [z]; rw [hZ a₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [hneA, ha0b1]; ring
        have hza₁ : z a₁ = w m₁₁ / 2 := by
          dsimp [z]; rw [hZ a₁, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [hneA.symm, ha1b0, ha1b1]; ring
        have hzb₀ : z b₀ = w m₀₀ / 2 := by
          dsimp [z]; rw [hZ b₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [ha0b0.symm, ha1b0.symm, hneB]; ring
        have hzb₁ : z b₁ = (w m₀₁ + w m₁₁) / 2 := by
          dsimp [z]; rw [hZ b₁, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₀_t hb₁_t ha₀ hb₁, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [ha0b1.symm, hneB.symm]; ring
        rcases hLoc6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPsiSing z (hSingSupp ha₀)]; exact hSingPos hc₀ (by linarith) (by linarith) (Or.inr (by linarith))
        · rw [hPsiSing z (hSingSupp ha₁), hwu₁]; exact hSingZero (Or.inr (by linarith))
        · rw [hPsiPair z ha₀ hb₀ (hPairSupp ht_K ha₀_t hb₀_t ha₀ hb₀)]
          exact hPairPos hd₀₀ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inr (by linarith))))
        · rw [hPsiPair z ha₀ hb₁ (hPairSupp ht_K ha₀_t hb₁_t ha₀ hb₁)]
          exact hPairPos hd₀₁ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₁ hb₀ (hPairSupp ht_K ha₁_t hb₀_t ha₁ hb₀), hwm₁₀]
          exact hPairZero (Or.inr (Or.inl (by linarith)))
        · rw [hPsiPair z ha₁ hb₁ (hPairSupp ht_K ha₁_t hb₁_t ha₁ hb₁)]
          exact hPairPos hd₁₁ (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      · 
        obtain ⟨hZ, hW0⟩ := hIotaTet4 (huSmP ha₀ ha₀_t hb₀_t ha₀ hb₀)
          (huSmP ha₀ ha₁_t hb₀_t ha₁ hb₀) (huSmP ha₀ ha₁_t hb₁_t ha₁ hb₁)
          hm00_10 hm00_11 hm10_11 hw_tV
        have hwu₁ : w u₁ = 0 := hW0 u₁ hu01.symm (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀)
          (huSmP ha₁ ha₁_t hb₀_t ha₁ hb₀) (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
        have hwm₀₁ : w m₀₁ = 0 := hW0 m₀₁ (huSmP ha₀ ha₀_t hb₁_t ha₀ hb₁).symm
          hm00_01.symm hm01_10 hm01_11
        have hza₀ : z a₀ = w u₀ + w m₀₀ / 2 := by
          dsimp [z]; rw [hZ a₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [hneA, ha0b0, ha0b1]; ring
        have hza₁ : z a₁ = (w m₁₀ + w m₁₁) / 2 := by
          dsimp [z]; rw [hZ a₁, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [hneA.symm, ha1b0]; ring
        have hzb₀ : z b₀ = (w m₀₀ + w m₁₀) / 2 := by
          dsimp [z]; rw [hZ b₀, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [ha0b0.symm, ha1b0.symm, hneB]; ring
        have hzb₁ : z b₁ = w m₁₁ / 2 := by
          dsimp [z]; rw [hZ b₁, hCSing ha₀, hCPair ht_K ha₀_t hb₀_t ha₀ hb₀,
            hCPair ht_K ha₁_t hb₀_t ha₁ hb₀, hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [ha0b1.symm, ha1b1.symm, hneB.symm]; ring
        rcases hLoc6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPsiSing z (hSingSupp ha₀)]; exact hSingPos hc₀ (by linarith) (by linarith) (Or.inr (by linarith))
        · rw [hPsiSing z (hSingSupp ha₁), hwu₁]; exact hSingZero (Or.inr (by linarith))
        · rw [hPsiPair z ha₀ hb₀ (hPairSupp ht_K ha₀_t hb₀_t ha₀ hb₀)]
          exact hPairPos hd₀₀ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₀ hb₁ (hPairSupp ht_K ha₀_t hb₁_t ha₀ hb₁), hwm₀₁]
          exact hPairZero (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₁ hb₀ (hPairSupp ht_K ha₁_t hb₀_t ha₁ hb₀)]
          exact hPairPos hd₁₀ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inl (by linarith)))
        · rw [hPsiPair z ha₁ hb₁ (hPairSupp ht_K ha₁_t hb₁_t ha₁ hb₁)]
          exact hPairPos hd₁₁ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inl (by linarith))))
      · 
        obtain ⟨hZ, hW0⟩ := hIotaTet4 hu01 (huSmP ha₀ ha₁_t hb₀_t ha₁ hb₀)
          (huSmP ha₀ ha₁_t hb₁_t ha₁ hb₁) (huSmP ha₁ ha₁_t hb₀_t ha₁ hb₀)
          (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁) hm10_11 hw_tV
        have hwm₀₀ : w m₀₀ = 0 := hW0 m₀₀ (huSmP ha₀ ha₀_t hb₀_t ha₀ hb₀).symm
          (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀).symm hm00_10 hm00_11
        have hwm₀₁ : w m₀₁ = 0 := hW0 m₀₁ (huSmP ha₀ ha₀_t hb₁_t ha₀ hb₁).symm
          (huSmP ha₁ ha₀_t hb₁_t ha₀ hb₁).symm hm01_10 hm01_11
        have hza₀ : z a₀ = w u₀ := by
          dsimp [z]; rw [hZ a₀, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [hneA, ha0b0, ha0b1]
        have hza₁ : z a₁ = w u₁ + (w m₁₀ + w m₁₁) / 2 := by
          dsimp [z]; rw [hZ a₁, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [hneA.symm]; ring
        have hzb₀ : z b₀ = w m₁₀ / 2 := by
          dsimp [z]; rw [hZ b₀, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [ha0b0.symm, ha1b0.symm, hneB]; ring
        have hzb₁ : z b₁ = w m₁₁ / 2 := by
          dsimp [z]; rw [hZ b₁, hCSing ha₀, hCSing ha₁, hCPair ht_K ha₁_t hb₀_t ha₁ hb₀,
            hCPair ht_K ha₁_t hb₁_t ha₁ hb₁]
          simp [ha0b1.symm, ha1b1.symm, hneB.symm]; ring
        rcases hLoc6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPsiSing z (hSingSupp ha₀)]; exact hSingPos hc₀ (by linarith) (by linarith) (Or.inl (by linarith))
        · rw [hPsiSing z (hSingSupp ha₁)]; exact hSingPos hc₁ (by linarith) (by linarith) (Or.inr (by linarith))
        · rw [hPsiPair z ha₀ hb₀ (hPairSupp ht_K ha₀_t hb₀_t ha₀ hb₀), hwm₀₀]
          exact hPairZero (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₀ hb₁ (hPairSupp ht_K ha₀_t hb₁_t ha₀ hb₁), hwm₀₁]
          exact hPairZero (Or.inr (Or.inr (Or.inl (by linarith))))
        · rw [hPsiPair z ha₁ hb₀ (hPairSupp ht_K ha₁_t hb₀_t ha₁ hb₀)]
          exact hPairPos hd₁₀ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inr (by linarith))))
        · rw [hPsiPair z ha₁ hb₁ (hPairSupp ht_K ha₁_t hb₁_t ha₁ hb₁)]
          exact hPairPos hd₁₁ (by linarith) (by linarith) (by linarith) (by linarith)
            (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact False.elim (List.not_mem_nil hq_raw)
  
  let mkBary3 : Fin V.n → Fin V.n → Fin V.n → ℝ → ℝ → ℝ → (Fin V.n → ℝ) :=
    fun u₀ u₁ u₂ c₀ c₁ c₂ u =>
      (if u = u₀ then c₀ else 0) + (if u = u₁ then c₁ else 0) + (if u = u₂ then c₂ else 0)
  have hMkBary3Props : ∀ {u₀ u₁ u₂ : Fin V.n} {c₀ c₁ c₂ : ℝ},
      u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      ({u₀, u₁, u₂} : Finset (Fin V.n)).card = 3 ∧
      mkBary3 u₀ u₁ u₂ c₀ c₁ c₂ ∈ simplexCarrier V.n {u₀, u₁, u₂} ∧
      ∀ i : Fin K'.n,
        ι₂ (mkBary3 u₀ u₁ u₂ c₀ c₁ c₂) i =
          c₀ * cCoeff u₀ i + c₁ * cCoeff u₁ i + c₂ * cCoeff u₂ i := by
    intro u₀ u₁ u₂ c₀ c₁ c₂ h01 h02 h12 hc₀ hc₁ hc₂ hsum
    have hcard : ({u₀, u₁, u₂} : Finset (Fin V.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hSimp : mkBary3 u₀ u₁ u₂ c₀ c₁ c₂ ∈ simplexCarrier V.n {u₀, u₁, u₂} := by
      refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
      · dsimp only [mkBary3]
        exact add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
          (by split_ifs <;> linarith)
      · dsimp only [mkBary3]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ u₀, Finset.sum_ite_eq' Finset.univ u₁,
            Finset.sum_ite_eq' Finset.univ u₂]
        simp [hsum]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        dsimp only [mkBary3]; simp [hu.1, hu.2.1, hu.2.2]
    refine ⟨hcard, hSimp, fun i => ?_⟩
    rw [hIotaApply _ i]
    change ∑ u : Fin V.n, mkBary3 u₀ u₁ u₂ c₀ c₁ c₂ u * cCoeff u i = _
    rw [← Finset.sum_subset (Finset.subset_univ ({u₀, u₁, u₂} : Finset (Fin V.n)))]
    · rw [Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      dsimp only [mkBary3]
      simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
      ring
    · intro u _ hu; rw [hSimp.2.2 u hu, zero_mul]
  have hTriSums : ∀ {v₀ v₁ v₂ : Fin K'.n} {z : Fin K'.n → ℝ},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      z ∈ simplexCarrier K'.n {v₀, v₁, v₂} →
      z v₀ + z v₁ + z v₂ = 1 ∧
      ∑ a ∈ X₀, z a =
        (if v₀ ∈ X₀ then z v₀ else 0) +
        (if v₁ ∈ X₀ then z v₁ else 0) +
        (if v₂ ∈ X₀ then z v₂ else 0) := by
    intro v₀ v₁ v₂ z h01 h02 h12 ⟨_, hz_sum, hz_out⟩
    refine ⟨?_, ?_⟩
    · rw [← hz_sum]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ ({v₀, v₁, v₂} : Finset (Fin K'.n)))
        (fun i _ hi => hz_out i hi)]
      rw [Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton, add_assoc]
    · have hUnivX : Finset.univ.filter (fun i : Fin K'.n => i ∈ X₀) = X₀ := by ext i; simp
      rw [← hUnivX, Finset.sum_filter,
          ← Finset.sum_subset (Finset.subset_univ ({v₀, v₁, v₂} : Finset (Fin K'.n)))]
      · rw [Finset.sum_insert (by simp [h01, h02]),
            Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ring
      · intro i _ hi; simp [hz_out i hi]
  have hTpl30 : ∀ {z : Fin K'.n → ℝ} {α₀ α₁ α₂ : Fin K'.n},
      α₀ ∈ X₀ → α₁ ∈ X₀ → α₂ ∈ X₀ →
      α₀ ≠ α₁ → α₀ ≠ α₂ → α₁ ≠ α₂ →
      z ∈ simplexCarrier K'.n {α₀, α₁, α₂} →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₁}, mk {α₂}}
      fb.card = 3 ∧ fb.biUnion vSupp = {α₀, α₁, α₂} ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro z α₀ α₁ α₂ hα₀ hα₁ hα₂ h01 h02 h12 hz
    obtain ⟨hz1, _⟩ := hTriSums h01 h02 h12 hz
    have hu01 : mk {α₀} ≠ mk {α₁} := fun h => h01 (hSingInj hα₀ hα₁ h)
    have hu02 : mk {α₀} ≠ mk {α₂} := fun h => h02 (hSingInj hα₀ hα₂ h)
    have hu12 : mk {α₁} ≠ mk {α₂} := fun h => h12 (hSingInj hα₁ hα₂ h)
    obtain ⟨hcard, hSimp, hIota⟩ := hMkBary3Props hu01 hu02 hu12
      (hz.1 α₀) (hz.1 α₁) (hz.1 α₂) hz1
    refine ⟨hcard, ?_, mkBary3 (mk {α₀}) (mk {α₁}) (mk {α₂}) (z α₀) (z α₁) (z α₂), hSimp, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hSingSupp hα₀, hSingSupp hα₁, hSingSupp hα₂]
    · funext i
      rw [hIota i, hCSing hα₀, hCSing hα₁, hCSing hα₂]
      by_cases hi₀ : i = α₀
      · subst hi₀; simp [h01, h02]
      · by_cases hi₁ : i = α₁
        · subst hi₁; simp [h01.symm, h12]
        · by_cases hi₂ : i = α₂
          · subst hi₂; simp [h02.symm, h12.symm]
          · simp [hi₀, hi₁, hi₂, hz.2.2 i (by simp [hi₀, hi₁, hi₂])]
  have hTpl12 : ∀ {t_F : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t_F ∈ K'.tets → ∀ {z : Fin K'.n → ℝ} {α₀ β₀ β₁ : Fin K'.n},
      α₀ ∈ tetFinset t_F → β₀ ∈ tetFinset t_F → β₁ ∈ tetFinset t_F →
      α₀ ∈ X₀ → β₀ ∉ X₀ → β₁ ∉ X₀ → β₀ ≠ β₁ →
      z ∈ simplexCarrier K'.n {α₀, β₀, β₁} →
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, z a →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₀, β₀}, mk {α₀, β₁}}
      fb.card = 3 ∧ fb.biUnion vSupp = {α₀, β₀, β₁} ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro t_F ht_F z α₀ β₀ β₁ hα₀_t hβ₀_t hβ₁_t hα₀ hβ₀ hβ₁ hβ01 hz hHalf
    have hαβ₀ : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
    have hαβ₁ : α₀ ≠ β₁ := fun h => hβ₁ (h ▸ hα₀)
    obtain ⟨hz1, hzX⟩ := hTriSums hαβ₀ hαβ₁ hβ01 hz
    simp only [hα₀, hβ₀, hβ₁, ↓reduceIte, add_zero] at hzX
    have hu01 : mk {α₀} ≠ mk {α₀, β₀} := hSingNePair ht_F hα₀ hα₀_t hβ₀_t hα₀ hβ₀
    have hu02 : mk {α₀} ≠ mk {α₀, β₁} := hSingNePair ht_F hα₀ hα₀_t hβ₁_t hα₀ hβ₁
    have hu12 : mk {α₀, β₀} ≠ mk {α₀, β₁} := fun h =>
      hβ01 (hPairInj ht_F hα₀_t hβ₀_t hα₀ hβ₀ hα₀_t hβ₁_t hα₀ hβ₁ h).2
    have hc₀ : 0 ≤ z α₀ - z β₀ - z β₁ := by linarith
    have hc₁ : 0 ≤ 2 * z β₀ := by linarith [hz.1 β₀]
    have hc₂ : 0 ≤ 2 * z β₁ := by linarith [hz.1 β₁]
    have hcsum : (z α₀ - z β₀ - z β₁) + 2 * z β₀ + 2 * z β₁ = 1 := by linarith
    obtain ⟨hcard, hSimp, hIota⟩ := hMkBary3Props hu01 hu02 hu12 hc₀ hc₁ hc₂ hcsum
    refine ⟨hcard, ?_, mkBary3 (mk {α₀}) (mk {α₀, β₀}) (mk {α₀, β₁})
      (z α₀ - z β₀ - z β₁) (2 * z β₀) (2 * z β₁), hSimp, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hSingSupp hα₀,
        hPairSupp ht_F hα₀_t hβ₀_t hα₀ hβ₀, hPairSupp ht_F hα₀_t hβ₁_t hα₀ hβ₁]
      tauto
    · funext i
      rw [hIota i, hCSing hα₀, hCPair ht_F hα₀_t hβ₀_t hα₀ hβ₀, hCPair ht_F hα₀_t hβ₁_t hα₀ hβ₁]
      by_cases hi₀ : i = α₀
      · subst hi₀; simp; ring
      · by_cases hi₁ : i = β₀
        · subst hi₁; simp [hαβ₀.symm, hβ01]; ring
        · by_cases hi₂ : i = β₁
          · subst hi₂; simp [hαβ₁.symm, hβ01.symm]; ring
          · simp [hi₀, hi₁, hi₂, hz.2.2 i (by simp [hi₀, hi₁, hi₂])]
  have hTpl21_hi : ∀ {t_F : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t_F ∈ K'.tets → ∀ {z : Fin K'.n → ℝ} {α₀ α₁ β₀ : Fin K'.n},
      α₁ ∈ tetFinset t_F → β₀ ∈ tetFinset t_F →
      α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ → α₀ ≠ α₁ →
      z ∈ simplexCarrier K'.n {α₀, α₁, β₀} →
      z β₀ ≤ z α₁ →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₁}, mk {α₁, β₀}}
      fb.card = 3 ∧ fb.biUnion vSupp = {α₀, α₁, β₀} ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro t_F ht_F z α₀ α₁ β₀ hα₁_t hβ₀_t hα₀ hα₁ hβ₀ hα01 hz hle
    have hα0β : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
    have hα1β : α₁ ≠ β₀ := fun h => hβ₀ (h ▸ hα₁)
    obtain ⟨hz1, _⟩ := hTriSums hα01 hα0β hα1β hz
    have hu01 : mk {α₀} ≠ mk {α₁} := fun h => hα01 (hSingInj hα₀ hα₁ h)
    have hu02 : mk {α₀} ≠ mk {α₁, β₀} := hSingNePair ht_F hα₀ hα₁_t hβ₀_t hα₁ hβ₀
    have hu12 : mk {α₁} ≠ mk {α₁, β₀} := hSingNePair ht_F hα₁ hα₁_t hβ₀_t hα₁ hβ₀
    have hc₀ : 0 ≤ z α₀ := hz.1 α₀
    have hc₁ : 0 ≤ z α₁ - z β₀ := by linarith
    have hc₂ : 0 ≤ 2 * z β₀ := by linarith [hz.1 β₀]
    have hcsum : z α₀ + (z α₁ - z β₀) + 2 * z β₀ = 1 := by linarith
    obtain ⟨hcard, hSimp, hIota⟩ := hMkBary3Props hu01 hu02 hu12 hc₀ hc₁ hc₂ hcsum
    refine ⟨hcard, ?_, mkBary3 (mk {α₀}) (mk {α₁}) (mk {α₁, β₀})
      (z α₀) (z α₁ - z β₀) (2 * z β₀), hSimp, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hSingSupp hα₀, hSingSupp hα₁,
        hPairSupp ht_F hα₁_t hβ₀_t hα₁ hβ₀]
      tauto
    · funext i
      rw [hIota i, hCSing hα₀, hCSing hα₁, hCPair ht_F hα₁_t hβ₀_t hα₁ hβ₀]
      by_cases hi₀ : i = α₀
      · subst hi₀; simp [hα01, hα0β]
      · by_cases hi₁ : i = α₁
        · subst hi₁; simp [hα01.symm]; ring
        · by_cases hi₂ : i = β₀
          · subst hi₂; simp [hα0β.symm, hα1β.symm]; ring
          · simp [hi₀, hi₁, hi₂, hz.2.2 i (by simp [hi₀, hi₁, hi₂])]
  have hTpl21_lo : ∀ {t_F : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t_F ∈ K'.tets → ∀ {z : Fin K'.n → ℝ} {α₀ α₁ β₀ : Fin K'.n},
      α₀ ∈ tetFinset t_F → α₁ ∈ tetFinset t_F → β₀ ∈ tetFinset t_F →
      α₀ ∈ X₀ → α₁ ∈ X₀ → β₀ ∉ X₀ → α₀ ≠ α₁ →
      z ∈ simplexCarrier K'.n {α₀, α₁, β₀} →
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, z a →
      z α₁ ≤ z β₀ →
      let fb : Finset (Fin V.n) := {mk {α₀}, mk {α₀, β₀}, mk {α₁, β₀}}
      fb.card = 3 ∧ fb.biUnion vSupp = {α₀, α₁, β₀} ∧
      ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro t_F ht_F z α₀ α₁ β₀ hα₀_t hα₁_t hβ₀_t hα₀ hα₁ hβ₀ hα01 hz hHalf hle
    have hα0β : α₀ ≠ β₀ := fun h => hβ₀ (h ▸ hα₀)
    have hα1β : α₁ ≠ β₀ := fun h => hβ₀ (h ▸ hα₁)
    obtain ⟨hz1, hzX⟩ := hTriSums hα01 hα0β hα1β hz
    simp only [hα₀, hα₁, hβ₀, ↓reduceIte, add_zero] at hzX
    have hu01 : mk {α₀} ≠ mk {α₀, β₀} := hSingNePair ht_F hα₀ hα₀_t hβ₀_t hα₀ hβ₀
    have hu02 : mk {α₀} ≠ mk {α₁, β₀} := hSingNePair ht_F hα₀ hα₁_t hβ₀_t hα₁ hβ₀
    have hu12 : mk {α₀, β₀} ≠ mk {α₁, β₀} := fun h =>
      hα01 (hPairInj ht_F hα₀_t hβ₀_t hα₀ hβ₀ hα₁_t hβ₀_t hα₁ hβ₀ h).1
    have hc₀ : 0 ≤ z α₀ + z α₁ - z β₀ := by linarith
    have hc₁ : 0 ≤ 2 * (z β₀ - z α₁) := by linarith
    have hc₂ : 0 ≤ 2 * z α₁ := by linarith [hz.1 α₁]
    have hcsum : (z α₀ + z α₁ - z β₀) + 2 * (z β₀ - z α₁) + 2 * z α₁ = 1 := by linarith
    obtain ⟨hcard, hSimp, hIota⟩ := hMkBary3Props hu01 hu02 hu12 hc₀ hc₁ hc₂ hcsum
    refine ⟨hcard, ?_, mkBary3 (mk {α₀}) (mk {α₀, β₀}) (mk {α₁, β₀})
      (z α₀ + z α₁ - z β₀) (2 * (z β₀ - z α₁)) (2 * z α₁), hSimp, ?_⟩
    · ext i
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, hSingSupp hα₀,
        hPairSupp ht_F hα₀_t hβ₀_t hα₀ hβ₀, hPairSupp ht_F hα₁_t hβ₀_t hα₁ hβ₀]
      tauto
    · funext i
      rw [hIota i, hCSing hα₀, hCPair ht_F hα₀_t hβ₀_t hα₀ hβ₀, hCPair ht_F hα₁_t hβ₀_t hα₁ hβ₀]
      by_cases hi₀ : i = α₀
      · subst hi₀; simp [hα01, hα0β]; ring
      · by_cases hi₁ : i = α₁
        · subst hi₁; simp [hα01.symm, hα1β]; ring
        · by_cases hi₂ : i = β₀
          · subst hi₂; simp [hα0β.symm]; ring
          · simp [hi₀, hi₁, hi₂, hz.2.2 i (by simp [hi₀, hi₁, hi₂])]
  have hBdryLift : ∀ (F : Finset (Fin K'.n)) (z : Fin K'.n → ℝ),
      K'.isBdryFace F →
      z ∈ simplexCarrier K'.n F →
      (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, z a →
      ∃ fb : Finset (Fin V.n),
        V.isBdryFace fb ∧ fb.biUnion vSupp = F ∧ ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z := by
    intro F z ⟨hF_card, hF_len⟩ hz hHalf
    obtain ⟨t_F, hFilterTF⟩ := List.length_eq_one_iff.mp hF_len
    have htF_mem_flt : t_F ∈ K'.tets.filter (fun t => decide (F ⊆ tetFinset t)) :=
      hFilterTF ▸ List.mem_singleton.mpr rfl
    obtain ⟨ht_F, hF_sub_b⟩ := List.mem_filter.mp htF_mem_flt
    have hF_sub : F ⊆ tetFinset t_F := of_decide_eq_true hF_sub_b
    have hRedLen : ∀ {fb : Finset (Fin V.n)},
        fb.biUnion vSupp = F →
        (V.tets.filter (fun t => decide (fb ⊆ tetFinset t))).length =
          ((zhTruncTetEmit m K' f' t_F).filter (fun t => decide (fb ⊆ tetFinset t))).length := by
      intro fb hSupp_fb
      change ((K'.tets.flatMap (zhTruncTetEmit m K' f')).filter _).length = _
      rw [hFlatMapFilterUnique K'.tets (zhTruncTetEmit m K' f')
        (fun t => decide (F ⊆ tetFinset t)) (fun t => decide (fb ⊆ tetFinset t)) t_F hFilterTF]
      intro t ht t_V ht_V hq
      have hsub : fb ⊆ tetFinset t_V := of_decide_eq_true hq
      refine decide_eq_true ?_
      intro x hx
      rw [← hSupp_fb, Finset.mem_biUnion] at hx
      obtain ⟨u, hu, hxu⟩ := hx
      exact hEmitSupp ht ht_V (Finset.mem_biUnion.mpr ⟨u, hsub hu, hxu⟩)
    have hMapOrientLen : ∀ (raw : List (Fin V.n × Fin V.n × Fin V.n × Fin V.n))
        (fb : Finset (Fin V.n)),
        ((raw.map (zhTruncOrientByTet m K' f' t_F)).filter
          (fun t => decide (fb ⊆ tetFinset t))).length =
        (raw.filter (fun q => decide (fb ⊆ tetFinset q))).length := by
      intro raw fb
      rw [List.filter_map, List.length_map]
      congr 2; funext q; simp [Function.comp, htet_orient]
    have hFinish : ∀ {raw : List (Fin V.n × Fin V.n × Fin V.n × Fin V.n)}
        {fb : Finset (Fin V.n)},
        zhTruncTetEmit m K' f' t_F = raw.map (zhTruncOrientByTet m K' f' t_F) →
        (fb.card = 3 ∧ fb.biUnion vSupp = F ∧ ∃ w₀ ∈ simplexCarrier V.n fb, ι₂ w₀ = z) →
        (raw.filter (fun q => decide (fb ⊆ tetFinset q))).length = 1 →
        ∃ fb' : Finset (Fin V.n),
          V.isBdryFace fb' ∧ fb'.biUnion vSupp = F ∧ ∃ w₀ ∈ simplexCarrier V.n fb', ι₂ w₀ = z := by
      intro raw fb hEmit ⟨hcard, hsupp, hex⟩ hraw1
      refine ⟨fb, ⟨hcard, ?_⟩, hsupp, hex⟩
      rw [hRedLen hsupp, hEmit, hMapOrientLen, hraw1]
    have hNodupLA : (mkLA t_F).Nodup := (List.nodup_finRange K'.n).filter _
    have hNodupLB : (mkLB t_F).Nodup := (List.nodup_finRange K'.n).filter _
    have hSortLA : List.Pairwise (· < ·) (mkLA t_F) :=
      (List.sortedLT_finRange K'.n).pairwise.filter _
    have hSortLB : List.Pairwise (· < ·) (mkLB t_F) :=
      (List.sortedLT_finRange K'.n).pairwise.filter _
    have hToFinLA : (mkLA t_F).toFinset = tetFinset t_F ∩ X₀ := by
      ext x; simp [hMemLA]
    have hToFinLB : (mkLB t_F).toFinset = tetFinset t_F \ X₀ := by
      ext x; simp [hMemLB]
    have hLenSum : (mkLA t_F).length + (mkLB t_F).length = 4 := by
      rw [← List.toFinset_card_of_nodup hNodupLA, ← List.toFinset_card_of_nodup hNodupLB,
          hToFinLA, hToFinLB, Finset.card_inter_add_card_sdiff, hCard4 t_F ht_F]
    have hTetUnion : tetFinset t_F = (mkLA t_F).toFinset ∪ (mkLB t_F).toFinset := by
      ext x; simp only [hToFinLA, hToFinLB, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ X₀ <;> tauto
    have hEmitEq := hEmitUnfold t_F
    rcases hLA : mkLA t_F with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, tlA⟩⟩⟩⟩⟩
    · 
      exfalso
      have hz0 : ∑ a ∈ X₀, z a = 0 := by
        refine Finset.sum_eq_zero fun a ha => hz.2.2 a fun haF => ?_
        have haLA : a ∈ mkLA t_F := hMemLA.mpr ⟨hF_sub haF, ha⟩
        rw [hLA] at haLA; exact List.not_mem_nil haLA
      linarith
    · 
      rw [hLA] at hLenSum hTetUnion hEmitEq
      rcases hLB : mkLB t_F with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlB⟩⟩⟩⟩
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      · rw [hLB] at hSortLB hTetUnion hEmitEq
        obtain ⟨hb01, hb12, hb02⟩ := hPair3 hSortLB
        obtain ⟨ha₀_t, ha₀⟩ := hLA1 hLA
        obtain ⟨⟨hb₀_t, hb₀⟩, ⟨hb₁_t, hb₁⟩, ⟨hb₂_t, hb₂⟩⟩ := hLB3 hLB
        have hab₀ : a₀ ≠ b₀ := fun h => hb₀ (h ▸ ha₀)
        have hab₁ : a₀ ≠ b₁ := fun h => hb₁ (h ▸ ha₀)
        have hab₂ : a₀ ≠ b₂ := fun h => hb₂ (h ▸ ha₀)
        have hF_sub4 : F ⊆ {a₀, b₀, b₁, b₂} := by
          intro y hy; have hy' := hF_sub hy; rw [hTetUnion] at hy'
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, or_false] at hy' ⊢
          tauto
        rcases hFourSub3 hab₀ hab₁ hab₂ (ne_of_lt hb01) (ne_of_lt hb02) (ne_of_lt hb12)
          hF_sub4 hF_card with rfl | rfl | rfl | rfl
        · exfalso
          obtain ⟨_, hzX⟩ := hTriSums (ne_of_lt hb01) (ne_of_lt hb02) (ne_of_lt hb12) hz
          rw [if_neg hb₀, if_neg hb₁, if_neg hb₂] at hzX
          linarith
        · exact hFinish hEmitEq
            (hTpl12 ht_F ha₀_t hb₁_t hb₂_t ha₀ hb₁ hb₂ (ne_of_lt hb12) hz hHalf)
            (hFlt1 (hSubTet4_023 _ _ _ _))
        · exact hFinish hEmitEq
            (hTpl12 ht_F ha₀_t hb₀_t hb₂_t ha₀ hb₀ hb₂ (ne_of_lt hb02) hz hHalf)
            (hFlt1 (hSubTet4_013 _ _ _ _))
        · exact hFinish hEmitEq
            (hTpl12 ht_F ha₀_t hb₀_t hb₁_t ha₀ hb₀ hb₁ (ne_of_lt hb01) hz hHalf)
            (hFlt1 (hSubTet4_012 _ _ _ _))
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
    · 
      rw [hLA] at hSortLA hLenSum hTetUnion hEmitEq
      rcases hLB : mkLB t_F with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlB⟩⟩⟩
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      · rw [hLB] at hSortLB hTetUnion hEmitEq
        have ha01 := hPair2 hSortLA; have hb01 := hPair2 hSortLB
        obtain ⟨⟨ha₀_t, ha₀⟩, ⟨ha₁_t, ha₁⟩⟩ := hLA2 hLA
        obtain ⟨⟨hb₀_t, hb₀⟩, ⟨hb₁_t, hb₁⟩⟩ := hLB2 hLB
        let u₀ := mk {a₀}; let u₁ := mk {a₁}
        let m₀₀ := mk {a₀, b₀}; let m₀₁ := mk {a₀, b₁}
        let m₁₀ := mk {a₁, b₀}; let m₁₁ := mk {a₁, b₁}
        have hu01 : u₀ ≠ u₁ := fun h => (ne_of_lt ha01) (hSingInj ha₀ ha₁ h)
        have hm00_01 : m₀₀ ≠ m₀₁ := fun h => (ne_of_lt hb01)
          (hPairInj ht_F ha₀_t hb₀_t ha₀ hb₀ ha₀_t hb₁_t ha₀ hb₁ h).2
        have hm00_10 : m₀₀ ≠ m₁₀ := fun h => (ne_of_lt ha01)
          (hPairInj ht_F ha₀_t hb₀_t ha₀ hb₀ ha₁_t hb₀_t ha₁ hb₀ h).1
        have hm00_11 : m₀₀ ≠ m₁₁ := fun h => (ne_of_lt ha01)
          (hPairInj ht_F ha₀_t hb₀_t ha₀ hb₀ ha₁_t hb₁_t ha₁ hb₁ h).1
        have hm01_10 : m₀₁ ≠ m₁₀ := fun h => (ne_of_lt ha01)
          (hPairInj ht_F ha₀_t hb₁_t ha₀ hb₁ ha₁_t hb₀_t ha₁ hb₀ h).1
        have hm01_11 : m₀₁ ≠ m₁₁ := fun h => (ne_of_lt ha01)
          (hPairInj ht_F ha₀_t hb₁_t ha₀ hb₁ ha₁_t hb₁_t ha₁ hb₁ h).1
        have hm10_11 : m₁₀ ≠ m₁₁ := fun h => (ne_of_lt hb01)
          (hPairInj ht_F ha₁_t hb₀_t ha₁ hb₀ ha₁_t hb₁_t ha₁ hb₁ h).2
        have huSmP : ∀ {a x y : Fin K'.n}, a ∈ X₀ →
            x ∈ tetFinset t_F → y ∈ tetFinset t_F → x ∈ X₀ → y ∉ X₀ →
            mk {a} ≠ mk {x, y} :=
          fun ha hx_t hy_t hx hy => hSingNePair ht_F ha hx_t hy_t hx hy
        have ha0b0 : a₀ ≠ b₀ := fun h => hb₀ (h ▸ ha₀)
        have ha0b1 : a₀ ≠ b₁ := fun h => hb₁ (h ▸ ha₀)
        have ha1b0 : a₁ ≠ b₀ := fun h => hb₀ (h ▸ ha₁)
        have ha1b1 : a₁ ≠ b₁ := fun h => hb₁ (h ▸ ha₁)
        have hF_sub4 : F ⊆ {a₀, a₁, b₀, b₁} := by
          intro y hy; have hy' := hF_sub hy; rw [hTetUnion] at hy'
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, or_false] at hy' ⊢
          tauto
        rcases hFourSub3 (ne_of_lt ha01) ha0b0 ha0b1 ha1b0 ha1b1 (ne_of_lt hb01)
          hF_sub4 hF_card with rfl | rfl | rfl | rfl
        · 
          refine hFinish hEmitEq
            (hTpl12 ht_F ha₁_t hb₀_t hb₁_t ha₁ hb₀ hb₁ (ne_of_lt hb01) hz hHalf)
            (hFlt3_3 ?_ ?_ (hSubTet4_123 _ _ _ _))
          · exact hNotSubTet4 (Finset.mem_insert_self u₁ _) hu01.symm
              (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀) (huSmP ha₁ ha₀_t hb₁_t ha₀ hb₁)
              (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
          · exact hNotSubTet4 (Finset.mem_insert_self u₁ _) hu01.symm
              (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀) (huSmP ha₁ ha₁_t hb₀_t ha₁ hb₀)
              (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
        · 
          refine hFinish hEmitEq
            (hTpl12 ht_F ha₀_t hb₀_t hb₁_t ha₀ hb₀ hb₁ (ne_of_lt hb01) hz hHalf)
            (hFlt3_1 (hSubTet4_012 _ _ _ _) ?_ ?_)
          · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀₁)))
              (huSmP ha₀ ha₀_t hb₁_t ha₀ hb₁).symm hm00_01.symm hm01_10 hm01_11
          · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₀₁)))
              (huSmP ha₀ ha₀_t hb₁_t ha₀ hb₁).symm (huSmP ha₁ ha₀_t hb₁_t ha₀ hb₁).symm
              hm01_10 hm01_11
        · 
          rcases le_total (z b₁) (z a₁) with hhi | hlo
          · refine hFinish hEmitEq
              (hTpl21_hi ht_F ha₁_t hb₁_t ha₀ ha₁ hb₁ (ne_of_lt ha01) hz hhi)
              (hFlt3_3 ?_ ?_ (hSubTet4_013 _ _ _ _))
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _))
                hu01.symm (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀)
                (huSmP ha₁ ha₀_t hb₁_t ha₀ hb₁) (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _))
                hu01.symm (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀)
                (huSmP ha₁ ha₁_t hb₀_t ha₁ hb₀) (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
          · refine hFinish hEmitEq
              (hTpl21_lo ht_F ha₀_t ha₁_t hb₁_t ha₀ ha₁ hb₁ (ne_of_lt ha01) hz hHalf hlo)
              (hFlt3_1 (hSubTet4_023 _ _ _ _) ?_ ?_)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀₁ _))
                (huSmP ha₀ ha₀_t hb₁_t ha₀ hb₁).symm hm00_01.symm hm01_10 hm01_11
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀₁ _))
                (huSmP ha₀ ha₀_t hb₁_t ha₀ hb₁).symm (huSmP ha₁ ha₀_t hb₁_t ha₀ hb₁).symm
                hm01_10 hm01_11
        · 
          rcases le_total (z b₀) (z a₁) with hhi | hlo
          · refine hFinish hEmitEq
              (hTpl21_hi ht_F ha₁_t hb₀_t ha₀ ha₁ hb₀ (ne_of_lt ha01) hz hhi)
              (hFlt3_3 ?_ ?_ (hSubTet4_012 _ _ _ _))
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _))
                hu01.symm (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀)
                (huSmP ha₁ ha₀_t hb₁_t ha₀ hb₁) (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _))
                hu01.symm (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀)
                (huSmP ha₁ ha₁_t hb₀_t ha₁ hb₀) (huSmP ha₁ ha₁_t hb₁_t ha₁ hb₁)
          · refine hFinish hEmitEq
              (hTpl21_lo ht_F ha₀_t ha₁_t hb₀_t ha₀ ha₁ hb₀ (ne_of_lt ha01) hz hHalf hlo)
              (hFlt3_2 ?_ (hSubTet4_012 _ _ _ _) ?_)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₁₀)))
                (huSmP ha₀ ha₁_t hb₀_t ha₁ hb₀).symm hm00_10.symm hm01_10.symm hm10_11
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀₀ _))
                (huSmP ha₀ ha₀_t hb₀_t ha₀ hb₀).symm (huSmP ha₁ ha₀_t hb₀_t ha₀ hb₀).symm
                hm00_10 hm00_11
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
    · 
      rw [hLA] at hSortLA hLenSum hTetUnion hEmitEq
      rcases hLB : mkLB t_F with _ | ⟨b₀, _ | ⟨b₁, tlB⟩⟩
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
      · rw [hLB] at hTetUnion hEmitEq
        obtain ⟨ha01, ha12, ha02⟩ := hPair3 hSortLA
        obtain ⟨⟨ha₀_t, ha₀⟩, ⟨ha₁_t, ha₁⟩, ⟨ha₂_t, ha₂⟩⟩ := hLA3 hLA
        obtain ⟨hb₀_t, hb₀⟩ := hLB1 hLB
        let u₀ := mk {a₀}; let u₁ := mk {a₁}; let u₂ := mk {a₂}
        let m₀ := mk {a₀, b₀}; let m₁ := mk {a₁, b₀}; let m₂ := mk {a₂, b₀}
        have hu01 : u₀ ≠ u₁ := fun h => (ne_of_lt ha01) (hSingInj ha₀ ha₁ h)
        have hu02 : u₀ ≠ u₂ := fun h => (ne_of_lt ha02) (hSingInj ha₀ ha₂ h)
        have hu12 : u₁ ≠ u₂ := fun h => (ne_of_lt ha12) (hSingInj ha₁ ha₂ h)
        have hm01 : m₀ ≠ m₁ := fun h => (ne_of_lt ha01)
          (hPairInj ht_F ha₀_t hb₀_t ha₀ hb₀ ha₁_t hb₀_t ha₁ hb₀ h).1
        have hm02 : m₀ ≠ m₂ := fun h => (ne_of_lt ha02)
          (hPairInj ht_F ha₀_t hb₀_t ha₀ hb₀ ha₂_t hb₀_t ha₂ hb₀ h).1
        have hm12 : m₁ ≠ m₂ := fun h => (ne_of_lt ha12)
          (hPairInj ht_F ha₁_t hb₀_t ha₁ hb₀ ha₂_t hb₀_t ha₂ hb₀ h).1
        have huSmP : ∀ {a x : Fin K'.n}, a ∈ X₀ → x ∈ tetFinset t_F → x ∈ X₀ →
            mk {a} ≠ mk {x, b₀} :=
          fun ha hx_t hx => hSingNePair ht_F ha hx_t hb₀_t hx hb₀
        have hab₀ : a₀ ≠ b₀ := fun h => hb₀ (h ▸ ha₀)
        have hab₁ : a₁ ≠ b₀ := fun h => hb₀ (h ▸ ha₁)
        have hab₂ : a₂ ≠ b₀ := fun h => hb₀ (h ▸ ha₂)
        have hF_sub4 : F ⊆ {a₀, a₁, a₂, b₀} := by
          intro y hy; have hy' := hF_sub hy; rw [hTetUnion] at hy'
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, or_false] at hy' ⊢
          tauto
        rcases hFourSub3 (ne_of_lt ha01) (ne_of_lt ha02) hab₀ (ne_of_lt ha12) hab₁ hab₂
          hF_sub4 hF_card with rfl | rfl | rfl | rfl
        · 
          rcases le_total (z b₀) (z a₂) with hhi | hlo
          · refine hFinish hEmitEq
              (hTpl21_hi ht_F ha₂_t hb₀_t ha₁ ha₂ hb₀ (ne_of_lt ha12) hz hhi)
              (hFlt3_1 (hSubTet4_123 _ _ _ _) ?_ ?_)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _))
                hu02.symm hu12.symm (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _))
                hu02.symm (huSmP ha₂ ha₀_t ha₀) (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
          · refine hFinish hEmitEq
              (hTpl21_lo ht_F ha₁_t ha₂_t hb₀_t ha₁ ha₂ hb₀ (ne_of_lt ha12) hz hHalf hlo)
              (hFlt3_2 ?_ (hSubTet4_123 _ _ _ _) ?_)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₁ _))
                (huSmP ha₀ ha₁_t ha₁).symm (huSmP ha₁ ha₁_t ha₁).symm
                (huSmP ha₂ ha₁_t ha₁).symm hm12
            · exact hNotSubTet4 (Finset.mem_insert_self u₁ _)
                hu01.symm (huSmP ha₁ ha₀_t ha₀) (huSmP ha₁ ha₁_t ha₁) (huSmP ha₁ ha₂_t ha₂)
        · 
          rcases le_total (z b₀) (z a₂) with hhi | hlo
          · refine hFinish hEmitEq
              (hTpl21_hi ht_F ha₂_t hb₀_t ha₀ ha₂ hb₀ (ne_of_lt ha02) hz hhi)
              (hFlt3_1 (hSubTet4_023 _ _ _ _) ?_ ?_)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _))
                hu02.symm hu12.symm (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _))
                hu02.symm (huSmP ha₂ ha₀_t ha₀) (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
          · refine hFinish hEmitEq
              (hTpl21_lo ht_F ha₀_t ha₂_t hb₀_t ha₀ ha₂ hb₀ (ne_of_lt ha02) hz hHalf hlo)
              (hFlt3_3 ?_ ?_ (hSubTet4_013 _ _ _ _))
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _))
                (huSmP ha₀ ha₀_t ha₀).symm (huSmP ha₁ ha₀_t ha₀).symm
                (huSmP ha₂ ha₀_t ha₀).symm hm02
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _))
                (huSmP ha₀ ha₀_t ha₀).symm (huSmP ha₁ ha₀_t ha₀).symm hm01 hm02
        · 
          rcases le_total (z b₀) (z a₁) with hhi | hlo
          · refine hFinish hEmitEq
              (hTpl21_hi ht_F ha₁_t hb₀_t ha₀ ha₁ hb₀ (ne_of_lt ha01) hz hhi)
              (hFlt3_2 ?_ (hSubTet4_012 _ _ _ _) ?_)
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₁)))
                (huSmP ha₀ ha₁_t ha₁).symm (huSmP ha₁ ha₁_t ha₁).symm
                (huSmP ha₂ ha₁_t ha₁).symm hm12
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _))
                hu01.symm (huSmP ha₁ ha₀_t ha₀) (huSmP ha₁ ha₁_t ha₁) (huSmP ha₁ ha₂_t ha₂)
          · refine hFinish hEmitEq
              (hTpl21_lo ht_F ha₀_t ha₁_t hb₀_t ha₀ ha₁ hb₀ (ne_of_lt ha01) hz hHalf hlo)
              (hFlt3_3 ?_ ?_ (hSubTet4_012 _ _ _ _))
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _))
                (huSmP ha₀ ha₀_t ha₀).symm (huSmP ha₁ ha₀_t ha₀).symm
                (huSmP ha₂ ha₀_t ha₀).symm hm02
            · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_self m₀ _))
                (huSmP ha₀ ha₀_t ha₀).symm (huSmP ha₁ ha₀_t ha₀).symm hm01 hm02
        · 
          refine hFinish hEmitEq
            (hTpl30 ha₀ ha₁ ha₂ (ne_of_lt ha01) (ne_of_lt ha02) (ne_of_lt ha12) hz)
            (hFlt3_1 (hSubTet4_012 _ _ _ _) ?_ ?_)
          · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)))
              hu02.symm hu12.symm (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
          · exact hNotSubTet4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)))
              hu02.symm (huSmP ha₂ ha₀_t ha₀) (huSmP ha₂ ha₁_t ha₁) (huSmP ha₂ ha₂_t ha₂)
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
    · 
      rw [hLA] at hSortLA hLenSum hTetUnion hEmitEq
      rcases hLB : mkLB t_F with _ | ⟨b₀, tlB⟩
      · rw [hLB] at hTetUnion hEmitEq
        obtain ⟨ha01, ha02, ha03, ha12, ha13, ha23⟩ := hPair4 hSortLA
        obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ := hLA4 hLA
        have hF_sub4 : F ⊆ {a₀, a₁, a₂, a₃} := by
          intro y hy; have hy' := hF_sub hy; rw [hTetUnion] at hy'
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, or_false] at hy' ⊢
          tauto
        rcases hFourSub3 (ne_of_lt ha01) (ne_of_lt ha02) (ne_of_lt ha03)
          (ne_of_lt ha12) (ne_of_lt ha13) (ne_of_lt ha23) hF_sub4 hF_card with rfl | rfl | rfl | rfl
        · exact hFinish hEmitEq
            (hTpl30 ha₁ ha₂ ha₃ (ne_of_lt ha12) (ne_of_lt ha13) (ne_of_lt ha23) hz)
            (hFlt1 (hSubTet4_123 _ _ _ _))
        · exact hFinish hEmitEq
            (hTpl30 ha₀ ha₂ ha₃ (ne_of_lt ha02) (ne_of_lt ha03) (ne_of_lt ha23) hz)
            (hFlt1 (hSubTet4_023 _ _ _ _))
        · exact hFinish hEmitEq
            (hTpl30 ha₀ ha₁ ha₃ (ne_of_lt ha01) (ne_of_lt ha03) (ne_of_lt ha13) hz)
            (hFlt1 (hSubTet4_013 _ _ _ _))
        · exact hFinish hEmitEq
            (hTpl30 ha₀ ha₁ ha₂ (ne_of_lt ha01) (ne_of_lt ha02) (ne_of_lt ha12) hz)
            (hFlt1 (hSubTet4_012 _ _ _ _))
      · rw [hLB] at hLenSum; simp only [List.length_cons, List.length_nil] at hLenSum; omega
    · rw [hLA] at hLenSum; simp only [List.length_cons] at hLenSum; omega
  
  have hInj_ι : Set.InjOn ι₂ V.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = Ψ_V (ι₂ w₁) := (hLeftInv w₁ hw₁).symm
      _ = Ψ_V (ι₂ w₂) := by rw [hEq]
      _ = w₂ := hLeftInv w₂ hw₂
  have hBdrySubV : V.bdryCarrier ⊆ V.carrier := by
    rintro w ⟨fb, ⟨_, hlen⟩, hw_fb⟩
    obtain ⟨t_V, hflt⟩ := List.length_eq_one_iff.mp hlen
    have htV_mem : t_V ∈ V.tets.filter (fun t => decide (fb ⊆ tetFinset t)) :=
      hflt ▸ List.mem_singleton.mpr rfl
    obtain ⟨ht_V, hsub_b⟩ := List.mem_filter.mp htV_mem
    exact ⟨t_V, ht_V, hSimpMono (of_decide_eq_true hsub_b) hw_fb⟩
  refine ⟨?_, ?_, hInj_ι, hBase, hTetMap, ?_, ?_⟩
  · 
    intro v w₁ hw₁ w₂ hw₂ hEq
    let a_v := zhTruncAnchorX m K' f' v
    have hEqK : K'.starGeom a_v (ι₂ w₁) = K'.starGeom a_v (ι₂ w₂) := by
      rw [hStarGeom v w₁, hStarGeom v w₂, hEq]
    have hIotaEq : ι₂ w₁ = ι₂ w₂ :=
      (hStarK a_v).2 (hStarMap v hw₁) (hStarMap v hw₂) hEqK
    obtain ⟨t₁, ht₁, _, hw₁'⟩ := hw₁
    obtain ⟨t₂, ht₂, _, hw₂'⟩ := hw₂
    exact hInj_ι ⟨t₁, ht₁, hw₁'⟩ ⟨t₂, ht₂, hw₂'⟩ hIotaEq
  · 
    rintro w ⟨t_V, ht_V, hw_tV⟩
    obtain ⟨t_K, ht_K, hSub⟩ := hTetMap t_V ht_V
    exact ⟨t_K, ht_K, hSub ⟨w, hw_tV, rfl⟩⟩
  · 
    rintro w hw ⟨F, hBdry_F, hz_F⟩
    rcases hw with ⟨t_V, ht_V, hw_tV⟩
    have hHalf : (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, ι₂ w a := (hSimpHalf (tetFinset t_V) w hw_tV).2
    obtain ⟨fb, hBdry_fb, _, w₀, hw₀_fb, hw₀_eq⟩ := hBdryLift F (ι₂ w) hBdry_F hz_F hHalf
    have hw₀_carr : w₀ ∈ V.carrier := hBdrySubV ⟨fb, hBdry_fb, hw₀_fb⟩
    have hw₀_eq_w : w₀ = w := hInj_ι hw₀_carr ⟨t_V, ht_V, hw_tV⟩ hw₀_eq
    exact ⟨fb, hBdry_fb, hw₀_eq_w ▸ hw₀_fb⟩
  · 
    intro w hw_bdry hw_not_new
    have hOldV : ∀ {fb : Finset (Fin V.n)}, fb ∈ V.oldBdry → fb.biUnion vSupp ∈ K'.oldBdry := by
      intro fb hOld
      have hflt := Finset.mem_filter.mp (Finset.mem_toList.mp hOld)
      have hmem : fb.biUnion (zhTruncVertSupp m K' f') ∈ K'.oldBdry := hflt.2.2.2
      rwa [← hVSuppDef] at hmem
    refine ⟨?_, ?_⟩
    · rcases hw_bdry with ⟨fb, hBdry_fb, hw_fb⟩
      have hfb_old : fb ∈ V.oldBdry := by
        by_contra hNotOld
        exact hw_not_new ⟨fb, hBdry_fb, hNotOld, hw_fb⟩
      have hF_old : fb.biUnion vSupp ∈ K'.oldBdry := hOldV hfb_old
      exact ⟨fb.biUnion vSupp, (hOldK _ hF_old).1, (hSimpHalf fb w hw_fb).1⟩
    · rintro ⟨F', hBdry_F', hNotOld_F', hz_F'⟩
      have hw_carr : w ∈ V.carrier := hBdrySubV hw_bdry
      rcases hw_carr with ⟨t_V, ht_V, hw_tV⟩
      have hHalf : (1 / 2 : ℝ) ≤ ∑ a ∈ X₀, ι₂ w a := (hSimpHalf (tetFinset t_V) w hw_tV).2
      obtain ⟨fb', hBdry_fb', hSupp_fb', w₀, hw₀_fb', hw₀_eq'⟩ :=
        hBdryLift F' (ι₂ w) hBdry_F' hz_F' hHalf
      have hw₀_carr : w₀ ∈ V.carrier := hBdrySubV ⟨fb', hBdry_fb', hw₀_fb'⟩
      have hw₀_eq_w : w₀ = w := hInj_ι hw₀_carr ⟨t_V, ht_V, hw_tV⟩ hw₀_eq'
      have hNotOld_fb' : fb' ∉ V.oldBdry := fun hOld_fb' =>
        hNotOld_F' (hSupp_fb' ▸ hOldV hOld_fb')
      exact hw_not_new ⟨fb', hBdry_fb', hNotOld_fb', hw₀_eq_w ▸ hw₀_fb'⟩


theorem zh_trunc_nhd_grid_disk_and_cochain_ext : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ)) (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n), IsValidZHLoopMan3 M_carr M_bdry K' → IsValidZHGridDiskMap O_B M_bdry m K' f' → (∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t, (∃ u : GridVert m, f' u = a) → (∃ v : GridVert m, f' v = b) → IsGridEdge f' a b) → let V := zhTruncMan m K' f'; let f_V := zhTruncDiskMap m K' f'; IsValidZHGridDiskMap O_B M_bdry m V f_V ∧ gridSingComplexity m f_V = gridSingComplexity m f' ∧ (∀ ε : Fin V.n → Fin V.n → ZMod 2, IsZHZMod2Cocycle1 V ε → (∃ s_X : Fin V.n → ZMod 2, ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a) → ∃ φ : Fin V.n → ZMod 2, ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u) :=
by
  intro N_base M_carr M_bdry O_B m K' f' hValid hDisk hFull
  dsimp only
  let nV : ℕ := zhTruncVertCard m K' f'
  let X₀ : Finset (Fin K'.n) := zhTruncX0 m K' f'
  let VF : Finset (Finset (Fin K'.n)) := zhTruncVertFinset m K' f'
  let vSupp : Fin nV → Finset (Fin K'.n) := zhTruncVertSupp m K' f'
  let mk : Finset (Fin K'.n) → Fin nV := zhTruncMkVert m K' f'
  let fSupp : Finset (Fin nV) → Finset (Fin K'.n) := fun fb => fb.biUnion vSupp
  let f_V : GridVert m → Fin nV := zhTruncDiskMap m K' f'
  let V : ZHLoopMan3 N_base := zhTruncMan m K' f'

  have hTetCard : ∀ t ∈ K'.tets, (tetFinset t).card = 4 := hValid.2.2.1
  have hOldBdryK : ∀ F ∈ K'.oldBdry,
      K'.isBdryFace F ∧ K'.baseMap '' (simplexCarrier K'.n F) ⊆ M_bdry :=
    hValid.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hD1_K, hD2_K, hD3_K, hD4_K, hD5_K, hD6_K, hD7_K⟩ := hDisk

  
  
  
  have mem_tet0 : ∀ {n : ℕ} (q0 q1 q2 q3 : Fin n), q0 ∈ tetFinset (q0, q1, q2, q3) := by
    intro n q0 q1 q2 q3; simp [tetFinset]
  have mem_tet1 : ∀ {n : ℕ} (q0 q1 q2 q3 : Fin n), q1 ∈ tetFinset (q0, q1, q2, q3) := by
    intro n q0 q1 q2 q3; simp [tetFinset]
  have mem_tet2 : ∀ {n : ℕ} (q0 q1 q2 q3 : Fin n), q2 ∈ tetFinset (q0, q1, q2, q3) := by
    intro n q0 q1 q2 q3; simp [tetFinset]
  have mem_tet3 : ∀ {n : ℕ} (q0 q1 q2 q3 : Fin n), q3 ∈ tetFinset (q0, q1, q2, q3) := by
    intro n q0 q1 q2 q3; simp [tetFinset]
  have tet_cases : ∀ {n : ℕ} {u q0 q1 q2 q3 : Fin n},
      u ∈ tetFinset (q0, q1, q2, q3) → u = q0 ∨ u = q1 ∨ u = q2 ∨ u = q3 := by
    intro n u q0 q1 q2 q3 hu
    simpa only [tetFinset, Finset.mem_insert, Finset.mem_singleton] using hu
  have mem_tri0 : ∀ {α : Type} [DecidableEq α] (x0 x1 x2 : α), x0 ∈ ({x0, x1, x2} : Finset α) := by
    intro α _ x0 x1 x2; simp
  have mem_tri1 : ∀ {α : Type} [DecidableEq α] (x0 x1 x2 : α), x1 ∈ ({x0, x1, x2} : Finset α) := by
    intro α _ x0 x1 x2; simp
  have mem_tri2 : ∀ {α : Type} [DecidableEq α] (x0 x1 x2 : α), x2 ∈ ({x0, x1, x2} : Finset α) := by
    intro α _ x0 x1 x2; simp
  have tri_cases : ∀ {α : Type} [DecidableEq α] {u x0 x1 x2 : α},
      u ∈ ({x0, x1, x2} : Finset α) → u = x0 ∨ u = x1 ∨ u = x2 := by
    intro α _ u x0 x1 x2 hu
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
  have pair_cases : ∀ {α : Type} [DecidableEq α] {u x0 x1 : α},
      u ∈ ({x0, x1} : Finset α) → u = x0 ∨ u = x1 := by
    intro α _ u x0 x1 hu
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
  have mem_list3 : ∀ {α : Type} {q x1 x2 x3 : α},
      q ∈ [x1, x2, x3] → q = x1 ∨ q = x2 ∨ q = x3 := by
    intro α q x1 x2 x3 h
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  have mk_sub3 : ∀ {α : Type} [DecidableEq α] {x0 x1 x2 : α} {S : Finset α},
      x0 ∈ S → x1 ∈ S → x2 ∈ S → ({x0, x1, x2} : Finset α) ⊆ S := by
    intro α _ x0 x1 x2 S h0 h1 h2 u hu
    rcases tri_cases hu with rfl | rfl | rfl <;> assumption
  have mk_sub2 : ∀ {α : Type} [DecidableEq α] {x0 x1 : α} {S : Finset α},
      x0 ∈ S → x1 ∈ S → ({x0, x1} : Finset α) ⊆ S := by
    intro α _ x0 x1 S h0 h1 u hu
    rcases pair_cases hu with rfl | rfl <;> assumption
  have not_sub_tet : ∀ {n : ℕ} {x q0 q1 q2 q3 : Fin n} {fb : Finset (Fin n)},
      x ∈ fb → x ≠ q0 → x ≠ q1 → x ≠ q2 → x ≠ q3 → ¬ (fb ⊆ tetFinset (q0, q1, q2, q3)) := by
    intro n x q0 q1 q2 q3 fb hxfb h0 h1 h2 h3 hsub
    rcases tet_cases (hsub hxfb) with rfl | rfl | rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
  have card3_of_ne : ∀ {α : Type} [DecidableEq α] {x y z : α},
      x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset α).card = 3 := by
    intro α _ x y z hxy hxz hyz
    have hx : x ∉ ({y, z} : Finset α) := by simp [hxy, hxz]
    rw [Finset.card_insert_of_notMem hx, Finset.card_pair hyz]
  have sub3_of_tet4 : ∀ {n : ℕ} {q0 q1 q2 q3 : Fin n} {fb : Finset (Fin n)},
      q0 ≠ q1 → q0 ≠ q2 → q0 ≠ q3 → q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 →
      fb.card = 3 → fb ⊆ tetFinset (q0, q1, q2, q3) →
      fb = {q0, q1, q2} ∨ fb = {q0, q1, q3} ∨ fb = {q0, q2, q3} ∨ fb = {q1, q2, q3} := by
    intro n q0 q1 q2 q3 fb h01 h02 h03 h12 h13 h23 hcard3 hsub
    let T : Finset (Fin n) := tetFinset (q0, q1, q2, q3)
    have hTcard : T.card = 4 := by
      change (insert q0 ({q1, q2, q3} : Finset (Fin n))).card = 4
      have hq0 : q0 ∉ ({q1, q2, q3} : Finset (Fin n)) := by simp [h01, h02, h03]
      rw [Finset.card_insert_of_notMem hq0, card3_of_ne h12 h13 h23]
    have hsdiff_card : (T \ fb).card = 1 := by
      have h : (T \ fb).card + fb.card = T.card := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hsdiff_card
    have hd_in_sdiff : d ∈ T \ fb := by rw [hd]; exact Finset.mem_singleton_self d
    have hd_T : d ∈ T := (Finset.mem_sdiff.mp hd_in_sdiff).1
    have hfb_iff : ∀ u : Fin n, u ∈ fb ↔ u ∈ T ∧ u ≠ d := by
      intro u
      constructor
      · intro hu
        refine ⟨hsub hu, ?_⟩
        intro hud
        have : u ∈ T \ fb := by rw [hud]; exact hd_in_sdiff
        exact (Finset.mem_sdiff.mp this).2 hu
      · rintro ⟨huT, hud⟩
        by_contra hun
        have : u ∈ T \ fb := Finset.mem_sdiff.mpr ⟨huT, hun⟩
        rw [hd] at this
        exact hud (Finset.mem_singleton.mp this)
    rcases tet_cases hd_T with rfl | rfl | rfl | rfl
    · right; right; right
      ext u; rw [hfb_iff]; dsimp [T, tetFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), h01.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h02.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h03.symm⟩
    · right; right; left
      ext u; rw [hfb_iff]; dsimp [T, tetFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact False.elim (hne rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h01⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h12.symm⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h13.symm⟩
    · right; left
      ext u; rw [hfb_iff]; dsimp [T, tetFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hne rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h02⟩
        · exact ⟨Or.inr (Or.inl rfl), h12⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h23.symm⟩
    · left
      ext u; rw [hfb_iff]; dsimp [T, tetFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hne rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, h03⟩
        · exact ⟨Or.inr (Or.inl rfl), h13⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h23⟩

  
  have hvSupp_mem : ∀ w : Fin nV, vSupp w ∈ VF :=
    fun w => ((zhTruncVertEquiv m K' f').symm w).2
  have hvSupp_mk : ∀ {s : Finset (Fin K'.n)}, s ∈ VF → vSupp (mk s) = s := by
    intro s hs
    dsimp only [mk, vSupp]
    unfold zhTruncMkVert zhTruncVertSupp
    rw [dif_pos hs, Equiv.symm_apply_apply]
  have hmk_ne : ∀ {s₁ s₂ : Finset (Fin K'.n)},
      s₁ ∈ VF → s₂ ∈ VF → s₁ ≠ s₂ → mk s₁ ≠ mk s₂ := by
    intro s₁ s₂ hs₁ hs₂ hne heq
    apply hne
    rw [← hvSupp_mk hs₁, ← hvSupp_mk hs₂, heq]
  have hmem_sgl : ∀ {a : Fin K'.n}, a ∈ X₀ → ({a} : Finset (Fin K'.n)) ∈ VF := by
    intro a ha
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hmem_pair : ∀ {a b : Fin K'.n},
      a ∈ X₀ → b ∉ X₀ → (∃ t ∈ K'.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t) →
      ({a, b} : Finset (Fin K'.n)) ∈ VF := by
    intro a b ha hb ht
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩,
      decide_eq_true ht⟩
  have ne_sgl_sgl : ∀ {a₁ a₂ : Fin K'.n},
      a₁ ∈ X₀ → a₂ ∈ X₀ → a₁ ≠ a₂ → mk {a₁} ≠ mk {a₂} := by
    intro a₁ a₂ ha₁ ha₂ hne
    exact hmk_ne (hmem_sgl ha₁) (hmem_sgl ha₂) (fun h => hne (Finset.singleton_inj.mp h))
  have ne_sgl_pair : ∀ {a₀ a₁ b : Fin K'.n},
      a₀ ∈ X₀ → a₁ ∈ X₀ → b ∉ X₀ →
      (∃ t ∈ K'.tets, a₁ ∈ tetFinset t ∧ b ∈ tetFinset t) →
      mk {a₀} ≠ mk {a₁, b} := by
    intro a₀ a₁ b ha₀ ha₁ hb ht
    refine hmk_ne (hmem_sgl ha₀) (hmem_pair ha₁ hb ht) (fun h => ?_)
    have hb_in : b ∈ ({a₀} : Finset (Fin K'.n)) := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [Finset.mem_singleton] at hb_in
    rw [hb_in] at hb
    exact hb ha₀
  have ne_pair_sgl : ∀ {a₁ b a₀ : Fin K'.n},
      a₁ ∈ X₀ → b ∉ X₀ →
      (∃ t ∈ K'.tets, a₁ ∈ tetFinset t ∧ b ∈ tetFinset t) →
      a₀ ∈ X₀ → mk {a₁, b} ≠ mk {a₀} :=
    fun ha₁ hb ht ha₀ => (ne_sgl_pair ha₀ ha₁ hb ht).symm
  have ne_pair_pair : ∀ {a₁ b₁ a₂ b₂ : Fin K'.n},
      a₁ ∈ X₀ → b₁ ∉ X₀ → (∃ t ∈ K'.tets, a₁ ∈ tetFinset t ∧ b₁ ∈ tetFinset t) →
      a₂ ∈ X₀ → b₂ ∉ X₀ → (∃ t ∈ K'.tets, a₂ ∈ tetFinset t ∧ b₂ ∈ tetFinset t) →
      (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → mk {a₁, b₁} ≠ mk {a₂, b₂} := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ht₁ ha₂ hb₂ ht₂ hne
    refine hmk_ne (hmem_pair ha₁ hb₁ ht₁) (hmem_pair ha₂ hb₂ ht₂) (fun h => ?_)
    have ha_in : a₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by
      rw [← h]; exact Finset.mem_insert_self a₁ _
    have ha_eq : a₁ = a₂ := by
      rcases pair_cases ha_in with rfl | rfl
      · rfl
      · exact False.elim (hb₂ ha₁)
    have hb_in : b₁ ∈ ({a₂, b₂} : Finset (Fin K'.n)) := by
      rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    have hb_eq : b₁ = b₂ := by
      rcases pair_cases hb_in with rfl | rfl
      · exact False.elim (hb₁ ha₂)
      · rfl
    rcases hne with hna | hnb
    · exact hna ha_eq
    · exact hnb hb_eq
  have hvSupp_card_ne_zero : ∀ w : Fin nV, ((vSupp w).card : ℝ) ≠ 0 := by
    intro w
    have hw := hvSupp_mem w
    dsimp only [VF, zhTruncVertFinset] at hw
    rcases Finset.mem_union.mp hw with hsgl | hpair
    · obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hsgl
      have hc : (vSupp w).card = 1 := by rw [← ha_eq, Finset.card_singleton]
      rw [hc]; norm_num
    · obtain ⟨⟨a, b⟩, hab_f, hab_eq⟩ := Finset.mem_image.mp hpair
      have hab_p := (Finset.mem_filter.mp hab_f).1
      have ha : a ∈ X₀ := (Finset.mem_product.mp hab_p).1
      have hb : b ∉ X₀ := (Finset.mem_sdiff.mp (Finset.mem_product.mp hab_p).2).2
      have hab_ne : a ≠ b := fun heq => hb (heq ▸ ha)
      have hc : (vSupp w).card = 2 := by rw [← hab_eq, Finset.card_pair hab_ne]
      rw [hc]; norm_num

  
  have htet_ori : ∀ t q, tetFinset (zhTruncOrientByTet m K' f' t q) = tetFinset q := by
    intro t q
    unfold zhTruncOrientByTet
    dsimp only
    split_ifs with h
    · rfl
    · ext x
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      tauto

  
  let sortFinset : Finset (Fin K'.n) → List (Fin K'.n) :=
    fun S => (List.finRange K'.n).filter (fun v => decide (v ∈ S))
  have hsort_mem : ∀ S v, v ∈ sortFinset S ↔ v ∈ S := by
    intro S v
    simp only [sortFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have hsort_pw : ∀ S, (sortFinset S).Pairwise (· < ·) :=
    fun S => (List.pairwise_lt_finRange K'.n).filter _
  have hsort_nodup : ∀ S, (sortFinset S).Nodup :=
    fun S => (List.nodup_finRange K'.n).filter _
  have hsort_len : ∀ S, (sortFinset S).length = S.card := by
    intro S
    have htf : (sortFinset S).toFinset = S := by
      ext v; simp only [List.mem_toFinset, hsort_mem]
    calc (sortFinset S).length
        = (sortFinset S).toFinset.card := (List.toFinset_card_of_nodup (hsort_nodup S)).symm
      _ = S.card := congrArg Finset.card htf
  have heq_of_sorted : ∀ (S : Finset (Fin K'.n)) (L₀ : List (Fin K'.n)),
      L₀.Pairwise (· < ·) → (∀ v, v ∈ L₀ ↔ v ∈ S) → sortFinset S = L₀ := by
    intro S L₀ hpw hmem
    have hnd0 : L₀.Nodup := hpw.imp ne_of_lt
    have hperm : (sortFinset S).Perm L₀ :=
      (List.perm_ext_iff_of_nodup (hsort_nodup S) hnd0).mpr (fun v => (hsort_mem S v).trans (hmem v).symm)
    exact hperm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 => le_antisymm (le_of_lt h1) (le_of_lt h2)) (hsort_pw S) hpw
  have pw2 : ∀ {x0 x1 : Fin K'.n}, x0 < x1 → [x0, x1].Pairwise (· < ·) := by
    intro x0 x1 h01
    exact List.Pairwise.cons (fun y hy => by rw [List.mem_singleton.mp hy]; exact h01)
      (List.pairwise_singleton _ _)
  have pw3 : ∀ {x0 x1 x2 : Fin K'.n}, x0 < x1 → x1 < x2 → [x0, x1, x2].Pairwise (· < ·) := by
    intro x0 x1 x2 h01 h12
    refine List.Pairwise.cons ?_ (pw2 h12)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h01
    · rw [List.mem_singleton.mp hy]; exact lt_trans h01 h12
  have sorted_len1 : ∀ {L : List (Fin K'.n)}, L.length = 1 → ∃ x0, L = [x0] := by
    intro L hlen
    rcases L with _ | ⟨x0, _ | _⟩ <;> simp at hlen
    exact ⟨x0, rfl⟩
  have sorted_len2 : ∀ {L : List (Fin K'.n)}, L.length = 2 → L.Pairwise (· < ·) →
      ∃ x0 x1, x0 < x1 ∧ L = [x0, x1] := by
    intro L hlen hpw
    rcases L with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    have h01 : x0 < x1 := (List.pairwise_cons.mp hpw).1 x1 (List.mem_singleton_self x1)
    exact ⟨x0, x1, h01, rfl⟩
  have sorted_len3 : ∀ {L : List (Fin K'.n)}, L.length = 3 → L.Pairwise (· < ·) →
      ∃ x0 x1 x2, x0 < x1 ∧ x1 < x2 ∧ L = [x0, x1, x2] := by
    intro L hlen hpw
    rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
    obtain ⟨h0, hpw1⟩ := List.pairwise_cons.mp hpw
    have h01 : x0 < x1 := h0 x1 List.mem_cons_self
    have h12 : x1 < x2 := (List.pairwise_cons.mp hpw1).1 x2 (List.mem_singleton_self x2)
    exact ⟨x0, x1, x2, h01, h12, rfl⟩
  have sorted_len4 : ∀ {L : List (Fin K'.n)}, L.length = 4 → L.Pairwise (· < ·) →
      ∃ x0 x1 x2 x3, x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ L = [x0, x1, x2, x3] := by
    intro L hlen hpw
    rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨h0, hpw1⟩ := List.pairwise_cons.mp hpw
    obtain ⟨h1, hpw2⟩ := List.pairwise_cons.mp hpw1
    have h01 : x0 < x1 := h0 x1 List.mem_cons_self
    have h12 : x1 < x2 := h1 x2 List.mem_cons_self
    have h23 : x2 < x3 := (List.pairwise_cons.mp hpw2).1 x3 (List.mem_singleton_self x3)
    exact ⟨x0, x1, x2, x3, h01, h12, h23, rfl⟩

  let rawEmit : List (Fin K'.n) → List (Fin K'.n) →
      List (Fin nV × Fin nV × Fin nV × Fin nV) := fun L_A L_B =>
    match L_A, L_B with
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

  have hemit_eq : ∀ t, zhTruncTetEmit m K' f' t =
      (rawEmit (sortFinset (tetFinset t ∩ X₀)) (sortFinset (tetFinset t \ X₀))).map
        (zhTruncOrientByTet m K' f' t) := by
    intro t
    unfold zhTruncTetEmit
    have hLA : (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∈ X₀)) =
        sortFinset (tetFinset t ∩ X₀) := by
      refine List.filter_congr (fun v _ => ?_)
      simp only [Finset.mem_inter]
    have hLB : (List.finRange K'.n).filter (fun v => decide (v ∈ tetFinset t ∧ v ∉ X₀)) =
        sortFinset (tetFinset t \ X₀) := by
      refine List.filter_congr (fun v _ => ?_)
      simp only [Finset.mem_sdiff]
    dsimp only [X₀, mk, rawEmit] at hLA hLB ⊢
    rw [hLA, hLB]
    rfl

  have hemit_filter_len : ∀ t (fb : Finset (Fin nV)),
      ((zhTruncTetEmit m K' f' t).filter (fun tV => decide (fb ⊆ tetFinset tV))).length =
      ((rawEmit (sortFinset (tetFinset t ∩ X₀)) (sortFinset (tetFinset t \ X₀))).filter
        (fun q => decide (fb ⊆ tetFinset q))).length := by
    intro t fb
    rw [hemit_eq t, List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr (fun q _ => ?_))
    dsimp only [Function.comp_apply]
    rw [htet_ori]

  have hlen_sum4 : ∀ {t}, t ∈ K'.tets →
      (sortFinset (tetFinset t ∩ X₀)).length + (sortFinset (tetFinset t \ X₀)).length = 4 := by
    intro t ht
    rw [hsort_len, hsort_len, Finset.card_inter_add_card_sdiff, hTetCard t ht]

  
  
  
  have hf'_in_X0 : ∀ u : GridVert m, f' u ∈ X₀ :=
    fun u => Finset.mem_image_of_mem f' (Finset.mem_univ u)
  have hvSupp_fV : ∀ u : GridVert m, vSupp (f_V u) = {f' u} :=
    fun u => hvSupp_mk (hmem_sgl (hf'_in_X0 u))
  have hfV_inj_iff : ∀ u v : GridVert m, f_V u = f_V v ↔ f' u = f' v := by
    intro u v
    constructor
    · intro h
      have h1 : vSupp (f_V u) = vSupp (f_V v) := congrArg vSupp h
      rw [hvSupp_fV u, hvSupp_fV v] at h1
      exact Finset.singleton_inj.mp h1
    · intro h
      change mk {f' u} = mk {f' v}
      rw [h]
  have hbaseVert_fV : ∀ u : GridVert m, V.baseVert (f_V u) = K'.baseVert (f' u) := by
    intro u
    change zhTruncBaseVert m K' f' (f_V u) = K'.baseVert (f' u)
    unfold zhTruncBaseVert
    dsimp only
    change ((vSupp (f_V u)).card : ℝ)⁻¹ • ∑ i ∈ vSupp (f_V u), K'.baseVert i = K'.baseVert (f' u)
    rw [hvSupp_fV u, Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]

  have hSingEq : gridSingComplexity m f_V = gridSingComplexity m f' := by
    unfold gridSingComplexity
    exact congrArg Finset.card
      (Finset.filter_congr (fun p _ => and_congr_right' (hfV_inj_iff p.1 p.2)))

  have hTopTet : ∀ t ∈ K'.tets, (tetFinset t ∩ X₀).Nonempty →
      ∃ t_top ∈ zhTruncTets m K' f', ∀ a ∈ tetFinset t ∩ X₀, mk {a} ∈ tetFinset t_top := by
    intro t ht hne
    let L_A := sortFinset (tetFinset t ∩ X₀)
    let L_B := sortFinset (tetFinset t \ X₀)
    have hsum : L_A.length + L_B.length = 4 := hlen_sum4 ht
    have hpos : 0 < L_A.length := by
      dsimp only [L_A]; rw [hsort_len]; exact Finset.card_pos.mpr hne
    have hcases : (L_A.length = 1 ∧ L_B.length = 3) ∨
        (L_A.length = 2 ∧ L_B.length = 2) ∨
        (L_A.length = 3 ∧ L_B.length = 1) ∨
        (L_A.length = 4 ∧ L_B.length = 0) := by omega
    have hex_raw : ∃ q_top ∈ rawEmit L_A L_B,
        ∀ a ∈ tetFinset t ∩ X₀, mk {a} ∈ tetFinset q_top := by
      rcases hcases with ⟨h1, h3⟩ | ⟨h2, h2'⟩ | ⟨h3, h1⟩ | ⟨h4, h0⟩
      · obtain ⟨a0, ha0⟩ := sorted_len1 h1
        obtain ⟨b0, b1, b2, _, _, hb⟩ := sorted_len3 h3 (hsort_pw _)
        refine ⟨(mk {a0}, mk {a0, b0}, mk {a0, b1}, mk {a0, b2}), ?_, ?_⟩
        · rw [ha0, hb]; exact List.mem_singleton_self _
        · intro a ha
          have ha_mem : a ∈ L_A := (hsort_mem _ a).mpr ha
          rw [ha0] at ha_mem
          rw [List.mem_singleton.mp ha_mem]
          exact mem_tet0 _ _ _ _
      · obtain ⟨a0, a1, _, ha⟩ := sorted_len2 h2 (hsort_pw _)
        obtain ⟨b0, b1, _, hb⟩ := sorted_len2 h2' (hsort_pw _)
        refine ⟨(mk {a0}, mk {a1}, mk {a1, b0}, mk {a1, b1}), ?_, ?_⟩
        · rw [ha, hb]; simp [rawEmit]
        · intro a ha_in
          have ha_mem : a ∈ L_A := (hsort_mem _ a).mpr ha_in
          rw [ha] at ha_mem
          rcases List.mem_cons.mp ha_mem with rfl | ha_mem
          · exact mem_tet0 _ _ _ _
          · rw [List.mem_singleton.mp ha_mem]; exact mem_tet1 _ _ _ _
      · obtain ⟨a0, a1, a2, _, _, ha⟩ := sorted_len3 h3 (hsort_pw _)
        obtain ⟨b0, hb⟩ := sorted_len1 h1
        refine ⟨(mk {a0}, mk {a1}, mk {a2}, mk {a2, b0}), ?_, ?_⟩
        · rw [ha, hb]; simp [rawEmit]
        · intro a ha_in
          have ha_mem : a ∈ L_A := (hsort_mem _ a).mpr ha_in
          rw [ha] at ha_mem
          rcases List.mem_cons.mp ha_mem with rfl | ha_mem
          · exact mem_tet0 _ _ _ _
          · rcases List.mem_cons.mp ha_mem with rfl | ha_mem
            · exact mem_tet1 _ _ _ _
            · rw [List.mem_singleton.mp ha_mem]; exact mem_tet2 _ _ _ _
      · obtain ⟨a0, a1, a2, a3, _, _, _, ha⟩ := sorted_len4 h4 (hsort_pw _)
        have hb : L_B = [] := List.eq_nil_of_length_eq_zero h0
        refine ⟨(mk {a0}, mk {a1}, mk {a2}, mk {a3}), ?_, ?_⟩
        · rw [ha, hb]; exact List.mem_singleton_self _
        · intro a ha_in
          have ha_mem : a ∈ L_A := (hsort_mem _ a).mpr ha_in
          rw [ha] at ha_mem
          rcases List.mem_cons.mp ha_mem with rfl | ha_mem
          · exact mem_tet0 _ _ _ _
          · rcases List.mem_cons.mp ha_mem with rfl | ha_mem
            · exact mem_tet1 _ _ _ _
            · rcases List.mem_cons.mp ha_mem with rfl | ha_mem
              · exact mem_tet2 _ _ _ _
              · rw [List.mem_singleton.mp ha_mem]; exact mem_tet3 _ _ _ _
    obtain ⟨q_top, hq_mem, hq_all⟩ := hex_raw
    refine ⟨zhTruncOrientByTet m K' f' t q_top, ?_, ?_⟩
    · unfold zhTruncTets
      exact List.mem_flatMap.mpr ⟨t, ht, by rw [hemit_eq t]; exact List.mem_map_of_mem hq_mem⟩
    · rw [htet_ori]; exact hq_all

  have hD2_V : ∀ (ix iy : ℕ) (hix1 : ix + 1 < 2 * m + 1) (hiy1 : iy + 1 < 2 * m + 1),
      let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
      let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
      (∃ t ∈ V.tets, ({f_V v00, f_V v10, f_V v11} : Finset (Fin V.n)) ⊆ tetFinset t) ∧
      (∃ t ∈ V.tets, ({f_V v00, f_V v01, f_V v11} : Finset (Fin V.n)) ⊆ tetFinset t) := by
    intro ix iy hix1 hiy1
    dsimp only
    let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
    let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    obtain ⟨⟨t_lo, ht_lo, hsub_lo⟩, ⟨t_up, ht_up, hsub_up⟩⟩ := hD2_K ix iy hix1 hiy1
    constructor
    · have h00_in : f' v00 ∈ tetFinset t_lo ∩ X₀ :=
        Finset.mem_inter.mpr ⟨hsub_lo (mem_tri0 _ _ _), hf'_in_X0 v00⟩
      obtain ⟨tV_lo, htV_lo, hall_lo⟩ := hTopTet t_lo ht_lo ⟨f' v00, h00_in⟩
      refine ⟨tV_lo, htV_lo, mk_sub3 ?_ ?_ ?_⟩
      · exact hall_lo (f' v00) h00_in
      · exact hall_lo (f' v10) (Finset.mem_inter.mpr ⟨hsub_lo (mem_tri1 _ _ _), hf'_in_X0 v10⟩)
      · exact hall_lo (f' v11) (Finset.mem_inter.mpr ⟨hsub_lo (mem_tri2 _ _ _), hf'_in_X0 v11⟩)
    · have h00_in : f' v00 ∈ tetFinset t_up ∩ X₀ :=
        Finset.mem_inter.mpr ⟨hsub_up (mem_tri0 _ _ _), hf'_in_X0 v00⟩
      obtain ⟨tV_up, htV_up, hall_up⟩ := hTopTet t_up ht_up ⟨f' v00, h00_in⟩
      refine ⟨tV_up, htV_up, mk_sub3 ?_ ?_ ?_⟩
      · exact hall_up (f' v00) h00_in
      · exact hall_up (f' v01) (Finset.mem_inter.mpr ⟨hsub_up (mem_tri1 _ _ _), hf'_in_X0 v01⟩)
      · exact hall_up (f' v11) (Finset.mem_inter.mpr ⟨hsub_up (mem_tri2 _ _ _), hf'_in_X0 v11⟩)

  have hSum3 : ∀ {N : ℕ} (bv : Fin N → (Fin N_base → ℝ)) (v₁ v₂ v₃ : Fin N) (c₁ c₂ c₃ : ℝ),
      (∑ k : Fin N,
        ((if k = v₁ then c₁ else 0) + (if k = v₂ then c₂ else 0) + (if k = v₃ then c₃ else 0)) • bv k) =
      c₁ • bv v₁ + c₂ • bv v₂ + c₃ • bv v₃ := by
    intro N bv v₁ v₂ v₃ c₁ c₂ c₃
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

  have hBaseBary : ∀ p : ℝ × ℝ, V.baseMap (gridDiskBary m f_V p) = K'.baseMap (gridDiskBary m f' p) := by
    intro p
    unfold ZHLoopMan3.baseMap gridDiskBary
    by_cases hm : 1 ≤ m
    · simp only [hm, ↓reduceDIte]
      split_ifs with hty
      · rw [hSum3, hSum3, hbaseVert_fV, hbaseVert_fV, hbaseVert_fV]
      · rw [hSum3, hSum3, hbaseVert_fV, hbaseVert_fV, hbaseVert_fV]
    · simp only [hm, ↓reduceDIte, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

  have hD7_V : ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
      (fun t => V.baseMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) := by
    have hfun : (fun t => V.baseMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) =
        (fun t => K'.baseMap (gridDiskBary m f' (sqPerimParam 1 (8 * t)))) :=
      funext (fun t => hBaseBary (sqPerimParam 1 (8 * t)))
    rwa [hfun]

  
  
  
  have hRawSuppSub : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets →
      ∀ q ∈ rawEmit (sortFinset (tetFinset t ∩ X₀)) (sortFinset (tetFinset t \ X₀)),
      ∀ u ∈ tetFinset q, vSupp u ⊆ tetFinset t := by
    intro t ht q hq u hu
    let L_A := sortFinset (tetFinset t ∩ X₀)
    let L_B := sortFinset (tetFinset t \ X₀)
    have hsum : L_A.length + L_B.length = 4 := hlen_sum4 ht
    have hA_props : ∀ a ∈ L_A, a ∈ tetFinset t ∧ a ∈ X₀ := fun a ha =>
      Finset.mem_inter.mp ((hsort_mem _ a).mp ha)
    have hB_props : ∀ b ∈ L_B, b ∈ tetFinset t ∧ b ∉ X₀ := fun b hb =>
      Finset.mem_sdiff.mp ((hsort_mem _ b).mp hb)
    have hsgl_sub : ∀ a ∈ L_A, vSupp (mk {a}) ⊆ tetFinset t := by
      intro a ha
      rw [hvSupp_mk (hmem_sgl (hA_props a ha).2)]
      exact Finset.singleton_subset_iff.mpr (hA_props a ha).1
    have hpair_sub : ∀ a ∈ L_A, ∀ b ∈ L_B, vSupp (mk {a, b}) ⊆ tetFinset t := by
      intro a ha b hb
      have hvf := hmem_pair (hA_props a ha).2 (hB_props b hb).2
        ⟨t, ht, (hA_props a ha).1, (hB_props b hb).1⟩
      rw [hvSupp_mk hvf]
      exact mk_sub2 (hA_props a ha).1 (hB_props b hb).1
    have hcases : (L_A.length = 0) ∨
        (L_A.length = 1 ∧ L_B.length = 3) ∨
        (L_A.length = 2 ∧ L_B.length = 2) ∨
        (L_A.length = 3 ∧ L_B.length = 1) ∨
        (L_A.length = 4 ∧ L_B.length = 0) := by omega
    rcases hcases with h0 | ⟨h1, h3⟩ | ⟨h2, h2'⟩ | ⟨h3, h1⟩ | ⟨h4, h0⟩
    · have hLA : L_A = [] := List.eq_nil_of_length_eq_zero h0
      change q ∈ rawEmit L_A L_B at hq
      rw [hLA] at hq
      simp [rawEmit] at hq
    · obtain ⟨a0, ha0⟩ := sorted_len1 h1
      obtain ⟨b0, b1, b2, _, _, hb⟩ := sorted_len3 h3 (hsort_pw _)
      change q ∈ rawEmit L_A L_B at hq
      rw [ha0, hb] at hq
      rw [List.mem_singleton.mp hq] at hu
      have ha0_m : a0 ∈ L_A := by rw [ha0]; exact List.mem_singleton_self _
      have hb0_m : b0 ∈ L_B := by rw [hb]; simp
      have hb1_m : b1 ∈ L_B := by rw [hb]; simp
      have hb2_m : b2 ∈ L_B := by rw [hb]; simp
      rcases tet_cases hu with rfl | rfl | rfl | rfl
      · exact hsgl_sub a0 ha0_m
      · exact hpair_sub a0 ha0_m b0 hb0_m
      · exact hpair_sub a0 ha0_m b1 hb1_m
      · exact hpair_sub a0 ha0_m b2 hb2_m
    · obtain ⟨a0, a1, _, ha⟩ := sorted_len2 h2 (hsort_pw _)
      obtain ⟨b0, b1, _, hb⟩ := sorted_len2 h2' (hsort_pw _)
      change q ∈ rawEmit L_A L_B at hq
      rw [ha, hb] at hq
      have ha0_m : a0 ∈ L_A := by rw [ha]; simp
      have ha1_m : a1 ∈ L_A := by rw [ha]; simp
      have hb0_m : b0 ∈ L_B := by rw [hb]; simp
      have hb1_m : b1 ∈ L_B := by rw [hb]; simp
      rcases mem_list3 hq with rfl | rfl | rfl
      · rcases tet_cases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub a0 ha0_m
        · exact hpair_sub a0 ha0_m b0 hb0_m
        · exact hpair_sub a0 ha0_m b1 hb1_m
        · exact hpair_sub a1 ha1_m b1 hb1_m
      · rcases tet_cases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub a0 ha0_m
        · exact hpair_sub a0 ha0_m b0 hb0_m
        · exact hpair_sub a1 ha1_m b0 hb0_m
        · exact hpair_sub a1 ha1_m b1 hb1_m
      · rcases tet_cases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub a0 ha0_m
        · exact hsgl_sub a1 ha1_m
        · exact hpair_sub a1 ha1_m b0 hb0_m
        · exact hpair_sub a1 ha1_m b1 hb1_m
    · obtain ⟨a0, a1, a2, _, _, ha⟩ := sorted_len3 h3 (hsort_pw _)
      obtain ⟨b0, hb⟩ := sorted_len1 h1
      change q ∈ rawEmit L_A L_B at hq
      rw [ha, hb] at hq
      have ha0_m : a0 ∈ L_A := by rw [ha]; simp
      have ha1_m : a1 ∈ L_A := by rw [ha]; simp
      have ha2_m : a2 ∈ L_A := by rw [ha]; simp
      have hb0_m : b0 ∈ L_B := by rw [hb]; simp
      rcases mem_list3 hq with rfl | rfl | rfl
      · rcases tet_cases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub a0 ha0_m
        · exact hsgl_sub a1 ha1_m
        · exact hsgl_sub a2 ha2_m
        · exact hpair_sub a2 ha2_m b0 hb0_m
      · rcases tet_cases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub a0 ha0_m
        · exact hsgl_sub a1 ha1_m
        · exact hpair_sub a1 ha1_m b0 hb0_m
        · exact hpair_sub a2 ha2_m b0 hb0_m
      · rcases tet_cases hu with rfl | rfl | rfl | rfl
        · exact hsgl_sub a0 ha0_m
        · exact hpair_sub a0 ha0_m b0 hb0_m
        · exact hpair_sub a1 ha1_m b0 hb0_m
        · exact hpair_sub a2 ha2_m b0 hb0_m
    · obtain ⟨a0, a1, a2, a3, _, _, _, ha⟩ := sorted_len4 h4 (hsort_pw _)
      have hb : L_B = [] := List.eq_nil_of_length_eq_zero h0
      change q ∈ rawEmit L_A L_B at hq
      rw [ha, hb] at hq
      rw [List.mem_singleton.mp hq] at hu
      have ha0_m : a0 ∈ L_A := by rw [ha]; simp
      have ha1_m : a1 ∈ L_A := by rw [ha]; simp
      have ha2_m : a2 ∈ L_A := by rw [ha]; simp
      have ha3_m : a3 ∈ L_A := by rw [ha]; simp
      rcases tet_cases hu with rfl | rfl | rfl | rfl
      · exact hsgl_sub a0 ha0_m
      · exact hsgl_sub a1 ha1_m
      · exact hsgl_sub a2 ha2_m
      · exact hsgl_sub a3 ha3_m

  have hEmitSuppSub : ∀ {t tV} {fb : Finset (Fin nV)},
      t ∈ K'.tets → tV ∈ zhTruncTetEmit m K' f' t → fb ⊆ tetFinset tV →
      fSupp fb ⊆ tetFinset t := by
    intro t tV fb ht htV hsub
    rw [hemit_eq t] at htV
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp htV
    rw [htet_ori] at hsub
    exact Finset.biUnion_subset.mpr (fun u hu => hRawSuppSub ht q hq u (hsub hu))

  
  let IsCanon3Face : Finset (Fin K'.n) → Finset (Fin nV) → Prop := fun F fb =>
    (∃ t₀ ∈ K'.tets, F ⊆ tetFinset t₀) ∧
    ((∃ a0 a1 a2 : Fin K'.n, a0 ∈ X₀ ∧ a1 ∈ X₀ ∧ a2 ∈ X₀ ∧ a0 < a1 ∧ a1 < a2 ∧
        F = {a0, a1, a2} ∧ fb = {mk {a0}, mk {a1}, mk {a2}}) ∨
     (∃ a0 b0 b1 : Fin K'.n, a0 ∈ X₀ ∧ b0 ∉ X₀ ∧ b1 ∉ X₀ ∧ b0 < b1 ∧
        F = {a0, b0, b1} ∧ fb = {mk {a0}, mk {a0, b0}, mk {a0, b1}}) ∨
     (∃ a0 a1 b0 : Fin K'.n, a0 ∈ X₀ ∧ a1 ∈ X₀ ∧ b0 ∉ X₀ ∧ a0 < a1 ∧
        F = {a0, a1, b0} ∧ fb = {mk {a0}, mk {a1}, mk {a1, b0}}) ∨
     (∃ a0 a1 b0 : Fin K'.n, a0 ∈ X₀ ∧ a1 ∈ X₀ ∧ b0 ∉ X₀ ∧ a0 < a1 ∧
        F = {a0, a1, b0} ∧ fb = {mk {a0}, mk {a0, b0}, mk {a1, b0}}))

  have hbiUnion_tri : ∀ (x y z : Fin nV),
      fSupp ({x, y, z} : Finset (Fin nV)) = vSupp x ∪ vSupp y ∪ vSupp z := by
    intro x y z
    dsimp only [fSupp]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, ← Finset.union_assoc]

  have hCanonProps : ∀ {F fb}, IsCanon3Face F fb →
      F.card = 3 ∧ fb.card = 3 ∧ fSupp fb = F := by
    rintro F fb ⟨⟨t₀, ht₀, hFsub⟩, hshape⟩
    rcases hshape with
      ⟨a0, a1, a2, ha0, ha1, ha2, h01, h12, rfl, rfl⟩ |
      ⟨a0, b0, b1, ha0, hb0, hb1, hb01, rfl, rfl⟩ |
      ⟨a0, a1, b0, ha0, ha1, hb0, h01, rfl, rfl⟩ |
      ⟨a0, a1, b0, ha0, ha1, hb0, h01, rfl, rfl⟩
    · have h02 : a0 < a2 := lt_trans h01 h12
      refine ⟨card3_of_ne (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h12),
        card3_of_ne (ne_sgl_sgl ha0 ha1 (ne_of_lt h01))
          (ne_sgl_sgl ha0 ha2 (ne_of_lt h02)) (ne_sgl_sgl ha1 ha2 (ne_of_lt h12)), ?_⟩
      rw [hbiUnion_tri, hvSupp_mk (hmem_sgl ha0), hvSupp_mk (hmem_sgl ha1), hvSupp_mk (hmem_sgl ha2)]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    · have ha_b0 : a0 ≠ b0 := fun h => hb0 (h ▸ ha0)
      have ha_b1 : a0 ≠ b1 := fun h => hb1 (h ▸ ha0)
      have ht_b0 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b0 ∈ tetFinset t :=
        ⟨t₀, ht₀, hFsub (mem_tri0 _ _ _), hFsub (mem_tri1 _ _ _)⟩
      have ht_b1 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b1 ∈ tetFinset t :=
        ⟨t₀, ht₀, hFsub (mem_tri0 _ _ _), hFsub (mem_tri2 _ _ _)⟩
      refine ⟨card3_of_ne ha_b0 ha_b1 (ne_of_lt hb01),
        card3_of_ne (ne_sgl_pair ha0 ha0 hb0 ht_b0) (ne_sgl_pair ha0 ha0 hb1 ht_b1)
          (ne_pair_pair ha0 hb0 ht_b0 ha0 hb1 ht_b1 (Or.inr (ne_of_lt hb01))), ?_⟩
      rw [hbiUnion_tri, hvSupp_mk (hmem_sgl ha0),
        hvSupp_mk (hmem_pair ha0 hb0 ht_b0), hvSupp_mk (hmem_pair ha0 hb1 ht_b1)]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    · have ha0_b0 : a0 ≠ b0 := fun h => hb0 (h ▸ ha0)
      have ha1_b0 : a1 ≠ b0 := fun h => hb0 (h ▸ ha1)
      have ht_10 : ∃ t ∈ K'.tets, a1 ∈ tetFinset t ∧ b0 ∈ tetFinset t :=
        ⟨t₀, ht₀, hFsub (mem_tri1 _ _ _), hFsub (mem_tri2 _ _ _)⟩
      refine ⟨card3_of_ne (ne_of_lt h01) ha0_b0 ha1_b0,
        card3_of_ne (ne_sgl_sgl ha0 ha1 (ne_of_lt h01))
          (ne_sgl_pair ha0 ha1 hb0 ht_10) (ne_sgl_pair ha1 ha1 hb0 ht_10), ?_⟩
      rw [hbiUnion_tri, hvSupp_mk (hmem_sgl ha0), hvSupp_mk (hmem_sgl ha1),
        hvSupp_mk (hmem_pair ha1 hb0 ht_10)]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    · have ha0_b0 : a0 ≠ b0 := fun h => hb0 (h ▸ ha0)
      have ha1_b0 : a1 ≠ b0 := fun h => hb0 (h ▸ ha1)
      have ht_00 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b0 ∈ tetFinset t :=
        ⟨t₀, ht₀, hFsub (mem_tri0 _ _ _), hFsub (mem_tri2 _ _ _)⟩
      have ht_10 : ∃ t ∈ K'.tets, a1 ∈ tetFinset t ∧ b0 ∈ tetFinset t :=
        ⟨t₀, ht₀, hFsub (mem_tri1 _ _ _), hFsub (mem_tri2 _ _ _)⟩
      refine ⟨card3_of_ne (ne_of_lt h01) ha0_b0 ha1_b0,
        card3_of_ne (ne_sgl_pair ha0 ha0 hb0 ht_00) (ne_sgl_pair ha0 ha1 hb0 ht_10)
          (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01))), ?_⟩
      rw [hbiUnion_tri, hvSupp_mk (hmem_sgl ha0),
        hvSupp_mk (hmem_pair ha0 hb0 ht_00), hvSupp_mk (hmem_pair ha1 hb0 ht_10)]
      ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

  have filter3_len_eq_one : ∀ {α : Type} (p : α → Bool) (x1 x2 x3 : α),
      ((p x1 = true ∧ p x2 = false ∧ p x3 = false) ∨
       (p x1 = false ∧ p x2 = true ∧ p x3 = false) ∨
       (p x1 = false ∧ p x2 = false ∧ p x3 = true)) →
      ([x1, x2, x3].filter p).length = 1 := by
    intro α p x1 x2 x3 h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp [List.filter, h1, h2, h3]

  have filter3_len_ge_two : ∀ {α : Type} (p : α → Bool) (x1 x2 x3 : α),
      ((p x1 = true ∧ p x2 = true) ∨ (p x2 = true ∧ p x3 = true)) →
      2 ≤ ([x1, x2, x3].filter p).length := by
    intro α p x1 x2 x3 h
    rcases h with ⟨h1, h2⟩ | ⟨h2, h3⟩
    · cases h3 : p x3 <;> simp [List.filter, h1, h2, h3]
    · cases h1 : p x1 <;> simp [List.filter, h1, h2, h3]

  have hCanonPerTet : ∀ {F fb}, IsCanon3Face F fb → ∀ t ∈ K'.tets,
      ((zhTruncTetEmit m K' f' t).filter (fun tV => decide (fb ⊆ tetFinset tV))).length =
      if decide (F ⊆ tetFinset t) then 1 else 0 := by
    intro F fb hCanon t ht
    obtain ⟨hFcard, _, hfSupp_eq⟩ := hCanonProps hCanon
    by_cases hSub : F ⊆ tetFinset t
    · simp only [decide_eq_true hSub, ↓reduceIte]
      rw [hemit_filter_len t fb]
      have hsdiff_card : (tetFinset t \ F).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hSub
        have ht4 := hTetCard t ht
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw_mem : w ∈ tetFinset t \ F := by rw [hw_eq]; exact Finset.mem_singleton_self w
      have hw_in : w ∈ tetFinset t := (Finset.mem_sdiff.mp hw_mem).1
      have hw_notF : w ∉ F := (Finset.mem_sdiff.mp hw_mem).2
      have htet_eq : tetFinset t = insert w F := by
        calc tetFinset t = (tetFinset t \ F) ∪ F := (Finset.sdiff_union_of_subset hSub).symm
          _ = ({w} : Finset (Fin K'.n)) ∪ F := by rw [hw_eq]
          _ = insert w F := Finset.singleton_union w F
      rcases hCanon.2 with
        ⟨a0, a1, a2, ha0, ha1, ha2, h01, h12, hF, rfl⟩ |
        ⟨a0, b0, b1, ha0, hb0, hb1, hb01, hF, rfl⟩ |
        ⟨a0, a1, b0, ha0, ha1, hb0, h01, hF, rfl⟩ |
        ⟨a0, a1, b0, ha0, ha1, hb0, h01, hF, rfl⟩
      · 
        subst hF
        have h02 : a0 < a2 := lt_trans h01 h12
        by_cases hwX : w ∈ X₀
        · have hLB : sortFinset (tetFinset t \ X₀) = [] := by
            refine heq_of_sorted _ [] List.Pairwise.nil (fun v => ?_)
            rw [htet_eq]
            simp only [List.not_mem_nil, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              false_iff, not_and]
            rintro (rfl | rfl | rfl | rfl) hv_notX
            · exact hv_notX hwX
            · exact hv_notX ha0
            · exact hv_notX ha1
            · exact hv_notX ha2
          have hLA_len : (sortFinset (tetFinset t ∩ X₀)).length = 4 := by
            have hs := hlen_sum4 ht
            rw [hLB] at hs; simpa using hs
          obtain ⟨x0, x1, x2, x3, _, _, _, hLA⟩ := sorted_len4 hLA_len (hsort_pw _)
          rw [hLA, hLB]
          have hin_q : ∀ a : Fin K'.n, a ∈ ({a0, a1, a2} : Finset (Fin K'.n)) → a ∈ X₀ →
              mk {a} ∈ tetFinset (mk {x0}, mk {x1}, mk {x2}, mk {x3}) := by
            intro a haF haX
            have ha_mem : a ∈ sortFinset (tetFinset t ∩ X₀) :=
              (hsort_mem _ a).mpr (Finset.mem_inter.mpr ⟨hSub haF, haX⟩)
            rw [hLA] at ha_mem
            rcases List.mem_cons.mp ha_mem with rfl | ha_mem
            · exact mem_tet0 _ _ _ _
            · rcases List.mem_cons.mp ha_mem with rfl | ha_mem
              · exact mem_tet1 _ _ _ _
              · rcases List.mem_cons.mp ha_mem with rfl | ha_mem
                · exact mem_tet2 _ _ _ _
                · rw [List.mem_singleton.mp ha_mem]; exact mem_tet3 _ _ _ _
          have hsub_q : ({mk {a0}, mk {a1}, mk {a2}} : Finset (Fin nV)) ⊆
              tetFinset (mk {x0}, mk {x1}, mk {x2}, mk {x3}) :=
            mk_sub3 (hin_q a0 (mem_tri0 _ _ _) ha0) (hin_q a1 (mem_tri1 _ _ _) ha1)
              (hin_q a2 (mem_tri2 _ _ _) ha2)
          simp only [rawEmit, List.filter, decide_eq_true hsub_q, List.length_singleton]
        · have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, a1, a2] := by
            refine heq_of_sorted _ [a0, a1, a2] (pw3 h01 h12) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha0⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha2⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact False.elim (hwX hvX)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          have hLB : sortFinset (tetFinset t \ X₀) = [w] := by
            refine heq_of_sorted _ [w] (List.pairwise_singleton _ _) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_singleton, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro rfl; exact ⟨Or.inl rfl, hwX⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
              · rfl
              · exact False.elim (hv_notX ha0)
              · exact False.elim (hv_notX ha1)
              · exact False.elim (hv_notX ha2)
          have htw0 : ∃ t' ∈ K'.tets, a0 ∈ tetFinset t' ∧ w ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri0 _ _ _), hw_in⟩
          have htw1 : ∃ t' ∈ K'.tets, a1 ∈ tetFinset t' ∧ w ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri1 _ _ _), hw_in⟩
          have htw2 : ∃ t' ∈ K'.tets, a2 ∈ tetFinset t' ∧ w ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri2 _ _ _), hw_in⟩
          rw [hLA, hLB]
          refine filter3_len_eq_one _ _ _ _ (Or.inl ⟨?_, ?_, ?_⟩)
          · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _))
          · exact decide_eq_false (not_sub_tet (mem_tri2 _ _ _)
              (ne_sgl_sgl ha2 ha0 (ne_of_gt h02)) (ne_sgl_sgl ha2 ha1 (ne_of_gt h12))
              (ne_sgl_pair ha2 ha1 hwX htw1) (ne_sgl_pair ha2 ha2 hwX htw2))
          · exact decide_eq_false (not_sub_tet (mem_tri2 _ _ _)
              (ne_sgl_sgl ha2 ha0 (ne_of_gt h02)) (ne_sgl_pair ha2 ha0 hwX htw0)
              (ne_sgl_pair ha2 ha1 hwX htw1) (ne_sgl_pair ha2 ha2 hwX htw2))
      · 
        subst hF
        by_cases hwX : w ∈ X₀
        · have hwa0 : w ≠ a0 := fun h => hw_notF (by rw [h]; exact mem_tri0 _ _ _)
          have hLB : sortFinset (tetFinset t \ X₀) = [b0, b1] := by
            refine heq_of_sorted _ [b0, b1] (pw2 hb01) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_sdiff,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hb0⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb1⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
              · exact False.elim (hv_notX hwX)
              · exact False.elim (hv_notX ha0)
              · exact Or.inl rfl
              · exact Or.inr rfl
          have ht_wb0 : ∃ t' ∈ K'.tets, w ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
            ⟨t, ht, hw_in, hSub (mem_tri1 _ _ _)⟩
          have ht_wb1 : ∃ t' ∈ K'.tets, w ∈ tetFinset t' ∧ b1 ∈ tetFinset t' :=
            ⟨t, ht, hw_in, hSub (mem_tri2 _ _ _)⟩
          have ht_ab0 : ∃ t' ∈ K'.tets, a0 ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri0 _ _ _), hSub (mem_tri1 _ _ _)⟩
          have ht_ab1 : ∃ t' ∈ K'.tets, a0 ∈ tetFinset t' ∧ b1 ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri0 _ _ _), hSub (mem_tri2 _ _ _)⟩
          rcases lt_or_gt_of_ne hwa0 with hlt | hgt
          · have hLA : sortFinset (tetFinset t ∩ X₀) = [w, a0] := by
              refine heq_of_sorted _ [w, a0] (pw2 hlt) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), ha0⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact False.elim (hb0 hvX)
                · exact False.elim (hb1 hvX)
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
            · exact decide_eq_false (not_sub_tet (mem_tri0 _ _ _)
                (ne_sgl_sgl ha0 hwX hwa0.symm) (ne_sgl_pair ha0 hwX hb0 ht_wb0)
                (ne_sgl_pair ha0 hwX hb1 ht_wb1) (ne_sgl_pair ha0 ha0 hb1 ht_ab1))
            · exact decide_eq_false (not_sub_tet (mem_tri0 _ _ _)
                (ne_sgl_sgl ha0 hwX hwa0.symm) (ne_sgl_pair ha0 hwX hb0 ht_wb0)
                (ne_sgl_pair ha0 ha0 hb0 ht_ab0) (ne_sgl_pair ha0 ha0 hb1 ht_ab1))
            · exact decide_eq_true (mk_sub3 (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))
          · have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, w] := by
              refine heq_of_sorted _ [a0, w] (pw2 hgt) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), ha0⟩
                · exact ⟨Or.inl rfl, hwX⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact False.elim (hb0 hvX)
                · exact False.elim (hb1 hvX)
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inl ⟨?_, ?_, ?_⟩)
            · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _))
            · exact decide_eq_false (not_sub_tet (mem_tri2 _ _ _)
                (ne_pair_sgl ha0 hb1 ht_ab1 ha0)
                (ne_pair_pair ha0 hb1 ht_ab1 ha0 hb0 ht_ab0 (Or.inr (ne_of_gt hb01)))
                (ne_pair_pair ha0 hb1 ht_ab1 hwX hb0 ht_wb0 (Or.inl hwa0.symm))
                (ne_pair_pair ha0 hb1 ht_ab1 hwX hb1 ht_wb1 (Or.inl hwa0.symm)))
            · exact decide_eq_false (not_sub_tet (mem_tri2 _ _ _)
                (ne_pair_sgl ha0 hb1 ht_ab1 ha0) (ne_pair_sgl ha0 hb1 ht_ab1 hwX)
                (ne_pair_pair ha0 hb1 ht_ab1 hwX hb0 ht_wb0 (Or.inl hwa0.symm))
                (ne_pair_pair ha0 hb1 ht_ab1 hwX hb1 ht_wb1 (Or.inl hwa0.symm)))
        · have hLA : sortFinset (tetFinset t ∩ X₀) = [a0] := by
            refine heq_of_sorted _ [a0] (List.pairwise_singleton _ _) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_singleton, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), ha0⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact False.elim (hwX hvX)
              · rfl
              · exact False.elim (hb0 hvX)
              · exact False.elim (hb1 hvX)
          have hLB_len : (sortFinset (tetFinset t \ X₀)).length = 3 := by
            have hs := hlen_sum4 ht
            rw [hLA] at hs; simp only [List.length_singleton] at hs; omega
          obtain ⟨y0, y1, y2, _, _, hLB⟩ := sorted_len3 hLB_len (hsort_pw _)
          rw [hLA, hLB]
          have hin_q : ∀ b : Fin K'.n, b ∈ ({a0, b0, b1} : Finset (Fin K'.n)) → b ∉ X₀ →
              mk {a0, b} ∈ tetFinset (mk {a0}, mk {a0, y0}, mk {a0, y1}, mk {a0, y2}) := by
            intro b hbF hb_notX
            have hb_mem : b ∈ sortFinset (tetFinset t \ X₀) :=
              (hsort_mem _ b).mpr (Finset.mem_sdiff.mpr ⟨hSub hbF, hb_notX⟩)
            rw [hLB] at hb_mem
            rcases List.mem_cons.mp hb_mem with rfl | hb_mem
            · exact mem_tet1 _ _ _ _
            · rcases List.mem_cons.mp hb_mem with rfl | hb_mem
              · exact mem_tet2 _ _ _ _
              · rw [List.mem_singleton.mp hb_mem]; exact mem_tet3 _ _ _ _
          have hsub_q : ({mk {a0}, mk {a0, b0}, mk {a0, b1}} : Finset (Fin nV)) ⊆
              tetFinset (mk {a0}, mk {a0, y0}, mk {a0, y1}, mk {a0, y2}) :=
            mk_sub3 (mem_tet0 _ _ _ _) (hin_q b0 (mem_tri1 _ _ _) hb0)
              (hin_q b1 (mem_tri2 _ _ _) hb1)
          simp only [rawEmit, List.filter, decide_eq_true hsub_q, List.length_singleton]
      · 
        subst hF
        have ht_00 : ∃ t' ∈ K'.tets, a0 ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
          ⟨t, ht, hSub (mem_tri0 _ _ _), hSub (mem_tri2 _ _ _)⟩
        have ht_10 : ∃ t' ∈ K'.tets, a1 ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
          ⟨t, ht, hSub (mem_tri1 _ _ _), hSub (mem_tri2 _ _ _)⟩
        by_cases hwX : w ∈ X₀
        · have hwa0 : w ≠ a0 := fun h => hw_notF (by rw [h]; exact mem_tri0 _ _ _)
          have hwa1 : w ≠ a1 := fun h => hw_notF (by rw [h]; exact mem_tri1 _ _ _)
          have ht_w0 : ∃ t' ∈ K'.tets, w ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
            ⟨t, ht, hw_in, hSub (mem_tri2 _ _ _)⟩
          have hLB : sortFinset (tetFinset t \ X₀) = [b0] := by
            refine heq_of_sorted _ [b0] (List.pairwise_singleton _ _) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_singleton, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb0⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
              · exact False.elim (hv_notX hwX)
              · exact False.elim (hv_notX ha0)
              · exact False.elim (hv_notX ha1)
              · rfl
          rcases lt_or_gt_of_ne hwa0 with hwa0_lt | hwa0_gt
          · have hLA : sortFinset (tetFinset t ∩ X₀) = [w, a0, a1] := by
              refine heq_of_sorted _ [w, a0, a1] (pw3 hwa0_lt h01) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), ha0⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact False.elim (hb0 hvX)
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inl ⟨?_, ?_, ?_⟩)
            · exact decide_eq_true (mk_sub3 (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_sgl_sgl ha1 hwX hwa1.symm) (ne_sgl_sgl ha1 ha0 (ne_of_gt h01))
                (ne_sgl_pair ha1 ha0 hb0 ht_00) (ne_sgl_pair ha1 ha1 hb0 ht_10))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_sgl_sgl ha1 hwX hwa1.symm) (ne_sgl_pair ha1 hwX hb0 ht_w0)
                (ne_sgl_pair ha1 ha0 hb0 ht_00) (ne_sgl_pair ha1 ha1 hb0 ht_10))
          · rcases lt_or_gt_of_ne hwa1 with hwa1_lt | hwa1_gt
            · have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, w, a1] := by
                refine heq_of_sorted _ [a0, w, a1] (pw3 hwa0_gt hwa1_lt) (fun v => ?_)
                rw [htet_eq]
                simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), ha0⟩
                  · exact ⟨Or.inl rfl, hwX⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact False.elim (hb0 hvX)
              rw [hLA, hLB]
              refine filter3_len_eq_one _ _ _ _ (Or.inl ⟨?_, ?_, ?_⟩)
              · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))
              · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                  (ne_sgl_sgl ha1 ha0 (ne_of_gt h01)) (ne_sgl_sgl ha1 hwX hwa1.symm)
                  (ne_sgl_pair ha1 hwX hb0 ht_w0) (ne_sgl_pair ha1 ha1 hb0 ht_10))
              · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                  (ne_sgl_sgl ha1 ha0 (ne_of_gt h01)) (ne_sgl_pair ha1 ha0 hb0 ht_00)
                  (ne_sgl_pair ha1 hwX hb0 ht_w0) (ne_sgl_pair ha1 ha1 hb0 ht_10))
            · have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, a1, w] := by
                refine heq_of_sorted _ [a0, a1, w] (pw3 h01 hwa1_gt) (fun v => ?_)
                rw [htet_eq]
                simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), ha0⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
                  · exact ⟨Or.inl rfl, hwX⟩
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact False.elim (hb0 hvX)
              rw [hLA, hLB]
              refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
              · exact decide_eq_false (not_sub_tet (mem_tri2 _ _ _)
                  (ne_pair_sgl ha1 hb0 ht_10 ha0) (ne_pair_sgl ha1 hb0 ht_10 ha1)
                  (ne_pair_sgl ha1 hb0 ht_10 hwX)
                  (ne_pair_pair ha1 hb0 ht_10 hwX hb0 ht_w0 (Or.inl hwa1.symm)))
              · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _))
              · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                  (ne_sgl_sgl ha1 ha0 (ne_of_gt h01)) (ne_sgl_pair ha1 ha0 hb0 ht_00)
                  (ne_sgl_pair ha1 ha1 hb0 ht_10) (ne_sgl_pair ha1 hwX hb0 ht_w0))
        · have hwb0 : w ≠ b0 := fun h => hw_notF (by rw [h]; exact mem_tri2 _ _ _)
          have ht_0w : ∃ t' ∈ K'.tets, a0 ∈ tetFinset t' ∧ w ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri0 _ _ _), hw_in⟩
          have ht_1w : ∃ t' ∈ K'.tets, a1 ∈ tetFinset t' ∧ w ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri1 _ _ _), hw_in⟩
          have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, a1] := by
            refine heq_of_sorted _ [a0, a1] (pw2 h01) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha0⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact False.elim (hwX hvX)
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hb0 hvX)
          rcases lt_or_gt_of_ne hwb0 with hwb0_lt | hwb0_gt
          · have hLB : sortFinset (tetFinset t \ X₀) = [w, b0] := by
              refine heq_of_sorted _ [w, b0] (pw2 hwb0_lt) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb0⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
                · exact Or.inl rfl
                · exact False.elim (hv_notX ha0)
                · exact False.elim (hv_notX ha1)
                · exact Or.inr rfl
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_sgl_sgl ha1 ha0 (ne_of_gt h01)) (ne_sgl_pair ha1 ha0 hwX ht_0w)
                (ne_sgl_pair ha1 ha0 hb0 ht_00) (ne_sgl_pair ha1 ha1 hb0 ht_10))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_sgl_sgl ha1 ha0 (ne_of_gt h01)) (ne_sgl_pair ha1 ha0 hwX ht_0w)
                (ne_sgl_pair ha1 ha1 hwX ht_1w) (ne_sgl_pair ha1 ha1 hb0 ht_10))
            · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _))
          · have hLB : sortFinset (tetFinset t \ X₀) = [b0, w] := by
              refine heq_of_sorted _ [b0, w] (pw2 hwb0_gt) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb0⟩
                · exact ⟨Or.inl rfl, hwX⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
                · exact Or.inr rfl
                · exact False.elim (hv_notX ha0)
                · exact False.elim (hv_notX ha1)
                · exact Or.inl rfl
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_sgl_sgl ha1 ha0 (ne_of_gt h01)) (ne_sgl_pair ha1 ha0 hb0 ht_00)
                (ne_sgl_pair ha1 ha0 hwX ht_0w) (ne_sgl_pair ha1 ha1 hwX ht_1w))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_sgl_sgl ha1 ha0 (ne_of_gt h01)) (ne_sgl_pair ha1 ha0 hb0 ht_00)
                (ne_sgl_pair ha1 ha1 hb0 ht_10) (ne_sgl_pair ha1 ha1 hwX ht_1w))
            · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _))
      · 
        subst hF
        have ht_00 : ∃ t' ∈ K'.tets, a0 ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
          ⟨t, ht, hSub (mem_tri0 _ _ _), hSub (mem_tri2 _ _ _)⟩
        have ht_10 : ∃ t' ∈ K'.tets, a1 ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
          ⟨t, ht, hSub (mem_tri1 _ _ _), hSub (mem_tri2 _ _ _)⟩
        by_cases hwX : w ∈ X₀
        · have hwa0 : w ≠ a0 := fun h => hw_notF (by rw [h]; exact mem_tri0 _ _ _)
          have hwa1 : w ≠ a1 := fun h => hw_notF (by rw [h]; exact mem_tri1 _ _ _)
          have ht_w0 : ∃ t' ∈ K'.tets, w ∈ tetFinset t' ∧ b0 ∈ tetFinset t' :=
            ⟨t, ht, hw_in, hSub (mem_tri2 _ _ _)⟩
          have hLB : sortFinset (tetFinset t \ X₀) = [b0] := by
            refine heq_of_sorted _ [b0] (List.pairwise_singleton _ _) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_singleton, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb0⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
              · exact False.elim (hv_notX hwX)
              · exact False.elim (hv_notX ha0)
              · exact False.elim (hv_notX ha1)
              · rfl
          rcases lt_or_gt_of_ne hwa0 with hwa0_lt | hwa0_gt
          · have hLA : sortFinset (tetFinset t ∩ X₀) = [w, a0, a1] := by
              refine heq_of_sorted _ [w, a0, a1] (pw3 hwa0_lt h01) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inl rfl), ha0⟩
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact False.elim (hb0 hvX)
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_pair_sgl ha0 hb0 ht_00 hwX) (ne_pair_sgl ha0 hb0 ht_00 ha0)
                (ne_pair_sgl ha0 hb0 ht_00 ha1)
                (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01))))
            · exact decide_eq_true (mk_sub3 (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))
            · exact decide_eq_false (not_sub_tet (mem_tri0 _ _ _)
                (ne_sgl_sgl ha0 hwX hwa0.symm) (ne_sgl_pair ha0 hwX hb0 ht_w0)
                (ne_sgl_pair ha0 ha0 hb0 ht_00) (ne_sgl_pair ha0 ha1 hb0 ht_10))
          · rcases lt_or_gt_of_ne hwa1 with hwa1_lt | hwa1_gt
            · have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, w, a1] := by
                refine heq_of_sorted _ [a0, w, a1] (pw3 hwa0_gt hwa1_lt) (fun v => ?_)
                rw [htet_eq]
                simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), ha0⟩
                  · exact ⟨Or.inl rfl, hwX⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact False.elim (hb0 hvX)
              rw [hLA, hLB]
              refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
              · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                  (ne_pair_sgl ha0 hb0 ht_00 ha0) (ne_pair_sgl ha0 hb0 ht_00 hwX)
                  (ne_pair_sgl ha0 hb0 ht_00 ha1)
                  (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01))))
              · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                  (ne_pair_sgl ha0 hb0 ht_00 ha0) (ne_pair_sgl ha0 hb0 ht_00 hwX)
                  (ne_pair_pair ha0 hb0 ht_00 hwX hb0 ht_w0 (Or.inl hwa0.symm))
                  (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01))))
              · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _))
            · have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, a1, w] := by
                refine heq_of_sorted _ [a0, a1, w] (pw3 h01 hwa1_gt) (fun v => ?_)
                rw [htet_eq]
                simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (rfl | rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), ha0⟩
                  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
                  · exact ⟨Or.inl rfl, hwX⟩
                · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact False.elim (hb0 hvX)
              rw [hLA, hLB]
              refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))
              · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                  (ne_pair_sgl ha0 hb0 ht_00 ha0) (ne_pair_sgl ha0 hb0 ht_00 ha1)
                  (ne_pair_sgl ha0 hb0 ht_00 hwX)
                  (ne_pair_pair ha0 hb0 ht_00 hwX hb0 ht_w0 (Or.inl hwa0.symm)))
              · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                  (ne_pair_sgl ha0 hb0 ht_00 ha0) (ne_pair_sgl ha0 hb0 ht_00 ha1)
                  (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01)))
                  (ne_pair_pair ha0 hb0 ht_00 hwX hb0 ht_w0 (Or.inl hwa0.symm)))
              · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _))
        · have hwb0 : w ≠ b0 := fun h => hw_notF (by rw [h]; exact mem_tri2 _ _ _)
          have ht_0w : ∃ t' ∈ K'.tets, a0 ∈ tetFinset t' ∧ w ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri0 _ _ _), hw_in⟩
          have ht_1w : ∃ t' ∈ K'.tets, a1 ∈ tetFinset t' ∧ w ∈ tetFinset t' :=
            ⟨t, ht, hSub (mem_tri1 _ _ _), hw_in⟩
          have hLA : sortFinset (tetFinset t ∩ X₀) = [a0, a1] := by
            refine heq_of_sorted _ [a0, a1] (pw2 h01) (fun v => ?_)
            rw [htet_eq]
            simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_inter,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), ha0⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha1⟩
            · rintro ⟨rfl | rfl | rfl | rfl, hvX⟩
              · exact False.elim (hwX hvX)
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hb0 hvX)
          rcases lt_or_gt_of_ne hwb0 with hwb0_lt | hwb0_gt
          · have hLB : sortFinset (tetFinset t \ X₀) = [w, b0] := by
              refine heq_of_sorted _ [w, b0] (pw2 hwb0_lt) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hwX⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb0⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
                · exact Or.inl rfl
                · exact False.elim (hv_notX ha0)
                · exact False.elim (hv_notX ha1)
                · exact Or.inr rfl
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inl ⟨?_, ?_, ?_⟩)
            · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_pair_sgl ha0 hb0 ht_00 ha0)
                (ne_pair_pair ha0 hb0 ht_00 ha0 hwX ht_0w (Or.inr hwb0.symm))
                (ne_pair_pair ha0 hb0 ht_00 ha1 hwX ht_1w (Or.inl (ne_of_lt h01)))
                (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01))))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_pair_sgl ha0 hb0 ht_00 ha0) (ne_pair_sgl ha0 hb0 ht_00 ha1)
                (ne_pair_pair ha0 hb0 ht_00 ha1 hwX ht_1w (Or.inl (ne_of_lt h01)))
                (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01))))
          · have hLB : sortFinset (tetFinset t \ X₀) = [b0, w] := by
              refine heq_of_sorted _ [b0, w] (pw2 hwb0_gt) (fun v => ?_)
              rw [htet_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_sdiff,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb0⟩
                · exact ⟨Or.inl rfl, hwX⟩
              · rintro ⟨rfl | rfl | rfl | rfl, hv_notX⟩
                · exact Or.inr rfl
                · exact False.elim (hv_notX ha0)
                · exact False.elim (hv_notX ha1)
                · exact Or.inl rfl
            rw [hLA, hLB]
            refine filter3_len_eq_one _ _ _ _ (Or.inr (Or.inl ⟨?_, ?_, ?_⟩))
            · exact decide_eq_false (not_sub_tet (mem_tri2 _ _ _)
                (ne_pair_sgl ha1 hb0 ht_10 ha0)
                (ne_pair_pair ha1 hb0 ht_10 ha0 hb0 ht_00 (Or.inl (ne_of_gt h01)))
                (ne_pair_pair ha1 hb0 ht_10 ha0 hwX ht_0w (Or.inl (ne_of_gt h01)))
                (ne_pair_pair ha1 hb0 ht_10 ha1 hwX ht_1w (Or.inr hwb0.symm)))
            · exact decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet2 _ _ _ _))
            · exact decide_eq_false (not_sub_tet (mem_tri1 _ _ _)
                (ne_pair_sgl ha0 hb0 ht_00 ha0) (ne_pair_sgl ha0 hb0 ht_00 ha1)
                (ne_pair_pair ha0 hb0 ht_00 ha1 hb0 ht_10 (Or.inl (ne_of_lt h01)))
                (ne_pair_pair ha0 hb0 ht_00 ha1 hwX ht_1w (Or.inl (ne_of_lt h01))))
    · simp only [decide_eq_false hSub, Bool.false_eq_true, ↓reduceIte]
      refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun tV htV => ?_))
      intro hdec
      have hsubV : fb ⊆ tetFinset tV := of_decide_eq_true hdec
      have hsubF : fSupp fb ⊆ tetFinset t := hEmitSuppSub ht htV hsubV
      rw [hfSupp_eq] at hsubF
      exact hSub hsubF

  have hCanonGlobalCount : ∀ {F fb}, IsCanon3Face F fb →
      ((zhTruncTets m K' f').filter (fun tV => decide (fb ⊆ tetFinset tV))).length =
      (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length := by
    intro F fb hCanon
    have hAux : ∀ (L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
        (∀ t ∈ L, t ∈ K'.tets) →
        ((L.flatMap (zhTruncTetEmit m K' f')).filter (fun tV => decide (fb ⊆ tetFinset tV))).length =
        (L.filter (fun t => decide (F ⊆ tetFinset t))).length := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t ts ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append,
          hCanonPerTet hCanon t (hL t List.mem_cons_self),
          ih (fun t' ht' => hL t' (List.mem_cons_of_mem t ht'))]
        cases hdec : decide (F ⊆ tetFinset t) <;> simp [List.filter, hdec] <;> omega
    exact hAux K'.tets (fun t ht => ht)

  have hCanonBdryIff : ∀ {F fb}, IsCanon3Face F fb →
      (V.isBdryFace fb ↔ K'.isBdryFace F) := by
    intro F fb hCanon
    obtain ⟨hFcard, hfbcard, _⟩ := hCanonProps hCanon
    unfold ZHLoopMan3.isBdryFace
    change (fb.card = 3 ∧
      ((zhTruncTets m K' f').filter (fun tV => decide (fb ⊆ tetFinset tV))).length = 1) ↔
      (F.card = 3 ∧ (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length = 1)
    rw [hfbcard, hFcard, hCanonGlobalCount hCanon]

  have hMemOldBdryV : ∀ {fb : Finset (Fin nV)},
      fb ∈ zhTruncOldBdry m K' f' ↔ V.isBdryFace fb ∧ fSupp fb ∈ K'.oldBdry := by
    intro fb
    unfold zhTruncOldBdry
    rw [Finset.mem_toList, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ZHLoopMan3.isBdryFace, and_assoc]
    exact Iff.rfl

  
  have hFwdOldBdry : ∀ {F : Finset (Fin K'.n)},
      F ∈ K'.oldBdry → (F ∩ X₀).Nonempty →
      ∃ fb ∈ zhTruncOldBdry m K' f', ∀ a ∈ F ∩ X₀, mk {a} ∈ fb := by
    intro F hFold hne
    have hBdryF : K'.isBdryFace F := (hOldBdryK F hFold).1
    have hFcard : F.card = 3 := hBdryF.1
    have hflen : (K'.tets.filter (fun t => decide (F ⊆ tetFinset t))).length = 1 := hBdryF.2
    have hfilt_ne : K'.tets.filter (fun t => decide (F ⊆ tetFinset t)) ≠ [] := by
      intro hnil; rw [hnil] at hflen; simp at hflen
    obtain ⟨t₀, ht₀_filt⟩ := List.exists_mem_of_ne_nil _ hfilt_ne
    have ht₀ : t₀ ∈ K'.tets := (List.mem_filter.mp ht₀_filt).1
    have hFt₀ : F ⊆ tetFinset t₀ := of_decide_eq_true (List.mem_filter.mp ht₀_filt).2
    let L_FA := sortFinset (F ∩ X₀)
    let L_FB := sortFinset (F \ X₀)
    have hFA_in : ∀ a ∈ L_FA, a ∈ F ∧ a ∈ X₀ := fun a ha =>
      Finset.mem_inter.mp ((hsort_mem _ a).mp ha)
    have hFB_in : ∀ b ∈ L_FB, b ∈ F ∧ b ∉ X₀ := fun b hb =>
      Finset.mem_sdiff.mp ((hsort_mem _ b).mp hb)
    have hsum3 : L_FA.length + L_FB.length = 3 := by
      dsimp only [L_FA, L_FB]
      rw [hsort_len, hsort_len, Finset.card_inter_add_card_sdiff, hFcard]
    have hpos : 0 < L_FA.length := by
      dsimp only [L_FA]; rw [hsort_len]; exact Finset.card_pos.mpr hne
    have hcases3 : (L_FA.length = 1 ∧ L_FB.length = 2) ∨
        (L_FA.length = 2 ∧ L_FB.length = 1) ∨
        (L_FA.length = 3 ∧ L_FB.length = 0) := by omega
    rcases hcases3 with ⟨h1, h2⟩ | ⟨h2, h1⟩ | ⟨h3, h0⟩
    · obtain ⟨a0, ha0⟩ := sorted_len1 h1
      obtain ⟨b0, b1, hb01, hb⟩ := sorted_len2 h2 (hsort_pw _)
      have ha0_p := hFA_in a0 (by rw [ha0]; simp)
      have hb0_p := hFB_in b0 (by rw [hb]; simp)
      have hb1_p := hFB_in b1 (by rw [hb]; simp)
      have hFeq : F = {a0, b0, b1} := by
        ext v
        constructor
        · intro hv
          by_cases hvX : v ∈ X₀
          · have hvA : v ∈ L_FA := (hsort_mem _ v).mpr (Finset.mem_inter.mpr ⟨hv, hvX⟩)
            rw [ha0] at hvA; rw [List.mem_singleton.mp hvA]; exact mem_tri0 _ _ _
          · have hvB : v ∈ L_FB := (hsort_mem _ v).mpr (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
            rw [hb] at hvB
            rcases List.mem_cons.mp hvB with rfl | hvB
            · exact mem_tri1 _ _ _
            · rw [List.mem_singleton.mp hvB]; exact mem_tri2 _ _ _
        · intro hv
          rcases tri_cases hv with rfl | rfl | rfl
          · exact ha0_p.1
          · exact hb0_p.1
          · exact hb1_p.1
      let fb : Finset (Fin nV) := {mk {a0}, mk {a0, b0}, mk {a0, b1}}
      have hCan : IsCanon3Face F fb :=
        ⟨⟨t₀, ht₀, hFt₀⟩, Or.inr (Or.inl ⟨a0, b0, b1, ha0_p.2, hb0_p.2, hb1_p.2, hb01, hFeq, rfl⟩)⟩
      refine ⟨fb, hMemOldBdryV.mpr ⟨(hCanonBdryIff hCan).mpr hBdryF, ?_⟩, ?_⟩
      · rw [(hCanonProps hCan).2.2]; exact hFold
      · intro a ha_in
        have ha_mem : a ∈ L_FA := (hsort_mem _ a).mpr ha_in
        rw [ha0] at ha_mem; rw [List.mem_singleton.mp ha_mem]; exact mem_tri0 _ _ _
    · obtain ⟨a0, a1, h01, ha⟩ := sorted_len2 h2 (hsort_pw _)
      obtain ⟨b0, hb⟩ := sorted_len1 h1
      have ha0_p := hFA_in a0 (by rw [ha]; simp)
      have ha1_p := hFA_in a1 (by rw [ha]; simp)
      have hb0_p := hFB_in b0 (by rw [hb]; simp)
      have hFeq : F = {a0, a1, b0} := by
        ext v
        constructor
        · intro hv
          by_cases hvX : v ∈ X₀
          · have hvA : v ∈ L_FA := (hsort_mem _ v).mpr (Finset.mem_inter.mpr ⟨hv, hvX⟩)
            rw [ha] at hvA
            rcases List.mem_cons.mp hvA with rfl | hvA
            · exact mem_tri0 _ _ _
            · rw [List.mem_singleton.mp hvA]; exact mem_tri1 _ _ _
          · have hvB : v ∈ L_FB := (hsort_mem _ v).mpr (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
            rw [hb] at hvB; rw [List.mem_singleton.mp hvB]; exact mem_tri2 _ _ _
        · intro hv
          rcases tri_cases hv with rfl | rfl | rfl
          · exact ha0_p.1
          · exact ha1_p.1
          · exact hb0_p.1
      let fb : Finset (Fin nV) := {mk {a0}, mk {a1}, mk {a1, b0}}
      have hCan : IsCanon3Face F fb :=
        ⟨⟨t₀, ht₀, hFt₀⟩, Or.inr (Or.inr (Or.inl ⟨a0, a1, b0, ha0_p.2, ha1_p.2, hb0_p.2, h01, hFeq, rfl⟩))⟩
      refine ⟨fb, hMemOldBdryV.mpr ⟨(hCanonBdryIff hCan).mpr hBdryF, ?_⟩, ?_⟩
      · rw [(hCanonProps hCan).2.2]; exact hFold
      · intro a ha_in
        have ha_mem : a ∈ L_FA := (hsort_mem _ a).mpr ha_in
        rw [ha] at ha_mem
        rcases List.mem_cons.mp ha_mem with rfl | ha_mem
        · exact mem_tri0 _ _ _
        · rw [List.mem_singleton.mp ha_mem]; exact mem_tri1 _ _ _
    · obtain ⟨a0, a1, a2, h01, h12, ha⟩ := sorted_len3 h3 (hsort_pw _)
      have hb : L_FB = [] := List.eq_nil_of_length_eq_zero h0
      have ha0_p := hFA_in a0 (by rw [ha]; simp)
      have ha1_p := hFA_in a1 (by rw [ha]; simp)
      have ha2_p := hFA_in a2 (by rw [ha]; simp)
      have hFeq : F = {a0, a1, a2} := by
        ext v
        constructor
        · intro hv
          by_cases hvX : v ∈ X₀
          · have hvA : v ∈ L_FA := (hsort_mem _ v).mpr (Finset.mem_inter.mpr ⟨hv, hvX⟩)
            rw [ha] at hvA
            rcases List.mem_cons.mp hvA with rfl | hvA
            · exact mem_tri0 _ _ _
            · rcases List.mem_cons.mp hvA with rfl | hvA
              · exact mem_tri1 _ _ _
              · rw [List.mem_singleton.mp hvA]; exact mem_tri2 _ _ _
          · have hvB : v ∈ L_FB := (hsort_mem _ v).mpr (Finset.mem_sdiff.mpr ⟨hv, hvX⟩)
            rw [hb] at hvB; cases hvB
        · intro hv
          rcases tri_cases hv with rfl | rfl | rfl
          · exact ha0_p.1
          · exact ha1_p.1
          · exact ha2_p.1
      let fb : Finset (Fin nV) := {mk {a0}, mk {a1}, mk {a2}}
      have hCan : IsCanon3Face F fb :=
        ⟨⟨t₀, ht₀, hFt₀⟩, Or.inl ⟨a0, a1, a2, ha0_p.2, ha1_p.2, ha2_p.2, h01, h12, hFeq, rfl⟩⟩
      refine ⟨fb, hMemOldBdryV.mpr ⟨(hCanonBdryIff hCan).mpr hBdryF, ?_⟩, ?_⟩
      · rw [(hCanonProps hCan).2.2]; exact hFold
      · intro a ha_in
        have ha_mem : a ∈ L_FA := (hsort_mem _ a).mpr ha_in
        rw [ha] at ha_mem
        rcases List.mem_cons.mp ha_mem with rfl | ha_mem
        · exact mem_tri0 _ _ _
        · rcases List.mem_cons.mp ha_mem with rfl | ha_mem
          · exact mem_tri1 _ _ _
          · rw [List.mem_singleton.mp ha_mem]; exact mem_tri2 _ _ _

  have hD3_V : ∀ u : GridVert m, isGridBdryVert m u → ∃ fb ∈ V.oldBdry, f_V u ∈ fb := by
    intro u hu
    obtain ⟨F, hFold, hfu⟩ := hD3_K u hu
    have hfu_in : f' u ∈ F ∩ X₀ := Finset.mem_inter.mpr ⟨hfu, hf'_in_X0 u⟩
    obtain ⟨fb, hfb_old, hall⟩ := hFwdOldBdry hFold ⟨f' u, hfu_in⟩
    exact ⟨fb, hfb_old, hall (f' u) hfu_in⟩

  have hPairLiftOldBdry : ∀ (u₁ u₂ : GridVert m),
      (∃ F ∈ K'.oldBdry, ({f' u₁, f' u₂} : Finset (Fin K'.n)) ⊆ F) →
      ∃ fb ∈ V.oldBdry, ({f_V u₁, f_V u₂} : Finset (Fin V.n)) ⊆ fb := by
    rintro u₁ u₂ ⟨F, hFold, hsub⟩
    have h1_in : f' u₁ ∈ F ∩ X₀ :=
      Finset.mem_inter.mpr ⟨hsub (Finset.mem_insert_self _ _), hf'_in_X0 u₁⟩
    have h2_in : f' u₂ ∈ F ∩ X₀ :=
      Finset.mem_inter.mpr ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hf'_in_X0 u₂⟩
    obtain ⟨fb, hfb_old, hall⟩ := hFwdOldBdry hFold ⟨f' u₁, h1_in⟩
    exact ⟨fb, hfb_old, mk_sub2 (hall (f' u₁) h1_in) (hall (f' u₂) h2_in)⟩

  have hD4_V : ∀ (ix : ℕ) (hix1 : ix + 1 < 2 * m + 1),
      (∃ fb ∈ V.oldBdry, ({f_V (⟨ix, by omega⟩, ⟨0, by omega⟩),
        f_V (⟨ix + 1, hix1⟩, ⟨0, by omega⟩)} : Finset (Fin V.n)) ⊆ fb) ∧
      (∃ fb ∈ V.oldBdry, ({f_V (⟨ix, by omega⟩, ⟨2 * m, by omega⟩),
        f_V (⟨ix + 1, hix1⟩, ⟨2 * m, by omega⟩)} : Finset (Fin V.n)) ⊆ fb) := by
    intro ix hix1
    obtain ⟨hbot, htop⟩ := hD4_K ix hix1
    exact ⟨hPairLiftOldBdry _ _ hbot, hPairLiftOldBdry _ _ htop⟩

  have hD5_V : ∀ (iy : ℕ) (hiy1 : iy + 1 < 2 * m + 1),
      (∃ fb ∈ V.oldBdry, ({f_V (⟨0, by omega⟩, ⟨iy, by omega⟩),
        f_V (⟨0, by omega⟩, ⟨iy + 1, hiy1⟩)} : Finset (Fin V.n)) ⊆ fb) ∧
      (∃ fb ∈ V.oldBdry, ({f_V (⟨2 * m, by omega⟩, ⟨iy, by omega⟩),
        f_V (⟨2 * m, by omega⟩, ⟨iy + 1, hiy1⟩)} : Finset (Fin V.n)) ⊆ fb) := by
    intro iy hiy1
    obtain ⟨hleft, hright⟩ := hD5_K iy hiy1
    exact ⟨hPairLiftOldBdry _ _ hleft, hPairLiftOldBdry _ _ hright⟩

  
  have flatMap_filter_ge : ∀ {α β : Type} (L : List α) (emit : α → List β) (p : β → Bool) (x : α),
      x ∈ L → ((emit x).filter p).length ≤ ((L.flatMap emit).filter p).length := by
    intro α β L emit p x hx
    induction L with
    | nil => cases hx
    | cons y ys ih =>
      rw [List.flatMap_cons, List.filter_append, List.length_append]
      rcases List.mem_cons.mp hx with rfl | hx_ys
      · omega
      · have hle := ih hx_ys; omega

  have not_all_pair_supp : ∀ {u_g : GridVert m} {a1 b1 a2 b2 a3 b3 : Fin K'.n},
      a1 ∈ X₀ → b1 ∉ X₀ → (∃ t ∈ K'.tets, a1 ∈ tetFinset t ∧ b1 ∈ tetFinset t) →
      a2 ∈ X₀ → b2 ∉ X₀ → (∃ t ∈ K'.tets, a2 ∈ tetFinset t ∧ b2 ∈ tetFinset t) →
      a3 ∈ X₀ → b3 ∉ X₀ → (∃ t ∈ K'.tets, a3 ∈ tetFinset t ∧ b3 ∈ tetFinset t) →
      f_V u_g ∉ ({mk {a1, b1}, mk {a2, b2}, mk {a3, b3}} : Finset (Fin nV)) := by
    intro u_g a1 b1 a2 b2 a3 b3 ha1 hb1 ht1 ha2 hb2 ht2 ha3 hb3 ht3 hmem
    have hfuX : f' u_g ∈ X₀ := hf'_in_X0 u_g
    rcases tri_cases hmem with h1 | h2 | h3
    · exact ne_sgl_pair hfuX ha1 hb1 ht1 h1
    · exact ne_sgl_pair hfuX ha2 hb2 ht2 h2
    · exact ne_sgl_pair hfuX ha3 hb3 ht3 h3

  have hD6_V : ∀ fb : Finset (Fin V.n), V.isBdryFace fb →
      (∃ u : GridVert m, isGridBdryVert m u ∧ f_V u ∈ fb) →
      fb ∈ V.oldBdry ∧ V.baseMap '' (simplexCarrier V.n fb) ⊆ O_B := by
    rintro fb ⟨hfb_card, hfb_len⟩ ⟨u_g, hu_bdry, hfu_fb⟩
    have hfilt_ne : (zhTruncTets m K' f').filter (fun tV => decide (fb ⊆ tetFinset tV)) ≠ [] := by
      intro hnil; rw [hnil] at hfb_len; simp at hfb_len
    obtain ⟨tV₀, htV₀_filt⟩ := List.exists_mem_of_ne_nil _ hfilt_ne
    have htV₀_mem : tV₀ ∈ zhTruncTets m K' f' := (List.mem_filter.mp htV₀_filt).1
    have hfb_sub_tV₀ : fb ⊆ tetFinset tV₀ := of_decide_eq_true (List.mem_filter.mp htV₀_filt).2
    obtain ⟨t₀, ht₀, htV₀_emit⟩ := List.mem_flatMap.mp htV₀_mem
    have hloc_le1 : ((rawEmit (sortFinset (tetFinset t₀ ∩ X₀)) (sortFinset (tetFinset t₀ \ X₀))).filter
        (fun q => decide (fb ⊆ tetFinset q))).length ≤ 1 := by
      rw [← hemit_filter_len t₀ fb, ← hfb_len]
      exact flatMap_filter_ge K'.tets (zhTruncTetEmit m K' f') _ t₀ ht₀
    rw [hemit_eq t₀] at htV₀_emit
    obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp htV₀_emit
    rw [htet_ori] at hfb_sub_tV₀
    
    have hex_canon : ∃ F : Finset (Fin K'.n), IsCanon3Face F fb := by
      let L_A := sortFinset (tetFinset t₀ ∩ X₀)
      let L_B := sortFinset (tetFinset t₀ \ X₀)
      have hsum : L_A.length + L_B.length = 4 := hlen_sum4 ht₀
      have hA_in : ∀ a ∈ L_A, a ∈ tetFinset t₀ ∧ a ∈ X₀ := fun a ha =>
        Finset.mem_inter.mp ((hsort_mem _ a).mp ha)
      have hB_in : ∀ b ∈ L_B, b ∈ tetFinset t₀ ∧ b ∉ X₀ := fun b hb =>
        Finset.mem_sdiff.mp ((hsort_mem _ b).mp hb)
      have hcases : (L_A.length = 0) ∨
          (L_A.length = 1 ∧ L_B.length = 3) ∨
          (L_A.length = 2 ∧ L_B.length = 2) ∨
          (L_A.length = 3 ∧ L_B.length = 1) ∨
          (L_A.length = 4 ∧ L_B.length = 0) := by omega
      rcases hcases with h0 | ⟨h1, h3⟩ | ⟨h2, h2'⟩ | ⟨h3, h1⟩ | ⟨h4, h0⟩
      · have hLA : L_A = [] := List.eq_nil_of_length_eq_zero h0
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [hLA] at hq_mem; simp [rawEmit] at hq_mem
      · 
        obtain ⟨a0, ha0⟩ := sorted_len1 h1
        obtain ⟨b0, b1, b2, hb01, hb12, hb⟩ := sorted_len3 h3 (hsort_pw _)
        have hb02 : b0 < b2 := lt_trans hb01 hb12
        have ha0_p := hA_in a0 (by rw [ha0]; simp)
        have hb0_p := hB_in b0 (by rw [hb]; simp)
        have hb1_p := hB_in b1 (by rw [hb]; simp)
        have hb2_p := hB_in b2 (by rw [hb]; simp)
        have ht_0 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b0 ∈ tetFinset t := ⟨t₀, ht₀, ha0_p.1, hb0_p.1⟩
        have ht_1 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b1 ∈ tetFinset t := ⟨t₀, ht₀, ha0_p.1, hb1_p.1⟩
        have ht_2 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b2 ∈ tetFinset t := ⟨t₀, ht₀, ha0_p.1, hb2_p.1⟩
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [ha0, hb] at hq_mem
        rw [List.mem_singleton.mp hq_mem] at hfb_sub_tV₀
        rcases sub3_of_tet4
            (ne_sgl_pair ha0_p.2 ha0_p.2 hb0_p.2 ht_0)
            (ne_sgl_pair ha0_p.2 ha0_p.2 hb1_p.2 ht_1)
            (ne_sgl_pair ha0_p.2 ha0_p.2 hb2_p.2 ht_2)
            (ne_pair_pair ha0_p.2 hb0_p.2 ht_0 ha0_p.2 hb1_p.2 ht_1 (Or.inr (ne_of_lt hb01)))
            (ne_pair_pair ha0_p.2 hb0_p.2 ht_0 ha0_p.2 hb2_p.2 ht_2 (Or.inr (ne_of_lt hb02)))
            (ne_pair_pair ha0_p.2 hb1_p.2 ht_1 ha0_p.2 hb2_p.2 ht_2 (Or.inr (ne_of_lt hb12)))
            hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
        · exact ⟨{a0, b0, b1}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 hb0_p.1 hb1_p.1⟩,
            Or.inr (Or.inl ⟨a0, b0, b1, ha0_p.2, hb0_p.2, hb1_p.2, hb01, rfl, rfl⟩)⟩
        · exact ⟨{a0, b0, b2}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 hb0_p.1 hb2_p.1⟩,
            Or.inr (Or.inl ⟨a0, b0, b2, ha0_p.2, hb0_p.2, hb2_p.2, hb02, rfl, rfl⟩)⟩
        · exact ⟨{a0, b1, b2}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 hb1_p.1 hb2_p.1⟩,
            Or.inr (Or.inl ⟨a0, b1, b2, ha0_p.2, hb1_p.2, hb2_p.2, hb12, rfl, rfl⟩)⟩
        · exact False.elim (not_all_pair_supp ha0_p.2 hb0_p.2 ht_0
            ha0_p.2 hb1_p.2 ht_1 ha0_p.2 hb2_p.2 ht_2 hfu_fb)
      · 
        obtain ⟨a0, a1, ha01, ha⟩ := sorted_len2 h2 (hsort_pw _)
        obtain ⟨b0, b1, hb01, hb⟩ := sorted_len2 h2' (hsort_pw _)
        have ha0_p := hA_in a0 (by rw [ha]; simp)
        have ha1_p := hA_in a1 (by rw [ha]; simp)
        have hb0_p := hB_in b0 (by rw [hb]; simp)
        have hb1_p := hB_in b1 (by rw [hb]; simp)
        have ht00 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b0 ∈ tetFinset t := ⟨t₀, ht₀, ha0_p.1, hb0_p.1⟩
        have ht01 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b1 ∈ tetFinset t := ⟨t₀, ht₀, ha0_p.1, hb1_p.1⟩
        have ht10 : ∃ t ∈ K'.tets, a1 ∈ tetFinset t ∧ b0 ∈ tetFinset t := ⟨t₀, ht₀, ha1_p.1, hb0_p.1⟩
        have ht11 : ∃ t ∈ K'.tets, a1 ∈ tetFinset t ∧ b1 ∈ tetFinset t := ⟨t₀, ht₀, ha1_p.1, hb1_p.1⟩
        change ((rawEmit L_A L_B).filter (fun r => decide (fb ⊆ tetFinset r))).length ≤ 1 at hloc_le1
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [ha, hb] at hq_mem hloc_le1
        rcases mem_list3 hq_mem with rfl | rfl | rfl
        · 
          rcases sub3_of_tet4
              (ne_sgl_pair ha0_p.2 ha0_p.2 hb0_p.2 ht00)
              (ne_sgl_pair ha0_p.2 ha0_p.2 hb1_p.2 ht01)
              (ne_sgl_pair ha0_p.2 ha1_p.2 hb1_p.2 ht11)
              (ne_pair_pair ha0_p.2 hb0_p.2 ht00 ha0_p.2 hb1_p.2 ht01 (Or.inr (ne_of_lt hb01)))
              (ne_pair_pair ha0_p.2 hb0_p.2 ht00 ha1_p.2 hb1_p.2 ht11 (Or.inl (ne_of_lt ha01)))
              (ne_pair_pair ha0_p.2 hb1_p.2 ht01 ha1_p.2 hb1_p.2 ht11 (Or.inl (ne_of_lt ha01)))
              hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a0, b0, b1}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 hb0_p.1 hb1_p.1⟩,
              Or.inr (Or.inl ⟨a0, b0, b1, ha0_p.2, hb0_p.2, hb1_p.2, hb01, rfl, rfl⟩)⟩
          · exfalso
            have hge2 : 2 ≤ (([ (mk {a0}, mk {a0, b0}, mk {a0, b1}, mk {a1, b1}),
                (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a1, b1}),
                (mk {a0}, mk {a1}, mk {a1, b0}, mk {a1, b1}) ]).filter
                (fun r => decide (({mk {a0}, mk {a0, b0}, mk {a1, b1}} : Finset (Fin nV)) ⊆ tetFinset r))).length :=
              filter3_len_ge_two _ _ _ _ (Or.inl
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exact ⟨{a0, a1, b1}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 hb1_p.1⟩,
              Or.inr (Or.inr (Or.inr ⟨a0, a1, b1, ha0_p.2, ha1_p.2, hb1_p.2, ha01, rfl, rfl⟩))⟩
          · exact False.elim (not_all_pair_supp ha0_p.2 hb0_p.2 ht00
              ha0_p.2 hb1_p.2 ht01 ha1_p.2 hb1_p.2 ht11 hfu_fb)
        · 
          rcases sub3_of_tet4
              (ne_sgl_pair ha0_p.2 ha0_p.2 hb0_p.2 ht00)
              (ne_sgl_pair ha0_p.2 ha1_p.2 hb0_p.2 ht10)
              (ne_sgl_pair ha0_p.2 ha1_p.2 hb1_p.2 ht11)
              (ne_pair_pair ha0_p.2 hb0_p.2 ht00 ha1_p.2 hb0_p.2 ht10 (Or.inl (ne_of_lt ha01)))
              (ne_pair_pair ha0_p.2 hb0_p.2 ht00 ha1_p.2 hb1_p.2 ht11 (Or.inl (ne_of_lt ha01)))
              (ne_pair_pair ha1_p.2 hb0_p.2 ht10 ha1_p.2 hb1_p.2 ht11 (Or.inr (ne_of_lt hb01)))
              hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a0, a1, b0}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inr ⟨a0, a1, b0, ha0_p.2, ha1_p.2, hb0_p.2, ha01, rfl, rfl⟩))⟩
          · exfalso
            have hge2 := filter3_len_ge_two
              (fun r => decide (({mk {a0}, mk {a0, b0}, mk {a1, b1}} : Finset (Fin nV)) ⊆ tetFinset r))
              (mk {a0}, mk {a0, b0}, mk {a0, b1}, mk {a1, b1})
              (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a1, b1})
              (mk {a0}, mk {a1}, mk {a1, b0}, mk {a1, b1})
              (Or.inl
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exfalso
            have hge2 := filter3_len_ge_two
              (fun r => decide (({mk {a0}, mk {a1, b0}, mk {a1, b1}} : Finset (Fin nV)) ⊆ tetFinset r))
              (mk {a0}, mk {a0, b0}, mk {a0, b1}, mk {a1, b1})
              (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a1, b1})
              (mk {a0}, mk {a1}, mk {a1, b0}, mk {a1, b1})
              (Or.inr
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exact False.elim (not_all_pair_supp ha0_p.2 hb0_p.2 ht00
              ha1_p.2 hb0_p.2 ht10 ha1_p.2 hb1_p.2 ht11 hfu_fb)
        · 
          rcases sub3_of_tet4
              (ne_sgl_sgl ha0_p.2 ha1_p.2 (ne_of_lt ha01))
              (ne_sgl_pair ha0_p.2 ha1_p.2 hb0_p.2 ht10)
              (ne_sgl_pair ha0_p.2 ha1_p.2 hb1_p.2 ht11)
              (ne_sgl_pair ha1_p.2 ha1_p.2 hb0_p.2 ht10)
              (ne_sgl_pair ha1_p.2 ha1_p.2 hb1_p.2 ht11)
              (ne_pair_pair ha1_p.2 hb0_p.2 ht10 ha1_p.2 hb1_p.2 ht11 (Or.inr (ne_of_lt hb01)))
              hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a0, a1, b0}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inl ⟨a0, a1, b0, ha0_p.2, ha1_p.2, hb0_p.2, ha01, rfl, rfl⟩))⟩
          · exact ⟨{a0, a1, b1}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 hb1_p.1⟩,
              Or.inr (Or.inr (Or.inl ⟨a0, a1, b1, ha0_p.2, ha1_p.2, hb1_p.2, ha01, rfl, rfl⟩))⟩
          · exfalso
            have hge2 := filter3_len_ge_two
              (fun r => decide (({mk {a0}, mk {a1, b0}, mk {a1, b1}} : Finset (Fin nV)) ⊆ tetFinset r))
              (mk {a0}, mk {a0, b0}, mk {a0, b1}, mk {a1, b1})
              (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a1, b1})
              (mk {a0}, mk {a1}, mk {a1, b0}, mk {a1, b1})
              (Or.inr
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exact ⟨{a1, b0, b1}, ⟨t₀, ht₀, mk_sub3 ha1_p.1 hb0_p.1 hb1_p.1⟩,
              Or.inr (Or.inl ⟨a1, b0, b1, ha1_p.2, hb0_p.2, hb1_p.2, hb01, rfl, rfl⟩)⟩
      · 
        obtain ⟨a0, a1, a2, ha01, ha12, ha⟩ := sorted_len3 h3 (hsort_pw _)
        obtain ⟨b0, hb⟩ := sorted_len1 h1
        have ha02 : a0 < a2 := lt_trans ha01 ha12
        have ha0_p := hA_in a0 (by rw [ha]; simp)
        have ha1_p := hA_in a1 (by rw [ha]; simp)
        have ha2_p := hA_in a2 (by rw [ha]; simp)
        have hb0_p := hB_in b0 (by rw [hb]; simp)
        have ht0 : ∃ t ∈ K'.tets, a0 ∈ tetFinset t ∧ b0 ∈ tetFinset t := ⟨t₀, ht₀, ha0_p.1, hb0_p.1⟩
        have ht1 : ∃ t ∈ K'.tets, a1 ∈ tetFinset t ∧ b0 ∈ tetFinset t := ⟨t₀, ht₀, ha1_p.1, hb0_p.1⟩
        have ht2 : ∃ t ∈ K'.tets, a2 ∈ tetFinset t ∧ b0 ∈ tetFinset t := ⟨t₀, ht₀, ha2_p.1, hb0_p.1⟩
        change ((rawEmit L_A L_B).filter (fun r => decide (fb ⊆ tetFinset r))).length ≤ 1 at hloc_le1
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [ha, hb] at hq_mem hloc_le1
        rcases mem_list3 hq_mem with rfl | rfl | rfl
        · 
          rcases sub3_of_tet4
              (ne_sgl_sgl ha0_p.2 ha1_p.2 (ne_of_lt ha01))
              (ne_sgl_sgl ha0_p.2 ha2_p.2 (ne_of_lt ha02))
              (ne_sgl_pair ha0_p.2 ha2_p.2 hb0_p.2 ht2)
              (ne_sgl_sgl ha1_p.2 ha2_p.2 (ne_of_lt ha12))
              (ne_sgl_pair ha1_p.2 ha2_p.2 hb0_p.2 ht2)
              (ne_sgl_pair ha2_p.2 ha2_p.2 hb0_p.2 ht2)
              hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a0, a1, a2}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 ha2_p.1⟩,
              Or.inl ⟨a0, a1, a2, ha0_p.2, ha1_p.2, ha2_p.2, ha01, ha12, rfl, rfl⟩⟩
          · exfalso
            have hge2 := filter3_len_ge_two
              (fun r => decide (({mk {a0}, mk {a1}, mk {a2, b0}} : Finset (Fin nV)) ⊆ tetFinset r))
              (mk {a0}, mk {a1}, mk {a2}, mk {a2, b0})
              (mk {a0}, mk {a1}, mk {a1, b0}, mk {a2, b0})
              (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a2, b0})
              (Or.inl
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exact ⟨{a0, a2, b0}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha2_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inl ⟨a0, a2, b0, ha0_p.2, ha2_p.2, hb0_p.2, ha02, rfl, rfl⟩))⟩
          · exact ⟨{a1, a2, b0}, ⟨t₀, ht₀, mk_sub3 ha1_p.1 ha2_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inl ⟨a1, a2, b0, ha1_p.2, ha2_p.2, hb0_p.2, ha12, rfl, rfl⟩))⟩
        · 
          rcases sub3_of_tet4
              (ne_sgl_sgl ha0_p.2 ha1_p.2 (ne_of_lt ha01))
              (ne_sgl_pair ha0_p.2 ha1_p.2 hb0_p.2 ht1)
              (ne_sgl_pair ha0_p.2 ha2_p.2 hb0_p.2 ht2)
              (ne_sgl_pair ha1_p.2 ha1_p.2 hb0_p.2 ht1)
              (ne_sgl_pair ha1_p.2 ha2_p.2 hb0_p.2 ht2)
              (ne_pair_pair ha1_p.2 hb0_p.2 ht1 ha2_p.2 hb0_p.2 ht2 (Or.inl (ne_of_lt ha12)))
              hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a0, a1, b0}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inl ⟨a0, a1, b0, ha0_p.2, ha1_p.2, hb0_p.2, ha01, rfl, rfl⟩))⟩
          · exfalso
            have hge2 := filter3_len_ge_two
              (fun r => decide (({mk {a0}, mk {a1}, mk {a2, b0}} : Finset (Fin nV)) ⊆ tetFinset r))
              (mk {a0}, mk {a1}, mk {a2}, mk {a2, b0})
              (mk {a0}, mk {a1}, mk {a1, b0}, mk {a2, b0})
              (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a2, b0})
              (Or.inl
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet1 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exfalso
            have hge2 := filter3_len_ge_two
              (fun r => decide (({mk {a0}, mk {a1, b0}, mk {a2, b0}} : Finset (Fin nV)) ⊆ tetFinset r))
              (mk {a0}, mk {a1}, mk {a2}, mk {a2, b0})
              (mk {a0}, mk {a1}, mk {a1, b0}, mk {a2, b0})
              (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a2, b0})
              (Or.inr
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exact ⟨{a1, a2, b0}, ⟨t₀, ht₀, mk_sub3 ha1_p.1 ha2_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inr ⟨a1, a2, b0, ha1_p.2, ha2_p.2, hb0_p.2, ha12, rfl, rfl⟩))⟩
        · 
          rcases sub3_of_tet4
              (ne_sgl_pair ha0_p.2 ha0_p.2 hb0_p.2 ht0)
              (ne_sgl_pair ha0_p.2 ha1_p.2 hb0_p.2 ht1)
              (ne_sgl_pair ha0_p.2 ha2_p.2 hb0_p.2 ht2)
              (ne_pair_pair ha0_p.2 hb0_p.2 ht0 ha1_p.2 hb0_p.2 ht1 (Or.inl (ne_of_lt ha01)))
              (ne_pair_pair ha0_p.2 hb0_p.2 ht0 ha2_p.2 hb0_p.2 ht2 (Or.inl (ne_of_lt ha02)))
              (ne_pair_pair ha1_p.2 hb0_p.2 ht1 ha2_p.2 hb0_p.2 ht2 (Or.inl (ne_of_lt ha12)))
              hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
          · exact ⟨{a0, a1, b0}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inr ⟨a0, a1, b0, ha0_p.2, ha1_p.2, hb0_p.2, ha01, rfl, rfl⟩))⟩
          · exact ⟨{a0, a2, b0}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha2_p.1 hb0_p.1⟩,
              Or.inr (Or.inr (Or.inr ⟨a0, a2, b0, ha0_p.2, ha2_p.2, hb0_p.2, ha02, rfl, rfl⟩))⟩
          · exfalso
            have hge2 := filter3_len_ge_two
              (fun r => decide (({mk {a0}, mk {a1, b0}, mk {a2, b0}} : Finset (Fin nV)) ⊆ tetFinset r))
              (mk {a0}, mk {a1}, mk {a2}, mk {a2, b0})
              (mk {a0}, mk {a1}, mk {a1, b0}, mk {a2, b0})
              (mk {a0}, mk {a0, b0}, mk {a1, b0}, mk {a2, b0})
              (Or.inr
                ⟨decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _)),
                 decide_eq_true (mk_sub3 (mem_tet0 _ _ _ _) (mem_tet2 _ _ _ _) (mem_tet3 _ _ _ _))⟩)
            have h21 : 2 ≤ 1 := Nat.le_trans hge2 hloc_le1; omega
          · exact False.elim (not_all_pair_supp ha0_p.2 hb0_p.2 ht0
              ha1_p.2 hb0_p.2 ht1 ha2_p.2 hb0_p.2 ht2 hfu_fb)
      · 
        obtain ⟨a0, a1, a2, a3, ha01, ha12, ha23, ha⟩ := sorted_len4 h4 (hsort_pw _)
        have hb : L_B = [] := List.eq_nil_of_length_eq_zero h0
        have ha02 : a0 < a2 := lt_trans ha01 ha12
        have ha03 : a0 < a3 := lt_trans ha02 ha23
        have ha13 : a1 < a3 := lt_trans ha12 ha23
        have ha0_p := hA_in a0 (by rw [ha]; simp)
        have ha1_p := hA_in a1 (by rw [ha]; simp)
        have ha2_p := hA_in a2 (by rw [ha]; simp)
        have ha3_p := hA_in a3 (by rw [ha]; simp)
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [ha, hb] at hq_mem
        rw [List.mem_singleton.mp hq_mem] at hfb_sub_tV₀
        rcases sub3_of_tet4
            (ne_sgl_sgl ha0_p.2 ha1_p.2 (ne_of_lt ha01))
            (ne_sgl_sgl ha0_p.2 ha2_p.2 (ne_of_lt ha02))
            (ne_sgl_sgl ha0_p.2 ha3_p.2 (ne_of_lt ha03))
            (ne_sgl_sgl ha1_p.2 ha2_p.2 (ne_of_lt ha12))
            (ne_sgl_sgl ha1_p.2 ha3_p.2 (ne_of_lt ha13))
            (ne_sgl_sgl ha2_p.2 ha3_p.2 (ne_of_lt ha23))
            hfb_card hfb_sub_tV₀ with rfl | rfl | rfl | rfl
        · exact ⟨{a0, a1, a2}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 ha2_p.1⟩,
            Or.inl ⟨a0, a1, a2, ha0_p.2, ha1_p.2, ha2_p.2, ha01, ha12, rfl, rfl⟩⟩
        · exact ⟨{a0, a1, a3}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha1_p.1 ha3_p.1⟩,
            Or.inl ⟨a0, a1, a3, ha0_p.2, ha1_p.2, ha3_p.2, ha01, ha13, rfl, rfl⟩⟩
        · exact ⟨{a0, a2, a3}, ⟨t₀, ht₀, mk_sub3 ha0_p.1 ha2_p.1 ha3_p.1⟩,
            Or.inl ⟨a0, a2, a3, ha0_p.2, ha2_p.2, ha3_p.2, ha02, ha23, rfl, rfl⟩⟩
        · exact ⟨{a1, a2, a3}, ⟨t₀, ht₀, mk_sub3 ha1_p.1 ha2_p.1 ha3_p.1⟩,
            Or.inl ⟨a1, a2, a3, ha1_p.2, ha2_p.2, ha3_p.2, ha12, ha23, rfl, rfl⟩⟩

    obtain ⟨F, hCan⟩ := hex_canon
    have hfSupp_F : fSupp fb = F := (hCanonProps hCan).2.2
    have hBdryV : V.isBdryFace fb := ⟨hfb_card, hfb_len⟩
    have hBdryK : K'.isBdryFace F := (hCanonBdryIff hCan).mp hBdryV
    have hfu_in_F : f' u_g ∈ F := by
      rw [← hfSupp_F]
      exact Finset.mem_biUnion.mpr ⟨f_V u_g, hfu_fb, by rw [hvSupp_fV u_g]; exact Finset.mem_singleton_self _⟩
    obtain ⟨hF_old, hF_OB⟩ := hD6_K F hBdryK ⟨u_g, hu_bdry, hfu_in_F⟩
    refine ⟨hMemOldBdryV.mpr ⟨hBdryV, by rwa [hfSupp_F]⟩, ?_⟩
    rintro y ⟨w, ⟨hw_nonneg, hw_sum1, hw_supp⟩, rfl⟩
    let z : Fin K'.n → ℝ := zhTruncInclusion m K' f' w
    have hz_carr : z ∈ simplexCarrier K'.n F := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        change 0 ≤ ∑ u : Fin nV, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)
        refine Finset.sum_nonneg (fun u _ => mul_nonneg (hw_nonneg u) ?_)
        split_ifs
        · exact inv_nonneg.mpr (Nat.cast_nonneg _)
        · exact le_rfl
      · change (∑ i : Fin K'.n, ∑ u : Fin nV,
            w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = 1
        rw [Finset.sum_comm]
        have h_inner : ∀ u : Fin nV,
            (∑ i : Fin K'.n, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = w u := by
          intro u
          rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            nsmul_eq_mul, mul_inv_cancel₀ (hvSupp_card_ne_zero u), mul_one]
        simp_rw [h_inner]
        exact hw_sum1
      · intro i hi_notF
        change (∑ u : Fin nV, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) = 0
        refine Finset.sum_eq_zero (fun u _ => ?_)
        by_cases hufb : u ∈ fb
        · have hi_not_u : i ∉ vSupp u := fun hiu =>
            hi_notF (by rw [← hfSupp_F]; exact Finset.mem_biUnion.mpr ⟨u, hufb, hiu⟩)
          simp only [hi_not_u, ↓reduceIte, mul_zero]
        · rw [hw_supp u hufb, zero_mul]
    have hBaseEq : K'.baseMap z = V.baseMap w := by
      unfold ZHLoopMan3.baseMap
      change (∑ i : Fin K'.n,
          (∑ u : Fin nV, w u * (if i ∈ vSupp u then ((vSupp u).card : ℝ)⁻¹ else 0)) • K'.baseVert i) =
        ∑ u : Fin nV, w u • ((vSupp u).card : ℝ)⁻¹ • ∑ i ∈ vSupp u, K'.baseVert i
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp_rw [mul_smul, ← Finset.smul_sum, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum]
    rw [← hBaseEq]
    exact hF_OB ⟨z, hz_carr, rfl⟩

  
  
  
  have hGridPush : ∀ {a b : Fin K'.n}, IsGridEdge f' a b → IsGridEdge f_V (mk {a}) (mk {b}) := by
    rintro a b ⟨ix, iy, hix1, hiy1, htri⟩
    refine ⟨ix, iy, hix1, hiy1, ?_⟩
    rcases htri with hlo | hup
    · left
      refine mk_sub2 ?_ ?_
      · rcases tri_cases (hlo (Finset.mem_insert_self a _)) with ha | ha | ha <;>
          [ (change mk {a} ∈ _; rw [ha]; exact mem_tri0 _ _ _);
            (change mk {a} ∈ _; rw [ha]; exact mem_tri1 _ _ _);
            (change mk {a} ∈ _; rw [ha]; exact mem_tri2 _ _ _) ]
      · rcases tri_cases (hlo (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) with hb | hb | hb <;>
          [ (change mk {b} ∈ _; rw [hb]; exact mem_tri0 _ _ _);
            (change mk {b} ∈ _; rw [hb]; exact mem_tri1 _ _ _);
            (change mk {b} ∈ _; rw [hb]; exact mem_tri2 _ _ _) ]
    · right
      refine mk_sub2 ?_ ?_
      · rcases tri_cases (hup (Finset.mem_insert_self a _)) with ha | ha | ha <;>
          [ (change mk {a} ∈ _; rw [ha]; exact mem_tri0 _ _ _);
            (change mk {a} ∈ _; rw [ha]; exact mem_tri1 _ _ _);
            (change mk {a} ∈ _; rw [ha]; exact mem_tri2 _ _ _) ]
      · rcases tri_cases (hup (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) with hb | hb | hb <;>
          [ (change mk {b} ∈ _; rw [hb]; exact mem_tri0 _ _ _);
            (change mk {b} ∈ _; rw [hb]; exact mem_tri1 _ _ _);
            (change mk {b} ∈ _; rw [hb]; exact mem_tri2 _ _ _) ]

  have hCochain : ∀ ε : Fin V.n → Fin V.n → ZMod 2,
      IsZHZMod2Cocycle1 V ε →
      (∃ s_X : Fin V.n → ZMod 2, ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a) →
      ∃ φ : Fin V.n → ZMod 2,
        ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u := by
    rintro ε ⟨hCoc_diag, hCoc_symm, hCoc_tri⟩ ⟨s_X, hs_X⟩
    let π_X : Fin nV → Fin nV := fun w => mk (vSupp w ∩ X₀)
    let h_hom : Fin nV → ZMod 2 := fun w => ε (π_X w) w
    let φ : Fin nV → ZMod 2 := fun w => s_X (π_X w) + h_hom w
    have hπ_sgl : ∀ {a : Fin K'.n}, a ∈ X₀ → π_X (mk {a}) = mk {a} ∧ h_hom (mk {a}) = 0 := by
      intro a ha
      have hπ : π_X (mk {a}) = mk {a} := by
        dsimp only [π_X]
        rw [hvSupp_mk (hmem_sgl ha), Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)]
      exact ⟨hπ, by dsimp only [h_hom]; rw [hπ, hCoc_diag]⟩
    have hπ_pair : ∀ {a b : Fin K'.n},
        a ∈ X₀ → b ∉ X₀ → (∃ t ∈ K'.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t) →
        π_X (mk {a, b}) = mk {a} ∧ h_hom (mk {a, b}) = ε (mk {a}) (mk {a, b}) := by
      intro a b ha hb ht
      have h_inter : ({a, b} : Finset (Fin K'.n)) ∩ X₀ = {a} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hxX⟩
          · rfl
          · exact False.elim (hb hxX)
        · rintro rfl
          exact ⟨Or.inl rfl, ha⟩
      have hπ : π_X (mk {a, b}) = mk {a} := by
        dsimp only [π_X]
        rw [hvSupp_mk (hmem_pair ha hb ht), h_inter]
      exact ⟨hπ, by dsimp only [h_hom]; rw [hπ]⟩
    have hZ2_tri : ∀ {tV}, tV ∈ zhTruncTets m K' f' → ∀ {x y z : Fin nV},
        x ∈ tetFinset tV → y ∈ tetFinset tV → z ∈ tetFinset tV →
        ε x z = ε x y + ε y z := by
      intro tV htV x y z hx hy hz
      have h0 : ε x y + ε y z + ε x z = 0 := hCoc_tri tV htV x hx y hy z hz
      calc ε x z = (ε x y + ε y z + ε x z) + (ε x y + ε y z) := by
            have hr : (ε x y + ε y z + ε x z) + (ε x y + ε y z) =
                (ε x y + ε x y) + (ε y z + ε y z) + ε x z := by ring
            rw [hr, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]
        _ = 0 + (ε x y + ε y z) := by rw [h0]
        _ = ε x y + ε y z := zero_add _
    have hZ2_base : ∀ {tV}, tV ∈ zhTruncTets m K' f' → ∀ {o x y : Fin nV},
        o ∈ tetFinset tV → x ∈ tetFinset tV → y ∈ tetFinset tV →
        ε x y = ε o x + ε o y := by
      intro tV htV o x y ho hx hy
      rw [hZ2_tri htV hx ho hy, hCoc_symm x o]

    refine ⟨φ, ?_⟩
    intro tV htV u hu v hv
    obtain ⟨t, ht, htV_emit⟩ := List.mem_flatMap.mp htV
    rw [hemit_eq t] at htV_emit
    obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp htV_emit
    rw [htet_ori] at hu hv
    let L_A := sortFinset (tetFinset t ∩ X₀)
    let L_B := sortFinset (tetFinset t \ X₀)
    have hsum : L_A.length + L_B.length = 4 := hlen_sum4 ht
    have hA_inter : ∀ a ∈ L_A, a ∈ tetFinset t ∩ X₀ := fun a ha => (hsort_mem _ a).mp ha
    have hB_in : ∀ b ∈ L_B, b ∈ tetFinset t ∧ b ∉ X₀ := fun b hb =>
      Finset.mem_sdiff.mp ((hsort_mem _ b).mp hb)
    have hori_in_V : ∀ {q'}, q' ∈ rawEmit L_A L_B →
        zhTruncOrientByTet m K' f' t q' ∈ zhTruncTets m K' f' := fun hq' =>
      List.mem_flatMap.mpr ⟨t, ht, by rw [hemit_eq t]; exact List.mem_map_of_mem hq'⟩

    
    have hLocalDecomp : ∃ (a0 : Fin K'.n) (q_top : Fin nV × Fin nV × Fin nV × Fin nV),
        a0 ∈ tetFinset t ∩ X₀ ∧
        mk {a0} ∈ tetFinset q ∧
        q_top ∈ rawEmit L_A L_B ∧
        mk {a0} ∈ tetFinset q_top ∧
        (∀ w ∈ tetFinset q,
          (∃ aw ∈ tetFinset t ∩ X₀, π_X w = mk {aw} ∧ mk {aw} ∈ tetFinset q_top) ∧
          ε (mk {a0}) w = ε (mk {a0}) (π_X w) + h_hom w) := by
      have hsgl_id : ∀ (a0 a : Fin K'.n) (q_top : Fin nV × Fin nV × Fin nV × Fin nV),
          a ∈ tetFinset t ∩ X₀ → mk {a} ∈ tetFinset q_top →
          (∃ aw ∈ tetFinset t ∩ X₀, π_X (mk {a}) = mk {aw} ∧ mk {aw} ∈ tetFinset q_top) ∧
          ε (mk {a0}) (mk {a}) = ε (mk {a0}) (π_X (mk {a})) + h_hom (mk {a}) := by
        intro a0 a q_top ha hmem_top
        obtain ⟨hπ, hh⟩ := hπ_sgl (Finset.mem_inter.mp ha).2
        exact ⟨⟨a, ha, hπ, hmem_top⟩, by rw [hπ, hh, add_zero]⟩
      have hpair0_id : ∀ (a0 b : Fin K'.n) (q_top : Fin nV × Fin nV × Fin nV × Fin nV),
          a0 ∈ tetFinset t ∩ X₀ → b ∈ tetFinset t ∧ b ∉ X₀ → mk {a0} ∈ tetFinset q_top →
          (∃ aw ∈ tetFinset t ∩ X₀, π_X (mk {a0, b}) = mk {aw} ∧ mk {aw} ∈ tetFinset q_top) ∧
          ε (mk {a0}) (mk {a0, b}) = ε (mk {a0}) (π_X (mk {a0, b})) + h_hom (mk {a0, b}) := by
        intro a0 b q_top ha0 hb hmem_top
        have ha0_p := Finset.mem_inter.mp ha0
        obtain ⟨hπ, hh⟩ := hπ_pair ha0_p.2 hb.2 ⟨t, ht, ha0_p.1, hb.1⟩
        exact ⟨⟨a0, ha0, hπ, hmem_top⟩, by rw [hπ, hh, hCoc_diag, zero_add]⟩
      have hcases : (L_A.length = 0) ∨
          (L_A.length = 1 ∧ L_B.length = 3) ∨
          (L_A.length = 2 ∧ L_B.length = 2) ∨
          (L_A.length = 3 ∧ L_B.length = 1) ∨
          (L_A.length = 4 ∧ L_B.length = 0) := by omega
      rcases hcases with h0 | ⟨h1, h3⟩ | ⟨h2, h2'⟩ | ⟨h3, h1⟩ | ⟨h4, h0⟩
      · have hLA : L_A = [] := List.eq_nil_of_length_eq_zero h0
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [hLA] at hq_mem; simp [rawEmit] at hq_mem
      · 
        obtain ⟨a0, ha0⟩ := sorted_len1 h1
        obtain ⟨b0, b1, b2, _, _, hb⟩ := sorted_len3 h3 (hsort_pw _)
        have ha0_in : a0 ∈ tetFinset t ∩ X₀ := hA_inter a0 (by rw [ha0]; simp)
        have hb0_p := hB_in b0 (by rw [hb]; simp)
        have hb1_p := hB_in b1 (by rw [hb]; simp)
        have hb2_p := hB_in b2 (by rw [hb]; simp)
        let q0 := (mk {a0}, mk {a0, b0}, mk {a0, b1}, mk {a0, b2})
        have hq0_raw : q0 ∈ rawEmit L_A L_B := by
          rw [ha0, hb]; exact List.mem_singleton_self _
        have hq_eq : q = q0 := by
          change q ∈ rawEmit L_A L_B at hq_mem
          rw [ha0, hb] at hq_mem; exact List.mem_singleton.mp hq_mem
        refine ⟨a0, q0, ha0_in, by rw [hq_eq]; exact mem_tet0 _ _ _ _, hq0_raw, mem_tet0 _ _ _ _, ?_⟩
        intro w hw
        rw [hq_eq] at hw
        rcases tet_cases hw with rfl | rfl | rfl | rfl
        · exact hsgl_id a0 a0 q0 ha0_in (mem_tet0 _ _ _ _)
        · exact hpair0_id a0 b0 q0 ha0_in hb0_p (mem_tet0 _ _ _ _)
        · exact hpair0_id a0 b1 q0 ha0_in hb1_p (mem_tet0 _ _ _ _)
        · exact hpair0_id a0 b2 q0 ha0_in hb2_p (mem_tet0 _ _ _ _)
      · 
        obtain ⟨a0, a1, _, ha⟩ := sorted_len2 h2 (hsort_pw _)
        obtain ⟨b0, b1, _, hb⟩ := sorted_len2 h2' (hsort_pw _)
        have ha0_in : a0 ∈ tetFinset t ∩ X₀ := hA_inter a0 (by rw [ha]; simp)
        have ha1_in : a1 ∈ tetFinset t ∩ X₀ := hA_inter a1 (by rw [ha]; simp)
        have ha1_p := Finset.mem_inter.mp ha1_in
        have hb0_p := hB_in b0 (by rw [hb]; simp)
        have hb1_p := hB_in b1 (by rw [hb]; simp)
        let T3 := (mk {a0}, mk {a1}, mk {a1, b0}, mk {a1, b1})
        have hT3_raw : T3 ∈ rawEmit L_A L_B := by
          rw [ha, hb]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        have hT3_V : zhTruncOrientByTet m K' f' t T3 ∈ zhTruncTets m K' f' := hori_in_V hT3_raw
        have hm10_id : (∃ aw ∈ tetFinset t ∩ X₀, π_X (mk {a1, b0}) = mk {aw} ∧ mk {aw} ∈ tetFinset T3) ∧
            ε (mk {a0}) (mk {a1, b0}) = ε (mk {a0}) (π_X (mk {a1, b0})) + h_hom (mk {a1, b0}) := by
          obtain ⟨hπ, hh⟩ := hπ_pair ha1_p.2 hb0_p.2 ⟨t, ht, ha1_p.1, hb0_p.1⟩
          refine ⟨⟨a1, ha1_in, hπ, mem_tet1 _ _ _ _⟩, ?_⟩
          rw [hπ, hh]
          exact hZ2_tri hT3_V
            (by rw [htet_ori]; exact mem_tet0 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet1 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet2 _ _ _ _)
        have hm11_id : (∃ aw ∈ tetFinset t ∩ X₀, π_X (mk {a1, b1}) = mk {aw} ∧ mk {aw} ∈ tetFinset T3) ∧
            ε (mk {a0}) (mk {a1, b1}) = ε (mk {a0}) (π_X (mk {a1, b1})) + h_hom (mk {a1, b1}) := by
          obtain ⟨hπ, hh⟩ := hπ_pair ha1_p.2 hb1_p.2 ⟨t, ht, ha1_p.1, hb1_p.1⟩
          refine ⟨⟨a1, ha1_in, hπ, mem_tet1 _ _ _ _⟩, ?_⟩
          rw [hπ, hh]
          exact hZ2_tri hT3_V
            (by rw [htet_ori]; exact mem_tet0 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet1 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet3 _ _ _ _)
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [ha, hb] at hq_mem
        rcases mem_list3 hq_mem with rfl | rfl | rfl
        · refine ⟨a0, T3, ha0_in, mem_tet0 _ _ _ _, hT3_raw, mem_tet0 _ _ _ _, ?_⟩
          intro w hw
          rcases tet_cases hw with rfl | rfl | rfl | rfl
          · exact hsgl_id a0 a0 T3 ha0_in (mem_tet0 _ _ _ _)
          · exact hpair0_id a0 b0 T3 ha0_in hb0_p (mem_tet0 _ _ _ _)
          · exact hpair0_id a0 b1 T3 ha0_in hb1_p (mem_tet0 _ _ _ _)
          · exact hm11_id
        · refine ⟨a0, T3, ha0_in, mem_tet0 _ _ _ _, hT3_raw, mem_tet0 _ _ _ _, ?_⟩
          intro w hw
          rcases tet_cases hw with rfl | rfl | rfl | rfl
          · exact hsgl_id a0 a0 T3 ha0_in (mem_tet0 _ _ _ _)
          · exact hpair0_id a0 b0 T3 ha0_in hb0_p (mem_tet0 _ _ _ _)
          · exact hm10_id
          · exact hm11_id
        · refine ⟨a0, T3, ha0_in, mem_tet0 _ _ _ _, hT3_raw, mem_tet0 _ _ _ _, ?_⟩
          intro w hw
          rcases tet_cases hw with rfl | rfl | rfl | rfl
          · exact hsgl_id a0 a0 T3 ha0_in (mem_tet0 _ _ _ _)
          · exact hsgl_id a0 a1 T3 ha1_in (mem_tet1 _ _ _ _)
          · exact hm10_id
          · exact hm11_id
      · 
        obtain ⟨a0, a1, a2, _, _, ha⟩ := sorted_len3 h3 (hsort_pw _)
        obtain ⟨b0, hb⟩ := sorted_len1 h1
        have ha0_in : a0 ∈ tetFinset t ∩ X₀ := hA_inter a0 (by rw [ha]; simp)
        have ha1_in : a1 ∈ tetFinset t ∩ X₀ := hA_inter a1 (by rw [ha]; simp)
        have ha2_in : a2 ∈ tetFinset t ∩ X₀ := hA_inter a2 (by rw [ha]; simp)
        have ha1_p := Finset.mem_inter.mp ha1_in
        have ha2_p := Finset.mem_inter.mp ha2_in
        have hb0_p := hB_in b0 (by rw [hb]; simp)
        let P1 := (mk {a0}, mk {a1}, mk {a2}, mk {a2, b0})
        let P2 := (mk {a0}, mk {a1}, mk {a1, b0}, mk {a2, b0})
        have hP1_raw : P1 ∈ rawEmit L_A L_B := by
          rw [ha, hb]; exact List.mem_cons_self
        have hP2_raw : P2 ∈ rawEmit L_A L_B := by
          rw [ha, hb]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hP1_V : zhTruncOrientByTet m K' f' t P1 ∈ zhTruncTets m K' f' := hori_in_V hP1_raw
        have hP2_V : zhTruncOrientByTet m K' f' t P2 ∈ zhTruncTets m K' f' := hori_in_V hP2_raw
        have hm1_id : (∃ aw ∈ tetFinset t ∩ X₀, π_X (mk {a1, b0}) = mk {aw} ∧ mk {aw} ∈ tetFinset P1) ∧
            ε (mk {a0}) (mk {a1, b0}) = ε (mk {a0}) (π_X (mk {a1, b0})) + h_hom (mk {a1, b0}) := by
          obtain ⟨hπ, hh⟩ := hπ_pair ha1_p.2 hb0_p.2 ⟨t, ht, ha1_p.1, hb0_p.1⟩
          refine ⟨⟨a1, ha1_in, hπ, mem_tet1 _ _ _ _⟩, ?_⟩
          rw [hπ, hh]
          exact hZ2_tri hP2_V
            (by rw [htet_ori]; exact mem_tet0 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet1 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet2 _ _ _ _)
        have hm2_id : (∃ aw ∈ tetFinset t ∩ X₀, π_X (mk {a2, b0}) = mk {aw} ∧ mk {aw} ∈ tetFinset P1) ∧
            ε (mk {a0}) (mk {a2, b0}) = ε (mk {a0}) (π_X (mk {a2, b0})) + h_hom (mk {a2, b0}) := by
          obtain ⟨hπ, hh⟩ := hπ_pair ha2_p.2 hb0_p.2 ⟨t, ht, ha2_p.1, hb0_p.1⟩
          refine ⟨⟨a2, ha2_in, hπ, mem_tet2 _ _ _ _⟩, ?_⟩
          rw [hπ, hh]
          exact hZ2_tri hP1_V
            (by rw [htet_ori]; exact mem_tet0 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet2 _ _ _ _)
            (by rw [htet_ori]; exact mem_tet3 _ _ _ _)
        change q ∈ rawEmit L_A L_B at hq_mem
        rw [ha, hb] at hq_mem
        rcases mem_list3 hq_mem with rfl | rfl | rfl
        · refine ⟨a0, P1, ha0_in, mem_tet0 _ _ _ _, hP1_raw, mem_tet0 _ _ _ _, ?_⟩
          intro w hw
          rcases tet_cases hw with rfl | rfl | rfl | rfl
          · exact hsgl_id a0 a0 P1 ha0_in (mem_tet0 _ _ _ _)
          · exact hsgl_id a0 a1 P1 ha1_in (mem_tet1 _ _ _ _)
          · exact hsgl_id a0 a2 P1 ha2_in (mem_tet2 _ _ _ _)
          · exact hm2_id
        · refine ⟨a0, P1, ha0_in, mem_tet0 _ _ _ _, hP1_raw, mem_tet0 _ _ _ _, ?_⟩
          intro w hw
          rcases tet_cases hw with rfl | rfl | rfl | rfl
          · exact hsgl_id a0 a0 P1 ha0_in (mem_tet0 _ _ _ _)
          · exact hsgl_id a0 a1 P1 ha1_in (mem_tet1 _ _ _ _)
          · exact hm1_id
          · exact hm2_id
        · refine ⟨a0, P1, ha0_in, mem_tet0 _ _ _ _, hP1_raw, mem_tet0 _ _ _ _, ?_⟩
          intro w hw
          rcases tet_cases hw with rfl | rfl | rfl | rfl
          · exact hsgl_id a0 a0 P1 ha0_in (mem_tet0 _ _ _ _)
          · exact hpair0_id a0 b0 P1 ha0_in hb0_p (mem_tet0 _ _ _ _)
          · exact hm1_id
          · exact hm2_id
      · 
        obtain ⟨a0, a1, a2, a3, _, _, _, ha⟩ := sorted_len4 h4 (hsort_pw _)
        have hb : L_B = [] := List.eq_nil_of_length_eq_zero h0
        have ha0_in : a0 ∈ tetFinset t ∩ X₀ := hA_inter a0 (by rw [ha]; simp)
        have ha1_in : a1 ∈ tetFinset t ∩ X₀ := hA_inter a1 (by rw [ha]; simp)
        have ha2_in : a2 ∈ tetFinset t ∩ X₀ := hA_inter a2 (by rw [ha]; simp)
        have ha3_in : a3 ∈ tetFinset t ∩ X₀ := hA_inter a3 (by rw [ha]; simp)
        let q0 := (mk {a0}, mk {a1}, mk {a2}, mk {a3})
        have hq0_raw : q0 ∈ rawEmit L_A L_B := by
          rw [ha, hb]; exact List.mem_singleton_self _
        have hq_eq : q = q0 := by
          change q ∈ rawEmit L_A L_B at hq_mem
          rw [ha, hb] at hq_mem; exact List.mem_singleton.mp hq_mem
        refine ⟨a0, q0, ha0_in, by rw [hq_eq]; exact mem_tet0 _ _ _ _, hq0_raw, mem_tet0 _ _ _ _, ?_⟩
        intro w hw
        rw [hq_eq] at hw
        rcases tet_cases hw with rfl | rfl | rfl | rfl
        · exact hsgl_id a0 a0 q0 ha0_in (mem_tet0 _ _ _ _)
        · exact hsgl_id a0 a1 q0 ha1_in (mem_tet1 _ _ _ _)
        · exact hsgl_id a0 a2 q0 ha2_in (mem_tet2 _ _ _ _)
        · exact hsgl_id a0 a3 q0 ha3_in (mem_tet3 _ _ _ _)

    obtain ⟨a0, q_top, _, ha0_q, hq_top_raw, ha0_top, hDecomp⟩ := hLocalDecomp
    obtain ⟨⟨au, hau, hπ_u, hmem_u_top⟩, hε_u⟩ := hDecomp u hu
    obtain ⟨⟨av, hav, hπ_v, hmem_v_top⟩, hε_v⟩ := hDecomp v hv
    have htV_again : zhTruncOrientByTet m K' f' t q ∈ zhTruncTets m K' f' := hori_in_V hq_mem
    have ht_top_V : zhTruncOrientByTet m K' f' t q_top ∈ zhTruncTets m K' f' := hori_in_V hq_top_raw
    have hbase_tV : ε u v = ε (mk {a0}) u + ε (mk {a0}) v :=
      hZ2_base htV_again (by rw [htet_ori]; exact ha0_q)
        (by rw [htet_ori]; exact hu) (by rw [htet_ori]; exact hv)
    have hbase_top : ε (π_X u) (π_X v) = ε (mk {a0}) (π_X u) + ε (mk {a0}) (π_X v) :=
      hZ2_base ht_top_V (by rw [htet_ori]; exact ha0_top)
        (by rw [htet_ori]; rw [hπ_u]; exact hmem_u_top)
        (by rw [htet_ori]; rw [hπ_v]; exact hmem_v_top)
    obtain ⟨hau_t, hau_X⟩ := Finset.mem_inter.mp hau
    obtain ⟨hav_t, hav_X⟩ := Finset.mem_inter.mp hav
    obtain ⟨gu, _, hgu⟩ := Finset.mem_image.mp hau_X
    obtain ⟨gv, _, hgv⟩ := Finset.mem_image.mp hav_X
    have hEdge_K : IsGridEdge f' au av := hFull t ht au hau_t av hav_t ⟨gu, hgu⟩ ⟨gv, hgv⟩
    have hEdge_V : IsGridEdge f_V (π_X u) (π_X v) := by
      rw [hπ_u, hπ_v]; exact hGridPush hEdge_K
    have hsX_uv : ε (π_X u) (π_X v) = s_X (π_X v) - s_X (π_X u) := hs_X (π_X u) (π_X v) hEdge_V
    rw [hbase_tV, hε_u, hε_v]
    calc (ε (mk {a0}) (π_X u) + h_hom u) + (ε (mk {a0}) (π_X v) + h_hom v)
        = (ε (mk {a0}) (π_X u) + ε (mk {a0}) (π_X v)) + h_hom u + h_hom v := by ring
      _ = ε (π_X u) (π_X v) + h_hom u + h_hom v := by rw [← hbase_top]
      _ = (s_X (π_X v) - s_X (π_X u)) + h_hom u + h_hom v := by rw [hsX_uv]
      _ = φ v - φ u := by
          dsimp only [φ]
          rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
          ring

  
  
  
  exact ⟨⟨hD1_K, hD2_V, hD3_V, hD4_V, hD5_V, hD6_V, hD7_V⟩, hSingEq, hCochain⟩


theorem zh_truncated_derived_nhd_and_cochain_retraction : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (m : ℕ) (K' : ZHLoopMan3 N_base) (f' : GridVert m → Fin K'.n),
      IsValidZHLoopMan3 M_carr M_bdry K' →
      IsValidZHGridDiskMap O_B M_bdry m K' f' →
      (∀ t ∈ K'.tets, ∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t,
        (∃ u : GridVert m, f' u = a) →
        (∃ v : GridVert m, f' v = b) →
        IsGridEdge f' a b) →
      ∃ (V : ZHLoopMan3 N_base) (ι₂ : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ))
        (f_V : GridVert m → Fin V.n),
        IsValidZHLoopMan3 M_carr M_bdry V ∧
        IsZHSubmanifoldInclusion V K' ι₂ ∧
        IsValidZHGridDiskMap O_B M_bdry m V f_V ∧
        gridSingComplexity m f_V = gridSingComplexity m f' ∧
        (∀ ε : Fin V.n → Fin V.n → ZMod 2,
          IsZHZMod2Cocycle1 V ε →
          (∃ s_X : Fin V.n → ZMod 2,
            ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a) →
          ∃ φ : Fin V.n → ZMod 2,
            ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u) :=
by
  intro N_base M_carr M_bdry O_B m K' f' hValid hDisk hFull
  let V : ZHLoopMan3 N_base := zhTruncMan m K' f'
  let ι₂ : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) := zhTruncInclusion m K' f'
  let f_V : GridVert m → Fin V.n := zhTruncDiskMap m K' f'
  obtain ⟨hZH1, hZH2, hZH3, hZH4, hZH5, hZH6a, hZH7, hZH10, hZH12⟩ :=
    zh_trunc_nhd_simplicial_det_and_facets N_base M_carr M_bdry O_B m K' f' hValid hDisk
  have hZH8 := zh_trunc_nhd_edge_links N_base M_carr M_bdry m K' f' hValid
  have hZH9 := zh_trunc_nhd_vertex_links N_base M_carr M_bdry m K' f' hValid
  obtain ⟨hZH6b, hSubInc⟩ :=
    zh_trunc_nhd_staircase_star_and_inclusion N_base M_carr M_bdry m K' f' hValid
  have hZH11 : Set.MapsTo V.baseMap V.carrier M_carr := by
    intro w hw
    rw [← hSubInc.2.2.1 w]
    exact hValid.2.2.2.2.2.2.2.2.2.2.1 (hSubInc.1 hw)
  obtain ⟨hDiskV, hSingEq, hCochain⟩ :=
    zh_trunc_nhd_grid_disk_and_cochain_ext N_base M_carr M_bdry O_B m K' f' hValid hDisk hFull
  exact ⟨V, ι₂, f_V,
    ⟨hZH1, hZH2, hZH3, hZH4, hZH5, fun v => ⟨hZH6a v, hZH6b v⟩,
      hZH7, hZH8, hZH9, hZH10, hZH11, hZH12⟩,
    hSubInc, hDiskV, hSingEq, hCochain⟩


theorem zh_zmod2_double_cover_and_grid_sing_descent : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (m : ℕ) (V : ZHLoopMan3 N_base) (f_V : GridVert m → Fin V.n),
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsValidZHGridDiskMap O_B M_bdry m V f_V →
      (∀ ε : Fin V.n → Fin V.n → ZMod 2,
        IsZHZMod2Cocycle1 V ε →
        (∃ s_X : Fin V.n → ZMod 2,
          ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a) →
        ∃ φ : Fin V.n → ZMod 2,
          ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u) →
      ¬ HasTrivialZHZMod2H1 V →
      ∃ (V_tilde : ZHLoopMan3 N_base)
        (p_cov : Fin V_tilde.n → Fin V.n)
        (τ_cov : Fin V_tilde.n → Fin V_tilde.n)
        (f_tilde : GridVert m → Fin V_tilde.n),
        IsValidZHLoopMan3 M_carr M_bdry V_tilde ∧
        IsZHZMod2DoubleCover V V_tilde p_cov τ_cov ∧
        IsValidZHGridDiskMap O_B M_bdry m V_tilde f_tilde ∧
        gridSingComplexity m f_tilde < gridSingComplexity m f_V :=
by
  intro N_base M_carr M_bdry O_B m V f_V hValid hDisk hCochain hNotTriv

  
  have hExCoc : ∃ ε : Fin V.n → Fin V.n → ZMod 2,
      IsZHZMod2Cocycle1 V ε ∧
      ¬ ∃ φ : Fin V.n → ZMod 2,
          ∀ t ∈ V.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ε u v = φ v - φ u := by
    classical
    unfold HasTrivialZHZMod2H1 at hNotTriv
    obtain ⟨ε, hImp⟩ := not_forall.mp hNotTriv
    exact ⟨ε, not_imp.mp hImp⟩
  obtain ⟨ε, hCoc, hNotCob⟩ := hExCoc
  have hNotGridCob : ¬ ∃ s_X : Fin V.n → ZMod 2,
      ∀ a b : Fin V.n, IsGridEdge f_V a b → ε a b = s_X b - s_X a :=
    fun hs => hNotCob (hCochain ε hCoc hs)

  
  have hz2_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by
    intro b
    have hb : b.val < 2 := ZMod.val_lt b
    have hcast : ((b.val : ℕ) : ZMod 2) = b := ZMod.natCast_zmod_val b
    rcases (by omega : b.val = 0 ∨ b.val = 1) with h0 | h1
    · left; rw [← hcast, h0]; rfl
    · right; rw [← hcast, h1]; rfl
  have hz2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
  have hz2_add_one_add_one : ∀ b : ZMod 2, (b + 1) + 1 = b := by
    intro b; rcases hz2_zero_or_one b with rfl | rfl <;> decide
  have hz2_add_one_ne : ∀ b : ZMod 2, b + 1 ≠ b := by
    intro b; rcases hz2_zero_or_one b with rfl | rfl <;> decide
  have hz2_dichot : ∀ b b' : ZMod 2, b' = b ∨ b' = b + 1 := by
    intro b b'
    rcases hz2_zero_or_one b with rfl | rfl <;>
      rcases hz2_zero_or_one b' with rfl | rfl <;> decide
  have hz2_cancel_right : ∀ b₁ b₂ x : ZMod 2, b₁ + x = b₂ + x → b₁ = b₂ := by
    intro b₁ b₂ x
    rcases hz2_zero_or_one b₁ with rfl | rfl <;>
      rcases hz2_zero_or_one b₂ with rfl | rfl <;>
      rcases hz2_zero_or_one x with rfl | rfl <;> decide
  have hz2_eq_add_iff : ∀ a b x : ZMod 2, a = b + x ↔ b = a + x := by
    intro a b x
    rcases hz2_zero_or_one a with rfl | rfl <;>
      rcases hz2_zero_or_one b with rfl | rfl <;>
      rcases hz2_zero_or_one x with rfl | rfl <;> decide
  have hz2_coc_shift : ∀ b₀ x y z : ZMod 2, x + y + z = 0 → (b₀ + x) + z = b₀ + y := by
    intro b₀ x y z
    rcases hz2_zero_or_one b₀ with rfl | rfl <;>
      rcases hz2_zero_or_one x with rfl | rfl <;>
      rcases hz2_zero_or_one y with rfl | rfl <;>
      rcases hz2_zero_or_one z with rfl | rfl <;> decide
  have hz2_coc_sum : ∀ x y z : ZMod 2, x + y + z = 0 → x + y = z := by
    intro x y z
    rcases hz2_zero_or_one x with rfl | rfl <;>
      rcases hz2_zero_or_one y with rfl | rfl <;>
      rcases hz2_zero_or_one z with rfl | rfl <;> decide
  have hz2_coc_diff : ∀ b₀ x y z : ZMod 2, x + z + y = 0 → (b₀ + y) - (b₀ + x) = z := by
    intro b₀ x y z
    rcases hz2_zero_or_one b₀ with rfl | rfl <;>
      rcases hz2_zero_or_one x with rfl | rfl <;>
      rcases hz2_zero_or_one y with rfl | rfl <;>
      rcases hz2_zero_or_one z with rfl | rfl <;> decide
  have hz2_sub_of_add_eq : ∀ a b c : ZMod 2, a + b = c → b = c - a := by
    intro a b c
    rcases hz2_zero_or_one a with rfl | rfl <;>
      rcases hz2_zero_or_one b with rfl | rfl <;>
      rcases hz2_zero_or_one c with rfl | rfl <;> decide

  
  let covVert : Fin V.n → ZMod 2 → Fin (2 * V.n) :=
    fun u b => ⟨2 * u.val + b.val, by have hb : b.val < 2 := ZMod.val_lt b; omega⟩
  let p_cov : Fin (2 * V.n) → Fin V.n :=
    fun w => ⟨w.val / 2, by omega⟩
  let covSheet : Fin (2 * V.n) → ZMod 2 :=
    fun w => ((w.val % 2 : ℕ) : ZMod 2)
  let τ_cov : Fin (2 * V.n) → Fin (2 * V.n) :=
    fun w => covVert (p_cov w) (covSheet w + 1)
  let covLiftTet : (Fin V.n × Fin V.n × Fin V.n × Fin V.n) → ZMod 2 →
      (Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n)) :=
    fun t b₀ =>
      (covVert t.1 b₀,
       covVert t.2.1 (b₀ + ε t.1 t.2.1),
       covVert t.2.2.1 (b₀ + ε t.1 t.2.2.1),
       covVert t.2.2.2 (b₀ + ε t.1 t.2.2.2))
  let covTets : List (Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n)) :=
    V.tets.flatMap (fun t => [covLiftTet t 0, covLiftTet t 1])
  let V_tilde : ZHLoopMan3 N_base :=
    { n := 2 * V.n
      starPos := fun w w' => V.starPos (p_cov w) (p_cov w')
      baseVert := fun w => V.baseVert (p_cov w)
      tets := covTets
      oldBdry := ((Finset.univ : Finset (Finset (Fin (2 * V.n)))).filter (fun f =>
        f.card = 3 ∧
        (covTets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∧
        f.image p_cov ∈ V.oldBdry)).toList }

  have hp_vert : ∀ (u : Fin V.n) (b : ZMod 2), p_cov (covVert u b) = u := by
    intro u b
    ext
    dsimp [p_cov, covVert]
    have hb : b.val < 2 := ZMod.val_lt b
    omega
  have hs_vert : ∀ (u : Fin V.n) (b : ZMod 2), covSheet (covVert u b) = b := by
    intro u b
    dsimp [covSheet, covVert]
    have hb : b.val < 2 := ZMod.val_lt b
    have hmod : (2 * u.val + b.val) % 2 = b.val := by omega
    rw [hmod]
    exact ZMod.natCast_zmod_val b
  have hvert_ps : ∀ w : Fin (2 * V.n), covVert (p_cov w) (covSheet w) = w := by
    intro w
    ext
    dsimp [covVert, p_cov, covSheet]
    have hlt : w.val % 2 < 2 := by omega
    have hval : (((w.val % 2 : ℕ) : ZMod 2)).val = w.val % 2 := ZMod.val_natCast_of_lt hlt
    rw [hval]
    omega
  have hτ_vert : ∀ (u : Fin V.n) (b : ZMod 2), τ_cov (covVert u b) = covVert u (b + 1) := by
    intro u b
    dsimp [τ_cov]
    rw [hp_vert, hs_vert]
  have hτ_inv : ∀ w : Fin (2 * V.n), τ_cov (τ_cov w) = w := by
    intro w
    dsimp [τ_cov]
    rw [hp_vert, hs_vert, hz2_add_one_add_one, hvert_ps]
  have hτ_ne : ∀ w : Fin (2 * V.n), τ_cov w ≠ w := by
    intro w hEq
    have hs : covSheet (τ_cov w) = covSheet w := congrArg covSheet hEq
    dsimp [τ_cov] at hs
    rw [hs_vert] at hs
    exact hz2_add_one_ne (covSheet w) hs
  have hp_τ : ∀ w : Fin (2 * V.n), p_cov (τ_cov w) = p_cov w := by
    intro w
    dsimp [τ_cov]
    exact hp_vert (p_cov w) (covSheet w + 1)

  have hMemCovTets : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      t ∈ V.tets → ∀ b₀ : ZMod 2, covLiftTet t b₀ ∈ covTets := by
    intro t ht b₀
    dsimp [covTets]
    rw [List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    rcases hz2_zero_or_one b₀ with rfl | rfl <;> simp
  have hOfMemCovTets : ∀ t_til ∈ covTets,
      ∃ t ∈ V.tets, ∃ b₀ : ZMod 2, t_til = covLiftTet t b₀ := by
    intro t_til hmem
    dsimp [covTets] at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨t, ht, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact ⟨t, ht, 0, rfl⟩
    · exact ⟨t, ht, 1, rfl⟩

  have hp_liftTet : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b₀ : ZMod 2),
      (p_cov (covLiftTet t b₀).1, p_cov (covLiftTet t b₀).2.1,
       p_cov (covLiftTet t b₀).2.2.1, p_cov (covLiftTet t b₀).2.2.2) = t := by
    intro t b₀
    dsimp [covLiftTet]
    rw [hp_vert, hp_vert, hp_vert, hp_vert]
  have hτ_liftTet : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b₀ : ZMod 2),
      (τ_cov (covLiftTet t b₀).1, τ_cov (covLiftTet t b₀).2.1,
       τ_cov (covLiftTet t b₀).2.2.1, τ_cov (covLiftTet t b₀).2.2.2) =
        covLiftTet t (b₀ + 1) := by
    intro t b₀
    dsimp [covLiftTet]
    rw [hτ_vert, hτ_vert, hτ_vert, hτ_vert]
    simp only [add_right_comm b₀ _ (1 : ZMod 2)]

  
  let φSec : Fin V.n → ZMod 2 → Fin V.n → Fin (2 * V.n) :=
    fun v₀ b₀ u => covVert u (b₀ + ε v₀ u)
  let liftTetFor : Fin V.n → ZMod 2 →
      (Fin V.n × Fin V.n × Fin V.n × Fin V.n) →
      (Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n)) :=
    fun v₀ b₀ t => covLiftTet t (b₀ + ε t.1 v₀)

  have hp_φ : ∀ v₀ b₀ u, p_cov (φSec v₀ b₀ u) = u :=
    fun v₀ b₀ u => hp_vert u (b₀ + ε v₀ u)
  have hInj_φ : ∀ v₀ b₀, Function.Injective (φSec v₀ b₀) :=
    fun v₀ b₀ => Function.LeftInverse.injective (hp_φ v₀ b₀)
  have hφ_self : ∀ v₀ b₀, φSec v₀ b₀ v₀ = covVert v₀ b₀ := by
    intro v₀ b₀
    dsimp [φSec]
    rw [hCoc.1 v₀, add_zero]
  have hImage_p_φ : ∀ v₀ b₀ (s : Finset (Fin V.n)),
      (s.image (φSec v₀ b₀)).image p_cov = s := by
    intro v₀ b₀ s
    rw [Finset.image_image]
    have hcomp : p_cov ∘ φSec v₀ b₀ = id := funext (hp_φ v₀ b₀)
    rw [hcomp, Finset.image_id]

  have hTetEqBase : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b_base : ZMod 2),
      tetFinset (covLiftTet t b_base) = (tetFinset t).image (φSec t.1 b_base) := by
    intro t b_base
    dsimp [covLiftTet, tetFinset, φSec]
    simp only [Finset.image_insert, Finset.image_singleton, hCoc.1 t.1, add_zero]
  have hTetImage : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b_base : ZMod 2),
      (tetFinset (covLiftTet t b_base)).image p_cov = tetFinset t := by
    intro t b_base
    rw [hTetEqBase, hImage_p_φ]
  have hTetSheet : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n) (b_base : ZMod 2)
      (w : Fin (2 * V.n)),
      w ∈ tetFinset (covLiftTet t b_base) →
      covSheet w = b_base + ε t.1 (p_cov w) := by
    intro t b_base w hw
    rw [hTetEqBase, Finset.mem_image] at hw
    rcases hw with ⟨u, _, rfl⟩
    dsimp [φSec]
    rw [hp_vert, hs_vert]

  have hLiftTetFinset : ∀ (v₀ : Fin V.n) (b₀ : ZMod 2)
      (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      t ∈ V.tets → v₀ ∈ tetFinset t →
      tetFinset (liftTetFor v₀ b₀ t) = (tetFinset t).image (φSec v₀ b₀) := by
    intro v₀ b₀ t ht hv₀
    dsimp [liftTetFor]
    rw [hTetEqBase]
    refine Finset.image_congr fun u hu => ?_
    dsimp [φSec]
    have ht1 : t.1 ∈ tetFinset t := by simp [tetFinset]
    have hcoc_eq := hCoc.2.2 t ht t.1 ht1 v₀ hv₀ u hu
    rw [hz2_coc_shift b₀ _ _ _ hcoc_eq]

  have hSubIff : ∀ (v₀ : Fin V.n) (b₀ : ZMod 2) (s : Finset (Fin V.n)),
      v₀ ∈ s →
      ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n), t ∈ V.tets →
      ∀ (b_base : ZMod 2),
        s.image (φSec v₀ b₀) ⊆ tetFinset (covLiftTet t b_base) ↔
          (s ⊆ tetFinset t ∧ b_base = b₀ + ε t.1 v₀) := by
    intro v₀ b₀ s hv₀_s t ht b_base
    constructor
    · intro hsub
      have hs_sub : s ⊆ tetFinset t := by
        have himg := Finset.image_subset_image (f := p_cov) hsub
        rwa [hImage_p_φ, hTetImage] at himg
      have hw_mem : covVert v₀ b₀ ∈ tetFinset (covLiftTet t b_base) := by
        rw [← hφ_self v₀ b₀]
        exact hsub (Finset.mem_image_of_mem _ hv₀_s)
      have hsh := hTetSheet t b_base (covVert v₀ b₀) hw_mem
      rw [hs_vert, hp_vert] at hsh
      exact ⟨hs_sub, (hz2_eq_add_iff b₀ b_base (ε t.1 v₀)).mp hsh⟩
    · rintro ⟨hs_sub, rfl⟩
      change s.image (φSec v₀ b₀) ⊆ tetFinset (liftTetFor v₀ b₀ t)
      rw [hLiftTetFinset v₀ b₀ t ht (hs_sub hv₀_s)]
      exact Finset.image_subset_image hs_sub

  have hFilterEq : ∀ (v₀ : Fin V.n) (b₀ : ZMod 2) (s : Finset (Fin V.n)),
      v₀ ∈ s →
      covTets.filter (fun t_til => decide (s.image (φSec v₀ b₀) ⊆ tetFinset t_til)) =
        (V.tets.filter (fun t => decide (s ⊆ tetFinset t))).map (liftTetFor v₀ b₀) := by
    intro v₀ b₀ s hv₀_s
    let s_til := s.image (φSec v₀ b₀)
    have hAux : ∀ (L : List (Fin V.n × Fin V.n × Fin V.n × Fin V.n)),
        (∀ t ∈ L, t ∈ V.tets) →
        (L.flatMap (fun t => [covLiftTet t 0, covLiftTet t 1])).filter
          (fun t_til => decide (s_til ⊆ tetFinset t_til)) =
        (L.filter (fun t => decide (s ⊆ tetFinset t))).map (liftTetFor v₀ b₀) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons t ts ih =>
        have ht : t ∈ V.tets := hL t (List.mem_cons.mpr (Or.inl rfl))
        have hts : ∀ x ∈ ts, x ∈ V.tets := fun x hx => hL x (List.mem_cons.mpr (Or.inr hx))
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons]
        have h0 : decide (s_til ⊆ tetFinset (covLiftTet t 0)) =
            decide (s ⊆ tetFinset t ∧ (0 : ZMod 2) = b₀ + ε t.1 v₀) :=
          decide_eq_decide.mpr (hSubIff v₀ b₀ s hv₀_s t ht 0)
        have h1 : decide (s_til ⊆ tetFinset (covLiftTet t 1)) =
            decide (s ⊆ tetFinset t ∧ (1 : ZMod 2) = b₀ + ε t.1 v₀) :=
          decide_eq_decide.mpr (hSubIff v₀ b₀ s hv₀_s t ht 1)
        rw [h0, h1, ih hts]
        by_cases hs : s ⊆ tetFinset t
        · rcases hz2_zero_or_one (b₀ + ε t.1 v₀) with hb | hb
          · simp [hs, hb, liftTetFor]
          · simp [hs, hb, liftTetFor]
        · simp [hs]
    exact hAux V.tets (fun _ h => h)

  have hSimpDown : ∀ (s_til : Finset (Fin (2 * V.n))) (w₀ : Fin (2 * V.n)),
      V_tilde.isSimplexOf s_til → w₀ ∈ s_til →
      let v₀ := p_cov w₀
      let b₀ := covSheet w₀
      let s := s_til.image p_cov
      v₀ ∈ s ∧ V.isSimplexOf s ∧
      s_til = s.image (φSec v₀ b₀) ∧ s_til.card = s.card := by
    intro s_til w₀ hSimp hw₀
    dsimp only
    set v₀ := p_cov w₀
    set b₀ := covSheet w₀
    set s := s_til.image p_cov
    have hv₀_s : v₀ ∈ s := Finset.mem_image_of_mem p_cov hw₀
    rcases hSimp.2 with ⟨t_til, ht_til, hsub_til⟩
    obtain ⟨t, ht, b_base, rfl⟩ := hOfMemCovTets t_til ht_til
    have hs_sub : s ⊆ tetFinset t := by
      have himg := Finset.image_subset_image (f := p_cov) hsub_til
      rwa [hTetImage] at himg
    have hsh₀ := hTetSheet t b_base w₀ (hsub_til hw₀)
    have hb_eq : b_base = b₀ + ε t.1 v₀ :=
      (hz2_eq_add_iff b₀ b_base (ε t.1 v₀)).mp hsh₀
    have htet_eq : tetFinset (covLiftTet t b_base) = (tetFinset t).image (φSec v₀ b₀) := by
      rw [hb_eq]
      exact hLiftTetFinset v₀ b₀ t ht (hs_sub hv₀_s)
    have hs_til_eq : s_til = s.image (φSec v₀ b₀) := by
      ext w
      constructor
      · intro hw
        have hw_tet : w ∈ (tetFinset t).image (φSec v₀ b₀) := by
          rw [← htet_eq]; exact hsub_til hw
        rcases Finset.mem_image.mp hw_tet with ⟨u, _, rfl⟩
        exact Finset.mem_image_of_mem (φSec v₀ b₀)
          (by rw [← hp_φ v₀ b₀ u]; exact Finset.mem_image_of_mem p_cov hw)
      · intro hw
        rcases Finset.mem_image.mp hw with ⟨u, hu_s, rfl⟩
        rcases Finset.mem_image.mp hu_s with ⟨w', hw', rfl⟩
        have hw'_tet : w' ∈ (tetFinset t).image (φSec v₀ b₀) := by
          rw [← htet_eq]; exact hsub_til hw'
        rcases Finset.mem_image.mp hw'_tet with ⟨u', _, rfl⟩
        rwa [hp_φ]
    refine ⟨hv₀_s, ⟨⟨v₀, hv₀_s⟩, t, ht, hs_sub⟩, hs_til_eq, ?_⟩
    rw [hs_til_eq, Finset.card_image_of_injective s (hInj_φ v₀ b₀)]

  
  have hPushSum : ∀ y : Fin (2 * V.n) → ℝ,
      ∑ u : Fin V.n, pushBary p_cov y u = ∑ w : Fin (2 * V.n), y w := by
    intro y
    dsimp [pushBary]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) y
  have hPushSimplex : ∀ (s_til : Finset (Fin (2 * V.n))) (y : Fin (2 * V.n) → ℝ),
      y ∈ simplexCarrier (2 * V.n) s_til →
      pushBary p_cov y ∈ simplexCarrier V.n (s_til.image p_cov) := by
    intro s_til y ⟨h0, hsum, hsupp⟩
    refine ⟨fun u => Finset.sum_nonneg (fun w _ => h0 w), ?_, ?_⟩
    · rw [hPushSum, hsum]
    · intro u hu_not
      refine Finset.sum_eq_zero fun w hw => hsupp w (fun hw_s => ?_)
      have hpw : p_cov w = u := (Finset.mem_filter.mp hw).2
      exact hu_not (hpw ▸ Finset.mem_image_of_mem p_cov hw_s)
  have hStarGeomPush : ∀ (w₀ : Fin (2 * V.n)) (y : Fin (2 * V.n) → ℝ),
      V_tilde.starGeom w₀ y = V.starGeom (p_cov w₀) (pushBary p_cov y) := by
    intro w₀ y
    change (∑ w : Fin (2 * V.n), y w • V.starPos (p_cov w₀) (p_cov w)) =
      ∑ u : Fin V.n, pushBary p_cov y u • V.starPos (p_cov w₀) u
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := p_cov)
      (fun _ _ => Finset.mem_univ _) (fun w => y w • V.starPos (p_cov w₀) (p_cov w))]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc (∑ w ∈ Finset.univ.filter (fun w => p_cov w = u),
            y w • V.starPos (p_cov w₀) (p_cov w))
        = ∑ w ∈ Finset.univ.filter (fun w => p_cov w = u),
            y w • V.starPos (p_cov w₀) u :=
          Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      _ = (∑ w ∈ Finset.univ.filter (fun w => p_cov w = u), y w) •
            V.starPos (p_cov w₀) u := Finset.sum_smul.symm
      _ = pushBary p_cov y u • V.starPos (p_cov w₀) u := rfl
  have hBaseMapPush : ∀ y : Fin (2 * V.n) → ℝ,
      V_tilde.baseMap y = V.baseMap (pushBary p_cov y) := by
    intro y
    change (∑ w : Fin (2 * V.n), y w • V.baseVert (p_cov w)) =
      ∑ u : Fin V.n, pushBary p_cov y u • V.baseVert u
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := p_cov)
      (fun _ _ => Finset.mem_univ _) (fun w => y w • V.baseVert (p_cov w))]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc (∑ w ∈ Finset.univ.filter (fun w => p_cov w = u), y w • V.baseVert (p_cov w))
        = ∑ w ∈ Finset.univ.filter (fun w => p_cov w = u), y w • V.baseVert u :=
          Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      _ = (∑ w ∈ Finset.univ.filter (fun w => p_cov w = u), y w) • V.baseVert u :=
          Finset.sum_smul.symm
      _ = pushBary p_cov y u • V.baseVert u := rfl

  
  have hStarBij : ∀ w₀ : Fin (2 * V.n),
      Set.BijOn (pushBary p_cov) (V_tilde.closedStar w₀) (V.closedStar (p_cov w₀)) := by
    intro w₀
    set v₀ := p_cov w₀
    set b₀ := covSheet w₀
    let φ := φSec v₀ b₀
    let liftStar : (Fin V.n → ℝ) → (Fin (2 * V.n) → ℝ) :=
      fun z w => if w = φ (p_cov w) then z (p_cov w) else 0
    have hLeftOnStar : ∀ y ∈ V_tilde.closedStar w₀, liftStar (pushBary p_cov y) = y := by
      rintro y ⟨t_til, ht_til, hw₀_mem, hy_simp⟩
      obtain ⟨t, ht, b_base, rfl⟩ := hOfMemCovTets t_til ht_til
      have hv₀_tet : v₀ ∈ tetFinset t := by
        rw [← hTetImage t b_base]; exact Finset.mem_image_of_mem p_cov hw₀_mem
      have hb_eq : b_base = b₀ + ε t.1 v₀ :=
        (hz2_eq_add_iff b₀ b_base (ε t.1 v₀)).mp (hTetSheet t b_base w₀ hw₀_mem)
      have htet_eq : tetFinset (covLiftTet t b_base) = (tetFinset t).image φ := by
        rw [hb_eq]; exact hLiftTetFinset v₀ b₀ t ht hv₀_tet
      have hy_out : ∀ w : Fin (2 * V.n), w ≠ φ (p_cov w) → y w = 0 := by
        intro w hne
        refine hy_simp.2.2 w (fun hw_in => hne ?_)
        rw [htet_eq, Finset.mem_image] at hw_in
        rcases hw_in with ⟨u, _, rfl⟩
        rw [hp_φ]
      have hpush_val : ∀ u : Fin V.n, pushBary p_cov y u = y (φ u) := by
        intro u
        dsimp [pushBary]
        refine Finset.sum_eq_single (φ u) ?_ ?_
        · intro w hw hne
          have hpw : p_cov w = u := (Finset.mem_filter.mp hw).2
          exact hy_out w (fun hEq => hne (by rwa [hpw] at hEq))
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_φ v₀ b₀ u⟩)
      funext w
      dsimp [liftStar]
      split_ifs with hw
      · rw [hpush_val (p_cov w), ← hw]
      · exact (hy_out w hw).symm
    refine ⟨?_, ?_, ?_⟩
    · rintro y ⟨t_til, ht_til, hw₀_mem, hy_simp⟩
      obtain ⟨t, ht, b_base, rfl⟩ := hOfMemCovTets t_til ht_til
      refine ⟨t, ht, ?_, ?_⟩
      · rw [← hTetImage t b_base]; exact Finset.mem_image_of_mem p_cov hw₀_mem
      · rw [← hTetImage t b_base]; exact hPushSimplex _ y hy_simp
    · intro y₁ hy₁ y₂ hy₂ hEq
      calc y₁ = liftStar (pushBary p_cov y₁) := (hLeftOnStar y₁ hy₁).symm
        _ = liftStar (pushBary p_cov y₂) := by rw [hEq]
        _ = y₂ := hLeftOnStar y₂ hy₂
    · rintro z ⟨t, ht, hv₀_mem, hz_simp⟩
      have hpush_lift : pushBary p_cov (liftStar z) = z := by
        funext u
        dsimp [pushBary, liftStar]
        calc (∑ w ∈ Finset.univ.filter (fun w => p_cov w = u),
                if w = φ (p_cov w) then z (p_cov w) else 0)
            = if φ u = φ (p_cov (φ u)) then z (p_cov (φ u)) else 0 := by
              refine Finset.sum_eq_single (φ u) ?_ ?_
              · intro w hw hne
                have hpw : p_cov w = u := (Finset.mem_filter.mp hw).2
                have hw_ne : w ≠ φ (p_cov w) := by rwa [hpw]
                simp [hw_ne]
              · intro hnot
                exfalso
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_φ v₀ b₀ u⟩)
          _ = z u := by simp [φ, hp_φ]
      refine ⟨liftStar z, ⟨liftTetFor v₀ b₀ t, hMemCovTets t ht _, ?_, ?_⟩, hpush_lift⟩
      · rw [hLiftTetFinset v₀ b₀ t ht hv₀_mem]
        have hw₀_φ : φ v₀ = w₀ := (hφ_self v₀ b₀).trans (hvert_ps w₀)
        have hmem := Finset.mem_image_of_mem φ hv₀_mem
        rwa [hw₀_φ] at hmem
      · rw [hLiftTetFinset v₀ b₀ t ht hv₀_mem]
        refine ⟨?_, ?_, ?_⟩
        · intro w
          dsimp [liftStar]
          split_ifs
          · exact hz_simp.1 (p_cov w)
          · exact le_rfl
        · rw [← hPushSum (liftStar z), hpush_lift, hz_simp.2.1]
        · intro w hw_not
          dsimp [liftStar]
          split_ifs with hw
          · refine hz_simp.2.2 (p_cov w) (fun hp_in => hw_not ?_)
            rw [hw]
            exact Finset.mem_image_of_mem φ hp_in
          · rfl

  have hOldBdryIff : ∀ f : Finset (Fin V_tilde.n),
      f ∈ V_tilde.oldBdry ↔ (V_tilde.isBdryFace f ∧ f.image p_cov ∈ V.oldBdry) := by
    intro f
    change f ∈ ((Finset.univ : Finset (Finset (Fin (2 * V.n)))).filter (fun f =>
        f.card = 3 ∧
        (covTets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∧
        f.image p_cov ∈ V.oldBdry)).toList ↔
      ((f.card = 3 ∧ (covTets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1) ∧
        f.image p_cov ∈ V.oldBdry)
    rw [Finset.mem_toList, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_assoc]
    rfl

  have hDoubleCov : IsZHZMod2DoubleCover V V_tilde p_cov τ_cov := by
    refine ⟨?_, ?_, fun _ => rfl, fun _ _ => rfl, ?_, ?_, hStarBij, hOldBdryIff⟩
    · intro w
      exact ⟨hτ_inv w, hτ_ne w, hp_τ w⟩
    · intro u
      refine ⟨covVert u 0, hp_vert u 0, fun w' => ?_⟩
      rw [hτ_vert u 0, zero_add]
      constructor
      · intro hpw'
        rcases hz2_zero_or_one (covSheet w') with hs0 | hs1
        · left; rw [← hvert_ps w', hpw', hs0]
        · right; rw [← hvert_ps w', hpw', hs1]
      · rintro (rfl | rfl) <;> exact hp_vert u _
    · intro t_til ht_til
      obtain ⟨t, ht, b₀, rfl⟩ := hOfMemCovTets t_til ht_til
      rw [hp_liftTet, hτ_liftTet]
      exact ⟨ht, hMemCovTets t ht (b₀ + 1)⟩
    · intro t ht
      exact ⟨covLiftTet t 0, hMemCovTets t ht 0, hp_liftTet t 0⟩

  
  obtain ⟨t₀_V, ht₀_V⟩ := List.exists_mem_of_ne_nil V.tets hValid.1
  let u₀_V : Fin V.n := t₀_V.1
  let stdBary : ∀ (n : ℕ), Fin n → (Fin n → ℝ) :=
    fun n u i => if i = u then 1 else 0
  have hStdBarySimp : ∀ (n : ℕ) (s : Finset (Fin n)) (u : Fin n),
      u ∈ s → stdBary n u ∈ simplexCarrier n s := by
    intro n s u hu
    refine ⟨?_, ?_, ?_⟩
    · intro i; dsimp [stdBary]; split_ifs <;> norm_num
    · dsimp [stdBary]
      rw [Finset.sum_ite_eq' Finset.univ u (fun _ => (1 : ℝ))]
      simp
    · intro i hi
      dsimp [stdBary]
      split_ifs with hEq
      · exact absurd (hEq ▸ hu) hi
      · rfl

  let AdjV : Fin V.n → Fin V.n → Prop :=
    fun a b => ∃ t ∈ V.tets, a ∈ tetFinset t ∧ b ∈ tetFinset t
  have hConnV : ∀ v : Fin V.n, Relation.ReflTransGen AdjV u₀_V v := by
    classical
    let C₀ : Finset (Fin V.n) :=
      Finset.univ.filter (fun u => Relation.ReflTransGen AdjV u₀_V u)
    let Φ : (Fin V.n → ℝ) → ℝ := fun z => ∑ u ∈ C₀, z u
    have hCont_Φ : Continuous Φ :=
      continuous_finsetSum C₀ (fun u _ => continuous_apply u)
    have hBinary : ∀ z ∈ V.carrier, Φ z = 1 ∨ Φ z = 0 := by
      rintro z ⟨t, ht, hz⟩
      by_cases ht1 : t.1 ∈ C₀
      · left
        have hPath1 : Relation.ReflTransGen AdjV u₀_V t.1 := (Finset.mem_filter.mp ht1).2
        have hSubC : tetFinset t ⊆ C₀ := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPath1.tail ⟨t, ht, ?_, hu⟩⟩
          simp [tetFinset]
        calc Φ z = ∑ u ∈ Finset.univ, z u := by
              refine Finset.sum_subset (Finset.subset_univ C₀) (fun u _ hu_not => ?_)
              exact hz.2.2 u (fun hu_t => hu_not (hSubC hu_t))
          _ = 1 := hz.2.1
      · right
        refine Finset.sum_eq_zero fun u hu_C => hz.2.2 u (fun hu_t => ht1 ?_)
        have hPathU : Relation.ReflTransGen AdjV u₀_V u := (Finset.mem_filter.mp hu_C).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPathU.tail ⟨t, ht, hu_t, ?_⟩⟩
        simp [tetFinset]
    let U₁ : Set (Fin V.n → ℝ) := {z | (1 / 2 : ℝ) < Φ z}
    let U₀ : Set (Fin V.n → ℝ) := {z | Φ z < (1 / 2 : ℝ)}
    have hOpen₁ : IsOpen U₁ := isOpen_lt continuous_const hCont_Φ
    have hOpen₀ : IsOpen U₀ := isOpen_lt hCont_Φ continuous_const
    have hDisj : Disjoint U₁ U₀ := by
      rw [Set.disjoint_left]
      intro z hz1 hz0
      change (1 / 2 : ℝ) < Φ z at hz1
      change Φ z < (1 / 2 : ℝ) at hz0
      linarith
    have hCov : V.carrier ⊆ U₁ ∪ U₀ := by
      intro z hz
      rcases hBinary z hz with h1 | h0
      · left; change (1 / 2 : ℝ) < Φ z; linarith
      · right; change Φ z < (1 / 2 : ℝ); linarith
    have hNe : (V.carrier ∩ U₁).Nonempty := by
      refine ⟨stdBary V.n u₀_V, ⟨t₀_V, ht₀_V, hStdBarySimp V.n _ u₀_V (by simp [u₀_V, tetFinset])⟩, ?_⟩
      change (1 / 2 : ℝ) < ∑ u ∈ C₀, stdBary V.n u₀_V u
      dsimp [stdBary]
      rw [Finset.sum_ite_eq' C₀ u₀_V (fun _ => (1 : ℝ))]
      have hu₀_C : u₀_V ∈ C₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      simp only [hu₀_C, ↓reduceIte]
      norm_num
    have hSub₁ : V.carrier ⊆ U₁ :=
      IsPreconnected.subset_left_of_subset_union hOpen₁ hOpen₀ hDisj hCov hNe
        hValid.2.2.2.2.2.2.2.2.2.1
    intro v
    obtain ⟨t_v, ht_v, hv_tv⟩ := hValid.2.2.2.1 v
    have hv_U1 : stdBary V.n v ∈ U₁ := hSub₁ ⟨t_v, ht_v, hStdBarySimp V.n _ v hv_tv⟩
    change (1 / 2 : ℝ) < ∑ u ∈ C₀, stdBary V.n v u at hv_U1
    dsimp [stdBary] at hv_U1
    rw [Finset.sum_ite_eq' C₀ v (fun _ => (1 : ℝ))] at hv_U1
    by_cases hv_C : v ∈ C₀
    · exact (Finset.mem_filter.mp hv_C).2
    · simp only [hv_C, ↓reduceIte] at hv_U1; norm_num at hv_U1

  let AdjTil : Fin (2 * V.n) → Fin (2 * V.n) → Prop :=
    fun a b => ∃ t_til ∈ covTets, a ∈ tetFinset t_til ∧ b ∈ tetFinset t_til
  let ConnTil : Fin (2 * V.n) → Fin (2 * V.n) → Prop :=
    Relation.ReflTransGen AdjTil
  have hConnTil_symm : ∀ {a b}, ConnTil a b → ConnTil b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨t, ht, hx, hy⟩
      exact (Relation.ReflTransGen.single ⟨t, ht, hy, hx⟩).trans ih
  have hAdjTil_τ : ∀ {a b}, AdjTil a b → AdjTil (τ_cov a) (τ_cov b) := by
    rintro a b ⟨t_til, ht_til, ha, hb⟩
    obtain ⟨t, ht, b_base, rfl⟩ := hOfMemCovTets t_til ht_til
    refine ⟨covLiftTet t (b_base + 1), hMemCovTets t ht (b_base + 1), ?_, ?_⟩
    · rw [hTetEqBase] at ha ⊢
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      dsimp [φSec]; rw [hτ_vert, add_right_comm]
      exact Finset.mem_image_of_mem _ hu
    · rw [hTetEqBase] at hb ⊢
      rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
      dsimp [φSec]; rw [hτ_vert, add_right_comm]
      exact Finset.mem_image_of_mem _ hu
  have hConnTil_τ : ∀ {a b}, ConnTil a b → ConnTil (τ_cov a) (τ_cov b) := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hAdjTil_τ hstep)
  have hEdgeLift : ∀ (t : Fin V.n × Fin V.n × Fin V.n × Fin V.n),
      t ∈ V.tets → ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ∀ b : ZMod 2,
      AdjTil (covVert u b) (covVert v (b + ε u v)) := by
    intro t ht u hu v hv b
    refine ⟨liftTetFor u b t, hMemCovTets t ht _, ?_, ?_⟩
    · rw [hLiftTetFinset u b t ht hu, ← hφ_self u b]
      exact Finset.mem_image_of_mem _ hu
    · rw [hLiftTetFinset u b t ht hu]
      exact Finset.mem_image_of_mem (φSec u b) hv

  let w₀_base : Fin (2 * V.n) := covVert u₀_V 0
  have hReachSome : ∀ u : Fin V.n, ∃ b : ZMod 2, ConnTil w₀_base (covVert u b) := by
    intro u
    induction (hConnV u) with
    | refl => exact ⟨0, Relation.ReflTransGen.refl⟩
    | @tail a c _ hstep ih =>
      rcases ih with ⟨b, hb⟩
      rcases hstep with ⟨t, ht, ha, hc⟩
      exact ⟨b + ε a c, hb.tail (hEdgeLift t ht a ha c hc b)⟩

  have hConnTil_all : ∀ w : Fin (2 * V.n), ConnTil w₀_base w := by
    classical
    by_contra hNotAll
    obtain ⟨w_bad, hw_bad⟩ := not_forall.mp hNotAll
    have hNotBoth : ∀ u : Fin V.n,
        ¬ (ConnTil w₀_base (covVert u 0) ∧ ConnTil w₀_base (covVert u 1)) := by
      rintro u ⟨h0, h1⟩
      have hτ0 : ConnTil (covVert u₀_V 1) (covVert u 1) := by
        have h := hConnTil_τ h0
        dsimp [w₀_base] at h
        rwa [hτ_vert, zero_add, hτ_vert, zero_add] at h
      have hBase1 : ConnTil w₀_base (covVert u₀_V 1) := h1.trans (hConnTil_symm hτ0)
      obtain ⟨b_bad, hb_bad⟩ := hReachSome (p_cov w_bad)
      have hb_bad1 : ConnTil w₀_base (covVert (p_cov w_bad) (b_bad + 1)) := by
        have h := hConnTil_τ hb_bad
        dsimp [w₀_base] at h
        rw [hτ_vert, zero_add, hτ_vert] at h
        exact hBase1.trans h
      apply hw_bad
      conv_rhs => rw [← hvert_ps w_bad]
      rcases hz2_dichot b_bad (covSheet w_bad) with hs | hs
      · rwa [hs]
      · rwa [hs]
    let φ : Fin V.n → ZMod 2 :=
      fun u => if ConnTil w₀_base (covVert u 0) then 0 else 1
    have hConn_φ : ∀ u : Fin V.n, ConnTil w₀_base (covVert u (φ u)) := by
      intro u
      dsimp [φ]
      split_ifs with h0
      · exact h0
      · obtain ⟨b, hb⟩ := hReachSome u
        rcases hz2_zero_or_one b with rfl | rfl
        · exact absurd hb h0
        · exact hb
    apply hNotCob
    refine ⟨φ, fun t ht u hu v hv => ?_⟩
    have hStep : ConnTil w₀_base (covVert v (φ u + ε u v)) :=
      (hConn_φ u).tail (hEdgeLift t ht u hu v hv (φ u))
    have hSame : φ u + ε u v = φ v := by
      by_contra hne
      apply hNotBoth v
      rcases hz2_zero_or_one (φ v) with hv0 | hv1
      · have h1 : φ u + ε u v = 1 := by
          rcases hz2_zero_or_one (φ u + ε u v) with h | h
          · exact absurd (h.trans hv0.symm) hne
          · exact h
        exact ⟨hv0 ▸ hConn_φ v, h1 ▸ hStep⟩
      · have h0 : φ u + ε u v = 0 := by
          rcases hz2_zero_or_one (φ u + ε u v) with h | h
          · exact h
          · exact absurd (h.trans hv1.symm) hne
        exact ⟨h0 ▸ hStep, hv1 ▸ hConn_φ v⟩
    exact hz2_sub_of_add_eq (φ u) (ε u v) (φ v) hSame

  have hPreconn_til : IsPreconnected V_tilde.carrier := by
    have hConvSimp : ∀ s : Finset (Fin (2 * V.n)), Convex ℝ (simplexCarrier (2 * V.n) s) := by
      intro s x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
          mul_zero, add_zero]
    intro U W hU hW hCovUW hNeU hNeW
    by_contra hDisjI
    rw [Set.not_nonempty_iff_eq_empty] at hDisjI
    have hTetInU : ∀ t_til ∈ covTets,
        (simplexCarrier (2 * V.n) (tetFinset t_til) ∩ U).Nonempty →
        simplexCarrier (2 * V.n) (tetFinset t_til) ⊆ U := by
      intro t_til ht_til hMeetU z hz
      have hz_carr : z ∈ V_tilde.carrier := ⟨t_til, ht_til, hz⟩
      rcases hCovUW hz_carr with hzU | hzW
      · exact hzU
      · exfalso
        have hPreS : IsPreconnected (simplexCarrier (2 * V.n) (tetFinset t_til)) :=
          (hConvSimp _).isPreconnected
        have hSubS : simplexCarrier (2 * V.n) (tetFinset t_til) ⊆ U ∪ W :=
          fun x hx => hCovUW ⟨t_til, ht_til, hx⟩
        obtain ⟨x₀, hx₀S, hx₀UW⟩ := hPreS U W hU hW hSubS hMeetU ⟨z, hz, hzW⟩
        have hMemEmpty : x₀ ∈ (∅ : Set (Fin (2 * V.n) → ℝ)) := by
          rw [← hDisjI]
          exact ⟨⟨t_til, ht_til, hx₀S⟩, hx₀UW⟩
        exact hMemEmpty
    rcases hNeU with ⟨z₁, ⟨t₁, ht₁, hz₁_S⟩, hz₁_U⟩
    rcases hNeW with ⟨z₂, ⟨t₂, ht₂, hz₂_S⟩, hz₂_W⟩
    have ht₁_sub : simplexCarrier (2 * V.n) (tetFinset t₁) ⊆ U :=
      hTetInU t₁ ht₁ ⟨z₁, hz₁_S, hz₁_U⟩
    have hv₁_U : stdBary (2 * V.n) t₁.1 ∈ U :=
      ht₁_sub (hStdBarySimp (2 * V.n) (tetFinset t₁) t₁.1 (by simp [tetFinset]))
    have hPropU : ∀ {a b : Fin (2 * V.n)}, ConnTil a b →
        stdBary (2 * V.n) a ∈ U → stdBary (2 * V.n) b ∈ U := by
      intro a b hPath haU
      induction hPath with
      | refl => exact haU
      | @tail x y _ hstep ih =>
        have hxU := ih
        rcases hstep with ⟨t_til, ht_til, hx_t, hy_t⟩
        have hSub := hTetInU t_til ht_til
          ⟨stdBary (2 * V.n) x, hStdBarySimp (2 * V.n) _ x hx_t, hxU⟩
        exact hSub (hStdBarySimp (2 * V.n) _ y hy_t)
    have hConn12 : ConnTil t₁.1 t₂.1 :=
      (hConnTil_symm (hConnTil_all t₁.1)).trans (hConnTil_all t₂.1)
    have hv₂_U : stdBary (2 * V.n) t₂.1 ∈ U := hPropU hConn12 hv₁_U
    have ht₂_sub : simplexCarrier (2 * V.n) (tetFinset t₂) ⊆ U :=
      hTetInU t₂ ht₂
        ⟨stdBary (2 * V.n) t₂.1, hStdBarySimp (2 * V.n) _ t₂.1 (by simp [tetFinset]), hv₂_U⟩
    have hz₂_empty : z₂ ∈ (∅ : Set (Fin (2 * V.n) → ℝ)) := by
      rw [← hDisjI]
      exact ⟨⟨t₂, ht₂, hz₂_S⟩, ht₂_sub hz₂_S, hz₂_W⟩
    exact hz₂_empty

  
  have hBdryFaceDown : ∀ f_til : Finset (Fin (2 * V.n)),
      V_tilde.isBdryFace f_til → V.isBdryFace (f_til.image p_cov) := by
    intro f_til ⟨hcard, hlen1⟩
    have hne_list : covTets.filter (fun t_til => decide (f_til ⊆ tetFinset t_til)) ≠ [] := by
      intro hnil; rw [hnil] at hlen1; simp at hlen1
    obtain ⟨t_til, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne_list
    rw [List.mem_filter, decide_eq_true_eq] at ht_mem
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < f_til.card)
    have hSimp : V_tilde.isSimplexOf f_til := ⟨⟨w₀, hw₀⟩, t_til, ht_mem.1, ht_mem.2⟩
    obtain ⟨hv₀_f, _, hf_eq, hcard_eq⟩ := hSimpDown f_til w₀ hSimp hw₀
    refine ⟨hcard_eq.symm.trans hcard, ?_⟩
    have hfeq := hFilterEq (p_cov w₀) (covSheet w₀) (f_til.image p_cov) hv₀_f
    rw [← hf_eq] at hfeq
    have hlen_map := congrArg List.length hfeq
    rw [List.length_map] at hlen_map
    exact hlen_map.symm.trans hlen1

  have hBdryFaceUp : ∀ (v₀ : Fin V.n) (b₀ : ZMod 2) (f : Finset (Fin V.n)),
      V.isBdryFace f → v₀ ∈ f → V_tilde.isBdryFace (f.image (φSec v₀ b₀)) := by
    intro v₀ b₀ f ⟨hcard, hlen1⟩ hv₀_f
    refine ⟨(Finset.card_image_of_injective f (hInj_φ v₀ b₀)).trans hcard, ?_⟩
    have hfeq := hFilterEq v₀ b₀ f hv₀_f
    have hlen_map := congrArg List.length hfeq
    rw [List.length_map] at hlen_map
    exact hlen_map.trans hlen1

  have hHasBdryIff : ∀ (v₀ : Fin V.n) (b₀ : ZMod 2) (s : Finset (Fin V.n)),
      v₀ ∈ s →
      ((∃ f_til : Finset (Fin (2 * V.n)),
          V_tilde.isBdryFace f_til ∧ s.image (φSec v₀ b₀) ⊆ f_til) ↔
       (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ s ⊆ f)) := by
    intro v₀ b₀ s hv₀_s
    constructor
    · rintro ⟨f_til, hbf_til, hsub_til⟩
      refine ⟨f_til.image p_cov, hBdryFaceDown f_til hbf_til, ?_⟩
      have himg := Finset.image_subset_image (f := p_cov) hsub_til
      rwa [hImage_p_φ] at himg
    · rintro ⟨f, hbf, hsub⟩
      exact ⟨f.image (φSec v₀ b₀), hBdryFaceUp v₀ b₀ f hbf (hsub hv₀_s),
        Finset.image_subset_image hsub⟩

  have hGraphConnImage : ∀ (φ : Fin V.n → Fin (2 * V.n)),
      Function.Injective φ →
      ∀ (cells : List (Finset (Fin V.n))),
      ((Finset.univ : Finset (Fin (2 * V.n))).filter
        (fun w : Fin (2 * V.n) => ∃ s_til ∈ cells.map (fun s => s.image φ), w ∈ s_til)) =
        ((Finset.univ : Finset (Fin V.n)).filter (fun u : Fin V.n => ∃ s ∈ cells, u ∈ s)).image φ ∧
      (IsSimpleGraphConn
        ((Finset.univ : Finset (Fin V.n)).filter (fun u : Fin V.n => ∃ s ∈ cells, u ∈ s)) cells →
       IsSimpleGraphConn
        ((Finset.univ : Finset (Fin (2 * V.n))).filter
          (fun w : Fin (2 * V.n) => ∃ s_til ∈ cells.map (fun s => s.image φ), w ∈ s_til))
        (cells.map (fun s => s.image φ))) := by
    intro φ hInj cells
    let verts := (Finset.univ : Finset (Fin V.n)).filter (fun u : Fin V.n => ∃ s ∈ cells, u ∈ s)
    let cells_til := cells.map (fun s => s.image φ)
    let verts_til := (Finset.univ : Finset (Fin (2 * V.n))).filter
      (fun w : Fin (2 * V.n) => ∃ s_til ∈ cells_til, w ∈ s_til)
    have hv_eq : verts_til = verts.image φ := by
      ext w
      simp only [verts_til, cells_til, verts, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
      · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
        exact ⟨s.image φ, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem φ hu⟩
    refine ⟨hv_eq, fun ⟨hne, hconn⟩ => ?_⟩
    change IsSimpleGraphConn verts_til cells_til
    rw [hv_eq]
    refine ⟨hne.image φ, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
    have hpath := hconn u₁ hu₁ u₂ hu₂
    clear hw₁ hw₂ hu₁ hu₂ hconn hne
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hstep ih =>
      rcases hstep with ⟨c, hc, ha, hb⟩
      exact ih.tail ⟨c.image φ, List.mem_map_of_mem hc,
        Finset.mem_image_of_mem φ ha, Finset.mem_image_of_mem φ hb⟩

  have hValid_til : IsValidZHLoopMan3 M_carr M_bdry V_tilde := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPreconn_til, ?_, ?_⟩
    
    · intro hnil
      have hmem : covLiftTet t₀_V 0 ∈ V_tilde.tets := hMemCovTets t₀_V ht₀_V 0
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    
    · change (covTets.map tetFinset).Nodup
      dsimp [covTets]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro t ht
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        intro hEq
        have hw0 : covVert t.1 0 ∈ tetFinset (covLiftTet t 0) := by
          simp [covLiftTet, tetFinset]
        rw [hEq] at hw0
        have hsh := hTetSheet t 1 (covVert t.1 0) hw0
        rw [hs_vert, hp_vert, hCoc.1 t.1, add_zero] at hsh
        exact hz2_zero_ne_one hsh
      · have hpw : List.Pairwise (fun t₁ t₂ => tetFinset t₁ ≠ tetFinset t₂) V.tets :=
          List.pairwise_map.mp hValid.2.1
        refine hpw.imp (fun {t₁ t₂} hne s hs₁ hs₂ => hne ?_)
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
          at hs₁ hs₂
        have himg₁ : s.image p_cov = tetFinset t₁ := by
          rcases hs₁ with rfl | rfl <;> exact hTetImage t₁ _
        have himg₂ : s.image p_cov = tetFinset t₂ := by
          rcases hs₂ with rfl | rfl <;> exact hTetImage t₂ _
        exact himg₁.symm.trans himg₂
    
    · intro t_til ht_til
      obtain ⟨t, ht, b₀, rfl⟩ := hOfMemCovTets t_til ht_til
      rw [hTetEqBase, Finset.card_image_of_injective _ (hInj_φ t.1 b₀)]
      exact hValid.2.2.1 t ht
    
    · intro w
      obtain ⟨t, ht, hw_t⟩ := hValid.2.2.2.1 (p_cov w)
      refine ⟨liftTetFor (p_cov w) (covSheet w) t, hMemCovTets t ht _, ?_⟩
      rw [hLiftTetFinset (p_cov w) (covSheet w) t ht hw_t]
      have hw_φ : φSec (p_cov w) (covSheet w) (p_cov w) = w :=
        (hφ_self (p_cov w) (covSheet w)).trans (hvert_ps w)
      have hmem := Finset.mem_image_of_mem (φSec (p_cov w) (covSheet w)) hw_t
      rwa [hw_φ] at hmem
    
    · have hFaceProj : ∀ (q : Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n) × Fin (2 * V.n))
          (a b c : Fin (2 * V.n)),
          zhTetHasOrientedFace q a b c = true →
          a ∈ tetFinset q ∧
          zhTetHasOrientedFace (p_cov q.1, p_cov q.2.1, p_cov q.2.2.1, p_cov q.2.2.2)
            (p_cov a) (p_cov b) (p_cov c) = true := by
        intro q a b c hface
        unfold zhTetHasOrientedFace zhEvenCycle3 at hface ⊢
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hface ⊢
        rcases hface with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                            (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                           (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                          (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
          simp [tetFinset]
      rintro q₁ hq₁ q₂ hq₂ hne a b c ⟨hf₁, hf₂⟩
      obtain ⟨t₁, ht₁, b₁, rfl⟩ := hOfMemCovTets q₁ hq₁
      obtain ⟨t₂, ht₂, b₂, rfl⟩ := hOfMemCovTets q₂ hq₂
      obtain ⟨ha₁, hpf₁⟩ := hFaceProj (covLiftTet t₁ b₁) a b c hf₁
      obtain ⟨ha₂, hpf₂⟩ := hFaceProj (covLiftTet t₂ b₂) a b c hf₂
      rw [hp_liftTet] at hpf₁ hpf₂
      by_cases ht_eq : t₁ = t₂
      · subst ht_eq
        have hs₁ := hTetSheet t₁ b₁ a ha₁
        have hs₂ := hTetSheet t₁ b₂ a ha₂
        have hb_eq : b₁ = b₂ := hz2_cancel_right b₁ b₂ (ε t₁.1 (p_cov a)) (hs₁.symm.trans hs₂)
        exact hne (hb_eq ▸ rfl)
      · exact hValid.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_eq (p_cov a) (p_cov b) (p_cov c) ⟨hpf₁, hpf₂⟩
    
    · intro w₀
      refine ⟨?_, ?_⟩
      · intro t_til ht_til hw₀_t
        obtain ⟨t, ht, b₀, rfl⟩ := hOfMemCovTets t_til ht_til
        have hp_in : p_cov w₀ ∈ tetFinset t := by
          rw [← hTetImage t b₀]; exact Finset.mem_image_of_mem p_cov hw₀_t
        change 0 < det3Vec
          (V.starPos (p_cov w₀) (p_cov (covLiftTet t b₀).2.1) -
            V.starPos (p_cov w₀) (p_cov (covLiftTet t b₀).1))
          (V.starPos (p_cov w₀) (p_cov (covLiftTet t b₀).2.2.1) -
            V.starPos (p_cov w₀) (p_cov (covLiftTet t b₀).1))
          (V.starPos (p_cov w₀) (p_cov (covLiftTet t b₀).2.2.2) -
            V.starPos (p_cov w₀) (p_cov (covLiftTet t b₀).1))
        dsimp [covLiftTet]
        rw [hp_vert, hp_vert, hp_vert, hp_vert]
        exact (hValid.2.2.2.2.2.1 (p_cov w₀)).1 t ht hp_in
      · intro y₁ hy₁ y₂ hy₂ hEq
        rw [hStarGeomPush, hStarGeomPush] at hEq
        have hpEq : pushBary p_cov y₁ = pushBary p_cov y₂ :=
          (hValid.2.2.2.2.2.1 (p_cov w₀)).2
            ((hStarBij w₀).mapsTo hy₁) ((hStarBij w₀).mapsTo hy₂) hEq
        exact (hStarBij w₀).injOn hy₁ hy₂ hpEq
    
    · intro f_til hcard hSimp
      obtain ⟨w₀, hw₀⟩ := hSimp.1
      obtain ⟨hv₀_f, hSimp_f, hf_eq, hcard_eq⟩ := hSimpDown f_til w₀ hSimp hw₀
      have hfeq := hFilterEq (p_cov w₀) (covSheet w₀) (f_til.image p_cov) hv₀_f
      rw [← hf_eq] at hfeq
      have hlen := congrArg List.length hfeq
      rw [List.length_map] at hlen
      change (covTets.filter (fun t => decide (f_til ⊆ tetFinset t))).length = 1 ∨
        (covTets.filter (fun t => decide (f_til ⊆ tetFinset t))).length = 2
      rw [hlen]
      exact hValid.2.2.2.2.2.2.1 (f_til.image p_cov) (hcard_eq.symm.trans hcard) hSimp_f
    
    · intro e_til hcard hSimp
      obtain ⟨w₀, hw₀⟩ := hSimp.1
      set v₀ := p_cov w₀
      set b₀ := covSheet w₀
      let φ := φSec v₀ b₀
      set e := e_til.image p_cov
      obtain ⟨hv₀_e, hSimp_e, he_eq, hcard_eq⟩ := hSimpDown e_til w₀ hSimp hw₀
      have he_card : e.card = 2 := hcard_eq.symm.trans hcard
      obtain ⟨hConn_e, hBdry_e, hInt_e⟩ := hValid.2.2.2.2.2.2.2.1 e he_card hSimp_e
      let lkEdges := (V.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let lkEdges_til :=
        (covTets.filter (fun t => decide (e_til ⊆ tetFinset t))).map (fun t => tetFinset t \ e_til)
      let lkVerts_til := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_til, w ∈ s)
      have hEdgesEq : lkEdges_til = lkEdges.map (fun s => s.image φ) := by
        dsimp [lkEdges_til, lkEdges]
        have hfeq := hFilterEq v₀ b₀ e hv₀_e
        rw [← he_eq] at hfeq
        rw [hfeq, List.map_map, List.map_map]
        refine List.map_congr_left (fun t ht_f => ?_)
        rw [List.mem_filter, decide_eq_true_eq] at ht_f
        change tetFinset (liftTetFor v₀ b₀ t) \ e_til = (tetFinset t \ e).image φ
        rw [hLiftTetFinset v₀ b₀ t ht_f.1 (ht_f.2 hv₀_e), he_eq]
        exact (Finset.image_sdiff (tetFinset t) e (hInj_φ v₀ b₀)).symm
      obtain ⟨hVertsEq_raw, hConnImp⟩ := hGraphConnImage φ (hInj_φ v₀ b₀) lkEdges
      have hVertsEq : lkVerts_til = lkVerts.image φ := by
        dsimp [lkVerts_til]; rw [hEdgesEq]; exact hVertsEq_raw
      have hConn_til : IsSimpleGraphConn lkVerts_til lkEdges_til := by
        dsimp [lkVerts_til]; rw [hEdgesEq]; exact hConnImp hConn_e
      have hDegEq : ∀ u : Fin V.n,
          (lkEdges_til.filter (fun s_til => decide (φ u ∈ s_til))).length =
            (lkEdges.filter (fun s => decide (u ∈ s))).length := by
        intro u
        rw [hEdgesEq, List.filter_map, List.length_map]
        refine congrArg List.length (List.filter_congr fun s _ => ?_)
        simp only [Function.comp_apply, decide_eq_decide]
        exact ⟨fun h => by
            rcases Finset.mem_image.mp h with ⟨u', hu', hEq⟩
            exact (hInj_φ v₀ b₀ hEq) ▸ hu',
          Finset.mem_image_of_mem φ⟩
      have hBdryIff_e :
          (∃ f_til : Finset (Fin (2 * V.n)), V_tilde.isBdryFace f_til ∧ e_til ⊆ f_til) ↔
          (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ e ⊆ f) := by
        rw [he_eq]; exact hHasBdryIff v₀ b₀ e hv₀_e
      change IsSimpleGraphConn lkVerts_til lkEdges_til ∧
        ((∃ f_til, V_tilde.isBdryFace f_til ∧ e_til ⊆ f_til) →
          (lkVerts_til.filter (fun w => (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 1)).card = 2 ∧
          ∀ w ∈ lkVerts_til, (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 1 ∨
            (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 2) ∧
        ((¬ ∃ f_til, V_tilde.isBdryFace f_til ∧ e_til ⊆ f_til) →
          ∀ w ∈ lkVerts_til, (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 2)
      refine ⟨hConn_til, ?_, ?_⟩
      · intro hbd_til
        obtain ⟨hcard2, hdeg12⟩ := hBdry_e (hBdryIff_e.mp hbd_til)
        refine ⟨?_, ?_⟩
        · have hFiltEq :
              lkVerts_til.filter (fun w => (lkEdges_til.filter (fun s => decide (w ∈ s))).length = 1) =
              (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).image φ := by
            rw [hVertsEq]
            ext w
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hdeg⟩
              rw [hDegEq u] at hdeg
              exact ⟨u, ⟨hu, hdeg⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hdeg⟩, rfl⟩
              rw [hDegEq u]
              exact ⟨⟨u, hu, rfl⟩, hdeg⟩
          rw [hFiltEq, Finset.card_image_of_injective _ (hInj_φ v₀ b₀)]
          exact hcard2
        · intro w hw
          rw [hVertsEq, Finset.mem_image] at hw
          rcases hw with ⟨u, hu, rfl⟩
          rw [hDegEq u]
          exact hdeg12 u hu
      · intro hnbd_til w hw
        have hnbd := fun h => hnbd_til (hBdryIff_e.mpr h)
        rw [hVertsEq, Finset.mem_image] at hw
        rcases hw with ⟨u, hu, rfl⟩
        rw [hDegEq u]
        exact hInt_e hnbd u hu
    
    · intro w₀
      set v₀ := p_cov w₀
      set b₀ := covSheet w₀
      let φ := φSec v₀ b₀
      have hw₀_φ : φ v₀ = w₀ := (hφ_self v₀ b₀).trans (hvert_ps w₀)
      have hSingEq : ({w₀} : Finset (Fin (2 * V.n))) = ({v₀} : Finset (Fin V.n)).image φ := by
        rw [Finset.image_singleton, hw₀_φ]
      obtain ⟨hConn_v, hBdry_v, hInt_v⟩ := hValid.2.2.2.2.2.2.2.2.1 v₀
      let lkTris := (V.tets.filter (fun t => decide (v₀ ∈ tetFinset t))).map (fun t => tetFinset t \ {v₀})
      let lkEdgesSet := (Finset.univ : Finset (Finset (Fin V.n))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      let lkTris_til :=
        (covTets.filter (fun t => decide (w₀ ∈ tetFinset t))).map (fun t => tetFinset t \ {w₀})
      let lkEdgesSet_til := (Finset.univ : Finset (Finset (Fin (2 * V.n)))).filter
        (fun s => s.card = 2 ∧ ∃ f ∈ lkTris_til, s ⊆ f)
      let lkVerts_til := Finset.univ.filter (fun w => ∃ f ∈ lkTris_til, w ∈ f)
      have hTrisEq : lkTris_til = lkTris.map (fun f => f.image φ) := by
        dsimp [lkTris_til, lkTris]
        have hfc₁ : covTets.filter (fun t => decide (w₀ ∈ tetFinset t)) =
            covTets.filter (fun t => decide (({w₀} : Finset (Fin (2 * V.n))) ⊆ tetFinset t)) :=
          List.filter_congr (fun t _ => decide_eq_decide.mpr Finset.singleton_subset_iff.symm)
        have hfc₂ : V.tets.filter (fun t => decide (v₀ ∈ tetFinset t)) =
            V.tets.filter (fun t => decide (({v₀} : Finset (Fin V.n)) ⊆ tetFinset t)) :=
          List.filter_congr (fun t _ => decide_eq_decide.mpr Finset.singleton_subset_iff.symm)
        rw [hfc₁, hfc₂, hSingEq, hFilterEq v₀ b₀ {v₀} (Finset.mem_singleton_self v₀),
          List.map_map, List.map_map]
        refine List.map_congr_left (fun t ht_f => ?_)
        rw [List.mem_filter, decide_eq_true_eq, Finset.singleton_subset_iff] at ht_f
        change tetFinset (liftTetFor v₀ b₀ t) \ ({v₀} : Finset (Fin V.n)).image φ =
          (tetFinset t \ {v₀}).image φ
        rw [hLiftTetFinset v₀ b₀ t ht_f.1 ht_f.2]
        exact (Finset.image_sdiff (tetFinset t) {v₀} (hInj_φ v₀ b₀)).symm
      obtain ⟨hVertsEq_raw, hConnImp⟩ := hGraphConnImage φ (hInj_φ v₀ b₀) lkTris
      have hVertsEq : lkVerts_til = lkVerts.image φ := by
        dsimp [lkVerts_til]; rw [hTrisEq]; exact hVertsEq_raw
      have hConn_til : IsSimpleGraphConn lkVerts_til lkTris_til := by
        dsimp [lkVerts_til]; rw [hTrisEq]; exact hConnImp hConn_v
      have hEdgesSetEq : lkEdgesSet_til = lkEdgesSet.image (fun s => s.image φ) := by
        ext s_til
        simp only [lkEdgesSet_til, lkEdgesSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hcard2, f_til, hf_til, hsub⟩
          rw [hTrisEq, List.mem_map] at hf_til
          rcases hf_til with ⟨f, hf, rfl⟩
          let s := s_til.image p_cov
          have hs_eq : s.image φ = s_til := by
            ext w
            constructor
            · intro hw
              rcases Finset.mem_image.mp hw with ⟨u, hu_s, rfl⟩
              rcases Finset.mem_image.mp hu_s with ⟨w', hw', rfl⟩
              have hw'_f : w' ∈ f.image φ := hsub hw'
              rcases Finset.mem_image.mp hw'_f with ⟨u', _, rfl⟩
              rwa [hp_φ]
            · intro hw
              rcases Finset.mem_image.mp (hsub hw) with ⟨u, _, rfl⟩
              exact Finset.mem_image_of_mem φ
                (by rw [← hp_φ v₀ b₀ u]; exact Finset.mem_image_of_mem p_cov hw)
          have hs_sub : s ⊆ f := by
            have himg := Finset.image_subset_image (f := p_cov) hsub
            rwa [hImage_p_φ] at himg
          have hs_card : s.card = 2 := by
            have hc := Finset.card_image_of_injective s (hInj_φ v₀ b₀)
            rw [hs_eq] at hc
            exact hc.symm.trans hcard2
          exact ⟨s, ⟨hs_card, f, hf, hs_sub⟩, hs_eq⟩
        · rintro ⟨s, ⟨hcard2, f, hf, hsub⟩, rfl⟩
          refine ⟨(Finset.card_image_of_injective s (hInj_φ v₀ b₀)).trans hcard2,
            f.image φ, ?_, Finset.image_subset_image hsub⟩
          rw [hTrisEq]; exact List.mem_map_of_mem hf
      have hCardV : lkVerts_til.card = lkVerts.card := by
        rw [hVertsEq]; exact Finset.card_image_of_injective _ (hInj_φ v₀ b₀)
      have hCardE : lkEdgesSet_til.card = lkEdgesSet.card := by
        rw [hEdgesSetEq]
        exact Finset.card_image_of_injective _ (Finset.image_injective (hInj_φ v₀ b₀))
      have hLenT : lkTris_til.length = lkTris.length := by
        rw [hTrisEq, List.length_map]
      have hBdryIff_v :
          (∃ f_til : Finset (Fin (2 * V.n)), V_tilde.isBdryFace f_til ∧ w₀ ∈ f_til) ↔
          (∃ f : Finset (Fin V.n), V.isBdryFace f ∧ v₀ ∈ f) := by
        simp_rw [← Finset.singleton_subset_iff]
        rw [hSingEq]
        exact hHasBdryIff v₀ b₀ {v₀} (Finset.mem_singleton_self v₀)
      change IsSimpleGraphConn lkVerts_til lkTris_til ∧
        ((∃ f_til, V_tilde.isBdryFace f_til ∧ w₀ ∈ f_til) →
          (lkVerts_til.card : ℤ) - (lkEdgesSet_til.card : ℤ) + (lkTris_til.length : ℤ) = 1) ∧
        ((¬ ∃ f_til, V_tilde.isBdryFace f_til ∧ w₀ ∈ f_til) →
          (lkVerts_til.card : ℤ) - (lkEdgesSet_til.card : ℤ) + (lkTris_til.length : ℤ) = 2)
      rw [hCardV, hCardE, hLenT, hBdryIff_v]
      exact ⟨hConn_til, hBdry_v, hInt_v⟩
    
    · rintro y ⟨t_til, ht_til, hy_simp⟩
      obtain ⟨t, ht, b₀, rfl⟩ := hOfMemCovTets t_til ht_til
      rw [hBaseMapPush y]
      refine hValid.2.2.2.2.2.2.2.2.2.2.1 ⟨t, ht, ?_⟩
      rw [← hTetImage t b₀]
      exact hPushSimplex _ y hy_simp
    
    · intro f_til hf_til
      obtain ⟨hbf_til, hf_old⟩ := (hOldBdryIff f_til).mp hf_til
      refine ⟨hbf_til, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      rw [hBaseMapPush y]
      exact (hValid.2.2.2.2.2.2.2.2.2.2.2 (f_til.image p_cov) hf_old).2
        ⟨pushBary p_cov y, hPushSimplex f_til y hy, rfl⟩

  
  have hm : 1 ≤ m := hDisk.1
  let zeroFin : Fin (2 * m + 1) := ⟨0, by omega⟩
  let rowStep : ℕ → ZMod 2 := fun r =>
    if hr : r + 1 < 2 * m + 1 then
      ε (f_V (⟨r, by omega⟩, zeroFin)) (f_V (⟨r + 1, hr⟩, zeroFin))
    else 0
  let rowZero : ℕ → ZMod 2 := fun i => ∑ r ∈ Finset.range i, rowStep r
  let colStep : Fin (2 * m + 1) → ℕ → ZMod 2 := fun x c =>
    if hc : c + 1 < 2 * m + 1 then
      ε (f_V (x, ⟨c, by omega⟩)) (f_V (x, ⟨c + 1, hc⟩))
    else 0
  let s_tilde : GridVert m → ZMod 2 := fun u =>
    rowZero u.1.val + ∑ c ∈ Finset.range u.2.val, colStep u.1 c
  let f_tilde : GridVert m → Fin V_tilde.n := fun u =>
    covVert (f_V u) (s_tilde u)

  have hp_ftil : ∀ u : GridVert m, p_cov (f_tilde u) = f_V u :=
    fun u => hp_vert (f_V u) (s_tilde u)
  have hs_ftil : ∀ u : GridVert m, covSheet (f_tilde u) = s_tilde u :=
    fun u => hs_vert (f_V u) (s_tilde u)

  have hColStep : ∀ (x : Fin (2 * m + 1)) (iy : ℕ) (hiy0 : iy < 2 * m + 1)
      (hiy1 : iy + 1 < 2 * m + 1),
      s_tilde (x, ⟨iy + 1, hiy1⟩) =
        s_tilde (x, ⟨iy, hiy0⟩) + ε (f_V (x, ⟨iy, hiy0⟩)) (f_V (x, ⟨iy + 1, hiy1⟩)) := by
    intro x iy hiy0 hiy1
    change rowZero x.val + ∑ c ∈ Finset.range (iy + 1), colStep x c =
      (rowZero x.val + ∑ c ∈ Finset.range iy, colStep x c) +
        ε (f_V (x, ⟨iy, hiy0⟩)) (f_V (x, ⟨iy + 1, hiy1⟩))
    rw [Finset.sum_range_succ, ← add_assoc]
    congr 1
    dsimp [colStep]
    simp only [hiy1, ↓reduceDIte]

  have hRowStep : ∀ (ix : ℕ) (hix0 : ix < 2 * m + 1) (hix1 : ix + 1 < 2 * m + 1)
      (iy : ℕ) (hiy : iy < 2 * m + 1),
      s_tilde (⟨ix + 1, hix1⟩, ⟨iy, hiy⟩) =
        s_tilde (⟨ix, hix0⟩, ⟨iy, hiy⟩) +
          ε (f_V (⟨ix, hix0⟩, ⟨iy, hiy⟩)) (f_V (⟨ix + 1, hix1⟩, ⟨iy, hiy⟩)) := by
    intro ix hix0 hix1 iy
    induction iy with
    | zero =>
      intro hiy
      have h0_eq : (⟨0, hiy⟩ : Fin (2 * m + 1)) = zeroFin := rfl
      rw [h0_eq]
      change rowZero (ix + 1) + ∑ c ∈ Finset.range 0, colStep ⟨ix + 1, hix1⟩ c =
        (rowZero ix + ∑ c ∈ Finset.range 0, colStep ⟨ix, hix0⟩ c) +
          ε (f_V (⟨ix, hix0⟩, zeroFin)) (f_V (⟨ix + 1, hix1⟩, zeroFin))
      simp only [Finset.sum_range_zero, add_zero, rowZero, Finset.sum_range_succ]
      congr 1
      dsimp [rowStep]
      simp only [hix1, ↓reduceDIte]
    | succ iy ih =>
      intro hiy1
      have hiy0 : iy < 2 * m + 1 := Nat.lt_of_succ_lt hiy1
      let v00 : GridVert m := (⟨ix, hix0⟩, ⟨iy, hiy0⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, hiy0⟩)
      let v01 : GridVert m := (⟨ix, hix0⟩, ⟨iy + 1, hiy1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
      obtain ⟨⟨t_LR, ht_LR, hsub_LR⟩, ⟨t_UL, ht_UL, hsub_UL⟩⟩ := hDisk.2.1 ix iy hix1 hiy1
      have h00_LR : f_V v00 ∈ tetFinset t_LR := hsub_LR (by simp [v00])
      have h10_LR : f_V v10 ∈ tetFinset t_LR := hsub_LR (by simp [v10])
      have h11_LR : f_V v11 ∈ tetFinset t_LR := hsub_LR (by simp [v11])
      have h00_UL : f_V v00 ∈ tetFinset t_UL := hsub_UL (by simp [v00])
      have h01_UL : f_V v01 ∈ tetFinset t_UL := hsub_UL (by simp [v01])
      have h11_UL : f_V v11 ∈ tetFinset t_UL := hsub_UL (by simp [v11])
      have hCoc_LR := hCoc.2.2 t_LR ht_LR _ h00_LR _ h10_LR _ h11_LR
      have hCoc_UL := hCoc.2.2 t_UL ht_UL _ h00_UL _ h01_UL _ h11_UL
      have hc11 : s_tilde v11 = s_tilde v10 + ε (f_V v10) (f_V v11) :=
        hColStep ⟨ix + 1, hix1⟩ iy hiy0 hiy1
      have hc01 : s_tilde v01 = s_tilde v00 + ε (f_V v00) (f_V v01) :=
        hColStep ⟨ix, hix0⟩ iy hiy0 hiy1
      have hr0 : s_tilde v10 = s_tilde v00 + ε (f_V v00) (f_V v10) := ih hiy0
      have heq_diag : ε (f_V v00) (f_V v10) + ε (f_V v10) (f_V v11) =
          ε (f_V v00) (f_V v01) + ε (f_V v01) (f_V v11) :=
        (hz2_coc_sum _ _ _ hCoc_LR).trans (hz2_coc_sum _ _ _ hCoc_UL).symm
      calc s_tilde (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
          = s_tilde v10 + ε (f_V v10) (f_V v11) := hc11
        _ = (s_tilde v00 + ε (f_V v00) (f_V v10)) + ε (f_V v10) (f_V v11) := by rw [hr0]
        _ = s_tilde v00 + (ε (f_V v00) (f_V v10) + ε (f_V v10) (f_V v11)) := add_assoc _ _ _
        _ = s_tilde v00 + (ε (f_V v00) (f_V v01) + ε (f_V v01) (f_V v11)) := by rw [heq_diag]
        _ = (s_tilde v00 + ε (f_V v00) (f_V v01)) + ε (f_V v01) (f_V v11) := (add_assoc _ _ _).symm
        _ = s_tilde (⟨ix, hix0⟩, ⟨iy + 1, hiy1⟩) +
              ε (f_V (⟨ix, hix0⟩, ⟨iy + 1, hiy1⟩)) (f_V (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)) := by
            rw [hc01]

  have hCellLift : ∀ (ix iy : ℕ) (hix1 : ix + 1 < 2 * m + 1) (hiy1 : iy + 1 < 2 * m + 1),
      let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
      let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
      let φ_cell := φSec (f_V v00) (s_tilde v00)
      (f_tilde v00 = φ_cell (f_V v00) ∧
       f_tilde v10 = φ_cell (f_V v10) ∧
       f_tilde v01 = φ_cell (f_V v01) ∧
       f_tilde v11 = φ_cell (f_V v11)) ∧
      (∀ u ∈ ({v00, v10, v11} : Finset (GridVert m)),
       ∀ v ∈ ({v00, v10, v11} : Finset (GridVert m)),
         s_tilde v - s_tilde u = ε (f_V u) (f_V v)) ∧
      (∀ u ∈ ({v00, v01, v11} : Finset (GridVert m)),
       ∀ v ∈ ({v00, v01, v11} : Finset (GridVert m)),
         s_tilde v - s_tilde u = ε (f_V u) (f_V v)) := by
    intro ix iy hix1 hiy1 v00 v10 v01 v11 φ_cell
    have hix0 : ix < 2 * m + 1 := by omega
    have hiy0 : iy < 2 * m + 1 := by omega
    obtain ⟨⟨t_LR, ht_LR, hsub_LR⟩, ⟨t_UL, ht_UL, hsub_UL⟩⟩ := hDisk.2.1 ix iy hix1 hiy1
    have h00_LR : f_V v00 ∈ tetFinset t_LR := hsub_LR (by simp [v00])
    have h10_LR : f_V v10 ∈ tetFinset t_LR := hsub_LR (by simp [v10])
    have h11_LR : f_V v11 ∈ tetFinset t_LR := hsub_LR (by simp [v11])
    have h00_UL : f_V v00 ∈ tetFinset t_UL := hsub_UL (by simp [v00])
    have h01_UL : f_V v01 ∈ tetFinset t_UL := hsub_UL (by simp [v01])
    have h11_UL : f_V v11 ∈ tetFinset t_UL := hsub_UL (by simp [v11])
    have hCoc_LR := hCoc.2.2 t_LR ht_LR (f_V v00) h00_LR (f_V v10) h10_LR (f_V v11) h11_LR
    have hs00 : s_tilde v00 = s_tilde v00 + ε (f_V v00) (f_V v00) := by
      rw [hCoc.1, add_zero]
    have hs10 : s_tilde v10 = s_tilde v00 + ε (f_V v00) (f_V v10) :=
      hRowStep ix hix0 hix1 iy hiy0
    have hs01 : s_tilde v01 = s_tilde v00 + ε (f_V v00) (f_V v01) :=
      hColStep ⟨ix, hix0⟩ iy hiy0 hiy1
    have hs11 : s_tilde v11 = s_tilde v00 + ε (f_V v00) (f_V v11) := by
      calc s_tilde v11 = s_tilde v10 + ε (f_V v10) (f_V v11) :=
            hColStep ⟨ix + 1, hix1⟩ iy hiy0 hiy1
        _ = (s_tilde v00 + ε (f_V v00) (f_V v10)) + ε (f_V v10) (f_V v11) := by rw [hs10]
        _ = s_tilde v00 + ε (f_V v00) (f_V v11) := by
            rw [add_assoc, hz2_coc_sum _ _ _ hCoc_LR]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp [f_tilde, φ_cell, φSec]; rw [← hs00]
    · dsimp [f_tilde, φ_cell, φSec]; rw [← hs10]
    · dsimp [f_tilde, φ_cell, φSec]; rw [← hs01]
    · dsimp [f_tilde, φ_cell, φSec]; rw [← hs11]
    · intro u hu v hv
      have hs_u : s_tilde u = s_tilde v00 + ε (f_V v00) (f_V u) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl; exacts [hs00, hs10, hs11]
      have hs_v : s_tilde v = s_tilde v00 + ε (f_V v00) (f_V v) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl; exacts [hs00, hs10, hs11]
      have hu_t : f_V u ∈ tetFinset t_LR := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl; exacts [h00_LR, h10_LR, h11_LR]
      have hv_t : f_V v ∈ tetFinset t_LR := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl; exacts [h00_LR, h10_LR, h11_LR]
      rw [hs_u, hs_v]
      exact hz2_coc_diff (s_tilde v00) _ _ _
        (hCoc.2.2 t_LR ht_LR (f_V v00) h00_LR (f_V u) hu_t (f_V v) hv_t)
    · intro u hu v hv
      have hs_u : s_tilde u = s_tilde v00 + ε (f_V v00) (f_V u) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl; exacts [hs00, hs01, hs11]
      have hs_v : s_tilde v = s_tilde v00 + ε (f_V v00) (f_V v) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl; exacts [hs00, hs01, hs11]
      have hu_t : f_V u ∈ tetFinset t_UL := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl; exacts [h00_UL, h01_UL, h11_UL]
      have hv_t : f_V v ∈ tetFinset t_UL := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl; exacts [h00_UL, h01_UL, h11_UL]
      rw [hs_u, hs_v]
      exact hz2_coc_diff (s_tilde v00) _ _ _
        (hCoc.2.2 t_UL ht_UL (f_V v00) h00_UL (f_V u) hu_t (f_V v) hv_t)

  have hLiftOldBdry : ∀ (g_b : Finset (Fin V.n)) (v₀ : Fin V.n) (b₀ : ZMod 2),
      g_b ∈ V.oldBdry → v₀ ∈ g_b →
      g_b.image (φSec v₀ b₀) ∈ V_tilde.oldBdry := by
    intro g_b v₀ b₀ hg_old hv₀
    have hg_bf : V.isBdryFace g_b := (hValid.2.2.2.2.2.2.2.2.2.2.2 g_b hg_old).1
    rw [hOldBdryIff]
    refine ⟨hBdryFaceUp v₀ b₀ g_b hg_bf hv₀, ?_⟩
    rwa [hImage_p_φ]

  have hDisk_til : IsValidZHGridDiskMap O_B M_bdry m V_tilde f_tilde := by
    refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    
    · intro ix iy hix1 hiy1
      let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
      let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
      let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
      let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
      obtain ⟨⟨hφ00, hφ10, hφ01, hφ11⟩, _, _⟩ := hCellLift ix iy hix1 hiy1
      obtain ⟨⟨t_LR, ht_LR, hsub_LR⟩, ⟨t_UL, ht_UL, hsub_UL⟩⟩ := hDisk.2.1 ix iy hix1 hiy1
      refine ⟨?_, ?_⟩
      · refine ⟨liftTetFor (f_V v00) (s_tilde v00) t_LR, hMemCovTets t_LR ht_LR _, ?_⟩
        rw [hLiftTetFinset (f_V v00) (s_tilde v00) t_LR ht_LR (hsub_LR (by simp [v00]))]
        change ({f_tilde v00, f_tilde v10, f_tilde v11} : Finset _) ⊆ _
        rw [hφ00, hφ10, hφ11]
        simpa only [Finset.image_insert, Finset.image_singleton] using
          Finset.image_subset_image (f := φSec (f_V v00) (s_tilde v00)) hsub_LR
      · refine ⟨liftTetFor (f_V v00) (s_tilde v00) t_UL, hMemCovTets t_UL ht_UL _, ?_⟩
        rw [hLiftTetFinset (f_V v00) (s_tilde v00) t_UL ht_UL (hsub_UL (by simp [v00]))]
        change ({f_tilde v00, f_tilde v01, f_tilde v11} : Finset _) ⊆ _
        rw [hφ00, hφ01, hφ11]
        simpa only [Finset.image_insert, Finset.image_singleton] using
          Finset.image_subset_image (f := φSec (f_V v00) (s_tilde v00)) hsub_UL
    
    · intro u hu
      obtain ⟨g_b, hg_old, hfu_in⟩ := hDisk.2.2.1 u hu
      refine ⟨g_b.image (φSec (f_V u) (s_tilde u)),
        hLiftOldBdry g_b (f_V u) (s_tilde u) hg_old hfu_in, ?_⟩
      have hft_eq : φSec (f_V u) (s_tilde u) (f_V u) = f_tilde u := hφ_self (f_V u) (s_tilde u)
      have hmem := Finset.mem_image_of_mem (φSec (f_V u) (s_tilde u)) hfu_in
      rwa [hft_eq] at hmem
    
    · intro ix hix1
      have hix0 : ix < 2 * m + 1 := by omega
      obtain ⟨⟨gb0, hgb0_old, hsub0⟩, ⟨gb1, hgb1_old, hsub1⟩⟩ := hDisk.2.2.2.1 ix hix1
      have hHorizEdge : ∀ (iy : ℕ) (hiy : iy < 2 * m + 1) (gb : Finset (Fin V.n)),
          gb ∈ V.oldBdry →
          ({f_V (⟨ix, hix0⟩, ⟨iy, hiy⟩), f_V (⟨ix + 1, hix1⟩, ⟨iy, hiy⟩)} : Finset (Fin V.n)) ⊆ gb →
          ∃ fb_til ∈ V_tilde.oldBdry,
            ({f_tilde (⟨ix, hix0⟩, ⟨iy, hiy⟩),
              f_tilde (⟨ix + 1, hix1⟩, ⟨iy, hiy⟩)} : Finset (Fin V_tilde.n)) ⊆ fb_til := by
        intro iy hiy gb hgb_old hsub
        let u₁ : GridVert m := (⟨ix, hix0⟩, ⟨iy, hiy⟩)
        let u₂ : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, hiy⟩)
        have hu₁_gb : f_V u₁ ∈ gb := hsub (by simp [u₁])
        refine ⟨gb.image (φSec (f_V u₁) (s_tilde u₁)),
          hLiftOldBdry gb (f_V u₁) (s_tilde u₁) hgb_old hu₁_gb, ?_⟩
        have hf₁ : f_tilde u₁ = φSec (f_V u₁) (s_tilde u₁) (f_V u₁) :=
          (hφ_self (f_V u₁) (s_tilde u₁)).symm
        have hf₂ : f_tilde u₂ = φSec (f_V u₁) (s_tilde u₁) (f_V u₂) := by
          dsimp [f_tilde, φSec, u₁, u₂]
          rw [hRowStep ix hix0 hix1 iy hiy]
        change ({f_tilde u₁, f_tilde u₂} : Finset _) ⊆ _
        rw [hf₁, hf₂]
        simpa only [Finset.image_insert, Finset.image_singleton] using
          Finset.image_subset_image (f := φSec (f_V u₁) (s_tilde u₁)) hsub
      exact ⟨hHorizEdge 0 (by omega) gb0 hgb0_old hsub0,
             hHorizEdge (2 * m) (by omega) gb1 hgb1_old hsub1⟩
    
    · intro iy hiy1
      have hiy0 : iy < 2 * m + 1 := by omega
      obtain ⟨⟨gb0, hgb0_old, hsub0⟩, ⟨gb1, hgb1_old, hsub1⟩⟩ := hDisk.2.2.2.2.1 iy hiy1
      have hVertEdge : ∀ (x : Fin (2 * m + 1)) (gb : Finset (Fin V.n)),
          gb ∈ V.oldBdry →
          ({f_V (x, ⟨iy, hiy0⟩), f_V (x, ⟨iy + 1, hiy1⟩)} : Finset (Fin V.n)) ⊆ gb →
          ∃ fb_til ∈ V_tilde.oldBdry,
            ({f_tilde (x, ⟨iy, hiy0⟩),
              f_tilde (x, ⟨iy + 1, hiy1⟩)} : Finset (Fin V_tilde.n)) ⊆ fb_til := by
        intro x gb hgb_old hsub
        let u₁ : GridVert m := (x, ⟨iy, hiy0⟩)
        let u₂ : GridVert m := (x, ⟨iy + 1, hiy1⟩)
        have hu₁_gb : f_V u₁ ∈ gb := hsub (by simp [u₁])
        refine ⟨gb.image (φSec (f_V u₁) (s_tilde u₁)),
          hLiftOldBdry gb (f_V u₁) (s_tilde u₁) hgb_old hu₁_gb, ?_⟩
        have hf₁ : f_tilde u₁ = φSec (f_V u₁) (s_tilde u₁) (f_V u₁) :=
          (hφ_self (f_V u₁) (s_tilde u₁)).symm
        have hf₂ : f_tilde u₂ = φSec (f_V u₁) (s_tilde u₁) (f_V u₂) := by
          dsimp [f_tilde, φSec, u₁, u₂]
          rw [hColStep x iy hiy0 hiy1]
        change ({f_tilde u₁, f_tilde u₂} : Finset _) ⊆ _
        rw [hf₁, hf₂]
        simpa only [Finset.image_insert, Finset.image_singleton] using
          Finset.image_subset_image (f := φSec (f_V u₁) (s_tilde u₁)) hsub
      exact ⟨hVertEdge ⟨0, by omega⟩ gb0 hgb0_old hsub0,
             hVertEdge ⟨2 * m, by omega⟩ gb1 hgb1_old hsub1⟩
    
    · rintro fb_til hbf_til ⟨u, hu_bd, hfu_in⟩
      have hbf_down : V.isBdryFace (fb_til.image p_cov) := hBdryFaceDown fb_til hbf_til
      have hfu_down : f_V u ∈ fb_til.image p_cov := by
        rw [← hp_ftil u]; exact Finset.mem_image_of_mem p_cov hfu_in
      obtain ⟨hold_down, hOB_down⟩ := hDisk.2.2.2.2.2.1 (fb_til.image p_cov) hbf_down ⟨u, hu_bd, hfu_down⟩
      refine ⟨(hOldBdryIff fb_til).mpr ⟨hbf_til, hold_down⟩, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      rw [hBaseMapPush y]
      exact hOB_down ⟨pushBary p_cov y, hPushSimplex fb_til y hy, rfl⟩
    
    · have hBaseTri : ∀ (K : ZHLoopMan3 N_base) (a b c : Fin K.n) (c₁ c₂ c₃ : ℝ),
          K.baseMap (fun k =>
            (if k = a then c₁ else 0) + (if k = b then c₂ else 0) + (if k = c then c₃ else 0)) =
          c₁ • K.baseVert a + c₂ • K.baseVert b + c₃ • K.baseVert c := by
        intro K a b c c₁ c₂ c₃
        dsimp [ZHLoopMan3.baseMap]
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hBaryEq : ∀ p : ℝ × ℝ,
          V_tilde.baseMap (gridDiskBary m f_tilde p) = V.baseMap (gridDiskBary m f_V p) := by
        intro p
        unfold gridDiskBary
        simp only [hm, ↓reduceDIte]
        split_ifs <;>
        · rw [hBaseTri, hBaseTri]
          change _ • V.baseVert (p_cov (f_tilde _)) + _ • V.baseVert (p_cov (f_tilde _)) +
              _ • V.baseVert (p_cov (f_tilde _)) = _
          rw [hp_ftil, hp_ftil, hp_ftil]
      have hLoopEq :
          (fun t => V_tilde.baseMap (gridDiskBary m f_tilde (sqPerimParam 1 (8 * t)))) =
          (fun t => V.baseMap (gridDiskBary m f_V (sqPerimParam 1 (8 * t)))) :=
        funext fun t => hBaryEq (sqPerimParam 1 (8 * t))
      rw [hLoopEq]
      exact hDisk.2.2.2.2.2.2

  
  have hSingLt : gridSingComplexity m f_tilde < gridSingComplexity m f_V := by
    let S_til : Finset (GridVert m × GridVert m) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ f_tilde p.1 = f_tilde p.2)
    let S_V : Finset (GridVert m × GridVert m) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ f_V p.1 = f_V p.2)
    change S_til.card < S_V.card
    have hSubS : S_til ⊆ S_V := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, hq.2.1, ?_⟩
      rw [← hp_ftil q.1, ← hp_ftil q.2, hq.2.2]
    by_contra hNotLt
    have hEqS : S_til = S_V := Finset.eq_of_subset_of_card_le hSubS (not_lt.mp hNotLt)
    have hSheetConst : ∀ u v : GridVert m, f_V u = f_V v → s_tilde u = s_tilde v := by
      intro u v hf_eq
      by_cases huv : u = v
      · rw [huv]
      · have hmem_V : (u, v) ∈ S_V :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hf_eq⟩
        rw [← hEqS, Finset.mem_filter] at hmem_V
        rw [← hs_ftil u, ← hs_ftil v, hmem_V.2.2]
    classical
    let s_X : Fin V.n → ZMod 2 :=
      fun a => if h : ∃ u : GridVert m, f_V u = a then s_tilde (Classical.choose h) else 0
    have hsX_val : ∀ u : GridVert m, s_X (f_V u) = s_tilde u := by
      intro u
      have hex : ∃ w : GridVert m, f_V w = f_V u := ⟨u, rfl⟩
      dsimp [s_X]
      simp only [hex, ↓reduceDIte]
      exact hSheetConst (Classical.choose hex) u (Classical.choose_spec hex)
    apply hNotGridCob
    refine ⟨s_X, fun a b hEdge => ?_⟩
    rcases hEdge with ⟨ix, iy, hix1, hiy1, hTri⟩
    let v00 : GridVert m := (⟨ix, by omega⟩, ⟨iy, by omega⟩)
    let v10 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy, by omega⟩)
    let v01 : GridVert m := (⟨ix, by omega⟩, ⟨iy + 1, hiy1⟩)
    let v11 : GridVert m := (⟨ix + 1, hix1⟩, ⟨iy + 1, hiy1⟩)
    obtain ⟨_, hDiffLR, hDiffUL⟩ := hCellLift ix iy hix1 hiy1
    rcases hTri with hLR | hUL
    · have ha_mem : a ∈ ({f_V v00, f_V v10, f_V v11} : Finset (Fin V.n)) :=
        hLR (by simp)
      have hb_mem : b ∈ ({f_V v00, f_V v10, f_V v11} : Finset (Fin V.n)) :=
        hLR (by simp)
      have hex_a : ∃ u ∈ ({v00, v10, v11} : Finset (GridVert m)), f_V u = a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl | rfl
        · exact ⟨v00, by simp, rfl⟩
        · exact ⟨v10, by simp, rfl⟩
        · exact ⟨v11, by simp, rfl⟩
      have hex_b : ∃ v ∈ ({v00, v10, v11} : Finset (GridVert m)), f_V v = b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl | rfl
        · exact ⟨v00, by simp, rfl⟩
        · exact ⟨v10, by simp, rfl⟩
        · exact ⟨v11, by simp, rfl⟩
      rcases hex_a with ⟨u, hu, rfl⟩
      rcases hex_b with ⟨v, hv, rfl⟩
      rw [hsX_val u, hsX_val v, (hDiffLR u hu v hv).symm]
    · have ha_mem : a ∈ ({f_V v00, f_V v01, f_V v11} : Finset (Fin V.n)) :=
        hUL (by simp)
      have hb_mem : b ∈ ({f_V v00, f_V v01, f_V v11} : Finset (Fin V.n)) :=
        hUL (by simp)
      have hex_a : ∃ u ∈ ({v00, v01, v11} : Finset (GridVert m)), f_V u = a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        rcases ha_mem with rfl | rfl | rfl
        · exact ⟨v00, by simp, rfl⟩
        · exact ⟨v01, by simp, rfl⟩
        · exact ⟨v11, by simp, rfl⟩
      have hex_b : ∃ v ∈ ({v00, v01, v11} : Finset (GridVert m)), f_V v = b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl | rfl
        · exact ⟨v00, by simp, rfl⟩
        · exact ⟨v01, by simp, rfl⟩
        · exact ⟨v11, by simp, rfl⟩
      rcases hex_a with ⟨u, hu, rfl⟩
      rcases hex_b with ⟨v, hv, rfl⟩
      rw [hsX_val u, hsX_val v, (hDiffUL u hu v hv).symm]

  exact ⟨V_tilde, p_cov, τ_cov, f_tilde, hValid_til, hDoubleCov, hDisk_til, hSingLt⟩


theorem zh_unsubdivided_derived_nhd_and_zmod2_cover_step : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (m : ℕ) (K : ZHLoopMan3 N_base) (f : GridVert m → Fin K.n),
      IsValidZHLoopMan3 M_carr M_bdry K →
      IsValidZHGridDiskMap O_B M_bdry m K f →
      ∃ (V : ZHLoopMan3 N_base) (ι_V : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
        (f_V : GridVert m → Fin V.n),
        IsValidZHLoopMan3 M_carr M_bdry V ∧
        IsZHSubmanifoldInclusion V K ι_V ∧
        IsValidZHGridDiskMap O_B M_bdry m V f_V ∧
        gridSingComplexity m f_V = gridSingComplexity m f ∧
        (HasTrivialZHZMod2H1 V ∨
          ∃ (V_tilde : ZHLoopMan3 N_base)
            (p_cov : Fin V_tilde.n → Fin V.n)
            (τ_cov : Fin V_tilde.n → Fin V_tilde.n)
            (f_tilde : GridVert m → Fin V_tilde.n),
            IsValidZHLoopMan3 M_carr M_bdry V_tilde ∧
            IsZHZMod2DoubleCover V V_tilde p_cov τ_cov ∧
            IsValidZHGridDiskMap O_B M_bdry m V_tilde f_tilde ∧
            gridSingComplexity m f_tilde < gridSingComplexity m f) :=
by
  have hIncComp : ∀ {N_base : ℕ} {V K' K : ZHLoopMan3 N_base}
      {ι₂ : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ)}
      {ι₁ : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)},
      IsZHSubmanifoldInclusion V K' ι₂ →
      IsZHSubmanifoldInclusion K' K ι₁ →
      IsZHSubmanifoldInclusion V K (ι₁.comp ι₂) := by
    rintro N_base V K' K ι₂ ι₁
      ⟨hMaps₂, hInj₂, hBase₂, hTet₂, hBdryBack₂, hOldFwd₂⟩
      ⟨hMaps₁, hInj₁, hBase₁, hTet₁, hBdryBack₁, hOldFwd₁⟩
    refine ⟨hMaps₁.comp hMaps₂,
      fun w₁ hw₁ w₂ hw₂ hEq => hInj₂ hw₁ hw₂ (hInj₁ (hMaps₂ hw₁) (hMaps₂ hw₂) hEq),
      fun w => (hBase₁ (ι₂ w)).trans (hBase₂ w),
      ?_,
      fun w hw hBdry => hBdryBack₂ w hw (hBdryBack₁ (ι₂ w) (hMaps₂ hw) hBdry),
      fun w hw hNotNew =>
        let ⟨hBdry', hNotNew'⟩ := hOldFwd₂ w hw hNotNew
        hOldFwd₁ (ι₂ w) hBdry' hNotNew'⟩
    intro t_V ht_V
    obtain ⟨t_K', ht_K', hSub₂⟩ := hTet₂ t_V ht_V
    obtain ⟨t_K, ht_K, hSub₁⟩ := hTet₁ t_K' ht_K'
    refine ⟨t_K, ht_K, ?_⟩
    rintro z ⟨w, hw, rfl⟩
    exact hSub₁ ⟨ι₂ w, hSub₂ ⟨w, hw, rfl⟩, rfl⟩
  intro N_base M_carr M_bdry O_B m K f hValid_K hDisk_K
  obtain ⟨K', ι₁, f', hValid_K', hInc₁, hDisk_K', hSing₁, hFull⟩ :=
    zh_chordal_edge_bisection_to_grid_one_full N_base M_carr M_bdry O_B
      m K f hValid_K hDisk_K
  obtain ⟨V, ι₂, f_V, hValid_V, hInc₂, hDisk_V, hSing₂, hCochain⟩ :=
    zh_truncated_derived_nhd_and_cochain_retraction N_base M_carr M_bdry O_B
      m K' f' hValid_K' hDisk_K' hFull
  let ι_V : (Fin V.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := ι₁.comp ι₂
  have hInc_V : IsZHSubmanifoldInclusion V K ι_V := hIncComp hInc₂ hInc₁
  have hSing_V : gridSingComplexity m f_V = gridSingComplexity m f := hSing₂.trans hSing₁
  refine ⟨V, ι_V, f_V, hValid_V, hInc_V, hDisk_V, hSing_V, ?_⟩
  by_cases hTriv : HasTrivialZHZMod2H1 V
  · exact Or.inl hTriv
  · obtain ⟨V_tilde, p_cov, τ_cov, f_tilde, hValid_til, hCov, hDisk_til, hLt⟩ :=
      zh_zmod2_double_cover_and_grid_sing_descent N_base M_carr M_bdry O_B
        m V f_V hValid_V hDisk_V hCochain hTriv
    rw [hSing_V] at hLt
    exact Or.inr ⟨V_tilde, p_cov, τ_cov, f_tilde, hValid_til, hCov, hDisk_til, hLt⟩

