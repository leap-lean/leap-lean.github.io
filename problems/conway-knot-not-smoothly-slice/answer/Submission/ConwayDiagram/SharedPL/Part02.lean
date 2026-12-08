import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem comb_disk2_interior_apex_peel_valid : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (i : Fin cyc.length) (f₀ : Finset (Fin N)) (w : Fin N),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      Surf2BdryCycleSpec N tris cyc →
      2 ≤ tris.length →
      f₀ ∈ tris →
      w ∉ cyc →
      f₀ = ({cyc[i.val]'i.isLt,
             cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
             w} : Finset (Fin N)) →
      IsInteriorApexPeel N tris cyc i f₀ w :=
by
  intro N tris cyc i f₀ w hDisk hWalk hBdry hLen2 hf₀ hw hf₀_eq
  let M : ℕ := cyc.length
  have hM3 : 3 ≤ M := hWalk.1
  have hM_pos : 0 < M := Nat.zero_lt_of_lt i.isLt
  let b₀ : Fin N := cyc[i.val]'i.isLt
  let b₁ : Fin N := cyc[(i.val + 1) % M]'(Nat.mod_lt _ hM_pos)
  let tris' : List (Finset (Fin N)) := tris.erase f₀
  let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
  let e₀₁ : Finset (Fin N) := ({b₀, b₁} : Finset (Fin N))
  let e₀w : Finset (Fin N) := ({b₀, w} : Finset (Fin N))
  let ew₁ : Finset (Fin N) := ({w, b₁} : Finset (Fin N))

  
  have hb₀_cyc : b₀ ∈ cyc := List.getElem_mem _
  have hb₁_cyc : b₁ ∈ cyc := List.getElem_mem _
  have hb₀w : b₀ ≠ w := fun h => hw (h ▸ hb₀_cyc)
  have hb₁w : b₁ ≠ w := fun h => hw (h ▸ hb₁_cyc)
  have he₀₁_bdry : e₀₁ ∈ surf2BdryEdges N tris := hWalk.2.2.2 i
  have he₀₁_edge : e₀₁ ∈ surf2Edges N tris := (Finset.mem_filter.mp he₀₁_bdry).1
  have he₀₁_mult : (tris.filter (fun f => decide (e₀₁ ⊆ f))).length = 1 :=
    (Finset.mem_filter.mp he₀₁_bdry).2
  have hb₀₁ : b₀ ≠ b₁ := by
    intro h
    have hc : e₀₁.card = 2 := (Finset.mem_filter.mp he₀₁_edge).2.1
    dsimp only [e₀₁] at hc
    rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at hc
    omega

  have hGetCongr : ∀ {α : Type} (L : List α) {r₁ r₂ : ℕ} (h₁ : r₁ < L.length) (h₂ : r₂ < L.length),
      r₁ = r₂ → L[r₁]'h₁ = L[r₂]'h₂ := by
    rintro α L r₁ _ h₁ _ rfl; rfl

  have hFilterEraseFalse : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α) (p : α → Bool),
      p a = false → (L.erase a).filter p = L.filter p := by
    intro α _ L a p hpa
    induction L with
    | nil => simp
    | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa
        simp [List.erase_cons_head, hpa]
      · rw [List.erase_cons_tail (by simp [hxa])]
        cases hpx : p x <;> simp [List.filter_cons, hpx, ih]

  have hFilterEraseTrue : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α) (p : α → Bool),
      a ∈ L → p a = true → ((L.erase a).filter p).length + 1 = (L.filter p).length := by
    intro α _ L a p ha hpa
    induction L with
    | nil => simp at ha
    | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa
        simp [List.erase_cons_head, hpa]
      · have ha_xs : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact absurd rfl hxa
          · exact h
        rw [List.erase_cons_tail (by simp [hxa])]
        cases hpx : p x <;> simp [List.filter_cons, hpx] <;> have := ih ha_xs <;> omega

  have hLkDeg : ∀ (L : List (Finset (Fin N))) (v u : Fin N),
      (((L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
        (fun s => decide (u ∈ s))).length =
      (L.filter (fun f => decide (u ∈ f \ {v}) && decide (v ∈ f))).length := by
    intro L v u
    rw [List.filter_map, List.length_map, List.filter_filter]
    rfl

  have hLkMemIff : ∀ (E : List (Finset (Fin N))) (u : Fin N),
      u ∈ (Finset.univ : Finset (Fin N)).filter (fun z => ∃ s ∈ E, z ∈ s) ↔
        0 < (E.filter (fun s => decide (u ∈ s))).length := by
    intro E u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_pos_iff_exists_mem,
      List.mem_filter, decide_eq_true_eq]

  have hReflSymm : ∀ {α : Type} {R : α → α → Prop},
      (∀ a b, R a b → R b a) →
      ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hSym a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hSym _ _ hstep) ih

  
  have hEraseLen : tris'.length + 1 = tris.length := List.length_erase_add_one hf₀
  have hTris'Ne : tris' ≠ [] := by
    intro h
    have h0 : tris'.length = 0 := by simp [h]
    omega
  have hTris'Nodup : tris'.Nodup := hDisk.2.1.erase f₀
  have hTris'Card3 : ∀ f ∈ tris', f.card = 3 :=
    fun f hf => hDisk.2.2.1 f (List.mem_of_mem_erase hf)

  have hf₀_b : f₀ = ({b₀, b₁, w} : Finset (Fin N)) := hf₀_eq
  have he₀₁_sub : e₀₁ ⊆ f₀ := by
    rw [hf₀_b]; intro x hx
    simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have he₀w_sub : e₀w ⊆ f₀ := by
    rw [hf₀_b]; intro x hx
    simp only [e₀w, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have hew₁_sub : ew₁ ⊆ f₀ := by
    rw [hf₀_b]; intro x hx
    simp only [ew₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have he₀w_card : e₀w.card = 2 := Finset.card_pair hb₀w
  have hew₁_card : ew₁.card = 2 := Finset.card_pair hb₁w.symm

  have hTwoSub_f₀ : ∀ e : Finset (Fin N), e.card = 2 → e ⊆ f₀ → e = e₀₁ ∨ e = e₀w ∨ e = ew₁ := by
    intro e he_card he_sub
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he_card
    have hx : x ∈ ({b₀, b₁, w} : Finset (Fin N)) := hf₀_b ▸ he_sub (Finset.mem_insert_self x {y})
    have hy : y ∈ ({b₀, b₁, w} : Finset (Fin N)) :=
      hf₀_b ▸ he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx0 | hx1 | hxw <;> rcases hy with hy0 | hy1 | hyw
    · exact absurd (hx0.trans hy0.symm) hxy
    · rw [hx0, hy1]; exact Or.inl rfl
    · rw [hx0, hyw]; exact Or.inr (Or.inl rfl)
    · rw [hx1, hy0]; exact Or.inl (Finset.pair_comm b₁ b₀)
    · exact absurd (hx1.trans hy1.symm) hxy
    · rw [hx1, hyw]; exact Or.inr (Or.inr (Finset.pair_comm b₁ w))
    · rw [hxw, hy0]; exact Or.inr (Or.inl (Finset.pair_comm w b₀))
    · rw [hxw, hy1]; exact Or.inr (Or.inr rfl)
    · exact absurd (hxw.trans hyw.symm) hxy

  have he₀₁_ne_0w : e₀₁ ≠ e₀w := by
    intro h
    have hw_mem : w ∈ e₀₁ := h ▸ (by simp [e₀w])
    simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with hw0 | hw1
    · exact hb₀w hw0.symm
    · exact hb₁w hw1.symm
  have he₀₁_ne_w1 : e₀₁ ≠ ew₁ := by
    intro h
    have hw_mem : w ∈ e₀₁ := h ▸ (by simp [ew₁])
    simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with hw0 | hw1
    · exact hb₀w hw0.symm
    · exact hb₁w hw1.symm

  have he₀₁_mult' : (tris'.filter (fun f => decide (e₀₁ ⊆ f))).length = 0 := by
    have h := hFilterEraseTrue tris f₀ (fun f => decide (e₀₁ ⊆ f)) hf₀ (decide_eq_true he₀₁_sub)
    dsimp only [tris']
    omega
  have he₀₁_no_tri' : ∀ f' ∈ tris', ¬ (e₀₁ ⊆ f') := by
    intro f' hf' hsub
    have hmem : f' ∈ tris'.filter (fun f => decide (e₀₁ ⊆ f)) :=
      List.mem_filter.mpr ⟨hf', decide_eq_true hsub⟩
    have hpos : 0 < (tris'.filter (fun f => decide (e₀₁ ⊆ f))).length := List.length_pos_of_mem hmem
    omega
  have he₀₁_not_edge' : e₀₁ ∉ surf2Edges N tris' := by
    intro he
    obtain ⟨_, f', hf', hsub⟩ := (Finset.mem_filter.mp he).2
    exact he₀₁_no_tri' f' hf' hsub

  have hIntSubEdge : ∀ e : Finset (Fin N), e.card = 2 → e ⊆ f₀ → w ∈ e →
      e ∈ surf2Edges N tris ∧
      (tris'.filter (fun f => decide (e ⊆ f))).length = 1 ∧
      e ∈ surf2Edges N tris' ∧
      e ∈ surf2BdryEdges N tris' ∧
      (∃ f' ∈ tris', e ⊆ f') := by
    intro e hc2 hsub hw_e
    have he_edge : e ∈ surf2Edges N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f₀, hf₀, hsub⟩
    have he_not_bdry : e ∉ surf2BdryEdges N tris :=
      fun hb => hw ((hWalk.2.2.1 w).mpr ⟨e, hb, hw_e⟩)
    have he_mult2 : (tris.filter (fun f => decide (e ⊆ f))).length = 2 := by
      rcases hDisk.2.2.2.1 e he_edge with h1 | h2
      · exfalso; exact he_not_bdry (Finset.mem_filter.mpr ⟨he_edge, h1⟩)
      · exact h2
    have he_mult1' : (tris'.filter (fun f => decide (e ⊆ f))).length = 1 := by
      have h := hFilterEraseTrue tris f₀ (fun f => decide (e ⊆ f)) hf₀ (decide_eq_true hsub)
      dsimp only [tris']
      omega
    obtain ⟨f', hf'_flt⟩ := List.length_pos_iff_exists_mem.mp
      (show 0 < (tris'.filter (fun f => decide (e ⊆ f))).length by omega)
    have hf'_mem : f' ∈ tris' := (List.mem_filter.mp hf'_flt).1
    have hf'_sub : e ⊆ f' := of_decide_eq_true (List.mem_filter.mp hf'_flt).2
    have he_edge' : e ∈ surf2Edges N tris' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f', hf'_mem, hf'_sub⟩
    have he_bdry' : e ∈ surf2BdryEdges N tris' :=
      Finset.mem_filter.mpr ⟨he_edge', he_mult1'⟩
    exact ⟨he_edge, he_mult1', he_edge', he_bdry', f', hf'_mem, hf'_sub⟩

  obtain ⟨he₀w_edge, he₀w_mult1', he₀w_edge', he₀w_bdry', f₀w, hf₀w_mem, hf₀w_sub⟩ :=
    hIntSubEdge e₀w he₀w_card he₀w_sub (by simp [e₀w])
  obtain ⟨hew₁_edge, hew₁_mult1', hew₁_edge', hew₁_bdry', fw₁, hfw₁_mem, hfw₁_sub⟩ :=
    hIntSubEdge ew₁ hew₁_card hew₁_sub (by simp [ew₁])

  have hNonSubEdge : ∀ e : Finset (Fin N), ¬ (e ⊆ f₀) →
      (tris'.filter (fun f => decide (e ⊆ f))).length =
        (tris.filter (fun f => decide (e ⊆ f))).length ∧
      (e ∈ surf2Edges N tris' ↔ e ∈ surf2Edges N tris) ∧
      (e ∈ surf2BdryEdges N tris' ↔ e ∈ surf2BdryEdges N tris) := by
    intro e hnsub
    have hflt : tris'.filter (fun f => decide (e ⊆ f)) = tris.filter (fun f => decide (e ⊆ f)) :=
      hFilterEraseFalse tris f₀ (fun f => decide (e ⊆ f)) (decide_eq_false hnsub)
    have hex : (∃ f ∈ tris', e ⊆ f) ↔ (∃ f ∈ tris, e ⊆ f) := by
      constructor
      · rintro ⟨f, hf', hsub⟩; exact ⟨f, List.mem_of_mem_erase hf', hsub⟩
      · rintro ⟨f, hf, hsub⟩
        have hne : f ≠ f₀ := fun h => hnsub (h ▸ hsub)
        exact ⟨f, (List.Nodup.mem_erase_iff hDisk.2.1).mpr ⟨hne, hf⟩, hsub⟩
    have hedge : e ∈ surf2Edges N tris' ↔ e ∈ surf2Edges N tris := by
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, hex]
    have hbdry : e ∈ surf2BdryEdges N tris' ↔ e ∈ surf2BdryEdges N tris := by
      simp only [surf2BdryEdges, Finset.mem_filter]
      rw [hedge, hflt]
    exact ⟨congrArg List.length hflt, hedge, hbdry⟩

  have hEdgesEq : surf2Edges N tris' = (surf2Edges N tris).erase e₀₁ := by
    ext e
    by_cases he01 : e = e₀₁
    · subst he01
      simp [he₀₁_not_edge']
    · rw [Finset.mem_erase, and_iff_right he01]
      by_cases hsub : e ⊆ f₀
      · by_cases hc2 : e.card = 2
        · rcases hTwoSub_f₀ e hc2 hsub with rfl | rfl | rfl
          · exact absurd rfl he01
          · simp [he₀w_edge', he₀w_edge]
          · simp [hew₁_edge', hew₁_edge]
        · simp [surf2Edges, hc2]
      · exact (hNonSubEdge e hsub).2.1

  have hEdgesCard : (surf2Edges N tris').card + 1 = (surf2Edges N tris).card := by
    rw [hEdgesEq]
    exact Finset.card_erase_add_one he₀₁_edge

  have hD4' : ∀ e ∈ surf2Edges N tris',
      (tris'.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris'.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he'
    have hc2 : e.card = 2 := (Finset.mem_filter.mp he').2.1
    by_cases hsub : e ⊆ f₀
    · rcases hTwoSub_f₀ e hc2 hsub with rfl | rfl | rfl
      · exact absurd he' he₀₁_not_edge'
      · exact Or.inl he₀w_mult1'
      · exact Or.inl hew₁_mult1'
    · rw [(hNonSubEdge e hsub).1]
      exact hDisk.2.2.2.1 e ((hNonSubEdge e hsub).2.1.mp he')

  have hBdryEq : surf2BdryEdges N tris' =
      ((surf2BdryEdges N tris).erase e₀₁) ∪ ({e₀w, ew₁} : Finset (Finset (Fin N))) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases he01 : e = e₀₁
    · subst he01
      have hnot_b' : e₀₁ ∉ surf2BdryEdges N tris' :=
        fun hb => he₀₁_not_edge' (Finset.mem_filter.mp hb).1
      simp [hnot_b', he₀₁_ne_0w, he₀₁_ne_w1]
    · by_cases he0w : e = e₀w
      · subst he0w; simp [he₀w_bdry']
      · by_cases hew1 : e = ew₁
        · subst hew1; simp [hew₁_bdry']
        · simp only [ne_eq, he01, not_false_eq_true, true_and, he0w, hew1, or_false]
          by_cases hsub : e ⊆ f₀
          · by_cases hc2 : e.card = 2
            · rcases hTwoSub_f₀ e hc2 hsub with rfl | rfl | rfl
              · exact absurd rfl he01
              · exact absurd rfl he0w
              · exact absurd rfl hew1
            · constructor
              · intro hb
                exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1 hc2
              · intro hb
                exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1 hc2
          · exact (hNonSubEdge e hsub).2.2

  have hVertsEq : surf2Verts N tris' = surf2Verts N tris := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf', hv⟩
      exact ⟨f, List.mem_of_mem_erase hf', hv⟩
    · rintro ⟨f, hf, hv⟩
      by_cases hff₀ : f = f₀
      · rw [hff₀, hf₀_b] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv0 | hv1 | hvw
        · rw [hv0]; exact ⟨f₀w, hf₀w_mem, hf₀w_sub (by simp [e₀w])⟩
        · rw [hv1]; exact ⟨fw₁, hfw₁_mem, hfw₁_sub (by simp [ew₁])⟩
        · rw [hvw]; exact ⟨f₀w, hf₀w_mem, hf₀w_sub (by simp [e₀w])⟩
      · exact ⟨f, (List.Nodup.mem_erase_iff hDisk.2.1).mpr ⟨hff₀, hf⟩, hv⟩

  have hD9' : ((surf2Verts N tris').card : ℤ) - ((surf2Edges N tris').card : ℤ) +
      (tris'.length : ℤ) = 1 := by
    have hEuler := hDisk.2.2.2.2.2.2.2.2
    rw [hVertsEq]
    omega

  have hD6' : IsSimpleGraphConn (surf2Verts N tris') tris' := by
    refine ⟨hVertsEq ▸ hDisk.2.2.2.2.2.1.1, ?_⟩
    have hb₀_f₀w : b₀ ∈ f₀w := hf₀w_sub (by simp [e₀w])
    have hw_f₀w : w ∈ f₀w := hf₀w_sub (by simp [e₀w])
    have hw_fw₁ : w ∈ fw₁ := hfw₁_sub (by simp [ew₁])
    have hb₁_fw₁ : b₁ ∈ fw₁ := hfw₁_sub (by simp [ew₁])
    have hDetour : ∀ a ∈ f₀, ∀ b ∈ f₀,
        Relation.ReflTransGen (fun x y => ∃ c ∈ tris', x ∈ c ∧ y ∈ c) a b := by
      intro a ha b hb
      rw [hf₀_b] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha0 | ha1 | haw <;> rcases hb with hb0 | hb1 | hbw
      · rw [ha0, hb0]
      · rw [ha0, hb1]
        exact Relation.ReflTransGen.head ⟨f₀w, hf₀w_mem, hb₀_f₀w, hw_f₀w⟩
          (Relation.ReflTransGen.single ⟨fw₁, hfw₁_mem, hw_fw₁, hb₁_fw₁⟩)
      · rw [ha0, hbw]; exact Relation.ReflTransGen.single ⟨f₀w, hf₀w_mem, hb₀_f₀w, hw_f₀w⟩
      · rw [ha1, hb0]
        exact Relation.ReflTransGen.head ⟨fw₁, hfw₁_mem, hb₁_fw₁, hw_fw₁⟩
          (Relation.ReflTransGen.single ⟨f₀w, hf₀w_mem, hw_f₀w, hb₀_f₀w⟩)
      · rw [ha1, hb1]
      · rw [ha1, hbw]; exact Relation.ReflTransGen.single ⟨fw₁, hfw₁_mem, hb₁_fw₁, hw_fw₁⟩
      · rw [haw, hb0]; exact Relation.ReflTransGen.single ⟨f₀w, hf₀w_mem, hw_f₀w, hb₀_f₀w⟩
      · rw [haw, hb1]; exact Relation.ReflTransGen.single ⟨fw₁, hfw₁_mem, hw_fw₁, hb₁_fw₁⟩
      · rw [haw, hbw]
    have hLiftG : ∀ a b,
        Relation.ReflTransGen (fun x y => ∃ c ∈ tris, x ∈ c ∧ y ∈ c) a b →
        Relation.ReflTransGen (fun x y => ∃ c ∈ tris', x ∈ c ∧ y ∈ c) a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨f, hf, ha, hb⟩
        by_cases hff₀ : f = f₀
        · exact ih.trans (hDetour _ (hff₀ ▸ ha) _ (hff₀ ▸ hb))
        · exact Relation.ReflTransGen.tail ih
            ⟨f, (List.Nodup.mem_erase_iff hDisk.2.1).mpr ⟨hff₀, hf⟩, ha, hb⟩
    intro u hu' v hv'
    exact hLiftG u v (hDisk.2.2.2.2.2.1.2 u (hVertsEq ▸ hu') v (hVertsEq ▸ hv'))

  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin N)}, s₁ ⊆ s₂ →
      simplexCarrier N s₁ ⊆ simplexCarrier N s₂ := by
    intro s₁ s₂ hs x hx
    exact ⟨hx.1, hx.2.1, fun j hj => hx.2.2 j (fun hj1 => hj (hs hj1))⟩

  have hCarrierUnion : surf2Carrier N tris = surf2Carrier N tris' ∪ simplexCarrier N f₀ := by
    ext x
    simp only [surf2Carrier, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨f, hf, hxf⟩
      by_cases hff₀ : f = f₀
      · exact Or.inr (hff₀ ▸ hxf)
      · exact Or.inl ⟨f, (List.Nodup.mem_erase_iff hDisk.2.1).mpr ⟨hff₀, hf⟩, hxf⟩
    · rintro (⟨f, hf', hxf⟩ | hxf₀)
      · exact ⟨f, List.mem_of_mem_erase hf', hxf⟩
      · exact ⟨f₀, hf₀, hxf₀⟩

  have hCarrierInter : surf2Carrier N tris' ∩ simplexCarrier N f₀ =
      simplexCarrier N e₀w ∪ simplexCarrier N ew₁ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, surf2Carrier, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨f', hf', hxf'⟩, hxf₀⟩
      have hnot01 : ¬ (e₀₁ ⊆ f') := he₀₁_no_tri' f' hf'
      by_cases hb₀_in : b₀ ∈ f'
      · have hb₁_not : b₁ ∉ f' := by
          intro hb₁_in
          apply hnot01
          intro z hz
          simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        refine Or.inl ⟨hxf₀.1, hxf₀.2.1, fun j hj => ?_⟩
        by_cases hjb₁ : j = b₁
        · exact hxf'.2.2 j (hjb₁ ▸ hb₁_not)
        · apply hxf₀.2.2 j
          rw [hf₀_eq]
          simp only [e₀w, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
          tauto
      · refine Or.inr ⟨hxf₀.1, hxf₀.2.1, fun j hj => ?_⟩
        by_cases hjb₀ : j = b₀
        · exact hxf'.2.2 j (hjb₀ ▸ hb₀_in)
        · apply hxf₀.2.2 j
          rw [hf₀_eq]
          simp only [ew₁, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
          tauto
    · rintro (hx0w | hxw1)
      · exact ⟨⟨f₀w, hf₀w_mem, hSimpMono hf₀w_sub hx0w⟩, hSimpMono he₀w_sub hx0w⟩
      · exact ⟨⟨fw₁, hfw₁_mem, hSimpMono hfw₁_sub hxw1⟩, hSimpMono hew₁_sub hxw1⟩

  
  let L₁ : List (Fin N) := cyc.take (i.val + 1)
  let L₂ : List (Fin N) := L₁ ++ [w]
  have hLen_L₁ : L₁.length = i.val + 1 := List.length_take_of_le (by omega)
  have hLen_L₂ : L₂.length = i.val + 2 := by simp [L₂, hLen_L₁]
  have hCyc'Len : cyc'.length = M + 1 := by
    change (L₂ ++ cyc.drop (i.val + 1)).length = M + 1
    rw [List.length_append, hLen_L₂, List.length_drop]
    omega
  have hTakeDrop : L₁ ++ cyc.drop (i.val + 1) = cyc := List.take_append_drop (i.val + 1) cyc
  have hMemCyc' : ∀ v : Fin N, v ∈ cyc' ↔ v = w ∨ v ∈ cyc := by
    intro v
    have hv_cyc : v ∈ cyc ↔ v ∈ L₁ ++ cyc.drop (i.val + 1) :=
      ⟨fun h => hTakeDrop.symm ▸ h, fun h => hTakeDrop ▸ h⟩
    change v ∈ (L₁ ++ [w]) ++ cyc.drop (i.val + 1) ↔ v = w ∨ v ∈ cyc
    rw [hv_cyc]
    simp only [List.mem_append, List.mem_singleton]
    tauto
  have hCyc'Nodup : cyc'.Nodup := by
    have hNodupTD : (L₁ ++ cyc.drop (i.val + 1)).Nodup := hTakeDrop.symm ▸ hWalk.2.1
    rw [List.nodup_append] at hNodupTD
    rcases hNodupTD with ⟨hN_L₁, hN_drop, hDisj_td⟩
    have hw_not_L₁ : w ∉ L₁ := fun h => hw (hTakeDrop ▸ List.mem_append_left _ h)
    have hw_not_drop : w ∉ cyc.drop (i.val + 1) :=
      fun h => hw (hTakeDrop ▸ List.mem_append_right _ h)
    change ((L₁ ++ [w]) ++ cyc.drop (i.val + 1)).Nodup
    rw [List.nodup_append]
    refine ⟨?_, hN_drop, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hN_L₁, List.nodup_singleton w, ?_⟩
      intro x hx y hy hxy
      rw [hxy, List.mem_singleton.mp hy] at hx
      exact hw_not_L₁ hx
    · intro x hx y hy hxy
      rcases List.mem_append.mp hx with hx1 | hxw
      · exact hDisj_td x hx1 y hy hxy
      · rw [← hxy, List.mem_singleton.mp hxw] at hy
        exact hw_not_drop hy

  have hGetCyc'_lt : ∀ (r : ℕ) (hr : r < cyc'.length) (hlt : r < i.val + 1),
      cyc'[r]'hr = cyc[r]'(by omega) := by
    intro r hr hlt
    have hr2 : r < L₂.length := by omega
    have hr1 : r < L₁.length := by omega
    change (L₂ ++ cyc.drop (i.val + 1))[r]'hr = cyc[r]'(by omega)
    rw [List.getElem_append_left hr2]
    change (L₁ ++ [w])[r]'hr2 = cyc[r]'(by omega)
    rw [List.getElem_append_left hr1]
    exact List.getElem_take

  have hGetCyc'_eq : ∀ (hr : i.val + 1 < cyc'.length), cyc'[i.val + 1]'hr = w := by
    intro hr
    have hr2 : i.val + 1 < L₂.length := by omega
    have hge1 : L₁.length ≤ i.val + 1 := by omega
    change (L₂ ++ cyc.drop (i.val + 1))[i.val + 1]'hr = w
    rw [List.getElem_append_left hr2]
    change (L₁ ++ [w])[i.val + 1]'hr2 = w
    rw [List.getElem_append_right hge1]
    have h0 : ([w] : List (Fin N))[i.val + 1 - L₁.length]'(by simp [hLen_L₁]) =
        ([w] : List (Fin N))[0]'(by simp) := hGetCongr [w] _ _ (by omega)
    exact h0

  have hGetCyc'_gt : ∀ (r : ℕ) (hr : r < cyc'.length) (hgt : i.val + 2 ≤ r),
      cyc'[r]'hr = cyc[r - 1]'(by omega) := by
    intro r hr hgt
    have hge2 : L₂.length ≤ r := by omega
    change (L₂ ++ cyc.drop (i.val + 1))[r]'hr = cyc[r - 1]'(by omega)
    rw [List.getElem_append_right hge2, List.getElem_drop]
    exact hGetCongr cyc _ _ (by omega)

  have hWalk' : IsBdryCycleWalk2 N tris' cyc' := by
    refine ⟨by omega, hCyc'Nodup, ?_, ?_⟩
    · intro v
      rw [hMemCyc', hBdryEq]
      constructor
      · rintro (rfl | hv_cyc)
        · exact ⟨e₀w, Finset.mem_union_right _ (by simp), by simp [e₀w]⟩
        · by_cases hvb₀ : v = b₀
          · subst hvb₀
            exact ⟨e₀w, Finset.mem_union_right _ (by simp), by simp [e₀w]⟩
          · by_cases hvb₁ : v = b₁
            · subst hvb₁
              exact ⟨ew₁, Finset.mem_union_right _ (by simp), by simp [ew₁]⟩
            · obtain ⟨e, he_b, hv_e⟩ := (hWalk.2.2.1 v).mp hv_cyc
              have hne01 : e ≠ e₀₁ := by
                intro h
                rw [h] at hv_e
                simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hv_e
                rcases hv_e with rfl | rfl
                · exact hvb₀ rfl
                · exact hvb₁ rfl
              exact ⟨e, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne01, he_b⟩), hv_e⟩
      · rintro ⟨e, he_u, hv_e⟩
        rcases Finset.mem_union.mp he_u with he_er | he_new
        · exact Or.inr ((hWalk.2.2.1 v).mpr ⟨e, Finset.mem_of_mem_erase he_er, hv_e⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he_new
          rcases he_new with rfl | rfl
          · simp only [e₀w, Finset.mem_insert, Finset.mem_singleton] at hv_e
            rcases hv_e with rfl | rfl
            · exact Or.inr hb₀_cyc
            · exact Or.inl rfl
          · simp only [ew₁, Finset.mem_insert, Finset.mem_singleton] at hv_e
            rcases hv_e with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hb₁_cyc
    · intro k
      have hk_lt : k.val < M + 1 := hCyc'Len ▸ k.isLt
      have hkn_lt : (k.val + 1) % cyc'.length < cyc'.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      by_cases h1 : k.val < i.val
      · have hv1 : cyc'[k.val]'k.isLt = cyc[k.val]'(by omega) :=
          hGetCyc'_lt k.val k.isLt (by omega)
        have hmod1 : (k.val + 1) % cyc'.length = k.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hmodM : (k.val + 1) % M = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hv2 : cyc'[(k.val + 1) % cyc'.length]'hkn_lt =
            cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
          calc cyc'[(k.val + 1) % cyc'.length]'hkn_lt
              = cyc'[k.val + 1]'(by omega) := hGetCongr cyc' _ _ hmod1
            _ = cyc[k.val + 1]'(by omega) := hGetCyc'_lt (k.val + 1) (by omega) (by omega)
            _ = cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) := hGetCongr cyc _ _ hmodM.symm
        rw [hv1, hv2, hBdryEq]
        let k₀ : Fin M := ⟨k.val, by omega⟩
        have he_k₀ : ({cyc[k₀.val]'k₀.isLt,
            cyc[(k₀.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))} :
              Finset (Fin N)) ∈ surf2BdryEdges N tris := hWalk.2.2.2 k₀
        have hne_e : ({cyc[k₀.val]'k₀.isLt,
            cyc[(k₀.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))} :
              Finset (Fin N)) ≠ e₀₁ := by
          intro hEq
          have hk_eq : k₀ = i := hBdry.1 k₀ i hEq
          have hval : k.val = i.val := congrArg Fin.val hk_eq
          omega
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_e, he_k₀⟩)
      · by_cases h2 : k.val = i.val
        · have hv1 : cyc'[k.val]'k.isLt = b₀ := by
            calc cyc'[k.val]'k.isLt = cyc'[i.val]'(by omega) := hGetCongr cyc' _ _ h2
              _ = b₀ := hGetCyc'_lt i.val (by omega) (by omega)
          have hmod1 : (k.val + 1) % cyc'.length = i.val + 1 := by
            rw [h2, hCyc'Len]; exact Nat.mod_eq_of_lt (by omega)
          have hv2 : cyc'[(k.val + 1) % cyc'.length]'hkn_lt = w := by
            calc cyc'[(k.val + 1) % cyc'.length]'hkn_lt
                = cyc'[i.val + 1]'(by omega) := hGetCongr cyc' _ _ hmod1
              _ = w := hGetCyc'_eq (by omega)
          rw [hv1, hv2]
          exact he₀w_bdry'
        · by_cases h3 : k.val = i.val + 1
          · have hv1 : cyc'[k.val]'k.isLt = w := by
              calc cyc'[k.val]'k.isLt = cyc'[i.val + 1]'(by omega) := hGetCongr cyc' _ _ h3
                _ = w := hGetCyc'_eq (by omega)
            have hv2 : cyc'[(k.val + 1) % cyc'.length]'hkn_lt = b₁ := by
              by_cases hWrap : i.val + 1 < M
              · have hmod1 : (k.val + 1) % cyc'.length = i.val + 2 := by
                  rw [h3, hCyc'Len]; exact Nat.mod_eq_of_lt (by omega)
                have hmodM : (i.val + 1) % M = i.val + 1 := Nat.mod_eq_of_lt hWrap
                calc cyc'[(k.val + 1) % cyc'.length]'hkn_lt
                    = cyc'[i.val + 2]'(by omega) := hGetCongr cyc' _ _ hmod1
                  _ = cyc[i.val + 1]'hWrap := hGetCyc'_gt (i.val + 2) (by omega) (by omega)
                  _ = b₁ := hGetCongr cyc _ _ hmodM.symm
              · have hi_end : i.val + 1 = M := by omega
                have hmod1 : (k.val + 1) % cyc'.length = 0 := by
                  rw [h3, hCyc'Len, show i.val + 1 + 1 = M + 1 by omega, Nat.mod_self]
                have hmodM : (i.val + 1) % M = 0 := by rw [hi_end, Nat.mod_self]
                calc cyc'[(k.val + 1) % cyc'.length]'hkn_lt
                    = cyc'[0]'(by omega) := hGetCongr cyc' _ _ hmod1
                  _ = cyc[0]'hM_pos := hGetCyc'_lt 0 (by omega) (by omega)
                  _ = b₁ := hGetCongr cyc _ _ hmodM.symm
            rw [hv1, hv2]
            exact hew₁_bdry'
          · have h4 : i.val + 2 ≤ k.val := by omega
            let r : ℕ := k.val - 1
            have hr_lt : r < M := by omega
            have hv1 : cyc'[k.val]'k.isLt = cyc[r]'hr_lt := hGetCyc'_gt k.val k.isLt h4
            have hv2 : cyc'[(k.val + 1) % cyc'.length]'hkn_lt =
                cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos) := by
              by_cases hEnd : k.val + 1 < M + 1
              · have hmod1 : (k.val + 1) % cyc'.length = k.val + 1 :=
                  Nat.mod_eq_of_lt (by omega)
                have hmodM : (r + 1) % M = r + 1 := Nat.mod_eq_of_lt (by omega)
                calc cyc'[(k.val + 1) % cyc'.length]'hkn_lt
                    = cyc'[k.val + 1]'(by omega) := hGetCongr cyc' _ _ hmod1
                  _ = cyc[k.val]'(by omega) := hGetCyc'_gt (k.val + 1) (by omega) (by omega)
                  _ = cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos) :=
                      hGetCongr cyc _ _ (by omega)
              · have hk_end : k.val + 1 = cyc'.length := by omega
                have hr_end : r + 1 = M := by omega
                have hmod1 : (k.val + 1) % cyc'.length = 0 := by
                  rw [hk_end, Nat.mod_self]
                have hmodM : (r + 1) % M = 0 := by rw [hr_end, Nat.mod_self]
                calc cyc'[(k.val + 1) % cyc'.length]'hkn_lt
                    = cyc'[0]'(by omega) := hGetCongr cyc' _ _ hmod1
                  _ = cyc[0]'hM_pos := hGetCyc'_lt 0 (by omega) (by omega)
                  _ = cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos) := hGetCongr cyc _ _ hmodM.symm
            rw [hv1, hv2, hBdryEq]
            let r₀ : Fin M := ⟨r, hr_lt⟩
            have he_r₀ : ({cyc[r₀.val]'r₀.isLt,
                cyc[(r₀.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt))} :
                  Finset (Fin N)) ∈ surf2BdryEdges N tris := hWalk.2.2.2 r₀
            have hne_e : ({cyc[r₀.val]'r₀.isLt,
                cyc[(r₀.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r₀.isLt))} :
                  Finset (Fin N)) ≠ e₀₁ := by
              intro hEq
              have hr_eq : r₀ = i := hBdry.1 r₀ i hEq
              have hval : r = i.val := congrArg Fin.val hr_eq
              omega
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_e, he_r₀⟩)

  have hD7' : (surf2BdryEdges N tris').Nonempty := ⟨e₀w, he₀w_bdry'⟩
  have hD8' : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris', u ∈ e) →
      ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris', a ∈ e ∧ b ∈ e) u v := by
    let Rb : Fin N → Fin N → Prop := fun a b => ∃ e ∈ surf2BdryEdges N tris', a ∈ e ∧ b ∈ e
    have hCyc'0_pos : 0 < cyc'.length := by omega
    have hWalkFrom0 : ∀ (m : ℕ) (hm : m < cyc'.length),
        Relation.ReflTransGen Rb (cyc'[0]'hCyc'0_pos) (cyc'[m]'hm) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm1
        have hm : m < cyc'.length := Nat.lt_of_succ_lt hm1
        have he_m := hWalk'.2.2.2 ⟨m, hm⟩
        have hmod : (m + 1) % cyc'.length = m + 1 := Nat.mod_eq_of_lt hm1
        have hv_eq : cyc'[(m + 1) % cyc'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) =
            cyc'[m + 1]'hm1 := hGetCongr cyc' _ _ hmod
        refine Relation.ReflTransGen.tail (ih hm) ⟨_, he_m, ?_, ?_⟩
        · exact Finset.mem_insert_self _ _
        · rw [← hv_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    intro u hu_b v hv_b
    obtain ⟨mu, hmu, rfl⟩ := List.mem_iff_getElem.mp ((hWalk'.2.2.1 u).mpr hu_b)
    obtain ⟨mv, hmv, rfl⟩ := List.mem_iff_getElem.mp ((hWalk'.2.2.1 v).mpr hv_b)
    have hSym : ∀ a b, Rb a b → Rb b a := by
      rintro a b ⟨e, he, ha, hb⟩; exact ⟨e, he, hb, ha⟩
    exact (hReflSymm hSym _ _ (hWalkFrom0 mu hmu)).trans (hWalkFrom0 mv hmv)

  
  have hEndpointLink : ∀ (x y u_other : Fin N),
      f₀ = ({x, y, w} : Finset (Fin N)) →
      x ≠ y → x ≠ w → y ≠ w → u_other ≠ y → u_other ≠ w →
      (∃ e ∈ surf2BdryEdges N tris, x ∈ e) →
      (∃ e ∈ surf2BdryEdges N tris', x ∈ e) →
      (let lkEdges := (tris.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
       let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
       lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
         ({u_other, y} : Finset (Fin N))) →
      (let lkEdges' := (tris'.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
       let lkVerts' := Finset.univ.filter (fun u => ∃ s ∈ lkEdges', u ∈ s)
       IsSimpleGraphConn lkVerts' lkEdges' ∧
       ((∃ e ∈ surf2BdryEdges N tris', x ∈ e) →
         (lkVerts'.filter (fun u => (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ lkVerts',
           (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2) ∧
       ((¬ ∃ e ∈ surf2BdryEdges N tris', x ∈ e) →
         ∀ u ∈ lkVerts', (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2)) := by
    intro x y u_other hf₀_xyw hxy hxw hyw hu_y hu_w hx_bdry hx_bdry' hDeg1Set
    dsimp only
    let lkEdges := (tris.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    let lkEdges' := (tris'.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
    let lkVerts' := Finset.univ.filter (fun u => ∃ s ∈ lkEdges', u ∈ s)
    have hx_f₀ : x ∈ f₀ := by rw [hf₀_xyw]; simp
    have hx_verts : x ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hx_f₀⟩
    obtain ⟨hConn_x, hBdryBranch_x, _⟩ := hDisk.2.2.2.2.1 x hx_verts
    obtain ⟨_, hDeg12_x⟩ := hBdryBranch_x hx_bdry
    have hf₀_sdiff : f₀ \ {x} = ({y, w} : Finset (Fin N)) := by
      ext z
      rw [hf₀_xyw]
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzx⟩
        · exact absurd rfl hzx
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hxy.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), hxw.symm⟩
    have hyw_mem : ({y, w} : Finset (Fin N)) ∈ lkEdges := by
      rw [← hf₀_sdiff]
      exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀, decide_eq_true hx_f₀⟩, rfl⟩
    have hy_lk : y ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, {y, w}, hyw_mem, by simp⟩
    have hw_lk : w ∈ lkVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, {y, w}, hyw_mem, by simp⟩
    have hu_mem_f : u_other ∈ lkVerts.filter
        (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) := by
      rw [hDeg1Set]; simp
    have hy_mem_f : y ∈ lkVerts.filter
        (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) := by
      rw [hDeg1Set]; simp
    have hu_lk : u_other ∈ lkVerts := (Finset.mem_filter.mp hu_mem_f).1
    have hdeg_u : (lkEdges.filter (fun s => decide (u_other ∈ s))).length = 1 :=
      (Finset.mem_filter.mp hu_mem_f).2
    have hdeg_y : (lkEdges.filter (fun s => decide (y ∈ s))).length = 1 :=
      (Finset.mem_filter.mp hy_mem_f).2
    have hdeg_rest2 : ∀ z ∈ lkVerts, z ≠ u_other → z ≠ y →
        (lkEdges.filter (fun s => decide (z ∈ s))).length = 2 := by
      intro z hz hzu hzy
      rcases hDeg12_x z hz with h1 | h2
      · exfalso
        have hz_f : z ∈ ({u_other, y} : Finset (Fin N)) :=
          hDeg1Set ▸ Finset.mem_filter.mpr ⟨hz, h1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_f
        rcases hz_f with rfl | rfl
        · exact hzu rfl
        · exact hzy rfl
      · exact h2
    have hdeg_w : (lkEdges.filter (fun s => decide (w ∈ s))).length = 2 :=
      hdeg_rest2 w hw_lk hu_w.symm hyw.symm
    have hdeg'_y : (lkEdges'.filter (fun s => decide (y ∈ s))).length = 0 := by
      have hp : (decide (y ∈ f₀ \ {x}) && decide (x ∈ f₀)) = true := by
        rw [hf₀_sdiff]; simp [hx_f₀]
      have h3 := hFilterEraseTrue tris f₀ (fun f => decide (y ∈ f \ {x}) && decide (x ∈ f)) hf₀ hp
      have hd := hdeg_y
      dsimp only [lkEdges', lkEdges, tris'] at hd ⊢
      rw [hLkDeg (tris.erase f₀) x y]
      rw [hLkDeg tris x y] at hd
      omega
    have hdeg'_w : (lkEdges'.filter (fun s => decide (w ∈ s))).length = 1 := by
      have hp : (decide (w ∈ f₀ \ {x}) && decide (x ∈ f₀)) = true := by
        rw [hf₀_sdiff]; simp [hx_f₀]
      have h3 := hFilterEraseTrue tris f₀ (fun f => decide (w ∈ f \ {x}) && decide (x ∈ f)) hf₀ hp
      have hd := hdeg_w
      dsimp only [lkEdges', lkEdges, tris'] at hd ⊢
      rw [hLkDeg (tris.erase f₀) x w]
      rw [hLkDeg tris x w] at hd
      omega
    have hdeg'_other : ∀ z : Fin N, z ≠ y → z ≠ w →
        (lkEdges'.filter (fun s => decide (z ∈ s))).length =
        (lkEdges.filter (fun s => decide (z ∈ s))).length := by
      intro z hzy hzw
      rw [hLkDeg tris' x z, hLkDeg tris x z]
      have hp : (decide (z ∈ f₀ \ {x}) && decide (x ∈ f₀)) = false := by
        rw [hf₀_sdiff]; simp [hzy, hzw]
      rw [hFilterEraseFalse tris f₀ _ hp]
    have hy_not_in_s' : ∀ s ∈ lkEdges', y ∉ s := by
      intro s hs hy_s
      have hmem : s ∈ lkEdges'.filter (fun s => decide (y ∈ s)) :=
        List.mem_filter.mpr ⟨hs, decide_eq_true hy_s⟩
      have hpos := List.length_pos_of_mem hmem
      omega
    have hLkVerts'_eq : lkVerts' = lkVerts.erase y := by
      ext z
      rw [hLkMemIff lkEdges' z, Finset.mem_erase, hLkMemIff lkEdges z]
      by_cases hzy : z = y
      · rw [hzy]; omega
      · by_cases hzw : z = w
        · rw [hzw]
          have hw_pos : 0 < (lkEdges.filter (fun s => decide (w ∈ s))).length := by omega
          exact ⟨fun _ => ⟨hyw.symm, hw_pos⟩, fun _ => by omega⟩
        · rw [hdeg'_other z hzy hzw]
          exact ⟨fun h => ⟨hzy, h⟩, fun h => h.2⟩
    have hw_lk' : w ∈ lkVerts' := by
      rw [hLkVerts'_eq]; exact Finset.mem_erase.mpr ⟨hyw.symm, hw_lk⟩
    have hDeg12' : ∀ u ∈ lkVerts',
        (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu'
      rw [hLkVerts'_eq, Finset.mem_erase] at hu'
      rcases hu' with ⟨huy, hu_mem⟩
      by_cases huw : u = w
      · rw [huw]; exact Or.inl hdeg'_w
      · rw [hdeg'_other u huy huw]
        exact hDeg12_x u hu_mem
    have hDeg1Set' : lkVerts'.filter (fun u =>
        (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1) =
        ({u_other, w} : Finset (Fin N)) := by
      ext z
      rw [Finset.mem_filter, hLkVerts'_eq, Finset.mem_erase]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hzy, hz_lk⟩, hdeg1'⟩
        by_cases hzw : z = w
        · exact Or.inr hzw
        · by_cases hzu : z = u_other
          · exact Or.inl hzu
          · exfalso
            rw [hdeg'_other z hzy hzw, hdeg_rest2 z hz_lk hzu hzy] at hdeg1'
            omega
      · rintro (hzu | hzw)
        · rw [hzu]
          exact ⟨⟨hu_y, hu_lk⟩, by rw [hdeg'_other u_other hu_y hu_w, hdeg_u]⟩
        · rw [hzw]
          exact ⟨⟨hyw.symm, hw_lk⟩, hdeg'_w⟩
    have hCard2' : (lkVerts'.filter (fun u =>
        (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
      rw [hDeg1Set']
      exact Finset.card_pair hu_w
    have hConn' : IsSimpleGraphConn lkVerts' lkEdges' := by
      refine ⟨⟨w, hw_lk'⟩, ?_⟩
      intro u₁ hu₁' u₂ hu₂'
      rw [hLkVerts'_eq, Finset.mem_erase] at hu₁' hu₂'
      let ρ : Fin N → Fin N := fun z => if z = y then w else z
      have hρ_u₁ : ρ u₁ = u₁ := if_neg hu₁'.1
      have hρ_u₂ : ρ u₂ = u₂ := if_neg hu₂'.1
      have hLift : ∀ a b,
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) a b →
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges', p ∈ s ∧ q ∈ s) (ρ a) (ρ b) := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, hc, hd⟩
          obtain ⟨f, hf_flt, rfl⟩ := List.mem_map.mp hs
          have hf_mem : f ∈ tris := (List.mem_filter.mp hf_flt).1
          have hx_f : x ∈ f := of_decide_eq_true (List.mem_filter.mp hf_flt).2
          by_cases hff₀ : f = f₀
          · rw [hff₀, hf₀_sdiff] at hc hd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
            rcases hc with hcy | hcw <;> rcases hd with hdy | hdw
            · rw [hdy, ← hcy]; exact ih
            · rw [hcy] at ih; dsimp only [ρ] at ih ⊢
              rw [if_pos rfl] at ih; rw [hdw, if_neg hyw.symm]; exact ih
            · rw [hcw] at ih; dsimp only [ρ] at ih ⊢
              rw [if_neg hyw.symm] at ih; rw [hdy, if_pos rfl]; exact ih
            · rw [hdw, ← hcw]; exact ih
          · have hf_mem' : f ∈ tris' :=
              (List.Nodup.mem_erase_iff hDisk.2.1).mpr ⟨hff₀, hf_mem⟩
            have hs' : f \ {x} ∈ lkEdges' :=
              List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem', decide_eq_true hx_f⟩, rfl⟩
            have hy_not : y ∉ f \ {x} := hy_not_in_s' (f \ {x}) hs'
            have hcy : _ ≠ y := fun h => hy_not (h ▸ hc)
            have hdy : _ ≠ y := fun h => hy_not (h ▸ hd)
            refine Relation.ReflTransGen.tail ih ⟨f \ {x}, hs', ?_, ?_⟩
            · dsimp only [ρ]; rw [if_neg hcy]; exact hc
            · dsimp only [ρ]; rw [if_neg hdy]; exact hd
      have hRes := hLift u₁ u₂ (hConn_x.2 u₁ hu₁'.2 u₂ hu₂'.2)
      rwa [hρ_u₁, hρ_u₂] at hRes
    exact ⟨hConn', fun _ => ⟨hCard2', hDeg12'⟩, fun h => absurd hx_bdry' h⟩

  have hD5' : ∀ v ∈ surf2Verts N tris',
      let lkEdges' := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts' := Finset.univ.filter (fun u => ∃ s ∈ lkEdges', u ∈ s)
      IsSimpleGraphConn lkVerts' lkEdges' ∧
      ((∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        (lkVerts'.filter (fun u => (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts',
          (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        ∀ u ∈ lkVerts', (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv'
    have hv : v ∈ surf2Verts N tris := hVertsEq ▸ hv'
    by_cases hvw : v = w
    · 
      rw [hvw] at hv ⊢
      dsimp only
      let lkEdges := (tris.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let lkEdges' := (tris'.filter (fun f => decide (w ∈ f))).map (fun f => f \ {w})
      let lkVerts' := Finset.univ.filter (fun u => ∃ s ∈ lkEdges', u ∈ s)
      have hw_bdry' : ∃ e ∈ surf2BdryEdges N tris', w ∈ e := ⟨e₀w, he₀w_bdry', by simp [e₀w]⟩
      have hw_not_bdry : ¬ ∃ e ∈ surf2BdryEdges N tris, w ∈ e :=
        fun ⟨e, he, hw_e⟩ => hw ((hWalk.2.2.1 w).mpr ⟨e, he, hw_e⟩)
      obtain ⟨hConn_w, _, hIntBranch_w⟩ := hDisk.2.2.2.2.1 w hv
      have hDeg2_w : ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 :=
        hIntBranch_w hw_not_bdry
      have hw_f₀ : w ∈ f₀ := by rw [hf₀_b]; simp
      have hf₀_sdiff_w : f₀ \ {w} = e₀₁ := by
        ext z
        rw [hf₀_b]
        simp only [e₀₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz0 | hz1 | hzw', hzw⟩
          · exact Or.inl hz0
          · exact Or.inr hz1
          · exact absurd hzw' hzw
        · rintro (hz0 | hz1)
          · rw [hz0]; exact ⟨Or.inl rfl, hb₀w⟩
          · rw [hz1]; exact ⟨Or.inr (Or.inl rfl), hb₁w⟩
      have he₀₁_lk : e₀₁ ∈ lkEdges := by
        rw [← hf₀_sdiff_w]
        exact List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀, decide_eq_true hw_f₀⟩, rfl⟩
      have hb₀_lk : b₀ ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀₁, he₀₁_lk, by simp [e₀₁]⟩
      have hb₁_lk : b₁ ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀₁, he₀₁_lk, by simp [e₀₁]⟩
      have hdeg'_b₀ : (lkEdges'.filter (fun s => decide (b₀ ∈ s))).length = 1 := by
        have hp : (decide (b₀ ∈ f₀ \ {w}) && decide (w ∈ f₀)) = true := by
          rw [hf₀_sdiff_w]; simp [e₀₁, hw_f₀]
        have h3 := hFilterEraseTrue tris f₀ (fun f => decide (b₀ ∈ f \ {w}) && decide (w ∈ f)) hf₀ hp
        have hd0 := hDeg2_w b₀ hb₀_lk
        dsimp only [lkEdges', lkEdges, tris'] at hd0 ⊢
        rw [hLkDeg (tris.erase f₀) w b₀]
        rw [hLkDeg tris w b₀] at hd0
        omega
      have hdeg'_b₁ : (lkEdges'.filter (fun s => decide (b₁ ∈ s))).length = 1 := by
        have hp : (decide (b₁ ∈ f₀ \ {w}) && decide (w ∈ f₀)) = true := by
          rw [hf₀_sdiff_w]; simp [e₀₁, hw_f₀]
        have h3 := hFilterEraseTrue tris f₀ (fun f => decide (b₁ ∈ f \ {w}) && decide (w ∈ f)) hf₀ hp
        have hd1 := hDeg2_w b₁ hb₁_lk
        dsimp only [lkEdges', lkEdges, tris'] at hd1 ⊢
        rw [hLkDeg (tris.erase f₀) w b₁]
        rw [hLkDeg tris w b₁] at hd1
        omega
      have hdeg'_other : ∀ z : Fin N, z ≠ b₀ → z ≠ b₁ →
          (lkEdges'.filter (fun s => decide (z ∈ s))).length =
          (lkEdges.filter (fun s => decide (z ∈ s))).length := by
        intro z hz0 hz1
        rw [hLkDeg tris' w z, hLkDeg tris w z]
        have hp : (decide (z ∈ f₀ \ {w}) && decide (w ∈ f₀)) = false := by
          rw [hf₀_sdiff_w]; simp [e₀₁, hz0, hz1]
        rw [hFilterEraseFalse tris f₀ _ hp]
      have hLkVerts'_w : lkVerts' = lkVerts := by
        ext z
        rw [hLkMemIff lkEdges' z, hLkMemIff lkEdges z]
        by_cases hz0 : z = b₀
        · rw [hz0]
          have hpos := (hLkMemIff lkEdges b₀).mp hb₀_lk
          omega
        · by_cases hz1 : z = b₁
          · rw [hz1]
            have hpos := (hLkMemIff lkEdges b₁).mp hb₁_lk
            omega
          · rw [hdeg'_other z hz0 hz1]
      have hDeg12'_w : ∀ u ∈ lkVerts',
          (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu'
        rw [hLkVerts'_w] at hu'
        by_cases hu0 : u = b₀
        · rw [hu0]; exact Or.inl hdeg'_b₀
        · by_cases hu1 : u = b₁
          · rw [hu1]; exact Or.inl hdeg'_b₁
          · rw [hdeg'_other u hu0 hu1]
            exact Or.inr (hDeg2_w u hu')
      have hDeg1Set'_w : lkVerts'.filter (fun u =>
          (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1) = e₀₁ := by
        ext z
        rw [Finset.mem_filter, hLkVerts'_w]
        simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz_lk, hdeg1⟩
          by_cases hz0 : z = b₀
          · exact Or.inl hz0
          · by_cases hz1 : z = b₁
            · exact Or.inr hz1
            · exfalso
              rw [hdeg'_other z hz0 hz1, hDeg2_w z hz_lk] at hdeg1
              omega
        · rintro (hz0 | hz1)
          · rw [hz0]; exact ⟨hb₀_lk, hdeg'_b₀⟩
          · rw [hz1]; exact ⟨hb₁_lk, hdeg'_b₁⟩
      have hCard2'_w : (lkVerts'.filter (fun u =>
          (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 := by
        rw [hDeg1Set'_w]
        exact Finset.card_pair hb₀₁
      
      let R' : Fin N → Fin N → Prop := fun a b => ∃ s ∈ lkEdges', a ∈ s ∧ b ∈ s
      have hb₀₁_conn' : Relation.ReflTransGen R' b₀ b₁ := by
        classical
        by_contra hNot
        let C₀ : Finset (Fin N) := lkVerts.filter (fun u => Relation.ReflTransGen R' b₀ u)
        have hb₀_C₀ : b₀ ∈ C₀ :=
          Finset.mem_filter.mpr ⟨hb₀_lk, Relation.ReflTransGen.refl⟩
        have hb₁_not_C₀ : b₁ ∉ C₀ :=
          fun h => hNot (Finset.mem_filter.mp h).2
        have hIncSum : ∀ L : List (Finset (Fin N)),
            (∑ u ∈ C₀, (L.filter (fun s => decide (u ∈ s))).length) =
            (L.map (fun s => (C₀.filter (fun u => u ∈ s)).card)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons s ss ih =>
            have hpt : ∀ u : Fin N,
                ((s :: ss).filter (fun s' => decide (u ∈ s'))).length =
                (if u ∈ s then 1 else 0) + (ss.filter (fun s' => decide (u ∈ s'))).length := by
              intro u
              by_cases hu : u ∈ s <;> simp [List.filter_cons, hu] <;> omega
            simp only [hpt, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
            congr 1
            rw [Finset.card_filter]
        have hRowOdd : (∑ u ∈ C₀, (lkEdges'.filter (fun s => decide (u ∈ s))).length) =
            (C₀.erase b₀).card * 2 + 1 := by
          rw [← Finset.sum_erase_add C₀ _ hb₀_C₀, hdeg'_b₀]
          have hRest2 : ∀ u ∈ C₀.erase b₀,
              (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2 := by
            intro u hu_er
            obtain ⟨hub₀, hu_C₀⟩ := Finset.mem_erase.mp hu_er
            have hu_lk : u ∈ lkVerts := (Finset.mem_filter.mp hu_C₀).1
            have hub₁ : u ≠ b₁ := fun h => hb₁_not_C₀ (h ▸ hu_C₀)
            rw [hdeg'_other u hub₀ hub₁]
            exact hDeg2_w u hu_lk
          rw [Finset.sum_congr rfl hRest2, Finset.sum_const, smul_eq_mul]
        have hColEven : 2 ∣ (lkEdges'.map (fun s => (C₀.filter (fun u => u ∈ s)).card)).sum := by
          have hEachEven : ∀ s ∈ lkEdges', 2 ∣ (C₀.filter (fun u => u ∈ s)).card := by
            intro s hs'
            obtain ⟨f, hf_flt, rfl⟩ := List.mem_map.mp hs'
            have hf_mem' : f ∈ tris' := (List.mem_filter.mp hf_flt).1
            have hw_f : w ∈ f := of_decide_eq_true (List.mem_filter.mp hf_flt).2
            have hf_card3 : f.card = 3 := hTris'Card3 f hf_mem'
            have hs_card2 : (f \ {w}).card = 2 := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hw_f, hf_card3]
            obtain ⟨x, y, hxy, hs_xy⟩ := Finset.card_eq_two.mp hs_card2
            have hx_s : x ∈ f \ {w} := hs_xy ▸ Finset.mem_insert_self x {y}
            have hy_s : y ∈ f \ {w} :=
              hs_xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
            have hx_lk : x ∈ lkVerts := by
              rw [← hLkVerts'_w]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {w}, hs', hx_s⟩
            have hy_lk : y ∈ lkVerts := by
              rw [← hLkVerts'_w]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {w}, hs', hy_s⟩
            have hIff : x ∈ C₀ ↔ y ∈ C₀ := by
              simp only [C₀, Finset.mem_filter, hx_lk, hy_lk, true_and]
              exact ⟨fun hx_p => Relation.ReflTransGen.tail hx_p ⟨f \ {w}, hs', hx_s, hy_s⟩,
                     fun hy_p => Relation.ReflTransGen.tail hy_p ⟨f \ {w}, hs', hy_s, hx_s⟩⟩
            by_cases hxC : x ∈ C₀
            · have hyC : y ∈ C₀ := hIff.mp hxC
              have hFltEq : C₀.filter (fun u => u ∈ f \ {w}) = ({x, y} : Finset (Fin N)) := by
                ext z
                rw [hs_xy]
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => h.2, fun h => by
                  rcases h with hzx | hzy
                  · rw [hzx]; exact ⟨hxC, Or.inl rfl⟩
                  · rw [hzy]; exact ⟨hyC, Or.inr rfl⟩⟩
              rw [hFltEq, Finset.card_pair hxy]
            · have hyC : y ∉ C₀ := fun hy => hxC (hIff.mpr hy)
              have hFltEmpty : C₀.filter (fun u => u ∈ f \ {w}) = ∅ := by
                ext z
                rw [hs_xy]
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false]
                rintro ⟨hzC, hzx | hzy⟩
                · exact hxC (hzx ▸ hzC)
                · exact hyC (hzy ▸ hzC)
              rw [hFltEmpty, Finset.card_empty]
              exact dvd_zero 2
          have hListDvd : ∀ L : List ℕ, (∀ m ∈ L, 2 ∣ m) → 2 ∣ L.sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons m ms ih =>
              rw [List.sum_cons]
              exact dvd_add (hL m List.mem_cons_self)
                (ih (fun k hk => hL k (List.mem_cons_of_mem m hk)))
          refine hListDvd _ ?_
          intro m hm
          obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hm
          exact hEachEven s hs'
        rw [← hIncSum lkEdges', hRowOdd] at hColEven
        rcases hColEven with ⟨q, hq⟩
        omega
      have hb₁₀_conn' : Relation.ReflTransGen R' b₁ b₀ :=
        hReflSymm (fun a b ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩) b₀ b₁ hb₀₁_conn'
      have hLiftW : ∀ a b,
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) a b →
          Relation.ReflTransGen R' a b := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, hc, hd⟩
          obtain ⟨f, hf_flt, rfl⟩ := List.mem_map.mp hs
          have hf_mem : f ∈ tris := (List.mem_filter.mp hf_flt).1
          have hw_f : w ∈ f := of_decide_eq_true (List.mem_filter.mp hf_flt).2
          by_cases hff₀ : f = f₀
          · rw [hff₀, hf₀_sdiff_w] at hc hd
            simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hc hd
            rcases hc with hc0 | hc1 <;> rcases hd with hd0 | hd1
            · rw [hd0, ← hc0]; exact ih
            · rw [hd1]; rw [hc0] at ih; exact ih.trans hb₀₁_conn'
            · rw [hd0]; rw [hc1] at ih; exact ih.trans hb₁₀_conn'
            · rw [hd1, ← hc1]; exact ih
          · have hf_mem' : f ∈ tris' :=
              (List.Nodup.mem_erase_iff hDisk.2.1).mpr ⟨hff₀, hf_mem⟩
            have hs' : f \ {w} ∈ lkEdges' :=
              List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem', decide_eq_true hw_f⟩, rfl⟩
            exact Relation.ReflTransGen.tail ih ⟨f \ {w}, hs', hc, hd⟩
      have hConn'_w : IsSimpleGraphConn lkVerts' lkEdges' := by
        refine ⟨hLkVerts'_w ▸ hConn_w.1, ?_⟩
        intro u₁ hu₁' u₂ hu₂'
        rw [hLkVerts'_w] at hu₁' hu₂'
        exact hLiftW u₁ u₂ (hConn_w.2 u₁ hu₁' u₂ hu₂')
      exact ⟨hConn'_w, fun _ => ⟨hCard2'_w, hDeg12'_w⟩, fun h => absurd hw_bdry' h⟩
    · by_cases hvb₀ : v = b₀
      · 
        subst hvb₀
        let u_prev : Fin N := cyc[(i.val + M - 1) % M]'(Nat.mod_lt _ hM_pos)
        have hu_prev_cyc : u_prev ∈ cyc := List.getElem_mem _
        have hu_prev_w : u_prev ≠ w := fun h => hw (h ▸ hu_prev_cyc)
        obtain ⟨hu_prev_b₁, hDeg1_b₀⟩ := hBdry.2.2 i
        exact hEndpointLink b₀ b₁ u_prev hf₀_eq hb₀₁ hb₀w hb₁w hu_prev_b₁ hu_prev_w
          ⟨e₀₁, he₀₁_bdry, by simp [e₀₁]⟩ ⟨e₀w, he₀w_bdry', by simp [e₀w]⟩ hDeg1_b₀
      · by_cases hvb₁ : v = b₁
        · 
          subst hvb₁
          let j : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
          let u_next2 : Fin N := cyc[(j.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
          have hu_next2_cyc : u_next2 ∈ cyc := List.getElem_mem _
          have hu_next2_w : u_next2 ≠ w := fun h => hw (h ▸ hu_next2_cyc)
          have hPredMod : (j.val + M - 1) % M = i.val := by
            dsimp only [j]
            by_cases hWrap : i.val + 1 < M
            · rw [Nat.mod_eq_of_lt hWrap, show i.val + 1 + M - 1 = i.val + M by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            · have hi_end : i.val + 1 = M := by omega
              rw [hi_end, Nat.mod_self, show 0 + M - 1 = M - 1 by omega,
                Nat.mod_eq_of_lt (by omega)]
              omega
          have hu_prev_j : cyc[(j.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = b₀ :=
            hGetCongr cyc _ i.isLt hPredMod
          obtain ⟨h_ne_j, hDeg1_j⟩ := hBdry.2.2 j
          rw [hu_prev_j] at h_ne_j hDeg1_j
          have hDeg1_b₁ : (let lkEdges := (tris.filter (fun f => decide (b₁ ∈ f))).map (fun f => f \ {b₁})
              let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
              lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)) =
              ({u_next2, b₀} : Finset (Fin N)) := by
            rw [Finset.pair_comm]
            exact hDeg1_j
          have hf₀_b₁b₀w : f₀ = ({b₁, b₀, w} : Finset (Fin N)) := by
            rw [hf₀_eq]
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          exact hEndpointLink b₁ b₀ u_next2 hf₀_b₁b₀w hb₀₁.symm hb₁w hb₀w h_ne_j.symm hu_next2_w
            ⟨e₀₁, he₀₁_bdry, by simp [e₀₁]⟩ ⟨ew₁, hew₁_bdry', by simp [ew₁]⟩ hDeg1_b₁
        · 
          dsimp only
          have hv_not_f₀ : v ∉ f₀ := by
            rw [hf₀_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl)
            · exact hvb₀ rfl
            · exact hvb₁ rfl
            · exact hvw rfl
          have hFltV : tris'.filter (fun f => decide (v ∈ f)) =
              tris.filter (fun f => decide (v ∈ f)) :=
            hFilterEraseFalse tris f₀ (fun f => decide (v ∈ f)) (decide_eq_false hv_not_f₀)
          have hBdryIffV : (∃ e ∈ surf2BdryEdges N tris', v ∈ e) ↔
              (∃ e ∈ surf2BdryEdges N tris, v ∈ e) := by
            rw [hBdryEq]
            constructor
            · rintro ⟨e, he_u, hv_e⟩
              rcases Finset.mem_union.mp he_u with he_er | he_new
              · exact ⟨e, Finset.mem_of_mem_erase he_er, hv_e⟩
              · exfalso
                simp only [Finset.mem_insert, Finset.mem_singleton] at he_new
                rcases he_new with rfl | rfl
                · simp only [e₀w, Finset.mem_insert, Finset.mem_singleton] at hv_e
                  rcases hv_e with rfl | rfl
                  · exact hvb₀ rfl
                  · exact hvw rfl
                · simp only [ew₁, Finset.mem_insert, Finset.mem_singleton] at hv_e
                  rcases hv_e with rfl | rfl
                  · exact hvw rfl
                  · exact hvb₁ rfl
            · rintro ⟨e, he_b, hv_e⟩
              have hne01 : e ≠ e₀₁ := by
                intro h
                rw [h] at hv_e
                simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hv_e
                rcases hv_e with rfl | rfl
                · exact hvb₀ rfl
                · exact hvb₁ rfl
              exact ⟨e, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne01, he_b⟩), hv_e⟩
          rw [hFltV, hBdryIffV]
          exact hDisk.2.2.2.2.1 v hv

  have hDisk' : IsCombDisk2 N tris' :=
    ⟨hTris'Ne, hTris'Nodup, hTris'Card3, hD4', hD5', hD6', hD7', hD8', hD9'⟩

  exact ⟨hf₀, hw, hf₀_eq, hEraseLen, hDisk', hWalk', hCarrierUnion, hCarrierInter, hBdryEq⟩


theorem comb_disk2_ear_peel_valid : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (i : Fin cyc.length) (f₀ : Finset (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      Surf2BdryCycleSpec N tris cyc →
      2 ≤ tris.length →
      4 ≤ cyc.length →
      f₀ ∈ tris →
      f₀ = ({cyc[(i.val + cyc.length - 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
             cyc[i.val]'i.isLt,
             cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Finset (Fin N)) →
      IsEarPeel N tris cyc i f₀ :=
by
  intro N tris cyc i f₀ hDisk hWalk hBdry hLen2 hM4 hf₀ hf₀_eq
  let M : ℕ := cyc.length
  have hM_pos : 0 < M := Nat.zero_lt_of_lt i.isLt
  let ip : ℕ := (i.val + M - 1) % M
  have hip_lt : ip < M := Nat.mod_lt _ hM_pos
  let inext : ℕ := (i.val + 1) % M
  have hinext_lt : inext < M := Nat.mod_lt _ hM_pos
  let b_prev : Fin N := cyc[ip]'hip_lt
  let b_cur : Fin N := cyc[i.val]'i.isLt
  let b_next : Fin N := cyc[inext]'hinext_lt
  let tris' : List (Finset (Fin N)) := tris.erase f₀
  let cyc' : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
  let e_prev : Finset (Fin N) := {b_prev, b_cur}
  let e_next : Finset (Fin N) := {b_cur, b_next}
  let c₀ : Finset (Fin N) := {b_prev, b_next}
  have hf₀_tri : f₀ = ({b_prev, b_cur, b_next} : Finset (Fin N)) := hf₀_eq

  
  have hIdxCongr : ∀ (L : List (Fin N)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a _ ha _ rfl; rfl

  have hFilterErase : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α) (p : α → Bool),
      (L.erase a).filter p = (L.filter p).erase a := by
    intro α _ L a p
    induction L with
    | nil => rfl
    | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa
        rw [List.erase_cons_head]
        cases hpx : p x
        · simp only [List.filter, hpx]
          symm
          refine List.erase_of_not_mem ?_
          intro hmem
          have hp_true : p x = true := (List.mem_filter.mp hmem).2
          rw [hpx] at hp_true
          cases hp_true
        · simp only [List.filter, hpx, List.erase_cons_head]
      · have hbeq : ¬(x == a) = true := by simp [hxa]
        rw [List.erase_cons_tail hbeq]
        cases hpx : p x
        · simp only [List.filter, hpx, ih]
        · simp only [List.filter, hpx, List.erase_cons_tail hbeq, ih]

  have hMapErase : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (L : List α) (a : α)
      (g : α → β), a ∈ L → (∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) →
      (L.erase a).map g = (L.map g).erase (g a) := by
    intro α β _ _ L a g ha hinj
    induction L with
    | nil => cases ha
    | cons x xs ih =>
      by_cases hxa : x = a
      · subst hxa
        simp only [List.erase_cons_head, List.map_cons]
      · have ha_xs : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact absurd rfl hxa
          · exact hmem
        have hgx_ne : g x ≠ g a := fun heq =>
          hxa (hinj x (by simp) a (by simp [ha_xs]) heq)
        have hbeq1 : ¬(x == a) = true := by simp [hxa]
        have hbeq2 : ¬(g x == g a) = true := by simp [hgx_ne]
        rw [List.erase_cons_tail hbeq1, List.map_cons, List.map_cons,
          List.erase_cons_tail hbeq2,
          ih ha_xs (fun u hu w hw => hinj u (by simp [hu]) w (by simp [hw]))]

  have hNodupMapInjOn : ∀ {α β : Type} (L : List α) (g : α → β),
      L.Nodup → (∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y) → (L.map g).Nodup := by
    intro α β L g hnd hinj
    induction L with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_not_mem, hnd_xs⟩
      refine List.nodup_cons.mpr
        ⟨?_, ih hnd_xs (fun u hu w hw => hinj u (by simp [hu]) w (by simp [hw]))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
      have hyx : y = x := hinj y (by simp [hy]) x (by simp) hgy
      exact hx_not_mem (hyx ▸ hy)

  have hPairEq : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      a ≠ b → ({a, b} : Finset α) = {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro α _ a b c d hab heq
    have ha : a = c ∨ a = d := by
      have hmem : a ∈ ({c, d} : Finset α) := heq ▸ (by simp)
      simpa using hmem
    have hb : b = c ∨ b = d := by
      have hmem : b ∈ ({c, d} : Finset α) := heq ▸ (by simp)
      simpa using hmem
    rcases ha with rfl | rfl <;> rcases hb with hbc | hbd
    · exact absurd hbc.symm hab
    · exact Or.inl ⟨rfl, hbd⟩
    · exact Or.inr ⟨rfl, hbc⟩
    · exact absurd hbd.symm hab

  
  have hModSucc : ∀ (k : ℕ), k < M →
      (k + 1 < M ∧ (k + 1) % M = k + 1) ∨ (k + 1 = M ∧ (k + 1) % M = 0) := by
    intro k hk
    by_cases h : k + 1 < M
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · have heq : k + 1 = M := by omega
      exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩

  have hModPred : ∀ (k : ℕ), k < M →
      (k = 0 ∧ (k + M - 1) % M = M - 1) ∨ (0 < k ∧ (k + M - 1) % M = k - 1) := by
    intro k hk
    by_cases h : k = 0
    · refine Or.inl ⟨h, ?_⟩
      rw [h, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      have heq : k + M - 1 = (k - 1) + M := by omega
      rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)

  have hip_succ : (ip + 1) % M = i.val := by
    dsimp only [ip]
    rcases hModPred i.val i.isLt with ⟨hi0, hip_eq⟩ | ⟨hipos, hip_eq⟩
    · rw [hip_eq]
      rcases hModSucc (M - 1) (by omega) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    · rw [hip_eq]
      rcases hModSucc (i.val - 1) (by omega) with ⟨_, h1⟩ | ⟨h2, _⟩ <;> omega

  have hinext_pred : (inext + M - 1) % M = i.val := by
    dsimp only [inext]
    rcases hModSucc i.val i.isLt with ⟨hi1, hin_eq⟩ | ⟨hi1, hin_eq⟩
    · rw [hin_eq]
      rcases hModPred (i.val + 1) (by omega) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
    · rw [hin_eq]
      rcases hModPred 0 (by omega) with ⟨_, h1⟩ | ⟨h2, _⟩ <;> omega

  have hip_ne_i : ip ≠ i.val := by
    dsimp only [ip]
    rcases hModPred i.val i.isLt with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

  have hi_ne_inext : i.val ≠ inext := by
    dsimp only [inext]
    rcases hModSucc i.val i.isLt with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

  have hip_ne_inext : ip ≠ inext := by
    dsimp only [ip, inext]
    rcases hModPred i.val i.isLt with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rcases hModSucc i.val i.isLt with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

  have hb_pc : b_prev ≠ b_cur := by
    intro heq
    exact hip_ne_i ((hWalk.2.1.getElem_inj_iff).mp heq)

  have hb_cn : b_cur ≠ b_next := by
    intro heq
    exact hi_ne_inext ((hWalk.2.1.getElem_inj_iff).mp heq)

  have hb_pn : b_prev ≠ b_next := by
    intro heq
    exact hip_ne_inext ((hWalk.2.1.getElem_inj_iff).mp heq)

  
  have he_prev_bdry : e_prev ∈ surf2BdryEdges N tris := by
    have hk := hWalk.2.2.2 ⟨ip, hip_lt⟩
    have hcur_eq : cyc[(ip + 1) % M]'(Nat.mod_lt _ hM_pos) = b_cur :=
      hIdxCongr cyc ((ip + 1) % M) i.val (Nat.mod_lt _ hM_pos) i.isLt hip_succ
    change ({b_prev, b_cur} : Finset (Fin N)) ∈ surf2BdryEdges N tris
    rw [← hcur_eq]
    exact hk

  have he_next_bdry : e_next ∈ surf2BdryEdges N tris := by
    simpa only [e_next, b_cur, b_next, inext, M] using hWalk.2.2.2 i

  have he_prev_edge : e_prev ∈ surf2Edges N tris := (Finset.mem_filter.mp he_prev_bdry).1
  have he_next_edge : e_next ∈ surf2Edges N tris := (Finset.mem_filter.mp he_next_bdry).1

  have he_prev_ne_next : e_prev ≠ e_next := by
    intro heq
    have hmem : b_prev ∈ e_next := heq ▸ (by simp [e_prev])
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hb_pc h1
    · exact hb_pn (Finset.mem_singleton.mp h2)

  
  have hb_cur_f₀ : b_cur ∈ f₀ := by rw [hf₀_tri]; simp
  have hb_cur_verts : b_cur ∈ surf2Verts N tris :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hb_cur_f₀⟩

  have hs₀_eq : f₀ \ {b_cur} = c₀ := by
    ext x
    rw [hf₀_tri]
    simp only [c₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hb_pc⟩
      · exact ⟨Or.inr (Or.inr rfl), hb_cn.symm⟩

  have hf₀_unique_cur : ∀ f ∈ tris, b_cur ∈ f → f = f₀ := by
    let lkEdges_cur := (tris.filter (fun f => decide (b_cur ∈ f))).map (fun f => f \ {b_cur})
    let lkVerts_cur := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_cur, u ∈ s)
    have hc₀_mem_lk : c₀ ∈ lkEdges_cur := by
      refine List.mem_map.mpr ⟨f₀, ?_, hs₀_eq⟩
      exact List.mem_filter.mpr ⟨hf₀, decide_eq_true hb_cur_f₀⟩
    have hb_prev_lkV : b_prev ∈ lkVerts_cur :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₀, hc₀_mem_lk, by simp [c₀]⟩
    have hSpec_i := (hBdry.2.2 i).2
    have hSpec_i' :
        lkVerts_cur.filter (fun u => (lkEdges_cur.filter (fun s => decide (u ∈ s))).length = 1) =
          c₀ := by
      simpa only [lkVerts_cur, lkEdges_cur, b_cur, c₀, b_prev, b_next, ip, inext, M] using hSpec_i
    have hdeg_prev : (lkEdges_cur.filter (fun s => decide (b_prev ∈ s))).length = 1 := by
      have hm : b_prev ∈ lkVerts_cur.filter
          (fun u => (lkEdges_cur.filter (fun s => decide (u ∈ s))).length = 1) := by
        rw [hSpec_i']; simp [c₀]
      exact (Finset.mem_filter.mp hm).2
    have hdeg_next : (lkEdges_cur.filter (fun s => decide (b_next ∈ s))).length = 1 := by
      have hm : b_next ∈ lkVerts_cur.filter
          (fun u => (lkEdges_cur.filter (fun s => decide (u ∈ s))).length = 1) := by
        rw [hSpec_i']; simp [c₀]
      exact (Finset.mem_filter.mp hm).2
    have huniq_prev : ∀ s ∈ lkEdges_cur, b_prev ∈ s → s = c₀ := by
      obtain ⟨s₁, hs₁⟩ := List.length_eq_one_iff.mp hdeg_prev
      have hc₀_in : c₀ ∈ lkEdges_cur.filter (fun s => decide (b_prev ∈ s)) :=
        List.mem_filter.mpr ⟨hc₀_mem_lk, by simp [c₀]⟩
      rw [hs₁] at hc₀_in
      have hc₀_s₁ : c₀ = s₁ := List.mem_singleton.mp hc₀_in
      intro s hs hbs
      have hs_in : s ∈ lkEdges_cur.filter (fun s' => decide (b_prev ∈ s')) :=
        List.mem_filter.mpr ⟨hs, decide_eq_true hbs⟩
      rw [hs₁] at hs_in
      exact (List.mem_singleton.mp hs_in).trans hc₀_s₁.symm
    have huniq_next : ∀ s ∈ lkEdges_cur, b_next ∈ s → s = c₀ := by
      obtain ⟨s₁, hs₁⟩ := List.length_eq_one_iff.mp hdeg_next
      have hc₀_in : c₀ ∈ lkEdges_cur.filter (fun s => decide (b_next ∈ s)) :=
        List.mem_filter.mpr ⟨hc₀_mem_lk, by simp [c₀]⟩
      rw [hs₁] at hc₀_in
      have hc₀_s₁ : c₀ = s₁ := List.mem_singleton.mp hc₀_in
      intro s hs hbs
      have hs_in : s ∈ lkEdges_cur.filter (fun s' => decide (b_next ∈ s')) :=
        List.mem_filter.mpr ⟨hs, decide_eq_true hbs⟩
      rw [hs₁] at hs_in
      exact (List.mem_singleton.mp hs_in).trans hc₀_s₁.symm
    have hConn_cur := (hDisk.2.2.2.2.1 b_cur hb_cur_verts).1.2
    have hTrap : ∀ u ∈ lkVerts_cur, u ∈ c₀ := by
      intro u hu
      have hRel := hConn_cur b_prev hb_prev_lkV u hu
      clear hu
      induction hRel with
      | refl => simp [c₀]
      | tail _ hab ih =>
        rcases hab with ⟨s, hs_lk, ha_s, hb_s⟩
        rcases Finset.mem_insert.mp ih with rfl | ha_next
        · rw [← huniq_prev s hs_lk ha_s]; exact hb_s
        · rw [Finset.mem_singleton.mp ha_next] at ha_s
          rw [← huniq_next s hs_lk ha_s]; exact hb_s
    intro f hf hbf
    have hf_card : f.card = 3 := hDisk.2.2.1 f hf
    have hs_card : (f \ {b_cur}).card = 2 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hbf, hf_card]
    have hs_lk : f \ {b_cur} ∈ lkEdges_cur :=
      List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hbf⟩, rfl⟩
    have hs_sub : f \ {b_cur} ⊆ c₀ := by
      intro u hu
      exact hTrap u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {b_cur}, hs_lk, hu⟩)
    have hc₀_card : c₀.card = 2 := Finset.card_pair hb_pn
    have hs_eq_c₀ : f \ {b_cur} = c₀ :=
      Finset.eq_of_subset_of_card_le hs_sub (by omega)
    calc f = insert b_cur (f.erase b_cur) := (Finset.insert_erase hbf).symm
      _ = insert b_cur (f \ {b_cur}) := by rw [Finset.sdiff_singleton_eq_erase]
      _ = insert b_cur (f₀ \ {b_cur}) := by rw [hs_eq_c₀, hs₀_eq]
      _ = insert b_cur (f₀.erase b_cur) := by rw [Finset.sdiff_singleton_eq_erase]
      _ = f₀ := Finset.insert_erase hb_cur_f₀

  have hb_cur_not_mem : b_cur ∉ surf2Verts N tris' := by
    intro hmem
    rcases (Finset.mem_filter.mp hmem).2 with ⟨f', hf', hbf'⟩
    have hf'_iff := (hDisk.2.1.mem_erase_iff).mp hf'
    exact hf'_iff.1 (hf₀_unique_cur f' hf'_iff.2 hbf')

  
  have hchord_not_bdry : c₀ ∉ surf2BdryEdges N tris := by
    intro hc_bdry
    obtain ⟨k, hk_eq⟩ := (hBdry.2.1 c₀).mp hc_bdry
    rcases hPairEq hb_pn hk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk_ip : k.val = ip := ((hWalk.2.1.getElem_inj_iff).mp h1).symm
      have hk1_in : (k.val + 1) % M = inext := ((hWalk.2.1.getElem_inj_iff).mp h2).symm
      rw [hk_ip, hip_succ] at hk1_in
      exact hi_ne_inext hk1_in
    · have hk_in : k.val = inext := ((hWalk.2.1.getElem_inj_iff).mp h2).symm
      have hk1_ip : (k.val + 1) % M = ip := ((hWalk.2.1.getElem_inj_iff).mp h1).symm
      rw [hk_in] at hk1_ip
      dsimp only [ip, inext] at hk1_ip
      rcases hModPred i.val i.isLt with ⟨_, hp1⟩ | ⟨_, hp1⟩ <;>
        rcases hModSucc i.val i.isLt with ⟨_, hs1⟩ | ⟨_, hs1⟩
      · rw [hp1, hs1] at hk1_ip
        rcases hModSucc (i.val + 1) (by omega) with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> omega
      · omega
      · rw [hp1, hs1] at hk1_ip
        rcases hModSucc (i.val + 1) (by omega) with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> omega
      · rw [hp1, hs1] at hk1_ip
        rcases hModSucc 0 (by omega) with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> omega

  have hc₀_card : c₀.card = 2 := Finset.card_pair hb_pn
  have hc₀_sub_f₀ : c₀ ⊆ f₀ := by
    intro x hx
    rw [hf₀_tri]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp
    · rw [Finset.mem_singleton.mp hx']; simp

  have hc₀_edge_tris : c₀ ∈ surf2Edges N tris :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_card, f₀, hf₀, hc₀_sub_f₀⟩

  have hc₀_mult_tris : (tris.filter (fun f => decide (c₀ ⊆ f))).length = 2 := by
    rcases hDisk.2.2.2.1 c₀ hc₀_edge_tris with h1 | h2
    · exfalso
      exact hchord_not_bdry (Finset.mem_filter.mpr ⟨hc₀_edge_tris, h1⟩)
    · exact h2

  have hc₀_mult_tris' : (tris'.filter (fun f => decide (c₀ ⊆ f))).length = 1 := by
    have hfe := hFilterErase tris f₀ (fun f => decide (c₀ ⊆ f))
    have hf₀_in : f₀ ∈ tris.filter (fun f => decide (c₀ ⊆ f)) :=
      List.mem_filter.mpr ⟨hf₀, decide_eq_true hc₀_sub_f₀⟩
    have hlen := List.length_erase_add_one hf₀_in
    dsimp only [tris']
    rw [hfe]
    omega

  obtain ⟨f₁, hf₁_singleton⟩ := List.length_eq_one_iff.mp hc₀_mult_tris'
  have hf₁_in_filter : f₁ ∈ tris'.filter (fun f => decide (c₀ ⊆ f)) := by
    rw [hf₁_singleton]; simp
  have hf₁_mem : f₁ ∈ tris' := (List.mem_filter.mp hf₁_in_filter).1
  have hc₀_sub_f₁ : c₀ ⊆ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁_in_filter).2

  have hc₀_edge_tris' : c₀ ∈ surf2Edges N tris' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_card, f₁, hf₁_mem, hc₀_sub_f₁⟩
  have hc₀_bdry_tris' : c₀ ∈ surf2BdryEdges N tris' :=
    Finset.mem_filter.mpr ⟨hc₀_edge_tris', hc₀_mult_tris'⟩

  
  have htris'_len : tris'.length + 1 = tris.length := List.length_erase_add_one hf₀
  have htris'_ne : tris' ≠ [] := by
    intro hnil
    have h0 : tris'.length = 0 := by rw [hnil]; rfl
    omega
  have htris'_nodup : tris'.Nodup := hDisk.2.1.erase f₀
  have htris'_card3 : ∀ f ∈ tris', f.card = 3 :=
    fun f hf => hDisk.2.2.1 f (List.mem_of_mem_erase hf)

  
  have hSub_f₀_cases : ∀ e : Finset (Fin N), e.card = 2 → e ⊆ f₀ →
      e = e_prev ∨ e = e_next ∨ e = c₀ := by
    intro e he_card he_sub
    by_cases hbc : b_cur ∈ e
    · have her_card : (e.erase b_cur).card = 1 := by
        rw [Finset.card_erase_of_mem hbc, he_card]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her_card
      have hx_mem_er : x ∈ e.erase b_cur := by rw [hx_eq]; simp
      have hx_ne : x ≠ b_cur := (Finset.mem_erase.mp hx_mem_er).1
      have hx_f₀ : x ∈ f₀ := he_sub (Finset.mem_erase.mp hx_mem_er).2
      have he_ins : e = {b_cur, x} := by
        calc e = insert b_cur (e.erase b_cur) := (Finset.insert_erase hbc).symm
          _ = {b_cur, x} := by rw [hx_eq]
      rw [hf₀_tri] at hx_f₀
      rcases Finset.mem_insert.mp hx_f₀ with rfl | hx_rest
      · exact Or.inl (he_ins.trans (Finset.pair_comm b_cur b_prev))
      · rcases Finset.mem_insert.mp hx_rest with rfl | hx_last
        · exact absurd rfl hx_ne
        · rw [Finset.mem_singleton.mp hx_last] at he_ins
          exact Or.inr (Or.inl he_ins)
    · have he_sub_c₀ : e ⊆ c₀ := by
        intro x hx
        rw [← hs₀_eq]
        exact Finset.mem_sdiff.mpr ⟨he_sub hx, fun hxc => hbc (Finset.mem_singleton.mp hxc ▸ hx)⟩
      exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le he_sub_c₀ (by omega)))

  have hEdge_with_cur_not_tris' : ∀ e : Finset (Fin N), b_cur ∈ e → e ∉ surf2Edges N tris' := by
    intro e hbc he_mem
    rcases (Finset.mem_filter.mp he_mem).2.2 with ⟨f', hf', he_sub⟩
    exact hb_cur_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf', he_sub hbc⟩)

  have hFilter_eq_of_not_sub_f₀ : ∀ e : Finset (Fin N), ¬ (e ⊆ f₀) →
      tris'.filter (fun f => decide (e ⊆ f)) = tris.filter (fun f => decide (e ⊆ f)) := by
    intro e hnsub
    dsimp only [tris']
    rw [hFilterErase]
    refine List.erase_of_not_mem ?_
    intro hmem
    exact hnsub (of_decide_eq_true (List.mem_filter.mp hmem).2)

  have hEdges_eq : surf2Edges N tris' = ((surf2Edges N tris).erase e_prev).erase e_next := by
    ext e
    simp only [Finset.mem_erase]
    constructor
    · intro he'
      have he_ne_next : e ≠ e_next := by
        rintro rfl
        exact hEdge_with_cur_not_tris' e_next (by simp [e_next]) he'
      have he_ne_prev : e ≠ e_prev := by
        rintro rfl
        exact hEdge_with_cur_not_tris' e_prev (by simp [e_prev]) he'
      rcases (Finset.mem_filter.mp he').2 with ⟨he_card, f', hf', he_sub⟩
      exact ⟨he_ne_next, he_ne_prev, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he_card, f', List.mem_of_mem_erase hf', he_sub⟩⟩
    · rintro ⟨he_ne_next, he_ne_prev, he_tris⟩
      by_cases he_c₀ : e = c₀
      · exact he_c₀ ▸ hc₀_edge_tris'
      · rcases (Finset.mem_filter.mp he_tris).2 with ⟨he_card, f, hf, he_sub⟩
        have hnsub : ¬ (e ⊆ f₀) := by
          intro hsub
          rcases hSub_f₀_cases e he_card hsub with rfl | rfl | rfl
          · exact he_ne_prev rfl
          · exact he_ne_next rfl
          · exact he_c₀ rfl
        have hf_ne_f₀ : f ≠ f₀ := fun hfeq => hnsub (hfeq ▸ he_sub)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, he_card, f, (hDisk.2.1.mem_erase_iff).mpr ⟨hf_ne_f₀, hf⟩, he_sub⟩

  have htris'_edge_mult : ∀ e ∈ surf2Edges N tris',
      (tris'.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris'.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he'
    by_cases he_c₀ : e = c₀
    · rw [he_c₀]; exact Or.inl hc₀_mult_tris'
    · have he_er := hEdges_eq ▸ he'
      rcases Finset.mem_erase.mp he_er with ⟨he_ne_next, he_er2⟩
      rcases Finset.mem_erase.mp he_er2 with ⟨he_ne_prev, he_tris⟩
      have he_card : e.card = 2 := (Finset.mem_filter.mp he_tris).2.1
      have hnsub : ¬ (e ⊆ f₀) := by
        intro hsub
        rcases hSub_f₀_cases e he_card hsub with rfl | rfl | rfl
        · exact he_ne_prev rfl
        · exact he_ne_next rfl
        · exact he_c₀ rfl
      rw [hFilter_eq_of_not_sub_f₀ e hnsub]
      exact hDisk.2.2.2.1 e he_tris

  have hbdry_edges_eq : surf2BdryEdges N tris' =
      (((surf2BdryEdges N tris).erase e_prev).erase e_next) ∪ ({c₀} : Finset (Finset (Fin N))) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · intro he_bdry'
      by_cases he_c₀ : e = c₀
      · exact Or.inr he_c₀
      · left
        rcases Finset.mem_filter.mp he_bdry' with ⟨he_edge', he_len1'⟩
        have he_er := hEdges_eq ▸ he_edge'
        rcases Finset.mem_erase.mp he_er with ⟨he_ne_next, he_er2⟩
        rcases Finset.mem_erase.mp he_er2 with ⟨he_ne_prev, he_edge⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
        have hnsub : ¬ (e ⊆ f₀) := by
          intro hsub
          rcases hSub_f₀_cases e he_card hsub with rfl | rfl | rfl
          · exact he_ne_prev rfl
          · exact he_ne_next rfl
          · exact he_c₀ rfl
        rw [hFilter_eq_of_not_sub_f₀ e hnsub] at he_len1'
        exact ⟨he_ne_next, he_ne_prev, Finset.mem_filter.mpr ⟨he_edge, he_len1'⟩⟩
    · rintro (⟨he_ne_next, he_ne_prev, he_bdry⟩ | rfl)
      · rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, he_len1⟩
        have he_edge' : e ∈ surf2Edges N tris' := by
          rw [hEdges_eq]
          exact Finset.mem_erase.mpr ⟨he_ne_next, Finset.mem_erase.mpr ⟨he_ne_prev, he_edge⟩⟩
        have he_card : e.card = 2 := (Finset.mem_filter.mp he_edge).2.1
        have hnsub : ¬ (e ⊆ f₀) := by
          intro hsub
          rcases hSub_f₀_cases e he_card hsub with rfl | rfl | rfl
          · exact he_ne_prev rfl
          · exact he_ne_next rfl
          · exact hchord_not_bdry he_bdry
        refine Finset.mem_filter.mpr ⟨he_edge', ?_⟩
        rw [hFilter_eq_of_not_sub_f₀ e hnsub]
        exact he_len1
      · exact hc₀_bdry_tris'

  
  have hVerts_eq : surf2Verts N tris' = (surf2Verts N tris).erase b_cur := by
    ext v
    simp only [Finset.mem_erase]
    constructor
    · intro hv'
      have hv_ne : v ≠ b_cur := fun hveq => hb_cur_not_mem (hveq ▸ hv')
      rcases (Finset.mem_filter.mp hv').2 with ⟨f', hf', hvf'⟩
      exact ⟨hv_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', List.mem_of_mem_erase hf', hvf'⟩⟩
    · rintro ⟨hv_ne, hv_tris⟩
      rcases (Finset.mem_filter.mp hv_tris).2 with ⟨f, hf, hvf⟩
      by_cases hff₀ : f = f₀
      · have hv_c₀ : v ∈ c₀ := by
          rw [← hs₀_eq]
          exact Finset.mem_sdiff.mpr ⟨hff₀ ▸ hvf, by simp [hv_ne]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁_mem, hc₀_sub_f₁ hv_c₀⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, f, (hDisk.2.1.mem_erase_iff).mpr ⟨hff₀, hf⟩, hvf⟩

  have htris'_euler :
      ((surf2Verts N tris').card : ℤ) - ((surf2Edges N tris').card : ℤ) + (tris'.length : ℤ) = 1 := by
    have hV_card : (surf2Verts N tris').card + 1 = (surf2Verts N tris).card := by
      rw [hVerts_eq]
      exact Finset.card_erase_add_one hb_cur_verts
    have he_next_mem_er : e_next ∈ (surf2Edges N tris).erase e_prev :=
      Finset.mem_erase.mpr ⟨he_prev_ne_next.symm, he_next_edge⟩
    have hE_card1 : ((surf2Edges N tris).erase e_prev).card + 1 = (surf2Edges N tris).card :=
      Finset.card_erase_add_one he_prev_edge
    have hE_card2 : (surf2Edges N tris').card + 1 = ((surf2Edges N tris).erase e_prev).card := by
      rw [hEdges_eq]
      exact Finset.card_erase_add_one he_next_mem_er
    have hEuler₀ := hDisk.2.2.2.2.2.2.2.2
    omega

  
  have hcar_union : surf2Carrier N tris = surf2Carrier N tris' ∪ simplexCarrier N f₀ := by
    ext w
    simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨f, hf, hwf⟩
      by_cases hff₀ : f = f₀
      · exact Or.inr (hff₀ ▸ hwf)
      · exact Or.inl ⟨f, (hDisk.2.1.mem_erase_iff).mpr ⟨hff₀, hf⟩, hwf⟩
    · rintro (⟨f', hf', hwf'⟩ | hwf₀)
      · exact ⟨f', List.mem_of_mem_erase hf', hwf'⟩
      · exact ⟨f₀, hf₀, hwf₀⟩

  have hcar_inter : surf2Carrier N tris' ∩ simplexCarrier N f₀ = simplexCarrier N c₀ := by
    ext w
    simp only [surf2Carrier, simplexCarrier, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨f', hf', _, _, hsupp_f'⟩, hw_nn, hw_sum, hsupp_f₀⟩
      refine ⟨hw_nn, hw_sum, ?_⟩
      intro j hj_not_c₀
      by_cases hj_cur : j = b_cur
      · subst hj_cur
        refine hsupp_f' b_cur (fun hbf' => hb_cur_not_mem ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf', hbf'⟩
      · refine hsupp_f₀ j (fun hj_f₀ => hj_not_c₀ ?_)
        rw [← hs₀_eq]
        exact Finset.mem_sdiff.mpr ⟨hj_f₀, by simp [hj_cur]⟩
    · rintro ⟨hw_nn, hw_sum, hsupp_c₀⟩
      refine ⟨⟨f₁, hf₁_mem, hw_nn, hw_sum, fun j hj => hsupp_c₀ j (fun hc => hj (hc₀_sub_f₁ hc))⟩,
              ⟨hw_nn, hw_sum, fun j hj => hsupp_c₀ j (fun hc => hj (hc₀_sub_f₀ hc))⟩⟩

  
  have htake_len : (cyc.take i.val).length = i.val :=
    List.length_take_of_le (Nat.le_of_lt i.isLt)
  have hcyc'_len : cyc'.length = M - 1 := by
    simp only [cyc', List.length_append, htake_len, List.length_drop, M]
    omega
  have hcyc'_len3 : 3 ≤ cyc'.length := by omega

  have hCyc'_lt : ∀ (k : ℕ) (hk : k < cyc'.length), k < i.val →
      cyc'[k]'hk = cyc[k]'(by omega) := by
    intro k hk hlt
    have hlt_take : k < (cyc.take i.val).length := by omega
    dsimp only [cyc']
    rw [List.getElem_append_left hlt_take, List.getElem_take]

  have hCyc'_ge : ∀ (k : ℕ) (hk : k < cyc'.length), i.val ≤ k →
      cyc'[k]'hk = cyc[k + 1]'(by omega) := by
    intro k hk hge
    have hge_take : (cyc.take i.val).length ≤ k := by omega
    dsimp only [cyc']
    rw [List.getElem_append_right hge_take, List.getElem_drop]
    exact hIdxCongr cyc _ (k + 1) _ (by omega) (by omega)

  have hcyc'_nodup : cyc'.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    dsimp only at hab
    ext
    by_cases ha : a.val < i.val <;> by_cases hb : b.val < i.val
    · rw [hCyc'_lt a.val a.isLt ha, hCyc'_lt b.val b.isLt hb] at hab
      exact (hWalk.2.1.getElem_inj_iff).mp hab
    · rw [hCyc'_lt a.val a.isLt ha, hCyc'_ge b.val b.isLt (by omega)] at hab
      have heq := (hWalk.2.1.getElem_inj_iff).mp hab
      omega
    · rw [hCyc'_ge a.val a.isLt (by omega), hCyc'_lt b.val b.isLt hb] at hab
      have heq := (hWalk.2.1.getElem_inj_iff).mp hab
      omega
    · rw [hCyc'_ge a.val a.isLt (by omega), hCyc'_ge b.val b.isLt (by omega)] at hab
      have heq := (hWalk.2.1.getElem_inj_iff).mp hab
      omega

  have hmem_cyc'_iff : ∀ v : Fin N, v ∈ cyc' ↔ v ∈ cyc ∧ v ≠ b_cur := by
    intro v
    constructor
    · intro hv'
      rcases List.mem_iff_getElem.mp hv' with ⟨k, hk, rfl⟩
      by_cases hlt : k < i.val
      · rw [hCyc'_lt k hk hlt]
        refine ⟨List.getElem_mem _, fun heq => ?_⟩
        have hkeq : k = i.val := (hWalk.2.1.getElem_inj_iff).mp heq
        omega
      · rw [hCyc'_ge k hk (by omega)]
        refine ⟨List.getElem_mem _, fun heq => ?_⟩
        have hkeq : k + 1 = i.val := (hWalk.2.1.getElem_inj_iff).mp heq
        omega
    · rintro ⟨hv, hv_ne⟩
      rcases List.mem_iff_getElem.mp hv with ⟨r, hr, rfl⟩
      have hr_ne : r ≠ i.val := fun hreq => hv_ne (hIdxCongr cyc r i.val hr i.isLt hreq)
      by_cases hlt : r < i.val
      · have hr' : r < cyc'.length := by omega
        rw [← hCyc'_lt r hr' hlt]
        exact List.getElem_mem hr'
      · have hr1_lt : r - 1 < cyc'.length := by omega
        have hr1_ge : i.val ≤ r - 1 := by omega
        have heq : cyc[r]'hr = cyc'[r - 1]'hr1_lt := by
          rw [hCyc'_ge (r - 1) hr1_lt hr1_ge]
          exact hIdxCongr cyc r (r - 1 + 1) hr (by omega) (by omega)
        rw [heq]
        exact List.getElem_mem hr1_lt

  have hRetained_bdry : ∀ (r : ℕ) (hr : r < M), r ≠ ip → r ≠ i.val →
      ({cyc[r]'hr, cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) ∈
        surf2BdryEdges N tris' := by
    intro r hr hne_ip hne_i
    let er : Finset (Fin N) := {cyc[r]'hr, cyc[(r + 1) % M]'(Nat.mod_lt _ hM_pos)}
    have her_bdry : er ∈ surf2BdryEdges N tris := hWalk.2.2.2 ⟨r, hr⟩
    have her_ne_prev : er ≠ e_prev := by
      intro heq
      have hcur_eq : cyc[(ip + 1) % M]'(Nat.mod_lt _ hM_pos) = b_cur :=
        hIdxCongr cyc ((ip + 1) % M) i.val (Nat.mod_lt _ hM_pos) i.isLt hip_succ
      have he_prev_form :
          e_prev = {cyc[ip]'hip_lt, cyc[(ip + 1) % M]'(Nat.mod_lt _ hM_pos)} := by
        simp only [e_prev, b_prev, hcur_eq]
      have hfin := hBdry.1 ⟨r, hr⟩ ⟨ip, hip_lt⟩ (heq.trans he_prev_form)
      exact hne_ip (Fin.mk.inj_iff.mp hfin)
    have her_ne_next : er ≠ e_next := by
      intro heq
      have hfin := hBdry.1 ⟨r, hr⟩ i heq
      exact hne_i (Fin.mk.inj_iff.mp hfin)
    rw [hbdry_edges_eq]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr
      ⟨her_ne_next, Finset.mem_erase.mpr ⟨her_ne_prev, her_bdry⟩⟩))

  have hcyc'_verts_iff : ∀ v : Fin N, v ∈ cyc' ↔ ∃ e ∈ surf2BdryEdges N tris', v ∈ e := by
    intro v
    rw [hmem_cyc'_iff]
    constructor
    · rintro ⟨hv, hv_ne⟩
      rcases List.mem_iff_getElem.mp hv with ⟨r, hr, rfl⟩
      have hr_ne_i : r ≠ i.val := fun hreq => hv_ne (hIdxCongr cyc r i.val hr i.isLt hreq)
      by_cases hr_ip : r = ip
      · refine ⟨c₀, hc₀_bdry_tris', ?_⟩
        have hb_eq : cyc[r]'hr = b_prev := hIdxCongr cyc r ip hr hip_lt hr_ip
        rw [hb_eq]; simp [c₀]
      · exact ⟨_, hRetained_bdry r hr hr_ip hr_ne_i, by simp⟩
    · rintro ⟨e, he_bdry', hve⟩
      have he_edge' : e ∈ surf2Edges N tris' := (Finset.mem_filter.mp he_bdry').1
      rcases (Finset.mem_filter.mp he_edge').2.2 with ⟨f', hf', he_sub⟩
      have hv_ne_cur : v ≠ b_cur := by
        intro hveq
        exact hb_cur_not_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf', hveq ▸ he_sub hve⟩)
      rw [hbdry_edges_eq] at he_bdry'
      rcases Finset.mem_union.mp he_bdry' with he_er | he_c₀
      · have he_bdry : e ∈ surf2BdryEdges N tris :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp he_er).2).2
        exact ⟨(hWalk.2.2.1 v).mpr ⟨e, he_bdry, hve⟩, hv_ne_cur⟩
      · rw [Finset.mem_singleton.mp he_c₀] at hve
        rcases Finset.mem_insert.mp hve with rfl | hvn
        · exact ⟨List.getElem_mem hip_lt, hv_ne_cur⟩
        · rcases Finset.mem_singleton.mp hvn with rfl
          exact ⟨List.getElem_mem hinext_lt, hv_ne_cur⟩

  have hModSucc' : ∀ (k : ℕ), k < cyc'.length →
      (k + 1 < cyc'.length ∧ (k + 1) % cyc'.length = k + 1) ∨
      (k + 1 = cyc'.length ∧ (k + 1) % cyc'.length = 0) := by
    intro k hk
    by_cases h : k + 1 < cyc'.length
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · have heq : k + 1 = cyc'.length := by omega
      exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩

  have hcyc'_edges : ∀ k : Fin cyc'.length,
      ({cyc'[k.val]'k.isLt,
        cyc'[(k.val + 1) % cyc'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} :
          Finset (Fin N)) ∈ surf2BdryEdges N tris' := by
    intro k
    have hk_lt : k.val < cyc'.length := k.isLt
    let k1 : ℕ := (k.val + 1) % cyc'.length
    have hk1_lt : k1 < cyc'.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)
    change ({cyc'[k.val]'hk_lt, cyc'[k1]'hk1_lt} : Finset (Fin N)) ∈ surf2BdryEdges N tris'
    by_cases hi0 : i.val = 0
    · have hip_eq : ip = M - 1 := by
        dsimp only [ip]
        rcases hModPred i.val i.isLt with ⟨_, h1⟩ | ⟨_, _⟩ <;> omega
      have hinext_eq : inext = 1 := by
        dsimp only [inext]
        rcases hModSucc i.val i.isLt with ⟨_, h1⟩ | ⟨_, _⟩ <;> omega
      rcases hModSucc' k.val hk_lt with ⟨hk1_lt', hk1_eq⟩ | ⟨hk1_eqM, hk1_eq⟩
      · have hv0 : cyc'[k.val]'hk_lt = cyc[k.val + 1]'(by omega) :=
          hCyc'_ge k.val hk_lt (by omega)
        have hv1 : cyc'[k1]'hk1_lt = cyc[k.val + 2]'(by omega) := by
          have heq1 : cyc'[k1]'hk1_lt = cyc'[k.val + 1]'hk1_lt' :=
            hIdxCongr cyc' k1 (k.val + 1) hk1_lt hk1_lt' hk1_eq
          rw [heq1, hCyc'_ge (k.val + 1) hk1_lt' (by omega)]
        have hmod2 : (k.val + 1 + 1) % M = k.val + 2 := Nat.mod_eq_of_lt (by omega)
        have hv1' : cyc[k.val + 2]'(by omega) =
            cyc[(k.val + 1 + 1) % M]'(Nat.mod_lt _ hM_pos) :=
          hIdxCongr cyc _ _ (by omega) _ hmod2.symm
        rw [hv0, hv1, hv1']
        exact hRetained_bdry (k.val + 1) (by omega) (by omega) (by omega)
      · have hv0 : cyc'[k.val]'hk_lt = b_prev := by
          rw [hCyc'_ge k.val hk_lt (by omega)]
          exact hIdxCongr cyc (k.val + 1) ip (by omega) hip_lt (by omega)
        have hv1 : cyc'[k1]'hk1_lt = b_next := by
          have heq1 : cyc'[k1]'hk1_lt = cyc'[0]'(by omega) :=
            hIdxCongr cyc' k1 0 hk1_lt (by omega) hk1_eq
          rw [heq1, hCyc'_ge 0 (by omega) (by omega)]
          exact hIdxCongr cyc 1 inext (by omega) hinext_lt hinext_eq.symm
        rw [hv0, hv1]
        exact hc₀_bdry_tris'
    · by_cases hi_end : i.val + 1 < M
      · have hip_eq : ip = i.val - 1 := by
          dsimp only [ip]
          rcases hModPred i.val i.isLt with ⟨_, _⟩ | ⟨_, h1⟩ <;> omega
        have hinext_eq : inext = i.val + 1 := by
          dsimp only [inext]
          rcases hModSucc i.val i.isLt with ⟨_, h1⟩ | ⟨_, _⟩ <;> omega
        by_cases hk_before : k.val + 1 < i.val
        · have hk1_eq : k1 = k.val + 1 := by
            dsimp only [k1]
            exact Nat.mod_eq_of_lt (by omega)
          have hv0 : cyc'[k.val]'hk_lt = cyc[k.val]'(by omega) :=
            hCyc'_lt k.val hk_lt (by omega)
          have hv1 : cyc'[k1]'hk1_lt = cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
            have heq1 : cyc'[k1]'hk1_lt = cyc'[k.val + 1]'(by omega) :=
              hIdxCongr cyc' k1 (k.val + 1) hk1_lt (by omega) hk1_eq
            rw [heq1, hCyc'_lt (k.val + 1) (by omega) hk_before]
            exact hIdxCongr cyc (k.val + 1) ((k.val + 1) % M) (by omega) _
              (Nat.mod_eq_of_lt (by omega)).symm
          rw [hv0, hv1]
          exact hRetained_bdry k.val (by omega) (by omega) (by omega)
        · by_cases hk_at : k.val + 1 = i.val
          · have hk1_eq : k1 = i.val := by
              dsimp only [k1]
              rw [hk_at]
              exact Nat.mod_eq_of_lt (by omega)
            have hv0 : cyc'[k.val]'hk_lt = b_prev := by
              rw [hCyc'_lt k.val hk_lt (by omega)]
              exact hIdxCongr cyc k.val ip (by omega) hip_lt (by omega)
            have hv1 : cyc'[k1]'hk1_lt = b_next := by
              have heq1 : cyc'[k1]'hk1_lt = cyc'[i.val]'(by omega) :=
                hIdxCongr cyc' k1 i.val hk1_lt (by omega) hk1_eq
              rw [heq1, hCyc'_ge i.val (by omega) le_rfl]
              exact hIdxCongr cyc (i.val + 1) inext (by omega) hinext_lt hinext_eq.symm
            rw [hv0, hv1]
            exact hc₀_bdry_tris'
          · rcases hModSucc' k.val hk_lt with ⟨hk1_lt', hk1_eq⟩ | ⟨hk1_eqM, hk1_eq⟩
            · have hv0 : cyc'[k.val]'hk_lt = cyc[k.val + 1]'(by omega) :=
                hCyc'_ge k.val hk_lt (by omega)
              have hv1 : cyc'[k1]'hk1_lt =
                  cyc[(k.val + 1 + 1) % M]'(Nat.mod_lt _ hM_pos) := by
                have heq1 : cyc'[k1]'hk1_lt = cyc'[k.val + 1]'hk1_lt' :=
                  hIdxCongr cyc' k1 (k.val + 1) hk1_lt hk1_lt' hk1_eq
                rw [heq1, hCyc'_ge (k.val + 1) hk1_lt' (by omega)]
                exact hIdxCongr cyc (k.val + 2) ((k.val + 1 + 1) % M) (by omega) _
                  (Nat.mod_eq_of_lt (by omega)).symm
              rw [hv0, hv1]
              exact hRetained_bdry (k.val + 1) (by omega) (by omega) (by omega)
            · have hv0 : cyc'[k.val]'hk_lt = cyc[M - 1]'(by omega) := by
                rw [hCyc'_ge k.val hk_lt (by omega)]
                exact hIdxCongr cyc (k.val + 1) (M - 1) (by omega) (by omega) (by omega)
              have hv1 : cyc'[k1]'hk1_lt =
                  cyc[(M - 1 + 1) % M]'(Nat.mod_lt _ hM_pos) := by
                have heq1 : cyc'[k1]'hk1_lt = cyc'[0]'(by omega) :=
                  hIdxCongr cyc' k1 0 hk1_lt (by omega) hk1_eq
                rw [heq1, hCyc'_lt 0 (by omega) (by omega)]
                have hmodM : (M - 1 + 1) % M = 0 := by
                  have hMM : M - 1 + 1 = M := by omega
                  rw [hMM, Nat.mod_self]
                exact hIdxCongr cyc 0 ((M - 1 + 1) % M) (by omega) _ hmodM.symm
              rw [hv0, hv1]
              exact hRetained_bdry (M - 1) (by omega) (by omega) (by omega)
      · have hi_eq_last : i.val + 1 = M := by omega
        have hip_eq : ip = M - 2 := by
          dsimp only [ip]
          rcases hModPred i.val i.isLt with ⟨_, _⟩ | ⟨_, h1⟩ <;> omega
        have hinext_eq : inext = 0 := by
          dsimp only [inext]
          rcases hModSucc i.val i.isLt with ⟨_, _⟩ | ⟨_, h1⟩ <;> omega
        rcases hModSucc' k.val hk_lt with ⟨hk1_lt', hk1_eq⟩ | ⟨hk1_eqM, hk1_eq⟩
        · have hv0 : cyc'[k.val]'hk_lt = cyc[k.val]'(by omega) :=
            hCyc'_lt k.val hk_lt (by omega)
          have hv1 : cyc'[k1]'hk1_lt = cyc[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
            have heq1 : cyc'[k1]'hk1_lt = cyc'[k.val + 1]'hk1_lt' :=
              hIdxCongr cyc' k1 (k.val + 1) hk1_lt hk1_lt' hk1_eq
            rw [heq1, hCyc'_lt (k.val + 1) hk1_lt' (by omega)]
            exact hIdxCongr cyc (k.val + 1) ((k.val + 1) % M) (by omega) _
              (Nat.mod_eq_of_lt (by omega)).symm
          rw [hv0, hv1]
          exact hRetained_bdry k.val (by omega) (by omega) (by omega)
        · have hv0 : cyc'[k.val]'hk_lt = b_prev := by
            rw [hCyc'_lt k.val hk_lt (by omega)]
            exact hIdxCongr cyc k.val ip (by omega) hip_lt (by omega)
          have hv1 : cyc'[k1]'hk1_lt = b_next := by
            have heq1 : cyc'[k1]'hk1_lt = cyc'[0]'(by omega) :=
              hIdxCongr cyc' k1 0 hk1_lt (by omega) hk1_eq
            rw [heq1, hCyc'_lt 0 (by omega) (by omega)]
            exact hIdxCongr cyc 0 inext (by omega) hinext_lt hinext_eq.symm
          rw [hv0, hv1]
          exact hc₀_bdry_tris'

  have hWalk' : IsBdryCycleWalk2 N tris' cyc' :=
    ⟨hcyc'_len3, hcyc'_nodup, hcyc'_verts_iff, hcyc'_edges⟩

  have hbdry_nonempty : (surf2BdryEdges N tris').Nonempty := ⟨c₀, hc₀_bdry_tris'⟩

  have hbdry_conn : ∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris', u ∈ e) →
      ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris', a ∈ e ∧ b ∈ e) u v := by
    let R' : Fin N → Fin N → Prop := fun a b => ∃ e ∈ surf2BdryEdges N tris', a ∈ e ∧ b ∈ e
    have hR'_symm : ∀ {x y : Fin N}, Relation.ReflTransGen R' x y → Relation.ReflTransGen R' y x := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hbc ih =>
        rcases hbc with ⟨e, he, hb, hc⟩
        exact (Relation.ReflTransGen.single ⟨e, he, hc, hb⟩).trans ih
    have h0' : 0 < cyc'.length := by omega
    have hPref : ∀ (m : ℕ) (hm : m < cyc'.length),
        Relation.ReflTransGen R' (cyc'[0]'h0') (cyc'[m]'hm) := by
      intro m
      induction m with
      | zero => intro _; exact .refl
      | succ m ih =>
        intro hm1
        have hm : m < cyc'.length := Nat.lt_of_succ_lt hm1
        have hedge := hcyc'_edges ⟨m, hm⟩
        have hmod : (m + 1) % cyc'.length = m + 1 := Nat.mod_eq_of_lt hm1
        have hv1 : cyc'[(m + 1) % cyc'.length]'(Nat.mod_lt _ h0') = cyc'[m + 1]'hm1 :=
          hIdxCongr cyc' _ _ _ hm1 hmod
        rw [hv1] at hedge
        exact (ih hm).tail ⟨_, hedge, by simp, by simp⟩
    intro u hu v hv
    obtain ⟨mu, hmu, rfl⟩ := List.mem_iff_getElem.mp ((hcyc'_verts_iff u).mpr hu)
    obtain ⟨mv, hmv, rfl⟩ := List.mem_iff_getElem.mp ((hcyc'_verts_iff v).mpr hv)
    exact (hR'_symm (hPref mu hmu)).trans (hPref mv hmv)

  
  have hskel_conn' : IsSimpleGraphConn (surf2Verts N tris') tris' := by
    have hne : (surf2Verts N tris').Nonempty :=
      ⟨b_prev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁_mem, hc₀_sub_f₁ (by simp [c₀])⟩⟩
    refine ⟨hne, ?_⟩
    let ρ_V : Fin N → Fin N := fun z => if z = b_cur then b_prev else z
    have hρ_id : ∀ w ∈ surf2Verts N tris', ρ_V w = w := by
      intro w hw
      have hne_cur : w ≠ b_cur := fun heq => hb_cur_not_mem (heq ▸ hw)
      simp [ρ_V, hne_cur]
    have hρ_f₀ : ∀ z ∈ f₀, ρ_V z ∈ c₀ := by
      intro z hz
      rw [hf₀_tri] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp [ρ_V, c₀]
      · rcases Finset.mem_insert.mp hz' with rfl | hz''
        · simp [ρ_V, c₀]
        · rcases Finset.mem_singleton.mp hz'' with rfl
          simp [ρ_V, hb_cn.symm, c₀]
    have hStep : ∀ {x y : Fin N},
        Relation.ReflTransGen (fun a b => ∃ f ∈ tris, a ∈ f ∧ b ∈ f) x y →
        Relation.ReflTransGen (fun a b => ∃ f ∈ tris', a ∈ f ∧ b ∈ f) (ρ_V x) (ρ_V y) := by
      intro x y hrel
      induction hrel with
      | refl => exact .refl
      | @tail mid dst _ hbc ih =>
        rcases hbc with ⟨f, hf, hb, hc⟩
        by_cases hff₀ : f = f₀
        · subst hff₀
          exact ih.tail ⟨f₁, hf₁_mem, hc₀_sub_f₁ (hρ_f₀ mid hb), hc₀_sub_f₁ (hρ_f₀ dst hc)⟩
        · have hf' : f ∈ tris' := (hDisk.2.1.mem_erase_iff).mpr ⟨hff₀, hf⟩
          have hb_V' : mid ∈ surf2Verts N tris' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf', hb⟩
          have hc_V' : dst ∈ surf2Verts N tris' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf', hc⟩
          rw [hρ_id mid hb_V'] at ih
          rw [hρ_id dst hc_V']
          exact ih.tail ⟨f, hf', hb, hc⟩
    intro u hu v hv
    have hu_V : u ∈ surf2Verts N tris := by rw [hVerts_eq] at hu; exact Finset.mem_of_mem_erase hu
    have hv_V : v ∈ surf2Verts N tris := by rw [hVerts_eq] at hv; exact Finset.mem_of_mem_erase hv
    have hRel := hStep (hDisk.2.2.2.2.2.1.2 u hu_V v hv_V)
    rwa [hρ_id u hu, hρ_id v hv] at hRel

  
  have hLeafTrim : ∀ (v : Fin N) (hv' : v ∈ surf2Verts N tris') (kv : Fin M)
      (u_nbr u_other : Fin N),
      v = cyc[kv.val]'kv.isLt →
      v ∈ f₀ →
      f₀ \ {v} = ({b_cur, u_nbr} : Finset (Fin N)) →
      b_cur ≠ u_nbr →
      ({cyc[(kv.val + M - 1) % M]'(Nat.mod_lt _ hM_pos),
        cyc[(kv.val + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) =
        ({b_cur, u_other} : Finset (Fin N)) →
      u_other ≠ u_nbr →
      ({v, u_nbr} : Finset (Fin N)) ⊆ f₁ →
      v ≠ u_nbr →
      v ∈ c₀ →
      (let lkEdges := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
       let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
       IsSimpleGraphConn lkVerts lkEdges ∧
       ((∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
         (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ lkVerts,
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
       ((¬ ∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
         ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) := by
    intro v hv' kv u_nbr u_other hv_cyc hv_f₀ hsv_eq hcur_ne_nbr hkv_adj hoth_ne_nbr hsub_f₁ hv_ne_nbr hv_c₀
    let Mv := tris.filter (fun f => decide (v ∈ f))
    let L := Mv.map (fun f => f \ {v})
    let VL := Finset.univ.filter (fun u => ∃ s ∈ L, u ∈ s)
    let L' := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let VL' := Finset.univ.filter (fun u => ∃ s ∈ L', u ∈ s)
    let sv := f₀ \ {v}
    change IsSimpleGraphConn VL' L' ∧
      ((∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        (VL'.filter (fun u => (L'.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ VL',
          (L'.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (L'.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        ∀ u ∈ VL', (L'.filter (fun s => decide (u ∈ s))).length = 2)
    have hv_tris : v ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hv_f₀⟩
    have hf₀_Mv : f₀ ∈ Mv := List.mem_filter.mpr ⟨hf₀, decide_eq_true hv_f₀⟩
    have hinj_Mv : ∀ x ∈ Mv, ∀ y ∈ Mv, x \ {v} = y \ {v} → x = y := by
      intro x hx y hy hxy
      have hvx : v ∈ x := of_decide_eq_true (List.mem_filter.mp hx).2
      have hvy : v ∈ y := of_decide_eq_true (List.mem_filter.mp hy).2
      calc x = insert v (x.erase v) := (Finset.insert_erase hvx).symm
        _ = insert v (x \ {v}) := by rw [Finset.sdiff_singleton_eq_erase]
        _ = insert v (y \ {v}) := by rw [hxy]
        _ = insert v (y.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
        _ = y := Finset.insert_erase hvy
    have hL_nodup : L.Nodup := hNodupMapInjOn Mv (fun f => f \ {v}) (hDisk.2.1.filter _) hinj_Mv
    have hL'_eq : L' = L.erase sv := by
      dsimp only [L', L, Mv, sv, tris']
      rw [hFilterErase tris f₀ (fun f => decide (v ∈ f))]
      exact hMapErase Mv f₀ (fun f => f \ {v}) hf₀_Mv hinj_Mv
    have hsv_L : sv ∈ L := List.mem_map.mpr ⟨f₀, hf₀_Mv, rfl⟩
    have hcur_not_VL' : b_cur ∉ VL' := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨s, hs, hcs⟩
      rcases List.mem_map.mp hs with ⟨f', hf'_filt, rfl⟩
      have hf' : f' ∈ tris' := (List.mem_filter.mp hf'_filt).1
      exact hb_cur_not_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf', (Finset.mem_sdiff.mp hcs).1⟩)
    have hnbr_VL' : u_nbr ∈ VL' := by
      have hv_f₁ : v ∈ f₁ := hsub_f₁ (by simp)
      have hnbr_f₁ : u_nbr ∈ f₁ := hsub_f₁ (by simp)
      have hf₁_sdiff_L' : f₁ \ {v} ∈ L' :=
        List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁_mem, decide_eq_true hv_f₁⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁ \ {v}, hf₁_sdiff_L', ?_⟩
      exact Finset.mem_sdiff.mpr ⟨hnbr_f₁, by simp [hv_ne_nbr.symm]⟩
    have hVL'_iff : ∀ u : Fin N, u ∈ VL' ↔ u ∈ VL ∧ u ≠ b_cur := by
      intro u
      constructor
      · intro hu'
        have hne : u ≠ b_cur := fun heq => hcur_not_VL' (heq ▸ hu')
        rcases (Finset.mem_filter.mp hu').2 with ⟨s, hs', hus⟩
        rw [hL'_eq] at hs'
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, List.mem_of_mem_erase hs', hus⟩, hne⟩
      · rintro ⟨hu, hu_ne⟩
        rcases (Finset.mem_filter.mp hu).2 with ⟨s, hs, hus⟩
        by_cases hssv : s = sv
        · have hus_sv : u ∈ ({b_cur, u_nbr} : Finset (Fin N)) := by
            rw [← hsv_eq]
            change u ∈ sv
            rwa [← hssv]
          rcases Finset.mem_insert.mp hus_sv with rfl | hun
          · exact absurd rfl hu_ne
          · exact (Finset.mem_singleton.mp hun) ▸ hnbr_VL'
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, ?_, hus⟩
          rw [hL'_eq]
          exact (hL_nodup.mem_erase_iff).mpr ⟨hssv, hs⟩
    have hDisk_v := hDisk.2.2.2.2.1 v hv_tris
    
    have hConn_VL' : IsSimpleGraphConn VL' L' := by
      refine ⟨⟨u_nbr, hnbr_VL'⟩, ?_⟩
      let ρ : Fin N → Fin N := fun z => if z = b_cur then u_nbr else z
      have hρ_id : ∀ w ∈ VL', ρ w = w := by
        intro w hw
        simp [ρ, (hVL'_iff w).mp hw |>.2]
      have hρ_sv : ∀ z ∈ sv, ρ z = u_nbr := by
        intro z hz
        have hz' : z ∈ ({b_cur, u_nbr} : Finset (Fin N)) := hsv_eq ▸ hz
        rcases Finset.mem_insert.mp hz' with rfl | hzn
        · simp [ρ]
        · rw [Finset.mem_singleton.mp hzn]
          simp [ρ]
      have hStep : ∀ {x y : Fin N},
          Relation.ReflTransGen (fun a b => ∃ s ∈ L, a ∈ s ∧ b ∈ s) x y →
          Relation.ReflTransGen (fun a b => ∃ s ∈ L', a ∈ s ∧ b ∈ s) (ρ x) (ρ y) := by
        intro x y hrel
        induction hrel with
        | refl => exact .refl
        | @tail mid dst _ hbc ih =>
          rcases hbc with ⟨s, hs, hb, hc⟩
          by_cases hssv : s = sv
          · subst hssv
            rw [hρ_sv mid hb] at ih
            rw [hρ_sv dst hc]
            exact ih
          · have hs' : s ∈ L' := by rw [hL'_eq]; exact (hL_nodup.mem_erase_iff).mpr ⟨hssv, hs⟩
            have hb_VL' : mid ∈ VL' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs', hb⟩
            have hc_VL' : dst ∈ VL' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs', hc⟩
            rw [hρ_id mid hb_VL'] at ih
            rw [hρ_id dst hc_VL']
            exact ih.tail ⟨s, hs', hb, hc⟩
      intro u hu w hw
      have hu_VL : u ∈ VL := ((hVL'_iff u).mp hu).1
      have hw_VL : w ∈ VL := ((hVL'_iff w).mp hw).1
      have hRel := hStep (hDisk_v.1.2 u hu_VL w hw_VL)
      rwa [hρ_id u hu, hρ_id w hw] at hRel
    
    have hv_bdry_tris : ∃ e ∈ surf2BdryEdges N tris, v ∈ e :=
      (hWalk.2.2.1 v).mp (hv_cyc ▸ List.getElem_mem kv.isLt)
    have hDeg_L_12 : ∀ u ∈ VL,
        (L.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (L.filter (fun s => decide (u ∈ s))).length = 2 :=
      (hDisk_v.2.1 hv_bdry_tris).2
    have hSpec_kv := hBdry.2.2 kv
    have hcur_ne_oth : b_cur ≠ u_other := by
      have hcard2 : ({b_cur, u_other} : Finset (Fin N)).card = 2 := by
        rw [← hkv_adj]
        exact Finset.card_pair hSpec_kv.1
      intro heq
      rw [heq] at hcard2
      simp at hcard2
    have hDeg1_VL : VL.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1) =
        ({b_cur, u_other} : Finset (Fin N)) := by
      have h2 := hSpec_kv.2
      rw [← hv_cyc] at h2
      exact h2.trans hkv_adj
    have hoth_in_deg1 : u_other ∈ VL.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1) := by
      rw [hDeg1_VL]; simp
    have hoth_VL : u_other ∈ VL := (Finset.mem_filter.mp hoth_in_deg1).1
    have hoth_VL' : u_other ∈ VL' := (hVL'_iff u_other).mpr ⟨hoth_VL, hcur_ne_oth.symm⟩
    have hnbr_VL : u_nbr ∈ VL := ((hVL'_iff u_nbr).mp hnbr_VL').1
    have hnbr_deg_L : (L.filter (fun s => decide (u_nbr ∈ s))).length = 2 := by
      rcases hDeg_L_12 u_nbr hnbr_VL with h1 | h2
      · exfalso
        have hmem : u_nbr ∈ VL.filter (fun u => (L.filter (fun s => decide (u ∈ s))).length = 1) :=
          Finset.mem_filter.mpr ⟨hnbr_VL, h1⟩
        rw [hDeg1_VL] at hmem
        rcases Finset.mem_insert.mp hmem with h1' | h2'
        · exact hcur_ne_nbr h1'.symm
        · exact hoth_ne_nbr (Finset.mem_singleton.mp h2').symm
      · exact h2
    have hnbr_deg_L' : (L'.filter (fun s => decide (u_nbr ∈ s))).length = 1 := by
      rw [hL'_eq, hFilterErase L sv (fun s => decide (u_nbr ∈ s))]
      have hsv_in : sv ∈ L.filter (fun s => decide (u_nbr ∈ s)) := by
        refine List.mem_filter.mpr ⟨hsv_L, decide_eq_true ?_⟩
        change u_nbr ∈ f₀ \ {v}
        rw [hsv_eq]; simp
      have hlen := List.length_erase_add_one hsv_in
      omega
    have hNonNbr_filter : ∀ u ∈ VL', u ≠ u_nbr →
        L'.filter (fun s => decide (u ∈ s)) = L.filter (fun s => decide (u ∈ s)) := by
      intro u hu' hu_ne_nbr
      have hu_ne_cur : u ≠ b_cur := ((hVL'_iff u).mp hu').2
      rw [hL'_eq, hFilterErase L sv (fun s => decide (u ∈ s))]
      refine List.erase_of_not_mem ?_
      intro hmem
      have hu_sv : u ∈ ({b_cur, u_nbr} : Finset (Fin N)) :=
        hsv_eq ▸ of_decide_eq_true (List.mem_filter.mp hmem).2
      rcases Finset.mem_insert.mp hu_sv with rfl | hun
      · exact hu_ne_cur rfl
      · exact hu_ne_nbr (Finset.mem_singleton.mp hun)
    have hDeg1_VL' : VL'.filter (fun u => (L'.filter (fun s => decide (u ∈ s))).length = 1) =
        ({u_other, u_nbr} : Finset (Fin N)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu', hlen1⟩
        by_cases hun : u = u_nbr
        · exact Or.inr hun
        · left
          rw [hNonNbr_filter u hu' hun] at hlen1
          have hu_VL : u ∈ VL := ((hVL'_iff u).mp hu').1
          have hu_ne_cur : u ≠ b_cur := ((hVL'_iff u).mp hu').2
          have hmem : u ∈ ({b_cur, u_other} : Finset (Fin N)) :=
            hDeg1_VL ▸ Finset.mem_filter.mpr ⟨hu_VL, hlen1⟩
          rcases Finset.mem_insert.mp hmem with rfl | huo
          · exact absurd rfl hu_ne_cur
          · exact Finset.mem_singleton.mp huo
      · rintro (rfl | rfl)
        · refine ⟨hoth_VL', ?_⟩
          rw [hNonNbr_filter u hoth_VL' hoth_ne_nbr]
          exact (Finset.mem_filter.mp hoth_in_deg1).2
        · exact ⟨hnbr_VL', hnbr_deg_L'⟩
    have hv_bdry_tris' : ∃ e ∈ surf2BdryEdges N tris', v ∈ e := ⟨c₀, hc₀_bdry_tris', hv_c₀⟩
    refine ⟨hConn_VL', ?_, fun hnot => absurd hv_bdry_tris' hnot⟩
    intro _
    refine ⟨?_, ?_⟩
    · rw [hDeg1_VL']
      exact Finset.card_pair hoth_ne_nbr
    · intro u hu'
      by_cases hun : u = u_nbr
      · subst hun; exact Or.inl hnbr_deg_L'
      · rw [hNonNbr_filter u hu' hun]
        exact hDeg_L_12 u ((hVL'_iff u).mp hu').1

  
  have hlinks' : ∀ v ∈ surf2Verts N tris',
      let lkEdges := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N tris', v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v hv'
    by_cases hvp : v = b_prev
    · subst hvp
      let ip2 : ℕ := (ip + M - 1) % M
      have hip2_lt : ip2 < M := Nat.mod_lt _ hM_pos
      have hip2_ne_inext : ip2 ≠ inext := by
        dsimp only [ip2, ip, inext]
        rcases hModPred i.val i.isLt with ⟨hi0, hp1⟩ | ⟨hipos, hp1⟩ <;>
          rcases hModSucc i.val i.isLt with ⟨hi1, hs1⟩ | ⟨hi1, hs1⟩
        · rw [hp1, hs1]
          rcases hModPred (M - 1) (by omega) with ⟨_, hp2⟩ | ⟨_, hp2⟩ <;> omega
        · omega
        · rw [hp1, hs1]
          rcases hModPred (i.val - 1) (by omega) with ⟨_, hp2⟩ | ⟨_, hp2⟩ <;> omega
        · rw [hp1, hs1]
          rcases hModPred (i.val - 1) (by omega) with ⟨_, hp2⟩ | ⟨_, hp2⟩ <;> omega
      have hoth_ne : cyc[ip2]'hip2_lt ≠ b_next := fun heq =>
        hip2_ne_inext ((hWalk.2.1.getElem_inj_iff).mp heq)
      have hf₀_sdiff_prev : f₀ \ {b_prev} = {b_cur, b_next} := by
        ext x
        rw [hf₀_tri]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hb_pc.symm⟩
          · exact ⟨Or.inr (Or.inr rfl), hb_pn.symm⟩
      have hadj_prev :
          ({cyc[(ip + M - 1) % M]'(Nat.mod_lt _ hM_pos),
            cyc[(ip + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) =
          {b_cur, cyc[ip2]'hip2_lt} := by
        have hcur_eq : cyc[(ip + 1) % M]'(Nat.mod_lt _ hM_pos) = b_cur :=
          hIdxCongr cyc ((ip + 1) % M) i.val (Nat.mod_lt _ hM_pos) i.isLt hip_succ
        rw [hcur_eq]
        exact Finset.pair_comm _ b_cur
      exact hLeafTrim b_prev hv' ⟨ip, hip_lt⟩ b_next (cyc[ip2]'hip2_lt)
        rfl (by rw [hf₀_tri]; simp) hf₀_sdiff_prev hb_cn hadj_prev hoth_ne hc₀_sub_f₁ hb_pn (by simp [c₀])
    · by_cases hvn : v = b_next
      · subst hvn
        let in2 : ℕ := (inext + 1) % M
        have hin2_lt : in2 < M := Nat.mod_lt _ hM_pos
        have hin2_ne_ip : in2 ≠ ip := by
          dsimp only [in2, ip, inext]
          rcases hModPred i.val i.isLt with ⟨hi0, hp1⟩ | ⟨hipos, hp1⟩ <;>
            rcases hModSucc i.val i.isLt with ⟨hi1, hs1⟩ | ⟨hi1, hs1⟩
          · rw [hp1, hs1]
            rcases hModSucc (i.val + 1) (by omega) with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> omega
          · omega
          · rw [hp1, hs1]
            rcases hModSucc (i.val + 1) (by omega) with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> omega
          · rw [hp1, hs1]
            rcases hModSucc 0 (by omega) with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;> omega
        have hoth_ne : cyc[in2]'hin2_lt ≠ b_prev := fun heq =>
          hin2_ne_ip ((hWalk.2.1.getElem_inj_iff).mp heq)
        have hf₀_sdiff_next : f₀ \ {b_next} = {b_cur, b_prev} := by
          ext x
          rw [hf₀_tri]
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact absurd rfl hne
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hb_cn⟩
            · exact ⟨Or.inl rfl, hb_pn⟩
        have hadj_next :
            ({cyc[(inext + M - 1) % M]'(Nat.mod_lt _ hM_pos),
              cyc[(inext + 1) % M]'(Nat.mod_lt _ hM_pos)} : Finset (Fin N)) =
            {b_cur, cyc[in2]'hin2_lt} := by
          have hcur_eq : cyc[(inext + M - 1) % M]'(Nat.mod_lt _ hM_pos) = b_cur :=
            hIdxCongr cyc ((inext + M - 1) % M) i.val (Nat.mod_lt _ hM_pos) i.isLt hinext_pred
          rw [hcur_eq]
        have hc₀_sub_f₁' : ({b_next, b_prev} : Finset (Fin N)) ⊆ f₁ := by
          rw [Finset.pair_comm]; exact hc₀_sub_f₁
        exact hLeafTrim b_next hv' ⟨inext, hinext_lt⟩ b_prev (cyc[in2]'hin2_lt)
          rfl (by rw [hf₀_tri]; simp) hf₀_sdiff_next hb_pc.symm hadj_next hoth_ne
          hc₀_sub_f₁' hb_pn.symm (by simp [c₀])
      · 
        have hv_ne_cur : v ≠ b_cur := fun heq => hb_cur_not_mem (heq ▸ hv')
        have hv_not_f₀ : v ∉ f₀ := by
          rw [hf₀_tri]
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hrest
          · exact hvp rfl
          · rcases Finset.mem_insert.mp hrest with rfl | hlast
            · exact hv_ne_cur rfl
            · exact hvn (Finset.mem_singleton.mp hlast)
        have hfilt_v : tris'.filter (fun f => decide (v ∈ f)) =
            tris.filter (fun f => decide (v ∈ f)) := by
          dsimp only [tris']
          rw [hFilterErase]
          refine List.erase_of_not_mem ?_
          intro hmem
          exact hv_not_f₀ (of_decide_eq_true (List.mem_filter.mp hmem).2)
        have hbdry_v_iff :
            (∃ e ∈ surf2BdryEdges N tris', v ∈ e) ↔ (∃ e ∈ surf2BdryEdges N tris, v ∈ e) := by
          constructor
          · rintro ⟨e, he', hve⟩
            rw [hbdry_edges_eq] at he'
            rcases Finset.mem_union.mp he' with he_er | he_c₀
            · exact ⟨e, (Finset.mem_erase.mp (Finset.mem_erase.mp he_er).2).2, hve⟩
            · exfalso
              rw [Finset.mem_singleton.mp he_c₀] at hve
              rcases Finset.mem_insert.mp hve with rfl | hlast
              · exact hvp rfl
              · exact hvn (Finset.mem_singleton.mp hlast)
          · rintro ⟨e, he, hve⟩
            have he_ne_prev : e ≠ e_prev := by
              rintro rfl
              rcases Finset.mem_insert.mp hve with rfl | hlast
              · exact hvp rfl
              · exact hv_ne_cur (Finset.mem_singleton.mp hlast)
            have he_ne_next : e ≠ e_next := by
              rintro rfl
              rcases Finset.mem_insert.mp hve with rfl | hlast
              · exact hv_ne_cur rfl
              · exact hvn (Finset.mem_singleton.mp hlast)
            refine ⟨e, ?_, hve⟩
            rw [hbdry_edges_eq]
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr
              ⟨he_ne_next, Finset.mem_erase.mpr ⟨he_ne_prev, he⟩⟩))
        have hv_tris : v ∈ surf2Verts N tris := by
          rw [hVerts_eq] at hv'; exact Finset.mem_of_mem_erase hv'
        have hDisk_v := hDisk.2.2.2.2.1 v hv_tris
        dsimp only
        rw [hfilt_v, hbdry_v_iff]
        exact hDisk_v

  have hDisk' : IsCombDisk2 N tris' :=
    ⟨htris'_ne, htris'_nodup, htris'_card3, htris'_edge_mult, hlinks',
     hskel_conn', hbdry_nonempty, hbdry_conn, htris'_euler⟩

  exact ⟨hM4, hf₀, hf₀_eq, hb_cur_not_mem, hchord_not_bdry, htris'_len,
         hDisk', hWalk', hcar_union, hcar_inter, hbdry_edges_eq⟩


theorem comb_disk2_shelling_dichotomy_and_peel : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      (tris.length = 1 →
        ∃ h3 : cyc.length = 3,
          tris = [({cyc[0]'(by omega), cyc[1]'(by omega), cyc[2]'(by omega)} : Finset (Fin N))]) ∧
      (2 ≤ tris.length →
        (∃ (i : Fin cyc.length) (f₀ : Finset (Fin N)) (w : Fin N),
          IsInteriorApexPeel N tris cyc i f₀ w) ∨
        (∃ (i₁ i₂ : Fin cyc.length) (f₁ f₂ : Finset (Fin N)),
          i₁ ≠ i₂ ∧ IsEarPeel N tris cyc i₁ f₁ ∧ IsEarPeel N tris cyc i₂ f₂)) :=
by
  intro N tris cyc hDisk hWalk
  refine ⟨?_, ?_⟩
  · intro hLen1
    obtain ⟨f₀, rfl⟩ := List.length_eq_one_iff.mp hLen1
    have hf₀_card : f₀.card = 3 := hDisk.2.2.1 f₀ (List.mem_singleton_self f₀)
    have hSub : cyc.toFinset ⊆ f₀ := by
      intro v hv
      have hv_mem : v ∈ cyc := List.mem_toFinset.mp hv
      obtain ⟨e, he_bdry, hv_e⟩ := (hWalk.2.2.1 v).mp hv_mem
      have he_edge : e ∈ surf2Edges N [f₀] := (Finset.mem_filter.mp he_bdry).1
      obtain ⟨_, f, hf_mem, he_sub⟩ := (Finset.mem_filter.mp he_edge).2
      have hf_eq : f = f₀ := List.mem_singleton.mp hf_mem
      rw [← hf_eq]
      exact he_sub hv_e
    have hCycCard : cyc.toFinset.card = cyc.length :=
      List.toFinset_card_of_nodup hWalk.2.1
    have hLenLe : cyc.length ≤ 3 := by
      have hle := Finset.card_le_card hSub
      omega
    have hLenGe : 3 ≤ cyc.length := hWalk.1
    have h3 : cyc.length = 3 := by omega
    have hEqFinset : cyc.toFinset = f₀ :=
      (Finset.subset_iff_eq_of_card_le (by omega)).mp hSub
    rcases cyc with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at h3
    · simp at h3
    · simp at h3
    · refine ⟨h3, ?_⟩
      congr 1
      rw [← hEqFinset]
      ext x
      simp
    · simp at h3
  · intro hLen2
    obtain ⟨hF2, hBdryGen⟩ := comb_disk2_f2_homology_and_bdry_spec N tris hDisk
    have hBdry : Surf2BdryCycleSpec N tris cyc := hBdryGen cyc hWalk
    rcases comb_disk2_chord_two_ears_or_apex_dichotomy N tris cyc hDisk hWalk hF2 hBdry hLen2 with
      ⟨i, f₀, w, hf₀, hw, hf₀_eq⟩ |
      ⟨hM4, i₁, i₂, f₁, f₂, hne, hf₁, hf₁_eq, hf₂, hf₂_eq⟩
    · exact Or.inl ⟨i, f₀, w,
        comb_disk2_interior_apex_peel_valid N tris cyc i f₀ w hDisk hWalk hBdry hLen2 hf₀ hw hf₀_eq⟩
    · exact Or.inr ⟨i₁, i₂, f₁, f₂, hne,
        comb_disk2_ear_peel_valid N tris cyc i₁ f₁ hDisk hWalk hBdry hLen2 hM4 hf₁ hf₁_eq,
        comb_disk2_ear_peel_valid N tris cyc i₂ f₂ hDisk hWalk hBdry hLen2 hM4 hf₂ hf₂_eq⟩


theorem weak_convex_ccw_midpoint_subdiv : ∀ (hWind : WindingEngineSpec) (Q : List (ℝ × ℝ)) (hWeak : IsWeakConvexCCW Q)
      (i : Fin Q.length),
      let q_i : ℝ × ℝ := Q[i.val]'i.isLt
      let q_next : ℝ × ℝ :=
        Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let m_i : ℝ × ℝ := (1 / 2 : ℝ) • q_i + (1 / 2 : ℝ) • q_next
      let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
      let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
      let U_Q : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ k : Fin Q.length,
        0 < det2D
          (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
            Q[k.val]'k.isLt)
          (p - Q[k.val]'k.isLt)}
      IsWeakConvexCCW Q' ∧
      Q'.length = Q.length + 1 ∧
      m_i ∉ Q ∧
      convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} = C ∧
      polyDirEdges Q' =
        (polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)] ++
          (polyDirEdges Q).drop (i.val + 1) ∧
      interior C = U_Q ∧
      (∀ x ∈ U_Q, wRay Q x = 1) ∧
      C ⊆ closure U_Q :=
by
  intro hWind Q hWeak i q_i q_next m_i Q' C U_Q
  rcases hWeak with ⟨hSimp, hHalfLe, hHullChar, ⟨p_int, hp_int_pos, hp_int_w⟩⟩
  rcases hSimp with ⟨hM3, hNe, hAdj, hDisj⟩
  have hi_lt : i.val < Q.length := i.isLt
  have hM_pos : 0 < Q.length := by omega
  have hIdxCongr : ∀ {α : Type} (L : List α) (k₁ k₂ : ℕ)
      (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
      k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by
    rintro α L k₁ _ h₁ _ rfl
    rfl
  have hSuccMod : ∀ (a N : ℕ), a < N →
      (a + 1) % N = if a + 1 < N then a + 1 else 0 := by
    intro a N ha
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hEq : a + 1 = N := by omega
      rw [hEq, Nat.mod_self]

  
  
  
  have hLen : Q'.length = Q.length + 1 := by
    dsimp only [Q']
    rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
      List.length_singleton, List.length_drop]
    omega

  have hGetQ'_le : ∀ (k : ℕ) (hk : k < Q'.length) (hle : k ≤ i.val),
      Q'[k]'hk = Q[k]'(by omega) := by
    intro k hk hle
    dsimp only [Q']
    have hlen1 : (Q.take (i.val + 1)).length = i.val + 1 := List.length_take_of_le (by omega)
    have hlen2 : (Q.take (i.val + 1) ++ [m_i]).length = i.val + 2 := by simp [hlen1]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take]

  have hGetQ'_mid : ∀ (k : ℕ) (hk : k < Q'.length) (hEq : k = i.val + 1),
      Q'[k]'hk = m_i := by
    intro k hk hEq
    dsimp only [Q']
    have hlen1 : (Q.take (i.val + 1)).length = i.val + 1 := List.length_take_of_le (by omega)
    have hlen2 : (Q.take (i.val + 1) ++ [m_i]).length = i.val + 2 := by simp [hlen1]
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    have hzero : k - (Q.take (i.val + 1)).length = 0 := by omega
    have h0 : ([m_i])[k - (Q.take (i.val + 1)).length]'(by simp; omega) = ([m_i])[0]'(by simp) :=
      hIdxCongr [m_i] _ 0 _ _ hzero
    rw [h0]
    rfl

  have hGetQ'_ge : ∀ (k : ℕ) (hk : k < Q'.length) (hge : i.val + 2 ≤ k),
      Q'[k]'hk = Q[k - 1]'(by omega) := by
    intro k hk hge
    dsimp only [Q']
    have hlen1 : (Q.take (i.val + 1)).length = i.val + 1 := List.length_take_of_le (by omega)
    have hlen2 : (Q.take (i.val + 1) ++ [m_i]).length = i.val + 2 := by simp [hlen1]
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    exact hIdxCongr Q _ _ _ _ (by omega)

  let edgePair : ∀ (L : List (ℝ × ℝ)) (k : ℕ), k < L.length → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun L k hk => (L[k]'hk, L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))

  have hEdgeQ'_lt : ∀ (k : ℕ) (hk : k < Q'.length) (hr : k < Q.length), k < i.val →
      edgePair Q' k hk = edgePair Q k hr := by
    intro k hk hr hlt
    dsimp only [edgePair]
    have h1 : Q'[k]'hk = Q[k]'hr := hGetQ'_le k hk (by omega)
    have hmod1 : (k + 1) % Q'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (k + 1) % Q.length = k + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) =
        Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) := by
      rw [hIdxCongr Q' ((k + 1) % Q'.length) (k + 1) _ (by omega) hmod1,
        hGetQ'_le (k + 1) (by omega) (by omega)]
      exact hIdxCongr Q (k + 1) ((k + 1) % Q.length) _ _ hmod2.symm
    exact Prod.ext h1 h2

  have hEdgeQ'_i : ∀ (k : ℕ) (hk : k < Q'.length), k = i.val →
      edgePair Q' k hk = (q_i, m_i) := by
    intro k hk hEq
    dsimp only [edgePair]
    have h1 : Q'[k]'hk = q_i := by
      rw [hGetQ'_le k hk (by omega)]
      exact hIdxCongr Q k i.val _ _ hEq
    have hmod : (k + 1) % Q'.length = i.val + 1 := by
      rw [hEq]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = m_i :=
      hGetQ'_mid _ _ hmod
    exact Prod.ext h1 h2

  have hEdgeQ'_i1 : ∀ (k : ℕ) (hk : k < Q'.length), k = i.val + 1 →
      edgePair Q' k hk = (m_i, q_next) := by
    intro k hk hEq
    dsimp only [edgePair]
    have h1 : Q'[k]'hk = m_i := hGetQ'_mid k hk hEq
    have h2 : Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) = q_next := by
      by_cases hwrap : i.val + 1 < Q.length
      · have hmod1 : (k + 1) % Q'.length = i.val + 2 := by
          rw [hEq]
          exact Nat.mod_eq_of_lt (by omega)
        have hmod2 : (i.val + 1) % Q.length = i.val + 1 := Nat.mod_eq_of_lt hwrap
        rw [hIdxCongr Q' ((k + 1) % Q'.length) (i.val + 2) _ (by omega) hmod1,
          hGetQ'_ge (i.val + 2) (by omega) (by omega)]
        exact hIdxCongr Q _ _ _ _ (by omega)
      · have hi_last : i.val + 1 = Q.length := by omega
        have hmod1 : (k + 1) % Q'.length = 0 := by
          have hk1 : k + 1 = Q'.length := by omega
          rw [hk1, Nat.mod_self]
        have hmod2 : (i.val + 1) % Q.length = 0 := by rw [hi_last, Nat.mod_self]
        rw [hIdxCongr Q' ((k + 1) % Q'.length) 0 _ (by omega) hmod1,
          hGetQ'_le 0 (by omega) (by omega)]
        exact hIdxCongr Q 0 ((i.val + 1) % Q.length) _ _ hmod2.symm
    exact Prod.ext h1 h2

  have hEdgeQ'_ge : ∀ (k : ℕ) (hk : k < Q'.length) (hr : k - 1 < Q.length), i.val + 2 ≤ k →
      edgePair Q' k hk = edgePair Q (k - 1) hr := by
    intro k hk hr hge
    dsimp only [edgePair]
    have h1 : Q'[k]'hk = Q[k - 1]'hr := hGetQ'_ge k hk hge
    have h2 : Q'[(k + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) =
        Q[(k - 1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) := by
      by_cases hend : k < Q.length
      · have hmod1 : (k + 1) % Q'.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (k - 1 + 1) % Q.length = k := by
          rw [show k - 1 + 1 = k by omega]
          exact Nat.mod_eq_of_lt hend
        rw [hIdxCongr Q' ((k + 1) % Q'.length) (k + 1) _ (by omega) hmod1,
          hGetQ'_ge (k + 1) (by omega) (by omega)]
        exact hIdxCongr Q _ _ _ _ (by omega)
      · have hk_last : k = Q.length := by omega
        have hmod1 : (k + 1) % Q'.length = 0 := by
          rw [show k + 1 = Q'.length by omega, Nat.mod_self]
        have hmod2 : (k - 1 + 1) % Q.length = 0 := by
          rw [show k - 1 + 1 = Q.length by omega, Nat.mod_self]
        rw [hIdxCongr Q' ((k + 1) % Q'.length) 0 _ (by omega) hmod1,
          hGetQ'_le 0 (by omega) (by omega)]
        exact hIdxCongr Q 0 ((k - 1 + 1) % Q.length) _ _ hmod2.symm
    exact Prod.ext h1 h2

  have hDirEdgeLen : ∀ L : List (ℝ × ℝ), (polyDirEdges L).length = L.length := by
    intro L
    simp [polyDirEdges]

  have hDirEdgeGet : ∀ (L : List (ℝ × ℝ)) (r : ℕ) (hr : r < L.length)
      (hrE : r < (polyDirEdges L).length),
      (polyDirEdges L)[r]'hrE = edgePair L r hr := by
    intro L r hr hrE
    unfold polyDirEdges at hrE ⊢
    dsimp only [edgePair]
    rw [List.getElem_map]
    have hval : ((List.finRange L.length)[r]'(by simpa using hr)).val = r := by
      simp [List.getElem_finRange]
    exact Prod.ext (hIdxCongr L _ _ _ _ hval)
      (hIdxCongr L _ _ _ _ (congrArg (fun x => (x + 1) % L.length) hval))

  have hDirEdges : polyDirEdges Q' =
      (polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)] ++
        (polyDirEdges Q).drop (i.val + 1) := by
    have hE_len : (polyDirEdges Q).length = Q.length := hDirEdgeLen Q
    have hTakeLen : ((polyDirEdges Q).take i.val).length = i.val :=
      List.length_take_of_le (by omega)
    have hMidLen : ((polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)]).length =
        i.val + 2 := by simp [hTakeLen]
    have hRhsLen : ((polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)] ++
        (polyDirEdges Q).drop (i.val + 1)).length = Q.length + 1 := by
      rw [List.length_append, hMidLen, List.length_drop, hE_len]
      omega
    refine List.ext_getElem ?_ ?_
    · rw [hDirEdgeLen Q', hLen, hRhsLen]
    · intro k hkL hkR
      have hkQ' : k < Q'.length := by rwa [hDirEdgeLen Q'] at hkL
      rw [hDirEdgeGet Q' k hkQ' hkL]
      by_cases hk_lt : k < i.val
      · rw [hEdgeQ'_lt k hkQ' (by omega) hk_lt]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take]
        exact (hDirEdgeGet Q k (by omega) (by omega)).symm
      · by_cases hk_eq0 : k = i.val
        · rw [hEdgeQ'_i k hkQ' hk_eq0]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hidx0 : k - ((polyDirEdges Q).take i.val).length = 0 := by omega
          rw [hIdxCongr [(q_i, m_i), (m_i, q_next)] (k - ((polyDirEdges Q).take i.val).length) 0 _ (by simp) hidx0]
          rfl
        · by_cases hk_eq1 : k = i.val + 1
          · rw [hEdgeQ'_i1 k hkQ' hk_eq1]
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hidx1 : k - ((polyDirEdges Q).take i.val).length = 1 := by omega
            rw [hIdxCongr [(q_i, m_i), (m_i, q_next)] (k - ((polyDirEdges Q).take i.val).length) 1 _ (by simp) hidx1]
            rfl
          · have hk_ge : i.val + 2 ≤ k := by omega
            rw [hEdgeQ'_ge k hkQ' (by omega) hk_ge]
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            have hidx : i.val + 1 + (k - ((polyDirEdges Q).take i.val ++
                [(q_i, m_i), (m_i, q_next)]).length) = k - 1 := by omega
            rw [hIdxCongr (polyDirEdges Q) (i.val + 1 + (k - ((polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)]).length)) (k - 1) _ (by omega) hidx]
            exact (hDirEdgeGet Q (k - 1) (by omega) (by omega)).symm

  
  
  
  have hqi_ne_qnext : q_i ≠ q_next := hNe i

  have hLineInj : ∀ s t : ℝ,
      (1 - s) • q_i + s • q_next = (1 - t) • q_i + t • q_next → s = t := by
    intro s t hEq
    have hf : (1 - s) * q_i.1 + s * q_next.1 = (1 - t) * q_i.1 + t * q_next.1 := by
      simpa using congrArg Prod.fst hEq
    have hs_snd : (1 - s) * q_i.2 + s * q_next.2 = (1 - t) * q_i.2 + t * q_next.2 := by
      simpa using congrArg Prod.snd hEq
    have h1 : (s - t) * (q_next.1 - q_i.1) = 0 := by
      calc (s - t) * (q_next.1 - q_i.1)
          = ((1 - s) * q_i.1 + s * q_next.1) - ((1 - t) * q_i.1 + t * q_next.1) := by ring
        _ = 0 := sub_eq_zero.mpr hf
    have h2 : (s - t) * (q_next.2 - q_i.2) = 0 := by
      calc (s - t) * (q_next.2 - q_i.2)
          = ((1 - s) * q_i.2 + s * q_next.2) - ((1 - t) * q_i.2 + t * q_next.2) := by ring
        _ = 0 := sub_eq_zero.mpr hs_snd
    by_contra hst
    have hsub_ne : s - t ≠ 0 := sub_ne_zero.mpr hst
    have hd1 : q_next.1 - q_i.1 = 0 := (mul_eq_zero.mp h1).resolve_left hsub_ne
    have hd2 : q_next.2 - q_i.2 = 0 := (mul_eq_zero.mp h2).resolve_left hsub_ne
    apply hqi_ne_qnext
    ext <;> linarith

  have hParam0 : q_i = (1 - (0 : ℝ)) • q_i + (0 : ℝ) • q_next := by ext <;> simp
  have hParam1 : q_next = (1 - (1 : ℝ)) • q_i + (1 : ℝ) • q_next := by ext <;> simp
  have hParamMid : m_i = (1 - (1 / 2 : ℝ)) • q_i + (1 / 2 : ℝ) • q_next := by
    dsimp only [m_i]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hParamLeft : ∀ α : ℝ,
      (1 - α) • q_i + α • m_i = (1 - α / 2) • q_i + (α / 2) • q_next := by
    intro α
    dsimp only [m_i]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hParamRight : ∀ β : ℝ,
      (1 - β) • m_i + β • q_next = (1 - (1 + β) / 2) • q_i + ((1 + β) / 2) • q_next := by
    intro β
    dsimp only [m_i]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hqi_ne_mi : q_i ≠ m_i := by
    intro hEq
    have h012 : (0 : ℝ) = 1 / 2 := hLineInj 0 (1 / 2) (by rw [← hParam0, ← hParamMid, hEq])
    norm_num at h012

  have hmi_ne_qnext : m_i ≠ q_next := by
    intro hEq
    have h121 : (1 / 2 : ℝ) = 1 := hLineInj (1 / 2) 1 (by rw [← hParamMid, ← hParam1, hEq])
    norm_num at h121

  have hmi_mem_seg : m_i ∈ segment ℝ q_i q_next := by
    rw [segment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hParamMid.symm⟩

  have hSegSubLeft : segment ℝ q_i m_i ⊆ segment ℝ q_i q_next := by
    rw [segment_eq_image, segment_eq_image]
    rintro x ⟨α, ⟨hα0, hα1⟩, rfl⟩
    exact ⟨α / 2, ⟨by linarith, by linarith⟩, (hParamLeft α).symm⟩

  have hSegSubRight : segment ℝ m_i q_next ⊆ segment ℝ q_i q_next := by
    rw [segment_eq_image, segment_eq_image]
    rintro x ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    exact ⟨(1 + β) / 2, ⟨by linarith, by linarith⟩, (hParamRight β).symm⟩

  have hSegInterMid : segment ℝ q_i m_i ∩ segment ℝ m_i q_next ⊆ {m_i} := by
    rintro x ⟨hxL, hxR⟩
    rw [segment_eq_image] at hxL hxR
    rcases hxL with ⟨α, ⟨_, hα1⟩, rfl⟩
    rcases hxR with ⟨β, ⟨hβ0, _⟩, hEq⟩
    dsimp only at hEq ⊢
    have hEq' : (1 - (1 + β) / 2) • q_i + ((1 + β) / 2) • q_next =
        (1 - α / 2) • q_i + (α / 2) • q_next := by
      rw [← hParamRight β, hEq, hParamLeft α]
    have hpar : (1 + β) / 2 = α / 2 := hLineInj _ _ hEq'
    have hα_eq : α = 1 := by linarith
    rw [Set.mem_singleton_iff, hα_eq]
    simp

  have hqnext_not_left : q_next ∉ segment ℝ q_i m_i := by
    rw [segment_eq_image]
    rintro ⟨α, ⟨_, hα1⟩, hEq⟩
    dsimp only at hEq
    have hEq' : (1 - α / 2) • q_i + (α / 2) • q_next = (1 - (1 : ℝ)) • q_i + (1 : ℝ) • q_next := by
      rw [← hParamLeft α, hEq, ← hParam1]
    have hpar : α / 2 = 1 := hLineInj _ _ hEq'
    linarith

  have hqi_not_right : q_i ∉ segment ℝ m_i q_next := by
    rw [segment_eq_image]
    rintro ⟨β, ⟨hβ0, _⟩, hEq⟩
    dsimp only at hEq
    have hEq' : (1 - (1 + β) / 2) • q_i + ((1 + β) / 2) • q_next =
        (1 - (0 : ℝ)) • q_i + (0 : ℝ) • q_next := by
      rw [← hParamRight β, hEq, ← hParam0]
    have hpar : (1 + β) / 2 = 0 := hLineInj _ _ hEq'
    linarith

  let segPair : ((ℝ × ℝ) × (ℝ × ℝ)) → Set (ℝ × ℝ) := fun e => segment ℝ e.1 e.2

  have hAdjQ : ∀ (r s : ℕ) (hr : r < Q.length) (hs : s < Q.length),
      (r + 1) % Q.length = s →
      segPair (edgePair Q r hr) ∩ segPair (edgePair Q s hs) ⊆ {(edgePair Q r hr).2} := by
    rintro r _ hr hs rfl
    dsimp only [segPair, edgePair]
    have hmod2 : ((r + 1) % Q.length + 1) % Q.length = (r + 2) % Q.length := by
      rw [Nat.mod_add_mod]
    rw [hIdxCongr Q _ ((r + 2) % Q.length) _ (Nat.mod_lt _ hM_pos) hmod2]
    exact hAdj ⟨r, hr⟩

  have hNotMem : m_i ∉ Q := by
    intro hMem
    rw [List.mem_iff_getElem] at hMem
    rcases hMem with ⟨r, hr, hQr⟩
    have hr_ne_i : r ≠ i.val := by
      intro hEq
      have : q_i = m_i := by
        rw [← hQr]
        exact hIdxCongr Q i.val r _ _ hEq.symm
      exact hqi_ne_mi this
    have hr_ne_next : (i.val + 1) % Q.length ≠ r := by
      intro hEq
      have : m_i = q_next := by
        rw [← hQr]
        exact hIdxCongr Q r ((i.val + 1) % Q.length) _ _ hEq.symm
      exact hmi_ne_qnext this
    have hm_in_r : m_i ∈ segPair (edgePair Q r hr) := by
      dsimp only [segPair, edgePair]
      rw [← hQr]
      exact left_mem_segment ℝ _ _
    have hm_in_i : m_i ∈ segPair (edgePair Q i.val hi_lt) := hmi_mem_seg
    by_cases hadj : (r + 1) % Q.length = i.val
    · have hm_eq : m_i ∈ {(edgePair Q r hr).2} :=
        hAdjQ r i.val hr hi_lt hadj ⟨hm_in_r, hm_in_i⟩
      rw [Set.mem_singleton_iff] at hm_eq
      dsimp only [edgePair] at hm_eq
      have hq_eq : Q[(r + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = q_i :=
        hIdxCongr Q _ i.val _ _ hadj
      rw [hq_eq] at hm_eq
      exact hqi_ne_mi hm_eq.symm
    · have hdisj := hDisj i ⟨r, hr⟩ hr_ne_i.symm hr_ne_next hadj
      exact Set.disjoint_left.mp hdisj hm_in_i hm_in_r

  let origIdx : ℕ → ℕ := fun k => if k < i.val then k else k - 1

  have hOrigLt : ∀ k : ℕ, k < Q'.length → k ≠ i.val → k ≠ i.val + 1 →
      origIdx k < Q.length ∧ origIdx k ≠ i.val := by
    intro k hk hne0 hne1
    dsimp only [origIdx]
    split_ifs <;> omega

  have hOrigEdge : ∀ (k : ℕ) (hk : k < Q'.length) (hr : origIdx k < Q.length),
      k ≠ i.val → k ≠ i.val + 1 →
      edgePair Q' k hk = edgePair Q (origIdx k) hr := by
    intro k hk hr hne0 hne1
    by_cases hlt : k < i.val
    · have ho : origIdx k = k := by simp [origIdx, hlt]
      rw [hEdgeQ'_lt k hk (by omega) hlt]
      exact Prod.ext (hIdxCongr Q _ _ _ _ ho.symm)
        (hIdxCongr Q _ _ _ _ (congrArg (fun x => (x + 1) % Q.length) ho.symm))
    · have hge : i.val + 2 ≤ k := by omega
      have ho : origIdx k = k - 1 := by simp [origIdx, hlt]
      rw [hEdgeQ'_ge k hk (by omega) hge]
      exact Prod.ext (hIdxCongr Q _ _ _ _ ho.symm)
        (hIdxCongr Q _ _ _ _ (congrArg (fun x => (x + 1) % Q.length) ho.symm))

  have hOrigInj : ∀ k l : ℕ,
      k < Q'.length → k ≠ i.val → k ≠ i.val + 1 →
      l < Q'.length → l ≠ i.val → l ≠ i.val + 1 →
      (origIdx k = origIdx l ↔ k = l) := by
    intro k l hk hk0 hk1 hl hl0 hl1
    dsimp only [origIdx]
    split_ifs <;> omega

  have hOrigAdj : ∀ k l : ℕ,
      k < Q'.length → k ≠ i.val → k ≠ i.val + 1 →
      l < Q'.length → l ≠ i.val → l ≠ i.val + 1 →
      ((k + 1) % Q'.length = l ↔ (origIdx k + 1) % Q.length = origIdx l) := by
    intro k l hk hk0 hk1 hl hl0 hl1
    have hr : origIdx k < Q.length := (hOrigLt k hk hk0 hk1).1
    rw [hSuccMod k Q'.length hk, hSuccMod (origIdx k) Q.length hr]
    dsimp only [origIdx] at *
    split_ifs <;> omega

  have hOrigToI : ∀ k : ℕ,
      k < Q'.length → k ≠ i.val → k ≠ i.val + 1 →
      ((k + 1) % Q'.length = i.val ↔ (origIdx k + 1) % Q.length = i.val) := by
    intro k hk hk0 hk1
    have hr : origIdx k < Q.length := (hOrigLt k hk hk0 hk1).1
    rw [hSuccMod k Q'.length hk, hSuccMod (origIdx k) Q.length hr]
    dsimp only [origIdx] at *
    split_ifs <;> omega

  have hSuccEqI1 : ∀ k : ℕ, k < Q'.length →
      ((k + 1) % Q'.length = i.val + 1 ↔ k = i.val) := by
    intro k hk
    constructor
    · intro hmod
      by_cases hlt : k + 1 < Q'.length
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        omega
      · have hk_eq : k + 1 = Q'.length := by omega
        rw [hk_eq, Nat.mod_self] at hmod
        omega
    · rintro rfl
      exact Nat.mod_eq_of_lt (by omega)

  have hAfterI1 : ((i.val + 2) % Q'.length) ≠ i.val ∧
      ((i.val + 2) % Q'.length) ≠ i.val + 1 ∧
      origIdx ((i.val + 2) % Q'.length) = (i.val + 1) % Q.length := by
    have hEq2 : (i.val + 2) % Q'.length = ((i.val + 1) + 1) % Q'.length := rfl
    rw [hEq2, hSuccMod (i.val + 1) Q'.length (by omega), hSuccMod i.val Q.length hi_lt]
    dsimp only [origIdx]
    split_ifs <;> omega

  have hOrigFromI1 : ∀ l : ℕ, l < Q'.length → l ≠ i.val → l ≠ i.val + 1 →
      (l = (i.val + 2) % Q'.length ↔ origIdx l = (i.val + 1) % Q.length) := by
    intro l hl hl0 hl1
    have hEq2 : (i.val + 2) % Q'.length = ((i.val + 1) + 1) % Q'.length := rfl
    rw [hEq2, hSuccMod (i.val + 1) Q'.length (by omega), hSuccMod i.val Q.length hi_lt]
    dsimp only [origIdx]
    split_ifs <;> omega

  have hSimp' : IsSimplePoly2D Q' := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · 
      intro k
      change (edgePair Q' k.val k.isLt).1 ≠ (edgePair Q' k.val k.isLt).2
      by_cases hk0 : k.val = i.val
      · rw [hEdgeQ'_i k.val k.isLt hk0]
        exact hqi_ne_mi
      · by_cases hk1 : k.val = i.val + 1
        · rw [hEdgeQ'_i1 k.val k.isLt hk1]
          exact hmi_ne_qnext
        · have hr : origIdx k.val < Q.length := (hOrigLt k.val k.isLt hk0 hk1).1
          rw [hOrigEdge k.val k.isLt hr hk0 hk1]
          exact hNe ⟨origIdx k.val, hr⟩
    · 
      intro k
      let l : ℕ := (k.val + 1) % Q'.length
      have hl : l < Q'.length := Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      have hmod2 : (l + 1) % Q'.length = (k.val + 2) % Q'.length := by
        dsimp only [l]
        rw [Nat.mod_add_mod]
      have hSegEq :
          segment ℝ (Q'[l]'hl)
              (Q'[(k.val + 2) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
            segPair (edgePair Q' l hl) := by
        dsimp only [segPair, edgePair]
        rw [hIdxCongr Q' _ _ _ _ hmod2]
      change segPair (edgePair Q' k.val k.isLt) ∩
          segment ℝ (Q'[l]'hl)
            (Q'[(k.val + 2) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ⊆
        {(edgePair Q' k.val k.isLt).2}
      rw [hSegEq]
      by_cases hk0 : k.val = i.val
      · have hl_eq : l = i.val + 1 := (hSuccEqI1 k.val k.isLt).mpr hk0
        rw [hEdgeQ'_i k.val k.isLt hk0, hEdgeQ'_i1 l hl hl_eq]
        exact hSegInterMid
      · by_cases hk1 : k.val = i.val + 1
        · have hl_def : l = (i.val + 2) % Q'.length := by
            dsimp only [l]
            rw [hk1]
          have hl0 : l ≠ i.val := hl_def ▸ hAfterI1.1
          have hl1 : l ≠ i.val + 1 := hl_def ▸ hAfterI1.2.1
          have hs_eq : origIdx l = (i.val + 1) % Q.length := hl_def ▸ hAfterI1.2.2
          have hs : origIdx l < Q.length := (hOrigLt l hl hl0 hl1).1
          rw [hEdgeQ'_i1 k.val k.isLt hk1, hOrigEdge l hl hs hl0 hl1]
          intro x hx
          have hx' : x ∈ segPair (edgePair Q i.val hi_lt) ∩ segPair (edgePair Q (origIdx l) hs) :=
            ⟨hSegSubRight hx.1, hx.2⟩
          exact hAdjQ i.val (origIdx l) hi_lt hs hs_eq.symm hx'
        · have hr : origIdx k.val < Q.length := (hOrigLt k.val k.isLt hk0 hk1).1
          rw [hOrigEdge k.val k.isLt hr hk0 hk1]
          by_cases hl0 : l = i.val
          · have hr_adj : (origIdx k.val + 1) % Q.length = i.val :=
              (hOrigToI k.val k.isLt hk0 hk1).mp hl0
            rw [hEdgeQ'_i l hl hl0]
            intro x hx
            have hx' : x ∈ segPair (edgePair Q (origIdx k.val) hr) ∩
                segPair (edgePair Q i.val hi_lt) :=
              ⟨hx.1, hSegSubLeft hx.2⟩
            exact hAdjQ (origIdx k.val) i.val hr hi_lt hr_adj hx'
          · have hl1 : l ≠ i.val + 1 := fun h => hk0 ((hSuccEqI1 k.val k.isLt).mp h)
            have hs : origIdx l < Q.length := (hOrigLt l hl hl0 hl1).1
            have hrs_adj : (origIdx k.val + 1) % Q.length = origIdx l :=
              (hOrigAdj k.val l k.isLt hk0 hk1 hl hl0 hl1).mp rfl
            rw [hOrigEdge l hl hs hl0 hl1]
            exact hAdjQ (origIdx k.val) (origIdx l) hr hs hrs_adj
    · 
      have hDisjOneSide : ∀ (k l : Fin Q'.length),
          k.val ≠ l.val →
          (k.val + 1) % Q'.length ≠ l.val →
          (l.val + 1) % Q'.length ≠ k.val →
          l.val ≠ i.val →
          l.val ≠ i.val + 1 →
          Disjoint (segPair (edgePair Q' k.val k.isLt)) (segPair (edgePair Q' l.val l.isLt)) := by
        intro k l hkl hk_nl hl_nk hl0 hl1
        have hs_pair := hOrigLt l.val l.isLt hl0 hl1
        have hs : origIdx l.val < Q.length := hs_pair.1
        have hs_ne_i : origIdx l.val ≠ i.val := hs_pair.2
        rw [hOrigEdge l.val l.isLt hs hl0 hl1]
        by_cases hk0 : k.val = i.val
        · rw [hEdgeQ'_i k.val k.isLt hk0]
          have hs_not_prev : (origIdx l.val + 1) % Q.length ≠ i.val := by
            intro hprev
            have : (l.val + 1) % Q'.length = i.val :=
              (hOrigToI l.val l.isLt hl0 hl1).mpr hprev
            exact hl_nk (this.trans hk0.symm)
          by_cases hs_next : (i.val + 1) % Q.length = origIdx l.val
          · rw [Set.disjoint_left]
            intro x hxL hxR
            have hx_eq : x ∈ {(edgePair Q i.val hi_lt).2} :=
              hAdjQ i.val (origIdx l.val) hi_lt hs hs_next ⟨hSegSubLeft hxL, hxR⟩
            rw [Set.mem_singleton_iff] at hx_eq
            change x = q_next at hx_eq
            rw [hx_eq] at hxL
            exact hqnext_not_left hxL
          · exact (hDisj i ⟨origIdx l.val, hs⟩ hs_ne_i.symm hs_next hs_not_prev).mono_left
              hSegSubLeft
        · by_cases hk1 : k.val = i.val + 1
          · rw [hEdgeQ'_i1 k.val k.isLt hk1]
            have hs_not_next : (i.val + 1) % Q.length ≠ origIdx l.val := by
              intro hnext
              have hl_after : l.val = (i.val + 2) % Q'.length :=
                (hOrigFromI1 l.val l.isLt hl0 hl1).mpr hnext.symm
              have hk_mod : (k.val + 1) % Q'.length = (i.val + 2) % Q'.length := by rw [hk1]
              exact hk_nl (hk_mod.trans hl_after.symm)
            by_cases hs_prev : (origIdx l.val + 1) % Q.length = i.val
            · rw [Set.disjoint_left]
              intro x hxL hxR
              have hx_eq : x ∈ {(edgePair Q (origIdx l.val) hs).2} :=
                hAdjQ (origIdx l.val) i.val hs hi_lt hs_prev ⟨hxR, hSegSubRight hxL⟩
              rw [Set.mem_singleton_iff] at hx_eq
              have hEndEq : (edgePair Q (origIdx l.val) hs).2 = q_i :=
                hIdxCongr Q _ i.val _ _ hs_prev
              rw [hEndEq] at hx_eq
              rw [hx_eq] at hxL
              exact hqi_not_right hxL
            · exact (hDisj i ⟨origIdx l.val, hs⟩ hs_ne_i.symm hs_not_next hs_prev).mono_left
                hSegSubRight
          · have hr : origIdx k.val < Q.length := (hOrigLt k.val k.isLt hk0 hk1).1
            rw [hOrigEdge k.val k.isLt hr hk0 hk1]
            have hrs_ne : origIdx k.val ≠ origIdx l.val :=
              fun h => hkl ((hOrigInj k.val l.val k.isLt hk0 hk1 l.isLt hl0 hl1).mp h)
            have hrs_nadj : (origIdx k.val + 1) % Q.length ≠ origIdx l.val :=
              fun h => hk_nl ((hOrigAdj k.val l.val k.isLt hk0 hk1 l.isLt hl0 hl1).mpr h)
            have hsr_nadj : (origIdx l.val + 1) % Q.length ≠ origIdx k.val :=
              fun h => hl_nk ((hOrigAdj l.val k.val l.isLt hl0 hl1 k.isLt hk0 hk1).mpr h)
            exact hDisj ⟨origIdx k.val, hr⟩ ⟨origIdx l.val, hs⟩ hrs_ne hrs_nadj hsr_nadj
      intro k l hkl hk_nl hl_nk
      change Disjoint (segPair (edgePair Q' k.val k.isLt)) (segPair (edgePair Q' l.val l.isLt))
      by_cases hl_out : l.val ≠ i.val ∧ l.val ≠ i.val + 1
      · exact hDisjOneSide k l hkl hk_nl hl_nk hl_out.1 hl_out.2
      · have hk_out : k.val ≠ i.val ∧ k.val ≠ i.val + 1 := by
          have hi_mod : (i.val + 1) % Q'.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          constructor
          · intro hk0
            apply hl_out
            refine ⟨fun hl0 => hkl (hk0.trans hl0.symm), fun hl1 => hk_nl ?_⟩
            rw [hk0, hl1, hi_mod]
          · intro hk1
            apply hl_out
            refine ⟨fun hl0 => hl_nk ?_, fun hl1 => hkl (hk1.trans hl1.symm)⟩
            rw [hl0, hk1, hi_mod]
        exact (hDisjOneSide l k hkl.symm hl_nk hk_nl hk_out.1 hk_out.2).symm

  
  
  
  have hHull : convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} = C := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ Q})
      intro q hq
      change q ∈ Q' at hq
      dsimp only [Q'] at hq
      rcases List.mem_append.mp hq with hq12 | hq_drop
      · rcases List.mem_append.mp hq12 with hq_take | hq_mid
        · exact subset_convexHull ℝ {x : ℝ × ℝ | x ∈ Q} (List.mem_of_mem_take hq_take)
        · rw [List.mem_singleton] at hq_mid
          rw [hq_mid]
          have hqi_C : q_i ∈ C := subset_convexHull ℝ {x : ℝ × ℝ | x ∈ Q} (List.getElem_mem _)
          have hqn_C : q_next ∈ C := subset_convexHull ℝ {x : ℝ × ℝ | x ∈ Q} (List.getElem_mem _)
          exact (convex_convexHull ℝ {x : ℝ × ℝ | x ∈ Q}) hqi_C hqn_C
            (by norm_num) (by norm_num) (by norm_num)
      · exact subset_convexHull ℝ {x : ℝ × ℝ | x ∈ Q} (List.mem_of_mem_drop hq_drop)
    · refine convexHull_mono ?_
      intro q hq
      change q ∈ Q at hq
      change q ∈ Q'
      have hSplitQ : Q = Q.take (i.val + 1) ++ Q.drop (i.val + 1) :=
        (List.take_append_drop (i.val + 1) Q).symm
      rw [hSplitQ] at hq
      dsimp only [Q']
      rcases List.mem_append.mp hq with hq_take | hq_drop
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq_take)))
      · exact List.mem_append.mpr (Or.inr hq_drop)

  have hQuantDirEdges : ∀ (L : List (ℝ × ℝ)) (P : (ℝ × ℝ) × (ℝ × ℝ) → Prop),
      (∀ k : Fin L.length,
        P (L[k.val]'k.isLt,
           L[(k.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ↔
      (∀ e ∈ polyDirEdges L, P e) := by
    intro L P
    simp only [polyDirEdges, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro h _ ⟨k, rfl⟩; exact h k
    · intro h k; exact h _ ⟨k, rfl⟩

  have hWRayDirEdges : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      wRay L x = ((polyDirEdges L).map (fun e => edgeCrossInt e.1 e.2 x)).sum := by
    intro L x
    simp only [wRay, polyDirEdges, List.map_map]
    rfl

  have hDirEdgesQ_split : polyDirEdges Q =
      (polyDirEdges Q).take i.val ++ [(q_i, q_next)] ++ (polyDirEdges Q).drop (i.val + 1) := by
    have hiE : i.val < (polyDirEdges Q).length := by simp [polyDirEdges]
    have hGetI : (polyDirEdges Q)[i.val]'hiE = (q_i, q_next) :=
      hDirEdgeGet Q i.val hi_lt hiE
    conv_lhs => rw [← List.take_append_drop i.val (polyDirEdges Q)]
    rw [List.drop_eq_getElem_cons hiE, hGetI]
    simp [List.append_assoc]

  have hDetLeft : ∀ p : ℝ × ℝ,
      det2D (m_i - q_i) (p - q_i) = (1 / 2 : ℝ) * det2D (q_next - q_i) (p - q_i) := by
    intro p
    dsimp only [m_i, det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hDetRight : ∀ p : ℝ × ℝ,
      det2D (q_next - m_i) (p - m_i) = (1 / 2 : ℝ) * det2D (q_next - q_i) (p - q_i) := by
    intro p
    dsimp only [m_i, det2D]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have hHalfLeEquiv : ∀ p : ℝ × ℝ,
      (∀ e ∈ polyDirEdges Q', 0 ≤ det2D (e.2 - e.1) (p - e.1)) ↔
      (∀ e ∈ polyDirEdges Q, 0 ≤ det2D (e.2 - e.1) (p - e.1)) := by
    intro p
    conv_lhs => rw [hDirEdges]
    conv_rhs => rw [hDirEdgesQ_split]
    constructor
    · intro h e he
      rcases List.mem_append.mp he with he12 | he_drop
      · rcases List.mem_append.mp he12 with he_take | he_mid
        · exact h e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he_take))))
        · rw [List.mem_singleton] at he_mid
          rw [he_mid]
          have hL : 0 ≤ det2D (m_i - q_i) (p - q_i) :=
            h (q_i, m_i) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp)))))
          rw [hDetLeft p] at hL
          linarith
      · exact h e (List.mem_append.mpr (Or.inr he_drop))
    · intro h e he
      rcases List.mem_append.mp he with he12 | he_drop
      · rcases List.mem_append.mp he12 with he_take | he_mid
        · exact h e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he_take))))
        · have hOrig : 0 ≤ det2D (q_next - q_i) (p - q_i) :=
            h (q_i, q_next) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mid
          rcases he_mid with rfl | rfl
          · dsimp only; rw [hDetLeft p]; linarith
          · dsimp only; rw [hDetRight p]; linarith
      · exact h e (List.mem_append.mpr (Or.inr he_drop))

  have hHalfLtEquiv : ∀ p : ℝ × ℝ,
      (∀ e ∈ polyDirEdges Q', 0 < det2D (e.2 - e.1) (p - e.1)) ↔
      (∀ e ∈ polyDirEdges Q, 0 < det2D (e.2 - e.1) (p - e.1)) := by
    intro p
    conv_lhs => rw [hDirEdges]
    conv_rhs => rw [hDirEdgesQ_split]
    constructor
    · intro h e he
      rcases List.mem_append.mp he with he12 | he_drop
      · rcases List.mem_append.mp he12 with he_take | he_mid
        · exact h e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he_take))))
        · rw [List.mem_singleton] at he_mid
          rw [he_mid]
          have hL : 0 < det2D (m_i - q_i) (p - q_i) :=
            h (q_i, m_i) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp)))))
          rw [hDetLeft p] at hL
          linarith
      · exact h e (List.mem_append.mpr (Or.inr he_drop))
    · intro h e he
      rcases List.mem_append.mp he with he12 | he_drop
      · rcases List.mem_append.mp he12 with he_take | he_mid
        · exact h e (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he_take))))
        · have hOrig : 0 < det2D (q_next - q_i) (p - q_i) :=
            h (q_i, q_next) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp)))))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mid
          rcases he_mid with rfl | rfl
          · dsimp only; rw [hDetLeft p]; linarith
          · dsimp only; rw [hDetRight p]; linarith
      · exact h e (List.mem_append.mpr (Or.inr he_drop))

  have hWeak' : IsWeakConvexCCW Q' := by
    refine ⟨hSimp', ?_, ?_, ?_⟩
    · intro k p hp
      rw [hHull] at hp
      have hpQ : ∀ e ∈ polyDirEdges Q, 0 ≤ det2D (e.2 - e.1) (p - e.1) :=
        (hQuantDirEdges Q (fun e => 0 ≤ det2D (e.2 - e.1) (p - e.1))).mp (fun r => hHalfLe r p hp)
      have hpQ' : ∀ e ∈ polyDirEdges Q', 0 ≤ det2D (e.2 - e.1) (p - e.1) :=
        (hHalfLeEquiv p).mpr hpQ
      exact (hQuantDirEdges Q' (fun e => 0 ≤ det2D (e.2 - e.1) (p - e.1))).mpr hpQ' k
    · rw [hHull]
      dsimp only [C]
      rw [hHullChar]
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [hQuantDirEdges Q (fun e => 0 ≤ det2D (e.2 - e.1) (p - e.1)),
          hQuantDirEdges Q' (fun e => 0 ≤ det2D (e.2 - e.1) (p - e.1)),
          hHalfLeEquiv p]
    · refine ⟨p_int, ?_, ?_⟩
      · have hpQ : ∀ e ∈ polyDirEdges Q, 0 < det2D (e.2 - e.1) (p_int - e.1) :=
          (hQuantDirEdges Q (fun e => 0 < det2D (e.2 - e.1) (p_int - e.1))).mp hp_int_pos
        exact (hQuantDirEdges Q' (fun e => 0 < det2D (e.2 - e.1) (p_int - e.1))).mpr
          ((hHalfLtEquiv p_int).mpr hpQ)
      · have hCrossAdd :
            edgeCrossInt q_i m_i p_int + edgeCrossInt m_i q_next p_int =
              edgeCrossInt q_i q_next p_int :=
          hWind.2.1 q_i q_next m_i p_int hmi_mem_seg
        have hwQ := hp_int_w
        rw [hWRayDirEdges Q p_int, hDirEdgesQ_split] at hwQ
        rw [hWRayDirEdges Q' p_int, hDirEdges]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil] at hwQ ⊢
        omega

  
  
  
  have hContDet : ∀ k : Fin Q.length,
      Continuous (fun p : ℝ × ℝ =>
        det2D (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - Q[k.val]'k.isLt)
          (p - Q[k.val]'k.isLt)) := by
    intro k
    dsimp only [det2D]
    exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
      (continuous_const.mul (continuous_fst.sub continuous_const))

  have hOpenUQ : IsOpen U_Q := by
    have hEq : U_Q = ⋂ k : Fin Q.length,
        {p : ℝ × ℝ | 0 < det2D
          (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - Q[k.val]'k.isLt)
          (p - Q[k.val]'k.isLt)} := by
      ext p
      simp [U_Q]
    rw [hEq]
    exact isOpen_iInter_of_finite (fun k => isOpen_lt continuous_const (hContDet k))

  have hUQ_sub_C : U_Q ⊆ C := by
    intro p hp
    dsimp only [C]
    rw [hHullChar]
    intro k
    exact le_of_lt (hp k)

  have hInt : interior C = U_Q := by
    apply Set.Subset.antisymm
    · intro p hp k
      obtain ⟨r, hr_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      let a : ℝ × ℝ := Q[k.val]'k.isLt
      let b : ℝ × ℝ := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let u : ℝ × ℝ := b - a
      let n_k : ℝ × ℝ := (-u.2, u.1)
      have hab : a ≠ b := hNe k
      have hSk_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := by
        by_contra hle
        have h0a : 0 ≤ u.1 ^ 2 := sq_nonneg u.1
        have h0b : 0 ≤ u.2 ^ 2 := sq_nonneg u.2
        have hu1 : u.1 ^ 2 = 0 := by linarith
        have hu2 : u.2 ^ 2 = 0 := by linarith
        have hu1' : u.1 = 0 := sq_eq_zero_iff.mp hu1
        have hu2' : u.2 = 0 := sq_eq_zero_iff.mp hu2
        dsimp only [u] at hu1' hu2'
        simp only [Prod.fst_sub, Prod.snd_sub] at hu1' hu2'
        apply hab
        ext <;> linarith
      have hDenPos : 0 < 2 * (‖n_k‖ + 1) := by linarith [norm_nonneg n_k]
      let δ : ℝ := r / (2 * (‖n_k‖ + 1))
      have hδ_pos : 0 < δ := div_pos hr_pos hDenPos
      have hδ_mul : δ * (2 * (‖n_k‖ + 1)) = r := div_mul_cancel₀ r (ne_of_gt hDenPos)
      let q : ℝ × ℝ := p - δ • n_k
      have hq_ball : q ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : q - p = -(δ • n_k) := by
          dsimp only [q]
          ext <;> simp
        rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        nlinarith [norm_nonneg n_k]
      have hq_C : q ∈ C := interior_subset (hBall hq_ball)
      have hq_le : 0 ≤ det2D (b - a) (q - a) := hHalfLe k q hq_C
      have hShift : det2D (b - a) (q - a) = det2D (b - a) (p - a) - δ * (u.1 ^ 2 + u.2 ^ 2) := by
        dsimp only [q, n_k, u, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hProdPos : 0 < δ * (u.1 ^ 2 + u.2 ^ 2) := mul_pos hδ_pos hSk_pos
      linarith
    · exact interior_maximal hUQ_sub_C hOpenUQ

  have hConvUQ : Convex ℝ U_Q := by
    intro x hx y hy α β hα hβ hαβ k
    let a : ℝ × ℝ := Q[k.val]'k.isLt
    let b : ℝ × ℝ := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hSubEq : (α • x + β • y) - a = α • (x - a) + β • (y - a) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · calc α * x.1 + β * y.1 - a.1
            = α * x.1 + β * y.1 - 1 * a.1 := by ring
          _ = α * x.1 + β * y.1 - (α + β) * a.1 := by rw [← hαβ]
          _ = α * (x.1 - a.1) + β * (y.1 - a.1) := by ring
      · calc α * x.2 + β * y.2 - a.2
            = α * x.2 + β * y.2 - 1 * a.2 := by ring
          _ = α * x.2 + β * y.2 - (α + β) * a.2 := by rw [← hαβ]
          _ = α * (x.2 - a.2) + β * (y.2 - a.2) := by ring
    have hLin : det2D (b - a) ((α • x + β • y) - a) =
        α * det2D (b - a) (x - a) + β * det2D (b - a) (y - a) := by
      rw [hSubEq]
      dsimp only [det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hLin]
    have hx_k : 0 < det2D (b - a) (x - a) := hx k
    have hy_k : 0 < det2D (b - a) (y - a) := hy k
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]
      linarith
    · have h1 : 0 < α * det2D (b - a) (x - a) := mul_pos hα_pos hx_k
      have h2 : 0 ≤ β * det2D (b - a) (y - a) := mul_nonneg hβ (le_of_lt hy_k)
      linarith

  have hDisjUQ : Disjoint U_Q (polyEdgeSet2D Q) := by
    rw [Set.disjoint_left]
    intro x hx hx_edge
    dsimp only [polyEdgeSet2D] at hx_edge
    rw [Set.mem_iUnion] at hx_edge
    rcases hx_edge with ⟨k, hx_seg⟩
    rw [segment_eq_image] at hx_seg
    rcases hx_seg with ⟨t, _, rfl⟩
    let a : ℝ × ℝ := Q[k.val]'k.isLt
    let b : ℝ × ℝ := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    have hZero : det2D (b - a) (((1 - t) • a + t • b) - a) = 0 := by
      dsimp only [det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hPos : 0 < det2D (b - a) (((1 - t) • a + t • b) - a) := hx k
    linarith

  have hWRayUQ : ∀ x ∈ U_Q, wRay Q x = 1 := by
    intro x hx
    have hp_in_UQ : p_int ∈ U_Q := hp_int_pos
    rw [hWind.2.2.1 Q hM3 U_Q hConvUQ.isPreconnected hDisjUQ x hx p_int hp_in_UQ]
    exact hp_int_w

  have hClos : C ⊆ closure U_Q := by
    intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hDenPos : 0 < 2 * (‖p_int - p‖ + 1) := by linarith [norm_nonneg (p_int - p)]
    let t : ℝ := min (1 / 2) (ε / (2 * (‖p_int - p‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hDenPos)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_eps : t ≤ ε / (2 * (‖p_int - p‖ + 1)) := min_le_right _ _
    have h1t_pos : 0 < 1 - t := by linarith
    let b_pt : ℝ × ℝ := (1 - t) • p + t • p_int
    refine ⟨b_pt, ?_, ?_⟩
    · intro k
      let a : ℝ × ℝ := Q[k.val]'k.isLt
      let b : ℝ × ℝ := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      have hComb : det2D (b - a) (b_pt - a) =
          (1 - t) * det2D (b - a) (p - a) + t * det2D (b - a) (p_int - a) := by
        dsimp only [b_pt, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hComb]
      have hp_k : 0 ≤ det2D (b - a) (p - a) := hHalfLe k p hp
      have hpint_k : 0 < det2D (b - a) (p_int - a) := hp_int_pos k
      nlinarith
    · rw [dist_eq_norm]
      have hdiff : p - b_pt = -(t • (p_int - p)) := by
        dsimp only [b_pt]
        ext <;> simp <;> ring
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hmul : t * (2 * (‖p_int - p‖ + 1)) ≤ ε := by
        calc t * (2 * (‖p_int - p‖ + 1))
            ≤ (ε / (2 * (‖p_int - p‖ + 1))) * (2 * (‖p_int - p‖ + 1)) :=
              mul_le_mul_of_nonneg_right ht_le_eps (le_of_lt hDenPos)
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hDenPos)
      nlinarith [norm_nonneg (p_int - p)]

  exact ⟨hWeak', hLen, hNotMem, hHull, hDirEdges, hInt, hWRayUQ, hClos⟩


theorem convex_tri2d_midpoint_star_perturb : ∀ (hWind : WindingEngineSpec) (Q : List (ℝ × ℝ)) (i : Fin Q.length)
      (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsWeakConvexCCW Q →
      (let q_i : ℝ × ℝ := Q[i.val]'i.isLt
       let q_next : ℝ × ℝ :=
         Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
       let m_i : ℝ × ℝ := (1 / 2 : ℝ) • q_i + (1 / 2 : ℝ) • q_next
       let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
       let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
       let U_Q : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ k : Fin Q.length,
         0 < det2D
           (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
             Q[k.val]'k.isLt)
           (p - Q[k.val]'k.isLt)}
       m_i ∉ Q →
       convexHull ℝ {q : ℝ × ℝ | q ∈ Q'} = C →
       polyDirEdges Q' =
         (polyDirEdges Q).take i.val ++ [(q_i, m_i), (m_i, q_next)] ++
           (polyDirEdges Q).drop (i.val + 1) →
       (interior C = U_Q ∧ (∀ x ∈ U_Q, wRay Q x = 1) ∧ C ⊆ closure U_Q) →
       IsConformingPolyTri2D Q' pTris' →
       ∃ (q_w : ℝ × ℝ) (F_pert : ℝ × ℝ → ℝ × ℝ),
         IsApexStarPerturbMap Q i pTris' q_w F_pert) :=
by
  intro hWind Q i pTris' hWeak q_i q_next m_i Q' C U_Q
    hmi_not_mem hHullEq hDirEdgesQ' hIntC hTri'
  classical
  rcases hTri' with ⟨hDet', hDistVerts', hInter', hDisjInt', hCov', hBdryWit', hPerm'⟩

  
  
  
  have hListPos : ∀ {α : Type} (L : List α) (P : α → ℝ → Prop),
      (∀ a ∈ L, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → P a ε) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ a ∈ L, P a ε := by
    intro α L P h
    induction L with
    | nil =>
      refine ⟨1, one_pos, fun _ _ _ _ ha => ?_⟩
      cases ha
    | cons x xs ih =>
      obtain ⟨δ₁, hδ₁, hp₁⟩ := h x List.mem_cons_self
      obtain ⟨δ₂, hδ₂, hp₂⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε0 hεlt a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hp₁ ε hε0 (lt_of_lt_of_le hεlt (min_le_left _ _))
      · exact hp₂ ε hε0 (lt_of_lt_of_le hεlt (min_le_right _ _)) a hmem

  have hSqPos : ∀ u : ℝ × ℝ, u ≠ 0 → 0 < u.1 ^ 2 + u.2 ^ 2 := by
    intro u hu
    by_contra hle
    have h1 : u.1 ^ 2 ≥ 0 := sq_nonneg u.1
    have h2 : u.2 ^ 2 ≥ 0 := sq_nonneg u.2
    have h01 : u.1 ^ 2 = 0 := by linarith
    have h02 : u.2 ^ 2 = 0 := by linarith
    exact hu (Prod.ext (sq_eq_zero_iff.mp h01) (sq_eq_zero_iff.mp h02))

  have hCollinId : ∀ u x y : ℝ × ℝ,
      (u.1 ^ 2 + u.2 ^ 2) * det2D x y =
        (u.1 * x.1 + u.2 * x.2) * det2D u y - (u.1 * y.1 + u.2 * y.2) * det2D u x := by
    intro u x y
    unfold det2D
    ring

  have hZeroDetOfCollin : ∀ (u p₀ : ℝ × ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      u ≠ 0 →
      (∀ v ∈ tri2Verts T, det2D u (v - p₀) = 0) →
      det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
    intro u p₀ T hu h0
    have hS : 0 < u.1 ^ 2 + u.2 ^ 2 := hSqPos u hu
    have hv0 : det2D u (T.1 - p₀) = 0 := h0 T.1 (Or.inl rfl)
    have hv1 : det2D u (T.2.1 - p₀) = 0 := h0 T.2.1 (Or.inr (Or.inl rfl))
    have hv2 : det2D u (T.2.2 - p₀) = 0 := h0 T.2.2 (Or.inr (Or.inr rfl))
    have hd1 : det2D u (T.2.1 - T.1) = 0 := by
      have : det2D u (T.2.1 - T.1) = det2D u (T.2.1 - p₀) - det2D u (T.1 - p₀) := by
        unfold det2D; simp; ring
      rw [this, hv1, hv0, sub_self]
    have hd2 : det2D u (T.2.2 - T.1) = 0 := by
      have : det2D u (T.2.2 - T.1) = det2D u (T.2.2 - p₀) - det2D u (T.1 - p₀) := by
        unfold det2D; simp; ring
      rw [this, hv2, hv0, sub_self]
    have hid := hCollinId u (T.2.1 - T.1) (T.2.2 - T.1)
    rw [hd1, hd2, mul_zero, mul_zero, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left (ne_of_gt hS)

  have hCombo3Mem : ∀ {S : Set (ℝ × ℝ)}, Convex ℝ S →
      ∀ {a b c : ℝ × ℝ}, a ∈ S → b ∈ S → c ∈ S →
      ∀ {α β γ : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • a + β • b + γ • c ∈ S := by
    intro S hConv a b c ha hb hc α β γ hα hβ hγ hsum
    rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbg0 | hbg_pos
    · have hb0 : β = 0 := by linarith
      have hc0 : γ = 0 := by linarith
      have ha1 : α = 1 := by linarith
      rw [ha1, hb0, hc0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact ha
    · have hbg_ne : β + γ ≠ 0 := ne_of_gt hbg_pos
      let q : ℝ × ℝ := (β / (β + γ)) • b + (γ / (β + γ)) • c
      have hq : q ∈ S := hConv hb hc
        (div_nonneg hβ (le_of_lt hbg_pos))
        (div_nonneg hγ (le_of_lt hbg_pos))
        (by rw [← add_div, div_self hbg_ne])
      have hmem : α • a + (β + γ) • q ∈ S :=
        hConv ha hq hα (le_of_lt hbg_pos) (by linarith)
      have heq : α • a + (β + γ) • q = α • a + β • b + γ • c := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hbg_ne, mul_div_cancel₀ _ hbg_ne, add_assoc]
      rwa [heq] at hmem

  have hAffCombo3 : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (p₀ p₁ p₂ : ℝ × ℝ) (t₀ t₁ t₂ : ℝ),
      t₀ + t₁ + t₂ = 1 →
      A (t₀ • p₀ + t₁ • p₁ + t₂ • p₂) = t₀ • A p₀ + t₁ • A p₁ + t₂ • A p₂ := by
    intro A p₀ p₁ p₂ t₀ t₁ t₂ hsum
    have ht0 : t₀ = 1 - t₁ - t₂ := by linarith
    have h1 : t₀ • p₀ + t₁ • p₁ + t₂ • p₂ =
        (t₁ • (p₁ -ᵥ p₀) + t₂ • (p₂ -ᵥ p₀)) +ᵥ p₀ := by
      rw [ht0, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]
      ext <;> simp <;> ring
    rw [h1, AffineMap.map_vadd, map_add, map_smul, map_smul,
      AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, ht0,
      vsub_eq_sub, vsub_eq_sub, vadd_eq_add]
    ext <;> simp <;> ring

  let bary1 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ → ℝ := fun T z =>
    det2D (z - T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
  let bary2 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ → ℝ := fun T z =>
    det2D (T.2.1 - T.1) (z - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)
  let bary0 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ → ℝ := fun T z =>
    1 - bary1 T z - bary2 T z

  let triLin : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) →
      ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := fun T W =>
    let D := det2D (T.2.1 - T.1) (T.2.2 - T.1)
    { toFun := fun u =>
        (det2D u (T.2.2 - T.1) / D) • (W.2.1 - W.1) +
        (det2D (T.2.1 - T.1) u / D) • (W.2.2 - W.1)
      map_add' := fun u v => by
        ext <;> simp [det2D] <;> ring
      map_smul' := fun r u => by
        ext <;> simp [det2D] <;> ring }

  let triAff : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) →
      ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) := fun T W =>
    (triLin T W).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (W.1 - triLin T W T.1)

  have hBaryReconstruct : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ z : ℝ × ℝ, bary0 T z • T.1 + bary1 T z • T.2.1 + bary2 T z • T.2.2 = z := by
    intro T hD z
    dsimp only [bary0, bary1, bary2]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · have h1 : (1 - det2D (z - T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1) -
          det2D (T.2.1 - T.1) (z - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)) * T.1.1 +
          det2D (z - T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1) * T.2.1.1 +
          det2D (T.2.1 - T.1) (z - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1) * T.2.2.1 =
          (det2D (T.2.1 - T.1) (T.2.2 - T.1) * T.1.1 +
            det2D (z - T.1) (T.2.2 - T.1) * (T.2.1.1 - T.1.1) +
            det2D (T.2.1 - T.1) (z - T.1) * (T.2.2.1 - T.1.1)) /
            det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
        field_simp [hD]; ring
      rw [h1, div_eq_iff hD]
      unfold det2D; simp; ring
    · have h2 : (1 - det2D (z - T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1) -
          det2D (T.2.1 - T.1) (z - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1)) * T.1.2 +
          det2D (z - T.1) (T.2.2 - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1) * T.2.1.2 +
          det2D (T.2.1 - T.1) (z - T.1) / det2D (T.2.1 - T.1) (T.2.2 - T.1) * T.2.2.2 =
          (det2D (T.2.1 - T.1) (T.2.2 - T.1) * T.1.2 +
            det2D (z - T.1) (T.2.2 - T.1) * (T.2.1.2 - T.1.2) +
            det2D (T.2.1 - T.1) (z - T.1) * (T.2.2.2 - T.1.2)) /
            det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
        field_simp [hD]; ring
      rw [h2, div_eq_iff hD]
      unfold det2D; simp; ring

  have hBaryUnique : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ (t₀ t₁ t₂ : ℝ), t₀ + t₁ + t₂ = 1 →
      let z := t₀ • T.1 + t₁ • T.2.1 + t₂ • T.2.2
      bary0 T z = t₀ ∧ bary1 T z = t₁ ∧ bary2 T z = t₂ := by
    intro T hD t₀ t₁ t₂ hsum z
    have ht0 : t₀ = 1 - t₁ - t₂ := by linarith
    have hb1 : bary1 T z = t₁ := by
      dsimp only [bary1, z]
      rw [div_eq_iff hD, ht0]
      unfold det2D; simp; ring
    have hb2 : bary2 T z = t₂ := by
      dsimp only [bary2, z]
      rw [div_eq_iff hD, ht0]
      unfold det2D; simp; ring
    refine ⟨?_, hb1, hb2⟩
    dsimp only [bary0]
    rw [hb1, hb2]
    linarith

  have hTriAffEval : ∀ (T W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (z : ℝ × ℝ),
      triAff T W z = bary0 T z • W.1 + bary1 T z • W.2.1 + bary2 T z • W.2.2 := by
    intro T W z
    change triLin T W z + (W.1 - triLin T W T.1) = _
    dsimp only [triLin, bary0, bary1, bary2]
    ext <;> simp [det2D] <;> ring

  have hTriAffCombo : ∀ (T W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ (t₀ t₁ t₂ : ℝ), t₀ + t₁ + t₂ = 1 →
      triAff T W (t₀ • T.1 + t₁ • T.2.1 + t₂ • T.2.2) =
        t₀ • W.1 + t₁ • W.2.1 + t₂ • W.2.2 := by
    intro T W hD t₀ t₁ t₂ hsum
    obtain ⟨hb0, hb1, hb2⟩ := hBaryUnique T hD t₀ t₁ t₂ hsum
    rw [hTriAffEval, hb0, hb1, hb2]

  have hTriAffVerts : ∀ (T W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      triAff T W T.1 = W.1 ∧ triAff T W T.2.1 = W.2.1 ∧ triAff T W T.2.2 = W.2.2 := by
    intro T W hD
    refine ⟨?_, ?_, ?_⟩
    · simpa using hTriAffCombo T W hD 1 0 0 (by ring)
    · simpa using hTriAffCombo T W hD 0 1 0 (by ring)
    · simpa using hTriAffCombo T W hD 0 0 1 (by ring)

  have hTriAffInv : ∀ (T W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      det2D (W.2.1 - W.1) (W.2.2 - W.1) ≠ 0 →
      (∀ x : ℝ × ℝ, triAff W T (triAff T W x) = x) ∧
      (∀ y : ℝ × ℝ, triAff T W (triAff W T y) = y) := by
    intro T W hDT hDW
    refine ⟨fun x => ?_, fun y => ?_⟩
    · rw [hTriAffEval T W x, hTriAffCombo W T hDW (bary0 T x) (bary1 T x) (bary2 T x)
        (by dsimp [bary0]; ring)]
      exact hBaryReconstruct T hDT x
    · rw [hTriAffEval W T y, hTriAffCombo T W hDT (bary0 W y) (bary1 W y) (bary2 W y)
        (by dsimp [bary0]; ring)]
      exact hBaryReconstruct W hDW y

  have hTriAffHull : ∀ (T W : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      (triAff T W) '' (triHull2D T) = triHull2D W := by
    intro T W hDT
    obtain ⟨hv0, hv1, hv2⟩ := hTriAffVerts T W hDT
    unfold triHull2D
    rw [AffineMap.image_convexHull]
    congr 1
    simp [Set.image_insert_eq, hv0, hv1, hv2]

  have hTriHullIff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ z : ℝ × ℝ, z ∈ triHull2D T ↔ 0 ≤ bary0 T z ∧ 0 ≤ bary1 T z ∧ 0 ≤ bary2 T z := by
    intro T hDT z
    constructor
    · intro hz
      let H : Set (ℝ × ℝ) := {p | 0 ≤ bary0 T p ∧ 0 ≤ bary1 T p ∧ 0 ≤ bary2 T p}
      suffices hSub : triHull2D T ⊆ H from hSub hz
      refine convexHull_min ?_ ?_
      · intro v hv
        rcases hv with rfl | rfl | rfl
        · obtain ⟨h0, h1, h2⟩ := hBaryUnique T hDT 1 0 0 (by ring)
          simp only [one_smul, zero_smul, add_zero] at h0 h1 h2
          exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2⟩ := hBaryUnique T hDT 0 1 0 (by ring)
          simp only [one_smul, zero_smul, zero_add, add_zero] at h0 h1 h2
          exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h0, h1, h2⟩ := hBaryUnique T hDT 0 0 1 (by ring)
          simp only [one_smul, zero_smul, zero_add] at h0 h1 h2
          exact ⟨by linarith, by linarith, by linarith⟩
      · intro x hx y hy a b ha hb hab
        have hLin1 : bary1 T (a • x + b • y) = a * bary1 T x + b * bary1 T y := by
          have hb_eq : b = 1 - a := by linarith
          dsimp only [bary1]
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          congr 1
          rw [hb_eq]; unfold det2D; simp; ring
        have hLin2 : bary2 T (a • x + b • y) = a * bary2 T x + b * bary2 T y := by
          have hb_eq : b = 1 - a := by linarith
          dsimp only [bary2]
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          congr 1
          rw [hb_eq]; unfold det2D; simp; ring
        have hLin0 : bary0 T (a • x + b • y) = a * bary0 T x + b * bary0 T y := by
          dsimp only [bary0]
          rw [hLin1, hLin2]
          linear_combination -hab
        exact ⟨by rw [hLin0]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
               by rw [hLin1]; exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
               by rw [hLin2]; exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)⟩
    · rintro ⟨h0, h1, h2⟩
      rw [← hBaryReconstruct T hDT z]
      exact hCombo3Mem (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
        (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
        h0 h1 h2 (by dsimp [bary0]; ring)

  have hCompTri : ∀ (P : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (P.2.1 - P.1) (P.2.2 - P.1) ≠ 0 → IsCompact (triHull2D P) := by
    intro P hDP
    let φ_sq : ℝ × ℝ → ℝ × ℝ := fun t =>
      (1 - t.1) • P.1 + t.1 • ((1 - t.2) • P.2.1 + t.2 • P.2.2)
    have hEqImg : triHull2D P = φ_sq '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      ext z
      constructor
      · intro hz
        obtain ⟨h0, h1, h2⟩ := (hTriHullIff P hDP z).mp hz
        have hrec := hBaryReconstruct P hDP z
        rcases eq_or_lt_of_le (add_nonneg h1 h2) with hsum0 | hsum_pos
        · refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
          have hb1_0 : bary1 P z = 0 := by linarith
          have hb2_0 : bary2 P z = 0 := by linarith
          have hb0_1 : bary0 P z = 1 := by dsimp [bary0]; linarith
          rw [← hrec, hb0_1, hb1_0, hb2_0]
          dsimp only [φ_sq]; simp
        · have hne : bary1 P z + bary2 P z ≠ 0 := ne_of_gt hsum_pos
          refine ⟨(bary1 P z + bary2 P z, bary2 P z / (bary1 P z + bary2 P z)),
            ⟨⟨le_of_lt hsum_pos, by dsimp [bary0] at h0; linarith⟩,
             ⟨div_nonneg h2 (le_of_lt hsum_pos), (div_le_one hsum_pos).mpr (by linarith)⟩⟩, ?_⟩
          conv_rhs => rw [← hrec]
          dsimp only [φ_sq, bary0]
          have h1mr : 1 - bary2 P z / (bary1 P z + bary2 P z) =
              bary1 P z / (bary1 P z + bary2 P z) := by field_simp [hne]; ring
          rw [h1mr, smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
          ext <;> simp <;> ring
      · rintro ⟨⟨t₁, t₂⟩, ⟨⟨ht10, ht11⟩, ⟨ht20, ht21⟩⟩, rfl⟩
        dsimp only [φ_sq] at ht10 ht11 ht20 ht21 ⊢
        have hq : (1 - t₂) • P.2.1 + t₂ • P.2.2 ∈ triHull2D P :=
          (convex_convexHull ℝ ({P.1, P.2.1, P.2.2} : Set (ℝ × ℝ)))
            (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
            (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
            (by linarith) ht20 (by ring)
        exact (convex_convexHull ℝ ({P.1, P.2.1, P.2.2} : Set (ℝ × ℝ)))
          (subset_convexHull ℝ _ (Or.inl rfl)) hq (by linarith) ht10 (by ring)
    rw [hEqImg]
    exact (isCompact_Icc.prod isCompact_Icc).image (by dsimp [φ_sq]; fun_prop)

  have hCompSeg : ∀ p q : ℝ × ℝ, IsCompact (segment ℝ p q) := by
    intro p q
    have hEq : segment ℝ p q = (fun t : ℝ => (1 - t) • p + t • q) '' Set.Icc (0 : ℝ) 1 := by
      ext z; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        exact ⟨v, ⟨hv, by linarith⟩, by rw [show u = 1 - v by linarith]⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [hEq]
    exact isCompact_Icc.image (by fun_prop)

  have hTriIntIff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ z : ℝ × ℝ, z ∈ triInt2D T ↔ 0 < bary0 T z ∧ 0 < bary1 T z ∧ 0 < bary2 T z := by
    intro T hDT z
    have hSeg12 : z ∈ segment ℝ T.1 T.2.1 ↔ 0 ≤ bary0 T z ∧ 0 ≤ bary1 T z ∧ bary2 T z = 0 := by
      constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨hb0, hb1, hb2⟩ := hBaryUnique T hDT u v 0 (by linarith)
        simp only [zero_smul, add_zero] at hb0 hb1 hb2
        exact ⟨by linarith, by linarith, hb2⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨bary0 T z, bary1 T z, h0, h1, by dsimp [bary0]; linarith, ?_⟩
        have hr := hBaryReconstruct T hDT z
        rwa [h2, zero_smul, add_zero] at hr
    have hSeg23 : z ∈ segment ℝ T.2.1 T.2.2 ↔ bary0 T z = 0 ∧ 0 ≤ bary1 T z ∧ 0 ≤ bary2 T z := by
      constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨hb0, hb1, hb2⟩ := hBaryUnique T hDT 0 u v (by linarith)
        simp only [zero_smul, zero_add] at hb0 hb1 hb2
        exact ⟨hb0, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨bary1 T z, bary2 T z, h1, h2, by dsimp [bary0] at h0; linarith, ?_⟩
        have hr := hBaryReconstruct T hDT z
        rwa [h0, zero_smul, zero_add] at hr
    have hSeg31 : z ∈ segment ℝ T.2.2 T.1 ↔ 0 ≤ bary0 T z ∧ bary1 T z = 0 ∧ 0 ≤ bary2 T z := by
      constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨hb0, hb1, hb2⟩ := hBaryUnique T hDT v 0 u (by linarith)
        have hcomm : v • T.1 + (0 : ℝ) • T.2.1 + u • T.2.2 = u • T.2.2 + v • T.1 := by
          simp [add_comm]
        rw [hcomm] at hb0 hb1 hb2
        exact ⟨by linarith, hb1, by linarith⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨bary2 T z, bary0 T z, h2, h0, by dsimp [bary0]; linarith, ?_⟩
        have hr := hBaryReconstruct T hDT z
        rw [h1, zero_smul, add_zero, add_comm] at hr
        exact hr
    unfold triInt2D triEdges2D
    rw [Set.mem_sdiff, hTriHullIff T hDT z, Set.mem_union, Set.mem_union, hSeg12, hSeg23, hSeg31]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, hnot⟩
      refine ⟨lt_of_le_of_ne h0 (fun e => hnot (Or.inl (Or.inr ⟨e.symm, h1, h2⟩))),
              lt_of_le_of_ne h1 (fun e => hnot (Or.inr ⟨h0, e.symm, h2⟩)),
              lt_of_le_of_ne h2 (fun e => hnot (Or.inl (Or.inl ⟨h0, h1, e.symm⟩)))⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩, ?_⟩
      rintro ((⟨_, _, e2⟩ | ⟨e0, _, _⟩) | ⟨_, e1, _⟩) <;> linarith

  have hTriTop : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      interior (triHull2D T) = triInt2D T ∧
      closure (interior (triHull2D T)) = triHull2D T := by
    intro T hDT
    have hCont1 : Continuous (bary1 T) := by
      dsimp only [bary1, det2D]; fun_prop
    have hCont2 : Continuous (bary2 T) := by
      dsimp only [bary2, det2D]; fun_prop
    have hCont0 : Continuous (bary0 T) := by
      dsimp only [bary0]; exact (continuous_const.sub hCont1).sub hCont2
    have hOpenInt : IsOpen (triInt2D T) := by
      have hEq : triInt2D T =
          {z | 0 < bary0 T z} ∩ ({z | 0 < bary1 T z} ∩ {z | 0 < bary2 T z}) := by
        ext z
        simp only [hTriIntIff T hDT z, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [hEq]
      exact (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    have hIntEq : interior (triHull2D T) = triInt2D T := by
      refine Set.Subset.antisymm ?_ (interior_maximal Set.sdiff_subset hOpenInt)
      intro z hz
      rw [hTriIntIff T hDT z]
      obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
      let M : ℝ := max ‖T.2.1 - T.1‖ ‖T.2.2 - T.1‖ + 1
      have hM_pos : 0 < M := by
        dsimp only [M]; linarith [norm_nonneg (T.2.1 - T.1), le_max_left ‖T.2.1 - T.1‖ ‖T.2.2 - T.1‖]
      let δ : ℝ := r / (2 * M)
      have hδ_pos : 0 < δ := div_pos hr (by linarith)
      have hδ_mul1 : δ * ‖T.2.1 - T.1‖ < r := by
        have hle : ‖T.2.1 - T.1‖ < 2 * M := by
          dsimp only [M]; linarith [le_max_left ‖T.2.1 - T.1‖ ‖T.2.2 - T.1‖, norm_nonneg (T.2.1 - T.1)]
        calc δ * ‖T.2.1 - T.1‖ < (r / (2 * M)) * (2 * M) :=
              mul_lt_mul_of_pos_left hle hδ_pos
          _ = r := div_mul_cancel₀ r (by linarith)
      have hδ_mul2 : δ * ‖T.2.2 - T.1‖ < r := by
        have hle : ‖T.2.2 - T.1‖ < 2 * M := by
          dsimp only [M]; linarith [le_max_right ‖T.2.1 - T.1‖ ‖T.2.2 - T.1‖, norm_nonneg (T.2.2 - T.1)]
        calc δ * ‖T.2.2 - T.1‖ < (r / (2 * M)) * (2 * M) :=
              mul_lt_mul_of_pos_left hle hδ_pos
          _ = r := div_mul_cancel₀ r (by linarith)
      have hz_rec := (hBaryReconstruct T hDT z).symm
      have hp1_mem : z - δ • (T.2.1 - T.1) ∈ triHull2D T := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        exact hδ_mul1
      have hp2_mem : z - δ • (T.2.2 - T.1) ∈ triHull2D T := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        exact hδ_mul2
      have hp3_mem : z + δ • (T.2.1 - T.1) ∈ triHull2D T := by
        refine interior_subset (hBall ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδ_pos)]
        exact hδ_mul1
      have hp1_eq : z - δ • (T.2.1 - T.1) =
          (bary0 T z + δ) • T.1 + (bary1 T z - δ) • T.2.1 + bary2 T z • T.2.2 := by
        conv_lhs => rw [hz_rec]
        ext <;> simp <;> ring
      have hp2_eq : z - δ • (T.2.2 - T.1) =
          (bary0 T z + δ) • T.1 + bary1 T z • T.2.1 + (bary2 T z - δ) • T.2.2 := by
        conv_lhs => rw [hz_rec]
        ext <;> simp <;> ring
      have hp3_eq : z + δ • (T.2.1 - T.1) =
          (bary0 T z - δ) • T.1 + (bary1 T z + δ) • T.2.1 + bary2 T z • T.2.2 := by
        conv_lhs => rw [hz_rec]
        ext <;> simp <;> ring
      obtain ⟨_, hb1_ge, _⟩ := (hTriHullIff T hDT _).mp hp1_mem
      obtain ⟨_, _, hb2_ge⟩ := (hTriHullIff T hDT _).mp hp2_mem
      obtain ⟨hb0_ge, _, _⟩ := (hTriHullIff T hDT _).mp hp3_mem
      obtain ⟨_, hb1_val, _⟩ := hBaryUnique T hDT (bary0 T z + δ) (bary1 T z - δ) (bary2 T z)
        (by dsimp [bary0]; ring)
      obtain ⟨_, _, hb2_val⟩ := hBaryUnique T hDT (bary0 T z + δ) (bary1 T z) (bary2 T z - δ)
        (by dsimp [bary0]; ring)
      obtain ⟨hb0_val, _, _⟩ := hBaryUnique T hDT (bary0 T z - δ) (bary1 T z + δ) (bary2 T z)
        (by dsimp [bary0]; ring)
      rw [← hp1_eq] at hb1_val
      rw [← hp2_eq] at hb2_val
      rw [← hp3_eq] at hb0_val
      exact ⟨by linarith, by linarith, by linarith⟩
    refine ⟨hIntEq, ?_⟩
    have hComp : IsCompact (triHull2D T) := hCompTri T hDT
    refine Set.Subset.antisymm (closure_minimal interior_subset hComp.isClosed) ?_
    intro z hz
    rw [hIntEq, Metric.mem_closure_iff]
    intro ρ hρ
    let g : ℝ × ℝ := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
    let t : ℝ := min (1 / 2) (ρ / (2 * (‖z - g‖ + 1)))
    have hzg_pos : 0 < ‖z - g‖ + 1 := by linarith [norm_nonneg (z - g)]
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hρ (by linarith))
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ ρ / (2 * (‖z - g‖ + 1)) := min_le_right _ _
    obtain ⟨hz0, hz1, hz2⟩ := (hTriHullIff T hDT z).mp hz
    have hz_rec := (hBaryReconstruct T hDT z).symm
    let w : ℝ × ℝ := (1 - t) • z + t • g
    have hw_eq : w =
        ((1 - t) * bary0 T z + t / 3) • T.1 +
        ((1 - t) * bary1 T z + t / 3) • T.2.1 +
        ((1 - t) * bary2 T z + t / 3) • T.2.2 := by
      dsimp only [w, g]
      conv_lhs => rw [hz_rec]
      ext <;> simp <;> ring
    obtain ⟨hw0, hw1, hw2⟩ := hBaryUnique T hDT
      ((1 - t) * bary0 T z + t / 3)
      ((1 - t) * bary1 T z + t / 3)
      ((1 - t) * bary2 T z + t / 3)
      (by dsimp [bary0]; ring)
    rw [← hw_eq] at hw0 hw1 hw2
    refine ⟨w, ?_, ?_⟩
    · rw [hTriIntIff T hDT w, hw0, hw1, hw2]
      have h1t : 0 ≤ 1 - t := by linarith
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · have hsub : z - w = t • (z - g) := by
        dsimp only [w]
        ext <;> simp <;> ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      calc t * ‖z - g‖ ≤ (ρ / (2 * (‖z - g‖ + 1))) * ‖z - g‖ :=
            mul_le_mul_of_nonneg_right ht_le2 (norm_nonneg _)
        _ < (ρ / (2 * (‖z - g‖ + 1))) * (2 * (‖z - g‖ + 1)) := by
            refine mul_lt_mul_of_pos_left ?_ (div_pos hρ (by linarith))
            linarith [norm_nonneg (z - g)]
        _ = ρ := div_mul_cancel₀ ρ (by linarith)

  have hExtremeFace : ∀ (u p₀ : ℝ × ℝ) (S : Set (ℝ × ℝ)),
      (∀ v ∈ S, 0 ≤ det2D u (v - p₀)) →
      ∀ x ∈ convexHull ℝ S, det2D u (x - p₀) = 0 →
      x ∈ convexHull ℝ {v ∈ S | det2D u (v - p₀) = 0} := by
    intro u p₀ S hNonneg x hx hx0
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩
    let t' := t.filter (fun j => w j ≠ 0)
    have hw1' : ∑ j ∈ t', w j = 1 := by
      rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hnot
      simp only [t', Finset.mem_filter, hj, true_and, not_not] at hnot
      exact hnot
    have hsumL : ∑ j ∈ t, w j * det2D u (z j - p₀) = 0 := by
      have h1 : det2D u (t.centerMass w z - p₀) = 0 := by rwa [hcm]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at h1
      have hp0 : p₀ = ∑ j ∈ t, w j • p₀ := by
        rw [← Finset.sum_smul, hw1, one_smul]
      have hdiff : (∑ j ∈ t, w j • z j) - p₀ = ∑ j ∈ t, w j • (z j - p₀) := by
        conv_lhs => rw [hp0]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => (smul_sub (w j) (z j) p₀).symm
      rw [hdiff] at h1
      have hdet_sum : det2D u (∑ j ∈ t, w j • (z j - p₀)) =
          ∑ j ∈ t, w j * det2D u (z j - p₀) := by
        unfold det2D
        rw [Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rwa [hdet_sum] at h1
    have hz0 : ∀ j ∈ t', det2D u (z j - p₀) = 0 := by
      intro j hj
      have hj_mem : j ∈ t := (Finset.mem_filter.mp hj).1
      have hj_ne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hterm0 : w j * det2D u (z j - p₀) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k hk =>
          mul_nonneg (hw0 k hk) (hNonneg (z k) (hz k hk)))).mp hsumL j hj_mem
      rcases mul_eq_zero.mp hterm0 with h | h
      · exact absurd h hj_ne
      · exact h
    have hcm' : t'.centerMass w z = x := by
      rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1']
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j hj hnot
      simp only [t', Finset.mem_filter, hj, true_and, not_not] at hnot
      rw [hnot, zero_smul]
    rw [← hcm']
    refine t'.centerMass_mem_convexHull (fun j hj => hw0 j (Finset.mem_filter.mp hj).1)
      (by linarith) ?_
    intro j hj
    exact ⟨hz j (Finset.mem_filter.mp hj).1, hz0 j hj⟩

  
  
  
  have hCovC : C = {p : ℝ × ℝ | ∃ T ∈ pTris', p ∈ triHull2D T} := by
    rw [← hHullEq]; exact hCov'
  have hqi_mem : q_i ∈ Q := List.getElem_mem _
  have hqnext_mem : q_next ∈ Q := List.getElem_mem _
  have hqi_C : q_i ∈ C := subset_convexHull ℝ _ hqi_mem
  have hqnext_C : q_next ∈ C := subset_convexHull ℝ _ hqnext_mem
  have hmi_C : m_i ∈ C :=
    (convex_convexHull ℝ _) hqi_C hqnext_C (by norm_num) (by norm_num) (by norm_num)

  have hqi_ne_qn : q_i ≠ q_next := hWeak.1.2.1 i
  let v_i : ℝ × ℝ := q_next - q_i
  have hvi_ne : v_i ≠ 0 := sub_ne_zero.mpr hqi_ne_qn.symm
  let S_i : ℝ := v_i.1 ^ 2 + v_i.2 ^ 2
  have hSi_pos : 0 < S_i := hSqPos v_i hvi_ne
  let n_in : ℝ × ℝ := (-v_i.2, v_i.1)
  have hn_ne : n_in ≠ 0 := by
    intro h0
    have : n_in.1 ^ 2 + n_in.2 ^ 2 = S_i := by dsimp [n_in, S_i]; ring
    rw [h0] at this
    simp at this
    linarith
  have hn_pos : 0 < ‖n_in‖ := norm_pos_iff.mpr hn_ne

  let qwOf : ℝ → ℝ × ℝ := fun ε => m_i + ε • n_in
  let fOf : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε => iapPertVert m_i (qwOf ε)

  have hfOf_mi : ∀ ε : ℝ, fOf ε m_i = qwOf ε := by
    intro ε; dsimp only [fOf, iapPertVert]; simp
  have hfOf_ne : ∀ (ε : ℝ) (v : ℝ × ℝ), v ≠ m_i → fOf ε v = v := by
    intro ε v hv; dsimp only [fOf, iapPertVert]; simp [hv]
  have hfOf_shift : ∀ (ε : ℝ), 0 ≤ ε → ∀ v : ℝ × ℝ, ‖fOf ε v - v‖ ≤ ε * ‖n_in‖ := by
    intro ε hε v
    by_cases hv : v = m_i
    · rw [hv, hfOf_mi]
      dsimp only [qwOf]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
    · rw [hfOf_ne ε v hv, sub_self, norm_zero]
      exact mul_nonneg hε (norm_nonneg _)

  have hTriAffShift : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 →
      ∀ (ε : ℝ), 0 ≤ ε → ∀ x ∈ triHull2D T,
      ‖triAff T (iapPertTri m_i (qwOf ε) T) x - x‖ ≤ ε * ‖n_in‖ := by
    intro T hDT ε hε x hx
    obtain ⟨hb0, hb1, hb2⟩ := (hTriHullIff T hDT x).mp hx
    have hrec := (hBaryReconstruct T hDT x).symm
    have hdiff : triAff T (iapPertTri m_i (qwOf ε) T) x - x =
        bary0 T x • (fOf ε T.1 - T.1) +
        bary1 T x • (fOf ε T.2.1 - T.2.1) +
        bary2 T x • (fOf ε T.2.2 - T.2.2) := by
      rw [hTriAffEval]
      conv_lhs => rhs; rw [hrec]
      dsimp only [iapPertTri, fOf]
      ext <;> simp <;> ring
    rw [hdiff]
    have hs0 := hfOf_shift ε hε T.1
    have hs1 := hfOf_shift ε hε T.2.1
    have hs2 := hfOf_shift ε hε T.2.2
    calc ‖bary0 T x • (fOf ε T.1 - T.1) + bary1 T x • (fOf ε T.2.1 - T.2.1) +
            bary2 T x • (fOf ε T.2.2 - T.2.2)‖
        ≤ ‖bary0 T x • (fOf ε T.1 - T.1) + bary1 T x • (fOf ε T.2.1 - T.2.1)‖ +
            ‖bary2 T x • (fOf ε T.2.2 - T.2.2)‖ := norm_add_le _ _
      _ ≤ ‖bary0 T x • (fOf ε T.1 - T.1)‖ + ‖bary1 T x • (fOf ε T.2.1 - T.2.1)‖ +
            ‖bary2 T x • (fOf ε T.2.2 - T.2.2)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = bary0 T x * ‖fOf ε T.1 - T.1‖ + bary1 T x * ‖fOf ε T.2.1 - T.2.1‖ +
            bary2 T x * ‖fOf ε T.2.2 - T.2.2‖ := by
          rw [norm_smul, norm_smul, norm_smul,
            Real.norm_of_nonneg hb0, Real.norm_of_nonneg hb1, Real.norm_of_nonneg hb2]
      _ ≤ bary0 T x * (ε * ‖n_in‖) + bary1 T x * (ε * ‖n_in‖) +
            bary2 T x * (ε * ‖n_in‖) := by
          linarith [mul_le_mul_of_nonneg_left hs0 hb0,
                    mul_le_mul_of_nonneg_left hs1 hb1,
                    mul_le_mul_of_nonneg_left hs2 hb2]
      _ = ε * ‖n_in‖ := by dsimp [bary0]; ring

  
  have hThreshUQ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ ε : ℝ, 0 < ε → ε < δ₁ → qwOf ε ∈ U_Q := by
    obtain ⟨δ₁, hδ₁, hAll⟩ := hListPos (List.finRange Q.length)
      (fun k ε => 0 < det2D
        (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - Q[k.val]'k.isLt)
        (qwOf ε - Q[k.val]'k.isLt)) (by
      intro k _
      let ak := Q[k.val]'k.isLt
      let bk := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      let uk := bk - ak
      let dk := det2D uk (m_i - ak)
      let sk := det2D uk n_in
      have hLin : ∀ ε : ℝ, det2D uk (qwOf ε - ak) = dk + ε * sk := by
        intro ε; dsimp only [qwOf, dk, sk]; unfold det2D; simp; ring
      have hqi_ge : 0 ≤ det2D uk (q_i - ak) := hWeak.2.1 k q_i hqi_C
      have hqn_ge : 0 ≤ det2D uk (q_next - ak) := hWeak.2.1 k q_next hqnext_C
      have hdk_eq : dk = (1 / 2 : ℝ) * det2D uk (q_i - ak) +
          (1 / 2 : ℝ) * det2D uk (q_next - ak) := by
        dsimp only [dk, m_i]; unfold det2D; simp; ring
      have hdk_ge : 0 ≤ dk := by linarith
      rcases lt_or_eq_of_le hdk_ge with hdk_pos | hdk_zero
      · let δk : ℝ := dk / (2 * (|sk| + 1))
        have hden : 0 < 2 * (|sk| + 1) := by linarith [abs_nonneg sk]
        refine ⟨δk, div_pos hdk_pos hden, fun ε hε0 hεlt => ?_⟩
        rw [hLin ε]
        have hmul : ε * (2 * (|sk| + 1)) < dk := (lt_div_iff₀ hden).mp hεlt
        have hneg : -|sk| ≤ sk := neg_abs_le sk
        nlinarith [abs_nonneg sk]
      · have hqi_0 : det2D uk (q_i - ak) = 0 := by linarith
        have hqn_0 : det2D uk (q_next - ak) = 0 := by linarith
        have huk_vi0 : det2D uk v_i = 0 := by
          have : det2D uk v_i = det2D uk (q_next - ak) - det2D uk (q_i - ak) := by
            dsimp only [v_i]; unfold det2D; simp; ring
          rw [this, hqn_0, hqi_0, sub_self]
        let κ : ℝ := (uk.1 * v_i.1 + uk.2 * v_i.2) / S_i
        have huk_eq : uk = κ • v_i := by
          have hSi_ne : S_i ≠ 0 := ne_of_gt hSi_pos
          ext
          · simp only [Prod.smul_fst, smul_eq_mul]
            dsimp only [κ]
            rw [div_mul_eq_mul_div, eq_div_iff hSi_ne]
            have h0_id : uk.1 * S_i - (uk.1 * v_i.1 + uk.2 * v_i.2) * v_i.1 =
                v_i.2 * det2D uk v_i := by
              dsimp only [S_i, det2D]; ring
            rw [huk_vi0, mul_zero] at h0_id
            linarith
          · simp only [Prod.smul_snd, smul_eq_mul]
            dsimp only [κ]
            rw [div_mul_eq_mul_div, eq_div_iff hSi_ne]
            have h0_id : uk.2 * S_i - (uk.1 * v_i.1 + uk.2 * v_i.2) * v_i.2 =
                -v_i.1 * det2D uk v_i := by
              dsimp only [S_i, det2D]; ring
            rw [huk_vi0, mul_zero] at h0_id
            linarith
        rcases hWeak.2.2.2 with ⟨p_int, hp_pos, _⟩
        have hp_k : 0 < det2D uk (p_int - ak) := hp_pos k
        have hp_i : 0 < det2D v_i (p_int - q_i) := hp_pos i
        have hp_rel : det2D uk (p_int - ak) = κ * det2D v_i (p_int - q_i) := by
          have hshift : det2D uk (p_int - ak) =
              det2D uk (p_int - q_i) + det2D uk (q_i - ak) := by
            unfold det2D; simp; ring
          rw [hshift, hqi_0, add_zero, huk_eq]
          unfold det2D; simp; ring
        have hκ_pos : 0 < κ := by nlinarith
        have hsk_eq : sk = κ * S_i := by
          dsimp only [sk, n_in, S_i]
          rw [huk_eq]
          unfold det2D; simp; ring
        have hsk_pos : 0 < sk := by rw [hsk_eq]; exact mul_pos hκ_pos hSi_pos
        refine ⟨1, one_pos, fun ε hε0 _ => ?_⟩
        rw [hLin ε, ← hdk_zero, zero_add]
        exact mul_pos hε0 hsk_pos)
    exact ⟨δ₁, hδ₁, fun ε hε0 hεlt k => hAll ε hε0 hεlt k (List.mem_finRange k)⟩

  
  have hSignDetPert : ∀ a b c : ℝ × ℝ,
      det2D (b - a) (c - a) ≠ 0 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
        0 < det2D (b - a) (c - a) * det2D (fOf ε b - fOf ε a) (fOf ε c - fOf ε a) := by
    intro a b c hD_ne
    let D := det2D (b - a) (c - a)
    have hab : a ≠ b := by
      intro h; apply hD_ne; rw [h, sub_self]; unfold det2D; simp
    have hac : a ≠ c := by
      intro h; apply hD_ne; rw [h, sub_self]; unfold det2D; simp
    have hbc : b ≠ c := by
      intro h; apply hD_ne; rw [h]; unfold det2D; simp; ring
    have hex_sig : ∃ σ : ℝ, ∀ ε : ℝ,
        det2D (fOf ε b - fOf ε a) (fOf ε c - fOf ε a) = D + ε * σ := by
      by_cases ha : a = m_i
      · have hb : b ≠ m_i := ha ▸ hab.symm
        have hc : c ≠ m_i := ha ▸ hac.symm
        refine ⟨-det2D n_in (c - b), fun ε => ?_⟩
        rw [ha, hfOf_mi, hfOf_ne ε b hb, hfOf_ne ε c hc]
        dsimp only [D, qwOf]; rw [← ha]; unfold det2D; simp; ring
      · by_cases hb : b = m_i
        · have hc : c ≠ m_i := hb ▸ hbc.symm
          refine ⟨det2D n_in (c - a), fun ε => ?_⟩
          rw [hb, hfOf_mi, hfOf_ne ε a ha, hfOf_ne ε c hc]
          dsimp only [D, qwOf]; rw [← hb]; unfold det2D; simp; ring
        · by_cases hc : c = m_i
          · refine ⟨det2D (b - a) n_in, fun ε => ?_⟩
            rw [hc, hfOf_mi, hfOf_ne ε a ha, hfOf_ne ε b hb]
            dsimp only [D, qwOf]; rw [← hc]; unfold det2D; simp; ring
          · refine ⟨0, fun ε => ?_⟩
            rw [hfOf_ne ε a ha, hfOf_ne ε b hb, hfOf_ne ε c hc, mul_zero, add_zero]
    rcases hex_sig with ⟨σ, hLin⟩
    have hD_abs : 0 < |D| := abs_pos.mpr hD_ne
    have hden : 0 < 2 * (|σ| + 1) := by linarith [abs_nonneg σ]
    refine ⟨|D| / (2 * (|σ| + 1)), div_pos hD_abs hden, fun ε hε0 hεlt => ?_⟩
    rw [hLin ε]
    have hmul : ε * (2 * (|σ| + 1)) < |D| := (lt_div_iff₀ hden).mp hεlt
    have he_sig_abs : |ε * σ| < |D| / 2 := by
      rw [abs_mul, abs_of_pos hε0]
      linarith [abs_nonneg σ]
    have hprod_abs : |D * (ε * σ)| < D ^ 2 / 2 := by
      rw [abs_mul, ← sq_abs]
      nlinarith
    have hlo : -(D ^ 2 / 2) < D * (ε * σ) := (abs_lt.mp hprod_abs).1
    have hD2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hD_ne
    nlinarith

  
  have hThreshDet : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ ε : ℝ, 0 < ε → ε < δ₂ →
      ∀ T ∈ pTris', 0 < det2D
        ((iapPertTri m_i (qwOf ε) T).2.1 - (iapPertTri m_i (qwOf ε) T).1)
        ((iapPertTri m_i (qwOf ε) T).2.2 - (iapPertTri m_i (qwOf ε) T).1) := by
    obtain ⟨δ₂, hδ₂, hAll⟩ := hListPos pTris'
      (fun T ε => 0 < det2D
        ((iapPertTri m_i (qwOf ε) T).2.1 - (iapPertTri m_i (qwOf ε) T).1)
        ((iapPertTri m_i (qwOf ε) T).2.2 - (iapPertTri m_i (qwOf ε) T).1)) (by
      intro T hT
      have hDT_pos := hDet' T hT
      obtain ⟨δ, hδ, hSgn⟩ := hSignDetPert T.1 T.2.1 T.2.2 (ne_of_gt hDT_pos)
      refine ⟨δ, hδ, fun ε hε0 hεlt => ?_⟩
      have hprod := hSgn ε hε0 hεlt
      dsimp only [iapPertTri, fOf] at hprod ⊢
      nlinarith)
    exact ⟨δ₂, hδ₂, hAll⟩

  
  let V_all : List (ℝ × ℝ) :=
    (pTris'.flatMap (fun T => [T.1, T.2.1, T.2.2])) ++ Q ++ [m_i]
  let V_set : Set (ℝ × ℝ) :=
    {v : ℝ × ℝ | ∃ T ∈ pTris', v ∈ tri2Verts T} ∪ {q : ℝ × ℝ | q ∈ Q} ∪ {m_i}
  have hVset_sub : ∀ v ∈ V_set, v ∈ V_all := by
    intro v hv
    dsimp only [V_all]
    rcases hv with (⟨T, hT, hvT⟩ | hQ) | hmi
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨T, hT, ?_⟩))
      rcases hvT with h1 | h2 | h3
      · rw [h1]; simp
      · rw [h2]; simp
      · rw [h3]; simp
    · exact List.mem_append_left _ (List.mem_append_right _ hQ)
    · rw [Set.mem_singleton_iff.mp hmi]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

  have hThreshVert : ∃ δ₃ : ℝ, 0 < δ₃ ∧ ∀ ε : ℝ, 0 < ε → ε < δ₃ →
      Set.InjOn (fOf ε) V_set := by
    obtain ⟨δ₃, hδ₃, hAll⟩ := hListPos V_all (fun v ε => v ≠ m_i → qwOf ε ≠ v) (by
      intro v _
      by_cases hvm : v = m_i
      · exact ⟨1, one_pos, fun _ _ _ hne => absurd hvm hne⟩
      · have hpos : 0 < ‖v - m_i‖ := norm_sub_pos_iff.mpr hvm
        refine ⟨‖v - m_i‖ / (2 * ‖n_in‖), div_pos hpos (by linarith), fun ε hε0 hεlt _ heq => ?_⟩
        have hmul : ε * (2 * ‖n_in‖) < ‖v - m_i‖ := (lt_div_iff₀ (by linarith)).mp hεlt
        have hnorm_eq : ‖v - m_i‖ = ε * ‖n_in‖ := by
          rw [← heq]
          dsimp only [qwOf]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hε0)]
        linarith)
    refine ⟨δ₃, hδ₃, fun ε hε0 hεlt u hu v hv heq => ?_⟩
    by_cases hum : u = m_i <;> by_cases hvm : v = m_i
    · rw [hum, hvm]
    · rw [hum, hfOf_mi, hfOf_ne ε v hvm] at heq
      exact absurd heq (hAll ε hε0 hεlt v (hVset_sub v hv) hvm)
    · rw [hvm, hfOf_mi, hfOf_ne ε u hum] at heq
      exact absurd heq.symm (hAll ε hε0 hεlt u (hVset_sub u hu) hum)
    · rwa [hfOf_ne ε u hum, hfOf_ne ε v hvm] at heq

  
  have hCardVerts3 : ∀ T ∈ pTris',
      ({T.1, T.2.1, T.2.2} : Finset (ℝ × ℝ)).card = 3 := by
    intro T hT
    have hDT := ne_of_gt (hDet' T hT)
    have h01 : T.1 ≠ T.2.1 := by intro h; apply hDT; rw [h, sub_self]; unfold det2D; simp
    have h02 : T.1 ≠ T.2.2 := by intro h; apply hDT; rw [h, sub_self]; unfold det2D; simp
    have h12 : T.2.1 ≠ T.2.2 := by intro h; apply hDT; rw [h]; unfold det2D; simp; ring
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]),
        Finset.card_singleton]

  have hThreshPairInj : ∃ δ₄ : ℝ, 0 < δ₄ ∧ ∀ ε : ℝ, 0 < ε → ε < δ₄ →
      ∀ T₁ ∈ pTris', ∀ T₂ ∈ pTris',
        ∀ x₁ ∈ triHull2D T₁, ∀ x₂ ∈ triHull2D T₂,
          triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ =
          triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ →
          x₁ = x₂ := by
    obtain ⟨δ₄, hδ₄, hOuter⟩ := hListPos pTris' (fun T₁ ε =>
      ∀ T₂ ∈ pTris', ∀ x₁ ∈ triHull2D T₁, ∀ x₂ ∈ triHull2D T₂,
        triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ =
        triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ → x₁ = x₂) (by
      intro T₁ hT₁
      obtain ⟨δ_in, hδ_in, hInner⟩ := hListPos pTris' (fun T₂ ε =>
        ∀ x₁ ∈ triHull2D T₁, ∀ x₂ ∈ triHull2D T₂,
          triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ =
          triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ → x₁ = x₂) (by
        intro T₂ hT₂
        let F₁ : Finset (ℝ × ℝ) := {T₁.1, T₁.2.1, T₁.2.2}
        let F₂ : Finset (ℝ × ℝ) := {T₂.1, T₂.2.1, T₂.2.2}
        have hF₁_card : F₁.card = 3 := hCardVerts3 T₁ hT₁
        have hF₂_card : F₂.card = 3 := hCardVerts3 T₂ hT₂
        have hF₁_coe : (↑F₁ : Set (ℝ × ℝ)) = tri2Verts T₁ := by
          ext v; simp [F₁, tri2Verts]
        have hF₂_coe : (↑F₂ : Set (ℝ × ℝ)) = tri2Verts T₂ := by
          ext v; simp [F₂, tri2Verts]
        have hDT₁ : det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) ≠ 0 := ne_of_gt (hDet' T₁ hT₁)
        have hDT₂ : det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) ≠ 0 := ne_of_gt (hDet' T₂ hT₂)
        obtain ⟨δ_d1, hδ_d1, hSgnT₁⟩ := hSignDetPert T₁.1 T₁.2.1 T₁.2.2 hDT₁
        obtain ⟨δ_d2, hδ_d2, hSgnT₂⟩ := hSignDetPert T₂.1 T₂.2.1 T₂.2.2 hDT₂
        have hInterCardLe : (F₁ ∩ F₂).card ≤ 3 :=
          hF₁_card ▸ Finset.card_le_card Finset.inter_subset_left
        rcases (by omega : (F₁ ∩ F₂).card = 0 ∨ (F₁ ∩ F₂).card = 1 ∨
            (F₁ ∩ F₂).card = 2 ∨ (F₁ ∩ F₂).card = 3) with hc0 | hc1 | hc2 | hc3
        · 
          have hInterEmpty : triHull2D T₁ ∩ triHull2D T₂ = ∅ := by
            rw [hInter' T₁ hT₁ T₂ hT₂]
            have hFinEmpty : F₁ ∩ F₂ = ∅ := Finset.card_eq_zero.mp hc0
            have hSetEmpty : tri2Verts T₁ ∩ tri2Verts T₂ = ∅ := by
              rw [← hF₁_coe, ← hF₂_coe, ← Finset.coe_inter, hFinEmpty, Finset.coe_empty]
            rw [hSetEmpty, convexHull_empty]
          let K := triHull2D T₁ ×ˢ triHull2D T₂
          have hCompK : IsCompact K := (hCompTri T₁ hDT₁).prod (hCompTri T₂ hDT₂)
          have hNeK : K.Nonempty := ⟨(T₁.1, T₂.1),
            subset_convexHull ℝ _ (Or.inl rfl), subset_convexHull ℝ _ (Or.inl rfl)⟩
          have hContDist : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖p.1 - p.2‖) K :=
            ((continuous_fst.sub continuous_snd).norm).continuousOn
          obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hCompK.exists_isMinOn hNeK hContDist
          have hp₀_le : ∀ p ∈ K, ‖p₀.1 - p₀.2‖ ≤ ‖p.1 - p.2‖ := isMinOn_iff.mp hp₀_min
          have hp₀_ne : p₀.1 ≠ p₀.2 := by
            intro heq
            have hmem : p₀.1 ∈ triHull2D T₁ ∩ triHull2D T₂ := ⟨hp₀_mem.1, heq ▸ hp₀_mem.2⟩
            rw [hInterEmpty] at hmem
            exact hmem
          let d₁₂ : ℝ := ‖p₀.1 - p₀.2‖
          have hd₁₂_pos : 0 < d₁₂ := norm_sub_pos_iff.mpr hp₀_ne
          refine ⟨d₁₂ / (3 * ‖n_in‖), div_pos hd₁₂_pos (by linarith),
            fun ε hε0 hεlt x₁ hx₁ x₂ hx₂ hBeq => ?_⟩
          exfalso
          have hmul : ε * (3 * ‖n_in‖) < d₁₂ := (lt_div_iff₀ (by linarith)).mp hεlt
          have hs1 := hTriAffShift T₁ hDT₁ ε (le_of_lt hε0) x₁ hx₁
          have hs2 := hTriAffShift T₂ hDT₂ ε (le_of_lt hε0) x₂ hx₂
          have hlo : d₁₂ ≤ ‖x₁ - x₂‖ := hp₀_le (x₁, x₂) ⟨hx₁, hx₂⟩
          have htri : ‖x₁ - x₂‖ ≤
              ‖triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ - x₁‖ +
              ‖triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ - x₂‖ := by
            have hsplit : x₁ - x₂ =
                -(triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ - x₁) +
                (triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ - x₂) := by
              rw [hBeq]; abel
            calc ‖x₁ - x₂‖ = ‖-(triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ - x₁) +
                    (triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ - x₂)‖ := by rw [← hsplit]
              _ ≤ ‖-(triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ - x₁)‖ +
                    ‖triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ - x₂‖ := norm_add_le _ _
              _ = ‖triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁ - x₁‖ +
                    ‖triAff T₂ (iapPertTri m_i (qwOf ε) T₂) x₂ - x₂‖ := by rw [norm_neg]
          linarith
        · 
          rcases Finset.card_eq_one.mp hc1 with ⟨a, hInter1⟩
          have ha_mem_inter : a ∈ F₁ ∩ F₂ := by rw [hInter1]; exact Finset.mem_singleton_self a
          have ha₁ : a ∈ F₁ := (Finset.mem_inter.mp ha_mem_inter).1
          have ha₂ : a ∈ F₂ := (Finset.mem_inter.mp ha_mem_inter).2
          have hEr₁_card : (F₁.erase a).card = 2 := by
            rw [Finset.card_erase_of_mem ha₁, hF₁_card]
          have hEr₂_card : (F₂.erase a).card = 2 := by
            rw [Finset.card_erase_of_mem ha₂, hF₂_card]
          rcases Finset.card_eq_two.mp hEr₁_card with ⟨u₁, w₁, huw₁, hEr₁⟩
          rcases Finset.card_eq_two.mp hEr₂_card with ⟨u₂, w₂, huw₂, hEr₂⟩
          have hu₁_er : u₁ ∈ F₁.erase a := by rw [hEr₁]; simp
          have hu₂_er : u₂ ∈ F₂.erase a := by rw [hEr₂]; simp
          have hu₁_ne_a : u₁ ≠ a := (Finset.mem_erase.mp hu₁_er).1
          have hu₂_ne_a : u₂ ≠ a := (Finset.mem_erase.mp hu₂_er).1
          have hF₁_eq : F₁ = {a, u₁, w₁} := by
            rw [← Finset.insert_erase ha₁, hEr₁]
          have hF₂_eq : F₂ = {a, u₂, w₂} := by
            rw [← Finset.insert_erase ha₂, hEr₂]
          have hSet₁ : tri2Verts T₁ = ({a, u₁, w₁} : Set (ℝ × ℝ)) := by
            rw [← hF₁_coe, hF₁_eq]; simp
          have hSet₂ : tri2Verts T₂ = ({a, u₂, w₂} : Set (ℝ × ℝ)) := by
            rw [← hF₂_coe, hF₂_eq]; simp
          have hHull₁ : triHull2D T₁ = triHull2D (a, u₁, w₁) := by
            unfold triHull2D; change convexHull ℝ (tri2Verts T₁) = _; rw [hSet₁]
          have hHull₂ : triHull2D T₂ = triHull2D (a, u₂, w₂) := by
            unfold triHull2D; change convexHull ℝ (tri2Verts T₂) = _; rw [hSet₂]
          have hD₁_ne : det2D (u₁ - a) (w₁ - a) ≠ 0 := by
            intro h0
            refine hDT₁ (hZeroDetOfCollin (u₁ - a) a T₁ (sub_ne_zero.mpr hu₁_ne_a) ?_)
            intro v hv
            rw [hSet₁] at hv
            rcases hv with hv_eq | hv_eq | hv_eq <;> rw [hv_eq]
            · unfold det2D; simp
            · unfold det2D; simp; ring
            · exact h0
          have hD₂_ne : det2D (u₂ - a) (w₂ - a) ≠ 0 := by
            intro h0
            refine hDT₂ (hZeroDetOfCollin (u₂ - a) a T₂ (sub_ne_zero.mpr hu₂_ne_a) ?_)
            intro v hv
            rw [hSet₂] at hv
            rcases hv with hv_eq | hv_eq | hv_eq <;> rw [hv_eq]
            · unfold det2D; simp
            · unfold det2D; simp; ring
            · exact h0
          let S₁ := segment ℝ (u₁ - a) (w₁ - a)
          let S₂ := segment ℝ (u₂ - a) (w₂ - a)
          let K₁₂ := S₁ ×ˢ S₂
          have hCompK₁₂ : IsCompact K₁₂ := (hCompSeg _ _).prod (hCompSeg _ _)
          have hNeK₁₂ : K₁₂.Nonempty :=
            ⟨(u₁ - a, u₂ - a), left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
          let gCone : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => ‖‖p.2‖ • p.1 - ‖p.1‖ • p.2‖
          have hContG : ContinuousOn gCone K₁₂ := by
            dsimp only [gCone]
            exact (((continuous_snd.norm.smul continuous_fst).sub
              (continuous_fst.norm.smul continuous_snd)).norm).continuousOn
          obtain ⟨p_min, hp_min_mem, hp_min_is⟩ := hCompK₁₂.exists_isMinOn hNeK₁₂ hContG
          have hp_min_le : ∀ p ∈ K₁₂, gCone p_min ≤ gCone p := isMinOn_iff.mp hp_min_is
          have hSegNeZero₁ : ∀ z ∈ S₁, z ≠ 0 := by
            rintro z ⟨s, t, _, _, hst, rfl⟩ hz0
            apply hD₁_ne
            have h1 : det2D (s • (u₁ - a) + t • (w₁ - a)) (w₁ - a) =
                s * det2D (u₁ - a) (w₁ - a) := by unfold det2D; simp; ring
            have h2 : det2D (u₁ - a) (s • (u₁ - a) + t • (w₁ - a)) =
                t * det2D (u₁ - a) (w₁ - a) := by unfold det2D; simp; ring
            rw [hz0] at h1 h2
            have hz1 : det2D 0 (w₁ - a) = 0 := by unfold det2D; simp
            have hz2 : det2D (u₁ - a) 0 = 0 := by unfold det2D; simp
            rw [hz1] at h1; rw [hz2] at h2
            nlinarith
          have hSegNeZero₂ : ∀ z ∈ S₂, z ≠ 0 := by
            rintro z ⟨s, t, _, _, hst, rfl⟩ hz0
            apply hD₂_ne
            have h1 : det2D (s • (u₂ - a) + t • (w₂ - a)) (w₂ - a) =
                s * det2D (u₂ - a) (w₂ - a) := by unfold det2D; simp; ring
            have h2 : det2D (u₂ - a) (s • (u₂ - a) + t • (w₂ - a)) =
                t * det2D (u₂ - a) (w₂ - a) := by unfold det2D; simp; ring
            rw [hz0] at h1 h2
            have hz1 : det2D 0 (w₂ - a) = 0 := by unfold det2D; simp
            have hz2 : det2D (u₂ - a) 0 = 0 := by unfold det2D; simp
            rw [hz1] at h1; rw [hz2] at h2
            nlinarith
          let μ₁₂ : ℝ := gCone p_min
          have hμ_pos : 0 < μ₁₂ := by
            rcases lt_or_eq_of_le (norm_nonneg (‖p_min.2‖ • p_min.1 - ‖p_min.1‖ • p_min.2))
              with hpos | hzero
            · exact hpos
            · exfalso
              have hz1_ne : p_min.1 ≠ 0 := hSegNeZero₁ p_min.1 hp_min_mem.1
              have hz2_ne : p_min.2 ≠ 0 := hSegNeZero₂ p_min.2 hp_min_mem.2
              have hz1_pos : 0 < ‖p_min.1‖ := norm_pos_iff.mpr hz1_ne
              have hz2_pos : 0 < ‖p_min.2‖ := norm_pos_iff.mpr hz2_ne
              have hEqVec : ‖p_min.2‖ • p_min.1 = ‖p_min.1‖ • p_min.2 :=
                sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
              let Mz : ℝ := max ‖p_min.1‖ ‖p_min.2‖
              have hMz_pos : 0 < Mz := lt_of_lt_of_le hz1_pos (le_max_left _ _)
              let c₁ : ℝ := ‖p_min.2‖ / Mz
              let c₂ : ℝ := ‖p_min.1‖ / Mz
              have hc₁_pos : 0 < c₁ := div_pos hz2_pos hMz_pos
              have hc₁_le1 : c₁ ≤ 1 := (div_le_one hMz_pos).mpr (le_max_right _ _)
              have hc₂_pos : 0 < c₂ := div_pos hz1_pos hMz_pos
              have hc₂_le1 : c₂ ≤ 1 := (div_le_one hMz_pos).mpr (le_max_left _ _)
              have hc_eq : c₁ • p_min.1 = c₂ • p_min.2 := by
                dsimp only [c₁, c₂]
                rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, hEqVec]
              have hIn₁ : a + c₁ • p_min.1 ∈ triHull2D T₁ := by
                rcases hp_min_mem.1 with ⟨s, t, hs, ht, hst, hz1_eq⟩
                rw [hHull₁, ← hz1_eq]
                have hrew : a + c₁ • (s • (u₁ - a) + t • (w₁ - a)) =
                    (1 - c₁) • a + (c₁ * s) • u₁ + (c₁ * t) • w₁ := by
                  have hs_eq : s = 1 - t := by linarith
                  rw [hs_eq]; ext <;> simp <;> ring
                rw [hrew]
                exact hCombo3Mem (convex_convexHull ℝ _)
                  (subset_convexHull ℝ _ (Or.inl rfl))
                  (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
                  (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
                  (by linarith) (mul_nonneg (le_of_lt hc₁_pos) hs)
                  (mul_nonneg (le_of_lt hc₁_pos) ht) (by nlinarith)
              have hIn₂ : a + c₂ • p_min.2 ∈ triHull2D T₂ := by
                rcases hp_min_mem.2 with ⟨s, t, hs, ht, hst, hz2_eq⟩
                rw [hHull₂, ← hz2_eq]
                have hrew : a + c₂ • (s • (u₂ - a) + t • (w₂ - a)) =
                    (1 - c₂) • a + (c₂ * s) • u₂ + (c₂ * t) • w₂ := by
                  have hs_eq : s = 1 - t := by linarith
                  rw [hs_eq]; ext <;> simp <;> ring
                rw [hrew]
                exact hCombo3Mem (convex_convexHull ℝ _)
                  (subset_convexHull ℝ _ (Or.inl rfl))
                  (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
                  (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
                  (by linarith) (mul_nonneg (le_of_lt hc₂_pos) hs)
                  (mul_nonneg (le_of_lt hc₂_pos) ht) (by nlinarith)
              have hInInter : a + c₁ • p_min.1 ∈ triHull2D T₁ ∩ triHull2D T₂ :=
                ⟨hIn₁, hc_eq.symm ▸ hIn₂⟩
              rw [hInter' T₁ hT₁ T₂ hT₂] at hInInter
              have hInterSet : tri2Verts T₁ ∩ tri2Verts T₂ = {a} := by
                rw [← hF₁_coe, ← hF₂_coe, ← Finset.coe_inter, hInter1, Finset.coe_singleton]
              rw [hInterSet, convexHull_singleton, Set.mem_singleton_iff] at hInInter
              have hsmul0 : c₁ • p_min.1 = 0 := by
                ext <;> [have := congrArg Prod.fst hInInter; have := congrArg Prod.snd hInInter] <;>
                  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at this ⊢ <;>
                  linarith
              exact hz1_ne ((smul_eq_zero.mp hsmul0).resolve_left (ne_of_gt hc₁_pos))
          let B₁₂ : ℝ := max (max ‖u₁ - a‖ ‖w₁ - a‖) (max ‖u₂ - a‖ ‖w₂ - a‖)
          have hB₁₂_nonneg : 0 ≤ B₁₂ :=
            le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
          let δ_cone : ℝ := min (1 / (2 * ‖n_in‖)) (μ₁₂ / (16 * (B₁₂ + 1) * ‖n_in‖))
          have hδ_cone_pos : 0 < δ_cone :=
            lt_min (div_pos one_pos (by linarith))
              (div_pos hμ_pos (mul_pos (by linarith) hn_pos))
          refine ⟨min (min δ_d1 δ_d2) δ_cone,
            lt_min (lt_min hδ_d1 hδ_d2) hδ_cone_pos,
            fun ε hε0 hεlt x₁ hx₁ x₂ hx₂ hBeq => ?_⟩
          have hε_d1 : ε < δ_d1 := lt_of_lt_of_le hεlt (le_trans (min_le_left _ _) (min_le_left _ _))
          have hε_d2 : ε < δ_d2 := lt_of_lt_of_le hεlt (le_trans (min_le_left _ _) (min_le_right _ _))
          have hε_cone1 : ε < 1 / (2 * ‖n_in‖) :=
            lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
          have hε_cone2 : ε < μ₁₂ / (16 * (B₁₂ + 1) * ‖n_in‖) :=
            lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_right _ _))
          have hDW₁ : det2D ((iapPertTri m_i (qwOf ε) T₁).2.1 - (iapPertTri m_i (qwOf ε) T₁).1)
              ((iapPertTri m_i (qwOf ε) T₁).2.2 - (iapPertTri m_i (qwOf ε) T₁).1) ≠ 0 := by
            have hp := hSgnT₁ ε hε0 hε_d1
            intro h0; dsimp only [iapPertTri, fOf] at h0 hp; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
          have hDW₂ : det2D ((iapPertTri m_i (qwOf ε) T₂).2.1 - (iapPertTri m_i (qwOf ε) T₂).1)
              ((iapPertTri m_i (qwOf ε) T₂).2.2 - (iapPertTri m_i (qwOf ε) T₂).1) ≠ 0 := by
            have hp := hSgnT₂ ε hε0 hε_d2
            intro h0; dsimp only [iapPertTri, fOf] at h0 hp; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
          let B₁ := triAff T₁ (iapPertTri m_i (qwOf ε) T₁)
          let B₂ := triAff T₂ (iapPertTri m_i (qwOf ε) T₂)
          have hB₁_v : ∀ v ∈ tri2Verts T₁, B₁ v = fOf ε v := by
            obtain ⟨h0, h1, h2⟩ := hTriAffVerts T₁ (iapPertTri m_i (qwOf ε) T₁) hDT₁
            intro v hv; rcases hv with rfl | rfl | rfl; exact h0; exact h1; exact h2
          have hB₂_v : ∀ v ∈ tri2Verts T₂, B₂ v = fOf ε v := by
            obtain ⟨h0, h1, h2⟩ := hTriAffVerts T₂ (iapPertTri m_i (qwOf ε) T₂) hDT₂
            intro v hv; rcases hv with rfl | rfl | rfl; exact h0; exact h1; exact h2
          let P₁ := (a, u₁, w₁)
          let P₂ := (a, u₂, w₂)
          obtain ⟨hα₁, hβ₁, hγ₁⟩ := (hTriHullIff P₁ hD₁_ne x₁).mp (hHull₁ ▸ hx₁)
          obtain ⟨hα₂, hβ₂, hγ₂⟩ := (hTriHullIff P₂ hD₂_ne x₂).mp (hHull₂ ▸ hx₂)
          have hx₁_rec := (hBaryReconstruct P₁ hD₁_ne x₁).symm
          have hx₂_rec := (hBaryReconstruct P₂ hD₂_ne x₂).symm
          have hB₁_x₁ : B₁ x₁ =
              bary0 P₁ x₁ • fOf ε a + bary1 P₁ x₁ • fOf ε u₁ + bary2 P₁ x₁ • fOf ε w₁ := by
            conv_lhs => rw [hx₁_rec]
            rw [hAffCombo3 B₁ a u₁ w₁ _ _ _ (by dsimp [bary0]; ring),
              hB₁_v a (hSet₁ ▸ Or.inl rfl),
              hB₁_v u₁ (hSet₁ ▸ Or.inr (Or.inl rfl)),
              hB₁_v w₁ (hSet₁ ▸ Or.inr (Or.inr rfl))]
          have hB₂_x₂ : B₂ x₂ =
              bary0 P₂ x₂ • fOf ε a + bary1 P₂ x₂ • fOf ε u₂ + bary2 P₂ x₂ • fOf ε w₂ := by
            conv_lhs => rw [hx₂_rec]
            rw [hAffCombo3 B₂ a u₂ w₂ _ _ _ (by dsimp [bary0]; ring),
              hB₂_v a (hSet₂ ▸ Or.inl rfl),
              hB₂_v u₂ (hSet₂ ▸ Or.inr (Or.inl rfl)),
              hB₂_v w₂ (hSet₂ ▸ Or.inr (Or.inr rfl))]
          let Λ₁ := bary1 P₁ x₁ + bary2 P₁ x₁
          let Λ₂ := bary1 P₂ x₂ + bary2 P₂ x₂
          rcases eq_or_lt_of_le (add_nonneg hβ₁ hγ₁) with hΛ₁0 | hΛ₁_pos
          · have hb1_0 : bary1 P₁ x₁ = 0 := by linarith
            have hb2_0 : bary2 P₁ x₁ = 0 := by linarith
            have hb0_1 : bary0 P₁ x₁ = 1 := by dsimp [bary0]; linarith
            have hx₁_a : x₁ = a := by
              rw [hx₁_rec, hb0_1, hb1_0, hb2_0]; simp [P₁]
            have hB₂_eq_a : B₂ x₂ = B₂ a := by
              calc B₂ x₂ = B₁ x₁ := hBeq.symm
                _ = B₁ a := by rw [hx₁_a]
                _ = fOf ε a := hB₁_v a (hSet₁ ▸ Or.inl rfl)
                _ = B₂ a := (hB₂_v a (hSet₂ ▸ Or.inl rfl)).symm
            have hx₂_a : x₂ = a := by
              have hinv := (hTriAffInv T₂ (iapPertTri m_i (qwOf ε) T₂) hDT₂ hDW₂).1
              calc x₂ = triAff (iapPertTri m_i (qwOf ε) T₂) T₂ (B₂ x₂) := (hinv x₂).symm
                _ = triAff (iapPertTri m_i (qwOf ε) T₂) T₂ (B₂ a) := by rw [hB₂_eq_a]
                _ = a := hinv a
            exact hx₁_a.trans hx₂_a.symm
          · rcases eq_or_lt_of_le (add_nonneg hβ₂ hγ₂) with hΛ₂0 | hΛ₂_pos
            · have hb1_0 : bary1 P₂ x₂ = 0 := by linarith
              have hb2_0 : bary2 P₂ x₂ = 0 := by linarith
              have hb0_1 : bary0 P₂ x₂ = 1 := by dsimp [bary0]; linarith
              have hx₂_a : x₂ = a := by
                rw [hx₂_rec, hb0_1, hb1_0, hb2_0]; simp [P₂]
              have hB₁_eq_a : B₁ x₁ = B₁ a := by
                calc B₁ x₁ = B₂ x₂ := hBeq
                  _ = B₂ a := by rw [hx₂_a]
                  _ = fOf ε a := hB₂_v a (hSet₂ ▸ Or.inl rfl)
                  _ = B₁ a := (hB₁_v a (hSet₁ ▸ Or.inl rfl)).symm
              have hx₁_a : x₁ = a := by
                have hinv := (hTriAffInv T₁ (iapPertTri m_i (qwOf ε) T₁) hDT₁ hDW₁).1
                calc x₁ = triAff (iapPertTri m_i (qwOf ε) T₁) T₁ (B₁ x₁) := (hinv x₁).symm
                  _ = triAff (iapPertTri m_i (qwOf ε) T₁) T₁ (B₁ a) := by rw [hB₁_eq_a]
                  _ = a := hinv a
              exact hx₁_a.trans hx₂_a.symm
            · exfalso
              let t₁ := bary2 P₁ x₁ / Λ₁
              let t₂ := bary2 P₂ x₂ / Λ₂
              have ht₁_0 : 0 ≤ t₁ := div_nonneg hγ₁ (le_of_lt hΛ₁_pos)
              have ht₁_1 : t₁ ≤ 1 := (div_le_one hΛ₁_pos).mpr (le_add_of_nonneg_left hβ₁)
              have ht₂_0 : 0 ≤ t₂ := div_nonneg hγ₂ (le_of_lt hΛ₂_pos)
              have ht₂_1 : t₂ ≤ 1 := (div_le_one hΛ₂_pos).mpr (le_add_of_nonneg_left hβ₂)
              let z₁ := (1 - t₁) • (u₁ - a) + t₁ • (w₁ - a)
              let z₂ := (1 - t₂) • (u₂ - a) + t₂ • (w₂ - a)
              let z₁' := (1 - t₁) • (fOf ε u₁ - fOf ε a) + t₁ • (fOf ε w₁ - fOf ε a)
              let z₂' := (1 - t₂) • (fOf ε u₂ - fOf ε a) + t₂ • (fOf ε w₂ - fOf ε a)
              have hz₁_S₁ : z₁ ∈ S₁ := ⟨1 - t₁, t₁, by linarith, ht₁_0, by ring, rfl⟩
              have hz₂_S₂ : z₂ ∈ S₂ := ⟨1 - t₂, t₂, by linarith, ht₂_0, by ring, rfl⟩
              have hμ_le : μ₁₂ ≤ gCone (z₁, z₂) := hp_min_le (z₁, z₂) ⟨hz₁_S₁, hz₂_S₂⟩
              have hz₁_norm : ‖z₁‖ ≤ B₁₂ := by
                have hu_le : ‖u₁ - a‖ ≤ B₁₂ := le_trans (le_max_left _ _) (le_max_left _ _)
                have hw_le : ‖w₁ - a‖ ≤ B₁₂ := le_trans (le_max_right _ _) (le_max_left _ _)
                calc ‖z₁‖ ≤ ‖(1 - t₁) • (u₁ - a)‖ + ‖t₁ • (w₁ - a)‖ := norm_add_le _ _
                  _ = (1 - t₁) * ‖u₁ - a‖ + t₁ * ‖w₁ - a‖ := by
                      rw [norm_smul, norm_smul,
                        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht₁_0]
                  _ ≤ (1 - t₁) * B₁₂ + t₁ * B₁₂ :=
                      add_le_add (mul_le_mul_of_nonneg_left hu_le (by linarith))
                        (mul_le_mul_of_nonneg_left hw_le ht₁_0)
                  _ = B₁₂ := by ring
              have hz₂_norm : ‖z₂‖ ≤ B₁₂ := by
                have hu_le : ‖u₂ - a‖ ≤ B₁₂ := le_trans (le_max_left _ _) (le_max_right _ _)
                have hw_le : ‖w₂ - a‖ ≤ B₁₂ := le_trans (le_max_right _ _) (le_max_right _ _)
                calc ‖z₂‖ ≤ ‖(1 - t₂) • (u₂ - a)‖ + ‖t₂ • (w₂ - a)‖ := norm_add_le _ _
                  _ = (1 - t₂) * ‖u₂ - a‖ + t₂ * ‖w₂ - a‖ := by
                      rw [norm_smul, norm_smul,
                        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht₂_0]
                  _ ≤ (1 - t₂) * B₁₂ + t₂ * B₁₂ :=
                      add_le_add (mul_le_mul_of_nonneg_left hu_le (by linarith))
                        (mul_le_mul_of_nonneg_left hw_le ht₂_0)
                  _ = B₁₂ := by ring
              let η := 2 * ε * ‖n_in‖
              have hη_le1 : η ≤ 1 := by
                have := (lt_div_iff₀ (by linarith : 0 < 2 * ‖n_in‖)).mp hε_cone1
                dsimp only [η]; linarith
              have hη_small : 4 * (B₁₂ + 1) * η < μ₁₂ / 2 := by
                have := (lt_div_iff₀ (mul_pos (by linarith : 0 < 16 * (B₁₂ + 1)) hn_pos)).mp hε_cone2
                dsimp only [η]; linarith
              have hPairShift : ∀ u v : ℝ × ℝ,
                  ‖(fOf ε u - fOf ε v) - (u - v)‖ ≤ η := by
                intro u v
                have hrew : (fOf ε u - fOf ε v) - (u - v) = (fOf ε u - u) - (fOf ε v - v) := by abel
                rw [hrew]
                calc ‖(fOf ε u - u) - (fOf ε v - v)‖
                    ≤ ‖fOf ε u - u‖ + ‖fOf ε v - v‖ := norm_sub_le _ _
                  _ ≤ ε * ‖n_in‖ + ε * ‖n_in‖ :=
                      add_le_add (hfOf_shift ε (le_of_lt hε0) u) (hfOf_shift ε (le_of_lt hε0) v)
                  _ = η := by dsimp [η]; ring
              have hz₁_diff : ‖z₁' - z₁‖ ≤ η := by
                have hrew : z₁' - z₁ =
                    (1 - t₁) • ((fOf ε u₁ - fOf ε a) - (u₁ - a)) +
                    t₁ • ((fOf ε w₁ - fOf ε a) - (w₁ - a)) := by
                  dsimp only [z₁', z₁]; ext <;> simp <;> ring
                rw [hrew]
                calc ‖(1 - t₁) • ((fOf ε u₁ - fOf ε a) - (u₁ - a)) +
                        t₁ • ((fOf ε w₁ - fOf ε a) - (w₁ - a))‖
                    ≤ (1 - t₁) * ‖(fOf ε u₁ - fOf ε a) - (u₁ - a)‖ +
                        t₁ * ‖(fOf ε w₁ - fOf ε a) - (w₁ - a)‖ := by
                      refine le_trans (norm_add_le _ _) ?_
                      rw [norm_smul, norm_smul,
                        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht₁_0]
                  _ ≤ (1 - t₁) * η + t₁ * η :=
                      add_le_add (mul_le_mul_of_nonneg_left (hPairShift u₁ a) (by linarith))
                        (mul_le_mul_of_nonneg_left (hPairShift w₁ a) ht₁_0)
                  _ = η := by ring
              have hz₂_diff : ‖z₂' - z₂‖ ≤ η := by
                have hrew : z₂' - z₂ =
                    (1 - t₂) • ((fOf ε u₂ - fOf ε a) - (u₂ - a)) +
                    t₂ • ((fOf ε w₂ - fOf ε a) - (w₂ - a)) := by
                  dsimp only [z₂', z₂]; ext <;> simp <;> ring
                rw [hrew]
                calc ‖(1 - t₂) • ((fOf ε u₂ - fOf ε a) - (u₂ - a)) +
                        t₂ • ((fOf ε w₂ - fOf ε a) - (w₂ - a))‖
                    ≤ (1 - t₂) * ‖(fOf ε u₂ - fOf ε a) - (u₂ - a)‖ +
                        t₂ * ‖(fOf ε w₂ - fOf ε a) - (w₂ - a)‖ := by
                      refine le_trans (norm_add_le _ _) ?_
                      rw [norm_smul, norm_smul,
                        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht₂_0]
                  _ ≤ (1 - t₂) * η + t₂ * η :=
                      add_le_add (mul_le_mul_of_nonneg_left (hPairShift u₂ a) (by linarith))
                        (mul_le_mul_of_nonneg_left (hPairShift w₂ a) ht₂_0)
                  _ = η := by ring
              have hz₁'_norm : ‖z₁'‖ ≤ B₁₂ + 1 := by
                linarith [norm_sub_norm_le z₁' z₁]
              have hz₂'_norm : ‖z₂'‖ ≤ B₁₂ + 1 := by
                linarith [norm_sub_norm_le z₂' z₂]
              have hg_diff : gCone (z₁, z₂) - gCone (z₁', z₂') ≤ 4 * (B₁₂ + 1) * η := by
                dsimp only [gCone]
                have hvec_rew : (‖z₂‖ • z₁ - ‖z₁‖ • z₂) - (‖z₂'‖ • z₁' - ‖z₁'‖ • z₂') =
                    ((‖z₂‖ - ‖z₂'‖) • z₁' + ‖z₂‖ • (z₁ - z₁')) +
                    ((‖z₁'‖ - ‖z₁‖) • z₂' + ‖z₁‖ • (z₂' - z₂)) := by
                  ext <;> simp <;> ring
                have h1 : ‖(‖z₂‖ - ‖z₂'‖) • z₁'‖ ≤ η * (B₁₂ + 1) := by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul (le_trans (abs_norm_sub_norm_le z₂ z₂')
                    (by rw [norm_sub_rev]; exact hz₂_diff)) hz₁'_norm (norm_nonneg _) (by dsimp [η]; positivity)
                have h2 : ‖‖z₂‖ • (z₁ - z₁')‖ ≤ (B₁₂ + 1) * η := by
                  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev]
                  exact mul_le_mul (by linarith) hz₁_diff (norm_nonneg _) (by linarith)
                have h3 : ‖(‖z₁'‖ - ‖z₁‖) • z₂'‖ ≤ η * (B₁₂ + 1) := by
                  rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul (le_trans (abs_norm_sub_norm_le z₁' z₁) hz₁_diff)
                    hz₂'_norm (norm_nonneg _) (by dsimp [η]; positivity)
                have h4 : ‖‖z₁‖ • (z₂' - z₂)‖ ≤ (B₁₂ + 1) * η := by
                  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
                  exact mul_le_mul (by linarith) hz₂_diff (norm_nonneg _) (by linarith)
                calc ‖‖z₂‖ • z₁ - ‖z₁‖ • z₂‖ - ‖‖z₂'‖ • z₁' - ‖z₁'‖ • z₂'‖
                    ≤ ‖(‖z₂‖ • z₁ - ‖z₁‖ • z₂) - (‖z₂'‖ • z₁' - ‖z₁'‖ • z₂')‖ :=
                      norm_sub_norm_le _ _
                  _ = ‖((‖z₂‖ - ‖z₂'‖) • z₁' + ‖z₂‖ • (z₁ - z₁')) +
                        ((‖z₁'‖ - ‖z₁‖) • z₂' + ‖z₁‖ • (z₂' - z₂))‖ := by rw [hvec_rew]
                  _ ≤ (‖(‖z₂‖ - ‖z₂'‖) • z₁'‖ + ‖‖z₂‖ • (z₁ - z₁')‖) +
                        (‖(‖z₁'‖ - ‖z₁‖) • z₂'‖ + ‖‖z₁‖ • (z₂' - z₂)‖) :=
                      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) (norm_add_le _ _))
                  _ ≤ 4 * (B₁₂ + 1) * η := by linarith
              have hg'_pos : 0 < gCone (z₁', z₂') := by linarith
              have hCollinZ : Λ₁ • z₁' = Λ₂ • z₂' := by
                have hL1 : Λ₁ • z₁' = B₁ x₁ - fOf ε a := by
                  have hne1 : Λ₁ ≠ 0 := ne_of_gt hΛ₁_pos
                  have h1mt : 1 - t₁ = bary1 P₁ x₁ / Λ₁ := by
                    dsimp only [t₁, Λ₁]; field_simp [hne1]; ring
                  rw [hB₁_x₁]
                  dsimp only [z₁', bary0]
                  rw [h1mt]
                  have hmul1 : Λ₁ * (bary1 P₁ x₁ / Λ₁) = bary1 P₁ x₁ := mul_div_cancel₀ _ hne1
                  have hmul2 : Λ₁ * t₁ = bary2 P₁ x₁ := mul_div_cancel₀ _ hne1
                  rw [smul_add, smul_smul, smul_smul, hmul1, hmul2]
                  ext <;> simp <;> ring
                have hL2 : Λ₂ • z₂' = B₂ x₂ - fOf ε a := by
                  have hne2 : Λ₂ ≠ 0 := ne_of_gt hΛ₂_pos
                  have h1mt : 1 - t₂ = bary1 P₂ x₂ / Λ₂ := by
                    dsimp only [t₂, Λ₂]; field_simp [hne2]; ring
                  rw [hB₂_x₂]
                  dsimp only [z₂', bary0]
                  rw [h1mt]
                  have hmul1 : Λ₂ * (bary1 P₂ x₂ / Λ₂) = bary1 P₂ x₂ := mul_div_cancel₀ _ hne2
                  have hmul2 : Λ₂ * t₂ = bary2 P₂ x₂ := mul_div_cancel₀ _ hne2
                  rw [smul_add, smul_smul, smul_smul, hmul1, hmul2]
                  ext <;> simp <;> ring
                rw [hL1, hL2, hBeq]
              have hNormRel : Λ₁ * ‖z₁'‖ = Λ₂ * ‖z₂'‖ := by
                have h := congrArg norm hCollinZ
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hΛ₁_pos),
                  Real.norm_of_nonneg (le_of_lt hΛ₂_pos)] at h
                exact h
              have hZeroComb : Λ₁ • (‖z₂'‖ • z₁' - ‖z₁'‖ • z₂') = 0 := by
                calc Λ₁ • (‖z₂'‖ • z₁' - ‖z₁'‖ • z₂')
                    = ‖z₂'‖ • (Λ₁ • z₁') - (Λ₁ * ‖z₁'‖) • z₂' := by
                      rw [smul_sub, smul_comm Λ₁ ‖z₂'‖ z₁', mul_smul]
                  _ = ‖z₂'‖ • (Λ₂ • z₂') - (Λ₂ * ‖z₂'‖) • z₂' := by
                      rw [hCollinZ, hNormRel]
                  _ = 0 := by rw [← mul_smul, mul_comm ‖z₂'‖ Λ₂, sub_self]
              have hVec0 : ‖z₂'‖ • z₁' - ‖z₁'‖ • z₂' = 0 :=
                (smul_eq_zero.mp hZeroComb).resolve_left (ne_of_gt hΛ₁_pos)
              have hg'0 : gCone (z₁', z₂') = 0 := by dsimp only [gCone]; rw [hVec0, norm_zero]
              linarith
        · 
          rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hInter2⟩
          have ha_mem : a ∈ F₁ ∩ F₂ := by rw [hInter2]; simp
          have hb_mem : b ∈ F₁ ∩ F₂ := by rw [hInter2]; simp
          have ha₁ : a ∈ F₁ := (Finset.mem_inter.mp ha_mem).1
          have ha₂ : a ∈ F₂ := (Finset.mem_inter.mp ha_mem).2
          have hb₁_er : b ∈ F₁.erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, (Finset.mem_inter.mp hb_mem).1⟩
          have hb₂_er : b ∈ F₂.erase a :=
            Finset.mem_erase.mpr ⟨hab.symm, (Finset.mem_inter.mp hb_mem).2⟩
          have hEr₁_card : ((F₁.erase a).erase b).card = 1 := by
            rw [Finset.card_erase_of_mem hb₁_er, Finset.card_erase_of_mem ha₁, hF₁_card]
          have hEr₂_card : ((F₂.erase a).erase b).card = 1 := by
            rw [Finset.card_erase_of_mem hb₂_er, Finset.card_erase_of_mem ha₂, hF₂_card]
          rcases Finset.card_eq_one.mp hEr₁_card with ⟨c₁, hEr₁⟩
          rcases Finset.card_eq_one.mp hEr₂_card with ⟨c₂, hEr₂⟩
          have hF₁_eq : F₁ = {a, b, c₁} := by
            rw [← Finset.insert_erase ha₁, ← Finset.insert_erase hb₁_er, hEr₁]
          have hF₂_eq : F₂ = {a, b, c₂} := by
            rw [← Finset.insert_erase ha₂, ← Finset.insert_erase hb₂_er, hEr₂]
          have hSet₁ : tri2Verts T₁ = ({a, b, c₁} : Set (ℝ × ℝ)) := by
            rw [← hF₁_coe, hF₁_eq]; simp
          have hSet₂ : tri2Verts T₂ = ({a, b, c₂} : Set (ℝ × ℝ)) := by
            rw [← hF₂_coe, hF₂_eq]; simp
          have hHull₁ : triHull2D T₁ = triHull2D (a, b, c₁) := by
            unfold triHull2D; change convexHull ℝ (tri2Verts T₁) = _; rw [hSet₁]
          have hHull₂ : triHull2D T₂ = triHull2D (a, b, c₂) := by
            unfold triHull2D; change convexHull ℝ (tri2Verts T₂) = _; rw [hSet₂]
          let D₁ := det2D (b - a) (c₁ - a)
          let D₂ := det2D (b - a) (c₂ - a)
          have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
          have hD₁_ne : D₁ ≠ 0 := by
            intro h0
            refine hDT₁ (hZeroDetOfCollin (b - a) a T₁ hba_ne ?_)
            intro v hv; rw [hSet₁] at hv
            rcases hv with h | h | h <;> rw [h]
            · unfold det2D; simp
            · unfold det2D; simp; ring
            · exact h0
          have hD₂_ne : D₂ ≠ 0 := by
            intro h0
            refine hDT₂ (hZeroDetOfCollin (b - a) a T₂ hba_ne ?_)
            intro v hv; rw [hSet₂] at hv
            rcases hv with h | h | h <;> rw [h]
            · unfold det2D; simp
            · unfold det2D; simp; ring
            · exact h0
          have hOppSign : D₁ * D₂ < 0 := by
            by_contra hnot_lt
            have hge : 0 ≤ D₁ * D₂ := not_lt.mp hnot_lt
            have hgt : 0 < D₁ * D₂ :=
              lt_of_le_of_ne hge (mul_ne_zero hD₁_ne hD₂_ne).symm
            let σ : ℝ := if 0 < D₁ then 1 else -1
            have hσ_D₁ : 0 < σ * D₁ := by
              dsimp only [σ]; split_ifs with hpos
              · linarith
              · have hneg : D₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD₁_ne
                linarith
            have hσ_D₂ : 0 < σ * D₂ := by
              dsimp only [σ]; split_ifs with hpos
              · nlinarith
              · have hneg : D₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD₁_ne
                nlinarith
            have hσ_ne : σ ≠ 0 := by
              dsimp only [σ]; split_ifs <;> norm_num
            let nab : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
            let Lab : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
            have hLab_pos : 0 < Lab := hSqPos (b - a) hba_ne
            let G₁ : ℝ := σ * Lab / D₁
            let G₂ : ℝ := σ * Lab / D₂
            have hG₁_pos : 0 < G₁ := by
              dsimp only [G₁]
              have : 0 < (σ * Lab) * D₁ := by nlinarith
              exact (div_pos_iff.mpr (by
                rcases lt_or_gt_of_ne hD₁_ne with hlt | hgt'
                · exact Or.inr ⟨by nlinarith, hlt⟩
                · exact Or.inl ⟨by nlinarith, hgt'⟩))
            have hG₂_pos : 0 < G₂ := by
              dsimp only [G₂]
              exact (div_pos_iff.mpr (by
                rcases lt_or_gt_of_ne hD₂_ne with hlt | hgt'
                · exact Or.inr ⟨by nlinarith, hlt⟩
                · exact Or.inl ⟨by nlinarith, hgt'⟩))
            let K₁ := σ * det2D nab (c₁ - a) / D₁
            let K₂ := σ * det2D nab (c₂ - a) / D₂
            let M_rate := max (|K₁| + G₁) (|K₂| + G₂) + 1
            have hM_pos : 0 < M_rate := by
              dsimp only [M_rate]; linarith [abs_nonneg K₁, le_max_left (|K₁| + G₁) (|K₂| + G₂)]
            let η : ℝ := 1 / (4 * M_rate)
            have hη_pos : 0 < η := div_pos one_pos (by linarith)
            have hη_mul : η * M_rate = 1 / 4 := by
              dsimp only [η]; field_simp [ne_of_gt hM_pos]
            let p_η : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b + (η * σ) • nab
            have hp_in₁ : p_η ∈ triHull2D T₁ := by
              rw [hHull₁, hTriHullIff (a, b, c₁) hD₁_ne]
              have hb1_eq : bary1 (a, b, c₁) p_η = 1 / 2 + η * K₁ := by
                dsimp only [bary1, p_η, K₁]
                rw [div_eq_iff hD₁_ne, add_mul, mul_assoc η, div_mul_cancel₀ _ hD₁_ne]
                dsimp only [D₁]; unfold det2D; simp; ring
              have hb2_eq : bary2 (a, b, c₁) p_η = η * G₁ := by
                dsimp only [bary2, p_η, G₁, D₁, nab, Lab]
                rw [div_eq_iff hD₁_ne, mul_div_assoc', div_mul_cancel₀ _ hD₁_ne]
                unfold det2D; simp; ring
              have hK1_abs : η * |K₁| + η * G₁ < 1 / 4 := by
                have hle : |K₁| + G₁ < M_rate := by
                  dsimp only [M_rate]; linarith [le_max_left (|K₁| + G₁) (|K₂| + G₂)]
                calc η * |K₁| + η * G₁ = η * (|K₁| + G₁) := by ring
                  _ < η * M_rate := mul_lt_mul_of_pos_left hle hη_pos
                  _ = 1 / 4 := hη_mul
              have hnegK1 : -|K₁| ≤ K₁ := neg_abs_le K₁
              have hleK1 : K₁ ≤ |K₁| := le_abs_self K₁
              refine ⟨?_, ?_, by rw [hb2_eq]; exact mul_nonneg (le_of_lt hη_pos) (le_of_lt hG₁_pos)⟩
              · dsimp only [bary0]; rw [hb1_eq, hb2_eq]; nlinarith
              · rw [hb1_eq]; nlinarith
            have hp_in₂ : p_η ∈ triHull2D T₂ := by
              rw [hHull₂, hTriHullIff (a, b, c₂) hD₂_ne]
              have hb1_eq : bary1 (a, b, c₂) p_η = 1 / 2 + η * K₂ := by
                dsimp only [bary1, p_η, K₂]
                rw [div_eq_iff hD₂_ne, add_mul, mul_assoc η, div_mul_cancel₀ _ hD₂_ne]
                dsimp only [D₂]; unfold det2D; simp; ring
              have hb2_eq : bary2 (a, b, c₂) p_η = η * G₂ := by
                dsimp only [bary2, p_η, G₂, D₂, nab, Lab]
                rw [div_eq_iff hD₂_ne, mul_div_assoc', div_mul_cancel₀ _ hD₂_ne]
                unfold det2D; simp; ring
              have hK2_abs : η * |K₂| + η * G₂ < 1 / 4 := by
                have hle : |K₂| + G₂ < M_rate := by
                  dsimp only [M_rate]; linarith [le_max_right (|K₁| + G₁) (|K₂| + G₂)]
                calc η * |K₂| + η * G₂ = η * (|K₂| + G₂) := by ring
                  _ < η * M_rate := mul_lt_mul_of_pos_left hle hη_pos
                  _ = 1 / 4 := hη_mul
              have hnegK2 : -|K₂| ≤ K₂ := neg_abs_le K₂
              have hleK2 : K₂ ≤ |K₂| := le_abs_self K₂
              refine ⟨?_, ?_, by rw [hb2_eq]; exact mul_nonneg (le_of_lt hη_pos) (le_of_lt hG₂_pos)⟩
              · dsimp only [bary0]; rw [hb1_eq, hb2_eq]; nlinarith
              · rw [hb1_eq]; nlinarith
            have hp_inter : p_η ∈ triHull2D T₁ ∩ triHull2D T₂ := ⟨hp_in₁, hp_in₂⟩
            rw [hInter' T₁ hT₁ T₂ hT₂] at hp_inter
            have hInterSet : tri2Verts T₁ ∩ tri2Verts T₂ = {a, b} := by
              rw [← hF₁_coe, ← hF₂_coe, ← Finset.coe_inter, hInter2]; simp
            rw [hInterSet] at hp_inter
            have hp_seg : p_η ∈ segment ℝ a b := by
              refine convexHull_min ?_ (convex_segment a b) hp_inter
              intro z hz; rcases hz with h | h <;> rw [h]
              · exact left_mem_segment ℝ a b
              · exact right_mem_segment ℝ a b
            rcases hp_seg with ⟨u, v, _, _, huv, hp_ab⟩
            have hdet0 : det2D (b - a) (p_η - a) = 0 := by
              rw [← hp_ab, show u = 1 - v by linarith]
              unfold det2D; simp; ring
            have hdet_val : det2D (b - a) (p_η - a) = η * σ * Lab := by
              dsimp only [p_η, nab, Lab]; unfold det2D; simp; ring
            rw [hdet_val] at hdet0
            exact (mul_ne_zero (mul_ne_zero (ne_of_gt hη_pos) hσ_ne) (ne_of_gt hLab_pos)) hdet0
          obtain ⟨δ_s1, hδ_s1, hSgn1⟩ := hSignDetPert a b c₁ hD₁_ne
          obtain ⟨δ_s2, hδ_s2, hSgn2⟩ := hSignDetPert a b c₂ hD₂_ne
          refine ⟨min δ_d1 (min δ_s1 δ_s2),
            lt_min hδ_d1 (lt_min hδ_s1 hδ_s2),
            fun ε hε0 hεlt x₁ hx₁ x₂ hx₂ hBeq => ?_⟩
          have hε_d1 : ε < δ_d1 := lt_of_lt_of_le hεlt (min_le_left _ _)
          have hε_s1 : ε < δ_s1 := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
          have hε_s2 : ε < δ_s2 := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_right _ _))
          have hDW₁ : det2D ((iapPertTri m_i (qwOf ε) T₁).2.1 - (iapPertTri m_i (qwOf ε) T₁).1)
              ((iapPertTri m_i (qwOf ε) T₁).2.2 - (iapPertTri m_i (qwOf ε) T₁).1) ≠ 0 := by
            have hp := hSgnT₁ ε hε0 hε_d1
            intro h0; dsimp only [iapPertTri, fOf] at h0 hp; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
          let D₁' := det2D (fOf ε b - fOf ε a) (fOf ε c₁ - fOf ε a)
          let D₂' := det2D (fOf ε b - fOf ε a) (fOf ε c₂ - fOf ε a)
          have hp1 := hSgn1 ε hε0 hε_s1
          have hp2 := hSgn2 ε hε0 hε_s2
          have hOpp' : D₁' * D₂' < 0 := by
            have h4 : (D₁ * D₁') * (D₂ * D₂') = (D₁ * D₂) * (D₁' * D₂') := by ring
            have hpos4 : 0 < (D₁ * D₁') * (D₂ * D₂') := mul_pos hp1 hp2
            rw [h4] at hpos4
            nlinarith
          have hD₁'_ne : D₁' ≠ 0 := fun h0 => by rw [h0, zero_mul] at hOpp'; exact lt_irrefl 0 hOpp'
          let B₁ := triAff T₁ (iapPertTri m_i (qwOf ε) T₁)
          let B₂ := triAff T₂ (iapPertTri m_i (qwOf ε) T₂)
          have hB₁_v : ∀ v ∈ tri2Verts T₁, B₁ v = fOf ε v := by
            obtain ⟨h0, h1, h2⟩ := hTriAffVerts T₁ (iapPertTri m_i (qwOf ε) T₁) hDT₁
            intro v hv; rcases hv with rfl | rfl | rfl; exact h0; exact h1; exact h2
          have hB₂_v : ∀ v ∈ tri2Verts T₂, B₂ v = fOf ε v := by
            obtain ⟨h0, h1, h2⟩ := hTriAffVerts T₂ (iapPertTri m_i (qwOf ε) T₂) hDT₂
            intro v hv; rcases hv with rfl | rfl | rfl; exact h0; exact h1; exact h2
          let P₁ := (a, b, c₁)
          let P₂ := (a, b, c₂)
          obtain ⟨hα₁, hβ₁, hγ₁⟩ := (hTriHullIff P₁ hD₁_ne x₁).mp (hHull₁ ▸ hx₁)
          obtain ⟨hα₂, hβ₂, hγ₂⟩ := (hTriHullIff P₂ hD₂_ne x₂).mp (hHull₂ ▸ hx₂)
          have hx₁_rec := (hBaryReconstruct P₁ hD₁_ne x₁).symm
          have hx₂_rec := (hBaryReconstruct P₂ hD₂_ne x₂).symm
          have hB₁_x₁ : B₁ x₁ =
              bary0 P₁ x₁ • fOf ε a + bary1 P₁ x₁ • fOf ε b + bary2 P₁ x₁ • fOf ε c₁ := by
            conv_lhs => rw [hx₁_rec]
            rw [hAffCombo3 B₁ a b c₁ _ _ _ (by dsimp [bary0]; ring),
              hB₁_v a (hSet₁ ▸ Or.inl rfl),
              hB₁_v b (hSet₁ ▸ Or.inr (Or.inl rfl)),
              hB₁_v c₁ (hSet₁ ▸ Or.inr (Or.inr rfl))]
          have hB₂_x₂ : B₂ x₂ =
              bary0 P₂ x₂ • fOf ε a + bary1 P₂ x₂ • fOf ε b + bary2 P₂ x₂ • fOf ε c₂ := by
            conv_lhs => rw [hx₂_rec]
            rw [hAffCombo3 B₂ a b c₂ _ _ _ (by dsimp [bary0]; ring),
              hB₂_v a (hSet₂ ▸ Or.inl rfl),
              hB₂_v b (hSet₂ ▸ Or.inr (Or.inl rfl)),
              hB₂_v c₂ (hSet₂ ▸ Or.inr (Or.inr rfl))]
          have hDetEq : bary2 P₁ x₁ * D₁' = bary2 P₂ x₂ * D₂' := by
            have hL1 : det2D (fOf ε b - fOf ε a) (B₁ x₁ - fOf ε a) = bary2 P₁ x₁ * D₁' := by
              rw [hB₁_x₁]; dsimp only [bary0, D₁']; unfold det2D; simp; ring
            have hL2 : det2D (fOf ε b - fOf ε a) (B₂ x₂ - fOf ε a) = bary2 P₂ x₂ * D₂' := by
              rw [hB₂_x₂]; dsimp only [bary0, D₂']; unfold det2D; simp; ring
            rw [← hL1, ← hL2, hBeq]
          have hγ₂_0 : bary2 P₂ x₂ = 0 := by
            by_contra hne2
            have hγ₂_pos : 0 < bary2 P₂ x₂ := lt_of_le_of_ne hγ₂ (Ne.symm hne2)
            have hmul : (bary2 P₁ x₁ * D₁') * D₁' = bary2 P₂ x₂ * (D₁' * D₂') := by
              linear_combination D₁' * hDetEq
            have hnonneg : 0 ≤ (bary2 P₁ x₁ * D₁') * D₁' := by
              have : (bary2 P₁ x₁ * D₁') * D₁' = bary2 P₁ x₁ * (D₁' ^ 2) := by ring
              rw [this]
              exact mul_nonneg hγ₁ (sq_nonneg D₁')
            nlinarith
          have hx₂_ab : x₂ = bary0 P₂ x₂ • a + bary1 P₂ x₂ • b := by
            conv_lhs => rw [hx₂_rec]
            dsimp only [P₂]
            rw [hγ₂_0, zero_smul, add_zero]
          have hB₁_x₂ : B₁ x₂ = B₂ x₂ := by
            rw [hB₂_x₂, hγ₂_0, zero_smul, add_zero]
            conv_lhs => rw [hx₂_ab]
            have hsum2 : bary0 P₂ x₂ + bary1 P₂ x₂ + 0 = 1 := by
              dsimp only [bary0]; linarith
            have hcomb := hAffCombo3 B₁ a b c₁ (bary0 P₂ x₂) (bary1 P₂ x₂) 0 hsum2
            simp only [zero_smul, add_zero] at hcomb
            rw [hcomb, hB₁_v a (hSet₁ ▸ Or.inl rfl), hB₁_v b (hSet₁ ▸ Or.inr (Or.inl rfl))]
          have hB₁_eq : B₁ x₁ = B₁ x₂ := hBeq.trans hB₁_x₂.symm
          have hinv := (hTriAffInv T₁ (iapPertTri m_i (qwOf ε) T₁) hDT₁ hDW₁).1
          calc x₁ = triAff (iapPertTri m_i (qwOf ε) T₁) T₁ (B₁ x₁) := (hinv x₁).symm
            _ = triAff (iapPertTri m_i (qwOf ε) T₁) T₁ (B₁ x₂) := by rw [hB₁_eq]
            _ = x₂ := hinv x₂
        · 
          have hEq₁ : F₁ ∩ F₂ = F₁ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have hEq₂ : F₁ ∩ F₂ = F₂ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hVertEq : tri2Verts T₁ = tri2Verts T₂ := by
            rw [← hF₁_coe, ← hF₂_coe, ← hEq₁, hEq₂]
          have hT_eq : T₁ = T₂ := by
            rcases List.mem_iff_getElem.mp hT₁ with ⟨k₁, hk₁, rfl⟩
            rcases List.mem_iff_getElem.mp hT₂ with ⟨k₂, hk₂, rfl⟩
            by_cases hk : k₁ = k₂
            · subst hk; rfl
            · exact absurd hVertEq (hDistVerts' ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ (Fin.ne_of_val_ne hk))
          refine ⟨δ_d1, hδ_d1, fun ε hε0 hεlt x₁ _ x₂ _ hBeq => ?_⟩
          subst hT_eq
          have hDW₁ : det2D ((iapPertTri m_i (qwOf ε) T₁).2.1 - (iapPertTri m_i (qwOf ε) T₁).1)
              ((iapPertTri m_i (qwOf ε) T₁).2.2 - (iapPertTri m_i (qwOf ε) T₁).1) ≠ 0 := by
            have hp := hSgnT₁ ε hε0 hεlt
            intro h0; dsimp only [iapPertTri, fOf] at h0 hp; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
          have hinv := (hTriAffInv T₁ (iapPertTri m_i (qwOf ε) T₁) hDT₁ hDW₁).1
          calc x₁ = triAff (iapPertTri m_i (qwOf ε) T₁) T₁
                (triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₁) := (hinv x₁).symm
            _ = triAff (iapPertTri m_i (qwOf ε) T₁) T₁
                (triAff T₁ (iapPertTri m_i (qwOf ε) T₁) x₂) := by rw [hBeq]
            _ = x₂ := hinv x₂)
      exact ⟨δ_in, hδ_in, fun ε hε0 hεlt T₂ hT₂ => hInner ε hε0 hεlt T₂ hT₂⟩)
    exact ⟨δ₄, hδ₄, fun ε hε0 hεlt T₁ hT₁ => hOuter ε hε0 hεlt T₁ hT₁⟩

  
  obtain ⟨δ₁, hδ₁, hSpecUQ⟩ := hThreshUQ
  obtain ⟨δ₂, hδ₂, hSpecDet⟩ := hThreshDet
  obtain ⟨δ₃, hδ₃, hSpecVert⟩ := hThreshVert
  obtain ⟨δ₄, hδ₄, hSpecPair⟩ := hThreshPairInj

  let δ_all : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ_all_pos : 0 < δ_all := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  let ε₀ : ℝ := δ_all / 2
  have hε₀_pos : 0 < ε₀ := half_pos hδ_all_pos
  have hε₀_lt : ε₀ < δ_all := half_lt_self hδ_all_pos
  have hε₀_1 : ε₀ < δ₁ := lt_of_lt_of_le hε₀_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε₀_2 : ε₀ < δ₂ := lt_of_lt_of_le hε₀_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε₀_3 : ε₀ < δ₃ := lt_of_lt_of_le hε₀_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε₀_4 : ε₀ < δ₄ := lt_of_lt_of_le hε₀_lt (le_trans (min_le_right _ _) (min_le_right _ _))

  let q_w : ℝ × ℝ := qwOf ε₀
  let f : ℝ × ℝ → ℝ × ℝ := iapPertVert m_i q_w
  have hqw_UQ : q_w ∈ U_Q := hSpecUQ ε₀ hε₀_pos hε₀_1
  have hDet_new : 0 < det2D (q_next - q_i) (q_w - q_i) := by
    have hEq : det2D (q_next - q_i) (q_w - q_i) = ε₀ * S_i := by
      dsimp only [q_w, qwOf, m_i, n_in, S_i, v_i]
      unfold det2D; simp; ring
    rw [hEq]
    exact mul_pos hε₀_pos hSi_pos
  have hDet_map : ∀ T ∈ pTris',
      0 < det2D ((iapPertTri m_i q_w T).2.1 - (iapPertTri m_i q_w T).1)
                ((iapPertTri m_i q_w T).2.2 - (iapPertTri m_i q_w T).1) :=
    hSpecDet ε₀ hε₀_pos hε₀_2
  have hInjVert : Set.InjOn f V_set := hSpecVert ε₀ hε₀_pos hε₀_3
  have hPairInj : ∀ T₁ ∈ pTris', ∀ T₂ ∈ pTris',
      ∀ x₁ ∈ triHull2D T₁, ∀ x₂ ∈ triHull2D T₂,
        triAff T₁ (iapPertTri m_i q_w T₁) x₁ =
        triAff T₂ (iapPertTri m_i q_w T₂) x₂ → x₁ = x₂ :=
    hSpecPair ε₀ hε₀_pos hε₀_4

  let F_pert : ℝ × ℝ → ℝ × ℝ := fun x =>
    match pTris'.find? (fun T => decide (x ∈ triHull2D T)) with
    | some T => triAff T (iapPertTri m_i q_w T) x
    | none => x

  have hFEqOn : ∀ T ∈ pTris',
      Set.EqOn F_pert (triAff T (iapPertTri m_i q_w T)) (triHull2D T) := by
    intro T hT x hx
    dsimp only [F_pert]
    cases hFind : pTris'.find? (fun P => decide (x ∈ triHull2D P)) with
    | none =>
      exfalso
      have hNone := (List.find?_eq_none.mp hFind) T hT
      exact hNone (decide_eq_true hx)
    | some T₀ =>
      have hT₀_mem : T₀ ∈ pTris' := List.mem_of_find?_eq_some hFind
      have hdec := List.find?_some hFind
      have hx_T₀ : x ∈ triHull2D T₀ := of_decide_eq_true hdec
      have hx_inter : x ∈ convexHull ℝ (tri2Verts T₀ ∩ tri2Verts T) := by
        rw [← hInter' T₀ hT₀_mem T hT]
        exact ⟨hx_T₀, hx⟩
      let B₀ := triAff T₀ (iapPertTri m_i q_w T₀)
      let B := triAff T (iapPertTri m_i q_w T)
      have hDT₀ := ne_of_gt (hDet' T₀ hT₀_mem)
      have hDT := ne_of_gt (hDet' T hT)
      have hB₀_v : ∀ v ∈ tri2Verts T₀, B₀ v = f v := by
        obtain ⟨h0, h1, h2⟩ := hTriAffVerts T₀ (iapPertTri m_i q_w T₀) hDT₀
        intro v hv; rcases hv with rfl | rfl | rfl; exact h0; exact h1; exact h2
      have hB_v : ∀ v ∈ tri2Verts T, B v = f v := by
        obtain ⟨h0, h1, h2⟩ := hTriAffVerts T (iapPertTri m_i q_w T) hDT
        intro v hv; rcases hv with rfl | rfl | rfl; exact h0; exact h1; exact h2
      suffices hEqSet : x ∈ {z : ℝ × ℝ | B₀ z = B z} from hEqSet
      refine convexHull_min ?_ ?_ hx_inter
      · intro v hv
        exact (hB₀_v v hv.1).trans (hB_v v hv.2).symm
      · intro z₁ hz₁ z₂ hz₂ a b _ _ hab
        have h1 : B₀ (a • z₁ + b • z₂) = a • B₀ z₁ + b • B₀ z₂ := by
          simpa only [zero_smul, add_zero] using hAffCombo3 B₀ z₁ z₂ 0 a b 0 (by linarith)
        have h2 : B (a • z₁ + b • z₂) = a • B z₁ + b • B z₂ := by
          simpa only [zero_smul, add_zero] using hAffCombo3 B z₁ z₂ 0 a b 0 (by linarith)
        change B₀ (a • z₁ + b • z₂) = B (a • z₁ + b • z₂)
        rw [h1, h2]
        have he1 : B₀ z₁ = B z₁ := hz₁
        have he2 : B₀ z₂ = B z₂ := hz₂
        rw [he1, he2]

  have hContF : ContinuousOn F_pert C := by
    have hListCont : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ T ∈ L, T ∈ pTris') →
        ContinuousOn F_pert {p : ℝ × ℝ | ∃ T ∈ L, p ∈ triHull2D T} := by
      intro L hSubL
      induction L with
      | nil =>
        have : {p : ℝ × ℝ | ∃ T ∈ ([] : List _), p ∈ triHull2D T} = ∅ := by ext; simp
        rw [this]; exact continuousOn_empty _
      | cons T Ts ih =>
        have hUnion : {p : ℝ × ℝ | ∃ P ∈ T :: Ts, p ∈ triHull2D P} =
            triHull2D T ∪ {p : ℝ × ℝ | ∃ P ∈ Ts, p ∈ triHull2D P} := by
          ext p; simp [List.mem_cons, exists_eq_or_imp]
        have hClosedRest : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
            (∀ P ∈ M, P ∈ pTris') →
            IsClosed {p : ℝ × ℝ | ∃ P ∈ M, p ∈ triHull2D P} := by
          intro M hSubM
          induction M with
          | nil =>
            have : {p : ℝ × ℝ | ∃ P ∈ ([] : List _), p ∈ triHull2D P} = ∅ := by ext; simp
            rw [this]; exact isClosed_empty
          | cons P Ps ihM =>
            have : {p : ℝ × ℝ | ∃ R ∈ P :: Ps, p ∈ triHull2D R} =
                triHull2D P ∪ {p : ℝ × ℝ | ∃ R ∈ Ps, p ∈ triHull2D R} := by
              ext p; simp [List.mem_cons, exists_eq_or_imp]
            rw [this]
            exact (hCompTri P (ne_of_gt (hDet' P (hSubM P List.mem_cons_self)))).isClosed.union
              (ihM (fun R hR => hSubM R (List.mem_cons_of_mem P hR)))
        have hT_mem : T ∈ pTris' := hSubL T List.mem_cons_self
        have hContT : ContinuousOn F_pert (triHull2D T) :=
          ((triAff T (iapPertTri m_i q_w T)).continuous_of_finiteDimensional.continuousOn).congr
            (hFEqOn T hT_mem)
        rw [hUnion]
        exact hContT.union_of_isClosed
          (ih (fun P hP => hSubL P (List.mem_cons_of_mem T hP)))
          (hCompTri T (ne_of_gt (hDet' T hT_mem))).isClosed
          (hClosedRest Ts (fun P hP => hSubL P (List.mem_cons_of_mem T hP)))
    rw [hCovC]
    exact hListCont pTris' (fun _ h => h)

  have hInjF : Set.InjOn F_pert C := by
    intro x₁ hx₁ x₂ hx₂ hFeq
    rw [hCovC] at hx₁ hx₂
    rcases hx₁ with ⟨T₁, hT₁, hx₁_T⟩
    rcases hx₂ with ⟨T₂, hT₂, hx₂_T⟩
    rw [hFEqOn T₁ hT₁ hx₁_T, hFEqOn T₂ hT₂ hx₂_T] at hFeq
    exact hPairInj T₁ hT₁ T₂ hT₂ x₁ hx₁_T x₂ hx₂_T hFeq

  have hTriB : ∀ T ∈ pTris',
      (∃ B : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        Set.EqOn F_pert B (triHull2D T) ∧
        ∀ v ∈ tri2Verts T, B v = iapPertVert m_i q_w v) ∧
      F_pert '' (triHull2D T) = triHull2D (iapPertTri m_i q_w T) ∧
      (∃ B_inv : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
        B_inv '' (triHull2D (iapPertTri m_i q_w T)) ⊆ triHull2D T ∧
        ∀ y ∈ triHull2D (iapPertTri m_i q_w T), F_pert (B_inv y) = y) := by
    intro T hT
    have hDT := ne_of_gt (hDet' T hT)
    have hDW := ne_of_gt (hDet_map T hT)
    let W := iapPertTri m_i q_w T
    let B := triAff T W
    let B_inv := triAff W T
    have hImgT : F_pert '' (triHull2D T) = triHull2D W :=
      (hFEqOn T hT).image_eq.trans (hTriAffHull T W hDT)
    refine ⟨⟨B, hFEqOn T hT, ?_⟩, hImgT, ⟨B_inv, ?_, ?_⟩⟩
    · obtain ⟨h0, h1, h2⟩ := hTriAffVerts T W hDT
      intro v hv; rcases hv with rfl | rfl | rfl; exact h0; exact h1; exact h2
    · rw [hTriAffHull W T hDW]
    · intro y hy
      have hx_mem : B_inv y ∈ triHull2D T := by
        rw [← hTriAffHull W T hDW]
        exact Set.mem_image_of_mem B_inv hy
      rw [hFEqOn T hT hx_mem]
      exact (hTriAffInv T W hDT hDW).2 y

  have hImgC : F_pert '' C =
      {y : ℝ × ℝ | ∃ T ∈ pTris', y ∈ triHull2D (iapPertTri m_i q_w T)} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hCovC] at hx
      rcases hx with ⟨T, hT, hxT⟩
      refine ⟨T, hT, ?_⟩
      rw [← (hTriB T hT).2.1]
      exact Set.mem_image_of_mem F_pert hxT
    · rintro ⟨T, hT, hyT⟩
      rw [← (hTriB T hT).2.1] at hyT
      rcases hyT with ⟨x, hxT, rfl⟩
      refine Set.mem_image_of_mem F_pert ?_
      rw [hCovC]
      exact ⟨T, hT, hxT⟩

  have hf_mi : f m_i = q_w := hfOf_mi ε₀
  have hf_ne : ∀ v : ℝ × ℝ, v ≠ m_i → f v = v := hfOf_ne ε₀
  have hf_Q : ∀ q ∈ Q, f q = q := fun q hq => hf_ne q (fun h => hmi_not_mem (h ▸ hq))

  have hDirEdgeWit' : ∀ a b : ℝ × ℝ, (a, b) ∈ polyDirEdges Q' →
      ∃ T ∈ pTris', a ∈ tri2Verts T ∧ b ∈ tri2Verts T := by
    intro a b hab
    unfold polyDirEdges at hab
    rcases List.mem_map.mp hab with ⟨r', _, heq⟩
    obtain ⟨T, hT, h1, h2⟩ := hBdryWit' r'
    exact ⟨T, hT, (Prod.mk.inj heq).1 ▸ h1, (Prod.mk.inj heq).2 ▸ h2⟩

  have hEvalDirEdge : ∀ a b : ℝ × ℝ, (a, b) ∈ polyDirEdges Q' →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        F_pert ((1 - α) • a + α • b) = (1 - α) • f a + α • f b := by
    intro a b hab α hα
    obtain ⟨T, hT, haT, hbT⟩ := hDirEdgeWit' a b hab
    obtain ⟨B, hEqB, hBv⟩ := (hTriB T hT).1
    have hx_T : (1 - α) • a + α • b ∈ triHull2D T :=
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ haT) (subset_convexHull ℝ _ hbT)
        (by linarith [hα.2]) hα.1 (by ring)
    rw [hEqB hx_T]
    have hlin : B ((1 - α) • a + α • b) = (1 - α) • B a + α • B b := by
      simpa only [zero_smul, add_zero] using hAffCombo3 B a b 0 (1 - α) α 0 (by ring)
    rw [hlin, hBv a haT, hBv b hbT]

  have hSpokes : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      F_pert ((1 - α) • q_i + α • m_i) = (1 - α) • q_i + α • q_w ∧
      F_pert ((1 - α) • m_i + α • q_next) = (1 - α) • q_w + α • q_next := by
    intro α hα
    refine ⟨?_, ?_⟩
    · rw [hEvalDirEdge q_i m_i (by rw [hDirEdgesQ']; simp) α hα, hf_Q q_i hqi_mem, hf_mi]
    · rw [hEvalDirEdge m_i q_next (by rw [hDirEdgesQ']; simp) α hα, hf_mi, hf_Q q_next hqnext_mem]

  have hOtherDirMem : ∀ r : Fin Q.length, r.val ≠ i.val →
      (Q[r.val]'r.isLt,
       Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) ∈
        polyDirEdges Q' := by
    intro r hri
    let qr := Q[r.val]'r.isLt
    let qr1 := Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
    have hr_len : r.val < (polyDirEdges Q).length := by simp [polyDirEdges]
    have hr_get : (polyDirEdges Q)[r.val]'hr_len = (qr, qr1) := by
      simp [polyDirEdges, qr, qr1]
    rw [hDirEdgesQ']
    rcases lt_or_gt_of_ne hri with hlt | hgt
    · have htake_len : r.val < ((polyDirEdges Q).take i.val).length := by
        simp only [List.length_take, polyDirEdges, List.length_map, List.length_finRange]
        omega
      have hmem_take : (qr, qr1) ∈ (polyDirEdges Q).take i.val := by
        rw [← hr_get, ← List.getElem_take (h := htake_len)]
        exact List.getElem_mem htake_len
      exact List.mem_append_left _ (List.mem_append_left _ hmem_take)
    · have hk_lt : r.val - (i.val + 1) < ((polyDirEdges Q).drop (i.val + 1)).length := by
        simp only [List.length_drop, polyDirEdges, List.length_map, List.length_finRange]
        omega
      have hdrop_get : ((polyDirEdges Q).drop (i.val + 1))[r.val - (i.val + 1)]'hk_lt =
          (qr, qr1) := by
        rw [List.getElem_drop]
        have hidx : i.val + 1 + (r.val - (i.val + 1)) = r.val := by omega
        simpa [hidx] using hr_get
      have hmem_drop : (qr, qr1) ∈ (polyDirEdges Q).drop (i.val + 1) :=
        hdrop_get ▸ List.getElem_mem hk_lt
      exact List.mem_append_right _ hmem_drop

  have hOtherSegs : ∀ r : Fin Q.length, r.val ≠ i.val → ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let qr := Q[r.val]'r.isLt
      let qr1 := Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
      F_pert ((1 - α) • qr + α • qr1) = (1 - α) • qr + α • qr1 := by
    intro r hri α hα qr qr1
    rw [hEvalDirEdge qr qr1 (hOtherDirMem r hri) α hα,
      hf_Q qr (List.getElem_mem _), hf_Q qr1 (List.getElem_mem _)]

  
  
  
  let T_new : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_i, q_next, q_w)
  let pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    pTris'.map (iapPertTri m_i q_w) ++ [T_new]

  have hqw_C : q_w ∈ C := interior_subset (hIntC.1.symm ▸ hqw_UQ)

  have hInjImageInter : ∀ {α β : Type} {g : α → β} {t s₁ s₂ : Set α},
      Set.InjOn g t → s₁ ⊆ t → s₂ ⊆ t → g '' (s₁ ∩ s₂) = g '' s₁ ∩ g '' s₂ := by
    intro α β g t s₁ s₂ hg h1 h2
    refine Set.Subset.antisymm (Set.image_inter_subset g s₁ s₂) ?_
    rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
    exact ⟨x₁, ⟨hx₁, hg (h1 hx₁) (h2 hx₂) heq.symm ▸ hx₂⟩, rfl⟩

  have hInjImageEq : ∀ {α β : Type} {g : α → β} {t s₁ s₂ : Set α},
      Set.InjOn g t → s₁ ⊆ t → s₂ ⊆ t → g '' s₁ = g '' s₂ → s₁ = s₂ := by
    intro α β g t s₁ s₂ hg h1 h2 heq
    ext x
    constructor
    · intro hx
      rcases heq ▸ Set.mem_image_of_mem g hx with ⟨x₂, hx₂, hgx⟩
      exact hg (h2 hx₂) (h1 hx) hgx ▸ hx₂
    · intro hx
      rcases heq.symm ▸ Set.mem_image_of_mem g hx with ⟨x₁, hx₁, hgx⟩
      exact hg (h1 hx₁) (h2 hx) hgx ▸ hx₁

  have hTriSubC' : ∀ T ∈ pTris', triHull2D T ⊆ C := by
    intro T hT p hp
    rw [hCovC]
    exact ⟨T, hT, hp⟩

  have hVertsSubC' : ∀ T ∈ pTris', tri2Verts T ⊆ C := by
    intro T hT v hv
    exact hTriSubC' T hT (subset_convexHull ℝ _ hv)

  have hDet_all : ∀ P ∈ pTris, 0 < det2D (P.2.1 - P.1) (P.2.2 - P.1) := by
    intro P hP
    rcases List.mem_append.mp hP with hMap | hNew
    · rcases List.mem_map.mp hMap with ⟨T, hT, rfl⟩
      exact hDet_map T hT
    · rcases List.mem_singleton.mp hNew with rfl
      exact hDet_new

  have hTriSubC : ∀ P ∈ pTris, triHull2D P ⊆ C := by
    intro P hP
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rcases List.mem_append.mp hP with hMap | hNew
    · rcases List.mem_map.mp hMap with ⟨T, hT, rfl⟩
      intro w hw
      have hv_ex : ∃ v ∈ tri2Verts T, w = f v := by
        rcases hw with hw1 | hw2 | hw3
        · exact ⟨T.1, Or.inl rfl, hw1⟩
        · exact ⟨T.2.1, Or.inr (Or.inl rfl), hw2⟩
        · exact ⟨T.2.2, Or.inr (Or.inr rfl), hw3⟩
      rcases hv_ex with ⟨v, hv, rfl⟩
      by_cases hvm : v = m_i
      · rw [hvm, hf_mi]; exact hqw_C
      · rw [hf_ne v hvm]; exact hVertsSubC' T hT hv
    · rcases List.mem_singleton.mp hNew with hP_eq
      rw [hP_eq]
      intro w hw
      rcases hw with hw1 | hw2 | hw3
      · rw [hw1]; exact hqi_C
      · rw [hw2]; exact hqnext_C
      · rw [hw3]; exact hqw_C

  
  have hqw_not_edge : q_w ∉ polyEdgeSet2D Q := by
    intro hmem
    unfold polyEdgeSet2D at hmem
    rw [Set.mem_iUnion] at hmem
    rcases hmem with ⟨k, u, v, hu, hv, huv, heq⟩
    have hpos : 0 < det2D
        (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - Q[k.val]'k.isLt)
        (q_w - Q[k.val]'k.isLt) := hqw_UQ k
    have hzero : det2D
        (Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) - Q[k.val]'k.isLt)
        (q_w - Q[k.val]'k.isLt) = 0 := by
      rw [← heq, show u = 1 - v by linarith]
      unfold det2D; simp; ring
    linarith

  
  let φ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := Prod.map f f
  have hFixPolyQ : ∀ e ∈ polyDirEdges Q, φ e = e := by
    intro e he
    unfold polyDirEdges at he
    rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    dsimp only [φ, Prod.map]
    rw [hf_Q _ (List.getElem_mem _), hf_Q _ (List.getElem_mem _)]
  have hMapId : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ))), (∀ x ∈ L, φ x = x) → L.map φ = L := by
    intro L h
    induction L with
    | nil => rfl
    | cons a as iha =>
      simp only [List.map_cons, h a List.mem_cons_self,
        iha (fun b hb => h b (List.mem_cons_of_mem a hb))]
  have hFixTake : ((polyDirEdges Q).take i.val).map φ = (polyDirEdges Q).take i.val :=
    hMapId _ (fun x hx => hFixPolyQ x (List.mem_of_mem_take hx))
  have hFixDrop : ((polyDirEdges Q).drop (i.val + 1)).map φ =
      (polyDirEdges Q).drop (i.val + 1) :=
    hMapId _ (fun x hx => hFixPolyQ x (List.mem_of_mem_drop hx))
  have hPolyQSplit : polyDirEdges Q =
      (polyDirEdges Q).take i.val ++ [(q_i, q_next)] ++ (polyDirEdges Q).drop (i.val + 1) := by
    have hi_len : i.val < (polyDirEdges Q).length := by simp [polyDirEdges]
    have hget : (polyDirEdges Q)[i.val]'hi_len = (q_i, q_next) := by
      simp [polyDirEdges, q_i, q_next]
    conv_lhs => rw [← List.take_append_drop i.val (polyDirEdges Q),
      List.drop_eq_getElem_cons hi_len, hget]
    simp [List.append_assoc]
  have hPerm : ∃ intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (triDirEdges pTris).Perm
        (polyDirEdges Q ++ intEdges ++ intEdges.map Prod.swap) := by
    rcases hPerm' with ⟨intEdges', hP'⟩
    let E' := intEdges'.map φ
    let intEdges := (q_i, q_w) :: (q_w, q_next) :: E'
    refine ⟨intEdges, ?_⟩
    have hMapLHS : (triDirEdges pTris').map φ =
        triDirEdges (pTris'.map (iapPertTri m_i q_w)) := by
      unfold triDirEdges
      rw [List.map_flatMap, List.flatMap_map]
      rfl
    have hSwapMap : (intEdges'.map Prod.swap).map φ = E'.map Prod.swap := by
      dsimp only [E']
      rw [List.map_map, List.map_map]
      rfl
    have hMapSpokes : ([(q_i, m_i), (m_i, q_next)] : List ((ℝ × ℝ) × (ℝ × ℝ))).map φ =
        [(q_i, q_w), (q_w, q_next)] := by
      simp only [List.map_cons, List.map_nil, φ, Prod.map,
        hf_Q q_i hqi_mem, hf_Q q_next hqnext_mem, hf_mi]
    have hMapRHS : (polyDirEdges Q' ++ intEdges' ++ intEdges'.map Prod.swap).map φ =
        ((polyDirEdges Q).take i.val ++ [(q_i, q_w), (q_w, q_next)] ++
          (polyDirEdges Q).drop (i.val + 1)) ++ E' ++ E'.map Prod.swap := by
      rw [hDirEdgesQ']
      simp only [List.map_append, hFixTake, hMapSpokes, hFixDrop, hSwapMap, E']
    have hP1 : (triDirEdges (pTris'.map (iapPertTri m_i q_w))).Perm
        (((polyDirEdges Q).take i.val ++ [(q_i, q_w), (q_w, q_next)] ++
          (polyDirEdges Q).drop (i.val + 1)) ++ E' ++ E'.map Prod.swap) := by
      rw [← hMapLHS, ← hMapRHS]
      exact hP'.map φ
    have hTriAppend : triDirEdges pTris =
        triDirEdges (pTris'.map (iapPertTri m_i q_w)) ++
          [(q_i, q_next), (q_next, q_w), (q_w, q_i)] := by
      dsimp only [pTris, T_new]
      unfold triDirEdges
      rw [List.flatMap_append]
      rfl
    rw [hTriAppend]
    refine (hP1.append_right [(q_i, q_next), (q_next, q_w), (q_w, q_i)]).trans ?_
    conv_rhs => rw [hPolyQSplit]
    rw [← Multiset.coe_eq_coe]
    simp only [intEdges, List.map_cons, Prod.swap,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil, add_zero]
    abel

  
  have hwRaySum : ∀ x : ℝ × ℝ,
      (pTris.map (fun P => wRay [P.1, P.2.1, P.2.2] x)).sum = wRay Q x := by
    intro x
    let g : (ℝ × ℝ) × (ℝ × ℝ) → ℤ := fun e => edgeCrossInt e.1 e.2 x
    rcases hPerm with ⟨intEdges, hP⟩
    have hL : ((triDirEdges pTris).map g).sum =
        (pTris.map (fun P => wRay [P.1, P.2.1, P.2.2] x)).sum := by
      induction pTris with
      | nil => rfl
      | cons P Ps ih =>
        have hTri1 : wRay [P.1, P.2.1, P.2.2] x =
            edgeCrossInt P.1 P.2.1 x + (edgeCrossInt P.2.1 P.2.2 x +
              (edgeCrossInt P.2.2 P.1 x + 0)) := by
          unfold wRay
          have hfr : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
          change ((List.finRange 3).map _).sum = _
          rw [hfr]
          simp
        have hFlat : triDirEdges (P :: Ps) =
            [(P.1, P.2.1), (P.2.1, P.2.2), (P.2.2, P.1)] ++ triDirEdges Ps := rfl
        simp only [hFlat, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, ih, hTri1, g]
    have hPolyW : ((polyDirEdges Q).map g).sum = wRay Q x := by
      unfold polyDirEdges wRay
      rw [List.map_map]
      rfl
    have hCancel : (intEdges.map g).sum + ((intEdges.map Prod.swap).map g).sum = 0 := by
      clear hP
      induction intEdges with
      | nil => simp
      | cons e es ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.map_cons, List.sum_cons]
        dsimp only [g, Prod.swap]
        have hanti := hWind.1 e.1 e.2 x
        linarith [ih]
    have hEqSum := (hP.map g).sum_eq
    rw [hL] at hEqSum
    simp only [List.map_append, List.sum_append, hPolyW] at hEqSum
    omega

  have hTwoIdxLeSum : ∀ (L : List ℤ) (a b : ℕ) (hab : a < b) (hb : b < L.length),
      (∀ z ∈ L, 0 ≤ z) → L[a]'(lt_trans hab hb) + L[b]'hb ≤ L.sum := by
    intro L a b hab hb hNonneg
    have hSplit : L = L.take b ++ L[b]'hb :: L.drop (b + 1) := by
      conv_lhs => rw [← List.take_append_drop b L]
      rw [List.drop_eq_getElem_cons hb]
    have ha_len : a < (L.take b).length := by
      rw [List.length_take, min_eq_left (Nat.le_of_lt hb)]
      exact hab
    have ha_eq : (L.take b)[a]'ha_len = L[a]'(lt_trans hab hb) := List.getElem_take
    have ha_mem : L[a]'(lt_trans hab hb) ∈ L.take b := ha_eq ▸ List.getElem_mem ha_len
    have hle1 : L[a]'(lt_trans hab hb) ≤ (L.take b).sum :=
      List.single_le_sum (fun z hz => hNonneg z (List.mem_of_mem_take hz)) _ ha_mem
    have hle2 : 0 ≤ (L.drop (b + 1)).sum :=
      List.sum_nonneg (fun z hz => hNonneg z (List.mem_of_mem_drop hz))
    have hSumEq : L.sum = (L.take b).sum + (L[b]'hb + (L.drop (b + 1)).sum) := by
      conv_lhs => rw [hSplit]
      rw [List.sum_append, List.sum_cons]
    omega

  have hDisjInt : ∀ r s : Fin pTris.length, r ≠ s →
      Disjoint (interior (triHull2D (pTris[r.val]'r.isLt)))
               (interior (triHull2D (pTris[s.val]'s.isLt))) := by
    have hSym : ∀ (a b : Fin pTris.length), a.val < b.val →
        Disjoint (interior (triHull2D (pTris[a.val]'a.isLt)))
                 (interior (triHull2D (pTris[b.val]'b.isLt))) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      have hx_intC : x ∈ interior C :=
        interior_mono (hTriSubC _ (List.getElem_mem a.isLt)) hxa
      have hx_UQ : x ∈ U_Q := hIntC.1 ▸ hx_intC
      have hwQ : wRay Q x = 1 := hIntC.2.1 x hx_UQ
      let Pa := pTris[a.val]'a.isLt
      let Pb := pTris[b.val]'b.isLt
      have hDa : 0 < det2D (Pa.2.1 - Pa.1) (Pa.2.2 - Pa.1) :=
        hDet_all Pa (List.getElem_mem a.isLt)
      have hDb : 0 < det2D (Pb.2.1 - Pb.1) (Pb.2.2 - Pb.1) :=
        hDet_all Pb (List.getElem_mem b.isLt)
      have hxa_int : x ∈ triInt2D Pa := (hTriTop Pa (ne_of_gt hDa)).1 ▸ hxa
      have hxb_int : x ∈ triInt2D Pb := (hTriTop Pb (ne_of_gt hDb)).1 ▸ hxb
      have hwa : wRay [Pa.1, Pa.2.1, Pa.2.2] x = 1 :=
        (hWind.2.2.2.2.1 Pa.1 Pa.2.1 Pa.2.2 1 (Or.inl rfl) (by simpa using hDa)).2.1 x hxa_int
      have hwb : wRay [Pb.1, Pb.2.1, Pb.2.2] x = 1 :=
        (hWind.2.2.2.2.1 Pb.1 Pb.2.1 Pb.2.2 1 (Or.inl rfl) (by simpa using hDb)).2.1 x hxb_int
      let L := pTris.map (fun P => wRay [P.1, P.2.1, P.2.2] x)
      have hL_nonneg : ∀ z ∈ L, 0 ≤ z := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨P, hP, rfl⟩
        have hDP := hDet_all P hP
        rcases (hWind.2.2.2.2.1 P.1 P.2.1 P.2.2 1 (Or.inl rfl) (by simpa using hDP)).2.2 rfl x
          with h0 | h1 <;> omega
      have hbL : b.val < L.length := by simp [L]
      have hle := hTwoIdxLeSum L a.val b.val hab hbL hL_nonneg
      have hLa : L[a.val]'(lt_trans hab hbL) = 1 := by simp [L, Pa, hwa]
      have hLb : L[b.val]'hbL = 1 := by simp [L, Pb, hwb]
      have hLsum : L.sum = 1 := (hwRaySum x).trans hwQ
      omega
    intro r s hrs
    rcases lt_trichotomy r.val s.val with hlt | heq | hgt
    · exact hSym r s hlt
    · exact absurd (Fin.ext heq) hrs
    · exact (hSym s r hgt).symm

  have hCov : C = {p : ℝ × ℝ | ∃ P ∈ pTris, p ∈ triHull2D P} := by
    let Kcov : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ P ∈ pTris, p ∈ triHull2D P}
    refine Set.Subset.antisymm ?_ ?_
    · have hClosedK : IsClosed Kcov := by
        have hListCl : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
            (∀ P ∈ M, P ∈ pTris) → IsClosed {p : ℝ × ℝ | ∃ P ∈ M, p ∈ triHull2D P} := by
          intro M hSubM
          induction M with
          | nil =>
            have : {p : ℝ × ℝ | ∃ P ∈ ([] : List _), p ∈ triHull2D P} = ∅ := by ext; simp
            rw [this]; exact isClosed_empty
          | cons P Ps ih =>
            have : {p : ℝ × ℝ | ∃ T ∈ P :: Ps, p ∈ triHull2D T} =
                triHull2D P ∪ {p : ℝ × ℝ | ∃ T ∈ Ps, p ∈ triHull2D T} := by
              ext p; simp [List.mem_cons, exists_eq_or_imp]
            rw [this]
            exact (hCompTri P (ne_of_gt (hDet_all P (hSubM P List.mem_cons_self)))).isClosed.union
              (ih (fun T hT => hSubM T (List.mem_cons_of_mem P hT)))
        exact hListCl pTris (fun _ h => h)
      have hUQ_sub : U_Q ⊆ Kcov := by
        intro x hx
        by_contra hnot
        have h0 : ∀ P ∈ pTris, wRay [P.1, P.2.1, P.2.2] x = 0 := by
          intro P hP
          have hx_not : x ∉ triHull2D P := fun hm => hnot ⟨P, hP, hm⟩
          have hDP := hDet_all P hP
          exact (hWind.2.2.2.2.1 P.1 P.2.1 P.2.2 1 (Or.inl rfl) (by simpa using hDP)).1 x hx_not
        have hSum0 : (pTris.map (fun P => wRay [P.1, P.2.1, P.2.2] x)).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro z hz
          rcases List.mem_map.mp hz with ⟨P, hP, rfl⟩
          exact h0 P hP
        have hw1 : wRay Q x = 1 := hIntC.2.1 x hx
        have hEq := hwRaySum x
        omega
      exact Set.Subset.trans hIntC.2.2 (closure_minimal hUQ_sub hClosedK)
    · rintro p ⟨P, hP, hp⟩
      exact hTriSubC P hP hp

  
  
  
  have hSubV_T : ∀ T ∈ pTris', tri2Verts T ⊆ V_set :=
    fun T hT v hv => Or.inl (Or.inl ⟨T, hT, hv⟩)
  have hSubV_new : ({q_i, q_next, m_i} : Set (ℝ × ℝ)) ⊆ V_set := by
    intro v hv
    rcases hv with h1 | h2 | h3
    · rw [h1]; exact Or.inl (Or.inr hqi_mem)
    · rw [h2]; exact Or.inl (Or.inr hqnext_mem)
    · rw [h3]; exact Or.inr rfl
  have hImgVertsT : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      tri2Verts (iapPertTri m_i q_w T) = f '' tri2Verts T := by
    intro T
    unfold tri2Verts iapPertTri
    simp [Set.image_insert_eq, f]
  have hImgVertsNew : tri2Verts T_new = f '' ({q_i, q_next, m_i} : Set (ℝ × ℝ)) := by
    dsimp only [T_new, tri2Verts]
    simp [Set.image_insert_eq, hf_Q q_i hqi_mem, hf_Q q_next hqnext_mem, hf_mi]
  have hNoCollinTri : ∀ T ∈ pTris', tri2Verts T ≠ ({q_i, q_next, m_i} : Set (ℝ × ℝ)) := by
    intro T hT hEq
    have h0 : ∀ v ∈ tri2Verts T, det2D (q_next - q_i) (v - q_i) = 0 := by
      intro v hv
      rw [hEq] at hv
      rcases hv with h1 | h2 | h3
      · rw [h1]; unfold det2D; simp
      · rw [h2]; unfold det2D; simp; ring
      · rw [h3]; dsimp only [m_i]; unfold det2D; simp; ring
    have hDet0 := hZeroDetOfCollin (q_next - q_i) q_i T hvi_ne h0
    linarith [hDet' T hT]

  have hDistVerts : ∀ r s : Fin pTris.length, r ≠ s →
      tri2Verts (pTris[r.val]'r.isLt) ≠ tri2Verts (pTris[s.val]'s.isLt) := by
    have hLen : pTris.length = pTris'.length + 1 := by simp [pTris]
    intro r s hrs hEq
    by_cases hr : r.val < pTris'.length <;> by_cases hs : s.val < pTris'.length
    · have hpr : pTris[r.val]'r.isLt = iapPertTri m_i q_w (pTris'[r.val]'hr) := by
        dsimp only [pTris]
        rw [List.getElem_append_left (by simpa using hr), List.getElem_map]
      have hps : pTris[s.val]'s.isLt = iapPertTri m_i q_w (pTris'[s.val]'hs) := by
        dsimp only [pTris]
        rw [List.getElem_append_left (by simpa using hs), List.getElem_map]
      rw [hpr, hps, hImgVertsT, hImgVertsT] at hEq
      have hOrig := hInjImageEq hInjVert
        (hSubV_T _ (List.getElem_mem hr)) (hSubV_T _ (List.getElem_mem hs)) hEq
      refine hDistVerts' ⟨r.val, hr⟩ ⟨s.val, hs⟩ ?_ hOrig
      intro hfin
      exact hrs (Fin.ext (Fin.mk.inj hfin))
    · have hs_eq : s.val = pTris'.length := by omega
      have hpr : pTris[r.val]'r.isLt = iapPertTri m_i q_w (pTris'[r.val]'hr) := by
        dsimp only [pTris]
        rw [List.getElem_append_left (by simpa using hr), List.getElem_map]
      have hps : pTris[s.val]'s.isLt = T_new := by
        dsimp only [pTris]
        rw [List.getElem_append_right (by simp; omega)]
        simp [hs_eq]
      rw [hpr, hps, hImgVertsT, hImgVertsNew] at hEq
      have hOrig := hInjImageEq hInjVert
        (hSubV_T _ (List.getElem_mem hr)) hSubV_new hEq
      exact hNoCollinTri _ (List.getElem_mem hr) hOrig
    · have hr_eq : r.val = pTris'.length := by omega
      have hpr : pTris[r.val]'r.isLt = T_new := by
        dsimp only [pTris]
        rw [List.getElem_append_right (by simp; omega)]
        simp [hr_eq]
      have hps : pTris[s.val]'s.isLt = iapPertTri m_i q_w (pTris'[s.val]'hs) := by
        dsimp only [pTris]
        rw [List.getElem_append_left (by simpa using hs), List.getElem_map]
      rw [hpr, hps, hImgVertsNew, hImgVertsT] at hEq
      have hOrig := hInjImageEq hInjVert
        hSubV_new (hSubV_T _ (List.getElem_mem hs)) hEq
      exact hNoCollinTri _ (List.getElem_mem hs) hOrig.symm
    · exact hrs (Fin.ext (by omega))

  have hBdryWit : ∀ r : Fin Q.length,
      ∃ T ∈ pTris,
        Q[r.val]'r.isLt ∈ tri2Verts T ∧
        Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) ∈ tri2Verts T := by
    intro r
    by_cases hri : r.val = i.val
    · refine ⟨T_new, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_, ?_⟩
      · have h1 : Q[r.val]'r.isLt = q_i := by dsimp only [q_i]; congr 1
        rw [h1]; exact Or.inl rfl
      · have h2 : Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) = q_next := by
          dsimp only [q_next]
          have : (r.val + 1) % Q.length = (i.val + 1) % Q.length := by rw [hri]
          congr 1
        rw [h2]; exact Or.inr (Or.inl rfl)
    · obtain ⟨T, hT, h1, h2⟩ := hDirEdgeWit' _ _ (hOtherDirMem r hri)
      refine ⟨iapPertTri m_i q_w T,
        List.mem_append_left _ (List.mem_map.mpr ⟨T, hT, rfl⟩), ?_, ?_⟩
      · rw [hImgVertsT, ← hf_Q _ (List.getElem_mem _)]
        exact Set.mem_image_of_mem f h1
      · rw [hImgVertsT, ← hf_Q _ (List.getElem_mem _)]
        exact Set.mem_image_of_mem f h2

  have hDisjNew : ∀ T ∈ pTris', Disjoint (triHull2D (iapPertTri m_i q_w T)) (triInt2D T_new) := by
    intro T hT
    rcases List.mem_iff_getElem.mp hT with ⟨k, hk, rfl⟩
    let rIdx : Fin pTris.length := ⟨k, by simp [pTris]; omega⟩
    let sIdx : Fin pTris.length := ⟨pTris'.length, by simp [pTris]⟩
    have hrs : rIdx ≠ sIdx := Fin.ne_of_val_ne (by dsimp [rIdx, sIdx]; omega)
    have hDisj0 := hDisjInt rIdx sIdx hrs
    have hpr : pTris[rIdx.val]'rIdx.isLt = iapPertTri m_i q_w pTris'[k] := by
      dsimp only [pTris, rIdx]
      rw [List.getElem_append_left (by simpa using hk), List.getElem_map]
    have hps : pTris[sIdx.val]'sIdx.isLt = T_new := by
      dsimp only [pTris, sIdx]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hpr, hps] at hDisj0
    have hCl : Disjoint (closure (interior (triHull2D (iapPertTri m_i q_w pTris'[k]))))
        (interior (triHull2D T_new)) := by
      rw [Set.disjoint_left] at hDisj0 ⊢
      intro x hxCl hxInt
      obtain ⟨y, hyInt, hyA⟩ := mem_closure_iff.mp hxCl _ isOpen_interior hxInt
      exact hDisj0 hyA hyInt
    have hDTp := ne_of_gt (hDet_map pTris'[k] (List.getElem_mem hk))
    rw [(hTriTop _ hDTp).2, (hTriTop T_new (ne_of_gt hDet_new)).1] at hCl
    exact hCl

  obtain ⟨T_a, hTa_mem, hqi_Ta, hmi_Ta⟩ :=
    hDirEdgeWit' q_i m_i (by rw [hDirEdgesQ']; simp)
  obtain ⟨T_b, hTb_mem, hmi_Tb, hqnext_Tb⟩ :=
    hDirEdgeWit' m_i q_next (by rw [hDirEdgesQ']; simp)

  have hNonnegLi : ∀ p ∈ C, 0 ≤ det2D (q_next - q_i) (p - q_i) := hWeak.2.1 i

  have hSubInterNew : ∀ T ∈ pTris',
      triHull2D (iapPertTri m_i q_w T) ∩ triHull2D T_new ⊆
        convexHull ℝ (tri2Verts (iapPertTri m_i q_w T) ∩ tri2Verts T_new) := by
    intro T hT y ⟨hyT, hyNew⟩
    have hyNotInt : y ∉ triInt2D T_new :=
      Set.disjoint_left.mp (hDisjNew T hT) hyT
    have hyEdges : y ∈ triEdges2D T_new := by
      by_contra hne
      exact hyNotInt ⟨hyNew, hne⟩
    have hSpokeLeft : y ∈ segment ℝ q_i q_w →
        y ∈ convexHull ℝ (tri2Verts (iapPertTri m_i q_w T) ∩ tri2Verts T_new) := by
      rintro ⟨u, α, hu, hα, huα, hy_eq⟩
      rw [← hy_eq]
      have hu_eq : u = 1 - α := by linarith
      have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα, by linarith⟩
      let x : ℝ × ℝ := (1 - α) • q_i + α • m_i
      have hx_Ta : x ∈ triHull2D T_a :=
        (convex_convexHull ℝ _) (subset_convexHull ℝ _ hqi_Ta) (subset_convexHull ℝ _ hmi_Ta)
          (by linarith) hα (by ring)
      have hx_C : x ∈ C := hTriSubC' T_a hTa_mem hx_Ta
      have hy_Fx : (u • q_i + α • q_w) = F_pert x := by
        rw [hu_eq, (hSpokes α hα_Icc).1]
      have hy_imgT : u • q_i + α • q_w ∈ F_pert '' (triHull2D T) := by
        rw [hy_eq, (hTriB T hT).2.1]
        exact hyT
      rcases hy_imgT with ⟨x', hx'_T, hx'_eq⟩
      have hx_eq : x' = x := hInjF (hTriSubC' T hT hx'_T) hx_C (hx'_eq.trans hy_Fx)
      have hx_T : x ∈ triHull2D T := hx_eq ▸ hx'_T
      have hx_inter : x ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts T_a) := by
        rw [← hInter' T hT T_a hTa_mem]
        exact ⟨hx_T, hx_Ta⟩
      have hx_li0 : det2D (q_next - q_i) (x - q_i) = 0 := by
        dsimp only [x, m_i]; unfold det2D; simp; ring
      have hx_pruned : x ∈ convexHull ℝ
          {v ∈ tri2Verts T ∩ tri2Verts T_a | det2D (q_next - q_i) (v - q_i) = 0} :=
        hExtremeFace (q_next - q_i) q_i _
          (fun v hv => hNonnegLi v (hVertsSubC' T hT hv.1)) x hx_inter hx_li0
      have hSetSub : {v ∈ tri2Verts T ∩ tri2Verts T_a | det2D (q_next - q_i) (v - q_i) = 0} ⊆
          tri2Verts T ∩ ({q_i, m_i} : Set (ℝ × ℝ)) := by
        rintro v ⟨⟨hvT, hvTa⟩, hv0⟩
        refine ⟨hvT, ?_⟩
        by_contra hv_not
        have hv_ne_qi : v ≠ q_i := fun h => hv_not (Or.inl h)
        have hv_ne_mi : v ≠ m_i := fun h => hv_not (Or.inr h)
        let Fa : Finset (ℝ × ℝ) := {T_a.1, T_a.2.1, T_a.2.2}
        let S3 : Finset (ℝ × ℝ) := {q_i, m_i, v}
        have hqim_ne : q_i ≠ m_i := by
          intro heq
          apply hqi_ne_qn
          dsimp only [m_i] at heq
          ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at this <;>
            linarith
        have hS3_card : S3.card = 3 := by
          dsimp only [S3]
          rw [Finset.card_insert_of_notMem (by simp [hqim_ne, hv_ne_qi.symm]),
              Finset.card_insert_of_notMem (by simp [hv_ne_mi.symm]),
              Finset.card_singleton]
        have hFa_card : Fa.card = 3 := hCardVerts3 T_a hTa_mem
        have hS3_sub_Fa : S3 ⊆ Fa := by
          intro z hz
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz
          have hFa_mem : ∀ w : ℝ × ℝ, w ∈ Fa ↔ w ∈ tri2Verts T_a := by
            intro w; simp [Fa, tri2Verts]
          rw [hFa_mem]
          rcases hz with h1 | h2 | h3
          · rw [h1]; exact hqi_Ta
          · rw [h2]; exact hmi_Ta
          · rw [h3]; exact hvTa
        have hEqFin : S3 = Fa := Finset.eq_of_subset_of_card_le hS3_sub_Fa (by omega)
        have hAll0 : ∀ w ∈ tri2Verts T_a, det2D (q_next - q_i) (w - q_i) = 0 := by
          intro w hw
          have hwFa : w ∈ Fa := by simpa [Fa, tri2Verts] using hw
          rw [← hEqFin] at hwFa
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwFa
          rcases hwFa with h1 | h2 | h3
          · rw [h1]; unfold det2D; simp
          · rw [h2]; dsimp only [m_i]; unfold det2D; simp; ring
          · rw [h3]; exact hv0
        linarith [hDet' T_a hTa_mem, hZeroDetOfCollin (q_next - q_i) q_i T_a hvi_ne hAll0]
      have hx_sub2 : x ∈ convexHull ℝ (tri2Verts T ∩ ({q_i, m_i} : Set (ℝ × ℝ))) :=
        convexHull_mono hSetSub hx_pruned
      obtain ⟨B, hEqB, hBv⟩ := (hTriB T hT).1
      have hy_B : u • q_i + α • q_w = B x := by rw [hy_Fx, hEqB hx_T]
      rw [hy_B]
      have hB_mem : B x ∈ B '' convexHull ℝ (tri2Verts T ∩ ({q_i, m_i} : Set (ℝ × ℝ))) :=
        Set.mem_image_of_mem B hx_sub2
      rw [AffineMap.image_convexHull] at hB_mem
      refine convexHull_mono ?_ hB_mem
      rintro z ⟨v, ⟨hvT, hv_pair⟩, rfl⟩
      rw [hBv v hvT, hImgVertsT]
      change f v ∈ f '' tri2Verts T ∩ tri2Verts T_new
      refine ⟨Set.mem_image_of_mem f hvT, ?_⟩
      rcases hv_pair with h1 | h2
      · rw [h1, hf_Q q_i hqi_mem]; exact Or.inl rfl
      · rw [h2, hf_mi]; exact Or.inr (Or.inr rfl)
    have hSpokeRight : y ∈ segment ℝ q_w q_next →
        y ∈ convexHull ℝ (tri2Verts (iapPertTri m_i q_w T) ∩ tri2Verts T_new) := by
      rintro ⟨u, α, hu, hα, huα, hy_eq⟩
      rw [← hy_eq]
      have hu_eq : u = 1 - α := by linarith
      have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα, by linarith⟩
      let x : ℝ × ℝ := (1 - α) • m_i + α • q_next
      have hx_Tb : x ∈ triHull2D T_b :=
        (convex_convexHull ℝ _) (subset_convexHull ℝ _ hmi_Tb) (subset_convexHull ℝ _ hqnext_Tb)
          (by linarith) hα (by ring)
      have hx_C : x ∈ C := hTriSubC' T_b hTb_mem hx_Tb
      have hy_Fx : (u • q_w + α • q_next) = F_pert x := by
        rw [hu_eq, (hSpokes α hα_Icc).2]
      have hy_imgT : u • q_w + α • q_next ∈ F_pert '' (triHull2D T) := by
        rw [hy_eq, (hTriB T hT).2.1]
        exact hyT
      rcases hy_imgT with ⟨x', hx'_T, hx'_eq⟩
      have hx_eq : x' = x := hInjF (hTriSubC' T hT hx'_T) hx_C (hx'_eq.trans hy_Fx)
      have hx_T : x ∈ triHull2D T := hx_eq ▸ hx'_T
      have hx_inter : x ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts T_b) := by
        rw [← hInter' T hT T_b hTb_mem]
        exact ⟨hx_T, hx_Tb⟩
      have hx_li0 : det2D (q_next - q_i) (x - q_i) = 0 := by
        dsimp only [x, m_i]; unfold det2D; simp; ring
      have hx_pruned : x ∈ convexHull ℝ
          {v ∈ tri2Verts T ∩ tri2Verts T_b | det2D (q_next - q_i) (v - q_i) = 0} :=
        hExtremeFace (q_next - q_i) q_i _
          (fun v hv => hNonnegLi v (hVertsSubC' T hT hv.1)) x hx_inter hx_li0
      have hSetSub : {v ∈ tri2Verts T ∩ tri2Verts T_b | det2D (q_next - q_i) (v - q_i) = 0} ⊆
          tri2Verts T ∩ ({m_i, q_next} : Set (ℝ × ℝ)) := by
        rintro v ⟨⟨hvT, hvTb⟩, hv0⟩
        refine ⟨hvT, ?_⟩
        by_contra hv_not
        have hv_ne_mi : v ≠ m_i := fun h => hv_not (Or.inl h)
        have hv_ne_qn : v ≠ q_next := fun h => hv_not (Or.inr h)
        let Fb : Finset (ℝ × ℝ) := {T_b.1, T_b.2.1, T_b.2.2}
        let S3 : Finset (ℝ × ℝ) := {m_i, q_next, v}
        have hmiq_ne : m_i ≠ q_next := by
          intro heq
          apply hqi_ne_qn
          dsimp only [m_i] at heq
          ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at this <;>
            linarith
        have hS3_card : S3.card = 3 := by
          dsimp only [S3]
          rw [Finset.card_insert_of_notMem (by simp [hmiq_ne, hv_ne_mi.symm]),
              Finset.card_insert_of_notMem (by simp [hv_ne_qn.symm]),
              Finset.card_singleton]
        have hFb_card : Fb.card = 3 := hCardVerts3 T_b hTb_mem
        have hS3_sub_Fb : S3 ⊆ Fb := by
          intro z hz
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz
          have hFb_mem : ∀ w : ℝ × ℝ, w ∈ Fb ↔ w ∈ tri2Verts T_b := by
            intro w; simp [Fb, tri2Verts]
          rw [hFb_mem]
          rcases hz with h1 | h2 | h3
          · rw [h1]; exact hmi_Tb
          · rw [h2]; exact hqnext_Tb
          · rw [h3]; exact hvTb
        have hEqFin : S3 = Fb := Finset.eq_of_subset_of_card_le hS3_sub_Fb (by omega)
        have hAll0 : ∀ w ∈ tri2Verts T_b, det2D (q_next - q_i) (w - q_i) = 0 := by
          intro w hw
          have hwFb : w ∈ Fb := by simpa [Fb, tri2Verts] using hw
          rw [← hEqFin] at hwFb
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwFb
          rcases hwFb with h1 | h2 | h3
          · rw [h1]; dsimp only [m_i]; unfold det2D; simp; ring
          · rw [h2]; unfold det2D; simp; ring
          · rw [h3]; exact hv0
        linarith [hDet' T_b hTb_mem, hZeroDetOfCollin (q_next - q_i) q_i T_b hvi_ne hAll0]
      have hx_sub2 : x ∈ convexHull ℝ (tri2Verts T ∩ ({m_i, q_next} : Set (ℝ × ℝ))) :=
        convexHull_mono hSetSub hx_pruned
      obtain ⟨B, hEqB, hBv⟩ := (hTriB T hT).1
      have hy_B : u • q_w + α • q_next = B x := by rw [hy_Fx, hEqB hx_T]
      rw [hy_B]
      have hB_mem : B x ∈ B '' convexHull ℝ (tri2Verts T ∩ ({m_i, q_next} : Set (ℝ × ℝ))) :=
        Set.mem_image_of_mem B hx_sub2
      rw [AffineMap.image_convexHull] at hB_mem
      refine convexHull_mono ?_ hB_mem
      rintro z ⟨v, ⟨hvT, hv_pair⟩, rfl⟩
      rw [hBv v hvT, hImgVertsT]
      change f v ∈ f '' tri2Verts T ∩ tri2Verts T_new
      refine ⟨Set.mem_image_of_mem f hvT, ?_⟩
      rcases hv_pair with h1 | h2
      · rw [h1, hf_mi]; exact Or.inr (Or.inr rfl)
      · rw [h2, hf_Q q_next hqnext_mem]; exact Or.inr (Or.inl rfl)
    unfold triEdges2D at hyEdges
    rcases hyEdges with (hBase | hRight) | hLeft
    · have hy_li0 : det2D (q_next - q_i) (y - q_i) = 0 := by
        rcases hBase with ⟨u, v, _, _, huv, hy_eq⟩
        rw [← hy_eq, show u = 1 - v by linarith]
        unfold det2D; simp; ring
      have hVertsPertC : tri2Verts (iapPertTri m_i q_w T) ⊆ C := by
        intro w hw
        exact hTriSubC (iapPertTri m_i q_w T)
          (List.mem_append_left _ (List.mem_map.mpr ⟨T, hT, rfl⟩))
          (subset_convexHull ℝ _ hw)
      have hy_W0 : y ∈ convexHull ℝ
          {w ∈ tri2Verts (iapPertTri m_i q_w T) | det2D (q_next - q_i) (w - q_i) = 0} :=
        hExtremeFace (q_next - q_i) q_i _
          (fun w hw => hNonnegLi w (hVertsPertC hw)) y hyT hy_li0
      obtain ⟨B, hEqB, hBv⟩ := (hTriB T hT).1
      have hW0_sub : {w ∈ tri2Verts (iapPertTri m_i q_w T) | det2D (q_next - q_i) (w - q_i) = 0} ⊆
          {z ∈ triHull2D T | B z = z} := by
        rintro w ⟨hwPert, hw0⟩
        rw [hImgVertsT] at hwPert
        rcases hwPert with ⟨v, hvT, rfl⟩
        have hv_ne_mi : v ≠ m_i := by
          intro hvm
          rw [hvm, hf_mi] at hw0
          linarith [hDet_new]
        rw [hf_ne v hv_ne_mi]
        exact ⟨subset_convexHull ℝ _ hvT, (hBv v hvT).trans (hf_ne v hv_ne_mi)⟩
      have hConvFix : Convex ℝ {z ∈ triHull2D T | B z = z} := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        refine ⟨(convex_convexHull ℝ _) hz₁.1 hz₂.1 ha hb hab, ?_⟩
        have hcomb : a • z₁ + b • z₂ = AffineMap.lineMap z₁ z₂ b := by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
        rw [hcomb, AffineMap.apply_lineMap B z₁ z₂ b, hz₁.2, hz₂.2]
      have hy_fix_mem : y ∈ {z ∈ triHull2D T | B z = z} :=
        convexHull_min hW0_sub hConvFix hy_W0
      have hFy : F_pert y = y := (hEqB hy_fix_mem.1).trans hy_fix_mem.2
      have hqw_ne_mi : q_w - m_i ≠ 0 := by
        intro h0
        have hqw_eq : q_w = m_i := sub_eq_zero.mp h0
        have hm0 : det2D (q_next - q_i) (m_i - q_i) = 0 := by
          dsimp only [m_i]; unfold det2D; simp; ring
        rw [hqw_eq] at hDet_new
        linarith
      rcases hBase with ⟨u, v, hu, hv, huv, hy_eq⟩
      have hu_eq : u = 1 - v := by linarith
      rcases le_or_gt v (1 / 2) with hv_le | hv_gt
      · let α : ℝ := 2 * v
        have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
        have hy_sp : y = (1 - α) • q_i + α • m_i := by
          rw [← hy_eq, hu_eq]
          dsimp only [α, m_i, T_new]
          ext <;> simp <;> ring
        have hEqSp : (1 - α) • q_i + α • m_i = (1 - α) • q_i + α • q_w := by
          calc (1 - α) • q_i + α • m_i = y := hy_sp.symm
            _ = F_pert y := hFy.symm
            _ = F_pert ((1 - α) • q_i + α • m_i) := by rw [hy_sp]
            _ = (1 - α) • q_i + α • q_w := (hSpokes α hα_Icc).1
        have hsmul0 : α • (q_w - m_i) = 0 := by
          ext <;> [have := congrArg Prod.fst hEqSp; have := congrArg Prod.snd hEqSp] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
              smul_eq_mul] at this ⊢ <;> linarith
        have hα0 : α = 0 := (smul_eq_zero.mp hsmul0).resolve_right hqw_ne_mi
        have hy_qi : y = q_i := by rw [hy_sp, hα0]; simp
        exact hSpokeLeft (hy_qi ▸ left_mem_segment ℝ q_i q_w)
      · let α : ℝ := 2 * v - 1
        have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
        have hy_sp : y = (1 - α) • m_i + α • q_next := by
          rw [← hy_eq, hu_eq]
          dsimp only [α, m_i, T_new]
          ext <;> simp <;> ring
        have hEqSp : (1 - α) • m_i + α • q_next = (1 - α) • q_w + α • q_next := by
          calc (1 - α) • m_i + α • q_next = y := hy_sp.symm
            _ = F_pert y := hFy.symm
            _ = F_pert ((1 - α) • m_i + α • q_next) := by rw [hy_sp]
            _ = (1 - α) • q_w + α • q_next := (hSpokes α hα_Icc).2
        have hsmul0 : (1 - α) • (q_w - m_i) = 0 := by
          ext <;> [have := congrArg Prod.fst hEqSp; have := congrArg Prod.snd hEqSp] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
              smul_eq_mul] at this ⊢ <;> linarith
        have h1α0 : 1 - α = 0 := (smul_eq_zero.mp hsmul0).resolve_right hqw_ne_mi
        have hy_qn : y = q_next := by
          have hα1 : α = 1 := by linarith
          rw [hy_sp, hα1]; simp
        exact hSpokeRight (hy_qn ▸ right_mem_segment ℝ q_w q_next)
    · rw [segment_symm] at hRight
      exact hSpokeRight hRight
    · rw [segment_symm] at hLeft
      exact hSpokeLeft hLeft

  have hInter : ∀ P₁ ∈ pTris, ∀ P₂ ∈ pTris,
      triHull2D P₁ ∩ triHull2D P₂ = convexHull ℝ (tri2Verts P₁ ∩ tri2Verts P₂) := by
    intro P₁ hP₁ P₂ hP₂
    refine Set.Subset.antisymm ?_ ?_
    · rcases List.mem_append.mp hP₁ with hM₁ | hN₁ <;>
        rcases List.mem_append.mp hP₂ with hM₂ | hN₂
      · rcases List.mem_map.mp hM₁ with ⟨T₁, hT₁, rfl⟩
        rcases List.mem_map.mp hM₂ with ⟨T₂, hT₂, rfl⟩
        rw [← (hTriB T₁ hT₁).2.1, ← (hTriB T₂ hT₂).2.1,
            ← hInjImageInter hInjF (hTriSubC' T₁ hT₁) (hTriSubC' T₂ hT₂),
            hInter' T₁ hT₁ T₂ hT₂]
        obtain ⟨B₁, hEqB₁, hBv₁⟩ := (hTriB T₁ hT₁).1
        have hSubHull : convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) ⊆ triHull2D T₁ :=
          convexHull_mono Set.inter_subset_left
        rw [(hEqB₁.mono hSubHull).image_eq, AffineMap.image_convexHull]
        have hImgEq : B₁ '' (tri2Verts T₁ ∩ tri2Verts T₂) =
            f '' (tri2Verts T₁ ∩ tri2Verts T₂) := by
          refine Set.image_congr ?_
          intro v hv
          exact hBv₁ v hv.1
        rw [hImgEq, hInjImageInter hInjVert (hSubV_T T₁ hT₁) (hSubV_T T₂ hT₂),
            ← hImgVertsT T₁, ← hImgVertsT T₂]
      · rcases List.mem_map.mp hM₁ with ⟨T₁, hT₁, rfl⟩
        rcases List.mem_singleton.mp hN₂ with hP₂_eq
        rw [hP₂_eq]
        exact hSubInterNew T₁ hT₁
      · rcases List.mem_singleton.mp hN₁ with hP₁_eq
        rcases List.mem_map.mp hM₂ with ⟨T₂, hT₂, rfl⟩
        rw [hP₁_eq, Set.inter_comm (triHull2D T_new), Set.inter_comm (tri2Verts T_new)]
        exact hSubInterNew T₂ hT₂
      · rcases List.mem_singleton.mp hN₁ with hP₁_eq
        rcases List.mem_singleton.mp hN₂ with hP₂_eq
        rw [hP₁_eq, hP₂_eq, Set.inter_self, Set.inter_self]
        rfl
    · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
      intro v hv
      exact ⟨subset_convexHull ℝ _ hv.1, subset_convexHull ℝ _ hv.2⟩

  have hInterNew : (F_pert '' C) ∩ triHull2D T_new =
      segment ℝ q_i q_w ∪ segment ℝ q_w q_next := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hyImg, hyNew⟩
      rw [hImgC] at hyImg
      rcases hyImg with ⟨T, hT, hyT⟩
      have hySub := hSubInterNew T hT ⟨hyT, hyNew⟩
      have hNotBoth : ¬ (q_i ∈ tri2Verts (iapPertTri m_i q_w T) ∧
          q_next ∈ tri2Verts (iapPertTri m_i q_w T)) := by
        rintro ⟨hqi_in, hqn_in⟩
        rw [hImgVertsT] at hqi_in hqn_in
        rcases hqi_in with ⟨v₁, hv₁, hv₁_eq⟩
        rcases hqn_in with ⟨v₂, hv₂, hv₂_eq⟩
        have hqi_T : q_i ∈ tri2Verts T := by
          have := hInjVert (hSubV_T T hT hv₁) (Or.inl (Or.inr hqi_mem))
            (hv₁_eq.trans (hf_Q q_i hqi_mem).symm)
          rwa [← this]
        have hqn_T : q_next ∈ tri2Verts T := by
          have := hInjVert (hSubV_T T hT hv₂) (Or.inl (Or.inr hqnext_mem))
            (hv₂_eq.trans (hf_Q q_next hqnext_mem).symm)
          rwa [← this]
        have hm_seg : m_i ∈ triHull2D T :=
          (convex_convexHull ℝ _) (subset_convexHull ℝ _ hqi_T) (subset_convexHull ℝ _ hqn_T)
            (by norm_num) (by norm_num) (by norm_num)
        have hm_inter : m_i ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts T_a) := by
          rw [← hInter' T hT T_a hTa_mem]
          exact ⟨hm_seg, subset_convexHull ℝ _ hmi_Ta⟩
        have hm_li0 : det2D (q_next - q_i) (m_i - q_i) = 0 := by
          dsimp only [m_i]; unfold det2D; simp; ring
        have hm_pruned := hExtremeFace (q_next - q_i) q_i _
          (fun v hv => hNonnegLi v (hVertsSubC' T hT hv.1)) m_i hm_inter hm_li0
        have hmi_in_T : m_i ∈ tri2Verts T := by
          by_contra hm_not_T
          have hSubQi : {v ∈ tri2Verts T ∩ tri2Verts T_a | det2D (q_next - q_i) (v - q_i) = 0} ⊆
              {q_i} := by
            rintro v ⟨⟨hvT, hvTa⟩, hv0⟩
            by_contra hv_ne_qi
            have hv_ne_mi : v ≠ m_i := fun h => hm_not_T (h ▸ hvT)
            let Fa : Finset (ℝ × ℝ) := {T_a.1, T_a.2.1, T_a.2.2}
            let S3 : Finset (ℝ × ℝ) := {q_i, m_i, v}
            have hqim_ne : q_i ≠ m_i := by
              intro heq; apply hqi_ne_qn; dsimp only [m_i] at heq
              ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
                simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at this <;>
                linarith
            have hS3_card : S3.card = 3 := by
              dsimp only [S3]
              rw [Finset.card_insert_of_notMem (by simp [hqim_ne, Ne.symm hv_ne_qi]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hv_ne_mi]),
                  Finset.card_singleton]
            have hFa_card : Fa.card = 3 := hCardVerts3 T_a hTa_mem
            have hS3_sub_Fa : S3 ⊆ Fa := by
              intro z hz
              simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz
              have hFa_mem : ∀ w : ℝ × ℝ, w ∈ Fa ↔ w ∈ tri2Verts T_a := by
                intro w; simp [Fa, tri2Verts]
              rw [hFa_mem]
              rcases hz with h1 | h2 | h3
              · rw [h1]; exact hqi_Ta
              · rw [h2]; exact hmi_Ta
              · rw [h3]; exact hvTa
            have hEqFin : S3 = Fa := Finset.eq_of_subset_of_card_le hS3_sub_Fa (by omega)
            have hAll0 : ∀ w ∈ tri2Verts T_a, det2D (q_next - q_i) (w - q_i) = 0 := by
              intro w hw
              have hwFa : w ∈ Fa := by simpa [Fa, tri2Verts] using hw
              rw [← hEqFin] at hwFa
              simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hwFa
              rcases hwFa with h1 | h2 | h3
              · rw [h1]; unfold det2D; simp
              · rw [h2]; dsimp only [m_i]; unfold det2D; simp; ring
              · rw [h3]; exact hv0
            linarith [hDet' T_a hTa_mem, hZeroDetOfCollin (q_next - q_i) q_i T_a hvi_ne hAll0]
          have hm_in_qi : m_i ∈ convexHull ℝ ({q_i} : Set (ℝ × ℝ)) :=
            convexHull_mono hSubQi hm_pruned
          rw [convexHull_singleton] at hm_in_qi
          apply hqi_ne_qn
          dsimp only [m_i] at hm_in_qi
          ext <;> [have := congrArg Prod.fst hm_in_qi; have := congrArg Prod.snd hm_in_qi] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at this <;>
            linarith
        have hSubCol : ({q_i, q_next, m_i} : Set (ℝ × ℝ)) ⊆ tri2Verts T := by
          intro z hz
          rcases hz with h1 | h2 | h3
          · rw [h1]; exact hqi_T
          · rw [h2]; exact hqn_T
          · rw [h3]; exact hmi_in_T
        let FT : Finset (ℝ × ℝ) := {T.1, T.2.1, T.2.2}
        let S3 : Finset (ℝ × ℝ) := {q_i, q_next, m_i}
        have hqi_ne_mi : q_i ≠ m_i := by
          intro heq; apply hqi_ne_qn; dsimp only [m_i] at heq
          ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at this <;>
            linarith
        have hqn_ne_mi : q_next ≠ m_i := by
          intro heq; apply hqi_ne_qn; dsimp only [m_i] at heq
          ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at this <;>
            linarith
        have hS3_card : S3.card = 3 := by
          dsimp only [S3]
          rw [Finset.card_insert_of_notMem (by simp [hqi_ne_qn, hqi_ne_mi]),
              Finset.card_insert_of_notMem (by simp [hqn_ne_mi]),
              Finset.card_singleton]
        have hFT_card : FT.card = 3 := hCardVerts3 T hT
        have hS3_sub_FT : S3 ⊆ FT := by
          intro z hz
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz
          have : z ∈ tri2Verts T := hSubCol hz
          simpa [FT, tri2Verts] using this
        have hEqFin : S3 = FT := Finset.eq_of_subset_of_card_le hS3_sub_FT (by omega)
        refine hNoCollinTri T hT ?_
        ext z
        constructor
        · intro hz
          have hzFT : z ∈ FT := by simpa [FT, tri2Verts] using hz
          rw [← hEqFin] at hzFT
          simpa [S3] using hzFT
        · exact fun hz => hSubCol hz
      by_cases hqi_in : q_i ∈ tri2Verts (iapPertTri m_i q_w T)
      · have hqn_not : q_next ∉ tri2Verts (iapPertTri m_i q_w T) := fun h => hNotBoth ⟨hqi_in, h⟩
        have hSubPair : tri2Verts (iapPertTri m_i q_w T) ∩ tri2Verts T_new ⊆ {q_i, q_w} := by
          rintro z ⟨hz1, hz2⟩
          rcases hz2 with h1 | h2 | h3
          · rw [h1]; exact Or.inl rfl
          · rw [h2] at hz1; exact absurd hz1 hqn_not
          · rw [h3]; exact Or.inr rfl
        left
        refine convexHull_min ?_ (convex_segment q_i q_w) (convexHull_mono hSubPair hySub)
        intro z hz
        rcases hz with h1 | h2
        · rw [h1]; exact left_mem_segment ℝ q_i q_w
        · rw [h2]; exact right_mem_segment ℝ q_i q_w
      · have hSubPair : tri2Verts (iapPertTri m_i q_w T) ∩ tri2Verts T_new ⊆ {q_w, q_next} := by
          rintro z ⟨hz1, hz2⟩
          rcases hz2 with h1 | h2 | h3
          · rw [h1] at hz1; exact absurd hz1 hqi_in
          · rw [h2]; exact Or.inr rfl
          · rw [h3]; exact Or.inl rfl
        right
        refine convexHull_min ?_ (convex_segment q_w q_next) (convexHull_mono hSubPair hySub)
        intro z hz
        rcases hz with h1 | h2
        · rw [h1]; exact left_mem_segment ℝ q_w q_next
        · rw [h2]; exact right_mem_segment ℝ q_w q_next
    · intro y hy
      rcases hy with hyL | hyR
      · rcases hyL with ⟨u, α, hu, hα, huα, hy_eq⟩
        rw [← hy_eq]
        have hu_eq : u = 1 - α := by linarith
        refine ⟨?_, ?_⟩
        · rw [hu_eq, ← (hSpokes α ⟨hα, by linarith⟩).1]
          exact Set.mem_image_of_mem F_pert
            ((convex_convexHull ℝ _) hqi_C hmi_C (by linarith) hα (by ring))
        · exact (convex_convexHull ℝ ({q_i, q_next, q_w} : Set (ℝ × ℝ)))
            (subset_convexHull ℝ _ (Or.inl rfl))
            (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
            hu hα huα
      · rcases hyR with ⟨u, α, hu, hα, huα, hy_eq⟩
        rw [← hy_eq]
        have hu_eq : u = 1 - α := by linarith
        refine ⟨?_, ?_⟩
        · rw [hu_eq, ← (hSpokes α ⟨hα, by linarith⟩).2]
          exact Set.mem_image_of_mem F_pert
            ((convex_convexHull ℝ _) hmi_C hqnext_C (by linarith) hα (by ring))
        · exact (convex_convexHull ℝ ({q_i, q_next, q_w} : Set (ℝ × ℝ)))
            (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
            (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
            hu hα huα

  exact ⟨q_w, F_pert,
    ⟨hDet_all, hDistVerts, hInter, hDisjInt, hCov, hBdryWit, hPerm⟩,
    hDet_new, hqw_not_edge, hContF, hInjF, hImgC,
    fun T hT => (hTriB T hT).2.2, hSpokes, hOtherSegs, hInterNew⟩

