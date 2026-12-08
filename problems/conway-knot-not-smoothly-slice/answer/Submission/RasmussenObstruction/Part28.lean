import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part27

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem diagram_circle_and_state_props : DiagramCircleAndStateProps :=
by
  
  
  
  have h_bool_neg_symm : ∀ (a b : Bool), a = !b → b = !a := by
    intro a b h; subst h; cases b <;> rfl

  have h_beq_neg_both : ∀ (a b : Bool), ((!a) == (!b)) = (a == b) := by
    intro a b; cases a <;> cases b <;> rfl

  have h_beq_neg_left : ∀ (a b : Bool), ((!a) == b) = !(a == b) := by
    intro a b; cases a <;> cases b <;> rfl

  have h_chi_flip : ∀ (c₁ c₂ b : Bool), c₁ ≠ c₂ →
      (if (!c₁) && (!b) then (-1 : ℚ) else 1) * (if (!c₂) && (!b) then (-1 : ℚ) else 1) =
        -((if (!c₁) && b then (-1 : ℚ) else 1) * (if (!c₂) && b then (-1 : ℚ) else 1)) := by
    intro c₁ c₂ b hne
    cases c₁ <;> cases c₂ <;> cases b <;> simp at hne ⊢

  have h_getD_lt : ∀ {α : Type} (xs : List α) (d : α) (i : ℕ) (hi : i < xs.length),
      xs.getD i d = xs[i] := by
    intro α xs d i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

  have h_getD_map_range : ∀ {α : Type} (m : ℕ) (f : ℕ → α) (d : α) (i : ℕ), i < m →
      ((List.range m).map f).getD i d = f i := by
    intro α m f d i hi
    have hi' : i < ((List.range m).map f).length := by
      rw [List.length_map, List.length_range]; exact hi
    rw [h_getD_lt _ d i hi', List.getElem_map, List.getElem_range]

  have h_ext_bool : ∀ (xs ys : List Bool) (m : ℕ),
      xs.length = m → ys.length = m →
      (∀ i < m, xs.getD i false = ys.getD i false) → xs = ys := by
    intro xs ys m hxs hys h
    apply List.ext_getElem (hxs.trans hys.symm)
    intro i hi1 hi2
    rw [← h_getD_lt xs false i hi1, ← h_getD_lt ys false i hi2]
    exact h i (hxs ▸ hi1)

  have h_getD_set : ∀ (xs : List Bool) (u i : ℕ) (b : Bool),
      u < xs.length → i < xs.length →
      (xs.set u b).getD i false = if u = i then b else xs.getD i false := by
    intro xs u i b _ hi
    have hi' : i < (xs.set u b).length := by rw [List.length_set]; exact hi
    rw [h_getD_lt (xs.set u b) false i hi', List.getElem_set, h_getD_lt xs false i hi]

  have h_getD_rep_false : ∀ (m i : ℕ), i < m → (List.replicate m false).getD i false = false := by
    intro m i hi
    have hi' : i < (List.replicate m false).length := by rw [List.length_replicate]; exact hi
    rw [h_getD_lt _ false i hi', List.getElem_replicate]

  have h_setCircle_len : ∀ (n : ℕ) (c : List ℕ) (b : Bool) (f : List Bool),
      (setCircleLabelFlat n c b f).length = 4 * n := by
    intro n c b f
    unfold setCircleLabelFlat
    rw [List.length_map, List.length_range]

  have h_setCircle_getD : ∀ (n : ℕ) (c : List ℕ) (b : Bool) (f : List Bool) (p : ℕ),
      p < 4 * n →
      (setCircleLabelFlat n c b f).getD p false =
        if c.contains p then b else f.getD p false := by
    intro n c b f p hp
    unfold setCircleLabelFlat
    exact h_getD_map_range (4 * n) _ false p hp

  have h_nodup_flatMap_disj : ∀ {α β : Type} (xs : List α) (G : α → List β),
      xs.Nodup →
      (∀ x ∈ xs, (G x).Nodup) →
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ ≠ x₂ → ∀ y, y ∈ G x₁ → y ∈ G x₂ → False) →
      (xs.flatMap G).Nodup := by
    intro α β xs G hxs hG hdisj
    induction xs with
    | nil => simp
    | cons x tl ih =>
        rw [List.nodup_cons] at hxs
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        refine ⟨hG x (by simp),
          ih hxs.2 (fun z hz => hG z (by simp [hz]))
            (fun z₁ hz₁ z₂ hz₂ hne => hdisj z₁ (by simp [hz₁]) z₂ (by simp [hz₂]) hne),
          ?_⟩
        intro y₁ hy₁ y₂ hy₂ heq
        subst heq
        rw [List.mem_flatMap] at hy₂
        rcases hy₂ with ⟨z, hz, hyz⟩
        have hxz : x ≠ z := fun h => hxs.1 (h ▸ hz)
        exact hdisj x (by simp) z (by simp [hz]) hxz y₁ hy₁ hyz

  have h_allBoolLists : ∀ k : ℕ,
      (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
    intro k
    induction k with
    | zero =>
        refine ⟨List.nodup_singleton [], ?_⟩
        intro bs
        simp [allBoolLists, List.length_eq_zero_iff]
    | succ k ih =>
        unfold allBoolLists
        refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) ih.1,
            List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) ih.1, ?_⟩
          intro x₁ hx₁ x₂ hx₂ heq
          rw [List.mem_map] at hx₁ hx₂
          rcases hx₁ with ⟨a, _, rfl⟩
          rcases hx₂ with ⟨b, _, rfl⟩
          cases heq
        · intro bs
          cases bs with
          | nil => simp
          | cons b tl =>
              cases b <;> simp [ih.2]

  have h_sum_involution : ∀ (gs : List LinkLeeGen) (ι : LinkLeeGen → LinkLeeGen)
      (F : LinkLeeGen → ℚ),
      gs.Nodup →
      (∀ g ∈ gs, ι g ∈ gs ∧ ι (ι g) = g ∧ F (ι g) = -F g) →
      (gs.map F).sum = 0 := by
    intro gs ι F hnodup hι
    have hinj : ∀ x ∈ gs, ∀ y ∈ gs, ι x = ι y → x = y := by
      intro x hx y hy hxy
      rw [← (hι x hx).2.1, ← (hι y hy).2.1, hxy]
    have hmap_nodup : (gs.map ι).Nodup := List.Nodup.map_on hinj hnodup
    have hperm : (gs.map ι).Perm gs := by
      rw [List.perm_ext_iff_of_nodup hmap_nodup hnodup]
      intro a
      constructor
      · intro ha
        rw [List.mem_map] at ha
        rcases ha with ⟨x, hx, rfl⟩
        exact (hι x hx).1
      · intro ha
        rw [List.mem_map]
        exact ⟨ι a, (hι a ha).1, (hι a ha).2.1⟩
    have hsum_eq : ((gs.map ι).map F).sum = (gs.map F).sum := (hperm.map F).sum_eq
    rw [List.map_map] at hsum_eq
    have hcongr : gs.map (F ∘ ι) = gs.map (fun x => -F x) := by
      apply List.map_congr_left
      intro g hg
      exact (hι g hg).2.2
    have hneg_eq : (gs.map (fun g => -F g)).sum = -(gs.map F).sum := by
      have h1 : gs.map (fun g => -F g) = (gs.map F).map (fun x => -x) := by
        rw [List.map_map]; rfl
      rw [h1, ← List.sum_neg]
    rw [hcongr, hneg_eq] at hsum_eq
    linarith

  have h_prod_mul : ∀ {α : Type} (xs : List α) (A B : α → ℚ),
      (xs.map A).prod * (xs.map B).prod = (xs.map (fun x => A x * B x)).prod := by
    intro α xs A B
    induction xs with
    | nil => simp
    | cons x tl ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← ih]
        ring

  have h_prod_neg_one : ∀ (xs : List ℕ) (x₀ : ℕ) (H₁ H₂ : ℕ → ℚ),
      xs.Nodup → x₀ ∈ xs → H₁ x₀ = -H₂ x₀ →
      (∀ x ∈ xs, x ≠ x₀ → H₁ x = H₂ x) →
      (xs.map H₁).prod = -(xs.map H₂).prod := by
    intro xs x₀ H₁ H₂ hnodup hx₀ hneg hrest
    induction xs with
    | nil => simp at hx₀
    | cons x tl ih =>
        rw [List.nodup_cons] at hnodup
        simp only [List.mem_cons] at hx₀
        simp only [List.map_cons, List.prod_cons]
        rcases hx₀ with rfl | hmem_tl
        · have htl_eq : tl.map H₁ = tl.map H₂ := by
            apply List.map_congr_left
            intro y hy
            exact hrest y (by simp [hy]) (fun heq => hnodup.1 (heq ▸ hy))
          rw [hneg, htl_eq]
          ring
        · have hx_ne : x ≠ x₀ := fun heq => hnodup.1 (heq ▸ hmem_tl)
          have h_ih := ih hnodup.2 hmem_tl (fun y hy hne => hrest y (by simp [hy]) hne)
          rw [hrest x (by simp) hx_ne, h_ih]
          ring

  
  
  
  have h_perm_insert : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl [x]
    | cons y tl ih =>
        unfold insertSortedNat
        split_ifs with hle
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y tl)

  have h_perm_sort : ∀ (xs : List ℕ), (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl []
    | cons x tl ih =>
        unfold sortNatList
        exact (h_perm_insert x (sortNatList tl)).trans (ih.cons x)

  have h_dup_count : ∀ (m a : ℕ),
      ((List.range m).flatMap (fun k => [k + 1, k + 1])).count a =
        if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m
    induction m with
    | zero =>
        intro a
        simp only [List.range_zero, List.flatMap_nil, List.count_nil]
        split_ifs <;> omega
    | succ m ih =>
        intro a
        rw [List.range_succ, List.flatMap_append, List.count_append, ih]
        change (if 1 ≤ a ∧ a ≤ m then 2 else 0) + ([m + 1, m + 1] : List ℕ).count a = _
        rw [List.count_cons, List.count_cons, List.count_nil]
        by_cases heq : m + 1 = a
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          split_ifs <;> omega
        · simp only [beq_iff_eq, heq, ↓reduceIte, add_zero]
          split_ifs <;> omega

  have h_arcs_len : ∀ (D : PlanarDiagram), (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c tl ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢
        omega

  have h_wf_arc_count : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      ∀ a : ℕ, (diagramAllArcsFlat D).count a = if 1 ≤ a ∧ a ≤ 2 * D.length then 2 else 0 := by
    intro D hWF a
    unfold IsWellFormedDiagram isWellFormedDiagramBool at hWF
    simp only [Bool.and_eq_true, beq_iff_eq] at hWF
    have hperm := (h_perm_sort (diagramAllArcsFlat D)).count_eq a
    rw [hWF.2, h_dup_count] at hperm
    exact hperm.symm

  have h_count_map_filter : ∀ (idx : List ℕ) (g : ℕ → ℕ) (lbl : ℕ),
      (idx.map g).count lbl = (idx.filter (fun q => g q == lbl)).length := by
    intro idx g lbl
    induction idx with
    | nil => rfl
    | cons q tl ih =>
        simp only [List.map_cons, List.count_cons, ih]
        cases hq : (g q == lbl) <;> simp [hq]

  have h_nodup_len2 : ∀ (occ : List ℕ) (p : ℕ),
      occ.Nodup → occ.length = 2 → p ∈ occ →
      ∃ q₀, q₀ ∈ occ ∧ q₀ ≠ p ∧ ∀ q, q ∈ occ ↔ q = p ∨ q = q₀ := by
    intro occ p hnodup hlen hp
    rcases occ with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · rw [List.nodup_cons, List.mem_singleton] at hnodup
      have hab : a ≠ b := hnodup.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨b, by simp, hab.symm, ?_⟩
        intro q; simp
      · refine ⟨a, by simp, hab, ?_⟩
        intro q; simp [or_comm]
    · simp at hlen

  have h_sigmaRes : ∀ (n : ℕ) (v : List Bool) (p : ℕ), p < 4 * n →
      sigmaResFlat v p < 4 * n ∧ sigmaResFlat v (sigmaResFlat v p) = p := by
    intro n v p hp
    have hr : p / 4 < n := by omega
    have hj_cases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    cases hb : v.getD (p / 4) false
    · rcases hj_cases with hj0 | hj1 | hj2 | hj3
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 1 := by
          simp only [sigmaResFlat, hb, hj0, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 1) % 4 = 1 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 0 := by
          simp only [sigmaResFlat, hb, hj1, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 0) % 4 = 0 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 3 := by
          simp only [sigmaResFlat, hb, hj2, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 3) % 4 = 3 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 2 := by
          simp only [sigmaResFlat, hb, hj3, Bool.false_eq_true, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 2) % 4 = 2 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, Bool.false_eq_true, ↓reduceIte]
        omega
    · rcases hj_cases with hj0 | hj1 | hj2 | hj3
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 3 := by
          simp only [sigmaResFlat, hb, hj0, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 3) % 4 = 3 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 2 := by
          simp only [sigmaResFlat, hb, hj1, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 2) % 4 = 2 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 1 := by
          simp only [sigmaResFlat, hb, hj2, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 1) % 4 = 1 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega
      · have hq : sigmaResFlat v p = 4 * (p / 4) + 0 := by
          simp only [sigmaResFlat, hb, hj3, ↓reduceIte]
        rw [hq]
        refine ⟨by omega, ?_⟩
        have hdiv : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
        have hmod : (4 * (p / 4) + 0) % 4 = 0 := by omega
        simp only [sigmaResFlat, hdiv, hb, hmod, ↓reduceIte]
        omega

  have h_mem_dedupNat : ∀ (xs : List ℕ) (y : ℕ), y ∈ dedupNat xs ↔ y ∈ xs := by
    intro xs
    induction xs with
    | nil =>
        intro y
        simp [dedupNat]
    | cons x tl ih =>
        intro y
        dsimp only [dedupNat]
        split_ifs with hc
        · rw [List.contains_iff_mem, ih x] at hc
          rw [ih y, List.mem_cons]
          exact ⟨fun hy => Or.inr hy, fun h => h.elim (fun heq => heq ▸ hc) id⟩
        · simp [List.mem_cons, ih y]

  have hConj1 : ∀ D : PlanarDiagram, IsWellFormedDiagram D →
      (∀ p < 4 * D.length,
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * D.length) ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
        sigmaArcFlat D (sigmaArcFlat D p) = p ∧
        ∀ q < 4 * D.length, q ≠ p →
          ((diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 ↔
            q = sigmaArcFlat D p)) ∧
      (∀ (v : List Bool) (p : ℕ), p < 4 * D.length →
        sameCircleFlat D v p p = true ∧
        sameCircleFlat D v p (sigmaArcFlat D p) = true ∧
        sameCircleFlat D v p (sigmaResFlat v p) = true ∧
        (∀ q : ℕ, sameCircleFlat D v p q = true →
          q < 4 * D.length ∧ sameCircleFlat D v q p = true) ∧
        (∀ q r : ℕ, sameCircleFlat D v p q = true → sameCircleFlat D v q r = true →
          sameCircleFlat D v p r = true) ∧
        (∀ P : ℕ → Prop, P p →
          (∀ x < 4 * D.length, P x → P (sigmaArcFlat D x) ∧ P (sigmaResFlat v x)) →
          ∀ q : ℕ, sameCircleFlat D v p q = true → P q)) := by
    intro D hWF
    set n := D.length
    let arcs := diagramAllArcsFlat D
    have harcs_len : arcs.length = 4 * n := h_arcs_len D
    have harcs_eq_map : arcs = (List.range (4 * n)).map (fun q => arcs.getD q 0) := by
      apply List.ext_getElem
      · rw [harcs_len, List.length_map, List.length_range]
      · intro i hi1 hi2
        rw [List.getElem_map, List.getElem_range]
        exact (h_getD_lt arcs 0 i hi1).symm
    have h_arc_base : ∀ p < 4 * n,
        sigmaArcFlat D p < 4 * n ∧
        sigmaArcFlat D p ≠ p ∧
        arcs.getD p 0 ∈ Set.Icc 1 (2 * n) ∧
        arcs.getD (sigmaArcFlat D p) 0 = arcs.getD p 0 ∧
        ∀ q < 4 * n, q ≠ p → (arcs.getD q 0 = arcs.getD p 0 ↔ q = sigmaArcFlat D p) := by
      intro p hp
      let lbl := arcs.getD p 0
      let occ := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == lbl)
      have hocc_nodup : occ.Nodup := List.Nodup.filter _ List.nodup_range
      have hocc_mem : ∀ q, q ∈ occ ↔ q < 4 * n ∧ arcs.getD q 0 = lbl := by
        intro q
        simp only [occ, List.mem_filter, List.mem_range, beq_iff_eq]
      have hocc_len : occ.length = arcs.count lbl := by
        have h := h_count_map_filter (List.range (4 * n)) (fun q => arcs.getD q 0) lbl
        rw [← harcs_eq_map] at h
        exact h.symm
      have hp_mem : p ∈ occ := (hocc_mem p).mpr ⟨hp, rfl⟩
      have hpos : 1 ≤ occ.length := List.length_pos_of_mem hp_mem
      have hcnt := h_wf_arc_count D hWF lbl
      have h_bounds : 1 ≤ lbl ∧ lbl ≤ 2 * n := by
        rw [hocc_len, hcnt] at hpos
        split_ifs at hpos with hb
        · exact hb
        · omega
      have hlen2 : occ.length = 2 := by
        rw [hocc_len, hcnt]
        split_ifs with hb
        · rfl
        · exact False.elim (hb h_bounds)
      obtain ⟨q₀, hq₀_mem, hq₀_ne, hq₀_iff⟩ := h_nodup_len2 occ p hocc_nodup hlen2 hp_mem
      have ⟨hq₀_lt, hq₀_lbl⟩ := (hocc_mem q₀).mp hq₀_mem
      let pred : ℕ → Bool := fun q => (q != p) && (arcs.getD q 0 == lbl)
      have hpred_q₀ : pred q₀ = true := by
        simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact ⟨hq₀_ne, hq₀_lbl⟩
      have hnot_none : (List.range (4 * n)).find? pred ≠ none := by
        intro hnone
        have h := (List.find?_eq_none.mp hnone) q₀ (List.mem_range.mpr hq₀_lt)
        exact h hpred_q₀
      cases hfind : (List.range (4 * n)).find? pred with
      | none => exact False.elim (hnot_none hfind)
      | some z =>
          have hsigma_eq : sigmaArcFlat D p = z := by
            unfold sigmaArcFlat
            change (match (List.range (4 * n)).find? pred with | some q => q | none => p) = z
            rw [hfind]
          have hz_lt : z < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hz_pred : pred z = true := List.find?_some hfind
          simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hz_pred
          have hz_occ : z ∈ occ := (hocc_mem z).mpr ⟨hz_lt, hz_pred.2⟩
          have hz_eq_q₀ : z = q₀ := ((hq₀_iff z).mp hz_occ).resolve_left hz_pred.1
          subst hz_eq_q₀
          rw [hsigma_eq]
          refine ⟨hq₀_lt, hq₀_ne, Set.mem_Icc.mpr h_bounds, hq₀_lbl, ?_⟩
          intro q hq_lt hq_ne
          constructor
          · intro hq_lbl
            exact ((hq₀_iff q).mp ((hocc_mem q).mpr ⟨hq_lt, hq_lbl⟩)).resolve_left hq_ne
          · rintro rfl
            exact hq₀_lbl
    have hPart1a : ∀ p < 4 * n,
        sigmaArcFlat D p < 4 * n ∧
        sigmaArcFlat D p ≠ p ∧
        arcs.getD p 0 ∈ Set.Icc 1 (2 * n) ∧
        arcs.getD (sigmaArcFlat D p) 0 = arcs.getD p 0 ∧
        sigmaArcFlat D (sigmaArcFlat D p) = p ∧
        ∀ q < 4 * n, q ≠ p → (arcs.getD q 0 = arcs.getD p 0 ↔ q = sigmaArcFlat D p) := by
      intro p hp
      obtain ⟨h1, h2, h3, h4, h6⟩ := h_arc_base p hp
      obtain ⟨_, _, _, _, h6_q⟩ := h_arc_base (sigmaArcFlat D p) h1
      have h5 : sigmaArcFlat D (sigmaArcFlat D p) = p :=
        ((h6_q p hp h2.symm).mp h4.symm).symm
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨hPart1a, ?_⟩
    intro v
    let F : Finset ℕ → Finset ℕ :=
      fun A => A ∪ A.image (sigmaArcFlat D) ∪ A.image (sigmaResFlat v)
    have h_step_toFinset : ∀ L : List ℕ, (leeStepPortFlat D v L).toFinset = F L.toFinset := by
      intro L
      ext y
      simp [F, leeStepPortFlat, h_mem_dedupNat, List.mem_append, List.mem_map,
        Finset.mem_union, Finset.mem_image]
    have h_iter_toFinset : ∀ (k x : ℕ),
        (((leeStepPortFlat D v)^[k]) [x]).toFinset = (F^[k]) {x} := by
      intro k x
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h_step_toFinset, ih]
    have h_same_iff : ∀ (x y : ℕ), sameCircleFlat D v x y = true ↔ y ∈ (F^[4 * n]) {x} := by
      intro x y
      unfold sameCircleFlat circleOfFlat
      rw [List.contains_iff_mem, ← List.mem_toFinset, h_iter_toFinset]
    have h_sub_F : ∀ A : Finset ℕ, A ⊆ F A := by
      intro A y hy
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have h_mono_F : ∀ {A B : Finset ℕ}, A ⊆ B → F A ⊆ F B := by
      intro A B hAB y hy
      simp only [F, Finset.mem_union, Finset.mem_image] at hy ⊢
      rcases hy with (hy | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · exact Or.inl (Or.inl (hAB hy))
      · exact Or.inl (Or.inr ⟨x, hAB hx, rfl⟩)
      · exact Or.inr ⟨x, hAB hx, rfl⟩
    have h_iter_props : ∀ (x : ℕ), x < 4 * n → ∀ k : ℕ,
        x ∈ (F^[k]) {x} ∧
        (F^[k]) {x} ⊆ Finset.range (4 * n) ∧
        (∀ P : ℕ → Prop, P x →
          (∀ z < 4 * n, P z → P (sigmaArcFlat D z) ∧ P (sigmaResFlat v z)) →
          ∀ q ∈ (F^[k]) {x}, P q) ∧
        (∀ A : Finset ℕ, x ∈ A → F A ⊆ A → (F^[k]) {x} ⊆ A) := by
      intro x hx k
      induction k with
      | zero =>
          refine ⟨by simp, ?_, ?_, ?_⟩
          · intro q hq
            simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hq
            subst hq
            exact Finset.mem_range.mpr hx
          · intro P hPx _ q hq
            simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hq
            exact hq ▸ hPx
          · intro A hxA _ q hq
            simp only [Function.iterate_zero_apply, Finset.mem_singleton] at hq
            exact hq ▸ hxA
      | succ k ih =>
          rcases ih with ⟨hx_mem, hsub_rng, hind, hleast⟩
          rw [Function.iterate_succ_apply']
          refine ⟨h_sub_F _ hx_mem, ?_, ?_, ?_⟩
          · intro q hq
            simp only [F, Finset.mem_union, Finset.mem_image] at hq
            rcases hq with (hq | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
            · exact hsub_rng hq
            · exact Finset.mem_range.mpr (hPart1a z (Finset.mem_range.mp (hsub_rng hz))).1
            · exact Finset.mem_range.mpr (h_sigmaRes n v z (Finset.mem_range.mp (hsub_rng hz))).1
          · intro P hPx hPstep q hq
            simp only [F, Finset.mem_union, Finset.mem_image] at hq
            rcases hq with (hq | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
            · exact hind P hPx hPstep q hq
            · exact (hPstep z (Finset.mem_range.mp (hsub_rng hz)) (hind P hPx hPstep z hz)).1
            · exact (hPstep z (Finset.mem_range.mp (hsub_rng hz)) (hind P hPx hPstep z hz)).2
          · intro A hxA hFA
            exact (h_mono_F (hleast A hxA hFA)).trans hFA
    have h_stab : ∀ x < 4 * n, F ((F^[4 * n]) {x}) = (F^[4 * n]) {x} := by
      intro x hx
      by_contra hne
      have h_step_ne : ∀ j ≤ 4 * n, (F^[j + 1]) {x} ≠ (F^[j]) {x} := by
        intro j hj heq
        have hF_eq : F ((F^[j]) {x}) = (F^[j]) {x} := by
          rw [← Function.iterate_succ_apply' F j {x}, heq]
        have h_const : ∀ d : ℕ, (F^[j + d]) {x} = (F^[j]) {x} := by
          intro d
          induction d with
          | zero => rfl
          | succ d ihd =>
              have h_add : j + (d + 1) = (j + d) + 1 := by omega
              rw [h_add, Function.iterate_succ_apply', ihd, hF_eq]
        have h_at_4n : (F^[4 * n]) {x} = (F^[j]) {x} := by
          have hd := h_const (4 * n - j)
          rwa [Nat.add_sub_of_le hj] at hd
        apply hne
        rw [h_at_4n, hF_eq]
      have h_card_lb : ∀ j ≤ 4 * n, j + 1 ≤ ((F^[j]) {x}).card := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
            have hj_le : j ≤ 4 * n := by omega
            have hssub : (F^[j]) {x} ⊂ (F^[j + 1]) {x} := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, (h_step_ne j hj_le).symm⟩
              rw [Function.iterate_succ_apply']
              exact h_sub_F _
            have hlt := Finset.card_lt_card hssub
            have hprev := ihj hj_le
            omega
      have h_lb := h_card_lb (4 * n) (le_refl _)
      have h_ub : ((F^[4 * n]) {x}).card ≤ 4 * n := by
        have h := Finset.card_le_card (h_iter_props x hx (4 * n)).2.1
        rwa [Finset.card_range] at h
      omega
    intro p hp
    have ⟨hp_mem, hp_rng, hp_ind, hp_least⟩ := h_iter_props p hp (4 * n)
    have hp_stab := h_stab p hp
    refine ⟨(h_same_iff p p).mpr hp_mem, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h_same_iff, ← hp_stab]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩))
    · rw [h_same_iff, ← hp_stab]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩)
    · intro q hq_same
      have hq_mem : q ∈ (F^[4 * n]) {p} := (h_same_iff p q).mp hq_same
      have hq_lt : q < 4 * n := Finset.mem_range.mp (hp_rng hq_mem)
      refine ⟨hq_lt, (h_same_iff q p).mpr ?_⟩
      by_contra hp_not_in_q
      let B : Finset ℕ := Finset.range (4 * n) \ (F^[4 * n]) {q}
      have hq_stab := h_stab q hq_lt
      have hFB : F B ⊆ B := by
        intro y hy
        simp only [F, Finset.mem_union, Finset.mem_image] at hy
        rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
        · exact hy
        · simp only [B, Finset.mem_sdiff, Finset.mem_range] at hz ⊢
          have ⟨hz_arc_lt, _, _, _, hz_arc_inv, _⟩ := hPart1a z hz.1
          refine ⟨hz_arc_lt, fun hy_in_q => hz.2 ?_⟩
          rw [← hz_arc_inv, ← hq_stab]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨sigmaArcFlat D z, hy_in_q, rfl⟩))
        · simp only [B, Finset.mem_sdiff, Finset.mem_range] at hz ⊢
          have ⟨hz_res_lt, hz_res_inv⟩ := h_sigmaRes n v z hz.1
          refine ⟨hz_res_lt, fun hy_in_q => hz.2 ?_⟩
          rw [← hz_res_inv, ← hq_stab]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨sigmaResFlat v z, hy_in_q, rfl⟩)
      have hpB : p ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp, hp_not_in_q⟩
      have hqB : q ∈ B := hp_least B hpB hFB hq_mem
      exact (Finset.mem_sdiff.mp hqB).2 (h_iter_props q hq_lt (4 * n)).1
    · intro q r hqp hqr
      have hq_mem : q ∈ (F^[4 * n]) {p} := (h_same_iff p q).mp hqp
      have hq_lt : q < 4 * n := Finset.mem_range.mp (hp_rng hq_mem)
      have hr_mem : r ∈ (F^[4 * n]) {q} := (h_same_iff q r).mp hqr
      have hsub : (F^[4 * n]) {q} ⊆ (F^[4 * n]) {p} :=
        (h_iter_props q hq_lt (4 * n)).2.2.2 ((F^[4 * n]) {p}) hq_mem (le_of_eq hp_stab)
      exact (h_same_iff p r).mpr (hsub hr_mem)
    · intro P hPp hPstep q hqp
      exact hp_ind P hPp hPstep q ((h_same_iff p q).mp hqp)

  
  
  
  have h_find_range_some : ∀ (M p : ℕ) (pred : ℕ → Bool), p < M →
      ((List.range M).find? pred = some p ↔ pred p = true ∧ ∀ q < p, pred q = false) := by
    intro M
    induction M with
    | zero =>
        intro p _ hp
        omega
    | succ M ih =>
        intro p pred hp
        rw [List.range_succ, List.find?_append]
        by_cases hpM : p < M
        · constructor
          · intro hfind
            cases hleft : (List.range M).find? pred with
            | none =>
                rw [hleft, Option.none_or] at hfind
                have hp_mem := List.mem_of_find?_eq_some hfind
                simp at hp_mem
                omega
            | some z =>
                rw [hleft, Option.some_or, Option.some.injEq] at hfind
                subst hfind
                exact (ih z pred hpM).mp hleft
          · intro hcond
            rw [(ih p pred hpM).mpr hcond, Option.some_or]
        · have hpeq : p = M := by omega
          subst p
          constructor
          · intro hfind
            cases hleft : (List.range M).find? pred with
            | some z =>
                rw [hleft, Option.some_or, Option.some.injEq] at hfind
                have hz_lt := List.mem_range.mp (List.mem_of_find?_eq_some hleft)
                omega
            | none =>
                rw [hleft, Option.none_or] at hfind
                refine ⟨List.find?_some hfind, ?_⟩
                intro q hq
                exact Bool.eq_false_iff.mpr ((List.find?_eq_none.mp hleft) q (List.mem_range.mpr hq))
          · rintro ⟨hpredM, hlt⟩
            have hnone : (List.range M).find? pred = none := by
              rw [List.find?_eq_none]
              intro q hq
              rw [hlt q (List.mem_range.mp hq)]
              decide
            rw [hnone, Option.none_or, List.find?_cons_of_pos hpredM]

  have h_filter_range_beq : ∀ (K k₀ : ℕ),
      (List.range K).filter (fun k => k == k₀) = if k₀ < K then [k₀] else [] := by
    intro K
    induction K with
    | zero =>
        intro k₀
        simp
    | succ K ih =>
        intro k₀
        rw [List.range_succ, List.filter_append, ih]
        by_cases hlt : k₀ < K
        · have hne : (K == k₀) = false := beq_false_of_ne (by omega)
          have hlt' : k₀ < K + 1 := by omega
          simp [hlt, hlt', hne]
        · by_cases heq : k₀ = K
          · subst heq
            simp
          · have hne : (K == k₀) = false := beq_false_of_ne (by omega)
            have hlt' : ¬ (k₀ < K + 1) := by omega
            simp [hlt, hlt', hne]

  have hConj2 : ∀ (D₁ D₂ : PlanarDiagram) (v₁ v₂ : List Bool) (N₀ : ℕ),
      IsWellFormedDiagram D₁ → IsWellFormedDiagram D₂ →
      N₀ ≤ 4 * D₁.length → N₀ ≤ 4 * D₂.length →
      (∀ p < N₀, ∀ q < N₀, sameCircleFlat D₂ v₂ p q = sameCircleFlat D₁ v₁ p q) →
      (∀ p : ℕ, N₀ ≤ p → p < 4 * D₁.length → ∃ q < N₀, sameCircleFlat D₁ v₁ p q = true) →
      ((∀ p : ℕ, N₀ ≤ p → p < 4 * D₂.length → ∃ q < N₀, sameCircleFlat D₂ v₂ p q = true) →
        circleRepsFlat D₂ v₂ = circleRepsFlat D₁ v₁) ∧
      (∀ lp : ℕ, N₀ ≤ lp → lp < 4 * D₂.length →
        (∀ q : ℕ, sameCircleFlat D₂ v₂ lp q = true → lp ≤ q) →
        (∀ p : ℕ, N₀ ≤ p → p < 4 * D₂.length → sameCircleFlat D₂ v₂ lp p = false →
          ∃ q < N₀, sameCircleFlat D₂ v₂ p q = true) →
        circleRepsFlat D₂ v₂ = circleRepsFlat D₁ v₁ ++ [lp]) := by
    intro D₁ D₂ v₁ v₂ N₀ hWF₁ hWF₂ hN₁ hN₂ hAgree hTail₁
    let isRep := fun (D : PlanarDiagram) (v : List Bool) (p : ℕ) =>
      (List.range (4 * D.length)).find? (fun q => sameCircleFlat D v p q) == some p
    have h_isRep_iff : ∀ (D : PlanarDiagram) (v : List Bool), IsWellFormedDiagram D →
        ∀ p < 4 * D.length,
          (isRep D v p = true ↔ ∀ q < p, sameCircleFlat D v p q = false) := by
      intro D v hWF p hp
      dsimp only [isRep]
      rw [beq_iff_eq, h_find_range_some (4 * D.length) p _ hp]
      have hrefl : sameCircleFlat D v p p = true := ((hConj1 D hWF).2 v p hp).1
      exact ⟨fun h => h.2, fun h => ⟨hrefl, h⟩⟩
    have hD₁_eq : circleRepsFlat D₁ v₁ = (List.range N₀).filter (isRep D₁ v₁) := by
      change (List.range (4 * D₁.length)).filter (isRep D₁ v₁) = _
      have hrng₁ : List.range (4 * D₁.length) =
          List.range N₀ ++ (List.range (4 * D₁.length - N₀)).map (fun x => N₀ + x) := by
        rw [← List.range_add, Nat.add_sub_of_le hN₁]
      rw [hrng₁, List.filter_append]
      have hnil : (((List.range (4 * D₁.length - N₀)).map (fun x => N₀ + x)).filter
          (isRep D₁ v₁)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp_mem
        rw [List.mem_map] at hp_mem
        rcases hp_mem with ⟨k, hk_mem, rfl⟩
        have hk_lt : k < 4 * D₁.length - N₀ := List.mem_range.mp hk_mem
        have hp_lt : N₀ + k < 4 * D₁.length := by omega
        obtain ⟨q, hq_lt, hq_same⟩ := hTail₁ (N₀ + k) (by omega) hp_lt
        intro hrep_true
        have hall := (h_isRep_iff D₁ v₁ hWF₁ (N₀ + k) hp_lt).mp hrep_true
        have hfalse := hall q (by omega)
        rw [hq_same] at hfalse
        cases hfalse
      rw [hnil, List.append_nil]
    have hD₂_split : circleRepsFlat D₂ v₂ =
        circleRepsFlat D₁ v₁ ++
          ((List.range (4 * D₂.length - N₀)).map (fun x => N₀ + x)).filter (isRep D₂ v₂) := by
      change (List.range (4 * D₂.length)).filter (isRep D₂ v₂) = _
      have hrng₂ : List.range (4 * D₂.length) =
          List.range N₀ ++ (List.range (4 * D₂.length - N₀)).map (fun x => N₀ + x) := by
        rw [← List.range_add, Nat.add_sub_of_le hN₂]
      rw [hrng₂, List.filter_append, hD₁_eq]
      congr 1
      apply List.filter_congr
      intro p hp_mem
      have hp_lt : p < N₀ := List.mem_range.mp hp_mem
      apply Bool.eq_iff_iff.mpr
      rw [h_isRep_iff D₂ v₂ hWF₂ p (by omega), h_isRep_iff D₁ v₁ hWF₁ p (by omega)]
      constructor
      · intro h q hq
        rw [← hAgree p hp_lt q (by omega)]
        exact h q hq
      · intro h q hq
        rw [hAgree p hp_lt q (by omega)]
        exact h q hq
    refine ⟨?_, ?_⟩
    · intro hTail₂
      rw [hD₂_split]
      have hnil : (((List.range (4 * D₂.length - N₀)).map (fun x => N₀ + x)).filter
          (isRep D₂ v₂)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp_mem
        rw [List.mem_map] at hp_mem
        rcases hp_mem with ⟨k, hk_mem, rfl⟩
        have hk_lt : k < 4 * D₂.length - N₀ := List.mem_range.mp hk_mem
        have hp_lt : N₀ + k < 4 * D₂.length := by omega
        obtain ⟨q, hq_lt, hq_same⟩ := hTail₂ (N₀ + k) (by omega) hp_lt
        intro hrep_true
        have hall := (h_isRep_iff D₂ v₂ hWF₂ (N₀ + k) hp_lt).mp hrep_true
        have hfalse := hall q (by omega)
        rw [hq_same] at hfalse
        cases hfalse
      rw [hnil, List.append_nil]
    · intro lp hlp_ge hlp_lt hlp_min hlp_rest
      rw [hD₂_split, List.filter_map]
      have hcongr : (List.range (4 * D₂.length - N₀)).filter (isRep D₂ v₂ ∘ fun x => N₀ + x) =
          (List.range (4 * D₂.length - N₀)).filter (fun k => k == lp - N₀) := by
        apply List.filter_congr
        intro k hk_mem
        have hk_lt : k < 4 * D₂.length - N₀ := List.mem_range.mp hk_mem
        have hp_lt : N₀ + k < 4 * D₂.length := by omega
        dsimp only [Function.comp_apply]
        by_cases hkeq : k = lp - N₀
        · have hpeq : N₀ + k = lp := by omega
          rw [hpeq, hkeq, beq_self_eq_true]
          rw [h_isRep_iff D₂ v₂ hWF₂ lp hlp_lt]
          intro q hq_lt
          cases hsq : sameCircleFlat D₂ v₂ lp q
          · rfl
          · have hge := hlp_min q hsq
            omega
        · have hpne : N₀ + k ≠ lp := by omega
          have hbeq_f : (k == lp - N₀) = false := beq_false_of_ne hkeq
          rw [hbeq_f]
          apply Bool.eq_false_iff.mpr
          intro hrep_true
          have hall := (h_isRep_iff D₂ v₂ hWF₂ (N₀ + k) hp_lt).mp hrep_true
          cases hsame : sameCircleFlat D₂ v₂ lp (N₀ + k)
          · obtain ⟨q, hq_lt, hq_same⟩ := hlp_rest (N₀ + k) (by omega) hp_lt hsame
            have hfalse := hall q (by omega)
            rw [hq_same] at hfalse
            cases hfalse
          · have hle : lp ≤ N₀ + k := hlp_min (N₀ + k) hsame
            have hsymm : sameCircleFlat D₂ v₂ (N₀ + k) lp = true :=
              (((hConj1 D₂ hWF₂).2 v₂ lp hlp_lt).2.2.2.1 (N₀ + k) hsame).2
            have hfalse := hall lp (by omega)
            rw [hsymm] at hfalse
            cases hfalse
      have h_sub_lt : lp - N₀ < 4 * D₂.length - N₀ := by omega
      rw [hcongr, h_filter_range_beq]
      simp only [h_sub_lt, ↓reduceIte, List.map_cons, List.map_nil, Nat.add_sub_of_le hlp_ge]

  
  
  
  have hConj3 : ∀ L : CheckerboardLink, IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
      (∀ a ∈ Set.Icc 1 (2 * L.crossings.length),
        entryPortOfArc L.crossings a < 4 * L.crossings.length ∧
        (diagramAllArcsFlat L.crossings).getD (entryPortOfArc L.crossings a) 0 = a ∧
        refPortIn L.crossings (entryPortOfArc L.crossings a) = true) ∧
      (∀ g : LinkLeeGen,
        (allValidLinkLeeGens L).contains g = true ↔
          isValidLeeGen L.crossings (g.1, g.2.1) = true ∧ g.2.2.length = L.numFree) ∧
      (∀ o : List Bool × List Bool, IsValidLinkOri L o →
        ∀ p < 4 * L.crossings.length,
          portRightCol L o (sigmaArcFlat L.crossings p) = portRightCol L o p ∧
          portRightCol L o (sigmaResFlat (oriRes L o) p) = portRightCol L o p) ∧
      (∀ (rootPos : Bool) (σ : List Bool),
        IsValidLinkOri L (permissibleOri L rootPos σ)) ∧
      (∀ (extP : List ℕ) (o : List Bool × List Bool),
        (∀ p ∈ extP, p < 4 * L.crossings.length) →
        IsValidLinkOri L o →
        ExtColorSupported L extP (portRightCol L o) (freeRightCol L o) (canonicalCocycle L o)) := by
    intro L hL hn
    rcases hL with ⟨hL_wf_or, hlen_cb, hlen_frc, hlen_psc, hlen_fsc,
      hCB1, hCB2, hPSC_arc, hPSC_opp, _, _, _⟩
    set D := L.crossings
    set n := D.length
    have ⟨hWF, hRefFlip⟩ :
        IsWellFormedDiagram D ∧
          ∀ p < 4 * n, refPortIn D (sigmaArcFlat D p) = !refPortIn D p := by
      rcases hL_wf_or with ⟨hn0, _⟩ | hgood
      · omega
      · exact hgood
    have ⟨hArc, hCirc⟩ := hConj1 D hWF

    
    
    
    have hSub3a : ∀ a ∈ Set.Icc 1 (2 * n),
        entryPortOfArc D a < 4 * n ∧
        (diagramAllArcsFlat D).getD (entryPortOfArc D a) 0 = a ∧
        refPortIn D (entryPortOfArc D a) = true := by
      intro a ha_icc
      have ha_bounds : 1 ≤ a ∧ a ≤ 2 * n := Set.mem_Icc.mp ha_icc
      let arcs := diagramAllArcsFlat D
      have harcs_len : arcs.length = 4 * n := h_arcs_len D
      have hcnt_pos : 0 < arcs.count a := by
        rw [h_wf_arc_count D hWF a]
        split_ifs with hb
        · omega
        · exact False.elim (hb ha_bounds)
      have ha_mem : a ∈ arcs := List.count_pos_iff.mp hcnt_pos
      obtain ⟨p₀, hp₀_len, hp₀_elem⟩ := List.mem_iff_getElem.mp ha_mem
      have hp₀_lt : p₀ < 4 * n := harcs_len ▸ hp₀_len
      have hp₀_lbl : arcs.getD p₀ 0 = a := by
        rw [h_getD_lt arcs 0 p₀ hp₀_len]
        exact hp₀_elem
      let p₁ := if refPortIn D p₀ then p₀ else sigmaArcFlat D p₀
      have ⟨hp₁_lt, hp₁_lbl, hp₁_ref⟩ :
          p₁ < 4 * n ∧ arcs.getD p₁ 0 = a ∧ refPortIn D p₁ = true := by
        dsimp only [p₁]
        cases href : refPortIn D p₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ⟨hq_lt, _, _, hq_lbl, _, _⟩ := hArc p₀ hp₀_lt
          refine ⟨hq_lt, hq_lbl.trans hp₀_lbl, ?_⟩
          rw [hRefFlip p₀ hp₀_lt, href]
          rfl
        · simp only [↓reduceIte]
          exact ⟨hp₀_lt, hp₀_lbl, href⟩
      let pred : ℕ → Bool := fun p => (arcs.getD p 0 == a) && refPortIn D p
      have hpred₁ : pred p₁ = true := by
        simp only [pred, Bool.and_eq_true, beq_iff_eq]
        exact ⟨hp₁_lbl, hp₁_ref⟩
      have hnot_none : (List.range (4 * n)).find? pred ≠ none := by
        intro hnone
        exact (List.find?_eq_none.mp hnone) p₁ (List.mem_range.mpr hp₁_lt) hpred₁
      cases hfind : (List.range (4 * n)).find? pred with
      | none => exact False.elim (hnot_none hfind)
      | some p_star =>
          have hent_eq : entryPortOfArc D a = p_star := by
            unfold entryPortOfArc
            change ((List.range (4 * n)).find? pred).getD 0 = p_star
            rw [hfind, Option.getD_some]
          have hp_star_lt : p_star < 4 * n :=
            List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hp_star_pred : pred p_star = true := List.find?_some hfind
          simp only [pred, Bool.and_eq_true, beq_iff_eq] at hp_star_pred
          rw [hent_eq]
          exact ⟨hp_star_lt, hp_star_pred.1, hp_star_pred.2⟩

    
    
    
    have h_same_fun_eq : ∀ (v : List Bool) (p x : ℕ),
        p < 4 * n → x < 4 * n → sameCircleFlat D v p x = true →
        (fun q => sameCircleFlat D v x q) = (fun q => sameCircleFlat D v p q) := by
      intro v p x hp hx hpx
      funext q
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hxq
        exact ((hCirc v p hp).2.2.2.2.1 x q hpx hxq)
      · intro hpq
        have hxp : sameCircleFlat D v x p = true := ((hCirc v p hp).2.2.2.1 x hpx).2
        exact ((hCirc v x hx).2.2.2.2.1 p q hxp hpq)

    have h_reps_spec : ∀ v : List Bool,
        (circleRepsFlat D v).Nodup ∧
        (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
        (∀ p < 4 * n, ∃ r ∈ circleRepsFlat D v, sameCircleFlat D v r p = true) ∧
        (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, ∀ x < 4 * n,
          sameCircleFlat D v r₁ x = true → sameCircleFlat D v r₂ x = true → r₁ = r₂) := by
      intro v
      let ports := List.range (4 * n)
      refine ⟨List.Nodup.filter _ List.nodup_range, ?_, ?_, ?_⟩
      · intro r hr
        unfold circleRepsFlat at hr
        exact List.mem_range.mp (List.mem_filter.mp hr).1
      · intro p hp
        have hrefl : sameCircleFlat D v p p = true := (hCirc v p hp).1
        have hnot_none : ports.find? (fun q => sameCircleFlat D v p q) ≠ none := by
          intro hnone
          exact (List.find?_eq_none.mp hnone) p (List.mem_range.mpr hp) hrefl
        cases hfind : ports.find? (fun q => sameCircleFlat D v p q) with
        | none => exact False.elim (hnot_none hfind)
        | some r =>
            have hr_lt : r < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have hpr : sameCircleFlat D v p r = true := List.find?_some hfind
            have hrp : sameCircleFlat D v r p = true := ((hCirc v p hp).2.2.2.1 r hpr).2
            have hr_mem : r ∈ circleRepsFlat D v := by
              unfold circleRepsFlat
              rw [List.mem_filter]
              refine ⟨List.mem_range.mpr hr_lt, ?_⟩
              rw [beq_iff_eq, h_same_fun_eq v p r hp hr_lt hpr]
              exact hfind
            exact ⟨r, hr_mem, hrp⟩
      · intro r₁ hr₁ r₂ hr₂ x hx hr₁x hr₂x
        unfold circleRepsFlat at hr₁ hr₂
        rw [List.mem_filter, List.mem_range, beq_iff_eq] at hr₁ hr₂
        have hxr₂ : sameCircleFlat D v x r₂ = true := ((hCirc v r₂ hr₂.1).2.2.2.1 x hr₂x).2
        have hr₁r₂ : sameCircleFlat D v r₁ r₂ = true :=
          (hCirc v r₁ hr₁.1).2.2.2.2.1 x r₂ hr₁x hxr₂
        have hfeq := h_same_fun_eq v r₁ r₂ hr₁.1 hr₂.1 hr₁r₂
        have hsome : some r₂ = some r₁ := by
          rw [← hr₂.2, ← hr₁.2, hfeq]
        exact (Option.some.inj hsome).symm

    
    
    
    have h_labelings_ind : ∀ (v : List Bool) (rs : List ℕ),
        rs.Nodup →
        (∀ r ∈ rs, r < 4 * n) →
        (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, ∀ x < 4 * n,
          sameCircleFlat D v r₁ x = true → sameCircleFlat D v r₂ x = true → r₁ = r₂) →
        let fl := rs.foldr
          (fun rep acc =>
            let c := circleOfFlat D v rep
            acc.map (fun f => setCircleLabelFlat n c false f) ++
            acc.map (fun f => setCircleLabelFlat n c true f))
          [List.replicate (4 * n) false]
        fl.Nodup ∧
        ∀ f : List Bool, f ∈ fl ↔
          f.length = 4 * n ∧
          (∀ r ∈ rs, ∀ p < 4 * n,
            sameCircleFlat D v r p = true → f.getD p false = f.getD r false) ∧
          (∀ p < 4 * n,
            (∀ r ∈ rs, sameCircleFlat D v r p = false) → f.getD p false = false) := by
      intro v rs hrs_nodup hrs_lt hrs_disj
      induction rs with
      | nil =>
          refine ⟨List.nodup_singleton _, ?_⟩
          intro f
          simp only [List.foldr_nil, List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
            implies_true, true_and, forall_const]
          constructor
          · rintro rfl
            exact ⟨List.length_replicate, fun p hp => h_getD_rep_false (4 * n) p hp⟩
          · rintro ⟨hlen, hzero⟩
            exact h_ext_bool f (List.replicate (4 * n) false) (4 * n)
              hlen List.length_replicate
              (fun p hp => (hzero p hp).trans (h_getD_rep_false (4 * n) p hp).symm)
      | cons rep tl ih =>
          rw [List.nodup_cons] at hrs_nodup
          have hrep_lt : rep < 4 * n := hrs_lt rep (by simp)
          have hrep_refl : sameCircleFlat D v rep rep = true := (hCirc v rep hrep_lt).1
          have h_tl_lt : ∀ r ∈ tl, r < 4 * n := fun r hr => hrs_lt r (by simp [hr])
          have h_tl_disj : ∀ r₁ ∈ tl, ∀ r₂ ∈ tl, ∀ x < 4 * n,
              sameCircleFlat D v r₁ x = true → sameCircleFlat D v r₂ x = true → r₁ = r₂ :=
            fun r₁ hr₁ r₂ hr₂ => hrs_disj r₁ (by simp [hr₁]) r₂ (by simp [hr₂])
          have ⟨htl_nodup, htl_mem⟩ := ih hrs_nodup.2 h_tl_lt h_tl_disj
          let stepFn := fun (r₀ : ℕ) (acc : List (List Bool)) =>
            let c := circleOfFlat D v r₀
            acc.map (fun f => setCircleLabelFlat n c false f) ++
            acc.map (fun f => setCircleLabelFlat n c true f)
          let fl_tl := tl.foldr stepFn [List.replicate (4 * n) false]
          let c := circleOfFlat D v rep
          have hc_eq : ∀ p, c.contains p = sameCircleFlat D v rep p := fun _ => rfl
          have h_disj_rep_tl : ∀ r ∈ tl, ∀ x < 4 * n,
              sameCircleFlat D v rep x = true → sameCircleFlat D v r x = false := by
            intro r hr x hx hrepx
            cases hrx : sameCircleFlat D v r x
            · rfl
            · have heq := hrs_disj rep (by simp) r (by simp [hr]) x hx hrepx hrx
              exact False.elim (hrs_nodup.1 (heq ▸ hr))
          have h_inj_b : ∀ b : Bool,
              ∀ f₁ ∈ fl_tl, ∀ f₂ ∈ fl_tl,
                setCircleLabelFlat n c b f₁ = setCircleLabelFlat n c b f₂ → f₁ = f₂ := by
            intro b f₁ hf₁ f₂ hf₂ heq
            have ⟨hlen₁, _, hzero₁⟩ := (htl_mem f₁).mp hf₁
            have ⟨hlen₂, _, hzero₂⟩ := (htl_mem f₂).mp hf₂
            apply h_ext_bool f₁ f₂ (4 * n) hlen₁ hlen₂
            intro p hp
            cases hcp : sameCircleFlat D v rep p
            · have h1 := h_setCircle_getD n c b f₁ p hp
              have h2 := h_setCircle_getD n c b f₂ p hp
              rw [heq] at h1
              rw [hc_eq p, hcp] at h1 h2
              simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
              exact h1.symm.trans h2
            · have hall_tl : ∀ r ∈ tl, sameCircleFlat D v r p = false :=
                fun r hr => h_disj_rep_tl r hr p hp hcp
              rw [hzero₁ p hp hall_tl, hzero₂ p hp hall_tl]
          change (stepFn rep fl_tl).Nodup ∧ ∀ f : List Bool, f ∈ stepFn rep fl_tl ↔ _
          refine ⟨?_, ?_⟩
          · dsimp only [stepFn]
            rw [List.nodup_append]
            refine ⟨List.Nodup.map_on (h_inj_b false) htl_nodup,
              List.Nodup.map_on (h_inj_b true) htl_nodup, ?_⟩
            intro g₁ hg₁ g₂ hg₂ heq
            rw [List.mem_map] at hg₁ hg₂
            rcases hg₁ with ⟨f₁, _, rfl⟩
            rcases hg₂ with ⟨f₂, _, rfl⟩
            have h1 := h_setCircle_getD n c false f₁ rep hrep_lt
            have h2 := h_setCircle_getD n c true f₂ rep hrep_lt
            rw [heq] at h1
            rw [hc_eq rep, hrep_refl] at h1 h2
            simp only [↓reduceIte] at h1 h2
            exact Bool.false_ne_true (h1.symm.trans h2)
          · intro f
            dsimp only [stepFn]
            constructor
            · intro hf_mem
              have ⟨b, f₀, hf₀_mem, hf_eq⟩ :
                  ∃ (b : Bool) (f₀ : List Bool),
                    f₀ ∈ fl_tl ∧ f = setCircleLabelFlat n c b f₀ := by
                rw [List.mem_append, List.mem_map, List.mem_map] at hf_mem
                rcases hf_mem with ⟨f₀, hf₀, rfl⟩ | ⟨f₀, hf₀, rfl⟩
                · exact ⟨false, f₀, hf₀, rfl⟩
                · exact ⟨true, f₀, hf₀, rfl⟩
              subst hf_eq
              have ⟨hlen₀, hconst₀, hzero₀⟩ := (htl_mem f₀).mp hf₀_mem
              refine ⟨h_setCircle_len n c b f₀, ?_, ?_⟩
              · intro r hr p hp hrp
                simp only [List.mem_cons] at hr
                rcases hr with rfl | hrtl
                · rw [h_setCircle_getD n c b f₀ p hp, h_setCircle_getD n c b f₀ r hrep_lt,
                    hc_eq p, hc_eq r, hrp, hrep_refl]
                  rfl
                · have hr_lt : r < 4 * n := h_tl_lt r hrtl
                  have hr_refl : sameCircleFlat D v r r = true := (hCirc v r hr_lt).1
                  have hcp_f : sameCircleFlat D v rep p = false := by
                    cases hx : sameCircleFlat D v rep p
                    · rfl
                    · have hbad := h_disj_rep_tl r hrtl p hp hx
                      rw [hrp] at hbad; cases hbad
                  have hcr_f : sameCircleFlat D v rep r = false := by
                    cases hx : sameCircleFlat D v rep r
                    · rfl
                    · have hbad := h_disj_rep_tl r hrtl r hr_lt hx
                      rw [hr_refl] at hbad; cases hbad
                  rw [h_setCircle_getD n c b f₀ p hp, h_setCircle_getD n c b f₀ r hr_lt,
                    hc_eq p, hc_eq r, hcp_f, hcr_f]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hconst₀ r hrtl p hp hrp
              · intro p hp hall
                have hcp_f : sameCircleFlat D v rep p = false := hall rep (by simp)
                have hall_tl : ∀ r ∈ tl, sameCircleFlat D v r p = false :=
                  fun r hr => hall r (by simp [hr])
                rw [h_setCircle_getD n c b f₀ p hp, hc_eq p, hcp_f]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hzero₀ p hp hall_tl
            · rintro ⟨hlen, hconst, hzero⟩
              let b := f.getD rep false
              let f₀ := setCircleLabelFlat n c false f
              have hf₀_mem : f₀ ∈ fl_tl := by
                rw [htl_mem]
                refine ⟨h_setCircle_len n c false f, ?_, ?_⟩
                · intro r hr p hp hrp
                  have hr_lt : r < 4 * n := h_tl_lt r hr
                  have hr_refl : sameCircleFlat D v r r = true := (hCirc v r hr_lt).1
                  have hcp_f : sameCircleFlat D v rep p = false := by
                    cases hx : sameCircleFlat D v rep p
                    · rfl
                    · have hbad := h_disj_rep_tl r hr p hp hx
                      rw [hrp] at hbad; cases hbad
                  have hcr_f : sameCircleFlat D v rep r = false := by
                    cases hx : sameCircleFlat D v rep r
                    · rfl
                    · have hbad := h_disj_rep_tl r hr r hr_lt hx
                      rw [hr_refl] at hbad; cases hbad
                  rw [h_setCircle_getD n c false f p hp, h_setCircle_getD n c false f r hr_lt,
                    hc_eq p, hc_eq r, hcp_f, hcr_f]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hconst r (by simp [hr]) p hp hrp
                · intro p hp hall_tl
                  rw [h_setCircle_getD n c false f p hp, hc_eq p]
                  cases hcp : sameCircleFlat D v rep p
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    apply hzero p hp
                    intro r hr
                    simp only [List.mem_cons] at hr
                    rcases hr with rfl | hrtl
                    · exact hcp
                    · exact hall_tl r hrtl
                  · simp only [↓reduceIte]
              have h_reconstruct : setCircleLabelFlat n c b f₀ = f := by
                apply h_ext_bool _ f (4 * n) (h_setCircle_len n c b f₀) hlen
                intro p hp
                rw [h_setCircle_getD n c b f₀ p hp, hc_eq p]
                cases hcp : sameCircleFlat D v rep p
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [h_setCircle_getD n c false f p hp, hc_eq p, hcp]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                · simp only [↓reduceIte]
                  exact (hconst rep (by simp) p hp hcp).symm
              rw [List.mem_append, List.mem_map, List.mem_map]
              cases hb : b
              · left
                refine ⟨f₀, hf₀_mem, ?_⟩
                rw [← hb]
                exact h_reconstruct
              · right
                refine ⟨f₀, hf₀_mem, ?_⟩
                rw [← hb]
                exact h_reconstruct

    have h_valid_lee_const : ∀ (v f : List Bool), isValidLeeGen D (v, f) = true →
        ∀ p q : ℕ, p < 4 * n → sameCircleFlat D v p q = true →
          f.getD q false = f.getD p false := by
      intro v f hval p q hp hpq
      unfold isValidLeeGen at hval
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval
      apply (hCirc v p hp).2.2.2.2.2 (fun z => f.getD z false = f.getD p false) rfl
      · intro z hz hfz
        have hz_step := hval.2 z hz
        exact ⟨hz_step.1.trans hfz, hz_step.2.trans hfz⟩
      · exact hpq

    have h_lee_gens_spec :
        (allValidLeeGens D).Nodup ∧
        ∀ g₀ : LeeGen, g₀ ∈ allValidLeeGens D ↔ isValidLeeGen D g₀ = true := by
      refine ⟨?_, ?_⟩
      · unfold allValidLeeGens
        apply h_nodup_flatMap_disj (allBoolLists n) _ (h_allBoolLists n).1
        · intro v _
          have ⟨hrs_nd, hrs_lt, _, hrs_disj⟩ := h_reps_spec v
          have ⟨hfl_nd, _⟩ := h_labelings_ind v (circleRepsFlat D v) hrs_nd hrs_lt hrs_disj
          exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) hfl_nd
        · intro v₁ _ v₂ _ hne y hy₁ hy₂
          rw [List.mem_map] at hy₁ hy₂
          rcases hy₁ with ⟨f₁, _, rfl⟩
          rcases hy₂ with ⟨f₂, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      · rintro ⟨v, f⟩
        unfold allValidLeeGens
        rw [List.mem_flatMap]
        have ⟨hrs_nd, hrs_lt, hrs_cov, hrs_disj⟩ := h_reps_spec v
        have ⟨_, hfl_mem⟩ := h_labelings_ind v (circleRepsFlat D v) hrs_nd hrs_lt hrs_disj
        constructor
        · rintro ⟨v', hv'_mem, hf_map⟩
          rw [List.mem_map] at hf_map
          rcases hf_map with ⟨f', hf'_mem, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hv_len : v'.length = n := ((h_allBoolLists n).2 v').mp hv'_mem
          have ⟨hf_len, hf_const, _⟩ := (hfl_mem f').mp hf'_mem
          unfold isValidLeeGen
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
          refine ⟨⟨hv_len, hf_len⟩, ?_⟩
          intro p hp
          obtain ⟨r, hr_mem, hrp⟩ := hrs_cov p hp
          have hr_lt : r < 4 * n := hrs_lt r hr_mem
          have h_arc_lt : sigmaArcFlat D p < 4 * n := (hArc p hp).1
          have h_res_lt : sigmaResFlat v' p < 4 * n := (h_sigmaRes n v' p hp).1
          have hr_arc : sameCircleFlat D v' r (sigmaArcFlat D p) = true :=
            (hCirc v' r hr_lt).2.2.2.2.1 p (sigmaArcFlat D p) hrp (hCirc v' p hp).2.1
          have hr_res : sameCircleFlat D v' r (sigmaResFlat v' p) = true :=
            (hCirc v' r hr_lt).2.2.2.2.1 p (sigmaResFlat v' p) hrp (hCirc v' p hp).2.2.1
          have h1 := hf_const r hr_mem p hp hrp
          have h2 := hf_const r hr_mem (sigmaArcFlat D p) h_arc_lt hr_arc
          have h3 := hf_const r hr_mem (sigmaResFlat v' p) h_res_lt hr_res
          exact ⟨h2.trans h1.symm, h3.trans h1.symm⟩
        · intro hval
          have hv_len_and : v.length = n ∧ f.length = 4 * n := by
            unfold isValidLeeGen at hval
            simp only [Bool.and_eq_true, beq_iff_eq] at hval
            exact hval.1
          refine ⟨v, ((h_allBoolLists n).2 v).mpr hv_len_and.1, List.mem_map.mpr ⟨f, ?_, rfl⟩⟩
          unfold allCircleLabelingsFlat
          rw [hfl_mem]
          refine ⟨hv_len_and.2, ?_, ?_⟩
          · intro r hr p _ hrp
            exact h_valid_lee_const v f hval r p (hrs_lt r hr) hrp
          · intro p hp hall_false
            obtain ⟨r, hr_mem, hrp⟩ := hrs_cov p hp
            have hfalse := hall_false r hr_mem
            rw [hrp] at hfalse
            cases hfalse

    have h_link_gens_nodup : (allValidLinkLeeGens L).Nodup := by
      unfold allValidLinkLeeGens
      apply h_nodup_flatMap_disj (allValidLeeGens D) _ h_lee_gens_spec.1
      · intro g₀ _
        exact List.Nodup.map
          (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
          (h_allBoolLists L.numFree).1
      · intro g₁ _ g₂ _ hne y hy₁ hy₂
        rw [List.mem_map] at hy₁ hy₂
        rcases hy₁ with ⟨ff₁, _, rfl⟩
        rcases hy₂ with ⟨ff₂, _, heq⟩
        rcases Prod.mk.inj heq with ⟨hv_eq, hrest_eq⟩
        rcases Prod.mk.inj hrest_eq with ⟨hfp_eq, _⟩
        apply hne
        exact Prod.ext hv_eq.symm hfp_eq.symm

    have hSub3b : ∀ g : LinkLeeGen,
        (allValidLinkLeeGens L).contains g = true ↔
          isValidLeeGen D (g.1, g.2.1) = true ∧ g.2.2.length = L.numFree := by
      rintro ⟨v, fp, ff⟩
      rw [List.contains_iff_mem]
      unfold allValidLinkLeeGens
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨⟨v', fp'⟩, hg₀_mem, hff_map⟩
        rw [List.mem_map] at hff_map
        rcases hff_map with ⟨ff', hff'_mem, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
        exact ⟨(h_lee_gens_spec.2 (v', fp')).mp hg₀_mem,
          ((h_allBoolLists L.numFree).2 ff').mp hff'_mem⟩
      · rintro ⟨hval, hff_len⟩
        refine ⟨(v, fp), (h_lee_gens_spec.2 (v, fp)).mpr hval, List.mem_map.mpr ?_⟩
        exact ⟨ff, ((h_allBoolLists L.numFree).2 ff).mpr hff_len, rfl⟩

    
    
    
    let cb := fun (p : ℕ) => L.cornerColor.getD p false
    have h_cb_pred : ∀ p < 4 * n,
        cb (4 * (p / 4) + (p % 4 + 3) % 4) = !cb p := by
      intro p hp
      have hr : p / 4 < n := by omega
      have hj3 : (p % 4 + 3) % 4 < 4 := by omega
      have hmod : ((p % 4 + 3) % 4 + 1) % 4 = p % 4 := by omega
      have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
      have hstep := hCB1 (p / 4) hr ((p % 4 + 3) % 4) hj3
      rw [hmod, hp_eq] at hstep
      exact h_bool_neg_symm (cb p) _ hstep

    have h_portRightCol_eq : ∀ (o : List Bool × List Bool) (p : ℕ), p < 4 * n →
        portRightCol L o p = (o.1.getD p false == cb p) := by
      intro o p hp
      unfold portRightCol
      change (if o.1.getD p false then cb p else cb (4 * (p / 4) + (p % 4 + 3) % 4)) = _
      rw [h_cb_pred p hp]
      cases o.1.getD p false <;> cases cb p <;> rfl

    have hSub3c : ∀ o : List Bool × List Bool, IsValidLinkOri L o →
        ∀ p < 4 * n,
          portRightCol L o (sigmaArcFlat D p) = portRightCol L o p ∧
          portRightCol L o (sigmaResFlat (oriRes L o) p) = portRightCol L o p := by
      intro o ho p hp
      rcases ho with ⟨_, _, ho_arc, ho_opp⟩
      refine ⟨?_, ?_⟩
      · have hq_lt : sigmaArcFlat D p < 4 * n := (hArc p hp).1
        rw [h_portRightCol_eq o (sigmaArcFlat D p) hq_lt, h_portRightCol_eq o p hp]
        have hcb_arc : cb (sigmaArcFlat D p) = !cb p := by
          have hr : p / 4 < n := by omega
          have hj : p % 4 < 4 := by omega
          have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
          have h2 := hCB2 (p / 4) hr (p % 4) hj
          rw [hp_eq] at h2
          exact h2.trans (h_cb_pred p hp)
        rw [ho_arc p hp, hcb_arc, h_beq_neg_both]
      · let v_o := oriRes L o
        have hq_lt : sigmaResFlat v_o p < 4 * n := (h_sigmaRes n v_o p hp).1
        rw [h_portRightCol_eq o (sigmaResFlat v_o p) hq_lt, h_portRightCol_eq o p hp]
        let r := p / 4
        have hr : r < n := by omega
        have hj_cases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
        have hp_eq : p = 4 * r + p % 4 := by omega
        have hvo_r : v_o.getD r false = (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) :=
          h_getD_map_range n _ false r hr
        have ho2 : o.1.getD (4 * r + 2) false = !o.1.getD (4 * r) false := by
          simpa using ho_opp r hr 0 (by omega)
        have ho3 : o.1.getD (4 * r + 3) false = !o.1.getD (4 * r + 1) false := by
          simpa using ho_opp r hr 1 (by omega)
        have hc1 : cb (4 * r + 1) = !cb (4 * r) := by
          simpa [cb] using hCB1 r hr 0 (by omega)
        have hc2 : cb (4 * r + 2) = !cb (4 * r + 1) := by
          simpa [cb] using hCB1 r hr 1 (by omega)
        have hc3 : cb (4 * r + 3) = !cb (4 * r + 2) := by
          simpa [cb] using hCB1 r hr 2 (by omega)
        have h_4r0 : 4 * r + 0 = 4 * r := by omega
        rcases hj_cases with hj0 | hj1 | hj2 | hj3
        · have hres : sigmaResFlat v_o p =
              if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r + 3 else 4 * r + 1 := by
            unfold sigmaResFlat
            change (4 * r + _) = _
            rw [hvo_r, hj0]
            cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) <;> rfl
          have hp0 : p = 4 * r := by omega
          rw [hres, hp0]
          split_ifs with hbeq
          · rw [ho3, hc3, hc2, hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide
          · rw [hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide
        · have hres : sigmaResFlat v_o p =
              if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r + 2 else 4 * r := by
            unfold sigmaResFlat
            change (4 * r + _) = _
            rw [hvo_r, hj1]
            cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false)
            · exact h_4r0
            · rfl
          have hp1 : p = 4 * r + 1 := by omega
          rw [hres, hp1]
          split_ifs with hbeq
          · rw [ho2, hc2, hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide
          · rw [hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide
        · have hres : sigmaResFlat v_o p =
              if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r + 1 else 4 * r + 3 := by
            unfold sigmaResFlat
            change (4 * r + _) = _
            rw [hvo_r, hj2]
            cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) <;> rfl
          have hp2 : p = 4 * r + 2 := by omega
          rw [hres, hp2]
          split_ifs with hbeq
          · rw [ho2, hc2, hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide
          · rw [ho3, ho2, hc3, hc2, hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide
        · have hres : sigmaResFlat v_o p =
              if (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false) then 4 * r else 4 * r + 2 := by
            unfold sigmaResFlat
            change (4 * r + _) = _
            rw [hvo_r, hj3]
            cases (o.1.getD (4 * r) false == o.1.getD (4 * r + 1) false)
            · rfl
            · exact h_4r0
          have hp3 : p = 4 * r + 3 := by omega
          rw [hres, hp3]
          split_ifs with hbeq
          · rw [ho3, hc3, hc2, hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide
          · rw [ho3, ho2, hc3, hc2, hc1]
            revert hbeq
            generalize o.1.getD (4 * r) false = b0
            generalize o.1.getD (4 * r + 1) false = b1
            generalize cb (4 * r) = c0
            cases b0 <;> cases b1 <;> cases c0 <;> decide

    
    
    
    have hSub3d : ∀ (rootPos : Bool) (σ : List Bool),
        IsValidLinkOri L (permissibleOri L rootPos σ) := by
      intro rootPos σ
      let signs := rootPos :: σ
      let o := permissibleOri L rootPos σ
      have ho_getD : ∀ p < 4 * n,
          o.1.getD p false = (refPortIn D p == signs.getD (L.portSurfComp.getD p 0) false) :=
        fun p hp => h_getD_map_range (4 * n) _ false p hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [o, permissibleOri]
        rw [List.length_map, List.length_range]
      · dsimp only [o, permissibleOri]
        rw [List.length_map, List.length_range]
      · intro p hp
        have hp' : p < 4 * n := hp
        have hq_lt : sigmaArcFlat D p < 4 * n := (hArc p hp').1
        rw [ho_getD (sigmaArcFlat D p) hq_lt, ho_getD p hp',
          hRefFlip p hp', hPSC_arc p hp', h_beq_neg_left]
      · intro r hr j hj
        have hr' : r < n := hr
        have hp1_lt : 4 * r + j < 4 * n := by omega
        have hp2_lt : 4 * r + (j + 2) % 4 < 4 * n := by omega
        rw [ho_getD (4 * r + (j + 2) % 4) hp2_lt, ho_getD (4 * r + j) hp1_lt,
          hPSC_opp r hr' j hj]
        have href_opp : refPortIn D (4 * r + (j + 2) % 4) = !refPortIn D (4 * r + j) := by
          have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
          unfold refPortIn
          rcases hj_cases with rfl | rfl | rfl | rfl
          · have hm1 : (4 * r + 2) % 4 = 2 := by omega
            have hm2 : (4 * r + 0) % 4 = 0 := by omega
            simp only [Nat.reduceAdd, Nat.reduceMod, hm1, hm2]; rfl
          · have hd1 : (4 * r + 3) / 4 = r := by omega
            have hm1 : (4 * r + 3) % 4 = 3 := by omega
            have hd2 : (4 * r + 1) / 4 = r := by omega
            have hm2 : (4 * r + 1) % 4 = 1 := by omega
            simp only [Nat.reduceAdd, Nat.reduceMod, hd1, hm1, hd2, hm2, Bool.not_not]
          · have hm1 : (4 * r + 0) % 4 = 0 := by omega
            have hm2 : (4 * r + 2) % 4 = 2 := by omega
            simp only [Nat.reduceAdd, Nat.reduceMod, hm1, hm2]; rfl
          · have hd1 : (4 * r + 1) / 4 = r := by omega
            have hm1 : (4 * r + 1) % 4 = 1 := by omega
            have hd2 : (4 * r + 3) / 4 = r := by omega
            have hm2 : (4 * r + 3) % 4 = 3 := by omega
            simp only [Nat.reduceAdd, Nat.reduceMod, hd1, hm1, hd2, hm2]
        rw [href_opp, h_beq_neg_left]

    
    
    
    have hSub3e : ∀ (extP : List ℕ) (o : List Bool × List Bool),
        (∀ p ∈ extP, p < 4 * n) →
        IsValidLinkOri L o →
        ExtColorSupported L extP (portRightCol L o) (freeRightCol L o) (canonicalCocycle L o) := by
      intro extP o hext ho v cPort cFree hcPort hDiff
      unfold innerLinkLee
      let gs := allValidLinkLeeGens L
      let F : LinkLeeGen → ℚ := fun g => leeStateVec L v cPort cFree g * canonicalCocycle L o g
      change (gs.map F).sum = 0
      by_cases hv_eq : v = oriRes L o
      · rcases hDiff with ⟨p_star, hp_mem, hp_ne⟩ | ⟨u₀, hu₀_lt, hu₀_ne⟩
        · 
          have hp_lt : p_star < 4 * n := hext p_star hp_mem
          have ⟨hrs_nd, hrs_lt, hrs_cov, hrs_disj⟩ := h_reps_spec v
          obtain ⟨p₀, hp₀_rep, hp₀_star⟩ := hrs_cov p_star hp_lt
          have hp₀_lt : p₀ < 4 * n := hrs_lt p₀ hp₀_rep
          have hp₀_refl : sameCircleFlat D v p₀ p₀ = true := (hCirc v p₀ hp₀_lt).1
          have hcPort_eq : cPort p_star = cPort p₀ := by
            apply (hCirc v p₀ hp₀_lt).2.2.2.2.2 (fun z => cPort z = cPort p₀) rfl
            · intro z hz hcz
              exact ⟨(hcPort z hz).1.trans hcz, (hcPort z hz).2.trans hcz⟩
            · exact hp₀_star
          have hprc_eq : portRightCol L o p_star = portRightCol L o p₀ := by
            apply (hCirc v p₀ hp₀_lt).2.2.2.2.2 (fun z => portRightCol L o z = portRightCol L o p₀) rfl
            · intro z hz hpz
              have hstep := hSub3c o ho z hz
              rw [← hv_eq] at hstep
              exact ⟨hstep.1.trans hpz, hstep.2.trans hpz⟩
            · exact hp₀_star
          have hp₀_ne : cPort p₀ ≠ portRightCol L o p₀ := by
            intro heq
            exact hp_ne (hcPort_eq.trans (heq.trans hprc_eq.symm))
          let c₀ := circleOfFlat D v p₀
          have hc₀_eq : ∀ q, c₀.contains q = sameCircleFlat D v p₀ q := fun _ => rfl
          have hc₀_step : ∀ z < 4 * n,
              c₀.contains (sigmaArcFlat D z) = c₀.contains z ∧
              c₀.contains (sigmaResFlat v z) = c₀.contains z := by
            intro z hz
            rw [hc₀_eq, hc₀_eq, hc₀_eq]
            refine ⟨Bool.eq_iff_iff.mpr ⟨?_, ?_⟩, Bool.eq_iff_iff.mpr ⟨?_, ?_⟩⟩
            · intro h1
              have hz_arc_lt : sigmaArcFlat D z < 4 * n := (hArc z hz).1
              have h_inv : sigmaArcFlat D (sigmaArcFlat D z) = z := (hArc z hz).2.2.2.2.1
              have h2 := (hCirc v (sigmaArcFlat D z) hz_arc_lt).2.1
              rw [h_inv] at h2
              exact (hCirc v p₀ hp₀_lt).2.2.2.2.1 (sigmaArcFlat D z) z h1 h2
            · intro h1
              exact (hCirc v p₀ hp₀_lt).2.2.2.2.1 z (sigmaArcFlat D z) h1 (hCirc v z hz).2.1
            · intro h1
              have hz_res_lt : sigmaResFlat v z < 4 * n := (h_sigmaRes n v z hz).1
              have h_inv : sigmaResFlat v (sigmaResFlat v z) = z := (h_sigmaRes n v z hz).2
              have h2 := (hCirc v (sigmaResFlat v z) hz_res_lt).2.2.1
              rw [h_inv] at h2
              exact (hCirc v p₀ hp₀_lt).2.2.2.2.1 (sigmaResFlat v z) z h1 h2
            · intro h1
              exact (hCirc v p₀ hp₀_lt).2.2.2.2.1 z (sigmaResFlat v z) h1 (hCirc v z hz).2.2.1
          let ι_port : LinkLeeGen → LinkLeeGen := fun g =>
            if g.1 == v then
              (g.1, setCircleLabelFlat n c₀ (!g.2.1.getD p₀ false) g.2.1, g.2.2)
            else g
          apply h_sum_involution gs ι_port F h_link_gens_nodup
          rintro ⟨v', fp, ff⟩ hg_mem
          have hg_cont : gs.contains (v', fp, ff) = true := List.contains_iff_mem.mpr hg_mem
          have ⟨hval_g, hff_len⟩ := (hSub3b (v', fp, ff)).mp hg_cont
          by_cases hv'_eq : v' = v
          · subst hv'_eq
            have hbeq_v : (v' == v') = true := beq_self_eq_true v'
            let b₀ := fp.getD p₀ false
            let fp' := setCircleLabelFlat n c₀ (!b₀) fp
            have h_iota_eq : ι_port (v', fp, ff) = (v', fp', ff) := by
              simp only [ι_port, hbeq_v, ↓reduceIte]; rfl
            have ⟨hv'_len, hfp_len, hfp_step⟩ :
                v'.length = n ∧ fp.length = 4 * n ∧
                ∀ z < 4 * n,
                  fp.getD (sigmaArcFlat D z) false = fp.getD z false ∧
                  fp.getD (sigmaResFlat v' z) false = fp.getD z false := by
              unfold isValidLeeGen at hval_g
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hval_g
              exact ⟨hval_g.1.1, hval_g.1.2, hval_g.2⟩
            have hval_iota : isValidLeeGen D (v', fp') = true := by
              unfold isValidLeeGen
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
              refine ⟨⟨hv'_len, h_setCircle_len n c₀ (!b₀) fp⟩, ?_⟩
              intro z hz
              have hz_arc_lt : sigmaArcFlat D z < 4 * n := (hArc z hz).1
              have hz_res_lt : sigmaResFlat v' z < 4 * n := (h_sigmaRes n v' z hz).1
              rw [h_setCircle_getD n c₀ (!b₀) fp (sigmaArcFlat D z) hz_arc_lt,
                h_setCircle_getD n c₀ (!b₀) fp (sigmaResFlat v' z) hz_res_lt,
                h_setCircle_getD n c₀ (!b₀) fp z hz,
                (hc₀_step z hz).1, (hc₀_step z hz).2,
                (hfp_step z hz).1, (hfp_step z hz).2]
              exact ⟨rfl, rfl⟩
            have h_iota_cont : gs.contains (v', fp', ff) = true :=
              (hSub3b (v', fp', ff)).mpr ⟨hval_iota, hff_len⟩
            have h_iota_mem : ι_port (v', fp, ff) ∈ gs := by
              rw [h_iota_eq, ← List.contains_iff_mem]
              exact h_iota_cont
            have h_iota_inv : ι_port (ι_port (v', fp, ff)) = (v', fp, ff) := by
              rw [h_iota_eq]
              simp only [ι_port, hbeq_v, ↓reduceIte]
              have hfp'_p₀ : fp'.getD p₀ false = !b₀ := by
                rw [h_setCircle_getD n c₀ (!b₀) fp p₀ hp₀_lt, hc₀_eq p₀, hp₀_refl]
                simp only [↓reduceIte]
              rw [hfp'_p₀, Bool.not_not]
              congr 1; congr 1
              apply h_ext_bool _ fp (4 * n) (h_setCircle_len n c₀ b₀ fp') hfp_len
              intro z hz
              rw [h_setCircle_getD n c₀ b₀ fp' z hz, hc₀_eq z]
              cases hcz : sameCircleFlat D v' p₀ z
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [h_setCircle_getD n c₀ (!b₀) fp z hz, hc₀_eq z, hcz]
                simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
                exact (h_valid_lee_const v' fp hval_g p₀ z hp₀_lt hcz).symm
            refine ⟨h_iota_mem, h_iota_inv, ?_⟩
            rw [h_iota_eq]
            dsimp only [F, leeStateVec, canonicalCocycle]
            have hbeq_ori : (v' == oriRes L o) = true := beq_iff_eq.mpr hv_eq
            change (if gs.contains (v', fp', ff) && (v' == v') then _ else 0) *
                (if gs.contains (v', fp', ff) && (v' == oriRes L o) then _ else 0) =
              -((if gs.contains (v', fp, ff) && (v' == v') then _ else 0) *
                (if gs.contains (v', fp, ff) && (v' == oriRes L o) then _ else 0))
            rw [h_iota_cont, hg_cont, hbeq_v, hbeq_ori]
            simp only [Bool.and_self, ↓reduceIte]
            let fProd₁ := ((List.range L.numFree).map (fun u =>
              if (!cFree u) && ff.getD u false then (-1 : ℚ) else 1)).prod
            let fProd₂ := ((List.range L.numFree).map (fun u =>
              if (!freeRightCol L o u) && ff.getD u false then (-1 : ℚ) else 1)).prod
            let H₁ : ℕ → ℚ := fun p =>
              (if (!cPort p) && fp'.getD p false then (-1 : ℚ) else 1) *
              (if (!portRightCol L o p) && fp'.getD p false then (-1 : ℚ) else 1)
            let H₂ : ℕ → ℚ := fun p =>
              (if (!cPort p) && fp.getD p false then (-1 : ℚ) else 1) *
              (if (!portRightCol L o p) && fp.getD p false then (-1 : ℚ) else 1)
            have hp_neg : ((circleRepsFlat D v').map H₁).prod =
                -((circleRepsFlat D v').map H₂).prod := by
              apply h_prod_neg_one (circleRepsFlat D v') p₀ H₁ H₂ hrs_nd hp₀_rep
              · dsimp only [H₁, H₂]
                have hfp'_p₀ : fp'.getD p₀ false = !b₀ := by
                  rw [h_setCircle_getD n c₀ (!b₀) fp p₀ hp₀_lt, hc₀_eq p₀, hp₀_refl]
                  simp only [↓reduceIte]
                rw [hfp'_p₀]
                exact h_chi_flip (cPort p₀) (portRightCol L o p₀) b₀ hp₀_ne
              · intro p hp_rep hp_ne_p₀
                have hp_rep_lt : p < 4 * n := hrs_lt p hp_rep
                have hp_rep_refl : sameCircleFlat D v' p p = true := (hCirc v' p hp_rep_lt).1
                have hcp_f : sameCircleFlat D v' p₀ p = false := by
                  cases hx : sameCircleFlat D v' p₀ p
                  · rfl
                  · exact False.elim (hp_ne_p₀ (hrs_disj p hp_rep p₀ hp₀_rep p hp_rep_lt hp_rep_refl hx))
                have hfp'_p : fp'.getD p false = fp.getD p false := by
                  rw [h_setCircle_getD n c₀ (!b₀) fp p hp_rep_lt, hc₀_eq p, hcp_f]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                dsimp only [H₁, H₂]
                rw [hfp'_p]
            have hmul₁ :
                (((circleRepsFlat D v').map (fun p =>
                  if (!cPort p) && fp'.getD p false then (-1 : ℚ) else 1)).prod * fProd₁) *
                (((circleRepsFlat D v').map (fun p =>
                  if (!portRightCol L o p) && fp'.getD p false then (-1 : ℚ) else 1)).prod * fProd₂) =
                ((circleRepsFlat D v').map H₁).prod * (fProd₁ * fProd₂) := by
              rw [← h_prod_mul (circleRepsFlat D v')]
              ring
            have hmul₂ :
                (((circleRepsFlat D v').map (fun p =>
                  if (!cPort p) && fp.getD p false then (-1 : ℚ) else 1)).prod * fProd₁) *
                (((circleRepsFlat D v').map (fun p =>
                  if (!portRightCol L o p) && fp.getD p false then (-1 : ℚ) else 1)).prod * fProd₂) =
                ((circleRepsFlat D v').map H₂).prod * (fProd₁ * fProd₂) := by
              rw [← h_prod_mul (circleRepsFlat D v')]
              ring
            change _ = -_
            rw [hmul₁, hmul₂, hp_neg]
            ring
          · have hbeq_f : (v' == v) = false := beq_false_of_ne hv'_eq
            have h_iota_id : ι_port (v', fp, ff) = (v', fp, ff) := by
              simp only [ι_port, hbeq_f, Bool.false_eq_true, ↓reduceIte]
            refine ⟨h_iota_id.symm ▸ hg_mem, ?_, ?_⟩
            · rw [h_iota_id, h_iota_id]
            · rw [h_iota_id]
              have hF0 : F (v', fp, ff) = 0 := by
                dsimp only [F, leeStateVec]
                simp only [hbeq_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
              rw [hF0, neg_zero]
        · 
          let ι_free : LinkLeeGen → LinkLeeGen := fun g =>
            (g.1, g.2.1, g.2.2.set u₀ (!g.2.2.getD u₀ false))
          apply h_sum_involution gs ι_free F h_link_gens_nodup
          rintro ⟨v', fp, ff⟩ hg_mem
          have hg_cont : gs.contains (v', fp, ff) = true := List.contains_iff_mem.mpr hg_mem
          have ⟨hval_g, hff_len⟩ := (hSub3b (v', fp, ff)).mp hg_cont
          let ff' := ff.set u₀ (!ff.getD u₀ false)
          have hff'_len : ff'.length = L.numFree := by
            rw [List.length_set]; exact hff_len
          have h_iota_cont : gs.contains (v', fp, ff') = true :=
            (hSub3b (v', fp, ff')).mpr ⟨hval_g, hff'_len⟩
          have h_iota_mem : ι_free (v', fp, ff) ∈ gs :=
            List.contains_iff_mem.mp h_iota_cont
          have hu₀_ff : u₀ < ff.length := hff_len ▸ hu₀_lt
          have h_iota_inv : ι_free (ι_free (v', fp, ff)) = (v', fp, ff) := by
            dsimp only [ι_free]
            congr 1; congr 1
            apply h_ext_bool _ ff L.numFree (by rw [List.length_set, List.length_set]; exact hff_len) hff_len
            intro u hu
            have hu_ff : u < ff.length := hff_len ▸ hu
            have hu_ff' : u < ff'.length := hff'_len ▸ hu
            have hu₀_ff' : u₀ < ff'.length := hff'_len ▸ hu₀_lt
            rw [h_getD_set ff' u₀ u _ hu₀_ff' hu_ff']
            by_cases hueq : u₀ = u
            · subst hueq
              simp only [↓reduceIte]
              rw [h_getD_set ff u₀ u₀ _ hu₀_ff hu₀_ff]
              simp only [↓reduceIte, Bool.not_not]
            · simp only [hueq, ↓reduceIte]
              rw [h_getD_set ff u₀ u _ hu₀_ff hu_ff]
              simp only [hueq, ↓reduceIte]
          refine ⟨h_iota_mem, h_iota_inv, ?_⟩
          by_cases hv'_eq : v' = v
          · subst hv'_eq
            have hbeq_v : (v' == v') = true := beq_self_eq_true v'
            have hbeq_ori : (v' == oriRes L o) = true := beq_iff_eq.mpr hv_eq
            dsimp only [ι_free, F, leeStateVec, canonicalCocycle]
            change (if gs.contains (v', fp, ff') && (v' == v') then _ else 0) *
                (if gs.contains (v', fp, ff') && (v' == oriRes L o) then _ else 0) =
              -((if gs.contains (v', fp, ff) && (v' == v') then _ else 0) *
                (if gs.contains (v', fp, ff) && (v' == oriRes L o) then _ else 0))
            rw [h_iota_cont, hg_cont, hbeq_v, hbeq_ori]
            simp only [Bool.and_self, ↓reduceIte]
            let pProd₁ := ((circleRepsFlat D v').map (fun p =>
              if (!cPort p) && fp.getD p false then (-1 : ℚ) else 1)).prod
            let pProd₂ := ((circleRepsFlat D v').map (fun p =>
              if (!portRightCol L o p) && fp.getD p false then (-1 : ℚ) else 1)).prod
            let H₁ : ℕ → ℚ := fun u =>
              (if (!cFree u) && ff'.getD u false then (-1 : ℚ) else 1) *
              (if (!freeRightCol L o u) && ff'.getD u false then (-1 : ℚ) else 1)
            let H₂ : ℕ → ℚ := fun u =>
              (if (!cFree u) && ff.getD u false then (-1 : ℚ) else 1) *
              (if (!freeRightCol L o u) && ff.getD u false then (-1 : ℚ) else 1)
            have hf_neg : ((List.range L.numFree).map H₁).prod =
                -((List.range L.numFree).map H₂).prod := by
              apply h_prod_neg_one (List.range L.numFree) u₀ H₁ H₂
                List.nodup_range (List.mem_range.mpr hu₀_lt)
              · dsimp only [H₁, H₂]
                rw [h_getD_set ff u₀ u₀ _ hu₀_ff hu₀_ff]
                simp only [↓reduceIte]
                exact h_chi_flip (cFree u₀) (freeRightCol L o u₀) (ff.getD u₀ false) hu₀_ne
              · intro u hu_mem hu_ne
                have hu_lt : u < L.numFree := List.mem_range.mp hu_mem
                have hu_ff : u < ff.length := hff_len ▸ hu_lt
                dsimp only [H₁, H₂]
                rw [h_getD_set ff u₀ u _ hu₀_ff hu_ff]
                simp only [hu_ne.symm, ↓reduceIte]
            have hmul₁ :
                (pProd₁ * ((List.range L.numFree).map (fun u =>
                  if (!cFree u) && ff'.getD u false then (-1 : ℚ) else 1)).prod) *
                (pProd₂ * ((List.range L.numFree).map (fun u =>
                  if (!freeRightCol L o u) && ff'.getD u false then (-1 : ℚ) else 1)).prod) =
                (pProd₁ * pProd₂) * ((List.range L.numFree).map H₁).prod := by
              rw [← h_prod_mul (List.range L.numFree)]
              ring
            have hmul₂ :
                (pProd₁ * ((List.range L.numFree).map (fun u =>
                  if (!cFree u) && ff.getD u false then (-1 : ℚ) else 1)).prod) *
                (pProd₂ * ((List.range L.numFree).map (fun u =>
                  if (!freeRightCol L o u) && ff.getD u false then (-1 : ℚ) else 1)).prod) =
                (pProd₁ * pProd₂) * ((List.range L.numFree).map H₂).prod := by
              rw [← h_prod_mul (List.range L.numFree)]
              ring
            change _ = -_
            rw [hmul₁, hmul₂, hf_neg]
            ring
          · have hbeq_f : (v' == v) = false := beq_false_of_ne hv'_eq
            dsimp only [ι_free, F, leeStateVec]
            simp only [hbeq_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul, neg_zero]
      · 
        have hzero_map : gs.map F = gs.map (fun _ => (0 : ℚ)) := by
          apply List.map_congr_left
          rintro ⟨v', fp, ff⟩ _
          dsimp only [F, leeStateVec, canonicalCocycle]
          by_cases hv' : v' = v
          · subst hv'
            have hbeq_ori : (v' == oriRes L o) = false := beq_false_of_ne hv_eq
            simp only [hbeq_ori, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
          · have hbeq_v : (v' == v) = false := beq_false_of_ne hv'
            simp only [hbeq_v, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
        rw [hzero_map]
        induction gs with
        | nil => rfl
        | cons _ _ _ => simp

    exact ⟨hSub3a, hSub3b, hSub3c, hSub3d, hSub3e⟩

  exact ⟨hConj1, hConj2, hConj3⟩


theorem saddle_flanking_ports_and_morse_step (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ)
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hSurf₁ : IsValidSurfLabeling polys₁ scs₁ q₁)
    (W : TwoChordSaddleWitness polys₁ scs₁ q₁ polys₂ scs₂ q₂) :
    let L₁ := extractCheckerboardLink polys₁ scs₁ q₁
    ElementaryMovieStep L₁ (applyMorseSaddle L₁ (4 * W.r_a.val + 1) (4 * W.r_c.val + 1)) (-1) :=
by
  
  
  
  have h_getD : ∀ {α : Type} (xs : List α) (idx : ℕ) (d : α) (h : idx < xs.length),
      xs.getD idx d = xs[idx]'h := by
    intro α xs idx d h
    simp [List.getD, List.getElem?_eq_getElem h]

  have h_getElem_congr : ∀ {α : Type} (xs : List α) (a b : ℕ)
      (ha : a < xs.length) (hb : b < xs.length), a = b → xs[a]'ha = xs[b]'hb := by
    intro α xs a b _ _ hab
    subst hab
    rfl

  have h_getD_app_left : ∀ (xs ys : List R3) (idx : ℕ),
      idx < xs.length → (xs ++ ys).getD idx 0 = xs.getD idx 0 := by
    intro xs ys idx hidx
    have htot : idx < (xs ++ ys).length := by simp; omega
    rw [h_getD (xs ++ ys) idx 0 htot, h_getD xs idx 0 hidx]
    exact List.getElem_append_left hidx

  have h_getD_app_right : ∀ (xs ys : List R3) (idx : ℕ),
      xs.length ≤ idx → idx < xs.length + ys.length →
      (xs ++ ys).getD idx 0 = ys.getD (idx - xs.length) 0 := by
    intro xs ys idx hle hlt
    have htot : idx < (xs ++ ys).length := by simp; exact hlt
    have hsub : idx - xs.length < ys.length := by omega
    rw [h_getD (xs ++ ys) idx 0 htot, h_getD ys (idx - xs.length) 0 hsub]
    exact List.getElem_append_right hle

  
  
  
  let edgePairFromPts (cU kU cO kO : ℕ) (p1 p2 q1 q2 : R3) : Option RawPolyCrossing :=
    let a1 := projXY p1
    let a2 := projXY p2
    let b1 := projXY q1
    let b2 := projXY q2
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    if @decide (det = 0) (Classical.propDecidable _) then none
    else
      let rx := b1.1 - a1.1
      let ry := b1.2 - a1.2
      let s := (rx * dy2 - ry * dx2) / det
      let t := (rx * dy1 - ry * dx1) / det
      let zU := projZ p1 + s * (projZ p2 - projZ p1)
      let zO := projZ q1 + t * (projZ q2 - projZ q1)
      if @decide (0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ zU < zO) (Classical.propDecidable _) then
        let detOU := dx2 * dy1 - dy2 * dx1
        some {
          cU := cU, kU := kU, sU := s,
          cO := cO, kO := kO, sO := t,
          pt := (a1.1 + s * dx1, a1.2 + s * dy1),
          du := (dx1, dy1),
          doVec := (dx2, dy2),
          isPos := @decide (0 < detOU) (Classical.propDecidable _)
        }
      else none

  have hOptUnpack : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 := by
    intro polys cU kU cO kO cr h_opt
    change edgePairFromPts cU kU cO kO
      ((polys.getD cU []).getD kU 0)
      ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)
      ((polys.getD cO []).getD kO 0)
      ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0) = some cr at h_opt
    dsimp only [edgePairFromPts] at h_opt
    split_ifs at h_opt with hdet hcond
    have h_eq := (Option.some.inj h_opt).symm
    have hc := @of_decide_eq_true _ (Classical.propDecidable _) hcond
    subst h_eq
    exact ⟨rfl, rfl, rfl, rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

  have hRawNodupAndFrac : ∀ (polys : List (List R3)),
      (rawPolyCrossings polys).Nodup ∧
      ∀ cr ∈ rawPolyCrossings polys,
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 := by
    intro polys
    let f4 := fun cU kU cO kO => edgePairCrossingOpt polys cU kU cO kO
    let f3 := fun cU kU cO => (List.range (polys.getD cO []).length).filterMap (f4 cU kU cO)
    let f2 := fun cU kU => (List.range polys.length).flatMap (f3 cU kU)
    let f1 := fun cU => (List.range (polys.getD cU []).length).flatMap (f2 cU)
    let unsorted := (List.range polys.length).flatMap f1
    have h_f3_tag : ∀ cU kU cO cr, cr ∈ f3 cU kU cO →
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO := by
      intro cU kU cO cr hmem
      rcases List.mem_filterMap.mp hmem with ⟨kO, _, hopt⟩
      obtain ⟨h1, h2, h3, _⟩ := hOptUnpack polys cU kU cO kO cr hopt
      exact ⟨h1, h2, h3⟩
    have h_f2_tag : ∀ cU kU cr, cr ∈ f2 cU kU → cr.cU = cU ∧ cr.kU = kU := by
      intro cU kU cr hmem
      rcases List.mem_flatMap.mp hmem with ⟨cO, _, h3⟩
      obtain ⟨h1, h2, _⟩ := h_f3_tag cU kU cO cr h3
      exact ⟨h1, h2⟩
    have h_f1_tag : ∀ cU cr, cr ∈ f1 cU → cr.cU = cU := by
      intro cU cr hmem
      rcases List.mem_flatMap.mp hmem with ⟨kU, _, h2⟩
      exact (h_f2_tag cU kU cr h2).1
    have h_f3_nodup : ∀ cU kU cO, (f3 cU kU cO).Nodup := by
      intro cU kU cO
      apply (List.nodup_range).filterMap
      intro a b cr ha hb
      have h_a := (hOptUnpack polys cU kU cO a cr ha).2.2.2.1
      have h_b := (hOptUnpack polys cU kU cO b cr hb).2.2.2.1
      exact h_a.symm.trans h_b
    have h_f2_nodup : ∀ cU kU, (f2 cU kU).Nodup := by
      intro cU kU
      refine List.nodup_flatMap.mpr ⟨fun cO _ => h_f3_nodup cU kU cO, ?_⟩
      apply (List.nodup_range).pairwise_of_forall_ne
      intro x _ y _ hne cr hx hy
      exact hne ((h_f3_tag cU kU x cr hx).2.2.symm.trans (h_f3_tag cU kU y cr hy).2.2)
    have h_f1_nodup : ∀ cU, (f1 cU).Nodup := by
      intro cU
      refine List.nodup_flatMap.mpr ⟨fun kU _ => h_f2_nodup cU kU, ?_⟩
      apply (List.nodup_range).pairwise_of_forall_ne
      intro x _ y _ hne cr hx hy
      exact hne ((h_f2_tag cU x cr hx).2.symm.trans (h_f2_tag cU y cr hy).2)
    have h_unsorted_nodup : unsorted.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun cU _ => h_f1_nodup cU, ?_⟩
      apply (List.nodup_range).pairwise_of_forall_ne
      intro x _ y _ hne cr hx hy
      exact hne ((h_f1_tag x cr hx).symm.trans (h_f1_tag y cr hy))
    refine ⟨(List.mergeSort_perm unsorted rawCrossingLe).nodup_iff.mpr h_unsorted_nodup, ?_⟩
    intro cr hmem
    unfold rawPolyCrossings at hmem
    rw [List.mem_mergeSort] at hmem
    rcases List.mem_flatMap.mp hmem with ⟨cU, _, h1⟩
    rcases List.mem_flatMap.mp h1 with ⟨kU, _, h2⟩
    rcases List.mem_flatMap.mp h2 with ⟨cO, _, h3⟩
    rcases List.mem_filterMap.mp h3 with ⟨kO, _, hopt⟩
    exact (hOptUnpack polys cU kU cO kO cr hopt).2.2.2.2

  let crs₁ := rawPolyCrossings polys₁
  let L₁ := extractCheckerboardLink polys₁ scs₁ q₁
  let pA := 4 * W.r_a.val + 1
  let pB := 4 * W.r_c.val + 1
  obtain ⟨hNodup₁, hFrac₁⟩ := hRawNodupAndFrac polys₁

  have hFlankEvGap : ∀ (c k : ℕ) (r : Fin crs₁.length),
      (crs₁[r.val]'r.isLt).cO = c →
      (crs₁[r.val]'r.isLt).kO = k →
      (crs₁[r.val]'r.isLt).isPos = true →
      (∀ cr' ∈ crs₁,
        ((cr'.cU = c ∧ cr'.kU = k) ∨ (cr'.cO = c ∧ cr'.kO = k)) →
        cr' = crs₁[r.val]'r.isLt ∧ ¬ (cr'.cU = c ∧ cr'.kU = k)) →
      (∀ cr' ∈ crs₁,
        (cr'.cU = c → cr'.kU ≤ k ∨ k + 4 ≤ cr'.kU) ∧
        (cr'.cO = c → cr'.kO ≤ k ∨ k + 4 ≤ cr'.kO)) →
      let cr := crs₁[r.val]'r.isLt
      let ev₀ : ℝ × ℕ × ℕ × ℕ := ((k : ℝ) + cr.sO, r.val, 3, 1)
      ev₀ ∈ compCrossingEvents crs₁ c ∧
      (∀ ev' ∈ compCrossingEvents crs₁ c,
        0 < ev'.1 ∧ (ev' = ev₀ ∨ ev'.1 < (k : ℝ) ∨ ((k + 4 : ℕ) : ℝ) < ev'.1)) := by
    intro c k r hcO hkO hPos hUniq hGap
    dsimp only
    let cr := crs₁[r.val]'r.isLt
    let ev₀ : ℝ × ℕ × ℕ × ℕ := ((k : ℝ) + cr.sO, r.val, 3, 1)
    constructor
    · unfold compCrossingEvents
      rw [List.mem_mergeSort, List.mem_flatMap]
      refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
      rw [List.getElem?_eq_getElem r.isLt]
      dsimp only
      apply List.mem_append_right
      have hcO_beq : (cr.cO == c) = true := beq_iff_eq.mpr hcO
      rw [if_pos hcO_beq, hkO, hPos]
      simp
    · intro ev' hev'
      unfold compCrossingEvents at hev'
      rw [List.mem_mergeSort, List.mem_flatMap] at hev'
      rcases hev' with ⟨r', hr'_mem, hev'_emit⟩
      have hr' : r' < crs₁.length := List.mem_range.mp hr'_mem
      rw [List.getElem?_eq_getElem hr'] at hev'_emit
      dsimp only at hev'_emit
      let cr' := crs₁[r']'hr'
      have hcr'_mem : cr' ∈ crs₁ := List.getElem_mem hr'
      obtain ⟨hsU0', hsU1', hsO0', hsO1'⟩ := hFrac₁ cr' hcr'_mem
      rcases List.mem_append.mp hev'_emit with hU_mem | hO_mem
      · by_cases hcU_beq : (cr'.cU == c) = true
        · rw [if_pos hcU_beq] at hU_mem
          have hcU' : cr'.cU = c := beq_iff_eq.mp hcU_beq
          simp only [List.mem_singleton] at hU_mem
          subst hU_mem
          have hkU_nonneg : (0 : ℝ) ≤ (cr'.kU : ℝ) := Nat.cast_nonneg _
          refine ⟨by dsimp only; linarith, ?_⟩
          have hkU_ne : cr'.kU ≠ k := by
            intro hkU_eq
            exact (hUniq cr' hcr'_mem (Or.inl ⟨hcU', hkU_eq⟩)).2 ⟨hcU', hkU_eq⟩
          rcases (hGap cr' hcr'_mem).1 hcU' with hle | hge
          · right; left
            have hle1 : cr'.kU + 1 ≤ k := by omega
            have hcast : (cr'.kU : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle1
            dsimp only
            linarith
          · right; right
            have hcast : ((k + 4 : ℕ) : ℝ) ≤ (cr'.kU : ℝ) := by exact_mod_cast hge
            dsimp only
            linarith
        · rw [if_neg hcU_beq] at hU_mem
          simp at hU_mem
      · by_cases hcO_beq : (cr'.cO == c) = true
        · rw [if_pos hcO_beq] at hO_mem
          have hcO' : cr'.cO = c := beq_iff_eq.mp hcO_beq
          simp only [List.mem_singleton] at hO_mem
          subst hO_mem
          have hkO_nonneg : (0 : ℝ) ≤ (cr'.kO : ℝ) := Nat.cast_nonneg _
          refine ⟨by dsimp only; linarith, ?_⟩
          by_cases hkO_eq : cr'.kO = k
          · left
            have hcr_eq : cr' = cr := (hUniq cr' hcr'_mem (Or.inr ⟨hcO', hkO_eq⟩)).1
            have hr_eq : r' = r.val := (hNodup₁.getElem_inj_iff).mp hcr_eq
            subst hr_eq
            change ((cr.kO : ℝ) + cr.sO, r.val,
              if cr.isPos then 3 else 1, if cr.isPos then 1 else 3) = ev₀
            rw [hkO, hPos]
            rfl
          · rcases (hGap cr' hcr'_mem).2 hcO' with hle | hge
            · right; left
              have hle1 : cr'.kO + 1 ≤ k := by omega
              have hcast : (cr'.kO : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle1
              dsimp only
              linarith
            · right; right
              have hcast : ((k + 4 : ℕ) : ℝ) ≤ (cr'.kO : ℝ) := by exact_mod_cast hge
              dsimp only
              linarith
        · rw [if_neg hcO_beq] at hO_mem
          simp at hO_mem

  
  
  
  have hLenCr : L₁.crossings.length = crs₁.length := by
    simp [L₁, extractCheckerboardLink, crs₁]

  have hra_lt : W.r_a.val < crs₁.length := W.r_a.isLt
  have hrc_lt : W.r_c.val < crs₁.length := W.r_c.isLt

  have hn1 : 1 ≤ crs₁.length := by omega

  have hpA : pA < 4 * L₁.crossings.length := by
    rw [hLenCr]; dsimp [pA]; omega

  have hpB : pB < 4 * L₁.crossings.length := by
    rw [hLenCr]; dsimp [pB]; omega

  have hIdxA : 4 * (pA / 4) + (pA % 4 + 3) % 4 = 4 * W.r_a.val := by
    dsimp [pA]; omega

  have hIdxB : 4 * (pB / 4) + (pB % 4 + 3) % 4 = 4 * W.r_c.val := by
    dsimp [pB]; omega

  have hpAB : pA ≠ pB := by
    intro heq
    have hr_val_eq : W.r_a.val = W.r_c.val := by dsimp [pA, pB] at heq; omega
    have hcr_eq : W.cr_a = W.cr_c := by
      have hcongr := h_getElem_congr crs₁ W.r_a.val W.r_c.val W.r_a.isLt W.r_c.isLt hr_val_eq
      exact W.hr_a.symm.trans (hcongr.trans W.hr_c)
    have hnd := (List.nodup_cons.mp W.hNodupPts).1
    exact hnd (by simp [hcr_eq])

  have hRefOutOfPos : ∀ r : Fin crs₁.length,
      (crs₁[r.val]'r.isLt).isPos = true →
      refPortIn L₁.crossings (4 * r.val + 1) = false := by
    intro r hpos
    unfold refPortIn
    have hdiv : (4 * r.val + 1) / 4 = r.val := by omega
    have hmod : (4 * r.val + 1) % 4 = 1 := by omega
    have hr_D : r.val < L₁.crossings.length := by rw [hLenCr]; exact r.isLt
    rw [hdiv, hmod]
    dsimp only
    rw [dif_pos hr_D]
    have hcr_pos : crossingIsPos (L₁.crossings[r.val]'hr_D) = true := by
      rw [← h_getD L₁.crossings r.val (0, 0, 0, 0, true) hr_D]
      dsimp only [L₁, extractCheckerboardLink]
      rw [h_getD _ r.val (0, 0, 0, 0, true) (by simp [crs₁, r.isLt])]
      simp only [List.getElem_map, List.getElem_range, crossingIsPos]
      change (match crs₁[r.val]? with | some cr => cr.isPos | none => true) = true
      rw [List.getElem?_eq_getElem r.isLt]
      exact hpos
    rw [hcr_pos]
    rfl

  have hPos_ra : (crs₁[W.r_a.val]'W.r_a.isLt).isPos = true := by
    rw [W.hr_a]; exact W.hFlankA.2.2.1

  have hPos_rc : (crs₁[W.r_c.val]'W.r_c.isLt).isPos = true := by
    rw [W.hr_c]; exact W.hFlankC.2.2.1

  have hOutA : refPortIn L₁.crossings pA = false := hRefOutOfPos W.r_a hPos_ra
  have hOutB : refPortIn L₁.crossings pB = false := hRefOutOfPos W.r_c hPos_rc

  let Z_a := if W.isMerge then W.extA.getD (W.extA.length - 1) 0 else W.extB.getD (W.extB.length - 1) 0
  let S_a := W.chAB.getD 0 0
  let Z_c := if W.isMerge then W.extB.getD (W.extB.length - 1) 0 else W.extA.getD (W.extA.length - 1) 0
  let S_c := W.chCD.getD 0 0

  have hFlankSpecs :
      (∃ (c_a : Fin polys₁.length) (k_a : ℕ),
        let P_a := polys₁[c_a.val]'c_a.isLt
        k_a + 3 < P_a.length ∧
        P_a.getD (k_a + 2) 0 = Z_a ∧
        P_a.getD (k_a + 3) 0 = S_a ∧
        (crs₁[W.r_a.val]'W.r_a.isLt).cO = c_a.val ∧
        (crs₁[W.r_a.val]'W.r_a.isLt).kO = k_a ∧
        (crs₁[W.r_a.val]'W.r_a.isLt).isPos = true ∧
        (∀ cr' ∈ crs₁,
          ((cr'.cU = c_a.val ∧ cr'.kU = k_a) ∨ (cr'.cO = c_a.val ∧ cr'.kO = k_a)) →
          cr' = crs₁[W.r_a.val]'W.r_a.isLt ∧ ¬ (cr'.cU = c_a.val ∧ cr'.kU = k_a)) ∧
        (∀ cr' ∈ crs₁,
          (cr'.cU = c_a.val → cr'.kU ≤ k_a ∨ k_a + 4 ≤ cr'.kU) ∧
          (cr'.cO = c_a.val → cr'.kO ≤ k_a ∨ k_a + 4 ≤ cr'.kO))) ∧
      (∃ (c_c : Fin polys₁.length) (k_c : ℕ),
        let P_c := polys₁[c_c.val]'c_c.isLt
        k_c + 3 < P_c.length ∧
        P_c.getD (k_c + 2) 0 = Z_c ∧
        P_c.getD (k_c + 3) 0 = S_c ∧
        (crs₁[W.r_c.val]'W.r_c.isLt).cO = c_c.val ∧
        (crs₁[W.r_c.val]'W.r_c.isLt).kO = k_c ∧
        (crs₁[W.r_c.val]'W.r_c.isLt).isPos = true ∧
        (∀ cr' ∈ crs₁,
          ((cr'.cU = c_c.val ∧ cr'.kU = k_c) ∨ (cr'.cO = c_c.val ∧ cr'.kO = k_c)) →
          cr' = crs₁[W.r_c.val]'W.r_c.isLt ∧ ¬ (cr'.cU = c_c.val ∧ cr'.kU = k_c)) ∧
        (∀ cr' ∈ crs₁,
          (cr'.cU = c_c.val → cr'.kU ≤ k_c ∨ k_c + 4 ≤ cr'.kU) ∧
          (cr'.cO = c_c.val → cr'.kO ≤ k_c ∨ k_c + 4 ≤ cr'.kO))) := by
    have hnA : 7 ≤ W.extA.length := W.hextA
    have hnB : 7 ≤ W.extB.length := W.hextB
    have hmAB : 1 ≤ W.chAB.length := W.hchAB
    have hmCD : 1 ≤ W.chCD.length := W.hchCD
    have hFA := W.hFlankA
    have hFC := W.hFlankC
    rcases W.htop with ⟨hM, _, _, _, hpolys₁, _, _, _⟩ | ⟨hS, _, _, hpolys₁, _, _, _, _⟩
    · 
      have hc0_lt : 0 < polys₁.length := by rw [hpolys₁]; simp
      have hc1_lt : 1 < polys₁.length := by rw [hpolys₁]; simp
      have hP0 : polys₁[0]'hc0_lt = W.extA ++ W.chAB := by simp [hpolys₁]
      have hP1 : polys₁[1]'hc1_lt = W.extB ++ W.chCD := by simp [hpolys₁]
      constructor
      · 
        refine ⟨⟨0, hc0_lt⟩, W.extA.length - 3, ?_, ?_, ?_, ?_, ?_, hPos_ra, ?_, ?_⟩
        · rw [hP0, List.length_append]; omega
        · dsimp only [Z_a]
          rw [hP0, if_pos hM, h_getD_app_left W.extA W.chAB _ (by omega)]
          congr 1; omega
        · dsimp only [S_a]
          rw [hP0, h_getD_app_right W.extA W.chAB _ (by omega) (by omega)]
          congr 1; omega
        · rw [W.hr_a]; exact hFA.1
        · rw [W.hr_a]; simpa [hM] using hFA.2.1
        · intro cr' hcr' hcond
          rw [W.hr_a]
          have hFA_uniq := hFA.2.2.2 cr' hcr'
          simpa [hM] using hFA_uniq (by simpa [hM] using hcond)
        · intro cr' hcr'
          have hAct := (W.hActive₁ cr' hcr').1 hM
          refine ⟨fun hU => Or.inl (by have := (hAct.1 hU).2; omega),
                  fun hO => Or.inl (by have := (hAct.2.1 hO).2; omega)⟩
      · 
        refine ⟨⟨1, hc1_lt⟩, W.extB.length - 3, ?_, ?_, ?_, ?_, ?_, hPos_rc, ?_, ?_⟩
        · rw [hP1, List.length_append]; omega
        · dsimp only [Z_c]
          rw [hP1, if_pos hM, h_getD_app_left W.extB W.chCD _ (by omega)]
          congr 1; omega
        · dsimp only [S_c]
          rw [hP1, h_getD_app_right W.extB W.chCD _ (by omega) (by omega)]
          congr 1; omega
        · rw [W.hr_c]; simpa [hM] using hFC.1
        · rw [W.hr_c]; simpa [hM] using hFC.2.1
        · intro cr' hcr' hcond
          rw [W.hr_c]
          have hFC_uniq := hFC.2.2.2 cr' hcr'
          simpa [hM] using hFC_uniq (by simpa [hM] using hcond)
        · intro cr' hcr'
          have hAct := (W.hActive₁ cr' hcr').1 hM
          refine ⟨fun hU => Or.inl (by have := (hAct.2.2.1 hU).2; omega),
                  fun hO => Or.inl (by have := (hAct.2.2.2 hO).2; omega)⟩
    · 
      have hc0_lt : 0 < polys₁.length := by rw [hpolys₁]; simp
      have hP0 : polys₁[0]'hc0_lt = ((W.extA ++ W.chCD) ++ W.extB) ++ W.chAB := by
        simp [hpolys₁, List.append_assoc]
      have hM_false : ¬ (W.isMerge = true) := by rw [hS]; exact Bool.false_ne_true
      constructor
      · 
        let k_a := W.extA.length + W.chCD.length + W.extB.length - 3
        refine ⟨⟨0, hc0_lt⟩, k_a, ?_, ?_, ?_, ?_, ?_, hPos_ra, ?_, ?_⟩
        · rw [hP0]; simp only [List.length_append]; dsimp [k_a]; omega
        · dsimp only [Z_a]
          rw [hP0, if_neg hM_false]
          have h1 := h_getD_app_left ((W.extA ++ W.chCD) ++ W.extB) W.chAB (k_a + 2)
            (by simp only [List.length_append]; dsimp [k_a]; omega)
          have h2 := h_getD_app_right (W.extA ++ W.chCD) W.extB (k_a + 2)
            (by simp only [List.length_append]; dsimp [k_a]; omega)
            (by simp only [List.length_append]; dsimp [k_a]; omega)
          rw [h1, h2]
          congr 1
          simp only [List.length_append]; dsimp [k_a]; omega
        · dsimp only [S_a]
          rw [hP0]
          have h1 := h_getD_app_right ((W.extA ++ W.chCD) ++ W.extB) W.chAB (k_a + 3)
            (by simp only [List.length_append]; dsimp [k_a]; omega)
            (by simp only [List.length_append]; dsimp [k_a]; omega)
          rw [h1]
          congr 1
          simp only [List.length_append]; dsimp [k_a]; omega
        · rw [W.hr_a]; exact hFA.1
        · rw [W.hr_a]; simpa [hS, k_a] using hFA.2.1
        · intro cr' hcr' hcond
          rw [W.hr_a]
          have hFA_uniq := hFA.2.2.2 cr' hcr'
          simpa [hS, k_a] using hFA_uniq (by simpa [hS, k_a] using hcond)
        · intro cr' hcr'
          have hAct := (W.hActive₁ cr' hcr').2 hS
          refine ⟨?_, ?_⟩
          · intro hU
            rcases hAct.1 hU with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact Or.inl (by dsimp [k_a]; omega)
          · intro hO
            rcases hAct.2 hO with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact Or.inl (by dsimp [k_a]; omega)
      · 
        let k_c := W.extA.length - 3
        refine ⟨⟨0, hc0_lt⟩, k_c, ?_, ?_, ?_, ?_, ?_, hPos_rc, ?_, ?_⟩
        · rw [hP0]; simp only [List.length_append]; dsimp [k_c]; omega
        · dsimp only [Z_c]
          rw [hP0, if_neg hM_false]
          have h1 := h_getD_app_left ((W.extA ++ W.chCD) ++ W.extB) W.chAB (k_c + 2)
            (by simp only [List.length_append]; dsimp [k_c]; omega)
          have h2 := h_getD_app_left (W.extA ++ W.chCD) W.extB (k_c + 2)
            (by simp only [List.length_append]; dsimp [k_c]; omega)
          have h3 := h_getD_app_left W.extA W.chCD (k_c + 2)
            (by dsimp [k_c]; omega)
          rw [h1, h2, h3]
          congr 1
          dsimp [k_c]; omega
        · dsimp only [S_c]
          rw [hP0]
          have h1 := h_getD_app_left ((W.extA ++ W.chCD) ++ W.extB) W.chAB (k_c + 3)
            (by simp only [List.length_append]; dsimp [k_c]; omega)
          have h2 := h_getD_app_left (W.extA ++ W.chCD) W.extB (k_c + 3)
            (by simp only [List.length_append]; dsimp [k_c]; omega)
          have h3 := h_getD_app_right W.extA W.chCD (k_c + 3)
            (by dsimp [k_c]; omega)
            (by dsimp [k_c]; omega)
          rw [h1, h2, h3]
          congr 1
          dsimp [k_c]; omega
        · rw [W.hr_c]; simpa [hS] using hFC.1
        · rw [W.hr_c]; simpa [hS, k_c] using hFC.2.1
        · intro cr' hcr' hcond
          rw [W.hr_c]
          have hFC_uniq := hFC.2.2.2 cr' hcr'
          simpa [hS, k_c] using hFC_uniq (by simpa [hS, k_c] using hcond)
        · intro cr' hcr'
          have hAct := (W.hActive₁ cr' hcr').2 hS
          refine ⟨?_, ?_⟩
          · intro hU
            rcases hAct.1 hU with ⟨_, hlt⟩ | ⟨hge, _⟩
            · exact Or.inl (by dsimp [k_c]; omega)
            · exact Or.inr (by dsimp [k_c]; omega)
          · intro hO
            rcases hAct.2 hO with ⟨_, hlt⟩ | ⟨hge, _⟩
            · exact Or.inl (by dsimp [k_c]; omega)
            · exact Or.inr (by dsimp [k_c]; omega)

  
  
  
  have h_pl_half : ∀ (P : List R3), 1 ≤ P.length →
      ∀ (k : Fin P.length) (α : ℝ), 0 ≤ α → α < 1 →
        projXY (plCurve P ((k.val : ℝ) + α)) =
          (1 - α) • projXY (P[k.val]'k.isLt) +
          α • projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro P hP k α hα0 hα1
    have hn0 : P.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast (show 0 < P.length by omega)
    have hk_le : (k.val : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k.isLt
    have ht0 : 0 ≤ (k.val : ℝ) + α := by
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      linarith
    have ht_lt : (k.val : ℝ) + α < (P.length : ℝ) := by linarith
    have hfl_div : Int.floor (((k.val : ℝ) + α) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨by exact_mod_cast div_nonneg ht0 (le_of_lt hn_pos), ?_⟩
      simpa using (div_lt_one hn_pos).mpr ht_lt
    let evalS : ℝ → R3 := fun s =>
      let m : ℕ := (Int.floor s).toNat
      let β : ℝ := s - (m : ℝ)
      (1 - β) • P[m % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) +
        β • P[(m + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0))
    have h_eq1 : plCurve P ((k.val : ℝ) + α) = evalS ((k.val : ℝ) + α) := by
      unfold plCurve
      rw [dif_neg hn0]
      apply congrArg evalS
      rw [hfl_div]
      simp
    have hfl_s : Int.floor ((k.val : ℝ) + α) = (k.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hm_eq : (Int.floor ((k.val : ℝ) + α)).toNat = k.val := by
      rw [hfl_s]
      exact Int.toNat_natCast k.val
    let evalM : ℕ → R3 := fun m =>
      let β : ℝ := ((k.val : ℝ) + α) - (m : ℝ)
      (1 - β) • P[m % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) +
        β • P[(m + 1) % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0))
    have h_curve : plCurve P ((k.val : ℝ) + α) =
        (1 - α) • (P[k.val]'k.isLt) +
        α • (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
      rw [h_eq1]
      change evalM (Int.floor ((k.val : ℝ) + α)).toNat = _
      rw [congrArg evalM hm_eq]
      dsimp only [evalM]
      have hβ : ((k.val : ℝ) + α) - (k.val : ℝ) = α := by ring
      have hget1 : P[k.val % P.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) = P[k.val]'k.isLt :=
        h_getElem_congr P _ _ _ _ (Nat.mod_eq_of_lt k.isLt)
      rw [hβ, hget1]
    rw [h_curve]
    ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply]

  have hOffset2Subarc : ∀ (P : List R3) (k : ℕ) (hLen : k + 3 < P.length)
      (sO τ₀ b_next : ℝ),
      0 < sO → sO < 1 → 0 < τ₀ → ((k + 3 : ℕ) : ℝ) < b_next →
      let a : ℝ := (k : ℝ) + sO
      let b : ℝ := (k : ℝ) + 2 + 3 / 4
      let τ : ℝ := min (τ₀ / 2) ((1 - sO) / 2)
      let t₁ : ℝ := a + τ
      let t₂ : ℝ := (k : ℝ) + 2 + 1 / 2
      let k₂ : Fin P.length := ⟨k + 2, by omega⟩
      (τ ∈ Set.Ioo (0 : ℝ) τ₀ ∧ 0 ≤ τ ∧ sO + τ ≤ 1) ∧
      (a < b ∧ b < b_next ∧ (∀ m : ℤ, a ≠ (m : ℝ)) ∧ (∀ m : ℤ, b ≠ (m : ℝ))) ∧
      (t₁ ∈ Set.Ioo a (min b ((Int.floor a : ℝ) + 1)) ∧
        t₂ ∈ Set.Ioo (max a (Int.floor b : ℝ)) b) ∧
      ((Int.floor a % (P.length : ℤ)).toNat = k ∧
        (Int.floor b % (P.length : ℤ)).toNat = k + 2) ∧
      (projXY (plCurve P t₂) =
        (1 / 2 : ℝ) • projXY (P.getD (k + 2) 0) + (1 / 2 : ℝ) • projXY (P.getD (k + 3) 0) ∧
       projXY (P[(k₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
         projXY (P[k₂.val]'k₂.isLt) =
         projXY (P.getD (k + 3) 0) - projXY (P.getD (k + 2) 0)) := by
    intro P k hLen sO τ₀ b_next hsO0 hsO1 hτ₀ hb_next
    dsimp only
    let a : ℝ := (k : ℝ) + sO
    let b : ℝ := (k : ℝ) + 2 + 3 / 4
    let τ : ℝ := min (τ₀ / 2) ((1 - sO) / 2)
    let t₁ : ℝ := a + τ
    let t₂ : ℝ := (k : ℝ) + 2 + 1 / 2
    let k₂ : Fin P.length := ⟨k + 2, by omega⟩
    have hτ_pos : 0 < τ := lt_min (by linarith) (by linarith)
    have hτ_le1 : τ ≤ τ₀ / 2 := min_le_left _ _
    have hτ_le2 : τ ≤ (1 - sO) / 2 := min_le_right _ _
    have hfl_a : Int.floor a = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by dsimp [a]; push_cast; linarith, by dsimp [a]; push_cast; linarith⟩
    have hfl_b : Int.floor b = ((k + 2 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by dsimp [b]; push_cast; linarith, by dsimp [b]; push_cast; linarith⟩
    refine ⟨⟨⟨hτ_pos, by linarith⟩, le_of_lt hτ_pos, by linarith⟩,
            ⟨by linarith,
             by have hcast : ((k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 := by push_cast; ring
                linarith,
             ?_, ?_⟩,
            ⟨?_, ?_⟩,
            ⟨?_, ?_⟩,
            ⟨?_, ?_⟩⟩
    · intro m hm
      have hlo : ((k : ℤ) : ℝ) < (m : ℝ) := by rw [← hm]; push_cast; linarith
      have hhi : (m : ℝ) < (((k : ℤ) + 1 : ℤ) : ℝ) := by rw [← hm]; push_cast; linarith
      have hlo_z : (k : ℤ) < m := Int.cast_lt.mp hlo
      have hhi_z : m < (k : ℤ) + 1 := Int.cast_lt.mp hhi
      omega
    · intro m hm
      have hlo : (((k : ℤ) + 2 : ℤ) : ℝ) < (m : ℝ) := by rw [← hm]; push_cast; linarith
      have hhi : (m : ℝ) < (((k : ℤ) + 3 : ℤ) : ℝ) := by rw [← hm]; push_cast; linarith
      have hlo_z : (k : ℤ) + 2 < m := Int.cast_lt.mp hlo
      have hhi_z : m < (k : ℤ) + 3 := Int.cast_lt.mp hhi
      omega
    · rw [hfl_a]
      refine ⟨by linarith, lt_min ?_ ?_⟩
      · linarith
      · push_cast; linarith
    · rw [hfl_b]
      refine ⟨max_lt ?_ ?_, by linarith⟩
      · linarith
      · push_cast; linarith
    · rw [hfl_a, Int.emod_eq_of_lt (Int.natCast_nonneg k)
          (by exact_mod_cast (show k < P.length by omega)), Int.toNat_natCast]
    · rw [hfl_b, Int.emod_eq_of_lt (Int.natCast_nonneg (k + 2))
          (by exact_mod_cast (show k + 2 < P.length by omega)), Int.toNat_natCast]
    · have ht₂_eq : (k : ℝ) + 2 + 1 / 2 = (k₂.val : ℝ) + (1 / 2 : ℝ) := by
        dsimp [k₂]; push_cast; ring
      rw [ht₂_eq, h_pl_half P (by omega) k₂ (1 / 2) (by norm_num) (by norm_num)]
      have hmod3 : (k₂.val + 1) % P.length = k + 3 := Nat.mod_eq_of_lt hLen
      have hP2 : P[k₂.val]'k₂.isLt = P.getD (k + 2) 0 :=
        (h_getD P (k + 2) 0 k₂.isLt).symm
      have hP3 : P[(k₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) =
          P.getD (k + 3) 0 := by
        rw [h_getD P (k + 3) 0 hLen]
        exact h_getElem_congr P _ _ _ _ hmod3
      have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
      rw [hP2, hP3, hhalf]
    · have hmod3 : (k₂.val + 1) % P.length = k + 3 := Nat.mod_eq_of_lt hLen
      have hP2 : P[k₂.val]'k₂.isLt = P.getD (k + 2) 0 :=
        (h_getD P (k + 2) 0 k₂.isLt).symm
      have hP3 : P[(k₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) =
          P.getD (k + 3) 0 := by
        rw [h_getD P (k + 3) 0 hLen]
        exact h_getElem_congr P _ _ _ _ hmod3
      rw [hP2, hP3]

  
  
  
  rcases extracted_link_combinatorics_and_port_pairing polys₁ scs₁ q₁ hReg₁.1.1 hSurf₁ with
    ⟨_, _, hWF_or, _, _, _, _, _, _, _, _, _, hCornerCol, _, _⟩
  have hWF_pair : IsWellFormedDiagram L₁.crossings ∧
      ∀ p < 4 * crs₁.length,
        refPortIn L₁.crossings (sigmaArcFlat L₁.crossings p) = !refPortIn L₁.crossings p := by
    rcases hWF_or with ⟨hn0, _⟩ | hRight
    · omega
    · exact hRight
  obtain ⟨hWF, hRefFlip⟩ := hWF_pair

  have hDistArcs : (diagramAllArcsFlat L₁.crossings).getD pA 0 ≠
      (diagramAllArcsFlat L₁.crossings).getD pB 0 := by
    intro hEqArc
    have hIff := ((diagram_circle_and_state_props.1 L₁.crossings hWF).1 pA hpA).2.2.2.2.2
      pB hpB hpAB.symm
    have hpB_sig : pB = sigmaArcFlat L₁.crossings pA := hIff.mp hEqArc.symm
    have hFlipA := hRefFlip pA (by rw [← hLenCr]; exact hpA)
    rw [← hpB_sig, hOutB, hOutA] at hFlipA
    exact Bool.false_ne_true hFlipA

  have hPath₁ := (ray_color_local_constancy_and_flip.1 polys₁
    (fun P hP => (hReg₁.1.2.1 P hP).1)).2
  have hFlip₁ := ray_color_local_constancy_and_flip.2 polys₁ hReg₁
  obtain ⟨hCrGeom, hSubEvs⟩ := regular_link_crossings_and_subarcs polys₁ hReg₁

  have hFlankGerm : ∀ (c : Fin polys₁.length) (k : ℕ) (r : Fin crs₁.length) (Z S : R3),
      let P := polys₁[c.val]'c.isLt
      k + 3 < P.length →
      P.getD (k + 2) 0 = Z →
      P.getD (k + 3) 0 = S →
      (crs₁[r.val]'r.isLt).cO = c.val →
      (crs₁[r.val]'r.isLt).kO = k →
      (crs₁[r.val]'r.isLt).isPos = true →
      (∀ cr' ∈ crs₁,
        ((cr'.cU = c.val ∧ cr'.kU = k) ∨ (cr'.cO = c.val ∧ cr'.kO = k)) →
        cr' = crs₁[r.val]'r.isLt ∧ ¬ (cr'.cU = c.val ∧ cr'.kU = k)) →
      (∀ cr' ∈ crs₁,
        (cr'.cU = c.val → cr'.kU ≤ k ∨ k + 4 ≤ cr'.kU) ∧
        (cr'.cO = c.val → cr'.kO ≤ k ∨ k + 4 ≤ cr'.kO)) →
      let d := projXY S - projXY Z
      L₁.cornerColor.getD (4 * r.val) false =
        rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z + (1 / 2 : ℝ) • projXY S) (d.2, -d.1) := by
    intro c k r Z S
    dsimp only
    intro hLen hZ hS hcO hkO_k hPos hUniq hGap
    let P := polys₁[c.val]'c.isLt
    have hLenP : k + 3 < P.length := hLen
    let cr := crs₁[r.val]'r.isLt
    let ev₀ : ℝ × ℕ × ℕ × ℕ := ((k : ℝ) + cr.sO, r.val, 3, 1)
    obtain ⟨hev_mem, hEvGap⟩ := hFlankEvGap c.val k r hcO hkO_k hPos hUniq hGap
    let evs := compCrossingEvents crs₁ c.val
    obtain ⟨idx_val, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hev_mem
    let idx : Fin evs.length := ⟨idx_val, hidx_lt⟩
    have hidx_ev : evs[idx.val]'idx.isLt = ev₀ := hidx_eq

    obtain ⟨iU, iO, kU, kO, hiU, hkU, hiO, hkO, hneUO,
      hsU0, hsU1, hsO0, hsO1, hdu, hdo, hptU, hptO, hdet, hisPosIff, hPreimg⟩ := hCrGeom r

    obtain ⟨τ₀, hτ₀, hPortGerm0⟩ :=
      (crossing_quadrants_cb1_and_port_germs polys₁ hReg₁ hPath₁ hFlip₁
        iU iO kU kO cr.sU cr.sO cr.isPos hneUO hsU0 hsU1 hsO0 hsO1
        (hptU.symm.trans hptO)
        (by rw [← hdo, ← hdu]; exact hdet)
        (by rw [← hdo, ← hdu]; exact hisPosIff)
        (by intro j s hs hxy; rw [← hptU] at hxy; exact hPreimg j s hs hxy)).2.2.1

    have hPortGerm : ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀,
        rayGermColor polys₁ (cr.pt + τ • cr.doVec) (cr.doVec.2, -cr.doVec.1) =
          L₁.cornerColor.getD (4 * r.val) false := by
      intro τ hτ
      have hg := hPortGerm0 τ hτ
      dsimp only at hg
      rw [← hptU, ← hdu, ← hdo] at hg
      have hidx_pos : ((if cr.isPos then 1 else 3) + 3) % 4 = 0 := by rw [hPos]; rfl
      rw [hidx_pos] at hg
      have hcc := hCornerCol r 0 (by decide)
      dsimp only at hcc
      exact hg.trans hcc.symm

    obtain ⟨⟨r', hr'_val, hEvBr⟩, hSubNext⟩ := hSubEvs c idx
    have hr'_eq : r' = r := by
      have hv : (evs[idx.val]'idx.isLt).2.1 = r.val := by rw [hidx_ev]
      exact Fin.ext (hr'_val.symm.trans hv)
    rw [hr'_eq] at hEvBr

    have hPlNudge : ∀ τ : ℝ, 0 ≤ τ → cr.sO + τ ≤ 1 →
        projXY (plCurve P (((k : ℝ) + cr.sO) + τ)) = cr.pt + τ • cr.doVec := by
      rcases hEvBr with ⟨he0, _⟩ | ⟨_, _, _, _, _, hNudge, _⟩
      · rw [hidx_ev] at he0; simp [ev₀] at he0
      · intro τ hτ0 hτ1
        have hev1 : (evs[idx.val]'idx.isLt).1 = (k : ℝ) + cr.sO := by rw [hidx_ev]
        have hn := hNudge τ hτ0 hτ1
        change projXY (plCurve P ((evs[idx.val]'idx.isLt).1 + τ)) = cr.pt + τ • cr.doVec at hn
        rwa [hev1] at hn

    dsimp only at hSubNext
    rcases hSubNext with ⟨ha_lt_bnext, _, _, _, _, hIsolSub⟩
    let a : ℝ := (k : ℝ) + cr.sO
    let b_next : ℝ := if h : idx.val + 1 < evs.length then (evs[idx.val + 1]'h).1
                      else (evs[0]'(Nat.zero_lt_of_lt idx.isLt)).1 + (P.length : ℝ)
    have hev_a : (evs[idx.val]'idx.isLt).1 = a := by rw [hidx_ev]
    change (evs[idx.val]'idx.isLt).1 < b_next at ha_lt_bnext
    rw [hev_a] at ha_lt_bnext

    have hb_next_gt : ((k + 3 : ℕ) : ℝ) < b_next := by
      dsimp only [b_next]
      split_ifs with hNext
      · obtain ⟨_, hCases⟩ := hEvGap (evs[idx.val + 1]'hNext) (List.getElem_mem hNext)
        have hlt_cur : a < (evs[idx.val + 1]'hNext).1 := by
          simpa [b_next, dif_pos hNext] using ha_lt_bnext
        rcases hCases with heq0 | hlt_k | hgt_k4
        · rw [heq0] at hlt_cur
          dsimp [ev₀, a] at hlt_cur
          linarith
        · dsimp [a] at hlt_cur
          linarith
        · have hcast : ((k + 3 : ℕ) : ℝ) < ((k + 4 : ℕ) : ℝ) := by push_cast; linarith
          linarith
      · have hev0_pos : (0 : ℝ) < (evs[0]'(Nat.zero_lt_of_lt idx.isLt)).1 :=
          (hEvGap _ (List.getElem_mem (Nat.zero_lt_of_lt idx.isLt))).1
        have hlen_ge : ((k + 4 : ℕ) : ℝ) ≤ (P.length : ℝ) := by
          exact_mod_cast (show k + 4 ≤ P.length by omega)
        have hcast : ((k + 3 : ℕ) : ℝ) < ((k + 4 : ℕ) : ℝ) := by push_cast; linarith
        linarith

    obtain ⟨⟨hτ_mem, hτ_nonneg, hsO_τ_le⟩,
            ⟨ha_lt_b, hb_lt_bnext, ha_not_int, hb_not_int⟩,
            ⟨ht₁_mem, ht₂_mem⟩,
            ⟨hfl_a, hfl_b⟩,
            ⟨hMid_t₂, hd₂_eq⟩⟩ :=
      hOffset2Subarc P k hLenP cr.sO τ₀ b_next hsO0 hsO1 hτ₀ hb_next_gt

    let b : ℝ := (k : ℝ) + 2 + 3 / 4
    let τ : ℝ := min (τ₀ / 2) ((1 - cr.sO) / 2)
    let t₁ : ℝ := a + τ
    let t₂ : ℝ := (k : ℝ) + 2 + 1 / 2
    let k₂ : Fin P.length := ⟨k + 2, by omega⟩

    have hIsol_ab : ∀ t ∈ Set.Ioo a b, (∀ m : ℤ, t ≠ (m : ℝ)) →
        ∃ kt : Fin P.length,
          kt.val = (Int.floor t % (P.length : ℤ)).toNat ∧
          IsIsolatedEdgeInteriorPt2D polys₁ c kt (t - (Int.floor t : ℝ)) := by
      intro t ht hnot_int
      apply hIsolSub t _ hnot_int
      rw [hev_a]
      exact ⟨ht.1, lt_trans ht.2 hb_lt_bnext⟩

    let k₁ : Fin P.length := ⟨k, by omega⟩
    have hk₁_fl : k₁.val = (Int.floor a % (P.length : ℤ)).toNat := hfl_a.symm
    have hk₂_fl : k₂.val = (Int.floor b % (P.length : ℤ)).toNat := hfl_b.symm

    have hConst := subarc_right_germ_color_constancy polys₁ hReg₁ hPath₁ c a b
      ha_lt_b ha_not_int hb_not_int hIsol_ab t₁ t₂ k₁ k₂ ht₁_mem ht₂_mem hk₁_fl hk₂_fl
    dsimp only at hConst
    have hd₁_eq :
        projXY (P[(k₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
          projXY (P[k₁.val]'k₁.isLt) = cr.doVec := by
      let PO := polys₁[iO.val]'iO.isLt
      have hPO_eq_P : PO = P :=
        h_getElem_congr polys₁ iO.val c.val iO.isLt c.isLt (hiO.trans hcO)
      have hk_val : kO.val = k := hkO.trans hkO_k
      have ha_eq : P[k₁.val]'k₁.isLt = PO[kO.val]'kO.isLt := by
        rw [← h_getD P k₁.val 0 k₁.isLt, ← h_getD PO kO.val 0 kO.isLt, hPO_eq_P, hk_val]
      have hb_eq : P[(k₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) =
          PO[(kO.val + 1) % PO.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)) := by
        rw [← h_getD P _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)),
            ← h_getD PO _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kO.isLt)), hPO_eq_P, hk_val]
      rw [ha_eq, hb_eq]
      exact hdo.symm
    have ht₁_xy : projXY (plCurve P t₁) = cr.pt + τ • cr.doVec :=
      hPlNudge τ hτ_nonneg hsO_τ_le
    rw [ht₁_xy, hd₁_eq, hMid_t₂, hd₂_eq, hZ, hS] at hConst
    exact (hPortGerm τ hτ_mem).symm.trans hConst

  obtain ⟨⟨c_a, k_a, hLen_a, hZa, hSa, hcO_a, hkO_a, hPos_a, hUniq_a, hGap_a⟩,
          ⟨c_c, k_c, hLen_c, hZc, hSc, hcO_c, hkO_c, hPos_c, hUniq_c, hGap_c⟩⟩ := hFlankSpecs

  have hColA := hFlankGerm c_a k_a W.r_a Z_a S_a hLen_a hZa hSa hcO_a hkO_a hPos_a hUniq_a hGap_a
  have hColC := hFlankGerm c_c k_c W.r_c Z_c S_c hLen_c hZc hSc hcO_c hkO_c hPos_c hUniq_c hGap_c
  dsimp only at hColA hColC

  have hCol : L₁.cornerColor.getD (4 * (pA / 4) + (pA % 4 + 3) % 4) false =
      L₁.cornerColor.getD (4 * (pB / 4) + (pB % 4 + 3) % 4) false := by
    rw [hIdxA, hIdxB, hColA, hColC]
    exact W.hChordGerm

  exact ElementaryMovieStep.morseSaddle L₁ pA pB hpA hpB hOutA hOutB hDistArcs hCol


theorem saddle_crossing_list_and_surf_sync (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ)
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hReg₂ : IsRegularPolygonalLink polys₂)
    (hSurf₁ : IsValidSurfLabeling polys₁ scs₁ q₁)
    (hSurf₂ : IsValidSurfLabeling polys₂ scs₂ q₂)
    (W : TwoChordSaddleWitness polys₁ scs₁ q₁ polys₂ scs₂ q₂) :
    let crs₁ := rawPolyCrossings polys₁
    let crs₂ := rawPolyCrossings polys₂
    let free₁ := (List.range polys₁.length).filter (fun c => (compCrossingEvents crs₁ c).isEmpty)
    let free₂ := (List.range polys₂.length).filter (fun c => (compCrossingEvents crs₂ c).isEmpty)
    let L₁ := extractCheckerboardLink polys₁ scs₁ q₁
    let L₂ := extractCheckerboardLink polys₂ scs₂ q₂
    let L_sad := applyMorseSaddle L₁ (4 * W.r_a.val + 1) (4 * W.r_c.val + 1)
    crs₂ = crs₁.map (saddleMapCr W.isMerge W.extA.length W.chCD.length W.chAD.length) ∧
    free₂.length = free₁.length ∧
    (∀ u < free₁.length,
      free₁.getD u 0 < polys₁.length ∧
      (compCrossingEvents crs₁ (free₁.getD u 0)).isEmpty = true ∧
      polys₂.getD (free₂.getD u 0) [] = polys₁.getD (free₁.getD u 0) []) ∧
    L_sad.numFree = L₂.numFree ∧
    L_sad.numSecondComps = L₂.numSecondComps ∧
    L_sad.portSurfComp = L₂.portSurfComp ∧
    L_sad.freeSurfComp = L₂.freeSurfComp :=
by
  intro crs₁ crs₂ free₁ free₂ L₁ L₂ L_sad

  
  have hNodupFilterMap : ∀ {α β : Type} (l : List α) (f : α → Option β),
      (∀ a b x, f a = some x → f b = some x → a = b) →
      l.Nodup → (l.filterMap f).Nodup := by
    intro α β l f hinj hnd
    induction l with
    | nil => simp
    | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.filterMap_cons]
        cases ha : f a with
        | none => exact ih hnd.2
        | some x =>
            rw [List.nodup_cons]
            refine ⟨?_, ih hnd.2⟩
            intro hx
            rw [List.mem_filterMap] at hx
            rcases hx with ⟨b, hb, hfb⟩
            exact hnd.1 (hinj a b x ha hfb ▸ hb)

  have hNodupFlatMapKey : ∀ {α β : Type} (l : List α) (g : α → List β) (key : β → α),
      (∀ a, ∀ x ∈ g a, key x = a) →
      (∀ a ∈ l, (g a).Nodup) →
      l.Nodup → (l.flatMap g).Nodup := by
    intro α β l g key hkey hnd_g hnd
    induction l with
    | nil => simp
    | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hnd_g a List.mem_cons_self,
          ih (fun b hb => hnd_g b (List.mem_cons_of_mem a hb)) hnd.2, ?_⟩
        intro x hxa y hy heq
        subst heq
        rw [List.mem_flatMap] at hy
        rcases hy with ⟨b, hb, hxb⟩
        have hab : a = b := (hkey a x hxa).symm.trans (hkey b x hxb)
        exact hnd.1 (hab ▸ hb)

  have hEdgeOptCoords : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO := by
    intro polys cU kU cO kO cr h
    unfold edgePairCrossingOpt at h
    dsimp only at h
    split_ifs at h with h1 h2
    injection h with hcr
    subst hcr
    exact ⟨rfl, rfl, rfl, rfl⟩

  have hRawMem : ∀ (polys : List (List R3)) (cr : RawPolyCrossing),
      cr ∈ rawPolyCrossings polys ↔
        cr.cU < polys.length ∧
        cr.kU < (polys.getD cr.cU []).length ∧
        cr.cO < polys.length ∧
        cr.kO < (polys.getD cr.cO []).length ∧
        edgePairCrossingOpt polys cr.cU cr.kU cr.cO cr.kO = some cr := by
    intro polys cr
    unfold rawPolyCrossings
    dsimp only
    rw [List.mem_mergeSort]
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨cU, hcU, kU, hkU, cO, hcO, kO, hkO, hopt⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hEdgeOptCoords polys cU kU cO kO cr hopt
      exact ⟨hcU, hkU, hcO, hkO, hopt⟩
    · rintro ⟨hcU, hkU, hcO, hkO, hopt⟩
      exact ⟨cr.cU, hcU, cr.kU, hkU, cr.cO, hcO, cr.kO, hkO, hopt⟩

  have hRawNodup : ∀ (polys : List (List R3)), (rawPolyCrossings polys).Nodup := by
    intro polys
    unfold rawPolyCrossings
    dsimp only
    apply (List.mergeSort_perm _ rawCrossingLe).nodup_iff.mpr
    refine hNodupFlatMapKey (List.range polys.length) _ RawPolyCrossing.cU ?_ ?_ List.nodup_range
    · intro cU x hx
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
      rcases hx with ⟨kU, _, cO, _, kO, _, hopt⟩
      exact (hEdgeOptCoords polys cU kU cO kO x hopt).1
    · intro cU _
      refine hNodupFlatMapKey (List.range (polys.getD cU []).length) _ RawPolyCrossing.kU ?_ ?_ List.nodup_range
      · intro kU x hx
        simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
        rcases hx with ⟨cO, _, kO, _, hopt⟩
        exact (hEdgeOptCoords polys cU kU cO kO x hopt).2.1
      · intro kU _
        refine hNodupFlatMapKey (List.range polys.length) _ RawPolyCrossing.cO ?_ ?_ List.nodup_range
        · intro cO x hx
          simp only [List.mem_filterMap, List.mem_range] at hx
          rcases hx with ⟨kO, _, hopt⟩
          exact (hEdgeOptCoords polys cU kU cO kO x hopt).2.2.1
        · intro cO _
          refine hNodupFilterMap _ _ ?_ List.nodup_range
          intro kO₁ kO₂ x h₁ h₂
          have e₁ := (hEdgeOptCoords polys cU kU cO kO₁ x h₁).2.2.2
          have e₂ := (hEdgeOptCoords polys cU kU cO kO₂ x h₂).2.2.2
          exact e₁.symm.trans e₂

  
  let lexExt : ∀ {α : Type} [LinearOrder α] (f : RawPolyCrossing → α)
      (R : RawPolyCrossing → RawPolyCrossing → Prop),
      RawPolyCrossing → RawPolyCrossing → Prop :=
    fun f R x y => f x < f y ∨ (f x = f y ∧ R x y)

  have hLexTrans : ∀ {α : Type} [LinearOrder α] (f : RawPolyCrossing → α)
      (R : RawPolyCrossing → RawPolyCrossing → Prop),
      (∀ a b c, R a b → R b c → R a c) →
      ∀ a b c, lexExt f R a b → lexExt f R b c → lexExt f R a c := by
    intro α _ f R htr a b c hab hbc
    rcases hab with hlt1 | ⟨heq1, hr1⟩ <;> rcases hbc with hlt2 | ⟨heq2, hr2⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, htr a b c hr1 hr2⟩

  have hLexTotal : ∀ {α : Type} [LinearOrder α] (f : RawPolyCrossing → α)
      (R : RawPolyCrossing → RawPolyCrossing → Prop),
      (∀ a b, R a b ∨ R b a) →
      ∀ a b, lexExt f R a b ∨ lexExt f R b a := by
    intro α _ f R htot a b
    rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases htot a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)

  have hLexAnti : ∀ {α : Type} [LinearOrder α] (f : RawPolyCrossing → α)
      (R : RawPolyCrossing → RawPolyCrossing → Prop) (a b : RawPolyCrossing),
      lexExt f R a b → lexExt f R b a → f a = f b ∧ R a b ∧ R b a := by
    intro α _ f R a b hab hba
    rcases hab with hlt1 | ⟨heq1, hr1⟩ <;> rcases hba with hlt2 | ⟨heq2, hr2⟩
    · exact False.elim (lt_asymm hlt1 hlt2)
    · exact False.elim ((ne_of_lt hlt1) heq2.symm)
    · exact False.elim ((ne_of_lt hlt2) heq1.symm)
    · exact ⟨heq1, hr1, hr2⟩

  have hNatStep : ∀ (x y : ℕ) (b : Bool),
      (if x != y then decide (x ≤ y) else b) = true ↔ x < y ∨ (x = y ∧ b = true) := by
    intro x y b
    by_cases hxy : x = y
    · subst hxy; simp
    · have hbeq : (x != y) = true := bne_iff_ne.mpr hxy
      rw [if_pos hbeq, decide_eq_true_eq]
      omega

  have hRealStep : ∀ (x y : ℝ) (b : Bool),
      (if @decide (x ≠ y) (Classical.propDecidable _) then
        @decide (x ≤ y) (Classical.propDecidable _) else b) = true ↔
        x < y ∨ (x = y ∧ b = true) := by
    intro x y b
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
      exact ⟨fun hle => lt_of_le_of_ne hle hxy, le_of_lt⟩

  let L0 : RawPolyCrossing → RawPolyCrossing → Prop := fun x y => x.sO ≤ y.sO
  let L1 := lexExt RawPolyCrossing.kO L0
  let L2 := lexExt RawPolyCrossing.cO L1
  let L3 := lexExt RawPolyCrossing.sU L2
  let L4 := lexExt RawPolyCrossing.kU L3
  let L5 := lexExt RawPolyCrossing.cU L4

  have hRawLeIff : ∀ x y, rawCrossingLe x y = true ↔ L5 x y := by
    intro x y
    unfold rawCrossingLe
    rw [hNatStep, hNatStep, hRealStep, hNatStep, hNatStep]
    simp only [L5, L4, L3, L2, L1, L0, lexExt, decide_eq_true_eq]

  have hL5Trans : ∀ a b c, L5 a b → L5 b c → L5 a c :=
    hLexTrans _ L4 (hLexTrans _ L3 (hLexTrans _ L2 (hLexTrans _ L1
      (hLexTrans _ L0 (fun _ _ _ => le_trans)))))

  have hL5Total : ∀ a b, L5 a b ∨ L5 b a :=
    hLexTotal _ L4 (hLexTotal _ L3 (hLexTotal _ L2 (hLexTotal _ L1
      (hLexTotal _ L0 (fun a b => le_total a.sO b.sO)))))

  have hRawLeTrans : ∀ a b c,
      rawCrossingLe a b = true → rawCrossingLe b c = true → rawCrossingLe a c = true := by
    intro a b c hab hbc
    exact (hRawLeIff a c).mpr (hL5Trans a b c ((hRawLeIff a b).mp hab) ((hRawLeIff b c).mp hbc))

  have hRawLeTotal : ∀ a b, (rawCrossingLe a b || rawCrossingLe b a) = true := by
    intro a b
    rw [Bool.or_eq_true, hRawLeIff, hRawLeIff]
    exact hL5Total a b

  have hRawLeAntiSlots : ∀ a b,
      rawCrossingLe a b = true → rawCrossingLe b a = true →
      a.cU = b.cU ∧ a.kU = b.kU ∧ a.cO = b.cO ∧ a.kO = b.kO := by
    intro a b hab hba
    obtain ⟨hcU, h4a, h4b⟩ := hLexAnti _ L4 a b ((hRawLeIff a b).mp hab) ((hRawLeIff b a).mp hba)
    obtain ⟨hkU, h3a, h3b⟩ := hLexAnti _ L3 a b h4a h4b
    obtain ⟨_, h2a, h2b⟩ := hLexAnti _ L2 a b h3a h3b
    obtain ⟨hcO, h1a, h1b⟩ := hLexAnti _ L1 a b h2a h2b
    obtain ⟨hkO, _, _⟩ := hLexAnti _ L0 a b h1a h1b
    exact ⟨hcU, hkU, hcO, hkO⟩

  
  let nA := W.extA.length
  let nB := W.extB.length
  let mAB := W.chAB.length
  let mCD := W.chCD.length
  let mAD := W.chAD.length
  let mCB := W.chCB.length
  have hnA : 7 ≤ nA := W.hextA
  have hnB : 7 ≤ nB := W.hextB
  have hmAB : 1 ≤ mAB := W.hchAB
  have hmCD : 1 ≤ mCD := W.hchCD
  have hmAD : 1 ≤ mAD := W.hchAD
  have hmCB : 1 ≤ mCB := W.hchCB

  let fSlot := saddleMapSlot W.isMerge nA mCD mAD
  let gSlot := saddleMapSlot (!W.isMerge) nA mAD mCD
  let fCr := saddleMapCr W.isMerge nA mCD mAD
  let gCr := saddleMapCr (!W.isMerge) nA mAD mCD

  let ActiveSlot : Bool → ℕ → ℕ → ℕ → Prop := fun twoComps mMid c k =>
    if twoComps then
      (c = 0 ∧ 1 ≤ k ∧ k < nA - 2) ∨
      (c = 1 ∧ 1 ≤ k ∧ k < nB - 2) ∨
      (2 ≤ c ∧ c < 2 + W.bgPolys.length ∧ k < (W.bgPolys.getD (c - 2) []).length)
    else
      (c = 0 ∧ ((1 ≤ k ∧ k < nA - 2) ∨ (nA + mMid + 1 ≤ k ∧ k < nA + mMid + nB - 2))) ∨
      (1 ≤ c ∧ c < 1 + W.bgPolys.length ∧ k < (W.bgPolys.getD (c - 1) []).length)

  let Act₁ := ActiveSlot W.isMerge mCD
  let Act₂ := ActiveSlot (!W.isMerge) mAD

  have hPolysForm :
      (W.isMerge = true ∧
        polys₁ = [W.extA ++ W.chAB, W.extB ++ W.chCD] ++ W.bgPolys ∧
        polys₂ = [W.extA ++ W.chAD ++ W.extB ++ W.chCB] ++ W.bgPolys) ∨
      (W.isMerge = false ∧
        polys₁ = [W.extA ++ W.chCD ++ W.extB ++ W.chAB] ++ W.bgPolys ∧
        polys₂ = [W.extA ++ W.chCB, W.extB ++ W.chAD] ++ W.bgPolys) := by
    rcases W.htop with ⟨hM, α₁, α₂, bgScs, hp₁, hp₂, _⟩ | ⟨hM, α, bgScs, hp₁, hp₂, _⟩
    · exact Or.inl ⟨hM, hp₁, hp₂⟩
    · exact Or.inr ⟨hM, hp₁, hp₂⟩

  have hCrAct₁ : ∀ cr ∈ crs₁, Act₁ cr.cU cr.kU ∧ Act₁ cr.cO cr.kO := by
    intro cr hcr
    obtain ⟨hcU, hkU, hcO, hkO, _⟩ := (hRawMem polys₁ cr).mp hcr
    have hAct := W.hActive₁ cr hcr
    rcases hPolysForm with ⟨hM, hp₁, _⟩ | ⟨hM, hp₁, _⟩
    · dsimp only [Act₁, ActiveSlot]
      rw [hM]; simp only [↓reduceIte]
      obtain ⟨hU0, hO0, hU1, hO1⟩ := hAct.1 hM
      rw [hp₁] at hcU hkU hcO hkO
      simp only [List.length_append, List.length_cons, List.length_nil] at hcU hcO
      refine ⟨?_, ?_⟩
      · by_cases h0 : cr.cU = 0
        · exact Or.inl ⟨h0, hU0 h0⟩
        · by_cases h1 : cr.cU = 1
          · exact Or.inr (Or.inl ⟨h1, hU1 h1⟩)
          · have h2 : 2 ≤ cr.cU := by omega
            rw [List.getD_append_right _ _ [] cr.cU (by simp; omega)] at hkU
            exact Or.inr (Or.inr ⟨h2, by omega, by simpa using hkU⟩)
      · by_cases h0 : cr.cO = 0
        · exact Or.inl ⟨h0, hO0 h0⟩
        · by_cases h1 : cr.cO = 1
          · exact Or.inr (Or.inl ⟨h1, hO1 h1⟩)
          · have h2 : 2 ≤ cr.cO := by omega
            rw [List.getD_append_right _ _ [] cr.cO (by simp; omega)] at hkO
            exact Or.inr (Or.inr ⟨h2, by omega, by simpa using hkO⟩)
    · dsimp only [Act₁, ActiveSlot]
      rw [hM]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hU0, hO0⟩ := hAct.2 hM
      rw [hp₁] at hcU hkU hcO hkO
      simp only [List.length_append, List.length_cons, List.length_nil] at hcU hcO
      refine ⟨?_, ?_⟩
      · by_cases h0 : cr.cU = 0
        · exact Or.inl ⟨h0, hU0 h0⟩
        · have h1 : 1 ≤ cr.cU := by omega
          rw [List.getD_append_right _ _ [] cr.cU (by simp; omega)] at hkU
          exact Or.inr ⟨h1, by omega, by simpa using hkU⟩
      · by_cases h0 : cr.cO = 0
        · exact Or.inl ⟨h0, hO0 h0⟩
        · have h1 : 1 ≤ cr.cO := by omega
          rw [List.getD_append_right _ _ [] cr.cO (by simp; omega)] at hkO
          exact Or.inr ⟨h1, by omega, by simpa using hkO⟩

  have hCrAct₂ : ∀ cr ∈ crs₂, Act₂ cr.cU cr.kU ∧ Act₂ cr.cO cr.kO := by
    intro cr hcr
    obtain ⟨hcU, hkU, hcO, hkO, _⟩ := (hRawMem polys₂ cr).mp hcr
    have hAct := W.hActive₂ cr hcr
    rcases hPolysForm with ⟨hM, _, hp₂⟩ | ⟨hM, _, hp₂⟩
    · dsimp only [Act₂, ActiveSlot]
      rw [hM]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hU0, hO0⟩ := hAct.1 hM
      rw [hp₂] at hcU hkU hcO hkO
      simp only [List.length_append, List.length_cons, List.length_nil] at hcU hcO
      refine ⟨?_, ?_⟩
      · by_cases h0 : cr.cU = 0
        · exact Or.inl ⟨h0, hU0 h0⟩
        · have h1 : 1 ≤ cr.cU := by omega
          rw [List.getD_append_right _ _ [] cr.cU (by simp; omega)] at hkU
          exact Or.inr ⟨h1, by omega, by simpa using hkU⟩
      · by_cases h0 : cr.cO = 0
        · exact Or.inl ⟨h0, hO0 h0⟩
        · have h1 : 1 ≤ cr.cO := by omega
          rw [List.getD_append_right _ _ [] cr.cO (by simp; omega)] at hkO
          exact Or.inr ⟨h1, by omega, by simpa using hkO⟩
    · dsimp only [Act₂, ActiveSlot]
      rw [hM]; simp only [Bool.not_false, ↓reduceIte]
      obtain ⟨hU0, hO0, hU1, hO1⟩ := hAct.2 hM
      rw [hp₂] at hcU hkU hcO hkO
      simp only [List.length_append, List.length_cons, List.length_nil] at hcU hcO
      refine ⟨?_, ?_⟩
      · by_cases h0 : cr.cU = 0
        · exact Or.inl ⟨h0, hU0 h0⟩
        · by_cases h1 : cr.cU = 1
          · exact Or.inr (Or.inl ⟨h1, hU1 h1⟩)
          · have h2 : 2 ≤ cr.cU := by omega
            rw [List.getD_append_right _ _ [] cr.cU (by simp; omega)] at hkU
            exact Or.inr (Or.inr ⟨h2, by omega, by simpa using hkU⟩)
      · by_cases h0 : cr.cO = 0
        · exact Or.inl ⟨h0, hO0 h0⟩
        · by_cases h1 : cr.cO = 1
          · exact Or.inr (Or.inl ⟨h1, hO1 h1⟩)
          · have h2 : 2 ≤ cr.cO := by omega
            rw [List.getD_append_right _ _ [] cr.cO (by simp; omega)] at hkO
            exact Or.inr (Or.inr ⟨h2, by omega, by simpa using hkO⟩)

  have hAct₁Bounds : ∀ c k, Act₁ c k → c < polys₁.length ∧ k < (polys₁.getD c []).length := by
    intro c k hck
    rcases hPolysForm with ⟨hM, hp₁, _⟩ | ⟨hM, hp₁, _⟩
    · dsimp only [Act₁, ActiveSlot] at hck
      rw [hM] at hck; simp only [↓reduceIte] at hck
      have hlen_p₁ : polys₁.length = 2 + W.bgPolys.length := by
        have h := congrArg List.length hp₁; simp at h; omega
      rcases hck with ⟨rfl, _, hk⟩ | ⟨rfl, _, hk⟩ | ⟨hc2, hclt, hk⟩
      · refine ⟨by omega, ?_⟩
        have hget : polys₁.getD 0 [] = W.extA ++ W.chAB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₁
        rw [hget, List.length_append]; change k < nA + mAB; omega
      · refine ⟨by omega, ?_⟩
        have hget : polys₁.getD 1 [] = W.extB ++ W.chCD := by
          simpa using congrArg (fun L => L.getD 1 []) hp₁
        rw [hget, List.length_append]; change k < nB + mCD; omega
      · refine ⟨by omega, ?_⟩
        have hget : polys₁.getD c [] = W.bgPolys.getD (c - 2) [] := by
          have h := congrArg (fun L => L.getD c []) hp₁
          rw [h, List.getD_append_right _ _ [] c (by simp; omega)]; rfl
        rwa [hget]
    · dsimp only [Act₁, ActiveSlot] at hck
      rw [hM] at hck; simp only [Bool.false_eq_true, ↓reduceIte] at hck
      have hlen_p₁ : polys₁.length = 1 + W.bgPolys.length := by
        have h := congrArg List.length hp₁; simp at h; omega
      rcases hck with ⟨rfl, hsub⟩ | ⟨hc1, hclt, hk⟩
      · refine ⟨by omega, ?_⟩
        have hget : polys₁.getD 0 [] = W.extA ++ W.chCD ++ W.extB ++ W.chAB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₁
        rw [hget]; simp only [List.length_append]
        change k < nA + mCD + nB + mAB
        rcases hsub with ⟨_, hk⟩ | ⟨_, hk⟩ <;> omega
      · refine ⟨by omega, ?_⟩
        have hget : polys₁.getD c [] = W.bgPolys.getD (c - 1) [] := by
          have h := congrArg (fun L => L.getD c []) hp₁
          rw [h, List.getD_append_right _ _ [] c (by simp; omega)]; rfl
        rwa [hget]

  have hAct₂Bounds : ∀ c k, Act₂ c k → c < polys₂.length ∧ k < (polys₂.getD c []).length := by
    intro c k hck
    rcases hPolysForm with ⟨hM, _, hp₂⟩ | ⟨hM, _, hp₂⟩
    · dsimp only [Act₂, ActiveSlot] at hck
      rw [hM] at hck; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
      have hlen_p₂ : polys₂.length = 1 + W.bgPolys.length := by
        have h := congrArg List.length hp₂; simp at h; omega
      rcases hck with ⟨rfl, hsub⟩ | ⟨hc1, hclt, hk⟩
      · refine ⟨by omega, ?_⟩
        have hget : polys₂.getD 0 [] = W.extA ++ W.chAD ++ W.extB ++ W.chCB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₂
        rw [hget]; simp only [List.length_append]
        change k < nA + mAD + nB + mCB
        rcases hsub with ⟨_, hk⟩ | ⟨_, hk⟩ <;> omega
      · refine ⟨by omega, ?_⟩
        have hget : polys₂.getD c [] = W.bgPolys.getD (c - 1) [] := by
          have h := congrArg (fun L => L.getD c []) hp₂
          rw [h, List.getD_append_right _ _ [] c (by simp; omega)]; rfl
        rwa [hget]
    · dsimp only [Act₂, ActiveSlot] at hck
      rw [hM] at hck; simp only [Bool.not_false, ↓reduceIte] at hck
      have hlen_p₂ : polys₂.length = 2 + W.bgPolys.length := by
        have h := congrArg List.length hp₂; simp at h; omega
      rcases hck with ⟨rfl, _, hk⟩ | ⟨rfl, _, hk⟩ | ⟨hc2, hclt, hk⟩
      · refine ⟨by omega, ?_⟩
        have hget : polys₂.getD 0 [] = W.extA ++ W.chCB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₂
        rw [hget, List.length_append]; change k < nA + mCB; omega
      · refine ⟨by omega, ?_⟩
        have hget : polys₂.getD 1 [] = W.extB ++ W.chAD := by
          simpa using congrArg (fun L => L.getD 1 []) hp₂
        rw [hget, List.length_append]; change k < nB + mAD; omega
      · refine ⟨by omega, ?_⟩
        have hget : polys₂.getD c [] = W.bgPolys.getD (c - 2) [] := by
          have h := congrArg (fun L => L.getD c []) hp₂
          rw [h, List.getD_append_right _ _ [] c (by simp; omega)]; rfl
        rwa [hget]

  have hSlotTrueFalse : ∀ (m₁ m₂ c k : ℕ),
      ActiveSlot true m₁ c k →
      let u := saddleMapSlot true nA m₁ m₂ c k
      ActiveSlot false m₂ u.1 u.2 ∧ saddleMapSlot false nA m₂ m₁ u.1 u.2 = (c, k) := by
    intro m₁ m₂ c k hck
    simp only [ActiveSlot, ↓reduceIte] at hck
    rcases hck with ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ | ⟨hc2, hclt, hk⟩
    · simp only [saddleMapSlot, ActiveSlot, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by omega : k < nA)]
      exact ⟨Or.inl ⟨trivial, Or.inl ⟨hk1, hk2⟩⟩, rfl⟩
    · have hnot : ¬ (1 = 0) := by decide
      simp only [saddleMapSlot, ActiveSlot, Bool.false_eq_true, hnot, ↓reduceIte]
      rw [if_neg (by omega : ¬ (nA + m₂ + k < nA))]
      refine ⟨Or.inl ⟨trivial, Or.inr ⟨by omega, by omega⟩⟩, ?_⟩
      ext <;> dsimp <;> omega
    · have hc0 : c ≠ 0 := by omega
      have hc1 : c ≠ 1 := by omega
      have hc1_ne0 : c - 1 ≠ 0 := by omega
      simp only [saddleMapSlot, ActiveSlot, Bool.false_eq_true, hc0, hc1, hc1_ne0, ↓reduceIte]
      have hsub : c - 1 - 1 = c - 2 := by omega
      refine ⟨Or.inr ⟨by omega, by omega, by rwa [hsub]⟩, ?_⟩
      ext <;> dsimp <;> omega

  have hSlotFalseTrue : ∀ (m₁ m₂ c k : ℕ),
      ActiveSlot false m₁ c k →
      let u := saddleMapSlot false nA m₁ m₂ c k
      ActiveSlot true m₂ u.1 u.2 ∧ saddleMapSlot true nA m₂ m₁ u.1 u.2 = (c, k) := by
    intro m₁ m₂ c k hck
    simp only [ActiveSlot, Bool.false_eq_true, ↓reduceIte] at hck
    rcases hck with ⟨rfl, ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩⟩ | ⟨hc1, hclt, hk⟩
    · simp only [saddleMapSlot, ActiveSlot, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos (by omega : k < nA)]
      exact ⟨Or.inl ⟨by trivial, hk1, hk2⟩, rfl⟩
    · have hnot : ¬ (1 = 0) := by decide
      simp only [saddleMapSlot, ActiveSlot, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg (by omega : ¬ (k < nA))]
      simp only [hnot, ↓reduceIte]
      refine ⟨Or.inr (Or.inl ⟨by trivial, by omega, by omega⟩), ?_⟩
      ext <;> dsimp <;> omega
    · have hc0 : c ≠ 0 := by omega
      have hcp0 : c + 1 ≠ 0 := by omega
      have hcp1 : c + 1 ≠ 1 := by omega
      simp only [saddleMapSlot, ActiveSlot, Bool.false_eq_true, hc0, hcp0, hcp1, ↓reduceIte]
      have hsub : c + 1 - 2 = c - 1 := by omega
      refine ⟨Or.inr (Or.inr ⟨by omega, by omega, by rwa [hsub]⟩), ?_⟩
      ext <;> dsimp <;> omega

  have hFwdSlot : ∀ c k, Act₁ c k →
      Act₂ (fSlot c k).1 (fSlot c k).2 ∧ gSlot (fSlot c k).1 (fSlot c k).2 = (c, k) := by
    intro c k hck
    dsimp only [Act₁, Act₂, fSlot, gSlot] at hck ⊢
    cases hM : W.isMerge
    · rw [hM] at hck; exact hSlotFalseTrue mCD mAD c k hck
    · rw [hM] at hck; exact hSlotTrueFalse mCD mAD c k hck

  have hBwdSlot : ∀ c k, Act₂ c k →
      Act₁ (gSlot c k).1 (gSlot c k).2 ∧ fSlot (gSlot c k).1 (gSlot c k).2 = (c, k) := by
    intro c k hck
    dsimp only [Act₁, Act₂, fSlot, gSlot] at hck ⊢
    cases hM : W.isMerge
    · rw [hM] at hck; exact hSlotTrueFalse mAD mCD c k hck
    · rw [hM] at hck; exact hSlotFalseTrue mAD mCD c k hck

  let edgePts : List (List R3) → ℕ → ℕ → R3 × R3 := fun polys c k =>
    let P := polys.getD c []
    (P.getD k 0, P.getD ((k + 1) % P.length) 0)

  have hEdgePtsLeft : ∀ (A B : List R3) (k : ℕ), k + 1 < A.length →
      (A ++ B).getD k 0 = A.getD k 0 ∧
      (A ++ B).getD ((k + 1) % (A ++ B).length) 0 = A.getD (k + 1) 0 := by
    intro A B k hk
    have hlen : k + 1 < (A ++ B).length := by rw [List.length_append]; omega
    rw [Nat.mod_eq_of_lt hlen]
    exact ⟨List.getD_append A B 0 k (by omega), List.getD_append A B 0 (k + 1) hk⟩

  have hEdgePtsMid : ∀ (A B C : List R3) (m : ℕ), m + 1 < B.length →
      let P := A ++ B ++ C
      let k := A.length + m
      P.getD k 0 = B.getD m 0 ∧
      P.getD ((k + 1) % P.length) 0 = B.getD (m + 1) 0 := by
    intro A B C m hm
    dsimp only
    rw [List.append_assoc]
    have hlen : A.length + m + 1 < (A ++ (B ++ C)).length := by
      simp only [List.length_append]; omega
    rw [Nat.mod_eq_of_lt hlen]
    rw [List.getD_append_right A (B ++ C) 0 (A.length + m) (by omega),
        List.getD_append_right A (B ++ C) 0 (A.length + m + 1) (by omega)]
    have hs1 : A.length + m - A.length = m := by omega
    have hs2 : A.length + m + 1 - A.length = m + 1 := by omega
    rw [hs1, hs2]
    exact ⟨List.getD_append B C 0 m (by omega), List.getD_append B C 0 (m + 1) hm⟩

  have hEdgePtsCov : ∀ c k, Act₁ c k →
      edgePts polys₂ (fSlot c k).1 (fSlot c k).2 = edgePts polys₁ c k := by
    intro c k hck
    rcases hPolysForm with ⟨hM, hp₁, hp₂⟩ | ⟨hM, hp₁, hp₂⟩
    · dsimp only [Act₁, ActiveSlot, fSlot, saddleMapSlot] at hck ⊢
      rw [hM] at hck ⊢
      simp only [↓reduceIte] at hck ⊢
      rcases hck with ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ | ⟨hc2, hclt, _⟩
      · simp only [↓reduceIte]
        dsimp only [edgePts]
        have hP₁ : polys₁.getD 0 [] = W.extA ++ W.chAB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₁
        have hP₂ : polys₂.getD 0 [] = W.extA ++ (W.chAD ++ W.extB ++ W.chCB) := by
          simpa [List.append_assoc] using congrArg (fun L => L.getD 0 []) hp₂
        rw [hP₁, hP₂]
        obtain ⟨e₁a, e₁b⟩ := hEdgePtsLeft W.extA W.chAB k (by change k + 1 < nA; omega)
        obtain ⟨e₂a, e₂b⟩ := hEdgePtsLeft W.extA (W.chAD ++ W.extB ++ W.chCB) k
          (by change k + 1 < nA; omega)
        rw [e₁a, e₁b, e₂a, e₂b]
      · have hnot : ¬ (1 = 0) := by decide
        simp only [hnot, ↓reduceIte, edgePts]
        have hP₁ : polys₁.getD 1 [] = W.extB ++ W.chCD := by
          simpa using congrArg (fun L => L.getD 1 []) hp₁
        have hP₂ : polys₂.getD 0 [] = (W.extA ++ W.chAD) ++ W.extB ++ W.chCB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₂
        rw [hP₁, hP₂]
        have hlenA : (W.extA ++ W.chAD).length = nA + mAD := List.length_append
        obtain ⟨e₁a, e₁b⟩ := hEdgePtsLeft W.extB W.chCD k (by change k + 1 < nB; omega)
        obtain ⟨e₂a, e₂b⟩ := hEdgePtsMid (W.extA ++ W.chAD) W.extB W.chCB k
          (by change k + 1 < nB; omega)
        rw [hlenA] at e₂a e₂b
        rw [e₁a, e₁b, e₂a, e₂b]
      · have hc0 : c ≠ 0 := by omega
        have hc1 : c ≠ 1 := by omega
        simp only [hc0, hc1, ↓reduceIte, edgePts]
        have hP : polys₂.getD (c - 1) [] = polys₁.getD c [] := by
          have h1 := congrArg (fun L => L.getD c []) hp₁
          have h2 := congrArg (fun L => L.getD (c - 1) []) hp₂
          rw [h1, h2,
              List.getD_append_right _ _ [] (c - 1) (by simp; omega),
              List.getD_append_right _ _ [] c (by simp; omega)]
          have hidx : c - 1 - ([W.extA ++ W.chAD ++ W.extB ++ W.chCB] : List (List R3)).length =
              c - ([W.extA ++ W.chAB, W.extB ++ W.chCD] : List (List R3)).length := by
            simp; omega
          rw [hidx]
        rw [hP]
    · dsimp only [Act₁, ActiveSlot, fSlot, saddleMapSlot] at hck ⊢
      rw [hM] at hck ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hck ⊢
      rcases hck with ⟨rfl, ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩⟩ | ⟨hc1, hclt, _⟩
      · simp only [↓reduceIte]
        rw [if_pos (by omega : k < nA)]
        dsimp only [edgePts]
        have hP₁ : polys₁.getD 0 [] = W.extA ++ (W.chCD ++ W.extB ++ W.chAB) := by
          simpa [List.append_assoc] using congrArg (fun L => L.getD 0 []) hp₁
        have hP₂ : polys₂.getD 0 [] = W.extA ++ W.chCB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₂
        rw [hP₁, hP₂]
        obtain ⟨e₁a, e₁b⟩ := hEdgePtsLeft W.extA (W.chCD ++ W.extB ++ W.chAB) k
          (by change k + 1 < nA; omega)
        obtain ⟨e₂a, e₂b⟩ := hEdgePtsLeft W.extA W.chCB k (by change k + 1 < nA; omega)
        rw [e₁a, e₁b, e₂a, e₂b]
      · simp only [↓reduceIte]
        rw [if_neg (by omega : ¬ (k < nA))]
        dsimp only [edgePts]
        set m := k - (nA + mCD)
        have hm_eq : k = (W.extA ++ W.chCD).length + m := by
          rw [List.length_append]; change k = nA + mCD + (k - (nA + mCD)); omega
        have hm_lt : m + 1 < W.extB.length := by change k - (nA + mCD) + 1 < nB; omega
        have hP₁ : polys₁.getD 0 [] = (W.extA ++ W.chCD) ++ W.extB ++ W.chAB := by
          simpa using congrArg (fun L => L.getD 0 []) hp₁
        have hP₂ : polys₂.getD 1 [] = W.extB ++ W.chAD := by
          simpa using congrArg (fun L => L.getD 1 []) hp₂
        rw [hP₁, hP₂, hm_eq]
        obtain ⟨e₁a, e₁b⟩ := hEdgePtsMid (W.extA ++ W.chCD) W.extB W.chAB m hm_lt
        obtain ⟨e₂a, e₂b⟩ := hEdgePtsLeft W.extB W.chAD m hm_lt
        rw [e₁a, e₁b, e₂a, e₂b]
      · have hc0 : c ≠ 0 := by omega
        simp only [hc0, ↓reduceIte, edgePts]
        have hP : polys₂.getD (c + 1) [] = polys₁.getD c [] := by
          have h1 := congrArg (fun L => L.getD c []) hp₁
          have h2 := congrArg (fun L => L.getD (c + 1) []) hp₂
          rw [h1, h2,
              List.getD_append_right _ _ [] (c + 1) (by simp; omega),
              List.getD_append_right _ _ [] c (by simp; omega)]
          have hidx : c + 1 - ([W.extA ++ W.chCB, W.extB ++ W.chAD] : List (List R3)).length =
              c - ([W.extA ++ W.chCD ++ W.extB ++ W.chAB] : List (List R3)).length := by
            simp
          rw [hidx]
        rw [hP]

  have hEdgeOptCov : ∀ cU kU cO kO, Act₁ cU kU → Act₁ cO kO →
      edgePairCrossingOpt polys₂ (fSlot cU kU).1 (fSlot cU kU).2 (fSlot cO kO).1 (fSlot cO kO).2 =
        (edgePairCrossingOpt polys₁ cU kU cO kO).map fCr := by
    intro cU kU cO kO hU hO
    have heU := hEdgePtsCov cU kU hU
    have heO := hEdgePtsCov cO kO hO
    have hU1 : ((polys₂.getD (fSlot cU kU).1 []).getD (fSlot cU kU).2 0) =
        (polys₁.getD cU []).getD kU 0 := congrArg Prod.fst heU
    have hU2 : ((polys₂.getD (fSlot cU kU).1 []).getD
        (((fSlot cU kU).2 + 1) % (polys₂.getD (fSlot cU kU).1 []).length) 0) =
        (polys₁.getD cU []).getD ((kU + 1) % (polys₁.getD cU []).length) 0 := congrArg Prod.snd heU
    have hO1 : ((polys₂.getD (fSlot cO kO).1 []).getD (fSlot cO kO).2 0) =
        (polys₁.getD cO []).getD kO 0 := congrArg Prod.fst heO
    have hO2 : ((polys₂.getD (fSlot cO kO).1 []).getD
        (((fSlot cO kO).2 + 1) % (polys₂.getD (fSlot cO kO).1 []).length) 0) =
        (polys₁.getD cO []).getD ((kO + 1) % (polys₁.getD cO []).length) 0 := congrArg Prod.snd heO
    unfold edgePairCrossingOpt
    dsimp only
    rw [hU1, hU2, hO1, hO2]
    split_ifs <;> rfl

  have hgCr_fCr : ∀ cr ∈ crs₁, gCr (fCr cr) = cr := by
    intro cr hcr
    obtain ⟨hU, hO⟩ := hCrAct₁ cr hcr
    have invU := (hFwdSlot cr.cU cr.kU hU).2
    have invO := (hFwdSlot cr.cO cr.kO hO).2
    rcases cr with ⟨cU, kU, sU, cO, kO, sO, pt, du, doVec, isPos⟩
    dsimp only [fCr, gCr, saddleMapCr, fSlot, gSlot] at invU invO ⊢
    rw [invU, invO]

  have hfCr_gCr : ∀ cr ∈ crs₂, fCr (gCr cr) = cr := by
    intro cr hcr
    obtain ⟨hU, hO⟩ := hCrAct₂ cr hcr
    have invU := (hBwdSlot cr.cU cr.kU hU).2
    have invO := (hBwdSlot cr.cO cr.kO hO).2
    rcases cr with ⟨cU, kU, sU, cO, kO, sO, pt, du, doVec, isPos⟩
    dsimp only [fCr, gCr, saddleMapCr, fSlot, gSlot] at invU invO ⊢
    rw [invU, invO]

  have hMapNodup : (crs₁.map fCr).Nodup := by
    have hSub : ∀ l : List RawPolyCrossing,
        (∀ x ∈ l, x ∈ crs₁) → l.Nodup → (l.map fCr).Nodup := by
      intro l hmem hnd
      induction l with
      | nil => simp
      | cons a tl ih =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih (fun x hx => hmem x (List.mem_cons_of_mem a hx)) hnd.2⟩
          intro hfa
          rw [List.mem_map] at hfa
          rcases hfa with ⟨b, hb, hfab⟩
          have ha_in : a ∈ crs₁ := hmem a List.mem_cons_self
          have hb_in : b ∈ crs₁ := hmem b (List.mem_cons_of_mem a hb)
          have hab : a = b := by
            rw [← hgCr_fCr a ha_in, ← hgCr_fCr b hb_in, hfab]
          exact hnd.1 (hab ▸ hb)
    exact hSub crs₁ (fun _ h => h) (hRawNodup polys₁)

  have hPerm : crs₂.Perm (crs₁.map fCr) := by
    rw [List.perm_ext_iff_of_nodup (hRawNodup polys₂) hMapNodup]
    intro z
    rw [List.mem_map]
    constructor
    · intro hz
      obtain ⟨hU₂, hO₂⟩ := hCrAct₂ z hz
      obtain ⟨_, _, _, _, hopt₂⟩ := (hRawMem polys₂ z).mp hz
      let x := gCr z
      have hU₁ : Act₁ x.cU x.kU := (hBwdSlot z.cU z.kU hU₂).1
      have hO₁ : Act₁ x.cO x.kO := (hBwdSlot z.cO z.kO hO₂).1
      have invU : fSlot x.cU x.kU = (z.cU, z.kU) := (hBwdSlot z.cU z.kU hU₂).2
      have invO : fSlot x.cO x.kO = (z.cO, z.kO) := (hBwdSlot z.cO z.kO hO₂).2
      have hcov := hEdgeOptCov x.cU x.kU x.cO x.kO hU₁ hO₁
      rw [invU, invO, hopt₂] at hcov
      have hopt₁ : edgePairCrossingOpt polys₁ x.cU x.kU x.cO x.kO = some x := by
        cases h₁ : edgePairCrossingOpt polys₁ x.cU x.kU x.cO x.kO with
        | none => simp [h₁] at hcov
        | some w =>
            simp only [h₁, Option.map_some, Option.some.injEq] at hcov
            obtain ⟨hcU, hkU, hcO, hkO⟩ := hEdgeOptCoords polys₁ x.cU x.kU x.cO x.kO w h₁
            have hw_in : w ∈ crs₁ := by
              refine (hRawMem polys₁ w).mpr ?_
              rw [hcU, hkU, hcO, hkO]
              exact ⟨(hAct₁Bounds x.cU x.kU hU₁).1, (hAct₁Bounds x.cU x.kU hU₁).2,
                     (hAct₁Bounds x.cO x.kO hO₁).1, (hAct₁Bounds x.cO x.kO hO₁).2, h₁⟩
            have heq : w = x := by
              dsimp only [x]
              rw [hcov, hgCr_fCr w hw_in]
            exact heq ▸ rfl
      have hx_in : x ∈ crs₁ :=
        (hRawMem polys₁ x).mpr ⟨(hAct₁Bounds x.cU x.kU hU₁).1, (hAct₁Bounds x.cU x.kU hU₁).2,
          (hAct₁Bounds x.cO x.kO hO₁).1, (hAct₁Bounds x.cO x.kO hO₁).2, hopt₁⟩
      exact ⟨x, hx_in, hfCr_gCr z hz⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hU₁, hO₁⟩ := hCrAct₁ x hx
      obtain ⟨_, _, _, _, hopt₁⟩ := (hRawMem polys₁ x).mp hx
      have hU₂ : Act₂ (fCr x).cU (fCr x).kU := (hFwdSlot x.cU x.kU hU₁).1
      have hO₂ : Act₂ (fCr x).cO (fCr x).kO := (hFwdSlot x.cO x.kO hO₁).1
      have hcov := hEdgeOptCov x.cU x.kU x.cO x.kO hU₁ hO₁
      rw [hopt₁] at hcov
      exact (hRawMem polys₂ (fCr x)).mpr
        ⟨(hAct₂Bounds _ _ hU₂).1, (hAct₂Bounds _ _ hU₂).2,
         (hAct₂Bounds _ _ hO₂).1, (hAct₂Bounds _ _ hO₂).2, hcov⟩

  let lexLt : ℕ × ℕ → ℕ × ℕ → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  let slotCmp : ℕ × ℕ → ℕ × ℕ → Bool → Bool := fun u₁ u₂ fb =>
    if u₁.1 != u₂.1 then decide (u₁.1 ≤ u₂.1)
    else if u₁.2 != u₂.2 then decide (u₁.2 ≤ u₂.2)
    else fb

  have hLexFwd : ∀ c₁ k₁ c₂ k₂, Act₁ c₁ k₁ → Act₁ c₂ k₂ →
      lexLt (c₁, k₁) (c₂, k₂) → lexLt (fSlot c₁ k₁) (fSlot c₂ k₂) := by
    intro c₁ k₁ c₂ k₂ h₁ h₂ hlt
    dsimp only [Act₁, ActiveSlot, lexLt, nA, nB, mCD, mAD] at hnA hnB hmCD hmAD h₁ h₂ hlt
    by_cases hM : W.isMerge = true
    · simp only [hM, ↓reduceIte] at h₁ h₂
      have hf0 : ∀ k, fSlot 0 k = (0, k) := by
        intro k; dsimp only [fSlot, saddleMapSlot]; rw [hM]; rfl
      have hf1 : ∀ k, fSlot 1 k = (0, W.extA.length + W.chAD.length + k) := by
        intro k; dsimp only [fSlot, saddleMapSlot, nA, mAD]; rw [hM]; rfl
      have hf2 : ∀ c k, 2 ≤ c → fSlot c k = (c - 1, k) := by
        intro c k hc; dsimp only [fSlot, saddleMapSlot]; rw [hM]
        have hc0 : c ≠ 0 := by omega
        have hc1 : c ≠ 1 := by omega
        simp only [hc0, hc1, ↓reduceIte]
      rcases h₁ with ⟨rfl, hk₁a, hk₁b⟩ | ⟨rfl, hk₁a, hk₁b⟩ | ⟨hc₁, _, _⟩
      · rw [hf0]
        rcases h₂ with ⟨rfl, _, _⟩ | ⟨rfl, hk₂a, _⟩ | ⟨hc₂, _, _⟩
        · rw [hf0]; exact hlt
        · rw [hf1]; exact Or.inr ⟨rfl, by omega⟩
        · rw [hf2 c₂ k₂ hc₂]; exact Or.inl (by omega)
      · rw [hf1]
        rcases h₂ with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hc₂, _, _⟩
        · omega
        · rw [hf1]; dsimp only [lexLt]; omega
        · rw [hf2 c₂ k₂ hc₂]; exact Or.inl (by omega)
      · rw [hf2 c₁ k₁ hc₁]
        rcases h₂ with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hc₂, _, _⟩
        · omega
        · omega
        · rw [hf2 c₂ k₂ hc₂]; dsimp only [lexLt]; omega
    · have hMf : W.isMerge = false := Bool.eq_false_iff.mpr hM
      simp only [hMf, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
      have hf0a : ∀ k, k < W.extA.length → fSlot 0 k = (0, k) := by
        intro k hk; dsimp only [fSlot, saddleMapSlot, nA]; rw [hMf]
        simp only [Bool.false_eq_true, ↓reduceIte, if_pos hk]
      have hf0b : ∀ k, ¬ (k < W.extA.length) →
          fSlot 0 k = (1, k - (W.extA.length + W.chCD.length)) := by
        intro k hk; dsimp only [fSlot, saddleMapSlot, nA, mCD]; rw [hMf]
        simp only [Bool.false_eq_true, ↓reduceIte, if_neg hk]
      have hf1 : ∀ c k, 1 ≤ c → fSlot c k = (c + 1, k) := by
        intro c k hc; dsimp only [fSlot, saddleMapSlot]; rw [hMf]
        have hc0 : c ≠ 0 := by omega
        simp only [Bool.false_eq_true, hc0, ↓reduceIte]
      rcases h₁ with ⟨rfl, ⟨hk₁a, hk₁b⟩ | ⟨hk₁a, hk₁b⟩⟩ | ⟨hc₁, _, _⟩
      · rw [hf0a k₁ (by omega)]
        rcases h₂ with ⟨rfl, ⟨hk₂a, hk₂b⟩ | ⟨hk₂a, hk₂b⟩⟩ | ⟨hc₂, _, _⟩
        · rw [hf0a k₂ (by omega)]; exact hlt
        · rw [hf0b k₂ (by omega)]; exact Or.inl Nat.zero_lt_one
        · rw [hf1 c₂ k₂ hc₂]; exact Or.inl (by omega)
      · rw [hf0b k₁ (by omega)]
        rcases h₂ with ⟨rfl, ⟨hk₂a, hk₂b⟩ | ⟨hk₂a, hk₂b⟩⟩ | ⟨hc₂, _, _⟩
        · omega
        · rw [hf0b k₂ (by omega)]; dsimp only [lexLt]; omega
        · rw [hf1 c₂ k₂ hc₂]; exact Or.inl (by omega)
      · rw [hf1 c₁ k₁ hc₁]
        rcases h₂ with ⟨rfl, _⟩ | ⟨hc₂, _, _⟩
        · omega
        · rw [hf1 c₂ k₂ hc₂]; dsimp only [lexLt]; omega

  have hSlotCmpOfLt : ∀ u₁ u₂ fb, lexLt u₁ u₂ → slotCmp u₁ u₂ fb = true := by
    intro u₁ u₂ fb hlt
    dsimp only [slotCmp]
    rcases hlt with h1 | ⟨h1, h2⟩
    · rw [if_pos (bne_iff_ne.mpr (by omega)), decide_eq_true_eq]; omega
    · rw [if_neg (by simp [h1]), if_pos (bne_iff_ne.mpr (by omega)), decide_eq_true_eq]; omega

  have hSlotCmpOfGt : ∀ u₁ u₂ fb, lexLt u₂ u₁ → slotCmp u₁ u₂ fb = false := by
    intro u₁ u₂ fb hgt
    dsimp only [slotCmp]
    rcases hgt with h1 | ⟨h1, h2⟩
    · rw [if_pos (bne_iff_ne.mpr (by omega)), decide_eq_false_iff_not]; omega
    · rw [if_neg (by simp [h1]), if_pos (bne_iff_ne.mpr (by omega)), decide_eq_false_iff_not]; omega

  have hSlotCmpCov : ∀ c₁ k₁ c₂ k₂ fb, Act₁ c₁ k₁ → Act₁ c₂ k₂ →
      slotCmp (fSlot c₁ k₁) (fSlot c₂ k₂) fb = slotCmp (c₁, k₁) (c₂, k₂) fb := by
    intro c₁ k₁ c₂ k₂ fb h₁ h₂
    rcases lt_trichotomy c₁ c₂ with hc | rfl | hc
    · have hlt : lexLt (c₁, k₁) (c₂, k₂) := Or.inl hc
      rw [hSlotCmpOfLt _ _ fb (hLexFwd c₁ k₁ c₂ k₂ h₁ h₂ hlt), hSlotCmpOfLt _ _ fb hlt]
    · rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
      · have hlt : lexLt (c₁, k₁) (c₁, k₂) := Or.inr ⟨rfl, hk⟩
        rw [hSlotCmpOfLt _ _ fb (hLexFwd c₁ k₁ c₁ k₂ h₁ h₂ hlt), hSlotCmpOfLt _ _ fb hlt]
      · simp [slotCmp]
      · have hgt : lexLt (c₁, k₂) (c₁, k₁) := Or.inr ⟨rfl, hk⟩
        rw [hSlotCmpOfGt _ _ fb (hLexFwd c₁ k₂ c₁ k₁ h₂ h₁ hgt), hSlotCmpOfGt _ _ fb hgt]
    · have hgt : lexLt (c₂, k₂) (c₁, k₁) := Or.inl hc
      rw [hSlotCmpOfGt _ _ fb (hLexFwd c₂ k₂ c₁ k₁ h₂ h₁ hgt), hSlotCmpOfGt _ _ fb hgt]

  have hRawLeSlotForm : ∀ x y : RawPolyCrossing,
      rawCrossingLe x y = slotCmp (x.cU, x.kU) (y.cU, y.kU)
        (if @decide (x.sU ≠ y.sU) (Classical.propDecidable _) then
          @decide (x.sU ≤ y.sU) (Classical.propDecidable _)
         else slotCmp (x.cO, x.kO) (y.cO, y.kO)
          (@decide (x.sO ≤ y.sO) (Classical.propDecidable _))) :=
    fun _ _ => rfl

  have hRawLeCov : ∀ x ∈ crs₁, ∀ y ∈ crs₁,
      rawCrossingLe (fCr x) (fCr y) = rawCrossingLe x y := by
    intro x hx y hy
    obtain ⟨hxU, hxO⟩ := hCrAct₁ x hx
    obtain ⟨hyU, hyO⟩ := hCrAct₁ y hy
    rw [hRawLeSlotForm (fCr x) (fCr y), hRawLeSlotForm x y]
    have hsU : (fCr x).sU = x.sU ∧ (fCr y).sU = y.sU := ⟨rfl, rfl⟩
    have hsO : (fCr x).sO = x.sO ∧ (fCr y).sO = y.sO := ⟨rfl, rfl⟩
    rw [hsU.1, hsU.2, hsO.1, hsO.2]
    dsimp only [fCr, saddleMapCr]
    rw [hSlotCmpCov x.cO x.kO y.cO y.kO _ hxO hyO,
        hSlotCmpCov x.cU x.kU y.cU y.kU _ hxU hyU]

  have hPair₁ : List.Pairwise (fun a b => rawCrossingLe a b = true) crs₁ :=
    List.pairwise_mergeSort hRawLeTrans hRawLeTotal _

  have hPair₂ : List.Pairwise (fun a b => rawCrossingLe a b = true) crs₂ :=
    List.pairwise_mergeSort hRawLeTrans hRawLeTotal _

  have hPairMap : List.Pairwise (fun a b => rawCrossingLe a b = true) (crs₁.map fCr) := by
    rw [List.pairwise_map]
    exact hPair₁.imp_of_mem (fun {x y} hx hy hle => by rwa [hRawLeCov x hx y hy])

  have hCrMap : crs₂ = crs₁.map fCr := by
    refine List.Perm.eq_of_pairwise ?_ hPair₂ hPairMap hPerm
    intro a b ha hb_map hab hba
    have hb : b ∈ crs₂ := hPerm.mem_iff.mpr hb_map
    obtain ⟨hcU, hkU, hcO, hkO⟩ := hRawLeAntiSlots a b hab hba
    have ha_opt := ((hRawMem polys₂ a).mp ha).2.2.2.2
    have hb_opt := ((hRawMem polys₂ b).mp hb).2.2.2.2
    rw [hcU, hkU, hcO, hkO, hb_opt] at ha_opt
    exact (Option.some.inj ha_opt).symm

  
  have hPortParity : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      let crs := rawPolyCrossings polys
      let L := extractCheckerboardLink polys scs q
      L.portSurfComp.length = 4 * crs.length ∧
      ∀ (r : ℕ) (hr : r < crs.length) (j : ℕ), j < 4 →
        L.portSurfComp.getD (4 * r + j) 0 =
          if j % 2 = 0 then scs.getD (crs[r]'hr).cU 0 else scs.getD (crs[r]'hr).cO 0 := by
    intro polys scs q crs L
    dsimp only [L, extractCheckerboardLink]
    set allDirArcs : List (ℕ × ℕ × ℕ) := (List.range polys.length).flatMap (fun c =>
      let evs := compCrossingEvents crs c
      if evs.isEmpty then []
      else
        (List.range evs.length).map (fun idx =>
          let evOut := evs.getD idx (0, 0, 0, 0)
          let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)))
    set portSurf : ℕ → ℕ := fun p =>
      match allDirArcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) with
      | some e => e.2.2
      | none => 0
    refine ⟨by simp [crs], ?_⟩
    intro r hr j hj
    have hp_lt : 4 * r + j < ((List.range (4 * crs.length)).map portSurf).length := by
      simp only [List.length_map, List.length_range]; omega
    change ((List.range (4 * crs.length)).map portSurf).getD (4 * r + j) 0 = _
    rw [List.getD_eq_getElem _ 0 hp_lt, List.getElem_map, List.getElem_range]

    have hEvArcs : ∀ (c : ℕ), c < polys.length →
        ∀ ev ∈ compCrossingEvents crs c,
          (∃ e ∈ allDirArcs, e.1 = 4 * ev.2.1 + ev.2.2.2) ∧
          (∃ e ∈ allDirArcs, e.2.1 = 4 * ev.2.1 + ev.2.2.1) := by
      intro c hc ev hev
      set evs := compCrossingEvents crs c
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hev
      have hm_pos : 0 < evs.length := Nat.zero_lt_of_lt hidx
      have hne_emp : evs.isEmpty = false := by
        cases h_eq : evs with
        | nil => simp [h_eq] at hidx
        | cons _ _ => rfl
      constructor
      · refine ⟨(4 * (evs.getD idx (0, 0, 0, 0)).2.1 + (evs.getD idx (0, 0, 0, 0)).2.2.2,
                 4 * (evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)).2.1 +
                   (evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)).2.2.1,
                 scs.getD c 0), ?_, ?_⟩
        · dsimp only [allDirArcs]
          rw [List.mem_flatMap]
          refine ⟨c, List.mem_range.mpr hc, ?_⟩
          change _ ∈ (if evs.isEmpty then [] else _)
          simp only [hne_emp, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩
        · dsimp only
          rw [List.getD_eq_getElem evs (0, 0, 0, 0) hidx]
      · let idx_prev := (idx + evs.length - 1) % evs.length
        have hprev_lt : idx_prev < evs.length := Nat.mod_lt _ hm_pos
        have hprev_succ : (idx_prev + 1) % evs.length = idx := by
          dsimp only [idx_prev]
          rw [Nat.mod_add_mod]
          have h1 : idx + evs.length - 1 + 1 = idx + evs.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
        refine ⟨(4 * (evs.getD idx_prev (0, 0, 0, 0)).2.1 + (evs.getD idx_prev (0, 0, 0, 0)).2.2.2,
                 4 * (evs.getD ((idx_prev + 1) % evs.length) (0, 0, 0, 0)).2.1 +
                   (evs.getD ((idx_prev + 1) % evs.length) (0, 0, 0, 0)).2.2.1,
                 scs.getD c 0), ?_, ?_⟩
        · dsimp only [allDirArcs]
          rw [List.mem_flatMap]
          refine ⟨c, List.mem_range.mpr hc, ?_⟩
          change _ ∈ (if evs.isEmpty then [] else _)
          simp only [hne_emp, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_map.mpr ⟨idx_prev, List.mem_range.mpr hprev_lt, rfl⟩
        · dsimp only
          rw [hprev_succ, List.getD_eq_getElem evs (0, 0, 0, 0) hidx]

    let cr := crs[r]'hr
    have hcr_mem : cr ∈ crs := List.getElem_mem hr
    obtain ⟨hcU_lt, _, hcO_lt, _, _⟩ := (hRawMem polys cr).mp hcr_mem
    have hevU : ((cr.kU : ℝ) + cr.sU, r, 0, 2) ∈ compCrossingEvents crs cr.cU := by
      unfold compCrossingEvents; dsimp only
      rw [List.mem_mergeSort, List.mem_flatMap]
      refine ⟨r, List.mem_range.mpr hr, ?_⟩
      rw [List.getElem?_eq_getElem hr]; simp [cr]
    have hevO : ((cr.kO : ℝ) + cr.sO, r,
        if cr.isPos then 3 else 1, if cr.isPos then 1 else 3) ∈ compCrossingEvents crs cr.cO := by
      unfold compCrossingEvents; dsimp only
      rw [List.mem_mergeSort, List.mem_flatMap]
      refine ⟨r, List.mem_range.mpr hr, ?_⟩
      rw [List.getElem?_eq_getElem hr]; simp [cr]

    have hExistsWit : ∃ e ∈ allDirArcs, e.1 = 4 * r + j ∨ e.2.1 = 4 * r + j := by
      obtain ⟨⟨eU2, hmU2, heU2⟩, ⟨eU0, hmU0, heU0⟩⟩ := hEvArcs cr.cU hcU_lt _ hevU
      obtain ⟨⟨eOout, hmOout, heOout⟩, ⟨eOin, hmOin, heOin⟩⟩ := hEvArcs cr.cO hcO_lt _ hevO
      dsimp only at heU2 heU0 heOout heOin
      interval_cases j
      · exact ⟨eU0, hmU0, Or.inr heU0⟩
      · cases hb : cr.isPos
        · rw [hb] at heOin; exact ⟨eOin, hmOin, Or.inr heOin⟩
        · rw [hb] at heOout; exact ⟨eOout, hmOout, Or.inl heOout⟩
      · exact ⟨eU2, hmU2, Or.inl heU2⟩
      · cases hb : cr.isPos
        · rw [hb] at heOout; exact ⟨eOout, hmOout, Or.inl heOout⟩
        · rw [hb] at heOin; exact ⟨eOin, hmOin, Or.inr heOin⟩

    have hEvChar : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ), ev ∈ compCrossingEvents crs c →
        ∃ (r' : ℕ) (hr' : r' < crs.length),
          ((crs[r']'hr').cU = c ∧ ev.2.1 = r' ∧ ev.2.2.1 = 0 ∧ ev.2.2.2 = 2) ∨
          ((crs[r']'hr').cO = c ∧ ev.2.1 = r' ∧
            ev.2.2.1 = (if (crs[r']'hr').isPos then 3 else 1) ∧
            ev.2.2.2 = (if (crs[r']'hr').isPos then 1 else 3)) := by
      intro c ev hev
      unfold compCrossingEvents at hev; dsimp only at hev
      rw [List.mem_mergeSort, List.mem_flatMap] at hev
      rcases hev with ⟨r', hr'_mem, hmem_app⟩
      have hr' : r' < crs.length := List.mem_range.mp hr'_mem
      rw [List.getElem?_eq_getElem hr', List.mem_append] at hmem_app
      refine ⟨r', hr', ?_⟩
      rcases hmem_app with hU | hO
      · by_cases hcU : (crs[r']'hr').cU = c
        · simp [hcU] at hU
          subst hU
          exact Or.inl ⟨hcU, rfl, rfl, rfl⟩
        · simp [hcU] at hU
      · by_cases hcO : (crs[r']'hr').cO = c
        · simp [hcO] at hO
          subst hO
          exact Or.inr ⟨hcO, rfl, rfl, rfl⟩
        · simp [hcO] at hO

    have hMatchSound : ∀ e ∈ allDirArcs, (e.1 = 4 * r + j ∨ e.2.1 = 4 * r + j) →
        e.2.2 = if j % 2 = 0 then scs.getD cr.cU 0 else scs.getD cr.cO 0 := by
      intro e he hmatch
      dsimp only [allDirArcs] at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨c, hc_mem, he_c⟩
      split_ifs at he_c with hemp
      · simp at he_c
      · rw [List.mem_map] at he_c
        rcases he_c with ⟨idx, hidx_mem, rfl⟩
        have hidx : idx < (compCrossingEvents crs c).length := List.mem_range.mp hidx_mem
        have hm_pos : 0 < (compCrossingEvents crs c).length := Nat.zero_lt_of_lt hidx
        dsimp only at hmatch ⊢
        rcases hmatch with hOut | hIn
        · rw [List.getD_eq_getElem _ (0, 0, 0, 0) hidx] at hOut
          obtain ⟨r', hr', hcase⟩ := hEvChar c _ (List.getElem_mem hidx)
          rcases hcase with ⟨hcU, hr_eq, _, hp2⟩ | ⟨hcO, hr_eq, _, hp2⟩
          · rw [hr_eq, hp2] at hOut
            have hrr : r' = r := by omega
            have hjj : j = 2 := by omega
            subst hrr hjj; rw [← hcU]; rfl
          · rw [hr_eq, hp2] at hOut
            cases hb : (crs[r']'hr').isPos <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hOut
            · have hrr : r' = r := by omega
              have hjj : j = 3 := by omega
              subst hrr hjj; rw [← hcO]; rfl
            · have hrr : r' = r := by omega
              have hjj : j = 1 := by omega
              subst hrr hjj; rw [← hcO]; rfl
        · have hnext : (idx + 1) % (compCrossingEvents crs c).length <
              (compCrossingEvents crs c).length := Nat.mod_lt _ hm_pos
          rw [List.getD_eq_getElem _ (0, 0, 0, 0) hnext] at hIn
          obtain ⟨r', hr', hcase⟩ := hEvChar c _ (List.getElem_mem hnext)
          rcases hcase with ⟨hcU, hr_eq, hp1, _⟩ | ⟨hcO, hr_eq, hp1, _⟩
          · rw [hr_eq, hp1] at hIn
            have hrr : r' = r := by omega
            have hjj : j = 0 := by omega
            subst hrr hjj; rw [← hcU]; rfl
          · rw [hr_eq, hp1] at hIn
            cases hb : (crs[r']'hr').isPos <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hIn
            · have hrr : r' = r := by omega
              have hjj : j = 1 := by omega
              subst hrr hjj; rw [← hcO]; rfl
            · have hrr : r' = r := by omega
              have hjj : j = 3 := by omega
              subst hrr hjj; rw [← hcO]; rfl

    dsimp only [portSurf]
    cases hf : allDirArcs.find? (fun e => (e.1 == 4 * r + j) || (e.2.1 == 4 * r + j)) with
    | none =>
        obtain ⟨ew, hew, hmw⟩ := hExistsWit
        have hfalse := List.find?_eq_none.mp hf ew hew
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hfalse
        rcases hmw with h1 | h2
        · exact False.elim (hfalse.1 h1)
        · exact False.elim (hfalse.2 h2)
    | some e₀ =>
        have he₀_mem : e₀ ∈ allDirArcs := List.mem_of_find?_eq_some hf
        have he₀_ok := List.find?_some hf
        simp only [Bool.or_eq_true, beq_iff_eq] at he₀_ok
        exact hMatchSound e₀ he₀_mem he₀_ok

  
  have hCompEmpIff : ∀ (crs : List RawPolyCrossing) (c : ℕ),
      (compCrossingEvents crs c).isEmpty = true ↔ ∀ cr ∈ crs, cr.cU ≠ c ∧ cr.cO ≠ c := by
    intro crs c
    rw [List.isEmpty_iff]
    unfold compCrossingEvents; dsimp only
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [List.mem_mergeSort, List.mem_flatMap, List.mem_range]
    constructor
    · intro hnone cr hcr
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hcr
      constructor
      · intro hcU
        apply hnone ((crs[r].kU : ℝ) + crs[r].sU, r, 0, 2)
        refine ⟨r, hr, ?_⟩
        rw [List.getElem?_eq_getElem hr]; simp [hcU]
      · intro hcO
        apply hnone ((crs[r].kO : ℝ) + crs[r].sO, r,
          if crs[r].isPos then 3 else 1, if crs[r].isPos then 1 else 3)
        refine ⟨r, hr, ?_⟩
        rw [List.getElem?_eq_getElem hr]; simp [hcO]
    · rintro hall ev ⟨r, hr, hmem⟩
      rw [List.getElem?_eq_getElem hr, List.mem_append] at hmem
      obtain ⟨hneU, hneO⟩ := hall (crs[r]'hr) (List.getElem_mem hr)
      rcases hmem with hU | hO
      · simp [hneU] at hU
      · simp [hneO] at hO

  let off₁ : ℕ := if W.isMerge then 2 else 1
  let off₂ : ℕ := if W.isMerge then 1 else 2

  have hCollarEmp₁ : (List.range off₁).filter (fun c => (compCrossingEvents crs₁ c).isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    rw [List.mem_range] at hc
    intro hemp
    have hall := (hCompEmpIff crs₁ c).mp hemp
    have hcra_mem : W.cr_a ∈ crs₁ := W.hr_a ▸ List.getElem_mem W.r_a.isLt
    have hcrc_mem : W.cr_c ∈ crs₁ := W.hr_c ▸ List.getElem_mem W.r_c.isLt
    dsimp only [off₁] at hc
    cases hM : W.isMerge <;> rw [hM] at hc
    · have hc0 : c = 0 := by simpa using hc
      subst hc0
      exact (hall W.cr_a hcra_mem).2 W.hFlankA.1
    · simp only [↓reduceIte] at hc
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · exact (hall W.cr_a hcra_mem).2 W.hFlankA.1
      · have hcO_c : W.cr_c.cO = 1 := by
          have h := W.hFlankC.1; rwa [hM] at h
        exact (hall W.cr_c hcrc_mem).2 hcO_c

  have hCollarEmp₂ : (List.range off₂).filter (fun c => (compCrossingEvents crs₂ c).isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    rw [List.mem_range] at hc
    intro hemp
    have hall := (hCompEmpIff crs₂ c).mp hemp
    have hfcra_mem : fCr W.cr_a ∈ crs₂ := by
      rw [hCrMap]
      exact List.mem_map_of_mem (W.hr_a ▸ List.getElem_mem W.r_a.isLt)
    have hfcrc_mem : fCr W.cr_c ∈ crs₂ := by
      rw [hCrMap]
      exact List.mem_map_of_mem (W.hr_c ▸ List.getElem_mem W.r_c.isLt)
    dsimp only [off₂] at hc
    cases hM : W.isMerge <;> rw [hM] at hc
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc
      have hcO_a : W.cr_a.cO = 0 := W.hFlankA.1
      have hkO_a : W.cr_a.kO = nA + mCD + nB - 3 := by
        have h := W.hFlankA.2.1; rw [hM] at h; exact h
      have hcO_c : W.cr_c.cO = 0 := by
        have h := W.hFlankC.1; rw [hM] at h; exact h
      have hkO_c : W.cr_c.kO = nA - 3 := by
        have h := W.hFlankC.2.1; rw [hM] at h; exact h
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · have hfcrc_cO : (fCr W.cr_c).cO = 0 := by
          dsimp only [fCr, saddleMapCr, saddleMapSlot]
          rw [hM, hcO_c, hkO_c]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [if_pos (by omega : nA - 3 < nA)]
        exact (hall (fCr W.cr_c) hfcrc_mem).2 hfcrc_cO
      · have hfcra_cO : (fCr W.cr_a).cO = 1 := by
          dsimp only [fCr, saddleMapCr, saddleMapSlot]
          rw [hM, hcO_a, hkO_a]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [if_neg (by omega : ¬ (nA + mCD + nB - 3 < nA))]
        exact (hall (fCr W.cr_a) hfcra_mem).2 hfcra_cO
    · have hc0 : c = 0 := by simpa using hc
      subst hc0
      have hfcra_cO : (fCr W.cr_a).cO = 0 := by
        dsimp only [fCr, saddleMapCr, saddleMapSlot]
        rw [hM, W.hFlankA.1]; rfl
      exact (hall (fCr W.cr_a) hfcra_mem).2 hfcra_cO

  have hSlotBgIff : ∀ c k j : ℕ, (fSlot c k).1 = off₂ + j ↔ c = off₁ + j := by
    intro c k j
    dsimp only [fSlot, saddleMapSlot, off₁, off₂]
    cases W.isMerge <;> split_ifs <;> omega

  have hBgEmpEq : ∀ j : ℕ,
      (compCrossingEvents crs₂ (off₂ + j)).isEmpty =
        (compCrossingEvents crs₁ (off₁ + j)).isEmpty := by
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [hCompEmpIff, hCompEmpIff, hCrMap]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h cr hcr
      obtain ⟨hU, hO⟩ := h cr hcr
      exact ⟨fun hc => hU ((hSlotBgIff cr.cU cr.kU j).mpr hc),
             fun hc => hO ((hSlotBgIff cr.cO cr.kO j).mpr hc)⟩
    · intro h cr hcr
      obtain ⟨hU, hO⟩ := h cr hcr
      exact ⟨fun hc => hU ((hSlotBgIff cr.cU cr.kU j).mp hc),
             fun hc => hO ((hSlotBgIff cr.cO cr.kO j).mp hc)⟩

  have hLen₁ : polys₁.length = off₁ + W.bgPolys.length := by
    rcases hPolysForm with ⟨hM, hp₁, _⟩ | ⟨hM, hp₁, _⟩
    · have h := congrArg List.length hp₁; simp [off₁, hM] at h ⊢; omega
    · have h := congrArg List.length hp₁; simp [off₁, hM] at h ⊢; omega

  have hLen₂ : polys₂.length = off₂ + W.bgPolys.length := by
    rcases hPolysForm with ⟨hM, _, hp₂⟩ | ⟨hM, _, hp₂⟩
    · have h := congrArg List.length hp₂; simp [off₂, hM] at h ⊢; omega
    · have h := congrArg List.length hp₂; simp [off₂, hM] at h ⊢; omega

  let freeBg := (List.range W.bgPolys.length).filter
    (fun j => (compCrossingEvents crs₁ (off₁ + j)).isEmpty)

  have hFree₁Eq : free₁ = freeBg.map (fun j => off₁ + j) := by
    dsimp only [free₁, freeBg]
    rw [hLen₁, List.range_add, List.filter_append, hCollarEmp₁, List.nil_append, List.filter_map]
    rfl

  have hFree₂Eq : free₂ = freeBg.map (fun j => off₂ + j) := by
    dsimp only [free₂, freeBg]
    rw [hLen₂, List.range_add, List.filter_append, hCollarEmp₂, List.nil_append, List.filter_map]
    congr 1
    apply List.filter_congr
    intro j _
    exact hBgEmpEq j

  have hFreeLen : free₂.length = free₁.length := by
    rw [hFree₁Eq, hFree₂Eq, List.length_map, List.length_map]

  have hFreeProps : ∀ u < free₁.length,
      free₁.getD u 0 < polys₁.length ∧
      (compCrossingEvents crs₁ (free₁.getD u 0)).isEmpty = true ∧
      polys₂.getD (free₂.getD u 0) [] = polys₁.getD (free₁.getD u 0) [] := by
    intro u hu
    have hu_bg : u < freeBg.length := by rwa [hFree₁Eq, List.length_map] at hu
    have hu₂ : u < free₂.length := hFreeLen.symm ▸ hu
    let j := freeBg[u]'hu_bg
    have hj_mem : j ∈ freeBg := List.getElem_mem hu_bg
    have hj_lt : j < W.bgPolys.length := List.mem_range.mp (List.mem_filter.mp hj_mem).1
    have hj_emp : (compCrossingEvents crs₁ (off₁ + j)).isEmpty = true :=
      (List.mem_filter.mp hj_mem).2
    have hf₁_u : free₁.getD u 0 = off₁ + j := by
      rw [List.getD_eq_getElem free₁ 0 hu]
      simp [hFree₁Eq, j]
    have hf₂_u : free₂.getD u 0 = off₂ + j := by
      rw [List.getD_eq_getElem free₂ 0 hu₂]
      simp [hFree₂Eq, j]
    rw [hf₁_u, hf₂_u]
    refine ⟨by rw [hLen₁]; omega, hj_emp, ?_⟩
    rcases hPolysForm with ⟨hM, hp₁, hp₂⟩ | ⟨hM, hp₁, hp₂⟩
    · have h1 := congrArg (fun L => L.getD (off₁ + j) []) hp₁
      have h2 := congrArg (fun L => L.getD (off₂ + j) []) hp₂
      dsimp only [off₁, off₂] at h1 h2 ⊢
      rw [h1, h2, hM]
      simp only [↓reduceIte]
      rw [List.getD_append_right _ _ [] (1 + j) (by simp),
          List.getD_append_right _ _ [] (2 + j) (by simp)]
      simp only [List.length_cons, List.length_nil]
      congr 1 <;> omega
    · have h1 := congrArg (fun L => L.getD (off₁ + j) []) hp₁
      have h2 := congrArg (fun L => L.getD (off₂ + j) []) hp₂
      dsimp only [off₁, off₂] at h1 h2 ⊢
      rw [h1, h2, hM]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_append_right _ _ [] (2 + j) (by simp),
          List.getD_append_right _ _ [] (1 + j) (by simp)]
      simp only [List.length_cons, List.length_nil]
      congr 1 <;> omega

  have hNumFree : L_sad.numFree = L₂.numFree := by
    have hSadNf : L_sad.numFree = L₁.numFree := by
      dsimp only [L_sad, applyMorseSaddle]
      split_ifs <;> rfl
    rw [hSadNf]
    exact hFreeLen.symm

  obtain ⟨hPortLen₁, hPortGet₁⟩ := hPortParity polys₁ scs₁ q₁
  obtain ⟨hPortLen₂, hPortGet₂⟩ := hPortParity polys₂ scs₂ q₂

  let pA := 4 * W.r_a.val + 1
  let pB := 4 * W.r_c.val + 1

  have hpA_surf : L₁.portSurfComp.getD pA 0 = scs₁.getD 0 0 := by
    have h := hPortGet₁ W.r_a.val W.r_a.isLt 1 (by decide)
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at h
    rw [W.hr_a, W.hFlankA.1] at h
    exact h

  have hpB_surf : L₁.portSurfComp.getD pB 0 = scs₁.getD (if W.isMerge then 1 else 0) 0 := by
    have h := hPortGet₁ W.r_c.val W.r_c.isLt 1 (by decide)
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at h
    rw [W.hr_c, W.hFlankC.1] at h
    exact h

  have hMergeEnds : ∀ α₁ α₂ : ℕ,
      mergeSurfIdx α₁ α₂ α₁ = min α₁ α₂ ∧ mergeSurfIdx α₁ α₂ α₂ = min α₁ α₂ := by
    intro α₁ α₂
    unfold mergeSurfIdx
    rcases le_or_gt α₁ α₂ with hle | hgt
    · by_cases heq : α₁ = α₂
      · subst heq; simp
      · simp [min_eq_left hle, max_eq_right hle, heq]
        omega
    · have hne : α₂ ≠ α₁ := ne_of_lt hgt
      simp [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hne]
      omega

  have hSurfPhi : ∃ φ : ℕ → ℕ,
      L_sad.numSecondComps = L₂.numSecondComps ∧
      L_sad.portSurfComp = L₁.portSurfComp.map φ ∧
      L_sad.freeSurfComp = L₁.freeSurfComp.map φ ∧
      ∀ c < polys₁.length, ∀ k : ℕ, scs₂.getD (fSlot c k).1 0 = φ (scs₁.getD c 0) := by
    rcases W.htop with ⟨hM, α₁, α₂, bgScs, hp₁, _, hscs₁, hbr⟩ | ⟨hM, α, bgScs, hp₁, _, hscs₁, hq, hscs₂⟩
    · by_cases hα : α₁ = α₂
      · rw [if_pos hα] at hbr
        rcases hbr with ⟨hq, hscs₂⟩
        subst hα
        have hpA' : L₁.portSurfComp.getD pA 0 = α₁ := by
          rw [hpA_surf]; simpa using congrArg (fun s => s.getD 0 0) hscs₁
        have hpB' : L₁.portSurfComp.getD pB 0 = α₁ := by
          rw [hpB_surf, hM]; simpa using congrArg (fun s => s.getD 1 0) hscs₁
        have hbeq : (L₁.portSurfComp.getD pA 0 == L₁.portSurfComp.getD pB 0) = true := by
          rw [hpA', hpB']; exact beq_self_eq_true _
        refine ⟨id, ?_, ?_, ?_, ?_⟩
        · dsimp only [L_sad, applyMorseSaddle]; rw [if_pos hbeq]; exact hq.symm
        · dsimp only [L_sad, applyMorseSaddle]; rw [if_pos hbeq, List.map_id]
        · dsimp only [L_sad, applyMorseSaddle]; rw [if_pos hbeq, List.map_id]
        · intro c hc k
          dsimp only [fSlot, saddleMapSlot, id_eq]; rw [hM]; simp only [↓reduceIte]
          by_cases hc0 : c = 0
          · subst hc0; simp only [↓reduceIte]
            have s1 := congrArg (fun s => s.getD 0 0) hscs₁
            have s2 := congrArg (fun s => s.getD 0 0) hscs₂
            simpa using s2.trans s1.symm
          · by_cases hc1 : c = 1
            · subst hc1
              have hnot : ¬ (1 = 0) := by decide
              simp only [hnot, ↓reduceIte]
              have s1 := congrArg (fun s => s.getD 1 0) hscs₁
              have s2 := congrArg (fun s => s.getD 0 0) hscs₂
              simpa using s2.trans s1.symm
            · simp only [hc0, hc1, ↓reduceIte]
              have s1 := congrArg (fun s => s.getD c 0) hscs₁
              have s2 := congrArg (fun s => s.getD (c - 1) 0) hscs₂
              rw [s1, s2,
                  List.getD_append_right _ _ 0 (c - 1) (by simp; omega),
                  List.getD_append_right _ _ 0 c (by simp; omega)]
              have hidx : c - 1 - ([α₁] : List ℕ).length = c - ([α₁, α₁] : List ℕ).length := by
                simp; omega
              rw [hidx]
      · rw [if_neg hα] at hbr
        rcases hbr with ⟨hq, hscs₂⟩
        have hbg_len : bgScs.length = W.bgPolys.length := by
          have hl := hSurf₁.1
          have hl1 := congrArg List.length hscs₁
          have hl2 := congrArg List.length hp₁
          simp only [List.length_append, List.length_cons, List.length_nil] at hl1 hl2
          omega
        have hpA' : L₁.portSurfComp.getD pA 0 = α₁ := by
          rw [hpA_surf]; simpa using congrArg (fun s => s.getD 0 0) hscs₁
        have hpB' : L₁.portSurfComp.getD pB 0 = α₂ := by
          rw [hpB_surf, hM]; simpa using congrArg (fun s => s.getD 1 0) hscs₁
        have hbeq : (L₁.portSurfComp.getD pA 0 == L₁.portSurfComp.getD pB 0) = false := by
          rw [hpA', hpB']; exact beq_eq_false_iff_ne.mpr hα
        refine ⟨mergeSurfIdx α₁ α₂, ?_, ?_, ?_, ?_⟩
        · dsimp only [L_sad, applyMorseSaddle]
          rw [if_neg (by rw [hbeq]; decide)]
          exact hq.symm
        · dsimp only [L_sad, applyMorseSaddle]
          rw [if_neg (by rw [hbeq]; decide), hpA', hpB']
        · dsimp only [L_sad, applyMorseSaddle]
          rw [if_neg (by rw [hbeq]; decide), hpA', hpB']
        · intro c hc k
          have hlen_p₁ : polys₁.length = 2 + W.bgPolys.length := by
            have h := congrArg List.length hp₁; simp at h; omega
          dsimp only [fSlot, saddleMapSlot]; rw [hM]; simp only [↓reduceIte]
          by_cases hc0 : c = 0
          · subst hc0; simp only [↓reduceIte]
            have s1 := congrArg (fun s => s.getD 0 0) hscs₁
            have s2 := congrArg (fun s => s.getD 0 0) hscs₂
            rw [s1, s2]; rfl
          · by_cases hc1 : c = 1
            · subst hc1
              have hnot : ¬ (1 = 0) := by decide
              simp only [hnot, ↓reduceIte]
              have s1 := congrArg (fun s => s.getD 1 0) hscs₁
              have s2 := congrArg (fun s => s.getD 0 0) hscs₂
              rw [s1, s2]
              simp only [List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
              exact ((hMergeEnds α₁ α₂).1).trans ((hMergeEnds α₁ α₂).2).symm
            · simp only [hc0, hc1, ↓reduceIte]
              have hj_lt : c - 2 < bgScs.length := by omega
              have s1 := congrArg (fun s => s.getD c 0) hscs₁
              have s2 := congrArg (fun s => s.getD (c - 1) 0) hscs₂
              rw [s1, s2,
                  List.getD_append_right _ _ 0 (c - 1) (by simp; omega),
                  List.getD_append_right _ _ 0 c (by simp; omega)]
              simp only [List.length_cons, List.length_nil]
              have hidx : c - 1 - 1 = c - 2 := by omega
              rw [hidx, List.getD_eq_getElem _ 0 (by rw [List.length_map]; exact hj_lt),
                  List.getElem_map, List.getD_eq_getElem bgScs 0 hj_lt]
    · have hpA' : L₁.portSurfComp.getD pA 0 = α := by
        rw [hpA_surf]; simpa using congrArg (fun s => s.getD 0 0) hscs₁
      have hpB' : L₁.portSurfComp.getD pB 0 = α := by
        rw [hpB_surf, hM]; simpa using congrArg (fun s => s.getD 0 0) hscs₁
      have hbeq : (L₁.portSurfComp.getD pA 0 == L₁.portSurfComp.getD pB 0) = true := by
        rw [hpA', hpB']; exact beq_self_eq_true _
      refine ⟨id, ?_, ?_, ?_, ?_⟩
      · dsimp only [L_sad, applyMorseSaddle]; rw [if_pos hbeq]; exact hq.symm
      · dsimp only [L_sad, applyMorseSaddle]; rw [if_pos hbeq, List.map_id]
      · dsimp only [L_sad, applyMorseSaddle]; rw [if_pos hbeq, List.map_id]
      · intro c hc k
        dsimp only [fSlot, saddleMapSlot, id_eq]; rw [hM]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hc0 : c = 0
        · subst hc0
          simp only [↓reduceIte]
          have s1 : scs₁.getD 0 0 = α := by simpa using congrArg (fun s => s.getD 0 0) hscs₁
          have s20 : scs₂.getD 0 0 = α := by simpa using congrArg (fun s => s.getD 0 0) hscs₂
          have s21 : scs₂.getD 1 0 = α := by simpa using congrArg (fun s => s.getD 1 0) hscs₂
          rw [s1]
          split_ifs
          · exact s20
          · exact s21
        · simp only [hc0, ↓reduceIte]
          have s1 := congrArg (fun s => s.getD c 0) hscs₁
          have s2 := congrArg (fun s => s.getD (c + 1) 0) hscs₂
          rw [s1, s2,
              List.getD_append_right _ _ 0 (c + 1) (by simp; omega),
              List.getD_append_right _ _ 0 c (by simp; omega)]
          have hidx : c + 1 - ([α, α] : List ℕ).length = c - ([α] : List ℕ).length := by
            simp
          rw [hidx]

  obtain ⟨φ, hNumSec, hSadPortMap, hSadFreeMap, hScsCov⟩ := hSurfPhi

  have hCrLenEq : crs₂.length = crs₁.length := by rw [hCrMap, List.length_map]

  have hPortSurf : L_sad.portSurfComp = L₂.portSurfComp := by
    rw [hSadPortMap]
    change L₁.portSurfComp.length = 4 * crs₁.length at hPortLen₁
    change L₂.portSurfComp.length = 4 * crs₂.length at hPortLen₂
    apply List.ext_getElem (by rw [List.length_map, hPortLen₁, hPortLen₂, hCrLenEq])
    intro p hp₁ hp₂
    rw [List.length_map, hPortLen₁] at hp₁
    rw [List.getElem_map]
    let r := p / 4
    let j := p % 4
    have hr₁ : r < crs₁.length := by dsimp [r]; omega
    have hr₂ : r < crs₂.length := hCrLenEq ▸ hr₁
    have hj : j < 4 := Nat.mod_lt p (by decide)
    have hp_eq : 4 * r + j = p := by dsimp [r, j]; omega
    rw [← List.getD_eq_getElem L₁.portSurfComp 0 (by rw [hPortLen₁]; exact hp₁),
        ← List.getD_eq_getElem L₂.portSurfComp 0 hp₂,
        ← hp_eq, hPortGet₁ r hr₁ j hj, hPortGet₂ r hr₂ j hj]
    have hcr₂_r : crs₂[r]'hr₂ = fCr (crs₁[r]'hr₁) := by
      have h1 : crs₂.getD r (crs₁[r]'hr₁) = crs₂[r]'hr₂ := List.getD_eq_getElem _ _ hr₂
      have h2 : (crs₁.map fCr).getD r (crs₁[r]'hr₁) = fCr (crs₁[r]'hr₁) := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hr₁), List.getElem_map]
      rw [← h1, hCrMap, h2]
    obtain ⟨hcU_lt, _, hcO_lt, _, _⟩ := (hRawMem polys₁ (crs₁[r]'hr₁)).mp (List.getElem_mem hr₁)
    rw [hcr₂_r]
    dsimp only [fCr, saddleMapCr]
    split_ifs
    · exact (hScsCov _ hcU_lt _).symm
    · exact (hScsCov _ hcO_lt _).symm

  have hFreeSurf : L_sad.freeSurfComp = L₂.freeSurfComp := by
    rw [hSadFreeMap]
    have hL₁_fsc : L₁.freeSurfComp = free₁.map (fun c => scs₁.getD c 0) := rfl
    have hL₂_fsc : L₂.freeSurfComp = free₂.map (fun c => scs₂.getD c 0) := rfl
    rw [hL₁_fsc, hL₂_fsc, hFree₁Eq, hFree₂Eq, List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro j hj
    dsimp only [Function.comp]
    have hj_lt : j < W.bgPolys.length := List.mem_range.mp (List.mem_filter.mp hj).1
    have hc_lt : off₁ + j < polys₁.length := by rw [hLen₁]; omega
    have hslot_eq : (fSlot (off₁ + j) 0).1 = off₂ + j := (hSlotBgIff (off₁ + j) 0 j).mpr rfl
    rw [← hslot_eq]
    exact (hScsCov (off₁ + j) hc_lt 0).symm

  exact ⟨hCrMap, hFreeLen, hFreeProps, hNumFree, hNumSec, hPortSurf, hFreeSurf⟩


theorem saddle_dir_arcs_and_crossings_eq (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ)
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hReg₂ : IsRegularPolygonalLink polys₂)
    (hSurf₁ : IsValidSurfLabeling polys₁ scs₁ q₁)
    (hSurf₂ : IsValidSurfLabeling polys₂ scs₂ q₂)
    (W : TwoChordSaddleWitness polys₁ scs₁ q₁ polys₂ scs₂ q₂)
    (hCrMap : rawPolyCrossings polys₂ =
      (rawPolyCrossings polys₁).map (saddleMapCr W.isMerge W.extA.length W.chCD.length W.chAD.length)) :
    (applyMorseSaddle (extractCheckerboardLink polys₁ scs₁ q₁)
      (4 * W.r_a.val + 1) (4 * W.r_c.val + 1)).crossings =
    (extractCheckerboardLink polys₂ scs₂ q₂).crossings :=
by
  
  let evPortPair : ℝ × ℕ × ℕ × ℕ → ℕ × ℕ :=
    fun ev => (4 * ev.2.1 + ev.2.2.1, 4 * ev.2.1 + ev.2.2.2)
  let cycArcPairs : List (ℕ × ℕ) → List (ℕ × ℕ) :=
    fun ps =>
      if ps.isEmpty then []
      else
        (List.range ps.length).map (fun idx =>
          ((ps.getD idx (0, 0)).2, (ps.getD ((idx + 1) % ps.length) (0, 0)).1))
  let polyDirPairs : ℕ → List RawPolyCrossing → List (ℕ × ℕ) :=
    fun M crs =>
      (List.range M).flatMap (fun c =>
        cycArcPairs ((compCrossingEvents crs c).map evPortPair))
  let portArcFromPairs : List (ℕ × ℕ) → ℕ → ℕ :=
    fun dirPairs p =>
      match (List.range dirPairs.length).find? (fun k =>
        let e := dirPairs.getD k (0, 0)
        (e.1 == p) || (e.2 == p)) with
      | some k => k + 1
      | none => 0
  let crossingsFromPairs : List Bool → List (ℕ × ℕ) → PlanarDiagram :=
    fun posFlags dirPairs =>
      (List.range posFlags.length).map (fun r =>
        (portArcFromPairs dirPairs (4 * r),
         portArcFromPairs dirPairs (4 * r + 1),
         portArcFromPairs dirPairs (4 * r + 2),
         portArcFromPairs dirPairs (4 * r + 3),
         posFlags.getD r true))

  
  have getD_append : ∀ {α : Type} (xs ys : List α) (k : ℕ) (d : α),
      (xs ++ ys).getD k d = if k < xs.length then xs.getD k d else ys.getD (k - xs.length) d := by
    intro α xs ys k d
    simp only [List.getD]
    by_cases hk : k < xs.length
    · rw [if_pos hk, List.getElem?_append_left hk]
    · rw [if_neg hk, List.getElem?_append_right (Nat.le_of_not_lt hk)]

  have find_congr : ∀ {α : Type} (l : List α) (f g : α → Bool),
      (∀ x ∈ l, f x = g x) → l.find? f = l.find? g := by
    intro α l f g hfg
    induction l with
    | nil => rfl
    | cons hd tl ih =>
        simp only [List.find?_cons, hfg hd (by simp)]
        cases g hd <;> simp [ih (fun x hx => hfg x (by simp [hx]))]

  have find_unique_range : ∀ (m k₀ : ℕ) (P : ℕ → Bool),
      k₀ < m → (∀ k < m, P k = true ↔ k = k₀) → (List.range m).find? P = some k₀ := by
    intro m k₀ P hk₀ hP
    induction m with
    | zero => omega
    | succ m ih =>
        rw [List.range_succ, List.find?_append]
        by_cases hlt : k₀ < m
        · rw [ih hlt (fun k hk => hP k (by omega))]
          rfl
        · have hkeq : k₀ = m := by omega
          subst hkeq
          have hnone : (List.range k₀).find? P = none := by
            rw [List.find?_eq_none]
            intro k hk
            rw [List.mem_range] at hk
            intro hPk
            have := (hP k (by omega)).mp hPk
            omega
          have hPk₀ : P k₀ = true := (hP k₀ (by omega)).mpr rfl
          simp [hnone, hPk₀]

  
  
  
  have extract_crossings_eq : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      (extractCheckerboardLink polys scs q).crossings =
        crossingsFromPairs
          ((rawPolyCrossings polys).map RawPolyCrossing.isPos)
          (polyDirPairs polys.length (rawPolyCrossings polys)) := by
    intro polys scs q
    unfold extractCheckerboardLink
    dsimp only [crossingsFromPairs, portArcFromPairs, polyDirPairs, cycArcPairs]
    set crs := rawPolyCrossings polys
    let allDirArcs : List (ℕ × ℕ × ℕ) := (List.range polys.length).flatMap (fun c =>
      let evs := compCrossingEvents crs c
      if evs.isEmpty then []
      else
        (List.range evs.length).map (fun idx =>
          let evOut := evs.getD idx (0, 0, 0, 0)
          let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
          (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)))
    let pairs := (List.range polys.length).flatMap (fun c =>
      let ps := (compCrossingEvents crs c).map evPortPair
      if ps.isEmpty then []
      else
        (List.range ps.length).map (fun idx =>
          ((ps.getD idx (0, 0)).2, (ps.getD ((idx + 1) % ps.length) (0, 0)).1)))
    have hMapDA : allDirArcs.map (fun e => (e.1, e.2.1)) = pairs := by
      dsimp only [allDirArcs, pairs]
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro c _
      set evs := compCrossingEvents crs c
      cases hEmp : evs with
      | nil => simp
      | cons hd tl =>
          have hne_ev : (hd :: tl).isEmpty = false := rfl
          have hne_map : ((hd :: tl).map evPortPair).isEmpty = false := rfl
          rw [hne_ev, hne_map, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
          rw [List.length_map, List.map_map]
          apply List.map_congr_left
          intro idx hidx
          rw [List.mem_range] at hidx
          have hmod : (idx + 1) % (hd :: tl).length < (hd :: tl).length :=
            Nat.mod_lt _ (by simp)
          dsimp only [Function.comp]
          have h1 : ((hd :: tl).map evPortPair).getD idx (0, 0) =
              evPortPair ((hd :: tl)[idx]'hidx) := by
            have hidx' : idx < ((hd :: tl).map evPortPair).length := by
              rw [List.length_map]; exact hidx
            rw [List.getD_eq_getElem _ _ hidx', List.getElem_map]
          have h2 : ((hd :: tl).map evPortPair).getD ((idx + 1) % (hd :: tl).length) (0, 0) =
              evPortPair ((hd :: tl)[(idx + 1) % (hd :: tl).length]'hmod) := by
            have hmod' : (idx + 1) % (hd :: tl).length < ((hd :: tl).map evPortPair).length := by
              rw [List.length_map]; exact hmod
            rw [List.getD_eq_getElem _ _ hmod', List.getElem_map]
          rw [List.getD_eq_getElem (hd :: tl) (0, 0, 0, 0) hidx,
              List.getD_eq_getElem (hd :: tl) (0, 0, 0, 0) hmod,
              h1, h2]
    have hLenDA : allDirArcs.length = pairs.length := by
      rw [← hMapDA, List.length_map]
    have hPortEq : ∀ p : ℕ,
        (match (List.range allDirArcs.length).find? (fun k =>
          let e := allDirArcs.getD k (0, 0, 0)
          (e.1 == p) || (e.2.1 == p)) with
         | some k => k + 1 | none => 0) =
        (match (List.range pairs.length).find? (fun k =>
          let e := pairs.getD k (0, 0)
          (e.1 == p) || (e.2 == p)) with
         | some k => k + 1 | none => 0) := by
      intro p
      have hfc : (List.range allDirArcs.length).find? (fun k =>
            let e := allDirArcs.getD k (0, 0, 0)
            (e.1 == p) || (e.2.1 == p)) =
          (List.range pairs.length).find? (fun k =>
            let e := pairs.getD k (0, 0)
            (e.1 == p) || (e.2 == p)) := by
        rw [hLenDA]
        apply find_congr
        intro k hk
        rw [List.mem_range] at hk
        have hkA : k < allDirArcs.length := by omega
        have hkM : k < (allDirArcs.map (fun e => (e.1, e.2.1))).length := by simp [hkA]
        have hp_k : pairs.getD k (0, 0) = ((allDirArcs[k]'hkA).1, (allDirArcs[k]'hkA).2.1) := by
          rw [← hMapDA, List.getD_eq_getElem _ _ hkM, List.getElem_map]
        rw [List.getD_eq_getElem allDirArcs (0, 0, 0) hkA, hp_k]
      rw [hfc]
    apply List.ext_getElem (by simp)
    intro r hr₁ hr₂
    simp only [List.length_map, List.length_range] at hr₁
    simp only [List.getElem_map, List.getElem_range]
    change (match (List.range allDirArcs.length).find? _ with | some k => k + 1 | none => 0,
            match (List.range allDirArcs.length).find? _ with | some k => k + 1 | none => 0,
            match (List.range allDirArcs.length).find? _ with | some k => k + 1 | none => 0,
            match (List.range allDirArcs.length).find? _ with | some k => k + 1 | none => 0,
            match crs[r]? with | some cr => cr.isPos | none => true) =
           (match (List.range pairs.length).find? _ with | some k => k + 1 | none => 0,
            match (List.range pairs.length).find? _ with | some k => k + 1 | none => 0,
            match (List.range pairs.length).find? _ with | some k => k + 1 | none => 0,
            match (List.range pairs.length).find? _ with | some k => k + 1 | none => 0,
            (crs.map RawPolyCrossing.isPos).getD r true)
    rw [hPortEq (4 * r), hPortEq (4 * r + 1), hPortEq (4 * r + 2), hPortEq (4 * r + 3)]
    have hrM : r < (crs.map RawPolyCrossing.isPos).length := by simp [hr₁]
    rw [List.getElem?_eq_getElem hr₁, List.getD_eq_getElem _ _ hrM, List.getElem_map]

  have morse_crossings_eq : ∀ (L : CheckerboardLink) (pA pB : ℕ),
      (applyMorseSaddle L pA pB).crossings =
        setDiagramPort
          (setDiagramPort L.crossings (sigmaArcFlat L.crossings pA)
            ((diagramAllArcsFlat L.crossings).getD pB 0))
          (sigmaArcFlat L.crossings pB)
          ((diagramAllArcsFlat L.crossings).getD pA 0) := by
    intro L pA pB
    unfold applyMorseSaddle
    dsimp only
    split_ifs <;> rfl

  
  
  
  have cons_append_mid_perm : ∀ {α : Type} (y : α) (u v : List α),
      (y :: (u ++ v)).Perm (u ++ y :: v) := by
    intro α y u v
    induction u with
    | nil => exact List.Perm.refl _
    | cons a ut ih =>
        exact (List.Perm.swap a y (ut ++ v)).trans (List.Perm.cons a ih)

  have flatMap_pair_perm : ∀ {α β : Type} (l : List α) (f g : α → β),
      (l.flatMap (fun x => [f x, g x])).Perm (l.map f ++ l.map g) := by
    intro α β l f g
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
        exact (List.Perm.cons (f a) (List.Perm.cons (g a) ih)).trans
          (List.Perm.cons (f a) (cons_append_mid_perm (g a) (t.map f) (t.map g)))

  have range_succ_cons_map : ∀ k : ℕ,
      List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        conv_lhs => rw [List.range_succ, ih]
        rw [List.cons_append]
        congr 1
        rw [List.range_succ, List.map_append, List.map_singleton]

  have cycArcPairs_flat_perm : ∀ (ps : List (ℕ × ℕ)),
      ((cycArcPairs ps).flatMap (fun e => [e.1, e.2])).Perm
        (ps.flatMap (fun p => [p.2, p.1])) := by
    intro ps
    dsimp only [cycArcPairs]
    cases ps with
    | nil => simp
    | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.flatMap_map]
        set ps' := hd :: tl
        set m := ps'.length
        have hm : 1 ≤ m := by simp [m, ps']
        have h1 := flatMap_pair_perm (List.range m)
          (fun idx => (ps'.getD idx (0, 0)).2)
          (fun idx => (ps'.getD ((idx + 1) % m) (0, 0)).1)
        have hRangeMap : (List.range m).map (fun idx => ps'.getD idx (0, 0)) = ps' := by
          apply List.ext_getElem (by simp [m])
          intro i hi₁ hi₂
          simp only [List.length_map, List.length_range] at hi₁
          simp only [List.getElem_map, List.getElem_range]
          exact List.getD_eq_getElem ps' (0, 0) hi₂
        have hf : (List.range m).map (fun idx => (ps'.getD idx (0, 0)).2) = ps'.map Prod.snd := by
          conv_rhs => rw [← hRangeMap, List.map_map]
          rfl
        have hModPerm : ((List.range m).map (fun idx => (idx + 1) % m)).Perm (List.range m) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq, List.range_succ, List.map_append]
          have hInit : (List.range (m - 1)).map (fun idx => (idx + 1) % (m - 1 + 1)) =
              (List.range (m - 1)).map (· + 1) := by
            apply List.map_congr_left
            intro idx hidx
            rw [List.mem_range] at hidx
            exact Nat.mod_eq_of_lt (by omega)
          rw [hInit]
          simp only [List.map_singleton, Nat.mod_self]
          conv_rhs => rw [hm_eq, range_succ_cons_map (m - 1)]
          exact List.perm_append_singleton 0 ((List.range (m - 1)).map (· + 1))
        have hg : ((List.range m).map (fun idx => (ps'.getD ((idx + 1) % m) (0, 0)).1)).Perm
            (ps'.map Prod.fst) := by
          have hgm := hModPerm.map (fun idx => (ps'.getD idx (0, 0)).1)
          rw [List.map_map] at hgm
          have hgf : (List.range m).map (fun idx => (ps'.getD idx (0, 0)).1) =
              ps'.map Prod.fst := by
            conv_rhs => rw [← hRangeMap, List.map_map]
            rfl
          rw [hgf] at hgm
          exact hgm
        have h12 : ((List.range m).map (fun idx => (ps'.getD idx (0, 0)).2) ++
            (List.range m).map (fun idx => (ps'.getD ((idx + 1) % m) (0, 0)).1)).Perm
            (ps'.map Prod.snd ++ ps'.map Prod.fst) := by
          rw [hf]
          exact hg.append_left (ps'.map Prod.snd)
        exact h1.trans (h12.trans (flatMap_pair_perm ps' Prod.snd Prod.fst).symm)

  have flatMap_flatMap : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ),
      (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
    intro α β γ l f g
    induction l with
    | nil => rfl
    | cons hd tl ih => simp [List.flatMap_append, ih]

  have perm_flatMap_of_perm : ∀ {α β : Type} {l₁ l₂ : List α} (f : α → List β),
      l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
    intro α β l₁ l₂ f hp
    induction hp with
    | nil => simp
    | cons x _ ih =>
        simp only [List.flatMap_cons]
        exact ih.append_left (f x)
    | swap x y l =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.perm_append_comm.append_right (l.flatMap f)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

  have flatMap_perm_congr : ∀ {α β : Type} (l : List α) (f g : α → List β),
      (∀ x ∈ l, (f x).Perm (g x)) → (l.flatMap f).Perm (l.flatMap g) := by
    intro α β l f g hfg
    induction l with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.flatMap_cons]
        exact (hfg hd (by simp)).append (ih (fun x hx => hfg x (by simp [hx])))

  have flatMap_append_perm : ∀ {α β : Type} (ys : List α) (f₁ f₂ : α → List β),
      (ys.flatMap (fun y => f₁ y ++ f₂ y)).Perm (ys.flatMap f₁ ++ ys.flatMap f₂) := by
    intro α β ys f₁ f₂
    induction ys with
    | nil => simp
    | cons b yt ih =>
        simp only [List.flatMap_cons]
        have hstep : ((f₁ b ++ f₂ b) ++ (yt.flatMap f₁ ++ yt.flatMap f₂)).Perm
            ((f₁ b ++ yt.flatMap f₁) ++ (f₂ b ++ yt.flatMap f₂)) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left (f₁ b) ?_
          rw [← List.append_assoc (f₂ b), ← List.append_assoc (yt.flatMap f₁)]
          exact List.perm_append_comm.append_right (yt.flatMap f₂)
        exact (ih.append_left (f₁ b ++ f₂ b)).trans hstep

  have flatMap_comm_perm : ∀ {α β γ : Type} (xs : List α) (ys : List β) (H : α → β → List γ),
      (xs.flatMap (fun x => ys.flatMap (fun y => H x y))).Perm
        (ys.flatMap (fun y => xs.flatMap (fun x => H x y))) := by
    intro α β γ xs ys H
    induction xs with
    | nil =>
        have hnil : ys.flatMap (fun _ => ([] : List γ)) = [] := by
          induction ys with
          | nil => rfl
          | cons _ _ ihy => simp [ihy]
        simp [hnil]
    | cons a xt ih =>
        simp only [List.flatMap_cons]
        exact (ih.append_left (ys.flatMap (fun y => H a y))).trans
          (flatMap_append_perm ys (fun y => H a y) (fun y => xt.flatMap (fun x => H x y))).symm

  have range_flatMap_ite : ∀ (M c₀ : ℕ) (v : List ℕ),
      c₀ < M → (List.range M).flatMap (fun c => if c₀ == c then v else []) = v := by
    intro M c₀ v hc₀
    induction M with
    | zero => omega
    | succ M ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        by_cases hlt : c₀ < M
        · have hne : (c₀ == M) = false := beq_false_of_ne (by omega)
          rw [ih hlt, hne, if_neg Bool.false_ne_true, List.append_nil]
        · have heq : c₀ = M := by omega
          subst heq
          have hzero : (List.range c₀).flatMap (fun c => if c₀ == c then v else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro c hc
            rw [List.mem_range] at hc
            have hne : (c₀ == c) = false := beq_false_of_ne (by omega)
            rw [hne, if_neg Bool.false_ne_true]
          rw [hzero, beq_self_eq_true, if_pos rfl, List.nil_append]

  have range_four_flatMap : ∀ n : ℕ,
      (List.range n).flatMap (fun r => [4 * r, 4 * r + 1, 4 * r + 2, 4 * r + 3]) =
        List.range (4 * n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.range_succ, List.flatMap_append, ih]
        have h4 : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by omega
        rw [h4, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
        simp [List.append_assoc]

  have poly_dir_pairs_port_perm : ∀ (M : ℕ) (crs : List RawPolyCrossing),
      (∀ cr ∈ crs, cr.cU < M ∧ cr.cO < M) →
      ((polyDirPairs M crs).flatMap (fun e => [e.1, e.2])).Perm (List.range (4 * crs.length)) := by
    intro M crs hCompLt
    dsimp only [polyDirPairs]
    rw [flatMap_flatMap]
    let rawEvAt (c r : ℕ) : List (ℝ × ℕ × ℕ × ℕ) :=
      match crs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else [])
    have hStep1 : ((List.range M).flatMap (fun c =>
          (cycArcPairs ((compCrossingEvents crs c).map evPortPair)).flatMap
            (fun e => [e.1, e.2]))).Perm
        ((List.range M).flatMap (fun c =>
          (List.range crs.length).flatMap (fun r =>
            (rawEvAt c r).flatMap (fun ev => [(evPortPair ev).2, (evPortPair ev).1])))) := by
      apply flatMap_perm_congr
      intro c _
      have hc1 := cycArcPairs_flat_perm ((compCrossingEvents crs c).map evPortPair)
      rw [List.flatMap_map] at hc1
      have hc2 : ((compCrossingEvents crs c).flatMap
            (fun ev => [(evPortPair ev).2, (evPortPair ev).1])).Perm
          (((List.range crs.length).flatMap (rawEvAt c)).flatMap
            (fun ev => [(evPortPair ev).2, (evPortPair ev).1])) :=
        perm_flatMap_of_perm _ (List.mergeSort_perm _ polyEventLe)
      rw [flatMap_flatMap] at hc2
      exact hc1.trans hc2
    have hStep2 := flatMap_comm_perm (List.range M) (List.range crs.length)
      (fun c r => (rawEvAt c r).flatMap (fun ev => [(evPortPair ev).2, (evPortPair ev).1]))
    have hStep3 : ((List.range crs.length).flatMap (fun r =>
          (List.range M).flatMap (fun c =>
            (rawEvAt c r).flatMap (fun ev => [(evPortPair ev).2, (evPortPair ev).1])))).Perm
        ((List.range crs.length).flatMap (fun r =>
          [4 * r, 4 * r + 1, 4 * r + 2, 4 * r + 3])) := by
      apply flatMap_perm_congr
      intro r hr
      rw [List.mem_range] at hr
      let cr := crs[r]'hr
      obtain ⟨hcU, hcO⟩ := hCompLt cr (List.getElem_mem hr)
      have hRawEq : ∀ c : ℕ,
          (rawEvAt c r).flatMap (fun ev => [(evPortPair ev).2, (evPortPair ev).1]) =
            (if cr.cU == c then [4 * r + 2, 4 * r] else []) ++
            (if cr.cO == c then
              (if cr.isPos then [4 * r + 1, 4 * r + 3] else [4 * r + 3, 4 * r + 1])
             else []) := by
        intro c
        dsimp only [rawEvAt, evPortPair]
        rw [List.getElem?_eq_getElem hr]
        dsimp only
        rw [List.flatMap_append]
        congr 1
        · split_ifs <;> simp
        · split_ifs <;> simp
      simp only [hRawEq]
      have hSplit := flatMap_append_perm (List.range M)
        (fun c => if cr.cU == c then [4 * r + 2, 4 * r] else [])
        (fun c => if cr.cO == c then
          (if cr.isPos then [4 * r + 1, 4 * r + 3] else [4 * r + 3, 4 * r + 1]) else [])
      rw [range_flatMap_ite M cr.cU _ hcU, range_flatMap_ite M cr.cO _ hcO] at hSplit
      refine hSplit.trans ?_
      cases cr.isPos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change [4 * r + 2, 4 * r, 4 * r + 3, 4 * r + 1].Perm
          [4 * r, 4 * r + 1, 4 * r + 2, 4 * r + 3]
        exact (List.Perm.swap (4 * r) (4 * r + 2) _).trans
          (List.Perm.cons (4 * r)
            ((List.Perm.cons (4 * r + 2) (List.Perm.swap (4 * r + 1) (4 * r + 3) [])).trans
              (List.Perm.swap (4 * r + 1) (4 * r + 2) [4 * r + 3])))
      · simp only [↓reduceIte]
        change [4 * r + 2, 4 * r, 4 * r + 1, 4 * r + 3].Perm
          [4 * r, 4 * r + 1, 4 * r + 2, 4 * r + 3]
        exact (List.Perm.swap (4 * r) (4 * r + 2) _).trans
          (List.Perm.cons (4 * r) (List.Perm.swap (4 * r + 1) (4 * r + 2) [4 * r + 3]))
    rw [range_four_flatMap crs.length] at hStep3
    exact hStep1.trans (hStep2.trans hStep3)

  
  
  
  have cycArcPairs_len_getD : ∀ (ps : List (ℕ × ℕ)), 1 ≤ ps.length →
      (cycArcPairs ps).length = ps.length ∧
      ∀ idx < ps.length,
        (cycArcPairs ps).getD idx (0, 0) =
          ((ps.getD idx (0, 0)).2, (ps.getD ((idx + 1) % ps.length) (0, 0)).1) := by
    intro ps hps
    dsimp only [cycArcPairs]
    cases ps with
    | nil => simp at hps
    | cons hd tl =>
        have hne : (hd :: tl).isEmpty = false := rfl
        rw [if_neg (by rw [hne]; exact Bool.false_ne_true)]
        refine ⟨by simp, ?_⟩
        intro idx hidx
        have hidxM : idx < ((List.range (hd :: tl).length).map (fun i =>
            (((hd :: tl).getD i (0, 0)).2,
             ((hd :: tl).getD ((i + 1) % (hd :: tl).length) (0, 0)).1))).length := by
          rw [List.length_map, List.length_range]
          exact hidx
        rw [List.getD_eq_getElem _ _ hidxM, List.getElem_map, List.getElem_range]

  have cyc_arc_pairs_concat_swap : ∀ (psA psB bgPairs : List (ℕ × ℕ)),
      1 ≤ psA.length → 1 ≤ psB.length →
      let sep := cycArcPairs psA ++ cycArcPairs psB ++ bgPairs
      let cat := cycArcPairs (psA ++ psB) ++ bgPairs
      let idx₁ := psA.length - 1
      let idx₂ := psA.length + psB.length - 1
      cat.length = sep.length ∧
      idx₁ < sep.length ∧
      idx₂ < sep.length ∧
      idx₁ < idx₂ ∧
      sep.getD idx₁ (0, 0) = ((psA.getD (psA.length - 1) (0, 0)).2, (psA.getD 0 (0, 0)).1) ∧
      cat.getD idx₁ (0, 0) = ((psA.getD (psA.length - 1) (0, 0)).2, (psB.getD 0 (0, 0)).1) ∧
      sep.getD idx₂ (0, 0) = ((psB.getD (psB.length - 1) (0, 0)).2, (psB.getD 0 (0, 0)).1) ∧
      cat.getD idx₂ (0, 0) = ((psB.getD (psB.length - 1) (0, 0)).2, (psA.getD 0 (0, 0)).1) ∧
      (∀ k < sep.length, k ≠ idx₁ → k ≠ idx₂ → cat.getD k (0, 0) = sep.getD k (0, 0)) := by
    intro psA psB bgPairs ha hb
    dsimp only
    set a := psA.length
    set b := psB.length
    have hab : 1 ≤ (psA ++ psB).length := by simp; omega
    obtain ⟨hlenA, hgetA⟩ := cycArcPairs_len_getD psA ha
    obtain ⟨hlenB, hgetB⟩ := cycArcPairs_len_getD psB hb
    obtain ⟨hlenAB, hgetAB⟩ := cycArcPairs_len_getD (psA ++ psB) hab
    have hAB_len : (psA ++ psB).length = a + b := List.length_append
    have hSep_len : (cycArcPairs psA ++ cycArcPairs psB ++ bgPairs).length =
        a + b + bgPairs.length := by
      simp [hlenA, hlenB, a, b]; omega
    have hCat_len : (cycArcPairs (psA ++ psB) ++ bgPairs).length =
        a + b + bgPairs.length := by
      simp [hlenAB, hAB_len]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · 
      rw [List.append_assoc, getD_append, if_pos (by omega), hgetA (a - 1) (by omega)]
      have hm : (a - 1 + 1) % a = 0 := by
        have : a - 1 + 1 = a := by omega
        rw [this, Nat.mod_self]
      rw [hm]
    · 
      rw [getD_append, if_pos (by omega), hgetAB (a - 1) (by omega), hAB_len]
      have hm : (a - 1 + 1) % (a + b) = a := by
        have : a - 1 + 1 = a := by omega
        rw [this]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm, getD_append, if_pos (by omega), getD_append, if_neg (by omega), Nat.sub_self]
    · 
      rw [List.append_assoc, getD_append, if_neg (by omega), getD_append, if_pos (by omega)]
      have hsub : a + b - 1 - (cycArcPairs psA).length = b - 1 := by omega
      rw [hsub, hgetB (b - 1) (by omega)]
      have hm : (b - 1 + 1) % b = 0 := by
        have : b - 1 + 1 = b := by omega
        rw [this, Nat.mod_self]
      rw [hm]
    · 
      rw [getD_append, if_pos (by omega), hgetAB (a + b - 1) (by omega), hAB_len]
      have hm : (a + b - 1 + 1) % (a + b) = 0 := by
        have : a + b - 1 + 1 = a + b := by omega
        rw [this, Nat.mod_self]
      rw [hm, getD_append, if_neg (by omega), getD_append, if_pos (by omega)]
      have hsub : a + b - 1 - a = b - 1 := by omega
      rw [hsub]
    · 
      intro k hk hne₁ hne₂
      by_cases hkA : k < a
      · have hLhs : (cycArcPairs (psA ++ psB) ++ bgPairs).getD k (0, 0) =
            ((psA.getD k (0, 0)).2, (psA.getD (k + 1) (0, 0)).1) := by
          rw [getD_append, if_pos (by omega), hgetAB k (by omega), hAB_len,
              Nat.mod_eq_of_lt (by omega), getD_append, if_pos hkA, getD_append, if_pos (by omega)]
        have hRhs : (cycArcPairs psA ++ cycArcPairs psB ++ bgPairs).getD k (0, 0) =
            ((psA.getD k (0, 0)).2, (psA.getD (k + 1) (0, 0)).1) := by
          rw [List.append_assoc, getD_append, if_pos (by omega), hgetA k hkA,
              Nat.mod_eq_of_lt (by omega)]
        exact hLhs.trans hRhs.symm
      · by_cases hkAB : k < a + b
        · have hLhs : (cycArcPairs (psA ++ psB) ++ bgPairs).getD k (0, 0) =
              ((psB.getD (k - a) (0, 0)).2, (psB.getD (k - a + 1) (0, 0)).1) := by
            rw [getD_append, if_pos (by omega), hgetAB k (by omega), hAB_len,
                Nat.mod_eq_of_lt (by omega), getD_append, if_neg hkA, getD_append, if_neg (by omega)]
            have hsub : k + 1 - a = k - a + 1 := by omega
            rw [hsub]
          have hRhs : (cycArcPairs psA ++ cycArcPairs psB ++ bgPairs).getD k (0, 0) =
              ((psB.getD (k - a) (0, 0)).2, (psB.getD (k - a + 1) (0, 0)).1) := by
            rw [List.append_assoc, getD_append, if_neg (by omega), hlenA,
                getD_append, if_pos (by omega), hgetB (k - a) (by omega),
                Nat.mod_eq_of_lt (by omega)]
          exact hLhs.trans hRhs.symm
        · have hLhs : (cycArcPairs (psA ++ psB) ++ bgPairs).getD k (0, 0) =
              bgPairs.getD (k - (a + b)) (0, 0) := by
            rw [getD_append, if_neg (by omega), hlenAB, hAB_len]
          have hRhs : (cycArcPairs psA ++ cycArcPairs psB ++ bgPairs).getD k (0, 0) =
              bgPairs.getD (k - (a + b)) (0, 0) := by
            rw [List.append_assoc, getD_append, if_neg (by omega), hlenA,
                getD_append, if_neg (by omega), hlenB]
            have hsub : k - a - b = k - (a + b) := by omega
            rw [hsub]
          exact hLhs.trans hRhs.symm

  
  
  
  have nodup_flatMap_of_key : ∀ {α β : Type} (l : List α) (f : α → List β) (g : β → α),
      l.Nodup →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ b ∈ f x, g b = x) →
      (l.flatMap f).Nodup := by
    intro α β l f g hnd hf hg
    induction l with
    | nil => simp
    | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hf x (by simp),
          ih hnd.2 (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy])), ?_⟩
        intro b hb₁ b' hb₂ heq
        subst heq
        rw [List.mem_flatMap] at hb₂
        rcases hb₂ with ⟨x', hx', hb'⟩
        have h1 := hg x (by simp) b hb₁
        have h2 := hg x' (by simp [hx']) b hb'
        exact hnd.1 (h1 ▸ h2 ▸ hx')

  have mem_ite_singleton : ∀ {α : Type} (b : Bool) (x a : α),
      x ∈ (if b then [a] else []) → b = true ∧ x = a := by
    intro α b x a h
    cases b <;> simp at h
    exact ⟨rfl, h⟩

  have edgePairOpt_props : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 := by
    intro polys cU kU cO kO cr hOpt
    unfold edgePairCrossingOpt at hOpt
    dsimp only at hOpt
    split_ifs at hOpt with hdet hbox
    · have hbox' := @of_decide_eq_true _ (Classical.propDecidable _) hbox
      injection hOpt with hEq
      subst hEq
      exact ⟨rfl, rfl, rfl, rfl, hbox'.1, hbox'.2.1, hbox'.2.2.1, hbox'.2.2.2.1⟩

  set crs₁ := rawPolyCrossings polys₁
  set crs₂ := rawPolyCrossings polys₂
  have hra₁ : W.r_a.val < crs₁.length := W.r_a.isLt
  have hrb₁ : W.r_b.val < crs₁.length := W.r_b.isLt
  have hrc₁ : W.r_c.val < crs₁.length := W.r_c.isLt
  have hrd₁ : W.r_d.val < crs₁.length := W.r_d.isLt
  have hr_a₁ : crs₁[W.r_a.val]'hra₁ = W.cr_a := W.hr_a
  have hr_b₁ : crs₁[W.r_b.val]'hrb₁ = W.cr_b := W.hr_b
  have hr_c₁ : crs₁[W.r_c.val]'hrc₁ = W.cr_c := W.hr_c
  have hr_d₁ : crs₁[W.r_d.val]'hrd₁ = W.cr_d := W.hr_d

  have crs₁_props : crs₁.Nodup ∧
      ∀ cr ∈ crs₁, cr.cU < polys₁.length ∧ cr.cO < polys₁.length ∧
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 := by
    dsimp only [crs₁]
    unfold rawPolyCrossings
    set unsorted := (List.range polys₁.length).flatMap (fun cU =>
      (List.range (polys₁.getD cU []).length).flatMap (fun kU =>
        (List.range polys₁.length).flatMap (fun cO =>
          (List.range (polys₁.getD cO []).length).filterMap (fun kO =>
            edgePairCrossingOpt polys₁ cU kU cO kO))))
    have hMemUnsorted : ∀ cr ∈ unsorted,
        cr.cU < polys₁.length ∧ cr.cO < polys₁.length ∧
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 := by
      intro cr hmem
      simp only [unsorted, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hmem
      rcases hmem with ⟨cU, hcU, kU, _, cO, hcO, kO, _, hOpt⟩
      obtain ⟨rfl, _, rfl, _, hs1, hs2, ht1, ht2⟩ := edgePairOpt_props polys₁ cU kU cO kO cr hOpt
      exact ⟨hcU, hcO, hs1, hs2, ht1, ht2⟩
    have hNdUnsorted : unsorted.Nodup := by
      apply nodup_flatMap_of_key (List.range polys₁.length) _ RawPolyCrossing.cU List.nodup_range
      · intro cU _
        apply nodup_flatMap_of_key (List.range (polys₁.getD cU []).length) _
          RawPolyCrossing.kU List.nodup_range
        · intro kU _
          apply nodup_flatMap_of_key (List.range polys₁.length) _
            RawPolyCrossing.cO List.nodup_range
          · intro cO _
            apply List.nodup_range.filterMap
            intro kO₁ kO₂ cr h1 h2
            have p1 := (edgePairOpt_props polys₁ cU kU cO kO₁ cr h1).2.2.2.1
            have p2 := (edgePairOpt_props polys₁ cU kU cO kO₂ cr h2).2.2.2.1
            exact p1.symm.trans p2
          · intro cO _ cr hcr
            rw [List.mem_filterMap] at hcr
            rcases hcr with ⟨kO, _, hOpt⟩
            exact (edgePairOpt_props polys₁ cU kU cO kO cr hOpt).2.2.1
        · intro kU _ cr hcr
          simp only [List.mem_flatMap, List.mem_filterMap] at hcr
          rcases hcr with ⟨cO, _, kO, _, hOpt⟩
          exact (edgePairOpt_props polys₁ cU kU cO kO cr hOpt).2.1
      · intro cU _ cr hcr
        simp only [List.mem_flatMap, List.mem_filterMap] at hcr
        rcases hcr with ⟨kU, _, cO, _, kO, _, hOpt⟩
        exact (edgePairOpt_props polys₁ cU kU cO kO cr hOpt).1
    refine ⟨(List.mergeSort_perm unsorted rawCrossingLe).nodup_iff.mpr hNdUnsorted, ?_⟩
    intro cr hcr
    exact hMemUnsorted cr ((List.mem_mergeSort.mp hcr))

  have hCrs₁Nd : crs₁.Nodup := crs₁_props.1
  have hCrs₁Mem := crs₁_props.2

  
  have polyEventLe_iff : ∀ (e₁ e₂ : ℝ × ℕ × ℕ × ℕ),
      polyEventLe e₁ e₂ = true ↔
        e₁.1 < e₂.1 ∨
        (e₁.1 = e₂.1 ∧ (e₁.2.1 < e₂.2.1 ∨ (e₁.2.1 = e₂.2.1 ∧ e₁.2.2.1 ≤ e₂.2.2.1))) := by
    intro e₁ e₂
    unfold polyEventLe
    by_cases h1 : e₁.1 = e₂.1
    · have hd1 : @decide (e₁.1 ≠ e₂.1) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr h1)
      rw [hd1, if_neg Bool.false_ne_true]
      by_cases h2 : e₁.2.1 = e₂.2.1
      · have hd2 : (e₁.2.1 != e₂.2.1) = false := by simp [h2]
        rw [hd2, if_neg Bool.false_ne_true]
        simp only [decide_eq_true_eq, h1, h2, lt_irrefl, true_and, false_or]
      · have hd2 : (e₁.2.1 != e₂.2.1) = true := bne_iff_ne.mpr h2
        rw [hd2, if_pos rfl, decide_eq_true_eq]
        constructor
        · intro hle
          exact Or.inr ⟨h1, Or.inl (Nat.lt_of_le_of_ne hle h2)⟩
        · rintro (hlt | ⟨_, hlt | ⟨heq, _⟩⟩)
          · linarith
          · exact le_of_lt hlt
          · exact False.elim (h2 heq)
    · have hd1 : @decide (e₁.1 ≠ e₂.1) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) h1
      rw [hd1, if_pos rfl]
      constructor
      · intro hle
        have hle' : e₁.1 ≤ e₂.1 := @of_decide_eq_true _ (Classical.propDecidable _) hle
        exact Or.inl (lt_of_le_of_ne hle' h1)
      · rintro (hlt | ⟨heq, _⟩)
        · exact @decide_eq_true _ (Classical.propDecidable _) (le_of_lt hlt)
        · exact False.elim (h1 heq)

  have polyEventLe_trans : ∀ a b c : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true → polyEventLe b c = true → polyEventLe a c = true := by
    intro a b c hab hbc
    rw [polyEventLe_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
    rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
    · right; exact ⟨by linarith, Or.inl (by omega)⟩
    · right; exact ⟨by linarith, Or.inl (by omega)⟩
    · left; linarith
    · right; exact ⟨by linarith, Or.inl (by omega)⟩
    · right; exact ⟨by linarith, Or.inr ⟨by omega, by omega⟩⟩

  have polyEventLe_total : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      (polyEventLe a b || polyEventLe b a) = true := by
    intro a b
    rw [Bool.or_eq_true, polyEventLe_iff, polyEventLe_iff]
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
      · rcases Nat.le_total a.2.2.1 b.2.2.1 with h3 | h3
        · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h1)

  let shiftEv : ℕ → (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) :=
    fun off e => ((off : ℝ) + e.1, e.2)

  have polyEventLe_shift : ∀ (off : ℕ) (a b : ℝ × ℕ × ℕ × ℕ),
      polyEventLe (shiftEv off a) (shiftEv off b) = polyEventLe a b := by
    intro off a b
    apply Bool.eq_iff_iff.mpr
    rw [polyEventLe_iff, polyEventLe_iff]
    dsimp only [shiftEv]
    constructor
    · rintro (h1 | ⟨h1, hrest⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hrest⟩
    · rintro (h1 | ⟨h1, hrest⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hrest⟩

  let ValidEv : ℝ × ℕ × ℕ × ℕ → Prop :=
    fun e => e.2.2.2 = (e.2.2.1 + 2) % 4

  have polyEventLe_antisymm_valid : ∀ (a b : ℝ × ℕ × ℕ × ℕ),
      ValidEv a → ValidEv b →
      polyEventLe a b = true → polyEventLe b a = true → a = b := by
    rintro ⟨t₁, r₁, jin₁, jout₁⟩ ⟨t₂, r₂, jin₂, jout₂⟩ hva hvb hab hba
    dsimp only [ValidEv] at hva hvb
    rw [polyEventLe_iff] at hab hba
    dsimp only at hab hba
    have ht : t₁ = t₂ := by
      rcases hab with h | ⟨h, _⟩ <;> rcases hba with g | ⟨g, _⟩ <;> linarith
    have hr : r₁ = r₂ := by
      rcases hab with h | ⟨_, h | ⟨h, _⟩⟩ <;> rcases hba with g | ⟨_, g | ⟨g, _⟩⟩ <;>
        first | linarith | omega
    have hj : jin₁ = jin₂ := by
      rcases hab with h | ⟨_, h | ⟨_, h⟩⟩ <;> rcases hba with g | ⟨_, g | ⟨_, g⟩⟩ <;>
        first | linarith | omega
    subst ht hr hj
    rw [hva, hvb]

  have compEvents_valid : ∀ (C : List RawPolyCrossing) (c : ℕ) (e : ℝ × ℕ × ℕ × ℕ),
      e ∈ compCrossingEvents C c → ValidEv e := by
    intro C c e he
    unfold compCrossingEvents at he
    rw [List.mem_mergeSort, List.mem_flatMap] at he
    rcases he with ⟨r, hr, he_r⟩
    rw [List.mem_range] at hr
    rw [List.getElem?_eq_getElem hr] at he_r
    dsimp only at he_r
    rw [List.mem_append] at he_r
    rcases he_r with hu | ho
    · obtain ⟨_, rfl⟩ := mem_ite_singleton _ _ _ hu
      rfl
    · obtain ⟨_, rfl⟩ := mem_ite_singleton _ _ _ ho
      dsimp only [ValidEv]
      cases (C[r]'hr).isPos <;> decide

  have head_of_pairwise : ∀ (evs : List (ℝ × ℕ × ℕ × ℕ)) (e₀ : ℝ × ℕ × ℕ × ℕ),
      evs.Pairwise (fun a b => polyEventLe a b = true) →
      e₀ ∈ evs →
      (∀ e ∈ evs, e = e₀ ∨ e₀.1 < e.1) →
      1 ≤ evs.length ∧ evs.getD 0 (0, 0, 0, 0) = e₀ := by
    intro evs e₀ hpw hmem hmin
    rcases evs with _ | ⟨hd, tl⟩
    · cases hmem
    · refine ⟨by simp, ?_⟩
      simp only [List.getD_cons_zero]
      rw [List.pairwise_cons] at hpw
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · rfl
      · have hle := (polyEventLe_iff hd e₀).mp (hpw.1 e₀ htl)
        have hhd_le : hd.1 ≤ e₀.1 := by rcases hle with h | ⟨h, _⟩ <;> linarith
        rcases hmin hd (by simp) with heq | hlt
        · exact heq
        · linarith

  have last_of_pairwise : ∀ (evs : List (ℝ × ℕ × ℕ × ℕ)) (e₁ : ℝ × ℕ × ℕ × ℕ),
      evs.Pairwise (fun a b => polyEventLe a b = true) →
      e₁ ∈ evs →
      (∀ e ∈ evs, e = e₁ ∨ e.1 < e₁.1) →
      evs.getD (evs.length - 1) (0, 0, 0, 0) = e₁ := by
    intro evs e₁ hpw hmem hmax
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    have hl : evs.length - 1 < evs.length := by omega
    rw [List.getD_eq_getElem _ _ hl]
    by_cases heq : i = evs.length - 1
    · subst heq; rfl
    · have hlt : i < evs.length - 1 := by omega
      have hle := (polyEventLe_iff _ _).mp
        (List.pairwise_iff_getElem.mp hpw i (evs.length - 1) hi hl hlt)
      have hi_le : (evs[i]'hi).1 ≤ (evs[evs.length - 1]'hl).1 := by
        rcases hle with h | ⟨h, _⟩ <;> linarith
      rcases hmax (evs[evs.length - 1]'hl) (List.getElem_mem hl) with h_eq | h_lt
      · exact h_eq
      · linarith

  
  have unified_block_splice : ∀ (C_sep C_cat : List RawPolyCrossing) (nA off : ℕ),
      C_cat.length = C_sep.length →
      nA ≤ off →
      (∀ (r : ℕ) (hr_s : r < C_sep.length) (hr_c : r < C_cat.length),
        let cr_s := C_sep[r]'hr_s
        let cr_c := C_cat[r]'hr_c
        cr_c.sU = cr_s.sU ∧ cr_c.sO = cr_s.sO ∧ cr_c.isPos = cr_s.isPos ∧
        0 < cr_s.sU ∧ cr_s.sU < 1 ∧ 0 < cr_s.sO ∧ cr_s.sO < 1 ∧
        (cr_c.cU = 0 ↔ cr_s.cU = 0 ∨ cr_s.cU = 1) ∧
        (cr_s.cU = 0 → cr_c.cU = 0 ∧ cr_c.kU = cr_s.kU ∧ cr_s.kU < nA - 2) ∧
        (cr_s.cU = 1 → cr_c.cU = 0 ∧ cr_c.kU = off + cr_s.kU ∧ 1 ≤ cr_s.kU) ∧
        (cr_c.cO = 0 ↔ cr_s.cO = 0 ∨ cr_s.cO = 1) ∧
        (cr_s.cO = 0 → cr_c.cO = 0 ∧ cr_c.kO = cr_s.kO ∧ cr_s.kO < nA - 2) ∧
        (cr_s.cO = 1 → cr_c.cO = 0 ∧ cr_c.kO = off + cr_s.kO ∧ 1 ≤ cr_s.kO)) →
      compCrossingEvents C_cat 0 =
        compCrossingEvents C_sep 0 ++ (compCrossingEvents C_sep 1).map (shiftEv off) := by
    intro C_sep C_cat nA off hLen hOff hPerCr
    let rawEvAt (C : List RawPolyCrossing) (c r : ℕ) : List (ℝ × ℕ × ℕ × ℕ) :=
      match C[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else [])
    have hRawPerm : ((List.range C_cat.length).flatMap (rawEvAt C_cat 0)).Perm
        ((List.range C_sep.length).flatMap (rawEvAt C_sep 0) ++
         ((List.range C_sep.length).flatMap (rawEvAt C_sep 1)).map (shiftEv off)) := by
      rw [hLen, List.map_flatMap]
      refine (flatMap_perm_congr (List.range C_sep.length)
        (rawEvAt C_cat 0)
        (fun r => rawEvAt C_sep 0 r ++ (rawEvAt C_sep 1 r).map (shiftEv off)) ?_).trans
        (flatMap_append_perm (List.range C_sep.length) (rawEvAt C_sep 0)
          (fun r => (rawEvAt C_sep 1 r).map (shiftEv off)))
      intro r hr
      rw [List.mem_range] at hr
      have hr_c : r < C_cat.length := by omega
      obtain ⟨hsU, hsO, hisPos, _, _, _, _, hcU_iff, hcU0, hcU1, hcO_iff, hcO0, hcO1⟩ :=
        hPerCr r hr hr_c
      dsimp only [rawEvAt]
      rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr_c]
      dsimp only
      rw [List.map_append]
      set cr_s := C_sep[r]'hr
      set cr_c := C_cat[r]'hr_c
      have hu : (if cr_c.cU == 0 then [((cr_c.kU : ℝ) + cr_c.sU, r, 0, 2)] else []) =
          (if cr_s.cU == 0 then [((cr_s.kU : ℝ) + cr_s.sU, r, 0, 2)] else []) ++
          (if cr_s.cU == 1 then [((cr_s.kU : ℝ) + cr_s.sU, r, 0, 2)] else []).map (shiftEv off) := by
        by_cases h0 : cr_s.cU = 0
        · obtain ⟨hc0, hk0, _⟩ := hcU0 h0
          simp [h0, hc0, hk0, hsU]
        · by_cases h1 : cr_s.cU = 1
          · obtain ⟨hc1, hk1, _⟩ := hcU1 h1
            have hne0 : (cr_s.cU == 0) = false := beq_false_of_ne h0
            rw [if_pos (beq_iff_eq.mpr hc1), if_neg (by rw [hne0]; exact Bool.false_ne_true),
                if_pos (beq_iff_eq.mpr h1), List.nil_append, List.map_singleton]
            dsimp only [shiftEv]
            rw [hk1, hsU]
            congr 1
            apply Prod.ext
            · push_cast; ring
            · rfl
          · have hnc : cr_c.cU ≠ 0 := fun hc => (hcU_iff.mp hc).elim h0 h1
            simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne hnc]
      have ho : (if cr_c.cO == 0 then
            [((cr_c.kO : ℝ) + cr_c.sO, r,
              if cr_c.isPos then 3 else 1, if cr_c.isPos then 1 else 3)] else []) =
          (if cr_s.cO == 0 then
            [((cr_s.kO : ℝ) + cr_s.sO, r,
              if cr_s.isPos then 3 else 1, if cr_s.isPos then 1 else 3)] else []) ++
          (if cr_s.cO == 1 then
            [((cr_s.kO : ℝ) + cr_s.sO, r,
              if cr_s.isPos then 3 else 1, if cr_s.isPos then 1 else 3)] else []).map (shiftEv off) := by
        by_cases h0 : cr_s.cO = 0
        · obtain ⟨hc0, hk0, _⟩ := hcO0 h0
          simp [h0, hc0, hk0, hsO, hisPos]
        · by_cases h1 : cr_s.cO = 1
          · obtain ⟨hc1, hk1, _⟩ := hcO1 h1
            have hc1b : (cr_c.cO == 0) = true := beq_iff_eq.mpr hc1
            have hne0 : (cr_s.cO == 0) = false := beq_false_of_ne h0
            have h1b : (cr_s.cO == 1) = true := beq_iff_eq.mpr h1
            rw [hc1b, hne0, h1b]
            simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.map_singleton]
            dsimp only [shiftEv]
            rw [hk1, hsO, hisPos]
            congr 1
            apply Prod.ext
            · push_cast; ring
            · rfl
          · have hnc : cr_c.cO ≠ 0 := fun hc => (hcO_iff.mp hc).elim h0 h1
            simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne hnc]
      rw [hu, ho]
      set u0 := if cr_s.cU == 0 then [((cr_s.kU : ℝ) + cr_s.sU, r, 0, 2)] else []
      set u1 := (if cr_s.cU == 1 then [((cr_s.kU : ℝ) + cr_s.sU, r, 0, 2)] else []).map (shiftEv off)
      set o0 := if cr_s.cO == 0 then
        [((cr_s.kO : ℝ) + cr_s.sO, r,
          if cr_s.isPos then 3 else 1, if cr_s.isPos then 1 else 3)] else []
      set o1 := (if cr_s.cO == 1 then
        [((cr_s.kO : ℝ) + cr_s.sO, r,
          if cr_s.isPos then 3 else 1, if cr_s.isPos then 1 else 3)] else []).map (shiftEv off)
      simp only [List.append_assoc]
      refine List.Perm.append_left u0 ?_
      rw [← List.append_assoc u1, ← List.append_assoc o0]
      exact List.perm_append_comm.append_right o1
    have hPermEvs : (compCrossingEvents C_cat 0).Perm
        (compCrossingEvents C_sep 0 ++ (compCrossingEvents C_sep 1).map (shiftEv off)) := by
      have hpCat : (compCrossingEvents C_cat 0).Perm
          ((List.range C_cat.length).flatMap (rawEvAt C_cat 0)) :=
        List.mergeSort_perm _ polyEventLe
      have hpSep0 : (compCrossingEvents C_sep 0).Perm
          ((List.range C_sep.length).flatMap (rawEvAt C_sep 0)) :=
        List.mergeSort_perm _ polyEventLe
      have hpSep1 : (compCrossingEvents C_sep 1).Perm
          ((List.range C_sep.length).flatMap (rawEvAt C_sep 1)) :=
        List.mergeSort_perm _ polyEventLe
      exact hpCat.trans (hRawPerm.trans (hpSep0.symm.append (hpSep1.symm.map (shiftEv off))))
    have hPwCat : (compCrossingEvents C_cat 0).Pairwise (fun a b => polyEventLe a b = true) :=
      @List.pairwise_mergeSort _ polyEventLe polyEventLe_trans polyEventLe_total _
    have hPwSep0 : (compCrossingEvents C_sep 0).Pairwise (fun a b => polyEventLe a b = true) :=
      @List.pairwise_mergeSort _ polyEventLe polyEventLe_trans polyEventLe_total _
    have hPwSep1 : ((compCrossingEvents C_sep 1).map (shiftEv off)).Pairwise
        (fun a b => polyEventLe a b = true) := by
      rw [List.pairwise_map]
      have hp := @List.pairwise_mergeSort _ polyEventLe polyEventLe_trans polyEventLe_total
        ((List.range C_sep.length).flatMap (rawEvAt C_sep 1))
      exact hp.imp (fun {a b} hab => by rw [polyEventLe_shift]; exact hab)
    have hBound0 : ∀ e ∈ compCrossingEvents C_sep 0, e.1 < (nA : ℝ) := by
      intro e he
      unfold compCrossingEvents at he
      rw [List.mem_mergeSort, List.mem_flatMap] at he
      rcases he with ⟨r, hr, he_r⟩
      rw [List.mem_range] at hr
      have hr_c : r < C_cat.length := by omega
      obtain ⟨_, _, _, _, hsU1, _, hsO1, _, hcU0, _, _, hcO0, _⟩ := hPerCr r hr hr_c
      rw [List.getElem?_eq_getElem hr] at he_r
      dsimp only at he_r
      rw [List.mem_append] at he_r
      rcases he_r with hu | ho
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ hu
        have hk : (C_sep[r]'hr).kU < nA - 2 := (hcU0 (beq_iff_eq.mp hc)).2.2
        have hkle : ((C_sep[r]'hr).kU : ℝ) + 1 ≤ (nA : ℝ) := by
          exact_mod_cast (by omega : (C_sep[r]'hr).kU + 1 ≤ nA)
        dsimp only
        linarith
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ ho
        have hk : (C_sep[r]'hr).kO < nA - 2 := (hcO0 (beq_iff_eq.mp hc)).2.2
        have hkle : ((C_sep[r]'hr).kO : ℝ) + 1 ≤ (nA : ℝ) := by
          exact_mod_cast (by omega : (C_sep[r]'hr).kO + 1 ≤ nA)
        dsimp only
        linarith
    have hBound1 : ∀ e ∈ compCrossingEvents C_sep 1, 1 < e.1 := by
      intro e he
      unfold compCrossingEvents at he
      rw [List.mem_mergeSort, List.mem_flatMap] at he
      rcases he with ⟨r, hr, he_r⟩
      rw [List.mem_range] at hr
      have hr_c : r < C_cat.length := by omega
      obtain ⟨_, _, _, hsU0, _, hsO0, _, _, _, hcU1, _, _, hcO1⟩ := hPerCr r hr hr_c
      rw [List.getElem?_eq_getElem hr] at he_r
      dsimp only at he_r
      rw [List.mem_append] at he_r
      rcases he_r with hu | ho
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ hu
        have hk : 1 ≤ (C_sep[r]'hr).kU := (hcU1 (beq_iff_eq.mp hc)).2.2
        have hkle : (1 : ℝ) ≤ ((C_sep[r]'hr).kU : ℝ) := by exact_mod_cast hk
        dsimp only
        linarith
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ ho
        have hk : 1 ≤ (C_sep[r]'hr).kO := (hcO1 (beq_iff_eq.mp hc)).2.2
        have hkle : (1 : ℝ) ≤ ((C_sep[r]'hr).kO : ℝ) := by exact_mod_cast hk
        dsimp only
        linarith
    have hPwRhs : (compCrossingEvents C_sep 0 ++
        (compCrossingEvents C_sep 1).map (shiftEv off)).Pairwise
          (fun a b => polyEventLe a b = true) := by
      rw [List.pairwise_append]
      refine ⟨hPwSep0, hPwSep1, ?_⟩
      intro a ha b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨eB, heB, rfl⟩
      have ha_lt := hBound0 a ha
      have hb_gt := hBound1 eB heB
      have hoff_le : (nA : ℝ) ≤ (off : ℝ) := by exact_mod_cast hOff
      rw [polyEventLe_iff]
      left
      dsimp only [shiftEv]
      linarith
    apply List.Perm.eq_of_pairwise
      (fun a b ha hb hab hba => by
        have hva : ValidEv a := compEvents_valid C_cat 0 a ha
        have hvb : ValidEv b := by
          rw [List.mem_append, List.mem_map] at hb
          rcases hb with hb0 | ⟨eB, heB, rfl⟩
          · exact compEvents_valid C_sep 0 b hb0
          · exact compEvents_valid C_sep 1 eB heB
        exact polyEventLe_antisymm_valid a b hva hvb hab hba)
      hPwCat hPwRhs hPermEvs

  
  have band_strand_endpoints : ∀ (C : List RawPolyCrossing) (c L r_in r_out : ℕ)
      (hr_in : r_in < C.length) (hr_out : r_out < C.length),
      7 ≤ L →
      (∀ (r : ℕ) (hr : r < C.length),
        let cr := C[r]'hr
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        (cr.cU = c → 1 ≤ cr.kU ∧ cr.kU ≤ L - 3) ∧
        (cr.cO = c → 1 ≤ cr.kO ∧ cr.kO ≤ L - 3)) →
      ((C[r_in]'hr_in).cU = c ∧ (C[r_in]'hr_in).kU = 1 ∧
        ∀ (r : ℕ) (hr : r < C.length),
          (((C[r]'hr).cU = c ∧ (C[r]'hr).kU = 1) ∨
           ((C[r]'hr).cO = c ∧ (C[r]'hr).kO = 1)) →
          r = r_in ∧ ¬ ((C[r]'hr).cO = c ∧ (C[r]'hr).kO = 1)) →
      ((C[r_out]'hr_out).cO = c ∧ (C[r_out]'hr_out).kO = L - 3 ∧
        (C[r_out]'hr_out).isPos = true ∧
        ∀ (r : ℕ) (hr : r < C.length),
          (((C[r]'hr).cU = c ∧ (C[r]'hr).kU = L - 3) ∨
           ((C[r]'hr).cO = c ∧ (C[r]'hr).kO = L - 3)) →
          r = r_out ∧ ¬ ((C[r]'hr).cU = c ∧ (C[r]'hr).kU = L - 3)) →
      let ps := (compCrossingEvents C c).map evPortPair
      1 ≤ ps.length ∧
      (ps.getD 0 (0, 0)).1 = 4 * r_in ∧
      (ps.getD (ps.length - 1) (0, 0)).2 = 4 * r_out + 1 := by
    intro C c L r_in r_out hr_in hr_out hL hAct hIn hOut
    set evs := compCrossingEvents C c
    have hPw : evs.Pairwise (fun a b => polyEventLe a b = true) :=
      @List.pairwise_mergeSort _ polyEventLe polyEventLe_trans polyEventLe_total _
    let e_in : ℝ × ℕ × ℕ × ℕ := ((1 : ℝ) + (C[r_in]'hr_in).sU, r_in, 0, 2)
    let e_out : ℝ × ℕ × ℕ × ℕ := (((L - 3 : ℕ) : ℝ) + (C[r_out]'hr_out).sO, r_out, 3, 1)
    have hs_in_u1 : (C[r_in]'hr_in).sU < 1 := (hAct r_in hr_in).2.1
    have hs_out_o0 : 0 < (C[r_out]'hr_out).sO := (hAct r_out hr_out).2.2.1
    have hMem_in : e_in ∈ evs := by
      dsimp only [evs]
      unfold compCrossingEvents
      rw [List.mem_mergeSort, List.mem_flatMap]
      refine ⟨r_in, List.mem_range.mpr hr_in, ?_⟩
      rw [List.getElem?_eq_getElem hr_in]
      dsimp only
      rw [List.mem_append]
      left
      simp [hIn.1, hIn.2.1, e_in]
    have hMem_out : e_out ∈ evs := by
      dsimp only [evs]
      unfold compCrossingEvents
      rw [List.mem_mergeSort, List.mem_flatMap]
      refine ⟨r_out, List.mem_range.mpr hr_out, ?_⟩
      rw [List.getElem?_eq_getElem hr_out]
      dsimp only
      rw [List.mem_append]
      right
      simp [hOut.1, hOut.2.1, hOut.2.2.1, e_out]
    have hMin_in : ∀ e ∈ evs, e = e_in ∨ e_in.1 < e.1 := by
      intro e he
      dsimp only [evs] at he
      unfold compCrossingEvents at he
      rw [List.mem_mergeSort, List.mem_flatMap] at he
      rcases he with ⟨r, hr, he_r⟩
      rw [List.mem_range] at hr
      obtain ⟨hsU0, _, hsO0, _, hkU_bd, hkO_bd⟩ := hAct r hr
      rw [List.getElem?_eq_getElem hr] at he_r
      dsimp only at he_r
      rw [List.mem_append] at he_r
      rcases he_r with hu | ho
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ hu
        have hc' : (C[r]'hr).cU = c := beq_iff_eq.mp hc
        obtain ⟨hk1, _⟩ := hkU_bd hc'
        by_cases hk_eq : (C[r]'hr).kU = 1
        · obtain ⟨rfl, _⟩ := hIn.2.2 r hr (Or.inl ⟨hc', hk_eq⟩)
          left
          simp [e_in, hk_eq]
        · right
          have hk2 : (2 : ℝ) ≤ ((C[r]'hr).kU : ℝ) := by exact_mod_cast (by omega : 2 ≤ (C[r]'hr).kU)
          dsimp only [e_in]
          linarith
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ ho
        have hc' : (C[r]'hr).cO = c := beq_iff_eq.mp hc
        obtain ⟨hk1, _⟩ := hkO_bd hc'
        have hk_ne1 : (C[r]'hr).kO ≠ 1 := fun hk_eq =>
          (hIn.2.2 r hr (Or.inr ⟨hc', hk_eq⟩)).2 ⟨hc', hk_eq⟩
        right
        have hk2 : (2 : ℝ) ≤ ((C[r]'hr).kO : ℝ) := by exact_mod_cast (by omega : 2 ≤ (C[r]'hr).kO)
        dsimp only [e_in]
        linarith
    have hMax_out : ∀ e ∈ evs, e = e_out ∨ e.1 < e_out.1 := by
      intro e he
      dsimp only [evs] at he
      unfold compCrossingEvents at he
      rw [List.mem_mergeSort, List.mem_flatMap] at he
      rcases he with ⟨r, hr, he_r⟩
      rw [List.mem_range] at hr
      obtain ⟨_, hsU1, _, hsO1, hkU_bd, hkO_bd⟩ := hAct r hr
      rw [List.getElem?_eq_getElem hr] at he_r
      dsimp only at he_r
      rw [List.mem_append] at he_r
      rcases he_r with hu | ho
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ hu
        have hc' : (C[r]'hr).cU = c := beq_iff_eq.mp hc
        obtain ⟨_, hkL⟩ := hkU_bd hc'
        have hk_neL : (C[r]'hr).kU ≠ L - 3 := fun hk_eq =>
          (hOut.2.2.2 r hr (Or.inl ⟨hc', hk_eq⟩)).2 ⟨hc', hk_eq⟩
        right
        have hkle : ((C[r]'hr).kU : ℝ) + 1 ≤ ((L - 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (C[r]'hr).kU + 1 ≤ L - 3)
        dsimp only [e_out]
        linarith
      · obtain ⟨hc, rfl⟩ := mem_ite_singleton _ _ _ ho
        have hc' : (C[r]'hr).cO = c := beq_iff_eq.mp hc
        obtain ⟨_, hkL⟩ := hkO_bd hc'
        by_cases hk_eq : (C[r]'hr).kO = L - 3
        · obtain ⟨rfl, _⟩ := hOut.2.2.2 r hr (Or.inr ⟨hc', hk_eq⟩)
          left
          simp [e_out, hk_eq, hOut.2.2.1]
        · right
          have hkle : ((C[r]'hr).kO : ℝ) + 1 ≤ ((L - 3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (C[r]'hr).kO + 1 ≤ L - 3)
          dsimp only [e_out]
          linarith
    obtain ⟨hEvsLen, hEvs0⟩ := head_of_pairwise evs e_in hPw hMem_in hMin_in
    have hEvsLast := last_of_pairwise evs e_out hPw hMem_out hMax_out
    dsimp only
    have h0_lt : 0 < evs.length := by omega
    have hlast_lt : evs.length - 1 < evs.length := by omega
    have h0M : 0 < (evs.map evPortPair).length := by simp [h0_lt]
    have hlM : (evs.map evPortPair).length - 1 < (evs.map evPortPair).length := by simp [hlast_lt]
    refine ⟨by simp [hEvsLen], ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ h0M, List.getElem_map,
          ← List.getD_eq_getElem evs (0, 0, 0, 0) h0_lt, hEvs0]
      rfl
    · rw [List.getD_eq_getElem _ _ hlM, List.getElem_map]
      have helem : evs[(evs.map evPortPair).length - 1]'(by simpa using hlM) =
          evs[evs.length - 1]'hlast_lt := by
        congr 1
        simp
      rw [helem, ← List.getD_eq_getElem evs (0, 0, 0, 0) hlast_lt, hEvsLast]

  
  have bg_comp_sync : ∀ (C₁ C₂ : List RawPolyCrossing) (c₁ c₂ : ℕ),
      C₂.length = C₁.length →
      (∀ (r : ℕ) (hr₁ : r < C₁.length) (hr₂ : r < C₂.length),
        let cr₁ := C₁[r]'hr₁
        let cr₂ := C₂[r]'hr₂
        (cr₂.cU = c₂ ↔ cr₁.cU = c₁) ∧
        (cr₁.cU = c₁ → cr₂.kU = cr₁.kU ∧ cr₂.sU = cr₁.sU) ∧
        (cr₂.cO = c₂ ↔ cr₁.cO = c₁) ∧
        (cr₁.cO = c₁ → cr₂.kO = cr₁.kO ∧ cr₂.sO = cr₁.sO ∧ cr₂.isPos = cr₁.isPos)) →
      compCrossingEvents C₂ c₂ = compCrossingEvents C₁ c₁ := by
    intro C₁ C₂ c₁ c₂ hLen hSync
    unfold compCrossingEvents
    dsimp only
    congr 1
    rw [hLen]
    apply List.flatMap_congr
    intro r hr
    rw [List.mem_range] at hr
    have hr₂ : r < C₂.length := by omega
    rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr₂]
    dsimp only
    obtain ⟨hcU, hkU, hcO, hkO⟩ := hSync r hr hr₂
    congr 1
    · by_cases h : (C₁[r]'hr).cU = c₁
      · obtain ⟨hk, hs⟩ := hkU h
        have h₂ : (C₂[r]'hr₂).cU = c₂ := hcU.mpr h
        simp [h, h₂, hk, hs]
      · have h₂ : (C₂[r]'hr₂).cU ≠ c₂ := fun h2 => h (hcU.mp h2)
        simp [beq_false_of_ne h, beq_false_of_ne h₂]
    · by_cases h : (C₁[r]'hr).cO = c₁
      · obtain ⟨hk, hs, hp⟩ := hkO h
        have h₂ : (C₂[r]'hr₂).cO = c₂ := hcO.mpr h
        simp [h, h₂, hk, hs, hp]
      · have h₂ : (C₂[r]'hr₂).cO ≠ c₂ := fun h2 => h (hcO.mp h2)
        simp [beq_false_of_ne h, beq_false_of_ne h₂]

  
  have hCrs₂Len : crs₂.length = crs₁.length := by
    have := congrArg List.length hCrMap
    simpa [crs₂, crs₁] using this

  have hCrs₂At : ∀ (r : ℕ) (hr₁ : r < crs₁.length) (hr₂ : r < crs₂.length),
      crs₂[r]'hr₂ = saddleMapCr W.isMerge W.extA.length W.chCD.length W.chAD.length (crs₁[r]'hr₁) := by
    intro r hr₁ hr₂
    have hget := congrArg (fun L => L[r]?) hCrMap
    rw [List.getElem?_eq_getElem hr₂, List.getElem?_map, List.getElem?_eq_getElem hr₁] at hget
    exact Option.some.inj hget

  have slot_merge : ∀ nA mCD mAD c k,
      saddleMapSlot true nA mCD mAD c k =
        if c = 0 then (0, k) else if c = 1 then (0, nA + mAD + k) else (c - 1, k) :=
    fun _ _ _ _ _ => rfl

  have slot_split : ∀ nA mCD mAD c k,
      saddleMapSlot false nA mCD mAD c k =
        if c = 0 then (if k < nA then (0, k) else (1, k - (nA + mCD))) else (c + 1, k) :=
    fun _ _ _ _ _ => rfl

  have hBlocks : ∃ (psA psB bgPairs : List (ℕ × ℕ)),
      1 ≤ psA.length ∧
      1 ≤ psB.length ∧
      (if W.isMerge then
         polyDirPairs polys₁.length crs₁ = cycArcPairs psA ++ cycArcPairs psB ++ bgPairs ∧
         polyDirPairs polys₂.length crs₂ = cycArcPairs (psA ++ psB) ++ bgPairs ∧
         (psA.getD 0 (0, 0)).1 = 4 * W.r_b.val ∧
         (psA.getD (psA.length - 1) (0, 0)).2 = 4 * W.r_a.val + 1 ∧
         (psB.getD 0 (0, 0)).1 = 4 * W.r_d.val ∧
         (psB.getD (psB.length - 1) (0, 0)).2 = 4 * W.r_c.val + 1
       else
         polyDirPairs polys₁.length crs₁ = cycArcPairs (psA ++ psB) ++ bgPairs ∧
         polyDirPairs polys₂.length crs₂ = cycArcPairs psA ++ cycArcPairs psB ++ bgPairs ∧
         (psA.getD 0 (0, 0)).1 = 4 * W.r_b.val ∧
         (psA.getD (psA.length - 1) (0, 0)).2 = 4 * W.r_c.val + 1 ∧
         (psB.getD 0 (0, 0)).1 = 4 * W.r_d.val ∧
         (psB.getD (psB.length - 1) (0, 0)).2 = 4 * W.r_a.val + 1) := by
    let nA := W.extA.length
    let nB := W.extB.length
    let mCD := W.chCD.length
    let mAD := W.chAD.length
    rcases W.htop with ⟨hMerge, α₁, α₂, bgScs, hPolys₁, hPolys₂, _, _⟩ |
                       ⟨hSplit, α, bgScs, hPolys₁, hPolys₂, _, _, _⟩
    · 
      let psA := (compCrossingEvents crs₁ 0).map evPortPair
      let psB := (compCrossingEvents crs₁ 1).map evPortPair
      let bgPairs := (List.range W.bgPolys.length).flatMap (fun j =>
        cycArcPairs ((compCrossingEvents crs₁ (2 + j)).map evPortPair))
      have hSplice : compCrossingEvents crs₂ 0 =
          compCrossingEvents crs₁ 0 ++ (compCrossingEvents crs₁ 1).map (shiftEv (nA + mAD)) := by
        apply unified_block_splice crs₁ crs₂ nA (nA + mAD) hCrs₂Len (by omega)
        intro r hr₁ hr₂
        have hcr₂ := hCrs₂At r hr₁ hr₂
        rw [hMerge] at hcr₂
        have hmem₁ := List.getElem_mem hr₁
        obtain ⟨_, _, hsU0, hsU1, hsO0, hsO1⟩ := hCrs₁Mem _ hmem₁
        have hAct := (W.hActive₁ _ hmem₁).1 hMerge
        rw [hcr₂]
        dsimp only [saddleMapCr]
        rw [slot_merge, slot_merge]
        refine ⟨rfl, rfl, rfl, hsU0, hsU1, hsO0, hsO1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · split_ifs with h0 h1 <;> omega
        · intro h0; rw [if_pos h0]; exact ⟨rfl, rfl, (hAct.1 h0).2⟩
        · intro h1
          rw [if_neg (by omega), if_pos h1]
          exact ⟨rfl, rfl, (hAct.2.2.1 h1).1⟩
        · split_ifs with h0 h1 <;> omega
        · intro h0; rw [if_pos h0]; exact ⟨rfl, rfl, (hAct.2.1 h0).2⟩
        · intro h1
          rw [if_neg (by omega), if_pos h1]
          exact ⟨rfl, rfl, (hAct.2.2.2 h1).1⟩
      have hSplicePairs : (compCrossingEvents crs₂ 0).map evPortPair = psA ++ psB := by
        rw [hSplice, List.map_append, List.map_map]
        rfl
      have hBg : ∀ j < W.bgPolys.length,
          compCrossingEvents crs₂ (1 + j) = compCrossingEvents crs₁ (2 + j) := by
        intro j _
        apply bg_comp_sync crs₁ crs₂ (2 + j) (1 + j) hCrs₂Len
        intro r hr₁ hr₂
        have hcr₂ := hCrs₂At r hr₁ hr₂
        rw [hMerge] at hcr₂
        rw [hcr₂]
        dsimp only [saddleMapCr]
        rw [slot_merge, slot_merge]
        refine ⟨?_, ?_, ?_, ?_⟩
        · split_ifs <;> omega
        · intro h; rw [if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
        · split_ifs <;> omega
        · intro h; rw [if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
      have hEndA := band_strand_endpoints crs₁ 0 nA W.r_b.val W.r_a.val hrb₁ hra₁ W.hextA
        (fun r hr => by
          have hm := List.getElem_mem hr
          obtain ⟨_, _, s1, s2, s3, s4⟩ := hCrs₁Mem _ hm
          have ha := (W.hActive₁ _ hm).1 hMerge
          exact ⟨s1, s2, s3, s4,
            fun h => ⟨(ha.1 h).1, by have := (ha.1 h).2; omega⟩,
            fun h => ⟨(ha.2.1 h).1, by have := (ha.2.1 h).2; omega⟩⟩)
        (by
          have hfb := W.hFlankB
          rw [← W.hr_b] at hfb
          refine ⟨hfb.1, hfb.2.1, fun r hr hcond => ?_⟩
          obtain ⟨hcr_eq, hnot⟩ := hfb.2.2 _ (List.getElem_mem hr) hcond
          exact ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr) (hj := hrb₁)).mp hcr_eq, hnot⟩)
        (by
          have hfa := W.hFlankA
          simp only [hMerge, ↓reduceIte] at hfa
          rw [← W.hr_a] at hfa
          refine ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun r hr hcond => ?_⟩
          obtain ⟨hcr_eq, hnot⟩ := hfa.2.2.2 _ (List.getElem_mem hr) hcond
          exact ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr) (hj := hra₁)).mp hcr_eq, hnot⟩)
      have hEndB := band_strand_endpoints crs₁ 1 nB W.r_d.val W.r_c.val hrd₁ hrc₁ W.hextB
        (fun r hr => by
          have hm := List.getElem_mem hr
          obtain ⟨_, _, s1, s2, s3, s4⟩ := hCrs₁Mem _ hm
          have ha := (W.hActive₁ _ hm).1 hMerge
          exact ⟨s1, s2, s3, s4,
            fun h => ⟨(ha.2.2.1 h).1, by have := (ha.2.2.1 h).2; omega⟩,
            fun h => ⟨(ha.2.2.2 h).1, by have := (ha.2.2.2 h).2; omega⟩⟩)
        (by
          have hfd := W.hFlankD
          simp only [hMerge, ↓reduceIte] at hfd
          rw [← W.hr_d] at hfd
          refine ⟨hfd.1, hfd.2.1, fun r hr hcond => ?_⟩
          obtain ⟨hcr_eq, hnot⟩ := hfd.2.2 _ (List.getElem_mem hr) hcond
          exact ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr) (hj := hrd₁)).mp hcr_eq, hnot⟩)
        (by
          have hfc := W.hFlankC
          simp only [hMerge, ↓reduceIte] at hfc
          rw [← W.hr_c] at hfc
          refine ⟨hfc.1, hfc.2.1, hfc.2.2.1, fun r hr hcond => ?_⟩
          obtain ⟨hcr_eq, hnot⟩ := hfc.2.2.2 _ (List.getElem_mem hr) hcond
          exact ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr) (hj := hrc₁)).mp hcr_eq, hnot⟩)
      refine ⟨psA, psB, bgPairs, hEndA.1, hEndB.1, ?_⟩
      rw [if_pos hMerge]
      refine ⟨?_, ?_, hEndA.2.1, hEndA.2.2, hEndB.2.1, hEndB.2.2⟩
      · dsimp only [polyDirPairs]
        have hL1 : polys₁.length = 2 + W.bgPolys.length := by simp [hPolys₁]; omega
        rw [hL1, List.range_add, List.flatMap_append, List.flatMap_map]
        have hr2 : List.range 2 = [0, 1] := rfl
        rw [hr2]
        simp [psA, psB, bgPairs, List.append_assoc]
      · dsimp only [polyDirPairs]
        have hL2 : polys₂.length = 1 + W.bgPolys.length := by simp [hPolys₂]; omega
        rw [hL2, List.range_add, List.flatMap_append, List.flatMap_map]
        have hr1 : List.range 1 = [0] := rfl
        rw [hr1]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hSplicePairs]
        congr 1
        apply List.flatMap_congr
        intro j hj
        rw [List.mem_range] at hj
        rw [hBg j hj]
    · 
      let psA := (compCrossingEvents crs₂ 0).map evPortPair
      let psB := (compCrossingEvents crs₂ 1).map evPortPair
      let bgPairs := (List.range W.bgPolys.length).flatMap (fun j =>
        cycArcPairs ((compCrossingEvents crs₂ (2 + j)).map evPortPair))
      have hSplice : compCrossingEvents crs₁ 0 =
          compCrossingEvents crs₂ 0 ++ (compCrossingEvents crs₂ 1).map (shiftEv (nA + mCD)) := by
        apply unified_block_splice crs₂ crs₁ nA (nA + mCD) hCrs₂Len.symm (by omega)
        intro r hr₂ hr₁
        have hcr₂ := hCrs₂At r hr₁ hr₂
        rw [hSplit] at hcr₂
        have hmem₁ := List.getElem_mem hr₁
        obtain ⟨_, _, hsU0, hsU1, hsO0, hsO1⟩ := hCrs₁Mem _ hmem₁
        have hAct := (W.hActive₁ _ hmem₁).2 hSplit
        have hU_cases : (crs₁[r]'hr₁).cU = 0 →
            ((1 ≤ (crs₁[r]'hr₁).kU ∧ (crs₁[r]'hr₁).kU < nA - 2) ∧
              (crs₂[r]'hr₂).cU = 0 ∧ (crs₂[r]'hr₂).kU = (crs₁[r]'hr₁).kU) ∨
            ((nA + mCD + 1 ≤ (crs₁[r]'hr₁).kU ∧ (crs₁[r]'hr₁).kU < nA + mCD + nB - 2) ∧
              (crs₂[r]'hr₂).cU = 1 ∧ (crs₂[r]'hr₂).kU = (crs₁[r]'hr₁).kU - (nA + mCD)) := by
          intro hc0
          rcases hAct.1 hc0 with hlo | hhi
          · left
            refine ⟨hlo, ?_⟩
            rw [hcr₂]; dsimp only [saddleMapCr]
            rw [slot_split, if_pos hc0, if_pos (by dsimp only [nA] at *; omega)]
            exact ⟨rfl, rfl⟩
          · right
            refine ⟨hhi, ?_⟩
            rw [hcr₂]; dsimp only [saddleMapCr]
            rw [slot_split, if_pos hc0, if_neg (by dsimp only [nA, mCD] at *; omega)]
            exact ⟨rfl, rfl⟩
        have hU_nz : (crs₁[r]'hr₁).cU ≠ 0 → 2 ≤ (crs₂[r]'hr₂).cU := by
          intro hne
          rw [hcr₂]; dsimp only [saddleMapCr]
          rw [slot_split, if_neg hne]
          omega
        have hO_cases : (crs₁[r]'hr₁).cO = 0 →
            ((1 ≤ (crs₁[r]'hr₁).kO ∧ (crs₁[r]'hr₁).kO < nA - 2) ∧
              (crs₂[r]'hr₂).cO = 0 ∧ (crs₂[r]'hr₂).kO = (crs₁[r]'hr₁).kO) ∨
            ((nA + mCD + 1 ≤ (crs₁[r]'hr₁).kO ∧ (crs₁[r]'hr₁).kO < nA + mCD + nB - 2) ∧
              (crs₂[r]'hr₂).cO = 1 ∧ (crs₂[r]'hr₂).kO = (crs₁[r]'hr₁).kO - (nA + mCD)) := by
          intro hc0
          rcases hAct.2 hc0 with hlo | hhi
          · left
            refine ⟨hlo, ?_⟩
            rw [hcr₂]; dsimp only [saddleMapCr]
            rw [slot_split, if_pos hc0, if_pos (by dsimp only [nA] at *; omega)]
            exact ⟨rfl, rfl⟩
          · right
            refine ⟨hhi, ?_⟩
            rw [hcr₂]; dsimp only [saddleMapCr]
            rw [slot_split, if_pos hc0, if_neg (by dsimp only [nA, mCD] at *; omega)]
            exact ⟨rfl, rfl⟩
        have hO_nz : (crs₁[r]'hr₁).cO ≠ 0 → 2 ≤ (crs₂[r]'hr₂).cO := by
          intro hne
          rw [hcr₂]; dsimp only [saddleMapCr]
          rw [slot_split, if_neg hne]
          omega
        have hs_eq : (crs₂[r]'hr₂).sU = (crs₁[r]'hr₁).sU ∧
            (crs₂[r]'hr₂).sO = (crs₁[r]'hr₁).sO ∧
            (crs₂[r]'hr₂).isPos = (crs₁[r]'hr₁).isPos := by
          rw [hcr₂]; exact ⟨rfl, rfl, rfl⟩
        refine ⟨hs_eq.1.symm, hs_eq.2.1.symm, hs_eq.2.2.symm,
          hs_eq.1 ▸ hsU0, hs_eq.1 ▸ hsU1, hs_eq.2.1 ▸ hsO0, hs_eq.2.1 ▸ hsO1,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro hc0
            rcases hU_cases hc0 with ⟨_, h, _⟩ | ⟨_, h, _⟩
            · exact Or.inl h
            · exact Or.inr h
          · intro h01
            by_contra hne
            have := hU_nz hne; omega
        · intro h20
          have hc0 : (crs₁[r]'hr₁).cU = 0 := by
            by_contra hne; have := hU_nz hne; omega
          rcases hU_cases hc0 with ⟨hlo, _, hk⟩ | ⟨_, h21, _⟩
          · exact ⟨hc0, hk.symm, by rw [hk]; exact hlo.2⟩
          · omega
        · intro h21
          have hc0 : (crs₁[r]'hr₁).cU = 0 := by
            by_contra hne; have := hU_nz hne; omega
          rcases hU_cases hc0 with ⟨_, h20, _⟩ | ⟨hhi, _, hk⟩
          · omega
          · dsimp only [nA, mCD] at hhi hk ⊢
            exact ⟨hc0, by omega, by omega⟩
        · constructor
          · intro hc0
            rcases hO_cases hc0 with ⟨_, h, _⟩ | ⟨_, h, _⟩
            · exact Or.inl h
            · exact Or.inr h
          · intro h01
            by_contra hne
            have := hO_nz hne; omega
        · intro h20
          have hc0 : (crs₁[r]'hr₁).cO = 0 := by
            by_contra hne; have := hO_nz hne; omega
          rcases hO_cases hc0 with ⟨hlo, _, hk⟩ | ⟨_, h21, _⟩
          · exact ⟨hc0, hk.symm, by rw [hk]; exact hlo.2⟩
          · omega
        · intro h21
          have hc0 : (crs₁[r]'hr₁).cO = 0 := by
            by_contra hne; have := hO_nz hne; omega
          rcases hO_cases hc0 with ⟨_, h20, _⟩ | ⟨hhi, _, hk⟩
          · omega
          · dsimp only [nA, mCD] at hhi hk ⊢
            exact ⟨hc0, by omega, by omega⟩
      have hSplicePairs : (compCrossingEvents crs₁ 0).map evPortPair = psA ++ psB := by
        rw [hSplice, List.map_append, List.map_map]
        rfl
      have hBg : ∀ j < W.bgPolys.length,
          compCrossingEvents crs₂ (2 + j) = compCrossingEvents crs₁ (1 + j) := by
        intro j _
        apply bg_comp_sync crs₁ crs₂ (1 + j) (2 + j) hCrs₂Len
        intro r hr₁ hr₂
        have hcr₂ := hCrs₂At r hr₁ hr₂
        rw [hSplit] at hcr₂
        rw [hcr₂]
        dsimp only [saddleMapCr]
        rw [slot_split, slot_split]
        refine ⟨?_, ?_, ?_, ?_⟩
        · split_ifs <;> dsimp only <;> omega
        · intro h; rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩
        · split_ifs <;> dsimp only <;> omega
        · intro h; rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
      
      have hSlot2_0 : ∀ (r : ℕ) (hr₁ : r < crs₁.length) (hr₂ : r < crs₂.length),
          (((crs₂[r]'hr₂).cU = 0 ↔ (crs₁[r]'hr₁).cU = 0 ∧ (crs₁[r]'hr₁).kU < nA) ∧
           ((crs₂[r]'hr₂).cU = 0 → (crs₂[r]'hr₂).kU = (crs₁[r]'hr₁).kU)) ∧
          (((crs₂[r]'hr₂).cO = 0 ↔ (crs₁[r]'hr₁).cO = 0 ∧ (crs₁[r]'hr₁).kO < nA) ∧
           ((crs₂[r]'hr₂).cO = 0 → (crs₂[r]'hr₂).kO = (crs₁[r]'hr₁).kO)) := by
        intro r hr₁ hr₂
        have hcr₂ := hCrs₂At r hr₁ hr₂
        rw [hSplit] at hcr₂
        rw [hcr₂]
        dsimp only [saddleMapCr, nA]
        rw [slot_split, slot_split]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · by_cases hc0 : (crs₁[r]'hr₁).cU = 0 <;>
            by_cases hlt : (crs₁[r]'hr₁).kU < W.extA.length <;>
            simp [hc0, hlt]
        · intro h
          by_cases hc0 : (crs₁[r]'hr₁).cU = 0 <;>
            by_cases hlt : (crs₁[r]'hr₁).kU < W.extA.length <;>
            simp [hc0, hlt] at h ⊢
        · by_cases hc0 : (crs₁[r]'hr₁).cO = 0 <;>
            by_cases hlt : (crs₁[r]'hr₁).kO < W.extA.length <;>
            simp [hc0, hlt]
        · intro h
          by_cases hc0 : (crs₁[r]'hr₁).cO = 0 <;>
            by_cases hlt : (crs₁[r]'hr₁).kO < W.extA.length <;>
            simp [hc0, hlt] at h ⊢
      have hSlot2_1 : ∀ (r : ℕ) (hr₁ : r < crs₁.length) (hr₂ : r < crs₂.length),
          (((crs₂[r]'hr₂).cU = 1 ↔ (crs₁[r]'hr₁).cU = 0 ∧ ¬ ((crs₁[r]'hr₁).kU < nA)) ∧
           ((crs₂[r]'hr₂).cU = 1 →
             (crs₁[r]'hr₁).kU = nA + mCD + (crs₂[r]'hr₂).kU ∧
             1 ≤ (crs₂[r]'hr₂).kU ∧ (crs₂[r]'hr₂).kU ≤ nB - 3)) ∧
          (((crs₂[r]'hr₂).cO = 1 ↔ (crs₁[r]'hr₁).cO = 0 ∧ ¬ ((crs₁[r]'hr₁).kO < nA)) ∧
           ((crs₂[r]'hr₂).cO = 1 →
             (crs₁[r]'hr₁).kO = nA + mCD + (crs₂[r]'hr₂).kO ∧
             1 ≤ (crs₂[r]'hr₂).kO ∧ (crs₂[r]'hr₂).kO ≤ nB - 3)) := by
        intro r hr₁ hr₂
        have hAct := (W.hActive₁ _ (List.getElem_mem hr₁)).2 hSplit
        have hcr₂ := hCrs₂At r hr₁ hr₂
        rw [hSplit] at hcr₂
        rw [hcr₂]
        dsimp only [saddleMapCr, nA, nB, mCD] at hAct ⊢
        rw [slot_split, slot_split]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · by_cases hc0 : (crs₁[r]'hr₁).cU = 0 <;>
            by_cases hlt : (crs₁[r]'hr₁).kU < W.extA.length <;>
            simp [hc0, hlt]
        · intro h
          by_cases hc0 : (crs₁[r]'hr₁).cU = 0
          · by_cases hlt : (crs₁[r]'hr₁).kU < W.extA.length
            · simp [hc0, hlt] at h
            · simp only [hc0, hlt, ↓reduceIte] at h ⊢
              rcases hAct.1 hc0 with hlo | hhi <;> omega
          · simp [hc0] at h
        · by_cases hc0 : (crs₁[r]'hr₁).cO = 0 <;>
            by_cases hlt : (crs₁[r]'hr₁).kO < W.extA.length <;>
            simp [hc0, hlt]
        · intro h
          by_cases hc0 : (crs₁[r]'hr₁).cO = 0
          · by_cases hlt : (crs₁[r]'hr₁).kO < W.extA.length
            · simp [hc0, hlt] at h
            · simp only [hc0, hlt, ↓reduceIte] at h ⊢
              rcases hAct.2 hc0 with hlo | hhi <;> omega
          · simp [hc0] at h
      have hrb₂ : W.r_b.val < crs₂.length := by omega
      have hrc₂ : W.r_c.val < crs₂.length := by omega
      have hrd₂ : W.r_d.val < crs₂.length := by omega
      have hra₂ : W.r_a.val < crs₂.length := by omega
      have hEndA := band_strand_endpoints crs₂ 0 nA W.r_b.val W.r_c.val hrb₂ hrc₂ W.hextA
        (fun r hr₂ => by
          have hr₁ : r < crs₁.length := by omega
          have hm := List.getElem_mem hr₁
          obtain ⟨_, _, s1, s2, s3, s4⟩ := hCrs₁Mem _ hm
          have ha := (W.hActive₁ _ hm).2 hSplit
          obtain ⟨⟨hu_iff, hu_k⟩, ⟨ho_iff, ho_k⟩⟩ := hSlot2_0 r hr₁ hr₂
          have hcr₂ := hCrs₂At r hr₁ hr₂
          dsimp only [nA, nB, mCD] at ha hu_iff hu_k ho_iff ho_k ⊢
          refine ⟨by rw [hcr₂]; exact s1, by rw [hcr₂]; exact s2,
                  by rw [hcr₂]; exact s3, by rw [hcr₂]; exact s4, ?_, ?_⟩
          · intro hu
            obtain ⟨hc0, hlt⟩ := hu_iff.mp hu
            rcases ha.1 hc0 with hlo | hhi <;> have := hu_k hu <;> omega
          · intro ho
            obtain ⟨hc0, hlt⟩ := ho_iff.mp ho
            rcases ha.2 hc0 with hlo | hhi <;> have := ho_k ho <;> omega)
        (by
          have hfb := W.hFlankB
          rw [← hr_b₁] at hfb
          obtain ⟨⟨hu_b, hu_bk⟩, _⟩ := hSlot2_0 W.r_b.val hrb₁ hrb₂
          have h7 := W.hextA
          dsimp only [nA] at hu_b ⊢
          have hb_cU : (crs₂[W.r_b.val]'hrb₂).cU = 0 := hu_b.mpr ⟨hfb.1, by have := hfb.2.1; omega⟩
          refine ⟨hb_cU, (hu_bk hb_cU).trans hfb.2.1, fun r hr₂ hcond => ?_⟩
          have hr₁ : r < crs₁.length := by omega
          obtain ⟨⟨hu_iff, hu_k⟩, ⟨ho_iff, ho_k⟩⟩ := hSlot2_0 r hr₁ hr₂
          have hcond₁ : ((crs₁[r]'hr₁).cU = 0 ∧ (crs₁[r]'hr₁).kU = 1) ∨
              ((crs₁[r]'hr₁).cO = 0 ∧ (crs₁[r]'hr₁).kO = 1) := by
            rcases hcond with ⟨hu, hk⟩ | ⟨ho, hk⟩
            · exact Or.inl ⟨(hu_iff.mp hu).1, (hu_k hu).symm.trans hk⟩
            · exact Or.inr ⟨(ho_iff.mp ho).1, (ho_k ho).symm.trans hk⟩
          obtain ⟨hcr_eq, hnot⟩ := hfb.2.2 _ (List.getElem_mem hr₁) hcond₁
          refine ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr₁) (hj := hrb₁)).mp hcr_eq, ?_⟩
          rintro ⟨ho, hk⟩
          exact hnot ⟨(ho_iff.mp ho).1, (ho_k ho).symm.trans hk⟩)
        (by
          have hfc := W.hFlankC
          simp only [hSplit, Bool.false_eq_true, ↓reduceIte] at hfc
          rw [← hr_c₁] at hfc
          obtain ⟨_, ⟨ho_c, ho_ck⟩⟩ := hSlot2_0 W.r_c.val hrc₁ hrc₂
          have h7 := W.hextA
          dsimp only [nA] at ho_c ho_ck ⊢
          have hc_cO : (crs₂[W.r_c.val]'hrc₂).cO = 0 := ho_c.mpr ⟨hfc.1, by have := hfc.2.1; omega⟩
          have hc_pos : (crs₂[W.r_c.val]'hrc₂).isPos = true := by
            rw [hCrs₂At W.r_c.val hrc₁ hrc₂]; exact hfc.2.2.1
          refine ⟨hc_cO, (ho_ck hc_cO).trans hfc.2.1, hc_pos, fun r hr₂ hcond => ?_⟩
          have hr₁ : r < crs₁.length := by omega
          obtain ⟨⟨hu_iff, hu_k⟩, ⟨ho_iff, ho_k⟩⟩ := hSlot2_0 r hr₁ hr₂
          dsimp only [nA] at hu_iff hu_k ho_iff ho_k
          have hcond₁ : ((crs₁[r]'hr₁).cU = 0 ∧ (crs₁[r]'hr₁).kU = W.extA.length - 3) ∨
              ((crs₁[r]'hr₁).cO = 0 ∧ (crs₁[r]'hr₁).kO = W.extA.length - 3) := by
            rcases hcond with ⟨hu, hk⟩ | ⟨ho, hk⟩
            · exact Or.inl ⟨(hu_iff.mp hu).1, (hu_k hu).symm.trans hk⟩
            · exact Or.inr ⟨(ho_iff.mp ho).1, (ho_k ho).symm.trans hk⟩
          obtain ⟨hcr_eq, hnot⟩ := hfc.2.2.2 _ (List.getElem_mem hr₁) hcond₁
          refine ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr₁) (hj := hrc₁)).mp hcr_eq, ?_⟩
          rintro ⟨hu, hk⟩
          exact hnot ⟨(hu_iff.mp hu).1, (hu_k hu).symm.trans hk⟩)
      have hEndB := band_strand_endpoints crs₂ 1 nB W.r_d.val W.r_a.val hrd₂ hra₂ W.hextB
        (fun r hr₂ => by
          have hr₁ : r < crs₁.length := by omega
          have hm := List.getElem_mem hr₁
          obtain ⟨_, _, s1, s2, s3, s4⟩ := hCrs₁Mem _ hm
          obtain ⟨⟨_, hu_k⟩, ⟨_, ho_k⟩⟩ := hSlot2_1 r hr₁ hr₂
          have hcr₂ := hCrs₂At r hr₁ hr₂
          exact ⟨by rw [hcr₂]; exact s1, by rw [hcr₂]; exact s2,
                 by rw [hcr₂]; exact s3, by rw [hcr₂]; exact s4,
                 fun hu => (hu_k hu).2, fun ho => (ho_k ho).2⟩)
        (by
          have hfd := W.hFlankD
          simp only [hSplit, Bool.false_eq_true, ↓reduceIte] at hfd
          rw [← hr_d₁] at hfd
          obtain ⟨⟨hu_d, hu_dk⟩, _⟩ := hSlot2_1 W.r_d.val hrd₁ hrd₂
          dsimp only [nA, mCD] at hu_d hu_dk ⊢
          have hd_cU : (crs₂[W.r_d.val]'hrd₂).cU = 1 := hu_d.mpr ⟨hfd.1, by have := hfd.2.1; omega⟩
          have hd_kU : (crs₂[W.r_d.val]'hrd₂).kU = 1 := by
            have := (hu_dk hd_cU).1; have := hfd.2.1; omega
          refine ⟨hd_cU, hd_kU, fun r hr₂ hcond => ?_⟩
          have hr₁ : r < crs₁.length := by omega
          obtain ⟨⟨hu_iff, hu_k⟩, ⟨ho_iff, ho_k⟩⟩ := hSlot2_1 r hr₁ hr₂
          dsimp only [nA, mCD] at hu_iff hu_k ho_iff ho_k
          have hcond₁ : ((crs₁[r]'hr₁).cU = 0 ∧ (crs₁[r]'hr₁).kU = W.extA.length + W.chCD.length + 1) ∨
              ((crs₁[r]'hr₁).cO = 0 ∧ (crs₁[r]'hr₁).kO = W.extA.length + W.chCD.length + 1) := by
            rcases hcond with ⟨hu, hk⟩ | ⟨ho, hk⟩
            · exact Or.inl ⟨(hu_iff.mp hu).1, by have := (hu_k hu).1; omega⟩
            · exact Or.inr ⟨(ho_iff.mp ho).1, by have := (ho_k ho).1; omega⟩
          obtain ⟨hcr_eq, hnot⟩ := hfd.2.2 _ (List.getElem_mem hr₁) hcond₁
          refine ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr₁) (hj := hrd₁)).mp hcr_eq, ?_⟩
          rintro ⟨ho, hk⟩
          exact hnot ⟨(ho_iff.mp ho).1, by have := (ho_k ho).1; omega⟩)
        (by
          have hfa := W.hFlankA
          simp only [hSplit, Bool.false_eq_true, ↓reduceIte] at hfa
          rw [← hr_a₁] at hfa
          obtain ⟨_, ⟨ho_a, ho_ak⟩⟩ := hSlot2_1 W.r_a.val hra₁ hra₂
          have h7B := W.hextB
          dsimp only [nA, nB, mCD] at ho_a ho_ak ⊢
          have ha_cO : (crs₂[W.r_a.val]'hra₂).cO = 1 := ho_a.mpr ⟨hfa.1, by have := hfa.2.1; omega⟩
          have ha_kO : (crs₂[W.r_a.val]'hra₂).kO = W.extB.length - 3 := by
            have := (ho_ak ha_cO).1; have := hfa.2.1; omega
          have ha_pos : (crs₂[W.r_a.val]'hra₂).isPos = true := by
            rw [hCrs₂At W.r_a.val hra₁ hra₂]; exact hfa.2.2.1
          refine ⟨ha_cO, ha_kO, ha_pos, fun r hr₂ hcond => ?_⟩
          have hr₁ : r < crs₁.length := by omega
          obtain ⟨⟨hu_iff, hu_k⟩, ⟨ho_iff, ho_k⟩⟩ := hSlot2_1 r hr₁ hr₂
          dsimp only [nA, nB, mCD] at hu_iff hu_k ho_iff ho_k
          have hcond₁ : ((crs₁[r]'hr₁).cU = 0 ∧ (crs₁[r]'hr₁).kU = W.extA.length + W.chCD.length + W.extB.length - 3) ∨
              ((crs₁[r]'hr₁).cO = 0 ∧ (crs₁[r]'hr₁).kO = W.extA.length + W.chCD.length + W.extB.length - 3) := by
            rcases hcond with ⟨hu, hk⟩ | ⟨ho, hk⟩
            · exact Or.inl ⟨(hu_iff.mp hu).1, by have := (hu_k hu).1; omega⟩
            · exact Or.inr ⟨(ho_iff.mp ho).1, by have := (ho_k ho).1; omega⟩
          obtain ⟨hcr_eq, hnot⟩ := hfa.2.2.2 _ (List.getElem_mem hr₁) hcond₁
          refine ⟨(hCrs₁Nd.getElem_inj_iff (hi := hr₁) (hj := hra₁)).mp hcr_eq, ?_⟩
          rintro ⟨hu, hk⟩
          exact hnot ⟨(hu_iff.mp hu).1, by have := (hu_k hu).1; omega⟩)
      refine ⟨psA, psB, bgPairs, hEndA.1, hEndB.1, ?_⟩
      rw [if_neg (by rw [hSplit]; exact Bool.false_ne_true)]
      refine ⟨?_, ?_, hEndA.2.1, hEndA.2.2, hEndB.2.1, hEndB.2.2⟩
      · dsimp only [polyDirPairs]
        have hL1 : polys₁.length = 1 + W.bgPolys.length := by simp [hPolys₁]; omega
        rw [hL1, List.range_add, List.flatMap_append, List.flatMap_map]
        have hr1 : List.range 1 = [0] := rfl
        rw [hr1]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hSplicePairs]
        congr 1
        apply List.flatMap_congr
        intro j hj
        rw [List.mem_range] at hj
        rw [hBg j hj]
      · dsimp only [polyDirPairs]
        have hL2 : polys₂.length = 2 + W.bgPolys.length := by simp [hPolys₂]; omega
        rw [hL2, List.range_add, List.flatMap_append, List.flatMap_map]
        have hr2 : List.range 2 = [0, 1] := rfl
        rw [hr2]
        simp [psA, psB, bgPairs, List.append_assoc]

  
  
  
  let flatPorts : List (ℕ × ℕ) → List ℕ :=
    fun ps => ps.flatMap (fun e => [e.1, e.2])

  have flatPorts_len_get : ∀ (ps : List (ℕ × ℕ)),
      (flatPorts ps).length = 2 * ps.length ∧
      ∀ (m : ℕ) (hm : m < (flatPorts ps).length),
        (flatPorts ps)[m]'hm =
          if m % 2 = 0 then (ps.getD (m / 2) (0, 0)).1 else (ps.getD (m / 2) (0, 0)).2 := by
    intro ps
    induction ps with
    | nil => simp [flatPorts]
    | cons hd tl ih =>
        have hcons_len : (flatPorts (hd :: tl)).length = 2 + (flatPorts tl).length := by
          dsimp only [flatPorts]
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        intro m hm
        rcases m with _ | _ | m'
        · simp [flatPorts]
        · simp [flatPorts]
        · have hm' : m' < (flatPorts tl).length := by omega
          have hstep : (flatPorts (hd :: tl))[m' + 2]'hm = (flatPorts tl)[m']'hm' := by
            simp [flatPorts]
          rw [hstep, ih.2 m' hm']
          have hmod : (m' + 2) % 2 = m' % 2 := Nat.add_mod_right m' 2
          have hdiv : (m' + 2) / 2 = m' / 2 + 1 := by omega
          rw [hmod, hdiv]
          rfl

  let crossingSlot : Crossing → ℕ → ℕ :=
    fun c j => match j with | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | _ => c.2.2.2.1

  have crossing_ext : ∀ (c₁ c₂ : Crossing),
      crossingSlot c₁ 0 = crossingSlot c₂ 0 →
      crossingSlot c₁ 1 = crossingSlot c₂ 1 →
      crossingSlot c₁ 2 = crossingSlot c₂ 2 →
      crossingSlot c₁ 3 = crossingSlot c₂ 3 →
      c₁.2.2.2.2 = c₂.2.2.2.2 →
      c₁ = c₂ := by
    rintro ⟨a₁, b₁, d₁, e₁, f₁⟩ ⟨a₂, b₂, d₂, e₂, f₂⟩ h0 h1 h2 h3 h4
    dsimp only [crossingSlot] at h0 h1 h2 h3 h4
    subst h0 h1 h2 h3 h4
    rfl

  have diagramAllArcsFlat_len_getD : ∀ (D : PlanarDiagram),
      (diagramAllArcsFlat D).length = 4 * D.length ∧
      ∀ (p : ℕ) (hp : p < 4 * D.length),
        (diagramAllArcsFlat D).getD p 0 = crossingSlot (D[p / 4]'(by omega)) (p % 4) := by
    intro D
    induction D with
    | nil =>
        refine ⟨rfl, ?_⟩
        intro p hp; simp at hp
    | cons c tl ih =>
        have hlen : (diagramAllArcsFlat (c :: tl)).length = 4 * (c :: tl).length := by
          unfold diagramAllArcsFlat
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
          have := ih.1
          unfold diagramAllArcsFlat at this
          omega
        refine ⟨hlen, ?_⟩
        intro p hp
        have hpL : p < (diagramAllArcsFlat (c :: tl)).length := by omega
        rw [List.getD_eq_getElem _ _ hpL]
        rcases p with _ | _ | _ | _ | p'
        · rfl
        · rfl
        · rfl
        · rfl
        · have hp' : p' < 4 * tl.length := by simp only [List.length_cons] at hp; omega
          have hp'L : p' < (diagramAllArcsFlat tl).length := by omega
          have htail : (diagramAllArcsFlat (c :: tl))[p' + 4]'hpL =
              (diagramAllArcsFlat tl)[p']'hp'L := by
            simp [diagramAllArcsFlat]
          rw [htail, ← List.getD_eq_getElem _ _ hp'L, ih.2 p' hp']
          have hdiv : (p' + 4) / 4 = p' / 4 + 1 := by omega
          have hmod : (p' + 4) % 4 = p' % 4 := Nat.add_mod_right p' 4
          simp only [hdiv, hmod, List.getElem_cons_succ]

  have setDiagramPort_spec : ∀ (D : PlanarDiagram) (q a : ℕ),
      q < 4 * D.length →
      (setDiagramPort D q a).length = D.length ∧
      ∀ (r : ℕ) (hr : r < D.length) (hr' : r < (setDiagramPort D q a).length),
        ((setDiagramPort D q a)[r]'hr').2.2.2.2 = (D[r]'hr).2.2.2.2 ∧
        ∀ j < 4,
          crossingSlot ((setDiagramPort D q a)[r]'hr') j =
            if 4 * r + j = q then a else crossingSlot (D[r]'hr) j := by
    intro D q a hq
    have hq_div : q / 4 < D.length := by omega
    have hlen : (setDiagramPort D q a).length = D.length := by
      unfold setDiagramPort
      simp [hq_div]
    refine ⟨hlen, ?_⟩
    intro r hr hr'
    unfold setDiagramPort
    simp only [hq_div, ↓reduceDIte]
    by_cases hreq : r = q / 4
    · subst hreq
      rw [List.getElem_set_self]
      have hqm : q % 4 < 4 := Nat.mod_lt q (by omega)
      refine ⟨?_, ?_⟩
      · interval_cases hq4 : q % 4 <;> rfl
      · intro j hj
        have hij : (4 * (q / 4) + j = q) ↔ j = q % 4 := by omega
        simp only [hij]
        interval_cases hq4 : q % 4 <;> interval_cases j <;> rfl
    · rw [List.getElem_set_ne (Ne.symm hreq)]
      refine ⟨rfl, ?_⟩
      intro j hj
      have hne : 4 * r + j ≠ q := by omega
      rw [if_neg hne]

  have two_arc_target_swap_crossings_eq : ∀ (posFlags : List Bool)
      (dirPairs₁ dirPairs₂ : List (ℕ × ℕ)) (idxA idxB pA pB qA qB : ℕ),
      (flatPorts dirPairs₁).Perm (List.range (4 * posFlags.length)) →
      dirPairs₂.length = dirPairs₁.length →
      idxA < dirPairs₁.length →
      idxB < dirPairs₁.length →
      idxA ≠ idxB →
      dirPairs₁.getD idxA (0, 0) = (pA, qA) →
      dirPairs₂.getD idxA (0, 0) = (pA, qB) →
      dirPairs₁.getD idxB (0, 0) = (pB, qB) →
      dirPairs₂.getD idxB (0, 0) = (pB, qA) →
      (∀ k < dirPairs₁.length, k ≠ idxA → k ≠ idxB →
        dirPairs₂.getD k (0, 0) = dirPairs₁.getD k (0, 0)) →
      let D₁ := crossingsFromPairs posFlags dirPairs₁
      let aA := (diagramAllArcsFlat D₁).getD pA 0
      let aB := (diagramAllArcsFlat D₁).getD pB 0
      setDiagramPort (setDiagramPort D₁ (sigmaArcFlat D₁ pA) aB) (sigmaArcFlat D₁ pB) aA =
        crossingsFromPairs posFlags dirPairs₂ := by
    intro posFlags dirPairs₁ dirPairs₂ idxA idxB pA pB qA qB
      hPerm₁ hPairLen hIdxA hIdxB hIdxNe hA₁ hA₂ hB₁ hB₂ hOther
    dsimp only
    set n := posFlags.length
    set fp := flatPorts dirPairs₁
    obtain ⟨hfp_len_eq, hfp_get⟩ := flatPorts_len_get dirPairs₁
    change fp.length = 2 * dirPairs₁.length at hfp_len_eq
    have hfp_len : fp.length = 4 * n := by
      have := hPerm₁.length_eq
      simpa [fp] using this
    have hdp₁_len : dirPairs₁.length = 2 * n := by omega
    have hfp_nd : fp.Nodup := hPerm₁.nodup_iff.mpr List.nodup_range
    have hfp_mem : ∀ q : ℕ, q ∈ fp ↔ q < 4 * n :=
      fun q => hPerm₁.mem_iff.trans List.mem_range
    have hfp_even : ∀ (k : ℕ) (hk : 2 * k < fp.length),
        fp[2 * k]'hk = (dirPairs₁.getD k (0, 0)).1 := by
      intro k hk
      rw [hfp_get (2 * k) hk]
      have hm : (2 * k) % 2 = 0 := by omega
      have hd : (2 * k) / 2 = k := by omega
      rw [if_pos hm, hd]
    have hfp_odd : ∀ (k : ℕ) (hk : 2 * k + 1 < fp.length),
        fp[2 * k + 1]'hk = (dirPairs₁.getD k (0, 0)).2 := by
      intro k hk
      rw [hfp_get (2 * k + 1) hk]
      have hm : (2 * k + 1) % 2 ≠ 0 := by omega
      have hd : (2 * k + 1) / 2 = k := by omega
      rw [if_neg hm, hd]
    have hiA0 : 2 * idxA < fp.length := by omega
    have hiA1 : 2 * idxA + 1 < fp.length := by omega
    have hiB0 : 2 * idxB < fp.length := by omega
    have hiB1 : 2 * idxB + 1 < fp.length := by omega
    have hfp_pA : fp[2 * idxA]'hiA0 = pA := by rw [hfp_even idxA hiA0, hA₁]
    have hfp_qA : fp[2 * idxA + 1]'hiA1 = qA := by rw [hfp_odd idxA hiA1, hA₁]
    have hfp_pB : fp[2 * idxB]'hiB0 = pB := by rw [hfp_even idxB hiB0, hB₁]
    have hfp_qB : fp[2 * idxB + 1]'hiB1 = qB := by rw [hfp_odd idxB hiB1, hB₁]
    have hpA_lt : pA < 4 * n := (hfp_mem pA).mp (hfp_pA ▸ List.getElem_mem hiA0)
    have hqA_lt : qA < 4 * n := (hfp_mem qA).mp (hfp_qA ▸ List.getElem_mem hiA1)
    have hpB_lt : pB < 4 * n := (hfp_mem pB).mp (hfp_pB ▸ List.getElem_mem hiB0)
    have hqB_lt : qB < 4 * n := (hfp_mem qB).mp (hfp_qB ▸ List.getElem_mem hiB1)
    have hpA_ne_qA : pA ≠ qA := fun h => by
      have := (hfp_nd.getElem_inj_iff (hi := hiA0) (hj := hiA1)).mp (hfp_pA.trans (h.trans hfp_qA.symm))
      omega
    have hpB_ne_qB : pB ≠ qB := fun h => by
      have := (hfp_nd.getElem_inj_iff (hi := hiB0) (hj := hiB1)).mp (hfp_pB.trans (h.trans hfp_qB.symm))
      omega
    have hqA_ne_qB : qA ≠ qB := fun h => by
      have := (hfp_nd.getElem_inj_iff (hi := hiA1) (hj := hiB1)).mp (hfp_qA.trans (h.trans hfp_qB.symm))
      omega
    have hpB_ne_qB' : pB ≠ qB := hpB_ne_qB
    have hpA_ne_qB : pA ≠ qB := fun h => by
      have := (hfp_nd.getElem_inj_iff (hi := hiA0) (hj := hiB1)).mp (hfp_pA.trans (h.trans hfp_qB.symm))
      omega
    have hpB_ne_qA : pB ≠ qA := fun h => by
      have := (hfp_nd.getElem_inj_iff (hi := hiB0) (hj := hiA1)).mp (hfp_pB.trans (h.trans hfp_qA.symm))
      omega
    
    let inPair : (ℕ × ℕ) → ℕ → Bool := fun e p => (e.1 == p) || (e.2 == p)
    have hInPair₁_at : ∀ (m : ℕ) (hm : m < fp.length) (k : ℕ),
        k < dirPairs₁.length →
        (inPair (dirPairs₁.getD k (0, 0)) (fp[m]'hm) = true ↔ k = m / 2) := by
      intro m hm k hk
      dsimp only [inPair]
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
      have hk0 : 2 * k < fp.length := by omega
      have hk1 : 2 * k + 1 < fp.length := by omega
      rw [← hfp_even k hk0, ← hfp_odd k hk1,
          hfp_nd.getElem_inj_iff (hi := hk0) (hj := hm),
          hfp_nd.getElem_inj_iff (hi := hk1) (hj := hm)]
      omega
    have hPort₁_at : ∀ (m : ℕ) (hm : m < fp.length),
        portArcFromPairs dirPairs₁ (fp[m]'hm) = m / 2 + 1 := by
      intro m hm
      dsimp only [portArcFromPairs]
      have hm2 : m / 2 < dirPairs₁.length := by omega
      rw [find_unique_range dirPairs₁.length (m / 2) _ hm2 (fun k hk => hInPair₁_at m hm k hk)]
    have hPort₁_pA : portArcFromPairs dirPairs₁ pA = idxA + 1 := by
      rw [← hfp_pA, hPort₁_at (2 * idxA) hiA0]
      omega
    have hPort₁_pB : portArcFromPairs dirPairs₁ pB = idxB + 1 := by
      rw [← hfp_pB, hPort₁_at (2 * idxB) hiB0]
      omega
    have hPort₁_idx_iff : ∀ (idx : ℕ) (h0 : 2 * idx < fp.length) (h1 : 2 * idx + 1 < fp.length)
        (q : ℕ), q < 4 * n →
        (portArcFromPairs dirPairs₁ q = idx + 1 ↔ q = fp[2 * idx]'h0 ∨ q = fp[2 * idx + 1]'h1) := by
      intro idx h0 h1 q hq
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((hfp_mem q).mpr hq)
      rw [hPort₁_at m hm, hfp_nd.getElem_inj_iff (hi := hm) (hj := h0),
          hfp_nd.getElem_inj_iff (hi := hm) (hj := h1)]
      omega
    
    have hPort₂_qB : portArcFromPairs dirPairs₂ qB = idxA + 1 := by
      dsimp only [portArcFromPairs]
      rw [find_unique_range dirPairs₂.length idxA _ (by omega)]
      intro k hk
      rw [hPairLen] at hk
      change inPair (dirPairs₂.getD k (0, 0)) qB = true ↔ k = idxA
      by_cases hkA : k = idxA
      · subst hkA; rw [hA₂]; simp [inPair]
      · by_cases hkB : k = idxB
        · subst hkB
          rw [hB₂]
          simp only [inPair, Bool.or_eq_true, beq_iff_eq, hkA, iff_false, not_or]
          exact ⟨hpB_ne_qB', hqA_ne_qB⟩
        · rw [hOther k hk hkA hkB, ← hfp_qB, hInPair₁_at (2 * idxB + 1) hiB1 k hk]
          omega
    have hPort₂_qA : portArcFromPairs dirPairs₂ qA = idxB + 1 := by
      dsimp only [portArcFromPairs]
      rw [find_unique_range dirPairs₂.length idxB _ (by omega)]
      intro k hk
      rw [hPairLen] at hk
      change inPair (dirPairs₂.getD k (0, 0)) qA = true ↔ k = idxB
      by_cases hkB : k = idxB
      · subst hkB; rw [hB₂]; simp [inPair]
      · by_cases hkA : k = idxA
        · subst hkA
          rw [hA₂]
          simp only [inPair, Bool.or_eq_true, beq_iff_eq, hkB, iff_false, not_or]
          exact ⟨hpA_ne_qA, hqA_ne_qB.symm⟩
        · rw [hOther k hk hkA hkB, ← hfp_qA, hInPair₁_at (2 * idxA + 1) hiA1 k hk]
          omega
    have hPort₂_other : ∀ p < 4 * n, p ≠ qB → p ≠ qA →
        portArcFromPairs dirPairs₂ p = portArcFromPairs dirPairs₁ p := by
      intro p _ hneB hneA
      dsimp only [portArcFromPairs]
      have hfc : (List.range dirPairs₂.length).find? (fun k =>
            let e := dirPairs₂.getD k (0, 0); (e.1 == p) || (e.2 == p)) =
          (List.range dirPairs₁.length).find? (fun k =>
            let e := dirPairs₁.getD k (0, 0); (e.1 == p) || (e.2 == p)) := by
        rw [hPairLen]
        apply find_congr
        intro k hk
        rw [List.mem_range] at hk
        by_cases hkA : k = idxA
        · subst hkA
          dsimp only
          rw [hA₁, hA₂]
          simp [beq_false_of_ne hneA.symm, beq_false_of_ne hneB.symm]
        · by_cases hkB : k = idxB
          · subst hkB
            dsimp only
            rw [hB₁, hB₂]
            simp [beq_false_of_ne hneA.symm, beq_false_of_ne hneB.symm]
          · dsimp only
            rw [hOther k hk hkA hkB]
      rw [hfc]
    
    set D₁ := crossingsFromPairs posFlags dirPairs₁
    have hD₁_len : D₁.length = n := by simp [D₁, crossingsFromPairs, n]
    have hCrFromPairs_slot : ∀ (dp : List (ℕ × ℕ)) (r : ℕ)
        (hr : r < (crossingsFromPairs posFlags dp).length) (j : ℕ),
        j < 4 → crossingSlot ((crossingsFromPairs posFlags dp)[r]'hr) j =
          portArcFromPairs dp (4 * r + j) := by
      intro dp r hr j hj
      dsimp only [crossingsFromPairs]
      simp only [List.getElem_map, List.getElem_range]
      interval_cases j <;> simp [crossingSlot]
    have hD₁_arc : ∀ p < 4 * n, (diagramAllArcsFlat D₁).getD p 0 = portArcFromPairs dirPairs₁ p := by
      intro p hp
      have hpD : p < 4 * D₁.length := by omega
      have hp4 : p / 4 < (crossingsFromPairs posFlags dirPairs₁).length := by
        change p / 4 < D₁.length
        omega
      rw [(diagramAllArcsFlat_len_getD D₁).2 p hpD,
          hCrFromPairs_slot dirPairs₁ (p / 4) hp4 (p % 4) (Nat.mod_lt p (by omega))]
      have hdm : 4 * (p / 4) + p % 4 = p := Nat.div_add_mod p 4
      rw [hdm]
    have haA : (diagramAllArcsFlat D₁).getD pA 0 = idxA + 1 :=
      (hD₁_arc pA hpA_lt).trans hPort₁_pA
    have haB : (diagramAllArcsFlat D₁).getD pB 0 = idxB + 1 :=
      (hD₁_arc pB hpB_lt).trans hPort₁_pB
    have hSigA : sigmaArcFlat D₁ pA = qA := by
      unfold sigmaArcFlat
      dsimp only
      rw [haA, hD₁_len]
      rw [find_unique_range (4 * n) qA _ hqA_lt]
      intro q hq
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, hD₁_arc q hq,
          hPort₁_idx_iff idxA hiA0 hiA1 q hq, hfp_pA, hfp_qA]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact False.elim (hne rfl)
        · rfl
      · rintro rfl
        exact ⟨hpA_ne_qA.symm, Or.inr rfl⟩
    have hSigB : sigmaArcFlat D₁ pB = qB := by
      unfold sigmaArcFlat
      dsimp only
      rw [haB, hD₁_len]
      rw [find_unique_range (4 * n) qB _ hqB_lt]
      intro q hq
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, hD₁_arc q hq,
          hPort₁_idx_iff idxB hiB0 hiB1 q hq, hfp_pB, hfp_qB]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact False.elim (hne rfl)
        · rfl
      · rintro rfl
        exact ⟨hpB_ne_qB.symm, Or.inr rfl⟩
    rw [haA, haB, hSigA, hSigB]
    obtain ⟨hD'_len, hD'_spec⟩ := setDiagramPort_spec D₁ qA (idxB + 1) (by omega)
    obtain ⟨hD''_len, hD''_spec⟩ :=
      setDiagramPort_spec (setDiagramPort D₁ qA (idxB + 1)) qB (idxA + 1) (by omega)
    have hD₂_len : (crossingsFromPairs posFlags dirPairs₂).length = n := by
      simp [crossingsFromPairs, n]
    apply List.ext_getElem (by omega)
    intro r hrL hrR
    have hr_n : r < n := by omega
    have hr₁ : r < D₁.length := by omega
    have hr' : r < (setDiagramPort D₁ qA (idxB + 1)).length := by omega
    obtain ⟨hSign', hSlot'⟩ := hD'_spec r hr₁ hr'
    obtain ⟨hSign'', hSlot''⟩ := hD''_spec r hr' hrL
    apply crossing_ext
    · have h0 := (hSlot'' 0 (by omega)).trans (by rw [hSlot' 0 (by omega)])
      rw [h0, hCrFromPairs_slot dirPairs₁ r hr₁ 0 (by omega),
          hCrFromPairs_slot dirPairs₂ r hrR 0 (by omega)]
      by_cases hB : 4 * r + 0 = qB
      · rw [if_pos hB, hB, hPort₂_qB]
      · rw [if_neg hB]
        by_cases hA : 4 * r + 0 = qA
        · rw [if_pos hA, hA, hPort₂_qA]
        · rw [if_neg hA, hPort₂_other (4 * r + 0) (by omega) hB hA]
    · have h1 := (hSlot'' 1 (by omega)).trans (by rw [hSlot' 1 (by omega)])
      rw [h1, hCrFromPairs_slot dirPairs₁ r hr₁ 1 (by omega),
          hCrFromPairs_slot dirPairs₂ r hrR 1 (by omega)]
      by_cases hB : 4 * r + 1 = qB
      · rw [if_pos hB, hB, hPort₂_qB]
      · rw [if_neg hB]
        by_cases hA : 4 * r + 1 = qA
        · rw [if_pos hA, hA, hPort₂_qA]
        · rw [if_neg hA, hPort₂_other (4 * r + 1) (by omega) hB hA]
    · have h2 := (hSlot'' 2 (by omega)).trans (by rw [hSlot' 2 (by omega)])
      rw [h2, hCrFromPairs_slot dirPairs₁ r hr₁ 2 (by omega),
          hCrFromPairs_slot dirPairs₂ r hrR 2 (by omega)]
      by_cases hB : 4 * r + 2 = qB
      · rw [if_pos hB, hB, hPort₂_qB]
      · rw [if_neg hB]
        by_cases hA : 4 * r + 2 = qA
        · rw [if_pos hA, hA, hPort₂_qA]
        · rw [if_neg hA, hPort₂_other (4 * r + 2) (by omega) hB hA]
    · have h3 := (hSlot'' 3 (by omega)).trans (by rw [hSlot' 3 (by omega)])
      rw [h3, hCrFromPairs_slot dirPairs₁ r hr₁ 3 (by omega),
          hCrFromPairs_slot dirPairs₂ r hrR 3 (by omega)]
      by_cases hB : 4 * r + 3 = qB
      · rw [if_pos hB, hB, hPort₂_qB]
      · rw [if_neg hB]
        by_cases hA : 4 * r + 3 = qA
        · rw [if_pos hA, hA, hPort₂_qA]
        · rw [if_neg hA, hPort₂_other (4 * r + 3) (by omega) hB hA]
    · rw [hSign'', hSign']
      dsimp only [D₁, crossingsFromPairs]
      simp only [List.getElem_map, List.getElem_range]

  
  
  
  let posFlags := crs₁.map RawPolyCrossing.isPos
  have hPosFlagsEq : crs₂.map RawPolyCrossing.isPos = posFlags := by
    dsimp only [posFlags]
    rw [hCrMap, List.map_map]
    rfl
  have hPerm₁ : (flatPorts (polyDirPairs polys₁.length crs₁)).Perm
      (List.range (4 * posFlags.length)) := by
    have hp := poly_dir_pairs_port_perm polys₁.length crs₁
      (fun cr hcr => ⟨(hCrs₁Mem cr hcr).1, (hCrs₁Mem cr hcr).2.1⟩)
    simpa [posFlags] using hp

  rw [morse_crossings_eq, extract_crossings_eq polys₁ scs₁ q₁,
      extract_crossings_eq polys₂ scs₂ q₂]
  change setDiagramPort
      (setDiagramPort (crossingsFromPairs posFlags (polyDirPairs polys₁.length crs₁))
        (sigmaArcFlat (crossingsFromPairs posFlags (polyDirPairs polys₁.length crs₁))
          (4 * W.r_a.val + 1))
        ((diagramAllArcsFlat (crossingsFromPairs posFlags (polyDirPairs polys₁.length crs₁))).getD
          (4 * W.r_c.val + 1) 0))
      (sigmaArcFlat (crossingsFromPairs posFlags (polyDirPairs polys₁.length crs₁))
        (4 * W.r_c.val + 1))
      ((diagramAllArcsFlat (crossingsFromPairs posFlags (polyDirPairs polys₁.length crs₁))).getD
        (4 * W.r_a.val + 1) 0) =
    crossingsFromPairs (crs₂.map RawPolyCrossing.isPos) (polyDirPairs polys₂.length crs₂)
  rw [hPosFlagsEq]

  obtain ⟨psA, psB, bgPairs, ha, hb, hBlk⟩ := hBlocks
  obtain ⟨hLenSC, hIdx₁, hIdx₂, hIdxLt, hSep₁, hCat₁, hSep₂, hCat₂, hOtherSC⟩ :=
    cyc_arc_pairs_concat_swap psA psB bgPairs ha hb

  cases hM : W.isMerge
  · 
    rw [hM, if_neg Bool.false_ne_true] at hBlk
    obtain ⟨hDP₁, hDP₂, hA0, hAlast, hB0, hBlast⟩ := hBlk
    exact two_arc_target_swap_crossings_eq posFlags
      (polyDirPairs polys₁.length crs₁) (polyDirPairs polys₂.length crs₂)
      (psA.length + psB.length - 1) (psA.length - 1)
      (4 * W.r_a.val + 1) (4 * W.r_c.val + 1) (4 * W.r_b.val) (4 * W.r_d.val)
      hPerm₁
      (by rw [hDP₁, hDP₂]; exact hLenSC.symm)
      (by rw [hDP₁, hLenSC]; exact hIdx₂)
      (by rw [hDP₁, hLenSC]; exact hIdx₁)
      (Ne.symm (ne_of_lt hIdxLt))
      (by rw [hDP₁, hCat₂, hBlast, hA0])
      (by rw [hDP₂, hSep₂, hBlast, hB0])
      (by rw [hDP₁, hCat₁, hAlast, hB0])
      (by rw [hDP₂, hSep₁, hAlast, hA0])
      (fun k hk hne₂ hne₁ => by
        rw [hDP₁] at hk
        rw [hDP₁, hDP₂]
        exact (hOtherSC k (hLenSC ▸ hk) hne₁ hne₂).symm)
  · 
    rw [hM, if_pos rfl] at hBlk
    obtain ⟨hDP₁, hDP₂, hA0, hAlast, hB0, hBlast⟩ := hBlk
    exact two_arc_target_swap_crossings_eq posFlags
      (polyDirPairs polys₁.length crs₁) (polyDirPairs polys₂.length crs₂)
      (psA.length - 1) (psA.length + psB.length - 1)
      (4 * W.r_a.val + 1) (4 * W.r_c.val + 1) (4 * W.r_b.val) (4 * W.r_d.val)
      hPerm₁
      (by rw [hDP₁, hDP₂]; exact hLenSC)
      (by rw [hDP₁]; exact hIdx₁)
      (by rw [hDP₁]; exact hIdx₂)
      (ne_of_lt hIdxLt)
      (by rw [hDP₁, hSep₁, hAlast, hA0])
      (by rw [hDP₂, hCat₁, hAlast, hB0])
      (by rw [hDP₁, hSep₂, hBlast, hB0])
      (by rw [hDP₂, hCat₂, hBlast, hA0])
      (fun k hk hne₁ hne₂ => by
        rw [hDP₁] at hk
        rw [hDP₁, hDP₂]
        exact hOtherSC k hk hne₁ hne₂)


theorem local_two_chord_saddle_movie (polys₁ polys₂ : List (List R3)) (scs₁ scs₂ : List ℕ) (q₁ q₂ : ℕ)
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hReg₂ : IsRegularPolygonalLink polys₂)
    (hSurf₁ : IsValidSurfLabeling polys₁ scs₁ q₁)
    (hSurf₂ : IsValidSurfLabeling polys₂ scs₂ q₂)
    (hExtValid : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys →
      IsValidSurfLabeling polys scs q →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q))
    (hReidx : ∀ (L₁ L₂ : CheckerboardLink),
      IsValidCheckerboardLink L₁ →
      IsReindexedCheckerboardLink L₁ L₂ →
      CheckerboardMovie L₁ L₂ 0)
    (hSad : IsLocalTwoChordSaddle polys₁ scs₁ q₁ polys₂ scs₂ q₂) :
    CheckerboardMovie
      (extractCheckerboardLink polys₁ scs₁ q₁)
      (extractCheckerboardLink polys₂ scs₂ q₂) (-1) :=
by
  rcases hSad with ⟨isMerge, extA, extB, chAB, chCD, chAD, chCB, bgPolys, p₀, r₀,
    cr_a, cr_b, cr_c, cr_d, hr₀, hextA, hextB, hchAB, hchCD, hchAD, hchCB,
    htop, hBallVerts, hCrOut₁, hCrOut₂, hFreeMidOut₁, hActive₁, hActive₂,
    hcr_a_mem, hcO_a, hkO_a, hpos_a, huniq_a,
    hcr_b_mem, hcU_b, hkU_b, huniq_b,
    hcr_c_mem, hcO_c, hkO_c, hpos_c, huniq_c,
    hcr_d_mem, hcU_d, hkU_d, huniq_d,
    hNodupPts, hChordGerm⟩
  obtain ⟨ia, hia, hr_a⟩ := List.mem_iff_getElem.mp hcr_a_mem
  obtain ⟨ib, hib, hr_b⟩ := List.mem_iff_getElem.mp hcr_b_mem
  obtain ⟨ic, hic, hr_c⟩ := List.mem_iff_getElem.mp hcr_c_mem
  obtain ⟨id_, hid, hr_d⟩ := List.mem_iff_getElem.mp hcr_d_mem
  let W : TwoChordSaddleWitness polys₁ scs₁ q₁ polys₂ scs₂ q₂ := {
    isMerge := isMerge
    extA := extA
    extB := extB
    chAB := chAB
    chCD := chCD
    chAD := chAD
    chCB := chCB
    bgPolys := bgPolys
    p₀ := p₀
    r₀ := r₀
    cr_a := cr_a
    cr_b := cr_b
    cr_c := cr_c
    cr_d := cr_d
    r_a := ⟨ia, hia⟩
    r_b := ⟨ib, hib⟩
    r_c := ⟨ic, hic⟩
    r_d := ⟨id_, hid⟩
    hr₀ := hr₀
    hextA := hextA
    hextB := hextB
    hchAB := hchAB
    hchCD := hchCD
    hchAD := hchAD
    hchCB := hchCB
    htop := htop
    hBallVerts := hBallVerts
    hCrOut₁ := hCrOut₁
    hCrOut₂ := hCrOut₂
    hFreeMidOut₁ := hFreeMidOut₁
    hActive₁ := hActive₁
    hActive₂ := hActive₂
    hr_a := hr_a
    hr_b := hr_b
    hr_c := hr_c
    hr_d := hr_d
    hFlankA := ⟨hcO_a, hkO_a, hpos_a, huniq_a⟩
    hFlankB := ⟨hcU_b, hkU_b, huniq_b⟩
    hFlankC := ⟨hcO_c, hkO_c, hpos_c, huniq_c⟩
    hFlankD := ⟨hcU_d, hkU_d, huniq_d⟩
    hNodupPts := hNodupPts
    hChordGerm := hChordGerm
  }
  let L₁ := extractCheckerboardLink polys₁ scs₁ q₁
  let L₂ := extractCheckerboardLink polys₂ scs₂ q₂
  let pA := 4 * W.r_a.val + 1
  let pB := 4 * W.r_c.val + 1
  let L_sad := applyMorseSaddle L₁ pA pB
  have hVal₁ : IsValidCheckerboardLink L₁ := hExtValid polys₁ scs₁ q₁ hReg₁ hSurf₁
  have hVal₂ : IsValidCheckerboardLink L₂ := hExtValid polys₂ scs₂ q₂ hReg₂ hSurf₂
  have hGermExt := saddle_exterior_ray_germ_invariance polys₁ scs₁ q₁ polys₂ scs₂ q₂ W
  have hStep : ElementaryMovieStep L₁ L_sad (-1) :=
    saddle_flanking_ports_and_morse_step polys₁ scs₁ q₁ polys₂ scs₂ q₂ hReg₁ hSurf₁ W
  obtain ⟨hCrMap, hFreeLen, hFreeProps, hNumFree, hNumSec, hPortSurf, hFreeSurf⟩ :=
    saddle_crossing_list_and_surf_sync polys₁ scs₁ q₁ polys₂ scs₂ q₂ hReg₁ hReg₂ hSurf₁ hSurf₂ W
  have hCrossings : L_sad.crossings = L₂.crossings :=
    saddle_dir_arcs_and_crossings_eq polys₁ scs₁ q₁ polys₂ scs₂ q₂ hReg₁ hReg₂ hSurf₁ hSurf₂ W hCrMap
  have hSadCorner : L_sad.cornerColor = L₁.cornerColor := by
    dsimp only [L_sad, applyMorseSaddle]
    split_ifs <;> rfl
  have hCornerCol : L_sad.cornerColor = L₂.cornerColor := by
    rw [hSadCorner]
    dsimp only [L₁, L₂, extractCheckerboardLink]
    change rawPolyCrossings polys₂ = _ at hCrMap
    rw [hCrMap, List.flatMap_map]
    apply List.flatMap_congr
    intro cr hcr
    have hOut : cr.pt ∉ Metric.closedBall W.p₀ W.r₀ := W.hCrOut₁ cr hcr
    dsimp only [saddleMapCr]
    apply List.map_congr_left
    intro j _
    exact (hGermExt cr.pt hOut _).symm
  have hSadFree : L_sad.freeRightColor = L₁.freeRightColor := by
    dsimp only [L_sad, applyMorseSaddle]
    split_ifs <;> rfl
  have hFreeCol : L_sad.freeRightColor = L₂.freeRightColor := by
    rw [hSadFree]
    dsimp only [L₁, L₂, extractCheckerboardLink]
    set free₁ := (List.range polys₁.length).filter
      (fun c => (compCrossingEvents (rawPolyCrossings polys₁) c).isEmpty)
    set free₂ := (List.range polys₂.length).filter
      (fun c => (compCrossingEvents (rawPolyCrossings polys₂) c).isEmpty)
    change free₂.length = free₁.length at hFreeLen
    apply List.ext_getElem (by simp only [List.length_map]; exact hFreeLen.symm)
    intro u hu₁ hu₂
    simp only [List.length_map] at hu₁ hu₂
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem free₁ 0 hu₁, ← List.getD_eq_getElem free₂ 0 hu₂]
    obtain ⟨hc₁_lt, hc₁_emp, hP_eq⟩ := hFreeProps u hu₁
    rw [hP_eq]
    have hMidOut := W.hFreeMidOut₁ (free₁.getD u 0) hc₁_lt hc₁_emp
    exact (hGermExt _ hMidOut _).symm
  have hEq : L_sad = L₂ := by
    change L_sad.numFree = L₂.numFree at hNumFree
    change L_sad.numSecondComps = L₂.numSecondComps at hNumSec
    change L_sad.portSurfComp = L₂.portSurfComp at hPortSurf
    change L_sad.freeSurfComp = L₂.freeSurfComp at hFreeSurf
    rcases h₁ : L_sad with ⟨cr₁, nf₁, cc₁, frc₁, nsc₁, psc₁, fsc₁⟩
    rcases h₂ : L₂ with ⟨cr₂, nf₂, cc₂, frc₂, nsc₂, psc₂, fsc₂⟩
    rw [h₁, h₂] at hCrossings hNumFree hCornerCol hFreeCol hNumSec hPortSurf hFreeSurf
    dsimp only at hCrossings hNumFree hCornerCol hFreeCol hNumSec hPortSurf hFreeSurf
    subst cr₂ nf₂ cc₂ frc₂ nsc₂ psc₂ fsc₂
    rfl
  have hStep' : ElementaryMovieStep L₁ L₂ (-1) := hEq ▸ hStep
  have hMov : CheckerboardMovie L₁ L₂ ((-1 : ℤ) + 0) :=
    CheckerboardMovie.step L₁ L₂ L₂ (-1) 0 hVal₁ hVal₂ hStep' (CheckerboardMovie.refl L₂ hVal₂)
  simpa using hMov

