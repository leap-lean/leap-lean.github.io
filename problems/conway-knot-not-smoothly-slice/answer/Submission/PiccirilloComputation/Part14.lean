import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cupk_glued_orbits_and_gen_bijection : TrieAndFracSpec → BipartiteCobordismSpec →
    ∀ (crsL crsR : PlanarDiagram) (csign : List Bool)
      (objOfL objOfR : ℤ → ℕ → List Bool × List Bool)
      (idxOfL idxOfR : List Bool × List Bool → ℕ),
      isCheckerboardColoredBool (crsL ++ crsR) csign = true →
      CupkUnreducedData crsL (subFrontierCol crsL (csign.take crsL.length)) objOfL idxOfL →
      CupkUnreducedData crsR (subFrontierCol crsR (csign.drop crsL.length)) objOfR idxOfR →
      CupkMatchingCycleAndBlockSpec (subFrontier crsL) (subFrontierCol crsL (csign.take crsL.length)) →
      CupkGluedOrbitAndGenSpec crsL crsR csign objOfL objOfR idxOfL idxOfR :=
by
  have hPart12 : ∀ (D : PlanarDiagram) (csign : List Bool),
      isCheckerboardColoredBool D csign = true →
      DiagramCircleSpec D ∧
      (∀ p < 4 * D.length, khPortColor csign (sigmaArcFlat D p) = !khPortColor csign p) ∧
      (∀ (v : List Bool) (r : ℕ), v.length = D.length → r < D.length → v.getD r false = false →
        BinaryCircleSurgery D D v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1)) := by
    intro D csign h_cb
    let n := D.length
    let arcs := diagramAllArcsFlat D
    let req := (List.range (2 * n)).map (fun k => k + 1)

    have h_ble_t : ∀ a b : ℕ, Nat.ble a b = true ↔ a ≤ b := fun _ _ => of_eq Nat.ble_eq
    have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
      intro x ys
      induction ys with
      | nil => exact List.Perm.refl _
      | cons y ys ih =>
          unfold insertSortedNat
          cases Nat.ble x y
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (ih.cons y).trans (List.Perm.swap x y ys)
          · simp only [↓reduceIte]
            exact List.Perm.refl _
    have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl _
      | cons x xs ih =>
          unfold sortNatList
          exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

    have h_getD_append_left : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
        i < xs.length → (xs ++ ys).getD i d = xs.getD i d := by
      intro α xs ys i d hi
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

    have h_getD_append_right : ∀ {α : Type} (xs ys : List α) (j : ℕ) (d : α),
        (xs ++ ys).getD (xs.length + j) d = ys.getD j d := by
      intro α xs ys j d
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

    have h_getD_map_range : ∀ {α : Type} (N : ℕ) (f : ℕ → α) (i : ℕ) (d : α),
        i < N → ((List.range N).map f).getD i d = f i := by
      intro α N f i d hi
      simp [List.getD_eq_getElem?_getD, hi]

    have h_find_range : ∀ (N : ℕ) (P : ℕ → Bool) (r : ℕ),
        (List.range N).find? P = some r ↔ r < N ∧ P r = true ∧ ∀ q < r, P q = false := by
      intro N P
      induction N with
      | zero => intro r; simp
      | succ N ih =>
          intro r
          rw [List.range_succ, List.find?_append]
          cases hN : (List.range N).find? P with
          | some x =>
              simp only [Option.some_or, Option.some.injEq]
              obtain ⟨hx_lt, hPx, hqx⟩ := (ih x).mp hN
              constructor
              · rintro rfl
                exact ⟨by omega, hPx, hqx⟩
              · rintro ⟨_, hPr, hqr⟩
                have h1 : ¬ x < r := fun hlt => by rw [hqr x hlt] at hPx; cases hPx
                have h2 : ¬ r < x := fun hlt => by rw [hqx r hlt] at hPr; cases hPr
                omega
          | none =>
              simp only [Option.none_or, List.find?_cons, List.find?_nil]
              have hnone : ∀ q < N, P q = false := by
                intro q hq
                have hnot := List.find?_eq_none.mp hN q (List.mem_range.mpr hq)
                cases hpq : P q
                · rfl
                · exact absurd hpq hnot
              cases hPN : P N
              · simp only [reduceCtorEq, false_iff, not_and]
                intro hr hPr _
                rcases (by omega : r < N ∨ r = N) with hlt | rfl
                · rw [hnone r hlt] at hPr; cases hPr
                · rw [hPN] at hPr; cases hPr
              · simp only [Option.some.injEq]
                constructor
                · rintro rfl
                  exact ⟨by omega, hPN, hnone⟩
                · rintro ⟨hr, hPr, _⟩
                  rcases (by omega : r < N ∨ r = N) with hlt | rfl
                  · rw [hnone r hlt] at hPr; cases hPr
                  · rfl

    have h_arcs_len_gen : ∀ E : PlanarDiagram, (diagramAllArcsFlat E).length = 4 * E.length := by
      intro E
      induction E with
      | nil => rfl
      | cons c es ih =>
          simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
            List.length_nil]
          change 4 + (diagramAllArcsFlat es).length = 4 * (es.length + 1)
          omega

    have h_arcs_len : arcs.length = 4 * n := h_arcs_len_gen D

    have h_col_ports_eq : ∀ (E : PlanarDiagram) (cs : List Bool) (col : Bool),
        cs.length = E.length →
        khColoredPortArcs E cs col =
          ((List.range (4 * E.length)).filter (fun p => khPortColor cs p == col)).map
            (fun p => (diagramAllArcsFlat E).getD p 0) := by
      intro E
      induction E with
      | nil =>
          intro cs col _
          simp [khColoredPortArcs]
      | cons c es ih =>
          intro cs col hlen
          cases cs with
          | nil => simp at hlen
          | cons s ss =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have hlen4 : 4 * (c :: es).length = 4 + 4 * es.length := by simp; omega
              rw [hlen4, List.range_add, List.filter_append, List.map_append]
              have h_head :
                  ((List.range 4).filter (fun p => khPortColor (s :: ss) p == col)).map
                    (fun p => (diagramAllArcsFlat (c :: es)).getD p 0) =
                  (if s == col then [c.1, c.2.2.1] else [c.2.1, c.2.2.2.1]) := by
                have hr4 : List.range 4 = [0, 1, 2, 3] := by decide
                rw [hr4]
                cases s <;> cases col <;> rfl
              have h_tail :
                  (((List.range (4 * es.length)).map (fun x => 4 + x)).filter
                      (fun p => khPortColor (s :: ss) p == col)).map
                    (fun p => (diagramAllArcsFlat (c :: es)).getD p 0) =
                  khColoredPortArcs es ss col := by
                rw [List.filter_map, List.map_map]
                have h_pc : ((fun p => khPortColor (s :: ss) p == col) ∘ fun x => 4 + x) =
                    (fun x => khPortColor ss x == col) := by
                  funext x
                  dsimp only [Function.comp_apply, khPortColor]
                  have hdiv : (4 + x) / 4 = 1 + x / 4 := by omega
                  have hmod : (4 + x) % 2 = x % 2 := by omega
                  rw [hdiv, hmod]
                  have hgd : (s :: ss).getD (1 + x / 4) false = ss.getD (x / 4) false :=
                    h_getD_append_right [s] ss (x / 4) false
                  rw [hgd]
                have h_gd : ∀ x : ℕ,
                    (diagramAllArcsFlat (c :: es)).getD (4 + x) 0 =
                      (diagramAllArcsFlat es).getD x 0 := by
                  intro x
                  exact h_getD_append_right [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
                    (diagramAllArcsFlat es) x 0
                rw [h_pc, ih ss col hlen]
                refine List.map_congr_left (fun x _ => h_gd x)
              simp only [khColoredPortArcs, List.zip_cons_cons, List.flatMap_cons]
              rw [h_head, h_tail]
              rfl

    have h_cb_in := h_cb
    unfold isCheckerboardColoredBool at h_cb_in
    dsimp only at h_cb_in
    have h_cb123 := (Bool.and_eq_true _ _).mp h_cb_in
    have h_cb12 := (Bool.and_eq_true _ _).mp h_cb123.1
    have h_cb1 := (Bool.and_eq_true _ _).mp h_cb12.1
    have hn_pos : 1 ≤ n := (h_ble_t 1 n).mp h_cb1.1
    have h_cs_len : csign.length = n := beq_iff_eq.mp h_cb1.2
    have h_s_true : sortNatList (khColoredPortArcs D csign true) = req := beq_iff_eq.mp h_cb12.2
    have h_s_false : sortNatList (khColoredPortArcs D csign false) = req := beq_iff_eq.mp h_cb123.2

    have h_req_nodup : req.Nodup :=
      List.Nodup.map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range

    have h_perm_col : ∀ col : Bool, (khColoredPortArcs D csign col).Perm req := by
      intro col
      have hp := (h_sort_perm (khColoredPortArcs D csign col)).symm
      cases col
      · rwa [h_s_false] at hp
      · rwa [h_s_true] at hp

    have h_col_inj : ∀ (p₁ p₂ : ℕ), p₁ < 4 * n → p₂ < 4 * n →
        khPortColor csign p₁ = khPortColor csign p₂ →
        arcs.getD p₁ 0 = arcs.getD p₂ 0 → p₁ = p₂ := by
      intro p₁ p₂ hp₁ hp₂ hcol harc
      let col := khPortColor csign p₁
      let P := (List.range (4 * n)).filter (fun p => khPortColor csign p == col)
      have hP_nd : P.Nodup := List.Nodup.filter _ List.nodup_range
      have hmap_nd : (P.map (fun p => arcs.getD p 0)).Nodup := by
        have heq := h_col_ports_eq D csign col h_cs_len
        change khColoredPortArcs D csign col = P.map (fun p => arcs.getD p 0) at heq
        rw [← heq]
        exact (h_perm_col col).nodup_iff.mpr h_req_nodup
      have hp₁_in : p₁ ∈ P := List.mem_filter.mpr ⟨List.mem_range.mpr hp₁, beq_iff_eq.mpr rfl⟩
      have hp₂_in : p₂ ∈ P :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hp₂, beq_iff_eq.mpr hcol.symm⟩
      exact (List.nodup_map_iff_inj_on hP_nd).mp hmap_nd p₁ hp₁_in p₂ hp₂_in harc

    have h_arc_partner_ex : ∀ p < 4 * n, ∃ q < 4 * n,
        q ≠ p ∧ khPortColor csign q = !khPortColor csign p ∧ arcs.getD q 0 = arcs.getD p 0 := by
      intro p hp
      let col := khPortColor csign p
      have hp_mem : arcs.getD p 0 ∈ khColoredPortArcs D csign col := by
        rw [h_col_ports_eq D csign col h_cs_len]
        exact List.mem_map_of_mem
          (List.mem_filter.mpr ⟨List.mem_range.mpr hp, beq_iff_eq.mpr rfl⟩)
      have h_in_opp : arcs.getD p 0 ∈ khColoredPortArcs D csign (!col) :=
        (h_perm_col (!col)).mem_iff.mpr ((h_perm_col col).mem_iff.mp hp_mem)
      rw [h_col_ports_eq D csign (!col) h_cs_len, List.mem_map] at h_in_opp
      obtain ⟨q, hq_f, hq_arc⟩ := h_in_opp
      obtain ⟨hq_r, hq_c⟩ := List.mem_filter.mp hq_f
      have hq_lt : q < 4 * n := List.mem_range.mp hq_r
      have hq_col : khPortColor csign q = !col := beq_iff_eq.mp hq_c
      have hqp : q ≠ p := by
        intro heq; subst heq
        exact Bool.not_ne_self col hq_col.symm
      exact ⟨q, hq_lt, hqp, hq_col, hq_arc⟩

    have h_arc_unique : ∀ p q₁ q₂ : ℕ, p < 4 * n → q₁ < 4 * n → q₂ < 4 * n →
        q₁ ≠ p → q₂ ≠ p → arcs.getD q₁ 0 = arcs.getD p 0 → arcs.getD q₂ 0 = arcs.getD p 0 →
        q₁ = q₂ := by
      intro p q₁ q₂ hp hq₁ hq₂ hne₁ hne₂ ha₁ ha₂
      have hc₁ : khPortColor csign q₁ = !khPortColor csign p := by
        by_cases h : khPortColor csign q₁ = khPortColor csign p
        · exfalso; exact hne₁ (h_col_inj q₁ p hq₁ hp h ha₁)
        · cases h₁ : khPortColor csign q₁ <;> cases h₂ : khPortColor csign p <;> simp_all
      have hc₂ : khPortColor csign q₂ = !khPortColor csign p := by
        by_cases h : khPortColor csign q₂ = khPortColor csign p
        · exfalso; exact hne₂ (h_col_inj q₂ p hq₂ hp h ha₂)
        · cases h₁ : khPortColor csign q₂ <;> cases h₂ : khPortColor csign p <;> simp_all
      exact h_col_inj q₁ q₂ hq₁ hq₂ (hc₁.trans hc₂.symm) (ha₁.trans ha₂.symm)

    have h_sigmaArc_core : ∀ p < 4 * n,
        sigmaArcFlat D p < 4 * n ∧
        sigmaArcFlat D p ≠ p ∧
        khPortColor csign (sigmaArcFlat D p) = !khPortColor csign p ∧
        arcs.getD (sigmaArcFlat D p) 0 = arcs.getD p 0 ∧
        ∀ q < 4 * n, p ≠ q → arcs.getD p 0 = arcs.getD q 0 → sigmaArcFlat D p = q := by
      intro p hp
      obtain ⟨q₀, hq₀_lt, hq₀_ne, hq₀_col, hq₀_arc⟩ := h_arc_partner_ex p hp
      unfold sigmaArcFlat
      dsimp only
      cases hfind : (List.range (4 * D.length)).find?
          (fun q => (q != p) && ((diagramAllArcsFlat D).getD q 0 == (diagramAllArcsFlat D).getD p 0)) with
      | none =>
          exfalso
          have hnot := List.find?_eq_none.mp hfind q₀ (List.mem_range.mpr hq₀_lt)
          apply hnot
          rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
          exact ⟨hq₀_ne, hq₀_arc⟩
      | some q =>
          have hq_lt : q < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          have hq_pred := List.find?_some hfind
          rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq_pred
          have hqq₀ : q = q₀ :=
            h_arc_unique p q q₀ hp hq_lt hq₀_lt hq_pred.1 hq₀_ne hq_pred.2 hq₀_arc
          rw [hqq₀]
          refine ⟨hq₀_lt, hq₀_ne, hq₀_col, hq₀_arc, ?_⟩
          intro q' hq'_lt hpq' harc'
          exact h_arc_unique p q₀ q' hp hq₀_lt hq'_lt hq₀_ne hpq'.symm hq₀_arc harc'.symm

    have h_sigmaArc_inv : ∀ p < 4 * n, sigmaArcFlat D (sigmaArcFlat D p) = p := by
      intro p hp
      obtain ⟨hq_lt, hq_ne, _, hq_arc, _⟩ := h_sigmaArc_core p hp
      exact (h_sigmaArc_core (sigmaArcFlat D p) hq_lt).2.2.2.2 p hp hq_ne hq_arc

    have h_sigmaRes_all : ∀ (w : List Bool) (p : ℕ),
        (sigmaResFlat w p) / 4 = p / 4 ∧
        sigmaResFlat w p ≠ p ∧
        sigmaResFlat w (sigmaResFlat w p) = p ∧
        khPortColor csign (sigmaResFlat w p) = !khPortColor csign p ∧
        (p < 4 * n → sigmaResFlat w p < 4 * n) := by
      intro w p
      have hj : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
      rcases hj with hj | hj | hj | hj <;> cases hwr : w.getD (p / 4) false
      all_goals
        simp only [sigmaResFlat, hj, hwr, ↓reduceIte, Bool.false_eq_true]
        have hdiv : (4 * (p / 4) + (sigmaResFlat w p - 4 * (p / 4))) / 4 = p / 4 := by
          simp only [sigmaResFlat, hj, hwr, ↓reduceIte, Bool.false_eq_true]; omega
        refine ⟨by omega, by omega, ?_, ?_, fun hp => by omega⟩
        · try (have hd : (4 * (p / 4) + 3) / 4 = p / 4 := by omega
               have hm : (4 * (p / 4) + 3) % 4 = 3 := by omega
               simp only [hd, hm, hwr, ↓reduceIte, Bool.false_eq_true]; omega)
          try (have hd : (4 * (p / 4) + 2) / 4 = p / 4 := by omega
               have hm : (4 * (p / 4) + 2) % 4 = 2 := by omega
               simp only [hd, hm, hwr, ↓reduceIte, Bool.false_eq_true]; omega)
          try (have hd : (4 * (p / 4) + 1) / 4 = p / 4 := by omega
               have hm : (4 * (p / 4) + 1) % 4 = 1 := by omega
               simp only [hd, hm, hwr, ↓reduceIte, Bool.false_eq_true]; omega)
          try (have hd : (4 * (p / 4) + 0) / 4 = p / 4 := by omega
               have hm : (4 * (p / 4) + 0) % 4 = 0 := by omega
               simp only [hd, hm, hwr, ↓reduceIte, Bool.false_eq_true]; omega)
        · unfold khPortColor
          have hd : (sigmaResFlat w p) / 4 = p / 4 := by
            simp only [sigmaResFlat, hj, hwr, ↓reduceIte, Bool.false_eq_true]; omega
          have hm1 : (sigmaResFlat w p) % 2 = 1 - p % 2 := by
            simp only [sigmaResFlat, hj, hwr, ↓reduceIte, Bool.false_eq_true]; omega
          simp only [sigmaResFlat, hj, hwr, ↓reduceIte, Bool.false_eq_true] at hd hm1 ⊢
          rw [hd, hm1]
          have hp2 : p % 2 = 0 ∨ p % 2 = 1 := by omega
          rcases hp2 with hp2 | hp2 <;> rw [hp2] <;> cases csign.getD (p / 4) false <;> rfl

    have h_dedup_mem : ∀ (xs : List ℕ) (x : ℕ), x ∈ dedupNat xs ↔ x ∈ xs := by
      intro xs x
      induction xs with
      | nil => simp [dedupNat]
      | cons y ys ih =>
          unfold dedupNat
          dsimp only
          cases hc : (dedupNat ys).contains y
          · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
          · simp only [↓reduceIte, List.mem_cons]
            have hy_in : y ∈ dedupNat ys := List.contains_iff_mem.mp hc
            exact ⟨fun h => Or.inr (ih.mp h), fun h => h.elim (fun hxy => hxy ▸ hy_in) ih.mpr⟩

    have h_step_mem : ∀ (v : List Bool) (L : List ℕ) (x : ℕ),
        x ∈ leeStepPortFlat D v L ↔
          x ∈ L ∨ (∃ y ∈ L, sigmaArcFlat D y = x) ∨ (∃ y ∈ L, sigmaResFlat v y = x) := by
      intro v L x
      unfold leeStepPortFlat
      rw [h_dedup_mem]
      simp only [List.mem_append, List.mem_map, or_assoc]

    have h_step_finset_congr : ∀ (v : List Bool) (A B : List ℕ),
        A.toFinset = B.toFinset →
        (leeStepPortFlat D v A).toFinset = (leeStepPortFlat D v B).toFinset := by
      intro v A B hAB
      have hmem : ∀ y, y ∈ A ↔ y ∈ B := by
        intro y; rw [← List.mem_toFinset, hAB, List.mem_toFinset]
      ext x
      simp only [List.mem_toFinset, h_step_mem, hmem]

    have h_iter_props : ∀ (v : List Bool) (p : ℕ), p < 4 * n → ∀ k : ℕ,
        let F := leeStepPortFlat D v
        p ∈ (F^[k] [p]) ∧
        (∀ x ∈ (F^[k] [p]), x < 4 * n) ∧
        (F^[k] [p]).toFinset ⊆ (F^[k + 1] [p]).toFinset ∧
        (∀ S : Set ℕ, p ∈ S →
          (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
          ∀ x ∈ (F^[k] [p]), x ∈ S) := by
      intro v p hp k
      induction k with
      | zero =>
          dsimp only
          refine ⟨by simp, ?_, ?_, ?_⟩
          · intro x hx; simp at hx; omega
          · intro x hx
            simp only [List.mem_toFinset] at hx ⊢
            rw [Function.iterate_succ_apply', Function.iterate_zero_apply, h_step_mem]
            exact Or.inl hx
          · intro S hpS _ x hx
            simp at hx; subst hx; exact hpS
      | succ k ih =>
          dsimp only at ih ⊢
          obtain ⟨hp_in, h_lt, _, h_min⟩ := ih
          rw [Function.iterate_succ_apply']
          refine ⟨(h_step_mem v _ p).mpr (Or.inl hp_in), ?_, ?_, ?_⟩
          · intro x hx
            rcases (h_step_mem v _ x).mp hx with hx0 | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · exact h_lt x hx0
            · exact (h_sigmaArc_core y (h_lt y hy)).1
            · exact (h_sigmaRes_all v y).2.2.2.2 (h_lt y hy)
          · intro x hx
            rw [List.mem_toFinset] at hx ⊢
            rw [← Function.iterate_succ_apply' (leeStepPortFlat D v) k [p], Nat.succ_eq_add_one] at hx
            rw [Function.iterate_succ_apply' (leeStepPortFlat D v) (k + 1) [p], h_step_mem]
            exact Or.inl hx
          · intro S hpS hS x hx
            rcases (h_step_mem v _ x).mp hx with hx0 | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · exact h_min S hpS hS x hx0
            · exact (hS y (h_min S hpS hS y hy) (h_lt y hy)).1
            · exact (hS y (h_min S hpS hS y hy) (h_lt y hy)).2

    have h_circle_core : ∀ (v : List Bool) (p : ℕ), p < 4 * n →
        p ∈ circleOfFlat D v p ∧
        (∀ x ∈ circleOfFlat D v p,
          x < 4 * n ∧
          sigmaArcFlat D x ∈ circleOfFlat D v p ∧
          sigmaResFlat v x ∈ circleOfFlat D v p) ∧
        (∀ S : Set ℕ, p ∈ S →
          (∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S) →
          ∀ x ∈ circleOfFlat D v p, x ∈ S) := by
      intro v p hp
      let F := leeStepPortFlat D v
      have h_stab : ∃ t ≤ 4 * n, (F^[t] [p]).toFinset = (F^[t + 1] [p]).toFinset := by
        by_contra h_no
        push_neg at h_no
        have h_card_ge : ∀ t ≤ 4 * n, t + 1 ≤ ((F^[t] [p]).toFinset).card := by
          intro t
          induction t with
          | zero =>
              intro _
              have hp0 : p ∈ (F^[0] [p]).toFinset := by simp
              exact Finset.card_pos.mpr ⟨p, hp0⟩
          | succ t iht =>
              intro ht1
              have ht : t ≤ 4 * n := by omega
              have hsub : (F^[t] [p]).toFinset ⊆ (F^[t + 1] [p]).toFinset :=
                (h_iter_props v p hp t).2.2.1
              have hssub : (F^[t] [p]).toFinset ⊂ (F^[t + 1] [p]).toFinset :=
                lt_of_le_of_ne hsub (h_no t ht)
              have hlt := Finset.card_lt_card hssub
              have prev := iht ht
              omega
        have h_le : ((F^[4 * n] [p]).toFinset).card ≤ 4 * n := by
          have hsub : (F^[4 * n] [p]).toFinset ⊆ Finset.range (4 * n) := by
            intro x hx
            exact Finset.mem_range.mpr ((h_iter_props v p hp (4 * n)).2.1 x (List.mem_toFinset.mp hx))
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_range] at hle
        have h_ge := h_card_ge (4 * n) (le_refl _)
        omega
      obtain ⟨t, ht_le, ht_eq⟩ := h_stab
      have h_shift : ∀ d : ℕ, (F^[t + d] [p]).toFinset = (F^[t] [p]).toFinset := by
        intro d
        induction d with
        | zero => rfl
        | succ d ihd =>
            have h1 : t + (d + 1) = (t + d) + 1 := by omega
            rw [h1, Function.iterate_succ_apply' F (t + d) [p], h_step_finset_congr v _ _ ihd]
            change (F (F^[t] [p])).toFinset = (F^[t] [p]).toFinset
            rw [← Function.iterate_succ_apply' F t [p], Nat.succ_eq_add_one, ← ht_eq]
      have h_4n_eq : (circleOfFlat D v p).toFinset = (F^[t] [p]).toFinset := by
        unfold circleOfFlat
        have hsplit : 4 * D.length = t + (4 * n - t) := by omega
        rw [hsplit]
        exact h_shift (4 * n - t)
      have h_step_4n : (F (circleOfFlat D v p)).toFinset = (circleOfFlat D v p).toFinset := by
        rw [h_step_finset_congr v _ _ h_4n_eq]
        change (F (F^[t] [p])).toFinset = (circleOfFlat D v p).toFinset
        rw [← Function.iterate_succ_apply' F t [p], Nat.succ_eq_add_one, ← ht_eq, ← h_4n_eq]
      have h4 := h_iter_props v p hp (4 * n)
      refine ⟨h4.1, ?_, h4.2.2.2⟩
      intro x hx
      have hx_lt := h4.2.1 x hx
      have hA : sigmaArcFlat D x ∈ F (circleOfFlat D v p) :=
        (h_step_mem v _ _).mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩))
      have hR : sigmaResFlat v x ∈ F (circleOfFlat D v p) :=
        (h_step_mem v _ _).mpr (Or.inr (Or.inr ⟨x, hx, rfl⟩))
      exact ⟨hx_lt,
        List.mem_toFinset.mp (h_step_4n ▸ List.mem_toFinset.mpr hA),
        List.mem_toFinset.mp (h_step_4n ▸ List.mem_toFinset.mpr hR)⟩

    have h_same_trans : ∀ (v : List Bool) (p q w : ℕ), p < 4 * n →
        sameCircleFlat D v p q = true → sameCircleFlat D v q w = true →
        sameCircleFlat D v p w = true := by
      intro v p q w hp hpq hqw
      unfold sameCircleFlat at hpq hqw ⊢
      rw [List.contains_iff_mem] at hpq hqw ⊢
      have hq_lt : q < 4 * n := ((h_circle_core v p hp).2.1 q hpq).1
      refine (h_circle_core v q hq_lt).2.2 {x | x ∈ circleOfFlat D v p} hpq ?_ w hqw
      intro x hx _
      exact ⟨((h_circle_core v p hp).2.1 x hx).2.1, ((h_circle_core v p hp).2.1 x hx).2.2⟩

    have h_same_symm : ∀ (v : List Bool) (p q : ℕ), p < 4 * n → q < 4 * n →
        sameCircleFlat D v p q = sameCircleFlat D v q p := by
      intro v p q hp hq
      have h_imp : ∀ a b : ℕ, a < 4 * n → b < 4 * n →
          sameCircleFlat D v a b = true → sameCircleFlat D v b a = true := by
        intro a b ha hb hab
        unfold sameCircleFlat at hab ⊢
        rw [List.contains_iff_mem] at hab ⊢
        by_contra hnot
        let S : Set ℕ := {x | x < 4 * n ∧ x ∉ circleOfFlat D v b}
        have haS : a ∈ S := ⟨ha, hnot⟩
        have hS_closed : ∀ x ∈ S, x < 4 * n → sigmaArcFlat D x ∈ S ∧ sigmaResFlat v x ∈ S := by
          intro x ⟨hx_lt, hx_not⟩ _
          constructor
          · refine ⟨(h_sigmaArc_core x hx_lt).1, fun h_in => hx_not ?_⟩
            have := ((h_circle_core v b hb).2.1 (sigmaArcFlat D x) h_in).2.1
            rwa [h_sigmaArc_inv x hx_lt] at this
          · refine ⟨(h_sigmaRes_all v x).2.2.2.2 hx_lt, fun h_in => hx_not ?_⟩
            have := ((h_circle_core v b hb).2.1 (sigmaResFlat v x) h_in).2.2
            rwa [(h_sigmaRes_all v x).2.2.1] at this
        have hbS := (h_circle_core v a ha).2.2 S haS hS_closed b hab
        exact hbS.2 (h_circle_core v b hb).1
      cases h1 : sameCircleFlat D v p q <;> cases h2 : sameCircleFlat D v q p
      · rfl
      · exfalso; rw [h_imp q p hq hp h2] at h1; cases h1
      · exfalso; rw [h_imp p q hp hq h1] at h2; cases h2
      · rfl

    have h_reps_min_iff : ∀ (v : List Bool) (r : ℕ),
        r ∈ circleRepsFlat D v ↔ r < 4 * n ∧ ∀ q ∈ circleOfFlat D v r, r ≤ q := by
      intro v r
      unfold circleRepsFlat
      rw [List.mem_filter, List.mem_range, beq_iff_eq, h_find_range]
      constructor
      · rintro ⟨hr, _, _, hmin⟩
        refine ⟨hr, fun q hq => ?_⟩
        by_contra hlt
        have hqr : q < r := by omega
        have hfalse := hmin q hqr
        unfold sameCircleFlat at hfalse
        rw [List.contains_iff_mem.mpr hq] at hfalse
        cases hfalse
      · rintro ⟨hr, hmin⟩
        refine ⟨hr, hr, ?_, fun q hqr => ?_⟩
        · unfold sameCircleFlat
          exact List.contains_iff_mem.mpr (h_circle_core v r hr).1
        · cases hsc : sameCircleFlat D v r q
          · rfl
          · exfalso
            have hle := hmin q (List.contains_iff_mem.mp hsc)
            omega

    have h_reps_spec : ∀ v : List Bool,
        (circleRepsFlat D v).Nodup ∧
        (∀ r ∈ circleRepsFlat D v, r < 4 * n) ∧
        (∀ r₁ ∈ circleRepsFlat D v, ∀ r₂ ∈ circleRepsFlat D v, r₁ ≠ r₂ →
          sameCircleFlat D v r₁ r₂ = false) ∧
        (∀ q < 4 * n, ∃ r ∈ circleRepsFlat D v, sameCircleFlat D v r q = true) := by
      intro v
      refine ⟨List.Nodup.filter _ List.nodup_range,
        fun r hr => ((h_reps_min_iff v r).mp hr).1, ?_, ?_⟩
      · intro r₁ hr₁ r₂ hr₂ hne
        cases hsc : sameCircleFlat D v r₁ r₂
        · rfl
        · exfalso
          obtain ⟨hr₁_lt, hmin₁⟩ := (h_reps_min_iff v r₁).mp hr₁
          obtain ⟨hr₂_lt, hmin₂⟩ := (h_reps_min_iff v r₂).mp hr₂
          have hsc' : sameCircleFlat D v r₂ r₁ = true := by
            rwa [h_same_symm v r₂ r₁ hr₂_lt hr₁_lt]
          have h12 : r₁ ≤ r₂ := hmin₁ r₂ (List.contains_iff_mem.mp hsc)
          have h21 : r₂ ≤ r₁ := hmin₂ r₁ (List.contains_iff_mem.mp hsc')
          exact hne (le_antisymm h12 h21)
      · intro q hq
        cases hfind : (List.range (4 * n)).find? (fun x => sameCircleFlat D v q x) with
        | none =>
            exfalso
            have hnot := List.find?_eq_none.mp hfind q (List.mem_range.mpr hq)
            exact hnot (List.contains_iff_mem.mpr (h_circle_core v q hq).1)
        | some r =>
            obtain ⟨hr_lt, hsc_qr, hnone⟩ := (h_find_range (4 * n) _ r).mp hfind
            have hsc_rq : sameCircleFlat D v r q = true := by
              rwa [h_same_symm v r q hr_lt hq]
            refine ⟨r, (h_reps_min_iff v r).mpr ⟨hr_lt, ?_⟩, hsc_rq⟩
            intro x hx
            by_contra hlt
            have hxr : x < r := by omega
            have hsc_qx : sameCircleFlat D v q x = true :=
              h_same_trans v q r x hq hsc_qr (List.contains_iff_mem.mpr hx)
            rw [hnone x hxr] at hsc_qx
            cases hsc_qx

    have h_valid_iff : ∀ v f : List Bool, isValidLeeGen D (v, f) = true ↔
        (v.length = n ∧ f.length = 4 * n ∧
          ∀ p < 4 * n, ∀ x ∈ circleOfFlat D v p, f.getD x false = f.getD p false) := by
      intro v f
      unfold isValidLeeGen
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
      constructor
      · rintro ⟨⟨hv, hf⟩, hall⟩
        refine ⟨hv, hf, fun p hp x hx => ?_⟩
        refine (h_circle_core v p hp).2.2 {z | f.getD z false = f.getD p false} rfl ?_ x hx
        intro z hz hz_lt
        exact ⟨(hall z hz_lt).1.trans hz, (hall z hz_lt).2.trans hz⟩
      · rintro ⟨hv, hf, hconst⟩
        refine ⟨⟨hv, hf⟩, fun p hp => ?_⟩
        have hc := h_circle_core v p hp
        exact ⟨hconst p hp _ (hc.2.1 p hc.1).2.1, hconst p hp _ (hc.2.1 p hc.1).2.2⟩

    have h_labelings_spec : ∀ v : List Bool,
        (allCircleLabelingsFlat D v).Nodup ∧
        (v.length = n → ∀ f : List Bool,
          f ∈ allCircleLabelingsFlat D v ↔ isValidLeeGen D (v, f) = true) := by
      intro v
      let stepFn := fun (rep : ℕ) (acc : List (List Bool)) =>
        let c := circleOfFlat D v rep
        acc.map (fun f => setCircleLabelFlat n c false f) ++
        acc.map (fun f => setCircleLabelFlat n c true f)
      have h_fold : ∀ rs : List ℕ,
          rs.Nodup →
          (∀ r ∈ rs, r < 4 * n) →
          (∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ → sameCircleFlat D v r₁ r₂ = false) →
          let L := rs.foldr stepFn [List.replicate (4 * n) false]
          L.Nodup ∧
          ∀ f : List Bool, f ∈ L ↔
            (f.length = 4 * n ∧
             (∀ r ∈ rs, ∀ x ∈ circleOfFlat D v r, f.getD x false = f.getD r false) ∧
             (∀ p < 4 * n, (∀ r ∈ rs, p ∉ circleOfFlat D v r) → f.getD p false = false)) := by
        intro rs
        induction rs with
        | nil =>
            intro _ _ _
            simp only [List.foldr_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
              List.nodup_nil, and_self, true_and, List.mem_singleton, List.not_mem_nil,
              IsEmpty.forall_iff, implies_true]
            intro f
            constructor
            · rintro rfl
              refine ⟨List.length_replicate, fun p hp => ?_⟩
              simp [List.getD_eq_getElem?_getD, hp]
            · rintro ⟨hlen, hzero⟩
              apply List.ext_getElem (hlen.trans List.length_replicate.symm)
              intro p hp₁ hp₂
              have hgd := hzero p (by omega) trivial
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁, Option.getD_some] at hgd
              rw [hgd, List.getElem_replicate]
        | cons r rs' ih =>
            intro hnd hlt hdisj
            obtain ⟨hr_not_in, hrs'_nd⟩ := List.nodup_cons.mp hnd
            have hr_lt : r < 4 * n := hlt r List.mem_cons_self
            have hrs'_lt : ∀ x ∈ rs', x < 4 * n := fun x hx => hlt x (List.mem_cons_of_mem r hx)
            have hrs'_disj : ∀ r₁ ∈ rs', ∀ r₂ ∈ rs', r₁ ≠ r₂ → sameCircleFlat D v r₁ r₂ = false :=
              fun r₁ h₁ r₂ h₂ hne =>
                hdisj r₁ (List.mem_cons_of_mem r h₁) r₂ (List.mem_cons_of_mem r h₂) hne
            obtain ⟨ih_nd, ih_mem⟩ := ih hrs'_nd hrs'_lt hrs'_disj
            let L' := rs'.foldr stepFn [List.replicate (4 * n) false]
            let c := circleOfFlat D v r
            have hr_in_c : r ∈ c := (h_circle_core v r hr_lt).1
            have hc_disj_rs' : ∀ x ∈ c, ∀ r' ∈ rs', x ∉ circleOfFlat D v r' := by
              intro x hx r' hr' hx'
              have hr'_lt : r' < 4 * n := hrs'_lt r' hr'
              have hx_lt : x < 4 * n := ((h_circle_core v r hr_lt).2.1 x hx).1
              have hsc1 : sameCircleFlat D v r x = true := List.contains_iff_mem.mpr hx
              have hsc2 : sameCircleFlat D v x r' = true := by
                rw [h_same_symm v x r' hx_lt hr'_lt]
                exact List.contains_iff_mem.mpr hx'
              have hsc := h_same_trans v r x r' hr_lt hsc1 hsc2
              have hne : r ≠ r' := fun heq => hr_not_in (heq ▸ hr')
              rw [hdisj r List.mem_cons_self r' (List.mem_cons_of_mem r hr') hne] at hsc
              cases hsc
            have h_set_getD : ∀ (b : Bool) (g : List Bool) (p : ℕ), p < 4 * n →
                (setCircleLabelFlat n c b g).getD p false =
                  if c.contains p then b else g.getD p false := by
              intro b g p hp
              unfold setCircleLabelFlat
              exact h_getD_map_range (4 * n) _ p false hp
            have h_retract : ∀ (b : Bool) (g : List Bool), g ∈ L' →
                setCircleLabelFlat n c false (setCircleLabelFlat n c b g) = g := by
              intro b g hg
              obtain ⟨hg_len, _, hg_zero⟩ := (ih_mem g).mp hg
              have hlen_set : ∀ (b₀ : Bool) (u : List Bool),
                  (setCircleLabelFlat n c b₀ u).length = 4 * n := by
                intro b₀ u; unfold setCircleLabelFlat; simp
              apply List.ext_getElem ((hlen_set _ _).trans hg_len.symm)
              intro p hp₁ hp₂
              have hp_lt : p < 4 * n := by omega
              have h1 := h_set_getD false (setCircleLabelFlat n c b g) p hp_lt
              have h2 := h_set_getD b g p hp_lt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁, Option.getD_some] at h1
              rw [h1]
              cases hcp : c.contains p
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hcp] at h2
                simp only [Bool.false_eq_true, ↓reduceIte] at h2
                rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some]
              · simp only [↓reduceIte]
                have hp_in_c : p ∈ c := List.contains_iff_mem.mp hcp
                have hg0 := hg_zero p hp_lt (hc_disj_rs' p hp_in_c)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some] at hg0
                exact hg0.symm
            have h_inj_b : ∀ b : Bool,
                (L'.map (fun g => setCircleLabelFlat n c b g)).Nodup := by
              intro b
              rw [List.nodup_map_iff_inj_on ih_nd]
              intro g₁ hg₁ g₂ hg₂ heq
              have hr₁ := h_retract b g₁ hg₁
              have hr₂ := h_retract b g₂ hg₂
              rw [heq] at hr₁
              exact hr₁.symm.trans hr₂
            have h_nd_cons : (L'.map (fun g => setCircleLabelFlat n c false g) ++
                L'.map (fun g => setCircleLabelFlat n c true g)).Nodup := by
              rw [List.nodup_append]
              refine ⟨h_inj_b false, h_inj_b true, ?_⟩
              intro f₁ hfF f₂ hfT heq
              obtain ⟨g₁, _, rfl⟩ := List.mem_map.mp hfF
              obtain ⟨g₂, _, rfl⟩ := List.mem_map.mp hfT
              have hv₁ := h_set_getD false g₁ r hr_lt
              have hv₂ := h_set_getD true g₂ r hr_lt
              rw [List.contains_iff_mem.mpr hr_in_c] at hv₁ hv₂
              simp only [↓reduceIte] at hv₁ hv₂
              rw [heq] at hv₁
              rw [hv₁] at hv₂
              cases hv₂
            refine ⟨h_nd_cons, fun f => ?_⟩
            simp only [List.foldr_cons, stepFn, List.mem_append, List.mem_map]
            constructor
            · intro hmem
              have hex : ∃ (b : Bool) (g : List Bool), g ∈ L' ∧ setCircleLabelFlat n c b g = f := by
                rcases hmem with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
                · exact ⟨false, g, hg, rfl⟩
                · exact ⟨true, g, hg, rfl⟩
              obtain ⟨b, g, hg, rfl⟩ := hex
              obtain ⟨_, hg_const, hg_zero⟩ := (ih_mem g).mp hg
              have hfr : (setCircleLabelFlat n c b g).getD r false = b := by
                rw [h_set_getD b g r hr_lt, List.contains_iff_mem.mpr hr_in_c]
                simp only [↓reduceIte]
              refine ⟨by unfold setCircleLabelFlat; simp, ?_, ?_⟩
              · intro r₀ hr₀ x hx
                rcases List.mem_cons.mp hr₀ with rfl | hr₀'
                · have hx_lt : x < 4 * n := ((h_circle_core v r₀ hr_lt).2.1 x hx).1
                  rw [h_set_getD b g x hx_lt, List.contains_iff_mem.mpr hx]
                  simp only [↓reduceIte, hfr]
                · have hr₀_lt : r₀ < 4 * n := hrs'_lt r₀ hr₀'
                  have hx_lt : x < 4 * n := ((h_circle_core v r₀ hr₀_lt).2.1 x hx).1
                  have hxc : c.contains x = false := by
                    cases hcx : c.contains x
                    · rfl
                    · exfalso; exact hc_disj_rs' x (List.contains_iff_mem.mp hcx) r₀ hr₀' hx
                  have hrc : c.contains r₀ = false := by
                    cases hcr : c.contains r₀
                    · rfl
                    · exfalso
                      exact hc_disj_rs' r₀ (List.contains_iff_mem.mp hcr) r₀ hr₀'
                        (h_circle_core v r₀ hr₀_lt).1
                  rw [h_set_getD b g x hx_lt, hxc, h_set_getD b g r₀ hr₀_lt, hrc]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hg_const r₀ hr₀' x hx
              · intro p hp hp_out
                have hpc : c.contains p = false := by
                  cases hcp : c.contains p
                  · rfl
                  · exfalso
                    exact hp_out r List.mem_cons_self (List.contains_iff_mem.mp hcp)
                rw [h_set_getD b g p hp, hpc]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hg_zero p hp (fun r' hr' => hp_out r' (List.mem_cons_of_mem r hr'))
            · rintro ⟨hf_len, hf_const, hf_zero⟩
              let b := f.getD r false
              let g := setCircleLabelFlat n c false f
              have hg_mem : g ∈ L' := by
                rw [ih_mem]
                refine ⟨by dsimp only [g]; unfold setCircleLabelFlat; simp, ?_, ?_⟩
                · intro r' hr' x hx
                  have hr'_lt : r' < 4 * n := hrs'_lt r' hr'
                  have hx_lt : x < 4 * n := ((h_circle_core v r' hr'_lt).2.1 x hx).1
                  have hxc : c.contains x = false := by
                    cases hcx : c.contains x
                    · rfl
                    · exfalso; exact hc_disj_rs' x (List.contains_iff_mem.mp hcx) r' hr' hx
                  have hrc : c.contains r' = false := by
                    cases hcr : c.contains r'
                    · rfl
                    · exfalso
                      exact hc_disj_rs' r' (List.contains_iff_mem.mp hcr) r' hr'
                        (h_circle_core v r' hr'_lt).1
                  dsimp only [g]
                  rw [h_set_getD false f x hx_lt, hxc, h_set_getD false f r' hr'_lt, hrc]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hf_const r' (List.mem_cons_of_mem r hr') x hx
                · intro p hp hp_out
                  dsimp only [g]
                  rw [h_set_getD false f p hp]
                  cases hcp : c.contains p
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    refine hf_zero p hp (fun r₀ hr₀ => ?_)
                    rcases List.mem_cons.mp hr₀ with rfl | hr₀'
                    · intro hpc; rw [List.contains_iff_mem.mpr hpc] at hcp; cases hcp
                    · exact hp_out r₀ hr₀'
                  · simp
              have h_rebuild : setCircleLabelFlat n c b g = f := by
                have hlen_l : (setCircleLabelFlat n c b g).length = 4 * n := by
                  unfold setCircleLabelFlat; simp
                apply List.ext_getElem (hlen_l.trans hf_len.symm)
                intro p hp₁ hp₂
                have hp_lt : p < 4 * n := by omega
                have h1 := h_set_getD b g p hp_lt
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁, Option.getD_some] at h1
                rw [h1]
                cases hcp : c.contains p
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  dsimp only [g]
                  rw [h_set_getD false f p hp_lt, hcp]
                  simp only [Bool.false_eq_true, ↓reduceIte,
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some]
                · simp only [↓reduceIte]
                  dsimp only [b]
                  have hfc := hf_const r List.mem_cons_self p (List.contains_iff_mem.mp hcp)
                  rw [← hfc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some]
              cases hb : b
              · rw [hb] at h_rebuild
                exact Or.inl ⟨g, hg_mem, h_rebuild⟩
              · rw [hb] at h_rebuild
                exact Or.inr ⟨g, hg_mem, h_rebuild⟩
      obtain ⟨h_nd_rs, h_lt_rs, h_disj_rs, h_ex_rs⟩ := h_reps_spec v
      obtain ⟨hL_nd, hL_mem⟩ := h_fold (circleRepsFlat D v) h_nd_rs h_lt_rs h_disj_rs
      refine ⟨hL_nd, fun hv f => ?_⟩
      change f ∈ (circleRepsFlat D v).foldr stepFn [List.replicate (4 * n) false] ↔ _
      rw [hL_mem, h_valid_iff]
      constructor
      · rintro ⟨hf_len, hf_const, _⟩
        refine ⟨hv, hf_len, fun p hp x hx => ?_⟩
        obtain ⟨r, hr_in, hsc_rp⟩ := h_ex_rs p hp
        have hr_lt : r < 4 * n := h_lt_rs r hr_in
        have hp_in_r : p ∈ circleOfFlat D v r := List.contains_iff_mem.mp hsc_rp
        have hx_in_r : x ∈ circleOfFlat D v r :=
          List.contains_iff_mem.mp
            (h_same_trans v r p x hr_lt hsc_rp (List.contains_iff_mem.mpr hx))
        rw [hf_const r hr_in x hx_in_r, hf_const r hr_in p hp_in_r]
      · rintro ⟨_, hf_len, hf_const⟩
        refine ⟨hf_len, fun r hr x hx => hf_const r (h_lt_rs r hr) x hx, fun p hp hp_out => ?_⟩
        exfalso
        obtain ⟨r, hr_in, hsc_rp⟩ := h_ex_rs p hp
        exact hp_out r hr_in (List.contains_iff_mem.mp hsc_rp)

    have h_allBoolLists : ∀ k : ℕ,
        (allBoolLists k).Nodup ∧ ∀ bs : List Bool, bs ∈ allBoolLists k ↔ bs.length = k := by
      intro k
      induction k with
      | zero =>
          simp only [allBoolLists, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_self, List.mem_singleton, List.length_eq_zero_iff, implies_true]
      | succ k ih =>
          obtain ⟨ih_nd, ih_mem⟩ := ih
          unfold allBoolLists
          dsimp only
          have hinjF : ((allBoolLists k).map (fun bs => false :: bs)).Nodup :=
            (List.nodup_map_iff_inj_on ih_nd).mpr (fun _ _ _ _ h => List.cons.inj h |>.2)
          have hinjT : ((allBoolLists k).map (fun bs => true :: bs)).Nodup :=
            (List.nodup_map_iff_inj_on ih_nd).mpr (fun _ _ _ _ h => List.cons.inj h |>.2)
          refine ⟨List.nodup_append.mpr ⟨hinjF, hinjT, ?_⟩, fun bs => ?_⟩
          · intro xs₁ hF xs₂ hT heq
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hF
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hT
            cases heq
          · simp only [List.mem_append, List.mem_map]
            cases bs with
            | nil => simp
            | cons b tl =>
                cases b <;> simp [ih_mem]

    have h_nodup_flatMap : ∀ {α β : Type} {l : List α} {f : α → List β},
        l.Nodup →
        (∀ x ∈ l, (f x).Nodup) →
        (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) →
        (l.flatMap f).Nodup := by
      intro α β l f hl hf hdisj
      induction l with
      | nil => simp
      | cons x xs ih =>
          obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hl
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hf x List.mem_cons_self,
            ih hxs_nd (fun y hy => hf y (List.mem_cons_of_mem x hy))
              (fun y₁ h₁ y₂ h₂ hne =>
                hdisj y₁ (List.mem_cons_of_mem x h₁) y₂ (List.mem_cons_of_mem x h₂) hne), ?_⟩
          intro z₁ hz₁ z₂ hz₂ heq
          subst heq
          obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp hz₂
          have hxy : x ≠ y := fun heq' => hx_not (heq' ▸ hy)
          exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy z₁ hz₁ hzy

    have h_allValid_spec :
        (allValidLeeGens D).Nodup ∧
        ∀ g : LeeGen, g ∈ allValidLeeGens D ↔ isValidLeeGen D g = true := by
      obtain ⟨hbl_nd, hbl_mem⟩ := h_allBoolLists n
      unfold allValidLeeGens
      refine ⟨h_nodup_flatMap hbl_nd ?_ ?_, ?_⟩
      · intro v _
        exact (List.nodup_map_iff_inj_on (h_labelings_spec v).1).mpr
          (fun _ _ _ _ h => (Prod.mk.inj h).2)
      · intro v₁ _ v₂ _ hne g hg₁ hg₂
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg₁
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hg₂
        exact hne (Prod.mk.inj heq).1.symm
      · intro ⟨v, f⟩
        simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨v', hv', f', hf', rfl, rfl⟩
          exact ((h_labelings_spec v').2 ((hbl_mem v').mp hv') f').mp hf'
        · intro hval
          have hv : v.length = n := ((h_valid_iff v f).mp hval).1
          exact ⟨v, (hbl_mem v).mpr hv, f, ((h_labelings_spec v).2 hv f).mpr hval, rfl, rfl⟩

    have hDC : DiagramCircleSpec D :=
      ⟨hn_pos,
       h_arcs_len,
       fun p hp =>
         ⟨(h_sigmaArc_core p hp).1, (h_sigmaArc_core p hp).2.1,
          h_sigmaArc_inv p hp, (h_sigmaArc_core p hp).2.2.2.1⟩,
       fun p q hp hq hpq harc => (h_sigmaArc_core p hp).2.2.2.2 q hq hpq harc,
       fun v p hp => ⟨(h_sigmaRes_all v p).2.2.2.2 hp, (h_sigmaRes_all v p).2.2.1⟩,
       h_circle_core,
       h_same_symm,
       h_same_trans,
       h_reps_spec,
       h_valid_iff,
       h_labelings_spec,
       h_allValid_spec.1,
       h_allValid_spec.2⟩

    refine ⟨hDC, fun p hp => (h_sigmaArc_core p hp).2.2.1, ?_⟩

    
    intro v r hv hr hvr
    let v' := v.set r true
    let a := 4 * r
    let y₂ := 4 * r + 1
    let b := 4 * r + 2
    let y₃ := 4 * r + 3
    let c₀ := khPortColor csign a

    have hv'_len : v'.length = n := by dsimp only [v', n]; simp [hv]
    have hv'r : v'.getD r false = true := by
      dsimp only [v']
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
    have ha_lt : a < 4 * n := by omega
    have hy₂_lt : y₂ < 4 * n := by omega
    have hb_lt : b < 4 * n := by omega
    have hy₃_lt : y₃ < 4 * n := by omega

    have h_res_v : sigmaResFlat v a = y₂ ∧ sigmaResFlat v y₂ = a ∧
        sigmaResFlat v b = y₃ ∧ sigmaResFlat v y₃ = b := by
      have hd0 : a / 4 = r ∧ a % 4 = 0 := by omega
      have hd1 : y₂ / 4 = r ∧ y₂ % 4 = 1 := by omega
      have hd2 : b / 4 = r ∧ b % 4 = 2 := by omega
      have hd3 : y₃ / 4 = r ∧ y₃ % 4 = 3 := by omega
      unfold sigmaResFlat
      simp only [hd0.1, hd0.2, hd1.1, hd1.2, hd2.1, hd2.2, hd3.1, hd3.2, hvr,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, by omega, rfl, by omega⟩

    have h_res_v' : sigmaResFlat v' a = y₃ ∧ sigmaResFlat v' y₃ = a ∧
        sigmaResFlat v' y₂ = b ∧ sigmaResFlat v' b = y₂ := by
      have hd0 : a / 4 = r ∧ a % 4 = 0 := by omega
      have hd1 : y₂ / 4 = r ∧ y₂ % 4 = 1 := by omega
      have hd2 : b / 4 = r ∧ b % 4 = 2 := by omega
      have hd3 : y₃ / 4 = r ∧ y₃ % 4 = 3 := by omega
      unfold sigmaResFlat
      simp only [hd0.1, hd0.2, hd1.1, hd1.2, hd2.1, hd2.2, hd3.1, hd3.2, hv'r, ↓reduceIte]
      exact ⟨rfl, by omega, rfl, by omega⟩

    have h_res_off : ∀ x : ℕ, x / 4 ≠ r → sigmaResFlat v' x = sigmaResFlat v x := by
      intro x hxr
      unfold sigmaResFlat
      dsimp only
      have hgd : v'.getD (x / 4) false = v.getD (x / 4) false := by
        dsimp only [v']
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (Ne.symm hxr)]
      rw [hgd]

    have ha_in_v'a : a ∈ circleOfFlat D v' a := (h_circle_core v' a ha_lt).1
    have hb_in_v'y₂ : b ∈ circleOfFlat D v' y₂ := by
      have hy₂_in := (h_circle_core v' y₂ hy₂_lt).1
      have := ((h_circle_core v' y₂ hy₂_lt).2.1 y₂ hy₂_in).2.2
      rwa [h_res_v'.2.2.1] at this

    let P_act (x : ℕ) : Prop := x ∈ circleOfFlat D v a ∨ x ∈ circleOfFlat D v b
    let T_act (x : ℕ) : Prop := x ∈ circleOfFlat D v' a ∨ x ∈ circleOfFlat D v' y₂

    have h_act_eq : ∀ x : ℕ, T_act x ↔ P_act x := by
      have hy₂_Pa : y₂ ∈ circleOfFlat D v a := by
        have := ((h_circle_core v a ha_lt).2.1 a (h_circle_core v a ha_lt).1).2.2
        rwa [h_res_v.1] at this
      have hy₃_Pb : y₃ ∈ circleOfFlat D v b := by
        have := ((h_circle_core v b hb_lt).2.1 b (h_circle_core v b hb_lt).1).2.2
        rwa [h_res_v.2.2.1] at this
      have hy₃_Ta : y₃ ∈ circleOfFlat D v' a := by
        have := ((h_circle_core v' a ha_lt).2.1 a ha_in_v'a).2.2
        rwa [h_res_v'.1] at this
      have hP_closed_v' : ∀ x : ℕ, P_act x → x < 4 * n →
          P_act (sigmaArcFlat D x) ∧ P_act (sigmaResFlat v' x) := by
        intro x hx _
        have hA : P_act (sigmaArcFlat D x) := by
          rcases hx with hxa | hxb
          · exact Or.inl (((h_circle_core v a ha_lt).2.1 x hxa).2.1)
          · exact Or.inr (((h_circle_core v b hb_lt).2.1 x hxb).2.1)
        have hR : P_act (sigmaResFlat v' x) := by
          by_cases hxr : x / 4 = r
          · have hcases : x = a ∨ x = y₂ ∨ x = b ∨ x = y₃ := by omega
            rcases hcases with rfl | rfl | rfl | rfl
            · rw [h_res_v'.1]; exact Or.inr hy₃_Pb
            · rw [h_res_v'.2.2.1]; exact Or.inr (h_circle_core v b hb_lt).1
            · rw [h_res_v'.2.2.2]; exact Or.inl hy₂_Pa
            · rw [h_res_v'.2.1]; exact Or.inl (h_circle_core v a ha_lt).1
          · rw [h_res_off x hxr]
            rcases hx with hxa | hxb
            · exact Or.inl (((h_circle_core v a ha_lt).2.1 x hxa).2.2)
            · exact Or.inr (((h_circle_core v b hb_lt).2.1 x hxb).2.2)
        exact ⟨hA, hR⟩
      have hT_closed_v : ∀ x : ℕ, T_act x → x < 4 * n →
          T_act (sigmaArcFlat D x) ∧ T_act (sigmaResFlat v x) := by
        intro x hx _
        have hA : T_act (sigmaArcFlat D x) := by
          rcases hx with hxa | hxy
          · exact Or.inl (((h_circle_core v' a ha_lt).2.1 x hxa).2.1)
          · exact Or.inr (((h_circle_core v' y₂ hy₂_lt).2.1 x hxy).2.1)
        have hR : T_act (sigmaResFlat v x) := by
          by_cases hxr : x / 4 = r
          · have hcases : x = a ∨ x = y₂ ∨ x = b ∨ x = y₃ := by omega
            rcases hcases with rfl | rfl | rfl | rfl
            · rw [h_res_v.1]; exact Or.inr (h_circle_core v' y₂ hy₂_lt).1
            · rw [h_res_v.2.1]; exact Or.inl ha_in_v'a
            · rw [h_res_v.2.2.1]; exact Or.inl hy₃_Ta
            · rw [h_res_v.2.2.2]; exact Or.inr hb_in_v'y₂
          · rw [← h_res_off x hxr]
            rcases hx with hxa | hxy
            · exact Or.inl (((h_circle_core v' a ha_lt).2.1 x hxa).2.2)
            · exact Or.inr (((h_circle_core v' y₂ hy₂_lt).2.1 x hxy).2.2)
        exact ⟨hA, hR⟩
      intro x
      constructor
      · rintro (hxa | hxy)
        · exact (h_circle_core v' a ha_lt).2.2 P_act (Or.inl (h_circle_core v a ha_lt).1)
            hP_closed_v' x hxa
        · exact (h_circle_core v' y₂ hy₂_lt).2.2 P_act (Or.inl hy₂_Pa) hP_closed_v' x hxy
      · rintro (hxa | hxb)
        · exact (h_circle_core v a ha_lt).2.2 T_act (Or.inl ha_in_v'a) hT_closed_v x hxa
        · exact (h_circle_core v b hb_lt).2.2 T_act (Or.inr hb_in_v'y₂) hT_closed_v x hxb

    have h_passive : ∀ q < 4 * n, ¬ P_act q →
        ∀ p : ℕ, p ∈ circleOfFlat D v' q ↔ p ∈ circleOfFlat D v q := by
      intro q hq hnotP p
      have hnotT : ¬ T_act q := mt (h_act_eq q).mp hnotP
      constructor
      · intro hp
        refine (h_circle_core v' q hq).2.2 {z | z ∈ circleOfFlat D v q}
          (h_circle_core v q hq).1 ?_ p hp
        intro z hz hz_lt
        have hzr : z / 4 ≠ r := by
          intro hzr
          apply hnotP
          have hcases : z = a ∨ z = y₂ ∨ z = b ∨ z = y₃ := by omega
          have hqz : sameCircleFlat D v z q = true := by
            rw [h_same_symm v z q hz_lt hq]
            exact List.contains_iff_mem.mpr hz
          rcases hcases with rfl | rfl | rfl | rfl
          · exact Or.inl (List.contains_iff_mem.mp hqz)
          · have hay₂ : sameCircleFlat D v a y₂ = true := by
              have := ((h_circle_core v a ha_lt).2.1 a (h_circle_core v a ha_lt).1).2.2
              rw [h_res_v.1] at this
              exact List.contains_iff_mem.mpr this
            exact Or.inl (List.contains_iff_mem.mp (h_same_trans v a y₂ q ha_lt hay₂ hqz))
          · exact Or.inr (List.contains_iff_mem.mp hqz)
          · have hby₃ : sameCircleFlat D v b y₃ = true := by
              have := ((h_circle_core v b hb_lt).2.1 b (h_circle_core v b hb_lt).1).2.2
              rw [h_res_v.2.2.1] at this
              exact List.contains_iff_mem.mpr this
            exact Or.inr (List.contains_iff_mem.mp (h_same_trans v b y₃ q hb_lt hby₃ hqz))
        rw [h_res_off z hzr]
        exact ⟨((h_circle_core v q hq).2.1 z hz).2.1, ((h_circle_core v q hq).2.1 z hz).2.2⟩
      · intro hp
        refine (h_circle_core v q hq).2.2 {z | z ∈ circleOfFlat D v' q}
          (h_circle_core v' q hq).1 ?_ p hp
        intro z hz hz_lt
        have hzr : z / 4 ≠ r := by
          intro hzr
          apply hnotT
          have hcases : z = a ∨ z = y₂ ∨ z = b ∨ z = y₃ := by omega
          have hqz : sameCircleFlat D v' z q = true := by
            rw [h_same_symm v' z q hz_lt hq]
            exact List.contains_iff_mem.mpr hz
          rcases hcases with rfl | rfl | rfl | rfl
          · exact Or.inl (List.contains_iff_mem.mp hqz)
          · exact Or.inr (List.contains_iff_mem.mp hqz)
          · have hy₂b : sameCircleFlat D v' y₂ b = true := List.contains_iff_mem.mpr hb_in_v'y₂
            exact Or.inr (List.contains_iff_mem.mp (h_same_trans v' y₂ b q hy₂_lt hy₂b hqz))
          · have hay₃ : sameCircleFlat D v' a y₃ = true := by
              have := ((h_circle_core v' a ha_lt).2.1 a ha_in_v'a).2.2
              rw [h_res_v'.1] at this
              exact List.contains_iff_mem.mpr this
            exact Or.inl (List.contains_iff_mem.mp (h_same_trans v' a y₃ q ha_lt hay₃ hqz))
        rw [← h_res_off z hzr]
        exact ⟨((h_circle_core v' q hq).2.1 z hz).2.1, ((h_circle_core v' q hq).2.1 z hz).2.2⟩

    let tau (w : List Bool) (p : ℕ) : ℕ := sigmaResFlat w (sigmaArcFlat D p)

    have h_tau_props : ∀ (w : List Bool) (p : ℕ), p < 4 * n →
        tau w p < 4 * n ∧
        khPortColor csign (tau w p) = khPortColor csign p ∧
        sigmaArcFlat D (sigmaResFlat w (tau w p)) = p := by
      intro w p hp
      have hA_lt : sigmaArcFlat D p < 4 * n := (h_sigmaArc_core p hp).1
      refine ⟨(h_sigmaRes_all w _).2.2.2.2 hA_lt, ?_, ?_⟩
      · dsimp only [tau]
        rw [(h_sigmaRes_all w _).2.2.2.1, (h_sigmaArc_core p hp).2.2.1, Bool.not_not]
      · dsimp only [tau]
        rw [(h_sigmaRes_all w _).2.2.1, h_sigmaArc_inv p hp]

    have h_tau_iter : ∀ (w : List Bool) (t : ℕ) (p : ℕ), p < 4 * n →
        (tau w)^[t] p < 4 * n ∧
        khPortColor csign ((tau w)^[t] p) = khPortColor csign p ∧
        (tau w)^[t] p ∈ circleOfFlat D w p := by
      intro w t
      induction t with
      | zero =>
          intro p hp
          exact ⟨hp, rfl, (h_circle_core w p hp).1⟩
      | succ t iht =>
          intro p hp
          obtain ⟨ht_lt, ht_col, ht_in⟩ := iht p hp
          rw [Function.iterate_succ_apply']
          have hA_in := ((h_circle_core w p hp).2.1 _ ht_in).2.1
          have hR_in := ((h_circle_core w p hp).2.1 _ hA_in).2.2
          exact ⟨(h_tau_props w _ ht_lt).1, (h_tau_props w _ ht_lt).2.1.trans ht_col, hR_in⟩

    have h_tau_iter_inj : ∀ (w : List Bool) (t p₁ p₂ : ℕ),
        p₁ < 4 * n → p₂ < 4 * n → (tau w)^[t] p₁ = (tau w)^[t] p₂ → p₁ = p₂ := by
      intro w t
      induction t with
      | zero => intro p₁ p₂ _ _ h; exact h
      | succ t iht =>
          intro p₁ p₂ hp₁ hp₂ heq
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
          have h₁_lt := (h_tau_iter w t p₁ hp₁).1
          have h₂_lt := (h_tau_iter w t p₂ hp₂).1
          have heq' : (tau w)^[t] p₁ = (tau w)^[t] p₂ := by
            have linv₁ := (h_tau_props w _ h₁_lt).2.2
            have linv₂ := (h_tau_props w _ h₂_lt).2.2
            rw [heq] at linv₁
            exact linv₁.symm.trans linv₂
          exact iht p₁ p₂ hp₁ hp₂ heq'

    have h_col_ab : khPortColor csign b = c₀ ∧
        khPortColor csign y₂ = !c₀ ∧ khPortColor csign y₃ = !c₀ := by
      dsimp only [c₀, a, b, y₂, y₃]
      unfold khPortColor
      have hd : (4 * r) / 4 = r ∧ (4 * r + 2) / 4 = r ∧ (4 * r + 1) / 4 = r ∧ (4 * r + 3) / 4 = r := by
        omega
      have hm : (4 * r) % 2 = 0 ∧ (4 * r + 2) % 2 = 0 ∧ (4 * r + 1) % 2 = 1 ∧ (4 * r + 3) % 2 = 1 := by
        omega
      rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
      cases csign.getD r false <;> exact ⟨rfl, rfl, rfl⟩

    have h_tau_swap : ∀ p < 4 * n, khPortColor csign p = c₀ →
        tau v' p = Equiv.swap a b (tau v p) := by
      intro p hp hcol
      let u := sigmaArcFlat D p
      have hu_lt : u < 4 * n := (h_sigmaArc_core p hp).1
      have hu_col : khPortColor csign u = !c₀ := by
        dsimp only [u]; rw [(h_sigmaArc_core p hp).2.2.1, hcol]
      by_cases hur : u / 4 = r
      · have hcases : u = a ∨ u = y₂ ∨ u = b ∨ u = y₃ := by omega
        rcases hcases with hu_eq | hu_eq | hu_eq | hu_eq
        · exfalso
          rw [hu_eq] at hu_col
          exact Bool.not_ne_self c₀ hu_col.symm
        · change sigmaResFlat v' u = Equiv.swap a b (sigmaResFlat v u)
          rw [hu_eq, h_res_v.2.1, h_res_v'.2.2.1, Equiv.swap_apply_left]
        · exfalso
          rw [hu_eq, h_col_ab.1] at hu_col
          exact Bool.not_ne_self c₀ hu_col.symm
        · change sigmaResFlat v' u = Equiv.swap a b (sigmaResFlat v u)
          rw [hu_eq, h_res_v.2.2.2, h_res_v'.2.1, Equiv.swap_apply_right]
      · change sigmaResFlat v' u = Equiv.swap a b (sigmaResFlat v u)
        rw [h_res_off u hur]
        have h_div : (sigmaResFlat v u) / 4 = u / 4 := (h_sigmaRes_all v u).1
        have hne_a : sigmaResFlat v u ≠ a := fun h => hur (by omega)
        have hne_b : sigmaResFlat v u ≠ b := fun h => hur (by omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

    have h_period_ex : ∃ d : ℕ, 1 ≤ d ∧ (tau v)^[d] a = a := by
      have hcard : (Finset.range (4 * n)).card < (Finset.range (4 * n + 1)).card := by
        simp
      have hmaps : Set.MapsTo (fun t => (tau v)^[t] a)
          (Finset.range (4 * n + 1) : Set ℕ) (Finset.range (4 * n) : Set ℕ) := by
        intro t _
        exact Finset.mem_range.mpr (h_tau_iter v t a ha_lt).1
      obtain ⟨t₁, _, t₂, _, hne, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      rcases (by omega : t₁ < t₂ ∨ t₂ < t₁) with hlt | hlt
      · refine ⟨t₂ - t₁, by omega, ?_⟩
        have hsplit : t₂ = t₁ + (t₂ - t₁) := by omega
        rw [hsplit, Function.iterate_add_apply] at heq
        exact h_tau_iter_inj v t₁ _ a (h_tau_iter v (t₂ - t₁) a ha_lt).1 ha_lt heq.symm
      · refine ⟨t₁ - t₂, by omega, ?_⟩
        have hsplit : t₁ = t₂ + (t₁ - t₂) := by omega
        rw [hsplit, Function.iterate_add_apply] at heq
        exact h_tau_iter_inj v t₂ _ a (h_tau_iter v (t₁ - t₂) a ha_lt).1 ha_lt heq

    let m := Nat.find h_period_ex
    have hm_spec : 1 ≤ m ∧ (tau v)^[m] a = a := Nat.find_spec h_period_ex
    have hm_min : ∀ d : ℕ, 1 ≤ d → d < m → (tau v)^[d] a ≠ a :=
      fun d hd hlt heq => Nat.find_min h_period_ex hlt ⟨hd, heq⟩

    have h_Cva_eq : ∀ x : ℕ, x ∈ circleOfFlat D v a ↔
        (∃ t < m, x = (tau v)^[t] a) ∨ (∃ t < m, x = sigmaArcFlat D ((tau v)^[t] a)) := by
      let U_a : Set ℕ := {x | (∃ t < m, x = (tau v)^[t] a) ∨
        (∃ t < m, x = sigmaArcFlat D ((tau v)^[t] a))}
      intro x
      constructor
      · intro hx
        refine (h_circle_core v a ha_lt).2.2 U_a (Or.inl ⟨0, by omega, rfl⟩) ?_ x hx
        intro z hz _
        constructor
        · rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · exact Or.inr ⟨t, ht, rfl⟩
          · rw [h_sigmaArc_inv _ (h_tau_iter v t a ha_lt).1]
            exact Or.inl ⟨t, ht, rfl⟩
        · rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · cases t with
            | zero =>
                simp only [Function.iterate_zero_apply]
                have hm_pred : a = tau v ((tau v)^[m - 1] a) := by
                  have hms : (m - 1) + 1 = m := by omega
                  have := hm_spec.2
                  rw [← hms, Function.iterate_succ_apply'] at this
                  exact this.symm
                have hinv := (h_sigmaRes_all v (sigmaArcFlat D ((tau v)^[m - 1] a))).2.2.1
                change sigmaResFlat v (tau v ((tau v)^[m - 1] a)) = _ at hinv
                rw [← hm_pred] at hinv
                exact Or.inr ⟨m - 1, by omega, hinv⟩
            | succ t' =>
                rw [Function.iterate_succ_apply']
                have hinv := (h_sigmaRes_all v (sigmaArcFlat D ((tau v)^[t'] a))).2.2.1
                change sigmaResFlat v (tau v ((tau v)^[t'] a)) = _ at hinv
                exact Or.inr ⟨t', by omega, hinv⟩
          · change sigmaResFlat v (sigmaArcFlat D ((tau v)^[t] a)) ∈ U_a
            change tau v ((tau v)^[t] a) ∈ U_a
            rw [← Function.iterate_succ_apply' (tau v) t a, Nat.succ_eq_add_one]
            rcases (by omega : t + 1 < m ∨ t + 1 = m) with hlt | heq
            · exact Or.inl ⟨t + 1, hlt, rfl⟩
            · rw [heq, hm_spec.2]
              exact Or.inl ⟨0, by omega, rfl⟩
      · rintro (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
        · exact (h_tau_iter v t a ha_lt).2.2
        · exact ((h_circle_core v a ha_lt).2.1 _ (h_tau_iter v t a ha_lt).2.2).2.1

    have h_rep_count_lemma :
        (sameCircleFlat D v a b = false → sameCircleFlat D v' a y₂ = true →
          (circleRepsFlat D v').length + 1 = (circleRepsFlat D v).length) ∧
        (sameCircleFlat D v a b = true → sameCircleFlat D v' a y₂ = false →
          (circleRepsFlat D v').length = (circleRepsFlat D v).length + 1) := by
      let _ : DecidablePred P_act := fun x => inferInstanceAs (Decidable (_ ∨ _))
      let Rv := (circleRepsFlat D v).toFinset
      let Rv' := (circleRepsFlat D v').toFinset
      have hRv_card : (circleRepsFlat D v).length = Rv.card :=
        (List.toFinset_card_of_nodup (h_reps_spec v).1).symm
      have hRv'_card : (circleRepsFlat D v').length = Rv'.card :=
        (List.toFinset_card_of_nodup (h_reps_spec v').1).symm
      have h_inact_eq : Rv'.filter (fun x => ¬ P_act x) = Rv.filter (fun x => ¬ P_act x) := by
        ext x
        dsimp only [Rv, Rv']
        simp only [Finset.mem_filter, List.mem_toFinset, h_reps_min_iff]
        constructor
        · rintro ⟨⟨hx_lt, hmin⟩, hnotP⟩
          refine ⟨⟨hx_lt, fun q hq => hmin q ((h_passive x hx_lt hnotP q).mpr hq)⟩, hnotP⟩
        · rintro ⟨⟨hx_lt, hmin⟩, hnotP⟩
          refine ⟨⟨hx_lt, fun q hq => hmin q ((h_passive x hx_lt hnotP q).mp hq)⟩, hnotP⟩
      obtain ⟨ra, hra_in, hra_sc⟩ := (h_reps_spec v).2.2.2 a ha_lt
      obtain ⟨rb, hrb_in, hrb_sc⟩ := (h_reps_spec v).2.2.2 b hb_lt
      obtain ⟨ra', hra'_in, hra'_sc⟩ := (h_reps_spec v').2.2.2 a ha_lt
      obtain ⟨ry', hry'_in, hry'_sc⟩ := (h_reps_spec v').2.2.2 y₂ hy₂_lt
      have h_act_v : Rv.filter P_act = {ra, rb} := by
        ext x
        dsimp only [Rv]
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx_in, hxa | hxb⟩
          · by_contra hne
            have hx_ne : x ≠ ra := fun h => hne (Or.inl h)
            have hx_lt := (h_reps_spec v).2.1 x hx_in
            have hsc : sameCircleFlat D v x ra = true := by
              have h1 : sameCircleFlat D v a x = true := List.contains_iff_mem.mpr hxa
              have h2 : sameCircleFlat D v x a = true := by
                rwa [h_same_symm v x a hx_lt ha_lt]
              have h3 : sameCircleFlat D v a ra = true := by
                rwa [h_same_symm v a ra ha_lt ((h_reps_spec v).2.1 ra hra_in)]
              exact h_same_trans v x a ra hx_lt h2 h3
            rw [(h_reps_spec v).2.2.1 x hx_in ra hra_in hx_ne] at hsc
            cases hsc
          · by_contra hne
            have hx_ne : x ≠ rb := fun h => hne (Or.inr h)
            have hx_lt := (h_reps_spec v).2.1 x hx_in
            have hsc : sameCircleFlat D v x rb = true := by
              have h1 : sameCircleFlat D v b x = true := List.contains_iff_mem.mpr hxb
              have h2 : sameCircleFlat D v x b = true := by
                rwa [h_same_symm v x b hx_lt hb_lt]
              have h3 : sameCircleFlat D v b rb = true := by
                rwa [h_same_symm v b rb hb_lt ((h_reps_spec v).2.1 rb hrb_in)]
              exact h_same_trans v x b rb hx_lt h2 h3
            rw [(h_reps_spec v).2.2.1 x hx_in rb hrb_in hx_ne] at hsc
            cases hsc
        · rintro (h | h)
          · rw [h]
            have hsc' : sameCircleFlat D v a ra = true := by
              rwa [h_same_symm v a ra ha_lt ((h_reps_spec v).2.1 ra hra_in)]
            exact ⟨hra_in, Or.inl (List.contains_iff_mem.mp hsc')⟩
          · rw [h]
            have hsc' : sameCircleFlat D v b rb = true := by
              rwa [h_same_symm v b rb hb_lt ((h_reps_spec v).2.1 rb hrb_in)]
            exact ⟨hrb_in, Or.inr (List.contains_iff_mem.mp hsc')⟩
      have h_act_v' : Rv'.filter P_act = {ra', ry'} := by
        ext x
        dsimp only [Rv']
        simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
          ← h_act_eq]
        constructor
        · rintro ⟨hx_in, hxa | hxy⟩
          · by_contra hne
            have hx_ne : x ≠ ra' := fun h => hne (Or.inl h)
            have hx_lt := (h_reps_spec v').2.1 x hx_in
            have hsc : sameCircleFlat D v' x ra' = true := by
              have h2 : sameCircleFlat D v' x a = true := by
                rw [h_same_symm v' x a hx_lt ha_lt]
                exact List.contains_iff_mem.mpr hxa
              have h3 : sameCircleFlat D v' a ra' = true := by
                rwa [h_same_symm v' a ra' ha_lt ((h_reps_spec v').2.1 ra' hra'_in)]
              exact h_same_trans v' x a ra' hx_lt h2 h3
            rw [(h_reps_spec v').2.2.1 x hx_in ra' hra'_in hx_ne] at hsc
            cases hsc
          · by_contra hne
            have hx_ne : x ≠ ry' := fun h => hne (Or.inr h)
            have hx_lt := (h_reps_spec v').2.1 x hx_in
            have hsc : sameCircleFlat D v' x ry' = true := by
              have h2 : sameCircleFlat D v' x y₂ = true := by
                rw [h_same_symm v' x y₂ hx_lt hy₂_lt]
                exact List.contains_iff_mem.mpr hxy
              have h3 : sameCircleFlat D v' y₂ ry' = true := by
                rwa [h_same_symm v' y₂ ry' hy₂_lt ((h_reps_spec v').2.1 ry' hry'_in)]
              exact h_same_trans v' x y₂ ry' hx_lt h2 h3
            rw [(h_reps_spec v').2.2.1 x hx_in ry' hry'_in hx_ne] at hsc
            cases hsc
        · rintro (h | h)
          · rw [h]
            have hsc' : sameCircleFlat D v' a ra' = true := by
              rwa [h_same_symm v' a ra' ha_lt ((h_reps_spec v').2.1 ra' hra'_in)]
            exact ⟨hra'_in, Or.inl (List.contains_iff_mem.mp hsc')⟩
          · rw [h]
            have hsc' : sameCircleFlat D v' y₂ ry' = true := by
              rwa [h_same_symm v' y₂ ry' hy₂_lt ((h_reps_spec v').2.1 ry' hry'_in)]
            exact ⟨hry'_in, Or.inr (List.contains_iff_mem.mp hsc')⟩
      have h_split_v := Finset.card_filter_add_card_filter_not P_act (s := Rv)
      have h_split_v' := Finset.card_filter_add_card_filter_not P_act (s := Rv')
      rw [h_inact_eq, h_act_v'] at h_split_v'
      rw [h_act_v] at h_split_v
      constructor
      · intro h_ab_f h_ay'_t
        have hne_ab : ra ≠ rb := by
          intro heq; subst heq
          have h1 : sameCircleFlat D v a ra = true := by
            rwa [h_same_symm v a ra ha_lt ((h_reps_spec v).2.1 ra hra_in)]
          have hsc := h_same_trans v a ra b ha_lt h1 hrb_sc
          rw [h_ab_f] at hsc; cases hsc
        have heq_ay' : ra' = ry' := by
          by_contra hne
          have h1 : sameCircleFlat D v' ra' y₂ = true :=
            h_same_trans v' ra' a y₂ ((h_reps_spec v').2.1 ra' hra'_in) hra'_sc h_ay'_t
          have h2 : sameCircleFlat D v' y₂ ry' = true := by
            rwa [h_same_symm v' y₂ ry' hy₂_lt ((h_reps_spec v').2.1 ry' hry'_in)]
          have hsc := h_same_trans v' ra' y₂ ry' ((h_reps_spec v').2.1 ra' hra'_in) h1 h2
          rw [(h_reps_spec v').2.2.1 ra' hra'_in ry' hry'_in hne] at hsc
          cases hsc
        have hc1 : ({ra, rb} : Finset ℕ).card = 2 := Finset.card_pair hne_ab
        have hc2 : ({ra', ry'} : Finset ℕ).card = 1 := by rw [heq_ay']; simp
        rw [hRv_card, hRv'_card, ← h_split_v, ← h_split_v', hc1, hc2]
        omega
      · intro h_ab_t h_ay'_f
        have heq_ab : ra = rb := by
          by_contra hne
          have h1 : sameCircleFlat D v ra b = true :=
            h_same_trans v ra a b ((h_reps_spec v).2.1 ra hra_in) hra_sc h_ab_t
          have h2 : sameCircleFlat D v b rb = true := by
            rwa [h_same_symm v b rb hb_lt ((h_reps_spec v).2.1 rb hrb_in)]
          have hsc := h_same_trans v ra b rb ((h_reps_spec v).2.1 ra hra_in) h1 h2
          rw [(h_reps_spec v).2.2.1 ra hra_in rb hrb_in hne] at hsc
          cases hsc
        have hne_ay' : ra' ≠ ry' := by
          intro heq; subst heq
          have h1 : sameCircleFlat D v' a ra' = true := by
            rwa [h_same_symm v' a ra' ha_lt ((h_reps_spec v').2.1 ra' hra'_in)]
          have hsc := h_same_trans v' a ra' y₂ ha_lt h1 hry'_sc
          rw [h_ay'_f] at hsc; cases hsc
        have hc1 : ({ra, rb} : Finset ℕ).card = 1 := by rw [heq_ab]; simp
        have hc2 : ({ra', ry'} : Finset ℕ).card = 2 := Finset.card_pair hne_ay'
        rw [hRv_card, hRv'_card, ← h_split_v, ← h_split_v', hc1, hc2]
        omega

    refine ⟨rfl, hv, hv'_len, ha_lt, hb_lt, ha_lt, hy₂_lt, ha_in_v'a, hb_in_v'y₂, ?_, ?_⟩
    · 
      intro h_ab_f
      have hb_not : b ∉ circleOfFlat D v a := by
        intro hbin
        have : sameCircleFlat D v a b = true := List.contains_iff_mem.mpr hbin
        rw [h_ab_f] at this; cases this
      have h_iter_same : ∀ t ≤ m - 1, (tau v')^[t] a = (tau v)^[t] a := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
            intro ht1
            have ht : t ≤ m - 1 := by omega
            rw [Function.iterate_succ_apply', iht ht,
                h_tau_swap _ (h_tau_iter v t a ha_lt).1 (h_tau_iter v t a ha_lt).2.1,
                ← Function.iterate_succ_apply' (tau v) t a]
            have hne_a : (tau v)^[t + 1] a ≠ a := hm_min (t + 1) (by omega) (by omega)
            have hne_b : (tau v)^[t + 1] a ≠ b :=
              fun heq => hb_not ((h_Cva_eq b).mpr (Or.inl ⟨t + 1, by omega, heq.symm⟩))
            exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
      have hb_in_v'a : b ∈ circleOfFlat D v' a := by
        have hm_step : (tau v')^[m] a = b := by
          have hms : m = (m - 1) + 1 := by omega
          rw [hms, Function.iterate_succ_apply', h_iter_same (m - 1) (le_refl _),
              h_tau_swap _ (h_tau_iter v (m - 1) a ha_lt).1 (h_tau_iter v (m - 1) a ha_lt).2.1,
              ← Function.iterate_succ_apply' (tau v) (m - 1) a, Nat.succ_eq_add_one, ← hms,
              hm_spec.2, Equiv.swap_apply_left]
        rw [← hm_step]
        exact (h_tau_iter v' m a ha_lt).2.2
      have hy₂_in_v'a : y₂ ∈ circleOfFlat D v' a := by
        have := ((h_circle_core v' a ha_lt).2.1 b hb_in_v'a).2.2
        rwa [h_res_v'.2.2.2] at this
      have h_ay₂_sc : sameCircleFlat D v' a y₂ = true := List.contains_iff_mem.mpr hy₂_in_v'a
      have h_merge_orb : ∀ p : ℕ, p ∈ circleOfFlat D v' a ↔ P_act p := by
        intro p
        rw [← h_act_eq p]
        constructor
        · exact Or.inl
        · rintro (hpa | hpy)
          · exact hpa
          · exact List.contains_iff_mem.mp
              (h_same_trans v' a y₂ p ha_lt h_ay₂_sc (List.contains_iff_mem.mpr hpy))
      refine ⟨h_merge_orb, ?_, h_rep_count_lemma.1 h_ab_f h_ay₂_sc⟩
      intro q hq hq_not
      exact h_passive q hq (mt (h_merge_orb q).mpr hq_not)
    · 
      intro h_ab_t
      have hb_in_Cva : b ∈ circleOfFlat D v a := List.contains_iff_mem.mp h_ab_t
      have hb_in_O : ∃ k < m, b = (tau v)^[k] a := by
        rcases (h_Cva_eq b).mp hb_in_Cva with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
        · exact ⟨k, hk, heq⟩
        · exfalso
          have hc1 := (h_sigmaArc_core ((tau v)^[k] a) (h_tau_iter v k a ha_lt).1).2.2.1
          rw [(h_tau_iter v k a ha_lt).2.1, ← heq, h_col_ab.1] at hc1
          exact Bool.not_ne_self c₀ hc1.symm
      obtain ⟨k, hk_lt, hbk⟩ := hb_in_O
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, Function.iterate_zero_apply] at hbk
        dsimp only [a, b] at hbk; omega
      have h_no_earlier_b : ∀ t < k, (tau v)^[t] a ≠ b := by
        intro t ht heq
        rw [hbk] at heq
        have hsplit : k = t + (k - t) := by omega
        rw [hsplit, Function.iterate_add_apply] at heq
        have hper : (tau v)^[k - t] a = a :=
          (h_tau_iter_inj v t a _ ha_lt (h_tau_iter v (k - t) a ha_lt).1 heq).symm
        exact hm_min (k - t) (by omega) (by omega) hper
      let U_2 : Set ℕ := {x | (∃ t < k, x = (tau v)^[t] a) ∨
        (∃ t < k, x = sigmaArcFlat D ((tau v)^[t] a))}
      have h_v'a_sub : ∀ x ∈ circleOfFlat D v' a, x ∈ U_2 := by
        refine (h_circle_core v' a ha_lt).2.2 U_2 (Or.inl ⟨0, hk_pos, rfl⟩) ?_
        intro z hz _
        constructor
        · rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · exact Or.inr ⟨t, ht, rfl⟩
          · rw [h_sigmaArc_inv _ (h_tau_iter v t a ha_lt).1]
            exact Or.inl ⟨t, ht, rfl⟩
        · rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
          · cases t with
            | zero =>
                simp only [Function.iterate_zero_apply]
                have hk_step : tau v' ((tau v)^[k - 1] a) = a := by
                  rw [h_tau_swap _ (h_tau_iter v (k - 1) a ha_lt).1 (h_tau_iter v (k - 1) a ha_lt).2.1,
                      ← Function.iterate_succ_apply' (tau v) (k - 1) a, Nat.succ_eq_add_one]
                  have hks : (k - 1) + 1 = k := by omega
                  rw [hks, ← hbk, Equiv.swap_apply_right]
                have hinv := (h_sigmaRes_all v' (sigmaArcFlat D ((tau v)^[k - 1] a))).2.2.1
                change sigmaResFlat v' (tau v' ((tau v)^[k - 1] a)) = _ at hinv
                rw [hk_step] at hinv
                exact Or.inr ⟨k - 1, by omega, hinv⟩
            | succ t' =>
                have ht'_step : tau v' ((tau v)^[t'] a) = (tau v)^[t' + 1] a := by
                  rw [h_tau_swap _ (h_tau_iter v t' a ha_lt).1 (h_tau_iter v t' a ha_lt).2.1,
                      ← Function.iterate_succ_apply' (tau v) t' a, Nat.succ_eq_add_one]
                  have hne_a : (tau v)^[t' + 1] a ≠ a := hm_min (t' + 1) (by omega) (by omega)
                  have hne_b : (tau v)^[t' + 1] a ≠ b := h_no_earlier_b (t' + 1) ht
                  exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
                have hinv := (h_sigmaRes_all v' (sigmaArcFlat D ((tau v)^[t'] a))).2.2.1
                change sigmaResFlat v' (tau v' ((tau v)^[t'] a)) = _ at hinv
                rw [ht'_step] at hinv
                exact Or.inr ⟨t', by omega, hinv⟩
          · change tau v' ((tau v)^[t] a) ∈ U_2
            rw [h_tau_swap _ (h_tau_iter v t a ha_lt).1 (h_tau_iter v t a ha_lt).2.1,
                ← Function.iterate_succ_apply' (tau v) t a, Nat.succ_eq_add_one]
            rcases (by omega : t + 1 < k ∨ t + 1 = k) with hlt | heq
            · have hne_a : (tau v)^[t + 1] a ≠ a := hm_min (t + 1) (by omega) (by omega)
              have hne_b : (tau v)^[t + 1] a ≠ b := h_no_earlier_b (t + 1) hlt
              rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
              exact Or.inl ⟨t + 1, hlt, rfl⟩
            · rw [heq, ← hbk, Equiv.swap_apply_right]
              exact Or.inl ⟨0, hk_pos, rfl⟩
      have hb_not_U2 : b ∉ U_2 := by
        rintro (⟨t, ht, heq⟩ | ⟨t, _, heq⟩)
        · exact h_no_earlier_b t ht heq.symm
        · have hc1 := (h_sigmaArc_core ((tau v)^[t] a) (h_tau_iter v t a ha_lt).1).2.2.1
          rw [(h_tau_iter v t a ha_lt).2.1, ← heq, h_col_ab.1] at hc1
          exact Bool.not_ne_self c₀ hc1.symm
      have h_ay₂_f : sameCircleFlat D v' a y₂ = false := by
        cases hsc : sameCircleFlat D v' a y₂
        · rfl
        · exfalso
          have hy₂_in : y₂ ∈ circleOfFlat D v' a := List.contains_iff_mem.mp hsc
          have hb_in : b ∈ circleOfFlat D v' a := by
            have := ((h_circle_core v' a ha_lt).2.1 y₂ hy₂_in).2.2
            rwa [h_res_v'.2.2.1] at this
          exact hb_not_U2 (h_v'a_sub b hb_in)
      have h_Pact_eq_Cva : ∀ p : ℕ, p ∈ circleOfFlat D v a ↔ P_act p := by
        intro p
        constructor
        · exact Or.inl
        · rintro (hpa | hpb)
          · exact hpa
          · exact List.contains_iff_mem.mp
              (h_same_trans v a b p ha_lt h_ab_t (List.contains_iff_mem.mpr hpb))
      refine ⟨h_ay₂_f, fun p => (h_Pact_eq_Cva p).trans (h_act_eq p).symm, ?_,
        h_rep_count_lemma.2 h_ab_t h_ay₂_f⟩
      intro q hq hq_not
      exact h_passive q hq (mt (h_Pact_eq_Cva q).mpr hq_not)

  intro hTF hCob crsL crsR csign objOfL objOfR idxOfL idxOfR
    h_cb hDataL hDataR hMatchSpec
  obtain ⟨hDC, _, hSurg⟩ := hPart12 (crsL ++ crsR) csign h_cb
  clear hPart12
  let D := crsL ++ crsR
  let nL := crsL.length
  let nR := crsR.length
  let n := D.length
  let B := subFrontier crsL
  let csL := csign.take nL
  let csR := csign.drop nL
  let colL := subFrontierCol crsL csL
  let colR := subFrontierCol crsR csR
  let UL := khScanUnreduced crsL
  let UR := khScanUnreduced crsR

  obtain ⟨hL_len, hL_cnt2, hL_Biff, hL_arc, hL_port, hL_v, _, hL_valid, hL_obj, hL_idx, _⟩ := hDataL
  obtain ⟨hR_len, hR_cnt2, hR_Biff, hR_arc, hR_port, hR_v, _, hR_valid, hR_obj, hR_idx, _⟩ := hDataR
  have ⟨hD_pos, hD_len, hD_arc, hD_arc_uniq, hD_res, hD_orb, hD_symm, hD_trans,
    hD_reps, hD_valid_iff, _, hD_allValid_nd, hD_allValid_iff⟩ := hDC

  have hIntEq : ∀ a b : ℤ, khIntEq a b = true ↔ a = b :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPopcnt : ∀ c bits : ℕ, bits < (1 <<< c) →
      khPopcount bits = ((List.range c).filter (khTestBit bits)).length :=
    hTF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

  have hnL_def : nL = crsL.length := rfl
  have hnR_def : nR = crsR.length := rfl
  have hn_def : n = (crsL ++ crsR).length := rfl
  have hn_eq : n = nL + nR := List.length_append

  have h_getD_append_left : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
      i < xs.length → (xs ++ ys).getD i d = xs.getD i d := by
    intro α xs ys i d hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have h_getD_append_right : ∀ {α : Type} (xs ys : List α) (j : ℕ) (d : α),
      (xs ++ ys).getD (xs.length + j) d = ys.getD j d := by
    intro α xs ys j d
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

  have h_getD_map_range : ∀ {α : Type} (N : ℕ) (f : ℕ → α) (i : ℕ) (d : α),
      i < N → ((List.range N).map f).getD i d = f i := by
    intro α N f i d hi
    simp [List.getD_eq_getElem?_getD, hi]

  have h_find_range : ∀ (N : ℕ) (P : ℕ → Bool) (r : ℕ),
      (List.range N).find? P = some r ↔ r < N ∧ P r = true ∧ ∀ q < r, P q = false := by
    intro N P
    induction N with
    | zero => intro r; simp
    | succ N ih =>
        intro r
        rw [List.range_succ, List.find?_append]
        cases hN : (List.range N).find? P with
        | some x =>
            simp only [Option.some_or, Option.some.injEq]
            obtain ⟨hx_lt, hPx, hqx⟩ := (ih x).mp hN
            constructor
            · rintro rfl; exact ⟨by omega, hPx, hqx⟩
            · rintro ⟨_, hPr, hqr⟩
              have h1 : ¬ x < r := fun hlt => by rw [hqr x hlt] at hPx; cases hPx
              have h2 : ¬ r < x := fun hlt => by rw [hqx r hlt] at hPr; cases hPr
              omega
        | none =>
            simp only [Option.none_or, List.find?_cons, List.find?_nil]
            have hnone : ∀ q < N, P q = false := by
              intro q hq
              have hnot := List.find?_eq_none.mp hN q (List.mem_range.mpr hq)
              cases hpq : P q
              · rfl
              · exact absurd hpq hnot
            cases hPN : P N
            · simp only [reduceCtorEq, false_iff, not_and]
              intro hr hPr _
              rcases (by omega : r < N ∨ r = N) with hlt | rfl
              · rw [hnone r hlt] at hPr; cases hPr
              · rw [hPN] at hPr; cases hPr
            · simp only [Option.some.injEq]
              constructor
              · rintro rfl; exact ⟨by omega, hPN, hnone⟩
              · rintro ⟨hr, hPr, _⟩
                rcases (by omega : r < N ∨ r = N) with hlt | rfl
                · rw [hnone r hlt] at hPr; cases hPr
                · rfl

  have h_ins_perm : ∀ (x : ℕ) (ys : List ℕ), (insertSortedNat x ys).Perm (x :: ys) := by
    intro x ys
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        unfold insertSortedNat
        cases Nat.ble x y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ih.cons y).trans (List.Perm.swap x y ys)
        · simp only [↓reduceIte]
          exact List.Perm.refl _
  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih =>
        unfold sortNatList
        exact (h_ins_perm x (sortNatList xs)).trans (ih.cons x)

  have h_strict_eq : ∀ (l₁ l₂ : List ℕ),
      List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hmem
        cases l₂ with
        | nil => rfl
        | cons b bs => cases (hmem b).mpr List.mem_cons_self
    | cons a as ih =>
        intro l₂ hpw1 hpw2 hmem
        cases l₂ with
        | nil => cases (hmem a).mp List.mem_cons_self
        | cons b bs =>
            rw [List.pairwise_cons] at hpw1 hpw2
            have hab : a = b := by
              have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
              have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
              rcases List.mem_cons.mp ha with rfl | habs
              · rfl
              · rcases List.mem_cons.mp hb with rfl | hbas
                · rfl
                · have h1 := hpw2.1 a habs
                  have h2 := hpw1.1 b hbas
                  omega
            subst hab
            congr 1
            apply ih bs hpw1.2 hpw2.2
            intro x
            constructor
            · intro hx
              have hxa : a < x := hpw1.1 x hx
              rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxbs
              · omega
              · exact hxbs
            · intro hx
              have hxa : a < x := hpw2.1 x hx
              rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxas
              · omega
              · exact hxas

  have h_count_arcs : ∀ (crs : PlanarDiagram) (cs : List Bool),
      cs.length = crs.length →
      ∀ a : ℕ, (diagramAllArcsFlat crs).count a =
        (khColoredPortArcs crs cs true).count a + (khColoredPortArcs crs cs false).count a := by
    intro crs
    induction crs with
    | nil => intro cs _ a; simp [diagramAllArcsFlat, khColoredPortArcs]
    | cons c ds ih =>
        intro cs hlen a
        cases cs with
        | nil => simp at hlen
        | cons s ss =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have ih_a := ih ss hlen a
            cases s
            · change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss false).count a
              simp only [List.count_append, List.count_cons, List.count_nil]; omega
            · change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat ds).count a =
                ([c.1, c.2.2.1] ++ khColoredPortArcs ds ss true).count a +
                ([c.2.1, c.2.2.2.1] ++ khColoredPortArcs ds ss false).count a
              simp only [List.count_append, List.count_cons, List.count_nil]; omega

  
  let req := (List.range (2 * n)).map (fun k => k + 1)
  have h_cb_in := h_cb
  unfold isCheckerboardColoredBool at h_cb_in
  dsimp only at h_cb_in
  have h_cb123 := (Bool.and_eq_true _ _).mp h_cb_in
  have h_cb12 := (Bool.and_eq_true _ _).mp h_cb123.1
  have h_cb1 := (Bool.and_eq_true _ _).mp h_cb12.1
  have h_len_cs : csign.length = n := beq_iff_eq.mp h_cb1.2
  have h_s_true : sortNatList (khColoredPortArcs D csign true) = req := beq_iff_eq.mp h_cb12.2
  have h_s_false : sortNatList (khColoredPortArcs D csign false) = req := beq_iff_eq.mp h_cb123.2
  have h_len_csL : csL.length = nL := List.length_take_of_le (by omega)
  have h_len_csR : csR.length = nR := by simp only [csR, List.length_drop]; omega
  have h_cs_split : csL ++ csR = csign := List.take_append_drop nL csign

  have h_port_split : ∀ colB : Bool,
      khColoredPortArcs D csign colB =
        khColoredPortArcs crsL csL colB ++ khColoredPortArcs crsR csR colB := by
    intro colB
    change khColoredPortArcs (crsL ++ crsR) csign colB = _
    rw [← h_cs_split]
    unfold khColoredPortArcs
    rw [List.zip_append h_len_csL.symm, List.flatMap_append]

  have h_req_nodup : req.Nodup :=
    List.Nodup.map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range
  have h_perm_true : (khColoredPortArcs D csign true).Perm req := by
    have hp := (h_sort_perm (khColoredPortArcs D csign true)).symm
    rwa [h_s_true] at hp
  have h_perm_false : (khColoredPortArcs D csign false).Perm req := by
    have hp := (h_sort_perm (khColoredPortArcs D csign false)).symm
    rwa [h_s_false] at hp
  have h_cnt_true : ∀ a : ℕ,
      (khColoredPortArcs crsL csL true).count a + (khColoredPortArcs crsR csR true).count a =
        req.count a := by
    intro a; rw [← List.count_append, ← h_port_split true]; exact h_perm_true.count_eq a
  have h_cnt_false : ∀ a : ℕ,
      (khColoredPortArcs crsL csL false).count a + (khColoredPortArcs crsR csR false).count a =
        req.count a := by
    intro a; rw [← List.count_append, ← h_port_split false]; exact h_perm_false.count_eq a
  have h_req_le1 : ∀ a : ℕ, req.count a ≤ 1 := by
    intro a; rw [h_req_nodup.count]; split_ifs <;> omega

  have hUL_fr : UL.frontier = B := hL_valid.1
  have hFrontL : IsBipartiteFrontier B colL := hL_valid.2.1
  have hFrontR : IsBipartiteFrontier (subFrontier crsR) colR := hR_valid.2.1

  have hFrontEq : subFrontier crsR = B := by
    apply h_strict_eq _ _ hFrontR.1 hFrontL.1
    intro a
    rw [hR_Biff, hL_Biff]
    have hcL := h_count_arcs crsL csL h_len_csL a
    have hcR := h_count_arcs crsR csR h_len_csR a
    have ht := h_cnt_true a
    have hf := h_cnt_false a
    have hr := h_req_le1 a
    have hbL := hL_cnt2 a
    have hbR := hR_cnt2 a
    omega

  have hColFlip : ∀ a ∈ B, colR a = !colL a := by
    intro a ha
    have hcL1 : (diagramAllArcsFlat crsL).count a = 1 := (hL_Biff a).mp ha
    have hcL := h_count_arcs crsL csL h_len_csL a
    have ht := h_cnt_true a
    have hf := h_cnt_false a
    have hr := h_req_le1 a
    have h_sum1 : (khColoredPortArcs crsL csL true).count a +
        (khColoredPortArcs crsR csR true).count a = 1 := by omega
    dsimp only [colL, colR]
    unfold subFrontierCol
    cases hL : (khColoredPortArcs crsL csL true).contains a <;>
      cases hR : (khColoredPortArcs crsR csR true).contains a
    · exfalso
      have hnL : (khColoredPortArcs crsL csL true).count a = 0 := by
        by_contra hpos
        rw [List.contains_iff_mem.mpr (List.count_pos_iff.mp (by omega))] at hL; cases hL
      have hnR : (khColoredPortArcs crsR csR true).count a = 0 := by
        by_contra hpos
        rw [List.contains_iff_mem.mpr (List.count_pos_iff.mp (by omega))] at hR; cases hR
      omega
    · rfl
    · rfl
    · exfalso
      have hpL := List.count_pos_iff.mpr (List.contains_iff_mem.mp hL)
      have hpR := List.count_pos_iff.mpr (List.contains_iff_mem.mp hR)
      omega

  have hSubMatchL : ∀ vL : List Bool, vL.length = nL →
      IsBipartiteMatching B colL (cpucSubMatching crsL vL) :=
    fun vL hvL => (hL_v vL hvL).2.2.2.2.2.2.2.1

  have hSubMatchR : ∀ vR : List Bool, vR.length = nR →
      IsBipartiteMatching B colL (cpucSubMatching crsR vR) := by
    intro vR hvR
    obtain ⟨hSortM, hFlatM, hPairsM⟩ := (hR_v vR hvR).2.2.2.2.2.2.2.1
    rw [hFrontEq] at hFlatM
    refine ⟨hSortM, hFlatM, ?_⟩
    intro p hp
    obtain ⟨hlt, hneq⟩ := hPairsM p hp
    have hp1_in : p.1 ∈ B := by
      rw [← hFlatM, (h_sort_perm _).mem_iff, List.mem_flatMap]
      exact ⟨p, hp, by simp⟩
    have hp2_in : p.2 ∈ B := by
      rw [← hFlatM, (h_sort_perm _).mem_iff, List.mem_flatMap]
      exact ⟨p, hp, by simp⟩
    change colR p.1 ≠ colR p.2 at hneq
    rw [hColFlip p.1 hp1_in, hColFlip p.2 hp2_in] at hneq
    exact ⟨hlt, fun heq => hneq (congrArg Bool.not heq)⟩

  have h_open_iff : ∀ (crs : PlanarDiagram) (w : List Bool) (p : ℕ),
      (cpucIsOpenOrbit crs w p = false ↔ ∀ x ∈ circleOfFlat crs w p, sigmaArcFlat crs x ≠ x) ∧
      (cpucIsOpenOrbit crs w p = true ↔ ∃ x ∈ circleOfFlat crs w p, sigmaArcFlat crs x = x) := by
    intro crs w p
    unfold cpucIsOpenOrbit
    cases ha : (circleOfFlat crs w p).all (fun x => !Nat.beq (sigmaArcFlat crs x) x)
    · obtain ⟨x, hx_in, hx_f⟩ := List.all_eq_false.mp ha
      have hxeq : sigmaArcFlat crs x = x := by
        cases hb : Nat.beq (sigmaArcFlat crs x) x
        · exfalso; apply hx_f; rw [hb]; rfl
        · exact Nat.eq_of_beq_eq_true hb
      exact ⟨⟨fun h => by simp at h, fun hall => absurd hxeq (hall x hx_in)⟩,
             ⟨fun _ => ⟨x, hx_in, hxeq⟩, fun _ => rfl⟩⟩
    · have hall := List.all_eq_true.mp ha
      have hne : ∀ x ∈ circleOfFlat crs w p, sigmaArcFlat crs x ≠ x := by
        intro x hx heq
        have h1 := hall x hx
        have hb : Nat.beq (sigmaArcFlat crs x) x = true := Nat.beq_eq.mpr heq
        rw [hb] at h1
        cases h1
      exact ⟨⟨fun _ => hne, fun _ => rfl⟩,
             ⟨fun h => by simp at h, fun ⟨x, hx, heq⟩ => absurd heq (hne x hx)⟩⟩

  have h_nodup_sum_int : ∀ (l : List ℕ) (w : ℕ → ℤ),
      l.Nodup → (l.map w).sum = ∑ u ∈ l.toFinset, w u := by
    intro l w hnd
    induction l with
    | nil => simp
    | cons u us ih =>
        obtain ⟨hu, hus⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (mt List.mem_toFinset.mp hu), ih hus]

  
  have hGluedAll : ∀ (vL vR : List Bool), vL.length = nL → vR.length = nR →
      let v := vL ++ vR
      let ML := cpucSubMatching crsL vL
      let MR := cpucSubMatching crsR vR
      let cycs := khCyclesOfMatchings ML MR
      (khCyclesOfMatchings MR ML = cycs ∧
       (∀ p < 4 * nL,
         (cpucIsOpenOrbit crsL vL p = false →
           (∀ x : ℕ, x ∈ circleOfFlat D v p ↔ x ∈ circleOfFlat crsL vL p)) ∧
         (cpucIsOpenOrbit crsL vL p = true →
           ∀ a ∈ B, cpucSubPortOfArc crsL a ∈ circleOfFlat crsL vL p →
             let k := khCycleIdxOfPt cycs a
             ∀ x : ℕ, x ∈ circleOfFlat D v p ↔
               (∃ b ∈ cycs.getD k [],
                 x ∈ circleOfFlat crsL vL (cpucSubPortOfArc crsL b) ∨
                 ∃ y ∈ circleOfFlat crsR vR (cpucSubPortOfArc crsR b), x = 4 * nL + y))) ∧
       (∀ pR < 4 * nR,
         (cpucIsOpenOrbit crsR vR pR = false →
           (∀ x : ℕ, x ∈ circleOfFlat D v (4 * nL + pR) ↔
             ∃ y ∈ circleOfFlat crsR vR pR, x = 4 * nL + y)) ∧
         (cpucIsOpenOrbit crsR vR pR = true →
           ∀ a ∈ B, cpucSubPortOfArc crsR a ∈ circleOfFlat crsR vR pR →
             let k := khCycleIdxOfPt cycs a
             ∀ x : ℕ, x ∈ circleOfFlat D v (4 * nL + pR) ↔
               (∃ b ∈ cycs.getD k [],
                 x ∈ circleOfFlat crsL vL (cpucSubPortOfArc crsL b) ∨
                 ∃ y ∈ circleOfFlat crsR vR (cpucSubPortOfArc crsR b), x = 4 * nL + y)))) ∧
      (∀ f : List Bool, isValidLeeGen D (v, f) = true →
        leePGrading D (v, f) =
          (((cpucIntCircleReps crsL vL).map (fun p => if f.getD p false then (1 : ℤ) else -1)).sum) +
          (((cpucIntCircleReps crsR vR).map (fun pR => if f.getD (4 * nL + pR) false then (1 : ℤ) else -1)).sum) +
          (((List.range cycs.length).map (fun k =>
            if f.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false then (1 : ℤ) else -1)).sum)) := by
    intro vL vR hvL hvR
    let v := vL ++ vR
    let ML := cpucSubMatching crsL vL
    let MR := cpucSubMatching crsR vR
    let cycs := khCyclesOfMatchings ML MR
    let pL := cpucSubPortOfArc crsL
    let pR := cpucSubPortOfArc crsR
    let arcsL := diagramAllArcsFlat crsL
    let arcsR := diagramAllArcsFlat crsR
    let arcsD := diagramAllArcsFlat D

    have harcsL_len : arcsL.length = 4 * nL := hL_len
    have harcsR_len : arcsR.length = 4 * nR := hR_len
    have harcsD_eq : arcsD = arcsL ++ arcsR := List.flatMap_append
    have hML : IsBipartiteMatching B colL ML := hSubMatchL vL hvL
    have hMR : IsBipartiteMatching B colL MR := hSubMatchR vR hvR
    have hCycSymm : khCyclesOfMatchings MR ML = cycs :=
      ((hCob.2.2.1 B colL hFrontL).1 MR ML hMR hML).1
    obtain ⟨hCycK, hCycA, hCycEqv⟩ := hMatchSpec.2.1 ML MR hML hMR

    obtain ⟨hLv_orb, hLv_symm, hLv_trans, hLv_reps_nd, hLv_reps_lt, hLv_reps_disj,
      _, _, hLv_partner, hLv_open⟩ := hL_v vL hvL
    obtain ⟨hRv_orb, hRv_symm, hRv_trans, hRv_reps_nd, hRv_reps_lt, hRv_reps_disj,
      _, _, hRv_partner, hRv_open⟩ := hR_v vR hvR

    have hpR_spec : ∀ a ∈ B,
        pR a < 4 * nR ∧ arcsR.getD (pR a) 0 = a ∧
        ∀ y < 4 * nR, arcsR.getD y 0 = a → y = pR a := by
      intro a ha
      exact hR_port a (hFrontEq.symm ▸ ha)

    have h_res_gluedL : ∀ p < 4 * nL, sigmaResFlat v p = sigmaResFlat vL p := by
      intro p hp
      unfold sigmaResFlat
      dsimp only
      have hgd : v.getD (p / 4) false = vL.getD (p / 4) false :=
        h_getD_append_left vL vR (p / 4) false (by omega)
      rw [hgd]

    have h_res_gluedR : ∀ y : ℕ, sigmaResFlat v (4 * nL + y) = 4 * nL + sigmaResFlat vR y := by
      intro y
      unfold sigmaResFlat
      dsimp only
      have hdiv : (4 * nL + y) / 4 = nL + y / 4 := by omega
      have hmod : (4 * nL + y) % 4 = y % 4 := by omega
      have hgd : v.getD (nL + y / 4) false = vR.getD (y / 4) false := by
        dsimp only [v]; rw [← hvL]; exact h_getD_append_right vL vR (y / 4) false
      rw [hdiv, hmod, hgd]
      omega

    have h_arc_gluedL : ∀ p < 4 * nL,
        (sigmaArcFlat crsL p ≠ p → sigmaArcFlat D p = sigmaArcFlat crsL p) ∧
        (sigmaArcFlat crsL p = p →
          arcsL.getD p 0 ∈ B ∧ p = pL (arcsL.getD p 0) ∧
          sigmaArcFlat D p = 4 * nL + pR (arcsL.getD p 0)) := by
      intro p hp
      obtain ⟨hq_lt, _, hq_arc, h_fix_iff, _⟩ := hL_arc p hp
      have hp_D : p < 4 * n := by omega
      have hgd_p : arcsD.getD p 0 = arcsL.getD p 0 := by
        rw [harcsD_eq]; exact h_getD_append_left arcsL arcsR p 0 (by omega)
      constructor
      · intro hne
        have hq_D : sigmaArcFlat crsL p < 4 * n := by omega
        have hgd_q : arcsD.getD (sigmaArcFlat crsL p) 0 = arcsL.getD (sigmaArcFlat crsL p) 0 := by
          rw [harcsD_eq]; exact h_getD_append_left arcsL arcsR _ 0 (by omega)
        exact hD_arc_uniq p (sigmaArcFlat crsL p) hp_D hq_D hne.symm
          (hgd_p.trans (hq_arc.symm.trans hgd_q.symm))
      · intro hfix
        have ha_in : arcsL.getD p 0 ∈ B := h_fix_iff.mp hfix
        have hp_eq : p = pL (arcsL.getD p 0) := (hL_port _ ha_in).2.2 p hp rfl
        obtain ⟨hpR_lt, hpR_arc, _⟩ := hpR_spec (arcsL.getD p 0) ha_in
        have hq_D : 4 * nL + pR (arcsL.getD p 0) < 4 * n := by omega
        have hgd_q : arcsD.getD (4 * nL + pR (arcsL.getD p 0)) 0 = arcsL.getD p 0 := by
          rw [harcsD_eq, ← hL_len]
          exact (h_getD_append_right arcsL arcsR _ 0).trans hpR_arc
        refine ⟨ha_in, hp_eq,
          hD_arc_uniq p (4 * nL + pR (arcsL.getD p 0)) hp_D hq_D (by omega)
            (hgd_p.trans hgd_q.symm)⟩

    have h_arc_gluedR : ∀ y < 4 * nR,
        (sigmaArcFlat crsR y ≠ y → sigmaArcFlat D (4 * nL + y) = 4 * nL + sigmaArcFlat crsR y) ∧
        (sigmaArcFlat crsR y = y →
          arcsR.getD y 0 ∈ B ∧ y = pR (arcsR.getD y 0) ∧
          sigmaArcFlat D (4 * nL + y) = pL (arcsR.getD y 0)) := by
      intro y hy
      obtain ⟨hz_lt, _, hz_arc, h_fix_iff, _⟩ := hR_arc y hy
      have hy_D : 4 * nL + y < 4 * n := by omega
      have hgd_y : arcsD.getD (4 * nL + y) 0 = arcsR.getD y 0 := by
        rw [harcsD_eq, ← hL_len]; exact h_getD_append_right arcsL arcsR y 0
      constructor
      · intro hne
        have hz_D : 4 * nL + sigmaArcFlat crsR y < 4 * n := by omega
        have hgd_z : arcsD.getD (4 * nL + sigmaArcFlat crsR y) 0 =
            arcsR.getD (sigmaArcFlat crsR y) 0 := by
          rw [harcsD_eq, ← hL_len]; exact h_getD_append_right arcsL arcsR _ 0
        exact hD_arc_uniq (4 * nL + y) (4 * nL + sigmaArcFlat crsR y) hy_D hz_D (by omega)
          (hgd_y.trans (hz_arc.symm.trans hgd_z.symm))
      · intro hfix
        have ha_inR : arcsR.getD y 0 ∈ subFrontier crsR := h_fix_iff.mp hfix
        have ha_in : arcsR.getD y 0 ∈ B := hFrontEq ▸ ha_inR
        have hy_eq : y = pR (arcsR.getD y 0) := (hR_port _ ha_inR).2.2 y hy rfl
        obtain ⟨hpL_lt, hpL_arc, _⟩ := hL_port (arcsR.getD y 0) ha_in
        have hq_D : pL (arcsR.getD y 0) < 4 * n := by dsimp only [pL]; omega
        have hgd_q : arcsD.getD (pL (arcsR.getD y 0)) 0 = arcsR.getD y 0 := by
          rw [harcsD_eq]
          exact (h_getD_append_left arcsL arcsR _ 0 (by dsimp only [pL]; omega)).trans hpL_arc
        refine ⟨ha_in, hy_eq,
          hD_arc_uniq (4 * nL + y) (pL (arcsR.getD y 0)) hy_D hq_D (by dsimp only [pL]; omega)
            (hgd_y.trans hgd_q.symm)⟩

    have h_incl_L : ∀ p < 4 * nL, ∀ x ∈ circleOfFlat crsL vL p, x ∈ circleOfFlat D v p := by
      intro p hp
      have hp_D : p < 4 * n := by omega
      refine (hLv_orb p hp).2.2.2.2.2.2 {z | z ∈ circleOfFlat D v p} (hD_orb v p hp_D).1 ?_
      intro z hz hz_lt
      constructor
      · by_cases hfix : sigmaArcFlat crsL z = z
        · rwa [hfix]
        · rw [← (h_arc_gluedL z hz_lt).1 hfix]
          exact ((hD_orb v p hp_D).2.1 z hz).2.1
      · rw [← h_res_gluedL z hz_lt]
        exact ((hD_orb v p hp_D).2.1 z hz).2.2

    have h_incl_R : ∀ y < 4 * nR, ∀ z ∈ circleOfFlat crsR vR y,
        4 * nL + z ∈ circleOfFlat D v (4 * nL + y) := by
      intro y hy
      have hy_D : 4 * nL + y < 4 * n := by omega
      refine (hRv_orb y hy).2.2.2.2.2.2 {z | 4 * nL + z ∈ circleOfFlat D v (4 * nL + y)}
        (hD_orb v (4 * nL + y) hy_D).1 ?_
      intro z hz hz_lt
      change 4 * nL + z ∈ circleOfFlat D v (4 * nL + y) at hz
      change 4 * nL + sigmaArcFlat crsR z ∈ circleOfFlat D v (4 * nL + y) ∧
             4 * nL + sigmaResFlat vR z ∈ circleOfFlat D v (4 * nL + y)
      constructor
      · by_cases hfix : sigmaArcFlat crsR z = z
        · rwa [hfix]
        · rw [← (h_arc_gluedR z hz_lt).1 hfix]
          exact ((hD_orb v (4 * nL + y) hy_D).2.1 (4 * nL + z) hz).2.1
      · rw [← h_res_gluedR z]
        exact ((hD_orb v (4 * nL + y) hy_D).2.1 (4 * nL + z) hz).2.2

    have h_closed_L : ∀ p < 4 * nL, cpucIsOpenOrbit crsL vL p = false →
        ∀ x : ℕ, x ∈ circleOfFlat D v p ↔ x ∈ circleOfFlat crsL vL p := by
      intro p hp hcl x
      have h_no_fix := (h_open_iff crsL vL p).1.mp hcl
      have hp_D : p < 4 * n := by omega
      constructor
      · intro hx
        refine (hD_orb v p hp_D).2.2 {z | z ∈ circleOfFlat crsL vL p}
          (hLv_orb p hp).2.2.2.2.1 ?_ x hx
        intro z hz _
        have hz_lt : z < 4 * nL := ((hLv_orb p hp).2.2.2.2.2.1 z hz).1
        rw [(h_arc_gluedL z hz_lt).1 (h_no_fix z hz), h_res_gluedL z hz_lt]
        exact ⟨((hLv_orb p hp).2.2.2.2.2.1 z hz).2.1, ((hLv_orb p hp).2.2.2.2.2.1 z hz).2.2⟩
      · exact h_incl_L p hp x

    have h_closed_R : ∀ pR₀ < 4 * nR, cpucIsOpenOrbit crsR vR pR₀ = false →
        ∀ x : ℕ, x ∈ circleOfFlat D v (4 * nL + pR₀) ↔
          ∃ y ∈ circleOfFlat crsR vR pR₀, x = 4 * nL + y := by
      intro pR₀ hpR₀ hcl x
      have h_no_fix := (h_open_iff crsR vR pR₀).1.mp hcl
      have hp_D : 4 * nL + pR₀ < 4 * n := by omega
      constructor
      · intro hx
        refine (hD_orb v (4 * nL + pR₀) hp_D).2.2
          {z | ∃ y ∈ circleOfFlat crsR vR pR₀, z = 4 * nL + y}
          ⟨pR₀, (hRv_orb pR₀ hpR₀).2.2.2.2.1, rfl⟩ ?_ x hx
        rintro _ ⟨y, hy, rfl⟩ _
        have hy_lt : y < 4 * nR := ((hRv_orb pR₀ hpR₀).2.2.2.2.2.1 y hy).1
        rw [(h_arc_gluedR y hy_lt).1 (h_no_fix y hy), h_res_gluedR y]
        exact ⟨⟨sigmaArcFlat crsR y, ((hRv_orb pR₀ hpR₀).2.2.2.2.2.1 y hy).2.1, rfl⟩,
               ⟨sigmaResFlat vR y, ((hRv_orb pR₀ hpR₀).2.2.2.2.2.1 y hy).2.2, rfl⟩⟩
      · rintro ⟨y, hy, rfl⟩
        exact h_incl_R pR₀ hpR₀ y hy

    let OD (k : ℕ) : Set ℕ :=
      {x | ∃ b ∈ cycs.getD k [],
        x ∈ circleOfFlat crsL vL (pL b) ∨
        ∃ y ∈ circleOfFlat crsR vR (pR b), x = 4 * nL + y}

    have h_OD_closed : ∀ k < cycs.length, ∀ x ∈ OD k, x < 4 * n →
        sigmaArcFlat D x ∈ OD k ∧ sigmaResFlat v x ∈ OD k := by
      intro k hk x hx _
      rcases hx with ⟨b, hb_cyc, hxL | ⟨y, hyR, rfl⟩⟩
      · have hb_B : b ∈ B := (hCycK k hk).2.2 b hb_cyc
        have hpLb_lt : pL b < 4 * nL := (hL_port b hb_B).1
        have hx_lt : x < 4 * nL := ((hLv_orb (pL b) hpLb_lt).2.2.2.2.2.1 x hxL).1
        have hkb : k = khCycleIdxOfPt cycs b := ((hCycA b hb_B).2.2 k hk).mp hb_cyc
        constructor
        · by_cases hfix : sigmaArcFlat crsL x = x
          · have hx_bdry := ((hLv_partner b hb_B).2.2.2.2 x hxL).mp hfix
            have hex_b' : ∃ b' ∈ cycs.getD k [], b' ∈ B ∧ x = pL b' := by
              rcases hx_bdry with rfl | rfl
              · exact ⟨b, hb_cyc, hb_B, rfl⟩
              · let b' := khPartner ML b
                have hb'_B : b' ∈ B := (hLv_partner b hb_B).1
                have h_eqv : Relation.EqvGen
                    (fun u w => khPartner ML u = w ∨ khPartner MR u = w) b b' :=
                  Relation.EqvGen.rel b b' (Or.inl rfl)
                have h_idx := (hCycEqv b hb_B b' hb'_B).mpr h_eqv
                have hb'_cyc : b' ∈ cycs.getD k [] :=
                  ((hCycA b' hb'_B).2.2 k hk).mpr (hkb.trans h_idx)
                exact ⟨b', hb'_cyc, hb'_B, rfl⟩
            obtain ⟨b', hb'_cyc, hb'_B, rfl⟩ := hex_b'
            have harc_eq : arcsL.getD (pL b') 0 = b' := (hL_port b' hb'_B).2.1
            have hpLb'_lt : pL b' < 4 * nL := (hL_port b' hb'_B).1
            rw [((h_arc_gluedL (pL b') hpLb'_lt).2 hfix).2.2, harc_eq]
            exact ⟨b', hb'_cyc, Or.inr ⟨pR b', (hRv_orb (pR b') (hpR_spec b' hb'_B).1).2.2.2.2.1, rfl⟩⟩
          · rw [(h_arc_gluedL x hx_lt).1 hfix]
            exact ⟨b, hb_cyc, Or.inl (((hLv_orb (pL b) hpLb_lt).2.2.2.2.2.1 x hxL).2.1)⟩
        · rw [h_res_gluedL x hx_lt]
          exact ⟨b, hb_cyc, Or.inl (((hLv_orb (pL b) hpLb_lt).2.2.2.2.2.1 x hxL).2.2)⟩
      · have hb_B : b ∈ B := (hCycK k hk).2.2 b hb_cyc
        have hb_BR : b ∈ subFrontier crsR := hFrontEq.symm ▸ hb_B
        have hpRb_lt : pR b < 4 * nR := (hpR_spec b hb_B).1
        have hy_lt : y < 4 * nR := ((hRv_orb (pR b) hpRb_lt).2.2.2.2.2.1 y hyR).1
        have hkb : k = khCycleIdxOfPt cycs b := ((hCycA b hb_B).2.2 k hk).mp hb_cyc
        constructor
        · by_cases hfix : sigmaArcFlat crsR y = y
          · have hy_bdry := ((hRv_partner b hb_BR).2.2.2.2 y hyR).mp hfix
            have hex_b' : ∃ b' ∈ cycs.getD k [], b' ∈ B ∧ y = pR b' := by
              rcases hy_bdry with rfl | rfl
              · exact ⟨b, hb_cyc, hb_B, rfl⟩
              · let b' := khPartner MR b
                have hb'_B : b' ∈ B := (hMatchSpec.1 MR b hMR hb_B).1
                have h_eqv : Relation.EqvGen
                    (fun u w => khPartner ML u = w ∨ khPartner MR u = w) b b' :=
                  Relation.EqvGen.rel b b' (Or.inr rfl)
                have h_idx := (hCycEqv b hb_B b' hb'_B).mpr h_eqv
                have hb'_cyc : b' ∈ cycs.getD k [] :=
                  ((hCycA b' hb'_B).2.2 k hk).mpr (hkb.trans h_idx)
                exact ⟨b', hb'_cyc, hb'_B, rfl⟩
            obtain ⟨b', hb'_cyc, hb'_B, rfl⟩ := hex_b'
            have harc_eq : arcsR.getD (pR b') 0 = b' := (hpR_spec b' hb'_B).2.1
            have hpRb'_lt : pR b' < 4 * nR := (hpR_spec b' hb'_B).1
            rw [((h_arc_gluedR (pR b') hpRb'_lt).2 hfix).2.2, harc_eq]
            exact ⟨b', hb'_cyc, Or.inl (hLv_orb (pL b') (hL_port b' hb'_B).1).2.2.2.2.1⟩
          · rw [(h_arc_gluedR y hy_lt).1 hfix]
            exact ⟨b, hb_cyc, Or.inr ⟨sigmaArcFlat crsR y,
              ((hRv_orb (pR b) hpRb_lt).2.2.2.2.2.1 y hyR).2.1, rfl⟩⟩
        · rw [h_res_gluedR y]
          exact ⟨b, hb_cyc, Or.inr ⟨sigmaResFlat vR y,
            ((hRv_orb (pR b) hpRb_lt).2.2.2.2.2.1 y hyR).2.2, rfl⟩⟩

    have h_bdry_bridge : ∀ b ∈ B, sigmaArcFlat D (pL b) = 4 * nL + pR b ∧
        sigmaArcFlat D (4 * nL + pR b) = pL b := by
      intro b hb
      obtain ⟨hpL_lt, hpL_arc, _⟩ := hL_port b hb
      obtain ⟨hpR_lt, hpR_arc, _⟩ := hpR_spec b hb
      have hfixL : sigmaArcFlat crsL (pL b) = pL b :=
        (hL_arc (pL b) hpL_lt).2.2.2.1.mpr (hpL_arc.symm ▸ hb)
      have hfixR : sigmaArcFlat crsR (pR b) = pR b :=
        (hR_arc (pR b) hpR_lt).2.2.2.1.mpr (hpR_arc.symm ▸ (hFrontEq.symm ▸ hb))
      have h1 := ((h_arc_gluedL (pL b) hpL_lt).2 hfixL).2.2
      have h2 := ((h_arc_gluedR (pR b) hpR_lt).2 hfixR).2.2
      rw [hpL_arc] at h1
      rw [hpR_arc] at h2
      exact ⟨h1, h2⟩

    have h_partner_mem_iff : ∀ M : KhMatching, IsBipartiteMatching B colL M →
        ∀ x : ℕ, x ∈ B ↔ khPartner M x ∈ B := by
      intro M hM x
      by_cases hx : x ∈ B
      · exact ⟨fun _ => (hMatchSpec.1 M x hM hx).1, fun _ => hx⟩
      · have hfix : khPartner M x = x := by
          unfold khPartner
          cases hfind : M.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) with
          | none => rfl
          | some uw =>
              exfalso
              have hmem := List.mem_of_find?_eq_some hfind
              have hpred := List.find?_some hfind
              have hu_B : uw.1 ∈ B := by
                rw [← hM.2.1, (h_sort_perm _).mem_iff, List.mem_flatMap]
                exact ⟨uw, hmem, by simp⟩
              have hw_B : uw.2 ∈ B := by
                rw [← hM.2.1, (h_sort_perm _).mem_iff, List.mem_flatMap]
                exact ⟨uw, hmem, by simp⟩
              rw [Bool.or_eq_true] at hpred
              rcases hpred with h1 | h2
              · exact hx (Nat.eq_of_beq_eq_true h1 ▸ hu_B)
              · exact hx (Nat.eq_of_beq_eq_true h2 ▸ hw_B)
        rw [hfix]

    have h_eqv_sameD : ∀ u w : ℕ,
        Relation.EqvGen (fun x y => khPartner ML x = y ∨ khPartner MR x = y) u w →
        (u ∈ B ↔ w ∈ B) ∧ (u ∈ B → sameCircleFlat D v (pL u) (pL w) = true) := by
      intro u w heqv
      induction heqv with
      | rel x y hrel =>
          have hB_iff : x ∈ B ↔ y ∈ B := by
            rcases hrel with rfl | rfl
            · exact h_partner_mem_iff ML hML x
            · exact h_partner_mem_iff MR hMR x
          refine ⟨hB_iff, fun hx => ?_⟩
          have hy : y ∈ B := hB_iff.mp hx
          have hx_D : pL x < 4 * n := by have := (hL_port x hx).1; dsimp only [pL]; omega
          rcases hrel with rfl | rfl
          · have hinL : pL (khPartner ML x) ∈ circleOfFlat crsL vL (pL x) :=
              (hLv_partner x hx).2.2.2.1
            exact List.contains_iff_mem.mpr (h_incl_L (pL x) (hL_port x hx).1 _ hinL)
          · have hx_BR : x ∈ subFrontier crsR := hFrontEq.symm ▸ hx
            have hinR : pR (khPartner MR x) ∈ circleOfFlat crsR vR (pR x) :=
              (hRv_partner x hx_BR).2.2.2.1
            have h1 : 4 * nL + pR x ∈ circleOfFlat D v (pL x) := by
              rw [← (h_bdry_bridge x hx).1]
              exact ((hD_orb v (pL x) hx_D).2.1 (pL x) (hD_orb v (pL x) hx_D).1).2.1
            have h2 : 4 * nL + pR (khPartner MR x) ∈ circleOfFlat D v (4 * nL + pR x) :=
              h_incl_R (pR x) (hpR_spec x hx).1 _ hinR
            have h3 : 4 * nL + pR (khPartner MR x) ∈ circleOfFlat D v (pL x) :=
              List.contains_iff_mem.mp
                (hD_trans v (pL x) (4 * nL + pR x) _ hx_D
                  (List.contains_iff_mem.mpr h1) (List.contains_iff_mem.mpr h2))
            have h4 := ((hD_orb v (pL x) hx_D).2.1 _ h3).2.1
            rw [(h_bdry_bridge (khPartner MR x) hy).2] at h4
            exact List.contains_iff_mem.mpr h4
      | refl x =>
          refine ⟨Iff.rfl, fun hx => ?_⟩
          have hx_D : pL x < 4 * n := by have := (hL_port x hx).1; dsimp only [pL]; omega
          exact List.contains_iff_mem.mpr (hD_orb v (pL x) hx_D).1
      | symm x y _ ih =>
          refine ⟨ih.1.symm, fun hy => ?_⟩
          have hx : x ∈ B := ih.1.mpr hy
          have hx_D : pL x < 4 * n := by have := (hL_port x hx).1; dsimp only [pL]; omega
          have hy_D : pL y < 4 * n := by have := (hL_port y hy).1; dsimp only [pL]; omega
          rw [hD_symm v (pL y) (pL x) hy_D hx_D]
          exact ih.2 hx
      | trans x y z _ _ ih1 ih2 =>
          refine ⟨ih1.1.trans ih2.1, fun hx => ?_⟩
          have hy : y ∈ B := ih1.1.mp hx
          have hx_D : pL x < 4 * n := by have := (hL_port x hx).1; dsimp only [pL]; omega
          exact hD_trans v (pL x) (pL y) (pL z) hx_D (ih1.2 hx) (ih2.2 hy)

    have h_open_L : ∀ p < 4 * nL, cpucIsOpenOrbit crsL vL p = true →
        ∀ a ∈ B, pL a ∈ circleOfFlat crsL vL p →
          let k := khCycleIdxOfPt cycs a
          ∀ x : ℕ, x ∈ circleOfFlat D v p ↔ x ∈ OD k := by
      intro p hp _ a ha hpLa_in k x
      have hk_lt : k < cycs.length := (hCycA a ha).1
      have ha_cyc : a ∈ cycs.getD k [] := (hCycA a ha).2.1
      have hp_D : p < 4 * n := by omega
      have hpLa_lt : pL a < 4 * nL := (hL_port a ha).1
      have hp_in_pLa : p ∈ circleOfFlat crsL vL (pL a) := by
        have hsc : sameCircleFlat crsL vL (pL a) p = true := by
          rw [hLv_symm (pL a) p hpLa_lt hp]
          exact List.contains_iff_mem.mpr hpLa_in
        exact List.contains_iff_mem.mp hsc
      constructor
      · intro hx
        exact (hD_orb v p hp_D).2.2 (OD k) ⟨a, ha_cyc, Or.inl hp_in_pLa⟩
          (h_OD_closed k hk_lt) x hx
      · rintro ⟨b, hb_cyc, hxL | ⟨y, hyR, rfl⟩⟩
        · have hb_B : b ∈ B := (hCycK k hk_lt).2.2 b hb_cyc
          have hkb : khCycleIdxOfPt cycs a = khCycleIdxOfPt cycs b :=
            ((hCycA b hb_B).2.2 k hk_lt).mp hb_cyc
          have h_sc_ab : sameCircleFlat D v (pL a) (pL b) = true :=
            (h_eqv_sameD a b ((hCycEqv a ha b hb_B).mp hkb)).2 ha
          have h_sc_pa : sameCircleFlat D v p (pL a) = true :=
            List.contains_iff_mem.mpr (h_incl_L p hp _ hpLa_in)
          have h_sc_pb : sameCircleFlat D v p (pL b) = true :=
            hD_trans v p (pL a) (pL b) hp_D h_sc_pa h_sc_ab
          have h_sc_bx : sameCircleFlat D v (pL b) x = true :=
            List.contains_iff_mem.mpr (h_incl_L (pL b) (hL_port b hb_B).1 x hxL)
          exact List.contains_iff_mem.mp (hD_trans v p (pL b) x hp_D h_sc_pb h_sc_bx)
        · have hb_B : b ∈ B := (hCycK k hk_lt).2.2 b hb_cyc
          have hkb : khCycleIdxOfPt cycs a = khCycleIdxOfPt cycs b :=
            ((hCycA b hb_B).2.2 k hk_lt).mp hb_cyc
          have h_sc_ab : sameCircleFlat D v (pL a) (pL b) = true :=
            (h_eqv_sameD a b ((hCycEqv a ha b hb_B).mp hkb)).2 ha
          have h_sc_pa : sameCircleFlat D v p (pL a) = true :=
            List.contains_iff_mem.mpr (h_incl_L p hp _ hpLa_in)
          have h_sc_pb : sameCircleFlat D v p (pL b) = true :=
            hD_trans v p (pL a) (pL b) hp_D h_sc_pa h_sc_ab
          have h_pRb_in : 4 * nL + pR b ∈ circleOfFlat D v p := by
            have hpLb_in : pL b ∈ circleOfFlat D v p := List.contains_iff_mem.mp h_sc_pb
            have hstep := ((hD_orb v p hp_D).2.1 (pL b) hpLb_in).2.1
            rwa [(h_bdry_bridge b hb_B).1] at hstep
          have h_sc_R : sameCircleFlat D v (4 * nL + pR b) (4 * nL + y) = true :=
            List.contains_iff_mem.mpr (h_incl_R (pR b) (hpR_spec b hb_B).1 y hyR)
          exact List.contains_iff_mem.mp
            (hD_trans v p (4 * nL + pR b) (4 * nL + y) hp_D
              (List.contains_iff_mem.mpr h_pRb_in) h_sc_R)

    have h_open_R : ∀ pR₀ < 4 * nR, cpucIsOpenOrbit crsR vR pR₀ = true →
        ∀ a ∈ B, pR a ∈ circleOfFlat crsR vR pR₀ →
          let k := khCycleIdxOfPt cycs a
          ∀ x : ℕ, x ∈ circleOfFlat D v (4 * nL + pR₀) ↔ x ∈ OD k := by
      intro pR₀ hpR₀ _ a ha hpRa_in k x
      have hpLa_lt : pL a < 4 * nL := (hL_port a ha).1
      have hpLa_open : cpucIsOpenOrbit crsL vL (pL a) = true := by
        rw [(h_open_iff crsL vL (pL a)).2]
        exact ⟨pL a, (hLv_orb (pL a) hpLa_lt).2.2.2.2.1,
          (hL_arc (pL a) hpLa_lt).2.2.2.1.mpr ((hL_port a ha).2.1.symm ▸ ha)⟩
      have h_eqL := h_open_L (pL a) hpLa_lt hpLa_open a ha (hLv_orb (pL a) hpLa_lt).2.2.2.2.1
      have h_pR₀_D : 4 * nL + pR₀ < 4 * n := by omega
      have h_pLa_D : pL a < 4 * n := by omega
      have h_sc_1 : sameCircleFlat D v (4 * nL + pR₀) (pL a) = true := by
        have h1 : 4 * nL + pR a ∈ circleOfFlat D v (4 * nL + pR₀) :=
          h_incl_R pR₀ hpR₀ (pR a) hpRa_in
        have h2 := ((hD_orb v (4 * nL + pR₀) h_pR₀_D).2.1 _ h1).2.1
        rw [(h_bdry_bridge a ha).2] at h2
        exact List.contains_iff_mem.mpr h2
      have h_sc_2 : sameCircleFlat D v (pL a) (4 * nL + pR₀) = true := by
        rw [hD_symm v (pL a) (4 * nL + pR₀) h_pLa_D h_pR₀_D]; exact h_sc_1
      rw [← h_eqL x]
      constructor
      · intro hx
        exact List.contains_iff_mem.mp
          (hD_trans v (pL a) (4 * nL + pR₀) x h_pLa_D h_sc_2 (List.contains_iff_mem.mpr hx))
      · intro hx
        exact List.contains_iff_mem.mp
          (hD_trans v (4 * nL + pR₀) (pL a) x h_pR₀_D h_sc_1 (List.contains_iff_mem.mpr hx))

    
    have h_repsD_min : ∀ r : ℕ,
        r ∈ circleRepsFlat D v ↔ r < 4 * n ∧ ∀ q ∈ circleOfFlat D v r, r ≤ q := by
      intro r
      unfold circleRepsFlat
      rw [List.mem_filter, List.mem_range, beq_iff_eq, h_find_range]
      constructor
      · rintro ⟨hr, _, _, hmin⟩
        refine ⟨hr, fun q hq => ?_⟩
        by_contra hlt
        have hfalse := hmin q (by omega)
        unfold sameCircleFlat at hfalse
        rw [List.contains_iff_mem.mpr hq] at hfalse; cases hfalse
      · rintro ⟨hr, hmin⟩
        refine ⟨hr, hr, List.contains_iff_mem.mpr (hD_orb v r hr).1, fun q hqr => ?_⟩
        cases hsc : sameCircleFlat D v r q
        · rfl
        · exfalso; have := hmin q (List.contains_iff_mem.mp hsc); omega

    have h_repsL_min : ∀ r : ℕ,
        r ∈ circleRepsFlat crsL vL ↔ r < 4 * nL ∧ ∀ q ∈ circleOfFlat crsL vL r, r ≤ q := by
      intro r
      unfold circleRepsFlat
      rw [List.mem_filter, List.mem_range, beq_iff_eq, h_find_range]
      constructor
      · rintro ⟨hr, _, _, hmin⟩
        refine ⟨hr, fun q hq => ?_⟩
        by_contra hlt
        have hfalse := hmin q (by omega)
        unfold sameCircleFlat at hfalse
        rw [List.contains_iff_mem.mpr hq] at hfalse; cases hfalse
      · rintro ⟨hr, hmin⟩
        refine ⟨hr, hr, List.contains_iff_mem.mpr (hLv_orb r hr).2.2.2.2.1, fun q hqr => ?_⟩
        cases hsc : sameCircleFlat crsL vL r q
        · rfl
        · exfalso; have := hmin q (List.contains_iff_mem.mp hsc); omega

    have h_repsR_min : ∀ r : ℕ,
        r ∈ circleRepsFlat crsR vR ↔ r < 4 * nR ∧ ∀ q ∈ circleOfFlat crsR vR r, r ≤ q := by
      intro r
      unfold circleRepsFlat
      rw [List.mem_filter, List.mem_range, beq_iff_eq, h_find_range]
      constructor
      · rintro ⟨hr, _, _, hmin⟩
        refine ⟨hr, fun q hq => ?_⟩
        by_contra hlt
        have hfalse := hmin q (by omega)
        unfold sameCircleFlat at hfalse
        rw [List.contains_iff_mem.mpr hq] at hfalse; cases hfalse
      · rintro ⟨hr, hmin⟩
        refine ⟨hr, hr, List.contains_iff_mem.mpr (hRv_orb r hr).2.2.2.2.1, fun q hqr => ?_⟩
        cases hsc : sameCircleFlat crsR vR r q
        · rfl
        · exfalso; have := hmin q (List.contains_iff_mem.mp hsc); omega

    have h_intReps_iff : ∀ (crs : PlanarDiagram) (w : List Bool) (r : ℕ),
        r ∈ cpucIntCircleReps crs w ↔
          r ∈ circleRepsFlat crs w ∧ cpucIsOpenOrbit crs w r = false := by
      intro crs w r
      unfold cpucIntCircleReps cpucIsOpenOrbit
      rw [List.mem_filter]
      cases (circleOfFlat crs w r).all (fun x => !Nat.beq (sigmaArcFlat crs x) x) <;> simp

    refine ⟨⟨hCycSymm,
      fun p hp => ⟨h_closed_L p hp, h_open_L p hp⟩,
      fun pR₀ hpR₀ => ⟨h_closed_R pR₀ hpR₀, h_open_R pR₀ hpR₀⟩⟩, ?_⟩

    
    intro f hf_val
    obtain ⟨_, _, hf_const⟩ := (hD_valid_iff v f).mp hf_val
    let wt (p : ℕ) : ℤ := if f.getD p false then 1 else -1
    let RD : Finset ℕ := (circleRepsFlat D v).toFinset
    let SL : Finset ℕ := (cpucIntCircleReps crsL vL).toFinset
    let RintR : Finset ℕ := (cpucIntCircleReps crsR vR).toFinset
    let SR : Finset ℕ := RintR.image (fun pR₀ => 4 * nL + pR₀)

    have h_hd_cyc : ∀ k < cycs.length,
        let ak := (cycs.getD k []).headD 0
        ak ∈ cycs.getD k [] ∧ ak ∈ B ∧ khCycleIdxOfPt cycs ak = k ∧ pL ak < 4 * n := by
      intro k hk
      obtain ⟨hlen1, _, hsubB⟩ := hCycK k hk
      cases hck : cycs.getD k [] with
      | nil => rw [hck] at hlen1; simp at hlen1
      | cons a₀ tl =>
          have ha₀_in : a₀ ∈ cycs.getD k [] := by rw [hck]; exact List.mem_cons_self
          have ha₀_B : a₀ ∈ B := hsubB a₀ ha₀_in
          have hk_eq : k = khCycleIdxOfPt cycs a₀ := ((hCycA a₀ ha₀_B).2.2 k hk).mp ha₀_in
          have hpL_lt : pL a₀ < 4 * n := by have := (hL_port a₀ ha₀_B).1; dsimp only [pL]; omega
          dsimp only
          rw [List.headD_cons]
          exact ⟨List.mem_cons_self, ha₀_B, hk_eq.symm, hpL_lt⟩

    let rho (k : ℕ) : ℕ :=
      if hk : k < cycs.length then
        Classical.choose ((hD_reps v).2.2.2 (pL ((cycs.getD k []).headD 0)) (h_hd_cyc k hk).2.2.2)
      else 0
    let SF : Finset ℕ := (Finset.range cycs.length).image rho

    have h_rho_spec : ∀ k < cycs.length,
        let ak := (cycs.getD k []).headD 0
        rho k ∈ circleRepsFlat D v ∧
        sameCircleFlat D v (rho k) (pL ak) = true ∧
        rho k < 4 * nL ∧
        (∀ x : ℕ, x ∈ circleOfFlat D v (rho k) ↔ x ∈ OD k) := by
      intro k hk
      obtain ⟨_, hak_B, hak_idx, hpLak_D⟩ := h_hd_cyc k hk
      have hch : rho k ∈ circleRepsFlat D v ∧
          sameCircleFlat D v (rho k) (pL ((cycs.getD k []).headD 0)) = true := by
        dsimp only [rho]
        simp only [hk, ↓reduceDIte]
        exact Classical.choose_spec ((hD_reps v).2.2.2 _ hpLak_D)
      obtain ⟨hrho_min_lt, hrho_min⟩ := (h_repsD_min (rho k)).mp hch.1
      have hpLak_lt : pL ((cycs.getD k []).headD 0) < 4 * nL := (hL_port _ hak_B).1
      have hrho_lt_nL : rho k < 4 * nL := by
        have hle := hrho_min _ (List.contains_iff_mem.mp hch.2)
        omega
      have hpLak_open : cpucIsOpenOrbit crsL vL (pL ((cycs.getD k []).headD 0)) = true := by
        rw [(h_open_iff crsL vL _).2]
        exact ⟨_, (hLv_orb _ hpLak_lt).2.2.2.2.1,
          (hL_arc _ hpLak_lt).2.2.2.1.mpr ((hL_port _ hak_B).2.1.symm ▸ hak_B)⟩
      have h_od := h_open_L _ hpLak_lt hpLak_open _ hak_B (hLv_orb _ hpLak_lt).2.2.2.2.1
      rw [hak_idx] at h_od
      refine ⟨hch.1, hch.2, hrho_lt_nL, fun x => ?_⟩
      rw [← h_od x]
      have hsc_rev : sameCircleFlat D v (pL ((cycs.getD k []).headD 0)) (rho k) = true := by
        rw [hD_symm v _ (rho k) hpLak_D hrho_min_lt]; exact hch.2
      constructor
      · intro hx
        exact List.contains_iff_mem.mp
          (hD_trans v _ (rho k) x hpLak_D hsc_rev (List.contains_iff_mem.mpr hx))
      · intro hx
        exact List.contains_iff_mem.mp
          (hD_trans v (rho k) _ x hrho_min_lt hch.2 (List.contains_iff_mem.mpr hx))

    have h_rho_inj : Set.InjOn rho (Finset.range cycs.length : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁_lt : k₁ < cycs.length := Finset.mem_range.mp hk₁
      have hk₂_lt : k₂ < cycs.length := Finset.mem_range.mp hk₂
      let a₂ := (cycs.getD k₂ []).headD 0
      obtain ⟨_, ha₂_B, ha₂_idx, _⟩ := h_hd_cyc k₂ hk₂_lt
      have hpLa₂_in : pL a₂ ∈ circleOfFlat D v (rho k₁) := by
        rw [heq]
        exact List.contains_iff_mem.mp (h_rho_spec k₂ hk₂_lt).2.1
      rw [(h_rho_spec k₁ hk₁_lt).2.2.2] at hpLa₂_in
      rcases hpLa₂_in with ⟨b, hb_cyc₁, h_inL | ⟨y, _, hy_eq⟩⟩
      · have hb_B : b ∈ B := (hCycK k₁ hk₁_lt).2.2 b hb_cyc₁
        have hpLa₂_lt : pL a₂ < 4 * nL := (hL_port a₂ ha₂_B).1
        have hfix : sigmaArcFlat crsL (pL a₂) = pL a₂ :=
          (hL_arc (pL a₂) hpLa₂_lt).2.2.2.1.mpr ((hL_port a₂ ha₂_B).2.1.symm ▸ ha₂_B)
        have hcases := ((hLv_partner b hb_B).2.2.2.2 (pL a₂) h_inL).mp hfix
        have h_k₁_b : k₁ = khCycleIdxOfPt cycs b := ((hCycA b hb_B).2.2 k₁ hk₁_lt).mp hb_cyc₁
        rcases hcases with hp_eq | hp_eq
        · have ha₂_eq_b : a₂ = b := by
            have h1 := (hL_port a₂ ha₂_B).2.1
            have h2 := (hL_port b hb_B).2.1
            dsimp only [pL] at hp_eq
            rw [hp_eq] at h1
            exact h1.symm.trans h2
          rw [← ha₂_eq_b, ha₂_idx] at h_k₁_b
          exact h_k₁_b
        · let b' := khPartner ML b
          have hb'_B : b' ∈ B := (hLv_partner b hb_B).1
          have ha₂_eq_b' : a₂ = b' := by
            have h1 := (hL_port a₂ ha₂_B).2.1
            have h2 := (hL_port b' hb'_B).2.1
            dsimp only [pL] at hp_eq
            rw [hp_eq] at h1
            exact h1.symm.trans h2
          have h_idx_eq : khCycleIdxOfPt cycs b = khCycleIdxOfPt cycs b' :=
            (hCycEqv b hb_B b' hb'_B).mpr (Relation.EqvGen.rel b b' (Or.inl rfl))
          rw [h_idx_eq, ← ha₂_eq_b', ha₂_idx] at h_k₁_b
          exact h_k₁_b
      · exfalso
        have := (hL_port a₂ ha₂_B).1
        dsimp only [pL] at hy_eq
        omega

    have h_RD_eq : RD = (SL ∪ SR) ∪ SF := by
      ext r
      dsimp only [RD, SL, SR, RintR, SF]
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr_D
        obtain ⟨hr_lt, hr_min⟩ := (h_repsD_min r).mp hr_D
        by_cases hr_nL : r < 4 * nL
        · cases h_op : cpucIsOpenOrbit crsL vL r
          · left; left
            rw [h_intReps_iff, h_repsL_min]
            exact ⟨⟨hr_nL, fun q hq => hr_min q ((h_closed_L r hr_nL h_op q).mpr hq)⟩, h_op⟩
          · right
            let a := cpucOrbitBdryArc crsL vL r
            obtain ⟨ha_B, hpLa_in⟩ := hLv_open r hr_nL h_op
            let k := khCycleIdxOfPt cycs a
            have hk_lt : k < cycs.length := (hCycA a ha_B).1
            refine ⟨k, hk_lt, ?_⟩
            by_contra hne
            have h_r_od := h_open_L r hr_nL h_op a ha_B hpLa_in
            have h_rho_od := (h_rho_spec k hk_lt).2.2.2
            let ak := (cycs.getD k []).headD 0
            obtain ⟨hak_cyc, hak_B, _, _⟩ := h_hd_cyc k hk_lt
            have hpLak_od : pL ak ∈ OD k :=
              ⟨ak, hak_cyc, Or.inl (hLv_orb (pL ak) (hL_port ak hak_B).1).2.2.2.2.1⟩
            have hin_r : pL ak ∈ circleOfFlat D v r := (h_r_od _).mpr hpLak_od
            have hsc1 : sameCircleFlat D v (rho k) (pL ak) = true := (h_rho_spec k hk_lt).2.1
            have hsc2 : sameCircleFlat D v (pL ak) r = true := by
              rw [hD_symm v (pL ak) r (by have := (hL_port ak hak_B).1; dsimp only [pL]; omega) hr_lt]
              exact List.contains_iff_mem.mpr hin_r
            have hsc := hD_trans v (rho k) (pL ak) r
              ((hD_reps v).2.1 _ (h_rho_spec k hk_lt).1) hsc1 hsc2
            rw [(hD_reps v).2.2.1 (rho k) (h_rho_spec k hk_lt).1 r hr_D hne] at hsc
            cases hsc
        · left; right
          let pR₀ := r - 4 * nL
          have hr_eq : r = 4 * nL + pR₀ := by omega
          have hpR₀_lt : pR₀ < 4 * nR := by omega
          have h_op : cpucIsOpenOrbit crsR vR pR₀ = false := by
            cases hop : cpucIsOpenOrbit crsR vR pR₀
            · rfl
            · exfalso
              let a := cpucOrbitBdryArc crsR vR pR₀
              obtain ⟨ha_BR, hpRa_in⟩ := hRv_open pR₀ hpR₀_lt hop
              have ha_B : a ∈ B := hFrontEq ▸ ha_BR
              let k := khCycleIdxOfPt cycs a
              have hk_lt : k < cycs.length := (hCycA a ha_B).1
              have ha_cyc : a ∈ cycs.getD k [] := (hCycA a ha_B).2.1
              have hpLa_od : pL a ∈ OD k :=
                ⟨a, ha_cyc, Or.inl (hLv_orb (pL a) (hL_port a ha_B).1).2.2.2.2.1⟩
              have hpLa_in_r : pL a ∈ circleOfFlat D v r := by
                rw [hr_eq]
                exact (h_open_R pR₀ hpR₀_lt hop a ha_B hpRa_in (pL a)).mpr hpLa_od
              have hle := hr_min (pL a) hpLa_in_r
              have := (hL_port a ha_B).1
              dsimp only [pL] at hle
              omega
          refine ⟨pR₀, ?_, hr_eq.symm⟩
          rw [h_intReps_iff, h_repsR_min]
          refine ⟨⟨hpR₀_lt, fun y hy => ?_⟩, h_op⟩
          have hin : 4 * nL + y ∈ circleOfFlat D v r := by
            rw [hr_eq]
            exact (h_closed_R pR₀ hpR₀_lt h_op _).mpr ⟨y, hy, rfl⟩
          have hle := hr_min (4 * nL + y) hin
          omega
      · rintro ((hr_L | ⟨pR₀, hpR₀_in, rfl⟩) | ⟨k, hk_lt, rfl⟩)
        · obtain ⟨hr_repL, hr_cl⟩ := (h_intReps_iff crsL vL r).mp hr_L
          obtain ⟨hr_nL, hr_minL⟩ := (h_repsL_min r).mp hr_repL
          rw [h_repsD_min]
          exact ⟨by omega, fun q hq => hr_minL q ((h_closed_L r hr_nL hr_cl q).mp hq)⟩
        · obtain ⟨hpR₀_repR, hpR₀_cl⟩ := (h_intReps_iff crsR vR pR₀).mp hpR₀_in
          obtain ⟨hpR₀_lt, hpR₀_minR⟩ := (h_repsR_min pR₀).mp hpR₀_repR
          rw [h_repsD_min]
          refine ⟨by omega, fun q hq => ?_⟩
          obtain ⟨y, hy, rfl⟩ := (h_closed_R pR₀ hpR₀_lt hpR₀_cl q).mp hq
          have := hpR₀_minR y hy
          omega
        · exact (h_rho_spec k hk_lt).1

    have h_disj_LR : Disjoint SL SR := by
      rw [Finset.disjoint_left]
      intro r hrL hrR
      dsimp only [SL] at hrL
      dsimp only [SR, RintR] at hrR
      have hr_lt : r < 4 * nL :=
        hLv_reps_lt r ((h_intReps_iff crsL vL r).mp (List.mem_toFinset.mp hrL)).1
      obtain ⟨pR₀, _, rfl⟩ := Finset.mem_image.mp hrR
      omega

    have h_disj_LR_F : Disjoint (SL ∪ SR) SF := by
      rw [Finset.disjoint_left]
      intro r hrLR hrF
      dsimp only [SF] at hrF
      obtain ⟨k, hk_r, rfl⟩ := Finset.mem_image.mp hrF
      have hk_lt : k < cycs.length := Finset.mem_range.mp hk_r
      rcases Finset.mem_union.mp hrLR with hrL | hrR
      · dsimp only [SL] at hrL
        obtain ⟨hr_repL, hr_cl⟩ := (h_intReps_iff crsL vL (rho k)).mp (List.mem_toFinset.mp hrL)
        have hrho_lt : rho k < 4 * nL := hLv_reps_lt _ hr_repL
        let ak := (cycs.getD k []).headD 0
        obtain ⟨_, hak_B, _, _⟩ := h_hd_cyc k hk_lt
        have hpLak_inD : pL ak ∈ circleOfFlat D v (rho k) :=
          List.contains_iff_mem.mp (h_rho_spec k hk_lt).2.1
        have hpLak_inL : pL ak ∈ circleOfFlat crsL vL (rho k) :=
          (h_closed_L (rho k) hrho_lt hr_cl _).mp hpLak_inD
        have hpLak_lt : pL ak < 4 * nL := (hL_port ak hak_B).1
        have hfix : sigmaArcFlat crsL (pL ak) = pL ak :=
          (hL_arc (pL ak) hpLak_lt).2.2.2.1.mpr ((hL_port ak hak_B).2.1.symm ▸ hak_B)
        exact (h_open_iff crsL vL (rho k)).1.mp hr_cl (pL ak) hpLak_inL hfix
      · dsimp only [SR] at hrR
        obtain ⟨pR₀, _, heq⟩ := Finset.mem_image.mp hrR
        have := (h_rho_spec k hk_lt).2.2.1
        omega

    unfold leePGrading
    dsimp only [wt] at *
    have hnd_intL : (cpucIntCircleReps crsL vL).Nodup := List.Nodup.filter _ hLv_reps_nd
    have hnd_intR : (cpucIntCircleReps crsR vR).Nodup := List.Nodup.filter _ hRv_reps_nd
    rw [h_nodup_sum_int (circleRepsFlat D v) wt (hD_reps v).1,
        h_nodup_sum_int (cpucIntCircleReps crsL vL) wt hnd_intL,
        h_nodup_sum_int (cpucIntCircleReps crsR vR) (fun pR₀ => wt (4 * nL + pR₀)) hnd_intR,
        h_nodup_sum_int (List.range cycs.length)
          (fun k => wt (pL ((cycs.getD k []).headD 0))) List.nodup_range,
        List.toFinset_range]
    change ∑ u ∈ RD, wt u =
      (∑ u ∈ SL, wt u + ∑ pR₀ ∈ RintR, wt (4 * nL + pR₀)) +
      ∑ k ∈ Finset.range cycs.length, wt (pL ((cycs.getD k []).headD 0))
    have h_sum_SR : ∑ u ∈ SR, wt u = ∑ pR₀ ∈ RintR, wt (4 * nL + pR₀) :=
      Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)
    have h_sum_SF : ∑ u ∈ SF, wt u =
        ∑ k ∈ Finset.range cycs.length, wt (pL ((cycs.getD k []).headD 0)) := by
      rw [Finset.sum_image h_rho_inj]
      refine Finset.sum_congr rfl (fun k hk_r => ?_)
      have hk_lt : k < cycs.length := Finset.mem_range.mp hk_r
      have hrho_D : rho k < 4 * n := (hD_reps v).2.1 _ (h_rho_spec k hk_lt).1
      have hpLak_in : pL ((cycs.getD k []).headD 0) ∈ circleOfFlat D v (rho k) :=
        List.contains_iff_mem.mp (h_rho_spec k hk_lt).2.1
      dsimp only [wt]
      rw [hf_const (rho k) hrho_D _ hpLak_in]
    rw [h_RD_eq, Finset.sum_union h_disj_LR_F, Finset.sum_union h_disj_LR, h_sum_SR, h_sum_SF]
  
  have h_shl_eq : ∀ c : ℕ, (1 <<< c) = 2 ^ c := by
    intro c; rw [Nat.shiftLeft_eq, one_mul]

  have h_testBit_mod : ∀ m k : ℕ,
      (khTestBit m k = true ↔ (m / 2 ^ k) % 2 = 1) ∧
      (khTestBit m k = false ↔ (m / 2 ^ k) % 2 = 0) := by
    intro m k
    unfold khTestBit
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hmod : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1 := by omega
    rcases hmod with h | h <;> rw [h] <;> decide

  have h_bitsOfPred_spec : ∀ (c : ℕ) (P : ℕ → Bool),
      cupkBitsOfPred c P < 2 ^ c ∧
      ∀ k < c, khTestBit (cupkBitsOfPred c P) k = P k := by
    intro c P
    induction c with
    | zero =>
        simp [cupkBitsOfPred]
    | succ c ih =>
        obtain ⟨ih_lt, ih_bit⟩ := ih
        unfold cupkBitsOfPred
        rw [h_shl_eq]
        have h_lt_succ : cupkBitsOfPred c P + (if P c then 2 ^ c else 0) < 2 ^ (c + 1) := by
          rw [Nat.pow_succ]
          split_ifs <;> omega
        refine ⟨h_lt_succ, fun k hk => ?_⟩
        let x := cupkBitsOfPred c P
        rcases (by omega : k < c ∨ k = c) with hkc | rfl
        · cases hPc : P c
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact ih_bit k hkc
          · simp only [↓reduceIte]
            have hpow : 2 ^ c = 2 ^ (c - k) * 2 ^ k := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            have heven : 2 ^ (c - k) = 2 * 2 ^ (c - k - 1) := by
              conv_lhs => rw [show c - k = (c - k - 1) + 1 by omega]
              rw [Nat.pow_succ, mul_comm]
            have hdiv : (x + 2 ^ c) / 2 ^ k = x / 2 ^ k + 2 ^ (c - k) := by
              rw [hpow]
              exact Nat.add_mul_div_right x (2 ^ (c - k)) (Nat.two_pow_pos k)
            have hmod : ((x + 2 ^ c) / 2 ^ k) % 2 = (x / 2 ^ k) % 2 := by
              rw [hdiv, heven, mul_comm 2 _, Nat.add_mul_mod_self_right]
            cases hPk : P k
            · rw [(h_testBit_mod _ k).2, hmod]
              exact (h_testBit_mod x k).2.mp ((ih_bit k hkc).trans hPk)
            · rw [(h_testBit_mod _ k).1, hmod]
              exact (h_testBit_mod x k).1.mp ((ih_bit k hkc).trans hPk)
        · have hx_div : x / 2 ^ k = 0 := Nat.div_eq_of_lt ih_lt
          cases hPk : P k
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [(h_testBit_mod x k).2, hx_div]
          · simp only [↓reduceIte]
            rw [(h_testBit_mod _ k).1, Nat.add_div_right x (Nat.two_pow_pos k), hx_div]

  have h_bits_ext : ∀ (c m₁ m₂ : ℕ), m₁ < 2 ^ c → m₂ < 2 ^ c →
      (∀ k < c, khTestBit m₁ k = khTestBit m₂ k) → m₁ = m₂ := by
    intro c
    induction c with
    | zero => intro m₁ m₂ h₁ h₂ _; simp at h₁ h₂; omega
    | succ c ih =>
        intro m₁ m₂ h₁ h₂ hbits
        rw [Nat.pow_succ] at h₁ h₂
        have hp_pos : 0 < 2 ^ c := Nat.two_pow_pos c
        have h_top : ∀ m < 2 ^ c * 2,
            (m < 2 ^ c → khTestBit m c = false) ∧
            (2 ^ c ≤ m → khTestBit m c = true) := by
          intro m hm
          constructor
          · intro hlt
            rw [(h_testBit_mod m c).2, Nat.div_eq_of_lt hlt]
          · intro hge
            rw [(h_testBit_mod m c).1]
            have hsplit : m = (m - 2 ^ c) + 2 ^ c := by omega
            have hlt : m - 2 ^ c < 2 ^ c := by omega
            rw [hsplit, Nat.add_div_right _ hp_pos, Nat.div_eq_of_lt hlt]
        have h_shift_low : ∀ u < 2 ^ c, ∀ k < c, khTestBit (u + 2 ^ c) k = khTestBit u k := by
          intro u _ k hk
          have hpow : 2 ^ c = 2 ^ (c - k) * 2 ^ k := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have heven : 2 ^ (c - k) = 2 * 2 ^ (c - k - 1) := by
            conv_lhs => rw [show c - k = (c - k - 1) + 1 by omega]
            rw [Nat.pow_succ, mul_comm]
          have hdiv : (u + 2 ^ c) / 2 ^ k = u / 2 ^ k + 2 ^ (c - k) := by
            rw [hpow]; exact Nat.add_mul_div_right u (2 ^ (c - k)) (Nat.two_pow_pos k)
          have hmod : ((u + 2 ^ c) / 2 ^ k) % 2 = (u / 2 ^ k) % 2 := by
            rw [hdiv, heven, mul_comm 2 _, Nat.add_mul_mod_self_right]
          cases hbu : khTestBit u k
          · rw [(h_testBit_mod _ k).2, hmod]; exact (h_testBit_mod u k).2.mp hbu
          · rw [(h_testBit_mod _ k).1, hmod]; exact (h_testBit_mod u k).1.mp hbu
        have hc_eq := hbits c (by omega)
        by_cases hm₁ : m₁ < 2 ^ c <;> by_cases hm₂ : m₂ < 2 ^ c
        · exact ih m₁ m₂ hm₁ hm₂ (fun k hk => hbits k (by omega))
        · exfalso
          rw [(h_top m₁ h₁).1 hm₁, (h_top m₂ h₂).2 (by omega)] at hc_eq
          cases hc_eq
        · exfalso
          rw [(h_top m₁ h₁).2 (by omega), (h_top m₂ h₂).1 hm₂] at hc_eq
          cases hc_eq
        · have hu₁ : m₁ - 2 ^ c < 2 ^ c := by omega
          have hu₂ : m₂ - 2 ^ c < 2 ^ c := by omega
          have hs₁ : (m₁ - 2 ^ c) + 2 ^ c = m₁ := by omega
          have hs₂ : (m₂ - 2 ^ c) + 2 ^ c = m₂ := by omega
          have heq_u := ih (m₁ - 2 ^ c) (m₂ - 2 ^ c) hu₁ hu₂ (fun k hk => by
            rw [← h_shift_low _ hu₁ k hk, ← h_shift_low _ hu₂ k hk, hs₁, hs₂]
            exact hbits k (by omega))
          omega

  have h_bits_rebuild : ∀ (c bits : ℕ), bits < (1 <<< c) →
      cupkBitsOfPred c (khTestBit bits) = bits := by
    intro c bits hbits
    rw [h_shl_eq] at hbits
    exact h_bits_ext c _ bits (h_bitsOfPred_spec c (khTestBit bits)).1 hbits
      (h_bitsOfPred_spec c (khTestBit bits)).2

  have h_popcnt_sum : ∀ (c bits : ℕ), bits < (1 <<< c) →
      (((List.range c).map (fun k => if khTestBit bits k then (1 : ℤ) else -1)).sum) =
        2 * (khPopcount bits : ℤ) - (c : ℤ) := by
    have h_gen : ∀ (c : ℕ) (P : ℕ → Bool),
        (((List.range c).map (fun k => if P k then (1 : ℤ) else -1)).sum) =
          2 * (((List.range c).filter P).length : ℤ) - (c : ℤ) := by
      intro c P
      induction c with
      | zero => simp
      | succ c ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.filter_append,
              List.length_append, ih]
          simp only [List.map_singleton, List.sum_singleton, List.filter_cons, List.filter_nil]
          cases P c <;> simp <;> omega
    intro c bits hbits
    rw [h_gen c (khTestBit bits), ← hPopcnt c bits hbits]

  
  have hPwDegsL : List.Pairwise (fun d1 d2 => d1.h < d2.h) UL.degs := hL_valid.2.2.1
  have hDegsL_inj : ∀ d₁ ∈ UL.degs, ∀ d₂ ∈ UL.degs, d₁.h = d₂.h → d₁ = d₂ := by
    have haux : ∀ ds : List KhTangleDeg, List.Pairwise (fun d1 d2 => d1.h < d2.h) ds →
        ∀ d₁ ∈ ds, ∀ d₂ ∈ ds, d₁.h = d₂.h → d₁ = d₂ := by
      intro ds hpw
      induction ds with
      | nil => intro _ h; cases h
      | cons d tl ih =>
          obtain ⟨hd_lt, htl_pw⟩ := List.pairwise_cons.mp hpw
          intro d₁ hd₁ d₂ hd₂ heq
          rcases List.mem_cons.mp hd₁ with rfl | hd₁' <;>
            rcases List.mem_cons.mp hd₂ with rfl | hd₂'
          · rfl
          · exfalso; have := hd_lt d₂ hd₂'; omega
          · exfalso; have := hd_lt d₁ hd₁'; omega
          · exact ih htl_pw d₁ hd₁' d₂ hd₂' heq
    exact haux UL.degs hPwDegsL

  have hDegsL_nd : UL.degs.Nodup := by
    have haux : ∀ ds : List KhTangleDeg, List.Pairwise (fun d1 d2 => d1.h < d2.h) ds → ds.Nodup := by
      intro ds hpw
      induction ds with
      | nil => simp
      | cons d tl ih =>
          obtain ⟨hd_lt, htl_pw⟩ := List.pairwise_cons.mp hpw
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih htl_pw⟩
          have := hd_lt d hmem; omega
    exact haux UL.degs hPwDegsL

  have hGetObjsL_of_mem : ∀ dL ∈ UL.degs, khGetObjs UL dL.h = dL.objs := by
    intro dL hdL
    unfold khGetObjs
    cases hfind : UL.degs.find? (fun d => khIntEq d.h dL.h) with
    | none =>
        exfalso
        exact List.find?_eq_none.mp hfind dL hdL ((hIntEq dL.h dL.h).mpr rfl)
    | some d' =>
        have hd'_in := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        have hd'_eq := (hIntEq d'.h dL.h).mp hpred
        rw [hDegsL_inj d' hd'_in dL hdL hd'_eq]

  have hMemDegsL_of_lt : ∀ (a : ℤ) (iL : ℕ), iL < (khGetObjs UL a).length →
      ∃ dL ∈ UL.degs, dL.h = a ∧ dL.objs = khGetObjs UL a := by
    intro a iL hiL
    unfold khGetObjs at hiL ⊢
    cases hfind : UL.degs.find? (fun d => khIntEq d.h a) with
    | none => rw [hfind] at hiL; simp at hiL
    | some dL =>
        have hpred := List.find?_some hfind
        exact ⟨dL, List.mem_of_find?_eq_some hfind, (hIntEq dL.h a).mp hpred, rfl⟩

  have h_nodup_flatMap : ∀ {α β : Type} {l : List α} {f : α → List β},
      l.Nodup →
      (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) →
      (l.flatMap f).Nodup := by
    intro α β l f hl hf hdisj
    induction l with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hf x List.mem_cons_self,
          ih hxs_nd (fun y hy => hf y (List.mem_cons_of_mem x hy))
            (fun y₁ h₁ y₂ h₂ hne =>
              hdisj y₁ (List.mem_cons_of_mem x h₁) y₂ (List.mem_cons_of_mem x h₂) hne), ?_⟩
        intro z₁ hz₁ z₂ hz₂ heq
        subst heq
        obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp hz₂
        have hxy : x ≠ y := fun heq' => hx_not (heq' ▸ hy)
        exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy z₁ hz₁ hzy

  
  have hSubConstL : ∀ vL fL : List Bool, IsCpucSubLabeling crsL vL fL →
      (∀ p < 4 * nL, ∀ x ∈ circleOfFlat crsL vL p, fL.getD x false = fL.getD p false) ∧
      (∀ p < 4 * nL, cpucIsOpenOrbit crsL vL p = true → fL.getD p false = false) := by
    intro vL fL ⟨hvL, _, hinv, hbdry⟩
    have hconst : ∀ p < 4 * nL, ∀ x ∈ circleOfFlat crsL vL p,
        fL.getD x false = fL.getD p false := by
      intro p hp x hx
      refine ((hL_v vL hvL).1 p hp).2.2.2.2.2.2 {z | fL.getD z false = fL.getD p false} rfl ?_ x hx
      intro z hz hz_lt
      exact ⟨(hinv z hz_lt).1.trans hz, (hinv z hz_lt).2.trans hz⟩
    refine ⟨hconst, fun p hp hop => ?_⟩
    obtain ⟨x, hx_in, hx_fix⟩ := (h_open_iff crsL vL p).2.mp hop
    have hx_lt : x < 4 * nL := (((hL_v vL hvL).1 p hp).2.2.2.2.2.1 x hx_in).1
    rw [← hconst p hp x hx_in, hbdry x hx_lt hx_fix]

  have hSubConstR : ∀ vR fR : List Bool, IsCpucSubLabeling crsR vR fR →
      (∀ pR < 4 * nR, ∀ y ∈ circleOfFlat crsR vR pR, fR.getD y false = fR.getD pR false) ∧
      (∀ pR < 4 * nR, cpucIsOpenOrbit crsR vR pR = true → fR.getD pR false = false) := by
    intro vR fR ⟨hvR, _, hinv, hbdry⟩
    have hconst : ∀ pR < 4 * nR, ∀ y ∈ circleOfFlat crsR vR pR,
        fR.getD y false = fR.getD pR false := by
      intro pR hpR y hy
      refine ((hR_v vR hvR).1 pR hpR).2.2.2.2.2.2 {z | fR.getD z false = fR.getD pR false} rfl ?_ y hy
      intro z hz hz_lt
      exact ⟨(hinv z hz_lt).1.trans hz, (hinv z hz_lt).2.trans hz⟩
    refine ⟨hconst, fun pR hpR hop => ?_⟩
    obtain ⟨y, hy_in, hy_fix⟩ := (h_open_iff crsR vR pR).2.mp hop
    have hy_lt : y < 4 * nR := (((hR_v vR hvR).1 pR hpR).2.2.2.2.2.1 y hy_in).1
    rw [← hconst pR hpR y hy_in, hbdry y hy_lt hy_fix]

  
  have hGluePointwise : ∀ (a : ℤ) (iL : ℕ) (b : ℤ) (iR bits : ℕ),
      let (vL, fL) := objOfL a iL
      let (vR, fR) := objOfR b iR
      IsCpucSubLabeling crsL vL fL →
      IsCpucSubLabeling crsR vR fR →
      let cycs := khCyclesOfMatchings (cpucSubMatching crsL vL) (cpucSubMatching crsR vR)
      let g := cupkGlueGen crsL crsR objOfL objOfR (a, iL, b, iR, bits)
      g.1 = vL ++ vR ∧
      g.2.length = 4 * n ∧
      (∀ p < 4 * nL, g.2.getD p false =
        if cpucIsOpenOrbit crsL vL p then
          khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL p))
        else fL.getD p false) ∧
      (∀ pR < 4 * nR, g.2.getD (4 * nL + pR) false =
        if cpucIsOpenOrbit crsR vR pR then
          khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR pR))
        else fR.getD pR false) ∧
      isValidLeeGen D g = true := by
    intro a iL b iR bits
    rcases hobjL_eq : objOfL a iL with ⟨vL, fL⟩
    rcases hobjR_eq : objOfR b iR with ⟨vR, fR⟩
    dsimp only
    intro hSubL hSubR
    have hvL : vL.length = nL := hSubL.1
    have hfL : fL.length = 4 * nL := hSubL.2.1
    have hvR : vR.length = nR := hSubR.1
    have hfR : fR.length = 4 * nR := hSubR.2.1
    let v := vL ++ vR
    let ML := cpucSubMatching crsL vL
    let MR := cpucSubMatching crsR vR
    let cycs := khCyclesOfMatchings ML MR
    let arcsL := diagramAllArcsFlat crsL
    let arcsR := diagramAllArcsFlat crsR
    let arcsD := diagramAllArcsFlat D
    have harcsL_len : arcsL.length = 4 * nL := hL_len
    have harcsR_len : arcsR.length = 4 * nR := hR_len
    have harcsD_eq : arcsD = arcsL ++ arcsR := List.flatMap_append
    obtain ⟨⟨_, hOrbL, hOrbR⟩, _⟩ := hGluedAll vL vR hvL hvR
    have hML : IsBipartiteMatching B colL ML := hSubMatchL vL hvL
    have hMR : IsBipartiteMatching B colL MR := hSubMatchR vR hvR
    obtain ⟨hCycK, hCycA, hCycEqv⟩ := hMatchSpec.2.1 ML MR hML hMR

    
    have h_bdry_port_idx : ∀ (k : ℕ), k < cycs.length → ∀ (x : ℕ),
        x < 4 * n →
        (∃ b₀ ∈ cycs.getD k [],
          x ∈ circleOfFlat crsL vL (cpucSubPortOfArc crsL b₀) ∨
          ∃ y ∈ circleOfFlat crsR vR (cpucSubPortOfArc crsR b₀), x = 4 * nL + y) →
        B.contains (arcsD.getD x 0) = true →
        khCycleIdxOfPt cycs (arcsD.getD x 0) = k := by
      intro k hk x hx_lt hx_od hx_Bcont
      have hd_B : arcsD.getD x 0 ∈ B := List.contains_iff_mem.mp hx_Bcont
      by_cases hx_nL : x < 4 * nL
      · have hgd : arcsD.getD x 0 = arcsL.getD x 0 := by
          rw [harcsD_eq]; exact h_getD_append_left arcsL arcsR x 0 (by omega)
        rw [hgd] at hd_B ⊢
        have hx_fix : sigmaArcFlat crsL x = x := (hL_arc x hx_nL).2.2.2.1.mpr hd_B
        rcases hx_od with ⟨b₀, hb₀_cyc, hxL | ⟨y, _, hy_eq⟩⟩
        · have hb₀_B : b₀ ∈ B := (hCycK k hk).2.2 b₀ hb₀_cyc
          have hkb₀ : k = khCycleIdxOfPt cycs b₀ := ((hCycA b₀ hb₀_B).2.2 k hk).mp hb₀_cyc
          have hcases := (((hL_v vL hvL).2.2.2.2.2.2.2.2.1 b₀ hb₀_B).2.2.2.2 x hxL).mp hx_fix
          rcases hcases with rfl | rfl
          · rw [(hL_port b₀ hb₀_B).2.1, ← hkb₀]
          · let b' := khPartner ML b₀
            have hb'_B : b' ∈ B := ((hL_v vL hvL).2.2.2.2.2.2.2.2.1 b₀ hb₀_B).1
            rw [(hL_port b' hb'_B).2.1]
            have h_eq := (hCycEqv b₀ hb₀_B b' hb'_B).mpr (Relation.EqvGen.rel _ _ (Or.inl rfl))
            exact h_eq.symm.trans hkb₀.symm
        · omega
      · let y := x - 4 * nL
        have hx_eq : x = 4 * nL + y := by omega
        have hy_lt : y < 4 * nR := by omega
        have hgd : arcsD.getD x 0 = arcsR.getD y 0 := by
          rw [hx_eq, harcsD_eq, ← hL_len]; exact h_getD_append_right arcsL arcsR y 0
        rw [hgd] at hd_B ⊢
        have hd_BR : arcsR.getD y 0 ∈ subFrontier crsR := hFrontEq.symm ▸ hd_B
        have hy_fix : sigmaArcFlat crsR y = y := (hR_arc y hy_lt).2.2.2.1.mpr hd_BR
        rcases hx_od with ⟨b₀, hb₀_cyc, hxL | ⟨y', hy'R, hy_eq⟩⟩
        · exfalso
          have hb₀_B : b₀ ∈ B := (hCycK k hk).2.2 b₀ hb₀_cyc
          have := (((hL_v vL hvL).1 _ (hL_port b₀ hb₀_B).1).2.2.2.2.2.1 x hxL).1
          omega
        · have hy'_eq : y' = y := by omega
          subst hy'_eq
          have hb₀_B : b₀ ∈ B := (hCycK k hk).2.2 b₀ hb₀_cyc
          have hb₀_BR : b₀ ∈ subFrontier crsR := hFrontEq.symm ▸ hb₀_B
          have hkb₀ : k = khCycleIdxOfPt cycs b₀ := ((hCycA b₀ hb₀_B).2.2 k hk).mp hb₀_cyc
          have hcases := (((hR_v vR hvR).2.2.2.2.2.2.2.2.1 b₀ hb₀_BR).2.2.2.2 y hy'R).mp hy_fix
          rcases hcases with hy_eq' | hy_eq'
          · rw [hy_eq', (hR_port b₀ hb₀_BR).2.1, ← hkb₀]
          · let b' := khPartner MR b₀
            have hb'_BR : b' ∈ subFrontier crsR := ((hR_v vR hvR).2.2.2.2.2.2.2.2.1 b₀ hb₀_BR).1
            have hb'_B : b' ∈ B := hFrontEq ▸ hb'_BR
            rw [hy_eq', (hR_port b' hb'_BR).2.1]
            have h_eq := (hCycEqv b₀ hb₀_B b' hb'_B).mpr (Relation.EqvGen.rel _ _ (Or.inr rfl))
            exact h_eq.symm.trans hkb₀.symm

    let g := cupkGlueGen crsL crsR objOfL objOfR (a, iL, b, iR, bits)
    have hg1 : g.1 = vL ++ vR := by
      dsimp only [g, cupkGlueGen]
      rw [hobjL_eq, hobjR_eq]
    have hg2_len : g.2.length = 4 * n := by
      dsimp only [g, cupkGlueGen, n, D]
      rw [hobjL_eq, hobjR_eq]
      simp
    have hg2_eval : ∀ z < 4 * n, g.2.getD z false =
        ((fL ++ fR).getD z false ||
          match (circleOfFlat D v z).find? (fun x => B.contains (arcsD.getD x 0)) with
          | some x => khTestBit bits (khCycleIdxOfPt cycs (arcsD.getD x 0))
          | none => false) := by
      intro z hz
      dsimp only [g, cupkGlueGen]
      rw [hobjL_eq, hobjR_eq]
      exact h_getD_map_range (4 * D.length) _ z false hz

    have h_ptL : ∀ p < 4 * nL, g.2.getD p false =
        if cpucIsOpenOrbit crsL vL p then
          khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL p))
        else fL.getD p false := by
      intro p hp
      rw [hg2_eval p (by omega), h_getD_append_left fL fR p false (by omega)]
      cases hop : cpucIsOpenOrbit crsL vL p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfind_none :
            (circleOfFlat D v p).find? (fun x => B.contains (arcsD.getD x 0)) = none := by
          rw [List.find?_eq_none]
          intro x hx
          have hxL : x ∈ circleOfFlat crsL vL p := ((hOrbL p hp).1 hop x).mp hx
          have hx_lt : x < 4 * nL := (((hL_v vL hvL).1 p hp).2.2.2.2.2.1 x hxL).1
          have hne : sigmaArcFlat crsL x ≠ x := (h_open_iff crsL vL p).1.mp hop x hxL
          have hgd : arcsD.getD x 0 = arcsL.getD x 0 := by
            rw [harcsD_eq]; exact h_getD_append_left arcsL arcsR x 0 (by omega)
          intro hcont
          exact hne ((hL_arc x hx_lt).2.2.2.1.mpr (hgd ▸ List.contains_iff_mem.mp hcont))
        rw [hfind_none, Bool.or_false]
      · simp only [↓reduceIte]
        rw [(hSubConstL vL fL hSubL).2 p hp hop, Bool.false_or]
        obtain ⟨a₀, ha₀_in⟩ := (hL_v vL hvL).2.2.2.2.2.2.2.2.2 p hp hop
        let k := khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL p)
        have hk_lt : k < cycs.length := (hCycA _ a₀).1
        have h_od := (hOrbL p hp).2 hop (cpucOrbitBdryArc crsL vL p) a₀ ha₀_in
        cases hfind : (circleOfFlat D v p).find? (fun x => B.contains (arcsD.getD x 0)) with
        | none =>
            exfalso
            let p₀ := cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL p)
            have hp₀_inD : p₀ ∈ circleOfFlat D v p :=
              (h_od p₀).mpr
                ⟨_, (hCycA _ a₀).2.1,
                 Or.inl (((hL_v vL hvL).1 p₀ (hL_port _ a₀).1).2.2.2.2.1)⟩
            have hp₀_arc : arcsD.getD p₀ 0 = cpucOrbitBdryArc crsL vL p := by
              rw [harcsD_eq]
              exact (h_getD_append_left arcsL arcsR p₀ 0
                (by have := (hL_port _ a₀).1; omega)).trans (hL_port _ a₀).2.1
            exact List.find?_eq_none.mp hfind p₀ hp₀_inD
              (hp₀_arc.symm ▸ List.contains_iff_mem.mpr a₀)
        | some x =>
            dsimp only
            have hx_in := List.mem_of_find?_eq_some hfind
            have hx_lt : x < 4 * n := ((hD_orb v p (by omega)).2.1 x hx_in).1
            have hx_pred := List.find?_some hfind
            rw [h_bdry_port_idx k hk_lt x hx_lt ((h_od x).mp hx_in) hx_pred]

    have h_ptR : ∀ pR < 4 * nR, g.2.getD (4 * nL + pR) false =
        if cpucIsOpenOrbit crsR vR pR then
          khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR pR))
        else fR.getD pR false := by
      intro pR hpR
      have hgd_f : (fL ++ fR).getD (4 * nL + pR) false = fR.getD pR false := by
        rw [← hfL]; exact h_getD_append_right fL fR pR false
      rw [hg2_eval (4 * nL + pR) (by omega), hgd_f]
      cases hop : cpucIsOpenOrbit crsR vR pR
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfind_none :
            (circleOfFlat D v (4 * nL + pR)).find? (fun x => B.contains (arcsD.getD x 0)) = none := by
          rw [List.find?_eq_none]
          intro x hx
          obtain ⟨y, hyR, rfl⟩ := ((hOrbR pR hpR).1 hop x).mp hx
          have hy_lt : y < 4 * nR := (((hR_v vR hvR).1 pR hpR).2.2.2.2.2.1 y hyR).1
          have hne : sigmaArcFlat crsR y ≠ y := (h_open_iff crsR vR pR).1.mp hop y hyR
          have hgd : arcsD.getD (4 * nL + y) 0 = arcsR.getD y 0 := by
            rw [harcsD_eq, ← hL_len]; exact h_getD_append_right arcsL arcsR y 0
          intro hcont
          have hinR : arcsR.getD y 0 ∈ subFrontier crsR :=
            hFrontEq.symm ▸ (hgd ▸ List.contains_iff_mem.mp hcont)
          exact hne ((hR_arc y hy_lt).2.2.2.1.mpr hinR)
        rw [hfind_none, Bool.or_false]
      · simp only [↓reduceIte]
        rw [(hSubConstR vR fR hSubR).2 pR hpR hop, Bool.false_or]
        obtain ⟨a₀R, ha₀_in⟩ := (hR_v vR hvR).2.2.2.2.2.2.2.2.2 pR hpR hop
        have a₀ : cpucOrbitBdryArc crsR vR pR ∈ B := hFrontEq ▸ a₀R
        let k := khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR pR)
        have hk_lt : k < cycs.length := (hCycA _ a₀).1
        have h_od := (hOrbR pR hpR).2 hop (cpucOrbitBdryArc crsR vR pR) a₀ ha₀_in
        cases hfind : (circleOfFlat D v (4 * nL + pR)).find?
            (fun x => B.contains (arcsD.getD x 0)) with
        | none =>
            exfalso
            let y₀ := cpucSubPortOfArc crsR (cpucOrbitBdryArc crsR vR pR)
            have hy₀_lt : y₀ < 4 * nR := (hR_port _ a₀R).1
            have hx₀_inD : 4 * nL + y₀ ∈ circleOfFlat D v (4 * nL + pR) :=
              (h_od (4 * nL + y₀)).mpr
                ⟨_, (hCycA _ a₀).2.1,
                 Or.inr ⟨y₀, ((hR_v vR hvR).1 y₀ hy₀_lt).2.2.2.2.1, rfl⟩⟩
            have hx₀_arc : arcsD.getD (4 * nL + y₀) 0 = cpucOrbitBdryArc crsR vR pR := by
              rw [harcsD_eq, ← hL_len]
              exact (h_getD_append_right arcsL arcsR y₀ 0).trans (hR_port _ a₀R).2.1
            exact List.find?_eq_none.mp hfind (4 * nL + y₀) hx₀_inD
              (hx₀_arc.symm ▸ List.contains_iff_mem.mpr a₀)
        | some x =>
            dsimp only
            have hx_in := List.mem_of_find?_eq_some hfind
            have hx_lt : x < 4 * n := ((hD_orb v (4 * nL + pR) (by omega)).2.1 x hx_in).1
            have hx_pred := List.find?_some hfind
            rw [h_bdry_port_idx k hk_lt x hx_lt ((h_od x).mp hx_in) hx_pred]

    
    have hg_valid : isValidLeeGen D g = true := by
      have hv_len : g.1.length = n := by rw [hg1, List.length_append, hvL, hvR, hn_eq]
      rcases g with ⟨gv, gf⟩
      dsimp only at hg1 hg2_len hv_len h_ptL h_ptR ⊢
      rw [hD_valid_iff]
      refine ⟨hv_len, hg2_len, fun p hp x hx => ?_⟩
      rw [hg1] at hx
      by_cases hp_nL : p < 4 * nL
      · cases hop : cpucIsOpenOrbit crsL vL p
        · have hxL : x ∈ circleOfFlat crsL vL p := ((hOrbL p hp_nL).1 hop x).mp hx
          have hx_nL : x < 4 * nL := (((hL_v vL hvL).1 p hp_nL).2.2.2.2.2.1 x hxL).1
          have hop_x : cpucIsOpenOrbit crsL vL x = false := by
            rw [(h_open_iff crsL vL x).1]
            intro z hz
            have hsc : sameCircleFlat crsL vL p z = true :=
              (hL_v vL hvL).2.2.1 p x z hp_nL
                (List.contains_iff_mem.mpr hxL) (List.contains_iff_mem.mpr hz)
            exact (h_open_iff crsL vL p).1.mp hop z (List.contains_iff_mem.mp hsc)
          rw [h_ptL x hx_nL, h_ptL p hp_nL, hop, hop_x]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hSubConstL vL fL hSubL).1 p hp_nL x hxL
        · obtain ⟨a₀, ha₀_in⟩ := (hL_v vL hvL).2.2.2.2.2.2.2.2.2 p hp_nL hop
          let k := khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL p)
          have hk_lt : k < cycs.length := (hCycA _ a₀).1
          have hx_od := ((hOrbL p hp_nL).2 hop _ a₀ ha₀_in x).mp hx
          rw [h_ptL p hp_nL, hop]; simp only [↓reduceIte]
          rcases hx_od with ⟨b₀, hb₀_cyc, hxL | ⟨y, hyR, rfl⟩⟩
          · have hb₀_B : b₀ ∈ B := (hCycK k hk_lt).2.2 b₀ hb₀_cyc
            have hkb₀ : k = khCycleIdxOfPt cycs b₀ := ((hCycA b₀ hb₀_B).2.2 k hk_lt).mp hb₀_cyc
            have hpLb₀_lt : cpucSubPortOfArc crsL b₀ < 4 * nL := (hL_port b₀ hb₀_B).1
            have hx_nL : x < 4 * nL := (((hL_v vL hvL).1 _ hpLb₀_lt).2.2.2.2.2.1 x hxL).1
            have hop_x : cpucIsOpenOrbit crsL vL x = true := by
              rw [(h_open_iff crsL vL x).2]
              have hsc : sameCircleFlat crsL vL x (cpucSubPortOfArc crsL b₀) = true := by
                rw [(hL_v vL hvL).2.1 x _ hx_nL hpLb₀_lt]
                exact List.contains_iff_mem.mpr hxL
              exact ⟨cpucSubPortOfArc crsL b₀, List.contains_iff_mem.mp hsc,
                (hL_arc _ hpLb₀_lt).2.2.2.1.mpr ((hL_port b₀ hb₀_B).2.1.symm ▸ hb₀_B)⟩
            obtain ⟨ax_B, hax_in⟩ := (hL_v vL hvL).2.2.2.2.2.2.2.2.2 x hx_nL hop_x
            have hax_in_b₀ : cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL x) ∈
                circleOfFlat crsL vL (cpucSubPortOfArc crsL b₀) :=
              List.contains_iff_mem.mp
                ((hL_v vL hvL).2.2.1 _ x _ hpLb₀_lt
                  (List.contains_iff_mem.mpr hxL) (List.contains_iff_mem.mpr hax_in))
            have hfix_ax : sigmaArcFlat crsL
                (cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL x)) =
                cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL x) :=
              (hL_arc _ (hL_port _ ax_B).1).2.2.2.1.mpr ((hL_port _ ax_B).2.1.symm ▸ ax_B)
            have hcases :=
              (((hL_v vL hvL).2.2.2.2.2.2.2.2.1 b₀ hb₀_B).2.2.2.2 _ hax_in_b₀).mp hfix_ax
            have h_idx_eq : khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL x) = k := by
              rcases hcases with heq | heq
              · have ha_eq : cpucOrbitBdryArc crsL vL x = b₀ := by
                  have h1 := (hL_port _ ax_B).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hL_port b₀ hb₀_B).2.1
                rw [ha_eq, ← hkb₀]
              · let b' := khPartner ML b₀
                have hb'_B : b' ∈ B := ((hL_v vL hvL).2.2.2.2.2.2.2.2.1 b₀ hb₀_B).1
                have ha_eq : cpucOrbitBdryArc crsL vL x = b' := by
                  have h1 := (hL_port _ ax_B).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hL_port b' hb'_B).2.1
                rw [ha_eq]
                exact ((hCycEqv b₀ hb₀_B b' hb'_B).mpr
                  (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm.trans hkb₀.symm
            rw [h_ptL x hx_nL, hop_x]; simp only [↓reduceIte, h_idx_eq]; rfl
          · have hb₀_B : b₀ ∈ B := (hCycK k hk_lt).2.2 b₀ hb₀_cyc
            have hb₀_BR : b₀ ∈ subFrontier crsR := hFrontEq.symm ▸ hb₀_B
            have hkb₀ : k = khCycleIdxOfPt cycs b₀ := ((hCycA b₀ hb₀_B).2.2 k hk_lt).mp hb₀_cyc
            have hpRb₀_lt : cpucSubPortOfArc crsR b₀ < 4 * nR := (hR_port b₀ hb₀_BR).1
            have hy_nR : y < 4 * nR := (((hR_v vR hvR).1 _ hpRb₀_lt).2.2.2.2.2.1 y hyR).1
            have hop_y : cpucIsOpenOrbit crsR vR y = true := by
              rw [(h_open_iff crsR vR y).2]
              have hsc : sameCircleFlat crsR vR y (cpucSubPortOfArc crsR b₀) = true := by
                rw [(hR_v vR hvR).2.1 y _ hy_nR hpRb₀_lt]
                exact List.contains_iff_mem.mpr hyR
              exact ⟨cpucSubPortOfArc crsR b₀, List.contains_iff_mem.mp hsc,
                (hR_arc _ hpRb₀_lt).2.2.2.1.mpr ((hR_port b₀ hb₀_BR).2.1.symm ▸ hb₀_BR)⟩
            obtain ⟨ay_BR, hay_in⟩ := (hR_v vR hvR).2.2.2.2.2.2.2.2.2 y hy_nR hop_y
            have hay_in_b₀ : cpucSubPortOfArc crsR (cpucOrbitBdryArc crsR vR y) ∈
                circleOfFlat crsR vR (cpucSubPortOfArc crsR b₀) :=
              List.contains_iff_mem.mp
                ((hR_v vR hvR).2.2.1 _ y _ hpRb₀_lt
                  (List.contains_iff_mem.mpr hyR) (List.contains_iff_mem.mpr hay_in))
            have hfix_ay : sigmaArcFlat crsR
                (cpucSubPortOfArc crsR (cpucOrbitBdryArc crsR vR y)) =
                cpucSubPortOfArc crsR (cpucOrbitBdryArc crsR vR y) :=
              (hR_arc _ (hR_port _ ay_BR).1).2.2.2.1.mpr ((hR_port _ ay_BR).2.1.symm ▸ ay_BR)
            have hcases :=
              (((hR_v vR hvR).2.2.2.2.2.2.2.2.1 b₀ hb₀_BR).2.2.2.2 _ hay_in_b₀).mp hfix_ay
            have h_idx_eq : khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR y) = k := by
              rcases hcases with heq | heq
              · have ha_eq : cpucOrbitBdryArc crsR vR y = b₀ := by
                  have h1 := (hR_port _ ay_BR).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hR_port b₀ hb₀_BR).2.1
                rw [ha_eq, ← hkb₀]
              · let b' := khPartner MR b₀
                have hb'_BR : b' ∈ subFrontier crsR :=
                  ((hR_v vR hvR).2.2.2.2.2.2.2.2.1 b₀ hb₀_BR).1
                have hb'_B : b' ∈ B := hFrontEq ▸ hb'_BR
                have ha_eq : cpucOrbitBdryArc crsR vR y = b' := by
                  have h1 := (hR_port _ ay_BR).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hR_port b' hb'_BR).2.1
                rw [ha_eq]
                exact ((hCycEqv b₀ hb₀_B b' hb'_B).mpr
                  (Relation.EqvGen.rel _ _ (Or.inr rfl))).symm.trans hkb₀.symm
            rw [h_ptR y hy_nR, hop_y]; simp only [↓reduceIte, h_idx_eq]; rfl
      · let pR₀ := p - 4 * nL
        have hp_eq : p = 4 * nL + pR₀ := by omega
        have hpR₀_lt : pR₀ < 4 * nR := by omega
        rw [hp_eq] at hx ⊢
        cases hop : cpucIsOpenOrbit crsR vR pR₀
        · obtain ⟨y, hyR, rfl⟩ := ((hOrbR pR₀ hpR₀_lt).1 hop x).mp hx
          have hy_nR : y < 4 * nR := (((hR_v vR hvR).1 pR₀ hpR₀_lt).2.2.2.2.2.1 y hyR).1
          have hop_y : cpucIsOpenOrbit crsR vR y = false := by
            rw [(h_open_iff crsR vR y).1]
            intro z hz
            have hsc : sameCircleFlat crsR vR pR₀ z = true :=
              (hR_v vR hvR).2.2.1 pR₀ y z hpR₀_lt
                (List.contains_iff_mem.mpr hyR) (List.contains_iff_mem.mpr hz)
            exact (h_open_iff crsR vR pR₀).1.mp hop z (List.contains_iff_mem.mp hsc)
          rw [h_ptR y hy_nR, h_ptR pR₀ hpR₀_lt, hop, hop_y]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hSubConstR vR fR hSubR).1 pR₀ hpR₀_lt y hyR
        · obtain ⟨a₀R, ha₀_in⟩ := (hR_v vR hvR).2.2.2.2.2.2.2.2.2 pR₀ hpR₀_lt hop
          have a₀ : cpucOrbitBdryArc crsR vR pR₀ ∈ B := hFrontEq ▸ a₀R
          let k := khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR pR₀)
          have hk_lt : k < cycs.length := (hCycA _ a₀).1
          have hx_od := ((hOrbR pR₀ hpR₀_lt).2 hop _ a₀ ha₀_in x).mp hx
          
          rw [h_ptR pR₀ hpR₀_lt, hop]; simp only [↓reduceIte]
          rcases hx_od with ⟨b₀, hb₀_cyc, hxL | ⟨y, hyR, rfl⟩⟩
          · have hb₀_B : b₀ ∈ B := (hCycK k hk_lt).2.2 b₀ hb₀_cyc
            have hkb₀ : k = khCycleIdxOfPt cycs b₀ := ((hCycA b₀ hb₀_B).2.2 k hk_lt).mp hb₀_cyc
            have hpLb₀_lt : cpucSubPortOfArc crsL b₀ < 4 * nL := (hL_port b₀ hb₀_B).1
            have hx_nL : x < 4 * nL := (((hL_v vL hvL).1 _ hpLb₀_lt).2.2.2.2.2.1 x hxL).1
            have hop_x : cpucIsOpenOrbit crsL vL x = true := by
              rw [(h_open_iff crsL vL x).2]
              have hsc : sameCircleFlat crsL vL x (cpucSubPortOfArc crsL b₀) = true := by
                rw [(hL_v vL hvL).2.1 x _ hx_nL hpLb₀_lt]
                exact List.contains_iff_mem.mpr hxL
              exact ⟨cpucSubPortOfArc crsL b₀, List.contains_iff_mem.mp hsc,
                (hL_arc _ hpLb₀_lt).2.2.2.1.mpr ((hL_port b₀ hb₀_B).2.1.symm ▸ hb₀_B)⟩
            obtain ⟨ax_B, hax_in⟩ := (hL_v vL hvL).2.2.2.2.2.2.2.2.2 x hx_nL hop_x
            have hax_in_b₀ : cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL x) ∈
                circleOfFlat crsL vL (cpucSubPortOfArc crsL b₀) :=
              List.contains_iff_mem.mp
                ((hL_v vL hvL).2.2.1 _ x _ hpLb₀_lt
                  (List.contains_iff_mem.mpr hxL) (List.contains_iff_mem.mpr hax_in))
            have hfix_ax : sigmaArcFlat crsL
                (cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL x)) =
                cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL x) :=
              (hL_arc _ (hL_port _ ax_B).1).2.2.2.1.mpr ((hL_port _ ax_B).2.1.symm ▸ ax_B)
            have hcases :=
              (((hL_v vL hvL).2.2.2.2.2.2.2.2.1 b₀ hb₀_B).2.2.2.2 _ hax_in_b₀).mp hfix_ax
            have h_idx_eq : khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL x) = k := by
              rcases hcases with heq | heq
              · have ha_eq : cpucOrbitBdryArc crsL vL x = b₀ := by
                  have h1 := (hL_port _ ax_B).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hL_port b₀ hb₀_B).2.1
                rw [ha_eq, ← hkb₀]
              · let b' := khPartner ML b₀
                have hb'_B : b' ∈ B := ((hL_v vL hvL).2.2.2.2.2.2.2.2.1 b₀ hb₀_B).1
                have ha_eq : cpucOrbitBdryArc crsL vL x = b' := by
                  have h1 := (hL_port _ ax_B).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hL_port b' hb'_B).2.1
                rw [ha_eq]
                exact ((hCycEqv b₀ hb₀_B b' hb'_B).mpr
                  (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm.trans hkb₀.symm
            rw [h_ptL x hx_nL, hop_x]; simp only [↓reduceIte, h_idx_eq]; rfl
          · have hb₀_B : b₀ ∈ B := (hCycK k hk_lt).2.2 b₀ hb₀_cyc
            have hb₀_BR : b₀ ∈ subFrontier crsR := hFrontEq.symm ▸ hb₀_B
            have hkb₀ : k = khCycleIdxOfPt cycs b₀ := ((hCycA b₀ hb₀_B).2.2 k hk_lt).mp hb₀_cyc
            have hpRb₀_lt : cpucSubPortOfArc crsR b₀ < 4 * nR := (hR_port b₀ hb₀_BR).1
            have hy_nR : y < 4 * nR := (((hR_v vR hvR).1 _ hpRb₀_lt).2.2.2.2.2.1 y hyR).1
            have hop_y : cpucIsOpenOrbit crsR vR y = true := by
              rw [(h_open_iff crsR vR y).2]
              have hsc : sameCircleFlat crsR vR y (cpucSubPortOfArc crsR b₀) = true := by
                rw [(hR_v vR hvR).2.1 y _ hy_nR hpRb₀_lt]
                exact List.contains_iff_mem.mpr hyR
              exact ⟨cpucSubPortOfArc crsR b₀, List.contains_iff_mem.mp hsc,
                (hR_arc _ hpRb₀_lt).2.2.2.1.mpr ((hR_port b₀ hb₀_BR).2.1.symm ▸ hb₀_BR)⟩
            obtain ⟨ay_BR, hay_in⟩ := (hR_v vR hvR).2.2.2.2.2.2.2.2.2 y hy_nR hop_y
            have hay_in_b₀ : cpucSubPortOfArc crsR (cpucOrbitBdryArc crsR vR y) ∈
                circleOfFlat crsR vR (cpucSubPortOfArc crsR b₀) :=
              List.contains_iff_mem.mp
                ((hR_v vR hvR).2.2.1 _ y _ hpRb₀_lt
                  (List.contains_iff_mem.mpr hyR) (List.contains_iff_mem.mpr hay_in))
            have hfix_ay : sigmaArcFlat crsR
                (cpucSubPortOfArc crsR (cpucOrbitBdryArc crsR vR y)) =
                cpucSubPortOfArc crsR (cpucOrbitBdryArc crsR vR y) :=
              (hR_arc _ (hR_port _ ay_BR).1).2.2.2.1.mpr ((hR_port _ ay_BR).2.1.symm ▸ ay_BR)
            have hcases :=
              (((hR_v vR hvR).2.2.2.2.2.2.2.2.1 b₀ hb₀_BR).2.2.2.2 _ hay_in_b₀).mp hfix_ay
            have h_idx_eq : khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR y) = k := by
              rcases hcases with heq | heq
              · have ha_eq : cpucOrbitBdryArc crsR vR y = b₀ := by
                  have h1 := (hR_port _ ay_BR).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hR_port b₀ hb₀_BR).2.1
                rw [ha_eq, ← hkb₀]
              · let b' := khPartner MR b₀
                have hb'_BR : b' ∈ subFrontier crsR :=
                  ((hR_v vR hvR).2.2.2.2.2.2.2.2.1 b₀ hb₀_BR).1
                have hb'_B : b' ∈ B := hFrontEq ▸ hb'_BR
                have ha_eq : cpucOrbitBdryArc crsR vR y = b' := by
                  have h1 := (hR_port _ ay_BR).2.1
                  rw [heq] at h1
                  exact h1.symm.trans (hR_port b' hb'_BR).2.1
                rw [ha_eq]
                exact ((hCycEqv b₀ hb₀_B b' hb'_B).mpr
                  (Relation.EqvGen.rel _ _ (Or.inr rfl))).symm.trans hkb₀.symm
            rw [h_ptR y hy_nR, hop_y]; simp only [↓reduceIte, h_idx_eq]; rfl

    exact ⟨hg1, hg2_len, h_ptL, h_ptR, hg_valid⟩
  
  have hHomAdd : ∀ vL vR : List Bool,
      leeHomGrading D (vL ++ vR) = leeHomGrading crsL vL + leeHomGrading crsR vR := by
    intro vL vR
    unfold leeHomGrading numNegCrossings
    dsimp only [D]
    rw [List.filter_append, List.length_append, List.filter_append, List.length_append]
    push_cast
    ring

  have hQuantDecomp : ∀ (vL fL vR fR f : List Bool),
      vL.length = nL → vR.length = nR →
      isValidLeeGen D (vL ++ vR, f) = true →
      (∀ p ∈ cpucIntCircleReps crsL vL, f.getD p false = fL.getD p false) →
      (∀ pR ∈ cpucIntCircleReps crsR vR, f.getD (4 * nL + pR) false = fR.getD pR false) →
      let cycs := khCyclesOfMatchings (cpucSubMatching crsL vL) (cpucSubMatching crsR vR)
      leeQuantumGrading D (vL ++ vR, f) =
        cpucSubQ crsL vL fL + cpucSubQ crsR vR fR +
        (((List.range cycs.length).map (fun k =>
          if f.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false
          then (1 : ℤ) else -1)).sum) := by
    intro vL fL vR fR f hvL hvR hf_val h_eqL h_eqR cycs
    have hP := (hGluedAll vL vR hvL hvR).2 f hf_val
    have hsumL :
        (((cpucIntCircleReps crsL vL).map (fun p => if f.getD p false then (1 : ℤ) else -1)).sum) =
        (((cpucIntCircleReps crsL vL).map (fun p => if fL.getD p false then (1 : ℤ) else -1)).sum) := by
      congr 1
      refine List.map_congr_left (fun p hp => ?_)
      rw [h_eqL p hp]
    have hsumR :
        (((cpucIntCircleReps crsR vR).map
          (fun pR => if f.getD (4 * nL + pR) false then (1 : ℤ) else -1)).sum) =
        (((cpucIntCircleReps crsR vR).map (fun pR => if fR.getD pR false then (1 : ℤ) else -1)).sum) := by
      congr 1
      refine List.map_congr_left (fun pR hpR => ?_)
      rw [h_eqR pR hpR]
    unfold leeQuantumGrading leeHomGrading cpucSubQ numPosCrossings numNegCrossings
    dsimp only [D] at hP ⊢
    rw [hP, hsumL, hsumR, List.filter_append, List.length_append,
        List.filter_append, List.length_append, List.filter_append, List.length_append]
    push_cast
    ring

  
  refine ⟨hDC, hSurg, hUL_fr, hFrontEq, hFrontL, hSubMatchL, hSubMatchR,
    fun vL vR hvL hvR => (hGluedAll vL vR hvL hvR).1, ?_⟩

  intro q h
  have hPairGen_iff : ∀ gp : CpucPairGen, gp ∈ cpucPairGenList UL UR q h ↔
      let (a, iL, b, iR, bits) := gp
      let (ML, qL) := (khGetObjs UL a).getD iL ([], 0)
      let (MR, qR) := (khGetObjs UR b).getD iR ([], 0)
      let c := (khCyclesOfMatchings ML MR).length
      b = h - a ∧
      iL < (khGetObjs UL a).length ∧
      iR < (khGetObjs UR b).length ∧
      bits < (1 <<< c) ∧
      qL + qR + 2 * (khPopcount bits : ℤ) - (c : ℤ) = q := by
    rintro ⟨a, iL, b, iR, bits⟩
    dsimp only
    unfold cpucPairGenList
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    constructor
    · rintro ⟨dL, hdL, iL', hiL', iR', hiR', bits', hbits', hif⟩
      split_ifs at hif with hq_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hif
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hif
      have h_objs_eq : khGetObjs UL dL.h = dL.objs := hGetObjsL_of_mem dL hdL
      rw [h_objs_eq]
      exact ⟨rfl, hiL', hiR', hbits', (hIntEq _ q).mp hq_eq⟩
    · rintro ⟨rfl, hiL, hiR, hbits, hq_eq⟩
      obtain ⟨dL, hdL_in, hdL_h, hdL_objs⟩ := hMemDegsL_of_lt a iL hiL
      refine ⟨dL, hdL_in, iL, hdL_objs ▸ hiL, iR, hdL_h.symm ▸ hiR, bits, ?_, ?_⟩
      · rw [hdL_h, hdL_objs]; exact hbits
      · rw [hdL_h, hdL_objs]; simp only [(hIntEq _ q).mpr hq_eq, ↓reduceIte]

  have h_ite_some : ∀ {α : Type} {c : Bool} {x y : α},
      (if c then some x else none) = some y → x = y := by
    intro α c x y h; cases c <;> simp at h; exact h

  have hPairGen_nd : (cpucPairGenList UL UR q h).Nodup := by
    unfold cpucPairGenList
    refine h_nodup_flatMap hDegsL_nd ?_ ?_
    · intro dL _
      refine h_nodup_flatMap List.nodup_range ?_ ?_
      · intro iL _
        refine h_nodup_flatMap List.nodup_range ?_ ?_
        · intro iR _
          refine List.Nodup.filterMap ?_ List.nodup_range
          intro bits₁ bits₂ gp h₁ h₂
          rw [Option.mem_def] at h₁ h₂
          have e₁ := h_ite_some h₁
          have e₂ := h_ite_some h₂
          rw [← e₂] at e₁
          simp only [Prod.mk.injEq] at e₁
          exact e₁.2.2.2.2
        · intro iR₁ _ iR₂ _ hne gp hg₁ hg₂
          obtain ⟨_, _, hm₁⟩ := List.mem_filterMap.mp hg₁
          obtain ⟨_, _, hm₂⟩ := List.mem_filterMap.mp hg₂
          have e₁ := h_ite_some hm₁
          have e₂ := h_ite_some hm₂
          rw [← e₂] at e₁
          simp only [Prod.mk.injEq] at e₁
          exact hne e₁.2.2.2.1
      · intro iL₁ _ iL₂ _ hne gp hg₁ hg₂
        obtain ⟨_, _, hb₁⟩ := List.mem_flatMap.mp hg₁
        obtain ⟨_, _, hm₁⟩ := List.mem_filterMap.mp hb₁
        obtain ⟨_, _, hb₂⟩ := List.mem_flatMap.mp hg₂
        obtain ⟨_, _, hm₂⟩ := List.mem_filterMap.mp hb₂
        have e₁ := h_ite_some hm₁
        have e₂ := h_ite_some hm₂
        rw [← e₂] at e₁
        simp only [Prod.mk.injEq] at e₁
        exact hne e₁.2.1
    · intro dL₁ hd₁ dL₂ hd₂ hne gp hg₁ hg₂
      obtain ⟨_, _, ha₁⟩ := List.mem_flatMap.mp hg₁
      obtain ⟨_, _, hb₁⟩ := List.mem_flatMap.mp ha₁
      obtain ⟨_, _, hm₁⟩ := List.mem_filterMap.mp hb₁
      obtain ⟨_, _, ha₂⟩ := List.mem_flatMap.mp hg₂
      obtain ⟨_, _, hb₂⟩ := List.mem_flatMap.mp ha₂
      obtain ⟨_, _, hm₂⟩ := List.mem_filterMap.mp hb₂
      have e₁ := h_ite_some hm₁
      have e₂ := h_ite_some hm₂
      rw [← e₂] at e₁
      simp only [Prod.mk.injEq] at e₁
      exact hne (hDegsL_inj dL₁ hd₁ dL₂ hd₂ e₁.1)

  refine ⟨hPairGen_nd, hPairGen_iff, ?_, ?_⟩
  · 
    rintro ⟨a, iL, b, iR, bits⟩ hgp_mem
    have hgp_iff := (hPairGen_iff (a, iL, b, iR, bits)).mp hgp_mem
    dsimp only at hgp_iff ⊢
    rcases hOL : (khGetObjs UL a).getD iL ([], 0) with ⟨ML₀, qL₀⟩
    rcases hOR : (khGetObjs UR b).getD iR ([], 0) with ⟨MR₀, qR₀⟩
    rw [hOL, hOR] at hgp_iff
    dsimp only at hgp_iff
    obtain ⟨hb_eq, hiL_lt, hiR_lt, hbits_lt, hq_eq⟩ := hgp_iff
    obtain ⟨hSubL, ha_hom, hidxL, hgetL⟩ := hL_obj a iL hiL_lt
    obtain ⟨hSubR, hb_hom, hidxR, hgetR⟩ := hR_obj b iR hiR_lt
    rcases hobjL_eq : objOfL a iL with ⟨vL, fL⟩
    rcases hobjR_eq : objOfR b iR with ⟨vR, fR⟩
    rw [hobjL_eq] at hSubL ha_hom hidxL hgetL
    rw [hobjR_eq] at hSubR hb_hom hidxR hgetR
    dsimp only at ⊢
    change IsCpucSubLabeling crsL vL fL at hSubL
    change leeHomGrading crsL vL = a at ha_hom
    change idxOfL (vL, fL) = iL at hidxL
    change (khGetObjs UL a).getD iL ([], 0) = (cpucSubMatching crsL vL, cpucSubQ crsL vL fL) at hgetL
    change IsCpucSubLabeling crsR vR fR at hSubR
    change leeHomGrading crsR vR = b at hb_hom
    change idxOfR (vR, fR) = iR at hidxR
    change (khGetObjs UR b).getD iR ([], 0) = (cpucSubMatching crsR vR, cpucSubQ crsR vR fR) at hgetR
    rw [hOL] at hgetL
    rw [hOR] at hgetR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgetL
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgetR

    have hpw := hGluePointwise a iL b iR bits
    rw [hobjL_eq, hobjR_eq] at hpw
    obtain ⟨hg1, hg2_len, h_ptL, h_ptR, hg_valid⟩ := hpw hSubL hSubR
    let g := cupkGlueGen crsL crsR objOfL objOfR (a, iL, b, iR, bits)
    let cycs := khCyclesOfMatchings (cpucSubMatching crsL vL) (cpucSubMatching crsR vR)

    have hg_mem : g ∈ allValidLeeGens D := (hD_allValid_iff g).mpr hg_valid
    have hg_hom : leeHomGrading D g.1 = h := by
      rw [hg1, hHomAdd, ha_hom, hb_hom, hb_eq]; omega

    have hML : IsBipartiteMatching B colL (cpucSubMatching crsL vL) := hSubMatchL vL hSubL.1
    have hMR : IsBipartiteMatching B colL (cpucSubMatching crsR vR) := hSubMatchR vR hSubR.1
    obtain ⟨hCycK, hCycA, hCycEqv⟩ := hMatchSpec.2.1 _ _ hML hMR

    have h_cyc_rep_eval : ∀ k < cycs.length,
        g.2.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false = khTestBit bits k := by
      intro k hk
      let ak := (cycs.getD k []).headD 0
      obtain ⟨hlen1, _, hsubB⟩ := hCycK k hk
      have hak_cyc : ak ∈ cycs.getD k [] := by
        dsimp only [ak]
        cases hck : cycs.getD k [] with
        | nil => rw [hck] at hlen1; simp at hlen1
        | cons _ _ => exact List.mem_cons_self
      have hak_B : ak ∈ B := hsubB ak hak_cyc
      have hk_ak : k = khCycleIdxOfPt cycs ak := ((hCycA ak hak_B).2.2 k hk).mp hak_cyc
      let p₀ := cpucSubPortOfArc crsL ak
      have hp₀_lt : p₀ < 4 * nL := (hL_port ak hak_B).1
      have hop₀ : cpucIsOpenOrbit crsL vL p₀ = true := by
        rw [(h_open_iff crsL vL p₀).2]
        exact ⟨p₀, ((hL_v vL hSubL.1).1 p₀ hp₀_lt).2.2.2.2.1,
          (hL_arc p₀ hp₀_lt).2.2.2.1.mpr ((hL_port ak hak_B).2.1.symm ▸ hak_B)⟩
      obtain ⟨bd_B, hbd_in⟩ := (hL_v vL hSubL.1).2.2.2.2.2.2.2.2.2 p₀ hp₀_lt hop₀
      have hfix_bd : sigmaArcFlat crsL (cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL p₀)) =
          cpucSubPortOfArc crsL (cpucOrbitBdryArc crsL vL p₀) :=
        (hL_arc _ (hL_port _ bd_B).1).2.2.2.1.mpr ((hL_port _ bd_B).2.1.symm ▸ bd_B)
      have hcases := (((hL_v vL hSubL.1).2.2.2.2.2.2.2.2.1 ak hak_B).2.2.2.2 _ hbd_in).mp hfix_bd
      have h_idx_eq : khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL p₀) = k := by
        rcases hcases with heq | heq
        · have ha_eq : cpucOrbitBdryArc crsL vL p₀ = ak := by
            have h1 := (hL_port _ bd_B).2.1
            rw [heq] at h1
            exact h1.symm.trans (hL_port ak hak_B).2.1
          rw [ha_eq, ← hk_ak]
        · let b' := khPartner (cpucSubMatching crsL vL) ak
          have hb'_B : b' ∈ B := ((hL_v vL hSubL.1).2.2.2.2.2.2.2.2.1 ak hak_B).1
          have ha_eq : cpucOrbitBdryArc crsL vL p₀ = b' := by
            have h1 := (hL_port _ bd_B).2.1
            rw [heq] at h1
            exact h1.symm.trans (hL_port b' hb'_B).2.1
          rw [ha_eq]
          exact ((hCycEqv ak hak_B b' hb'_B).mpr
            (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm.trans hk_ak.symm
      dsimp only [cycs] at h_idx_eq
      rw [h_ptL p₀ hp₀_lt, hop₀]; simp only [↓reduceIte, h_idx_eq]

    have hg_quant : leeQuantumGrading D g = q := by
      have hg_pair : g = (vL ++ vR, g.2) := Prod.ext hg1 rfl
      rw [hg_pair]
      have hqd := hQuantDecomp vL fL vR fR g.2 hSubL.1 hSubR.1 (hg_pair ▸ hg_valid)
        (fun p hp => by
          have hp_lt := (hL_v vL hSubL.1).2.2.2.2.1 p (List.mem_of_mem_filter hp)
          have hcl : cpucIsOpenOrbit crsL vL p = false := by
            unfold cpucIntCircleReps at hp
            rw [List.mem_filter] at hp
            unfold cpucIsOpenOrbit; rw [hp.2]; rfl
          rw [h_ptL p hp_lt, hcl]; rfl)
        (fun pR hpR => by
          have hpR_lt := (hR_v vR hSubR.1).2.2.2.2.1 pR (List.mem_of_mem_filter hpR)
          have hcl : cpucIsOpenOrbit crsR vR pR = false := by
            unfold cpucIntCircleReps at hpR
            rw [List.mem_filter] at hpR
            unfold cpucIsOpenOrbit; rw [hpR.2]; rfl
          rw [h_ptR pR hpR_lt, hcl]; rfl)
      have h_cyc_map :
          ((List.range cycs.length).map (fun k =>
            if g.2.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false
            then (1 : ℤ) else -1)) =
          ((List.range cycs.length).map (fun k =>
            if khTestBit bits k then (1 : ℤ) else -1)) := by
        refine List.map_congr_left (fun k hk => ?_)
        rw [h_cyc_rep_eval k (List.mem_range.mp hk)]
      dsimp only [cycs] at h_cyc_map hqd ⊢
      rw [hqd, h_cyc_map, h_popcnt_sum _ bits hbits_lt]
      omega

    have h_split_inv : cupkSplitGen crsL crsR idxOfL idxOfR g = (a, iL, b, iR, bits) := by
      have hg_pair : g = (vL ++ vR, g.2) := Prod.ext hg1 rfl
      have hvL_len : vL.length = nL := hSubL.1
      rw [hg_pair]
      unfold cupkSplitGen
      dsimp only
      have htake : (vL ++ vR).take nL = vL := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop : (vL ++ vR).drop nL = vR := by
        rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
            List.nil_append]
      rw [htake, hdrop]
      have hfL_rec : (List.range (4 * nL)).map
          (fun p => if cpucIsOpenOrbit crsL vL p then false else g.2.getD p false) = fL := by
        apply List.ext_getElem (by dsimp only [nL]; simp [hSubL.2.1])
        intro p hp₁ hp₂
        have hp_lt : p < 4 * nL := by simp at hp₁; exact hp₁
        simp only [List.getElem_map, List.getElem_range]
        cases hop : cpucIsOpenOrbit crsL vL p
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h_ptL p hp_lt, hop]
          simp only [Bool.false_eq_true, ↓reduceIte,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some]
        · simp only [↓reduceIte]
          have h0 := (hSubConstL vL fL hSubL).2 p hp_lt hop
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some] at h0
          exact h0.symm
      have hfR_rec : (List.range (4 * nR)).map
          (fun pR => if cpucIsOpenOrbit crsR vR pR then false else g.2.getD (4 * nL + pR) false) =
          fR := by
        apply List.ext_getElem (by dsimp only [nR]; simp [hSubR.2.1])
        intro pR hp₁ hp₂
        have hpR_lt : pR < 4 * nR := by simp at hp₁; exact hp₁
        simp only [List.getElem_map, List.getElem_range]
        cases hop : cpucIsOpenOrbit crsR vR pR
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h_ptR pR hpR_lt, hop]
          simp only [Bool.false_eq_true, ↓reduceIte,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some]
        · simp only [↓reduceIte]
          have h0 := (hSubConstR vR fR hSubR).2 pR hpR_lt hop
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some] at h0
          exact h0.symm
      have hbits_rec :
          cupkBitsOfPred cycs.length
            (fun k => g.2.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false) =
          bits := by
        apply h_bits_ext cycs.length
        · exact (h_bitsOfPred_spec cycs.length _).1
        · rwa [← h_shl_eq]
        · intro k hk
          rw [(h_bitsOfPred_spec cycs.length _).2 k hk, h_cyc_rep_eval k hk]
      dsimp only [cycs] at hbits_rec
      rw [hfL_rec, hfR_rec, ha_hom, hb_hom, hidxL, hidxR, hbits_rec]

    exact ⟨hg_mem, hg_hom, hg_quant, hg1, h_ptL, h_ptR, h_split_inv⟩

  · 
    rintro ⟨v, f⟩ hg_mem hg_hom hg_quant
    have hg_val : isValidLeeGen D (v, f) = true := (hD_allValid_iff (v, f)).mp hg_mem
    obtain ⟨hv_len, hf_len, hf_const⟩ := (hD_valid_iff v f).mp hg_val
    let vL := v.take nL
    let vR := v.drop nL
    have hv_split : vL ++ vR = v := List.take_append_drop nL v
    have hvL_len : vL.length = nL := List.length_take_of_le (by omega)
    have hvR_len : vR.length = nR := by dsimp only [vR]; rw [List.length_drop]; omega
    obtain ⟨⟨_, hOrbL, hOrbR⟩, _⟩ := hGluedAll vL vR hvL_len hvR_len

    let fL := (List.range (4 * nL)).map
      (fun p => if cpucIsOpenOrbit crsL vL p then false else f.getD p false)
    let fR := (List.range (4 * nR)).map
      (fun pR => if cpucIsOpenOrbit crsR vR pR then false else f.getD (4 * nL + pR) false)

    have hfL_eval : ∀ p < 4 * nL, fL.getD p false =
        if cpucIsOpenOrbit crsL vL p then false else f.getD p false :=
      fun p hp => h_getD_map_range (4 * nL) _ p false hp
    have hfR_eval : ∀ pR < 4 * nR, fR.getD pR false =
        if cpucIsOpenOrbit crsR vR pR then false else f.getD (4 * nL + pR) false :=
      fun pR hpR => h_getD_map_range (4 * nR) _ pR false hpR

    have hSubL : IsCpucSubLabeling crsL vL fL := by
      refine ⟨hvL_len, by dsimp only [fL, nL]; simp, ?_, ?_⟩
      · intro p hp
        have hA_lt : sigmaArcFlat crsL p < 4 * nL := (hL_arc p hp).1
        have hR_lt : sigmaResFlat vL p < 4 * nL := ((hL_v vL hvL_len).1 p hp).1
        have hA_in : sigmaArcFlat crsL p ∈ circleOfFlat crsL vL p :=
          (((hL_v vL hvL_len).1 p hp).2.2.2.2.2.1 p
            ((hL_v vL hvL_len).1 p hp).2.2.2.2.1).2.1
        have hR_in : sigmaResFlat vL p ∈ circleOfFlat crsL vL p :=
          (((hL_v vL hvL_len).1 p hp).2.2.2.2.2.1 p
            ((hL_v vL hvL_len).1 p hp).2.2.2.2.1).2.2
        have hop_eq : ∀ q < 4 * nL, q ∈ circleOfFlat crsL vL p →
            cpucIsOpenOrbit crsL vL q = cpucIsOpenOrbit crsL vL p := by
          intro q hq hq_in
          cases hop : cpucIsOpenOrbit crsL vL p
          · rw [(h_open_iff crsL vL q).1]
            intro z hz
            have hsc := (hL_v vL hvL_len).2.2.1 p q z hp
              (List.contains_iff_mem.mpr hq_in) (List.contains_iff_mem.mpr hz)
            exact (h_open_iff crsL vL p).1.mp hop z (List.contains_iff_mem.mp hsc)
          · rw [(h_open_iff crsL vL q).2]
            obtain ⟨z, hz_in, hz_fix⟩ := (h_open_iff crsL vL p).2.mp hop
            have hqp : sameCircleFlat crsL vL q p = true := by
              rw [(hL_v vL hvL_len).2.1 q p hq hp]
              exact List.contains_iff_mem.mpr hq_in
            have hqz := (hL_v vL hvL_len).2.2.1 q p z hq hqp (List.contains_iff_mem.mpr hz_in)
            exact ⟨z, List.contains_iff_mem.mp hqz, hz_fix⟩
        rw [hfL_eval _ hA_lt, hfL_eval _ hR_lt, hfL_eval p hp,
            hop_eq _ hA_lt hA_in, hop_eq _ hR_lt hR_in]
        cases hop : cpucIsOpenOrbit crsL vL p
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hA_D : sigmaArcFlat crsL p ∈ circleOfFlat D v p := by
            rw [← hv_split]; exact ((hOrbL p hp).1 hop _).mpr hA_in
          have hR_D : sigmaResFlat vL p ∈ circleOfFlat D v p := by
            rw [← hv_split]; exact ((hOrbL p hp).1 hop _).mpr hR_in
          exact ⟨hf_const p (by omega) _ hA_D, hf_const p (by omega) _ hR_D⟩
        · simp
      · intro p hp hfix
        rw [hfL_eval p hp]
        have hop : cpucIsOpenOrbit crsL vL p = true :=
          (h_open_iff crsL vL p).2.mpr ⟨p, ((hL_v vL hvL_len).1 p hp).2.2.2.2.1, hfix⟩
        simp [hop]

    have hSubR : IsCpucSubLabeling crsR vR fR := by
      refine ⟨hvR_len, by dsimp only [fR, nR]; simp, ?_, ?_⟩
      · intro pR hpR
        have hA_lt : sigmaArcFlat crsR pR < 4 * nR := (hR_arc pR hpR).1
        have hR_lt : sigmaResFlat vR pR < 4 * nR := ((hR_v vR hvR_len).1 pR hpR).1
        have hA_in : sigmaArcFlat crsR pR ∈ circleOfFlat crsR vR pR :=
          (((hR_v vR hvR_len).1 pR hpR).2.2.2.2.2.1 pR
            ((hR_v vR hvR_len).1 pR hpR).2.2.2.2.1).2.1
        have hR_in : sigmaResFlat vR pR ∈ circleOfFlat crsR vR pR :=
          (((hR_v vR hvR_len).1 pR hpR).2.2.2.2.2.1 pR
            ((hR_v vR hvR_len).1 pR hpR).2.2.2.2.1).2.2
        have hop_eq : ∀ q < 4 * nR, q ∈ circleOfFlat crsR vR pR →
            cpucIsOpenOrbit crsR vR q = cpucIsOpenOrbit crsR vR pR := by
          intro q hq hq_in
          cases hop : cpucIsOpenOrbit crsR vR pR
          · rw [(h_open_iff crsR vR q).1]
            intro z hz
            have hsc := (hR_v vR hvR_len).2.2.1 pR q z hpR
              (List.contains_iff_mem.mpr hq_in) (List.contains_iff_mem.mpr hz)
            exact (h_open_iff crsR vR pR).1.mp hop z (List.contains_iff_mem.mp hsc)
          · rw [(h_open_iff crsR vR q).2]
            obtain ⟨z, hz_in, hz_fix⟩ := (h_open_iff crsR vR pR).2.mp hop
            have hqp : sameCircleFlat crsR vR q pR = true := by
              rw [(hR_v vR hvR_len).2.1 q pR hq hpR]
              exact List.contains_iff_mem.mpr hq_in
            have hqz := (hR_v vR hvR_len).2.2.1 q pR z hq hqp (List.contains_iff_mem.mpr hz_in)
            exact ⟨z, List.contains_iff_mem.mp hqz, hz_fix⟩
        rw [hfR_eval _ hA_lt, hfR_eval _ hR_lt, hfR_eval pR hpR,
            hop_eq _ hA_lt hA_in, hop_eq _ hR_lt hR_in]
        cases hop : cpucIsOpenOrbit crsR vR pR
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hA_D : 4 * nL + sigmaArcFlat crsR pR ∈ circleOfFlat D v (4 * nL + pR) := by
            rw [← hv_split]; exact ((hOrbR pR hpR).1 hop _).mpr ⟨_, hA_in, rfl⟩
          have hR_D : 4 * nL + sigmaResFlat vR pR ∈ circleOfFlat D v (4 * nL + pR) := by
            rw [← hv_split]; exact ((hOrbR pR hpR).1 hop _).mpr ⟨_, hR_in, rfl⟩
          exact ⟨hf_const (4 * nL + pR) (by omega) _ hA_D,
                 hf_const (4 * nL + pR) (by omega) _ hR_D⟩
        · simp
      · intro pR hpR hfix
        rw [hfR_eval pR hpR]
        have hop : cpucIsOpenOrbit crsR vR pR = true :=
          (h_open_iff crsR vR pR).2.mpr ⟨pR, ((hR_v vR hvR_len).1 pR hpR).2.2.2.2.1, hfix⟩
        simp [hop]

    let a := leeHomGrading crsL vL
    let b := leeHomGrading crsR vR
    let iL := idxOfL (vL, fL)
    let iR := idxOfR (vR, fR)
    let cycs := khCyclesOfMatchings (cpucSubMatching crsL vL) (cpucSubMatching crsR vR)
    let Pbit (k : ℕ) : Bool :=
      f.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false
    let bits := cupkBitsOfPred cycs.length Pbit

    obtain ⟨hiL_lt, hobjL_inv⟩ := hL_idx vL fL hSubL
    obtain ⟨hiR_lt, hobjR_inv⟩ := hR_idx vR fR hSubR
    have hgetL := (hL_obj a iL hiL_lt).2.2.2
    have hgetR := (hR_obj b iR hiR_lt).2.2.2
    rw [hobjL_inv] at hgetL
    rw [hobjR_inv] at hgetR

    have hb_eq : b = h - a := by
      dsimp only at hg_hom
      rw [← hv_split, hHomAdd] at hg_hom
      change a + b = h at hg_hom
      omega

    have hbits_lt : bits < (1 <<< cycs.length) := by
      rw [h_shl_eq]; exact (h_bitsOfPred_spec cycs.length Pbit).1

    have hq_match :
        cpucSubQ crsL vL fL + cpucSubQ crsR vR fR +
          2 * (khPopcount bits : ℤ) - (cycs.length : ℤ) = q := by
      have hqd := hQuantDecomp vL fL vR fR f hvL_len hvR_len (hv_split.symm ▸ hg_val)
        (fun p hp => by
          have hp_lt := (hL_v vL hvL_len).2.2.2.2.1 p (List.mem_of_mem_filter hp)
          have hcl : cpucIsOpenOrbit crsL vL p = false := by
            unfold cpucIntCircleReps at hp
            rw [List.mem_filter] at hp
            unfold cpucIsOpenOrbit; rw [hp.2]; rfl
          rw [hfL_eval p hp_lt, hcl]; simp)
        (fun pR hpR => by
          have hpR_lt := (hR_v vR hvR_len).2.2.2.2.1 pR (List.mem_of_mem_filter hpR)
          have hcl : cpucIsOpenOrbit crsR vR pR = false := by
            unfold cpucIntCircleReps at hpR
            rw [List.mem_filter] at hpR
            unfold cpucIsOpenOrbit; rw [hpR.2]; rfl
          rw [hfR_eval pR hpR_lt, hcl]; simp)
      rw [hv_split, hg_quant] at hqd
      have h_cyc_map :
          ((List.range cycs.length).map (fun k =>
            if khTestBit bits k then (1 : ℤ) else -1)) =
          ((List.range cycs.length).map (fun k =>
            if f.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false
            then (1 : ℤ) else -1)) := by
        refine List.map_congr_left (fun k hk => ?_)
        rw [(h_bitsOfPred_spec cycs.length Pbit).2 k (List.mem_range.mp hk)]
      have hp_sum := h_popcnt_sum cycs.length bits hbits_lt
      rw [h_cyc_map] at hp_sum
      dsimp only [cycs] at hp_sum hqd ⊢
      omega

    have hsplit_mem : (a, iL, b, iR, bits) ∈ cpucPairGenList UL UR q h := by
      rw [hPairGen_iff]
      dsimp only
      rw [hgetL, hgetR]
      exact ⟨hb_eq, hiL_lt, hiR_lt, hbits_lt, hq_match⟩

    have hglue_inv :
        cupkGlueGen crsL crsR objOfL objOfR (a, iL, b, iR, bits) = (v, f) := by
      have hpw := hGluePointwise a iL b iR bits
      rw [hobjL_inv, hobjR_inv] at hpw
      obtain ⟨hg1, hg2_len, h_ptL, h_ptR, _⟩ := hpw hSubL hSubR
      let g' := cupkGlueGen crsL crsR objOfL objOfR (a, iL, b, iR, bits)
      have hML : IsBipartiteMatching B colL (cpucSubMatching crsL vL) := hSubMatchL vL hvL_len
      have hMR : IsBipartiteMatching B colL (cpucSubMatching crsR vR) := hSubMatchR vR hvR_len
      obtain ⟨hCycK, hCycA, _⟩ := hMatchSpec.2.1 _ _ hML hMR
      apply Prod.ext
      · exact hg1.trans hv_split
      · apply List.ext_getElem (hg2_len.trans hf_len.symm)
        intro z hz₁ hz₂
        have hz_lt : z < 4 * n := by omega
        have hgd' : g'.2[z]'hz₁ = g'.2.getD z false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz₁, Option.getD_some]
        have hgdf : f[z]'hz₂ = f.getD z false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz₂, Option.getD_some]
        rw [hgd', hgdf]
        by_cases hz_nL : z < 4 * nL
        · rw [h_ptL z hz_nL]
          cases hop : cpucIsOpenOrbit crsL vL z
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hfL_eval z hz_nL, hop]; simp
          · simp only [↓reduceIte]
            obtain ⟨a₀, ha₀_in⟩ := (hL_v vL hvL_len).2.2.2.2.2.2.2.2.2 z hz_nL hop
            let k := khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL z)
            have hk_lt : k < cycs.length := (hCycA _ a₀).1
            rw [(h_bitsOfPred_spec cycs.length Pbit).2 k hk_lt]
            dsimp only [Pbit]
            let ak := (cycs.getD k []).headD 0
            obtain ⟨hlen1, _, hsubB⟩ := hCycK k hk_lt
            have hak_cyc : ak ∈ cycs.getD k [] := by
              dsimp only [ak]
              cases hck : cycs.getD k [] with
              | nil => rw [hck] at hlen1; simp at hlen1
              | cons _ _ => exact List.mem_cons_self
            have hak_B : ak ∈ B := hsubB ak hak_cyc
            have hpLak_in : cpucSubPortOfArc crsL ak ∈ circleOfFlat D v z := by
              rw [← hv_split]
              exact ((hOrbL z hz_nL).2 hop _ a₀ ha₀_in _).mpr
                ⟨ak, hak_cyc,
                 Or.inl (((hL_v vL hvL_len).1 _ (hL_port ak hak_B).1).2.2.2.2.1)⟩
            exact hf_const z hz_lt _ hpLak_in
        · let pR₀ := z - 4 * nL
          have hz_eq : z = 4 * nL + pR₀ := by omega
          have hpR₀_lt : pR₀ < 4 * nR := by omega
          rw [hz_eq, h_ptR pR₀ hpR₀_lt]
          cases hop : cpucIsOpenOrbit crsR vR pR₀
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hfR_eval pR₀ hpR₀_lt, hop]; simp
          · simp only [↓reduceIte]
            obtain ⟨a₀R, ha₀_in⟩ := (hR_v vR hvR_len).2.2.2.2.2.2.2.2.2 pR₀ hpR₀_lt hop
            have a₀ : cpucOrbitBdryArc crsR vR pR₀ ∈ B := hFrontEq ▸ a₀R
            let k := khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR pR₀)
            have hk_lt : k < cycs.length := (hCycA _ a₀).1
            rw [(h_bitsOfPred_spec cycs.length Pbit).2 k hk_lt]
            dsimp only [Pbit]
            let ak := (cycs.getD k []).headD 0
            obtain ⟨hlen1, _, hsubB⟩ := hCycK k hk_lt
            have hak_cyc : ak ∈ cycs.getD k [] := by
              dsimp only [ak]
              cases hck : cycs.getD k [] with
              | nil => rw [hck] at hlen1; simp at hlen1
              | cons _ _ => exact List.mem_cons_self
            have hak_B : ak ∈ B := hsubB ak hak_cyc
            have hpLak_in : cpucSubPortOfArc crsL ak ∈ circleOfFlat D v (4 * nL + pR₀) := by
              rw [← hv_split]
              exact ((hOrbR pR₀ hpR₀_lt).2 hop _ a₀ ha₀_in _).mpr
                ⟨ak, hak_cyc,
                 Or.inl (((hL_v vL hvL_len).1 _ (hL_port ak hak_B).1).2.2.2.2.1)⟩
            exact hf_const (4 * nL + pR₀) (by omega) _ hpLak_in

    exact ⟨hsplit_mem, hglue_inv⟩

