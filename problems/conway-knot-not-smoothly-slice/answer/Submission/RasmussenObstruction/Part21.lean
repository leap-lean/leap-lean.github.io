import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem perm_and_r1_r2_template_movies : (∀ L₁ L₂ : CheckerboardLink,
      CheckerboardZeroStep L₁ L₂ → CheckerboardZeroStep L₂ L₁) ∧
    (∀ L₁ L₂ : CheckerboardLink,
      IsValidCheckerboardLink L₁ →
      IsValidCheckerboardLink L₂ →
      NonR3TemplateStep L₁ L₂ →
      CheckerboardZeroMovie L₁ L₂) :=
by
  have h_link_ext : ∀ A B : CheckerboardLink,
      A.crossings = B.crossings →
      A.numFree = B.numFree →
      A.cornerColor = B.cornerColor →
      A.freeRightColor = B.freeRightColor →
      A.numSecondComps = B.numSecondComps →
      A.portSurfComp = B.portSurfComp →
      A.freeSurfComp = B.freeSurfComp →
      A = B := by
    intro A B
    cases A; cases B
    dsimp only
    rintro rfl rfl rfl rfl rfl rfl rfl
    rfl

  have h_getD_append_left : ∀ {α : Type} (xs ys : List α) (k : ℕ) (d : α),
      k < xs.length → (xs ++ ys).getD k d = xs.getD k d := by
    intro α xs ys k d hk
    have hk' : k < (xs ++ ys).length := by simp; omega
    rw [List.getD_eq_getElem _ d hk', List.getD_eq_getElem _ d hk, List.getElem_append_left hk]

  have h_getD_append_right : ∀ {α : Type} (xs ys : List α) (k : ℕ) (d : α),
      xs.length ≤ k → (xs ++ ys).getD k d = ys.getD (k - xs.length) d := by
    intro α xs ys
    induction xs with
    | nil => intro k d _; simp
    | cons x tl ih =>
        intro k d hk
        cases k with
        | zero => simp at hk
        | succ k' =>
            have hk' : tl.length ≤ k' := by simpa using hk
            have h1 : ((x :: tl) ++ ys).getD (k' + 1) d = (tl ++ ys).getD k' d := rfl
            have h2 : (k' + 1) - (x :: tl).length = k' - tl.length := by simp
            rw [h1, h2]
            exact ih k' d hk'

  have h_arcs_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
    intro D
    induction D with
    | nil => rfl
    | cons c cs ih =>
        simp only [diagramAllArcsFlat, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢
        omega

  have h_arcs_append : ∀ D₁ D₂ : PlanarDiagram,
      diagramAllArcsFlat (D₁ ++ D₂) = diagramAllArcsFlat D₁ ++ diagramAllArcsFlat D₂ := by
    intro D₁ D₂
    simp [diagramAllArcsFlat, List.flatMap_append]

  have h_arcs_ports : ∀ (D : PlanarDiagram) (r : ℕ) (hr : r < D.length),
      let c := D[r]'hr
      (diagramAllArcsFlat D).getD (4 * r + 0) 0 = c.1 ∧
      (diagramAllArcsFlat D).getD (4 * r + 1) 0 = c.2.1 ∧
      (diagramAllArcsFlat D).getD (4 * r + 2) 0 = c.2.2.1 ∧
      (diagramAllArcsFlat D).getD (4 * r + 3) 0 = c.2.2.2.1 := by
    intro D
    induction D with
    | nil => intro r hr; simp at hr
    | cons hd tl ih =>
        intro r hr
        cases r with
        | zero => exact ⟨rfl, rfl, rfl, rfl⟩
        | succ r' =>
            have hr' : r' < tl.length := by simpa using hr
            have h_shift : ∀ (xs : List ℕ) (k : ℕ),
                (hd.1 :: hd.2.1 :: hd.2.2.1 :: hd.2.2.2.1 :: xs).getD (k + 4) 0 =
                  xs.getD k 0 := fun _ _ => rfl
            have h0 : 4 * (r' + 1) + 0 = (4 * r' + 0) + 4 := by omega
            have h1 : 4 * (r' + 1) + 1 = (4 * r' + 1) + 4 := by omega
            have h2 : 4 * (r' + 1) + 2 = (4 * r' + 2) + 4 := by omega
            have h3 : 4 * (r' + 1) + 3 = (4 * r' + 3) + 4 := by omega
            simp only [diagramAllArcsFlat, List.flatMap_cons, List.cons_append, List.nil_append,
              List.getElem_cons_succ]
            rw [h0, h1, h2, h3, h_shift, h_shift, h_shift, h_shift]
            exact ih r' hr'

  have h_insert_perm : ∀ (x : ℕ) (xs : List ℕ), (insertSortedNat x xs).Perm (x :: xs) := by
    intro x xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
        simp only [insertSortedNat]
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap x y ys)

  have h_sort_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
    intro xs
    induction xs with
    | nil => exact List.Perm.refl _
    | cons x xs ih => exact (h_insert_perm x (sortNatList xs)).trans (ih.cons x)

  have h_insert_pw : ∀ (x : ℕ) (xs : List ℕ),
      List.Pairwise (· ≤ ·) xs → List.Pairwise (· ≤ ·) (insertSortedNat x xs) := by
    intro x xs
    induction xs with
    | nil => intro _; simp [insertSortedNat]
    | cons y ys ih =>
        intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨hy_all, hys_pw⟩
        simp only [insertSortedNat]
        split_ifs with hle
        · have hxy : x ≤ y := Nat.ble_eq.mp hle
          rw [List.pairwise_cons]
          refine ⟨?_, List.pairwise_cons.mpr ⟨hy_all, hys_pw⟩⟩
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hxy
          · exact le_trans hxy (hy_all z hz)
        · have hyx : y ≤ x := by rw [Nat.ble_eq] at hle; omega
          rw [List.pairwise_cons]
          refine ⟨?_, ih hys_pw⟩
          intro z hz
          have hz' := (h_insert_perm x ys).subset hz
          simp only [List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · exact hyx
          · exact hy_all z hz'

  have h_sort_pw : ∀ xs : List ℕ, List.Pairwise (· ≤ ·) (sortNatList xs) := by
    intro xs
    induction xs with
    | nil => simp [sortNatList]
    | cons x xs ih => exact h_insert_pw x (sortNatList xs) ih

  let wfTarget : ℕ → List ℕ := fun m => (List.range m).flatMap (fun k => [k + 1, k + 1])

  have h_target_mem : ∀ (m a : ℕ), a ∈ wfTarget m ↔ 1 ≤ a ∧ a ≤ m := by
    intro m a
    simp only [wfTarget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, or_self]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨a - 1, by omega, by omega⟩

  have h_target_pw : ∀ m : ℕ, List.Pairwise (· ≤ ·) (wfTarget m) := by
    intro m
    induction m with
    | zero => simp [wfTarget]
    | succ m ih =>
        dsimp only [wfTarget]
        rw [List.range_succ, List.flatMap_append, List.pairwise_append]
        refine ⟨ih, by simp, ?_⟩
        intro a ha b hb
        have ha' := (h_target_mem m a).mp ha
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false, or_self] at hb
        omega

  have h_target_count : ∀ (m a : ℕ),
      (wfTarget m).count a = if 1 ≤ a ∧ a ≤ m then 2 else 0 := by
    intro m a
    induction m with
    | zero =>
        simp only [wfTarget, List.range_zero, List.flatMap_nil, List.count_nil]
        split_ifs <;> omega
    | succ m ih =>
        dsimp only [wfTarget] at ih ⊢
        rw [List.range_succ, List.flatMap_append, List.count_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons,
          List.count_nil, beq_iff_eq]
        split_ifs <;> omega

  have h_wf_iff : ∀ D : PlanarDiagram,
      IsWellFormedDiagram D ↔
        1 ≤ D.length ∧ (diagramAllArcsFlat D).Perm (wfTarget (2 * D.length)) := by
    intro D
    unfold IsWellFormedDiagram isWellFormedDiagramBool
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
    constructor
    · rintro ⟨hn, heq⟩
      refine ⟨hn, (h_sort_perm _).symm.trans ?_⟩
      rw [heq]
    · rintro ⟨hn, hperm⟩
      exact ⟨hn, List.Perm.eq_of_pairwise
        (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
        (h_sort_pw _) (h_target_pw _) ((h_sort_perm _).trans hperm)⟩

  have h_filter_count : ∀ (xs : List ℕ) (a : ℕ),
      ((List.range xs.length).filter (fun i => xs.getD i 0 == a)).length = xs.count a := by
    intro xs a
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
        have h_comp : ((fun i => (x :: xs).getD i 0 == a) ∘ (· + 1)) =
            (fun i => xs.getD i 0 == a) := rfl
        have h_hd : (x :: xs).getD 0 0 = x := rfl
        rw [h_comp, h_hd]
        by_cases hxa : x = a
        · subst hxa
          have hb : (x == x) = true := by simp
          simp only [hb, ↓reduceIte, List.length_cons, List.length_map, List.count_cons]
          rw [ih]
        · have hb : (x == a) = false := beq_false_of_ne hxa
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_map, List.count_cons]
          rw [ih]
          simp

  have h_sigma_core : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      ∀ p < 4 * D.length,
        sigmaArcFlat D p < 4 * D.length ∧
        sigmaArcFlat D p ≠ p ∧
        (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * D.length) ∧
        (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
        ∀ q < 4 * D.length, q ≠ p →
          ((diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0 ↔
            q = sigmaArcFlat D p) := by
    intro D hWF p hp
    let n := D.length
    let arcs := diagramAllArcsFlat D
    let lbl := arcs.getD p 0
    obtain ⟨_, hperm⟩ := (h_wf_iff D).mp hWF
    have hp_len : p < arcs.length := by dsimp [arcs]; rw [h_arcs_len]; exact hp
    have hlbl_in : lbl ∈ arcs := by
      dsimp [lbl]
      rw [List.getD_eq_getElem _ 0 hp_len]
      exact List.getElem_mem hp_len
    have hlbl_icc : lbl ∈ Set.Icc 1 (2 * n) :=
      (h_target_mem (2 * n) lbl).mp (hperm.subset hlbl_in)
    have hcnt2 : arcs.count lbl = 2 := by
      rw [hperm.count_eq, h_target_count]
      split_ifs with h1
      · rfl
      · exact False.elim (h1 hlbl_icc)
    let idxs := (List.range (4 * n)).filter (fun i => arcs.getD i 0 == lbl)
    have hidxs_len : idxs.length = 2 := by
      have h1 := h_filter_count arcs lbl
      have h2 : arcs.length = 4 * n := h_arcs_len D
      rw [h2] at h1
      exact h1.trans hcnt2
    have hidxs_nodup : idxs.Nodup := List.Nodup.filter _ List.nodup_range
    have hidxs_mem : ∀ i, i ∈ idxs ↔ i < 4 * n ∧ arcs.getD i 0 = lbl := by
      intro i
      simp only [idxs, List.mem_filter, List.mem_range, beq_iff_eq]
    rcases h_eq : idxs with _ | ⟨u, _ | ⟨v, _ | ⟨w0, tl⟩⟩⟩
    · rw [h_eq] at hidxs_len; simp at hidxs_len
    · rw [h_eq] at hidxs_len; simp at hidxs_len
    · rw [h_eq] at hidxs_nodup hidxs_mem
      have huv : u ≠ v := by simpa using hidxs_nodup
      have hp_uv : p = u ∨ p = v := by
        simpa using (hidxs_mem p).mpr ⟨hp, rfl⟩
      let w := if p = u then v else u
      have hw_spec : w < 4 * n ∧ w ≠ p ∧ arcs.getD w 0 = lbl ∧
          ∀ q < 4 * n, q ≠ p → (arcs.getD q 0 = lbl ↔ q = w) := by
        rcases hp_uv with rfl | rfl
        · have hv_mem : v < 4 * n ∧ arcs.getD v 0 = lbl := (hidxs_mem v).mp (by simp)
          dsimp [w]
          simp only [↓reduceIte]
          refine ⟨hv_mem.1, huv.symm, hv_mem.2, ?_⟩
          intro q hq hqp
          constructor
          · intro hql
            have hq_in : q ∈ [p, v] := (hidxs_mem q).mpr ⟨hq, hql⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
            rcases hq_in with rfl | rfl
            · exact False.elim (hqp rfl)
            · rfl
          · rintro rfl; exact hv_mem.2
        · have hu_mem : u < 4 * n ∧ arcs.getD u 0 = lbl := (hidxs_mem u).mp (by simp)
          dsimp [w]
          split_ifs with hvu
          · exact False.elim (huv hvu.symm)
          · refine ⟨hu_mem.1, huv, hu_mem.2, ?_⟩
            intro q hq hqp
            constructor
            · intro hql
              have hq_in : q ∈ [u, p] := (hidxs_mem q).mpr ⟨hq, hql⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
              rcases hq_in with rfl | rfl
              · rfl
              · exact False.elim (hqp rfl)
            · rintro rfl; exact hu_mem.2
      obtain ⟨hw_lt, hw_ne, hw_lbl, hw_uniq⟩ := hw_spec
      let pred : ℕ → Bool := fun q => (q != p) && (arcs.getD q 0 == lbl)
      have hw_pred : pred w = true := by
        simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact ⟨hw_ne, hw_lbl⟩
      have h_some : ((List.range (4 * n)).find? pred).isSome = true :=
        List.find?_isSome.mpr ⟨w, List.mem_range.mpr hw_lt, hw_pred⟩
      obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp h_some
      have hq₀_lt : q₀ < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hq₀)
      have hq₀_pr : pred q₀ = true := List.find?_some hq₀
      have hq₀_ne : q₀ ≠ p := by
        simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq₀_pr
        exact hq₀_pr.1
      have hq₀_lbl : arcs.getD q₀ 0 = lbl := by
        simp only [pred, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq₀_pr
        exact hq₀_pr.2
      have hq₀_eq : q₀ = w := (hw_uniq q₀ hq₀_lt hq₀_ne).mp hq₀_lbl
      have hsig_eq : sigmaArcFlat D p = w := by
        unfold sigmaArcFlat
        change (match (List.range (4 * n)).find? pred with | some q => q | none => p) = w
        rw [hq₀, hq₀_eq]
      rw [hsig_eq]
      exact ⟨hw_lt, hw_ne, hlbl_icc, hw_lbl, hw_uniq⟩
    · rw [h_eq] at hidxs_len; simp at hidxs_len

  have h_entry_props : ∀ (D : PlanarDiagram),
      IsWellFormedDiagram D →
      (∀ p < 4 * D.length, refPortIn D (sigmaArcFlat D p) = !refPortIn D p) →
      ∀ a ∈ Set.Icc 1 (2 * D.length),
        entryPortOfArc D a < 4 * D.length ∧
        (diagramAllArcsFlat D).getD (entryPortOfArc D a) 0 = a ∧
        refPortIn D (entryPortOfArc D a) = true := by
    intro D hWF hRefAlt a ha
    let n := D.length
    let arcs := diagramAllArcsFlat D
    obtain ⟨_, hperm⟩ := (h_wf_iff D).mp hWF
    have ha_in : a ∈ arcs := hperm.symm.subset ((h_target_mem (2 * n) a).mpr ha)
    obtain ⟨p₀, hp₀_len, hp₀_eq⟩ := List.getElem_of_mem ha_in
    have hp₀ : p₀ < 4 * n := by dsimp [arcs] at hp₀_len; rwa [h_arcs_len] at hp₀_len
    have hp₀_lbl : arcs.getD p₀ 0 = a := by
      rw [List.getD_eq_getElem _ 0 hp₀_len]
      exact hp₀_eq
    obtain ⟨hq₀_lt, _, _, hq₀_lbl, _⟩ := h_sigma_core D hWF p₀ hp₀
    let w := if refPortIn D p₀ then p₀ else sigmaArcFlat D p₀
    have hw_spec : w < 4 * n ∧ arcs.getD w 0 = a ∧ refPortIn D w = true := by
      dsimp [w]
      cases h_in : refPortIn D p₀
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hq₀_lt, hq₀_lbl.trans hp₀_lbl, ?_⟩
        rw [hRefAlt p₀ hp₀, h_in]
        rfl
      · simp only [↓reduceIte]
        exact ⟨hp₀, hp₀_lbl, h_in⟩
    let pred : ℕ → Bool := fun p => (arcs.getD p 0 == a) && refPortIn D p
    have hw_pr : pred w = true := by
      simp only [pred, Bool.and_eq_true, beq_iff_eq]
      exact ⟨hw_spec.2.1, hw_spec.2.2⟩
    have h_some : ((List.range (4 * n)).find? pred).isSome = true :=
      List.find?_isSome.mpr ⟨w, List.mem_range.mpr hw_spec.1, hw_pr⟩
    obtain ⟨pEnt, hpEnt⟩ := Option.isSome_iff_exists.mp h_some
    have hpEnt_lt : pEnt < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hpEnt)
    have hpEnt_pr : pred pEnt = true := List.find?_some hpEnt
    simp only [pred, Bool.and_eq_true, beq_iff_eq] at hpEnt_pr
    have hent_eq : entryPortOfArc D a = pEnt := by
      unfold entryPortOfArc
      change ((List.range (4 * n)).find? pred).getD 0 = pEnt
      rw [hpEnt]
      rfl
    rw [hent_eq]
    exact ⟨hpEnt_lt, hpEnt_pr.1, hpEnt_pr.2⟩

  have h_cb2_iff : ∀ (D : PlanarDiagram) (cc : List Bool),
      (∀ r < D.length, ∀ j < 4,
        cc.getD (4 * r + (j + 1) % 4) false = !cc.getD (4 * r + j) false) →
      ((∀ r < D.length, ∀ j < 4,
          cc.getD (sigmaArcFlat D (4 * r + j)) false = cc.getD (4 * r + (j + 3) % 4) false) ↔
        (∀ p < 4 * D.length, cc.getD (sigmaArcFlat D p) false = !cc.getD p false)) := by
    intro D cc hCB1
    have h_j3 : ∀ r < D.length, ∀ j < 4,
        cc.getD (4 * r + (j + 3) % 4) false = !cc.getD (4 * r + j) false := by
      intro r hr j hj
      have h1 := hCB1 r hr ((j + 3) % 4) (by omega)
      have hmod : ((j + 3) % 4 + 1) % 4 = j := by omega
      rw [hmod] at h1
      rw [h1, Bool.not_not]
    constructor
    · intro hCB2 p hp
      have hr : p / 4 < D.length := by omega
      have hj : p % 4 < 4 := by omega
      have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
      have h := hCB2 (p / 4) hr (p % 4) hj
      rw [h_j3 (p / 4) hr (p % 4) hj, hp_eq] at h
      exact h
    · intro hOpp r hr j hj
      rw [h_j3 r hr j hj]
      exact hOpp (4 * r + j) (by omega)

  have h_swapListAdj_len : ∀ {α : Type} (xs : List α) (i : ℕ),
      (swapListAdj xs i).length = xs.length := by
    intro α xs i
    unfold swapListAdj
    split_ifs <;> simp

  have h_swapListAdj_get : ∀ {α : Type} (xs : List α) (i : ℕ) (hi : i + 1 < xs.length)
      (k : ℕ) (hk : k < (swapListAdj xs i).length),
      (swapListAdj xs i)[k]'hk =
        if k = i then xs[i + 1]'hi
        else if k = i + 1 then xs[i]'(by omega)
        else xs[k]'(by rw [h_swapListAdj_len] at hk; exact hk) := by
    intro α xs i hi k hk
    have hk_xs : k < xs.length := by rw [h_swapListAdj_len] at hk; exact hk
    have h_def : swapListAdj xs i = (xs.set i (xs[i + 1]'hi)).set (i + 1) (xs[i]'(by omega)) := by
      unfold swapListAdj; split_ifs; rfl
    have h_eq : ((xs.set i (xs[i + 1]'hi)).set (i + 1) (xs[i]'(by omega)))[k]'(by simpa using hk_xs) =
        if k = i then xs[i + 1]'hi
        else if k = i + 1 then xs[i]'(by omega)
        else xs[k]'hk_xs := by
      simp only [List.getElem_set]
      by_cases hk1 : i + 1 = k
      · subst hk1; simp
      · simp only [hk1, ↓reduceIte]
        by_cases hk0 : i = k
        · subst hk0; simp
        · have hne0 : k ≠ i := fun h => hk0 h.symm
          have hne1 : k ≠ i + 1 := fun h => hk1 h.symm
          simp [hk0, hne0, hne1]
    simpa only [h_def] using h_eq

  have h_swapListAdj_invol : ∀ {α : Type} (xs : List α) (i : ℕ),
      swapListAdj (swapListAdj xs i) i = xs := by
    intro α xs i
    by_cases hi : i + 1 < xs.length
    · have hlen1 : (swapListAdj xs i).length = xs.length := h_swapListAdj_len xs i
      have hi' : i + 1 < (swapListAdj xs i).length := by omega
      apply List.ext_getElem
      · rw [h_swapListAdj_len, hlen1]
      · intro k hk1 hk2
        rw [h_swapListAdj_get (swapListAdj xs i) i hi' k hk1]
        rw [h_swapListAdj_get xs i hi (i + 1) (by omega)]
        rw [h_swapListAdj_get xs i hi i (by omega)]
        rw [h_swapListAdj_get xs i hi k (by omega)]
        by_cases hk0 : k = i
        · subst hk0; simp
        · by_cases hk1' : k = i + 1
          · subst hk1'; simp
          · simp [hk0, hk1']
    · unfold swapListAdj
      split_ifs; rfl

  have h_swapListAdj_perm : ∀ {α : Type} (xs : List α) (i : ℕ),
      (swapListAdj xs i).Perm xs := by
    intro α xs
    induction xs with
    | nil =>
        intro i
        unfold swapListAdj; split_ifs <;> exact List.Perm.refl _
    | cons a tl ih =>
        intro i
        by_cases hi : i + 1 < (a :: tl).length
        · cases i with
          | zero =>
              cases tl with
              | nil => simp at hi
              | cons b rest =>
                  have h_eq : swapListAdj (a :: b :: rest) 0 = b :: a :: rest := by
                    unfold swapListAdj; split_ifs; rfl
                  rw [h_eq]
                  exact List.Perm.swap a b rest
          | succ i' =>
              have hi' : i' + 1 < tl.length := by simpa using hi
              have h_eq : swapListAdj (a :: tl) (i' + 1) = a :: swapListAdj tl i' := by
                unfold swapListAdj
                split_ifs
                rfl
              rw [h_eq]
              exact (ih i').cons a
        · unfold swapListAdj
          split_ifs
          exact List.Perm.refl _

  have h_swapSecondComp_invol : ∀ α β : ℕ,
      swapSecondCompIdx α (swapSecondCompIdx α β) = β := by
    intro α β
    unfold swapSecondCompIdx
    by_cases h1 : β = α
    · subst h1; simp
    · by_cases h2 : β = α + 1
      · subst h2; simp
      · have hb1 : (β == α) = false := beq_false_of_ne h1
        have hb2 : (β == α + 1) = false := beq_false_of_ne h2
        simp [hb1, hb2]

  have h_swapPortBlock4_len : ∀ {α : Type} (xs : List α) (r : ℕ) (defVal : α),
      (swapPortBlock4 xs r defVal).length = xs.length := by
    intro α xs r defVal
    simp [swapPortBlock4]

  have h_swapPortBlock4_invol : ∀ {α : Type} (xs : List α) (n r : ℕ) (defVal : α),
      xs.length = 4 * n → r + 1 < n →
      swapPortBlock4 (swapPortBlock4 xs r defVal) r defVal = xs := by
    intro α xs n r defVal hlen hr
    let ys := swapPortBlock4 xs r defVal
    have hys_len : ys.length = 4 * n := by dsimp [ys]; rw [h_swapPortBlock4_len, hlen]
    have hget : ∀ (zs : List α) (hzs : zs.length = 4 * n) (p : ℕ) (hp : p < 4 * n),
        (swapPortBlock4 zs r defVal).getD p defVal =
          let q := if p / 4 = r then 4 * (r + 1) + p % 4
                   else if p / 4 = r + 1 then 4 * r + p % 4
                   else p
          zs.getD q defVal := by
      intro zs hzs p hp
      have hp_zs : p < zs.length := by omega
      have hp_sw : p < (swapPortBlock4 zs r defVal).length := by rw [h_swapPortBlock4_len]; exact hp_zs
      rw [List.getD_eq_getElem _ defVal hp_sw]
      simp only [swapPortBlock4, List.getElem_map, List.getElem_range, beq_iff_eq]
      split_ifs <;> rfl
    apply List.ext_getElem
    · rw [h_swapPortBlock4_len, hys_len, hlen]
    · intro p hp1 hp2
      have hp : p < 4 * n := by omega
      rw [← List.getD_eq_getElem _ defVal hp1, ← List.getD_eq_getElem xs defVal hp2]
      rw [hget ys hys_len p hp]
      dsimp only
      by_cases hpr : p / 4 = r
      · simp only [hpr, ↓reduceIte]
        have hq : 4 * (r + 1) + p % 4 < 4 * n := by omega
        rw [hget xs hlen _ hq]
        have hdiv : (4 * (r + 1) + p % 4) / 4 = r + 1 := by omega
        have hmod : (4 * (r + 1) + p % 4) % 4 = p % 4 := by omega
        have hne : r + 1 ≠ r := by omega
        simp only [hdiv, hmod, hne, ↓reduceIte]
        have heq : 4 * r + p % 4 = p := by omega
        rw [heq]
      · simp only [hpr, ↓reduceIte]
        by_cases hpr1 : p / 4 = r + 1
        · simp only [hpr1, ↓reduceIte]
          have hq : 4 * r + p % 4 < 4 * n := by omega
          rw [hget xs hlen _ hq]
          have hdiv : (4 * r + p % 4) / 4 = r := by omega
          have hmod : (4 * r + p % 4) % 4 = p % 4 := by omega
          simp only [hdiv, hmod, ↓reduceIte]
          have heq : 4 * (r + 1) + p % 4 = p := by omega
          rw [heq]
        · simp only [hpr1, ↓reduceIte]
          rw [hget xs hlen p hp]
          simp [hpr, hpr1]

  have h_zero_step_symm : ∀ L₁ L₂ : CheckerboardLink,
      CheckerboardZeroStep L₁ L₂ → CheckerboardZeroStep L₂ L₁ := by
    have h_elem_symm : ∀ {L₁ L₂ : CheckerboardLink} {d : ℤ},
        ElementaryMovieStep L₁ L₂ d → d = 0 → IsValidCheckerboardLink L₁ →
        ElementaryMovieStep L₂ L₁ 0 := by
      intro L₁ L₂ d hStep
      cases hStep with
      | morseBirth _ _ => intro hd; omega
      | morseDeath _ _ _ _ => intro hd; omega
      | morseSaddle _ _ _ _ _ _ _ _ _ => intro hd; omega
      | freeCurl _ cOut hf =>
          intro _ _
          exact ElementaryMovieStep.curlFree _ L₁ cOut hf rfl
      | curlFree _ _ cOut hf hRev =>
          intro _ _
          rw [hRev]
          exact ElementaryMovieStep.freeCurl L₂ cOut hf
      | r1Add _ v hn =>
          intro _ _
          exact ElementaryMovieStep.r1Rem _ L₁ v hn rfl
      | r1Rem _ _ v hn hRev =>
          intro _ _
          rw [hRev]
          exact ElementaryMovieStep.r1Add L₂ v hn
      | r2Add _ v hn hCol =>
          intro _ _
          exact ElementaryMovieStep.r2Rem _ L₁ v hn hCol rfl
      | r2Rem _ _ v hn hCol hRev =>
          intro _ _
          rw [hRev]
          exact ElementaryMovieStep.r2Add L₂ v hn hCol
      | r3Slide base _ _ a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ hm hPair =>
          intro _ _
          exact ElementaryMovieStep.r3Slide base L₂ L₁ a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ hm hPair.symm
      | swapFreeCircles _ u hu =>
          intro _ _
          have hStep' := ElementaryMovieStep.swapFreeCircles
            { L₁ with
              freeRightColor := swapListAdj L₁.freeRightColor u
              freeSurfComp := swapListAdj L₁.freeSurfComp u } u hu
          simpa only [h_swapListAdj_invol] using hStep'
      | swapSecondComps _ α hα1 hα2 =>
          intro _ _
          have hStep' := ElementaryMovieStep.swapSecondComps
            { L₁ with
              portSurfComp := L₁.portSurfComp.map (swapSecondCompIdx α)
              freeSurfComp := L₁.freeSurfComp.map (swapSecondCompIdx α) } α hα1 hα2
          have h_id : (swapSecondCompIdx α ∘ swapSecondCompIdx α) = id := by
            funext β
            exact h_swapSecondComp_invol α β
          simpa only [List.map_map, h_id, List.map_id] using hStep'
      | swapCrossings _ r hr =>
          intro _ hVal₁
          let n := L₁.crossings.length
          have hcc_len : L₁.cornerColor.length = 4 * n := hVal₁.2.1
          have hpsc_len : L₁.portSurfComp.length = 4 * n := hVal₁.2.2.2.1
          have hr' : r + 1 < (swapListAdj L₁.crossings r).length := by
            rw [h_swapListAdj_len]; exact hr
          have hStep' := ElementaryMovieStep.swapCrossings
            { L₁ with
              crossings := swapListAdj L₁.crossings r
              cornerColor := swapPortBlock4 L₁.cornerColor r false
              portSurfComp := swapPortBlock4 L₁.portSurfComp r 0 } r hr'
          simpa only [h_swapListAdj_invol,
            h_swapPortBlock4_invol L₁.cornerColor n r false hcc_len hr,
            h_swapPortBlock4_invol L₁.portSurfComp n r 0 hpsc_len hr] using hStep'
      | arcRelabel _ π hBij =>
          intro _ hVal₁
          let n := L₁.crossings.length
          let S := Set.Icc 1 (2 * n)
          let π_inv : ℕ → ℕ := fun y =>
            if hy : y ∈ S then Classical.choose (hBij.surjOn hy) else y
          have hπ_inv_spec : ∀ y ∈ S, π_inv y ∈ S ∧ π (π_inv y) = y := by
            intro y hy
            dsimp only [π_inv]
            split_ifs
            exact Classical.choose_spec (hBij.surjOn hy)
          have hπ_inv_left : ∀ x ∈ S, π_inv (π x) = x := by
            intro x hx
            have hπx : π x ∈ S := hBij.mapsTo hx
            obtain ⟨hinv_mem, hinv_eq⟩ := hπ_inv_spec (π x) hπx
            exact hBij.injOn hinv_mem hx hinv_eq
          have hBij_inv : Set.BijOn π_inv S S := by
            refine ⟨fun y hy => (hπ_inv_spec y hy).1, ?_, ?_⟩
            · intro y₁ hy₁ y₂ hy₂ heq
              rw [← (hπ_inv_spec y₁ hy₁).2, ← (hπ_inv_spec y₂ hy₂).2, heq]
            · intro x hx
              exact ⟨π x, hBij.mapsTo hx, hπ_inv_left x hx⟩
          have hlen_rel : (relabelCrossingArcs π L₁.crossings).length = n := by
            simp [relabelCrossingArcs, n]
          have hBij_inv' : Set.BijOn π_inv
              (Set.Icc 1 (2 * (relabelCrossingArcs π L₁.crossings).length))
              (Set.Icc 1 (2 * (relabelCrossingArcs π L₁.crossings).length)) := by
            simpa only [hlen_rel] using hBij_inv
          have hStep' := ElementaryMovieStep.arcRelabel
            { L₁ with crossings := relabelCrossingArcs π L₁.crossings } π_inv hBij_inv'
          have h_cancel : relabelCrossingArcs π_inv (relabelCrossingArcs π L₁.crossings) =
              L₁.crossings := by
            rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
            · have hnil : L₁.crossings = [] := List.eq_nil_of_length_eq_zero hn0
              simp [hnil, relabelCrossingArcs]
            · rcases hVal₁.1 with ⟨hn0, _⟩ | ⟨hWF, _⟩
              · omega
              · apply List.ext_getElem
                · simp [relabelCrossingArcs]
                · intro r hr1 hr2
                  simp only [relabelCrossingArcs, List.getElem_map]
                  obtain ⟨hp0, hp1, hp2, hp3⟩ := h_arcs_ports L₁.crossings r hr2
                  have hm0 : (L₁.crossings[r]'hr2).1 ∈ S := by
                    rw [← hp0]; exact (h_sigma_core L₁.crossings hWF (4 * r + 0) (by omega)).2.2.1
                  have hm1 : (L₁.crossings[r]'hr2).2.1 ∈ S := by
                    rw [← hp1]; exact (h_sigma_core L₁.crossings hWF (4 * r + 1) (by omega)).2.2.1
                  have hm2 : (L₁.crossings[r]'hr2).2.2.1 ∈ S := by
                    rw [← hp2]; exact (h_sigma_core L₁.crossings hWF (4 * r + 2) (by omega)).2.2.1
                  have hm3 : (L₁.crossings[r]'hr2).2.2.2.1 ∈ S := by
                    rw [← hp3]; exact (h_sigma_core L₁.crossings hWF (4 * r + 3) (by omega)).2.2.1
                  rw [hπ_inv_left _ hm0, hπ_inv_left _ hm1, hπ_inv_left _ hm2, hπ_inv_left _ hm3]
          simpa only [h_cancel] using hStep'
    intro L₁ L₂ ⟨hVal₁, hVal₂, hStep⟩
    exact ⟨hVal₂, hVal₁, h_elem_symm hStep rfl hVal₁⟩

  have h_valid_swapCr : ∀ (L : CheckerboardLink) (r : ℕ) (hr : r + 1 < L.crossings.length),
      IsValidCheckerboardLink L →
      IsValidCheckerboardLink
        { L with
          crossings := swapListAdj L.crossings r
          cornerColor := swapPortBlock4 L.cornerColor r false
          portSurfComp := swapPortBlock4 L.portSurfComp r 0 } := by
    intro L r hr hVal
    let n := L.crossings.length
    let L' : CheckerboardLink :=
      { L with
        crossings := swapListAdj L.crossings r
        cornerColor := swapPortBlock4 L.cornerColor r false
        portSurfComp := swapPortBlock4 L.portSurfComp r 0 }
    rcases hVal with ⟨hDisj, hcc_len, hfrc_len, hpsc_len, hfsc_len, hCB1, hCB2, hPscArc, hPscOpp,
      hPscBound, hFscBound, hSurj⟩
    rcases hDisj with ⟨hn0, _⟩ | ⟨hWF, hRefAlt⟩
    · omega
    have hL'_len : L'.crossings.length = n := h_swapListAdj_len L.crossings r
    have hWF' : IsWellFormedDiagram L'.crossings := by
      rw [h_wf_iff, hL'_len]
      obtain ⟨hn1, hperm⟩ := (h_wf_iff L.crossings).mp hWF
      exact ⟨hn1, ((h_swapListAdj_perm L.crossings r).flatMap (fun _ _ => List.Perm.refl _)).trans hperm⟩
    let β : ℕ → ℕ := fun p =>
      if p / 4 = r then 4 * (r + 1) + p % 4
      else if p / 4 = r + 1 then 4 * r + p % 4
      else p
    have hβ_lt : ∀ p < 4 * n, β p < 4 * n := by
      intro p hp; dsimp [β]; split_ifs <;> omega
    have hβ_invol : ∀ p < 4 * n, β (β p) = p := by
      intro p hp
      dsimp [β]
      by_cases h1 : p / 4 = r
      · simp only [h1, ↓reduceIte]
        have hd : (4 * (r + 1) + p % 4) / 4 = r + 1 := by omega
        have hm : (4 * (r + 1) + p % 4) % 4 = p % 4 := by omega
        have hne : r + 1 ≠ r := by omega
        simp only [hd, hm, hne, ↓reduceIte]
        omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p / 4 = r + 1
        · simp only [h2, ↓reduceIte]
          have hd : (4 * r + p % 4) / 4 = r := by omega
          have hm : (4 * r + p % 4) % 4 = p % 4 := by omega
          simp only [hd, hm, ↓reduceIte]
          omega
        · simp [h1, h2]
    have h_cr_get : ∀ (r₀ : ℕ) (hr₀ : r₀ < n),
        let r₁ := if r₀ = r then r + 1 else if r₀ = r + 1 then r else r₀
        have hr₁ : r₁ < n := by dsimp [r₁]; split_ifs <;> omega
        L'.crossings[r₀]'(by rw [hL'_len]; exact hr₀) = L.crossings[r₁]'hr₁ := by
      intro r₀ hr₀
      dsimp only [L']
      rw [h_swapListAdj_get L.crossings r hr r₀ (by rw [h_swapListAdj_len]; exact hr₀)]
      split_ifs <;> rfl
    have h_arcs_β : ∀ p < 4 * n,
        (diagramAllArcsFlat L'.crossings).getD p 0 =
          (diagramAllArcsFlat L.crossings).getD (β p) 0 := by
      intro p hp
      let r₀ := p / 4
      let j := p % 4
      have hr₀ : r₀ < n := by omega
      have hj : j < 4 := by omega
      let r₁ := if r₀ = r then r + 1 else if r₀ = r + 1 then r else r₀
      have hr₁ : r₁ < n := by dsimp [r₁]; split_ifs <;> omega
      have hp_eq : p = 4 * r₀ + j := by omega
      have hβp_eq : β p = 4 * r₁ + j := by dsimp [β, r₀, j, r₁]; split_ifs <;> omega
      have hcr := h_cr_get r₀ hr₀
      obtain ⟨a0, a1, a2, a3⟩ := h_arcs_ports L'.crossings r₀ (by rw [hL'_len]; exact hr₀)
      obtain ⟨b0, b1, b2, b3⟩ := h_arcs_ports L.crossings r₁ hr₁
      dsimp only at hcr
      rw [hcr] at a0 a1 a2 a3
      rw [hβp_eq, hp_eq]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with hj0 | hj1 | hj2 | hj3
      · rw [hj0, a0, b0]
      · rw [hj1, a1, b1]
      · rw [hj2, a2, b2]
      · rw [hj3, a3, b3]
    have h_ref_β : ∀ p < 4 * n,
        refPortIn L'.crossings p = refPortIn L.crossings (β p) := by
      intro p hp
      let r₀ := p / 4
      have hr₀ : r₀ < n := by omega
      let r₁ := if r₀ = r then r + 1 else if r₀ = r + 1 then r else r₀
      have hr₁ : r₁ < n := by dsimp [r₁]; split_ifs <;> omega
      have hdiv : (β p) / 4 = r₁ := by dsimp [β, r₀, r₁]; split_ifs <;> omega
      have hmod : (β p) % 4 = p % 4 := by dsimp [β]; split_ifs <;> omega
      have hr₀' : p / 4 < L'.crossings.length := by rw [hL'_len]; exact hr₀
      have hr₁' : (β p) / 4 < L.crossings.length := by rw [hdiv]; exact hr₁
      dsimp only [refPortIn]
      rw [hmod]
      split_ifs
      have hcr : L'.crossings[p / 4]'hr₀' = L.crossings[(β p) / 4]'hr₁' := by
        have h1 := h_cr_get r₀ hr₀
        dsimp only at h1
        convert h1 using 2
      rw [hcr]
    have h_cc_β : ∀ p < 4 * n,
        L'.cornerColor.getD p false = L.cornerColor.getD (β p) false := by
      intro p hp
      have hp_sw : p < L'.cornerColor.length := by simp [L', swapPortBlock4, hcc_len]; exact hp
      rw [List.getD_eq_getElem _ false hp_sw]
      simp only [L', swapPortBlock4, List.getElem_map, List.getElem_range, beq_iff_eq, β]
      split_ifs <;> rfl
    have h_psc_β : ∀ p < 4 * n,
        L'.portSurfComp.getD p 0 = L.portSurfComp.getD (β p) 0 := by
      intro p hp
      have hp_sw : p < L'.portSurfComp.length := by simp [L', swapPortBlock4, hpsc_len]; exact hp
      rw [List.getD_eq_getElem _ 0 hp_sw]
      simp only [L', swapPortBlock4, List.getElem_map, List.getElem_range, beq_iff_eq, β]
      split_ifs <;> rfl
    have h_sig_β : ∀ p < 4 * n,
        sigmaArcFlat L'.crossings p = β (sigmaArcFlat L.crossings (β p)) := by
      intro p hp
      have hβp : β p < 4 * n := hβ_lt p hp
      obtain ⟨hq_lt, hq_ne, _, hq_lbl, _⟩ := h_sigma_core L.crossings hWF (β p) hβp
      obtain ⟨_, _, _, _, huniq'⟩ := h_sigma_core L'.crossings hWF' p (by rw [hL'_len]; exact hp)
      let q' := β (sigmaArcFlat L.crossings (β p))
      have hq'_lt : q' < 4 * L'.crossings.length := by rw [hL'_len]; exact hβ_lt _ hq_lt
      have hq'_ne : q' ≠ p := by
        intro heq
        apply hq_ne
        calc sigmaArcFlat L.crossings (β p)
            = β q' := (hβ_invol _ hq_lt).symm
          _ = β p := by rw [heq]
      have hq'_lbl : (diagramAllArcsFlat L'.crossings).getD q' 0 =
          (diagramAllArcsFlat L'.crossings).getD p 0 := by
        rw [h_arcs_β q' (hβ_lt _ hq_lt), hβ_invol _ hq_lt, hq_lbl, h_arcs_β p hp]
      exact ((huniq' q' hq'_lt hq'_ne).mp hq'_lbl).symm
    have h_psc_mem_iff : ∀ α : ℕ, α ∈ L'.portSurfComp ↔ α ∈ L.portSurfComp := by
      intro α
      have hlen' : L'.portSurfComp.length = 4 * n := by simp [L', swapPortBlock4, hpsc_len, n]
      constructor
      · intro hmem
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hmem
        have hp4 : p < 4 * n := by omega
        have heq := h_psc_β p hp4
        rw [List.getD_eq_getElem _ 0 hp,
            List.getD_eq_getElem _ 0 (by rw [hpsc_len]; exact hβ_lt p hp4)] at heq
        rw [heq]
        exact List.getElem_mem _
      · intro hmem
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hmem
        have hq4 : q < 4 * n := by omega
        have hβq : β q < 4 * n := hβ_lt q hq4
        have heq := h_psc_β (β q) hβq
        rw [hβ_invol q hq4, List.getD_eq_getElem _ 0 (by rw [hlen']; exact hβq),
            List.getD_eq_getElem _ 0 hq] at heq
        rw [← heq]
        exact List.getElem_mem _
    have hCB1' : ∀ r₀ < L'.crossings.length, ∀ j < 4,
        L'.cornerColor.getD (4 * r₀ + (j + 1) % 4) false =
          !L'.cornerColor.getD (4 * r₀ + j) false := by
      intro r₀ hr₀ j hj
      rw [hL'_len] at hr₀
      let r₁ := if r₀ = r then r + 1 else if r₀ = r + 1 then r else r₀
      have hr₁ : r₁ < n := by dsimp [r₁]; split_ifs <;> omega
      have hβ1 : β (4 * r₀ + (j + 1) % 4) = 4 * r₁ + (j + 1) % 4 := by
        dsimp [β, r₁]
        have hd : (4 * r₀ + (j + 1) % 4) / 4 = r₀ := by omega
        have hm : (4 * r₀ + (j + 1) % 4) % 4 = (j + 1) % 4 := by omega
        rw [hd, hm]
        split_ifs <;> omega
      have hβ0 : β (4 * r₀ + j) = 4 * r₁ + j := by
        dsimp [β, r₁]
        have hd : (4 * r₀ + j) / 4 = r₀ := by omega
        have hm : (4 * r₀ + j) % 4 = j := by omega
        rw [hd, hm]
        split_ifs <;> omega
      rw [h_cc_β _ (by omega), h_cc_β _ (by omega), hβ1, hβ0]
      exact hCB1 r₁ hr₁ j hj
    have hCB2_opp := (h_cb2_iff L.crossings L.cornerColor hCB1).mp hCB2
    refine ⟨Or.inr ⟨hWF', ?_⟩,
      by simp [L', swapPortBlock4, hcc_len, hL'_len, n],
      hfrc_len,
      by simp [L', swapPortBlock4, hpsc_len, hL'_len, n],
      hfsc_len,
      hCB1',
      ?_, ?_, ?_, ?_, hFscBound, ?_⟩
    · intro p hp
      rw [hL'_len] at hp
      have hβp : β p < 4 * n := hβ_lt p hp
      obtain ⟨hq_lt, _, _, _, _⟩ := h_sigma_core L.crossings hWF (β p) hβp
      rw [h_sig_β p hp, h_ref_β _ (hβ_lt _ hq_lt), hβ_invol _ hq_lt, h_ref_β p hp]
      exact hRefAlt (β p) hβp
    · rw [h_cb2_iff L'.crossings L'.cornerColor hCB1']
      intro p hp
      rw [hL'_len] at hp
      have hβp : β p < 4 * n := hβ_lt p hp
      obtain ⟨hq_lt, _, _, _, _⟩ := h_sigma_core L.crossings hWF (β p) hβp
      rw [h_sig_β p hp, h_cc_β _ (hβ_lt _ hq_lt), hβ_invol _ hq_lt, h_cc_β p hp]
      exact hCB2_opp (β p) hβp
    · intro p hp
      rw [hL'_len] at hp
      have hβp : β p < 4 * n := hβ_lt p hp
      obtain ⟨hq_lt, _, _, _, _⟩ := h_sigma_core L.crossings hWF (β p) hβp
      rw [h_sig_β p hp, h_psc_β _ (hβ_lt _ hq_lt), hβ_invol _ hq_lt, h_psc_β p hp]
      exact hPscArc (β p) hβp
    · intro r₀ hr₀ j hj
      rw [hL'_len] at hr₀
      let r₁ := if r₀ = r then r + 1 else if r₀ = r + 1 then r else r₀
      have hr₁ : r₁ < n := by dsimp [r₁]; split_ifs <;> omega
      have hβ2 : β (4 * r₀ + (j + 2) % 4) = 4 * r₁ + (j + 2) % 4 := by
        dsimp [β, r₁]
        have hd : (4 * r₀ + (j + 2) % 4) / 4 = r₀ := by omega
        have hm : (4 * r₀ + (j + 2) % 4) % 4 = (j + 2) % 4 := by omega
        rw [hd, hm]
        split_ifs <;> omega
      have hβ0 : β (4 * r₀ + j) = 4 * r₁ + j := by
        dsimp [β, r₁]
        have hd : (4 * r₀ + j) / 4 = r₀ := by omega
        have hm : (4 * r₀ + j) % 4 = j := by omega
        rw [hd, hm]
        split_ifs <;> omega
      rw [h_psc_β _ (by omega), h_psc_β _ (by omega), hβ2, hβ0]
      exact hPscOpp r₁ hr₁ j hj
    · intro α hα
      exact hPscBound α ((h_psc_mem_iff α).mp hα)
    · intro α hα
      have hm := hSurj α hα
      simp only [List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl ((h_psc_mem_iff α).mpr hm)
      · exact Or.inr hm

  have h_valid_arcRelabel : ∀ (L : CheckerboardLink) (π_arc : ℕ → ℕ),
      IsValidCheckerboardLink L →
      Set.BijOn π_arc (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) →
      IsValidCheckerboardLink { L with crossings := relabelCrossingArcs π_arc L.crossings } := by
    intro L π_arc hVal hBij
    let n := L.crossings.length
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hnil : L.crossings = [] := List.eq_nil_of_length_eq_zero hn0
      have h_eq : { L with crossings := relabelCrossingArcs π_arc L.crossings } = L := by
        refine h_link_ext _ _ ?_ rfl rfl rfl rfl rfl rfl
        simp [hnil, relabelCrossingArcs]
      rw [h_eq]
      exact hVal
    · rcases hVal with ⟨hDisj, hcc_len, hfrc_len, hpsc_len, hfsc_len, hCB1, hCB2, hPscArc, hPscOpp,
        hPscBound, hFscBound, hSurj⟩
      rcases hDisj with ⟨hn0, _⟩ | ⟨hWF, hRefAlt⟩
      · omega
      let D := L.crossings
      let D' := relabelCrossingArcs π_arc D
      have hD'_len : D'.length = n := by simp [D', relabelCrossingArcs, D, n]
      have h_arcs_map : ∀ M : PlanarDiagram,
          diagramAllArcsFlat (relabelCrossingArcs π_arc M) =
            (diagramAllArcsFlat M).map π_arc := by
        intro M
        induction M with
        | nil => rfl
        | cons c cs ih =>
            simp only [relabelCrossingArcs, List.map_cons, diagramAllArcsFlat, List.flatMap_cons,
              List.cons_append, List.nil_append] at ih ⊢
            rw [ih]
      have h_ref_eq : ∀ p : ℕ, refPortIn D' p = refPortIn D p := by
        intro p
        dsimp only [refPortIn]
        by_cases hr : p / 4 < n
        · have hr1 : p / 4 < D'.length := by rw [hD'_len]; exact hr
          have hr2 : p / 4 < D.length := hr
          split_ifs
          simp [D', relabelCrossingArcs, crossingIsPos]
        · have hr1 : ¬ (p / 4 < D'.length) := by rw [hD'_len]; exact hr
          have hr2 : ¬ (p / 4 < D.length) := hr
          split_ifs
          rfl
      have h_map_count_eq : ∀ (xs : List ℕ) (x₀ a : ℕ),
          (∀ x ∈ xs, (π_arc x = a ↔ x = x₀)) →
          (xs.map π_arc).count a = xs.count x₀ := by
        intro xs x₀ a hiff
        induction xs with
        | nil => rfl
        | cons x tl ih =>
            have htl : ∀ y ∈ tl, (π_arc y = a ↔ y = x₀) :=
              fun y hy => hiff y (List.mem_cons_of_mem x hy)
            have hx := hiff x List.mem_cons_self
            by_cases hxx : x = x₀
            · subst hxx
              have hpa : π_arc x = a := hx.mpr rfl
              simp [hpa, ih htl]
            · have hpa : π_arc x ≠ a := fun h => hxx (hx.mp h)
              simp [hpa, hxx, ih htl]
      have hWF' : IsWellFormedDiagram D' := by
        rw [h_wf_iff, hD'_len]
        obtain ⟨hn1, hperm⟩ := (h_wf_iff D).mp hWF
        refine ⟨hn1, List.perm_iff_count.mpr ?_⟩
        intro a
        rw [h_arcs_map D, h_target_count]
        let S := Set.Icc 1 (2 * n)
        have h_sub_S : ∀ x ∈ diagramAllArcsFlat D, x ∈ S :=
          fun x hx => (h_target_mem (2 * n) x).mp (hperm.subset hx)
        split_ifs with haS
        · obtain ⟨x₀, hx₀S, hx₀_eq⟩ := hBij.surjOn haS
          rw [h_map_count_eq (diagramAllArcsFlat D) x₀ a]
          · rw [hperm.count_eq, h_target_count]
            split_ifs with hx₀'
            · rfl
            · exact False.elim (hx₀' hx₀S)
          · intro x hx
            have hxS : x ∈ S := h_sub_S x hx
            constructor
            · intro hpx
              exact hBij.injOn hxS hx₀S (hpx.trans hx₀_eq.symm)
            · rintro rfl
              exact hx₀_eq
        · apply List.count_eq_zero.mpr
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨x, hx, rfl⟩
          exact haS (hBij.mapsTo (h_sub_S x hx))
      have h_sig_eq : ∀ p < 4 * n, sigmaArcFlat D' p = sigmaArcFlat D p := by
        intro p hp
        obtain ⟨hq_lt, hq_ne, _, hq_lbl, _⟩ := h_sigma_core D hWF p hp
        obtain ⟨_, _, _, _, huniq'⟩ := h_sigma_core D' hWF' p (by rw [hD'_len]; exact hp)
        have hlenD : (diagramAllArcsFlat D).length = 4 * n := h_arcs_len D
        have h_get_map : ∀ k < 4 * n,
            (diagramAllArcsFlat D').getD k 0 = π_arc ((diagramAllArcsFlat D).getD k 0) := by
          intro k hk
          rw [h_arcs_map D]
          have hk1 : k < ((diagramAllArcsFlat D).map π_arc).length := by simp [hlenD, hk]
          have hk2 : k < (diagramAllArcsFlat D).length := by omega
          rw [List.getD_eq_getElem _ 0 hk1, List.getD_eq_getElem _ 0 hk2, List.getElem_map]
        have hq_lbl' : (diagramAllArcsFlat D').getD (sigmaArcFlat D p) 0 =
            (diagramAllArcsFlat D').getD p 0 := by
          rw [h_get_map _ hq_lt, h_get_map p hp, hq_lbl]
        exact ((huniq' (sigmaArcFlat D p) (by rw [hD'_len]; exact hq_lt) hq_ne).mp hq_lbl').symm
      refine ⟨Or.inr ⟨hWF', ?_⟩,
        by rw [hD'_len]; exact hcc_len,
        hfrc_len,
        by rw [hD'_len]; exact hpsc_len,
        hfsc_len,
        by rw [hD'_len]; exact hCB1,
        ?_, ?_,
        by rw [hD'_len]; exact hPscOpp,
        hPscBound, hFscBound, hSurj⟩
      · intro p hp
        rw [hD'_len] at hp
        rw [h_sig_eq p hp, h_ref_eq, h_ref_eq]
        exact hRefAlt p hp
      · intro r hr j hj
        rw [hD'_len] at hr
        rw [h_sig_eq (4 * r + j) (by omega)]
        exact hCB2 r hr j hj
      · intro p hp
        rw [hD'_len] at hp
        rw [h_sig_eq p hp]
        exact hPscArc p hp

  have h_valid_swapFree : ∀ (L : CheckerboardLink) (u : ℕ) (hu : u + 1 < L.numFree),
      IsValidCheckerboardLink L →
      IsValidCheckerboardLink
        { L with
          freeRightColor := swapListAdj L.freeRightColor u
          freeSurfComp := swapListAdj L.freeSurfComp u } := by
    intro L u _ hVal
    rcases hVal with ⟨hDisj, hcc_len, hfrc_len, hpsc_len, hfsc_len, hCB1, hCB2, hPscArc, hPscOpp,
      hPscBound, hFscBound, hSurj⟩
    have hperm := h_swapListAdj_perm L.freeSurfComp u
    refine ⟨hDisj, hcc_len,
      by rw [h_swapListAdj_len, hfrc_len],
      hpsc_len,
      by rw [h_swapListAdj_len, hfsc_len],
      hCB1, hCB2, hPscArc, hPscOpp, hPscBound,
      fun α hα => hFscBound α (hperm.subset hα), ?_⟩
    intro α hα
    have hm := hSurj α hα
    simp only [List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (hperm.symm.subset hm)

  have h_perm_movie : ∀ L₁ L₂ : CheckerboardLink,
      IsValidCheckerboardLink L₁ → DiagramPermEquiv L₁ L₂ → CheckerboardZeroMovie L₁ L₂ := by
    intro L₁ L₂ hVal₁ hPerm
    let n := L₁.crossings.length
    let F := L₁.numFree
    rcases hPerm with ⟨hL₂_cr_len, hL₂_nf, hL₂_nsc, hL₁_cc_len, hL₂_cc_len, hL₁_psc_len,
      hL₂_psc_len, hL₁_frc_len, hL₂_frc_len, hL₁_fsc_len, hL₂_fsc_len,
      σ_cr, π_arc, σ_free, hBij, hL₂_cr, hL₂_cc, hL₂_psc, hL₂_frc, hL₂_fsc⟩

    let permCr : CheckerboardLink → Equiv.Perm (Fin n) → CheckerboardLink := fun M σ =>
      { M with
        crossings := List.ofFn (fun r : Fin n => M.crossings.getD (σ r).val (0, 0, 0, 0, true))
        cornerColor := List.ofFn (fun p : Fin (4 * n) =>
          M.cornerColor.getD (4 * (σ ⟨p.val / 4, by omega⟩).val + p.val % 4) false)
        portSurfComp := List.ofFn (fun p : Fin (4 * n) =>
          M.portSurfComp.getD (4 * (σ ⟨p.val / 4, by omega⟩).val + p.val % 4) 0) }

    have h_permCr_one : ∀ M : CheckerboardLink,
        M.crossings.length = n → M.cornerColor.length = 4 * n → M.portSurfComp.length = 4 * n →
        permCr M 1 = M := by
      intro M hcr hcc hpsc
      refine h_link_ext _ _ ?_ rfl ?_ rfl rfl ?_ rfl
      · apply List.ext_getElem (by simp [permCr, hcr])
        intro r _ hr2
        simp only [permCr, List.getElem_ofFn, Equiv.Perm.one_apply]
        exact List.getD_eq_getElem _ _ hr2
      · apply List.ext_getElem (by simp [permCr, hcc])
        intro p _ hp2
        simp only [permCr, List.getElem_ofFn, Equiv.Perm.one_apply]
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        rw [hp_eq]
        exact List.getD_eq_getElem _ _ hp2
      · apply List.ext_getElem (by simp [permCr, hpsc])
        intro p _ hp2
        simp only [permCr, List.getElem_ofFn, Equiv.Perm.one_apply]
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        rw [hp_eq]
        exact List.getD_eq_getElem _ _ hp2

    have h_permCr_mul : ∀ (M : CheckerboardLink) (f g : Equiv.Perm (Fin n)),
        permCr (permCr M f) g = permCr M (f * g) := by
      intro M f g
      refine h_link_ext _ _ ?_ rfl ?_ rfl rfl ?_ rfl
      · apply List.ext_getElem (by simp [permCr])
        intro r _ _
        simp only [permCr, List.getElem_ofFn]
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp only [List.getElem_ofFn, Fin.eta, Equiv.Perm.mul_apply]
      · apply List.ext_getElem (by simp [permCr])
        intro p hp1 _
        have hp4 : p < 4 * n := by simpa [permCr] using hp1
        simp only [permCr, List.getElem_ofFn]
        let q := 4 * (g ⟨p / 4, by omega⟩).val + p % 4
        have hq : q < 4 * n := by
          have := (g ⟨p / 4, by omega⟩).isLt
          dsimp [q]; omega
        change (List.ofFn _).getD q false = _
        rw [List.getD_eq_getElem _ _ (by simp [hq])]
        simp only [List.getElem_ofFn]
        have hdiv : (⟨q / 4, by omega⟩ : Fin n) = g ⟨p / 4, by omega⟩ :=
          Fin.ext (by dsimp [q]; omega)
        have hmod : q % 4 = p % 4 := by dsimp [q]; omega
        rw [hdiv, hmod, ← Equiv.Perm.mul_apply]
      · apply List.ext_getElem (by simp [permCr])
        intro p hp1 _
        have hp4 : p < 4 * n := by simpa [permCr] using hp1
        simp only [permCr, List.getElem_ofFn]
        let q := 4 * (g ⟨p / 4, by omega⟩).val + p % 4
        have hq : q < 4 * n := by
          have := (g ⟨p / 4, by omega⟩).isLt
          dsimp [q]; omega
        change (List.ofFn _).getD q 0 = _
        rw [List.getD_eq_getElem _ _ (by simp [hq])]
        simp only [List.getElem_ofFn]
        have hdiv : (⟨q / 4, by omega⟩ : Fin n) = g ⟨p / 4, by omega⟩ :=
          Fin.ext (by dsimp [q]; omega)
        have hmod : q % 4 = p % 4 := by dsimp [q]; omega
        rw [hdiv, hmod, ← Equiv.Perm.mul_apply]

    have h_permCr_adj : ∀ (M : CheckerboardLink) (r : ℕ) (hr : r + 1 < n),
        IsValidCheckerboardLink M → M.crossings.length = n →
        let σ := Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, hr⟩
        IsValidCheckerboardLink (permCr M σ) ∧ CheckerboardZeroMovie M (permCr M σ) := by
      intro M r hr hVM hMlen σ
      have hrM : r + 1 < M.crossings.length := by omega
      have hMcc : M.cornerColor.length = 4 * n := by rw [hVM.2.1, hMlen]
      have hMpsc : M.portSurfComp.length = 4 * n := by rw [hVM.2.2.2.1, hMlen]
      have hσ_val : ∀ k : ℕ, (hk : k < n) →
          (σ ⟨k, hk⟩).val = if k = r then r + 1 else if k = r + 1 then r else k := by
        intro k hk
        dsimp [σ]
        by_cases h1 : k = r
        · subst h1; rw [Equiv.swap_apply_left]; simp
        · by_cases h2 : k = r + 1
          · subst h2; rw [Equiv.swap_apply_right]; simp
          · have hne1 : (⟨k, hk⟩ : Fin n) ≠ ⟨r, by omega⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : (⟨k, hk⟩ : Fin n) ≠ ⟨r + 1, hr⟩ := fun h => h2 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            simp [h1, h2]
      have h_eq : permCr M σ =
          { M with
            crossings := swapListAdj M.crossings r
            cornerColor := swapPortBlock4 M.cornerColor r false
            portSurfComp := swapPortBlock4 M.portSurfComp r 0 } := by
        refine h_link_ext _ _ ?_ rfl ?_ rfl rfl ?_ rfl
        · apply List.ext_getElem (by simp [permCr, h_swapListAdj_len, hMlen])
          intro k hk1 hk2
          have hk_n : k < n := by simpa [permCr] using hk1
          simp only [permCr, List.getElem_ofFn, hσ_val k hk_n]
          rw [h_swapListAdj_get _ r hrM k hk2]
          split_ifs
          · exact List.getD_eq_getElem _ _ hrM
          · exact List.getD_eq_getElem _ _ (by omega)
          · exact List.getD_eq_getElem _ _ (by omega)
        · apply List.ext_getElem (by simp [permCr, swapPortBlock4, hMcc])
          intro p hp1 _
          have hp4 : p < 4 * n := by simpa [permCr] using hp1
          simp only [permCr, List.getElem_ofFn, hσ_val (p / 4) (by omega), swapPortBlock4,
            List.getElem_map, List.getElem_range, beq_iff_eq]
          split_ifs
          · rfl
          · rfl
          · have heq : 4 * (p / 4) + p % 4 = p := by omega
            rw [heq]
        · apply List.ext_getElem (by simp [permCr, swapPortBlock4, hMpsc])
          intro p hp1 _
          have hp4 : p < 4 * n := by simpa [permCr] using hp1
          simp only [permCr, List.getElem_ofFn, hσ_val (p / 4) (by omega), swapPortBlock4,
            List.getElem_map, List.getElem_range, beq_iff_eq]
          split_ifs
          · rfl
          · rfl
          · have heq : 4 * (p / 4) + p % 4 = p := by omega
            rw [heq]
      rw [h_eq]
      have hVM' := h_valid_swapCr M r hrM hVM
      exact ⟨hVM', Relation.ReflTransGen.single ⟨hVM, hVM', ElementaryMovieStep.swapCrossings M r hrM⟩⟩

    have h_permCr_dist : ∀ (d : ℕ) (x y : Fin n),
        x.val < y.val → y.val - x.val = d →
        ∀ M : CheckerboardLink, IsValidCheckerboardLink M → M.crossings.length = n →
        IsValidCheckerboardLink (permCr M (Equiv.swap x y)) ∧
        CheckerboardZeroMovie M (permCr M (Equiv.swap x y)) := by
      intro d
      induction d with
      | zero => intro x y hlt hd; omega
      | succ d' ih =>
          cases d' with
          | zero =>
              intro x y hlt hd M hVM hMlen
              have hx1 : x.val + 1 < n := by have := y.isLt; omega
              have hy : y = ⟨x.val + 1, hx1⟩ := Fin.ext (by dsimp; omega)
              rw [hy]
              exact h_permCr_adj M x.val hx1 hVM hMlen
          | succ k =>
              intro x y hlt hd M hVM hMlen
              have hx1 : x.val + 1 < n := by have := y.isLt; omega
              let m : Fin n := ⟨x.val + 1, hx1⟩
              have hxm : x ≠ m := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              have hmy : m ≠ y := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              have hxy : x ≠ y := fun h => by have := congrArg Fin.val h; omega
              have h_conj : Equiv.swap x y =
                  Equiv.swap x m * Equiv.swap m y * Equiv.swap x m := by
                ext z
                simp only [Equiv.Perm.mul_apply]
                by_cases hzx : z = x
                · subst hzx
                  rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
                      Equiv.swap_apply_of_ne_of_ne hxy.symm hmy.symm]
                · by_cases hzm : z = m
                  · subst hzm
                    rw [Equiv.swap_apply_of_ne_of_ne hxm.symm hmy,
                        Equiv.swap_apply_right,
                        Equiv.swap_apply_of_ne_of_ne hxm hxy,
                        Equiv.swap_apply_left]
                  · by_cases hzy : z = y
                    · subst hzy
                      rw [Equiv.swap_apply_right,
                          Equiv.swap_apply_of_ne_of_ne hxy.symm hmy.symm,
                          Equiv.swap_apply_right,
                          Equiv.swap_apply_right]
                    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy,
                          Equiv.swap_apply_of_ne_of_ne hzx hzm,
                          Equiv.swap_apply_of_ne_of_ne hzm hzy,
                          Equiv.swap_apply_of_ne_of_ne hzx hzm]
              rw [h_conj, ← h_permCr_mul, ← h_permCr_mul]
              obtain ⟨hV1, hM1⟩ := h_permCr_adj M x.val m.isLt hVM hMlen
              obtain ⟨hV2, hM2⟩ := ih m y (by dsimp [m]; omega) (by dsimp [m]; omega)
                (permCr M (Equiv.swap x m)) hV1 (by simp [permCr])
              obtain ⟨hV3, hM3⟩ := h_permCr_adj _ x.val m.isLt hV2 (by simp [permCr])
              exact ⟨hV3, (hM1.trans hM2).trans hM3⟩

    have h_permCr_swap : ∀ (x y : Fin n) (M : CheckerboardLink),
        IsValidCheckerboardLink M → M.crossings.length = n →
        IsValidCheckerboardLink (permCr M (Equiv.swap x y)) ∧
        CheckerboardZeroMovie M (permCr M (Equiv.swap x y)) := by
      intro x y M hVM hMlen
      rcases lt_trichotomy x.val y.val with hlt | heq | hgt
      · exact h_permCr_dist (y.val - x.val) x y hlt rfl M hVM hMlen
      · have hxy : x = y := Fin.ext heq
        subst hxy
        have hrefl : Equiv.swap x x = (1 : Equiv.Perm (Fin n)) := Equiv.swap_self x
        rw [hrefl, h_permCr_one M hMlen
          (by rw [hVM.2.1, hMlen]) (by rw [hVM.2.2.2.1, hMlen])]
        exact ⟨hVM, Relation.ReflTransGen.refl⟩
      · rw [Equiv.swap_comm]
        exact h_permCr_dist (x.val - y.val) y x hgt rfl M hVM hMlen

    obtain ⟨hVal_a, hMov_a⟩ :
        IsValidCheckerboardLink (permCr L₁ σ_cr) ∧
        CheckerboardZeroMovie L₁ (permCr L₁ σ_cr) := by
      refine Equiv.Perm.swap_induction_on' σ_cr ?_ ?_
      · rw [h_permCr_one L₁ rfl hL₁_cc_len hL₁_psc_len]
        exact ⟨hVal₁, Relation.ReflTransGen.refl⟩
      · intro f x y _ ih
        rw [← h_permCr_mul]
        obtain ⟨hV', hMov'⟩ := h_permCr_swap x y (permCr L₁ f) ih.1 (by simp [permCr])
        exact ⟨hV', ih.2.trans hMov'⟩

    let L_a := permCr L₁ σ_cr
    have hLa_len : L_a.crossings.length = n := by simp [L_a, permCr]
    have hBij_a : Set.BijOn π_arc
        (Set.Icc 1 (2 * L_a.crossings.length))
        (Set.Icc 1 (2 * L_a.crossings.length)) := by
      simpa only [hLa_len] using hBij
    let L_b : CheckerboardLink := { L_a with crossings := relabelCrossingArcs π_arc L_a.crossings }
    have hVal_b : IsValidCheckerboardLink L_b := h_valid_arcRelabel L_a π_arc hVal_a hBij_a
    have hMov_b : CheckerboardZeroMovie L₁ L_b :=
      hMov_a.trans (Relation.ReflTransGen.single
        ⟨hVal_a, hVal_b, ElementaryMovieStep.arcRelabel L_a π_arc hBij_a⟩)

    let permFree : CheckerboardLink → Equiv.Perm (Fin F) → CheckerboardLink := fun M σ =>
      { M with
        freeRightColor := List.ofFn (fun u : Fin F => M.freeRightColor.getD (σ u).val false)
        freeSurfComp := List.ofFn (fun u : Fin F => M.freeSurfComp.getD (σ u).val 0) }

    have h_permFree_one : ∀ M : CheckerboardLink,
        M.freeRightColor.length = F → M.freeSurfComp.length = F →
        permFree M 1 = M := by
      intro M hfrc hfsc
      refine h_link_ext _ _ rfl rfl rfl ?_ rfl rfl ?_
      · apply List.ext_getElem (by simp [permFree, hfrc])
        intro u _ hu2
        simp only [permFree, List.getElem_ofFn, Equiv.Perm.one_apply]
        exact List.getD_eq_getElem _ _ hu2
      · apply List.ext_getElem (by simp [permFree, hfsc])
        intro u _ hu2
        simp only [permFree, List.getElem_ofFn, Equiv.Perm.one_apply]
        exact List.getD_eq_getElem _ _ hu2

    have h_permFree_mul : ∀ (M : CheckerboardLink) (f g : Equiv.Perm (Fin F)),
        permFree (permFree M f) g = permFree M (f * g) := by
      intro M f g
      refine h_link_ext _ _ rfl rfl rfl ?_ rfl rfl ?_
      · apply List.ext_getElem (by simp [permFree])
        intro u _ _
        simp only [permFree, List.getElem_ofFn]
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp only [List.getElem_ofFn, Fin.eta, Equiv.Perm.mul_apply]
      · apply List.ext_getElem (by simp [permFree])
        intro u _ _
        simp only [permFree, List.getElem_ofFn]
        rw [List.getD_eq_getElem _ _ (by simp)]
        simp only [List.getElem_ofFn, Fin.eta, Equiv.Perm.mul_apply]

    have h_permFree_adj : ∀ (M : CheckerboardLink) (u : ℕ) (hu : u + 1 < F),
        IsValidCheckerboardLink M → M.numFree = F →
        let σ := Equiv.swap (⟨u, by omega⟩ : Fin F) ⟨u + 1, hu⟩
        IsValidCheckerboardLink (permFree M σ) ∧ CheckerboardZeroMovie M (permFree M σ) := by
      intro M u hu hVM hMnf σ
      have huM : u + 1 < M.numFree := by omega
      have hMfrc : M.freeRightColor.length = F := by rw [hVM.2.2.1, hMnf]
      have hMfsc : M.freeSurfComp.length = F := by rw [hVM.2.2.2.2.1, hMnf]
      have hσ_val : ∀ k : ℕ, (hk : k < F) →
          (σ ⟨k, hk⟩).val = if k = u then u + 1 else if k = u + 1 then u else k := by
        intro k hk
        dsimp [σ]
        by_cases h1 : k = u
        · subst h1; rw [Equiv.swap_apply_left]; simp
        · by_cases h2 : k = u + 1
          · subst h2; rw [Equiv.swap_apply_right]; simp
          · have hne1 : (⟨k, hk⟩ : Fin F) ≠ ⟨u, by omega⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : (⟨k, hk⟩ : Fin F) ≠ ⟨u + 1, hu⟩ := fun h => h2 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            simp [h1, h2]
      have h_eq : permFree M σ =
          { M with
            freeRightColor := swapListAdj M.freeRightColor u
            freeSurfComp := swapListAdj M.freeSurfComp u } := by
        refine h_link_ext _ _ rfl rfl rfl ?_ rfl rfl ?_
        · apply List.ext_getElem (by simp [permFree, h_swapListAdj_len, hMfrc])
          intro k hk1 hk2
          have hkF : k < F := by simpa [permFree] using hk1
          simp only [permFree, List.getElem_ofFn, hσ_val k hkF]
          rw [h_swapListAdj_get _ u (by omega) k hk2]
          split_ifs
          · exact List.getD_eq_getElem _ _ (by omega)
          · exact List.getD_eq_getElem _ _ (by omega)
          · exact List.getD_eq_getElem _ _ (by omega)
        · apply List.ext_getElem (by simp [permFree, h_swapListAdj_len, hMfsc])
          intro k hk1 hk2
          have hkF : k < F := by simpa [permFree] using hk1
          simp only [permFree, List.getElem_ofFn, hσ_val k hkF]
          rw [h_swapListAdj_get _ u (by omega) k hk2]
          split_ifs
          · exact List.getD_eq_getElem _ _ (by omega)
          · exact List.getD_eq_getElem _ _ (by omega)
          · exact List.getD_eq_getElem _ _ (by omega)
      rw [h_eq]
      have hVM' := h_valid_swapFree M u huM hVM
      exact ⟨hVM', Relation.ReflTransGen.single ⟨hVM, hVM', ElementaryMovieStep.swapFreeCircles M u huM⟩⟩

    have h_permFree_dist : ∀ (d : ℕ) (x y : Fin F),
        x.val < y.val → y.val - x.val = d →
        ∀ M : CheckerboardLink, IsValidCheckerboardLink M → M.numFree = F →
        IsValidCheckerboardLink (permFree M (Equiv.swap x y)) ∧
        CheckerboardZeroMovie M (permFree M (Equiv.swap x y)) := by
      intro d
      induction d with
      | zero => intro x y hlt hd; omega
      | succ d' ih =>
          cases d' with
          | zero =>
              intro x y hlt hd M hVM hMnf
              have hx1 : x.val + 1 < F := by have := y.isLt; omega
              have hy : y = ⟨x.val + 1, hx1⟩ := Fin.ext (by dsimp; omega)
              rw [hy]
              exact h_permFree_adj M x.val hx1 hVM hMnf
          | succ k =>
              intro x y hlt hd M hVM hMnf
              have hx1 : x.val + 1 < F := by have := y.isLt; omega
              let m : Fin F := ⟨x.val + 1, hx1⟩
              have hxm : x ≠ m := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              have hmy : m ≠ y := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              have hxy : x ≠ y := fun h => by have := congrArg Fin.val h; omega
              have h_conj : Equiv.swap x y =
                  Equiv.swap x m * Equiv.swap m y * Equiv.swap x m := by
                ext z
                simp only [Equiv.Perm.mul_apply]
                by_cases hzx : z = x
                · subst hzx
                  rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
                      Equiv.swap_apply_of_ne_of_ne hxy.symm hmy.symm]
                · by_cases hzm : z = m
                  · subst hzm
                    rw [Equiv.swap_apply_of_ne_of_ne hxm.symm hmy,
                        Equiv.swap_apply_right,
                        Equiv.swap_apply_of_ne_of_ne hxm hxy,
                        Equiv.swap_apply_left]
                  · by_cases hzy : z = y
                    · subst hzy
                      rw [Equiv.swap_apply_right,
                          Equiv.swap_apply_of_ne_of_ne hxy.symm hmy.symm,
                          Equiv.swap_apply_right,
                          Equiv.swap_apply_right]
                    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy,
                          Equiv.swap_apply_of_ne_of_ne hzx hzm,
                          Equiv.swap_apply_of_ne_of_ne hzm hzy,
                          Equiv.swap_apply_of_ne_of_ne hzx hzm]
              rw [h_conj, ← h_permFree_mul, ← h_permFree_mul]
              obtain ⟨hV1, hM1⟩ := h_permFree_adj M x.val m.isLt hVM hMnf
              obtain ⟨hV2, hM2⟩ := ih m y (by dsimp [m]; omega) (by dsimp [m]; omega)
                (permFree M (Equiv.swap x m)) hV1 hMnf
              obtain ⟨hV3, hM3⟩ := h_permFree_adj _ x.val m.isLt hV2 hMnf
              exact ⟨hV3, (hM1.trans hM2).trans hM3⟩

    have h_permFree_swap : ∀ (x y : Fin F) (M : CheckerboardLink),
        IsValidCheckerboardLink M → M.numFree = F →
        IsValidCheckerboardLink (permFree M (Equiv.swap x y)) ∧
        CheckerboardZeroMovie M (permFree M (Equiv.swap x y)) := by
      intro x y M hVM hMnf
      rcases lt_trichotomy x.val y.val with hlt | heq | hgt
      · exact h_permFree_dist (y.val - x.val) x y hlt rfl M hVM hMnf
      · have hxy : x = y := Fin.ext heq
        subst hxy
        have hrefl : Equiv.swap x x = (1 : Equiv.Perm (Fin F)) := Equiv.swap_self x
        rw [hrefl, h_permFree_one M
          (by rw [hVM.2.2.1, hMnf]) (by rw [hVM.2.2.2.2.1, hMnf])]
        exact ⟨hVM, Relation.ReflTransGen.refl⟩
      · rw [Equiv.swap_comm]
        exact h_permFree_dist (x.val - y.val) y x hgt rfl M hVM hMnf

    have hLb_nf : L_b.numFree = F := rfl
    obtain ⟨_, hMov_c⟩ :
        IsValidCheckerboardLink (permFree L_b σ_free) ∧
        CheckerboardZeroMovie L_b (permFree L_b σ_free) := by
      refine Equiv.Perm.swap_induction_on' σ_free ?_ ?_
      · rw [h_permFree_one L_b hL₁_frc_len hL₁_fsc_len]
        exact ⟨hVal_b, Relation.ReflTransGen.refl⟩
      · intro f x y _ ih
        rw [← h_permFree_mul]
        obtain ⟨hV', hMov'⟩ := h_permFree_swap x y (permFree L_b f) ih.1 hLb_nf
        exact ⟨hV', ih.2.trans hMov'⟩

    have hLc_eq : permFree L_b σ_free = L₂ := by
      refine h_link_ext _ _ ?_ hL₂_nf.symm ?_ hL₂_frc.symm hL₂_nsc.symm ?_ hL₂_fsc.symm
      · dsimp only [permFree, L_b, L_a, permCr]
        rw [hL₂_cr, relabelCrossingArcs, List.map_ofFn]
        apply List.ext_getElem (by simp [n])
        intro r hr1 _
        simp only [List.getElem_ofFn, Function.comp_apply]
        rw [List.getD_eq_getElem _ _ (σ_cr ⟨r, by simpa using hr1⟩).isLt]
      · dsimp only [permFree, L_b, L_a, permCr]
        apply List.ext_getElem (by simp [hL₂_cc_len, n])
        intro p hp1 hp2
        have hp4 : p < 4 * n := by simpa using hp1
        simp only [List.getElem_ofFn]
        rw [← List.getD_eq_getElem _ false hp2]
        have h := hL₂_cc ⟨p / 4, by omega⟩ (p % 4) (by omega)
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        rw [hp_eq] at h
        exact h.symm
      · dsimp only [permFree, L_b, L_a, permCr]
        apply List.ext_getElem (by simp [hL₂_psc_len, n])
        intro p hp1 hp2
        have hp4 : p < 4 * n := by simpa using hp1
        simp only [List.getElem_ofFn]
        rw [← List.getD_eq_getElem _ 0 hp2]
        have h := hL₂_psc ⟨p / 4, by omega⟩ (p % 4) (by omega)
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        rw [hp_eq] at h
        exact h.symm

    rw [← hLc_eq]
    exact hMov_b.trans hMov_c

  have h_sigma_invol : ∀ (D : PlanarDiagram), IsWellFormedDiagram D →
      ∀ p < 4 * D.length, sigmaArcFlat D (sigmaArcFlat D p) = p := by
    intro D hWF p hp
    obtain ⟨hq_lt, hq_ne, _, hq_lbl, _⟩ := h_sigma_core D hWF p hp
    obtain ⟨_, _, _, _, hq_uniq⟩ := h_sigma_core D hWF (sigmaArcFlat D p) hq_lt
    exact ((hq_uniq p hp hq_ne.symm).mp hq_lbl.symm).symm

  have h_set_count : ∀ (xs : List ℕ) (i b a : ℕ), i < xs.length →
      (xs.set i b).count a + (if xs.getD i 0 = a then 1 else 0) =
        xs.count a + (if b = a then 1 else 0) := by
    intro xs
    induction xs with
    | nil => intro i _ _ hi; simp at hi
    | cons x tl ih =>
        intro i b a hi
        cases i with
        | zero =>
            have h0 : (x :: tl).getD 0 0 = x := rfl
            have hs : (x :: tl).set 0 b = b :: tl := rfl
            rw [h0, hs]
            simp only [List.count_cons, beq_iff_eq]
            split_ifs <;> omega
        | succ i' =>
            have hi' : i' < tl.length := by simpa using hi
            have h1 : (x :: tl).getD (i' + 1) 0 = tl.getD i' 0 := rfl
            have hs : (x :: tl).set (i' + 1) b = x :: tl.set i' b := rfl
            rw [h1, hs]
            simp only [List.count_cons, beq_iff_eq]
            have h_ih := ih i' b a hi'
            split_ifs at h_ih ⊢ <;> omega

  have h_ref_append_left : ∀ (D₁ D₂ : PlanarDiagram) (p : ℕ),
      p < 4 * D₁.length → refPortIn (D₁ ++ D₂) p = refPortIn D₁ p := by
    intro D₁ D₂ p hp
    dsimp only [refPortIn]
    have hr1 : p / 4 < D₁.length := by omega
    have hr2 : p / 4 < (D₁ ++ D₂).length := by simp; omega
    split_ifs
    rw [List.getElem_append_left hr1]

  have h_ref_append_last : ∀ (D₁ : PlanarDiagram) (c : Crossing) (j : ℕ), j < 4 →
      refPortIn (D₁ ++ [c]) (4 * D₁.length + j) =
        match j with
        | 0 => true
        | 1 => !c.2.2.2.2
        | 2 => false
        | _ => c.2.2.2.2 := by
    intro D₁ c j hj
    dsimp only [refPortIn]
    have hd : (4 * D₁.length + j) / 4 = D₁.length := by omega
    have hm : (4 * D₁.length + j) % 4 = j := by omega
    rw [hd, hm]
    have hr : D₁.length < (D₁ ++ [c]).length := by simp
    split_ifs
    have hc : (D₁ ++ [c])[D₁.length]'hr = c := by simp
    rw [hc]
    rfl

  have h_arcs_append_last : ∀ (D₁ : PlanarDiagram) (c : Crossing),
      (diagramAllArcsFlat (D₁ ++ [c])).getD (4 * D₁.length + 0) 0 = c.1 ∧
      (diagramAllArcsFlat (D₁ ++ [c])).getD (4 * D₁.length + 1) 0 = c.2.1 ∧
      (diagramAllArcsFlat (D₁ ++ [c])).getD (4 * D₁.length + 2) 0 = c.2.2.1 ∧
      (diagramAllArcsFlat (D₁ ++ [c])).getD (4 * D₁.length + 3) 0 = c.2.2.2.1 := by
    intro D₁ c
    have hr : D₁.length < (D₁ ++ [c]).length := by simp
    obtain ⟨a0, a1, a2, a3⟩ := h_arcs_ports (D₁ ++ [c]) D₁.length hr
    have hc : (D₁ ++ [c])[D₁.length]'hr = c := by simp
    rw [hc] at a0 a1 a2 a3
    exact ⟨a0, a1, a2, a3⟩

  have h_pair_props : ∀ (D' : PlanarDiagram) (cc' : List Bool) (psc' : List ℕ) (α : ℕ),
      IsWellFormedDiagram D' →
      ∀ u w : ℕ, u < 4 * D'.length → w < 4 * D'.length → u ≠ w →
        (diagramAllArcsFlat D').getD u 0 = (diagramAllArcsFlat D').getD w 0 →
        refPortIn D' w = !refPortIn D' u →
        cc'.getD w false = !cc'.getD u false →
        psc'.getD u 0 = α →
        psc'.getD w 0 = α →
        ∀ p : ℕ, (p = u ∨ p = w) →
          refPortIn D' (sigmaArcFlat D' p) = !refPortIn D' p ∧
          cc'.getD (sigmaArcFlat D' p) false = !cc'.getD p false ∧
          psc'.getD (sigmaArcFlat D' p) 0 = psc'.getD p 0 := by
    intro D' cc' psc' α hWF' u w hu hw huw hlbl href hcc hpscu hpscw p hp_uw
    have hsu : sigmaArcFlat D' u = w :=
      (((h_sigma_core D' hWF' u hu).2.2.2.2 w hw huw.symm).mp hlbl.symm).symm
    have hsw : sigmaArcFlat D' w = u :=
      (((h_sigma_core D' hWF' w hw).2.2.2.2 u hu huw).mp hlbl).symm
    rcases hp_uw with rfl | rfl
    · rw [hsu, hpscw, hpscu]
      exact ⟨href, hcc, rfl⟩
    · rw [hsw, href, Bool.not_not, hcc, Bool.not_not, hpscu, hpscw]
      exact ⟨rfl, rfl, rfl⟩

  have h_valid_freeCurl : ∀ (L : CheckerboardLink) (cOut : Bool),
      IsValidCheckerboardLink L → 1 ≤ L.numFree →
      IsValidCheckerboardLink (applyFreeCurl L cOut) := by
    intro L cOut hVal hf
    let n := L.crossings.length
    let f' := L.numFree - 1
    let α := L.freeSurfComp.getD f' 0
    let L' := applyFreeCurl L cOut
    let newCr : Crossing := (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true)
    rcases hVal with ⟨hDisj, hcc_len, hfrc_len, hpsc_len, hfsc_len, hCB1, hCB2, hPscArc, hPscOpp,
      hPscBound, hFscBound, hSurj⟩
    have hD'_len : L'.crossings.length = n + 1 := by simp [L', applyFreeCurl, n]
    have hWF' : IsWellFormedDiagram L'.crossings := by
      rw [h_wf_iff, hD'_len]
      refine ⟨by omega, List.perm_iff_count.mpr ?_⟩
      intro a
      have harcs' : diagramAllArcsFlat L'.crossings =
          diagramAllArcsFlat L.crossings ++ [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2] := by
        dsimp only [L', applyFreeCurl]
        rw [h_arcs_append]
        rfl
      rw [harcs', List.count_append, h_target_count]
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have hnil : L.crossings = [] := List.eq_nil_of_length_eq_zero hn0
        rw [hnil, hn0]
        simp only [diagramAllArcsFlat, List.flatMap_nil, List.count_nil, List.count_cons, beq_iff_eq]
        split_ifs <;> omega
      · rcases hDisj with ⟨hn0, _⟩ | ⟨hWF, _⟩
        · omega
        · obtain ⟨_, hperm⟩ := (h_wf_iff L.crossings).mp hWF
          rw [hperm.count_eq, h_target_count]
          change (if 1 ≤ a ∧ a ≤ 2 * n then 2 else 0) +
            List.count a [2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2] = _
          simp only [List.count_cons, List.count_nil, beq_iff_eq]
          split_ifs <;> omega
    obtain ⟨ha0, ha1, ha2, ha3⟩ := h_arcs_append_last L.crossings newCr
    have hCB1' : ∀ r < L'.crossings.length, ∀ j < 4,
        L'.cornerColor.getD (4 * r + (j + 1) % 4) false =
          !L'.cornerColor.getD (4 * r + j) false := by
      intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · dsimp only [L', applyFreeCurl]
        rw [h_getD_append_left _ _ _ _ (by rw [hcc_len]; omega),
            h_getD_append_left _ _ _ _ (by rw [hcc_len]; omega)]
        exact hCB1 r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        dsimp only [L', applyFreeCurl]
        rw [h_getD_append_right _ _ _ _ (by rw [hcc_len]; omega),
            h_getD_append_right _ _ _ _ (by rw [hcc_len]; omega)]
        have hs1 : 4 * n + (j + 1) % 4 - L.cornerColor.length = (j + 1) % 4 := by
          rw [hcc_len]; omega
        have hs0 : 4 * n + j - L.cornerColor.length = j := by
          rw [hcc_len]; omega
        rw [hs1, hs0]
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp
    have h_all_ports : ∀ p < 4 * L'.crossings.length,
        refPortIn L'.crossings (sigmaArcFlat L'.crossings p) = !refPortIn L'.crossings p ∧
        L'.cornerColor.getD (sigmaArcFlat L'.crossings p) false = !L'.cornerColor.getD p false ∧
        L'.portSurfComp.getD (sigmaArcFlat L'.crossings p) 0 = L'.portSurfComp.getD p 0 := by
      intro p hp
      rw [hD'_len] at hp
      by_cases hpn : p < 4 * n
      · rcases hDisj with ⟨hn0, _⟩ | ⟨hWF, hRefAlt⟩
        · omega
        · have hCB2_opp := (h_cb2_iff L.crossings L.cornerColor hCB1).mp hCB2
          obtain ⟨hq_lt, hq_ne, _, hq_lbl, _⟩ := h_sigma_core L.crossings hWF p hpn
          obtain ⟨_, _, _, _, huniq'⟩ := h_sigma_core L'.crossings hWF' p (by rw [hD'_len]; exact hp)
          have harcs_left : ∀ k < 4 * n,
              (diagramAllArcsFlat L'.crossings).getD k 0 =
                (diagramAllArcsFlat L.crossings).getD k 0 := by
            intro k hk
            dsimp only [L', applyFreeCurl]
            rw [h_arcs_append, h_getD_append_left _ _ _ _ (by rw [h_arcs_len]; exact hk)]
          have hsig_eq : sigmaArcFlat L'.crossings p = sigmaArcFlat L.crossings p := by
            apply ((huniq' (sigmaArcFlat L.crossings p) (by rw [hD'_len]; omega) hq_ne).mp _).symm
            rw [harcs_left _ hq_lt, harcs_left p hpn, hq_lbl]
          rw [hsig_eq]
          dsimp only [L', applyFreeCurl]
          rw [h_ref_append_left _ _ _ hq_lt, h_ref_append_left _ _ _ hpn,
              h_getD_append_left L.cornerColor _ _ _ (by rw [hcc_len]; exact hq_lt),
              h_getD_append_left L.cornerColor _ _ _ (by rw [hcc_len]; exact hpn),
              h_getD_append_left L.portSurfComp _ _ _ (by rw [hpsc_len]; exact hq_lt),
              h_getD_append_left L.portSurfComp _ _ _ (by rw [hpsc_len]; exact hpn)]
          exact ⟨hRefAlt p hpn, hCB2_opp p hpn, hPscArc p hpn⟩
      · have hp_cases : (p = 4 * n + 0 ∨ p = 4 * n + 1) ∨ (p = 4 * n + 2 ∨ p = 4 * n + 3) := by
          omega
        have hcc_j : ∀ j < 4, L'.cornerColor.getD (4 * n + j) false =
            [!cOut, cOut, !cOut, cOut].getD j false := by
          intro j _
          dsimp only [L', applyFreeCurl]
          rw [h_getD_append_right _ _ _ _ (by rw [hcc_len]; omega)]
          have hs : 4 * n + j - L.cornerColor.length = j := by rw [hcc_len]; omega
          rw [hs]
        have hpsc_j : ∀ j < 4, L'.portSurfComp.getD (4 * n + j) 0 = α := by
          intro j hj
          dsimp only [L', applyFreeCurl]
          rw [h_getD_append_right _ _ _ _ (by rw [hpsc_len]; omega)]
          have hs : 4 * n + j - L.portSurfComp.length = j := by rw [hpsc_len]; omega
          rw [hs]
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
        rcases hp_cases with hp01 | hp23
        · apply h_pair_props L'.crossings L'.cornerColor L'.portSurfComp α hWF'
            (4 * n + 0) (4 * n + 1) (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
          · change (diagramAllArcsFlat (L.crossings ++ [newCr])).getD (4 * L.crossings.length + 0) 0 =
              (diagramAllArcsFlat (L.crossings ++ [newCr])).getD (4 * L.crossings.length + 1) 0
            rw [ha0, ha1]
          · change refPortIn (L.crossings ++ [newCr]) (4 * L.crossings.length + 1) =
              !refPortIn (L.crossings ++ [newCr]) (4 * L.crossings.length + 0)
            rw [h_ref_append_last _ _ 1 (by omega), h_ref_append_last _ _ 0 (by omega)]
            rfl
          · rw [hcc_j 1 (by omega), hcc_j 0 (by omega)]
            simp
          · exact hpsc_j 0 (by omega)
          · exact hpsc_j 1 (by omega)
          · exact hp01
        · apply h_pair_props L'.crossings L'.cornerColor L'.portSurfComp α hWF'
            (4 * n + 2) (4 * n + 3) (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
          · change (diagramAllArcsFlat (L.crossings ++ [newCr])).getD (4 * L.crossings.length + 2) 0 =
              (diagramAllArcsFlat (L.crossings ++ [newCr])).getD (4 * L.crossings.length + 3) 0
            rw [ha2, ha3]
          · change refPortIn (L.crossings ++ [newCr]) (4 * L.crossings.length + 3) =
              !refPortIn (L.crossings ++ [newCr]) (4 * L.crossings.length + 2)
            rw [h_ref_append_last _ _ 3 (by omega), h_ref_append_last _ _ 2 (by omega)]
            rfl
          · rw [hcc_j 3 (by omega), hcc_j 2 (by omega)]
            simp
          · exact hpsc_j 2 (by omega)
          · exact hpsc_j 3 (by omega)
          · exact hp23
    have hf'_lt : f' < L.freeSurfComp.length := by rw [hfsc_len]; dsimp [f']; omega
    have hα_mem : α ∈ L.freeSurfComp := by
      dsimp [α]
      rw [List.getD_eq_getElem _ 0 hf'_lt]
      exact List.getElem_mem hf'_lt
    have hfsc_split : L.freeSurfComp = L.freeSurfComp.take f' ++ [α] := by
      apply List.ext_getElem
      · simp [hfsc_len, f']; omega
      · intro k hk1 hk2
        by_cases hkf : k < f'
        · have hkt : k < (L.freeSurfComp.take f').length := by
            rw [List.length_take]; omega
          rw [List.getElem_append_left hkt, List.getElem_take]
        · have hk_eq : k = f' := by omega
          subst hk_eq
          have hlen_t : (L.freeSurfComp.take f').length = f' := by
            rw [List.length_take]; omega
          rw [List.getElem_append_right (by omega)]
          simp only [hlen_t, Nat.sub_self, List.getElem_cons_zero]
          exact (List.getD_eq_getElem _ 0 hf'_lt).symm
    refine ⟨Or.inr ⟨hWF', fun p hp => (h_all_ports p hp).1⟩,
      by simp [applyFreeCurl, hcc_len]; omega,
      by simp [applyFreeCurl, hfrc_len],
      by simp [applyFreeCurl, hpsc_len]; omega,
      by simp [applyFreeCurl, hfsc_len],
      hCB1',
      (h_cb2_iff L'.crossings L'.cornerColor hCB1').mpr (fun p hp => (h_all_ports p hp).2.1),
      fun p hp => (h_all_ports p hp).2.2,
      ?_, ?_, ?_, ?_⟩
    · intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · dsimp only [L', applyFreeCurl]
        rw [h_getD_append_left _ _ _ _ (by rw [hpsc_len]; omega),
            h_getD_append_left _ _ _ _ (by rw [hpsc_len]; omega)]
        exact hPscOpp r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        dsimp only [L', applyFreeCurl]
        rw [h_getD_append_right _ _ _ _ (by rw [hpsc_len]; omega),
            h_getD_append_right _ _ _ _ (by rw [hpsc_len]; omega)]
        have hs2 : 4 * n + (j + 2) % 4 - L.portSurfComp.length = (j + 2) % 4 := by
          rw [hpsc_len]; omega
        have hs0 : 4 * n + j - L.portSurfComp.length = j := by
          rw [hpsc_len]; omega
        rw [hs2, hs0]
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    · intro β hβ
      dsimp only [L', applyFreeCurl] at hβ
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hβ
      rcases hβ with hβ | rfl
      · exact hPscBound β hβ
      · exact hFscBound α hα_mem
    · intro β hβ
      exact hFscBound β (List.mem_of_mem_take hβ)
    · intro β hβ
      have hm := hSurj β hβ
      rw [hfsc_split] at hm
      dsimp only [L', applyFreeCurl]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hm ⊢
      rcases hm with hm | hm | rfl
      · exact Or.inl (Or.inl hm)
      · exact Or.inr hm
      · exact Or.inl (Or.inr rfl)

  have h_valid_r1Add : ∀ (L : CheckerboardLink) (v : R1Variant),
      IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
      IsValidCheckerboardLink (applyR1Add L v) := by
    intro L v hVal hn
    let n := L.crossings.length
    let D := L.crossings
    rcases hVal with ⟨hDisj, hcc_len, hfrc_len, hpsc_len, hfsc_len, hCB1, hCB2, hPscArc, hPscOpp,
      hPscBound, hFscBound, hSurj⟩
    rcases hDisj with ⟨hn0, _⟩ | ⟨hWF, hRefAlt⟩
    · omega
    have hCB2_opp := (h_cb2_iff D L.cornerColor hCB1).mp hCB2
    have hD_len : D.length = n := rfl
    let pEnt := entryPortOfArc D (2 * n)
    obtain ⟨hpEnt_lt, hpEnt_lbl, hpEnt_in⟩ :=
      h_entry_props D hWF hRefAlt (2 * n) ⟨by omega, le_rfl⟩
    have hpEnt_lt_n : pEnt < 4 * n := hpEnt_lt
    let pExit := sigmaArcFlat D pEnt
    obtain ⟨hpExit_lt, hpExit_ne, _, hpExit_lbl_eq, hpEnt_uniq⟩ :=
      h_sigma_core D hWF pEnt hpEnt_lt
    have hpExit_lt_n : pExit < 4 * n := hpExit_lt
    have hpExit_ne' : pExit ≠ pEnt := hpExit_ne
    have hpExit_lbl : (diagramAllArcsFlat D).getD pExit 0 = 2 * n :=
      hpExit_lbl_eq.trans hpEnt_lbl
    have hpExit_in : refPortIn D pExit = false := by
      change refPortIn D (sigmaArcFlat D pEnt) = false
      rw [hRefAlt pEnt hpEnt_lt, hpEnt_in]
      rfl
    let cR := L.cornerColor.getD pEnt false
    have hcc_exit : L.cornerColor.getD pExit false = !cR := hCB2_opp pEnt hpEnt_lt
    let α := L.portSurfComp.getD pEnt 0
    have hpsc_exit : L.portSurfComp.getD pExit 0 = α := hPscArc pEnt hpEnt_lt
    have hα_mem : α ∈ L.portSurfComp := by
      dsimp [α]
      have hp_psc : pEnt < L.portSurfComp.length := by rw [hpsc_len]; exact hpEnt_lt
      rw [List.getD_eq_getElem _ 0 hp_psc]
      exact List.getElem_mem hp_psc
    let baseCr := replaceArcAtEntry D (2 * n) (2 * n + 2)
    have hbase_len : baseCr.length = n := by simp [baseCr, replaceArcAtEntry, D, n]
    let newCr : Crossing :=
      match v with
      | R1Variant.posLeft => (2 * n, 2 * n + 2, 2 * n + 1, 2 * n + 1, true)
      | R1Variant.posRight => (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)
      | R1Variant.negRight => (2 * n, 2 * n + 1, 2 * n + 1, 2 * n + 2, false)
      | R1Variant.negLeft => (2 * n + 1, 2 * n, 2 * n + 2, 2 * n + 1, false)
    let cbSuf : List Bool :=
      match v with
      | R1Variant.posLeft => [cR, !cR, cR, !cR]
      | R1Variant.posRight => [!cR, cR, !cR, cR]
      | R1Variant.negRight => [cR, !cR, cR, !cR]
      | R1Variant.negLeft => [!cR, cR, !cR, cR]
    let L' := applyR1Add L v
    have hL'_def : L' =
        { L with
          crossings := baseCr ++ [newCr]
          cornerColor := L.cornerColor ++ cbSuf
          portSurfComp := L.portSurfComp ++ [α, α, α, α] } := by
      dsimp only [L', applyR1Add, n, D, pEnt, cR, α, baseCr, newCr, cbSuf]
      cases v <;> rfl
    let D' := baseCr ++ [newCr]
    have hL'_cr : L'.crossings = D' := by rw [hL'_def]
    have hD'_len : D'.length = n + 1 := by simp [D', hbase_len]
    have h_ent_char : ∀ p < 4 * n,
        (((diagramAllArcsFlat D).getD p 0 == 2 * n && refPortIn D p) = true) ↔ p = pEnt := by
      intro p hp
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hlbl, hin⟩
        by_contra hne
        have hp_ex : p = pExit := (hpEnt_uniq p hp hne).mp (hlbl.trans hpEnt_lbl.symm)
        rw [hp_ex, hpExit_in] at hin
        exact Bool.false_ne_true hin
      · rintro rfl
        exact ⟨hpEnt_lbl, hpEnt_in⟩
    have hbase_arcs_get : ∀ p < 4 * n,
        (diagramAllArcsFlat baseCr).getD p 0 =
          if p = pEnt then 2 * n + 2 else (diagramAllArcsFlat D).getD p 0 := by
      intro p hp
      let r := p / 4
      let j := p % 4
      have hr : r < n := by omega
      have hj : j < 4 := by omega
      have hp_eq : p = 4 * r + j := by omega
      obtain ⟨a0, a1, a2, a3⟩ := h_arcs_ports baseCr r (by rw [hbase_len]; exact hr)
      obtain ⟨b0, b1, b2, b3⟩ := h_arcs_ports D r hr
      have hbase_r : baseCr[r]'(by rw [hbase_len]; exact hr) =
          let c := D[r]'hr
          let upd := fun k cur => if cur == 2 * n && refPortIn D (4 * r + k) then 2 * n + 2 else cur
          (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2) := by
        simp only [baseCr, replaceArcAtEntry, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem D _ hr]
      rw [hbase_r] at a0 a1 a2 a3
      rw [hp_eq]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with hj0 | hj1 | hj2 | hj3
      · rw [hj0, a0]; dsimp only; rw [← b0]
        by_cases he : ((diagramAllArcsFlat D).getD (4 * r + 0) 0 == 2 * n &&
            refPortIn D (4 * r + 0)) = true
        · have hp_eq' := (h_ent_char (4 * r + 0) (by omega)).mp he
          rw [he]; simp only [hp_eq', ↓reduceIte]
        · have hp_ne : 4 * r + 0 ≠ pEnt := fun h => he ((h_ent_char _ (by omega)).mpr h)
          simp only [he, Bool.false_eq_true, ↓reduceIte, hp_ne]
      · rw [hj1, a1]; dsimp only; rw [← b1]
        by_cases he : ((diagramAllArcsFlat D).getD (4 * r + 1) 0 == 2 * n &&
            refPortIn D (4 * r + 1)) = true
        · have hp_eq' := (h_ent_char (4 * r + 1) (by omega)).mp he
          rw [he]; simp only [hp_eq', ↓reduceIte]
        · have hp_ne : 4 * r + 1 ≠ pEnt := fun h => he ((h_ent_char _ (by omega)).mpr h)
          simp only [he, Bool.false_eq_true, ↓reduceIte, hp_ne]
      · rw [hj2, a2]; dsimp only; rw [← b2]
        by_cases he : ((diagramAllArcsFlat D).getD (4 * r + 2) 0 == 2 * n &&
            refPortIn D (4 * r + 2)) = true
        · have hp_eq' := (h_ent_char (4 * r + 2) (by omega)).mp he
          rw [he]; simp only [hp_eq', ↓reduceIte]
        · have hp_ne : 4 * r + 2 ≠ pEnt := fun h => he ((h_ent_char _ (by omega)).mpr h)
          simp only [he, Bool.false_eq_true, ↓reduceIte, hp_ne]
      · rw [hj3, a3]; dsimp only; rw [← b3]
        by_cases he : ((diagramAllArcsFlat D).getD (4 * r + 3) 0 == 2 * n &&
            refPortIn D (4 * r + 3)) = true
        · have hp_eq' := (h_ent_char (4 * r + 3) (by omega)).mp he
          rw [he]; simp only [hp_eq', ↓reduceIte]
        · have hp_ne : 4 * r + 3 ≠ pEnt := fun h => he ((h_ent_char _ (by omega)).mpr h)
          simp only [he, Bool.false_eq_true, ↓reduceIte, hp_ne]
    have hbase_arcs_eq : diagramAllArcsFlat baseCr =
        (diagramAllArcsFlat D).set pEnt (2 * n + 2) := by
      apply List.ext_getElem
      · rw [h_arcs_len, hbase_len, List.length_set, h_arcs_len]
      · intro p hp1 hp2
        have hp4 : p < 4 * n := by rw [h_arcs_len, hbase_len] at hp1; exact hp1
        rw [← List.getD_eq_getElem _ 0 hp1]
        rw [hbase_arcs_get p hp4, List.getElem_set]
        by_cases hpe : p = pEnt
        · subst hpe; simp
        · have hne : pEnt ≠ p := fun h => hpe h.symm
          simp only [hpe, hne, ↓reduceIte]
          exact List.getD_eq_getElem _ 0 (by rw [h_arcs_len]; exact hp4)
    have h_ref_base : ∀ p < 4 * n, refPortIn D' p = refPortIn D p := by
      intro p hp
      rw [h_ref_append_left baseCr [newCr] p (by rw [hbase_len]; exact hp)]
      dsimp only [refPortIn]
      have hr : p / 4 < n := by omega
      have hr_b : p / 4 < baseCr.length := by rw [hbase_len]; exact hr
      split_ifs
      simp only [baseCr, replaceArcAtEntry, List.getElem_map, List.getElem_range, crossingIsPos]
      rw [List.getD_eq_getElem D _ hr]
    have hWF' : IsWellFormedDiagram D' := by
      rw [h_wf_iff, hD'_len]
      obtain ⟨_, hperm⟩ := (h_wf_iff D).mp hWF
      refine ⟨by omega, List.perm_iff_count.mpr ?_⟩
      intro a
      have harcs' : diagramAllArcsFlat D' =
          (diagramAllArcsFlat D).set pEnt (2 * n + 2) ++
            [newCr.1, newCr.2.1, newCr.2.2.1, newCr.2.2.2.1] := by
        dsimp only [D']
        rw [h_arcs_append, hbase_arcs_eq]
        rfl
      rw [harcs', List.count_append, h_target_count]
      have hsc := h_set_count (diagramAllArcsFlat D) pEnt (2 * n + 2) a
        (by rw [h_arcs_len]; exact hpEnt_lt)
      rw [hpEnt_lbl, hperm.count_eq, h_target_count, hD_len] at hsc
      cases v <;>
        (dsimp only [newCr] at *;
         simp only [List.count_cons, List.count_nil, beq_iff_eq] at *;
         split_ifs at hsc ⊢ <;> omega)
    obtain ⟨ha0, ha1, ha2, ha3⟩ := h_arcs_append_last baseCr newCr
    rw [hbase_len] at ha0 ha1 ha2 ha3
    have hD'_pEnt_lbl : (diagramAllArcsFlat D').getD pEnt 0 = 2 * n + 2 := by
      dsimp only [D']
      rw [h_arcs_append, h_getD_append_left _ _ _ _ (by rw [h_arcs_len, hbase_len]; exact hpEnt_lt),
          hbase_arcs_get pEnt hpEnt_lt]
      simp
    have hD'_pExit_lbl : (diagramAllArcsFlat D').getD pExit 0 = 2 * n := by
      dsimp only [D']
      rw [h_arcs_append, h_getD_append_left _ _ _ _ (by rw [h_arcs_len, hbase_len]; exact hpExit_lt),
          hbase_arcs_get pExit hpExit_lt]
      split_ifs with h1
      · exact False.elim (hpExit_ne h1)
      · exact hpExit_lbl
    have hcc'_left : ∀ p < 4 * n, L'.cornerColor.getD p false = L.cornerColor.getD p false := by
      intro p hp
      rw [hL'_def]
      exact h_getD_append_left _ _ _ _ (by rw [hcc_len]; exact hp)
    have hcc'_right : ∀ j < 4, L'.cornerColor.getD (4 * n + j) false = cbSuf.getD j false := by
      intro j _
      rw [hL'_def, h_getD_append_right _ _ _ _ (by rw [hcc_len]; omega)]
      have hs : 4 * n + j - L.cornerColor.length = j := by rw [hcc_len]; omega
      rw [hs]
    have hpsc'_left : ∀ p < 4 * n, L'.portSurfComp.getD p 0 = L.portSurfComp.getD p 0 := by
      intro p hp
      rw [hL'_def]
      exact h_getD_append_left _ _ _ _ (by rw [hpsc_len]; exact hp)
    have hpsc'_right : ∀ j < 4, L'.portSurfComp.getD (4 * n + j) 0 = α := by
      intro j hj
      rw [hL'_def, h_getD_append_right _ _ _ _ (by rw [hpsc_len]; omega)]
      have hs : 4 * n + j - L.portSurfComp.length = j := by rw [hpsc_len]; omega
      rw [hs]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    have hCB1' : ∀ r < D'.length, ∀ j < 4,
        L'.cornerColor.getD (4 * r + (j + 1) % 4) false =
          !L'.cornerColor.getD (4 * r + j) false := by
      intro r hr j hj
      rw [hD'_len] at hr
      by_cases hrn : r < n
      · rw [hcc'_left _ (by omega), hcc'_left _ (by omega)]
        exact hCB1 r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        rw [hcc'_right _ (by omega), hcc'_right _ hj]
        cases v <;>
          (dsimp only [cbSuf];
           rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
             simp)
    have h_all_ports : ∀ p < 4 * D'.length,
        refPortIn D' (sigmaArcFlat D' p) = !refPortIn D' p ∧
        L'.cornerColor.getD (sigmaArcFlat D' p) false = !L'.cornerColor.getD p false ∧
        L'.portSurfComp.getD (sigmaArcFlat D' p) 0 = L'.portSurfComp.getD p 0 := by
      intro p hp
      rw [hD'_len] at hp
      by_cases h_old : p < 4 * n ∧ p ≠ pEnt ∧ p ≠ pExit
      · rcases h_old with ⟨hpn, hne_ent, hne_exit⟩
        obtain ⟨hq_lt, hq_ne, _, hq_lbl, _⟩ := h_sigma_core D hWF p hpn
        have hq_ne_ent : sigmaArcFlat D p ≠ pEnt := by
          intro heq
          have h1 := h_sigma_invol D hWF p hpn
          rw [heq] at h1
          exact hne_exit h1.symm
        have hq_ne_exit : sigmaArcFlat D p ≠ pExit := by
          intro heq
          have h1 := h_sigma_invol D hWF p hpn
          have h2 := h_sigma_invol D hWF pEnt hpEnt_lt
          rw [heq] at h1
          exact hne_ent (h1.symm.trans h2)
        have h_get_old : ∀ k < 4 * n, k ≠ pEnt →
            (diagramAllArcsFlat D').getD k 0 = (diagramAllArcsFlat D).getD k 0 := by
          intro k hk hkne
          dsimp only [D']
          rw [h_arcs_append, h_getD_append_left _ _ _ _ (by rw [h_arcs_len, hbase_len]; exact hk),
              hbase_arcs_get k hk]
          split_ifs with h1
          · exact False.elim (hkne h1)
          · rfl
        obtain ⟨_, _, _, _, huniq'⟩ := h_sigma_core D' hWF' p (by rw [hD'_len]; exact hp)
        have hq_lt_n : sigmaArcFlat D p < 4 * n := hq_lt
        have hsig_eq : sigmaArcFlat D' p = sigmaArcFlat D p := by
          apply ((huniq' (sigmaArcFlat D p) (by rw [hD'_len]; omega) hq_ne).mp _).symm
          rw [h_get_old _ hq_lt hq_ne_ent, h_get_old p hpn hne_ent, hq_lbl]
        rw [hsig_eq, h_ref_base _ hq_lt, h_ref_base p hpn,
            hcc'_left _ hq_lt, hcc'_left p hpn,
            hpsc'_left _ hq_lt, hpsc'_left p hpn]
        exact ⟨hRefAlt p hpn, hCB2_opp p hpn, hPscArc p hpn⟩
      · have h_six : p = pEnt ∨ p = pExit ∨
            p = 4 * n + 0 ∨ p = 4 * n + 1 ∨ p = 4 * n + 2 ∨ p = 4 * n + 3 := by omega
        have href_new : ∀ j < 4, refPortIn D' (4 * n + j) =
            match j with | 0 => true | 1 => !newCr.2.2.2.2 | 2 => false | _ => newCr.2.2.2.2 := by
          intro j hj
          have h1 := h_ref_append_last baseCr newCr j hj
          rw [hbase_len] at h1
          exact h1
        cases v with
        | posLeft =>
            have h3 : (p = pExit ∨ p = 4 * n + 0) ∨
                (p = pEnt ∨ p = 4 * n + 1) ∨
                (p = 4 * n + 2 ∨ p = 4 * n + 3) := by omega
            rcases h3 with hp1 | hp2 | hp3
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pExit (4 * n + 0)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pExit_lbl, ha0])
                (by rw [href_new 0 (by omega), h_ref_base pExit hpExit_lt, hpExit_in]; rfl)
                (by rw [hcc'_right 0 (by omega), hcc'_left pExit hpExit_lt, hcc_exit]; simp [cbSuf])
                (by rw [hpsc'_left pExit hpExit_lt, hpsc_exit])
                (hpsc'_right 0 (by omega)) p hp1
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pEnt (4 * n + 1)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pEnt_lbl, ha1])
                (by rw [href_new 1 (by omega), h_ref_base pEnt hpEnt_lt, hpEnt_in]; rfl)
                (by rw [hcc'_right 1 (by omega), hcc'_left pEnt hpEnt_lt]; rfl)
                (hpsc'_left pEnt hpEnt_lt)
                (hpsc'_right 1 (by omega)) p hp2
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' (4 * n + 2) (4 * n + 3)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [ha2, ha3])
                (by rw [href_new 3 (by omega), href_new 2 (by omega)]; rfl)
                (by rw [hcc'_right 3 (by omega), hcc'_right 2 (by omega)]; rfl)
                (hpsc'_right 2 (by omega))
                (hpsc'_right 3 (by omega)) p hp3
        | posRight =>
            have h3 : (p = 4 * n + 0 ∨ p = 4 * n + 1) ∨
                (p = pEnt ∨ p = 4 * n + 2) ∨
                (p = pExit ∨ p = 4 * n + 3) := by omega
            rcases h3 with hp1 | hp2 | hp3
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' (4 * n + 0) (4 * n + 1)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [ha0, ha1])
                (by rw [href_new 1 (by omega), href_new 0 (by omega)]; rfl)
                (by rw [hcc'_right 1 (by omega), hcc'_right 0 (by omega)]; simp [cbSuf])
                (hpsc'_right 0 (by omega))
                (hpsc'_right 1 (by omega)) p hp1
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pEnt (4 * n + 2)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pEnt_lbl, ha2])
                (by rw [href_new 2 (by omega), h_ref_base pEnt hpEnt_lt, hpEnt_in]; rfl)
                (by rw [hcc'_right 2 (by omega), hcc'_left pEnt hpEnt_lt]; rfl)
                (hpsc'_left pEnt hpEnt_lt)
                (hpsc'_right 2 (by omega)) p hp2
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pExit (4 * n + 3)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pExit_lbl, ha3])
                (by rw [href_new 3 (by omega), h_ref_base pExit hpExit_lt, hpExit_in]; rfl)
                (by rw [hcc'_right 3 (by omega), hcc'_left pExit hpExit_lt, hcc_exit]; simp [cbSuf])
                (by rw [hpsc'_left pExit hpExit_lt, hpsc_exit])
                (hpsc'_right 3 (by omega)) p hp3
        | negRight =>
            have h3 : (p = pExit ∨ p = 4 * n + 0) ∨
                (p = 4 * n + 1 ∨ p = 4 * n + 2) ∨
                (p = pEnt ∨ p = 4 * n + 3) := by omega
            rcases h3 with hp1 | hp2 | hp3
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pExit (4 * n + 0)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pExit_lbl, ha0])
                (by rw [href_new 0 (by omega), h_ref_base pExit hpExit_lt, hpExit_in]; rfl)
                (by rw [hcc'_right 0 (by omega), hcc'_left pExit hpExit_lt, hcc_exit]; simp [cbSuf])
                (by rw [hpsc'_left pExit hpExit_lt, hpsc_exit])
                (hpsc'_right 0 (by omega)) p hp1
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' (4 * n + 1) (4 * n + 2)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [ha1, ha2])
                (by rw [href_new 2 (by omega), href_new 1 (by omega)]; rfl)
                (by rw [hcc'_right 2 (by omega), hcc'_right 1 (by omega)]; simp [cbSuf])
                (hpsc'_right 1 (by omega))
                (hpsc'_right 2 (by omega)) p hp2
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pEnt (4 * n + 3)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pEnt_lbl, ha3])
                (by rw [href_new 3 (by omega), h_ref_base pEnt hpEnt_lt, hpEnt_in]; rfl)
                (by rw [hcc'_right 3 (by omega), hcc'_left pEnt hpEnt_lt]; rfl)
                (hpsc'_left pEnt hpEnt_lt)
                (hpsc'_right 3 (by omega)) p hp3
        | negLeft =>
            have h3 : (p = 4 * n + 0 ∨ p = 4 * n + 3) ∨
                (p = pExit ∨ p = 4 * n + 1) ∨
                (p = pEnt ∨ p = 4 * n + 2) := by omega
            rcases h3 with hp1 | hp2 | hp3
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' (4 * n + 0) (4 * n + 3)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [ha0, ha3])
                (by rw [href_new 3 (by omega), href_new 0 (by omega)]; rfl)
                (by rw [hcc'_right 3 (by omega), hcc'_right 0 (by omega)]; simp [cbSuf])
                (hpsc'_right 0 (by omega))
                (hpsc'_right 3 (by omega)) p hp1
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pExit (4 * n + 1)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pExit_lbl, ha1])
                (by rw [href_new 1 (by omega), h_ref_base pExit hpExit_lt, hpExit_in]; rfl)
                (by rw [hcc'_right 1 (by omega), hcc'_left pExit hpExit_lt, hcc_exit]; simp [cbSuf])
                (by rw [hpsc'_left pExit hpExit_lt, hpsc_exit])
                (hpsc'_right 1 (by omega)) p hp2
            · exact h_pair_props D' L'.cornerColor L'.portSurfComp α hWF' pEnt (4 * n + 2)
                (by rw [hD'_len]; omega) (by rw [hD'_len]; omega) (by omega)
                (by rw [hD'_pEnt_lbl, ha2])
                (by rw [href_new 2 (by omega), h_ref_base pEnt hpEnt_lt, hpEnt_in]; rfl)
                (by rw [hcc'_right 2 (by omega), hcc'_left pEnt hpEnt_lt]; rfl)
                (hpsc'_left pEnt hpEnt_lt)
                (hpsc'_right 2 (by omega)) p hp3
    have hcbSuf_len : cbSuf.length = 4 := by cases v <;> rfl
    change IsValidCheckerboardLink L'
    refine ⟨Or.inr ⟨by rwa [hL'_cr], by rw [hL'_cr]; exact fun p hp => (h_all_ports p hp).1⟩,
      by rw [hL'_def]; simp [hbase_len, hcc_len, hcbSuf_len, n]; omega,
      by rw [hL'_def]; exact hfrc_len,
      by rw [hL'_def]; simp [hbase_len, hpsc_len, n]; omega,
      by rw [hL'_def]; exact hfsc_len,
      by rw [hL'_cr]; exact hCB1',
      by rw [hL'_cr]; exact (h_cb2_iff D' L'.cornerColor hCB1').mpr (fun p hp => (h_all_ports p hp).2.1),
      by rw [hL'_cr]; exact fun p hp => (h_all_ports p hp).2.2,
      ?_, ?_,
      by rw [hL'_def]; exact hFscBound,
      ?_⟩
    · intro r hr j hj
      rw [hL'_cr, hD'_len] at hr
      by_cases hrn : r < n
      · rw [hpsc'_left _ (by omega), hpsc'_left _ (by omega)]
        exact hPscOpp r hrn j hj
      · have hr_eq : r = n := by omega
        subst hr_eq
        rw [hpsc'_right _ (by omega), hpsc'_right _ hj]
    · intro β hβ
      rw [hL'_def] at hβ
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hβ
      rcases hβ with hβ | rfl
      · exact hPscBound β hβ
      · exact hPscBound α hα_mem
    · intro β hβ
      have hm := hSurj β hβ
      rw [hL'_def]
      simp only [List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl (Or.inl hm)
      · exact Or.inr hm

  have h_neg_curl_bridge : ∀ (M₁ M₂ : CheckerboardLink) (c₀ : Bool),
      IsValidCheckerboardLink M₁ → 1 ≤ M₁.numFree →
      M₂ = { crossings := M₁.crossings ++
               [(2 * M₁.crossings.length + 1, 2 * M₁.crossings.length + 2,
                 2 * M₁.crossings.length + 2, 2 * M₁.crossings.length + 1, false)]
             numFree := M₁.numFree - 1
             cornerColor := M₁.cornerColor ++ [!c₀, c₀, !c₀, c₀]
             freeRightColor := M₁.freeRightColor.take (M₁.numFree - 1)
             numSecondComps := M₁.numSecondComps
             portSurfComp := M₁.portSurfComp ++
               [M₁.freeSurfComp.getD (M₁.numFree - 1) 0,
                M₁.freeSurfComp.getD (M₁.numFree - 1) 0,
                M₁.freeSurfComp.getD (M₁.numFree - 1) 0,
                M₁.freeSurfComp.getD (M₁.numFree - 1) 0]
             freeSurfComp := M₁.freeSurfComp.take (M₁.numFree - 1) } →
      DiagramPermEquiv
        (applyR1Add (applyFreeCurl M₁ c₀) R1Variant.negLeft)
        (applyR1Add M₂ R1Variant.posRight) := by
    intro M₁ M₂ c₀ hVM₁ hf hM₂
    let n := M₁.crossings.length
    let f' := M₁.numFree - 1
    let α := M₁.freeSurfComp.getD f' 0
    have hM₁_cc_len : M₁.cornerColor.length = 4 * n := hVM₁.2.1
    have hM₁_frc_len : M₁.freeRightColor.length = M₁.numFree := hVM₁.2.2.1
    have hM₁_psc_len : M₁.portSurfComp.length = 4 * n := hVM₁.2.2.2.1
    have hM₁_fsc_len : M₁.freeSurfComp.length = M₁.numFree := hVM₁.2.2.2.2.1
    have h_M₁_le : ∀ p < 4 * n, (diagramAllArcsFlat M₁.crossings).getD p 0 ≤ 2 * n := by
      intro p hp
      rcases hVM₁.1 with ⟨hn0, _⟩ | ⟨hWF, _⟩
      · omega
      · exact (h_sigma_core M₁.crossings hWF p hp).2.2.1.2
    have h_entry_tail : ∀ (cr : Crossing) (j₀ : ℕ), j₀ < 4 →
        let D := M₁.crossings ++ [cr]
        (∀ j < j₀,
          (((diagramAllArcsFlat D).getD (4 * n + j) 0 == 2 * n + 2 &&
            refPortIn D (4 * n + j)) = false)) →
        (((diagramAllArcsFlat D).getD (4 * n + j₀) 0 == 2 * n + 2 &&
          refPortIn D (4 * n + j₀)) = true) →
        entryPortOfArc D (2 * D.length) = 4 * n + j₀ := by
      intro cr j₀ hj₀ D hprev hhit
      have hD_len : D.length = n + 1 := by simp [D, n]
      have h2D : 2 * D.length = 2 * n + 2 := by omega
      have h4D : 4 * D.length = 4 * n + 4 := by omega
      have h_rng : List.range (4 * n + 4) =
          List.range (4 * n) ++ [4 * n + 0, 4 * n + 1, 4 * n + 2, 4 * n + 3] := by
        rw [show 4 * n + 4 = (4 * n + 3) + 1 by omega, List.range_succ,
            show 4 * n + 3 = (4 * n + 2) + 1 by omega, List.range_succ,
            show 4 * n + 2 = (4 * n + 1) + 1 by omega, List.range_succ,
            show 4 * n + 1 = 4 * n + 0 + 1 by omega, List.range_succ]
        simp [List.append_assoc]
      let pred : ℕ → Bool := fun p =>
        ((diagramAllArcsFlat D).getD p 0 == 2 * n + 2) && refPortIn D p
      have h_none : (List.range (4 * n)).find? pred = none := by
        rw [List.find?_eq_none]
        intro p hp
        have hp_lt : p < 4 * n := List.mem_range.mp hp
        have h_get : (diagramAllArcsFlat D).getD p 0 ≤ 2 * n := by
          dsimp only [D]
          rw [h_arcs_append, h_getD_append_left _ _ _ _ (by rw [h_arcs_len]; exact hp_lt)]
          exact h_M₁_le p hp_lt
        simp only [pred, Bool.and_eq_true, beq_iff_eq, not_and]
        intro heq
        omega
      unfold entryPortOfArc
      rw [h2D, h4D, h_rng]
      change (((List.range (4 * n) ++ [4 * n + 0, 4 * n + 1, 4 * n + 2, 4 * n + 3]).find? pred).getD 0) = _
      rw [List.find?_append, h_none, Option.none_or]
      rcases (show j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 by omega) with rfl | rfl | rfl | rfl
      · have heq : pred (4 * n + 0) = true := hhit
        dsimp only [List.find?]
        rw [heq]
        rfl
      · have h0 : pred (4 * n + 0) = false := hprev 0 (by omega)
        have heq : pred (4 * n + 1) = true := hhit
        dsimp only [List.find?]
        rw [h0, heq]
        rfl
      · have h0 : pred (4 * n + 0) = false := hprev 0 (by omega)
        have h1 : pred (4 * n + 1) = false := hprev 1 (by omega)
        have heq : pred (4 * n + 2) = true := hhit
        dsimp only [List.find?]
        rw [h0, h1, heq]
        rfl
      · have h0 : pred (4 * n + 0) = false := hprev 0 (by omega)
        have h1 : pred (4 * n + 1) = false := hprev 1 (by omega)
        have h2 : pred (4 * n + 2) = false := hprev 2 (by omega)
        have heq : pred (4 * n + 3) = true := hhit
        dsimp only [List.find?]
        rw [h0, h1, h2, heq]
        rfl
    have h_repl_tail : ∀ (cr : Crossing),
        let D := M₁.crossings ++ [cr]
        let upd := fun j cur => if cur == 2 * n + 2 && refPortIn D (4 * n + j) then 2 * n + 4 else cur
        replaceArcAtEntry D (2 * n + 2) (2 * n + 4) =
          M₁.crossings ++ [(upd 0 cr.1, upd 1 cr.2.1, upd 2 cr.2.2.1, upd 3 cr.2.2.2.1, cr.2.2.2.2)] := by
      intro cr D upd
      have hD_len : D.length = n + 1 := by simp [D, n]
      unfold replaceArcAtEntry
      rw [hD_len, List.range_succ, List.map_append]
      congr 1
      · apply List.ext_getElem (by simp [n])
        intro r hr1 hr2
        simp only [List.getElem_map, List.getElem_range]
        have hrD : r < D.length := by omega
        have h_c : D.getD r (0, 0, 0, 0, true) = M₁.crossings[r]'hr2 := by
          rw [List.getD_eq_getElem _ _ hrD]
          exact List.getElem_append_left hr2
        rw [h_c]
        obtain ⟨b0, b1, b2, b3⟩ := h_arcs_ports M₁.crossings r hr2
        have ne0 : ((M₁.crossings[r]'hr2).1 == 2 * n + 2) = false :=
          beq_false_of_ne (by have := h_M₁_le (4 * r + 0) (by omega); omega)
        have ne1 : ((M₁.crossings[r]'hr2).2.1 == 2 * n + 2) = false :=
          beq_false_of_ne (by have := h_M₁_le (4 * r + 1) (by omega); omega)
        have ne2 : ((M₁.crossings[r]'hr2).2.2.1 == 2 * n + 2) = false :=
          beq_false_of_ne (by have := h_M₁_le (4 * r + 2) (by omega); omega)
        have ne3 : ((M₁.crossings[r]'hr2).2.2.2.1 == 2 * n + 2) = false :=
          beq_false_of_ne (by have := h_M₁_le (4 * r + 3) (by omega); omega)
        simp [ne0, ne1, ne2, ne3]
      · simp only [List.map_cons, List.map_nil]
        have h_c : D.getD n (0, 0, 0, 0, true) = cr := by
          dsimp only [D]
          rw [h_getD_append_right _ _ _ _ (le_rfl)]
          simp
        rw [h_c]
    let crK₁ : Crossing := (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 2, true)
    let crM₂ : Crossing := (2 * n + 1, 2 * n + 2, 2 * n + 2, 2 * n + 1, false)
    let K₁ := applyFreeCurl M₁ c₀
    have hK₁_ent : entryPortOfArc K₁.crossings (2 * K₁.crossings.length) = 4 * n + 3 := by
      obtain ⟨a0, a1, a2, a3⟩ := h_arcs_append_last M₁.crossings crK₁
      apply h_entry_tail crK₁ 3 (by omega)
      · intro j hj
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · change (((diagramAllArcsFlat (M₁.crossings ++ [crK₁])).getD (4 * M₁.crossings.length + 0) 0 ==
              2 * n + 2) && _) = false
          rw [a0]
          have hne : ((2 * n + 1 == 2 * n + 2)) = false := beq_false_of_ne (by omega)
          rw [hne]; rfl
        · change (((diagramAllArcsFlat (M₁.crossings ++ [crK₁])).getD (4 * M₁.crossings.length + 1) 0 ==
              2 * n + 2) && _) = false
          rw [a1]
          have hne : ((2 * n + 1 == 2 * n + 2)) = false := beq_false_of_ne (by omega)
          rw [hne]; rfl
        · change (_ && refPortIn (M₁.crossings ++ [crK₁]) (4 * M₁.crossings.length + 2)) = false
          rw [h_ref_append_last _ _ 2 (by omega)]
          simp
      · change (((diagramAllArcsFlat (M₁.crossings ++ [crK₁])).getD (4 * M₁.crossings.length + 3) 0 ==
            2 * n + 2) && refPortIn (M₁.crossings ++ [crK₁]) (4 * M₁.crossings.length + 3)) = true
        rw [a3, h_ref_append_last _ _ 3 (by omega)]
        simp [crK₁]
    have hM₂_ent : entryPortOfArc M₂.crossings (2 * M₂.crossings.length) = 4 * n + 1 := by
      rw [hM₂]
      dsimp only
      obtain ⟨a0, a1, _, _⟩ := h_arcs_append_last M₁.crossings crM₂
      apply h_entry_tail crM₂ 1 (by omega)
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        change (((diagramAllArcsFlat (M₁.crossings ++ [crM₂])).getD (4 * M₁.crossings.length + 0) 0 ==
            2 * n + 2) && _) = false
        rw [a0]
        have hne : ((2 * n + 1 == 2 * n + 2)) = false := beq_false_of_ne (by omega)
        rw [hne]; rfl
      · change (((diagramAllArcsFlat (M₁.crossings ++ [crM₂])).getD (4 * M₁.crossings.length + 1) 0 ==
            2 * n + 2) && refPortIn (M₁.crossings ++ [crM₂]) (4 * M₁.crossings.length + 1)) = true
        rw [a1, h_ref_append_last _ _ 1 (by omega)]
        simp [crM₂]
    let K₂ := applyR1Add K₁ R1Variant.negLeft
    let K₄ := applyR1Add M₂ R1Variant.posRight
    have hK₂_cr : K₂.crossings = M₁.crossings ++
        [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 4, true),
         (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 3, false)] := by
      dsimp only [K₂, applyR1Add]
      have h2K₁ : 2 * K₁.crossings.length = 2 * n + 2 := by simp [K₁, applyFreeCurl, n]; omega
      rw [h2K₁]
      dsimp only [K₁, applyFreeCurl]
      rw [h_repl_tail crK₁, List.append_assoc]
      congr 1
      have hne1 : (2 * n + 1 == 2 * n + 2) = false := beq_false_of_ne (by omega)
      have href2 : refPortIn (M₁.crossings ++ [crK₁]) (4 * n + 2) = false :=
        h_ref_append_last M₁.crossings crK₁ 2 (by omega)
      have href3 : refPortIn (M₁.crossings ++ [crK₁]) (4 * n + 3) = true :=
        h_ref_append_last M₁.crossings crK₁ 3 (by omega)
      simp [crK₁, hne1, href2, href3]
    have hK₄_cr : K₄.crossings = M₁.crossings ++
        [(2 * n + 1, 2 * n + 4, 2 * n + 2, 2 * n + 1, false),
         (2 * n + 3, 2 * n + 3, 2 * n + 4, 2 * n + 2, true)] := by
      dsimp only [K₄, applyR1Add]
      have h2M₂ : 2 * M₂.crossings.length = 2 * n + 2 := by rw [hM₂]; simp [n]; omega
      rw [h2M₂, hM₂]
      dsimp only
      rw [h_repl_tail crM₂, List.append_assoc]
      congr 1
      have hne1 : (2 * n + 1 == 2 * n + 2) = false := beq_false_of_ne (by omega)
      have href1 : refPortIn (M₁.crossings ++ [crM₂]) (4 * n + 1) = true :=
        h_ref_append_last M₁.crossings crM₂ 1 (by omega)
      have href2 : refPortIn (M₁.crossings ++ [crM₂]) (4 * n + 2) = false :=
        h_ref_append_last M₁.crossings crM₂ 2 (by omega)
      simp [crM₂, hne1, href1, href2]
    have hK₁_cR : K₁.cornerColor.getD (entryPortOfArc K₁.crossings (2 * K₁.crossings.length)) false = c₀ := by
      rw [hK₁_ent]
      dsimp only [K₁, applyFreeCurl]
      rw [h_getD_append_right _ _ _ _ (by rw [hM₁_cc_len]; omega)]
      have hs : 4 * n + 3 - M₁.cornerColor.length = 3 := by rw [hM₁_cc_len]; omega
      rw [hs]; rfl
    have hK₁_psc : K₁.portSurfComp.getD (entryPortOfArc K₁.crossings (2 * K₁.crossings.length)) 0 = α := by
      rw [hK₁_ent]
      dsimp only [K₁, applyFreeCurl]
      rw [h_getD_append_right _ _ _ _ (by rw [hM₁_psc_len]; omega)]
      have hs : 4 * n + 3 - M₁.portSurfComp.length = 3 := by rw [hM₁_psc_len]; omega
      rw [hs]; rfl
    have hM₂_cR : M₂.cornerColor.getD (entryPortOfArc M₂.crossings (2 * M₂.crossings.length)) false = c₀ := by
      rw [hM₂_ent, hM₂]
      dsimp only
      rw [h_getD_append_right _ _ _ _ (by rw [hM₁_cc_len]; omega)]
      have hs : 4 * n + 1 - M₁.cornerColor.length = 1 := by rw [hM₁_cc_len]; omega
      rw [hs]; rfl
    have hM₂_psc : M₂.portSurfComp.getD (entryPortOfArc M₂.crossings (2 * M₂.crossings.length)) 0 = α := by
      rw [hM₂_ent, hM₂]
      dsimp only
      rw [h_getD_append_right _ _ _ _ (by rw [hM₁_psc_len]; omega)]
      have hs : 4 * n + 1 - M₁.portSurfComp.length = 1 := by rw [hM₁_psc_len]; omega
      rw [hs]; rfl
    have hK₂_cc : K₂.cornerColor =
        M₁.cornerColor ++ [!c₀, c₀, !c₀, c₀, !c₀, c₀, !c₀, c₀] := by
      dsimp only [K₂, applyR1Add]
      rw [hK₁_cR]
      dsimp only [K₁, applyFreeCurl]
      simp [List.append_assoc]
    have hK₄_cc : K₄.cornerColor = K₂.cornerColor := by
      rw [hK₂_cc]
      dsimp only [K₄, applyR1Add]
      rw [hM₂_cR, hM₂]
      simp [List.append_assoc]
    have hK₂_psc : K₂.portSurfComp =
        M₁.portSurfComp ++ [α, α, α, α, α, α, α, α] := by
      dsimp only [K₂, applyR1Add]
      rw [hK₁_psc]
      dsimp only [K₁, applyFreeCurl]
      simp [List.append_assoc, α, f']
    have hK₄_psc : K₄.portSurfComp = K₂.portSurfComp := by
      rw [hK₂_psc]
      dsimp only [K₄, applyR1Add]
      rw [hM₂_psc, hM₂]
      simp [List.append_assoc, α, f']
    have hK₂_len : K₂.crossings.length = n + 2 := by rw [hK₂_cr]; simp [n]
    have hK₄_len : K₄.crossings.length = n + 2 := by rw [hK₄_cr]; simp [n]
    have hK₂_nf : K₂.numFree = f' := rfl
    have hK₄_nf : K₄.numFree = f' := by dsimp [K₄, applyR1Add]; rw [hM₂]
    have hK₂_frc : K₂.freeRightColor = M₁.freeRightColor.take f' := rfl
    have hK₄_frc : K₄.freeRightColor = M₁.freeRightColor.take f' := by dsimp [K₄, applyR1Add]; rw [hM₂]
    have hK₂_fsc : K₂.freeSurfComp = M₁.freeSurfComp.take f' := rfl
    have hK₄_fsc : K₄.freeSurfComp = M₁.freeSurfComp.take f' := by dsimp [K₄, applyR1Add]; rw [hM₂]
    have hn_lt_K₂ : n < K₂.crossings.length := by rw [hK₂_len]; omega
    have hn1_lt_K₂ : n + 1 < K₂.crossings.length := by rw [hK₂_len]; omega
    let r_n : Fin K₂.crossings.length := ⟨n, hn_lt_K₂⟩
    let r_n1 : Fin K₂.crossings.length := ⟨n + 1, hn1_lt_K₂⟩
    let σ_cr : Equiv.Perm (Fin K₂.crossings.length) := Equiv.swap r_n r_n1
    let σ_free : Equiv.Perm (Fin K₂.numFree) := Equiv.refl _
    let π_arc : ℕ → ℕ := fun a =>
      if a = 2 * n + 1 then 2 * n + 3
      else if a = 2 * n + 2 then 2 * n + 4
      else if a = 2 * n + 3 then 2 * n + 1
      else if a = 2 * n + 4 then 2 * n + 2
      else a
    have hπ_invol : ∀ a : ℕ, π_arc (π_arc a) = a := by
      intro a; dsimp [π_arc]; split_ifs <;> omega
    have hπ_bij : Set.BijOn π_arc
        (Set.Icc 1 (2 * K₂.crossings.length))
        (Set.Icc 1 (2 * K₂.crossings.length)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rw [hK₂_len] at ha ⊢
        simp only [Set.mem_Icc] at ha ⊢
        dsimp [π_arc]; split_ifs <;> omega
      · intro a₁ _ a₂ _ heq
        rw [← hπ_invol a₁, ← hπ_invol a₂, heq]
      · intro b hb
        refine ⟨π_arc b, ?_, hπ_invol b⟩
        rw [hK₂_len] at hb ⊢
        simp only [Set.mem_Icc] at hb ⊢
        dsimp [π_arc]; split_ifs <;> omega
    change DiagramPermEquiv K₂ K₄
    refine ⟨by rw [hK₄_len, hK₂_len],
      by rw [hK₄_nf, hK₂_nf],
      by dsimp [K₄, K₂, K₁, applyR1Add, applyFreeCurl]; rw [hM₂],
      by rw [hK₂_cc, hK₂_len]; simp [hM₁_cc_len]; omega,
      by rw [hK₄_cc, hK₂_cc, hK₂_len]; simp [hM₁_cc_len]; omega,
      by rw [hK₂_psc, hK₂_len]; simp [hM₁_psc_len]; omega,
      by rw [hK₄_psc, hK₂_psc, hK₂_len]; simp [hM₁_psc_len]; omega,
      by rw [hK₂_frc, hK₂_nf, List.length_take, hM₁_frc_len]; dsimp [f']; omega,
      by rw [hK₄_frc, hK₂_nf, List.length_take, hM₁_frc_len]; dsimp [f']; omega,
      by rw [hK₂_fsc, hK₂_nf, List.length_take, hM₁_fsc_len]; dsimp [f']; omega,
      by rw [hK₄_fsc, hK₂_nf, List.length_take, hM₁_fsc_len]; dsimp [f']; omega,
      σ_cr, π_arc, σ_free, hπ_bij, ?_, ?_, ?_, ?_, ?_⟩
    · apply List.ext_getElem (by simp [hK₄_len, hK₂_len])
      intro r hr1 hr2
      have hr_K₂ : r < K₂.crossings.length := by simpa using hr2
      simp only [List.getElem_ofFn]
      have hr_n2 : r < n + 2 := by rw [hK₄_len] at hr1; exact hr1
      by_cases hrn : r < n
      · have hne0 : (⟨r, hr_K₂⟩ : Fin K₂.crossings.length) ≠ r_n :=
          fun h => by have := congrArg Fin.val h; dsimp [r_n] at this; omega
        have hne1 : (⟨r, hr_K₂⟩ : Fin K₂.crossings.length) ≠ r_n1 :=
          fun h => by have := congrArg Fin.val h; dsimp [r_n1] at this; omega
        have hσr : (σ_cr ⟨r, hr_K₂⟩).val = r := by
          dsimp [σ_cr]
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        have hgetK₄ : K₄.crossings[r]'hr1 = M₁.crossings[r]'hrn := by
          have : K₄.crossings[r]'hr1 = (M₁.crossings ++
            [(2 * n + 1, 2 * n + 4, 2 * n + 2, 2 * n + 1, false),
             (2 * n + 3, 2 * n + 3, 2 * n + 4, 2 * n + 2, true)])[r]'(by simp [n]; omega) := by
            congr 1
          rw [this, List.getElem_append_left hrn]
        have hgetK₂ : K₂.crossings[(σ_cr ⟨r, hr_K₂⟩).val]'(σ_cr ⟨r, hr_K₂⟩).isLt = M₁.crossings[r]'hrn := by
          have : K₂.crossings[(σ_cr ⟨r, hr_K₂⟩).val]'(σ_cr ⟨r, hr_K₂⟩).isLt =
            (M₁.crossings ++
              [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 4, true),
               (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 3, false)])[r]'(by simp [n]; omega) := by
            congr 1
          rw [this, List.getElem_append_left hrn]
        rw [hgetK₄, hgetK₂]
        obtain ⟨b0, b1, b2, b3⟩ := h_arcs_ports M₁.crossings r hrn
        have le0 : (M₁.crossings[r]'hrn).1 ≤ 2 * n := by
          rw [← b0]; exact h_M₁_le (4 * r + 0) (by omega)
        have le1 : (M₁.crossings[r]'hrn).2.1 ≤ 2 * n := by
          rw [← b1]; exact h_M₁_le (4 * r + 1) (by omega)
        have le2 : (M₁.crossings[r]'hrn).2.2.1 ≤ 2 * n := by
          rw [← b2]; exact h_M₁_le (4 * r + 2) (by omega)
        have le3 : (M₁.crossings[r]'hrn).2.2.2.1 ≤ 2 * n := by
          rw [← b3]; exact h_M₁_le (4 * r + 3) (by omega)
        have fix_le : ∀ x ≤ 2 * n, π_arc x = x := by
          intro x hx; dsimp [π_arc]; split_ifs <;> omega
        rw [fix_le _ le0, fix_le _ le1, fix_le _ le2, fix_le _ le3]
      · rcases (show r = n ∨ r = n + 1 by omega) with rfl | rfl
        · have hr_eq : (⟨n, hr_K₂⟩ : Fin K₂.crossings.length) = r_n := rfl
          have hσn : (σ_cr ⟨n, hr_K₂⟩).val = n + 1 := by
            rw [hr_eq]; dsimp [σ_cr, r_n1]; rw [Equiv.swap_apply_left]
          have hgetK₄ : K₄.crossings[n]'hr1 =
              (2 * n + 1, 2 * n + 4, 2 * n + 2, 2 * n + 1, false) := by
            have : K₄.crossings[n]'hr1 = (M₁.crossings ++
              [(2 * n + 1, 2 * n + 4, 2 * n + 2, 2 * n + 1, false),
               (2 * n + 3, 2 * n + 3, 2 * n + 4, 2 * n + 2, true)])[n]'(by simp [n]) := by
              congr 1
            rw [this, List.getElem_append_right (le_rfl)]
            simp [n]
          have hgetK₂ : K₂.crossings[(σ_cr ⟨n, hr_K₂⟩).val]'(σ_cr ⟨n, hr_K₂⟩).isLt =
              (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 3, false) := by
            have : K₂.crossings[(σ_cr ⟨n, hr_K₂⟩).val]'(σ_cr ⟨n, hr_K₂⟩).isLt =
              (M₁.crossings ++
                [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 4, true),
                 (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 3, false)])[n + 1]'(by simp [n]) := by
              congr 1
            rw [this, List.getElem_append_right (by dsimp [n]; omega)]
            have hs : n + 1 - M₁.crossings.length = 1 := by dsimp [n]; omega
            simp [hs]
          rw [hgetK₄, hgetK₂]
          simp only [Prod.mk.injEq, and_true]
          dsimp only [π_arc]
          refine ⟨by split_ifs <;> omega, by split_ifs <;> omega,
            by split_ifs <;> omega, by split_ifs <;> omega⟩
        · have hr_eq : (⟨n + 1, hr_K₂⟩ : Fin K₂.crossings.length) = r_n1 := rfl
          have hσn1 : (σ_cr ⟨n + 1, hr_K₂⟩).val = n := by
            rw [hr_eq]; dsimp [σ_cr, r_n]; rw [Equiv.swap_apply_right]
          have hgetK₄ : K₄.crossings[n + 1]'hr1 =
              (2 * n + 3, 2 * n + 3, 2 * n + 4, 2 * n + 2, true) := by
            have : K₄.crossings[n + 1]'hr1 = (M₁.crossings ++
              [(2 * n + 1, 2 * n + 4, 2 * n + 2, 2 * n + 1, false),
               (2 * n + 3, 2 * n + 3, 2 * n + 4, 2 * n + 2, true)])[n + 1]'(by simp [n]) := by
              congr 1
            rw [this, List.getElem_append_right (by dsimp [n]; omega)]
            have hs : n + 1 - M₁.crossings.length = 1 := by dsimp [n]; omega
            simp [hs]
          have hgetK₂ : K₂.crossings[(σ_cr ⟨n + 1, hr_K₂⟩).val]'(σ_cr ⟨n + 1, hr_K₂⟩).isLt =
              (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 4, true) := by
            have : K₂.crossings[(σ_cr ⟨n + 1, hr_K₂⟩).val]'(σ_cr ⟨n + 1, hr_K₂⟩).isLt =
              (M₁.crossings ++
                [(2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n + 4, true),
                 (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 3, false)])[n]'(by simp [n]) := by
              congr 1
            rw [this, List.getElem_append_right (le_rfl)]
            simp [n]
          rw [hgetK₄, hgetK₂]
          simp only [Prod.mk.injEq, and_true]
          dsimp only [π_arc]
          refine ⟨by split_ifs <;> omega, by split_ifs <;> omega,
            by split_ifs <;> omega, by split_ifs <;> omega⟩
    · intro r j hj
      rw [hK₄_cc]
      by_cases hrn : r.val < n
      · have hne0 : r ≠ r_n := fun h => by have := congrArg Fin.val h; dsimp [r_n] at this; omega
        have hne1 : r ≠ r_n1 := fun h => by have := congrArg Fin.val h; dsimp [r_n1] at this; omega
        have hσr : σ_cr r = r := Equiv.swap_apply_of_ne_of_ne hne0 hne1
        rw [hσr]
      · have hr_cases : r = r_n ∨ r = r_n1 := by
          have hr_lt : r.val < n + 2 := by have := r.isLt; omega
          rcases (show r.val = n ∨ r.val = n + 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have h_blk : K₂.cornerColor.getD (4 * n + j) false =
            K₂.cornerColor.getD (4 * (n + 1) + j) false := by
          rw [hK₂_cc,
              h_getD_append_right _ _ _ _ (by rw [hM₁_cc_len]; omega),
              h_getD_append_right _ _ _ _ (by rw [hM₁_cc_len]; omega)]
          have hs0 : 4 * n + j - M₁.cornerColor.length = j := by rw [hM₁_cc_len]; omega
          have hs1 : 4 * (n + 1) + j - M₁.cornerColor.length = 4 + j := by rw [hM₁_cc_len]; omega
          rw [hs0, hs1]
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
        rcases hr_cases with hr_eq | hr_eq
        · rw [hr_eq]
          dsimp [σ_cr]
          rw [Equiv.swap_apply_left]
          exact h_blk
        · rw [hr_eq]
          dsimp [σ_cr]
          rw [Equiv.swap_apply_right]
          exact h_blk.symm
    · intro r j hj
      rw [hK₄_psc]
      by_cases hrn : r.val < n
      · have hne0 : r ≠ r_n := fun h => by have := congrArg Fin.val h; dsimp [r_n] at this; omega
        have hne1 : r ≠ r_n1 := fun h => by have := congrArg Fin.val h; dsimp [r_n1] at this; omega
        have hσr : σ_cr r = r := Equiv.swap_apply_of_ne_of_ne hne0 hne1
        rw [hσr]
      · have hr_cases : r = r_n ∨ r = r_n1 := by
          have hr_lt : r.val < n + 2 := by have := r.isLt; omega
          rcases (show r.val = n ∨ r.val = n + 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have h_blk : K₂.portSurfComp.getD (4 * n + j) 0 =
            K₂.portSurfComp.getD (4 * (n + 1) + j) 0 := by
          rw [hK₂_psc,
              h_getD_append_right _ _ _ _ (by rw [hM₁_psc_len]; omega),
              h_getD_append_right _ _ _ _ (by rw [hM₁_psc_len]; omega)]
          have hs0 : 4 * n + j - M₁.portSurfComp.length = j := by rw [hM₁_psc_len]; omega
          have hs1 : 4 * (n + 1) + j - M₁.portSurfComp.length = 4 + j := by rw [hM₁_psc_len]; omega
          rw [hs0, hs1]
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
        rcases hr_cases with hr_eq | hr_eq
        · rw [hr_eq]
          dsimp [σ_cr]
          rw [Equiv.swap_apply_left]
          exact h_blk
        · rw [hr_eq]
          dsimp [σ_cr]
          rw [Equiv.swap_apply_right]
          exact h_blk.symm
    · rw [hK₄_frc, hK₂_frc]
      have hlen : (M₁.freeRightColor.take f').length = K₂.numFree := by
        rw [hK₂_nf, List.length_take, hM₁_frc_len]; dsimp [f']; omega
      apply List.ext_getElem (by simp [hlen])
      intro u hu1 _
      simp only [List.getElem_ofFn, σ_free, Equiv.refl_apply]
      exact (List.getD_eq_getElem _ false hu1).symm
    · rw [hK₄_fsc, hK₂_fsc]
      have hlen : (M₁.freeSurfComp.take f').length = K₂.numFree := by
        rw [hK₂_nf, List.length_take, hM₁_fsc_len]; dsimp [f']; omega
      apply List.ext_getElem (by simp [hlen])
      intro u hu1 _
      simp only [List.getElem_ofFn, σ_free, Equiv.refl_apply]
      exact (List.getD_eq_getElem _ 0 hu1).symm

  have h_zero_movie_symm : ∀ {A B : CheckerboardLink},
      CheckerboardZeroMovie A B → CheckerboardZeroMovie B A := by
    intro A B hMov
    induction hMov with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact (Relation.ReflTransGen.single (h_zero_step_symm _ _ hbc)).trans ih

  have h_curl_stab_movie : ∀ {A B : CheckerboardLink},
      CurlStabilizes A B → CheckerboardZeroMovie A B := by
    intro A B hStab
    induction hStab using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hStep _ ih =>
        rcases hStep with ⟨hVA, hVB, hKind⟩
        rcases hKind with hPerm | ⟨hf, cOut, hEq⟩ | ⟨hn, hEq⟩
        · exact (h_perm_movie _ _ hVA hPerm).trans ih
        · exact Relation.ReflTransGen.head
            ⟨hVA, hVB, hEq ▸ ElementaryMovieStep.freeCurl _ cOut hf⟩ ih
        · exact Relation.ReflTransGen.head
            ⟨hVA, hVB, hEq ▸ ElementaryMovieStep.r1Add _ R1Variant.posRight hn⟩ ih

  have h_fwd_movie : ∀ {L₁ L₂ : CheckerboardLink},
      NonR3TemplateFwd L₁ L₂ → CheckerboardZeroMovie L₁ L₂ := by
    intro L₁ L₂ ⟨M₁, M₂, hVM₁, hVM₂, hStab₁, hStab₂, hCore⟩
    have hMov₁ : CheckerboardZeroMovie L₁ M₁ := h_curl_stab_movie hStab₁
    have hMov₂ : CheckerboardZeroMovie M₂ L₂ := h_zero_movie_symm (h_curl_stab_movie hStab₂)
    have hMid : CheckerboardZeroMovie M₁ M₂ := by
      rcases hCore with rfl | ⟨hf, c₀, hM₂⟩ | ⟨hn, v, hM₂⟩ | ⟨hn, v, hCol, hM₂⟩
      · exact Relation.ReflTransGen.refl
      · let K₁ := applyFreeCurl M₁ c₀
        have hVK₁ : IsValidCheckerboardLink K₁ := h_valid_freeCurl M₁ c₀ hVM₁ hf
        have hK₁_len : 1 ≤ K₁.crossings.length := by simp [K₁, applyFreeCurl]
        let K₂ := applyR1Add K₁ R1Variant.negLeft
        have hVK₂ : IsValidCheckerboardLink K₂ := h_valid_r1Add K₁ R1Variant.negLeft hVK₁ hK₁_len
        have hM₂_len : 1 ≤ M₂.crossings.length := by rw [hM₂]; simp
        let K₄ := applyR1Add M₂ R1Variant.posRight
        have hVK₄ : IsValidCheckerboardLink K₄ := h_valid_r1Add M₂ R1Variant.posRight hVM₂ hM₂_len
        have hStep1 : CheckerboardZeroStep M₁ K₁ :=
          ⟨hVM₁, hVK₁, ElementaryMovieStep.freeCurl M₁ c₀ hf⟩
        have hStep2 : CheckerboardZeroStep K₁ K₂ :=
          ⟨hVK₁, hVK₂, ElementaryMovieStep.r1Add K₁ R1Variant.negLeft hK₁_len⟩
        have hMov24 : CheckerboardZeroMovie K₂ K₄ :=
          h_perm_movie K₂ K₄ hVK₂ (h_neg_curl_bridge M₁ M₂ c₀ hVM₁ hf hM₂)
        have hStep5 : CheckerboardZeroStep K₄ M₂ :=
          ⟨hVK₄, hVM₂, ElementaryMovieStep.r1Rem K₄ M₂ R1Variant.posRight hM₂_len rfl⟩
        exact Relation.ReflTransGen.head hStep1
          (Relation.ReflTransGen.head hStep2 (hMov24.tail hStep5))
      · exact Relation.ReflTransGen.single
          ⟨hVM₁, hVM₂, hM₂ ▸ ElementaryMovieStep.r1Add M₁ v hn⟩
      · exact Relation.ReflTransGen.single
          ⟨hVM₁, hVM₂, hM₂ ▸ ElementaryMovieStep.r2Add M₁ v hn hCol⟩
    exact (hMov₁.trans hMid).trans hMov₂

  refine ⟨h_zero_step_symm, ?_⟩
  intro L₁ L₂ _ _ hStep
  rcases hStep with hFwd | hBwd
  · exact h_fwd_movie hFwd
  · exact h_zero_movie_symm (h_fwd_movie hBwd)


theorem forward_step_preserves_valid : (∀ (L : CheckerboardLink) (π : ℕ → ℕ),
      IsValidCheckerboardLink L →
      Set.BijOn π (Set.Icc 1 (2 * L.crossings.length)) (Set.Icc 1 (2 * L.crossings.length)) →
      IsValidCheckerboardLink { L with crossings := relabelCrossingArcs π L.crossings }) ∧
    (∀ (L : CheckerboardLink) (r : ℕ),
      IsValidCheckerboardLink L →
      r + 1 < L.crossings.length →
      IsValidCheckerboardLink
        { L with
          crossings := swapListAdj L.crossings r
          cornerColor := swapPortBlock4 L.cornerColor r false
          portSurfComp := swapPortBlock4 L.portSurfComp r 0 }) ∧
    (∀ (L : CheckerboardLink) (v : R1Variant),
      IsValidCheckerboardLink L →
      1 ≤ L.crossings.length →
      IsValidCheckerboardLink (applyR1Add L v)) ∧
    (∀ (L : CheckerboardLink) (v : R2Variant),
      IsValidCheckerboardLink L →
      1 ≤ L.crossings.length →
      r2ColorsCompatible L v →
      IsValidCheckerboardLink (applyR2Add L v)) ∧
    (∀ (base L L' : CheckerboardLink)
      (a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ : ℕ) (c₀ : Bool) (s₁ s₂ s₃ : ℕ),
      IsValidCheckerboardLink L →
      base.cornerColor.length = 4 * base.crossings.length →
      base.portSurfComp.length = 4 * base.crossings.length →
      List.Nodup [m₁, m₂, m₃] →
      (∀ m ∈ [m₁, m₂, m₃],
        m ∉ diagramAllArcsFlat base.crossings ∧ m ∉ [a₁, a₂, a₃, b₁, b₂, b₃]) →
      (mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L, L') ∨
       mkR3Pair base a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃ = (L', L)) →
      IsValidCheckerboardLink L') :=
by
    
    
    
    have bool_eq_not_symm : ∀ a b : Bool, a = !b → b = !a := by
      intro a b h; revert h; cases a <;> cases b <;> decide

    have getD_append_left : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
        i < xs.length → (xs ++ ys).getD i d = xs.getD i d := by
      intro α xs ys i d hi
      have hi' : i < (xs ++ ys).length := by simp; omega
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
      exact List.getElem_append_left hi

    have getD_append_right : ∀ {α : Type} (xs ys : List α) (i : ℕ) (d : α),
        xs.length ≤ i → i < xs.length + ys.length →
        (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
      intro α xs ys i d hle hlt
      have hi1 : i < (xs ++ ys).length := by simpa using hlt
      have hi2 : i - xs.length < ys.length := by omega
      rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2]
      exact List.getElem_append_right hle

    have arcs_append : ∀ D₁ D₂ : PlanarDiagram,
        diagramAllArcsFlat (D₁ ++ D₂) = diagramAllArcsFlat D₁ ++ diagramAllArcsFlat D₂ := by
      intro D₁ D₂
      exact List.flatMap_append

    have arcs_len : ∀ D : PlanarDiagram, (diagramAllArcsFlat D).length = 4 * D.length := by
      intro D
      induction D with
      | nil => rfl
      | cons c rest ih =>
          change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat rest).length =
            4 * (rest.length + 1)
          rw [List.length_append, ih]
          simp; omega

    have arcs_port : ∀ (D : PlanarDiagram) (r j : ℕ), r < D.length → j < 4 →
        (diagramAllArcsFlat D).getD (4 * r + j) 0 =
          let c := D.getD r (0, 0, 0, 0, true)
          match j with
          | 0 => c.1
          | 1 => c.2.1
          | 2 => c.2.2.1
          | _ => c.2.2.2.1 := by
      intro D
      induction D with
      | nil => intro r _ hr; simp at hr
      | cons c rest ih =>
          intro r j hr hj
          change ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] ++ diagramAllArcsFlat rest).getD (4 * r + j) 0 = _
          rcases r with _ | r'
          · have hj4 : 4 * 0 + j < ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] : List ℕ).length := by
              simp; omega
            rw [getD_append_left _ _ _ _ hj4]
            interval_cases j <;> rfl
          · have hle : ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] : List ℕ).length ≤ 4 * (r' + 1) + j := by
              simp; omega
            have hlt : 4 * (r' + 1) + j <
                ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] : List ℕ).length + (diagramAllArcsFlat rest).length := by
              rw [arcs_len]; simp at hr ⊢; omega
            rw [getD_append_right _ _ _ _ hle hlt]
            have hsub : 4 * (r' + 1) + j - ([c.1, c.2.1, c.2.2.1, c.2.2.2.1] : List ℕ).length =
                4 * r' + j := by simp; omega
            rw [hsub]
            have hr' : r' < rest.length := by simp at hr; omega
            have hget : (c :: rest).getD (r' + 1) (0, 0, 0, 0, true) =
                rest.getD r' (0, 0, 0, 0, true) := by
              rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hr']
              rfl
            rw [hget]
            exact ih r' j hr' hj

    have refPortIn_lt : ∀ (D : PlanarDiagram) (p : ℕ), p < 4 * D.length →
        refPortIn D p =
          let isPos := crossingIsPos (D.getD (p / 4) (0, 0, 0, 0, true))
          match p % 4 with
          | 0 => true
          | 1 => !isPos
          | 2 => false
          | _ => isPos := by
      intro D p hp
      have hr : p / 4 < D.length := by omega
      unfold refPortIn
      simp only [dif_pos hr, List.getD_eq_getElem D (0, 0, 0, 0, true) hr]
      try
        have hm : p % 4 < 4 := by omega
        generalize p % 4 = m at hm ⊢
        interval_cases m <;> rfl

    have refPortIn_prefix : ∀ (D D₁ tail : PlanarDiagram) (p : ℕ),
        D₁.length = D.length →
        (∀ r < D.length,
          crossingIsPos (D₁.getD r (0, 0, 0, 0, true)) = crossingIsPos (D.getD r (0, 0, 0, 0, true))) →
        p < 4 * D.length →
        refPortIn (D₁ ++ tail) p = refPortIn D p := by
      intro D D₁ tail p hlen hpos hp
      have hp' : p < 4 * (D₁ ++ tail).length := by simp [hlen]; omega
      have hr : p / 4 < D.length := by omega
      have hr₁ : p / 4 < D₁.length := by omega
      rw [refPortIn_lt (D₁ ++ tail) p hp', refPortIn_lt D p hp,
        getD_append_left D₁ tail (p / 4) (0, 0, 0, 0, true) hr₁, hpos (p / 4) hr]

    have refPortIn_tail : ∀ (D₁ tail : PlanarDiagram) (i : ℕ),
        i < 4 * tail.length →
        refPortIn (D₁ ++ tail) (4 * D₁.length + i) = refPortIn tail i := by
      intro D₁ tail i hi
      have hp : 4 * D₁.length + i < 4 * (D₁ ++ tail).length := by simp; omega
      have hdiv : (4 * D₁.length + i) / 4 = D₁.length + i / 4 := by omega
      have hmod : (4 * D₁.length + i) % 4 = i % 4 := by omega
      have hle : D₁.length ≤ D₁.length + i / 4 := by omega
      have hlt : D₁.length + i / 4 < D₁.length + tail.length := by omega
      rw [refPortIn_lt (D₁ ++ tail) _ hp, refPortIn_lt tail i hi, hdiv, hmod,
        getD_append_right D₁ tail (D₁.length + i / 4) (0, 0, 0, 0, true) hle hlt]
      have hsub : D₁.length + i / 4 - D₁.length = i / 4 := by omega
      rw [hsub]

    have arcs_tail : ∀ (D₁ tail : PlanarDiagram) (i : ℕ),
        i < 4 * tail.length →
        (diagramAllArcsFlat (D₁ ++ tail)).getD (4 * D₁.length + i) 0 =
          (diagramAllArcsFlat tail).getD i 0 := by
      intro D₁ tail i hi
      rw [arcs_append]
      have hlen1 : (diagramAllArcsFlat D₁).length = 4 * D₁.length := arcs_len D₁
      have hlen2 : (diagramAllArcsFlat tail).length = 4 * tail.length := arcs_len tail
      rw [getD_append_right _ _ _ _ (by omega) (by omega), hlen1]
      have hsub : 4 * D₁.length + i - 4 * D₁.length = i := by omega
      rw [hsub]

    have replaceArcAtEntry_raw : ∀ (D : PlanarDiagram) (aOld aNew : ℕ),
        let D₁ := replaceArcAtEntry D aOld aNew
        D₁.length = D.length ∧
        (∀ r < D.length,
          crossingIsPos (D₁.getD r (0, 0, 0, 0, true)) =
            crossingIsPos (D.getD r (0, 0, 0, 0, true))) ∧
        (∀ p < 4 * D.length,
          (diagramAllArcsFlat D₁).getD p 0 =
            if (diagramAllArcsFlat D).getD p 0 = aOld ∧ refPortIn D p = true then aNew
            else (diagramAllArcsFlat D).getD p 0) := by
      intro D aOld aNew
      dsimp only
      have hlen : (replaceArcAtEntry D aOld aNew).length = D.length := by
        simp [replaceArcAtEntry]
      have hget : ∀ r < D.length,
          (replaceArcAtEntry D aOld aNew).getD r (0, 0, 0, 0, true) =
            let c := D.getD r (0, 0, 0, 0, true)
            let upd := fun j cur => if cur == aOld && refPortIn D (4 * r + j) then aNew else cur
            (upd 0 c.1, upd 1 c.2.1, upd 2 c.2.2.1, upd 3 c.2.2.2.1, c.2.2.2.2) := by
        intro r hr
        have hr1 : r < (replaceArcAtEntry D aOld aNew).length := by omega
        rw [List.getD_eq_getElem _ _ hr1]
        simp [replaceArcAtEntry, hr]
      refine ⟨hlen, ?_, ?_⟩
      · intro r hr
        rw [hget r hr]
        rfl
      · intro p hp
        set r := p / 4
        set j := p % 4
        have hr : r < D.length := by omega
        have hj : j < 4 := by omega
        have hp_eq : 4 * r + j = p := by omega
        have hr1 : r < (replaceArcAtEntry D aOld aNew).length := by omega
        rw [← hp_eq, arcs_port _ r j hr1 hj, arcs_port D r j hr hj, hget r hr]
        interval_cases j <;> simp [Bool.and_eq_true, beq_iff_eq]

    
    have insertSorted_perm : ∀ (x : ℕ) (l : List ℕ), (insertSortedNat x l).Perm (x :: l) := by
      intro x l
      induction l with
      | nil => exact List.Perm.refl _
      | cons y ys ih =>
          unfold insertSortedNat
          split_ifs
          · exact List.Perm.refl _
          · exact (ih.cons y).trans (List.Perm.swap x y ys)

    have insertSorted_pairwise : ∀ (x : ℕ) (l : List ℕ),
        l.Pairwise (· ≤ ·) → (insertSortedNat x l).Pairwise (· ≤ ·) := by
      intro x l hl
      induction l with
      | nil => simp [insertSortedNat]
      | cons y ys ih =>
          rcases List.pairwise_cons.mp hl with ⟨hy_all, hys⟩
          unfold insertSortedNat
          split_ifs with hxy
          · have hx_le_y : x ≤ y := Nat.ble_eq.mp hxy
            refine List.pairwise_cons.mpr ⟨?_, hl⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact hx_le_y
            · exact le_trans hx_le_y (hy_all z hmem)
          · have hy_le_x : y ≤ x := by simp [Nat.ble_eq] at hxy; omega
            refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
            intro z hz
            have hz' : z ∈ x :: ys := (insertSorted_perm x ys).mem_iff.mp hz
            rcases List.mem_cons.mp hz' with rfl | hmem
            · exact hy_le_x
            · exact hy_all z hmem

    have sortNatList_perm : ∀ xs : List ℕ, (sortNatList xs).Perm xs := by
      intro xs
      induction xs with
      | nil => exact List.Perm.refl _
      | cons x rest ih =>
          exact (insertSorted_perm x (sortNatList rest)).trans (ih.cons x)

    have sortNatList_pairwise : ∀ xs : List ℕ, (sortNatList xs).Pairwise (· ≤ ·) := by
      intro xs
      induction xs with
      | nil => simp [sortNatList]
      | cons x rest ih => exact insertSorted_pairwise x (sortNatList rest) ih

    let wfTarget : ℕ → List ℕ := fun m => (List.range m).flatMap (fun k => [k + 1, k + 1])

    have wfTarget_succ : ∀ m : ℕ, wfTarget (m + 1) = wfTarget m ++ [m + 1, m + 1] := by
      intro m
      simp [wfTarget, List.range_succ, List.flatMap_append]

    have wfTarget_mem : ∀ m x : ℕ, x ∈ wfTarget m ↔ 1 ≤ x ∧ x ≤ m := by
      intro m x
      simp only [wfTarget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨k, hk, rfl | rfl⟩ <;> omega
      · rintro ⟨hx1, hx2⟩
        exact ⟨x - 1, by omega, Or.inl (by omega)⟩

    have wfTarget_pairwise : ∀ m : ℕ, (wfTarget m).Pairwise (· ≤ ·) := by
      intro m
      induction m with
      | zero => simp [wfTarget]
      | succ m ih =>
          rw [wfTarget_succ, List.pairwise_append]
          refine ⟨ih, by simp, ?_⟩
          intro a ha b hb
          have ha' := (wfTarget_mem m a).mp ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          omega

    have wfTarget_count : ∀ m x : ℕ,
        (wfTarget m).count x = if 1 ≤ x ∧ x ≤ m then 2 else 0 := by
      intro m x
      induction m with
      | zero => simp [wfTarget]; omega
      | succ m ih =>
          rw [wfTarget_succ, List.count_append, ih]
          simp only [List.count_cons, List.count_nil, beq_iff_eq]
          split_ifs <;> omega

    have wf_iff_count : ∀ D : PlanarDiagram,
        IsWellFormedDiagram D ↔
          (1 ≤ D.length ∧
            ∀ x : ℕ, (diagramAllArcsFlat D).count x =
              if 1 ≤ x ∧ x ≤ 2 * D.length then 2 else 0) := by
      intro D
      unfold IsWellFormedDiagram isWellFormedDiagramBool
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
      change (1 ≤ D.length ∧ sortNatList (diagramAllArcsFlat D) = wfTarget (2 * D.length)) ↔ _
      constructor
      · rintro ⟨hn, hsort⟩
        refine ⟨hn, ?_⟩
        intro x
        have hp : (diagramAllArcsFlat D).Perm (wfTarget (2 * D.length)) := by
          rw [← hsort]
          exact (sortNatList_perm _).symm
        rw [List.perm_iff_count.mp hp x, wfTarget_count]
      · rintro ⟨hn, hcnt⟩
        refine ⟨hn, ?_⟩
        have hp1 : (diagramAllArcsFlat D).Perm (wfTarget (2 * D.length)) := by
          rw [List.perm_iff_count]
          intro x
          rw [hcnt x, wfTarget_count]
        have hp2 : (sortNatList (diagramAllArcsFlat D)).Perm (wfTarget (2 * D.length)) :=
          (sortNatList_perm _).trans hp1
        exact hp2.eq_of_pairwise' (sortNatList_pairwise _) (wfTarget_pairwise _)

    have count_eq_filter_range : ∀ (xs : List ℕ) (a : ℕ),
        xs.count a = ((List.range xs.length).filter (fun q => xs.getD q 0 == a)).length := by
      intro xs a
      induction xs using List.reverseRecOn with
      | nil => simp
      | append_singleton xs y ih =>
          rw [List.length_append, List.length_singleton, List.range_succ,
            List.filter_append, List.length_append, List.count_append, ih]
          have hcong : (List.range xs.length).filter (fun q => (xs ++ [y]).getD q 0 == a) =
              (List.range xs.length).filter (fun q => xs.getD q 0 == a) := by
            apply List.filter_congr
            intro q hq
            rw [getD_append_left xs [y] q 0 (List.mem_range.mp hq)]
          rw [hcong]
          have hlast : (xs ++ [y]).getD xs.length 0 = y := by
            rw [getD_append_right xs [y] xs.length 0 (le_refl _) (by simp)]
            simp
          by_cases hya : y = a
          · subst hya
            simp only [List.filter, hlast, beq_self_eq_true, List.count_cons, List.count_nil,
              List.length_singleton, ↓reduceIte]
          · have hbeq : (y == a) = false := beq_false_of_ne hya
            simp only [List.filter, hlast, hbeq, List.count_cons, List.count_nil,
              List.length_nil, Bool.false_eq_true, ↓reduceIte]

    
    have wf_sigmaArcFlat_spec : ∀ D : PlanarDiagram, IsWellFormedDiagram D →
        (1 ≤ D.length) ∧
        (∀ p < 4 * D.length,
          sigmaArcFlat D p < 4 * D.length ∧
          sigmaArcFlat D p ≠ p ∧
          (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * D.length) ∧
          (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
          sigmaArcFlat D (sigmaArcFlat D p) = p ∧
          ∀ q < 4 * D.length,
            (q = sigmaArcFlat D p ↔
              q ≠ p ∧ (diagramAllArcsFlat D).getD q 0 = (diagramAllArcsFlat D).getD p 0)) ∧
        (∀ a ∈ Set.Icc 1 (2 * D.length),
          ∃ u < 4 * D.length, (diagramAllArcsFlat D).getD u 0 = a) := by
      intro D hWF
      obtain ⟨hn, hcnt⟩ := (wf_iff_count D).mp hWF
      set n := D.length with hn_def
      set arcs := diagramAllArcsFlat D with harcs_def
      have harcs_len : arcs.length = 4 * n := arcs_len D
      have h_two_ports : ∀ a ∈ Set.Icc 1 (2 * n),
          ∃ u v : ℕ, u < 4 * n ∧ v < 4 * n ∧ u ≠ v ∧
            arcs.getD u 0 = a ∧ arcs.getD v 0 = a ∧
            ∀ q < 4 * n, (arcs.getD q 0 = a ↔ q = u ∨ q = v) := by
        intro a ha
        rcases Set.mem_Icc.mp ha with ⟨ha1, ha2⟩
        set F := (List.range (4 * n)).filter (fun q => arcs.getD q 0 == a) with hF_def
        have hF_nd : F.Nodup := List.Nodup.filter _ List.nodup_range
        have hF_len : F.length = 2 := by
          have hc := count_eq_filter_range arcs a
          rw [harcs_len] at hc
          have hc2 := hcnt a
          rw [if_pos ⟨ha1, ha2⟩] at hc2
          rw [hF_def, ← hc, hc2]
        have hF_mem : ∀ q : ℕ, q ∈ F ↔ q < 4 * n ∧ arcs.getD q 0 = a := by
          intro q
          rw [hF_def]
          simp only [List.mem_filter, List.mem_range, beq_iff_eq]
        rcases F with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
        · simp at hF_len
        · simp at hF_len
        · have huv : u ≠ v := by
            intro heq
            exact (List.nodup_cons.mp hF_nd).1 (by simp [heq])
          obtain ⟨hu_lt, hu_eq⟩ := (hF_mem u).mp (by simp)
          obtain ⟨hv_lt, hv_eq⟩ := (hF_mem v).mp (by simp)
          refine ⟨u, v, hu_lt, hv_lt, huv, hu_eq, hv_eq, ?_⟩
          intro q hq
          constructor
          · intro hqa
            have hqm : q ∈ [u, v] := (hF_mem q).mpr ⟨hq, hqa⟩
            simpa using hqm
          · rintro (rfl | rfl)
            · exact hu_eq
            · exact hv_eq
        · simp at hF_len
      have h_arc_in_Icc : ∀ p < 4 * n, arcs.getD p 0 ∈ Set.Icc 1 (2 * n) := by
        intro p hp
        have hp' : p < arcs.length := by omega
        have hmem : arcs.getD p 0 ∈ arcs := by
          rw [List.getD_eq_getElem arcs 0 hp']
          exact List.getElem_mem hp'
        have hc_ne : arcs.count (arcs.getD p 0) ≠ 0 :=
          fun h0 => List.count_eq_zero.mp h0 hmem
        have hc_val := hcnt (arcs.getD p 0)
        rw [hc_val] at hc_ne
        split_ifs at hc_ne with hIcc
        · exact Set.mem_Icc.mpr hIcc
        · exact False.elim (hc_ne rfl)
      have h_sigma_char : ∀ p < 4 * n,
          sigmaArcFlat D p < 4 * n ∧
          sigmaArcFlat D p ≠ p ∧
          arcs.getD (sigmaArcFlat D p) 0 = arcs.getD p 0 ∧
          ∀ q < 4 * n,
            (q = sigmaArcFlat D p ↔ q ≠ p ∧ arcs.getD q 0 = arcs.getD p 0) := by
        intro p hp
        have ha := h_arc_in_Icc p hp
        obtain ⟨u, v, hu_lt, hv_lt, huv, hu_eq, hv_eq, h_iff⟩ := h_two_ports (arcs.getD p 0) ha
        have hp_uv : p = u ∨ p = v := (h_iff p hp).mp rfl
        let q₀ := if p = u then v else u
        have hq₀_lt : q₀ < 4 * n := by dsimp [q₀]; split_ifs <;> assumption
        have hq₀_ne : q₀ ≠ p := by
          dsimp [q₀]
          rcases hp_uv with rfl | rfl
          · simp [huv.symm]
          · rw [if_neg huv.symm]; exact huv
        have hq₀_eq : arcs.getD q₀ 0 = arcs.getD p 0 := by
          dsimp [q₀]; split_ifs <;> assumption
        have hq₀_uniq : ∀ q < 4 * n, (q ≠ p ∧ arcs.getD q 0 = arcs.getD p 0) ↔ q = q₀ := by
          intro q hq
          constructor
          · rintro ⟨hqne, hqa⟩
            have hquv : q = u ∨ q = v := (h_iff q hq).mp hqa
            dsimp [q₀]
            rcases hp_uv with rfl | rfl <;> rcases hquv with rfl | rfl
            · exact False.elim (hqne rfl)
            · simp
            · rw [if_neg huv.symm]
            · exact False.elim (hqne rfl)
          · rintro rfl
            exact ⟨hq₀_ne, hq₀_eq⟩
        have hsigma_eq : sigmaArcFlat D p = q₀ := by
          unfold sigmaArcFlat
          rw [← harcs_def, ← hn_def]
          dsimp only
          cases hfind : (List.range (4 * n)).find?
              (fun q => (q != p) && (arcs.getD q 0 == arcs.getD p 0)) with
          | none =>
              exfalso
              have hnone := List.find?_eq_none.mp hfind q₀ (List.mem_range.mpr hq₀_lt)
              have hpred : ((q₀ != p) && (arcs.getD q₀ 0 == arcs.getD p 0)) = true := by
                rw [hq₀_eq]
                simp [hq₀_ne]
              exact hnone hpred
          | some q =>
              have hq_mem : q < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
              have hq_pred := List.find?_some hfind
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hq_pred
              exact (hq₀_uniq q hq_mem).mp hq_pred
        rw [hsigma_eq]
        refine ⟨hq₀_lt, hq₀_ne, hq₀_eq, ?_⟩
        intro q hq
        exact (hq₀_uniq q hq).symm
      refine ⟨hn, ?_, ?_⟩
      · intro p hp
        obtain ⟨hs_lt, hs_ne, hs_eq, hs_iff⟩ := h_sigma_char p hp
        obtain ⟨_, _, _, hs2_iff⟩ := h_sigma_char (sigmaArcFlat D p) hs_lt
        have invol : sigmaArcFlat D (sigmaArcFlat D p) = p :=
          ((hs2_iff p hp).mpr ⟨hs_ne.symm, hs_eq.symm⟩).symm
        exact ⟨hs_lt, hs_ne, h_arc_in_Icc p hp, hs_eq, invol, hs_iff⟩
      · intro a ha
        obtain ⟨u, _, hu_lt, _, _, hu_eq, _, _⟩ := h_two_ports a ha
        exact ⟨u, hu_lt, hu_eq⟩

    
    have hFwd : ∀ L : CheckerboardLink,
        IsValidCheckerboardLink L → 1 ≤ L.crossings.length →
        let D := L.crossings
        let n := D.length
        (∀ p < 4 * n,
          sigmaArcFlat D p < 4 * n ∧
          sigmaArcFlat D p ≠ p ∧
          sigmaArcFlat D (sigmaArcFlat D p) = p ∧
          (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * n) ∧
          (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
          refPortIn D (sigmaArcFlat D p) = !refPortIn D p ∧
          L.cornerColor.getD (sigmaArcFlat D p) false = !L.cornerColor.getD p false ∧
          L.portSurfComp.getD (sigmaArcFlat D p) 0 = L.portSurfComp.getD p 0) ∧
        (∀ a ∈ Set.Icc 1 (2 * n),
          let pEnt := entryPortOfArc D a
          pEnt < 4 * n ∧
          (diagramAllArcsFlat D).getD pEnt 0 = a ∧
          refPortIn D pEnt = true ∧
          ∀ q < 4 * n,
            ((diagramAllArcsFlat D).getD q 0 = a ↔ q = pEnt ∨ q = sigmaArcFlat D pEnt)) ∧
        (∀ a ∈ Set.Icc 1 (2 * n), ∀ aNew : ℕ,
          let D₁ := replaceArcAtEntry D a aNew
          D₁.length = n ∧
          (∀ r < n,
            crossingIsPos (D₁.getD r (0, 0, 0, 0, true)) =
              crossingIsPos (D.getD r (0, 0, 0, 0, true))) ∧
          (∀ p < 4 * n,
            (diagramAllArcsFlat D₁).getD p 0 =
              if p = entryPortOfArc D a then aNew else (diagramAllArcsFlat D).getD p 0)) ∧
        (∀ a₁ ∈ Set.Icc 1 (2 * n), ∀ a₂ ∈ Set.Icc 1 (2 * n), ∀ a'₁ a'₂ : ℕ,
          a₁ ≠ a₂ → a'₁ ≠ a₂ →
          let D₂ := replaceArcAtEntry (replaceArcAtEntry D a₁ a'₁) a₂ a'₂
          D₂.length = n ∧
          (∀ r < n,
            crossingIsPos (D₂.getD r (0, 0, 0, 0, true)) =
              crossingIsPos (D.getD r (0, 0, 0, 0, true))) ∧
          (∀ p < 4 * n,
            (diagramAllArcsFlat D₂).getD p 0 =
              if p = entryPortOfArc D a₁ then a'₁
              else if p = entryPortOfArc D a₂ then a'₂
              else (diagramAllArcsFlat D).getD p 0)) := by
      intro L hVal hn
      rcases hVal with ⟨hDisj, hCcLen, hFrcLen, hScLen, hFscLen, hCB1, hCB2, hScArc, _, _, _, _⟩
      have ⟨hWF, hPol⟩ : IsWellFormedDiagram L.crossings ∧
          ∀ p < 4 * L.crossings.length,
            refPortIn L.crossings (sigmaArcFlat L.crossings p) = !refPortIn L.crossings p := by
        rcases hDisj with ⟨hn0, _⟩ | hwf
        · omega
        · exact hwf
      obtain ⟨_, hSig, hSurj⟩ := wf_sigmaArcFlat_spec L.crossings hWF
      set D := L.crossings with hD_def
      set n := D.length with hn_def
      have hPortProps : ∀ p < 4 * n,
          sigmaArcFlat D p < 4 * n ∧
          sigmaArcFlat D p ≠ p ∧
          sigmaArcFlat D (sigmaArcFlat D p) = p ∧
          (diagramAllArcsFlat D).getD p 0 ∈ Set.Icc 1 (2 * n) ∧
          (diagramAllArcsFlat D).getD (sigmaArcFlat D p) 0 = (diagramAllArcsFlat D).getD p 0 ∧
          refPortIn D (sigmaArcFlat D p) = !refPortIn D p ∧
          L.cornerColor.getD (sigmaArcFlat D p) false = !L.cornerColor.getD p false ∧
          L.portSurfComp.getD (sigmaArcFlat D p) 0 = L.portSurfComp.getD p 0 := by
        intro p hp
        obtain ⟨hs_lt, hs_ne, h_icc, hs_eq, hs_inv, _⟩ := hSig p hp
        have hr : p / 4 < n := by omega
        have hj : p % 4 < 4 := by omega
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        let j3 := (p % 4 + 3) % 4
        have hj3 : j3 < 4 := by omega
        have hj3_1 : (j3 + 1) % 4 = p % 4 := by dsimp [j3]; omega
        have hcb1_j3 := hCB1 (p / 4) hr j3 hj3
        rw [hj3_1, hp_eq] at hcb1_j3
        have h_j3_col : L.cornerColor.getD (4 * (p / 4) + j3) false = !L.cornerColor.getD p false :=
          bool_eq_not_symm _ _ hcb1_j3
        have hcb2_p := hCB2 (p / 4) hr (p % 4) hj
        rw [hp_eq] at hcb2_p
        have h_col : L.cornerColor.getD (sigmaArcFlat D p) false = !L.cornerColor.getD p false :=
          hcb2_p.trans h_j3_col
        exact ⟨hs_lt, hs_ne, hs_inv, h_icc, hs_eq, hPol p hp, h_col, hScArc p hp⟩
      have hEntryProps : ∀ a ∈ Set.Icc 1 (2 * n),
          let pEnt := entryPortOfArc D a
          pEnt < 4 * n ∧
          (diagramAllArcsFlat D).getD pEnt 0 = a ∧
          refPortIn D pEnt = true ∧
          ∀ q < 4 * n,
            ((diagramAllArcsFlat D).getD q 0 = a ↔ q = pEnt ∨ q = sigmaArcFlat D pEnt) := by
        intro a ha
        obtain ⟨u, hu_lt, hu_eq⟩ := hSurj a ha
        obtain ⟨hv_lt, huv_ne, _, hv_eq_u, huv_inv, hu_iff⟩ := hSig u hu_lt
        set v := sigmaArcFlat D u with hv_def
        have hv_eq : (diagramAllArcsFlat D).getD v 0 = a := hv_eq_u.trans hu_eq
        have hv_pol : refPortIn D v = !refPortIn D u := hPol u hu_lt
        let p₀ := if refPortIn D u then u else v
        have hp₀_lt : p₀ < 4 * n := by dsimp [p₀]; split_ifs <;> assumption
        have hp₀_eq : (diagramAllArcsFlat D).getD p₀ 0 = a := by dsimp [p₀]; split_ifs <;> assumption
        have hp₀_in : refPortIn D p₀ = true := by
          dsimp [p₀]
          cases hru : refPortIn D u
          · simp [hv_pol, hru]
          · simp [hru]
        have hp₀_all : ∀ q < 4 * n,
            (diagramAllArcsFlat D).getD q 0 = a ↔ q = p₀ ∨ q = sigmaArcFlat D p₀ := by
          intro q hq
          have hq_uv : (diagramAllArcsFlat D).getD q 0 = a ↔ q = u ∨ q = v := by
            constructor
            · intro hqa
              by_cases hqu : q = u
              · exact Or.inl hqu
              · exact Or.inr ((hu_iff q hq).mpr ⟨hqu, hqa.trans hu_eq.symm⟩)
            · rintro (rfl | rfl)
              · exact hu_eq
              · exact hv_eq
          rw [hq_uv]
          dsimp [p₀]
          cases hru : refPortIn D u
          · simp only [Bool.false_eq_true, if_false]
            rw [hv_def, huv_inv]
            exact or_comm
          · simp [hv_def]
        have hp₀_uniq : ∀ q < 4 * n,
            ((diagramAllArcsFlat D).getD q 0 = a ∧ refPortIn D q = true) ↔ q = p₀ := by
          intro q hq
          constructor
          · rintro ⟨hqa, hqin⟩
            rcases (hp₀_all q hq).mp hqa with rfl | rfl
            · rfl
            · exfalso
              have hpol0 : refPortIn D (sigmaArcFlat D p₀) = !refPortIn D p₀ := hPol p₀ hp₀_lt
              rw [hp₀_in] at hpol0
              rw [hpol0] at hqin
              cases hqin
          · rintro rfl
            exact ⟨hp₀_eq, hp₀_in⟩
        have hent_eq : entryPortOfArc D a = p₀ := by
          unfold entryPortOfArc
          rw [← hn_def]
          cases hfind : (List.range (4 * n)).find?
              (fun p => ((diagramAllArcsFlat D).getD p 0 == a) && refPortIn D p) with
          | none =>
              exfalso
              have hnone := List.find?_eq_none.mp hfind p₀ (List.mem_range.mpr hp₀_lt)
              have hpred : (((diagramAllArcsFlat D).getD p₀ 0 == a) && refPortIn D p₀) = true := by
                rw [hp₀_eq, hp₀_in]
                simp
              exact hnone hpred
          | some q =>
              have hq_lt : q < 4 * n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
              have hq_pred := List.find?_some hfind
              simp only [Bool.and_eq_true, beq_iff_eq] at hq_pred
              exact (hp₀_uniq q hq_lt).mp hq_pred
        dsimp only
        rw [hent_eq]
        exact ⟨hp₀_lt, hp₀_eq, hp₀_in, hp₀_all⟩
      have hRep1 : ∀ a ∈ Set.Icc 1 (2 * n), ∀ aNew : ℕ,
          let D₁ := replaceArcAtEntry D a aNew
          D₁.length = n ∧
          (∀ r < n,
            crossingIsPos (D₁.getD r (0, 0, 0, 0, true)) =
              crossingIsPos (D.getD r (0, 0, 0, 0, true))) ∧
          (∀ p < 4 * n,
            (diagramAllArcsFlat D₁).getD p 0 =
              if p = entryPortOfArc D a then aNew else (diagramAllArcsFlat D).getD p 0) := by
        intro a ha aNew
        obtain ⟨hlen1, hpos1, harc1⟩ := replaceArcAtEntry_raw D a aNew
        obtain ⟨hpEnt_lt, hpEnt_eq, hpEnt_in, hpEnt_all⟩ := hEntryProps a ha
        refine ⟨hlen1, hpos1, ?_⟩
        intro p hp
        rw [harc1 p hp]
        have hiff : ((diagramAllArcsFlat D).getD p 0 = a ∧ refPortIn D p = true) ↔
            p = entryPortOfArc D a := by
          constructor
          · rintro ⟨hpa, hpin⟩
            rcases (hpEnt_all p hp).mp hpa with h1 | h2
            · exact h1
            · exfalso
              have hpol_ent : refPortIn D (sigmaArcFlat D (entryPortOfArc D a)) =
                  !refPortIn D (entryPortOfArc D a) := hPol (entryPortOfArc D a) hpEnt_lt
              rw [hpEnt_in, ← h2] at hpol_ent
              rw [hpol_ent] at hpin
              cases hpin
          · rintro rfl
            exact ⟨hpEnt_eq, hpEnt_in⟩
        exact if_congr hiff rfl rfl
      have hRep2 : ∀ a₁ ∈ Set.Icc 1 (2 * n), ∀ a₂ ∈ Set.Icc 1 (2 * n), ∀ a'₁ a'₂ : ℕ,
          a₁ ≠ a₂ → a'₁ ≠ a₂ →
          let D₂ := replaceArcAtEntry (replaceArcAtEntry D a₁ a'₁) a₂ a'₂
          D₂.length = n ∧
          (∀ r < n,
            crossingIsPos (D₂.getD r (0, 0, 0, 0, true)) =
              crossingIsPos (D.getD r (0, 0, 0, 0, true))) ∧
          (∀ p < 4 * n,
            (diagramAllArcsFlat D₂).getD p 0 =
              if p = entryPortOfArc D a₁ then a'₁
              else if p = entryPortOfArc D a₂ then a'₂
              else (diagramAllArcsFlat D).getD p 0) := by
        intro a₁ ha₁ a₂ ha₂ a'₁ a'₂ hne12 hne_new
        set D₁ := replaceArcAtEntry D a₁ a'₁ with hD₁_def
        obtain ⟨hlen1, hpos1, harc1⟩ := hRep1 a₁ ha₁ a'₁
        obtain ⟨hlen2, hpos2, harc2⟩ := replaceArcAtEntry_raw D₁ a₂ a'₂
        obtain ⟨hpEnt2_lt, hpEnt2_eq, hpEnt2_in, hpEnt2_all⟩ := hEntryProps a₂ ha₂
        obtain ⟨_, hpEnt1_eq, _, _⟩ := hEntryProps a₁ ha₁
        have href1 : ∀ p < 4 * n, refPortIn D₁ p = refPortIn D p := by
          intro p hp
          simpa using refPortIn_prefix D D₁ [] p hlen1 hpos1 hp
        refine ⟨hlen2.trans hlen1, ?_, ?_⟩
        · intro r hr
          exact (hpos2 r (by rw [hlen1]; exact hr)).trans (hpos1 r hr)
        · intro p hp
          rw [harc2 p (by rw [hlen1]; exact hp), harc1 p hp, href1 p hp]
          by_cases hp1 : p = entryPortOfArc D a₁
          · subst hp1
            simp [hne_new]
          · rw [if_neg hp1, if_neg hp1]
            have hiff2 : ((diagramAllArcsFlat D).getD p 0 = a₂ ∧ refPortIn D p = true) ↔
                p = entryPortOfArc D a₂ := by
              constructor
              · rintro ⟨hpa, hpin⟩
                rcases (hpEnt2_all p hp).mp hpa with h1 | h2
                · exact h1
                · exfalso
                  have hpol_ent : refPortIn D (sigmaArcFlat D (entryPortOfArc D a₂)) =
                      !refPortIn D (entryPortOfArc D a₂) := hPol (entryPortOfArc D a₂) hpEnt2_lt
                  rw [hpEnt2_in, ← h2] at hpol_ent
                  rw [hpol_ent] at hpin
                  cases hpin
              · rintro rfl
                exact ⟨hpEnt2_eq, hpEnt2_in⟩
            exact if_congr hiff2 rfl rfl
      exact ⟨hPortProps, hEntryProps, hRep1, hRep2⟩

    
    have sum_count_eq_filter : ∀ (T : Finset ℕ) (xs : List ℕ),
        (∑ a ∈ T, xs.count a) = (xs.filter (fun x => decide (x ∈ T))).length := by
      intro T xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
          have hc : ∀ a : ℕ, (x :: rest).count a = (if a = x then 1 else 0) + rest.count a := by
            intro a
            simp only [List.count_cons, beq_iff_eq]
            split_ifs <;> omega
          simp_rw [hc]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ih]
          simp only [List.filter]
          split_ifs with hx <;> simp [hx] <;> omega

    have filter_len_eq_imp_all : ∀ (pred : ℕ → Bool) (xs : List ℕ),
        (xs.filter pred).length = xs.length → ∀ x ∈ xs, pred x = true := by
      intro pred xs
      induction xs with
      | nil => intro _ x hx; simp at hx
      | cons y rest ih =>
          intro hlen x hx
          simp only [List.filter] at hlen
          cases hpy : pred y
          · rw [hpy] at hlen
            exfalso
            have hle := List.length_filter_le pred rest
            simp at hlen
            omega
          · rw [hpy] at hlen
            simp only [List.length_cons] at hlen
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hpy
            · exact ih (by omega) x hmem

    have hBwd : ∀ (L' : CheckerboardLink) (τ : ℕ → ℕ),
        1 ≤ L'.crossings.length →
        (∀ p < 4 * L'.crossings.length,
          τ p < 4 * L'.crossings.length ∧
          τ p ≠ p ∧
          (diagramAllArcsFlat L'.crossings).getD (τ p) 0 =
            (diagramAllArcsFlat L'.crossings).getD p 0 ∧
          refPortIn L'.crossings (τ p) = !refPortIn L'.crossings p ∧
          L'.cornerColor.getD (τ p) false = !L'.cornerColor.getD p false ∧
          L'.portSurfComp.getD (τ p) 0 = L'.portSurfComp.getD p 0) →
        (∀ a ∈ Set.Icc 1 (2 * L'.crossings.length),
          ∃ p < 4 * L'.crossings.length, (diagramAllArcsFlat L'.crossings).getD p 0 = a) →
        L'.cornerColor.length = 4 * L'.crossings.length →
        L'.freeRightColor.length = L'.numFree →
        L'.portSurfComp.length = 4 * L'.crossings.length →
        L'.freeSurfComp.length = L'.numFree →
        (∀ r < L'.crossings.length, ∀ j < 4,
          L'.cornerColor.getD (4 * r + (j + 1) % 4) false =
            !L'.cornerColor.getD (4 * r + j) false) →
        (∀ r < L'.crossings.length, ∀ j < 4,
          L'.portSurfComp.getD (4 * r + (j + 2) % 4) 0 =
            L'.portSurfComp.getD (4 * r + j) 0) →
        (∀ α ∈ L'.portSurfComp, α ≤ L'.numSecondComps) →
        (∀ α ∈ L'.freeSurfComp, α ≤ L'.numSecondComps) →
        (∀ α ≤ L'.numSecondComps, α ∈ L'.portSurfComp ++ L'.freeSurfComp) →
        IsValidCheckerboardLink L' := by
      intro L' τ hn' hτ hSurj hCcLen hFrcLen hScLen hFscLen hCB1 hScOpp hScP hScF hScSurj
      set D' := L'.crossings with hD'_def
      set n' := D'.length with hn'_def
      set arcs' := diagramAllArcsFlat D' with harcs'_def
      have harcs_len : arcs'.length = 4 * n' := arcs_len D'
      let S : Finset ℕ := Finset.Icc 1 (2 * n')
      have hS_card : S.card = 2 * n' := by
        dsimp [S]
        rw [Nat.card_Icc]
        omega
      have h_two_le : ∀ a ∈ S, 2 ≤ arcs'.count a := by
        intro a ha
        have ha_set : a ∈ Set.Icc 1 (2 * n') := Set.mem_Icc.mpr (Finset.mem_Icc.mp ha)
        obtain ⟨p₁, hp₁, hp₁_eq⟩ := hSurj a ha_set
        obtain ⟨hp₂, hp₂_ne, hp₂_eq_p₁, _, _, _⟩ := hτ p₁ hp₁
        set p₂ := τ p₁
        have hp₂_eq : arcs'.getD p₂ 0 = a := hp₂_eq_p₁.trans hp₁_eq
        set F := (List.range (4 * n')).filter (fun q => arcs'.getD q 0 == a) with hF_def
        have hcnt_F : arcs'.count a = F.length := by
          have hc := count_eq_filter_range arcs' a
          rw [harcs_len] at hc
          exact hc
        have hp₁_F : p₁ ∈ F := by
          rw [hF_def]
          simp only [List.mem_filter, List.mem_range, beq_iff_eq]
          exact ⟨hp₁, hp₁_eq⟩
        have hp₂_F : p₂ ∈ F := by
          rw [hF_def]
          simp only [List.mem_filter, List.mem_range, beq_iff_eq]
          exact ⟨hp₂, hp₂_eq⟩
        rw [hcnt_F]
        rcases F with _ | ⟨u, _ | ⟨v, rest⟩⟩
        · simp at hp₁_F
        · simp only [List.mem_singleton] at hp₁_F hp₂_F
          exact False.elim (hp₂_ne (hp₂_F.trans hp₁_F.symm))
        · simp
      have h_sum_lo : 4 * n' ≤ ∑ a ∈ S, arcs'.count a := by
        have hconst : (∑ _a ∈ S, (2 : ℕ)) = 4 * n' := by
          rw [Finset.sum_const, hS_card, smul_eq_mul]
          omega
        rw [← hconst]
        exact Finset.sum_le_sum h_two_le
      have h_sum_hi : (∑ a ∈ S, arcs'.count a) ≤ 4 * n' := by
        rw [sum_count_eq_filter S arcs']
        exact (List.length_filter_le _ arcs').trans (le_of_eq harcs_len)
      have h_sum_eq : (∑ _a ∈ S, (2 : ℕ)) = ∑ a ∈ S, arcs'.count a := by
        have hconst : (∑ _a ∈ S, (2 : ℕ)) = 4 * n' := by
          rw [Finset.sum_const, hS_card, smul_eq_mul]
          omega
        omega
      have h_cnt_S : ∀ a ∈ S, arcs'.count a = 2 := by
        intro a ha
        exact ((Finset.sum_eq_sum_iff_of_le h_two_le).mp h_sum_eq a ha).symm
      have h_filt_eq : (arcs'.filter (fun x => decide (x ∈ S))).length = arcs'.length := by
        rw [← sum_count_eq_filter S arcs', harcs_len]
        omega
      have h_all_in_S : ∀ x ∈ arcs', x ∈ S := by
        intro x hx
        exact of_decide_eq_true (filter_len_eq_imp_all _ arcs' h_filt_eq x hx)
      have hWF' : IsWellFormedDiagram D' := by
        rw [wf_iff_count]
        refine ⟨hn', ?_⟩
        intro x
        rw [← harcs'_def, ← hn'_def]
        split_ifs with hx
        · exact h_cnt_S x (Finset.mem_Icc.mpr hx)
        · apply List.count_eq_zero.mpr
          intro hmem
          exact hx (Finset.mem_Icc.mp (h_all_in_S x hmem))
      obtain ⟨_, hSig', _⟩ := wf_sigmaArcFlat_spec D' hWF'
      have h_sigma_eq_τ : ∀ p < 4 * n', sigmaArcFlat D' p = τ p := by
        intro p hp
        obtain ⟨hτ_lt, hτ_ne, hτ_arc, _, _, _⟩ := hτ p hp
        exact (((hSig' p hp).2.2.2.2.2 (τ p) hτ_lt).mpr ⟨hτ_ne, hτ_arc⟩).symm
      refine ⟨Or.inr ⟨hWF', ?_⟩, hCcLen, hFrcLen, hScLen, hFscLen, hCB1, ?_, ?_, hScOpp,
        hScP, hScF, hScSurj⟩
      · intro p hp
        rw [h_sigma_eq_τ p hp]
        exact (hτ p hp).2.2.2.1
      · intro r hr j hj
        have hr' : r < n' := by rw [hn'_def, hD'_def]; exact hr
        have hp : 4 * r + j < 4 * n' := by omega
        rw [h_sigma_eq_τ (4 * r + j) hp, (hτ (4 * r + j) hp).2.2.2.2.1]
        let j3 := (j + 3) % 4
        have hj3 : j3 < 4 := by omega
        have hj3_1 : (j3 + 1) % 4 = j := by dsimp [j3]; omega
        have hcb := hCB1 r hr j3 hj3
        rw [hj3_1] at hcb
        exact (bool_eq_not_symm _ _ hcb).symm
      · intro p hp
        rw [h_sigma_eq_τ p hp]
        exact (hτ p hp).2.2.2.2.2

    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · 
      
      
      intro L π hVal hBij
      set D := L.crossings with hD_def
      set n := D.length with hn_def
      set D' := relabelCrossingArcs π D with hD'_def
      set L' : CheckerboardLink := { L with crossings := D' } with hL'_def
      have hlen' : D'.length = n := by
        simp [hD'_def, relabelCrossingArcs, hn_def]
      by_cases hn0 : n = 0
      · rcases hVal with ⟨hDisj, hCcLen, hFrcLen, hScLen, hFscLen,
          _, _, _, _, hScP, hScF, hScSurj⟩
        have hFree : 1 ≤ L.numFree := by
          rcases hDisj with ⟨_, hf⟩ | ⟨hwf, _⟩
          · exact hf
          · obtain ⟨hn1, _⟩ := (wf_iff_count D).mp hwf
            omega
        refine ⟨Or.inl ⟨by simp [hL'_def, hlen', hn0], hFree⟩,
          by simpa [hL'_def, hlen'] using hCcLen,
          hFrcLen,
          by simpa [hL'_def, hlen'] using hScLen,
          hFscLen,
          fun r hr => by simp [hL'_def, hlen', hn0] at hr,
          fun r hr => by simp [hL'_def, hlen', hn0] at hr,
          fun p hp => by simp [hL'_def, hlen', hn0] at hp,
          fun r hr => by simp [hL'_def, hlen', hn0] at hr,
          hScP, hScF, hScSurj⟩
      · have hn : 1 ≤ n := by omega
        obtain ⟨hPort, _, _, _⟩ := hFwd L hVal hn
        have hWF : IsWellFormedDiagram D := by
          rcases hVal.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
          · rw [← hD_def, ← hn_def] at h0; omega
          · exact hwf
        obtain ⟨_, _, hSurj⟩ := wf_sigmaArcFlat_spec D hWF
        have hRelabelArcs : ∀ E : PlanarDiagram,
            diagramAllArcsFlat (relabelCrossingArcs π E) = (diagramAllArcsFlat E).map π := by
          intro E
          induction E with
          | nil => rfl
          | cons c rest ih =>
              simp [relabelCrossingArcs, diagramAllArcsFlat]
              exact ih
        have hArcGet : ∀ p < 4 * n,
            (diagramAllArcsFlat D').getD p 0 = π ((diagramAllArcsFlat D).getD p 0) := by
          intro p hp
          have hlen_a : (diagramAllArcsFlat D).length = 4 * n := arcs_len D
          have hp_a : p < (diagramAllArcsFlat D).length := by omega
          have hp_m : p < ((diagramAllArcsFlat D).map π).length := by simp [hp_a]
          rw [hD'_def, hRelabelArcs D,
            List.getD_eq_getElem _ 0 hp_m,
            List.getElem_map,
            List.getD_eq_getElem _ 0 hp_a]
        have hPosEq : ∀ r < n,
            crossingIsPos (D'.getD r (0, 0, 0, 0, true)) =
              crossingIsPos (D.getD r (0, 0, 0, 0, true)) := by
          intro r hr
          have hr' : r < D'.length := by omega
          rw [List.getD_eq_getElem D' _ hr', List.getD_eq_getElem D _ hr]
          simp [hD'_def, relabelCrossingArcs, crossingIsPos]
        have hRefEq : ∀ p < 4 * n, refPortIn D' p = refPortIn D p := by
          intro p hp
          simpa using refPortIn_prefix D D' [] p hlen' hPosEq hp
        apply hBwd L' (sigmaArcFlat D) (by simp [hL'_def, hlen', hn])
        · intro p hp
          simp only [hL'_def, hlen'] at hp ⊢
          obtain ⟨hs_lt, hs_ne, _, _, hs_arc, hs_ref, hs_col, hs_sc⟩ := hPort p hp
          rw [hArcGet _ hs_lt, hArcGet p hp, hs_arc,
            hRefEq _ hs_lt, hRefEq p hp, hs_ref]
          exact ⟨hs_lt, hs_ne, rfl, rfl, hs_col, hs_sc⟩
        · intro b hb
          simp only [hL'_def, hlen'] at hb ⊢
          obtain ⟨a, ha_mem, hπa⟩ := hBij.surjOn hb
          obtain ⟨u, hu_lt, hu_arc⟩ := hSurj a ha_mem
          refine ⟨u, hu_lt, ?_⟩
          rw [hArcGet u hu_lt, hu_arc, hπa]
        · simpa [hL'_def, hlen'] using hVal.2.1
        · exact hVal.2.2.1
        · simpa [hL'_def, hlen'] using hVal.2.2.2.1
        · exact hVal.2.2.2.2.1
        · intro r hr j hj
          simp only [hL'_def, hlen'] at hr
          exact hVal.2.2.2.2.2.1 r hr j hj
        · intro r hr j hj
          simp only [hL'_def, hlen'] at hr
          exact hVal.2.2.2.2.2.2.2.2.1 r hr j hj
        · exact hVal.2.2.2.2.2.2.2.2.2.1
        · exact hVal.2.2.2.2.2.2.2.2.2.2.1
        · exact hVal.2.2.2.2.2.2.2.2.2.2.2

    · 
      
      
      intro L r hVal hr
      set D := L.crossings with hD_def
      set n := D.length with hn_def
      have hn : 1 ≤ n := by omega
      obtain ⟨hPort, _, _, _⟩ := hFwd L hVal hn
      have hWF : IsWellFormedDiagram D := by
        rcases hVal.1 with ⟨h0, _⟩ | ⟨hwf, _⟩
        · rw [← hD_def, ← hn_def] at h0; omega
        · exact hwf
      obtain ⟨_, _, hSurj⟩ := wf_sigmaArcFlat_spec D hWF
      have hCcLen : L.cornerColor.length = 4 * n := hVal.2.1
      have hScLen : L.portSurfComp.length = 4 * n := hVal.2.2.2.1
      set D' := swapListAdj D r with hD'_def
      set L' : CheckerboardLink :=
        { L with
          crossings := D'
          cornerColor := swapPortBlock4 L.cornerColor r false
          portSurfComp := swapPortBlock4 L.portSurfComp r 0 } with hL'_def
      let swapCr : ℕ → ℕ := fun k =>
        if k = r then r + 1 else if k = r + 1 then r else k
      let φ : ℕ → ℕ := fun p => 4 * swapCr (p / 4) + p % 4
      have hswap_lt : ∀ k < n, swapCr k < n := by
        intro k hk; dsimp [swapCr]; split_ifs <;> omega
      have hswap_inv : ∀ k : ℕ, swapCr (swapCr k) = k := by
        intro k; dsimp [swapCr]; split_ifs <;> omega
      have hφ_lt : ∀ p < 4 * n, φ p < 4 * n := by
        intro p hp
        have hk : p / 4 < n := by omega
        have hsk := hswap_lt (p / 4) hk
        dsimp [φ]; omega
      have hφ_div : ∀ p : ℕ, φ p / 4 = swapCr (p / 4) := by
        intro p; dsimp [φ]; omega
      have hφ_mod : ∀ p : ℕ, φ p % 4 = p % 4 := by
        intro p; dsimp [φ]; omega
      have hφ_inv : ∀ p : ℕ, φ (φ p) = p := by
        intro p
        dsimp only [φ]
        have hd : (4 * swapCr (p / 4) + p % 4) / 4 = swapCr (p / 4) := by omega
        have hm : (4 * swapCr (p / 4) + p % 4) % 4 = p % 4 := by omega
        rw [hd, hm, hswap_inv]
        omega
      have hD'_eq : D' = (D.set r (D[r + 1]'hr)).set (r + 1) (D[r]'(by omega)) := by
        rw [hD'_def]
        unfold swapListAdj
        rw [dif_pos hr]
      have hlen' : D'.length = n := by
        rw [hD'_eq]
        simp [hn_def]
      have hCrGet : ∀ k < n,
          D'.getD k (0, 0, 0, 0, true) = D.getD (swapCr k) (0, 0, 0, 0, true) := by
        intro k hk
        rw [hD'_eq]
        have hk_set : k < ((D.set r (D[r + 1]'hr)).set (r + 1) (D[r]'(by omega))).length := by
          simp; omega
        have hsk : swapCr k < D.length := by rw [← hn_def]; exact hswap_lt k hk
        rw [List.getD_eq_getElem _ _ hk_set, List.getD_eq_getElem D _ hsk]
        simp only [List.getElem_set]
        by_cases hkr1 : r + 1 = k
        · subst hkr1
          have hsw : swapCr (r + 1) = r := by dsimp [swapCr]; split_ifs <;> omega
          simp [hsw]
        · rw [if_neg hkr1]
          by_cases hkr0 : r = k
          · subst hkr0
            have hsw : swapCr r = r + 1 := by dsimp [swapCr]; simp
            simp [hsw]
          · rw [if_neg hkr0]
            have hsw : swapCr k = k := by
              dsimp [swapCr]
              rw [if_neg (Ne.symm hkr0), if_neg (Ne.symm hkr1)]
            simp [hsw]
      have hArcGet : ∀ p < 4 * n,
          (diagramAllArcsFlat D').getD p 0 = (diagramAllArcsFlat D).getD (φ p) 0 := by
        intro p hp
        have hk : p / 4 < n := by omega
        have hj : p % 4 < 4 := by omega
        have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
        have hk' : p / 4 < D'.length := by omega
        have hsk : swapCr (p / 4) < D.length := by rw [← hn_def]; exact hswap_lt (p / 4) hk
        have h1 := arcs_port D' (p / 4) (p % 4) hk' hj
        have h2 := arcs_port D (swapCr (p / 4)) (p % 4) hsk hj
        rw [hp_eq] at h1
        change (diagramAllArcsFlat D).getD (φ p) 0 = _ at h2
        rw [h1, h2, hCrGet (p / 4) hk]
      have hRefGet : ∀ p < 4 * n, refPortIn D' p = refPortIn D (φ p) := by
        intro p hp
        have hp' : p < 4 * D'.length := by omega
        have hφp : φ p < 4 * D.length := by rw [← hn_def]; exact hφ_lt p hp
        rw [refPortIn_lt D' p hp', refPortIn_lt D (φ p) hφp,
          hφ_div p, hφ_mod p, hCrGet (p / 4) (by omega)]
      have hBlockLen : ∀ {α : Type} (xs : List α) (defVal : α),
          (swapPortBlock4 xs r defVal).length = xs.length := by
        intro α xs defVal
        simp [swapPortBlock4]
      have hBlockGet : ∀ {α : Type} (xs : List α) (defVal : α),
          xs.length = 4 * n → ∀ p < 4 * n,
          (swapPortBlock4 xs r defVal).getD p defVal = xs.getD (φ p) defVal := by
        intro α xs defVal hxs p hp
        have hp_len : p < (swapPortBlock4 xs r defVal).length := by simp [swapPortBlock4, hxs, hp]
        rw [List.getD_eq_getElem _ _ hp_len]
        simp only [swapPortBlock4, List.getElem_map, List.getElem_range]
        dsimp only [φ, swapCr]
        by_cases h0 : p / 4 = r
        · simp [h0]
        · have hb0 : (p / 4 == r) = false := beq_false_of_ne h0
          rw [hb0, if_neg Bool.false_ne_true, if_neg h0]
          by_cases h1 : p / 4 = r + 1
          · simp [h1]
          · have hb1 : (p / 4 == r + 1) = false := beq_false_of_ne h1
            have hp_eq : 4 * (p / 4) + p % 4 = p := by omega
            rw [hb1, if_neg Bool.false_ne_true, if_neg h1, hp_eq]
      let τ : ℕ → ℕ := fun p => φ (sigmaArcFlat D (φ p))
      apply hBwd L' τ (by simp [hL'_def, hlen', hn])
      · intro p hp
        simp only [hL'_def, hlen'] at hp ⊢
        have hq_lt : φ p < 4 * n := hφ_lt p hp
        obtain ⟨hqs_lt, hqs_ne, _, _, hqs_arc, hqs_ref, hqs_col, hqs_sc⟩ := hPort (φ p) hq_lt
        have hτ_lt : τ p < 4 * n := hφ_lt _ hqs_lt
        have hτ_ne : τ p ≠ p := by
          intro heq
          apply hqs_ne
          have h1 := congrArg φ heq
          dsimp only [τ] at h1
          rw [hφ_inv] at h1
          exact h1
        have hφτ : φ (τ p) = sigmaArcFlat D (φ p) := hφ_inv _
        rw [hArcGet (τ p) hτ_lt, hArcGet p hp, hφτ, hqs_arc,
          hRefGet (τ p) hτ_lt, hRefGet p hp, hφτ, hqs_ref,
          hBlockGet L.cornerColor false hCcLen (τ p) hτ_lt,
          hBlockGet L.cornerColor false hCcLen p hp, hφτ, hqs_col,
          hBlockGet L.portSurfComp 0 hScLen (τ p) hτ_lt,
          hBlockGet L.portSurfComp 0 hScLen p hp, hφτ, hqs_sc]
        exact ⟨hτ_lt, hτ_ne, rfl, rfl, rfl, rfl⟩
      · intro a ha
        simp only [hL'_def, hlen'] at ha ⊢
        obtain ⟨u, hu_lt, hu_arc⟩ := hSurj a ha
        refine ⟨φ u, hφ_lt u hu_lt, ?_⟩
        rw [hArcGet (φ u) (hφ_lt u hu_lt), hφ_inv u, hu_arc]
      · simp [hL'_def, hBlockLen, hCcLen, hlen']
      · exact hVal.2.2.1
      · simp [hL'_def, hBlockLen, hScLen, hlen']
      · exact hVal.2.2.2.2.1
      · intro k hk j hj
        simp only [hL'_def, hlen'] at hk ⊢
        have hp1 : 4 * k + (j + 1) % 4 < 4 * n := by omega
        have hp2 : 4 * k + j < 4 * n := by omega
        have hφ1 : φ (4 * k + (j + 1) % 4) = 4 * swapCr k + (j + 1) % 4 := by
          dsimp [φ]
          have hd : (4 * k + (j + 1) % 4) / 4 = k := by omega
          have hm : (4 * k + (j + 1) % 4) % 4 = (j + 1) % 4 := by omega
          rw [hd, hm]
        have hφ2 : φ (4 * k + j) = 4 * swapCr k + j := by
          dsimp [φ]
          have hd : (4 * k + j) / 4 = k := by omega
          have hm : (4 * k + j) % 4 = j := by omega
          rw [hd, hm]
        rw [hBlockGet L.cornerColor false hCcLen _ hp1,
          hBlockGet L.cornerColor false hCcLen _ hp2, hφ1, hφ2]
        exact hVal.2.2.2.2.2.1 (swapCr k) (hswap_lt k hk) j hj
      · intro k hk j hj
        simp only [hL'_def, hlen'] at hk ⊢
        have hp1 : 4 * k + (j + 2) % 4 < 4 * n := by omega
        have hp2 : 4 * k + j < 4 * n := by omega
        have hφ1 : φ (4 * k + (j + 2) % 4) = 4 * swapCr k + (j + 2) % 4 := by
          dsimp [φ]
          have hd : (4 * k + (j + 2) % 4) / 4 = k := by omega
          have hm : (4 * k + (j + 2) % 4) % 4 = (j + 2) % 4 := by omega
          rw [hd, hm]
        have hφ2 : φ (4 * k + j) = 4 * swapCr k + j := by
          dsimp [φ]
          have hd : (4 * k + j) / 4 = k := by omega
          have hm : (4 * k + j) % 4 = j := by omega
          rw [hd, hm]
        rw [hBlockGet L.portSurfComp 0 hScLen _ hp1,
          hBlockGet L.portSurfComp 0 hScLen _ hp2, hφ1, hφ2]
        exact hVal.2.2.2.2.2.2.2.2.1 (swapCr k) (hswap_lt k hk) j hj
      · intro β hβ
        simp only [hL'_def] at hβ
        obtain ⟨p, hp_lt, hp_eq⟩ := List.mem_iff_getElem.mp hβ
        have hp_n : p < 4 * n := by simpa [swapPortBlock4, hScLen] using hp_lt
        have hget := hBlockGet L.portSurfComp 0 hScLen p hp_n
        rw [List.getD_eq_getElem _ 0 hp_lt, hp_eq] at hget
        have hφp_len : φ p < L.portSurfComp.length := by rw [hScLen]; exact hφ_lt p hp_n
        rw [List.getD_eq_getElem _ 0 hφp_len] at hget
        have hβ_mem : β ∈ L.portSurfComp := by
          rw [hget]
          exact List.getElem_mem hφp_len
        exact hVal.2.2.2.2.2.2.2.2.2.1 β hβ_mem
      · exact hVal.2.2.2.2.2.2.2.2.2.2.1
      · intro β hβ
        have hmem := hVal.2.2.2.2.2.2.2.2.2.2.2 β hβ
        simp only [hL'_def, List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · left
          obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp h1
          have hq_n : q < 4 * n := by rw [← hScLen]; exact hq_lt
          have hp_n : φ q < 4 * n := hφ_lt q hq_n
          have hp_len : φ q < (swapPortBlock4 L.portSurfComp r 0).length := by
            simp [swapPortBlock4, hScLen, hp_n]
          have hget := hBlockGet L.portSurfComp 0 hScLen (φ q) hp_n
          rw [hφ_inv q, List.getD_eq_getElem _ 0 hq_lt, hq_eq,
            List.getD_eq_getElem _ 0 hp_len] at hget
          rw [← hget]
          exact List.getElem_mem hp_len
        · exact Or.inr h2
    · 
      
      
      intro L v hVal hn
      obtain ⟨hPort, hEntry, hRep1, _⟩ := hFwd L hVal hn
      set D := L.crossings with hD_def
      set n := D.length with hn_def
      have h2n_mem : 2 * n ∈ Set.Icc 1 (2 * n) := by simp; omega
      obtain ⟨hpEnt_lt, hpEnt_arc, hpEnt_in, _⟩ := hEntry (2 * n) h2n_mem
      set pEnt := entryPortOfArc D (2 * n) with hpEnt_def
      set pOut := sigmaArcFlat D pEnt with hpOut_def
      obtain ⟨hpOut_lt, hpOut_ne, hpOut_inv, _, hpOut_arc_ent, hpOut_in_ent, hpOut_col_ent, hpOut_sc_ent⟩ :=
        hPort pEnt hpEnt_lt
      have hpOut_arc : (diagramAllArcsFlat D).getD pOut 0 = 2 * n := hpOut_arc_ent.trans hpEnt_arc
      have hpOut_in : refPortIn D pOut = false := by rw [hpOut_in_ent, hpEnt_in]; rfl
      set cR := L.cornerColor.getD pEnt false with hcR_def
      set α := L.portSurfComp.getD pEnt 0 with hα_def
      set baseCr := replaceArcAtEntry D (2 * n) (2 * n + 2) with hbaseCr_def
      obtain ⟨hbase_len, hbase_pos, hbase_arc⟩ := hRep1 (2 * n) h2n_mem (2 * n + 2)
      set L' := applyR1Add L v with hL'_def
      set D' := L'.crossings with hD'_def
      let newCrOf : R1Variant → Crossing
        | R1Variant.posLeft => (2 * n, 2 * n + 2, 2 * n + 1, 2 * n + 1, true)
        | R1Variant.posRight => (2 * n + 1, 2 * n + 1, 2 * n + 2, 2 * n, true)
        | R1Variant.negRight => (2 * n, 2 * n + 1, 2 * n + 1, 2 * n + 2, false)
        | R1Variant.negLeft => (2 * n + 1, 2 * n, 2 * n + 2, 2 * n + 1, false)
      let cbSufOf : R1Variant → List Bool
        | R1Variant.posLeft => [cR, !cR, cR, !cR]
        | R1Variant.posRight => [!cR, cR, !cR, cR]
        | R1Variant.negRight => [cR, !cR, cR, !cR]
        | R1Variant.negLeft => [!cR, cR, !cR, cR]
      have hD'_eq : D' = baseCr ++ [newCrOf v] := by cases v <;> rfl
      have hCc'_eq : L'.cornerColor = L.cornerColor ++ cbSufOf v := by cases v <;> rfl
      have hSc'_eq : L'.portSurfComp = L.portSurfComp ++ [α, α, α, α] := by cases v <;> rfl
      have hn' : D'.length = n + 1 := by rw [hD'_eq, List.length_append, hbase_len]; rfl
      have hCcLen : L.cornerColor.length = 4 * n := hVal.2.1
      have hScLen : L.portSurfComp.length = 4 * n := hVal.2.2.2.1
      have hPreArc : ∀ p < 4 * n,
          (diagramAllArcsFlat D').getD p 0 =
            if p = pEnt then 2 * n + 2 else (diagramAllArcsFlat D).getD p 0 := by
        intro p hp
        rw [hD'_eq, arcs_append]
        have hlen_b : (diagramAllArcsFlat baseCr).length = 4 * n := by
          rw [arcs_len, hbase_len]
        rw [getD_append_left _ _ p 0 (by omega)]
        exact hbase_arc p hp
      have hTailArc : ∀ i < 4,
          (diagramAllArcsFlat D').getD (4 * n + i) 0 =
            (diagramAllArcsFlat [newCrOf v]).getD i 0 := by
        intro i hi
        rw [hD'_eq, ← hbase_len]
        exact arcs_tail baseCr [newCrOf v] i hi
      have hPreRef : ∀ p < 4 * n, refPortIn D' p = refPortIn D p := by
        intro p hp
        rw [hD'_eq]
        exact refPortIn_prefix D baseCr [newCrOf v] p hbase_len hbase_pos hp
      have hTailRef : ∀ i < 4, refPortIn D' (4 * n + i) = refPortIn [newCrOf v] i := by
        intro i hi
        rw [hD'_eq, ← hbase_len]
        exact refPortIn_tail baseCr [newCrOf v] i hi
      have hPreCol : ∀ p < 4 * n, L'.cornerColor.getD p false = L.cornerColor.getD p false := by
        intro p hp
        rw [hCc'_eq, getD_append_left _ _ p false (by omega)]
      have hTailCol : ∀ i < 4, L'.cornerColor.getD (4 * n + i) false = (cbSufOf v).getD i false := by
        intro i hi
        have hcb_len : (cbSufOf v).length = 4 := by cases v <;> rfl
        rw [hCc'_eq, getD_append_right _ _ _ false (by omega) (by omega), hCcLen]
        have hsub : 4 * n + i - 4 * n = i := by omega
        rw [hsub]
      have hPreSc : ∀ p < 4 * n, L'.portSurfComp.getD p 0 = L.portSurfComp.getD p 0 := by
        intro p hp
        rw [hSc'_eq, getD_append_left _ _ p 0 (by omega)]
      have hTailSc : ∀ i < 4, L'.portSurfComp.getD (4 * n + i) 0 = α := by
        intro i hi
        rw [hSc'_eq, getD_append_right _ _ _ 0 (by omega) (by simp [hScLen]; omega), hScLen]
        have hsub : 4 * n + i - 4 * n = i := by omega
        rw [hsub]
        interval_cases i <;> rfl
      let r1TailMap : R1Variant → ℕ → ℕ := fun v₀ k =>
        match v₀ with
        | R1Variant.posLeft =>
            cond (k == 0) pOut (cond (k == 1) pEnt (cond (k == 2) (4 * n + 3) (4 * n + 2)))
        | R1Variant.posRight =>
            cond (k == 0) (4 * n + 1) (cond (k == 1) (4 * n) (cond (k == 2) pEnt pOut))
        | R1Variant.negRight =>
            cond (k == 0) pOut (cond (k == 1) (4 * n + 2) (cond (k == 2) (4 * n + 1) pEnt))
        | R1Variant.negLeft =>
            cond (k == 0) (4 * n + 3) (cond (k == 1) pOut (cond (k == 2) pEnt (4 * n)))
      let τ : ℕ → ℕ := fun p =>
        if p < 4 * n then
          if p = pEnt then r1ExtEntPort v n
          else if p = pOut then r1ExtExitPort v n
          else sigmaArcFlat D p
        else r1TailMap v (p - 4 * n)
      have hpEnt_D' : (diagramAllArcsFlat D').getD pEnt 0 = 2 * n + 2 ∧
          refPortIn D' pEnt = true ∧
          L'.cornerColor.getD pEnt false = cR ∧
          L'.portSurfComp.getD pEnt 0 = α := by
        rw [hPreArc pEnt hpEnt_lt, if_pos rfl, hPreRef pEnt hpEnt_lt, hpEnt_in,
          hPreCol pEnt hpEnt_lt, hPreSc pEnt hpEnt_lt]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hpOut_D' : (diagramAllArcsFlat D').getD pOut 0 = 2 * n ∧
          refPortIn D' pOut = false ∧
          L'.cornerColor.getD pOut false = !cR ∧
          L'.portSurfComp.getD pOut 0 = α := by
        rw [hPreArc pOut hpOut_lt, if_neg hpOut_ne, hpOut_arc, hPreRef pOut hpOut_lt, hpOut_in,
          hPreCol pOut hpOut_lt, hpOut_col_ent, hPreSc pOut hpOut_lt, hpOut_sc_ent]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hTailArc0 : (diagramAllArcsFlat D').getD (4 * n) 0 =
          (diagramAllArcsFlat [newCrOf v]).getD 0 0 := hTailArc 0 (by decide)
      have hTailRef0 : refPortIn D' (4 * n) = refPortIn [newCrOf v] 0 := hTailRef 0 (by decide)
      have hTailCol0 : L'.cornerColor.getD (4 * n) false = (cbSufOf v).getD 0 false :=
        hTailCol 0 (by decide)
      have hTailSc0 : L'.portSurfComp.getD (4 * n) 0 = α := hTailSc 0 (by decide)
      apply hBwd L' τ (by rw [← hD'_def, hn']; omega)
      · 
        intro p hp
        rw [← hD'_def, hn'] at hp ⊢
        by_cases hpre : p < 4 * n
        · by_cases hpe : p = pEnt
          · subst hpe
            have hτp : τ pEnt = r1ExtEntPort v n := by dsimp [τ]; rw [if_pos hpEnt_lt, if_pos rfl]
            rw [hτp, hpEnt_D'.1, hpEnt_D'.2.1, hpEnt_D'.2.2.1, hpEnt_D'.2.2.2]
            cases v <;>
              dsimp [r1ExtEntPort] <;>
              rw [hTailArc _ (by decide), hTailRef _ (by decide),
                hTailCol _ (by decide), hTailSc _ (by decide)] <;>
              dsimp [newCrOf, cbSufOf, diagramAllArcsFlat, refPortIn, crossingIsPos] <;>
              exact ⟨by omega, by omega, rfl, rfl, rfl, rfl⟩
          · by_cases hpo : p = pOut
            · subst hpo
              have hτp : τ pOut = r1ExtExitPort v n := by
                dsimp [τ]; rw [if_pos hpOut_lt, if_neg hpOut_ne, if_pos rfl]
              rw [hτp, hpOut_D'.1, hpOut_D'.2.1, hpOut_D'.2.2.1, hpOut_D'.2.2.2]
              cases v <;> dsimp [r1ExtExitPort]
              all_goals
                try rw [hTailArc0, hTailRef0, hTailCol0, hTailSc0]
                try rw [hTailArc _ (by decide), hTailRef _ (by decide),
                  hTailCol _ (by decide), hTailSc _ (by decide)]
                dsimp [newCrOf, cbSufOf, diagramAllArcsFlat, refPortIn, crossingIsPos]
                exact ⟨by omega, by omega, rfl, rfl, by simp, rfl⟩
            · have hτp : τ p = sigmaArcFlat D p := by
                dsimp [τ]; rw [if_pos hpre, if_neg hpe, if_neg hpo]
              obtain ⟨hs_lt, hs_ne, hs_inv, _, hs_arc, hs_ref, hs_col, hs_sc⟩ := hPort p hpre
              have hs_ne_ent : sigmaArcFlat D p ≠ pEnt := by
                intro h; apply hpo; rw [← hs_inv, h]
              rw [hτp, hPreArc p hpre, if_neg hpe, hPreArc _ hs_lt, if_neg hs_ne_ent,
                hPreRef p hpre, hPreRef _ hs_lt,
                hPreCol p hpre, hPreCol _ hs_lt,
                hPreSc p hpre, hPreSc _ hs_lt]
              exact ⟨by omega, hs_ne, hs_arc, hs_ref, hs_col, hs_sc⟩
        · set i := p - 4 * n
          have hi : i < 4 := by omega
          have hp_eq : p = 4 * n + i := by omega
          have hτp : τ p = r1TailMap v i := by dsimp [τ]; rw [if_neg hpre]
          rw [hτp, hp_eq, hTailArc i hi, hTailRef i hi, hTailCol i hi, hTailSc i hi]
          interval_cases i <;> cases v <;> dsimp only [r1TailMap, cond]
          all_goals
            try simp only [Nat.reduceBEq]
            try dsimp only [cond]
            try rw [hpEnt_D'.1, hpEnt_D'.2.1, hpEnt_D'.2.2.1, hpEnt_D'.2.2.2]
            try rw [hpOut_D'.1, hpOut_D'.2.1, hpOut_D'.2.2.1, hpOut_D'.2.2.2]
            try rw [hTailArc0, hTailRef0, hTailCol0, hTailSc0]
            try rw [hTailArc _ (by decide), hTailRef _ (by decide),
              hTailCol _ (by decide), hTailSc _ (by decide)]
            try dsimp [newCrOf, cbSufOf, diagramAllArcsFlat, refPortIn, crossingIsPos]
            exact ⟨by omega, by omega, rfl, by simp, by cases cR <;> rfl, rfl⟩
      · 
        intro a ha
        rw [← hD'_def, hn'] at ha ⊢
        rcases Set.mem_Icc.mp ha with ⟨ha1, ha2⟩
        by_cases ha_old : a ≤ 2 * n - 1
        · have ha_mem : a ∈ Set.Icc 1 (2 * n) := ⟨ha1, by omega⟩
          obtain ⟨hq_lt, hq_arc, _, _⟩ := hEntry a ha_mem
          set q := entryPortOfArc D a
          have hq_ne : q ≠ pEnt := by
            intro h
            have : a = 2 * n := hq_arc.symm.trans (by rw [h]; exact hpEnt_arc)
            omega
          refine ⟨q, by omega, ?_⟩
          rw [hPreArc q hq_lt, if_neg hq_ne, hq_arc]
        · by_cases ha_2n : a = 2 * n
          · subst ha_2n
            refine ⟨r1ExtExitPort v n, by cases v <;> dsimp [r1ExtExitPort] <;> omega, ?_⟩
            cases v <;> dsimp [r1ExtExitPort]
            · simpa [newCrOf, diagramAllArcsFlat] using hTailArc 0 (by decide)
            · rw [hTailArc 3 (by decide)]; rfl
            · simpa [newCrOf, diagramAllArcsFlat] using hTailArc 0 (by decide)
            · rw [hTailArc 1 (by decide)]; rfl
          · by_cases ha_2n1 : a = 2 * n + 1
            · subst ha_2n1
              refine ⟨r1LoopPort v n, by cases v <;> dsimp [r1LoopPort] <;> omega, ?_⟩
              cases v <;> dsimp [r1LoopPort]
              · rw [hTailArc 2 (by decide)]; rfl
              · simpa [newCrOf, diagramAllArcsFlat] using hTailArc 0 (by decide)
              · rw [hTailArc 1 (by decide)]; rfl
              · simpa [newCrOf, diagramAllArcsFlat] using hTailArc 0 (by decide)
            · have ha_2n2 : a = 2 * n + 2 := by omega
              subst ha_2n2
              refine ⟨r1ExtEntPort v n, by cases v <;> dsimp [r1ExtEntPort] <;> omega, ?_⟩
              cases v <;> dsimp [r1ExtEntPort] <;> rw [hTailArc _ (by decide)] <;> rfl
      · 
        have hcb_len : (cbSufOf v).length = 4 := by cases v <;> rfl
        rw [hCc'_eq, List.length_append, hCcLen, hcb_len, ← hD'_def, hn']; omega
      · exact hVal.2.2.1
      · rw [hSc'_eq, List.length_append, hScLen, ← hD'_def, hn']; simp; omega
      · exact hVal.2.2.2.2.1
      · 
        intro r hr j hj
        rw [← hD'_def, hn'] at hr
        by_cases hr_lt : r < n
        · rw [hPreCol _ (by omega), hPreCol _ (by omega)]
          exact hVal.2.2.2.2.2.1 r hr_lt j hj
        · have hr_eq : r = n := by omega
          subst hr_eq
          rw [hTailCol _ (by omega), hTailCol j hj]
          interval_cases j <;> cases v <;> simp [cbSufOf]
      · 
        intro r hr j hj
        rw [← hD'_def, hn'] at hr
        by_cases hr_lt : r < n
        · rw [hPreSc _ (by omega), hPreSc _ (by omega)]
          exact hVal.2.2.2.2.2.2.2.2.1 r hr_lt j hj
        · have hr_eq : r = n := by omega
          subst hr_eq
          rw [hTailSc _ (by omega), hTailSc j hj]
      · 
        intro β hβ
        rw [hSc'_eq, List.mem_append] at hβ
        rcases hβ with hβ_old | hβ_new
        · exact hVal.2.2.2.2.2.2.2.2.2.1 β hβ_old
        · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hβ_new
          subst hβ_new
          have hα_mem : α ∈ L.portSurfComp := by
            rw [hα_def, List.getD_eq_getElem L.portSurfComp 0 (by omega)]
            exact List.getElem_mem (by omega)
          exact hVal.2.2.2.2.2.2.2.2.2.1 α hα_mem
      · exact hVal.2.2.2.2.2.2.2.2.2.2.1
      · intro β hβ
        have hmem := hVal.2.2.2.2.2.2.2.2.2.2.2 β hβ
        rw [hSc'_eq]
        change β ∈ (L.portSurfComp ++ [α, α, α, α]) ++ L.freeSurfComp
        rw [List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · exact Or.inl (List.mem_append_left _ h1)
        · exact Or.inr h2

    · 
      
      
      intro L v hVal hn hCompat
      obtain ⟨hPort, hEntry, _, hRep2⟩ := hFwd L hVal hn
      set D := L.crossings with hD_def
      set n := D.length with hn_def
      have h2n1_mem : 2 * n - 1 ∈ Set.Icc 1 (2 * n) := by simp; omega
      have h2n_mem : 2 * n ∈ Set.Icc 1 (2 * n) := by simp; omega
      obtain ⟨hpEnt1_lt, hpEnt1_arc, hpEnt1_in, _⟩ := hEntry (2 * n - 1) h2n1_mem
      obtain ⟨hpEnt2_lt, hpEnt2_arc, hpEnt2_in, _⟩ := hEntry (2 * n) h2n_mem
      set pEnt1 := entryPortOfArc D (2 * n - 1) with hpEnt1_def
      set pOut1 := sigmaArcFlat D pEnt1 with hpOut1_def
      set pEnt2 := entryPortOfArc D (2 * n) with hpEnt2_def
      set pOut2 := sigmaArcFlat D pEnt2 with hpOut2_def
      obtain ⟨hpOut1_lt, hpOut1_ne, hpOut1_inv, _, hpOut1_arc_e, hpOut1_in_e, hpOut1_col_e, hpOut1_sc_e⟩ :=
        hPort pEnt1 hpEnt1_lt
      obtain ⟨hpOut2_lt, hpOut2_ne, hpOut2_inv, _, hpOut2_arc_e, hpOut2_in_e, hpOut2_col_e, hpOut2_sc_e⟩ :=
        hPort pEnt2 hpEnt2_lt
      have hpOut1_arc : (diagramAllArcsFlat D).getD pOut1 0 = 2 * n - 1 := hpOut1_arc_e.trans hpEnt1_arc
      have hpOut2_arc : (diagramAllArcsFlat D).getD pOut2 0 = 2 * n := hpOut2_arc_e.trans hpEnt2_arc
      have hpOut1_in : refPortIn D pOut1 = false := by rw [hpOut1_in_e, hpEnt1_in]; rfl
      have hpOut2_in : refPortIn D pOut2 = false := by rw [hpOut2_in_e, hpEnt2_in]; rfl
      have h_e1_ne_e2 : pEnt1 ≠ pEnt2 := by
        intro h; have : 2 * n - 1 = 2 * n := hpEnt1_arc.symm.trans (by rw [h]; exact hpEnt2_arc); omega
      have h_e1_ne_o2 : pEnt1 ≠ pOut2 := by
        intro h; have : 2 * n - 1 = 2 * n := hpEnt1_arc.symm.trans (by rw [h]; exact hpOut2_arc); omega
      have h_o1_ne_e2 : pOut1 ≠ pEnt2 := by
        intro h; have : 2 * n - 1 = 2 * n := hpOut1_arc.symm.trans (by rw [h]; exact hpEnt2_arc); omega
      have h_o1_ne_o2 : pOut1 ≠ pOut2 := by
        intro h; have : 2 * n - 1 = 2 * n := hpOut1_arc.symm.trans (by rw [h]; exact hpOut2_arc); omega
      set cR1 := L.cornerColor.getD pEnt1 false with hcR1_def
      set cR2 := L.cornerColor.getD pEnt2 false with hcR2_def
      set α₁ := L.portSurfComp.getD pEnt1 0 with hα₁_def
      set α₂ := L.portSurfComp.getD pEnt2 0 with hα₂_def
      set baseCr := replaceArcAtEntry (replaceArcAtEntry D (2 * n - 1) (2 * n + 2)) (2 * n) (2 * n + 4)
        with hbaseCr_def
      obtain ⟨hbase_len, hbase_pos, hbase_arc⟩ :=
        hRep2 (2 * n - 1) h2n1_mem (2 * n) h2n_mem (2 * n + 2) (2 * n + 4) (by omega) (by omega)
      set L' := applyR2Add L v with hL'_def
      set D' := L'.crossings with hD'_def
      let tailCrOf : R2Variant → PlanarDiagram
        | R2Variant.antiLeft =>
            [(2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n - 1, true),
             (2 * n, 2 * n + 1, 2 * n + 3, 2 * n + 2, false)]
        | R2Variant.antiRight =>
            [(2 * n, 2 * n + 2, 2 * n + 3, 2 * n + 1, true),
             (2 * n + 3, 2 * n - 1, 2 * n + 4, 2 * n + 1, false)]
        | R2Variant.coPosNeg =>
            [(2 * n, 2 * n + 1, 2 * n + 3, 2 * n - 1, true),
             (2 * n + 3, 2 * n + 1, 2 * n + 4, 2 * n + 2, false)]
        | R2Variant.coNegPos =>
            [(2 * n, 2 * n - 1, 2 * n + 3, 2 * n + 1, false),
             (2 * n + 3, 2 * n + 2, 2 * n + 4, 2 * n + 1, true)]
      let cbSufOf : R2Variant → List Bool
        | R2Variant.antiLeft => [!cR2, cR2, !cR2, cR2, cR2, !cR2, cR2, !cR2]
        | _ => [cR2, !cR2, cR2, !cR2, !cR2, cR2, !cR2, cR2]
      let scSuf : List ℕ := [α₂, α₁, α₂, α₁, α₂, α₁, α₂, α₁]
      have hD'_eq : D' = baseCr ++ tailCrOf v := by cases v <;> rfl
      have hCc'_eq : L'.cornerColor = L.cornerColor ++ cbSufOf v := by cases v <;> rfl
      have hSc'_eq : L'.portSurfComp = L.portSurfComp ++ scSuf := by cases v <;> rfl
      have htail_len : (tailCrOf v).length = 2 := by cases v <;> rfl
      have hn' : D'.length = n + 2 := by rw [hD'_eq, List.length_append, hbase_len, htail_len]
      have hCcLen : L.cornerColor.length = 4 * n := hVal.2.1
      have hScLen : L.portSurfComp.length = 4 * n := hVal.2.2.2.1
      have hPreArc : ∀ p < 4 * n,
          (diagramAllArcsFlat D').getD p 0 =
            if p = pEnt1 then 2 * n + 2
            else if p = pEnt2 then 2 * n + 4
            else (diagramAllArcsFlat D).getD p 0 := by
        intro p hp
        rw [hD'_eq, arcs_append]
        have hlen_b : (diagramAllArcsFlat baseCr).length = 4 * n := by rw [arcs_len, hbase_len]
        rw [getD_append_left _ _ p 0 (by omega)]
        exact hbase_arc p hp
      have hTailArc : ∀ i < 8,
          (diagramAllArcsFlat D').getD (4 * n + i) 0 =
            (diagramAllArcsFlat (tailCrOf v)).getD i 0 := by
        intro i hi
        rw [hD'_eq, ← hbase_len]
        exact arcs_tail baseCr (tailCrOf v) i (by rw [htail_len]; omega)
      have hPreRef : ∀ p < 4 * n, refPortIn D' p = refPortIn D p := by
        intro p hp
        rw [hD'_eq]
        exact refPortIn_prefix D baseCr (tailCrOf v) p hbase_len hbase_pos hp
      have hTailRef : ∀ i < 8, refPortIn D' (4 * n + i) = refPortIn (tailCrOf v) i := by
        intro i hi
        rw [hD'_eq, ← hbase_len]
        exact refPortIn_tail baseCr (tailCrOf v) i (by rw [htail_len]; omega)
      have hPreCol : ∀ p < 4 * n, L'.cornerColor.getD p false = L.cornerColor.getD p false := by
        intro p hp
        rw [hCc'_eq, getD_append_left _ _ p false (by omega)]
      have hTailCol : ∀ i < 8, L'.cornerColor.getD (4 * n + i) false = (cbSufOf v).getD i false := by
        intro i hi
        have hcb_len : (cbSufOf v).length = 8 := by cases v <;> rfl
        rw [hCc'_eq, getD_append_right _ _ _ false (by omega) (by omega), hCcLen]
        have hsub : 4 * n + i - 4 * n = i := by omega
        rw [hsub]
      have hPreSc : ∀ p < 4 * n, L'.portSurfComp.getD p 0 = L.portSurfComp.getD p 0 := by
        intro p hp
        rw [hSc'_eq, getD_append_left _ _ p 0 (by omega)]
      have hTailSc : ∀ i < 8, L'.portSurfComp.getD (4 * n + i) 0 = scSuf.getD i 0 := by
        intro i hi
        have hsc_len : scSuf.length = 8 := rfl
        rw [hSc'_eq, getD_append_right _ _ _ 0 (by omega) (by omega), hScLen]
        have hsub : 4 * n + i - 4 * n = i := by omega
        rw [hsub]
      have hpEnt1_D' : (diagramAllArcsFlat D').getD pEnt1 0 = 2 * n + 2 ∧
          refPortIn D' pEnt1 = true ∧
          L'.cornerColor.getD pEnt1 false = cR1 ∧
          L'.portSurfComp.getD pEnt1 0 = α₁ := by
        rw [hPreArc pEnt1 hpEnt1_lt, if_pos rfl, hPreRef pEnt1 hpEnt1_lt, hpEnt1_in,
          hPreCol pEnt1 hpEnt1_lt, hPreSc pEnt1 hpEnt1_lt]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hpOut1_D' : (diagramAllArcsFlat D').getD pOut1 0 = 2 * n - 1 ∧
          refPortIn D' pOut1 = false ∧
          L'.cornerColor.getD pOut1 false = !cR1 ∧
          L'.portSurfComp.getD pOut1 0 = α₁ := by
        rw [hPreArc pOut1 hpOut1_lt, if_neg hpOut1_ne, if_neg h_o1_ne_e2, hpOut1_arc,
          hPreRef pOut1 hpOut1_lt, hpOut1_in,
          hPreCol pOut1 hpOut1_lt, hpOut1_col_e, hPreSc pOut1 hpOut1_lt, hpOut1_sc_e]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hpEnt2_D' : (diagramAllArcsFlat D').getD pEnt2 0 = 2 * n + 4 ∧
          refPortIn D' pEnt2 = true ∧
          L'.cornerColor.getD pEnt2 false = cR2 ∧
          L'.portSurfComp.getD pEnt2 0 = α₂ := by
        rw [hPreArc pEnt2 hpEnt2_lt, if_neg h_e1_ne_e2.symm, if_pos rfl,
          hPreRef pEnt2 hpEnt2_lt, hpEnt2_in,
          hPreCol pEnt2 hpEnt2_lt, hPreSc pEnt2 hpEnt2_lt]
        exact ⟨rfl, rfl, rfl, rfl⟩
      have hpOut2_D' : (diagramAllArcsFlat D').getD pOut2 0 = 2 * n ∧
          refPortIn D' pOut2 = false ∧
          L'.cornerColor.getD pOut2 false = !cR2 ∧
          L'.portSurfComp.getD pOut2 0 = α₂ := by
        rw [hPreArc pOut2 hpOut2_lt, if_neg h_e1_ne_o2.symm, if_neg hpOut2_ne, hpOut2_arc,
          hPreRef pOut2 hpOut2_lt, hpOut2_in,
          hPreCol pOut2 hpOut2_lt, hpOut2_col_e, hPreSc pOut2 hpOut2_lt, hpOut2_sc_e]
        exact ⟨rfl, rfl, rfl, rfl⟩
      let r2Ent1Off : R2Variant → ℕ
        | R2Variant.antiLeft => 7
        | R2Variant.antiRight => 1
        | R2Variant.coPosNeg => 7
        | R2Variant.coNegPos => 5
      let r2Out1Off : R2Variant → ℕ
        | R2Variant.antiLeft => 3
        | R2Variant.antiRight => 5
        | R2Variant.coPosNeg => 3
        | R2Variant.coNegPos => 1
      let r2Ent2Off : R2Variant → ℕ
        | R2Variant.antiLeft => 2
        | _ => 6
      let r2Out2Off : R2Variant → ℕ
        | R2Variant.antiLeft => 4
        | _ => 0
      let r2TailMap : R2Variant → ℕ → ℕ := fun v₀ k =>
        match v₀ with
        | R2Variant.antiLeft =>
            cond (k == 0) (4 * n + 6) (cond (k == 1) (4 * n + 5) (cond (k == 2) pEnt2
              (cond (k == 3) pOut1 (cond (k == 4) pOut2 (cond (k == 5) (4 * n + 1)
                (cond (k == 6) (4 * n) pEnt1))))))
        | R2Variant.antiRight =>
            cond (k == 0) pOut2 (cond (k == 1) pEnt1 (cond (k == 2) (4 * n + 4)
              (cond (k == 3) (4 * n + 7) (cond (k == 4) (4 * n + 2) (cond (k == 5) pOut1
                (cond (k == 6) pEnt2 (4 * n + 3)))))))
        | R2Variant.coPosNeg =>
            cond (k == 0) pOut2 (cond (k == 1) (4 * n + 5) (cond (k == 2) (4 * n + 4)
              (cond (k == 3) pOut1 (cond (k == 4) (4 * n + 2) (cond (k == 5) (4 * n + 1)
                (cond (k == 6) pEnt2 pEnt1))))))
        | R2Variant.coNegPos =>
            cond (k == 0) pOut2 (cond (k == 1) pOut1 (cond (k == 2) (4 * n + 4)
              (cond (k == 3) (4 * n + 7) (cond (k == 4) (4 * n + 2) (cond (k == 5) pEnt1
                (cond (k == 6) pEnt2 (4 * n + 3)))))))
      let τ : ℕ → ℕ := fun p =>
        if p < 4 * n then
          if p = pEnt1 then 4 * n + r2Ent1Off v
          else if p = pOut1 then 4 * n + r2Out1Off v
          else if p = pEnt2 then 4 * n + r2Ent2Off v
          else if p = pOut2 then 4 * n + r2Out2Off v
          else sigmaArcFlat D p
        else r2TailMap v (p - 4 * n)
      let r2ColRel : R2Variant → Bool → Bool → Prop
        | R2Variant.antiLeft, a, b => a = b
        | R2Variant.antiRight, a, b => a = b
        | R2Variant.coPosNeg, a, b => a = !b
        | R2Variant.coNegPos, a, b => a = !b
      have hCol_eq : r2ColRel v cR1 cR2 := by
        cases v <;> exact hCompat
      have hTailArc0 : (diagramAllArcsFlat D').getD (4 * n) 0 =
          (diagramAllArcsFlat (tailCrOf v)).getD 0 0 := hTailArc 0 (by decide)
      have hTailRef0 : refPortIn D' (4 * n) = refPortIn (tailCrOf v) 0 := hTailRef 0 (by decide)
      have hTailCol0 : L'.cornerColor.getD (4 * n) false = (cbSufOf v).getD 0 false :=
        hTailCol 0 (by decide)
      have hTailSc0 : L'.portSurfComp.getD (4 * n) 0 = scSuf.getD 0 0 := hTailSc 0 (by decide)
      apply hBwd L' τ (by rw [← hD'_def, hn']; omega)
      · 
        intro p hp
        rw [← hD'_def, hn'] at hp ⊢
        by_cases hpre : p < 4 * n
        · by_cases hp1 : p = pEnt1
          · subst hp1
            have hτp : τ pEnt1 = 4 * n + r2Ent1Off v := by
              dsimp [τ]; rw [if_pos hpEnt1_lt, if_pos rfl]
            rw [hτp, hpEnt1_D'.1, hpEnt1_D'.2.1, hpEnt1_D'.2.2.1, hpEnt1_D'.2.2.2,
              hTailArc _ (by cases v <;> decide),
              hTailRef _ (by cases v <;> decide),
              hTailCol _ (by cases v <;> decide),
              hTailSc _ (by cases v <;> decide)]
            cases v <;> dsimp [r2ColRel] at hCol_eq <;>
              dsimp [r2Ent1Off, tailCrOf, cbSufOf, scSuf, diagramAllArcsFlat, refPortIn, crossingIsPos] <;>
              exact ⟨by omega, by omega, rfl, rfl, by rw [hCol_eq]; simp, rfl⟩
          · by_cases hpo1 : p = pOut1
            · subst hpo1
              have hτp : τ pOut1 = 4 * n + r2Out1Off v := by
                dsimp [τ]; rw [if_pos hpOut1_lt, if_neg hpOut1_ne, if_pos rfl]
              rw [hτp, hpOut1_D'.1, hpOut1_D'.2.1, hpOut1_D'.2.2.1, hpOut1_D'.2.2.2,
                hTailArc _ (by cases v <;> decide),
                hTailRef _ (by cases v <;> decide),
                hTailCol _ (by cases v <;> decide),
                hTailSc _ (by cases v <;> decide)]
              cases v <;> dsimp [r2ColRel] at hCol_eq <;>
                dsimp [r2Out1Off, tailCrOf, cbSufOf, scSuf, diagramAllArcsFlat, refPortIn, crossingIsPos] <;>
                exact ⟨by omega, by omega, rfl, rfl, by rw [hCol_eq]; simp, rfl⟩
            · by_cases hp2 : p = pEnt2
              · subst hp2
                have hτp : τ pEnt2 = 4 * n + r2Ent2Off v := by
                  dsimp [τ]; rw [if_pos hpEnt2_lt, if_neg hp1, if_neg hpo1, if_pos rfl]
                rw [hτp, hpEnt2_D'.1, hpEnt2_D'.2.1, hpEnt2_D'.2.2.1, hpEnt2_D'.2.2.2,
                  hTailArc _ (by cases v <;> decide),
                  hTailRef _ (by cases v <;> decide),
                  hTailCol _ (by cases v <;> decide),
                  hTailSc _ (by cases v <;> decide)]
                cases v <;>
                  dsimp [r2Ent2Off, tailCrOf, cbSufOf, scSuf, diagramAllArcsFlat, refPortIn, crossingIsPos] <;>
                  exact ⟨by omega, by omega, rfl, rfl, rfl, rfl⟩
              · by_cases hpo2 : p = pOut2
                · subst hpo2
                  have hτp : τ pOut2 = 4 * n + r2Out2Off v := by
                    dsimp [τ]; rw [if_pos hpOut2_lt, if_neg hp1, if_neg hpo1, if_neg hp2, if_pos rfl]
                  rw [hτp, hpOut2_D'.1, hpOut2_D'.2.1, hpOut2_D'.2.2.1, hpOut2_D'.2.2.2,
                    hTailArc _ (by cases v <;> decide),
                    hTailRef _ (by cases v <;> decide),
                    hTailCol _ (by cases v <;> decide),
                    hTailSc _ (by cases v <;> decide)]
                  cases v <;>
                    dsimp [r2Out2Off, tailCrOf, cbSufOf, scSuf, diagramAllArcsFlat, refPortIn, crossingIsPos] <;>
                    exact ⟨by omega, by omega, rfl, rfl, by simp, rfl⟩
                · have hτp : τ p = sigmaArcFlat D p := by
                    dsimp [τ]; rw [if_pos hpre, if_neg hp1, if_neg hpo1, if_neg hp2, if_neg hpo2]
                  obtain ⟨hs_lt, hs_ne, hs_inv, _, hs_arc, hs_ref, hs_col, hs_sc⟩ := hPort p hpre
                  have hs_ne_e1 : sigmaArcFlat D p ≠ pEnt1 := by
                    intro h; apply hpo1; rw [← hs_inv, h]
                  have hs_ne_e2 : sigmaArcFlat D p ≠ pEnt2 := by
                    intro h; apply hpo2; rw [← hs_inv, h]
                  rw [hτp, hPreArc p hpre, if_neg hp1, if_neg hp2,
                    hPreArc _ hs_lt, if_neg hs_ne_e1, if_neg hs_ne_e2,
                    hPreRef p hpre, hPreRef _ hs_lt,
                    hPreCol p hpre, hPreCol _ hs_lt,
                    hPreSc p hpre, hPreSc _ hs_lt]
                  exact ⟨by omega, hs_ne, hs_arc, hs_ref, hs_col, hs_sc⟩
        · set i := p - 4 * n
          have hi : i < 8 := by omega
          have hp_eq : p = 4 * n + i := by omega
          have hτp : τ p = r2TailMap v i := by dsimp [τ]; rw [if_neg hpre]
          rw [hτp, hp_eq, hTailArc i hi, hTailRef i hi, hTailCol i hi, hTailSc i hi]
          interval_cases i <;> cases v <;> dsimp [r2ColRel] at hCol_eq <;>
            dsimp only [r2TailMap, cond]
          all_goals
            try simp only [Nat.reduceBEq]
            try dsimp only [cond]
            try rw [hpEnt1_D'.1, hpEnt1_D'.2.1, hpEnt1_D'.2.2.1, hpEnt1_D'.2.2.2]
            try rw [hpOut1_D'.1, hpOut1_D'.2.1, hpOut1_D'.2.2.1, hpOut1_D'.2.2.2]
            try rw [hpEnt2_D'.1, hpEnt2_D'.2.1, hpEnt2_D'.2.2.1, hpEnt2_D'.2.2.2]
            try rw [hpOut2_D'.1, hpOut2_D'.2.1, hpOut2_D'.2.2.1, hpOut2_D'.2.2.2]
            try rw [hTailArc0, hTailRef0, hTailCol0, hTailSc0]
            try rw [hTailArc _ (by decide), hTailRef _ (by decide),
              hTailCol _ (by decide), hTailSc _ (by decide)]
            try dsimp [tailCrOf, cbSufOf, scSuf, diagramAllArcsFlat, refPortIn, crossingIsPos]
            exact ⟨by omega, by omega, rfl, by simp,
              by (try rw [hCol_eq]); simp, rfl⟩
      · 
        intro a ha
        rw [← hD'_def, hn'] at ha ⊢
        rcases Set.mem_Icc.mp ha with ⟨ha1, ha2⟩
        by_cases ha_old : a ≤ 2 * n - 2
        · have ha_mem : a ∈ Set.Icc 1 (2 * n) := ⟨ha1, by omega⟩
          obtain ⟨hq_lt, hq_arc, _, _⟩ := hEntry a ha_mem
          set q := entryPortOfArc D a
          have hq_ne1 : q ≠ pEnt1 := by
            intro h; have : a = 2 * n - 1 := hq_arc.symm.trans (by rw [h]; exact hpEnt1_arc); omega
          have hq_ne2 : q ≠ pEnt2 := by
            intro h; have : a = 2 * n := hq_arc.symm.trans (by rw [h]; exact hpEnt2_arc); omega
          refine ⟨q, by omega, ?_⟩
          rw [hPreArc q hq_lt, if_neg hq_ne1, if_neg hq_ne2, hq_arc]
        · have h_cases : a = 2 * n - 1 ∨ a = 2 * n ∨ a = 2 * n + 1 ∨
              a = 2 * n + 2 ∨ a = 2 * n + 3 ∨ a = 2 * n + 4 := by omega
          rcases h_cases with rfl | rfl | rfl | rfl | rfl | rfl
          · refine ⟨4 * n + r2Out1Off v, by cases v <;> dsimp [r2Out1Off] <;> omega, ?_⟩
            rw [hTailArc _ (by cases v <;> decide)]
            cases v <;> rfl
          · refine ⟨4 * n + r2Out2Off v, by cases v <;> dsimp [r2Out2Off] <;> omega, ?_⟩
            rw [hTailArc _ (by cases v <;> decide)]
            cases v <;> rfl
          · let off21 : R2Variant → ℕ
              | R2Variant.antiLeft | R2Variant.coPosNeg => 1
              | _ => 3
            refine ⟨4 * n + off21 v, by cases v <;> dsimp [off21] <;> omega, ?_⟩
            rw [hTailArc _ (by cases v <;> decide)]
            cases v <;> rfl
          · refine ⟨4 * n + r2Ent1Off v, by cases v <;> dsimp [r2Ent1Off] <;> omega, ?_⟩
            rw [hTailArc _ (by cases v <;> decide)]
            cases v <;> rfl
          · let off23 : R2Variant → ℕ
              | R2Variant.antiLeft => 0
              | _ => 2
            refine ⟨4 * n + off23 v, by cases v <;> dsimp [off23] <;> omega, ?_⟩
            rw [hTailArc _ (by cases v <;> decide)]
            cases v <;> rfl
          · refine ⟨4 * n + r2Ent2Off v, by cases v <;> dsimp [r2Ent2Off] <;> omega, ?_⟩
            rw [hTailArc _ (by cases v <;> decide)]
            cases v <;> rfl
      · 
        have hcb_len : (cbSufOf v).length = 8 := by cases v <;> rfl
        rw [hCc'_eq, List.length_append, hCcLen, hcb_len, ← hD'_def, hn']; omega
      · exact hVal.2.2.1
      · have hsc_len : scSuf.length = 8 := rfl
        rw [hSc'_eq, List.length_append, hScLen, hsc_len, ← hD'_def, hn']; omega
      · exact hVal.2.2.2.2.1
      · 
        intro r hr j hj
        rw [← hD'_def, hn'] at hr
        by_cases hr_lt : r < n
        · rw [hPreCol _ (by omega), hPreCol _ (by omega)]
          exact hVal.2.2.2.2.2.1 r hr_lt j hj
        · set dr := r - n
          have hdr : dr < 2 := by omega
          have hr_eq : r = n + dr := by omega
          rw [hr_eq]
          have h1 : 4 * (n + dr) + (j + 1) % 4 = 4 * n + (4 * dr + (j + 1) % 4) := by omega
          have h2 : 4 * (n + dr) + j = 4 * n + (4 * dr + j) := by omega
          rw [h1, h2, hTailCol _ (by omega), hTailCol _ (by omega)]
          interval_cases dr <;> interval_cases j <;> cases v <;> simp [cbSufOf]
      · 
        intro r hr j hj
        rw [← hD'_def, hn'] at hr
        by_cases hr_lt : r < n
        · rw [hPreSc _ (by omega), hPreSc _ (by omega)]
          exact hVal.2.2.2.2.2.2.2.2.1 r hr_lt j hj
        · set dr := r - n
          have hdr : dr < 2 := by omega
          have hr_eq : r = n + dr := by omega
          rw [hr_eq]
          have h1 : 4 * (n + dr) + (j + 2) % 4 = 4 * n + (4 * dr + (j + 2) % 4) := by omega
          have h2 : 4 * (n + dr) + j = 4 * n + (4 * dr + j) := by omega
          rw [h1, h2, hTailSc _ (by omega), hTailSc _ (by omega)]
          interval_cases dr <;> interval_cases j <;> rfl
      · 
        have hα₁_mem : α₁ ∈ L.portSurfComp := by
          rw [hα₁_def, List.getD_eq_getElem L.portSurfComp 0 (by omega)]
          exact List.getElem_mem (by omega)
        have hα₂_mem : α₂ ∈ L.portSurfComp := by
          rw [hα₂_def, List.getD_eq_getElem L.portSurfComp 0 (by omega)]
          exact List.getElem_mem (by omega)
        intro β hβ
        rw [hSc'_eq, List.mem_append] at hβ
        rcases hβ with hβ_old | hβ_new
        · exact hVal.2.2.2.2.2.2.2.2.2.1 β hβ_old
        · simp only [scSuf, List.mem_cons, List.not_mem_nil, or_false] at hβ_new
          rcases hβ_new with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals exact hVal.2.2.2.2.2.2.2.2.2.1 _ (by assumption)
      · exact hVal.2.2.2.2.2.2.2.2.2.2.1
      · intro β hβ
        have hmem := hVal.2.2.2.2.2.2.2.2.2.2.2 β hβ
        rw [hSc'_eq]
        change β ∈ (L.portSurfComp ++ scSuf) ++ L.freeSurfComp
        rw [List.mem_append] at hmem ⊢
        rcases hmem with h1 | h2
        · exact Or.inl (List.mem_append_left _ h1)
        · exact Or.inr h2

    · 
      
      
      intro base L L' a₁ a₂ a₃ m₁ m₂ m₃ b₁ b₂ b₃ c₀ s₁ s₂ s₃
        hValL hCcLen hScLen _hNodupM hFreshM hPair
      set k := base.crossings.length with hk_def
      let lhsCr : PlanarDiagram := [(a₁, m₁, m₂, a₂, true), (m₂, m₃, b₃, a₃, true), (m₁, b₁, b₂, m₃, true)]
      let rhsCr : PlanarDiagram := [(a₂, m₁, m₂, a₃, true), (a₁, b₁, m₃, m₁, true), (m₃, b₂, b₃, m₂, true)]
      let lhsCb : List Bool := [!c₀, c₀, !c₀, c₀, c₀, !c₀, c₀, !c₀, !c₀, c₀, !c₀, c₀]
      let rhsCb : List Bool := [c₀, !c₀, c₀, !c₀, !c₀, c₀, !c₀, c₀, c₀, !c₀, c₀, !c₀]
      let lhsSc : List ℕ := [s₁, s₂, s₁, s₂, s₁, s₃, s₁, s₃, s₂, s₃, s₂, s₃]
      let rhsSc : List ℕ := [s₂, s₃, s₂, s₃, s₁, s₃, s₁, s₃, s₁, s₂, s₁, s₂]
      let crTail : Bool → PlanarDiagram := fun b => if b then rhsCr else lhsCr
      let cbTail : Bool → List Bool := fun b => if b then rhsCb else lhsCb
      let scTail : Bool → List ℕ := fun b => if b then rhsSc else lhsSc
      let sideOf : Bool → CheckerboardLink := fun b =>
        { base with
          crossings := base.crossings ++ crTail b
          cornerColor := base.cornerColor ++ cbTail b
          portSurfComp := base.portSurfComp ++ scTail b }
      have hSideEq : ∃ side : Bool, L = sideOf side ∧ L' = sideOf (!side) := by
        unfold mkR3Pair at hPair
        rcases hPair with h1 | h2
        · injection h1 with hL hL'
          exact ⟨false, hL.symm, hL'.symm⟩
        · injection h2 with hL' hL
          exact ⟨true, hL.symm, hL'.symm⟩
      obtain ⟨side, hL_eq, hL'_eq⟩ := hSideEq
      have hLenSide : ∀ b : Bool, (sideOf b).crossings.length = k + 3 := by
        intro b; cases b <;> simp [sideOf, crTail, lhsCr, rhsCr, hk_def]
      have hnL : 1 ≤ L.crossings.length := by rw [hL_eq, hLenSide]; omega
      obtain ⟨hPortL, _, _, _⟩ := hFwd L hValL hnL
      have hWF_L : IsWellFormedDiagram L.crossings := by
        rcases hValL.1 with ⟨hn0, _⟩ | ⟨hwf, _⟩
        · omega
        · exact hwf
      obtain ⟨_, _, hSurjL⟩ := wf_sigmaArcFlat_spec L.crossings hWF_L
      have hPreArc : ∀ (b : Bool) (p : ℕ), p < 4 * k →
          (diagramAllArcsFlat (sideOf b).crossings).getD p 0 =
            (diagramAllArcsFlat base.crossings).getD p 0 := by
        intro b p hp
        dsimp only [sideOf]
        rw [arcs_append]
        have hlen : (diagramAllArcsFlat base.crossings).length = 4 * k := arcs_len base.crossings
        exact getD_append_left _ _ p 0 (by omega)
      have hTailArc : ∀ (b : Bool) (i : ℕ), i < 12 →
          (diagramAllArcsFlat (sideOf b).crossings).getD (4 * k + i) 0 =
            (diagramAllArcsFlat (crTail b)).getD i 0 := by
        intro b i hi
        dsimp only [sideOf]
        have htlen : (crTail b).length = 3 := by cases b <;> rfl
        exact arcs_tail base.crossings (crTail b) i (by rw [htlen]; omega)
      have hPreRef : ∀ (b : Bool) (p : ℕ), p < 4 * k →
          refPortIn (sideOf b).crossings p = refPortIn base.crossings p := by
        intro b p hp
        dsimp only [sideOf]
        exact refPortIn_prefix base.crossings base.crossings (crTail b) p rfl (fun _ _ => rfl) hp
      have hTailRef : ∀ (b : Bool) (i : ℕ), i < 12 →
          refPortIn (sideOf b).crossings (4 * k + i) = refPortIn (crTail b) i := by
        intro b i hi
        dsimp only [sideOf]
        have htlen : (crTail b).length = 3 := by cases b <;> rfl
        exact refPortIn_tail base.crossings (crTail b) i (by rw [htlen]; omega)
      have hPreCol : ∀ (b : Bool) (p : ℕ), p < 4 * k →
          (sideOf b).cornerColor.getD p false = base.cornerColor.getD p false := by
        intro b p hp
        dsimp only [sideOf]
        exact getD_append_left _ _ p false (by omega)
      have hTailCol : ∀ (b : Bool) (i : ℕ), i < 12 →
          (sideOf b).cornerColor.getD (4 * k + i) false = (cbTail b).getD i false := by
        intro b i hi
        dsimp only [sideOf]
        have hcblen : (cbTail b).length = 12 := by cases b <;> rfl
        rw [getD_append_right _ _ _ false (by omega) (by omega), hCcLen]
        have hsub : 4 * k + i - 4 * k = i := by omega
        rw [hsub]
      have hPreSc : ∀ (b : Bool) (p : ℕ), p < 4 * k →
          (sideOf b).portSurfComp.getD p 0 = base.portSurfComp.getD p 0 := by
        intro b p hp
        dsimp only [sideOf]
        exact getD_append_left _ _ p 0 (by omega)
      have hTailSc : ∀ (b : Bool) (i : ℕ), i < 12 →
          (sideOf b).portSurfComp.getD (4 * k + i) 0 = (scTail b).getD i 0 := by
        intro b i hi
        dsimp only [sideOf]
        have hsclen : (scTail b).length = 12 := by cases b <;> rfl
        rw [getD_append_right _ _ _ 0 (by omega) (by omega), hScLen]
        have hsub : 4 * k + i - 4 * k = i := by omega
        rw [hsub]
      let isIntOff : Bool → ℕ → Bool
        | false, 1 | false, 2 | false, 4 | false, 5 | false, 8 | false, 11 => true
        | true,  1 | true,  2 | true,  6 | true,  7 | true,  8 | true,  11 => true
        | _, _ => false
      let isExtPort : Bool → ℕ → Bool := fun b p =>
        decide (p < 4 * k) || !isIntOff b (p - 4 * k)
      let extPhiOff : Bool → ℕ → ℕ
        | false, 0 => 4
        | false, 3 => 0
        | false, 6 => 10
        | false, 7 => 3
        | false, 9 => 5
        | false, 10 => 9
        | true,  4 => 0
        | true,  0 => 3
        | true,  10 => 6
        | true,  3 => 7
        | true,  5 => 9
        | true,  9 => 10
        | _, i => i
      let extPhi : Bool → ℕ → ℕ := fun b p =>
        if p < 4 * k then p else 4 * k + extPhiOff b (p - 4 * k)
      let intPartnerOff : Bool → ℕ → ℕ
        | false, 1 => 8 | false, 8 => 1
        | false, 2 => 4 | false, 4 => 2
        | false, 5 => 11 | false, 11 => 5
        | true,  1 => 7 | true,  7 => 1
        | true,  2 => 11 | true,  11 => 2
        | true,  6 => 8 | true,  8 => 6
        | _, i => i
      have hExtPhi_spec : ∀ (b : Bool) (p : ℕ),
          p < 4 * (k + 3) → isExtPort b p = true →
          extPhi b p < 4 * (k + 3) ∧
          isExtPort (!b) (extPhi b p) = true ∧
          extPhi (!b) (extPhi b p) = p ∧
          (diagramAllArcsFlat (sideOf (!b)).crossings).getD (extPhi b p) 0 =
            (diagramAllArcsFlat (sideOf b).crossings).getD p 0 ∧
          refPortIn (sideOf (!b)).crossings (extPhi b p) = refPortIn (sideOf b).crossings p ∧
          (sideOf (!b)).cornerColor.getD (extPhi b p) false = (sideOf b).cornerColor.getD p false ∧
          (sideOf (!b)).portSurfComp.getD (extPhi b p) 0 = (sideOf b).portSurfComp.getD p 0 := by
        intro b p hp hext
        by_cases hpre : p < 4 * k
        · have hphi : extPhi b p = p := if_pos hpre
          have hphi2 : extPhi (!b) p = p := if_pos hpre
          rw [hphi, hphi2, hPreArc (!b) p hpre, hPreArc b p hpre,
            hPreRef (!b) p hpre, hPreRef b p hpre,
            hPreCol (!b) p hpre, hPreCol b p hpre,
            hPreSc (!b) p hpre, hPreSc b p hpre]
          exact ⟨hp, by simp [isExtPort, hpre], rfl, rfl, rfl, rfl, rfl⟩
        · set i := p - 4 * k
          have hi : i < 12 := by omega
          have hp_eq : p = 4 * k + i := by omega
          have hint_f : isIntOff b i = false := by
            dsimp [isExtPort] at hext
            simp [hpre] at hext
            exact hext
          have hphi : extPhi b p = 4 * k + extPhiOff b i := by dsimp [extPhi]; rw [if_neg hpre]
          have hj : extPhiOff b i < 12 := by
            revert hint_f; interval_cases i <;> cases b <;> decide
          have hnot_lt : ¬ (4 * k + extPhiOff b i < 4 * k) := by omega
          have hsub_j : 4 * k + extPhiOff b i - 4 * k = extPhiOff b i := by omega
          rw [hphi, hp_eq,
            hTailArc (!b) _ hj, hTailArc b i hi,
            hTailRef (!b) _ hj, hTailRef b i hi,
            hTailCol (!b) _ hj, hTailCol b i hi,
            hTailSc (!b) _ hj, hTailSc b i hi]
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [isExtPort]
            rw [decide_eq_false hnot_lt, Bool.false_or, hsub_j]
            revert hint_f; interval_cases i <;> cases b <;> decide
          · dsimp [extPhi]
            rw [if_neg hnot_lt, hsub_j]
            suffices extPhiOff (!b) (extPhiOff b i) = i by rw [this]
            revert hint_f; interval_cases i <;> cases b <;> decide
          · interval_cases i <;> cases b <;> first | (cases hint_f; done) | rfl
          · interval_cases i <;> cases b <;>
              first | (cases hint_f; done) | simp [extPhiOff, crTail, lhsCr, rhsCr, refPortIn, crossingIsPos]
          · interval_cases i <;> cases b <;> first | (cases hint_f; done) | rfl
          · interval_cases i <;> cases b <;> first | (cases hint_f; done) | rfl
      have hExtNotM : ∀ (b : Bool) (p : ℕ),
          p < 4 * (k + 3) → isExtPort b p = true →
          (diagramAllArcsFlat (sideOf b).crossings).getD p 0 ∉ [m₁, m₂, m₃] := by
        intro b p hp hext hm
        by_cases hpre : p < 4 * k
        · rw [hPreArc b p hpre] at hm
          have hlen : (diagramAllArcsFlat base.crossings).length = 4 * k := arcs_len base.crossings
          have hmem_base : (diagramAllArcsFlat base.crossings).getD p 0 ∈
              diagramAllArcsFlat base.crossings := by
            rw [List.getD_eq_getElem _ 0 (by omega)]
            exact List.getElem_mem (by omega)
          exact (hFreshM _ hm).1 hmem_base
        · set i := p - 4 * k
          have hi : i < 12 := by omega
          have hp_eq : p = 4 * k + i := by omega
          have hint_f : isIntOff b i = false := by
            dsimp [isExtPort] at hext; simp [hpre] at hext; exact hext
          rw [hp_eq, hTailArc b i hi] at hm
          have hin_ab : (diagramAllArcsFlat (crTail b)).getD i 0 ∈ [a₁, a₂, a₃, b₁, b₂, b₃] := by
            interval_cases i <;> cases b <;>
              first | (cases hint_f; done) | (dsimp [crTail, lhsCr, rhsCr, diagramAllArcsFlat]; simp)
          exact (hFreshM _ hm).2 hin_ab
      have hIntInM : ∀ (b : Bool) (p : ℕ),
          p < 4 * (k + 3) → isExtPort b p = false →
          (diagramAllArcsFlat (sideOf b).crossings).getD p 0 ∈ [m₁, m₂, m₃] := by
        intro b p hp hint
        have hnot_pre : ¬ p < 4 * k := by
          intro hpre; simp [isExtPort, hpre] at hint
        set i := p - 4 * k
        have hi : i < 12 := by omega
        have hp_eq : p = 4 * k + i := by omega
        have hint_t : isIntOff b i = true := by
          dsimp [isExtPort] at hint; simp [hnot_pre] at hint; exact hint
        rw [hp_eq, hTailArc b i hi]
        interval_cases i <;> cases b <;>
          first | (cases hint_t; done) | (dsimp [crTail, lhsCr, rhsCr, diagramAllArcsFlat]; simp)
      have hIntPartner_spec : ∀ (b : Bool) (i : ℕ),
          i < 12 → isIntOff b i = true →
          intPartnerOff b i < 12 ∧
          intPartnerOff b i ≠ i ∧
          (diagramAllArcsFlat (crTail b)).getD (intPartnerOff b i) 0 =
            (diagramAllArcsFlat (crTail b)).getD i 0 ∧
          refPortIn (crTail b) (intPartnerOff b i) = !refPortIn (crTail b) i ∧
          (cbTail b).getD (intPartnerOff b i) false = !(cbTail b).getD i false ∧
          (scTail b).getD (intPartnerOff b i) 0 = (scTail b).getD i 0 := by
        intro b i hi hint
        interval_cases i <;> cases b <;>
          first
          | (cases hint; done)
          | (dsimp [intPartnerOff, crTail, cbTail, scTail,
               lhsCr, rhsCr, lhsCb, rhsCb, lhsSc, rhsSc,
               diagramAllArcsFlat, refPortIn, crossingIsPos];
             exact ⟨by decide, by decide, rfl, by simp, by cases c₀ <;> rfl, rfl⟩)
      let τ' : ℕ → ℕ := fun p =>
        if isExtPort (!side) p then
          extPhi side (sigmaArcFlat L.crossings (extPhi (!side) p))
        else
          4 * k + intPartnerOff (!side) (p - 4 * k)
      rw [hL'_eq]
      apply hBwd (sideOf (!side)) τ' (by rw [hLenSide]; omega)
      · 
        intro p hp
        rw [hLenSide] at hp ⊢
        cases hext : isExtPort (!side) p
        · 
          have hτp : τ' p = 4 * k + intPartnerOff (!side) (p - 4 * k) := by simp [τ', hext]
          have hnot_pre : ¬ p < 4 * k := by
            intro hpre; simp [isExtPort, hpre] at hext
          set i := p - 4 * k
          have hi : i < 12 := by omega
          have hp_eq : p = 4 * k + i := by omega
          have hint_t : isIntOff (!side) i = true := by
            dsimp [isExtPort] at hext; simp [hnot_pre] at hext; exact hext
          obtain ⟨hj_lt, hj_ne, hj_arc, hj_ref, hj_col, hj_sc⟩ :=
            hIntPartner_spec (!side) i hi hint_t
          rw [hτp, hp_eq,
            hTailArc (!side) _ hj_lt, hTailArc (!side) i hi,
            hTailRef (!side) _ hj_lt, hTailRef (!side) i hi,
            hTailCol (!side) _ hj_lt, hTailCol (!side) i hi,
            hTailSc (!side) _ hj_lt, hTailSc (!side) i hi]
          exact ⟨by omega, by omega, hj_arc, hj_ref, hj_col, hj_sc⟩
        · 
          have hτp : τ' p = extPhi side (sigmaArcFlat L.crossings (extPhi (!side) p)) := by
            simp [τ', hext]
          obtain ⟨hq_lt, hq_ext_raw, hq_inv_raw, hq_arc, hq_ref, hq_col, hq_sc⟩ :=
            hExtPhi_spec (!side) p hp hext
          simp only [Bool.not_not] at hq_ext_raw hq_inv_raw hq_arc hq_ref hq_col hq_sc
          set q := extPhi (!side) p
          have hq_lt_L : q < 4 * L.crossings.length := by rw [hL_eq, hLenSide]; exact hq_lt
          obtain ⟨hqs_lt_L, hqs_ne, _, _, hqs_arc_L, hqs_ref_L, hqs_col_L, hqs_sc_L⟩ :=
            hPortL q hq_lt_L
          set qs := sigmaArcFlat L.crossings q
          have hqs_lt : qs < 4 * (k + 3) := by rw [hL_eq, hLenSide] at hqs_lt_L; exact hqs_lt_L
          have hqs_ext : isExtPort side qs = true := by
            cases h_ext_qs : isExtPort side qs
            · exfalso
              have hin_m := hIntInM side qs hqs_lt h_ext_qs
              have hnot_m := hExtNotM side q hq_lt hq_ext_raw
              rw [← hL_eq] at hin_m hnot_m
              rw [hqs_arc_L] at hin_m
              exact hnot_m hin_m
            · rfl
          obtain ⟨hτ_lt, _, hτ_inv, hτ_arc, hτ_ref, hτ_col, hτ_sc⟩ :=
            hExtPhi_spec side qs hqs_lt hqs_ext
          rw [hτp]
          have hτ_ne : extPhi side qs ≠ p := by
            intro heq
            apply hqs_ne
            have h1 := congrArg (extPhi (!side)) heq
            exact hτ_inv.symm.trans h1
          rw [← hL_eq] at hq_arc hq_ref hq_col hq_sc hτ_arc hτ_ref hτ_col hτ_sc
          refine ⟨hτ_lt, hτ_ne, ?_, ?_, ?_, ?_⟩
          · exact hτ_arc.trans (hqs_arc_L.trans hq_arc)
          · exact hτ_ref.trans (hqs_ref_L.trans (congrArg Bool.not hq_ref))
          · exact hτ_col.trans (hqs_col_L.trans (congrArg Bool.not hq_col))
          · exact hτ_sc.trans (hqs_sc_L.trans hq_sc)
      · 
        intro a ha
        rw [hLenSide] at ha ⊢
        have ha_L : a ∈ Set.Icc 1 (2 * L.crossings.length) := by rw [hL_eq, hLenSide]; exact ha
        obtain ⟨q, hq_lt_L, hq_arc_L⟩ := hSurjL a ha_L
        have hq_lt : q < 4 * (k + 3) := by rw [hL_eq, hLenSide] at hq_lt_L; exact hq_lt_L
        cases hq_ext : isExtPort side q
        · 
          have ha_in_m : a ∈ [m₁, m₂, m₃] := by
            rw [← hq_arc_L, hL_eq]
            exact hIntInM side q hq_lt hq_ext
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in_m
          rcases ha_in_m with rfl | rfl | rfl
          · refine ⟨4 * k + 1, by omega, ?_⟩
            rw [hTailArc (!side) 1 (by decide)]
            cases side <;> rfl
          · refine ⟨4 * k + 2, by omega, ?_⟩
            rw [hTailArc (!side) 2 (by decide)]
            cases side <;> rfl
          · refine ⟨4 * k + (if !side then 6 else 5), by cases side <;> simp <;> omega, ?_⟩
            cases side
            · exact (hTailArc true 6 (by decide)).trans rfl
            · exact (hTailArc false 5 (by decide)).trans rfl
        · obtain ⟨hp'_lt, _, _, hp'_arc, _, _, _⟩ := hExtPhi_spec side q hq_lt hq_ext
          refine ⟨extPhi side q, hp'_lt, ?_⟩
          rw [hp'_arc, ← hL_eq, hq_arc_L]
      · 
        have hcblen : (cbTail (!side)).length = 12 := by cases side <;> rfl
        dsimp only [sideOf]
        rw [List.length_append, hCcLen, hcblen, hLenSide]; omega
      · have h1 := hValL.2.2.1; rw [hL_eq] at h1; exact h1
      · have hsclen : (scTail (!side)).length = 12 := by cases side <;> rfl
        dsimp only [sideOf]
        rw [List.length_append, hScLen, hsclen, hLenSide]; omega
      · have h1 := hValL.2.2.2.2.1; rw [hL_eq] at h1; exact h1
      · 
        intro r hr j hj
        rw [hLenSide] at hr
        by_cases hr_lt : r < k
        · rw [hPreCol (!side) _ (by omega), hPreCol (!side) _ (by omega),
            ← hPreCol side _ (by omega), ← hPreCol side _ (by omega), ← hL_eq]
          exact hValL.2.2.2.2.2.1 r (by rw [hL_eq, hLenSide]; omega) j hj
        · set dr := r - k
          have hdr : dr < 3 := by omega
          have hr_eq : r = k + dr := by omega
          rw [hr_eq]
          have h1 : 4 * (k + dr) + (j + 1) % 4 = 4 * k + (4 * dr + (j + 1) % 4) := by omega
          have h2 : 4 * (k + dr) + j = 4 * k + (4 * dr + j) := by omega
          rw [h1, h2, hTailCol (!side) _ (by omega), hTailCol (!side) _ (by omega)]
          interval_cases dr <;> interval_cases j <;> cases side <;> simp [cbTail, lhsCb, rhsCb]
      · 
        intro r hr j hj
        rw [hLenSide] at hr
        by_cases hr_lt : r < k
        · rw [hPreSc (!side) _ (by omega), hPreSc (!side) _ (by omega),
            ← hPreSc side _ (by omega), ← hPreSc side _ (by omega), ← hL_eq]
          exact hValL.2.2.2.2.2.2.2.2.1 r (by rw [hL_eq, hLenSide]; omega) j hj
        · set dr := r - k
          have hdr : dr < 3 := by omega
          have hr_eq : r = k + dr := by omega
          rw [hr_eq]
          have h1 : 4 * (k + dr) + (j + 2) % 4 = 4 * k + (4 * dr + (j + 2) % 4) := by omega
          have h2 : 4 * (k + dr) + j = 4 * k + (4 * dr + j) := by omega
          rw [h1, h2, hTailSc (!side) _ (by omega), hTailSc (!side) _ (by omega)]
          interval_cases dr <;> interval_cases j <;> cases side <;> rfl
      · 
        have hScMemEq : ∀ β : ℕ, β ∈ (sideOf (!side)).portSurfComp ↔ β ∈ L.portSurfComp := by
          intro β
          rw [hL_eq]
          dsimp only [sideOf]
          rw [List.mem_append, List.mem_append]
          have htail_iff : β ∈ scTail (!side) ↔ β ∈ scTail side := by
            cases side <;> simp [scTail, lhsSc, rhsSc] <;> tauto
          rw [htail_iff]
        intro β hβ
        have hnum : (sideOf (!side)).numSecondComps = L.numSecondComps := by
          rw [hL_eq]
        rw [hnum]
        exact hValL.2.2.2.2.2.2.2.2.2.1 β ((hScMemEq β).mp hβ)
      · have h1 := hValL.2.2.2.2.2.2.2.2.2.2.1; rw [hL_eq] at h1; exact h1
      · have hScMemEq : ∀ β : ℕ, β ∈ (sideOf (!side)).portSurfComp ↔ β ∈ L.portSurfComp := by
          intro β
          rw [hL_eq]
          dsimp only [sideOf]
          rw [List.mem_append, List.mem_append]
          have htail_iff : β ∈ scTail (!side) ↔ β ∈ scTail side := by
            cases side <;> simp [scTail, lhsSc, rhsSc] <;> tauto
          rw [htail_iff]
        intro β hβ
        have hnum : (sideOf (!side)).numSecondComps = L.numSecondComps := by
          rw [hL_eq]
        rw [hnum] at hβ
        have hmem := hValL.2.2.2.2.2.2.2.2.2.2.2 β hβ
        have hfree : (sideOf (!side)).freeSurfComp = L.freeSurfComp := by
          rw [hL_eq]
        rw [List.mem_append, hScMemEq β, hfree, ← List.mem_append]
        exact hmem

